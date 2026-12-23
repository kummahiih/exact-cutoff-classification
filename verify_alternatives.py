"""Finite audit of correction with unannounced alternative fault budgets.

Run python3 -I -S -B verify_alternatives.py. No producer modules are needed.
Position i has weight 1 << i in this audit. Tags and layout are trusted.
"""
from functools import lru_cache
from itertools import combinations, product


def check(ok, *detail):
    if not ok:
        raise ValueError(detail)


@lru_cache(maxsize=None)
def errors(c, b, q, t):
    """List actual supports, with overlap, holes, and circular wraparound."""
    full = frozenset(range(1 << c))
    arcs = {sum(1 << ((start + i) % c) for i in range(b)) for start in range(c)}
    covers = {0}
    for _ in range(q):
        covers = {x | y for x in covers for y in arcs}
        if (1 << c) - 1 in covers:
            return full
    return frozenset(x for x in full if any((x & ~a).bit_count() <= t for a in covers))


@lru_cache(maxsize=None)
def sums(left, right):
    return frozenset(x ^ y for x in left for y in right)


@lru_cache(maxsize=None)
def packing(c, forbidden):
    """Select disjoint nonempty safe supports by exhaustive subset recurrence."""
    check(0 in forbidden, "no empty error")
    best = [0] * (1 << c)
    for pool in range(1, 1 << c):
        part = pool
        while part:
            if part not in forbidden:
                best[pool] = max(best[pool], 1 + best[pool ^ part])
            part = (part - 1) & pool
    return best[-1]


def cost(c, b, q, t):
    if q * b + t >= c:
        return c
    remaining = c - q * b
    minimum = t + 1 + q * ((b * (t + 1) + remaining - 1) // remaining)
    return c - c // minimum


def alternatives():
    """Compare actual ambiguity sets and exact packing to all pairwise sums."""
    choices = tuple(product(range(3), range(4)))
    cases = 0
    for c in range(1, 9):
        for b in range(c + 1):
            for k in (1, 2, 3):
                for profiles in combinations(choices, k):
                    allowed = frozenset().union(*(errors(c, b, *p) for p in profiles))
                    # Any two senders may suffer different allowed faults.
                    pairwise = sums(allowed, allowed)
                    for e, u in product(range(2), repeat=2):
                        # A single shared erasure set hides arbitrary differences
                        # on its positions. Every subset is itself admissible.
                        observed = sums(pairwise, errors(c, b, e, u))
                        budgets = {(q+r+e, t+w+u)
                                   for q, t in profiles for r, w in profiles}
                        predicted = frozenset().union(*(errors(c, b, *p) for p in budgets))
                        detail = (c, b, profiles, e, u)
                        check(observed == predicted, "ambiguity", detail)
                        optimum = c - packing(c, observed)
                        check(optimum == max(cost(c, b, *p) for p in budgets),
                              "tag length", detail, optimum)
                        cases += 1
    check(cases == 52448, "profile count", cases)
    print("Alternative profile lists with shared erasure budgets:", cases)


def mixed_pair():
    """Two diagonal requirements can miss a necessary cross term."""
    scattered = errors(15, 3, 0, 3)
    clustered = errors(15, 3, 2, 0)
    y = sum(1 << i for i in (4, 10, 13))
    group = y | sum(1 << i for i in (0, 1, 6, 7))
    other = sum(1 << i for i in (2, 5, 8, 11, 14, 3, 9))
    check(not group & other, "overlap")
    check(y in scattered and y ^ group in clustered, "common observation")
    diagonal = sums(scattered, scattered) | sums(clustered, clustered)
    check(all(mask not in diagonal for mask in (group, other, group | other)),
          "individual correction")
    combined = sums(scattered | clustered, scattered | clustered)
    check(group in combined, "cross ambiguity")
    # At most one safe group fits. One does fit, by the minimum itself.
    minimum = min(x.bit_count() for x in range(1 << 15) if x not in combined)
    check(minimum == 8, "joint minimum", minimum)
    costs = [cost(15, 3, *budget) for budget in ((0, 6), (4, 0), (2, 3))]
    check(costs == [13, 12, 14], "separate and joint lengths", costs)
    print("15 positions, span 3. Diagonal and cross costs:", costs)


def cube_shape(words, g):
    """Check that the class is a translate of all unions of g disjoint atoms."""
    origin = min(words)
    translated = {x ^ origin for x in words}
    pieces = translated - {0}
    atoms = [a for a in pieces if all(b == a or b & a != b for b in pieces)]
    if len(atoms) != g or any(a & b for a, b in combinations(atoms, 2)):
        return False
    unions = {0}
    for a in atoms:
        unions |= {x | a for x in unions}
    return translated == unions


def rigidity():
    """Exhaust cube subsets, including nonlinear and non-maximal classes."""
    total = checks = 0
    counts = []
    for c in range(1, 5):
        families = {errors(c, b, q, t)
                    for b, q, t in product(range(c+1), range(c+1), range(c))
                    if q*b + t < c}
        ranks = {f: packing(c, f) for f in families}
        largest = dict.fromkeys(families, 0)
        closed = 0
        for subset in range(1 << (1 << c)):
            total += 1
            words = {x for x in range(1 << c) if (subset >> x) & 1}
            if any(((a & b) | (b & d) | (d & a)) not in words
                   for a, b, d in combinations(words, 3)):
                continue
            closed += 1
            differences = {x ^ y for x, y in combinations(words, 2)}
            for f, g in ranks.items():
                if not differences.isdisjoint(f):
                    continue
                largest[f] = max(largest[f], len(words))
                if len(words) == 1 << g:
                    check(cube_shape(words, g), "nonrigid optimum", c, subset, f)
                    # The largest forbidden support has size q*b+t.
                    d = c - max(mask.bit_count() for mask in f)
                    if g == d:
                        origin = min(words)
                        for x in words:
                            diff = x ^ origin
                            check(all(((diff >> j) ^ (diff >> ((j+d) % c))) & 1 == 0
                                      for j in range(c)), "period", c, d, x)
                    checks += 1
        check(all(largest[f] == 1 << g for f, g in ranks.items()), "capacity", c)
        for b, q, t in product(range(c+1), range(c+1), range(c)):
            d = c - q*b - t
            if d > 0:
                equal = (not q or b % d == 0) and (not t or d == 1)
                check((ranks[errors(c, b, q, t)] == d) == equal, "equality", c, b, q, t)
        counts.append(closed)
    check(total == 65812 and counts == [4, 16, 166, 4170], "census", total, counts)
    print("Cube subsets:", total, "majority closed by dimension:", counts)
    print("Optimal class and distinct support-family pairs:", checks)


def published_codes():
    """Matrices after Lemma 2.1 and Theorem 2.1 of García Villalba et al.
    https://doi.org/10.1016/j.cam.2014.12.022 . Here binary rows are printed
    left to right. Reflection preserves the collection of circular windows.
    """
    for c, rows, vote in [(6, (0b111010, 0b010101), 0b010000),
                          (7, (0b1001110, 0b0100111, 0b0011101), 0b0000110)]:
        code = {0}
        for row in rows:
            code |= {x ^ row for x in code}
        check(len(code) == 1 << (c - 4), "rank", c)
        check(code & errors(c, 2, 2, 0) == {0}, "two-window collision", c)
        check(code <= errors(c, 2, 3, 0), "burst distance", c)
        check(rows[0] & rows[1] == vote and vote not in code, "missing majority", c)
        check(c - packing(c, errors(c, 2, 2, 0)) == c - 2, "restricted cost", c)
    print("Both published examples have burst distance three and a missing vote")


@lru_cache(maxsize=None)
def strict_sizes(c, flips, missing):
    """Test every nonempty difference support against allowed observations.

    Erasing a correct position hurts the comparison, erasing a wrong one
    helps. Since the erased supports are downward closed, a worst erasure
    may always be chosen disjoint from the flips on the difference.
    """
    loss = [max((z & pool).bit_count() for z in missing) for pool in range(1 << c)]
    return {g.bit_count() for g in range(1, 1 << c)
            if all((x & g).bit_count() < (g & ~x).bit_count() - loss[g & ~x]
                   for x in flips)}


def nearest():
    """Compare the capacity test at every size to actual survivor distances."""
    tested = sizes = 0
    for c in range(1, 9):
        for b, q, t, e, u in product(range(c+1), *([range(3)] * 4)):
            actual = strict_sizes(c, errors(c, b, q, t), errors(c, b, e, u))
            predicted = set()
            for w in range(1, c+1):
                sizes += 1
                if (q+e)*b >= c:
                    continue
                k = w*b // c
                v = w - k*c // b if b else 0
                x = q*k + min(q, v) + t
                xy = (q+e)*k + min(q+e, v) + t + u
                if x + xy < w:
                    predicted.add(w)
            check(actual == predicted, "strict sizes", c, b, q, t, e, u,
                  actual, predicted)
            tested += 1
    print("Strict Hamming profiles:", tested, "group sizes:", sizes)


if __name__ == "__main__":
    alternatives()
    mixed_pair()
    rigidity()
    published_codes()
    nearest()
