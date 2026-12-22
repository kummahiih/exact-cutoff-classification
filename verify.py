"""Finite audit of the cutoff paper. Run with python3 -I -S -B verify.py.

No files, third-party packages, network, compiler or paper code are used.
Fibre membership is tested by enumerating complete rows and grouping by margins.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt


def equal(value, expected, what):
    if value != expected:
        raise ValueError(f"{what}: computed {value!r}, expected {expected!r}")


# Independent factor table. Remove multiples of each prime in ascending order.
LIMIT = 1000
factors = [[] for _ in range(LIMIT + 1)]
for divisor in range(2, LIMIT + 1):
    if not factors[divisor]:
        for multiple in range(divisor, LIMIT + 1, divisor):
            factors[multiple].append(divisor)


def frame(n):
    return {j: tuple(p for p in factors[j] if p*p <= n)
            for j in range(4, n + 1) if factors[j][0] != j}


def split(n, priority):
    """Saturate each priority parent, leaving exactly the unfixed columns."""
    frozen, free = {}, {}
    for j, choices in frame(n).items():
        first = next((p for p in priority if p in choices), None)
        if first is not None or len(choices) == 1:
            frozen[j] = first if first is not None else choices[0]
        else:
            free[j] = choices
    return frozen, free


def classes(free):
    groups = defaultdict(list)
    for row in product(*free.values()):
        groups[tuple(sorted(row))].append(row)
    return groups


def violations(rows):
    """Return all missing votes. None denotes an empty incidence column."""
    valid = set(rows)
    for triple in combinations(rows, 3):
        maj = tuple(a if a == b or a == c else b if b == c else None
                    for a, b, c in zip(*triple))
        if maj not in valid:
            yield triple, sum(not (a == b == c) for a, b, c in zip(*triple))


def small():
    bases = rejected = 0
    for n in range(2, 31):
        _, free = split(n, ())
        for rows in classes(free).values():
            bases += len(rows)
            failed = list(violations(rows))
            if failed:
                rejected += len(rows)
                covered = {r for t, w in failed if w <= 4 for r in t}
                equal(covered, set(rows), ("small anchors", n))
    equal((bases, rejected), (1125, 1014), "small sieve census")
    print("N=2..30: 1125 bases, 1014 in nonclosed fibres")


def sharp():
    for n in [*range(169, 175), *range(289, LIMIT + 1)]:
        primes = [p for p in range(2, isqrt(n)+1) if factors[p] == [p]]
        a, b, c, d = primes[-4:]
        frozen, free = split(n, primes[:-4])
        equal(a*a*b > n, True, ("threshold", n))
        equal(free, {x*y: (x, y) for x, y in combinations((a,b,c,d), 2)}, n)
        rows = classes(free)[a,a,b,b,c,d]
        equal(len(rows), 4, n)
        equal([w for _, w in violations(rows)], [5]*4, ("width", n))
        if n == 169:
            for r in rows:
                counts = Counter(frozen.values()) + Counter(r)
                equal([counts[p] for p in primes], [83,27,9,6,2,2], n)
            base = tuple(13 if j == 65 else free[j][0] for j in free)
            order = (35,77,143,65,55,91)
            masks = {tuple(int(dict(zip(free, row))[j] != dict(zip(free, base))[j])
                           for j in order) for row in rows}
            expected = ["000000", "100101", "001110", "111100"]
            equal(masks, {tuple(map(int, x)) for x in expected}, "four-row table")
            support = [{i for i, t in enumerate(x) if t == '1'} for x in expected[1:]]
            gram = [[2*len(x & y) for x in support] for y in support]
            equal(gram, [[6,2,4],[2,6,4],[4,4,8]], "sharp Gram")
    print("N=169..174 and 289..1000: four sharp rows, all triple widths 5")


def decoder_example():
    options = frame(169)
    labels = sorted((p,j) for j, ps in options.items() for p in ps)
    equal(len(labels), 219, "incidence length")
    blocks = ((2,), (3,13), (5,7,11))
    free, fixed = {}, {}
    for j, ps in options.items():
        first = next(tuple(p for p in block if p in ps) for block in blocks
                     if any(p in ps for p in block))
        if len(first) == 1:
            fixed[j] = first[0]
        else:
            free[j] = first
    rows = classes(free)[3,5,7,11,13]
    base = {39:3,117:13,35:5,77:7,55:11}
    equal(set(free), set(base), "decoder children")
    equal(Counter((base | fixed).values()), {2:83,3:26,5:8,7:5,11:2,13:5}, "decoder totals")
    equal(len(rows), 4, "decoder fibre")
    equal(list(violations(rows)), [], "decoder majority")
    switches = []
    for row in rows:
        new = dict(zip(free, row))
        switches.append(tuple(i for i, (p,j) in enumerate(labels)
                              if (base.get(j) == p) != (new.get(j) == p)))
    x, y = (94,120,208,214), (143,147,173,179,196,198)
    equal(set(switches), {(), x, y, tuple(sorted(x+y))}, "switch offsets")
    print("N=169 closed fibre: 219 bits, four rows, switch lengths 4 and 6")


def gap():
    # A cut is one-way exactly when its prescribed score sum is extremal.
    # This depends only on the margins, so there is no SCC algorithm here.
    blocks = defaultdict(list)
    for n in range(175, 289):
        _, free = split(n, (2,3))
        equal(all(len(e) == 2 for e in free.values()), True, n)
        blocks[tuple(free.items())].append(n)
    observed = []
    for entries, cutoffs in blocks.items():
        free = dict(entries)
        groups = classes(free)
        count = 0
        for margins, rows in groups.items():
            def internal(side):
                return sum(x in side and y in side for x,y in free.values())
            if any(sum(p in side for p in margins) == internal(side)
                   for k in (1,2,3) for side in combinations((5,7,11,13), k)):
                continue
            count += 1
            equal(any(w <= 4 for _, w in violations(rows)), True, ("gap", margins))
        observed.append((cutoffs[0], cutoffs[-1], len(entries), count))
        if 175 in cutoffs:
            equal(list(free), [35,55,65,77,91,143,175], "gap child order")
            table = [(5,11,5,11,7,13,5), (5,5,13,11,7,11,5),
                     (5,11,5,7,13,11,5), (7,5,5,11,13,11,5), (5,5,5,11,13,11,7)]
            rows = groups[tuple(sorted(table[0]))]
            equal(set(rows), set(table), "five-row table")
            bad = list(violations(rows))
            equal(min(w for t,w in bad if table[0] in t), 5, "anchored minimum")
            equal(min(w for _,w in bad), 4, "free minimum")
    equal(observed, [(175,244,7,10),(245,274,8,14),(275,288,9,22)], "gap census")
    print("N=175: anchored 5, unrestricted 4. Gap census:", observed)


def supports():
    """Enumerate all simple supports. Test connectivity by every directed cut.
    A short witness is sought by exhaustive cycle masks, without pivot search.
    """
    from itertools import permutations
    strong = excess = duplicates = 0
    for s in range(2, 6):
        def arc(u, v):
            return 1 << (u*s+v)
        pairs = [(arc(i,j), arc(j,i)) for i,j in combinations(range(s), 2)]
        choices = [(x,y,x|y) for x,y in pairs]
        cuts = [sum(arc(i,j) for i in range(s) for j in range(s)
                    if mask & (1 << i) and not mask & (1 << j))
                for mask in range(1, (1 << s)-1)]
        cycles = [sum(arc(u,v) for u,v in zip(c,c[1:]+c[:1]))
                  for k in (2,3) for c in permutations(range(s), k) if c[0] == min(c)]
        for selected in product(*choices):
            graph = sum(selected)
            if not all(graph & cut for cut in cuts):
                continue
            strong += 1
            present = [c for c in cycles if c & graph == c]
            if graph.bit_count() > s:
                excess += 1
                # With distinct labels, each shared leg means a shared incidence.
                equal(any(u & v and (u | v).bit_count() <= 5
                          for u,v in combinations(present, 2)), True, ("cycles", s, graph))
            if s <= 4:
                for x,y in pairs:
                    for e in (x,y):
                        if e & graph:
                            duplicates += 1
                            # Existing overlap survives. In a single-cycle component
                            # replace the duplicated leg and share the return path.
                            equal(graph.bit_count() > s or any(c & e for c in present),
                                  True, ("parallel", s, graph, e))
    equal((strong, excess, duplicates), (52528, 52525, 4568), "support census")
    print("Supports: 52528 strong, 52525 excess, 4568 single duplications")


def tied():
    # Count by larger endpoint, adding every proper divisor. This is
    # independent of the floor sums and block search in the Lean proof.
    edges = [0, 0]
    for j in range(2, 571):
        edges.append(edges[-1] + sum(j % d == 0 for d in range(1, j)))
    equal([edges[38*h]-182*h for h in range(8,16)],
          [29,76,125,170,231,282,351,411], "tail induction bases")
    hits = [n for n in range(38,304) if n//19 % 2 == 0
            and 364*(n//38) == 2*edges[n]]
    equal(hits, [169,268], "tied inverse below the tail")
    equal([edges[n] for n in hits], [728,1274], "edge counts")
    for n in hits:
        equal(sorted({p for ps in frame(n).values() for p in ps}),
              [2,3,5,7,11,13], "active primes")
        # A width-five obstruction survives at both cutoffs.
        g = frame(n)
        base = {j:min(ps) for j,ps in g.items()} | {65:13}
        right = base | {55:11,143:13,65:5}
        left = base | {35:7,91:13,65:5}
        for row in (base,left,right):
            equal(all(p in g[j] for j,p in row.items()), True, "eligibility")
        two = [(right,5)]
        if n == 268:
            two.append((base | {175:7,91:13,65:5},4))
        for alt,k in two:
            for row in (left,alt):
                equal(Counter(row.values()), Counter(base.values()), "margins")
            changed = [j for j in g if base[j] != left[j] or base[j] != alt[j]]
            equal(len(changed), k, "combined width")
            voted = Counter(base.values())
            for j in changed:
                if left[j] == alt[j]:
                    voted[base[j]] -= 1
                    voted[left[j]] += 1
            equal(voted != Counter(base.values()), True, "missing vote")
    equal([edges[307], edges[332]], [1500,1650], "two survivors")
    for n in (307,332):
        equal((n//15 % 2, 300*(n//30)), (0, 2*edges[n]), ("arrival 15", n))
    print("Arrival 19, root 1/364: 169 and 268. Width 5 alone admits both.")


if __name__ == "__main__":
    small()
    sharp()
    decoder_example()
    gap()
    supports()
    tied()
    print("Finite checks passed. The unbounded theorem requires the paper's proof.")
