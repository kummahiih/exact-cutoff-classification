"""Finite audit of trusted checksums for circular burst errors, Python 3.10+.

Run with python3 -I -S -B verify_windows.py. No producer modules or files
are needed. Index i is represented internally by bit 1 << i. This checks
support sets and packings, not the byte order or the category evaluator.
"""
from functools import lru_cache


def check(ok, *detail):
    if not ok:
        raise ValueError(detail)


def windows(c, b):
    """All length-b arcs on a c-cycle. A window may cross position zero."""
    return {sum(1 << ((start + j) % c) for j in range(b)) for start in range(c)}


def families(c, b):
    """Enumerate unions with overlap and repetition, allowing arbitrary holes."""
    arcs = windows(c, b)
    covers = {0}
    for t in range(c + 1):
        yield 0, t, frozenset(x for x in range(1 << c) if x.bit_count() <= t)
    for q in range(1, c + 1):
        # Deduplicating equal unions does not discard any attainable support.
        covers = {mask | arc for mask in covers for arc in arcs}
        # A full cover dominates every other placement for this and all
        # subsequent q. It occurs in particular if q >= c and b >= 1.
        if (1 << c) - 1 in covers:
            covers = {(1 << c) - 1}
        # Count extra flips directly for every candidate support.
        outside = [min((x & ~mask).bit_count() for mask in covers)
                   for x in range(1 << c)]
        for t in range(c + 1):
            yield q, t, frozenset(x for x, cost in enumerate(outside) if cost <= t)


@lru_cache(maxsize=None)
def exact(c, forbidden):
    """Exhaust all nonempty supports and all choices of disjoint safe groups."""
    safe = [x not in forbidden for x in range(1 << c)]
    check(not safe[0], "missing empty error", c)
    smallest = min((x.bit_count() for x, ok in enumerate(safe) if ok), default=None)
    if smallest is None:
        return None, 0
    best = [0] * (1 << c)
    for available in range(1, 1 << c):
        group = available
        while group:
            if safe[group]:
                best[available] = max(best[available], 1 + best[available ^ group])
            group = (group - 1) & available
    return smallest, best[-1]


@lru_cache(maxsize=None)
def ambiguous(errors):
    """Differences of two records that could yield a common damaged word."""
    return frozenset(x ^ y for x in errors for y in errors)


def predicted(c, b, q, t):
    if q * b + t >= c:
        return None, 0
    L = t + 1
    gap = c - q * b
    size = L + q * ((L * b + gap - 1) // gap)
    return size, c // size


def audit(c, b, q, t, forbidden, errors=None, erasures=(0,)):
    """Compare the formula and layout with a search that uses neither."""
    profile = (c, b, q, t)
    size, count = predicted(*profile)
    observed = exact(c, forbidden)
    check(observed == (size, count), "optimum", profile, observed, size, count)
    used = 0
    for i in range(count):
        # Read the floor construction as differences of prefix counts.
        def prefix(a):
            return ((a - i) * size + c - 1) // c
        positions = [j for j in range(c) if prefix(j + 1) != prefix(j)]
        group = sum(1 << j for j in positions)
        check(group.bit_count() == size and not group & used, "overlap", profile, i)
        check(group not in forbidden, "unsafe", profile, i)
        used |= group
        if errors is not None:
            # XOR with the trusted reference makes each sent group constant.
            # Strict minority of flips is exactly successful majority decoding
            # for either leader value. Literal positions come from the tag.
            for z in erasures:
                survivors = group & ~z
                for e in errors:
                    check(2 * (e & survivors).bit_count() < survivors.bit_count(),
                          "vote", profile, i, e, z)


def main():
    profiles = mixed = 0
    for c in range(1, 11):
        for b in range(c + 1):
            table = {(q, t): errors for q, t, errors in families(c, b)}
            if c <= 6:
                small = [((q, t), table[q, t]) for q in range(2) for t in range(2)]
                for (q, t), errors in small:
                    for (a, u), erasures in small:
                        # Two candidate senders may also differ on erased bits.
                        diffs = frozenset(x ^ z for x in ambiguous(errors) for z in erasures)
                        Q, T = 2*q + a, 2*t + u
                        check(diffs == table[min(Q, c), min(T, c)], "mixed", c, b, q, t, a, u)
                        audit(c, b, Q, T, diffs, errors, erasures)
                        mixed += 1
            for (q, t), errors in table.items():
                if q == 0:
                    continue
                audit(c, b, q, t, errors)
                # Build actual ambiguity sets from pairs of errors independently
                # of the theorem predicting the doubled window and flip counts.
                differences = ambiguous(errors)
                # Beyond c windows or c scattered positions nothing is added.
                doubled = table[min(2 * q, c), min(2 * t, c)]
                check(differences == doubled, "ambiguity", c, b, q, t)
                audit(c, b, 2 * q, 2 * t, differences, errors)
                profiles += 1
    check(profiles == 3850, "profile count", profiles)
    check(mixed == 432, "mixed count", mixed)
    print("Combined errors and known erasures checked for", mixed, "profiles")
    print("c=1..10, B=0..c, q=1..c, t=0..c")
    print("Detection and correction packings checked for", profiles, "profiles each")


if __name__ == "__main__":
    main()
