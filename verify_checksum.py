"""Exhaustive finite checks of the checksum tradeoff. Python 3.12, stdlib.

The tag is trusted. Errors apply to the c payload bits, indexed from the
most significant bit at position zero. A burst can have holes but cannot wrap.
Run: python3 -I -S -B verify_checksum.py
"""
from itertools import combinations


def check(condition, *details):
    if not condition:
        raise ValueError(details)


def closed(words):
    # A repeated vote already returns a member.
    for x, y, z in combinations(words, 3):
        if ((x & y) | (y & z) | (z & x)) not in words:
            return False
    return True


def span(error):
    """Inclusive distance between the outside ones of a nonzero mask."""
    return error.bit_length() - (error & -error).bit_length() + 1


def census(c):
    """Check all subsets, including nonlinear classes and the empty set."""
    largest = {(d, b): 0 for d in range(2, c + 2) for b in range(c + 1)}
    count = 0
    for mask in range(1 << (1 << c)):
        words = {w for w in range(1 << c) if (mask >> w) & 1}
        if not closed(words):
            continue
        count += 1
        distance = shortest = c + 1
        for x, y in combinations(words, 2):
            error = x ^ y
            distance = min(distance, error.bit_count())
            shortest = min(shortest, span(error))
        # Both the distance threshold and the burst bound must hold.
        for d in range(2, distance + 1):
            for b in range(shortest):
                largest[d, b] = max(largest[d, b], len(words))
    for (d, b), size in largest.items():
        check(size == 1 << min(c // d, c - b), "class maximum", c, d, b, size)
    return count


def packing(c, d, b):
    """Independent optimization over disjoint supports, including unused bits."""
    best = [0] * (1 << c)
    for available in range(1, 1 << c):
        part = available
        while part:
            if part.bit_count() >= d and span(part) > b:
                best[available] = max(best[available], 1 + best[available ^ part])
            part = (part - 1) & available
    return best[-1]


def encoder(c, d, b):
    r = max(b, c - c // d)
    g = c - r
    interior = iter(range(g, r))
    groups = [[i] for i in range(g)]
    for _ in range(d - 2):
        for group in groups:
            group.append(next(interior))
    for i, group in enumerate(groups):
        group.append(r + i)
    literal = list(interior)
    used = [i for group in groups for i in group] + literal
    check(sorted(used) == list(range(c)), "partition", c, d, b)

    def tag(word):
        bits = [(word >> (c - i - 1)) & 1 for i in range(c)]
        result = 0
        for k in range(1, d):
            for group in groups:
                result = (result << 1) | (bits[group[0]] ^ bits[group[k]])
        for i in literal:
            result = (result << 1) | bits[i]
        return result

    return r, tag


def payloads(c, d, b):
    """Evaluate every payload, every tag class and every nonzero error."""
    r, tag = encoder(c, d, b)
    check(c - r == packing(c, d, b), "packing", c, d, b)
    values = [tag(x) for x in range(1 << c)]
    classes = [set() for _ in range(1 << r)]
    for x, value in enumerate(values):
        classes[value].add(x)
    for words in classes:
        check(len(words) == 1 << (c - r) and closed(words), "class", c, d, b)
    for error in range(1, 1 << c):
        if error.bit_count() < d or span(error) <= b:
            check(all(s != values[x ^ error] for x, s in enumerate(values)),
                  "undetected", c, d, b, error)


def mixed_weights():
    """Compare the formula with exhaustive packing of weight-4 and weight-6 items."""
    cases = 0
    for distance in range(1, 65):
        t = (distance + 1) // 2
        # Try every feasible first group, leaving any unused items available.
        # Each successor has strictly fewer items and precedes (a,b) in the table.
        best = [[0] * 21 for _ in range(21)]
        for a in range(21):
            for b in range(21):
                best[a][b] = max(
                    (1 + best[a-x][b-y]
                     for x in range(a + 1) for y in range(b + 1)
                     if 4*x + 6*y >= distance),
                    default=0,
                )
                predicted = min((2*a + 3*b) // t,
                                (a + 2*b) // ((t + 1) // 2),
                                (a + b) // ((t + 2) // 3))
                check(best[a][b] == predicted,
                      "mixed weights", a, b, distance, best[a][b], predicted)
                cases += 1
    check(cases == 28224, "mixed count", cases)
    print("Weights 4 and 6, a,b=0..20 and D=1..64:", cases, "profiles")


def example():
    r, tag = encoder(24, 3, 16)
    word = 0xA63C91
    check(r == 16 and tag(word) == 0x9A37, "example", r, tag(word))
    # The encoder is XOR-linear. Check all columns against the byte formula.
    # Its last two bytes give the identity, so each tag has exactly 256 words.
    for i in range(24):
        x = 1 << i
        a, b, c = x.to_bytes(3, "big")
        check(tag(x) == ((a ^ b) << 8 | (a ^ c)), "column", i)
    # Equal bytes describe the entire kernel. Test every nonzero member.
    errors = [x * 0x010101 for x in range(1, 256)]
    check(all(tag(word ^ e) == tag(word) for e in errors), "kernel")
    check(min(e.bit_count() for e in errors) == 3, "minimum weight")
    check(min(map(span, errors)) == 17, "minimum span")
    print(f"{word:06X} -> {tag(word):04X}, 255 missed masks, min weight 3, min span 17")


if __name__ == "__main__":
    counts = [census(c) for c in range(1, 5)]
    check(counts == [4, 16, 166, 4170], "majority census", counts)
    print("Majority-closed subsets including empty, c=1..4:", counts)
    cases = 0
    for length in range(1, 9):
        for threshold in range(2, length + 2):
            for burst in range(length + 1):
                payloads(length, threshold, burst)
                cases += 1
    check(cases == 240, "parameter count", cases)
    print("Packing and every payload and protected error, c=1..8:", cases, "profiles")
    mixed_weights()
    example()
