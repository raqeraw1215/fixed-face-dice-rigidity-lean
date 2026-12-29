"""Exhaustive small-instance checks. Run from the repository root with

    python checks/enumerate.py

Only the Python standard library is needed (Python 3.9 or later).
No normal form, optimality result, or rigidity lemma is used to prune the
word searches. All arithmetic is integral. The two searches run separately.
"""
from functools import lru_cache
from itertools import combinations


N, K = 13, 8
TARGET = N * K
AREA = N * N - TARGET

# Every feasible insertion must have an average point in [K,N] x [K,N].
# These are cheap, necessary tests in a handful of positive directions.
# Omitting a direction increases the work but does not affect the result.
DIRECTIONS = ((1, 1), (5, 4), (4, 5), (3, 2), (2, 3), (11, 7), (7, 11))


def raw_counts(word):
    """Count the requested ordered pairs directly in a completed word."""
    return tuple(sum(word[i] == x and word[j] == y
                     for i, j in combinations(range(len(word)), 2))
                 for x, y in ("AB", "BC", "CA"))


def possible(positions):
    """Fast necessary test using only the leftmost gaps at each x.

    For a B inserted at a gap of the A,C word let x count earlier A's
    and y count later C's. Summing over the B's gives W_AB and W_BC.
    For p,q >= 0, the desired word would imply
        N * max_gap(p*x + q*y) >= (p+q) * TARGET.
    At a fixed x the largest y occurs just after the x-th A, or before
    the entire word for x = 0. An A at zero-based position t is preceded
    by t - (x-1) copies of C. This test discards whole subwords only.
    """
    heights = [N] + [N + i - t for i, t in enumerate(positions)]
    for p, q in DIRECTIONS:
        if max(p*x + q*y for x, y in enumerate(heights)) < K*(p+q):
            return False
    return True


def insertions(positions, exact):
    """Enumerate all feasible insertions into all 2N+1 gaps.

    The list of gap indices for indistinguishable B's is nondecreasing.
    Its first index may be chosen repeatedly, including at either end.
    Memoized subproblems share suffixes, never prefixes. At each step
    we bound a coordinate by the number of unused B's times its extreme
    over the remaining gaps. The same bound holds for linear combinations.
    """
    base = "".join("A" if t in positions else "C" for t in range(2*N))
    points = [(base[:i].count("A"), base[i:].count("C"))
              for i in range(len(base)+1)]
    suffix = [tuple(max(p*x+q*y for x, y in points[i:]) for p, q in DIRECTIONS)
              for i in range(len(points))]

    @lru_cache(maxsize=None)
    def solve(left, first, need_x, need_y):
        if not left:
            if (need_x == need_y == 0 if exact else max(need_x, need_y) <= 0):
                return ((),)
            return ()
        if need_x > left*N or need_y > left*points[first][1]:
            return ()
        if exact and (need_x < left*points[first][0] or need_y < 0):
            return ()
        for (p, q), bound in zip(DIRECTIONS, suffix[first]):
            if p*need_x + q*need_y > left*bound:
                return ()
        results = []
        for i in range(first, len(points)):
            x, y = points[i]
            for tail in solve(left-1, i, need_x-x, need_y-y):
                results.append((i,) + tail)
        return tuple(results)

    for indices in solve(N, 0, TARGET, TARGET):
        yield "".join("B"*indices.count(i) + ch for i, ch in enumerate(base)) + (
            "B"*indices.count(len(base)))


def search(exact):
    """First fix the binary word by choosing all zero-based A positions.

    The i-th A (i starting at 0) has N+i-position[i] copies of C after
    it. Summing gives W_AC, unchanged upon inserting B's. W_CA is its
    complement in N^2. The exact search requires all three wins to equal
    the target. The unrestricted search permits all weak inequalities.
    """
    offset = N*N + N*(N-1)//2
    total = retained = 0
    found = {}
    for pos in combinations(range(2*N), N):
        ac = offset - sum(pos)
        if ac > AREA or (exact and ac != AREA):
            continue
        total += 1
        if not possible(pos):
            continue
        retained += 1
        for w in insertions(pos, exact):
            assert all(w.count(x) == N for x in "ABC")
            wins = raw_counts(w)
            assert w not in found and wins[2] == N*N-ac
            assert min(wins) >= TARGET
            if exact:
                assert max(wins) == TARGET
            found[w] = wins
    relation = "=" if exact else "<="
    print(f"n={N}, k={K}, W_AC {relation} {AREA}, "
          f"all three wins {'=' if exact else '>='} {TARGET}")
    print(f"Binary subwords: {total:,}. Passed projection tests: {retained:,}.")
    print(f"Completed words: {len(found)}. Raw counts in AB, BC, CA order:")
    for word, counts in sorted(found.items()):
        print(word, counts)
    print()
    return total, found


def check_arithmetic():
    """Check all integer tuples through k=260 without assuming symmetry.

    For r=n-k >= k, s=r^2+kr-k^2 >= k^2 excludes admissibility. For
    each admissible (k,r), loop over all a,b,c and solve for the entire
    feasible integer interval in d. Both endpoints are included:
        d >= ceil((k*(b+c)-a*b-s)/(a+c)), d <= floor(b*c/a).
    The predicted endpoints are compared only after collecting all tuples.
    """
    count = original = 0
    print("Arithmetic check for 8 <= k <= 260")
    print("(n, k, s) -> all feasible (a, b, c, d), * marks 8s <= k")
    for k in range(8, 261):
        for r in range(1, k):
            n = k+r
            s = n*n - n*k - k*k
            if not (1 <= s < k-r):
                assert not (1 <= s and 8*s <= k)
                continue
            count += 1
            original += int(8*s <= k)
            solutions = []
            for a in range(1, k+1):
                for b in range(1, r+1):
                    for c in range(1, r+1):
                        lo = max(1, -((a*b+s-k*(b+c)) // (a+c)))
                        hi = min(k, b*c // a)
                        if lo <= hi:
                            for d in range(lo, hi+1):
                                assert a*d <= b*c and k*(b+c)-a*b-a*d-c*d <= s
                                solutions.append((a, b, c, d))
            print((n, k, s), "->", solutions, "*" if 8*s <= k else "-")
            assert solutions == [(k-r, r, r, k), (k, r, r, k-r)]
    print(f"Checked {count} admissible pairs, including {original} with 8s <= k.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so the checks are enabled.")
    exact_total, balanced = search(True)
    all_total, unrestricted = search(False)
    assert (exact_total, len(balanced)) == (130532, 6)
    assert (all_total, len(unrestricted)) == (1746437, 9)
    assert balanced == {w: v for w, v in unrestricted.items() if len(set(v)) == 1}
    assert max(map(min, unrestricted.values())) == TARGET
    check_arithmetic()
    print("All checks passed.")
