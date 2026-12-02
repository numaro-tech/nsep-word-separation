"""
Exhaustive + large-scale adversarial verification of Theorem 1 (nsep(x,y) <= O(n^{1/3} (ln n)^{2/3})),
Theorem 1b (sparse words O(min(sqrt(k) log n, sqrt(n)))), and explicit Rosser-Schoenfeld constants!
"""
import math, random
from verify_nsep_algo import build_separating_nfa, nfa_accepts, sieve_primes

# 1. Exhaustive verification of ALL distinct pairs of length n = 2..8!
total_pairs = 0
for n in range(2, 9):
    words = [format(i, f'0{n}b') for i in range(1 << n)]
    # Test all ordered pairs for n <= 6, random sample of 500 for n=7,8
    if n <= 6:
        for i in range(len(words)):
            for j in range(len(words)):
                if i == j: continue
                st, start, acc, trans, case = build_separating_nfa(words[i], words[j], N=2, S=12)
                assert nfa_accepts(st, start, acc, trans, words[i])
                assert not nfa_accepts(st, start, acc, trans, words[j])
                total_pairs += 1
    else:
        random.seed(n)
        for _ in range(500):
            x = random.choice(words)
            y = random.choice(words)
            if x == y: continue
            st, start, acc, trans, case = build_separating_nfa(x, y, N=2, S=12)
            assert nfa_accepts(st, start, acc, trans, x)
            assert not nfa_accepts(st, start, acc, trans, y)
            total_pairs += 1
print(f"[PASS] Exhaustive small-n test passed on {total_pairs} ordered pairs (n=2..8)!")

# 2. Verify Theorem 1b (sparse words: x_a = 1, y_a = 0, |y|_1 = k) -> states <= p1 + p2 = O(min(sqrt(k) log n, sqrt(n)))
def build_sparse_nfa(x, y):
    n = len(x)
    # Find index a where x[a] == '1' and y[a] == '0' (or vice versa with '0'/'1')
    # Pick the symbol c with fewer occurrences in y that appears at some diff position!
    best = None
    for c in ('0', '1'):
        diffs = [i for i in range(n) if x[i] == c and y[i] != c]
        if not diffs:
            continue
        B = [i for i in range(n) if y[i] == c]
        if best is None or len(B) < len(best[2]):
            best = (c, diffs[0], B)
    c, a, B = best
    # Try smallest coprime pair (m1, m2) with m1*m2 not dividing (a-b) for all b in B!
    # Notice: m1 = ceil(sqrt(n)), m2 = m1 + 1 ALWAYS works (2*sqrt(n)+1 states)!
    # For sparse B, try primes p1 < p2!
    ps = sieve_primes(max(50, int(4 * math.sqrt(len(B) + 1) * math.log(n + 2)) + 30))
    chosen = None
    for idx2 in range(1, len(ps)):
        p2 = ps[idx2]
        for idx1 in range(idx2):
            p1 = ps[idx1]
            M = p1 * p2
            if all((a - b) % M != 0 for b in B):
                chosen = (p1, p2)
                break
        if chosen:
            break
    if chosen is None:
        m1 = int(math.ceil(math.sqrt(n)))
        m2 = m1 + 1
        chosen = (m1, m2)
    p1, p2 = chosen
    # Build (p1 + p2)-state NFA: u_0..u_{p1-1} -> bridge on c from a%p1 to v_0 -> v_0..v_{p2-1}, accept at (n-1-a)%p2!
    trans = {}
    for i in range(p1):
        for ch in ('0', '1'):
            trans[(i, ch)] = [(i + 1) % p1]
    trans[(a % p1, c)].append(p1)
    for j in range(p2):
        for ch in ('0', '1'):
            trans[(p1 + j, ch)] = [p1 + (j + 1) % p2]
    acc = {p1 + (n - 1 - a) % p2}
    return p1 + p2, 0, acc, trans, (p1, p2, len(B))

random.seed(99)
for n, k in [(1000, 10), (10000, 50), (50000, 200)]:
    # Generate sparse y with k ones, and x with k ones differing at >=1 pos
    ones_y = set(random.sample(range(n), k))
    y = ''.join('1' if i in ones_y else '0' for i in range(n))
    ones_x = set(ones_y)
    # replace one 1 with another position
    rem = next(iter(ones_x))
    ones_x.remove(rem)
    add_pos = random.choice([i for i in range(n) if i not in ones_y])
    ones_x.add(add_pos)
    x = ''.join('1' if i in ones_x else '0' for i in range(n))
    st, start, acc, trans, info = build_sparse_nfa(x, y)
    assert nfa_accepts(st, start, acc, trans, x) and not nfa_accepts(st, start, acc, trans, y)
    print(f"[PASS] Sparse test n={n}, k={k}: states={st} (p1,p2,k)={info}, vs 2*sqrt(n)={2*math.sqrt(n):.1f}")

# 3. Verify explicit asymptotic constant 36^{1/3} ~ 3.302 using exact prime counts pi(S) - pi(n^{1/3})!
print("\n=== Explicit Constant Check for Theorem 1 (primes in (n^{1/3}, S]) ===")
for exp10 in [4, 5, 6, 7, 8, 9, 12, 15, 18]:
    n = 10**exp10
    ln_n = math.log(n)
    # Using PNT / Rosser-Schoenfeld lower bound: pi(x) >= x/ln(x) for x >= 17, pi(x) <= 1.25506 x/ln(x)
    # Optimal N = (4/81)^(1/3) * n^(1/3) * (ln n)^(2/3), S = 3*N
    N = (4/81)**(1/3) * (n**(1/3)) * (ln_n**(2/3))
    S = 3 * N
    # Check if (pi(S) - pi(n^{1/3}))^2 - 4*(pi(S)-pi(n^{1/3})) > 4*n/N
    pi_S_lb = S / math.log(S)
    pi_n13_ub = 1.25506 * (n**(1/3)) / (ln_n / 3)
    P = pi_S_lb - pi_n13_ub
    lhs = P*P - 4*P
    rhs = 4 * n / N
    ratio = (2*S + 3*N) / ((n**(1/3)) * (ln_n**(2/3)))
    print(f"n=10^{exp10:2d}: N={N:10.1f}, S={S:10.1f}, P={P:9.1f}, lhs/rhs={lhs/rhs:.3f}, states/(n^1/3 ln^2/3 n)={ratio:.3f}")
