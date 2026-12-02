import math, random

def sieve_primes(limit):
    if limit < 2:
        return []
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            is_p[i*i:limit+1:i] = bytearray(len(range(i*i, limit+1, i)))
    return [i for i, v in enumerate(is_p) if v]

def min_period_lt(w, N):
    # Return smallest period p < N of w, or None if no period < N
    L = len(w)
    for p in range(1, min(N, L)):
        ok = True
        for i in range(L - p):
            if w[i] != w[i + p]:
                ok = False
                break
        if ok:
            return p
    return None

def nfa_accepts(num_states, start, accepts, trans, word):
    # trans: dict (state, char) -> list of next states
    cur = {start}
    for ch in word:
        nxt = set()
        for s in cur:
            for ns in trans.get((s, ch), ()):
                nxt.add(ns)
        cur = nxt
        if not cur:
            return False
    return bool(cur & accepts)

def build_separating_nfa(x, y, N=None, S=None):
    """
    Construct an NFA (num_states, start, accepts, trans) that ACCEPTS x and REJECTS y
    using the exact 2-loop CRT / maximal-periodic-run construction.
    Returns (num_states, start, accepts, trans, case_label).
    """
    assert len(x) == len(y) and x != y
    n = len(x)
    if N is None:
        N = max(2, int(math.ceil((n**(1/3)) * (max(2.0, math.log(n))**(2/3)))))
    if S is None:
        S = max(4 * N, 2 * int(math.ceil(n**(1/3))) + 10, 30)

    # First differing index
    k = 0
    while x[k] == y[k]:
        k += 1

    # Case 0: k < 2N
    if k < 2 * N:
        # States 0..k+1, start=0, accept={k+1}
        trans = {}
        for i in range(k + 1):
            trans[(i, x[i])] = [i + 1]
        trans[(k + 1, '0')] = [k + 1]
        trans[(k + 1, '1')] = [k + 1]
        return (k + 2, 0, {k + 1}, trans, "Case0")

    w = x[k - 2*N + 1 : k + 1]
    assert len(w) == 2 * N
    p = min_period_lt(w, N)

    # Case 1: w has no period < N
    if p is None:
        a = k - 2*N + 1
        # Find all occurrences of w in y
        B = []
        pos = y.find(w, 0)
        while pos != -1:
            B.append(pos)
            pos = y.find(w, pos + 1)
        assert a not in B
        # Verify N-separation of B
        for i in range(len(B) - 1):
            assert B[i+1] - B[i] >= N, f"Not N-separated: {B[i]}, {B[i+1]}, N={N}"

        # Find primes p1 != p2 in (S/2, S] (grow S if tiny n)
        cur_S = S
        chosen = None
        while chosen is None:
            ps = [q for q in sieve_primes(cur_S) if q > cur_S // 2]
            for i in range(len(ps)):
                for j in range(i + 1, len(ps)):
                    p1, p2 = ps[i], ps[j]
                    M = p1 * p2
                    if all((a - b) % M != 0 for b in B):
                        chosen = (p1, p2)
                        break
                if chosen:
                    break
            if chosen is None:
                cur_S *= 2
        p1, p2 = chosen
        # Build 2-loop CRT NFA:
        # u_0..u_{p1-1}: 0..p1-1
        # c_1..c_{2N-1}: p1 .. p1 + 2N - 2
        # v_0..v_{p2-1}: p1 + 2N - 1 .. p1 + 2N - 1 + p2 - 1
        num_states = p1 + (2*N - 1) + p2
        c_off = p1
        v_off = p1 + 2*N - 1
        trans = {}
        for i in range(p1):
            for ch in ('0', '1'):
                trans[(i, ch)] = [(i + 1) % p1]
        # Bridge on w[0] from a % p1 to c_1 (if 2N >= 2, always true since N>=2)
        trans[(a % p1, w[0])].append(c_off)
        for t in range(1, 2*N - 1):
            trans[(c_off + t - 1, w[t])] = [c_off + t]
        trans[(c_off + 2*N - 2, w[2*N - 1])] = [v_off]
        for j in range(p2):
            for ch in ('0', '1'):
                trans[(v_off + j, ch)] = [v_off + (j + 1) % p2]
        acc = {v_off + (n - a - 2*N) % p2}
        return (num_states, 0, acc, trans, f"Case1(p1={p1},p2={p2})")

    # Case 2: w has minimal period p < N
    L = k - 2*N + 1
    while L > 0 and x[L - 1] == x[L - 1 + p]:
        L -= 1
    R = k
    while R + 1 < n and x[R + 1] == x[R + 1 - p]:
        R += 1
    u = x[L : L + p]
    assert R - L + 1 >= 2*N
    for i in range(L, R + 1):
        assert x[i] == u[(i - L) % p]

    # Subcase 2a: L == 0 and R == n - 1
    if L == 0 and R == n - 1:
        trans = {}
        for j in range(p):
            trans[(j, u[j])] = [(j + 1) % p]
        return (p, 0, set(range(p)), trans, f"Case2a(p={p})")

    # Subcase 2b: L == 0 and R < n - 1
    if L == 0 and R < n - 1:
        # Find smallest prime p2 not dividing (R + 1 - k)
        diff = R + 1 - k
        assert diff > 0
        p2 = 2
        for q in sieve_primes(max(100, 4 * int(math.log(n + 2)) + 20)):
            if diff % q != 0:
                p2 = q
                break
        # States: d_0..d_{p-1} (0..p-1), b_0..b_{p2-1} (p..p+p2-1)
        trans = {}
        for j in range(p):
            trans[(j, u[j])] = [(j + 1) % p]
            # mismatch jump! Wait: jump from ANY j on 1-u[j] to b_0
            mismatch = '1' if u[j] == '0' else '0'
            trans[(j, mismatch)] = [p]
        for j in range(p2):
            for ch in ('0', '1'):
                trans[(p + j, ch)] = [p + (j + 1) % p2]
        acc = {p + (n - R - 2) % p2}
        return (p + p2, 0, acc, trans, f"Case2b(p={p},p2={p2})")

    # Subcase 2c: L > 0 and R == n - 1
    if L > 0 and R == n - 1:
        # Find L_y = smallest index such that y[L_y..n-1] matches aligned u^inf ending at R=n-1
        L_y = n
        while L_y > 0 and y[L_y - 1] == u[(L_y - 1 - L) % p]:
            L_y -= 1
        assert L_y > k >= L
        diff = L_y - L
        p1 = 2
        for q in sieve_primes(max(100, 4 * int(math.log(n + 2)) + 20)):
            if diff % q != 0:
                p1 = q
                break
        # Prefix loop a_0..a_{p1-1}, mismatch jump from (L-1)%p1 on 1-u[p-1] to d_0,
        # d-cycle d_0..d_{p-1} matching u, accept at d_{(n-L)%p}
        trans = {}
        for i in range(p1):
            for ch in ('0', '1'):
                trans[(i, ch)] = [(i + 1) % p1]
        mismatch = '1' if u[p - 1] == '0' else '0'
        assert x[L - 1] == mismatch
        trans[((L - 1) % p1, mismatch)].append(p1)
        for j in range(p):
            trans[(p1 + j, u[j])] = [p1 + (j + 1) % p]
        acc = {p1 + (n - L) % p}
        return (p1 + p, 0, acc, trans, f"Case2c(p={p},p1={p1})")

    # Subcase 2d: L > 0 and R < n - 1
    # Find all maximal aligned u^inf runs [L', R'] in y of length >= 2N
    left_mis = '1' if u[p - 1] == '0' else '0'
    assert x[L - 1] == left_mis
    end_phase = (R - L + 1) % p
    right_mis = '1' if u[end_phase] == '0' else '0'
    assert x[R + 1] == right_mis

    # Find all positions L' in y where y[L'-1]==left_mis and y[L'..L'+2N-1]==x[L..L+2N-1]
    pref2N = x[L : L + 2*N]
    runs_y = []
    pos = y.find(pref2N, 1)
    while pos != -1:
        if y[pos - 1] == left_mis:
            # extend right to first mismatch with u^inf
            r = pos + 2*N - 1
            while r + 1 < n and y[r + 1] == u[(r + 1 - pos) % p]:
                r += 1
            if r + 1 < n and (r + 1 - pos) % p == end_phase:
                # y[r+1] is automatically right_mis since it mismatched u[end_phase]
                assert y[r + 1] == right_mis
                runs_y.append((pos, r))
        pos = y.find(pref2N, pos + 1)

    # Verify N-separation of runs_y and (L, R) not in runs_y
    assert (L, R) not in runs_y
    for i in range(len(runs_y) - 1):
        assert runs_y[i+1][0] - runs_y[i][0] >= N
        assert runs_y[i+1][1] > runs_y[i][1]

    cur_S = S
    chosen = None
    while chosen is None:
        ps = [q for q in sieve_primes(cur_S) if q > cur_S // 2]
        for p1 in ps:
            for p2 in ps:
                ok = True
                for Lp, Rp in runs_y:
                    if (Lp - L) % p1 == 0 and (Rp - R) % p2 == 0:
                        ok = False
                        break
                if ok:
                    chosen = (p1, p2)
                    break
            if chosen:
                break
        if chosen is None:
            cur_S *= 2
    p1, p2 = chosen

    # States:
    # a_0..a_{p1-1}: 0..p1-1
    # c_0..c_{2N-1}: p1 .. p1 + 2N - 1
    # d_0..d_{p-1}:  p1 + 2N .. p1 + 2N + p - 1
    # b_0..b_{p2-1}: p1 + 2N + p .. p1 + 2N + p + p2 - 1
    c_off = p1
    d_off = p1 + 2*N
    b_off = p1 + 2*N + p
    num_states = p1 + 2*N + p + p2
    trans = {}
    for i in range(p1):
        for ch in ('0', '1'):
            trans[(i, ch)] = [(i + 1) % p1]
    trans[((L - 1) % p1, left_mis)].append(c_off)
    for t in range(2*N - 1):
        trans[(c_off + t, u[t % p])] = [c_off + t + 1]
    trans[(c_off + 2*N - 1, u[(2*N - 1) % p])] = [d_off + (2*N) % p]
    for j in range(p):
        trans[(d_off + j, u[j])] = [d_off + (j + 1) % p]
    trans[(d_off + end_phase, right_mis)] = [b_off]
    for j in range(p2):
        for ch in ('0', '1'):
            trans[(b_off + j, ch)] = [b_off + (j + 1) % p2]
    acc = {b_off + (n - R - 2) % p2}
    return (num_states, 0, acc, trans, f"Case2d(p={p},p1={p1},p2={p2},runs={len(runs_y)})")

# Stress test across all cases!
random.seed(42)
counts = {}
def check_pair(x, y, label="", N=None, S=None):
    st, start, acc, trans, case = build_separating_nfa(x, y, N=N, S=S)
    ax = nfa_accepts(st, start, acc, trans, x)
    ay = nfa_accepts(st, start, acc, trans, y)
    assert ax and not ay, f"FAILED {label} ({case}): ax={ax}, ay={ay}"
    ck = case.split("(")[0]
    counts[ck] = counts.get(ck, 0) + 1
    return st, case

# 1. Exhaustive random & adversarial tests at n=40..500
for n in [40, 100, 300]:
    # Random pairs agreeing on prefix
    for _ in range(50):
        x = ''.join(random.choice('01') for _ in range(n))
        pos = random.randint(0, n - 1)
        y = x[:pos] + ('1' if x[pos] == '0' else '0') + x[pos+1:]
        check_pair(x, y, "single-flip")
        check_pair(y, x, "single-flip-rev")

    # Adversarial periodic Case 2a, 2b, 2c, 2d!
    for p in [1, 2, 3, 5, 7]:
        u = ''.join(random.choice('01') for _ in range(p))
        if len(set(u)) == 1 and p > 1:
            u = '0' * (p - 1) + '1'
        base = (u * (n // p + 2))[:n]
        # Case 2a: x fully periodic, y flips one bit late
        pos = n // 2
        y = base[:pos] + ('1' if base[pos] == '0' else '0') + base[pos+1:]
        check_pair(base, y, "2a")
        check_pair(y, base, "2a-rev")

        # Case 2b: x periodic on [0..R], broken at R+1; y flips inside [2N..R]
        R = int(0.8 * n)
        x2b = base[:R+1] + ('1' if base[R+1] == '0' else '0') + base[R+2:]
        pos = int(0.6 * n)
        y2b = x2b[:pos] + ('1' if x2b[pos] == '0' else '0') + x2b[pos+1:]
        check_pair(x2b, y2b, "2b")
        check_pair(y2b, x2b, "2b-rev")

        # Case 2c: x periodic on [L..n-1], broken at L-1; y flips inside [L+2N..n-1]
        L = int(0.2 * n)
        x2c = base[:L-1] + ('1' if base[L-1] == '0' else '0') + base[L:]
        pos = int(0.7 * n)
        y2c = x2c[:pos] + ('1' if x2c[pos] == '0' else '0') + x2c[pos+1:]
        check_pair(x2c, y2c, "2c")
        check_pair(y2c, x2c, "2c-rev")

        # Case 2d: MANY periodic runs of length >= 2N in both x and y!
        # Construct x and y with multiple disjoint u^inf runs of length 25 separated by breaks
        seg_len = max(25, n // 6)
        x2d = list(base)
        for bpos in range(seg_len, n - 5, seg_len):
            x2d[bpos] = '1' if x2d[bpos] == '0' else '0'
        x2d = ''.join(x2d)
        # Flip inside the 3rd run
        pos = min(n - 2, 2 * seg_len + seg_len // 2)
        y2d = x2d[:pos] + ('1' if x2d[pos] == '0' else '0') + x2d[pos+1:]
        check_pair(x2d, y2d, "2d-multi", N=5, S=20)
        check_pair(y2d, x2d, "2d-multi-rev", N=5, S=20)

# 2. Test exact boundary m = R - L + 1 == 2N in Case 2d!
N_test = 6
u = "01101" # p = 5
# x = "1" * 10 + (left mismatch of u[4]='1' is '0') + (u repeated len 12) + (right mismatch of u[12%5=2]='1' is '0') + "1"*10
L = 11
R = L + 2*N_test - 1 # length 12 == 2N
run = (u * 5)[:2*N_test]
x_edge = "1"*10 + "0" + run + "0" + "1"*10
# y agrees on first 11+11=22 chars, differs at R (index 22)! Wait: k = R >= 2N = 12!
y_edge = x_edge[:R] + ('1' if x_edge[R] == '0' else '0') + x_edge[R+1:]
st, case = check_pair(x_edge, y_edge, "2d-exact-2N", N=N_test, S=24)
print("Exact m=2N edge test passed:", st, case)

# 3. Also test y having a SECOND run starting at L (same L, shorter R'!) AND another run ending at R!
# Wait: y agrees with x up to k-1, so y has the SAME L and ends at k-1! If k-1 - L + 1 >= 2N, y HAS a valid run with L'=L!
N_test = 5
u = "010" # p = 3
run_x = (u * 20)[:35] # length 35
# left_mis = '1' (since u[2]='0'), end_phase = 35 % 3 = 2, right_mis = '1' (since u[2]='0')
# Wait: make y break at position L + 20 (so k - L = 20 >= 2N = 10, AND 20 % 3 == 2 == end_phase!!),
# so y ACTUALLY has a valid run (L, L+19) with the EXACT SAME L AND SAME end_phase!!
x_sameL = "0"*10 + "1" + run_x + "1" + "0"*20
k_pos = 11 + 20 # L=11, k=31 -> run in y is [11..30], len 20 >= 10, end_phase = 20%3 = 2 == 35%3!
y_sameL = x_sameL[:k_pos] + ('1' if x_sameL[k_pos] == '0' else '0') + x_sameL[k_pos+1:]
st, case = check_pair(x_sameL, y_sameL, "2d-sameL-samePhase", N=N_test, S=24)
print("Same-L same-phase edge test passed:", st, case)

# 4. Test LARGE n = 50000 to verify state count scaling!
n_big = 50000
x_big = ''.join(random.choice('01') for _ in range(n_big))
# Make y_big share lots of factors with x_big (e.g. copy x_big with 100 random flips in second half)
y_list = list(x_big)
for _ in range(100):
    idx = random.randint(n_big // 2, n_big - 1)
    y_list[idx] = '1' if y_list[idx] == '0' else '0'
y_big = ''.join(y_list)
st_big, case_big = check_pair(x_big, y_big, "big-50k")
print(f"n={n_big}: states={st_big}, n^(1/3)*(ln n)^(2/3)={n_big**(1/3)*math.log(n_big)**(2/3):.1f}, case={case_big}")

print("ALL TESTS PASSED! Case breakdown:", counts)
