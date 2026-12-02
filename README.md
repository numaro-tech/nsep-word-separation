# Nondeterministic Word Separation (`nsep`)

Companion repository to *"An $O(n^{1/3}(\log n)^{2/3})$ Upper Bound and Exponential Asymmetry for Nondeterministic Word Separation"* (Vadim Borisov, Numaro.tech).

## Main Results

1. **Worst-case upper bound (Theorem 7):** $\operatorname{nsep}(w,x) \le (2.79 + o(1))\, n^{1/3}(\ln n)^{2/3}$ for all distinct $w, x \in \{0,1\}^n$ (improving on the deterministic bounds of Chase 2021 and Xu 2026 via an elementary two-loop CRT NFA and maximal periodic-run decomposition).
2. **Rare-factor / sparse-word bound (Theorem 4 & Corollary 3):** $\operatorname{nsep}(w,x) \le \ell + 1 + O(\min\{\sqrt{k}\ln n, \sqrt{n}\})$, and $\operatorname{nsep}(w,x) \le 2\lceil\sqrt{n}\rceil + 1$ in general.
3. **Exponential directional asymmetry (Theorem 8):** $2^{\lfloor q/8 \rfloor - 1} + 1 \le A(q) \le 2^q$ for all $q \ge 16$, resolving Nicol's open problem (`arXiv:2608.30928`) to $A(q) = 2^{\Theta(q)}$.
4. **Sharpening Nicol's replacement word (Proposition 15):** Reduces the length of Nicol's Lemma 9 universal replacement word from $N^{O(N)}$ to $O(N \log^3 N)$, with explicit constant $c_0 = 3 + o(1)$ in Nicol's Theorem 7.

## Repository Layout

- `paper/main.tex`, `paper/main.pdf` — 16-page preprint.
- `lean/` — Pure Lean 4.8.0 formalization (2,758 lines, zero external dependencies, zero `sorry`):
  - `ShallitNsep/NFA.lean` — Boolean matrix monoid $B_n$, NFA semantics, matrix domination, homomorphism pullback.
  - `ShallitNsep/Theorem1_CRT.lean` — non-periodic separation, Bézout, primitivity, maximal periodic-run separation, two-loop CRT NFA, $2\lceil\sqrt{n}\rceil + 1$ bound.
  - `ShallitNsep/Theorem2_PairDomination.lean` — idempotent marker coordinates, poset-rank invariance, Pair-Domination Lemma in $B_N$.
  - `ShallitNsep/Theorem2_MinimalIdeal.lean` — existence form of the minimal-ideal group lemma in $B_N$, group exponent $\operatorname{lcm}(1,\dots,N)$, $(k+3)$-state NFA for $L_k$ (single-block correctness).
  - `CheckAxioms.lean` — verifies all 14 exported theorems depend only on Lean core axioms `[propext, Classical.choice, Quot.sound]`.
- `verify_nsep_algo.py`, `verify_thm1_exhaustive.py`, `verify_thm2_Aq.py` — Python tests of the explicit constructions on finite instances (see Section 6 of the paper for the exact scope).

## Reproduction

```bash
# 1. Machine-check all Lean 4 proofs and axioms (requires Lean 4.8.0)
cd lean && lake build && lake env lean CheckAxioms.lean

# 2. Run Python verifiers
cd ..
python3 verify_nsep_algo.py
python3 verify_thm1_exhaustive.py
python3 verify_thm2_Aq.py

# 3. Compile paper (requires tectonic or pdflatex)
cd paper && tectonic main.tex
```

## Contact

Vadim Borisov — Numaro.tech (`contact@numaro.tech`)
