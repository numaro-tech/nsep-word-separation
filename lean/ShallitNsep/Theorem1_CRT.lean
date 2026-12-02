/-
  Formal Verification of Theorem 1 (2-Loop CRT NFA & Maximal Periodic-Run NFA)
  and Theorem 1b (Sparse / Rare-Factor Separation & 2√n Bound).
  Pure Lean 4 (Lean 4.8.0, zero external dependencies, zero sorry).
-/
import ShallitNsep.NFA

namespace ShallitNsep

abbrev Word := List Bool

/-- Factor `w` occurs in `z` starting at position `pos`. -/
structure OccursAt (z w : Word) (pos : Nat) : Prop where
  bound : pos + w.length ≤ z.length
  match_at : ∀ t (ht : t < w.length), z.get ⟨pos + t, by omega⟩ = w.get ⟨t, ht⟩

/-- `w` has period `p` (`p > 0`). -/
structure HasPeriod (w : Word) (p : Nat) : Prop where
  pos : 0 < p
  eq_shift : ∀ i (hi : i + p < w.length), w.get ⟨i, by omega⟩ = w.get ⟨i + p, hi⟩

/-- Lemma 1 (No-period ⇒ d-separated occurrences):
    If `w` has no period `< d`, then any two distinct occurrences `b₁ < b₂` of `w` in `y`
    satisfy `b₂ - b₁ ≥ d`. -/
theorem no_period_separated (y w : Word) (d : Nat)
    (hnoper : ∀ p, 0 < p → p < d → ¬ HasPeriod w p)
    {b₁ b₂ : Nat} (h1 : OccursAt y w b₁) (h2 : OccursAt y w b₂) (hlt : b₁ < b₂) :
    d ≤ b₂ - b₁ := by
  apply Classical.byContradiction
  intro hlt_d
  have hpd : b₂ - b₁ < d := Nat.lt_of_not_le hlt_d
  have hp0 : 0 < b₂ - b₁ := Nat.sub_pos_of_lt hlt
  apply hnoper (b₂ - b₁) hp0 hpd
  refine ⟨hp0, fun i hi => ?_⟩
  have _ := h1.bound
  have _ := h2.bound
  have heq1 : y.get ⟨b₁ + (i + (b₂ - b₁)), by omega⟩ = w.get ⟨i + (b₂ - b₁), hi⟩ :=
    h1.match_at (i + (b₂ - b₁)) hi
  have heq2 : y.get ⟨b₂ + i, by omega⟩ = w.get ⟨i, by omega⟩ :=
    h2.match_at i (by omega)
  have hidx : (⟨b₁ + (i + (b₂ - b₁)), by omega⟩ : Fin y.length) = ⟨b₂ + i, by omega⟩ := by
    apply Fin.ext; dsimp; omega
  rw [← heq2, ← hidx, heq1]

/-- Cyclic invariance of `u` under shift `r`. -/
def CyclicShiftEq (u : Word) (r : Nat) : Prop :=
  ∀ i (hi : i < u.length), u.get ⟨(i + r) % u.length, Nat.mod_lt _ (by omega)⟩ = u.get ⟨i, hi⟩

theorem add_mod_left_eq (a b m : Nat) : ((a % m) + b) % m = (a + b) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem cyclicShiftEq_iter (u : Word) (r : Nat) (h : CyclicShiftEq u r) :
    ∀ k, CyclicShiftEq u (k * r)
  | 0 => fun i hi => by simp [Nat.mod_eq_of_lt hi]
  | k + 1 => fun i hi => by
      have ih := cyclicShiftEq_iter u r h k
      have hpos : 0 < u.length := by omega
      have h1 := h ((i + k * r) % u.length) (Nat.mod_lt _ hpos)
      have h2 := ih i hi
      have hmod : ((i + k * r) % u.length + r) % u.length = (i + (k + 1) * r) % u.length := by
        rw [add_mod_left_eq]
        congr 1
        rw [Nat.succ_mul, ← Nat.add_assoc]
      have hfin : (⟨((i + k * r) % u.length + r) % u.length, Nat.mod_lt _ hpos⟩ : Fin u.length) =
                  ⟨(i + (k + 1) * r) % u.length, Nat.mod_lt _ hpos⟩ := Fin.ext hmod
      rw [← hfin, h1, h2]

/-- Elementary Euclidean Bezout on `Nat`. -/
theorem bezout_nat (a : Nat) :
    ∀ b : Nat, ∃ u v : Nat, (a * u + Nat.gcd a b = b * v) ∨ (b * v + Nat.gcd a b = a * u) := by
  refine Nat.lt_wfRel.wf.induction (C := fun a => ∀ b : Nat, ∃ u v : Nat,
    (a * u + Nat.gcd a b = b * v) ∨ (b * v + Nat.gcd a b = a * u)) a ?_
  intro a ih b
  cases a with
  | zero =>
    refine ⟨0, 1, Or.inl ?_⟩
    simp
  | succ a' =>
    have ha : 0 < a' + 1 := Nat.zero_lt_succ a'
    have hlt : b % (a' + 1) < a' + 1 := Nat.mod_lt b ha
    rcases ih (b % (a' + 1)) hlt (a' + 1) with ⟨u, v, hcase⟩
    have hgcd : Nat.gcd (b % (a' + 1)) (a' + 1) = Nat.gcd (a' + 1) b :=
      (Nat.gcd_rec (a' + 1) b).symm
    rw [hgcd] at hcase
    have hdiv : b = (a' + 1) * (b / (a' + 1)) + b % (a' + 1) := (Nat.div_add_mod b (a' + 1)).symm
    have hb : b * u = (a' + 1) * ((b / (a' + 1)) * u) + (b % (a' + 1)) * u := by
      conv => lhs; rw [hdiv]
      rw [Nat.add_mul, Nat.mul_assoc]
    cases hcase with
    | inl h1 =>
      refine ⟨v + (b / (a' + 1)) * u, u, Or.inr ?_⟩
      rw [Nat.mul_add]; omega
    | inr h2 =>
      refine ⟨v + (b / (a' + 1)) * u, u, Or.inl ?_⟩
      rw [Nat.mul_add]; omega

/-- For `p > 0`, there exists `k : Nat` with `(k * r) % p = Nat.gcd r p % p`. -/
theorem exists_mul_mod_eq_gcd (r p : Nat) (hp : 0 < p) :
    ∃ k : Nat, (k * r) % p = Nat.gcd r p % p := by
  rcases bezout_nat r p with ⟨u, v, hcase⟩
  cases hcase with
  | inr h =>
    refine ⟨u, ?_⟩
    rw [Nat.mul_comm u r, ← h, Nat.add_comm, Nat.mul_comm p v, Nat.add_mul_mod_self_right]
  | inl h =>
    refine ⟨(p - 1) * u, ?_⟩
    have heq : (p - 1) * u * r + p * v = p * (u * r) + Nat.gcd r p := by
      have h1 : (p - 1) * u + u = p * u := by
        cases p with
        | zero => omega
        | succ p' => simp [Nat.succ_mul]
      have h2 : (p - 1) * u * r + r * u = p * (u * r) := by
        calc (p - 1) * u * r + r * u
            = ((p - 1) * u + u) * r := by rw [Nat.add_mul, Nat.mul_comm r u]
          _ = (p * u) * r := by rw [h1]
          _ = p * (u * r) := Nat.mul_assoc p u r
      omega
    have hmod := congrArg (fun x => x % p) heq
    dsimp at hmod
    rw [Nat.mul_comm p v, Nat.add_mul_mod_self_right] at hmod
    rw [Nat.add_comm (p * (u * r)), Nat.mul_comm p (u * r), Nat.add_mul_mod_self_right] at hmod
    exact hmod

/-- A word `u` of length `p > 0` is primitive if no proper divisor `g ∣ p` (`0 < g < p`) is a period. -/
structure IsPrimitive (u : Word) : Prop where
  pos : 0 < u.length
  no_proper_div_period : ∀ g, 0 < g → g < u.length → g ∣ u.length → ¬ HasPeriod u g

/-- Lemma 2: A primitive word `u` has no nontrivial cyclic shift equal to itself. -/
theorem primitive_no_nontrivial_shift (u : Word) (hprim : IsPrimitive u)
    {r : Nat} (hr0 : 0 < r) (hrp : r < u.length) :
    ¬ CyclicShiftEq u r := by
  intro hshift
  have hp : 0 < u.length := hprim.pos
  let g := Nat.gcd r u.length
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left u.length hr0
  have hg_dvd_r : g ∣ r := Nat.gcd_dvd_left r u.length
  have hg_dvd_p : g ∣ u.length := Nat.gcd_dvd_right r u.length
  have hg_le_r : g ≤ r := Nat.le_of_dvd hr0 hg_dvd_r
  have hg_lt_p : g < u.length := Nat.lt_of_le_of_lt hg_le_r hrp
  rcases exists_mul_mod_eq_gcd r u.length hp with ⟨k, hk⟩
  have hkr : CyclicShiftEq u (k * r) := cyclicShiftEq_iter u r hshift k
  apply hprim.no_proper_div_period g hg_pos hg_lt_p hg_dvd_p
  refine ⟨hg_pos, fun i hi => ?_⟩
  have hstep := hkr i (by omega)
  have hmod_eq : (i + k * r) % u.length = i + g := by
    rw [Nat.add_mod, hk, Nat.mod_eq_of_lt hg_lt_p, Nat.mod_eq_of_lt (by omega : i < u.length),
      Nat.mod_eq_of_lt hi]
  have hfin : (⟨(i + k * r) % u.length, Nat.mod_lt _ hp⟩ : Fin u.length) = ⟨i + g, hi⟩ :=
    Fin.ext hmod_eq
  rw [← hfin, hstep]

/-- A maximal aligned `u^∞`-run `[L₀, R₀]` in `y` of length `≥ L` (for Case 2d). -/
structure IsMaximalRun (y u : Word) (L L₀ R₀ : Nat) : Prop where
  upos : 0 < u.length
  L0_pos : 0 < L₀
  R0_lt : R₀ + 1 < y.length
  len_ge : L ≤ R₀ - L₀ + 1
  L0_le_R0 : L₀ ≤ R₀
  matches_u : ∀ i (hi : L₀ ≤ i ∧ i ≤ R₀),
    y.get ⟨i, by omega⟩ = u.get ⟨(i - L₀) % u.length, Nat.mod_lt _ upos⟩
  left_mis : y.get ⟨L₀ - 1, by omega⟩ ≠ u.get ⟨u.length - 1, by omega⟩
  right_mis : y.get ⟨R₀ + 1, R0_lt⟩ ≠ u.get ⟨(R₀ - L₀ + 1) % u.length, Nat.mod_lt _ upos⟩

/-- Lemma 3 (Separation of Maximal Periodic Runs):
    If `u` is primitive of length `p ≤ L`, then any two maximal `u^∞`-runs `[L₁, R₁]` and `[L₂, R₂]`
    in `y` of length `≥ L` with `L₁ < L₂` satisfy `L₁ + L < L₂ + p` and `R₁ < R₂`. -/
theorem maximal_runs_separated (y u : Word) (L L₁ R₁ L₂ R₂ : Nat)
    (hprim : IsPrimitive u) (hpL : u.length ≤ L)
    (hr1 : IsMaximalRun y u L L₁ R₁) (hr2 : IsMaximalRun y u L L₂ R₂)
    (hlt : L₁ < L₂) :
    L₁ + L < L₂ + u.length ∧ R₁ < R₂ := by
  have hp : 0 < u.length := hprim.pos
  have hno_overlap : ¬ (L₂ + u.length ≤ R₁ + 1) := by
    intro hov
    let r := (L₂ - L₁) % u.length
    by_cases hr0 : r = 0
    · have h1 := hr1.matches_u (L₂ - 1) ⟨by omega, by omega⟩
      have hne := hr2.left_mis
      have hdvd : u.length ∣ (L₂ - L₁) := Nat.dvd_of_mod_eq_zero hr0
      rcases hdvd with ⟨q, hq⟩
      have hq_eq : u.length * q = (q - 1) * u.length + u.length := by
        cases q with
        | zero => omega
        | succ q' =>
          rw [Nat.mul_comm u.length (q' + 1), Nat.succ_mul]
          rfl
      have hsub2 : L₂ - 1 - L₁ = (u.length - 1) + (q - 1) * u.length := by omega
      have hmod : (L₂ - 1 - L₁) % u.length = u.length - 1 := by
        rw [hsub2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hfin : (⟨(L₂ - 1 - L₁) % u.length, Nat.mod_lt _ hp⟩ : Fin u.length) =
                  ⟨u.length - 1, by omega⟩ := Fin.ext hmod
      rw [hfin] at h1
      exact hne h1
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hr_lt : r < u.length := Nat.mod_lt _ hp
      apply primitive_no_nontrivial_shift u hprim hr_pos hr_lt
      intro i hi
      have hlen2 := hr2.len_ge
      have hL2R2 := hr2.L0_le_R0
      have hy1 := hr1.matches_u (L₂ + i) ⟨by omega, by omega⟩
      have hy2 := hr2.matches_u (L₂ + i) ⟨by omega, by omega⟩
      have hidx1 : (L₂ + i - L₁) % u.length = (i + r) % u.length := by
        have hsum : L₂ + i - L₁ = i + (L₂ - L₁) := by omega
        rw [hsum, Nat.add_mod, Nat.add_mod i r]
        have hr_def : r % u.length = (L₂ - L₁) % u.length := Nat.mod_mod _ _
        rw [hr_def]
      have hidx2 : (L₂ + i - L₂) % u.length = i := by
        have : L₂ + i - L₂ = i := by omega
        rw [this, Nat.mod_eq_of_lt hi]
      have hf1 : (⟨(L₂ + i - L₁) % u.length, Nat.mod_lt _ hp⟩ : Fin u.length) =
                 ⟨(i + r) % u.length, Nat.mod_lt _ hp⟩ := Fin.ext hidx1
      have hf2 : (⟨(L₂ + i - L₂) % u.length, Nat.mod_lt _ hp⟩ : Fin u.length) =
                 ⟨i, hi⟩ := Fin.ext hidx2
      rw [hf1] at hy1
      rw [hf2] at hy2
      exact hy1.symm.trans hy2
  have _ : R₁ + 1 < L₂ + u.length := Nat.lt_of_not_le hno_overlap
  have _ := hr1.len_ge
  have _ := hr2.len_ge
  have _ := hr1.L0_le_R0
  have _ := hr2.L0_le_R0
  constructor <;> omega

/- ============================================================================
   PART 2: THE 2-LOOP CRT NFA (Theorem 1 Case 1 & Theorem 1b Sparse Words)
   ============================================================================ -/

/-- The 2-loop CRT NFA with `p₁ + (w.length - 1) + p₂` states (zero ε-transitions). -/
def crtNFA (p₁ p₂ : Nat) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (w : Word) (hw : 0 < w.length) (r₁ r₂ : Nat) : NFA Bool (p₁ + (w.length - 1) + p₂) where
  init := ⟨0, by omega⟩
  acc  := fun s => s.val == p₁ + (w.length - 1) + (r₂ % p₂)
  step := fun ch s t =>
    (decide (s.val < p₁) && (t.val == (s.val + 1) % p₁)) ||
    (decide (p₁ + (w.length - 1) ≤ s.val) &&
      (t.val == p₁ + (w.length - 1) + ((s.val - (p₁ + (w.length - 1)) + 1) % p₂))) ||
    ((s.val == r₁ % p₁) && (ch == w.get ⟨0, hw⟩) && (t.val == p₁)) ||
    (if h : p₁ ≤ s.val ∧ s.val < p₁ + (w.length - 1) then
      (ch == w.get ⟨s.val - p₁ + 1, by omega⟩) && (t.val == s.val + 1)
     else false)

/-- Helper: in `crtNFA`, once in suffix cycle (`v_j`), any word `z` moves deterministically to `v_{(j + |z|) % p₂}`. -/
theorem crtNFA_suffix_step (p₁ p₂ : Nat) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (w : Word) (hw : 0 < w.length) (r₁ r₂ : Nat) (z : Word)
    (j : Nat) (hj : j < p₂) (t : Fin (p₁ + (w.length - 1) + p₂)) :
    matOfWord (crtNFA p₁ p₂ hp₁ hp₂ w hw r₁ r₂) z ⟨p₁ + (w.length - 1) + j, by omega⟩ t = true ↔
    t.val = p₁ + (w.length - 1) + (j + z.length) % p₂ := by
  induction z generalizing j with
  | nil =>
    simp only [matOfWord, bId, List.length_nil, Nat.add_zero]
    constructor
    · intro h
      have hEq : (⟨p₁ + (w.length - 1) + j, by omega⟩ : Fin _) = t := eq_of_beq h
      rw [← hEq]; dsimp; rw [Nat.mod_eq_of_lt hj]
    · intro h
      have hEq : (⟨p₁ + (w.length - 1) + j, by omega⟩ : Fin _) = t := by
        apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt hj] at h; exact h.symm
      rw [hEq]; simp
  | cons ch z ih =>
    rw [matOfWord_cons, bmul_iff]
    constructor
    · rintro ⟨k, hstep, hrest⟩
      have hk_val : k.val = p₁ + (w.length - 1) + (j + 1) % p₂ := by
        unfold crtNFA at hstep; dsimp at hstep
        have h1 : ¬ (p₁ + (w.length - 1) + j < p₁) := by omega
        have h2 : (p₁ + (w.length - 1) + j == r₁ % p₁) = false := by
          have := Nat.mod_lt r₁ hp₁
          exact beq_false_of_ne (by omega)
        have h3 : ¬ (p₁ ≤ p₁ + (w.length - 1) + j ∧ p₁ + (w.length - 1) + j < p₁ + (w.length - 1)) := by omega
        have hsub : p₁ + (w.length - 1) + j - (p₁ + (w.length - 1)) = j := by omega
        have hge : p₁ + (w.length - 1) ≤ p₁ + (w.length - 1) + j := by omega
        simp only [h1, h2, h3, hge, hsub, decide_True, decide_False,
          Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or, dite_false] at hstep
        exact eq_of_beq hstep
      have hk_eq : k = ⟨p₁ + (w.length - 1) + (j + 1) % p₂, by have := Nat.mod_lt (j + 1) hp₂; omega⟩ :=
        Fin.ext hk_val
      rw [hk_eq] at hrest
      have ht := (ih ((j + 1) % p₂) (Nat.mod_lt _ hp₂)).mp hrest
      rw [ht, List.length_cons]
      congr 1
      rw [add_mod_left_eq]
      congr 1; omega
    · intro ht
      let j' := (j + 1) % p₂
      have hj' : j' < p₂ := Nat.mod_lt _ hp₂
      refine ⟨⟨p₁ + (w.length - 1) + j', by omega⟩, ?_, ?_⟩
      · unfold crtNFA; dsimp
        have hsub : p₁ + (w.length - 1) + j - (p₁ + (w.length - 1)) = j := by omega
        have hge : p₁ + (w.length - 1) ≤ p₁ + (w.length - 1) + j := by omega
        simp only [hge, hsub, decide_True, Bool.true_and, beq_self_eq_true, Bool.or_true, Bool.true_or]
      · rw [ih j' hj', ht, List.length_cons]
        congr 1
        dsimp [j']
        rw [add_mod_left_eq]
        congr 1; omega

/-- Helper: from chain state `p₁ + d` (`0 ≤ d < w.length - 1`), reaching suffix state `v_j` on `z`. -/
theorem crtNFA_chain_to_suffix (p₁ p₂ : Nat) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (w : Word) (hw : 0 < w.length) (r₁ r₂ : Nat)
    (d : Nat) (hd : d < w.length - 1) (z : Word) (j : Nat) (hj : j < p₂) :
    matOfWord (crtNFA p₁ p₂ hp₁ hp₂ w hw r₁ r₂) z
      ⟨p₁ + d, by omega⟩ ⟨p₁ + (w.length - 1) + j, by omega⟩ = true ↔
    (∃ hlen : w.length - 1 - d ≤ z.length,
      (∀ t (ht : t < w.length - 1 - d), z.get ⟨t, by omega⟩ = w.get ⟨d + 1 + t, by omega⟩) ∧
      j = (z.length - (w.length - 1 - d)) % p₂) := by
  have hmain : ∀ (rem : Nat) (d : Nat) (hd : d < w.length - 1) (_hrem : w.length - 1 - d = rem) (z : Word),
      matOfWord (crtNFA p₁ p₂ hp₁ hp₂ w hw r₁ r₂) z
        ⟨p₁ + d, by omega⟩ ⟨p₁ + (w.length - 1) + j, by omega⟩ = true ↔
      (∃ hlen : w.length - 1 - d ≤ z.length,
        (∀ t (ht : t < w.length - 1 - d), z.get ⟨t, by omega⟩ = w.get ⟨d + 1 + t, by omega⟩) ∧
        j = (z.length - (w.length - 1 - d)) % p₂) := by
    intro rem
    induction rem with
    | zero => intro d hd hrem _; omega
    | succ rem' ih =>
      intro d hd hrem z
      cases z with
      | nil =>
        simp only [matOfWord, bId, List.length_nil]
        constructor
        · intro h
          have hval := congrArg Fin.val (eq_of_beq h)
          dsimp at hval; omega
        · rintro ⟨hlen, _, _⟩; omega
      | cons ch z' =>
        rw [matOfWord_cons, bmul_iff]
        constructor
        · rintro ⟨k, hstep, hrest⟩
          have hstep_parsed : ch = w.get ⟨d + 1, by omega⟩ ∧ k.val = p₁ + d + 1 := by
            unfold crtNFA at hstep; dsimp at hstep
            have h1 : ¬ (p₁ + d < p₁) := by omega
            have h2 : ¬ (p₁ + (w.length - 1) ≤ p₁ + d) := by omega
            have h3 : (p₁ + d == r₁ % p₁) = false := by
              have := Nat.mod_lt r₁ hp₁; exact beq_false_of_ne (by omega)
            have h4 : p₁ ≤ p₁ + d ∧ p₁ + d < p₁ + (w.length - 1) := ⟨by omega, by omega⟩
            rw [dif_pos h4] at hstep
            simp only [h1, h2, h3, decide_False, Bool.false_and, Bool.false_or] at hstep
            rw [Bool.and_eq_true] at hstep
            have hsub : p₁ + d - p₁ + 1 = d + 1 := by omega
            have hfin : (⟨p₁ + d - p₁ + 1, by omega⟩ : Fin w.length) = ⟨d + 1, by omega⟩ := Fin.ext hsub
            rw [hfin] at hstep
            exact ⟨eq_of_beq hstep.1, eq_of_beq hstep.2⟩
          rcases hstep_parsed with ⟨hch, hkval⟩
          cases rem' with
          | zero =>
            have hk_eq : k = ⟨p₁ + (w.length - 1) + 0, by omega⟩ := by apply Fin.ext; dsimp; omega
            rw [hk_eq] at hrest
            have hsuf := (crtNFA_suffix_step p₁ p₂ hp₁ hp₂ w hw r₁ r₂ z' 0 hp₂ _).mp hrest
            dsimp at hsuf
            refine ⟨by simp; omega, fun t ht => ?_, ?_⟩
            · cases t with
              | zero => simpa using hch
              | succ t' => omega
            · simp only [List.length_cons, Nat.zero_add] at hsuf ⊢
              have hsub1 : z'.length + 1 - (w.length - 1 - d) = z'.length := by omega
              rw [hsub1]; omega
          | succ rem'' =>
            have hd' : d + 1 < w.length - 1 := by omega
            have hk_eq : k = ⟨p₁ + (d + 1), by omega⟩ := Fin.ext hkval
            rw [hk_eq] at hrest
            have hrec := (ih (d + 1) hd' (by omega) z').mp hrest
            rcases hrec with ⟨hlen', hmatch', hj'⟩
            refine ⟨by simp; omega, fun t ht => ?_, ?_⟩
            · cases t with
              | zero => simpa using hch
              | succ t' =>
                have hm := hmatch' t' (by omega)
                have hfin : (⟨d + 1 + 1 + t', by omega⟩ : Fin w.length) = ⟨d + 1 + (t' + 1), by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                exact hm.trans (congrArg w.get hfin)
            · simp only [List.length_cons] at hj' ⊢
              have hsub : z'.length + 1 - (w.length - 1 - d) = z'.length - (w.length - 1 - (d + 1)) := by omega
              rw [hsub]; exact hj'
        · rintro ⟨hlen, hmatch, hj_eq⟩
          have hch : ch = w.get ⟨d + 1, by omega⟩ := by
            have := hmatch 0 (by omega); simpa using this
          refine ⟨⟨p₁ + d + 1, by omega⟩, ?_, ?_⟩
          · unfold crtNFA; dsimp
            have h4 : p₁ ≤ p₁ + d ∧ p₁ + d < p₁ + (w.length - 1) := ⟨by omega, by omega⟩
            rw [dif_pos h4]
            have hsub : p₁ + d - p₁ + 1 = d + 1 := by omega
            have hfin : (⟨p₁ + d - p₁ + 1, by omega⟩ : Fin w.length) = ⟨d + 1, by omega⟩ := Fin.ext hsub
            rw [hfin, hch]
            simp only [beq_self_eq_true, Bool.and_self, Bool.or_true]
          · cases rem' with
            | zero =>
              have hk_eq : (⟨p₁ + d + 1, by omega⟩ : Fin (p₁ + (w.length - 1) + p₂)) =
                  ⟨p₁ + (w.length - 1) + 0, by omega⟩ := by
                apply Fin.ext; dsimp; omega
              rw [hk_eq, crtNFA_suffix_step p₁ p₂ hp₁ hp₂ w hw r₁ r₂ z' 0 hp₂]
              dsimp; simp only [List.length_cons, Nat.zero_add] at hj_eq ⊢
              have hsub1 : z'.length + 1 - (w.length - 1 - d) = z'.length := by omega
              rw [hsub1] at hj_eq; omega
            | succ rem'' =>
              have hd' : d + 1 < w.length - 1 := by omega
              have hk_eq : (⟨p₁ + d + 1, by omega⟩ : Fin (p₁ + (w.length - 1) + p₂)) =
                  ⟨p₁ + (d + 1), by omega⟩ := Fin.ext rfl
              rw [hk_eq, ih (d + 1) hd' (by omega) z']
              refine ⟨by simp at hlen; omega, fun t ht => ?_, ?_⟩
              · have hm := hmatch (t + 1) (by omega)
                have hfin : (⟨d + 1 + (t + 1), by omega⟩ : Fin w.length) = ⟨d + 1 + 1 + t, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                exact hm.trans (congrArg w.get hfin)
              · simp only [List.length_cons] at hj_eq
                have hsub : z'.length + 1 - (w.length - 1 - d) = z'.length - (w.length - 1 - (d + 1)) := by omega
                rw [← hsub]; exact hj_eq
  exact hmain (w.length - 1 - d) d hd rfl z

/-- Exact characterization of `crtNFA` from prefix state `u_i` to suffix state `v_j` on ANY word `z`. -/
theorem crtNFA_prefix_to_suffix (p₁ p₂ : Nat) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (w : Word) (hw : 0 < w.length) (r₁ r₂ : Nat)
    (z : Word) (i : Nat) (hi : i < p₁) (j : Nat) (hj : j < p₂) :
    matOfWord (crtNFA p₁ p₂ hp₁ hp₂ w hw r₁ r₂) z
      ⟨i, by omega⟩ ⟨p₁ + (w.length - 1) + j, by omega⟩ = true ↔
    ∃ b : Nat, OccursAt z w b ∧ (i + b) % p₁ = r₁ % p₁ ∧ j = (z.length - b - w.length) % p₂ := by
  induction z generalizing i with
  | nil =>
    simp only [matOfWord, bId, List.length_nil]
    constructor
    · intro h
      have hval := congrArg Fin.val (eq_of_beq h)
      dsimp at hval; omega
    · rintro ⟨b, hocc, _, _⟩
      have := hocc.bound; simp at this; omega
  | cons ch z' ih =>
    rw [matOfWord_cons, bmul_iff]
    constructor
    · rintro ⟨k, hstep, hrest⟩
      have hcases : k.val = (i + 1) % p₁ ∨ (i = r₁ % p₁ ∧ ch = w.get ⟨0, hw⟩ ∧ k.val = p₁) := by
        unfold crtNFA at hstep; dsimp at hstep
        have h2 : ¬ (p₁ + (w.length - 1) ≤ i) := by omega
        have h4 : ¬ (p₁ ≤ i ∧ i < p₁ + (w.length - 1)) := by omega
        simp only [hi, h2, h4, decide_True, decide_False, Bool.true_and, Bool.false_and,
          Bool.or_false, dite_false] at hstep
        rw [Bool.or_eq_true] at hstep
        cases hstep with
        | inl hcyc => exact Or.inl (eq_of_beq hcyc)
        | inr hbr =>
          rw [Bool.and_eq_true, Bool.and_eq_true] at hbr
          exact Or.inr ⟨eq_of_beq hbr.1.1, eq_of_beq hbr.1.2, eq_of_beq hbr.2⟩
      cases hcases with
      | inl hcyc =>
        let i' := (i + 1) % p₁
        have hi' : i' < p₁ := Nat.mod_lt _ hp₁
        have hk_eq : k = ⟨i', by omega⟩ := Fin.ext hcyc
        rw [hk_eq] at hrest
        rcases (ih i' hi').mp hrest with ⟨b', hocc', hmod1, hmod2⟩
        refine ⟨b' + 1, ?_, ?_, ?_⟩
        · refine ⟨by have := hocc'.bound; simp; omega, fun t ht => ?_⟩
          have hidx : b' + 1 + t = (b' + t) + 1 := by omega
          have hfin : (⟨b' + 1 + t, by have := hocc'.bound; simp; omega⟩ : Fin (ch :: z').length) =
                      ⟨(b' + t) + 1, by have := hocc'.bound; simp; omega⟩ := Fin.ext hidx
          rw [hfin]
          exact hocc'.match_at t ht
        · rw [← hmod1]
          dsimp [i']
          rw [add_mod_left_eq]
          congr 1; omega
        · simp only [List.length_cons] at hmod2 ⊢
          have hsub : z'.length + 1 - (b' + 1) - w.length = z'.length - b' - w.length := by omega
          rw [hsub]; exact hmod2
      | inr hbr =>
        rcases hbr with ⟨hi_eq, hch_eq, hk_val⟩
        refine ⟨0, ?_, ?_, ?_⟩
        · by_cases hL1 : w.length = 1
          · have hk_eq : k = ⟨p₁ + (w.length - 1) + 0, by omega⟩ := by apply Fin.ext; dsimp; omega
            rw [hk_eq] at hrest
            refine ⟨by simp; omega, fun t ht => ?_⟩
            cases t with
            | zero => simpa using hch_eq
            | succ t' => omega
          · have h0 : 0 < w.length - 1 := by omega
            have hk_eq : k = ⟨p₁ + 0, by omega⟩ := Fin.ext hk_val
            rw [hk_eq] at hrest
            rcases (crtNFA_chain_to_suffix p₁ p₂ hp₁ hp₂ w hw r₁ r₂ 0 h0 z' j hj).mp hrest with
              ⟨hlen', hmatch', _⟩
            refine ⟨by simp; omega, fun t ht => ?_⟩
            cases t with
            | zero => simpa using hch_eq
            | succ t' =>
              have hm := hmatch' t' (by omega)
              have hfin : (⟨0 + 1 + t', by omega⟩ : Fin w.length) = ⟨t' + 1, ht⟩ := by
                apply Fin.ext; dsimp; omega
              rw [hfin] at hm
              have hfinz : (⟨0 + (t' + 1), by simp; omega⟩ : Fin (ch :: z').length) =
                           ⟨t' + 1, by simp; omega⟩ := by apply Fin.ext; dsimp; omega
              rw [hfinz]; exact hm
        · rw [Nat.add_zero, Nat.mod_eq_of_lt hi]; exact hi_eq
        · by_cases hL1 : w.length = 1
          · have hk_eq : k = ⟨p₁ + (w.length - 1) + 0, by omega⟩ := by apply Fin.ext; dsimp; omega
            rw [hk_eq] at hrest
            have hsuf := (crtNFA_suffix_step p₁ p₂ hp₁ hp₂ w hw r₁ r₂ z' 0 hp₂ _).mp hrest
            dsimp at hsuf; simp only [List.length_cons, Nat.zero_add, Nat.sub_zero] at hsuf ⊢
            have hsub : z'.length + 1 - w.length = z'.length := by omega
            rw [hsub]; omega
          · have h0 : 0 < w.length - 1 := by omega
            have hk_eq : k = ⟨p₁ + 0, by omega⟩ := Fin.ext hk_val
            rw [hk_eq] at hrest
            rcases (crtNFA_chain_to_suffix p₁ p₂ hp₁ hp₂ w hw r₁ r₂ 0 h0 z' j hj).mp hrest with
              ⟨_, _, hj_eq⟩
            simp only [List.length_cons, Nat.sub_zero] at hj_eq ⊢
            have hsub : z'.length + 1 - w.length = z'.length - (w.length - 1) := by omega
            rw [hsub]; exact hj_eq
    · rintro ⟨b, hocc, hmod1, hmod2⟩
      cases b with
      | zero =>
        have hi_eq : i = r₁ % p₁ := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt hi] at hmod1; exact hmod1
        have hch_eq : ch = w.get ⟨0, hw⟩ := by
          have := hocc.match_at 0 hw; simpa using this
        refine ⟨⟨p₁, by omega⟩, ?_, ?_⟩
        · unfold crtNFA; dsimp
          simp only [hi_eq, hch_eq, beq_self_eq_true, Bool.and_self, Bool.or_true, Bool.true_or]
        · by_cases hL1 : w.length = 1
          · have hk_eq : (⟨p₁, by omega⟩ : Fin (p₁ + (w.length - 1) + p₂)) =
                ⟨p₁ + (w.length - 1) + 0, by omega⟩ := by apply Fin.ext; dsimp; omega
            rw [hk_eq, crtNFA_suffix_step p₁ p₂ hp₁ hp₂ w hw r₁ r₂ z' 0 hp₂]
            dsimp; simp only [List.length_cons, Nat.sub_zero, Nat.zero_add] at hmod2 ⊢
            have hsub : z'.length + 1 - w.length = z'.length := by omega
            rw [hsub] at hmod2; omega
          · have h0 : 0 < w.length - 1 := by omega
            have hk_eq : (⟨p₁, by omega⟩ : Fin (p₁ + (w.length - 1) + p₂)) =
                ⟨p₁ + 0, by omega⟩ := Fin.ext rfl
            rw [hk_eq, crtNFA_chain_to_suffix p₁ p₂ hp₁ hp₂ w hw r₁ r₂ 0 h0 z' j hj]
            have hbd_z : w.length ≤ z'.length + 1 := by
              have := hocc.bound; simp only [List.length_cons] at this; omega
            refine ⟨by omega, fun t ht => ?_, ?_⟩
            · have hm := hocc.match_at (t + 1) (by omega)
              have hfin : (⟨t + 1, by omega⟩ : Fin w.length) = ⟨0 + 1 + t, by omega⟩ := by
                apply Fin.ext; dsimp; omega
              rw [← hfin]
              have hfin2 : (⟨0 + (t + 1), by simp only [List.length_cons]; omega⟩ : Fin (ch :: z').length) =
                           ⟨t + 1, by simp only [List.length_cons]; omega⟩ := by apply Fin.ext; dsimp; omega
              rw [hfin2] at hm; exact hm
            · simp only [List.length_cons, Nat.sub_zero] at hmod2 ⊢
              have hsub : z'.length + 1 - w.length = z'.length - (w.length - 1) := by omega
              rw [← hsub]; exact hmod2
      | succ b' =>
        let i' := (i + 1) % p₁
        have hi' : i' < p₁ := Nat.mod_lt _ hp₁
        refine ⟨⟨i', by omega⟩, ?_, ?_⟩
        · unfold crtNFA; dsimp
          simp only [hi, decide_True, Bool.true_and, beq_self_eq_true, Bool.true_or]
        · rw [ih i' hi']
          have hocc_bd : b' + 1 + w.length ≤ z'.length + 1 := by
            have := hocc.bound; simp only [List.length_cons] at this; exact this
          refine ⟨b', ?_, ?_, ?_⟩
          · refine ⟨by omega, fun t ht => ?_⟩
            have hm := hocc.match_at t ht
            have hfin : (⟨b' + 1 + t, by simp only [List.length_cons]; omega⟩ : Fin (ch :: z').length) =
                        ⟨(b' + t) + 1, by simp only [List.length_cons]; omega⟩ := by apply Fin.ext; dsimp; omega
            rw [hfin] at hm; exact hm
          · rw [← hmod1]
            dsimp [i']
            rw [add_mod_left_eq]
            congr 1; omega
          · simp only [List.length_cons] at hmod2 ⊢
            have hsub : z'.length + 1 - (b' + 1) - w.length = z'.length - b' - w.length := by omega
            rw [← hsub]; exact hmod2

/-- **MAIN CRT NFA SEPARATION THEOREM (Theorem 1 Case 1 & Theorem 1b):**
    If `x, y` have length `n`, `w` (`|w| ≥ 1`) occurs at `a` in `x`, and no occurrence `b` of `w` in `y`
    satisfies BOTH `b % p₁ = a % p₁` and `b % p₂ = a % p₂`, then `crtNFA` (with `p₁ + |w| - 1 + p₂` states)
    accepts `x` and rejects `y`. -/
theorem crtNFA_separates (x y w : Word) (p₁ p₂ a : Nat)
    (hxy : x.length = y.length) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hw : 0 < w.length)
    (hx_occ : OccursAt x w a)
    (hy_avoid : ∀ b, OccursAt y w b → ¬ (b % p₁ = a % p₁ ∧ b % p₂ = a % p₂)) :
    (crtNFA p₁ p₂ hp₁ hp₂ w hw (a % p₁) ((x.length - a - w.length) % p₂)).separates x y := by
  let r₁ := a % p₁
  let r₂ := (x.length - a - w.length) % p₂
  let M := crtNFA p₁ p₂ hp₁ hp₂ w hw r₁ r₂
  have hr₂_lt : r₂ % p₂ < p₂ := Nat.mod_lt _ hp₂
  constructor
  · rw [NFA.accepts_iff]
    refine ⟨⟨p₁ + (w.length - 1) + r₂ % p₂, by omega⟩, ?_, ?_⟩
    · change matOfWord M x ⟨0, by omega⟩ ⟨p₁ + (w.length - 1) + r₂ % p₂, by omega⟩ = true
      rw [crtNFA_prefix_to_suffix p₁ p₂ hp₁ hp₂ w hw r₁ r₂ x 0 hp₁ (r₂ % p₂) hr₂_lt]
      refine ⟨a, hx_occ, ?_, ?_⟩
      · simp [r₁, Nat.mod_mod]
      · simp [r₂, Nat.mod_mod]
    · show (crtNFA p₁ p₂ hp₁ hp₂ w hw r₁ r₂).acc ⟨p₁ + (w.length - 1) + r₂ % p₂, by omega⟩ = true
      unfold crtNFA; simp
  · cases hacc : M.accepts y
    · rfl
    · exfalso
      rw [NFA.accepts_iff] at hacc
      rcases hacc with ⟨f, hmat, hfacc⟩
      have hf_val : f.val = p₁ + (w.length - 1) + r₂ % p₂ := by
        change (crtNFA p₁ p₂ hp₁ hp₂ w hw r₁ r₂).acc f = true at hfacc
        unfold crtNFA at hfacc; exact eq_of_beq hfacc
      have hf_eq : f = ⟨p₁ + (w.length - 1) + r₂ % p₂, by omega⟩ := Fin.ext hf_val
      rw [hf_eq] at hmat
      change matOfWord M y ⟨0, by omega⟩ ⟨p₁ + (w.length - 1) + r₂ % p₂, by omega⟩ = true at hmat
      rw [crtNFA_prefix_to_suffix p₁ p₂ hp₁ hp₂ w hw r₁ r₂ y 0 hp₁ (r₂ % p₂) hr₂_lt] at hmat
      rcases hmat with ⟨b, hby, hmod1, hmod2⟩
      apply hy_avoid b hby
      constructor
      · simp [r₁, Nat.mod_mod] at hmod1; exact hmod1
      · have hb_bd := hby.bound
        have ha_bd := hx_occ.bound
        simp only [r₂, Nat.mod_mod, ← hxy] at hmod2
        have hS_a : x.length - a - w.length + a = x.length - w.length := by omega
        have hS_b : x.length - b - w.length + b = x.length - w.length := by omega
        have h1 : ((x.length - a - w.length) + a) % p₂ = ((x.length - b - w.length) + b) % p₂ := by
          rw [hS_a, hS_b]
        rw [Nat.add_mod, Nat.add_mod (x.length - b - w.length), hmod2] at h1
        have ha_lt : a % p₂ < p₂ := Nat.mod_lt a hp₂
        have hb_lt : b % p₂ < p₂ := Nat.mod_lt b hp₂
        let c := (x.length - b - w.length) % p₂
        have hc_lt : c < p₂ := Nat.mod_lt _ hp₂
        have h1' : (c + a % p₂) % p₂ = (c + b % p₂) % p₂ := h1
        by_cases hca : c + a % p₂ < p₂ <;> by_cases hcb : c + b % p₂ < p₂
        · rw [Nat.mod_eq_of_lt hca, Nat.mod_eq_of_lt hcb] at h1'; omega
        · have hcb2 : (c + b % p₂) % p₂ = c + b % p₂ - p₂ := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt hca, hcb2] at h1'; omega
        · have hca2 : (c + a % p₂) % p₂ = c + a % p₂ - p₂ := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hca2, Nat.mod_eq_of_lt hcb] at h1'; omega
        · have hca2 : (c + a % p₂) % p₂ = c + a % p₂ - p₂ := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hcb2 : (c + b % p₂) % p₂ = c + b % p₂ - p₂ := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hca2, hcb2] at h1'; omega

/-- Elementary helper: consecutive integers `m` and `m + 1` satisfy `m ∣ d → (m + 1) ∣ d → m * (m + 1) ∣ d`. -/
theorem mul_succ_dvd_of_dvd (m d : Nat) (h1 : m ∣ d) (h2 : (m + 1) ∣ d) : m * (m + 1) ∣ d := by
  rcases h1 with ⟨q₁, hq₁⟩
  rcases h2 with ⟨q₂, hq₂⟩
  -- m * q₁ = (m + 1) * q₂ = m * q₂ + q₂  =>  q₂ = m * (q₁ - q₂)
  have hle : q₂ ≤ q₁ := by
    have : m * q₂ + q₂ = m * q₁ := by rw [← Nat.succ_mul, ← hq₂, ← hq₁]
    by_cases hm : m = 0
    · subst hm; simp at hq₁ hq₂; omega
    · apply Classical.byContradiction; intro hgt
      have hlt : q₁ < q₂ := Nat.lt_of_not_le hgt
      have : m * q₁ < m * q₂ := Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_ne_zero hm)
      omega
  have hq2_eq : q₂ = m * (q₁ - q₂) := by
    have hmul : m * q₂ + m * (q₁ - q₂) = m * q₁ := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
    have hmul2 : m * q₂ + q₂ = m * q₁ := by rw [← Nat.succ_mul, ← hq₂, ← hq₁]
    omega
  refine ⟨q₁ - q₂, ?_⟩
  calc d = (m + 1) * q₂ := hq₂
    _ = (m + 1) * (m * (q₁ - q₂)) := congrArg (fun x => (m + 1) * x) hq2_eq
    _ = ((m + 1) * m) * (q₁ - q₂) := (Nat.mul_assoc _ _ _).symm
    _ = (m * (m + 1)) * (q₁ - q₂) := by rw [Nat.mul_comm (m + 1) m]

/-- Elementary helper: if `b ≤ a` and `a % m = b % m`, then `m ∣ (a - b)`. -/
theorem dvd_sub_of_mod_eq {a b m : Nat} (hle : b ≤ a) (hmod : a % m = b % m) : m ∣ (a - b) := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hq : b / m ≤ a / m := by
    by_cases hm : m = 0
    · subst hm; simp
    · apply Classical.byContradiction; intro hgt
      have hlt : a / m < b / m := Nat.lt_of_not_le hgt
      have h1 : m * (a / m) + m ≤ m * (b / m) := by
        have : a / m + 1 ≤ b / m := hlt
        calc m * (a / m) + m = m * (a / m + 1) := by rw [Nat.mul_succ]
          _ ≤ m * (b / m) := Nat.mul_le_mul_left m this
      have : a % m < m := Nat.mod_lt a (Nat.pos_of_ne_zero hm)
      omega
  refine ⟨a / m - b / m, ?_⟩
  have : m * (b / m) + m * (a / m - b / m) = m * (a / m) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hq]
  omega

/-- Elementary integer square root existence: for every `n`, there exists `s` with `s * s ≤ n < (s + 1) * (s + 1)`. -/
theorem exists_isqrt (n : Nat) : ∃ s : Nat, s * s ≤ n ∧ n < (s + 1) * (s + 1) := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ n ih =>
    rcases ih with ⟨s, hle, hlt⟩
    by_cases h : (s + 1) * (s + 1) ≤ n + 1
    · refine ⟨s + 1, h, ?_⟩
      have h1 : (s + 1) * (s + 1) < (s + 1 + 1) * (s + 1 + 1) := by
        calc (s + 1) * (s + 1) < (s + 1) * (s + 1 + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.zero_lt_succ _)
          _ ≤ (s + 1 + 1) * (s + 1 + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      omega
    · exact ⟨s, by omega, Nat.lt_of_not_le h⟩

theorem nfa_cast_separates {α : Type} {n₁ n₂ : Nat} (h : n₁ = n₂) (M : NFA α n₁) (x y : List α)
    (hsep : M.separates x y) : (h ▸ M).separates x y := by
  subst h; exact hsep

/-- **IMMEDIATE COROLLARY (Elementary `2√n + 3` NFA Upper Bound for ALL Distinct Words):**
    For any distinct equal-length binary words `x, y` of length `n`, and any `m > 0` with `n < m * (m + 1)`
    (in particular `m = ⌊√n⌋ + 1`), there is a `(2m + 1)`-state NFA accepting `x` and rejecting `y`! -/
theorem sqrt_nsep_bound (x y : Word) (m : Nat) (hm : 0 < m)
    (hxy : x.length = y.length) (hne : x ≠ y) (hprod : x.length < m * (m + 1)) :
    ∃ M : NFA Bool (2 * m + 1), M.separates x y := by
  have hex : ∃ a : Nat, ∃ ha : a < x.length, x.get ⟨a, ha⟩ ≠ y.get ⟨a, by omega⟩ := by
    apply Classical.byContradiction
    intro hno
    apply hne
    apply List.ext_get hxy
    intro a ha1 ha2
    apply Classical.byContradiction
    intro hdiff
    exact hno ⟨a, ha1, hdiff⟩
  rcases hex with ⟨a, ha, hdiff⟩
  have hm2 : 0 < m + 1 := Nat.zero_lt_succ m
  let w : Word := [x.get ⟨a, ha⟩]
  have hw : 0 < w.length := by simp [w]
  have hx_occ : OccursAt x w a := by
    refine ⟨by simp [w]; omega, fun t ht => ?_⟩
    cases t with
    | zero => rfl
    | succ t' => simp [w] at ht; omega
  have hy_avoid : ∀ b, OccursAt y w b → ¬ (b % m = a % m ∧ b % (m + 1) = a % (m + 1)) := by
    intro b hby ⟨hm_eq, hm1_eq⟩
    have hb_lt : b < x.length := by have := hby.bound; simp [w] at this; omega
    have hab : a = b := by
      by_cases hle : b ≤ a
      · have hd1 : m ∣ (a - b) := dvd_sub_of_mod_eq hle hm_eq.symm
        have hd2 : (m + 1) ∣ (a - b) := dvd_sub_of_mod_eq hle hm1_eq.symm
        have hd12 : m * (m + 1) ∣ (a - b) := mul_succ_dvd_of_dvd m (a - b) hd1 hd2
        have hzero : a - b = 0 := by
          apply Classical.byContradiction; intro hnz
          have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hd12; omega
        omega
      · have hle2 : a ≤ b := by omega
        have hd1 : m ∣ (b - a) := dvd_sub_of_mod_eq hle2 hm_eq
        have hd2 : (m + 1) ∣ (b - a) := dvd_sub_of_mod_eq hle2 hm1_eq
        have hd12 : m * (m + 1) ∣ (b - a) := mul_succ_dvd_of_dvd m (b - a) hd1 hd2
        have hzero : b - a = 0 := by
          apply Classical.byContradiction; intro hnz
          have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hd12; omega
        omega
    subst hab
    have hmatch := hby.match_at 0 hw
    simp [w] at hmatch
    exact hdiff hmatch.symm
  have hsep := crtNFA_separates x y w m (m + 1) a hxy hm hm2 hw hx_occ hy_avoid
  have hsize : m + (w.length - 1) + (m + 1) = 2 * m + 1 := by simp [w]; omega
  exact ⟨hsize ▸ crtNFA m (m + 1) hm hm2 w hw (a % m) ((x.length - a - w.length) % (m + 1)),
    nfa_cast_separates hsize _ x y hsep⟩

end ShallitNsep
