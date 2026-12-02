/-
  Core Boolean Matrix Algebra and Nondeterministic Finite Automata (NFA)
  Pure Lean 4 (Lean 4.8.0, zero external dependencies, zero sorry).
-/

namespace ShallitNsep

/-- Helper: list of all elements of `Fin n`. -/
def finRange : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finRange n).map Fin.succ

theorem mem_finRange {n : Nat} (k : Fin n) : k ∈ finRange n := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero => exact List.Mem.head _
    | succ j =>
      exact List.Mem.tail _ (List.mem_map_of_mem Fin.succ (ih j))

/-- `BMat n` is the type of `n × n` Boolean matrices. -/
abbrev BMat (n : Nat) := Fin n → Fin n → Bool

theorem bmat_ext {n : Nat} {A B : BMat n} (h : ∀ i j, A i j = B i j) : A = B := by
  funext i j
  exact h i j

/-- Identity Boolean matrix. -/
def bId (n : Nat) : BMat n := fun i j => i == j

/-- Zero Boolean matrix. -/
def bZero (n : Nat) : BMat n := fun _ _ => false

/-- Boolean matrix multiplication: `(A * B) i j = ∃ k, A i k ∧ B k j`. -/
def bmul {n : Nat} (A B : BMat n) : BMat n :=
  fun i j => (finRange n).any fun k => A i k && B k j

/-- Entrywise ordering on Boolean matrices: `A ≤ B` iff `∀ i j, A i j = true → B i j = true`. -/
def ble {n : Nat} (A B : BMat n) : Prop :=
  ∀ i j, A i j = true → B i j = true

/-- Boolean matrix power `A^m` (`bpow A 0 = bId n`). -/
def bpow {n : Nat} (A : BMat n) : Nat → BMat n
  | 0 => bId n
  | m + 1 => bmul (bpow A m) A

theorem bmul_iff {n : Nat} (A B : BMat n) (i j : Fin n) :
    bmul A B i j = true ↔ ∃ k : Fin n, A i k = true ∧ B k j = true := by
  unfold bmul
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩
    rw [Bool.and_eq_true] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, ha, hb⟩
    refine ⟨k, mem_finRange k, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨ha, hb⟩

theorem bmul_assoc {n : Nat} (A B C : BMat n) :
    bmul (bmul A B) C = bmul A (bmul B C) := by
  apply bmat_ext
  intro i j
  cases h1 : bmul (bmul A B) C i j <;> cases h2 : bmul A (bmul B C) i j
  · rfl
  · exfalso
    rw [bmul_iff] at h2
    rcases h2 with ⟨k, ha, hbc⟩
    rw [bmul_iff] at hbc
    rcases hbc with ⟨l, hb, hc⟩
    have : bmul (bmul A B) C i j = true := by
      rw [bmul_iff]
      exact ⟨l, (bmul_iff A B i l).mpr ⟨k, ha, hb⟩, hc⟩
    rw [h1] at this; cases this
  · exfalso
    rw [bmul_iff] at h1
    rcases h1 with ⟨l, hab, hc⟩
    rw [bmul_iff] at hab
    rcases hab with ⟨k, ha, hb⟩
    have : bmul A (bmul B C) i j = true := by
      rw [bmul_iff]
      exact ⟨k, ha, (bmul_iff B C k j).mpr ⟨l, hb, hc⟩⟩
    rw [h2] at this; cases this
  · rfl

theorem bId_bmul {n : Nat} (A : BMat n) : bmul (bId n) A = A := by
  apply bmat_ext
  intro i j
  cases h : A i j
  · cases h2 : bmul (bId n) A i j
    · rfl
    · exfalso
      rw [bmul_iff] at h2
      rcases h2 with ⟨k, hid, ha⟩
      simp [bId] at hid
      subst hid
      rw [h] at ha; cases ha
  · rw [bmul_iff]
    exact ⟨i, by simp [bId], h⟩

theorem bmul_bId {n : Nat} (A : BMat n) : bmul A (bId n) = A := by
  apply bmat_ext
  intro i j
  cases h : A i j
  · cases h2 : bmul A (bId n) i j
    · rfl
    · exfalso
      rw [bmul_iff] at h2
      rcases h2 with ⟨k, ha, hid⟩
      simp [bId] at hid
      subst hid
      rw [h] at ha; cases ha
  · rw [bmul_iff]
    exact ⟨j, h, by simp [bId]⟩

theorem ble_refl {n : Nat} (A : BMat n) : ble A A := fun _ _ h => h

theorem ble_trans {n : Nat} {A B C : BMat n} (h1 : ble A B) (h2 : ble B C) : ble A C :=
  fun i j h => h2 i j (h1 i j h)

theorem ble_antisymm {n : Nat} {A B : BMat n} (h1 : ble A B) (h2 : ble B A) : A = B := by
  apply bmat_ext
  intro i j
  cases ha : A i j <;> cases hb : B i j
  · rfl
  · have h := h2 i j hb; rw [ha] at h; cases h
  · have h := h1 i j ha; rw [hb] at h; cases h
  · rfl

theorem ble_bmul {n : Nat} {A A' B B' : BMat n} (hA : ble A A') (hB : ble B B') :
    ble (bmul A B) (bmul A' B') := by
  intro i j h
  rw [bmul_iff] at h ⊢
  rcases h with ⟨k, ha, hb⟩
  exact ⟨k, hA i k ha, hB k j hb⟩

theorem ble_bpow {n : Nat} {A B : BMat n} (h : ble A B) : ∀ m, ble (bpow A m) (bpow B m)
  | 0 => ble_refl _
  | m + 1 => ble_bmul (ble_bpow h m) h

theorem bpow_add {n : Nat} (A : BMat n) (a b : Nat) :
    bpow A (a + b) = bmul (bpow A a) (bpow A b) := by
  induction b with
  | zero => simp [bpow, bmul_bId]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [bpow, ih, bmul_assoc]

theorem bpow_mul {n : Nat} (A : BMat n) (a b : Nat) :
    bpow A (a * b) = bpow (bpow A a) b := by
  induction b with
  | zero => simp [bpow]
  | succ b ih =>
    rw [Nat.mul_succ, bpow_add, ih]
    rfl

theorem bpow_succ_left {n : Nat} (A : BMat n) (m : Nat) :
    bpow A (m + 1) = bmul A (bpow A m) := by
  have h : m + 1 = 1 + m := Nat.add_comm m 1
  rw [h, bpow_add]
  simp [bpow, bId_bmul]

/-- Nondeterministic finite automaton (without ε-transitions) with `n` states. -/
structure NFA (α : Type) (n : Nat) where
  init : Fin n
  acc  : Fin n → Bool
  step : α → BMat n

/-- Boolean transition matrix of a word `w` in an NFA `M`. -/
def matOfWord {α : Type} {n : Nat} (M : NFA α n) : List α → BMat n
  | [] => bId n
  | a :: w => bmul (M.step a) (matOfWord M w)

theorem matOfWord_nil {α : Type} {n : Nat} (M : NFA α n) :
    matOfWord M [] = bId n := rfl

theorem matOfWord_cons {α : Type} {n : Nat} (M : NFA α n) (a : α) (w : List α) :
    matOfWord M (a :: w) = bmul (M.step a) (matOfWord M w) := rfl

theorem matOfWord_append {α : Type} {n : Nat} (M : NFA α n) (u v : List α) :
    matOfWord M (u ++ v) = bmul (matOfWord M u) (matOfWord M v) := by
  induction u with
  | nil => simp [matOfWord, bId_bmul]
  | cons a u ih =>
    simp [matOfWord, ih, bmul_assoc]

theorem matOfWord_replicate {α : Type} {n : Nat} (M : NFA α n) (u : List α) :
    ∀ m, matOfWord M ((List.replicate m u).join) = bpow (matOfWord M u) m
  | 0 => rfl
  | m + 1 => by
    change matOfWord M (u ++ (List.replicate m u).join) = bpow (matOfWord M u) (m + 1)
    rw [matOfWord_append, matOfWord_replicate M u m, bpow_succ_left]

/-- Acceptance of a word `w` by an NFA `M`. -/
def NFA.accepts {α : Type} {n : Nat} (M : NFA α n) (w : List α) : Bool :=
  (finRange n).any fun f => matOfWord M w M.init f && M.acc f

theorem NFA.accepts_iff {α : Type} {n : Nat} (M : NFA α n) (w : List α) :
    M.accepts w = true ↔ ∃ f : Fin n, matOfWord M w M.init f = true ∧ M.acc f = true := by
  unfold NFA.accepts
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f, _, hf⟩
    rw [Bool.and_eq_true] at hf
    exact ⟨f, hf⟩
  · rintro ⟨f, hm, ha⟩
    refine ⟨f, mem_finRange f, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨hm, ha⟩

/-- Ordered NFA separation: `M` accepts `w` and rejects `x`. -/
def NFA.separates {α : Type} {n : Nat} (M : NFA α n) (w x : List α) : Prop :=
  M.accepts w = true ∧ M.accepts x = false

/-- Key monotonicity theorem: if `μ_M(y) ≤ μ_M(x)` entrywise, then `M` cannot accept `y` and reject `x`. -/
theorem matrix_domination_no_sep {α : Type} {n : Nat} (M : NFA α n) (y x : List α)
    (hdom : ble (matOfWord M y) (matOfWord M x)) :
    ¬ M.separates y x := by
  rintro ⟨hy, hx⟩
  rw [NFA.accepts_iff] at hy
  rcases hy with ⟨f, hmy, haf⟩
  have hmx : matOfWord M x M.init f = true := hdom M.init f hmy
  have hacc : M.accepts x = true := (NFA.accepts_iff M x).mpr ⟨f, hmx, haf⟩
  rw [hx] at hacc
  cases hacc

/-- Homomorphism / block-encoding reduction: encoding letters by words cannot decrease `nsep`. -/
def encodeWord {α β : Type} (enc : α → List β) (w : List α) : List β :=
  (w.map enc).join

def pullBackNFA {α β : Type} {n : Nat} (enc : α → List β) (M : NFA β n) : NFA α n where
  init := M.init
  acc  := M.acc
  step := fun a => matOfWord M (enc a)

theorem matOfWord_pullBack {α β : Type} {n : Nat} (enc : α → List β) (M : NFA β n) (w : List α) :
    matOfWord (pullBackNFA enc M) w = matOfWord M (encodeWord enc w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [matOfWord_cons, ih]
    change bmul (matOfWord M (enc a)) (matOfWord M (encodeWord enc w)) =
      matOfWord M (enc a ++ encodeWord enc w)
    rw [matOfWord_append]

theorem pullBack_separates {α β : Type} {n : Nat} (enc : α → List β) (M : NFA β n) (w x : List α)
    (hsep : M.separates (encodeWord enc w) (encodeWord enc x)) :
    (pullBackNFA enc M).separates w x := by
  rcases hsep with ⟨hw, hx⟩
  constructor
  · rw [NFA.accepts_iff] at hw ⊢
    rw [matOfWord_pullBack]; exact hw
  · cases h : (pullBackNFA enc M).accepts x
    · rfl
    · exfalso
      rw [NFA.accepts_iff, matOfWord_pullBack] at h
      have hx' : M.accepts (encodeWord enc x) = true := (NFA.accepts_iff M _).mpr h
      rw [hx] at hx'; cases hx'

end ShallitNsep
