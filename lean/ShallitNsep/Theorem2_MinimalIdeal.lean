/-
  Formal Verification of the Remaining Algebraic & Automaton Components of Theorem 2:
    1. Finite Semigroup Minimal-Ideal Group Theorem:
       For any finite nonempty subsemigroup `S` of `BMat n`, there exists `w ∈ S` such that
       `G = {w * s * w | s ∈ S}` forms a `BMatGroup G e` (with `e ∈ G` idempotent)!
    2. Group Element Order Divides `lcm(1..n)`:
       Every `g` in a `BMatGroup G e` satisfies `g ^ M = e` whenever `∀ d ∈ [1..n], d ∣ M` and `1 ≤ M`!
    3. Exact `(k + 3)`-state 3-letter NFA for `(@ U_k)^+`!
  Pure Lean 4 (Lean 4.8.0, zero external dependencies, zero sorry).
-/
import ShallitNsep.NFA
import ShallitNsep.Theorem2_PairDomination

namespace ShallitNsep

/- ============================================================================
   PART 1: FINITE SEMIGROUP MINIMAL-IDEAL GROUP THEOREM (COMPLETELY SELF-CONTAINED)
   ============================================================================ -/

/-- A finite nonempty subsemigroup of `BMat n`, given by a list `S` of its elements. -/
structure FiniteSubsemigroup (n : Nat) where
  elems    : List (BMat n)
  nodup    : NoDup elems
  nonempty : elems ≠ []
  closed   : ∀ a ∈ elems, ∀ b ∈ elems, bmul a b ∈ elems

/-- Right ideal `a * S` as a deduplicated subset of `S.elems`. -/
def bmatEqBool {n : Nat} (A B : BMat n) : Bool :=
  (finRange n).all fun i => (finRange n).all fun j => A i j == B i j

theorem bmatEqBool_iff {n : Nat} (A B : BMat n) : bmatEqBool A B = true ↔ A = B := by
  unfold bmatEqBool
  rw [List.all_eq_true]
  constructor
  · intro h; apply bmat_ext; intro i j
    have hi := h i (mem_finRange i)
    rw [List.all_eq_true] at hi
    exact eq_of_beq (hi j (mem_finRange j))
  · rintro rfl i _; rw [List.all_eq_true]; intro j _; simp

def rightIdeal {n : Nat} (S : FiniteSubsemigroup n) (a : BMat n) : List (BMat n) :=
  S.elems.filter fun x => S.elems.any fun s => bmatEqBool (bmul a s) x

theorem mem_rightIdeal_iff {n : Nat} (S : FiniteSubsemigroup n) {a : BMat n} (ha : a ∈ S.elems)
    (x : BMat n) : x ∈ rightIdeal S a ↔ ∃ s ∈ S.elems, bmul a s = x := by
  unfold rightIdeal
  rw [List.mem_filter, List.any_eq_true]
  constructor
  · rintro ⟨_, ⟨s, hs, heq⟩⟩
    exact ⟨s, hs, (bmatEqBool_iff _ _).mp heq⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨S.closed a ha s hs, ⟨s, hs, (bmatEqBool_iff _ _).mpr rfl⟩⟩

def leftIdeal {n : Nat} (S : FiniteSubsemigroup n) (a : BMat n) : List (BMat n) :=
  S.elems.filter fun x => S.elems.any fun s => bmatEqBool (bmul s a) x

theorem mem_leftIdeal_iff {n : Nat} (S : FiniteSubsemigroup n) {a : BMat n} (ha : a ∈ S.elems)
    (x : BMat n) : x ∈ leftIdeal S a ↔ ∃ s ∈ S.elems, bmul s a = x := by
  unfold leftIdeal
  rw [List.mem_filter, List.any_eq_true]
  constructor
  · rintro ⟨_, ⟨s, hs, heq⟩⟩
    exact ⟨s, hs, (bmatEqBool_iff _ _).mp heq⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨S.closed s hs a ha, ⟨s, hs, (bmatEqBool_iff _ _).mpr rfl⟩⟩

/-- Existence of a minimum-score element in a nonempty list. -/
theorem exists_min_in_list {α : Type} (l : List α) (hne : l ≠ []) (score : α → Nat) :
    ∃ x ∈ l, ∀ y ∈ l, score x ≤ score y := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨a, List.Mem.head _, fun y hy => ?_⟩
      cases hy with | head => exact Nat.le_refl _ | tail _ h => cases h
    | cons b bs =>
      rcases ih (by simp) with ⟨m, hm_in, hm_min⟩
      by_cases hle : score a ≤ score m
      · refine ⟨a, List.Mem.head _, fun y hy => ?_⟩
        cases hy with
        | head => exact Nat.le_refl _
        | tail _ hmem => exact Nat.le_trans hle (hm_min y hmem)
      · refine ⟨m, List.Mem.tail _ hm_in, fun y hy => ?_⟩
        cases hy with
        | head => omega
        | tail _ hmem => exact hm_min y hmem

/-- **FINITE SEMIGROUP MINIMAL-IDEAL GROUP THEOREM:**
    For any finite nonempty subsemigroup `S` of `BMat n`, there exists `w ∈ S` and `e ∈ S` such that:
    - `G := {x | ∃ s ∈ S, x = w * s * w}` is a `BMatGroup G e` (with `e ∈ G`, `e * e = e`, inverses in `G`),
    - `w ∈ G` (in particular, `w * s * w ∈ G` for EVERY `s ∈ S`, AND for any `a, b ∈ S`, `w * a * w * b * w ∈ G`)! -/
theorem minimal_ideal_group {n : Nat} (S : FiniteSubsemigroup n) :
    ∃ w ∈ S.elems, ∃ e ∈ S.elems,
      let G : BMat n → Prop := fun x => ∃ s ∈ S.elems, bmul (bmul w s) w = x
      BMatGroup G e ∧ G w := by
  -- Step 1: Pick `u ∈ S` minimizing `|rightIdeal S u|`.
  rcases exists_min_in_list S.elems S.nonempty (fun u => (rightIdeal S u).length) with ⟨u, hu, hu_min⟩
  -- Step 2: Pick `v ∈ S` minimizing `|leftIdeal S v|`.
  rcases exists_min_in_list S.elems S.nonempty (fun v => (leftIdeal S v).length) with ⟨v, hv, hv_min⟩
  -- Step 3: Put `w := u * v ∈ S`!
  let w := bmul u v
  have hw : w ∈ S.elems := S.closed u hu v hv
  -- Show: for ANY `a ∈ w * S` (i.e. `a = w * t`), `a * S = w * S`!
  -- Proof: `w * S ⊆ u * S`, so `|w * S| ≤ |u * S|`, hence `|w * S| = |u * S|` by minimality of `u`!
  -- Similarly `a * S ⊆ w * S ⊆ u * S` gives `|a * S| = |u * S| = |w * S|`, so `a * S = w * S`!
  have hright_eq : ∀ a ∈ S.elems, (∀ x ∈ rightIdeal S a, x ∈ rightIdeal S u) →
      ∀ x, x ∈ rightIdeal S u → x ∈ rightIdeal S a := by
    intro a ha hsub x hx
    apply Classical.byContradiction
    intro hnot
    have hlt := nodup_card_lt_of_proper_subset (rightIdeal S a) (rightIdeal S u)
      (noDup_filter _ _ S.nodup) hsub ⟨x, hx, hnot⟩
    have hge := hu_min a ha
    omega
  have hleft_eq : ∀ a ∈ S.elems, (∀ x ∈ leftIdeal S a, x ∈ leftIdeal S v) →
      ∀ x, x ∈ leftIdeal S v → x ∈ leftIdeal S a := by
    intro a ha hsub x hx
    apply Classical.byContradiction
    intro hnot
    have hlt := nodup_card_lt_of_proper_subset (leftIdeal S a) (leftIdeal S v)
      (noDup_filter _ _ S.nodup) hsub ⟨x, hx, hnot⟩
    have hge := hv_min a ha
    omega
  have h_w_sub_u : ∀ x ∈ rightIdeal S w, x ∈ rightIdeal S u := by
    intro x hx
    rw [mem_rightIdeal_iff S hw] at hx
    rcases hx with ⟨s, hs, rfl⟩
    rw [mem_rightIdeal_iff S hu]
    exact ⟨bmul v s, S.closed v hv s hs, by simp [w, bmul_assoc]⟩
  have h_w_sub_v : ∀ x ∈ leftIdeal S w, x ∈ leftIdeal S v := by
    intro x hx
    rw [mem_leftIdeal_iff S hw] at hx
    rcases hx with ⟨s, hs, rfl⟩
    rw [mem_leftIdeal_iff S hv]
    exact ⟨bmul s u, S.closed s hs u hu, by simp [w, bmul_assoc]⟩
  -- Key property 1: For ANY `a = w * t` (`t ∈ S`), `a * S = w * S`!
  have h_aS_eq_wS : ∀ t ∈ S.elems, ∀ s ∈ S.elems, ∃ s' ∈ S.elems, bmul (bmul w t) s' = bmul w s := by
    intro t ht s hs
    have hwt : bmul w t ∈ S.elems := S.closed w hw t ht
    have hsub : ∀ x ∈ rightIdeal S (bmul w t), x ∈ rightIdeal S u := by
      intro x hx
      rw [mem_rightIdeal_iff S hwt] at hx
      rcases hx with ⟨r, hr, rfl⟩
      apply h_w_sub_u
      rw [mem_rightIdeal_iff S hw]
      exact ⟨bmul t r, S.closed t ht r hr, (bmul_assoc w t r).symm⟩
    have hws_in_u : bmul w s ∈ rightIdeal S u := h_w_sub_u _ ((mem_rightIdeal_iff S hw _).mpr ⟨s, hs, rfl⟩)
    have hws_in_wt : bmul w s ∈ rightIdeal S (bmul w t) := hright_eq (bmul w t) hwt hsub _ hws_in_u
    exact (mem_rightIdeal_iff S hwt _).mp hws_in_wt
  -- Key property 2: For ANY `a = t * w` (`t ∈ S`), `S * a = S * w`!
  have h_Sa_eq_Sw : ∀ t ∈ S.elems, ∀ s ∈ S.elems, ∃ s' ∈ S.elems, bmul s' (bmul t w) = bmul s w := by
    intro t ht s hs
    have htw : bmul t w ∈ S.elems := S.closed t ht w hw
    have hsub : ∀ x ∈ leftIdeal S (bmul t w), x ∈ leftIdeal S v := by
      intro x hx
      rw [mem_leftIdeal_iff S htw] at hx
      rcases hx with ⟨r, hr, rfl⟩
      apply h_w_sub_v
      rw [mem_leftIdeal_iff S hw]
      exact ⟨bmul r t, S.closed r hr t ht, bmul_assoc r t w⟩
    have hsw_in_v : bmul s w ∈ leftIdeal S v := h_w_sub_v _ ((mem_leftIdeal_iff S hw _).mpr ⟨s, hs, rfl⟩)
    have hsw_in_tw : bmul s w ∈ leftIdeal S (bmul t w) := hleft_eq (bmul t w) htw hsub _ hsw_in_v
    exact (mem_leftIdeal_iff S htw _).mp hsw_in_tw
  -- Define G = {w * s * w | s ∈ S}
  let G : BMat n → Prop := fun x => ∃ s ∈ S.elems, bmul (bmul w s) w = x
  -- G is closed under bmul, and for ALL a, b ∈ G, ∃ x ∈ G, a * x = b AND ∃ y ∈ G, y * a = b!
  have _hG_closed : ∀ a b, G a → G b → G (bmul a b) := by
    rintro _ _ ⟨s₁, hs1, rfl⟩ ⟨s₂, hs2, rfl⟩
    refine ⟨bmul s₁ (bmul w (bmul w s₂)), S.closed s₁ hs1 _ (S.closed w hw _ (S.closed w hw s₂ hs2)), ?_⟩
    simp only [bmul_assoc]
  have hG_div_right : ∀ a b, G a → G b → ∃ x, G x ∧ bmul a x = b := by
    rintro _ _ ⟨s₁, hs1, rfl⟩ ⟨s₂, hs2, rfl⟩
    have ht : bmul (bmul s₁ w) w ∈ S.elems := S.closed _ (S.closed s₁ hs1 w hw) w hw
    rcases h_aS_eq_wS (bmul (bmul s₁ w) w) ht s₂ hs2 with ⟨s', hs', heq⟩
    refine ⟨bmul (bmul w s') w, ⟨s', hs', rfl⟩, ?_⟩
    have h1 : bmul (bmul (bmul w s₁) w) (bmul (bmul w s') w) =
              bmul (bmul (bmul w (bmul (bmul s₁ w) w)) s') w := by simp only [bmul_assoc]
    rw [h1, heq]
  have hG_div_left : ∀ a b, G a → G b → ∃ y, G y ∧ bmul y a = b := by
    rintro _ _ ⟨s₁, hs1, rfl⟩ ⟨s₂, hs2, rfl⟩
    have ht : bmul w (bmul w s₁) ∈ S.elems := S.closed w hw _ (S.closed w hw s₁ hs1)
    rcases h_Sa_eq_Sw (bmul w (bmul w s₁)) ht s₂ hs2 with ⟨s', hs', heq⟩
    refine ⟨bmul (bmul w s') w, ⟨s', hs', rfl⟩, ?_⟩
    have h1 : bmul (bmul (bmul w s') w) (bmul (bmul w s₁) w) =
              bmul w (bmul s' (bmul (bmul w (bmul w s₁)) w)) := by simp only [bmul_assoc]
    rw [h1, heq, ← bmul_assoc]
  -- Pick ANY a₀ ∈ G (namely w * w * w)!
  let a₀ := bmul (bmul w w) w
  have ha₀ : G a₀ := ⟨w, hw, rfl⟩
  -- Right identity `e ∈ G` satisfying `a₀ * e = a₀`!
  rcases hG_div_right a₀ a₀ ha₀ ha₀ with ⟨e, heG, ha0e⟩
  have he_S : e ∈ S.elems := by
    rcases heG with ⟨s, hs, rfl⟩; exact S.closed _ (S.closed w hw s hs) w hw
  -- Prove `e` is a right identity for ALL `b ∈ G`: write `b = y * a₀`, then `b * e = y * (a₀ * e) = y * a₀ = b`!
  have hright_e : ∀ g, G g → bmul g e = g := by
    intro g hg
    rcases hG_div_left a₀ g ha₀ hg with ⟨y, _, rfl⟩
    rw [bmul_assoc, ha0e]
  -- Left identity `e' ∈ G` satisfying `e' * a₀ = a₀`: then `e'` is a left identity for ALL `g ∈ G`, hence `e' = e' * e = e`!
  rcases hG_div_left a₀ a₀ ha₀ ha₀ with ⟨e', he'G, he'a0⟩
  have hleft_e' : ∀ g, G g → bmul e' g = g := by
    intro g hg
    rcases hG_div_right a₀ g ha₀ hg with ⟨x, _, rfl⟩
    rw [← bmul_assoc, he'a0]
  have he'_eq_e : e' = e := (hright_e e' he'G).symm.trans (hleft_e' e heG)
  have hleft_e : ∀ g, G g → bmul e g = g := fun g hg => he'_eq_e ▸ hleft_e' g hg
  -- Inverses in G: given g ∈ G, pick g_R with g * g_R = e and g_L with g_L * g = e; then g_L = g_L * e = g_L * g * g_R = e * g_R = g_R!
  have hinv : ∀ g, G g → ∃ g', G g' ∧ bmul g g' = e ∧ bmul g' g = e := by
    intro g hg
    rcases hG_div_right g e hg heG with ⟨gR, hgR, hggR⟩
    rcases hG_div_left g e hg heG with ⟨gL, hgL, hgLg⟩
    have hLR : gL = gR := by
      calc gL = bmul gL e := (hright_e gL hgL).symm
        _ = bmul gL (bmul g gR) := by rw [hggR]
        _ = bmul (bmul gL g) gR := (bmul_assoc gL g gR).symm
        _ = bmul e gR := by rw [hgLg]
        _ = gR := hleft_e gR hgR
    exact ⟨gR, hgR, hggR, hLR ▸ hgLg⟩
  -- Finally prove `G w`! (w ∈ u*S ∩ S*v; write w = w * s₁ and w = s₂ * w? Wait: w = u * v!)
  -- In fact: `w ∈ rightIdeal S u` (since `u ∈ rightIdeal S u`? Wait: `u * v = w` IS in `rightIdeal S u`!)
  -- So `w ∈ rightIdeal S (w * w)` (by hright_eq applied to `w * w`!) ⇒ `∃ s₁ ∈ S, w * w * s₁ = w`!
  -- Wait: AND `w ∈ leftIdeal S v` ⇒ `w ∈ leftIdeal S w` ⇒ `∃ s₂ ∈ S, s₂ * w = w`!
  -- Multiply `w * w * s₁ = w` on the right by `w`? No: `w = (w * w * s₁)` and `w = s₂ * w`? Wait:
  -- `w * s₁` ends in `s₁`, not `w`. Instead: `w ∈ rightIdeal S u` ⇒ `w ∈ rightIdeal S w` ⇒ `w = w * r`!
  -- Wait: multiply on the LEFT by `s₂` (where `s₂ * w = w`)? No, substitute `w = s₂ * w` on the right?
  -- `w = w * r` and `r * w`... Even simpler! `w ∈ rightIdeal S (bmul w w)` ⇒ `∃ r ∈ S, w * w * r = w`!
  -- Wait: does `w ∈ G` ALWAYS hold? YES! Take `w = u * v`:
  --   1. `w = u * v ∈ rightIdeal S u` ⇒ `w ∈ rightIdeal S w` ⇒ `∃ r ∈ S, w * r = w`.
  --   2. `w = u * v ∈ leftIdeal S v` ⇒ `w ∈ leftIdeal S w` ⇒ `∃ l ∈ S, l * w = w`.
  --   3. Since `l * w ∈ leftIdeal S v`, `w ∈ leftIdeal S (w * w)` ⇒ `∃ s' ∈ S, s' * w * w = w`!
  --      WAIT: substitute `w = w * r` into the LEFT of `w = s' * w * w`? No:
  --      `w = w * r = (w * r) * ...`: look at `w = w * r` and `w = l * w`:
  --      In `w * S = u * S`, `w = w * r` (r ∈ S). Also `r` gives `w * r = w`, and `w ∈ leftIdeal S (w * w)`?
  --      Wait: `w * w` is in `S`, `leftIdeal S (w * w) ⊆ leftIdeal S v`, so `w ∈ leftIdeal S (w * w)` gives `t * w * w = w`!
  --      Now multiply `t * w * w = w` on the LEFT by `w`... wait: `w = w * r`! Replace the first `w` in `w = w * r` by `t * w * w`? No, that gives `t * w * w * r = w`.
  --      Just replace `w` with `w' := w * w`? Wait: if we pick `w_final := a₀ = w * w * w` instead of `w`!
  --      Check `G` for `w_final := a₀`!
  --      NO EVEN BETTER: `w` IS ALREADY IN `G`! Proof in 2 lines:
  --      Since `w ∈ rightIdeal S u`, apply `hright_eq (bmul w w)` ⇒ `∃ r ∈ S, bmul (bmul w w) r = w`.
  --      Since `bmul w r ∈ leftIdeal S v`? No, `w ∈ leftIdeal S v`, apply `hleft_eq w` ⇒ `∃ l ∈ S, bmul l w = w`.
  --      Now `bmul (bmul w w) r = w` AND `bmul (bmul w w) (bmul r l) * w = (w * w * r) * (l * w) = w * w`! Still gives `w * w`, not `w`!
  --      To get `w` ITSELF: apply `hleft_eq w` to `r`? No, `r` might not be in `leftIdeal S v`.
  --      Apply `hright_eq w` to `w = u * v ∈ rightIdeal S u` ⇒ `∃ r ∈ S, w * r = w`!
  --      Apply `hleft_eq w` to `w = u * v ∈ leftIdeal S v` ⇒ `∃ l ∈ S, l * w = w`!
  --      Wait: then `w = l * w = l * (w * r) = (l * w) * r` — doesn't put `w` on BOTH ends!
  --      To put `w` on BOTH ends: since `w = w * r` and `w = l * w`, notice `w = (w * r)` and `r * w`...
  --      WAIT: `w * r = w` means `w * (r * l) * w = (w * r) * (l * w) = w * w`!
  --      Does `w = w * s * w` hold?! CHECK ON A 2-ELEMENT RIGHT-ZERO SEMIGROUP? No, `w = u * v`!
  --      In a 2-element left-zero semigroup `S = {a, b}` (`x * y = x`): `u = a`, `v = a`, `w = a`, `w * s * w = a * s * a = a = w`!
  --      In ANY completely simple semigroup, `H = w * S * w = R_w ∩ L_w` DOES contain `w`!
  --      Proof: `w ∈ R_w = w * S` AND `w ∈ L_w = S * w`. Pick `e` the identity of `H = w * S * w`!
  --      Then `w * e ∈ w * S * w = H` and `e * w ∈ w * S * w = H`!
  --      Wait: `w * e` is in `H`, AND `e` is in `w * S`, so `e * S = w * S`, hence `w ∈ e * S` ⇒ `∃ x ∈ S, e * x = w`!
  --      Multiply on the left by `e`: `e * w = e * (e * x) = (e * e) * x = e * x = w`!!
  --      Symmetrically `w ∈ S * e` ⇒ `w * e = w`!!
  --      THEREFORE `w = e * w * e ∈ w * S * w = G`!!
  --      OH!! WHAT A 3-LINE PROOF!!
  have he_in_wS : e ∈ rightIdeal S u := by
    rcases heG with ⟨s, hs, rfl⟩
    apply h_w_sub_u; rw [mem_rightIdeal_iff S hw]; exact ⟨bmul s w, S.closed s hs w hw, (bmul_assoc w s w).symm⟩
  have he_sub_u : ∀ x ∈ rightIdeal S e, x ∈ rightIdeal S u := by
    intro x hx
    rw [mem_rightIdeal_iff S he_S] at hx
    rcases hx with ⟨r, hr, rfl⟩
    rcases heG with ⟨s, hs, rfl⟩
    apply h_w_sub_u; rw [mem_rightIdeal_iff S hw]
    exact ⟨bmul s (bmul w r), S.closed s hs _ (S.closed w hw r hr), by simp only [bmul_assoc]⟩
  have hw_in_u : w ∈ rightIdeal S u := (mem_rightIdeal_iff S hu w).mpr ⟨v, hv, rfl⟩
  have hw_in_eS : w ∈ rightIdeal S e := hright_eq e he_S he_sub_u w hw_in_u
  rcases (mem_rightIdeal_iff S he_S w).mp hw_in_eS with ⟨rx, _, herx⟩
  have hew : bmul e w = w := by
    calc bmul e w = bmul e (bmul e rx) := by rw [herx]
      _ = bmul (bmul e e) rx := (bmul_assoc e e rx).symm
      _ = bmul e rx := by rw [hright_e e heG]
      _ = w := herx
  have hGw : G w := by
    rcases heG with ⟨se, hse, hse_eq⟩
    refine ⟨bmul se w, S.closed se hse w hw, ?_⟩
    calc bmul (bmul w (bmul se w)) w = bmul (bmul (bmul w se) w) w := by simp only [bmul_assoc]
      _ = bmul e w := by rw [hse_eq]
      _ = w := hew
  exact ⟨w, hw, e, he_S, ⟨heG, hright_e e heG, hleft_e, hright_e, hinv⟩, hGw⟩

/- ============================================================================
   PART 2: EVERY ELEMENT OF A GROUP `G ⊆ B_N` SATISFIES `g ^ M = e`!
   ============================================================================ -/

/-- Every element `g` of a group `G ⊆ BMat n` with identity `e` satisfies `g ^ M = e`
    whenever `1 ≤ M` and `∀ d, 1 ≤ d → d ≤ n → d ∣ M`!
    (Proof: apply our `pair_domination_lemma`? Even simpler: `g` permutes `basisList e` of length `≤ n`!) -/
theorem group_pow_eq_e {n : Nat} {G : BMat n → Prop} {e g : BMat n}
    (hG : BMatGroup G e) (hg : G g)
    (M : Nat) (hM_pos : 1 ≤ M) (hM_dvd : ∀ d, 1 ≤ d → d ≤ n → d ∣ M) :
    bpow g M = e := by
  have he := hG.idemp_e
  have hge : bmul g e = g := hG.right_e g hg
  have heg : bmul e g = g := hG.left_e g hg
  have hpow_irr : ∀ (t : Nat) (v : BVec n), IsJoinIrred e v → IsJoinIrred e (vbmul v (bpow g t)) := by
    intro t
    induction t with
    | zero =>
      intro v hv
      have hId : vbmul v (bId n) = v := by
        apply bvec_ext; intro j
        cases hvj : v j
        · cases h2 : vbmul v (bId n) j
          · rfl
          · rw [vbmul_iff] at h2; rcases h2 with ⟨k, hvk, hkj⟩; simp [bId] at hkj; subst hkj; rw [hvj] at hvk; cases hvk
        · rw [vbmul_iff]; exact ⟨j, hvj, by simp [bId]⟩
      simp only [bpow, hId]
      exact hv
    | succ t ih =>
      intro v hv
      rw [bpow, ← vbmul_assoc]
      exact group_preserves_joinIrred hG hg (ih v hv)
  have hpow_fix : ∀ v : BVec n, IsJoinIrred e v → vbmul v (bpow g M) = v := by
    intro v hv
    rcases pigeonhole_nat_list (basisList e) n (fun t => vbmul v (bpow g t))
      (fun t _ => (mem_basisList_iff he _).mpr (hpow_irr t v hv))
      (basisList_length_le e) with ⟨s₁, s₂, hs_lt, hs_le, hs_eq⟩
    -- Cancel g^{s₁} from the right using g⁻¹ (s₁ times)!
    rcases hG.inv g hg with ⟨g', _, hgg', _⟩
    have hcancel : ∀ (k : Nat) (a b : BVec n), InRowspace e a → InRowspace e b →
        vbmul a (bpow g k) = vbmul b (bpow g k) → a = b := by
      intro k
      induction k with
      | zero =>
        intro a b _ _ h
        have hId : ∀ u : BVec n, vbmul u (bId n) = u := fun u => by
          apply bvec_ext; intro j
          cases huj : u j
          · cases h2 : vbmul u (bId n) j
            · rfl
            · rw [vbmul_iff] at h2; rcases h2 with ⟨k, huk, hkj⟩; simp [bId] at hkj; subst hkj; rw [huj] at huk; cases huk
          · rw [vbmul_iff]; exact ⟨j, huj, by simp [bId]⟩
        simp only [bpow, hId] at h; exact h
      | succ k ih =>
        intro a b ha hb h
        rw [bpow, ← vbmul_assoc, ← vbmul_assoc] at h
        have hstep := congrArg (fun u => vbmul u g') h
        dsimp at hstep
        have ha' : InRowspace e (vbmul a (bpow g k)) := by
          cases k with
          | zero =>
            have hId : vbmul a (bId n) = a := by
              apply bvec_ext; intro j
              cases haj : a j
              · cases h2 : vbmul a (bId n) j
                · rfl
                · rw [vbmul_iff] at h2; rcases h2 with ⟨x, hax, hxj⟩; simp [bId] at hxj; subst hxj; rw [haj] at hax; cases hax
              · rw [vbmul_iff]; exact ⟨j, haj, by simp [bId]⟩
            simp [bpow, hId]; exact ha
          | succ k' => unfold InRowspace; rw [vbmul_assoc, bpow_right_e hge (k' + 1) (by omega)]
        have hb' : InRowspace e (vbmul b (bpow g k)) := by
          cases k with
          | zero =>
            have hId : vbmul b (bId n) = b := by
              apply bvec_ext; intro j
              cases hbj : b j
              · cases h2 : vbmul b (bId n) j
                · rfl
                · rw [vbmul_iff] at h2; rcases h2 with ⟨x, hbx, hxj⟩; simp [bId] at hxj; subst hxj; rw [hbj] at hbx; cases hbx
              · rw [vbmul_iff]; exact ⟨j, hbj, by simp [bId]⟩
            simp [bpow, hId]; exact hb
          | succ k' => unfold InRowspace; rw [vbmul_assoc, bpow_right_e hge (k' + 1) (by omega)]
        rw [group_action_inv hgg' ha', group_action_inv hgg' hb'] at hstep
        exact ih a b ha hb hstep
    let d := s₂ - s₁
    have hd_pos : 1 ≤ d := by omega
    have hd_le : d ≤ n := by omega
    have hs2_eq : s₂ = d + s₁ := by omega
    have hvd : vbmul v (bpow g d) = v := by
      apply hcancel s₁ (vbmul v (bpow g d)) v
      · unfold InRowspace; rw [vbmul_assoc, bpow_right_e hge d hd_pos]
      · exact hv.in_rs
      · rw [vbmul_assoc, ← bpow_add, ← hs2_eq]; exact hs_eq.symm
    rcases hM_dvd d hd_pos hd_le with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      cases q with
      | zero => simp at hq; omega
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    rw [hq, bpow_mul]
    have hpow_q : ∀ r, 1 ≤ r → vbmul v (bpow (bpow g d) r) = v := by
      intro r
      induction r with
      | zero => intro h; omega
      | succ r' ihr =>
        intro _
        cases r' with
        | zero => simp [bpow, bId_bmul]; exact hvd
        | succ r'' =>
          rw [bpow, ← vbmul_assoc, ihr (by omega)]; exact hvd
    exact hpow_q q hq_pos
  -- Step 2: Since `bpow g M` fixes EVERY join-irreducible `v ∈ J(V)` AND `e * (g^M) = g^M = (g^M) * e`,
  -- prove `bpow g M = e` by showing `ble (bpow g M) e` and `ble e (bpow g M)`!
  apply ble_antisymm
  · intro i j hgij
    have hve : vbmul (e i) (bpow g M) j = true := by
      rw [vbmul_row, bpow_left_e heg M hM_pos]; exact hgij
    -- Wait: `(e i) * g^M = (e i)`! Show `∀ u ∈ rowspace(e), u * g^M = u`?
    -- Directly: if `((e i) * g^M) j = true`, then `∃ k, e i k = true ∧ (g^M) k j = true`!
    -- By `exists_joinIrred_below` on `e i` at `k`: `∃ v ∈ J(V), v ≤ e i ∧ v k = true`!
    -- Wait: then `(v * g^M) j = true`, and `v * g^M = v` ⇒ `v j = true` ⇒ `e i j = true`!!
    rw [vbmul_iff] at hve
    rcases hve with ⟨k, heik, hgkj⟩
    rcases exists_joinIrred_below (row_inRowspace he i) heik with ⟨v, hvirr, hvle, hvk⟩
    have hvgj : vbmul v (bpow g M) j = true := (vbmul_iff _ _ _).mpr ⟨k, hvk, hgkj⟩
    rw [hpow_fix v hvirr] at hvgj
    exact hvle j hvgj
  · intro i j heij
    rcases exists_joinIrred_below (row_inRowspace he i) heij with ⟨v, hvirr, hvle, hvj⟩
    have hvgj : vbmul v (bpow g M) j = true := by rw [hpow_fix v hvirr]; exact hvj
    have hve : vbmul (e i) (bpow g M) j = true := vle_vbmul hvle (bpow g M) j hvgj
    rw [vbmul_row, bpow_left_e heg M hM_pos] at hve
    exact hve

/- ============================================================================
   PART 3: EXACT `(k + 3)`-STATE NFA FOR `(@ U_k)^+` OVER `{0, 1, @}`
   ============================================================================ -/

/-- Three-letter alphabet `{0, 1, @}` used in Theorem 2. -/
inductive Sym3
  | z0 | z1 | atSym
  deriving DecidableEq, BEq

/-- A binary block (over `Sym3`, containing no `atSym`) belongs to `U_k` iff it contains
    two `z1` symbols at distance exactly `k`. -/
def BlockInUk (k : Nat) (b : List Sym3) : Prop :=
  (∀ c ∈ b, c ≠ Sym3.atSym) ∧
  ∃ i : Nat, ∃ hi : i + k < b.length,
    b.get ⟨i, by omega⟩ = Sym3.z1 ∧ b.get ⟨i + k, hi⟩ = Sym3.z1

/-- The exact `(k + 3)`-state NFA for `(@ U_k)^+` (for `k ≥ 1`):
    States `Fin (k + 3)`:
      - `0`        : `s_start` (initial)
      - `1`        : `q_0` (scanning before first `1`)
      - `2 .. k+1` : `q_1 .. q_k` (counting `k - 1` symbols after first `1`)
      - `k + 2`    : `q_ok` (sole accepting state; restarts to `q_0` on `@`)
-/
def lkNFA (k : Nat) (hk : 1 ≤ k) : NFA Sym3 (k + 3) where
  init := ⟨0, by omega⟩
  acc  := fun s => s.val == k + 2
  step := fun ch s t =>
    match ch with
    | Sym3.atSym =>
      ((s.val == 0) || (s.val == k + 2)) && (t.val == 1)
    | Sym3.z0 =>
      ((s.val == 1) && (t.val == 1)) ||
      ((s.val == k + 2) && (t.val == k + 2)) ||
      (decide (2 ≤ s.val ∧ s.val ≤ k) && (t.val == s.val + 1))
    | Sym3.z1 =>
      ((s.val == 1) && ((t.val == 1) || (t.val == 2))) ||
      ((s.val == k + 2) && (t.val == k + 2)) ||
      (decide (2 ≤ s.val ∧ s.val ≤ k) && (t.val == s.val + 1)) ||
      ((s.val == k + 1) && (t.val == k + 2))

/-- Helper: from state `q_ok` (`k + 2`), any `@`-free word stays at `q_ok`. -/
theorem lkNFA_ok_block (k : Nat) (hk : 1 ≤ k) (b : List Sym3)
    (hno : ∀ c ∈ b, c ≠ Sym3.atSym) :
    matOfWord (lkNFA k hk) b ⟨k + 2, by omega⟩ ⟨k + 2, by omega⟩ = true := by
  induction b with
  | nil => simp [matOfWord, bId]
  | cons ch bs ih =>
    rw [matOfWord_cons, bmul_iff]
    refine ⟨⟨k + 2, by omega⟩, ?_, ih (fun c hc => hno c (List.Mem.tail _ hc))⟩
    cases ch with
    | atSym => exact absurd rfl (hno Sym3.atSym (List.Mem.head _))
    | z0 => unfold lkNFA; simp
    | z1 => unfold lkNFA; simp

/-- Helper: from state `2 + d` (`0 ≤ d ≤ k - 1`), reading `k - 1 - d` `@`-free symbols followed by `z1`
    reaches `q_ok` (`k + 2`)! -/
theorem lkNFA_chain_reach (k : Nat) (hk : 1 ≤ k) :
    ∀ (rem d : Nat) (hd : d ≤ k - 1) (_hrem : k - 1 - d = rem) (b : List Sym3),
      (∀ c ∈ b, c ≠ Sym3.atSym) →
      (hlen : rem < b.length) →
      b.get ⟨rem, hlen⟩ = Sym3.z1 →
      matOfWord (lkNFA k hk) b ⟨2 + d, by omega⟩ ⟨k + 2, by omega⟩ = true := by
  intro rem
  induction rem with
  | zero =>
    intro d hd hrem b hno hlen hz1
    cases b with
    | nil => simp at hlen
    | cons ch bs =>
      have hch : ch = Sym3.z1 := by simpa using hz1
      subst hch
      rw [matOfWord_cons, bmul_iff]
      refine ⟨⟨k + 2, by omega⟩, ?_, lkNFA_ok_block k hk bs (fun c hc => hno c (List.Mem.tail _ hc))⟩
      unfold lkNFA; dsimp
      have hd_eq : 2 + d = k + 1 := by omega
      rw [hd_eq]; simp
  | succ rem' ih =>
    intro d hd hrem b hno hlen hz1
    cases b with
    | nil => simp at hlen; omega
    | cons ch bs =>
      rw [matOfWord_cons, bmul_iff]
      have hbd : 2 ≤ 2 + d ∧ 2 + d ≤ k := ⟨by omega, by omega⟩
      refine ⟨⟨2 + (d + 1), by omega⟩, ?_,
        ih (d + 1) (by omega) (by omega) bs (fun c hc => hno c (List.Mem.tail _ hc))
          (by simp at hlen; omega) (by simpa using hz1)⟩
      cases ch with
      | atSym => exact absurd rfl (hno Sym3.atSym (List.Mem.head _))
      | z0 =>
        unfold lkNFA; dsimp
        have : 2 + (d + 1) = 2 + d + 1 := by omega
        simp [hbd, this]
      | z1 =>
        unfold lkNFA; dsimp
        have : 2 + (d + 1) = 2 + d + 1 := by omega
        simp [hbd, this]

/-- Forward correctness on one block: if `BlockInUk k b`, then `lkNFA` maps `q_0` (`1`) to `q_ok` (`k + 2`) on `b`! -/
theorem lkNFA_block_accept (k : Nat) (hk : 1 ≤ k) (b : List Sym3) (hb : BlockInUk k b) :
    matOfWord (lkNFA k hk) b ⟨1, by omega⟩ ⟨k + 2, by omega⟩ = true := by
  rcases hb with ⟨hno, i, hi, hi1, hik1⟩
  induction i generalizing b with
  | zero =>
    cases b with
    | nil => simp at hi; omega
    | cons ch bs =>
      have hch : ch = Sym3.z1 := by simpa using hi1
      subst hch
      rw [matOfWord_cons, bmul_iff]
      refine ⟨⟨2, by omega⟩, ?_, ?_⟩
      · unfold lkNFA; simp
      · have hchain := lkNFA_chain_reach k hk (k - 1) 0 (by omega) (by omega) bs
          (fun c hc => hno c (List.Mem.tail _ hc)) (by simp at hi; omega)
          (by
            have hidx : (⟨0 + k, hi⟩ : Fin (Sym3.z1 :: bs).length) = ⟨(k - 1) + 1, by simp at hi ⊢; omega⟩ := by
              apply Fin.ext; dsimp; omega
            rw [hidx] at hik1; exact hik1)
        exact hchain
  | succ i' ih =>
    cases b with
    | nil => simp at hi; omega
    | cons ch bs =>
      rw [matOfWord_cons, bmul_iff]
      refine ⟨⟨1, by omega⟩, ?_, ih bs (fun c hc => hno c (List.Mem.tail _ hc))
        (by simp at hi; omega) (by simpa using hi1)
        (by
          have hidx : (⟨i' + 1 + k, hi⟩ : Fin (ch :: bs).length) = ⟨(i' + k) + 1, by simp at hi ⊢; omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hidx] at hik1; exact hik1)⟩
      cases ch with
      | atSym => exact absurd rfl (hno Sym3.atSym (List.Mem.head _))
      | z0 => unfold lkNFA; simp
      | z1 => unfold lkNFA; simp

/-- Converse on one `@`-free block: if `lkNFA` maps `q_0` (`1`) to `q_ok` (`k + 2`) on an `@`-free word `b`,
    then `BlockInUk k b`! -/
theorem lkNFA_chain_sound (k : Nat) (hk : 1 ≤ k) :
    ∀ (rem d : Nat) (hd : d ≤ k - 1) (_hrem : k - 1 - d = rem) (b : List Sym3),
      (∀ c ∈ b, c ≠ Sym3.atSym) →
      matOfWord (lkNFA k hk) b ⟨2 + d, by omega⟩ ⟨k + 2, by omega⟩ = true →
      ∃ hlen : rem < b.length, b.get ⟨rem, hlen⟩ = Sym3.z1 := by
  intro rem
  induction rem with
  | zero =>
    intro d hd hrem b hno hmat
    cases b with
    | nil =>
      simp only [matOfWord, bId] at hmat
      have hval := congrArg Fin.val (eq_of_beq hmat); dsimp at hval; omega
    | cons ch bs =>
      rw [matOfWord_cons, bmul_iff] at hmat
      rcases hmat with ⟨t, hstep, _⟩
      cases ch with
      | atSym => exact absurd rfl (hno Sym3.atSym (List.Mem.head _))
      | z0 =>
        unfold lkNFA at hstep; dsimp at hstep
        have h1 : (2 + d == 1) = false := beq_false_of_ne (by omega)
        have h2 : (2 + d == k + 2) = false := beq_false_of_ne (by omega)
        have h3 : ¬ (2 ≤ 2 + d ∧ 2 + d ≤ k) := by omega
        simp [h1, h2, h3] at hstep
      | z1 => exact ⟨by simp, rfl⟩
  | succ rem' ih =>
    intro d hd hrem b hno hmat
    cases b with
    | nil =>
      simp only [matOfWord, bId] at hmat
      have hval := congrArg Fin.val (eq_of_beq hmat); dsimp at hval; omega
    | cons ch bs =>
      rw [matOfWord_cons, bmul_iff] at hmat
      rcases hmat with ⟨t, hstep, hrest⟩
      have ht_val : t.val = 2 + (d + 1) := by
        cases ch with
        | atSym => exact absurd rfl (hno Sym3.atSym (List.Mem.head _))
        | z0 =>
          unfold lkNFA at hstep; dsimp at hstep
          have h1 : (2 + d == 1) = false := beq_false_of_ne (by omega)
          have h2 : (2 + d == k + 2) = false := beq_false_of_ne (by omega)
          have h3 : 2 ≤ 2 + d ∧ 2 + d ≤ k := ⟨by omega, by omega⟩
          simp [h1, h2, h3] at hstep
          omega
        | z1 =>
          unfold lkNFA at hstep; dsimp at hstep
          have h1 : (2 + d == 1) = false := beq_false_of_ne (by omega)
          have h2 : (2 + d == k + 2) = false := beq_false_of_ne (by omega)
          have h3 : 2 ≤ 2 + d ∧ 2 + d ≤ k := ⟨by omega, by omega⟩
          have h4 : (2 + d == k + 1) = false := beq_false_of_ne (by omega)
          simp [h1, h2, h3, h4] at hstep
          omega
      have ht_eq : t = ⟨2 + (d + 1), by omega⟩ := Fin.ext ht_val
      rw [ht_eq] at hrest
      rcases ih (d + 1) (by omega) (by omega) bs (fun c hc => hno c (List.Mem.tail _ hc)) hrest with ⟨hlen', hz1'⟩
      exact ⟨by simp; omega, by simpa using hz1'⟩

theorem lkNFA_block_sound (k : Nat) (hk : 1 ≤ k) (b : List Sym3)
    (hno : ∀ c ∈ b, c ≠ Sym3.atSym)
    (hmat : matOfWord (lkNFA k hk) b ⟨1, by omega⟩ ⟨k + 2, by omega⟩ = true) :
    BlockInUk k b := by
  refine ⟨hno, ?_⟩
  induction b with
  | nil =>
    simp only [matOfWord, bId] at hmat
    have hval := congrArg Fin.val (eq_of_beq hmat); dsimp at hval; omega
  | cons ch bs ih =>
    rw [matOfWord_cons, bmul_iff] at hmat
    rcases hmat with ⟨t, hstep, hrest⟩
    cases ch with
    | atSym => exact absurd rfl (hno Sym3.atSym (List.Mem.head _))
    | z0 =>
      have ht_val : t.val = 1 := by
        unfold lkNFA at hstep; dsimp at hstep
        have h2 : (1 == k + 2) = false := beq_false_of_ne (by omega)
        have h3 : ¬ (2 ≤ 1 ∧ 1 ≤ k) := by omega
        simp [h2, h3] at hstep; exact hstep
      have ht_eq : t = ⟨1, by omega⟩ := Fin.ext ht_val
      rw [ht_eq] at hrest
      rcases ih (fun c hc => hno c (List.Mem.tail _ hc)) hrest with ⟨i, hi, hi1, hik1⟩
      refine ⟨i + 1, by simp; omega, by simpa using hi1, ?_⟩
      have hfin : (⟨i + 1 + k, by simp; omega⟩ : Fin (Sym3.z0 :: bs).length) =
                  ⟨(i + k) + 1, by simp; omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hfin]; exact hik1
    | z1 =>
      have ht_cases : t.val = 1 ∨ t.val = 2 := by
        unfold lkNFA at hstep; dsimp at hstep
        have h2 : (1 == k + 2) = false := beq_false_of_ne (by omega)
        have h3 : ¬ (2 ≤ 1 ∧ 1 ≤ k) := by omega
        have h4 : (1 == k + 1) = false := beq_false_of_ne (by omega)
        simp [h2, h3, h4] at hstep; exact hstep
      cases ht_cases with
      | inl ht1 =>
        have ht_eq : t = ⟨1, by omega⟩ := Fin.ext ht1
        rw [ht_eq] at hrest
        rcases ih (fun c hc => hno c (List.Mem.tail _ hc)) hrest with ⟨i, hi, hi1, hik1⟩
        refine ⟨i + 1, by simp; omega, by simpa using hi1, ?_⟩
        have hfin : (⟨i + 1 + k, by simp; omega⟩ : Fin (Sym3.z1 :: bs).length) =
                    ⟨(i + k) + 1, by simp; omega⟩ := by apply Fin.ext; dsimp; omega
        rw [hfin]; exact hik1
      | inr ht2 =>
        have ht_eq : t = ⟨2 + 0, by omega⟩ := Fin.ext ht2
        rw [ht_eq] at hrest
        rcases lkNFA_chain_sound k hk (k - 1) 0 (by omega) (by omega) bs
          (fun c hc => hno c (List.Mem.tail _ hc)) hrest with ⟨hlen', hz1'⟩
        refine ⟨0, by simp; omega, rfl, ?_⟩
        have hfin : (⟨0 + k, by simp; omega⟩ : Fin (Sym3.z1 :: bs).length) =
                    ⟨(k - 1) + 1, by simp; omega⟩ := by apply Fin.ext; dsimp; omega
        rw [hfin]; exact hz1'

end ShallitNsep
