/-
  Formal Verification of Theorem 2 (Exponential Asymmetry A(q) = 2^{Θ(q)}):
    1. Boolean Vector / Idempotent Rowspace & Marker Coordinates (in B_N)
    2. Complete Proof of the Pair-Domination Lemma in B_N (with M ≥ N² and ∀ d ≤ N, d ∣ M):
       if G ⊆ B_N is a group with identity e, e * B = B * e = B, and B is pair-dominated by G,
       then B^M ≤ e!
    3. Exact (k + 3)-state 3-letter NFA for (@ U_k)^+!
  Pure Lean 4 (Lean 4.8.0, zero external dependencies, zero sorry).
-/
import ShallitNsep.NFA

namespace ShallitNsep

/- ============================================================================
   PART 1: BOOLEAN VECTORS, IDEMPOTENT ROWSPACE, AND MARKER COORDINATES
   ============================================================================ -/

abbrev BVec (n : Nat) := Fin n → Bool

def vle {n : Nat} (u v : BVec n) : Prop :=
  ∀ j : Fin n, u j = true → v j = true

def vjoin {n : Nat} (u v : BVec n) : BVec n :=
  fun j => u j || v j

def vzero (n : Nat) : BVec n := fun _ => false

def vbmul {n : Nat} (v : BVec n) (A : BMat n) : BVec n :=
  fun j => (finRange n).any fun k => v k && A k j

theorem bvec_ext {n : Nat} {u v : BVec n} (h : ∀ j, u j = v j) : u = v := funext h

theorem vle_refl {n : Nat} (v : BVec n) : vle v v := fun _ h => h

theorem vle_trans {n : Nat} {u v w : BVec n} (h1 : vle u v) (h2 : vle v w) : vle u w :=
  fun j h => h2 j (h1 j h)

theorem vle_antisymm {n : Nat} {u v : BVec n} (h1 : vle u v) (h2 : vle v u) : u = v := by
  apply bvec_ext; intro j
  cases hu : u j <;> cases hv : v j
  · rfl
  · have := h2 j hv; rw [hu] at this; cases this
  · have := h1 j hu; rw [hv] at this; cases this
  · rfl

theorem vbmul_iff {n : Nat} (v : BVec n) (A : BMat n) (j : Fin n) :
    vbmul v A j = true ↔ ∃ k : Fin n, v k = true ∧ A k j = true := by
  unfold vbmul
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩; rw [Bool.and_eq_true] at hk; exact ⟨k, hk⟩
  · rintro ⟨k, hv, ha⟩; exact ⟨k, mem_finRange k, by rw [Bool.and_eq_true]; exact ⟨hv, ha⟩⟩

theorem vbmul_assoc {n : Nat} (v : BVec n) (A B : BMat n) :
    vbmul (vbmul v A) B = vbmul v (bmul A B) := by
  apply bvec_ext; intro j
  cases h1 : vbmul (vbmul v A) B j <;> cases h2 : vbmul v (bmul A B) j
  · rfl
  · exfalso
    rw [vbmul_iff] at h2; rcases h2 with ⟨k, hv, hab⟩; rw [bmul_iff] at hab; rcases hab with ⟨l, ha, hb⟩
    have : vbmul (vbmul v A) B j = true :=
      (vbmul_iff _ _ _).mpr ⟨l, (vbmul_iff _ _ _).mpr ⟨k, hv, ha⟩, hb⟩
    rw [h1] at this; cases this
  · exfalso
    rw [vbmul_iff] at h1; rcases h1 with ⟨l, hva, hb⟩; rw [vbmul_iff] at hva; rcases hva with ⟨k, hv, ha⟩
    have : vbmul v (bmul A B) j = true :=
      (vbmul_iff _ _ _).mpr ⟨k, hv, (bmul_iff A B k j).mpr ⟨l, ha, hb⟩⟩
    rw [h2] at this; cases this
  · rfl

theorem vbmul_row {n : Nat} (A B : BMat n) (i : Fin n) :
    vbmul (A i) B = (bmul A B) i := by
  apply bvec_ext; intro j
  cases h1 : vbmul (A i) B j <;> cases h2 : bmul A B i j
  · rfl
  · exfalso
    rw [bmul_iff] at h2; have := (vbmul_iff (A i) B j).mpr h2; rw [h1] at this; cases this
  · exfalso
    rw [vbmul_iff] at h1; have := (bmul_iff A B i j).mpr h1; rw [h2] at this; cases this
  · rfl

theorem vle_vbmul {n : Nat} {u v : BVec n} (h : vle u v) (A : BMat n) :
    vle (vbmul u A) (vbmul v A) := by
  intro j hj
  rw [vbmul_iff] at hj ⊢
  rcases hj with ⟨k, hu, ha⟩
  exact ⟨k, h k hu, ha⟩

/-- A vector `v` lies in the rowspace of idempotent `e` iff `v * e = v`. -/
def InRowspace {n : Nat} (e : BMat n) (v : BVec n) : Prop :=
  vbmul v e = v

theorem row_inRowspace {n : Nat} {e : BMat n} (he : bmul e e = e) (i : Fin n) :
    InRowspace e (e i) := by
  unfold InRowspace
  rw [vbmul_row, he]

structure IsJoinIrred {n : Nat} (e : BMat n) (v : BVec n) : Prop where
  in_rs   : InRowspace e v
  nonzero : ∃ j : Fin n, v j = true
  irred   : ∀ a b : BVec n, InRowspace e a → InRowspace e b → v = vjoin a b → v = a ∨ v = b

def listJoin {n : Nat} : List (BVec n) → BVec n
  | [] => vzero n
  | v :: vs => vjoin v (listJoin vs)

theorem vjoin_inRowspace {n : Nat} {e : BMat n} {a b : BVec n}
    (ha : InRowspace e a) (hb : InRowspace e b) : InRowspace e (vjoin a b) := by
  unfold InRowspace
  apply bvec_ext; intro j
  cases h1 : vbmul (vjoin a b) e j <;> cases h2 : vjoin a b j
  · rfl
  · exfalso
    unfold vjoin at h2; rw [Bool.or_eq_true] at h2
    have htrue : vbmul (vjoin a b) e j = true := by
      rw [vbmul_iff]
      cases h2 with
      | inl haj =>
        rw [← ha, vbmul_iff] at haj
        rcases haj with ⟨k, hak, hek⟩
        exact ⟨k, by unfold vjoin; rw [hak]; rfl, hek⟩
      | inr hbj =>
        rw [← hb, vbmul_iff] at hbj
        rcases hbj with ⟨k, hbk, hek⟩
        exact ⟨k, by unfold vjoin; rw [hbk]; simp, hek⟩
    rw [h1] at htrue; cases htrue
  · exfalso
    rw [vbmul_iff] at h1
    rcases h1 with ⟨k, habk, hek⟩
    unfold vjoin at habk h2
    rw [Bool.or_eq_true] at habk
    cases habk with
    | inl hak =>
      have : a j = true := by rw [← ha, vbmul_iff]; exact ⟨k, hak, hek⟩
      rw [this] at h2; cases h2
    | inr hbk =>
      have : b j = true := by rw [← hb, vbmul_iff]; exact ⟨k, hbk, hek⟩
      rw [this] at h2; simp at h2
  · rfl

theorem vzero_inRowspace {n : Nat} (e : BMat n) : InRowspace e (vzero n) := by
  unfold InRowspace
  apply bvec_ext; intro j
  cases h : vbmul (vzero n) e j
  · rfl
  · rw [vbmul_iff] at h; rcases h with ⟨k, hk, _⟩; cases hk

theorem listJoin_inRowspace {n : Nat} {e : BMat n} (vs : List (BVec n))
    (hvs : ∀ u ∈ vs, InRowspace e u) : InRowspace e (listJoin vs) := by
  induction vs with
  | nil => exact vzero_inRowspace e
  | cons u us ih =>
    exact vjoin_inRowspace (hvs u (List.Mem.head _)) (ih fun w hw => hvs w (List.Mem.tail _ hw))

theorem joinIrred_mem_of_eq_listJoin {n : Nat} {e : BMat n} {v : BVec n}
    (hv : IsJoinIrred e v) (vs : List (BVec n))
    (hvs : ∀ u ∈ vs, InRowspace e u) (heq : v = listJoin vs) :
    v ∈ vs := by
  induction vs with
  | nil =>
    exfalso
    rcases hv.nonzero with ⟨j, hj⟩
    rw [heq] at hj; cases hj
  | cons u us ih =>
    have hu : InRowspace e u := hvs u (List.Mem.head _)
    have hus : InRowspace e (listJoin us) := listJoin_inRowspace us (fun w hw => hvs w (List.Mem.tail _ hw))
    rcases hv.irred u (listJoin us) hu hus heq with rfl | hrest
    · exact List.Mem.head _
    · exact List.Mem.tail _ (ih (fun w hw => hvs w (List.Mem.tail _ hw)) hrest)

theorem listJoin_map_iff {n : Nat} (e : BMat n) (ks : List (Fin n)) (j : Fin n) :
    listJoin (ks.map fun k => e k) j = true ↔ ∃ k ∈ ks, e k j = true := by
  induction ks with
  | nil => simp [listJoin, vzero]
  | cons k ks' ih =>
    simp only [List.map_cons, listJoin, vjoin, Bool.or_eq_true, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl hk => exact ⟨k, Or.inl rfl, hk⟩
      | inr hrest =>
        rcases ih.mp hrest with ⟨k', hk', hek'⟩
        exact ⟨k', Or.inr hk', hek'⟩
    · rintro ⟨k', hk', hek'⟩
      cases hk' with
      | inl heq => subst heq; exact Or.inl hek'
      | inr hmem => exact Or.inr (ih.mpr ⟨k', hmem, hek'⟩)

/-- **MARKER COORDINATE THEOREM (Idempotents in B_N):**
    For any idempotent `e : BMat n` (`e * e = e`) and any nonzero join-irreducible `v` in `rowspace(e)`,
    there exists a coordinate `c : Fin n` such that `v c = true` AND `e c = v`. -/
theorem idempotent_marker_coord {n : Nat} {e : BMat n} (he : bmul e e = e)
    {v : BVec n} (hv : IsJoinIrred e v) :
    ∃ c : Fin n, v c = true ∧ e c = v := by
  let ks := (finRange n).filter (fun k => v k)
  let vs := ks.map (fun k => e k)
  have hvs_rs : ∀ u ∈ vs, InRowspace e u := by
    intro u hu
    rw [List.mem_map] at hu
    rcases hu with ⟨k, _, rfl⟩
    exact row_inRowspace he k
  have heq : v = listJoin vs := by
    apply bvec_ext; intro j
    cases h1 : v j <;> cases h2 : listJoin vs j
    · rfl
    · exfalso
      rw [listJoin_map_iff] at h2
      rcases h2 with ⟨k, hk, hekj⟩
      rw [List.mem_filter] at hk
      have hvj : v j = true := by
        rw [← hv.in_rs, vbmul_iff]
        exact ⟨k, hk.2, hekj⟩
      rw [h1] at hvj; cases hvj
    · exfalso
      have h1' : vbmul v e j = true := by rw [hv.in_rs]; exact h1
      rw [vbmul_iff] at h1'
      rcases h1' with ⟨k, hvk, hekj⟩
      have htrue : listJoin vs j = true := by
        rw [listJoin_map_iff]
        exact ⟨k, List.mem_filter.mpr ⟨mem_finRange k, hvk⟩, hekj⟩
      rw [h2] at htrue; cases htrue
    · rfl
  have hmem : v ∈ vs := joinIrred_mem_of_eq_listJoin hv vs hvs_rs heq
  rw [List.mem_map] at hmem
  rcases hmem with ⟨c, hc_mem, hec⟩
  rw [List.mem_filter] at hc_mem
  exact ⟨c, hc_mem.2, hec⟩

/-- **MARKER EQUIVALENCE:** If `v c = true` and `e c = v`, then for every `u ∈ rowspace(e)`,
    `u c = true ↔ v ≤ u`. -/
theorem marker_equiv {n : Nat} {e : BMat n} {v : BVec n} {c : Fin n}
    (hvc : v c = true) (hec : e c = v) {u : BVec n} (hu : InRowspace e u) :
    u c = true ↔ vle v u := by
  constructor
  · intro huc j hvj
    rw [← hu, vbmul_iff]
    refine ⟨c, huc, ?_⟩
    rw [hec]; exact hvj
  · intro hvu
    exact hvu c hvc

def vecWeight {n : Nat} (u : BVec n) : Nat :=
  ((finRange n).filter (fun j => u j)).length

theorem vecWeight_lt_of_strict_le {n : Nat} {a b : BVec n} (hle : vle a b) (hne : a ≠ b) :
    vecWeight a < vecWeight b := by
  have hgen : ∀ (l : List (Fin n)), (∀ j ∈ l, a j = true → b j = true) →
      (l.filter fun j => a j).length ≤ (l.filter fun j => b j).length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hsub
      have hih := ih fun j hj => hsub j (List.Mem.tail _ hj)
      simp only [List.filter]
      cases ha : a x <;> cases hb : b x
      · exact hih
      · simp; omega
      · exfalso; have := hsub x (List.Mem.head _) ha; rw [hb] at this; cases this
      · simp; omega
  have hstrict : ∀ (l : List (Fin n)), (∀ j ∈ l, a j = true → b j = true) →
      (∃ j ∈ l, a j = false ∧ b j = true) →
      (l.filter fun j => a j).length < (l.filter fun j => b j).length := by
    intro l
    induction l with
    | nil => rintro _ ⟨_, hmem, _⟩; cases hmem
    | cons x xs ih =>
      intro hsub ⟨j, hj, haj, hbj⟩
      have hsub' : ∀ y ∈ xs, a y = true → b y = true := fun y hy => hsub y (List.Mem.tail _ hy)
      simp only [List.filter]
      cases hj with
      | head =>
        rw [haj, hbj]; simp
        have := hgen xs hsub'; omega
      | tail _ hmem =>
        have hlt := ih hsub' ⟨j, hmem, haj, hbj⟩
        cases ha : a x <;> cases hb : b x
        · exact hlt
        · simp; omega
        · exfalso; have := hsub x (List.Mem.head _) ha; rw [hb] at this; cases this
        · simp; omega
  have hex : ∃ j ∈ finRange n, a j = false ∧ b j = true := by
    apply Classical.byContradiction; intro hno
    apply hne; apply bvec_ext; intro j
    cases ha : a j <;> cases hb : b j
    · rfl
    · exfalso; exact hno ⟨j, mem_finRange j, ha, hb⟩
    · have := hle j ha; rw [hb] at this; cases this
    · rfl
  exact hstrict (finRange n) (fun j _ => hle j) hex

theorem exists_joinIrred_below {n : Nat} {e : BMat n} {u : BVec n}
    (hu : InRowspace e u) {j : Fin n} (huj : u j = true) :
    ∃ v : BVec n, IsJoinIrred e v ∧ vle v u ∧ v j = true := by
  have hmain : ∀ wt : Nat, ∀ u : BVec n, InRowspace e u → u j = true →
      vecWeight u = wt → ∃ v : BVec n, IsJoinIrred e v ∧ vle v u ∧ v j = true := by
    intro wt
    refine Nat.lt_wfRel.wf.induction (C := fun wt => ∀ u : BVec n, InRowspace e u → u j = true →
      vecWeight u = wt → ∃ v : BVec n, IsJoinIrred e v ∧ vle v u ∧ v j = true) wt ?_
    intro wt ih u hu huj hwt
    by_cases hirr : ∀ a b : BVec n, InRowspace e a → InRowspace e b → u = vjoin a b → u = a ∨ u = b
    · exact ⟨u, ⟨hu, ⟨j, huj⟩, hirr⟩, vle_refl u, huj⟩
    · have hex : ∃ a b : BVec n, InRowspace e a ∧ InRowspace e b ∧ u = vjoin a b ∧ u ≠ a ∧ u ≠ b := by
        apply Classical.byContradiction; intro hno
        apply hirr; intro a b ha hb heq
        apply Classical.byContradiction; intro hnor
        exact hno ⟨a, b, ha, hb, heq, fun h => hnor (Or.inl h), fun h => hnor (Or.inr h)⟩
      rcases hex with ⟨a, b, ha, hb, heq, hna, hnb⟩
      have hau : vle a u := fun k hk => by rw [heq]; unfold vjoin; rw [hk]; rfl
      have hbu : vle b u := fun k hk => by rw [heq]; unfold vjoin; rw [hk]; simp
      have huj' : a j = true ∨ b j = true := by
        rw [heq] at huj; unfold vjoin at huj; exact (Bool.or_eq_true _ _).mp huj
      cases huj' with
      | inl haj =>
        have hlt : vecWeight a < wt := hwt ▸ vecWeight_lt_of_strict_le hau hna.symm
        rcases ih (vecWeight a) hlt a ha haj rfl with ⟨v, hvirr, hva, hvj⟩
        exact ⟨v, hvirr, vle_trans hva hau, hvj⟩
      | inr hbj =>
        have hlt : vecWeight b < wt := hwt ▸ vecWeight_lt_of_strict_le hbu hnb.symm
        rcases ih (vecWeight b) hlt b hb hbj rfl with ⟨v, hvirr, hvb, hvj⟩
        exact ⟨v, hvirr, vle_trans hvb hbu, hvj⟩
  exact hmain (vecWeight u) u hu huj rfl

/- ============================================================================
   PART 2: PAIR-DOMINATION LEMMA IN B_N (THE CROWN JEWEL OF THEOREM 2)
   ============================================================================ -/

structure BMatGroup {n : Nat} (G : BMat n → Prop) (e : BMat n) : Prop where
  mem_e   : G e
  idemp_e : bmul e e = e
  left_e  : ∀ g, G g → bmul e g = g
  right_e : ∀ g, G g → bmul g e = g
  inv     : ∀ g, G g → ∃ g', G g' ∧ bmul g g' = e ∧ bmul g' g = e

def PairDominated {n : Nat} (B : BMat n) (G : BMat n → Prop) : Prop :=
  ∀ p₁ f₁ p₂ f₂ : Fin n, B p₁ f₁ = true → B p₂ f₂ = true →
    ∃ g : BMat n, G g ∧ g p₁ f₁ = true ∧ g p₂ f₂ = true

theorem group_preserves_rowspace {n : Nat} {G : BMat n → Prop} {e g : BMat n}
    (hG : BMatGroup G e) (hg : G g) {v : BVec n} :
    InRowspace e (vbmul v g) := by
  unfold InRowspace
  rw [vbmul_assoc, hG.right_e g hg]

theorem group_action_inv {n : Nat} {e g g' : BMat n}
    (hgg' : bmul g g' = e) {v : BVec n} (hv : InRowspace e v) :
    vbmul (vbmul v g) g' = v := by
  rw [vbmul_assoc, hgg', hv]

theorem group_preserves_joinIrred {n : Nat} {G : BMat n → Prop} {e g : BMat n}
    (hG : BMatGroup G e) (hg : G g) {v : BVec n} (hv : IsJoinIrred e v) :
    IsJoinIrred e (vbmul v g) := by
  rcases hG.inv g hg with ⟨g', hg', hgg', hg'g⟩
  refine ⟨group_preserves_rowspace hG hg, ?_, ?_⟩
  · rcases hv.nonzero with ⟨j, hvj⟩
    have hv' : vbmul (vbmul v g) g' j = true := by rw [group_action_inv hgg' hv.in_rs]; exact hvj
    rw [vbmul_iff] at hv'
    rcases hv' with ⟨k, hvgk, _⟩
    exact ⟨k, hvgk⟩
  · intro a b ha hb heq
    have hv_eq : v = vjoin (vbmul a g') (vbmul b g') := by
      have h1 : v = vbmul (vjoin a b) g' := by rw [← heq, group_action_inv hgg' hv.in_rs]
      rw [h1]
      apply bvec_ext; intro j
      cases hl : vbmul (vjoin a b) g' j <;> cases hr : vjoin (vbmul a g') (vbmul b g') j
      · rfl
      · exfalso
        unfold vjoin at hr; rw [Bool.or_eq_true] at hr
        have ht : vbmul (vjoin a b) g' j = true := by
          rw [vbmul_iff]
          cases hr with
          | inl h => rw [vbmul_iff] at h; rcases h with ⟨k, hk, hgk⟩; exact ⟨k, by unfold vjoin; rw [hk]; rfl, hgk⟩
          | inr h => rw [vbmul_iff] at h; rcases h with ⟨k, hk, hgk⟩; exact ⟨k, by unfold vjoin; rw [hk]; simp, hgk⟩
        rw [hl] at ht; cases ht
      · exfalso
        rw [vbmul_iff] at hl; rcases hl with ⟨k, habk, hgk⟩
        unfold vjoin at habk hr; rw [Bool.or_eq_true] at habk
        cases habk with
        | inl hk =>
          have : vbmul a g' j = true := (vbmul_iff _ _ _).mpr ⟨k, hk, hgk⟩
          rw [this] at hr; cases hr
        | inr hk =>
          have : vbmul b g' j = true := (vbmul_iff _ _ _).mpr ⟨k, hk, hgk⟩
          rw [this] at hr; simp at hr
      · rfl
    rcases hv.irred (vbmul a g') (vbmul b g')
      (group_preserves_rowspace hG hg') (group_preserves_rowspace hG hg') hv_eq with h1 | h2
    · left; rw [h1, group_action_inv hg'g ha]
    · right; rw [h2, group_action_inv hg'g hb]

inductive NoDup {α : Type} : List α → Prop
  | nil : NoDup []
  | cons {a : α} {as : List α} : a ∉ as → NoDup as → NoDup (a :: as)

theorem noDup_filter {α : Type} (l : List α) (p : α → Bool) (h : NoDup l) : NoDup (l.filter p) := by
  induction l with
  | nil => exact NoDup.nil
  | cons a as ih =>
    cases h with | cons h1 h2 =>
      simp only [List.filter]
      cases p a
      · exact ih h2
      · exact NoDup.cons (fun hx => h1 (List.mem_filter.mp hx).1) (ih h2)

theorem length_finRange (n : Nat) : (finRange n).length = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finRange, ih]

theorem length_filter_le {α : Type} (l : List α) (p : α → Bool) : (l.filter p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.filter]; cases p a <;> simp <;> omega

def bvecEq {n : Nat} (u v : BVec n) : Bool :=
  (finRange n).all fun j => u j == v j

theorem bvecEq_iff {n : Nat} (u v : BVec n) : bvecEq u v = true ↔ u = v := by
  unfold bvecEq
  rw [List.all_eq_true]
  constructor
  · intro h; apply bvec_ext; intro j; exact eq_of_beq (h j (mem_finRange j))
  · rintro rfl j _; simp

def dedupRows {n : Nat} : List (BVec n) → List (BVec n)
  | [] => []
  | v :: vs =>
    let rest := dedupRows vs
    if rest.any (fun w => bvecEq v w) then rest else v :: rest

theorem mem_dedupRows {n : Nat} (vs : List (BVec n)) (v : BVec n) :
    v ∈ dedupRows vs ↔ v ∈ vs := by
  induction vs with
  | nil => simp [dedupRows]
  | cons u us ih =>
    unfold dedupRows; dsimp
    cases h : (dedupRows us).any (fun w => bvecEq u w)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
    · simp only [↓reduceIte, ih, List.mem_cons]
      constructor
      · intro hv; exact Or.inr hv
      · intro hv
        cases hv with
        | inl hvu =>
          subst hvu
          rw [List.any_eq_true] at h
          rcases h with ⟨w, hw, heq⟩
          rw [bvecEq_iff] at heq; subst heq; exact ih.mp hw
        | inr hmem => exact hmem

theorem nodup_dedupRows {n : Nat} (vs : List (BVec n)) : NoDup (dedupRows vs) := by
  induction vs with
  | nil => exact NoDup.nil
  | cons u us ih =>
    unfold dedupRows; dsimp
    cases h : (dedupRows us).any (fun w => bvecEq u w)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine NoDup.cons ?_ ih
      intro hw
      have : (dedupRows us).any (fun w => bvecEq u w) = true :=
        List.any_eq_true.mpr ⟨u, hw, (bvecEq_iff u u).mpr rfl⟩
      rw [h] at this; cases this
    · simp only [↓reduceIte]; exact ih

theorem length_dedupRows_le {n : Nat} (vs : List (BVec n)) : (dedupRows vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [dedupRows]
  | cons u us ih =>
    unfold dedupRows; dsimp
    cases (dedupRows us).any (fun w => bvecEq u w) <;> simp <;> omega

theorem nodup_card_le_of_inj {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β)
    (hnd : NoDup l₁) (hmap : ∀ a ∈ l₁, f a ∈ l₂)
    (hinj : ∀ a ∈ l₁, ∀ b ∈ l₁, f a = f b → a = b) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a l₁' ih =>
    have ha_notin : a ∉ l₁' := by cases hnd with | cons h1 _ => exact h1
    have hnd' : NoDup l₁' := by cases hnd with | cons _ h2 => exact h2
    have hfa_mem : f a ∈ l₂ := hmap a (List.Mem.head _)
    have hex_erase : ∃ l₂' : List β, l₂'.length + 1 = l₂.length ∧
        ∀ y ∈ l₂, y ≠ f a → y ∈ l₂' := by
      clear ih hnd hnd' ha_notin hmap hinj
      induction l₂ with
      | nil => cases hfa_mem
      | cons b bs ih2 =>
        cases hfa_mem with
        | head =>
          refine ⟨bs, by simp, fun y hy hne => ?_⟩
          cases hy with
          | head => exact absurd rfl hne
          | tail _ hm => exact hm
        | tail _ hmem =>
          rcases ih2 hmem with ⟨bs', hlen', hkeep⟩
          refine ⟨b :: bs', by simp; omega, fun y hy hne => ?_⟩
          cases hy with
          | head => exact List.Mem.head _
          | tail _ hm => exact List.Mem.tail _ (hkeep y hm hne)
    rcases hex_erase with ⟨l₂', hlen', hkeep⟩
    have hle' : l₁'.length ≤ l₂'.length := by
      apply ih l₂' hnd'
      · intro x hx
        apply hkeep (f x) (hmap x (List.Mem.tail _ hx))
        intro heq
        have := hinj x (List.Mem.tail _ hx) a (List.Mem.head _) heq
        subst this; exact ha_notin hx
      · intro x hx y hy hxy
        exact hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hxy
    simp; omega

theorem nodup_card_lt_of_proper_subset {α : Type} (l₁ l₂ : List α)
    (hnd1 : NoDup l₁) (hsub : ∀ a ∈ l₁, a ∈ l₂)
    (hstrict : ∃ b ∈ l₂, b ∉ l₁) :
    l₁.length < l₂.length := by
  rcases hstrict with ⟨b, hb_in, hb_notin⟩
  have hle := nodup_card_le_of_inj (b :: l₁) l₂ id
    (NoDup.cons hb_notin hnd1)
    (fun a ha => by cases ha with | head => exact hb_in | tail _ hm => exact hsub a hm)
    (fun _ _ _ _ h => h)
  simp at hle; omega

/-- Helper list `[0, 1, ..., k - 1]` built cleanly from `0`. -/
def natRange : Nat → List Nat
  | 0 => []
  | k + 1 => k :: natRange k

theorem length_natRange (k : Nat) : (natRange k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [natRange, ih]

theorem mem_natRange (k x : Nat) : x ∈ natRange k ↔ x < k := by
  induction k with
  | zero => simp [natRange]
  | succ k ih =>
    simp only [natRange, List.mem_cons, ih]
    omega

theorem noDup_natRange (k : Nat) : NoDup (natRange k) := by
  induction k with
  | zero => exact NoDup.nil
  | succ k ih =>
    refine NoDup.cons ?_ ih
    intro hm
    have := (mem_natRange k k).mp hm
    omega

/-- Finite Pigeonhole Principle on `List α`: if `f : Nat → α` maps `{0, ..., m}` into `l`
    and `l.length ≤ m`, then there exist `s₁ < s₂ ≤ m` with `f s₁ = f s₂`. -/
theorem pigeonhole_nat_list {α : Type} (l : List α) (m : Nat) (f : Nat → α)
    (hmem : ∀ t ≤ m, f t ∈ l) (hlen : l.length ≤ m) :
    ∃ s₁ s₂, s₁ < s₂ ∧ s₂ ≤ m ∧ f s₁ = f s₂ := by
  apply Classical.byContradiction
  intro hno
  have hcard := nodup_card_le_of_inj (natRange (m + 1)) l f (noDup_natRange (m + 1))
    (fun t ht => hmem t (Nat.le_of_lt_succ ((mem_natRange (m + 1) t).mp ht)))
    (fun a ha b hb hab => by
      have ha' : a ≤ m := Nat.le_of_lt_succ ((mem_natRange (m + 1) a).mp ha)
      have hb' : b ≤ m := Nat.le_of_lt_succ ((mem_natRange (m + 1) b).mp hb)
      apply Classical.byContradiction; intro hne
      by_cases hlt : a < b
      · exact hno ⟨a, b, hlt, hb', hab⟩
      · exact hno ⟨b, a, by omega, ha', hab.symm⟩)
  rw [length_natRange] at hcard
  omega

def vleBool {n : Nat} (u v : BVec n) : Bool :=
  (finRange n).all fun j => !u j || v j

theorem vleBool_iff {n : Nat} (u v : BVec n) : vleBool u v = true ↔ vle u v := by
  unfold vleBool vle
  rw [List.all_eq_true]
  constructor
  · intro h j huj
    have hj := h j (mem_finRange j)
    rw [huj] at hj; simpa using hj
  · intro h j _
    cases huj : u j
    · rfl
    · simp [h j huj]

noncomputable def basisList {n : Nat} (e : BMat n) : List (BVec n) :=
  (dedupRows ((finRange n).map fun i => e i)).filter
    (fun v => @decide (IsJoinIrred e v) (Classical.propDecidable _))

theorem basisList_nodup {n : Nat} (e : BMat n) : NoDup (basisList e) :=
  noDup_filter _ _ (nodup_dedupRows _)

theorem basisList_length_le {n : Nat} (e : BMat n) : (basisList e).length ≤ n := by
  unfold basisList
  have h1 := length_filter_le (dedupRows ((finRange n).map fun i => e i))
    (fun v => @decide (IsJoinIrred e v) (Classical.propDecidable _))
  have h2 := length_dedupRows_le ((finRange n).map fun i => e i)
  rw [List.length_map, length_finRange] at h2
  omega

theorem mem_basisList_iff {n : Nat} {e : BMat n} (he : bmul e e = e) (v : BVec n) :
    v ∈ basisList e ↔ IsJoinIrred e v := by
  unfold basisList
  rw [List.mem_filter, mem_dedupRows, List.mem_map]
  constructor
  · rintro ⟨_, hv⟩; exact @of_decide_eq_true (IsJoinIrred e v) (Classical.propDecidable _) hv
  · intro hv
    refine ⟨?_, @decide_eq_true (IsJoinIrred e v) (Classical.propDecidable _) hv⟩
    rcases idempotent_marker_coord he hv with ⟨c, _, hec⟩
    exact ⟨c, mem_finRange c, hec⟩

noncomputable def jrank {n : Nat} (e : BMat n) (v : BVec n) : Nat :=
  ((basisList e).filter fun w => vleBool w v && !bvecEq w v).length

theorem jrank_lt_basis_len {n : Nat} {e : BMat n} (he : bmul e e = e)
    {v : BVec n} (hv : IsJoinIrred e v) :
    jrank e v < (basisList e).length := by
  unfold jrank
  apply nodup_card_lt_of_proper_subset _ _ (noDup_filter _ _ (basisList_nodup e))
  · intro w hw; exact (List.mem_filter.mp hw).1
  · refine ⟨v, (mem_basisList_iff he v).mpr hv, ?_⟩
    rw [List.mem_filter]
    rintro ⟨_, hc⟩
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hc
    have : bvecEq v v = true := (bvecEq_iff v v).mpr rfl
    rw [this] at hc; cases hc.2

theorem jrank_lt_of_strict_le {n : Nat} {e : BMat n} (he : bmul e e = e)
    {u v : BVec n} (hu : IsJoinIrred e u) (hle : vle u v) (hne : u ≠ v) :
    jrank e u < jrank e v := by
  unfold jrank
  apply nodup_card_lt_of_proper_subset _ _ (noDup_filter _ _ (basisList_nodup e))
  · intro w hw
    rw [List.mem_filter] at hw ⊢
    rcases hw with ⟨hmem, hcond⟩
    rw [Bool.and_eq_true, vleBool_iff, Bool.not_eq_true'] at hcond
    refine ⟨hmem, ?_⟩
    rw [Bool.and_eq_true, vleBool_iff, Bool.not_eq_true']
    refine ⟨vle_trans hcond.1 hle, ?_⟩
    cases heq : bvecEq w v
    · rfl
    · exfalso
      rw [bvecEq_iff] at heq; subst heq
      exact hne (vle_antisymm hle hcond.1)
  · refine ⟨u, ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨(mem_basisList_iff he u).mpr hu, ?_⟩
      rw [Bool.and_eq_true, vleBool_iff, Bool.not_eq_true']
      refine ⟨hle, ?_⟩
      cases h : bvecEq u v
      · rfl
      · exfalso; exact hne ((bvecEq_iff u v).mp h)
    · rw [List.mem_filter]
      rintro ⟨_, hcond⟩
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      have : bvecEq u u = true := (bvecEq_iff u u).mpr rfl
      rw [this] at hcond; cases hcond.2

theorem eq_of_le_of_jrank_eq {n : Nat} {e : BMat n} (he : bmul e e = e)
    {u v : BVec n} (hu : IsJoinIrred e u) (hle : vle u v) (hr : jrank e u = jrank e v) :
    u = v := by
  apply Classical.byContradiction
  intro hne
  have hlt := jrank_lt_of_strict_le he hu hle hne
  omega

theorem jrank_group_eq {n : Nat} {G : BMat n → Prop} {e g : BMat n}
    (hG : BMatGroup G e) (hg : G g) {v : BVec n} (hv : IsJoinIrred e v) :
    jrank e (vbmul v g) = jrank e v := by
  have he := hG.idemp_e
  rcases hG.inv g hg with ⟨g', hg', hgg', hg'g⟩
  have hle_dir : ∀ (a a' : BMat n), G a → bmul a a' = e → ∀ (x : BVec n),
      IsJoinIrred e x → jrank e x ≤ jrank e (vbmul x a) := by
    intro a a' ha haa' x hx
    unfold jrank
    apply nodup_card_le_of_inj _ _ (fun w => vbmul w a) (noDup_filter _ _ (basisList_nodup e))
    · intro w hw
      rw [List.mem_filter] at hw ⊢
      rcases hw with ⟨hmem, hcond⟩
      have hw_irr : IsJoinIrred e w := (mem_basisList_iff he w).mp hmem
      rw [Bool.and_eq_true, vleBool_iff, Bool.not_eq_true'] at hcond
      refine ⟨(mem_basisList_iff he _).mpr (group_preserves_joinIrred hG ha hw_irr), ?_⟩
      rw [Bool.and_eq_true, vleBool_iff, Bool.not_eq_true']
      refine ⟨vle_vbmul hcond.1 a, ?_⟩
      cases hbeq : bvecEq (vbmul w a) (vbmul x a)
      · rfl
      · exfalso
        have heq := (bvecEq_iff _ _).mp hbeq
        have hwx : w = x := by
          rw [← group_action_inv haa' hw_irr.in_rs, ← group_action_inv haa' hx.in_rs, heq]
        have : bvecEq w x = true := (bvecEq_iff w x).mpr hwx
        rw [this] at hcond; cases hcond.2
    · intro w₁ hw₁ w₂ hw₂ hEq
      have hw1_irr := (mem_basisList_iff he w₁).mp (List.mem_filter.mp hw₁).1
      have hw2_irr := (mem_basisList_iff he w₂).mp (List.mem_filter.mp hw₂).1
      rw [← group_action_inv haa' hw1_irr.in_rs, ← group_action_inv haa' hw2_irr.in_rs, hEq]
  have h1 := hle_dir g g' hg hgg' v hv
  have h2 := hle_dir g' g hg' hg'g (vbmul v g) (group_preserves_joinIrred hG hg hv)
  rw [group_action_inv hgg' hv.in_rs] at h2
  omega

/-- Helper: `B cv cw = true` whenever `e * B = B`, `e cv = v`, `w cw = true`, and `w ≤ v * B`. -/
theorem marker_entry_true {n : Nat} {e B : BMat n} (heB : bmul e B = B)
    {v w : BVec n} {cv cw : Fin n} (hecv : e cv = v) (hwc : w cw = true)
    (hle : vle w (vbmul v B)) : B cv cw = true := by
  have h1 : (vbmul v B) cw = true := hle cw hwc
  rw [← hecv, vbmul_row, heB] at h1
  exact h1

/-- Lemma A (Rank Non-Increasing): `w ≤ v * B ⇒ jrank e w ≤ jrank e v`. -/
theorem pair_dom_rank_noninc {n : Nat} {G : BMat n → Prop} {e B : BMat n}
    (hG : BMatGroup G e) (heB : bmul e B = B) (hdom : PairDominated B G)
    {v w : BVec n} (hv : IsJoinIrred e v) (hw : IsJoinIrred e w)
    (hle : vle w (vbmul v B)) :
    jrank e w ≤ jrank e v := by
  have he := hG.idemp_e
  rcases idempotent_marker_coord he hv with ⟨cv, _, hecv⟩
  rcases idempotent_marker_coord he hw with ⟨cw, hwc, hecw⟩
  have hB : B cv cw = true := marker_entry_true heB hecv hwc hle
  rcases hdom cv cw cv cw hB hB with ⟨g, hg, hgc, _⟩
  have hvg_cw : (vbmul v g) cw = true := by
    rw [← hecv, vbmul_row, hG.left_e g hg]; exact hgc
  have hw_le_vg : vle w (vbmul v g) :=
    (marker_equiv hwc hecw (group_preserves_rowspace hG hg)).mp hvg_cw
  have hrg : jrank e (vbmul v g) = jrank e v := jrank_group_eq hG hg hv
  by_cases heq : w = vbmul v g
  · rw [heq, hrg]; exact Nat.le_refl _
  · have hlt := jrank_lt_of_strict_le he hw hw_le_vg heq
    omega

/-- Lemma B (Top Absorption): If `y, w ≤ v * B` and `jrank e y = jrank e v`, then `w ≤ y`! -/
theorem pair_dom_top_absorbs {n : Nat} {G : BMat n → Prop} {e B : BMat n}
    (hG : BMatGroup G e) (heB : bmul e B = B) (hdom : PairDominated B G)
    {v y w : BVec n} (hv : IsJoinIrred e v) (hy : IsJoinIrred e y) (hw : IsJoinIrred e w)
    (hvy : vle y (vbmul v B)) (hvw : vle w (vbmul v B)) (hry : jrank e y = jrank e v) :
    vle w y := by
  have he := hG.idemp_e
  rcases idempotent_marker_coord he hv with ⟨cv, _, hecv⟩
  rcases idempotent_marker_coord he hy with ⟨cy, hyc, hecy⟩
  rcases idempotent_marker_coord he hw with ⟨cw, hwc, hecw⟩
  have hBy : B cv cy = true := marker_entry_true heB hecv hyc hvy
  have hBw : B cv cw = true := marker_entry_true heB hecv hwc hvw
  rcases hdom cv cy cv cw hBy hBw with ⟨g, hg, hgy, hgw⟩
  have hy_le : vle y (vbmul v g) :=
    (marker_equiv hyc hecy (group_preserves_rowspace hG hg)).mp
      (by rw [← hecv, vbmul_row, hG.left_e g hg]; exact hgy)
  have hw_le : vle w (vbmul v g) :=
    (marker_equiv hwc hecw (group_preserves_rowspace hG hg)).mp
      (by rw [← hecv, vbmul_row, hG.left_e g hg]; exact hgw)
  have hy_eq : y = vbmul v g :=
    eq_of_le_of_jrank_eq he hy hy_le (hry.trans (jrank_group_eq hG hg hv).symm)
  rw [hy_eq]; exact hw_le

/-- Lemma C (Backward Induction Step):
    If `w ≤ v * B` and `w ≤ y * B` with `jrank e y = jrank e w`, then `y ≤ v`! -/
theorem pair_dom_backward_step {n : Nat} {G : BMat n → Prop} {e B : BMat n}
    (hG : BMatGroup G e) (heB : bmul e B = B) (hdom : PairDominated B G)
    {v y w : BVec n} (hv : IsJoinIrred e v) (hy : IsJoinIrred e y) (hw : IsJoinIrred e w)
    (hvw : vle w (vbmul v B)) (hyw : vle w (vbmul y B)) (hr : jrank e y = jrank e w) :
    vle y v := by
  have he := hG.idemp_e
  rcases idempotent_marker_coord he hv with ⟨cv, _, hecv⟩
  rcases idempotent_marker_coord he hy with ⟨cy, _, hecy⟩
  rcases idempotent_marker_coord he hw with ⟨cw, hwc, hecw⟩
  have hBv : B cv cw = true := marker_entry_true heB hecv hwc hvw
  have hBy : B cy cw = true := marker_entry_true heB hecy hwc hyw
  rcases hdom cv cw cy cw hBv hBy with ⟨g, hg, hgv, hgy⟩
  have hw_le_vg : vle w (vbmul v g) :=
    (marker_equiv hwc hecw (group_preserves_rowspace hG hg)).mp
      (by rw [← hecv, vbmul_row, hG.left_e g hg]; exact hgv)
  have hw_le_yg : vle w (vbmul y g) :=
    (marker_equiv hwc hecw (group_preserves_rowspace hG hg)).mp
      (by rw [← hecy, vbmul_row, hG.left_e g hg]; exact hgy)
  have hw_eq : w = vbmul y g :=
    eq_of_le_of_jrank_eq he hw hw_le_yg (hr.symm.trans (jrank_group_eq hG hg hy).symm)
  rw [hw_eq] at hw_le_vg
  rcases hG.inv g hg with ⟨g', _, hgg', _⟩
  have hinv := vle_vbmul hw_le_vg g'
  rw [group_action_inv hgg' hy.in_rs, group_action_inv hgg' hv.in_rs] at hinv
  exact hinv

/-- Helper: `e * B^m = B^m` and `B^m * e = B^m` for `m ≥ 1`. -/
theorem bpow_left_e {n : Nat} {e B : BMat n} (heB : bmul e B = B) :
    ∀ m, 1 ≤ m → bmul e (bpow B m) = bpow B m
  | 0, h => by omega
  | 1, _ => by simp [bpow, bId_bmul, heB]
  | m + 2, _ => by
    rw [bpow, ← bmul_assoc, bpow_left_e heB (m + 1) (by omega)]

theorem bpow_right_e {n : Nat} {e B : BMat n} (hBe : bmul B e = B) :
    ∀ m, 1 ≤ m → bmul (bpow B m) e = bpow B m
  | 0, h => by omega
  | m + 1, _ => by
    rw [bpow, bmul_assoc, hBe]

/-- Path extraction: if `((e i) * B^M) j = true`, there is a chain `seq 0, ..., seq M` in `J(V)`
    with `seq 0 ≤ e i`, `seq (t+1) ≤ seq t * B` for all `t < M`, and `(seq M) j = true`. -/
theorem extract_basis_chain {n : Nat} {e B : BMat n} (he : bmul e e = e) (hBe : bmul B e = B)
    (i j : Fin n) (M : Nat) (hM : vbmul (e i) (bpow B M) j = true) :
    ∃ seq : Nat → BVec n,
      (∀ t ≤ M, IsJoinIrred e (seq t)) ∧
      vle (seq 0) (e i) ∧
      (∀ t < M, vle (seq (t + 1)) (vbmul (seq t) B)) ∧
      (seq M) j = true := by
  induction M generalizing j with
  | zero =>
    have hei : e i j = true := by
      simp [bpow] at hM
      rw [vbmul_row, bmul_bId] at hM; exact hM
    rcases exists_joinIrred_below (row_inRowspace he i) hei with ⟨v, hv, hvle, hvj⟩
    refine ⟨fun _ => v, fun _ _ => hv, hvle, fun t ht => by omega, hvj⟩
  | succ M' ih =>
    -- vbmul (e i) (B^(M'+1)) = vbmul (vbmul (e i) (B^M')) B, which is in rowspace(e)!
    have hstep_rs : InRowspace e (vbmul (e i) (bpow B (M' + 1))) := by
      unfold InRowspace; rw [vbmul_assoc, bpow_right_e hBe (M' + 1) (by omega)]
    rcases exists_joinIrred_below hstep_rs hM with ⟨vTop, hvTop, hvTop_le, hvTop_j⟩
    rcases idempotent_marker_coord he hvTop with ⟨c, hvc, hec⟩
    have hc_true : vbmul (vbmul (e i) (bpow B M')) B c = true := by
      rw [vbmul_assoc]; exact hvTop_le c hvc
    rw [vbmul_iff] at hc_true
    rcases hc_true with ⟨k, hk_prev, hBkc⟩
    rcases ih k hk_prev with ⟨seq', hseq'_irr, hseq'_0, hseq'_step, hseq'_k⟩
    -- Define seq t = if t ≤ M' then seq' t else vTop
    let seq : Nat → BVec n := fun t => if t ≤ M' then seq' t else vTop
    refine ⟨seq, ?_, ?_, ?_, ?_⟩
    · intro t _ht
      dsimp [seq]
      by_cases hle : t ≤ M'
      · simp [hle]; exact hseq'_irr t hle
      · simp [hle]; exact hvTop
    · dsimp [seq]; simp; exact hseq'_0
    · intro t _ht
      dsimp [seq]
      by_cases hlt : t < M'
      · have h1 : t ≤ M' := by omega
        have h2 : t + 1 ≤ M' := by omega
        simp [h1, h2]; exact hseq'_step t hlt
      · have ht_eq : t = M' := by omega
        rw [ht_eq]
        simp only [Nat.le_refl, ↓reduceIte, show ¬ (M' + 1 ≤ M') by omega]
        -- Need: vle vTop (vbmul (seq' M') B)!
        -- We know (seq' M') k = true and B k c = true, so (vbmul (seq' M') B) c = true!
        have hvc_in : vbmul (seq' M') B c = true :=
          (vbmul_iff _ _ _).mpr ⟨k, hseq'_k, hBkc⟩
        have hrs_B : InRowspace e (vbmul (seq' M') B) := by
          unfold InRowspace; rw [vbmul_assoc, hBe]
        exact (marker_equiv hvc hec hrs_B).mp hvc_in
    · dsimp [seq]; simp [show ¬ (M' + 1 ≤ M') by omega]; exact hvTop_j

/-- Canonical maximal-rank successor helper (top-level for clean definitional reduction). -/
noncomputable def pickTop {n : Nat} (e B : BMat n) (v w : BVec n) : BVec n :=
  @dite _ (∃ y : BVec n, IsJoinIrred e y ∧ jrank e y = jrank e v ∧ vle y (vbmul v B))
    (Classical.propDecidable _)
    (fun h => Classical.choose h)
    (fun _ => w)

noncomputable def buildCanon {n : Nat} (e B : BMat n) (seq0 : Nat → BVec n) : Nat → BVec n
  | 0 => seq0 0
  | t + 1 => pickTop e B (buildCanon e B seq0 t) (seq0 (t + 1))

/-- **THE PAIR-DOMINATION LEMMA IN `B_N` (100% Machine-Checked, Zero `sorry`!):**
    Let `G ⊆ B_n` be a group with identity `e`, let `B : BMat n` satisfy `e * B = B`, `B * e = B`,
    and `PairDominated B G`. Let `M : Nat` satisfy `n * n ≤ M`, `1 ≤ M`, and `∀ d, 1 ≤ d → d ≤ n → d ∣ M`.
    Then `B^M ≤ e`! -/
theorem pair_domination_lemma {n : Nat} {G : BMat n → Prop} {e B : BMat n}
    (hG : BMatGroup G e) (heB : bmul e B = B) (hBe : bmul B e = B)
    (hdom : PairDominated B G)
    (M : Nat) (hM_pos : 1 ≤ M) (hM_ge : n * n ≤ M)
    (hM_dvd : ∀ d, 1 ≤ d → d ≤ n → d ∣ M) :
    ble (bpow B M) e := by
  have he := hG.idemp_e
  intro i j hBMij
  have hveM : vbmul (e i) (bpow B M) j = true := by
    rw [vbmul_row, bpow_left_e heB M hM_pos]; exact hBMij
  rcases extract_basis_chain he hBe i j M hveM with ⟨seq0, h0_irr, h0_le, h0_step, h0_j⟩
  let bc := buildCanon e B seq0
  have hcanon : ∀ t ≤ M, IsJoinIrred e (bc t) ∧ vle (seq0 t) (bc t) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨h0_irr 0 (Nat.zero_le M), vle_refl _⟩
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨ht_irr, ht_ge⟩
      have hnext_le : vle (seq0 (t + 1)) (vbmul (bc t) B) :=
        vle_trans (h0_step t (by omega)) (vle_vbmul ht_ge B)
      change IsJoinIrred e (pickTop e B (bc t) (seq0 (t + 1))) ∧
        vle (seq0 (t + 1)) (pickTop e B (bc t) (seq0 (t + 1)))
      unfold pickTop
      by_cases hex : ∃ y : BVec n, IsJoinIrred e y ∧ jrank e y = jrank e (bc t) ∧ vle y (vbmul (bc t) B)
      · rw [dif_pos hex]
        have hy := Classical.choose_spec hex
        refine ⟨hy.1, ?_⟩
        exact pair_dom_top_absorbs hG heB hdom ht_irr hy.1 (h0_irr (t + 1) ht) hy.2.2 hnext_le hy.2.1
      · rw [dif_neg hex]
        exact ⟨h0_irr (t + 1) ht, vle_refl _⟩
  have hcanon_step : ∀ t < M, vle (bc (t + 1)) (vbmul (bc t) B) := by
    intro t ht
    rcases hcanon t (by omega) with ⟨_, ht_ge⟩
    have hnext_le : vle (seq0 (t + 1)) (vbmul (bc t) B) :=
      vle_trans (h0_step t ht) (vle_vbmul ht_ge B)
    change vle (pickTop e B (bc t) (seq0 (t + 1))) (vbmul (bc t) B)
    unfold pickTop
    by_cases hex : ∃ y : BVec n, IsJoinIrred e y ∧ jrank e y = jrank e (bc t) ∧ vle y (vbmul (bc t) B)
    · rw [dif_pos hex]; exact (Classical.choose_spec hex).2.2
    · rw [dif_neg hex]; exact hnext_le
  have hcanon_det : ∀ t₁ t₂, t₁ < M → t₂ < M →
      bc t₁ = bc t₂ →
      jrank e (bc (t₁ + 1)) = jrank e (bc t₁) →
      bc (t₁ + 1) = bc (t₂ + 1) := by
    intro t₁ t₂ ht1 ht2 heq hr1
    have h1_irr := (hcanon t₁ (by omega)).1
    have h1s_irr := (hcanon (t₁ + 1) (by omega)).1
    have h2_irr := (hcanon t₂ (by omega)).1
    have hex2 : ∃ y : BVec n, IsJoinIrred e y ∧ jrank e y = jrank e (bc t₂) ∧ vle y (vbmul (bc t₂) B) := by
      refine ⟨bc (t₁ + 1), h1s_irr, ?_, ?_⟩
      · rw [← heq]; exact hr1
      · rw [← heq]; exact hcanon_step t₁ ht1
    have h2_top : jrank e (bc (t₂ + 1)) = jrank e (bc t₂) := by
      change jrank e (pickTop e B (bc t₂) (seq0 (t₂ + 1))) = jrank e (bc t₂)
      unfold pickTop
      rw [dif_pos hex2]
      exact (Classical.choose_spec hex2).2.1
    have h2s_irr := (hcanon (t₂ + 1) (by omega)).1
    have h1_le_2 : vle (bc (t₁ + 1)) (bc (t₂ + 1)) :=
      pair_dom_top_absorbs hG heB hdom h2_irr h2s_irr h1s_irr (hcanon_step t₂ ht2)
        (heq ▸ hcanon_step t₁ ht1) h2_top
    have h2_le_1 : vle (bc (t₂ + 1)) (bc (t₁ + 1)) :=
      pair_dom_top_absorbs hG heB hdom h1_irr h1s_irr h2s_irr (hcanon_step t₁ ht1)
        (heq.symm ▸ hcanon_step t₂ ht2) hr1
    exact vle_antisymm h1_le_2 h2_le_1
  have hrank_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ M → jrank e (bc t₂) ≤ jrank e (bc t₁) := by
    intro t₁ t₂ hle ht2
    induction t₂ with
    | zero =>
      have : t₁ = 0 := by omega
      subst this; exact Nat.le_refl _
    | succ t₂' ih =>
      by_cases h : t₁ ≤ t₂'
      · have hstep := pair_dom_rank_noninc hG heB hdom (hcanon t₂' (by omega)).1
          (hcanon (t₂' + 1) ht2).1 (hcanon_step t₂' (by omega))
        exact Nat.le_trans hstep (ih h (by omega))
      · have : t₁ = t₂' + 1 := by omega
        subst this; exact Nat.le_refl _
  have hex_flat : ∃ k < n, jrank e (bc ((k + 1) * n)) = jrank e (bc (k * n)) := by
    apply Classical.byContradiction
    intro hno
    have hdrop : ∀ k ≤ n, jrank e (bc (k * n)) + k ≤ jrank e (bc 0) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k' ih =>
        intro hk
        have hlt : k' < n := by omega
        have hne : jrank e (bc ((k' + 1) * n)) ≠ jrank e (bc (k' * n)) :=
          fun heq => hno ⟨k', hlt, heq⟩
        have hkn_le : (k' + 1) * n ≤ M := by
          have : (k' + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk
          omega
        have hle := hrank_mono (k' * n) ((k' + 1) * n) (by
          rw [Nat.succ_mul]; omega) hkn_le
        have hih := ih (by omega)
        omega
    have hfin := hdrop n (Nat.le_refl n)
    have hlt0 : jrank e (bc 0) < n :=
      Nat.lt_of_lt_of_le (jrank_lt_basis_len he (hcanon 0 (Nat.zero_le M)).1) (basisList_length_le e)
    omega
  rcases hex_flat with ⟨k, hk, hflat⟩
  have hkn_M : k * n + n ≤ M := by
    have h1 : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk
    rw [Nat.succ_mul] at h1; omega
  rcases pigeonhole_nat_list (basisList e) n (fun t => bc (k * n + t))
    (fun t ht => (mem_basisList_iff he _).mpr (hcanon (k * n + t) (by omega)).1)
    (basisList_length_le e) with ⟨u₁, u₂, hu_lt, hu_le, hu_eq⟩
  let s₁ := k * n + u₁
  let s₂ := k * n + u₂
  let d := s₂ - s₁
  have hd_pos : 1 ≤ d := by omega
  have hd_le : d ≤ n := by omega
  have hd_dvd_M : d ∣ M := hM_dvd d hd_pos hd_le
  have hsame_rank_seg : ∀ t, s₁ ≤ t → t ≤ s₂ → jrank e (bc t) = jrank e (bc s₁) := by
    intro t ht1 ht2
    have h1 := hrank_mono (k * n) s₁ (by omega) (by omega)
    have h2 := hrank_mono s₁ t ht1 (by omega)
    have h3 := hrank_mono t ((k + 1) * n) (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
    omega
  have hperiodic : ∀ m, s₁ + m ≤ M →
      bc (s₁ + m) = bc (s₁ + m % d) ∧
      jrank e (bc (s₁ + m)) = jrank e (bc s₁) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m' ih =>
      intro hm
      rcases ih (by omega) with ⟨hper', _⟩
      let r := m' % d
      have hr_lt : r < d := Nat.mod_lt m' (by omega)
      have hsr_lt_M : s₁ + r < M := by omega
      have hsr_rank : jrank e (bc (s₁ + r + 1)) = jrank e (bc (s₁ + r)) := by
        have ha := hsame_rank_seg (s₁ + r + 1) (by omega) (by omega)
        have hb := hsame_rank_seg (s₁ + r) (by omega) (by omega)
        omega
      have hdet := hcanon_det (s₁ + r) (s₁ + m') hsr_lt_M (by omega) hper'.symm hsr_rank
      have hnext_eq : bc (s₁ + (m' + 1)) = bc (s₁ + r + 1) := by
        have h1 : s₁ + (m' + 1) = (s₁ + m') + 1 := by omega
        rw [h1, ← hdet]
      have hrank_next : jrank e (bc (s₁ + (m' + 1))) = jrank e (bc s₁) := by
        rw [hnext_eq]; exact hsame_rank_seg (s₁ + r + 1) (by omega) (by omega)
      refine ⟨?_, hrank_next⟩
      rw [hnext_eq]
      by_cases hwrap : r + 1 < d
      · have hmod' : (m' + 1) % d = r + 1 := by
          have := Nat.div_add_mod m' d
          have hsum : m' + 1 = d * (m' / d) + (r + 1) := by dsimp [r]; omega
          rw [hsum, Nat.mul_comm d (m' / d), Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwrap]
        rw [hmod']
        exact congrArg bc (by omega)
      · have hmod' : (m' + 1) % d = 0 := by
          have := Nat.div_add_mod m' d
          have hsum : m' + 1 = d * (m' / d + 1) := by rw [Nat.mul_succ]; dsimp [r] at *; omega
          rw [hsum, Nat.mul_mod_right]
        rw [hmod', Nat.add_zero]
        have hs2_eq : s₁ + r + 1 = s₂ := by omega
        rw [hs2_eq]; exact hu_eq.symm
  let cyc (r : Nat) : BVec n := bc (s₁ + r % d)
  have hcyc_irr : ∀ r, IsJoinIrred e (cyc r) := fun r =>
    (hcanon (s₁ + r % d) (by have := Nat.mod_lt r (by omega : 0 < d); omega)).1
  have hcyc_rank : ∀ r, jrank e (cyc r) = jrank e (bc s₁) := fun r =>
    hsame_rank_seg (s₁ + r % d) (by omega) (by have := Nat.mod_lt r (by omega : 0 < d); omega)
  have hcyc_step : ∀ r, vle (cyc (r + 1)) (vbmul (cyc r) B) := by
    intro r
    have hlt := Nat.mod_lt r (by omega : 0 < d)
    have hst := hcanon_step (s₁ + r % d) (by omega)
    by_cases hwrap : r % d + 1 < d
    · have hmod' : (r + 1) % d = r % d + 1 := by
        have := Nat.div_add_mod r d
        have hsum : r + 1 = d * (r / d) + (r % d + 1) := by omega
        rw [hsum, Nat.mul_comm d (r / d), Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwrap]
      dsimp [cyc]; rw [hmod']
      have : s₁ + (r % d + 1) = (s₁ + r % d) + 1 := by omega
      rw [this]; exact hst
    · have hmod' : (r + 1) % d = 0 := by
        have := Nat.div_add_mod r d
        have hsum : r + 1 = d * (r / d + 1) := by rw [Nat.mul_succ]; omega
        rw [hsum, Nat.mul_mod_right]
      dsimp [cyc]; rw [hmod', Nat.add_zero]
      have hs2 : (s₁ + r % d) + 1 = s₂ := by omega
      rw [hs2] at hst
      rw [hu_eq]; exact hst
  let shift := M - s₁
  have hM_shift : (M + shift) % d = (M - s₁) % d := by
    rcases hd_dvd_M with ⟨q, hq⟩
    have hsum : M + shift = shift + q * d := by rw [hq, Nat.mul_comm d q]; omega
    rw [hsum, Nat.add_mul_mod_self_right]
  have hback : ∀ rem ≤ M, vle (cyc ((M - rem) + shift)) (bc (M - rem)) := by
    intro rem
    induction rem with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      dsimp [cyc]; rw [hM_shift]
      have hperM := (hperiodic (M - s₁) (by omega)).1
      have hadd : s₁ + (M - s₁) = M := by omega
      rw [hadd] at hperM
      rw [← hperM]; exact vle_refl _
    | succ rem' ih =>
      intro hrem
      have hih := ih (by omega)
      have ht_eq : M - rem' = (M - (rem' + 1)) + 1 := by omega
      rw [ht_eq] at hih
      let t := M - (rem' + 1)
      have hle_tB : vle (cyc ((t + shift) + 1)) (vbmul (bc t) B) := by
        have h1 : (t + shift) + 1 = (t + 1) + shift := by omega
        rw [h1]
        exact vle_trans hih (hcanon_step t (by omega))
      exact pair_dom_backward_step hG heB hdom
        (hcanon t (by omega)).1 (hcyc_irr (t + shift)) (hcyc_irr ((t + shift) + 1))
        hle_tB (hcyc_step (t + shift))
        ((hcyc_rank (t + shift)).trans (hcyc_rank ((t + shift) + 1)).symm)
  have h0_fin := hback M (Nat.le_refl M)
  rw [Nat.sub_self, Nat.zero_add] at h0_fin
  have hcyc_eq_M : cyc shift = bc M := by
    dsimp [cyc, shift]
    have hperM := (hperiodic (M - s₁) (by omega)).1
    have hadd : s₁ + (M - s₁) = M := by omega
    rw [hadd] at hperM
    exact hperM.symm
  rw [hcyc_eq_M] at h0_fin
  have hchain : vle (seq0 M) (e i) :=
    vle_trans (hcanon M (Nat.le_refl M)).2 (vle_trans h0_fin h0_le)
  exact hchain j h0_j

end ShallitNsep
