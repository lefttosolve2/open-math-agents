import OMAStatements.S_mo_186157
import Mathlib

open OMA.S_mo_186157 Topology

def AC : Type := ℕ

instance : PartialOrder AC where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

def toN (x : AC) : ℕ := x
def ofN (n : ℕ) : AC := n

theorem toN_ofN (n : ℕ) : toN (ofN n) = n := rfl
theorem ofN_toN (x : AC) : ofN (toN x) = x := rfl
theorem toN_inj {x y : AC} (h : toN x = toN y) : x = y := h

theorem ac_le {a b : AC} : a ≤ b ↔ a = b := Iff.rfl

theorem Iic_ac (x : AC) : Set.Iic x = {x} := by
  ext y; simp only [Set.mem_Iic, ac_le, Set.mem_singleton_iff]

theorem Ici_ac (x : AC) : Set.Ici x = {x} := by
  ext y; simp only [Set.mem_Ici, ac_le, Set.mem_singleton_iff]; exact eq_comm

theorem open_of_cofinite (s : Set AC) (hs : sᶜ.Finite) : IsOpen[intervalTopology AC] s := by
  letI : TopologicalSpace AC := intervalTopology AC
  have : s = ⋂ x ∈ sᶜ, ({x}ᶜ : Set AC) := by
    ext y
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro hy x hx hxy; exact hx (hxy ▸ hy)
    · intro h; by_contra hy; exact h y hy rfl
  rw [this]
  refine hs.isOpen_biInter fun x _ => ?_
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  left
  exact ⟨x, by rw [Iic_ac]⟩

theorem cofinite_of_open (s : Set AC) (hs : IsOpen[intervalTopology AC] s) :
    s = ∅ ∨ sᶜ.Finite := by
  induction hs with
  | basic s hs =>
    right
    rcases hs with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [compl_compl, Iic_ac]; exact Set.finite_singleton x
    · rw [compl_compl, Ici_ac]; exact Set.finite_singleton x
  | univ => right; simp
  | inter s t _ _ ihs iht =>
    rcases ihs with rfl | hs
    · left; simp
    rcases iht with rfl | ht
    · left; simp
    right; rw [Set.compl_inter]; exact hs.union ht
  | sUnion S _ ih =>
    by_cases h : ∃ s ∈ S, s ≠ ∅
    · obtain ⟨s, hsS, hne⟩ := h
      right
      exact ((ih s hsS).resolve_left hne).subset (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hsS))
    · left
      push_neg at h
      exact Set.sUnion_eq_empty.2 h

theorem not_le_n (n : ℕ) : ¬ CoveringDimLE (intervalTopology AC) n := by
  intro H
  let U : Fin (n + 2) → Set AC := fun a => {x | n + 2 ≤ toN x ∨ x = ofN a.val}
  have hUo : ∀ a, IsOpen[intervalTopology AC] (U a) := by
    intro a
    apply open_of_cofinite
    apply (Set.finite_lt_nat (n + 2)).preimage (f := toN) (fun x _ y _ h => toN_inj h) |>.subset
    intro x hx
    simp only [U, Set.mem_compl_iff, Set.mem_setOf_eq, not_or, not_le] at hx
    exact hx.1
  have hUc : (⋃ a, U a) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    simp only [Set.mem_iUnion, U, Set.mem_setOf_eq]
    by_cases hx : n + 2 ≤ toN x
    · exact ⟨0, Or.inl hx⟩
    · exact ⟨⟨toN x, by omega⟩, Or.inr (ofN_toN x).symm⟩
  obtain ⟨κ, hκ, V, hVo, hVc, hVs, hcard⟩ := H (Fin (n + 2)) U hUo hUc
  have hmem : ∀ a : Fin (n + 2), ∃ j, ofN a.val ∈ V j := by
    intro a
    have : ofN a.val ∈ ⋃ j, V j := hVc ▸ Set.mem_univ _
    simpa using this
  choose J hJ using hmem
  have key : ∀ a b : Fin (n + 2), ofN b.val ∈ V (J a) → b = a := by
    intro a b hb
    obtain ⟨i, hi⟩ := hVs (J a)
    have h1 := hi (hJ a)
    have h2 := hi hb
    simp only [U, Set.mem_setOf_eq, toN_ofN] at h1 h2
    rcases h1 with h1 | h1
    · omega
    rcases h2 with h2 | h2
    · omega
    have e1 : a.val = i.val := by have := congrArg toN h1; simpa [toN_ofN] using this
    have e2 : b.val = i.val := by have := congrArg toN h2; simpa [toN_ofN] using this
    exact Fin.ext (e2.trans e1.symm)
  have hJinj : Function.Injective J := by
    intro a b hab
    exact (key a b (hab ▸ hJ b)).symm
  have hcof : ∀ a, (V (J a))ᶜ.Finite := fun a =>
    (cofinite_of_open _ (hVo (J a))).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨_, hJ a⟩)
  have hI : (⋂ a, V (J a))ᶜ.Finite := by
    rw [Set.compl_iInter]; exact Set.finite_iUnion hcof
  have hne : (⋂ a, V (J a)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    rw [he, Set.compl_empty] at hI
    haveI : Infinite AC := inferInstanceAs (Infinite ℕ)
    exact Set.infinite_univ hI
  obtain ⟨x, hx⟩ := hne
  rw [Set.mem_iInter] at hx
  haveI := hκ
  have := Nat.card_le_card_of_injective (fun a : Fin (n + 2) => (⟨J a, hx a⟩ : {j // x ∈ V j}))
    (fun a b h => hJinj (congrArg Subtype.val h))
  have h2 := hcard x
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

theorem OMA.solution : type_of% @OMA.S_mo_186157.main := by
  refine ⟨AC, inferInstance, ?_⟩
  have hcov : coveringDim (intervalTopology AC) = ⊤ := by
    unfold coveringDim
    have : {d : ℕ∞ | ∃ n : ℕ, d = n ∧ CoveringDimLE (intervalTopology AC) n} = ∅ := by
      ext d
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro n _ h
      exact not_le_n n h
    rw [this, sInf_empty]
  rw [hcov, Cardinal.ofENat_top]
  let r1 : AC → AC → Prop := fun a b => toN a ≤ toN b
  let r2 : AC → AC → Prop := fun a b => toN b ≤ toN a
  have hmemL : Cardinal.mk ({r1, r2} : Set (AC → AC → Prop)) ∈ {κ | ∃ L : Set (AC → AC → Prop),
    (∀ r ∈ L, (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
      (∀ x y, r x y → r y x → x = y) ∧ (∀ x y, r x y ∨ r y x)) ∧
    (∀ x y : AC, x ≤ y ↔ ∀ r ∈ L, r x y) ∧ Cardinal.mk L = κ} := by
    refine ⟨{r1, r2}, ?_, ?_, rfl⟩
    · intro r hr
      rcases hr with rfl | hr
      · refine ⟨fun x => le_refl _, fun x y z h1 h2 => le_trans h1 h2,
          fun x y h1 h2 => toN_inj (le_antisymm h1 h2), fun x y => le_total _ _⟩
      · rw [Set.mem_singleton_iff] at hr
        subst hr
        refine ⟨fun x => le_refl _, fun x y z h1 h2 => le_trans h2 h1,
          fun x y h1 h2 => toN_inj (le_antisymm h2 h1), fun x y => le_total _ _⟩
    · intro x y
      rw [ac_le]
      constructor
      · rintro rfl r hr
        rcases hr with rfl | hr
        · exact le_refl _
        · rw [Set.mem_singleton_iff] at hr; subst hr; exact le_refl _
      · intro h
        exact toN_inj (le_antisymm (h r1 (Or.inl rfl)) (h r2 (Or.inr rfl)))
  calc orderDim AC ≤ Cardinal.mk ({r1, r2} : Set (AC → AC → Prop)) := csInf_le' hmemL
    _ < Cardinal.aleph0 := Cardinal.lt_aleph0_iff_set_finite.2 (Set.toFinite _)
