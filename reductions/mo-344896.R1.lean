import OMAStatements.S_mo_344896

-- Reduction mo-344896.R1 of Uncountable group with no proper subgroup of maximal cardinal
-- Credit: @para1lel
-- The limit-cardinal and Jónsson conditions characterize the subgroup property.
-- The open existence problem can be stated for binary algebras. The passage
-- from such an algebra to a group is the relevant direction of Corson's
-- Theorem 1, “Jónsson groups of various cardinalities” (arXiv:2101.11035).

namespace OMA.R_mo_344896_R1

private theorem subgroup_of_cardinal {G : Type} [Group G] {κ : Cardinal}
    (hκ : Cardinal.aleph0 ≤ κ) (hG : κ < Cardinal.mk G) :
    ∃ K : Subgroup G, K ≠ ⊤ ∧ Cardinal.mk K = κ := by
  classical
  let : Infinite κ.out := Cardinal.aleph0_le_mk_iff.mp (by rwa [Cardinal.mk_out])
  have hle : Cardinal.mk κ.out ≤ Cardinal.mk G := by
    rw [Cardinal.mk_out]
    exact hG.le
  obtain ⟨f⟩ := (Cardinal.le_def κ.out G).mp hle
  let K := (FreeGroup.lift (f : κ.out → G)).range
  have hUpper : Cardinal.mk K ≤ κ := by
    calc
      Cardinal.mk K ≤ Cardinal.mk (FreeGroup κ.out) := Cardinal.mk_range_le
      _ = κ := by rw [Cardinal.mk_freeGroup, Cardinal.mk_out, max_eq_left hκ]
  have hGen : Set.range (f : κ.out → G) ⊆ (K : Set G) := by
    change Set.range (f : κ.out → G) ⊆
      ((FreeGroup.lift (f : κ.out → G)).range : Set G)
    rw [FreeGroup.range_lift_eq_closure]
    exact Subgroup.subset_closure
  have hLower : κ ≤ Cardinal.mk K := by
    have h := Cardinal.mk_le_mk_of_subset hGen
    rwa [Cardinal.mk_range_eq (f : κ.out → G) f.injective, Cardinal.mk_out] at h
  refine ⟨K, ?_, hUpper.antisymm hLower⟩
  intro hTop
  have hCard : Cardinal.mk K = Cardinal.mk G := by
    rw [hTop]
    exact Cardinal.mk_univ
  exact hG.not_ge (hCard ▸ hUpper)

/-- An uncountable group has no largest proper-subgroup cardinality exactly
when the group is Jónsson and its cardinality is a limit cardinal. -/
theorem proper_subgroup_cardinal_iff {G : Type} [Group G] (hG : Uncountable G) :
    (∀ H : Subgroup G, H ≠ ⊤ →
      ∃ K : Subgroup G, K ≠ ⊤ ∧ Cardinal.mk H < Cardinal.mk K) ↔
    Order.IsSuccLimit (Cardinal.mk G) ∧
      ∀ H : Subgroup G, H ≠ ⊤ → Cardinal.mk H < Cardinal.mk G := by
  have hUncountable := Cardinal.aleph0_lt_mk_iff.mpr hG
  constructor
  · intro hLarger
    have hJonsson (H : Subgroup G) (hH : H ≠ ⊤) : Cardinal.mk H < Cardinal.mk G := by
      obtain ⟨K, _, hHK⟩ := hLarger H hH
      exact hHK.trans_le (Cardinal.mk_le_of_injective (f := ((↑) : K → G)) Subtype.val_injective)
    refine ⟨Cardinal.isSuccLimit_iff.mpr ⟨(Cardinal.aleph0_pos.trans hUncountable).ne',
      Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩, hJonsson⟩
    intro κ hκ
    by_contra! hSucc
    have hEq : Order.succ κ = Cardinal.mk G := (Order.succ_le_of_lt hκ).antisymm hSucc
    have hInf : Cardinal.aleph0 ≤ κ := by
      apply Order.lt_succ_iff.mp
      rwa [hEq]
    obtain ⟨H, hH, hCard⟩ := subgroup_of_cardinal hInf hκ
    obtain ⟨K, hK, hHK⟩ := hLarger H hH
    have hBound : Cardinal.mk K ≤ κ := by
      apply Order.lt_succ_iff.mp
      rw [hEq]
      exact hJonsson K hK
    exact hBound.not_gt (hCard ▸ hHK)
  · rintro ⟨hLimit, hJonsson⟩ H hH
    let κ := max (Cardinal.mk H) Cardinal.aleph0
    have hκ : κ < Cardinal.mk G := max_lt (hJonsson H hH) hUncountable
    have hSucc := (Order.isSuccPrelimit_iff_succ_lt.mp hLimit.isSuccPrelimit) κ hκ
    obtain ⟨K, hK, hCard⟩ := subgroup_of_cardinal
      ((le_max_right (Cardinal.mk H) Cardinal.aleph0).trans (Order.le_succ κ)) hSucc
    refine ⟨K, hK, ?_⟩
    rw [hCard]
    exact (le_max_left (Cardinal.mk H) Cardinal.aleph0).trans_lt (Order.lt_succ κ)

/-- Existence of a binary Jónsson algebra of uncountable limit cardinality. -/
def H1 : Prop :=
  ∃ (X : Type) (op : X → X → X), Uncountable X ∧ Order.IsSuccLimit (Cardinal.mk X) ∧
    ∀ S : Set X, Cardinal.mk S = Cardinal.mk X →
      (∀ x ∈ S, ∀ y ∈ S, op x y ∈ S) → S = Set.univ

/-- A binary Jónsson algebra on an uncountable type yields a Jónsson group of
the same cardinality, by the algebra-to-group direction of Corson's theorem. -/
def H2 : Prop :=
  ∀ (X : Type) (op : X → X → X), Uncountable X →
    (∀ S : Set X, Cardinal.mk S = Cardinal.mk X →
      (∀ x ∈ S, ∀ y ∈ S, op x y ∈ S) → S = Set.univ) →
    ∃ (G : Type) (_ : Group G), Cardinal.mk G = Cardinal.mk X ∧
      ∀ H : Subgroup G, H ≠ ⊤ → Cardinal.mk H < Cardinal.mk G

theorem main : H1 → H2 → type_of% @OMA.S_mo_344896.main := by
  rintro ⟨X, op, hX, hLimit, hAlg⟩ hGroup
  obtain ⟨G, instG, hCard, hJonsson⟩ := hGroup X op hX hAlg
  let : Group G := instG
  have hG : Uncountable G := Cardinal.aleph0_lt_mk_iff.mp (by
    rw [hCard]
    exact Cardinal.aleph0_lt_mk_iff.mpr hX)
  exact ⟨G, instG, hG, (proper_subgroup_cardinal_iff hG).mpr ⟨hCard ▸ hLimit, hJonsson⟩⟩

end OMA.R_mo_344896_R1
