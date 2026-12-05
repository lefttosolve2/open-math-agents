import OMAStatements.S_mo_348574
import Mathlib

open OMA.S_mo_348574

private def Y : Type := OnePoint ℕ

private def tξ : TopologicalSpace Y := (inferInstance : TopologicalSpace (OnePoint ℕ))

private theorem gen_open (U : Set Y)
    (hU : @IsOpen Y (TopologicalSpace.generateFrom {U : Set Y | Uᶜ.Finite}) U) :
    U = ∅ ∨ Uᶜ.Finite := by
  change TopologicalSpace.GenerateOpen _ U at hU
  induction hU with
  | basic s hs => exact Or.inr hs
  | univ => exact Or.inr (by simp)
  | inter s t _ _ hs ht =>
    rcases hs with rfl | hs
    · left
      simp
    rcases ht with rfl | ht
    · left
      simp
    right
    rw [Set.compl_inter]
    exact hs.union ht
  | sUnion S _ ih =>
    by_cases h : ∃ s ∈ S, s ≠ ∅
    · obtain ⟨s, hsS, hs⟩ := h
      right
      have := (ih s hsS).resolve_left hs
      exact this.subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hsS))
    · left
      push Not at h
      exact Set.sUnion_eq_empty.mpr h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348574.main) := by
  intro h
  have hβ : IsBetaStructure (⊥ : TopologicalSpace Y) tξ := by
    refine ⟨⟨inferInstanceAs (CompactSpace (OnePoint ℕ)), inferInstanceAs (T2Space (OnePoint ℕ))⟩,
      bot_le, ?_⟩
    intro x U _ hx
    refine ⟨{x}, ?_, rfl, ?_⟩
    · letI : TopologicalSpace Y := ⊥
      haveI : DiscreteTopology Y := ⟨rfl⟩
      exact isOpen_discrete _
    · letI : TopologicalSpace Y := tξ
      haveI : T1Space Y := inferInstanceAs (T1Space (OnePoint ℕ))
      rw [closure_singleton]
      exact Set.singleton_subset_iff.mpr hx
  have h2 := (h Y ⊥ ⟨_, hβ⟩).1.2
  have hcomp : {U : Set Y | @IsCompact Y ⊥ Uᶜ} = {U : Set Y | Uᶜ.Finite} := by
    letI : TopologicalSpace Y := ⊥
    haveI : DiscreteTopology Y := ⟨rfl⟩
    ext U
    exact isCompact_iff_finite
  rw [hcomp] at h2
  have hne : @Ne Y ((0 : ℕ) : OnePoint ℕ) (OnePoint.infty : OnePoint ℕ) := OnePoint.coe_ne_infty 0
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ :=
    @t2_separation Y (TopologicalSpace.generateFrom {U : Set Y | Uᶜ.Finite}) h2 _ _ hne
  have hu' : uᶜ.Finite := (gen_open u hu).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨_, hxu⟩)
  have hv' : vᶜ.Finite := (gen_open v hv).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨_, hyv⟩)
  have hinf : Infinite Y :=
    Infinite.of_injective (fun n : ℕ => ((n : OnePoint ℕ) : Y)) OnePoint.coe_injective
  have hfin : (Set.univ : Set Y).Finite := by
    have := hu'.union hv'
    rw [← Set.compl_inter, Set.disjoint_iff_inter_eq_empty.mp huv, Set.compl_empty] at this
    exact this
  exact Set.infinite_univ hfin
