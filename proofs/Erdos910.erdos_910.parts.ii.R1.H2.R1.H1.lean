import OMAReductions.R_Erdos910_erdos_910_parts_ii_R1_H2_R1
import Mathlib

-- READY step Erdos910.erdos_910.parts.ii.R1.H2.R1.H1 | PR 113394 | by LB1 (claude-code, claude-opus-5-5)


open Set Topology TopologicalSpace Function

namespace LB1e910ns

lemma discrete_lt_one {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] :
    HasSmallInductiveDimensionLT Y 1 := by
  rw [hasSmallInductiveDimensionLT_one_iff]
  exact isTopologicalBasis_of_isOpen_of_nhds (fun u hu => hu.isOpen)
    (fun a u ha _ => ⟨u, isClopen_discrete u, ha, subset_rfl⟩)

lemma lt_two {Y : Type*} [TopologicalSpace Y] [T1Space Y] (f : Y → ℝ) (hf : IsInducing f)
    (hinj : Injective f) : HasSmallInductiveDimensionLT Y 2 := by
  refine .succ 1 {s | ∃ a b : ℝ, s = f ⁻¹' Ioo a b} ?_ ?_
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨a, b, rfl⟩
      exact isOpen_Ioo.preimage hf.continuous
    · intro y u hy hu
      obtain ⟨v, hv, rfl⟩ := hf.isOpen_iff.1 hu
      obtain ⟨l, u, hm, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hv.mem_nhds hy)
      exact ⟨_, ⟨l, u, rfl⟩, hm, fun z hz => hs hz⟩
  · rintro _ ⟨a, b, rfl⟩
    have hsub : frontier (f ⁻¹' Ioo a b) ⊆ f ⁻¹' {a, b} := by
      rw [(isOpen_Ioo.preimage hf.continuous).frontier_eq]
      rintro y ⟨hy1, hy2⟩
      have hcl : closure (f ⁻¹' Ioo a b) ⊆ f ⁻¹' Icc a b :=
        closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage hf.continuous)
      have h1 : a ≤ f y ∧ f y ≤ b := hcl hy1
      have h2 : ¬ (a < f y ∧ f y < b) := hy2
      simp only [mem_preimage, mem_insert_iff, mem_singleton_iff]
      by_contra hne
      push Not at hne
      exact h2 ⟨lt_of_le_of_ne h1.1 (Ne.symm hne.1), lt_of_le_of_ne h1.2 hne.2⟩
    have hfin : (frontier (f ⁻¹' Ioo a b)).Finite :=
      ((Set.toFinite {a, b}).preimage hinj.injOn).subset hsub
    have : Finite (frontier (f ⁻¹' Ioo a b)) := hfin.to_subtype
    exact discrete_lt_one

lemma main (n : ℕ) (hn : n ≤ 1) (X : Set (EuclideanSpace ℝ (Fin n))) :
    HasSmallInductiveDimensionLT X 2 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · have : Subsingleton X := ⟨fun x y => Subtype.ext (by ext i; exact i.elim0)⟩
    exact (discrete_lt_one (Y := X)).mono (by norm_num)
  · have hiso : Isometry (fun x : EuclideanSpace ℝ (Fin 1) => x 0) := by
      refine Isometry.of_dist_eq fun x y => ?_
      simp [EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs]
    have hemb := hiso.isEmbedding
    exact lt_two (fun y : X => (y : EuclideanSpace ℝ (Fin 1)) 0)
      (hemb.isInducing.comp IsInducing.subtypeVal) (hemb.injective.comp Subtype.val_injective)

end LB1e910ns

theorem LB1e910 : ∀ (n : ℕ), n ≤ 1 → ∀ X : Set (EuclideanSpace ℝ (Fin n)),
    smallInductiveDimension X ≤ 1 := by
  intro n hn X
  have h := LB1e910ns.main n hn X
  have := (smallInductiveDimension_le_iff (X := X) (n := 1)).2 h
  simpa using this


theorem OMA.solution : OMA.R_Erdos910_erdos_910_parts_ii_R1_H2_R1.H1 := LB1e910
