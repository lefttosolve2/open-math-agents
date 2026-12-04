import OMAStatements.S_arxiv_2610_02064
import Mathlib

open InnerProductSpace

namespace OMA.S_arxiv_2610_02064_aux

section
variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma summable_iff_sq (b : HilbertBasis ℕ ℝ H) (a : ℕ → ℝ) :
    Summable (fun i => a i • toDual ℝ H (b i)) ↔ Summable (fun i => a i ^ 2) := by
  have h1 : Summable (fun i => a i • toDual ℝ H (b i)) ↔ Summable (fun i => a i • b i) := by
    constructor
    · intro h
      have := h.map (toDual ℝ H).symm (toDual ℝ H).symm.continuous
      exact this.congr fun i => by simp
    · intro h
      have := h.map (toDual ℝ H) (toDual ℝ H).continuous
      exact this.congr fun i => by simp
  rw [h1]
  have h2 := b.orthonormal.orthogonalFamily.summable_iff_norm_sq_summable a
  simp only [LinearIsometry.toSpanSingleton_apply, Real.norm_eq_abs, sq_abs] at h2
  exact h2

lemma measurableSet_sq_summable :
    MeasurableSet {a : ℕ → ℝ | Summable (fun i => a i ^ 2)} := by
  have hset : {a : ℕ → ℝ | Summable (fun i => a i ^ 2)} =
      ⋃ M : ℕ, ⋂ n : ℕ, {a : ℕ → ℝ | ∑ i ∈ Finset.range n, a i ^ 2 ≤ M} := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro h
      refine ⟨⌈∑' i, a i ^ 2⌉₊, fun n => ?_⟩
      exact (h.sum_le_tsum (Finset.range n) (fun i _ => sq_nonneg _)).trans (Nat.le_ceil _)
    · rintro ⟨M, hM⟩
      exact summable_of_sum_range_le (fun n => sq_nonneg _) hM
  rw [hset]
  refine MeasurableSet.iUnion fun M => MeasurableSet.iInter fun n => ?_
  refine measurableSet_le ?_ measurable_const
  exact (continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2).measurable
end

end OMA.S_arxiv_2610_02064_aux

open OMA.S_arxiv_2610_02064_aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02064.main := by
  intro H _ _ _ _ _ b
  classical
  constructor
  · set T := {a : ℕ → ℝ | Summable (fun i => a i ^ 2)} with hT
    have hTm : MeasurableSet T := measurableSet_sq_summable
    let g : ℕ → (ℕ → ℝ) → StrongDual ℝ H := fun n a =>
      if a ∈ T then ∑ i ∈ Finset.range n, a i • toDual ℝ H (b i) else 0
    have hgm : ∀ n, Measurable (g n) := by
      intro n
      refine Measurable.ite hTm ?_ measurable_const
      exact (continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const).measurable
    refine measurable_of_tendsto_metrizable hgm (tendsto_pi_nhds.mpr fun a => ?_)
    by_cases ha : a ∈ T
    · have hs : Summable (fun i => a i • toDual ℝ H (b i)) := (summable_iff_sq H b a).mpr ha
      have := hs.hasSum.tendsto_sum_nat
      refine this.congr fun n => ?_
      simp only [g, if_pos ha]
    · have hs : ¬ Summable (fun i => a i • toDual ℝ H (b i)) := fun h =>
        ha ((summable_iff_sq H b a).mp h)
      rw [tsum_eq_zero_of_not_summable hs]
      refine tendsto_const_nhds.congr fun n => ?_
      simp only [g, if_neg ha]
  · intro φ
    set v := (toDual ℝ H).symm φ with hv
    have hφ : toDual ℝ H v = φ := by simp [hv]
    have h1 := b.hasSum_repr v
    have h2 := h1.map (toDual ℝ H) (toDual ℝ H).continuous
    rw [hφ] at h2
    refine HasSum.tsum_eq (h2.congr_fun fun i => ?_)
    simp only [Function.comp_apply, map_smulₛₗ, HilbertBasis.repr_apply_apply]
    rw [← hφ, toDual_apply_apply, real_inner_comm]
    simp
