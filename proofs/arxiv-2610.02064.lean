import OMAStatements.S_arxiv_2610_02064
import Mathlib

namespace OMA.P_arxiv_2610_02064

open InnerProductSpace Filter Topology

theorem hasSum_dual (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) (φ : StrongDual ℝ H) :
    HasSum (fun i => φ (b i) • toDual ℝ H (b i)) φ := by
  set v := (toDual ℝ H).symm φ with hv
  have h1 := b.hasSum_repr v
  have h2 : HasSum (fun i => toDual ℝ H (b.repr v i • b i)) (toDual ℝ H v) :=
    h1.map (toDual ℝ H).toLinearEquiv.toAddMonoidHom (toDual ℝ H).continuous
  have hφ : toDual ℝ H v = φ := by simp [hv]
  rw [hφ] at h2
  convert h2 using 1
  funext i
  rw [LinearIsometryEquiv.map_smulₛₗ, HilbertBasis.repr_apply_apply, starRingEnd_apply,
    star_trivial, ← hφ, toDual_apply_apply, real_inner_comm]

theorem coord_of_tendsto (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) (a : ℕ → ℝ) (c : StrongDual ℝ H)
    (hc : Tendsto (fun n => ∑ i ∈ Finset.range n, a i • toDual ℝ H (b i)) atTop (𝓝 c))
    (j : ℕ) : c (b j) = a j := by
  have h1 : Tendsto (fun n => (∑ i ∈ Finset.range n, a i • toDual ℝ H (b i)) (b j))
      atTop (𝓝 (c (b j))) :=
    ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.tendsto c).comp hc
  have h2 : ∀ n, j < n → (∑ i ∈ Finset.range n, a i • toDual ℝ H (b i)) (b j) = a j := by
    intro n hn
    have ho := b.orthonormal
    rw [orthonormal_iff_ite] at ho
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, toDual_apply_apply, ho, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [hn]
  have h3 : Tendsto (fun n => (∑ i ∈ Finset.range n, a i • toDual ℝ H (b i)) (b j))
      atTop (𝓝 (a j)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with n hn
    exact (h2 n hn).symm
  exact tendsto_nhds_unique h1 h3

theorem solution_main : type_of% @OMA.S_arxiv_2610_02064.main := by
  intro H _ _ _ _ _ b
  refine ⟨?_, fun φ => (hasSum_dual H b φ).tsum_eq⟩
  set P : ℕ → (ℕ → ℝ) → StrongDual ℝ H :=
    fun n a => ∑ i ∈ Finset.range n, a i • toDual ℝ H (b i) with hP
  have hPc : ∀ n, Continuous (P n) := by
    intro n
    exact continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
  set S : Set (ℕ → ℝ) := {a | ∃ c, Tendsto (fun n => P n a) atTop (𝓝 c)} with hS
  have hSm : MeasurableSet S :=
    MeasureTheory.StronglyMeasurable.measurableSet_exists_tendsto
      (fun n => (hPc n).stronglyMeasurable)
  apply measurable_of_tendsto_metrizable (f := fun n => S.indicator (P n))
  · intro n
    exact ((hPc n).measurable).indicator hSm
  · rw [tendsto_pi_nhds]
    intro a
    by_cases ha : a ∈ S
    · obtain ⟨c, hc⟩ := ha
      have hsum : HasSum (fun i => a i • toDual ℝ H (b i)) c := by
        have := hasSum_dual H b c
        simpa [coord_of_tendsto H b a c hc] using this
      simp only [Set.indicator_of_mem (show a ∈ S from ⟨c, hc⟩)]
      rw [hsum.tsum_eq]
      exact hc
    · simp only [Set.indicator_of_notMem ha]
      have hns : ¬ Summable (fun i => a i • toDual ℝ H (b i)) := by
        intro hs
        exact ha ⟨_, hs.hasSum.tendsto_sum_nat⟩
      rw [tsum_eq_zero_of_not_summable hns]
      exact tendsto_const_nhds

end OMA.P_arxiv_2610_02064

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02064.main :=
  OMA.P_arxiv_2610_02064.solution_main
