import OMAStatements.S_arxiv_2507_15589
import Mathlib

-- As in the paper: N p ≤ E[∑ Xᵢ] ≤ N P[A] + r N with A = {∑ Xᵢ ≥ r N}, since ∑ Xᵢ ≤ N on A
-- and ∑ Xᵢ < r N off A. Each Xᵢ is the indicator of {Xᵢ = 1}, so E[Xᵢ] = P[Xᵢ = 1].

namespace OMA.Proof_arxiv_2507_15589

open MeasureTheory

theorem main_proof : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (X : Fin N → Ω → ℝ) (p r : ℝ), 1 ≤ N → 0 ≤ r →
    (∀ i, Measurable (X i)) → (∀ i w, X i w = 0 ∨ X i w = 1) →
    (∀ i, p ≤ μ.real {w | X i w = 1}) →
    p - r ≤ μ.real {w | r * N ≤ ∑ i, X i w} := by
  intro Ω _ μ _ N X p r hN hr hm h01 hp
  have hs : ∀ i, MeasurableSet {w | X i w = 1} := fun i => hm i (measurableSet_singleton 1)
  have hind : ∀ i, X i = {w | X i w = 1}.indicator 1 := by
    intro i; funext w
    rcases h01 i w with h | h
    · rw [Set.indicator_of_notMem (by simp [h]), h]
    · rw [Set.indicator_of_mem (by simp [h]), h, Pi.one_apply]
  have hint : ∀ i, Integrable (X i) μ := by
    intro i; rw [hind i]; exact (integrable_const 1).indicator (hs i)
  have hEX : ∀ i, ∫ w, X i w ∂μ = μ.real {w | X i w = 1} := by
    intro i
    conv_lhs => rw [hind i]
    exact integral_indicator_one (hs i)
  set S : Ω → ℝ := fun w => ∑ i, X i w with hS
  set A := {w | r * N ≤ S w} with hA
  have hmS : Measurable S := Finset.measurable_sum _ (fun i _ => hm i)
  have hAm : MeasurableSet A := measurableSet_le measurable_const hmS
  have hX1 : ∀ i w, X i w ≤ 1 := fun i w => by rcases h01 i w with h | h <;> rw [h] <;> norm_num
  have hSle : ∀ w, S w ≤ N := by
    intro w
    calc S w = ∑ i, X i w := rfl
      _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hX1 i w)
      _ = N := by simp
  have hpt : ∀ w, S w ≤ (N : ℝ) * A.indicator 1 w + r * N := by
    intro w
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw, Pi.one_apply]
      have := hSle w
      nlinarith
    · rw [Set.indicator_of_notMem hw]
      simp only [hA, Set.mem_ofPred_eq, not_le] at hw
      linarith
  have hintS : ∫ w, S w ∂μ = ∑ i, μ.real {w | X i w = 1} := by
    rw [hS, integral_finsetSum _ (fun i _ => hint i)]
    exact Finset.sum_congr rfl (fun i _ => hEX i)
  have hlow : (N : ℝ) * p ≤ ∫ w, S w ∂μ := by
    rw [hintS]
    calc (N : ℝ) * p = ∑ _i : Fin N, p := by simp
      _ ≤ ∑ i, μ.real {w | X i w = 1} := Finset.sum_le_sum (fun i _ => hp i)
  have hintA : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hAm
  have hup : ∫ w, S w ∂μ ≤ (N : ℝ) * μ.real A + r * N := by
    have hSint : Integrable S μ := integrable_finsetSum _ (fun i _ => hint i)
    have := integral_mono (g := fun w => (N : ℝ) * A.indicator 1 w + r * N) hSint
      ((hintA.const_mul (N : ℝ)).add (integrable_const (r * N))) hpt
    have hR : ∫ x, ((N : ℝ) * A.indicator 1 x + r * N) ∂μ =
        (N : ℝ) * μ.real A + r * N := by
      rw [integral_add (hintA.const_mul (N : ℝ)) (integrable_const _), integral_const_mul,
        integral_indicator_one hAm, integral_const, probReal_univ, one_smul]
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have : (N : ℝ) * p ≤ (N : ℝ) * (μ.real A + r) := by nlinarith
  have := le_of_mul_le_mul_left this hNpos
  linarith

end OMA.Proof_arxiv_2507_15589

open OMA.Proof_arxiv_2507_15589 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15589.main := main_proof
