import OMAStatements.S_arxiv_2507_15589
import Mathlib

namespace OMA.P_arxiv_2507_15589

open MeasureTheory

/-- Reverse Markov inequality for a sum of `{0,1}`-valued random variables. -/
theorem key (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (X : Fin N → Ω → ℝ) (p r : ℝ) (hN : 1 ≤ N) (hr : 0 ≤ r)
    (hm : ∀ i, Measurable (X i)) (h01 : ∀ i w, X i w = 0 ∨ X i w = 1)
    (hp : ∀ i, p ≤ μ.real {w | X i w = 1}) :
    p - r ≤ μ.real {w | r * N ≤ ∑ i, X i w} := by
  classical
  have hSm : Measurable (fun w => ∑ i, X i w) :=
    Finset.measurable_sum _ (fun i _ => hm i)
  have hAm : MeasurableSet {w | r * (N : ℝ) ≤ ∑ i, X i w} :=
    measurableSet_le measurable_const hSm
  have hX0 : ∀ i w, 0 ≤ X i w := by
    intro i w
    rcases h01 i w with h | h <;> rw [h] <;> norm_num
  have hX1 : ∀ i w, X i w ≤ 1 := by
    intro i w
    rcases h01 i w with h | h <;> rw [h] <;> norm_num
  have hSle : ∀ w, ∑ i, X i w ≤ (N : ℝ) := by
    intro w
    calc ∑ i, X i w ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hX1 i w)
      _ = N := by simp
  have hXint : ∀ i, Integrable (X i) μ := by
    intro i
    refine Integrable.of_bound (hm i).aestronglyMeasurable 1 (ae_of_all _ ?_)
    intro w
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hX0 i w], hX1 i w⟩
  have hXi : ∀ i, ∫ w, X i w ∂μ = μ.real {w | X i w = 1} := by
    intro i
    have hset : MeasurableSet {w | X i w = 1} := (hm i) (measurableSet_singleton 1)
    have heq : ∀ w, X i w = Set.indicator {w | X i w = 1} (fun _ => (1 : ℝ)) w := by
      intro w
      by_cases h : X i w = 1
      · rw [Set.indicator_of_mem (by exact h)]
        exact h
      · rw [Set.indicator_of_notMem (by exact h)]
        rcases h01 i w with h0 | h1
        · exact h0
        · exact absurd h1 h
    calc ∫ w, X i w ∂μ
        = ∫ w, Set.indicator {w | X i w = 1} (fun _ => (1 : ℝ)) w ∂μ :=
          integral_congr_ae (ae_of_all _ heq)
      _ = μ.real {w | X i w = 1} := by
          rw [integral_indicator_const _ hset]
          simp
  have hSint : Integrable (fun w => ∑ i, X i w) μ :=
    integrable_finsetSum _ (fun i _ => hXint i)
  have hintS : ∫ w, ∑ i, X i w ∂μ = ∑ i, ∫ w, X i w ∂μ :=
    integral_finsetSum _ (fun i _ => hXint i)
  have hlow : (N : ℝ) * p ≤ ∫ w, ∑ i, X i w ∂μ := by
    rw [hintS]
    calc (N : ℝ) * p = ∑ _i : Fin N, p := by simp
      _ ≤ ∑ i, ∫ w, X i w ∂μ :=
          Finset.sum_le_sum (fun i _ => by rw [hXi i]; exact hp i)
  have hpt : ∀ w, ∑ i, X i w ≤ r * (N : ℝ)
      + (N : ℝ) * Set.indicator {w | r * (N : ℝ) ≤ ∑ i, X i w} (fun _ => (1 : ℝ)) w := by
    intro w
    by_cases hw : r * (N : ℝ) ≤ ∑ i, X i w
    · rw [Set.indicator_of_mem (by exact hw)]
      have h1 := hSle w
      have h2 : 0 ≤ r * (N : ℝ) := mul_nonneg hr (Nat.cast_nonneg N)
      linarith
    · rw [Set.indicator_of_notMem (by exact hw)]
      have h1 : ∑ i, X i w < r * (N : ℝ) := not_le.mp hw
      linarith
  have hIind : Integrable
      (fun w => (N : ℝ) * Set.indicator {w | r * (N : ℝ) ≤ ∑ i, X i w} (fun _ => (1 : ℝ)) w) μ :=
    ((integrable_const (1 : ℝ)).indicator hAm).const_mul _
  have hRint : Integrable (fun w => r * (N : ℝ)
      + (N : ℝ) * Set.indicator {w | r * (N : ℝ) ≤ ∑ i, X i w} (fun _ => (1 : ℝ)) w) μ :=
    (integrable_const _).add hIind
  have hup : ∫ w, ∑ i, X i w ∂μ ≤ r * (N : ℝ) + (N : ℝ) * μ.real {w | r * (N : ℝ) ≤ ∑ i, X i w} := by
    calc ∫ w, ∑ i, X i w ∂μ
        ≤ ∫ w, (r * (N : ℝ)
            + (N : ℝ) * Set.indicator {w | r * (N : ℝ) ≤ ∑ i, X i w} (fun _ => (1 : ℝ)) w) ∂μ :=
          integral_mono hSint hRint hpt
      _ = r * (N : ℝ) + (N : ℝ) * μ.real {w | r * (N : ℝ) ≤ ∑ i, X i w} := by
          have e1 : ∫ _w : Ω, r * (N : ℝ) ∂μ = r * (N : ℝ) := by simp
          have e2 : ∫ w, (N : ℝ)
              * Set.indicator {w | r * (N : ℝ) ≤ ∑ i, X i w} (fun _ => (1 : ℝ)) w ∂μ
              = (N : ℝ) * μ.real {w | r * (N : ℝ) ≤ ∑ i, X i w} := by
            rw [integral_const_mul, integral_indicator_const _ hAm]
            simp
          rw [integral_add (integrable_const _) hIind, e1, e2]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfin : (N : ℝ) * (p - r) ≤ (N : ℝ) * μ.real {w | r * (N : ℝ) ≤ ∑ i, X i w} := by
    linarith
  exact le_of_mul_le_mul_left hfin hNpos

end OMA.P_arxiv_2507_15589

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15589.main := by
  intro Ω _ μ _ N X p r hN hr hm h01 hp
  exact OMA.P_arxiv_2507_15589.key Ω μ N X p r hN hr hm h01 hp
