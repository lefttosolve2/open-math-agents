import OMAStatements.S_arxiv_2507_15589

namespace OMA.P_arxiv_2507_15589

open OMA.S_arxiv_2507_15589 MeasureTheory

theorem solution : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (X : Fin N → Ω → ℝ) (p r : ℝ), 1 ≤ N → 0 ≤ r →
    (∀ i, Measurable (X i)) → (∀ i w, X i w = 0 ∨ X i w = 1) →
    (∀ i, p ≤ μ.real {w | X i w = 1}) →
    p - r ≤ μ.real {w | r * N ≤ ∑ i, X i w} := by
  intro Ω _ μ _ N X p r hN hr hmeas h01 hp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hX_le1 : ∀ i w, X i w ≤ 1 := fun i w => by
    rcases h01 i w with h | h <;> linarith
  have hX_ge0 : ∀ i w, 0 ≤ X i w := fun i w => by
    rcases h01 i w with h | h <;> linarith
  have hX_int : ∀ i, Integrable (X i) μ := fun i => by
    refine Integrable.of_bound (hmeas i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hX_ge0 i w)]
    exact hX_le1 i w
  let S : Ω → ℝ := fun w => ∑ i : Fin N, X i w
  have hS_int : Integrable S μ := integrable_finset_sum _ fun i _ => hX_int i
  have hS_meas : Measurable S := Finset.measurable_sum _ fun i _ => hmeas i
  have hS_leN : ∀ w, S w ≤ (N : ℝ) := fun w => by
    calc
      ∑ i : Fin N, X i w ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hX_le1 i w
      _ = (N : ℝ) := by simp
  have hX_integral : ∀ i, ∫ w, X i w ∂μ = μ.real {w | X i w = 1} := by
    intro i
    have hset : MeasurableSet {w | X i w = 1} := hmeas i (measurableSet_singleton 1)
    have hind : X i = ({w | X i w = 1}).indicator (fun _ => (1 : ℝ)) := by
      ext w
      by_cases hw : X i w = 1
      · simp [Set.indicator, hw]
      · have hw0 : X i w = 0 := (h01 i w).resolve_right hw
        simp [Set.indicator, hw0]
    conv_lhs => rw [hind]
    rw [integral_indicator_const _ hset, smul_eq_mul, mul_one]
  have hS_ge : (N : ℝ) * p ≤ ∫ w, S w ∂μ := by
    have hsum : ∫ w, S w ∂μ = ∑ i : Fin N, ∫ w, X i w ∂μ :=
      integral_finset_sum _ fun i _ => hX_int i
    rw [hsum]
    calc
      (N : ℝ) * p = ∑ _i : Fin N, p := by simp
      _ ≤ ∑ i : Fin N, μ.real {w | X i w = 1} := Finset.sum_le_sum fun i _ => hp i
      _ = ∑ i : Fin N, ∫ w, X i w ∂μ := Finset.sum_congr rfl fun i _ => (hX_integral i).symm
  let A : Set Ω := {w | r * (N : ℝ) ≤ S w}
  have hA_meas : MeasurableSet A := hS_meas measurableSet_Ici
  have hdom : ∀ w, S w ≤ r * (N : ℝ) + A.indicator (fun _ => (N : ℝ)) w := by
    intro w
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw]
      have h1 : 0 ≤ r * (N : ℝ) := mul_nonneg hr hNpos.le
      linarith [hS_leN w]
    · rw [Set.indicator_of_notMem hw, add_zero]
      have hlt : S w < r * (N : ℝ) := lt_of_not_ge hw
      exact hlt.le
  have hdom_int : Integrable (fun w => r * (N : ℝ) + A.indicator (fun _ => (N : ℝ)) w) μ :=
    (integrable_const (r * (N : ℝ))).add ((integrable_const (N : ℝ)).indicator hA_meas)
  have hS_le : ∫ w, S w ∂μ ≤ r * (N : ℝ) + (N : ℝ) * μ.real A := by
    calc
      ∫ w, S w ∂μ ≤ ∫ w, (r * (N : ℝ) + A.indicator (fun _ => (N : ℝ)) w) ∂μ :=
        integral_mono hS_int hdom_int hdom
      _ = (∫ _w, r * (N : ℝ) ∂μ) + ∫ w, A.indicator (fun _ => (N : ℝ)) w ∂μ :=
        integral_add (integrable_const _) ((integrable_const _).indicator hA_meas)
      _ = r * (N : ℝ) + (N : ℝ) * μ.real A := by
        rw [integral_const, integral_indicator_const _ hA_meas]
        simp [Measure.real, mul_comm]
  have hineq : (N : ℝ) * (p - r) ≤ (N : ℝ) * μ.real A := by linarith
  exact le_of_mul_le_mul_left hineq hNpos

end OMA.P_arxiv_2507_15589

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15589.main := OMA.P_arxiv_2507_15589.solution
