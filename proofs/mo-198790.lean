import OMAStatements.S_mo_198790
open OMA.S_mo_198790
open MeasureTheory ProbabilityTheory Set Filter
namespace OMAAux_S_mo_198790
open MeasureTheory ProbabilityTheory Set Filter
theorem main_aux : ¬ ((∀ (m : ℕ) (K : Set (Fin m → ℝ)) (μ : Measure (Fin m → ℝ))
      (f : (Fin m → ℝ) → ℝ), IsCompact K → μ Kᶜ = 0 → Continuous f →
      Measure.map f μ ≠ gaussianReal 0 1) ∧
    (∀ d : ℕ, ∀ f : BoundedContinuousFunction (Fin d → ℝ) ℝ,
      Tendsto (fun n : ℕ => ∫ x, f (blockSums d n x) ∂cubeLaw d n)
        atTop (nhds (∫ x, f x ∂gaussianVector d)))) := by
  intro h
  have hu : uniformCoordinate = 0 := by
    unfold uniformCoordinate uniformOn
    have hs : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hinf : (Icc (-Real.sqrt 3) (Real.sqrt 3)).Infinite := Icc_infinite (by linarith)
    have hc : Measure.count (Icc (-Real.sqrt 3) (Real.sqrt 3)) = ⊤ :=
      Measure.count_apply_infinite hinf
    unfold ProbabilityTheory.cond
    rw [hc, ENNReal.inv_top, zero_smul]
  have h2 := h.2 1 (BoundedContinuousFunction.const _ 1)
  have h0 : (fun n : ℕ => ∫ x, (BoundedContinuousFunction.const (Fin 1 → ℝ) (1:ℝ)) (blockSums 1 n x) ∂cubeLaw 1 n)
      =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : cubeLaw 1 n = 0 := by
      unfold cubeLaw
      simp only [hu]
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      have : Nonempty (Fin 1 × Fin n) := ⟨(0, ⟨0, hn⟩)⟩
      refine Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary _)) ?_
      rfl
    rw [this, integral_zero_measure]
  have h1 : (∫ x, (BoundedContinuousFunction.const (Fin 1 → ℝ) (1:ℝ)) x ∂gaussianVector 1) = 1 := by
    have : IsProbabilityMeasure (gaussianVector 1) := by
      unfold gaussianVector; infer_instance
    simp
  rw [h1] at h2
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' h0.symm) h2)
end OMAAux_S_mo_198790

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198790.main) := by exact @OMAAux_S_mo_198790.main_aux
