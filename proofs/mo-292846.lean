import OMAStatements.S_mo_292846

/-!
# Proof of continuity of conditional expectation under continuous densities (`mo-292846`)

We set `g y = ∫ x, (p y x : ℝ) • x ∂ν`. Continuity of `g` follows from
`MeasureTheory.continuous_of_dominated` using the common `ν`-integrable bound `b`.
For `μ`-a.e. `ω`, `condDistrib X Y μ (Y ω) = ν.withDensity (p (Y ω))`, so
`g (Y ω) = ∫ x, x ∂(condDistrib X Y μ (Y ω))`, which agrees `μ`-a.e. with the
conditional expectation `μ[X | MeasurableSpace.comap Y inferInstance]`.
-/

namespace OMA.P_mo_292846

open scoped BigOperators

open MeasureTheory ProbabilityTheory

private lemma solve_main : ∀ (Ω E F : Type*) [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E) (Y : Ω → F)
    (ν : Measure E) (p : F → E → NNReal) (b : E → ℝ),
    Measurable Y → Integrable X μ →
    (∀ y, Measurable (p y)) →
    (∀ᵐ y ∂μ.map Y, condDistrib X Y μ y = ν.withDensity (fun x => p y x)) →
    (∀ᵐ x ∂ν, Continuous fun y => (p y x : ℝ)) →
    (∀ y, ∀ᵐ x ∂ν, (p y x : ℝ) * ‖x‖ ≤ b x) →
    Integrable b ν →
    ∃ g : F → E, Continuous g ∧ (g ∘ Y) =ᵐ[μ] μ[X | (inferInstance : MeasurableSpace F).comap Y] := by
  intro Ω E F _ _ _ _ _ _ _ _ _ _ _ _ μ _ X Y ν p b hY hX_int hp_meas hcd hp_cont hb_le hb_int
  let g : F → E := fun y => ∫ x, (p y x : ℝ) • x ∂ν
  refine ⟨g, ?_, ?_⟩
  · refine continuous_of_dominated (F := fun y x => (p y x : ℝ) • x) ?_ ?_ hb_int ?_
    · intro y
      exact (hp_meas y).coe_nnreal_real.aestronglyMeasurable.smul
        measurable_id.aestronglyMeasurable
    · intro y
      filter_upwards [hb_le y] with x hx
      rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact hx
    · filter_upwards [hp_cont] with x hx
      exact hx.smul continuous_const
  · have hae_cond : ∀ᵐ ω ∂μ, condDistrib X Y μ (Y ω) = ν.withDensity (fun x => p (Y ω) x) :=
      ae_of_ae_map hY.aemeasurable hcd
    have hce : (fun ω => ∫ x, x ∂(condDistrib X Y μ (Y ω))) =ᵐ[μ]
        μ[X | (inferInstance : MeasurableSpace F).comap Y] :=
      (condExp_ae_eq_integral_condDistrib hY hX_int.aestronglyMeasurable.aemeasurable
        stronglyMeasurable_id hX_int).symm
    filter_upwards [hae_cond, hce] with ω hcdω hceω
    change g (Y ω) = μ[X | (inferInstance : MeasurableSpace F).comap Y] ω
    rw [← hceω]
    dsimp [g]
    rw [hcdω, integral_withDensity_eq_integral_smul (hp_meas (Y ω))]
    simp only [NNReal.smul_def]

end OMA.P_mo_292846

theorem OMA.solution : type_of% @OMA.S_mo_292846.main :=
  OMA.P_mo_292846.solve_main
