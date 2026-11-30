import OMAStatements.S_mo_67675

open MeasureTheory ProbabilityTheory Set OMA.S_mo_67675

theorem OMA.solution : type_of% @OMA.S_mo_67675.main := by
  intro C hC
  constructor
  · rintro ⟨F, hF, hpush⟩
    let B : ℕ → (ℕ → Bool) → Bool := fun i x => F x i
    have hB (i : ℕ) : Measurable (B i) := (measurable_pi_apply i).comp hF
    refine ⟨B, hB, fun μ hμ => ?_⟩
    let _ : IsProbabilityMeasure μ := hC μ hμ
    have hi (i : ℕ) : μ.map (B i) = fairCoin := by
      change μ.map (Function.eval i ∘ F) = fairCoin
      rw [← Measure.map_map (measurable_pi_apply i) hF, hpush μ hμ, cantorLebesgue,
        Measure.infinitePi_map_eval]
    refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hB).2 ?_, hi⟩
    simp_rw [hi]
    exact hpush μ hμ
  · rintro ⟨B, hB, h⟩
    refine ⟨fun x i => B i x, measurable_pi_iff.2 hB, ?_⟩
    intro μ hμ
    obtain ⟨hindep, hi⟩ := h μ hμ
    simpa only [hi, cantorLebesgue] using hindep.map_fun_eq_infinitePi_map hB
