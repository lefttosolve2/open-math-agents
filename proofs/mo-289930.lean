import OMAStatements.S_mo_289930

namespace OMA.X_mo_289930
open OMA.S_mo_289930 MeasureTheory Set
open scoped ENNReal

noncomputable def P : Measure Bool :=
  ENNReal.ofReal (1 / 3) • Measure.dirac false + ENNReal.ofReal (2 / 3) • Measure.dirac true

theorem P_apply (S : Set Bool) :
    P S = S.indicator (fun _ => ENNReal.ofReal (1 / 3)) false + S.indicator (fun _ => ENNReal.ofReal (2 / 3)) true := by
  simp only [P, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
  simp [Set.indicator]

instance : IsProbabilityMeasure P := by
  constructor
  rw [P_apply]
  simp only [Set.indicator_of_mem (Set.mem_univ _)]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

noncomputable def X : Bool → ℝ := fun b => if b then 1 else 2
noncomputable def Y : Bool → ℝ := fun b => if b then 2 else 1

theorem X_main : ¬ (type_of% @OMA.S_mo_289930.main) := by
  intro h
  have hdom : ∀ x : ℝ, P {ω | x < X ω} ≤ P {ω | x < Y ω} := by
    intro x
    rw [P_apply, P_apply]
    by_cases h1 : x < 1
    · have : x < 2 := by linarith
      simp [Set.indicator, X, Y, h1, this]
    · by_cases h2 : x < 2
      · have a1 : false ∈ {ω | x < X ω} := by simp [X]; linarith
        have a2 : true ∉ {ω | x < X ω} := by simp [X]; linarith
        have a3 : false ∉ {ω | x < Y ω} := by simp [Y]; linarith
        have a4 : true ∈ {ω | x < Y ω} := by simp [Y]; linarith
        rw [indicator_of_mem a1, indicator_of_notMem a2, indicator_of_notMem a3, indicator_of_mem a4,
          add_zero, zero_add]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · simp [Set.indicator, X, Y, h1, h2]
  obtain ⟨N, hN, X', Y', Z, hX', hY', hZ, hmX, hmY, hc⟩ :=
    h Bool P X Y (measurable_of_finite _) (measurable_of_finite _)
      (fun ω => by cases ω <;> simp [X]) (fun ω => by cases ω <;> simp [Y]) hdom
  have hfN : false ∉ N := by
    intro hf
    rw [P_apply, Set.indicator_of_mem hf] at hN
    have : ENNReal.ofReal (1 / 3) = 0 := (add_eq_zero.1 hN).1
    rw [ENNReal.ofReal_eq_zero] at this; norm_num at this
  -- values at false
  have key : ∀ (V V' : Bool → ℝ) (c : ℝ), Measurable V' → P.map V' = P.map V → V false = c → V true ≠ c →
      V' false = c := by
    intro V V' c hV' hm hf ht
    have hV : Measurable V := measurable_of_finite _
    have e := congrArg (fun μ : Measure ℝ => μ {c}) hm
    rw [Measure.map_apply hV' (measurableSet_singleton c), Measure.map_apply hV (measurableSet_singleton c),
      P_apply, P_apply] at e
    by_contra hne
    have h1 : false ∉ V' ⁻¹' {c} := hne
    have h2 : false ∈ V ⁻¹' {c} := hf
    have h3 : true ∉ V ⁻¹' {c} := ht
    rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem h3] at e
    by_cases h4 : true ∈ V' ⁻¹' {c}
    · rw [Set.indicator_of_mem h4] at e
      simp only [zero_add, add_zero] at e
      rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at e
      norm_num at e
    · rw [Set.indicator_of_notMem h4] at e
      simp only [zero_add, add_zero] at e
      rw [eq_comm, ENNReal.ofReal_eq_zero] at e
      norm_num at e
  have hx : X' false = 2 := key X X' 2 hX' hmX (by simp [X]) (by simp [X])
  have hy : Y' false = 1 := key Y Y' 1 hY' hmY (by simp [Y]) (by simp [Y])
  obtain ⟨hz, hyz⟩ := hc false hfN
  rw [hx, hy] at hyz
  linarith

end OMA.X_mo_289930

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289930.main) := OMA.X_mo_289930.X_main
