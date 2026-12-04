import OMAStatements.S_mo_92533
import Mathlib

open MeasureTheory Set OMA.S_mo_92533

private theorem rotation_one (R : Rot 1) : R = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i
  fin_cases j
  have hr := (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).2
  simpa [Matrix.det_fin_one] using hr

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92533.main) := by
  intro h
  let μ : Measure (Rot 1) := Measure.dirac 1
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let : μ.IsMulLeftInvariant := ⟨fun g => by rw [rotation_one g]; simp⟩
  let A : Set (V 1) := Icc (fun _ => 0) (fun _ => 1)
  let B : Set (V 1) := Icc (fun _ => 2) (fun _ => 3)
  let fA : V 1 → ℂ := A.indicator (fun _ => 1)
  let fB : V 1 → ℂ := B.indicator (fun _ => 1)
  let f : V 1 → ℂ := fA - fB
  have hA : volume A = 1 := by
    rw [show A = Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 1) from rfl, Real.volume_Icc_pi]
    norm_num
  have hB : volume B = 1 := by
    rw [show B = Icc (fun _ : Fin 1 => (2 : ℝ)) (fun _ => 3) from rfl, Real.volume_Icc_pi]
    norm_num
  have hAmeas : MeasurableSet A := measurableSet_Icc
  have hBmeas : MeasurableSet B := measurableSet_Icc
  have hiA : Integrable fA := (integrable_indicator_iff hAmeas).2
    (integrableOn_const (by rw [hA]; exact ENNReal.one_ne_top))
  have hiB : Integrable fB := (integrable_indicator_iff hBmeas).2
    (integrableOn_const (by rw [hB]; exact ENNReal.one_ne_top))
  have hr (x : V 1) : radial μ f x = f x := by
    unfold radial
    have he : (fun R : Rot 1 => f ((R : Matrix (Fin 1) (Fin 1) ℝ).mulVec x)) =
        fun _ => f x := by
      funext R
      rw [rotation_one R]
      simp
    rw [he]
    norm_num
  have hn := h 1 (by decide) μ f (hiA.sub hiB) (fun ε hε => by
    refine ⟨1, fun _ => 1, fun _ => 0, ?_⟩
    simpa [hr] using hε) (0 : V 1)
  apply hn
  change (∫ x : V 1,
    Complex.exp (-2 * Real.pi * Complex.I * (∑ i, (x i : ℂ) * (0 : V 1) i)) * f x) = 0
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero,
    Complex.exp_zero, one_mul]
  change (∫ x, fA x - fB x) = 0
  rw [integral_sub hiA hiB, integral_indicator_const 1 hAmeas,
    integral_indicator_const 1 hBmeas]
  simp [measureReal_def, hA, hB]
