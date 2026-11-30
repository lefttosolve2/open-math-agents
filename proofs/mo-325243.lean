import OMAStatements.S_mo_325243
import Mathlib

open MeasureTheory ProbabilityTheory

private theorem key (x y : ℝ) (hy : y ≠ 0) :
    y * y / Real.sqrt (y^2 + 4*x^2) ≤ 2 * (y * y / Real.sqrt (x^2 + 4*y^2)) ∧
      (x ≠ 0 → y * y / Real.sqrt (y^2 + 4*x^2) < 2 * (y * y / Real.sqrt (x^2 + 4*y^2))) := by
  have hy2 : 0 < y * y := mul_self_pos.2 hy
  have ha : 0 < Real.sqrt (x^2 + 4*y^2) := Real.sqrt_pos.2 (by nlinarith [sq_nonneg x])
  have hb : 0 < Real.sqrt (y^2 + 4*x^2) := Real.sqrt_pos.2 (by nlinarith [sq_nonneg x])
  have hsq : (2 * Real.sqrt (y^2 + 4*x^2))^2 = 4 * (y^2 + 4*x^2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have h2 : 2 * (y * y / Real.sqrt (x^2 + 4*y^2))
      = y * y / (Real.sqrt (x^2 + 4*y^2) / 2) := by ring
  rw [h2]
  constructor
  · have : Real.sqrt (x^2 + 4*y^2) ≤ 2 * Real.sqrt (y^2 + 4*x^2) :=
      (Real.sqrt_le_left (by positivity)).2 (by rw [hsq]; nlinarith [sq_nonneg x])
    exact div_le_div_of_nonneg_left hy2.le (by positivity) (by linarith)
  · intro hx
    have : Real.sqrt (x^2 + 4*y^2) < 2 * Real.sqrt (y^2 + 4*x^2) :=
      (Real.sqrt_lt' (by positivity)).2 (by rw [hsq]; nlinarith [mul_self_pos.2 hx])
    exact div_lt_div_of_pos_left hy2 (by positivity) (by linarith)

private theorem nrm (v : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanLin (Matrix.diagonal ![(1:ℝ), 2]) v‖
      = Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2) := by
  have h : ∀ i, Matrix.toEuclideanLin (Matrix.diagonal ![(1:ℝ), 2]) v i
      = ![(1:ℝ), 2] i * v i := fun i => Matrix.mulVec_diagonal _ _ i
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h, h]
  show Real.sqrt (‖(1:ℝ) * v 0‖ ^ 2 + ‖(2:ℝ) * v 1‖ ^ 2) = _
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325243.main) := by
  intro h
  have hM : (Matrix.diagonal ![(1:ℝ), 2]).PosDef :=
    Matrix.posDef_diagonal_iff.2 (fun i => by fin_cases i <;> norm_num)
  obtain ⟨hint, C, hC⟩ := h 2 _ hM
  have hMinv : (Matrix.diagonal ![(1:ℝ), 2])⁻¹ = Matrix.diagonal ![(1:ℝ), 1/2] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num
  let μ := stdGaussian (EuclideanSpace ℝ (Fin 2))
  let A : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun v => v 0 * v 0 / Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2)
  let B : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun v => v 1 * v 1 / Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2)
  have eA : (fun v => OMA.S_mo_325243.outerOverNorm (Matrix.diagonal ![(1:ℝ), 2]) v 0 0) = A :=
    funext fun v => congrArg (v 0 * v 0 / ·) (nrm v)
  have eB : (fun v => OMA.S_mo_325243.outerOverNorm (Matrix.diagonal ![(1:ℝ), 2]) v 1 1) = B :=
    funext fun v => congrArg (v 1 * v 1 / ·) (nrm v)
  have hA : Integrable A μ := by
    rw [← eA]
    exact hint 0 0
  have hB : Integrable B μ := by
    rw [← eB]
    exact hint 1 1
  have IA : ∫ v, A v ∂μ = (C • Matrix.diagonal ![(1:ℝ), 1/2]) 0 0 := by
    rw [← eA, ← hMinv, ← hC]
    rfl
  have IB : ∫ v, B v ∂μ = (C • Matrix.diagonal ![(1:ℝ), 1/2]) 1 1 := by
    rw [← eB, ← hMinv, ← hC]
    rfl
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)
  have hmp : MeasurePreserving e μ μ := ⟨e.continuous.measurable, stdGaussian_map e⟩
  have hAe : Integrable (fun v => A (e v)) μ := hmp.integrable_comp_of_integrable hA
  have IAe : ∫ v, A (e v) ∂μ = ∫ v, A v ∂μ :=
    hmp.integral_comp e.toHomeomorph.measurableEmbedding A
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v => 2 * B v - A (e v)
  have hf : Integrable f μ := (hB.const_mul 2).sub hAe
  have hfv : ∀ v, f v = 2 * (v 1 * v 1 / Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2))
      - v 1 * v 1 / Real.sqrt (v 1 ^ 2 + 4 * v 0 ^ 2) := fun v => rfl
  have h0 : ∫ v, f v ∂μ = 0 := by
    show ∫ v, (2 * B v - A (e v)) ∂μ = 0
    rw [integral_sub (hB.const_mul 2) hAe, integral_const_mul, IAe, IA, IB,
      show (C • Matrix.diagonal ![(1:ℝ), 1/2]) 1 1 = C * (1/2) from rfl,
      show (C • Matrix.diagonal ![(1:ℝ), 1/2]) 0 0 = C * 1 from rfl]
    ring
  have hnn : 0 ≤ f := fun v => by
    show (0:ℝ) ≤ f v
    rw [hfv]
    by_cases hy : v 1 = 0
    · simp [hy]
    · exact sub_nonneg.2 (key (v 0) (v 1) hy).1
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 0 ≠ 0 ∧ v 1 ≠ 0}
  have hS : S ⊆ Function.support f := fun v hv => by
    show f v ≠ 0
    rw [hfv]
    exact (sub_pos.2 ((key (v 0) (v 1) hv.2).2 hv.1)).ne'
  have h1 : gaussianReal 0 1 ({(0:ℝ)}ᶜ) = 1 := by
    have := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [prob_compl_eq_one_sub (MeasurableSet.singleton 0), measure_singleton, tsub_zero]
  have hsupp : 0 < μ (Function.support f) :=
    calc (0 : ENNReal) < Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
          (Set.univ.pi fun _ => {(0:ℝ)}ᶜ) := by
          rw [Measure.pi_pi]
          simp [h1]
      _ ≤ Measure.pi (fun _ : Fin 2 => gaussianReal 0 1) (WithLp.toLp 2 ⁻¹' S) :=
          measure_mono (fun w hw => ⟨hw 0 trivial, hw 1 trivial⟩)
      _ ≤ (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)).map (WithLp.toLp 2) S :=
          Measure.le_map_apply (by fun_prop) S
      _ = μ S := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) => m S)
          map_pi_eq_stdGaussian
      _ ≤ μ (Function.support f) := measure_mono hS
  exact ((integral_pos_iff_support_of_nonneg hnn hf).2 hsupp).ne' h0
