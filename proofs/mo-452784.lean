import OMAStatements.S_mo_452784

open Set Filter OMA.S_mo_452784
open scoped Topology

namespace OMA.P_mo_452784

noncomputable section

private def a : ℝ := 1023 / 65528
private def b : ℝ := -3584 / 73719
private def u (t : ℝ) : ℝ := a * t ^ 4 + b / t ^ 9
private def uFirst (t : ℝ) : ℝ := 4 * a * t ^ 3 - 9 * b / t ^ 10
private def uSecond (t : ℝ) : ℝ := 12 * a * t ^ 2 + 90 * b / t ^ 11
private def potential (t : ℝ) : ℝ := (a / 5) * t ^ 5 + (-b / 8) / t ^ 8

private lemma smoothPowerSum (c d : ℝ) (m n : ℕ) :
    ContDiffOn ℝ ⊤ (fun t : ℝ => c * t ^ m + d / t ^ n) (Ioi 0) := by
  apply ContDiffOn.add
  · exact contDiffOn_const.mul ((contDiff_id.contDiffOn : ContDiffOn ℝ ⊤ id (Ioi (0 : ℝ))).pow m)
  · exact contDiffOn_const.div
      ((contDiff_id.contDiffOn : ContDiffOn ℝ ⊤ id (Ioi (0 : ℝ))).pow n)
      (fun t ht => pow_ne_zero n (ne_of_gt ht))

private lemma differentiablePower (n : ℕ) (t : ℝ) :
    DifferentiableAt ℝ (fun x : ℝ => x ^ n) t :=
  differentiableAt_id.pow n

private lemma derivPowerSum (c d : ℝ) (m n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    deriv (fun x : ℝ => c * x ^ m + d / x ^ n) t =
      c * ((m : ℝ) * t ^ (m - 1)) - d * ((n : ℝ) * t ^ (n - 1)) / (t ^ n) ^ 2 := by
  have leftDifferentiable : DifferentiableAt ℝ (fun x : ℝ => c * x ^ m) t :=
    (differentiablePower m t).const_mul c
  have rightDifferentiable : DifferentiableAt ℝ (fun x : ℝ => d / x ^ n) t :=
    (differentiableAt_const d).div (differentiablePower n t) (pow_ne_zero n ht)
  rw [deriv_fun_add leftDifferentiable rightDifferentiable, deriv_const_mul_field,
    deriv_const_div _ (differentiablePower n t) (pow_ne_zero n ht),
    deriv_pow_field, deriv_pow_field]
  ring

private lemma derivU {t : ℝ} (ht : t ≠ 0) : deriv u t = uFirst t := by
  change deriv (fun x : ℝ => a * x ^ 4 + b / x ^ 9) t = _
  rw [derivPowerSum _ _ _ _ ht]
  norm_num [uFirst]
  field_simp [ht]

private lemma derivFirst {t : ℝ} (ht : t ≠ 0) : deriv uFirst t = uSecond t := by
  have h : uFirst = fun x : ℝ => (4 * a) * x ^ 3 + (-(9 * b)) / x ^ 10 := by
    funext x
    simp [uFirst, sub_eq_add_neg, neg_div]
  rw [h, derivPowerSum _ _ _ _ ht, uSecond]
  norm_num
  field_simp [ht]
  ring

private lemma derivDerivU {t : ℝ} (ht : 0 < t) : deriv (deriv u) t = uSecond t := by
  have h : deriv u =ᶠ[𝓝 t] uFirst := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact derivU (ne_of_gt hx)
  rw [h.deriv_eq, derivFirst (ne_of_gt ht)]

private lemma derivPotential {t : ℝ} (ht : t ≠ 0) : deriv potential t = u t := by
  change deriv (fun x : ℝ => (a / 5) * x ^ 5 + (-b / 8) / x ^ 8) t = _
  rw [derivPowerSum _ _ _ _ ht]
  norm_num [u] <;> field_simp [ht] <;> ring

@[simp] private lemma metric00Coeffs : metric 0 0 = fun _ => 1 := by
  funext t
  norm_num [metric]

@[simp] private lemma metric01Coeffs : metric 0 1 = fun _ => 0 := by
  funext t
  norm_num [metric]

@[simp] private lemma metric10Coeffs : metric 1 0 = fun _ => 0 := by
  funext t
  norm_num [metric]

@[simp] private lemma metric11Coeffs : metric 1 1 = fun t => t ^ 12 := by
  funext t
  norm_num [metric]

@[simp] private lemma timeField (f : Coeff) : field f 0 = f := by
  funext t
  norm_num [field]

@[simp] private lemma angularField (f : Coeff) : field f 1 = fun _ => 0 := by
  funext t
  norm_num [field]

@[simp] private lemma timeDerivative (f : Coeff) : coordDerivative 0 f = deriv f := by
  funext t
  norm_num [coordDerivative]

@[simp] private lemma connection000 : christoffel 0 0 0 = fun _ => 0 := by
  funext t
  norm_num [christoffel]

@[simp] private lemma connection110 : christoffel 1 1 0 = fun t => 6 / t := by
  funext t
  norm_num [christoffel]

private lemma christoffelCorrect {t : ℝ} (ht : t ≠ 0) (k i j : Index) :
    christoffel k i j t = leviCivitaFormula k i j t := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [christoffel, leviCivitaFormula, Fin.sum_univ_two, inverseMetric,
      coordDerivative, metric, deriv_pow_field] <;>
    field_simp [ht] <;> ring

private lemma inverseCorrect {t : ℝ} (ht : t ≠ 0) (k j : Index) :
    (∑ m, inverseMetric k m t * metric m j t) = if k = j then 1 else 0 := by
  fin_cases k <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, inverseMetric, metric, pow_ne_zero _ ht]

private lemma lie00 (f : Coeff) : lieMetric f 0 0 = fun t => 2 * deriv f t := by
  funext t
  norm_num [lieMetric, Fin.sum_univ_two, coordDerivative, field, metric] <;> ring

private lemma lie01 (f : Coeff) : lieMetric f 0 1 = 0 := by
  funext t
  norm_num [lieMetric, Fin.sum_univ_two, coordDerivative, field, metric]

private lemma lie10 (f : Coeff) : lieMetric f 1 0 = 0 := by
  funext t
  norm_num [lieMetric, Fin.sum_univ_two, coordDerivative, field, metric]

private lemma lie11 (f : Coeff) : lieMetric f 1 1 = fun t => 12 * t ^ 11 * f t := by
  funext t
  norm_num [lieMetric, Fin.sum_univ_two, coordDerivative, field, metric, deriv_pow_field] <;> ring

private lemma divergenceZero {t : ℝ} (ht : 0 < t) (i : Index) :
    divergence (lieMetric u) i t = 0 := by
  have hn := ne_of_gt ht
  fin_cases i <;>
    norm_num [divergence, Fin.sum_univ_two, inverseMetric, covariantTwo, coordDerivative,
      christoffel, lie00, lie01, lie10, lie11, deriv_const_mul_field, derivU hn,
      derivDerivU ht, u, uFirst, uSecond] <;>
    field_simp [hn] <;> ring

private lemma connectionVariation (f : Coeff) (t : ℝ) :
    lieConnection f 0 0 0 t = deriv (deriv f) t := by
  norm_num [lieConnection, Fin.sum_univ_two, coordDerivative, field, christoffel]

private lemma curvatureComponent : curvature 1 0 1 0 = fun t => -(30 : ℝ) / t ^ 2 := by
  funext t
  norm_num [curvature, Fin.sum_univ_two, coordDerivative, christoffel, deriv_const_div_id]
  by_cases ht : t = 0
  · simp [ht]
  · field_simp [ht] <;> ring

private lemma curvatureVariation (f : Coeff) {t : ℝ} (ht : t ≠ 0) :
    lieCurvature f 1 0 1 0 t = 60 * f t / t ^ 3 - 60 * deriv f t / t ^ 2 := by
  norm_num [lieCurvature, Fin.sum_univ_two, coordDerivative, field, curvatureComponent,
    deriv_const_div _ (differentiablePower 2 t) (pow_ne_zero 2 ht), deriv_pow_field]
  field_simp [ht]
  ring

end

end OMA.P_mo_452784

open OMA.P_mo_452784 in
theorem OMA.solution : type_of% @OMA.S_mo_452784.main := by
  refine ⟨inferInstance, ?_, u, potential, smoothPowerSum a b 4 9,
    smoothPowerSum (a / 5) (-b / 8) 5 8, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hp : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    refine ⟨?_, inverseCorrect hp.ne', christoffelCorrect hp.ne'⟩
    simpa [metric] using (pow_pos hp 12)
  · intro t ht i
    fin_cases i <;>
      norm_num [Fin.sum_univ_two, inverseMetric, coordDerivative, field, derivPotential (ne_of_gt ht)]
  · intro t ht i
    exact divergenceZero (lt_trans zero_lt_one ht.1) i
  · intro t ht j
    rcases ht with rfl | rfl <;> fin_cases j <;>
      norm_num [lie00, lie01, metric, derivU, uFirst, a, b]
  · refine ⟨3 / 2, by norm_num, ?_, ?_⟩
    · rw [connectionVariation, derivDerivU (by norm_num)]
      norm_num [uSecond, a, b]
    · rw [curvatureVariation u (t := 3 / 2) (by norm_num),
        derivU (t := 3 / 2) (by norm_num)]
      norm_num [u, uFirst, a, b]
