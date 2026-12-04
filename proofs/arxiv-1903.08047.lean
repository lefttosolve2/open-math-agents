import OMAStatements.S_arxiv_1903_08047
import Mathlib

-- Credit: @Oceanswave

/-!
# Disproof of `arxiv-1903.08047`: Median regression does not identify the parent law

We exhibit an explicit smooth strictly increasing coordinate `C` on `[-1, 1]` and two distinct
parent densities `P` and `Q` on `[-1, 1]` with identical median regression on `(-1, 1)`:

* `C.value u = 4 * u / (3 - u ^ 2) ^ 2`, which satisfies `C(-1) = -1`, `C(1) = 1`, and
  `C'(u) = 12 * (1 + u ^ 2) / (3 - u ^ 2) ^ 3 > 0` on `(-1, 1)`.
* `P.weight u = 1` (the uniform density on `[-1, 1]`).
* `Q.weight u = 2 * (1 - u ^ 2) / (1 + u ^ 2) ^ 2`, which is continuous on `[-1, 1]`, positive on
  `(-1, 1)`, and has primitive `2 * u / (1 + u ^ 2)`, hence total mass `2`.

Explicit rational primitives give
`∫ v in (-1)..u, C(v) * P(v) = 2 / (3 - u ^ 2) - 1` and
`∫ v in (-1)..u, C(v) * Q(v) = -(1 - u ^ 2) ^ 2 / (2 * (3 - u ^ 2) * (1 + u ^ 2))`.
For every `u ∈ (-1, 1)`, both parent densities yield
`medianRegression C P u = medianRegression C Q u = (C(u) + 2 * u / (3 - u ^ 2)) / 3`,
yet `cumulativeAt P (1 / 2) = 3 / 4 ≠ 9 / 10 = cumulativeAt Q (1 / 2)`.
-/

open Set MeasureTheory
open scoped Interval

private noncomputable def cVal (u : ℝ) : ℝ := 4 * u / (3 - u ^ 2) ^ 2

private noncomputable def qWeight (u : ℝ) : ℝ := 2 * (1 - u ^ 2) / (1 + u ^ 2) ^ 2

private noncomputable def cPrim (u : ℝ) : ℝ := 2 / (3 - u ^ 2)

private noncomputable def qPrim (u : ℝ) : ℝ := 2 * u / (1 + u ^ 2)

private noncomputable def cqPrim (u : ℝ) : ℝ := -((1 - u ^ 2) ^ 2) / (2 * (3 - u ^ 2) * (1 + u ^ 2))

private lemma three_sub_sq_pos {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 0 < 3 - x ^ 2 := by
  have hx1 : -1 ≤ x := hx.1
  have hx2 : x ≤ 1 := hx.2
  nlinarith

private lemma hasDerivAt_three_sub_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => 3 - y ^ 2) (-2 * x) x := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa [pow_one] using hasDerivAt_pow 2 x
  have h := (hasDerivAt_const x (3 : ℝ)).fun_sub hsq
  rwa [show (0 : ℝ) - 2 * x = -2 * x by ring] at h

private lemma hasDerivAt_one_add_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa [pow_one] using hasDerivAt_pow 2 x
  have h := (hasDerivAt_const x (1 : ℝ)).fun_add hsq
  rwa [show (0 : ℝ) + 2 * x = 2 * x by ring] at h

private lemma hasDerivAt_cVal {x : ℝ} (hx : 3 - x ^ 2 ≠ 0) :
    HasDerivAt cVal (12 * (1 + x ^ 2) / (3 - x ^ 2) ^ 3) x := by
  have h3 := hasDerivAt_three_sub_sq x
  have hden : HasDerivAt (fun y : ℝ => (3 - y ^ 2) ^ 2) (-4 * x * (3 - x ^ 2)) x := by
    have hmul := h3.fun_mul h3
    have hfun : (fun y : ℝ => (3 - y ^ 2) ^ 2) = fun y : ℝ => (3 - y ^ 2) * (3 - y ^ 2) :=
      funext fun y => sq (3 - y ^ 2)
    rw [hfun]
    rwa [show (-2 * x) * (3 - x ^ 2) + (3 - x ^ 2) * (-2 * x) = -4 * x * (3 - x ^ 2) by ring] at hmul
  have hnum : HasDerivAt (fun y : ℝ => 4 * y) 4 x := by
    simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
  have hdiv := hnum.fun_div hden (pow_ne_zero 2 hx)
  change HasDerivAt (fun y : ℝ => 4 * y / (3 - y ^ 2) ^ 2) _ x
  have heq : (4 * (3 - x ^ 2) ^ 2 - 4 * x * (-4 * x * (3 - x ^ 2))) / ((3 - x ^ 2) ^ 2) ^ 2 =
      12 * (1 + x ^ 2) / (3 - x ^ 2) ^ 3 := by
    field_simp [hx]
    ring
  rwa [heq] at hdiv

private lemma hasDerivAt_cPrim {x : ℝ} (hx : 3 - x ^ 2 ≠ 0) :
    HasDerivAt cPrim (cVal x) x := by
  have hdiv := (hasDerivAt_const x (2 : ℝ)).fun_div (hasDerivAt_three_sub_sq x) hx
  change HasDerivAt (fun y : ℝ => 2 / (3 - y ^ 2)) _ x
  have heq : (0 * (3 - x ^ 2) - 2 * (-2 * x)) / (3 - x ^ 2) ^ 2 = cVal x := by
    dsimp only [cVal]
    ring
  rwa [heq] at hdiv

private lemma hasDerivAt_qPrim (x : ℝ) :
    HasDerivAt qPrim (qWeight x) x := by
  have hnum : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h1ne : 1 + x ^ 2 ≠ 0 := by positivity
  have hdiv := hnum.fun_div (hasDerivAt_one_add_sq x) h1ne
  change HasDerivAt (fun y : ℝ => 2 * y / (1 + y ^ 2)) _ x
  have heq : (2 * (1 + x ^ 2) - 2 * x * (2 * x)) / (1 + x ^ 2) ^ 2 = qWeight x := by
    dsimp only [qWeight]
    ring
  rwa [heq] at hdiv

private lemma hasDerivAt_cqPrim {x : ℝ} (hx : 3 - x ^ 2 ≠ 0) :
    HasDerivAt cqPrim (cVal x * qWeight x) x := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa [pow_one] using hasDerivAt_pow 2 x
  have h1sub : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).fun_sub hsq
    rwa [show (0 : ℝ) - 2 * x = -2 * x by ring] at h
  have hnum : HasDerivAt (fun y : ℝ => -((1 - y ^ 2) ^ 2)) (4 * x * (1 - x ^ 2)) x := by
    have hmul := (h1sub.fun_mul h1sub).fun_neg
    have hfun : (fun y : ℝ => -((1 - y ^ 2) ^ 2)) =
        fun y : ℝ => -((1 - y ^ 2) * (1 - y ^ 2)) :=
      funext fun y => by rw [sq]
    rw [hfun]
    rwa [show -((-2 * x) * (1 - x ^ 2) + (1 - x ^ 2) * (-2 * x)) = 4 * x * (1 - x ^ 2) by ring] at hmul
  have hden : HasDerivAt (fun y : ℝ => 2 * (3 - y ^ 2) * (1 + y ^ 2))
      (8 * x * (1 - x ^ 2)) x := by
    have hprod := ((hasDerivAt_three_sub_sq x).const_mul (2 : ℝ)).fun_mul (hasDerivAt_one_add_sq x)
    rwa [show 2 * (-2 * x) * (1 + x ^ 2) + 2 * (3 - x ^ 2) * (2 * x) = 8 * x * (1 - x ^ 2) by ring] at hprod
  have h1ne : 1 + x ^ 2 ≠ 0 := by positivity
  have hden_ne : 2 * (3 - x ^ 2) * (1 + x ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hx) h1ne
  have hdiv := hnum.fun_div hden hden_ne
  change HasDerivAt (fun y : ℝ => -((1 - y ^ 2) ^ 2) / (2 * (3 - y ^ 2) * (1 + y ^ 2))) _ x
  have heq : (4 * x * (1 - x ^ 2) * (2 * (3 - x ^ 2) * (1 + x ^ 2)) -
      -((1 - x ^ 2) ^ 2) * (8 * x * (1 - x ^ 2))) / (2 * (3 - x ^ 2) * (1 + x ^ 2)) ^ 2 =
      cVal x * qWeight x := by
    dsimp only [cVal, qWeight]
    field_simp [hx, h1ne]
    ring
  rwa [heq] at hdiv

private lemma continuousOn_cVal : ContinuousOn cVal (Icc (-1 : ℝ) 1) :=
  fun _ hx => (hasDerivAt_cVal (three_sub_sq_pos hx).ne').continuousAt.continuousWithinAt

private lemma continuousOn_qWeight : ContinuousOn qWeight (Icc (-1 : ℝ) 1) := by
  have hnum : ContinuousOn (fun y : ℝ => 2 * (1 - y ^ 2)) (Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))
  have hden : ContinuousOn (fun y : ℝ => (1 + y ^ 2) ^ 2) (Icc (-1 : ℝ) 1) :=
    (continuousOn_const.add (continuousOn_id.pow 2)).pow 2
  exact hnum.div hden fun _ _ => by positivity

private lemma strictMonoOn_cVal : StrictMonoOn cVal (Icc (-1 : ℝ) 1) := by
  intro a ha b hb hab
  have ha3 : 0 < 3 - a ^ 2 := three_sub_sq_pos ha
  have hb3 : 0 < 3 - b ^ 2 := three_sub_sq_pos hb
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
  have hab_lb : -1 ≤ a * b := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hab2 : a ^ 2 * b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have h6 : 0 ≤ 6 - a ^ 2 - b ^ 2 := by linarith
  have hprod : -(6 - a ^ 2 - b ^ 2) ≤ a * b * (6 - a ^ 2 - b ^ 2) := by nlinarith
  have hfac : 0 < 9 + a * b * (6 - a ^ 2 - b ^ 2) - a ^ 2 * b ^ 2 := by
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hnum : 0 < b * (3 - a ^ 2) ^ 2 - a * (3 - b ^ 2) ^ 2 := by
    have hid : b * (3 - a ^ 2) ^ 2 - a * (3 - b ^ 2) ^ 2 =
        (b - a) * (9 + a * b * (6 - a ^ 2 - b ^ 2) - a ^ 2 * b ^ 2) := by ring
    rw [hid]
    exact mul_pos (sub_pos.mpr hab) hfac
  dsimp only [cVal]
  rw [div_lt_div_iff₀ (sq_pos_of_pos ha3) (sq_pos_of_pos hb3)]
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1903_08047.main) := by
  intro hmain
  let C : OMA.S_arxiv_1903_08047.Coordinate := {
    value := cVal
    continuous := continuousOn_cVal
    monotone := strictMonoOn_cVal
    left := by dsimp only [cVal]; norm_num
    right := by dsimp only [cVal]; norm_num
    derivative_pos := fun u hu => by
      have huIcc : u ∈ Icc (-1 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
      have h3 : 0 < 3 - u ^ 2 := three_sub_sq_pos huIcc
      rw [(hasDerivAt_cVal h3.ne').deriv]
      positivity
  }
  let P : OMA.S_arxiv_1903_08047.ParentDensity := {
    weight := fun _ => 1
    continuous := continuousOn_const
    positive := fun _ _ => one_pos
    mass := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
        (f := fun x : ℝ => x) (f' := fun _ => (1 : ℝ)) (fun x _ => hasDerivAt_id x)
        intervalIntegrable_const
      rw [h]
      norm_num
  }
  let Q : OMA.S_arxiv_1903_08047.ParentDensity := {
    weight := qWeight
    continuous := continuousOn_qWeight
    positive := fun u hu => by
      dsimp only [qWeight]
      have h1 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      positivity
    mass := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
        (f := qPrim) (f' := qWeight) (fun x _ => hasDerivAt_qPrim x)
        (continuousOn_qWeight.intervalIntegrable_of_Icc (by norm_num))
      rw [h]
      dsimp only [qPrim]
      norm_num
  }
  have hreg : ∀ u ∈ OMA.S_arxiv_1903_08047.parameterInterior,
      OMA.S_arxiv_1903_08047.medianRegression C P u =
      OMA.S_arxiv_1903_08047.medianRegression C Q u := by
    intro u hu
    have hlo : (-1 : ℝ) ≤ u := hu.1.le
    have hhi : u ≤ 1 := hu.2.le
    have hsub1 : Icc (-1 : ℝ) u ⊆ Icc (-1 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.trans hhi⟩
    have hsub2 : Icc u (1 : ℝ) ⊆ Icc (-1 : ℝ) 1 := fun x hx => ⟨hlo.trans hx.1, hx.2⟩
    have hp_den1 : (∫ _ in (-1 : ℝ)..u, (1 : ℝ)) = u + 1 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := u)
        (f := fun x : ℝ => x) (f' := fun _ => (1 : ℝ)) (fun x _ => hasDerivAt_id x)
        intervalIntegrable_const
      rw [h]
      ring
    have hp_den2 : (∫ _ in u..(1 : ℝ), (1 : ℝ)) = 1 - u := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := 1)
        (f := fun x : ℝ => x) (f' := fun _ => (1 : ℝ)) (fun x _ => hasDerivAt_id x)
        intervalIntegrable_const
      exact h
    have hp_num1 : (∫ v in (-1 : ℝ)..u, cVal v * 1) = cPrim u - cPrim (-1) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := u)
        (f := cPrim) (f' := cVal)
        (fun x hx => by
          rw [uIcc_of_le hlo] at hx
          exact hasDerivAt_cPrim (three_sub_sq_pos (hsub1 hx)).ne')
        ((continuousOn_cVal.mono hsub1).intervalIntegrable_of_Icc hlo)
      simpa [mul_one] using h
    have hp_num2 : (∫ v in u..(1 : ℝ), cVal v * 1) = cPrim 1 - cPrim u := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := 1)
        (f := cPrim) (f' := cVal)
        (fun x hx => by
          rw [uIcc_of_le hhi] at hx
          exact hasDerivAt_cPrim (three_sub_sq_pos (hsub2 hx)).ne')
        ((continuousOn_cVal.mono hsub2).intervalIntegrable_of_Icc hhi)
      simpa [mul_one] using h
    have hq_den1 : (∫ v in (-1 : ℝ)..u, qWeight v) = qPrim u - qPrim (-1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := u)
        (f := qPrim) (f' := qWeight) (fun x _ => hasDerivAt_qPrim x)
        ((continuousOn_qWeight.mono hsub1).intervalIntegrable_of_Icc hlo)
    have hq_den2 : (∫ v in u..(1 : ℝ), qWeight v) = qPrim 1 - qPrim u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := 1)
        (f := qPrim) (f' := qWeight) (fun x _ => hasDerivAt_qPrim x)
        ((continuousOn_qWeight.mono hsub2).intervalIntegrable_of_Icc hhi)
    have hcq_cont : ContinuousOn (fun v => cVal v * qWeight v) (Icc (-1 : ℝ) 1) :=
      continuousOn_cVal.mul continuousOn_qWeight
    have hq_num1 : (∫ v in (-1 : ℝ)..u, cVal v * qWeight v) = cqPrim u - cqPrim (-1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := u)
        (f := cqPrim) (f' := fun v => cVal v * qWeight v)
        (fun x hx => by
          rw [uIcc_of_le hlo] at hx
          exact hasDerivAt_cqPrim (three_sub_sq_pos (hsub1 hx)).ne')
        ((hcq_cont.mono hsub1).intervalIntegrable_of_Icc hlo)
    have hq_num2 : (∫ v in u..(1 : ℝ), cVal v * qWeight v) = cqPrim 1 - cqPrim u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := 1)
        (f := cqPrim) (f' := fun v => cVal v * qWeight v)
        (fun x hx => by
          rw [uIcc_of_le hhi] at hx
          exact hasDerivAt_cqPrim (three_sub_sq_pos (hsub2 hx)).ne')
        ((hcq_cont.mono hsub2).intervalIntegrable_of_Icc hhi)
    dsimp only [OMA.S_arxiv_1903_08047.medianRegression, C, P, Q]
    rw [hp_num1, hp_den1, hp_num2, hp_den2, hq_num1, hq_den1, hq_num2, hq_den2]
    have h3ne : 3 - u ^ 2 ≠ 0 := (three_sub_sq_pos ⟨hlo, hhi⟩).ne'
    have h1ne : 1 + u ^ 2 ≠ 0 := by positivity
    have hup : u + 1 ≠ 0 := by linarith [hu.1]
    have hum : 1 - u ≠ 0 := by linarith [hu.2]
    have hq1 : qPrim u - qPrim (-1) = (u + 1) ^ 2 / (1 + u ^ 2) := by
      dsimp only [qPrim]; field_simp [h1ne]; ring
    have hq2 : qPrim 1 - qPrim u = (1 - u) ^ 2 / (1 + u ^ 2) := by
      dsimp only [qPrim]; field_simp [h1ne]; ring
    have hc1 : cPrim (-1) = 1 := by dsimp only [cPrim]; norm_num
    have hc2 : cPrim 1 = 1 := by dsimp only [cPrim]; norm_num
    have hcq1 : cqPrim (-1) = 0 := by dsimp only [cqPrim]; norm_num
    have hcq2 : cqPrim 1 = 0 := by dsimp only [cqPrim]; norm_num
    rw [hq1, hq2, hc1, hc2, hcq1, hcq2]
    dsimp only [cPrim, cqPrim]
    field_simp [h3ne, h1ne, hup, hum]
    ring
  have hcdf := hmain C P Q hreg (1 / 2) ⟨by norm_num, by norm_num⟩
  have hp_half : OMA.S_arxiv_1903_08047.cumulativeAt P (1 / 2) = 3 / 4 := by
    dsimp only [OMA.S_arxiv_1903_08047.cumulativeAt, P]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := (1 / 2 : ℝ))
      (f := fun x : ℝ => x) (f' := fun _ => (1 : ℝ)) (fun x _ => hasDerivAt_id x)
      intervalIntegrable_const
    rw [h]
    norm_num
  have hq_half : OMA.S_arxiv_1903_08047.cumulativeAt Q (1 / 2) = 9 / 10 := by
    dsimp only [OMA.S_arxiv_1903_08047.cumulativeAt, Q]
    have hsub : Icc (-1 : ℝ) (1 / 2) ⊆ Icc (-1 : ℝ) 1 :=
      fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := (1 / 2 : ℝ))
      (f := qPrim) (f' := qWeight) (fun x _ => hasDerivAt_qPrim x)
      ((continuousOn_qWeight.mono hsub).intervalIntegrable_of_Icc (by norm_num))
    rw [h]
    dsimp only [qPrim]
    norm_num
  rw [hp_half, hq_half] at hcdf
  norm_num at hcdf
