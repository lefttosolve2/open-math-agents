import OMAStatements.S_arxiv_1903_08047

namespace OMA.S_arxiv_1903_08047

open Set MeasureTheory
open scoped Interval

noncomputable section

/-
In the common coordinate, the two shifted and doubled CDFs are u and
2u / (1 + u²). The antiderivatives of their first moments give the same
regression at location 4u / (3 - u²)².
-/

private def location (u : ℝ) : ℝ := 4 * u / (3 - u^2)^2
private def rank₂ (u : ℝ) : ℝ := 2 * u / (1 + u^2)
private def weight₂ (u : ℝ) : ℝ := 2 * (1 - u^2) / (1 + u^2)^2
private def moment₁ (u : ℝ) : ℝ := (u^2 - 1) / (3 - u^2)
private def moment₂ (u : ℝ) : ℝ := -((1 - u^2)^2 / (2 * (1 + u^2) * (3 - u^2)))
private def common (u : ℝ) : ℝ := (location u + 2 * u / (3 - u^2)) / 3

private theorem square_le {u : ℝ} (hu : u ∈ parameterDomain) : u^2 ≤ 1 := by
  exact pow_le_one₀ (n := 2) (abs_nonneg u) (abs_le.mpr hu) |> fun h => (sq_abs u) ▸ h

private theorem square_lt {u : ℝ} (hu : u ∈ parameterInterior) : u^2 < 1 := by
  exact pow_lt_one₀ (abs_nonneg u) (abs_lt.mpr hu) (by decide : 2 ≠ 0) |> fun h => (sq_abs u) ▸ h

private theorem location_deriv (u : ℝ) (hu : u ∈ parameterDomain) :
    HasDerivAt location (12 * (1 + u^2) / (3 - u^2)^3) u := by
  have hd : 3 - u^2 ≠ 0 := by linarith [square_le hu]
  convert (((hasDerivAt_id u).const_mul 4).div
    (((hasDerivAt_const u (3 : ℝ)).sub ((hasDerivAt_id u).pow 2)).pow 2)
    (pow_ne_zero 2 hd)) using 1 <;> try rfl
  simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
  field_simp
  ring

private theorem rank₂_deriv (u : ℝ) : HasDerivAt rank₂ (weight₂ u) u := by
  have hd : 1 + u^2 ≠ 0 := by positivity
  convert (((hasDerivAt_id u).const_mul 2).div
    ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).pow 2)) hd) using 1 <;> try rfl
  unfold weight₂
  simp only [Pi.add_apply, Pi.pow_apply, id_eq]
  field_simp
  ring

private theorem moment₁_deriv (u : ℝ) (hu : u ∈ parameterDomain) :
    HasDerivAt moment₁ (location u) u := by
  have hd : 3 - u^2 ≠ 0 := by linarith [square_le hu]
  convert (((hasDerivAt_id u).pow 2).sub_const 1).div
    ((hasDerivAt_const u (3 : ℝ)).sub ((hasDerivAt_id u).pow 2)) hd using 1 <;> try rfl
  unfold location
  simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
  field_simp
  ring

private theorem moment₂_deriv (u : ℝ) (hu : u ∈ parameterDomain) :
    HasDerivAt moment₂ (location u * weight₂ u) u := by
  have hd : 3 - u^2 ≠ 0 := by linarith [square_le hu]
  have hg : 1 + u^2 ≠ 0 := by positivity
  have hden : 2 * (1 + u^2) * (3 - u^2) ≠ 0 := by positivity
  have hone := hasDerivAt_const u (1 : ℝ)
  have hthree := hasDerivAt_const u (3 : ℝ)
  have hsquare := (hasDerivAt_id u).pow 2
  convert ((((hone.sub hsquare).pow 2).div
    ((((hone.add hsquare).const_mul 2).mul (hthree.sub hsquare))) hden).neg) using 1 <;> try rfl
  unfold location weight₂
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
  field_simp
  ring

private theorem weight₂_cont : Continuous weight₂ := by
  unfold weight₂
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  intro u
  positivity

private def coord : Coordinate where
  value := location
  continuous := fun u hu => (location_deriv u hu).continuousAt.continuousWithinAt
  monotone := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun u hu => (location_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(location_deriv u ⟨hu.1.le, hu.2.le⟩).deriv]
      have hden : 0 < 3 - u^2 := by linarith [square_lt hu]
      positivity
  left := by norm_num [location]
  right := by norm_num [location]
  derivative_pos := by
    intro u hu
    rw [(location_deriv u ⟨hu.1.le, hu.2.le⟩).deriv]
    have hden : 0 < 3 - u^2 := by linarith [square_lt hu]
    positivity

private theorem integral_primitive {f F : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ parameterDomain) (hb : b ∈ parameterDomain)
    (hF : ∀ u ∈ parameterDomain, HasDerivAt F (f u) u)
    (hf : ContinuousOn f parameterDomain) :
    (∫ u in a..b, f u) = F b - F a := by
  have hsub := Set.uIcc_subset_Icc ha hb
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hF u (hsub hu)) (hf.mono hsub).intervalIntegrable

private def first : ParentDensity where
  weight := fun _ => 1
  continuous := continuousOn_const
  positive := by intros; norm_num
  mass := by simp; norm_num

private theorem integral_weight₂ {a b : ℝ} (ha : a ∈ parameterDomain)
    (hb : b ∈ parameterDomain) :
    (∫ u in a..b, weight₂ u) = rank₂ b - rank₂ a :=
  integral_primitive ha hb (fun u _ => rank₂_deriv u) weight₂_cont.continuousOn

private def second : ParentDensity where
  weight := weight₂
  continuous := weight₂_cont.continuousOn
  positive := by
    intro u hu
    have h : 0 < 1 - u^2 := by linarith [square_lt hu]
    unfold weight₂
    positivity
  mass := by
    rw [integral_weight₂ (by norm_num [parameterDomain]) (by norm_num [parameterDomain])]
    norm_num [rank₂]

private theorem first_moment {a b : ℝ} (ha : a ∈ parameterDomain)
    (hb : b ∈ parameterDomain) :
    (∫ u in a..b, location u) = moment₁ b - moment₁ a :=
  integral_primitive ha hb moment₁_deriv coord.continuous

private theorem second_moment {a b : ℝ} (ha : a ∈ parameterDomain)
    (hb : b ∈ parameterDomain) :
    (∫ u in a..b, location u * weight₂ u) = moment₂ b - moment₂ a :=
  integral_primitive ha hb moment₂_deriv (coord.continuous.mul second.continuous)

private theorem first_regression (u : ℝ) (hu : u ∈ parameterInterior) :
    medianRegression coord first u = common u := by
  have hi : u ∈ parameterDomain := ⟨hu.1.le, hu.2.le⟩
  have hl : (-1 : ℝ) ∈ parameterDomain := by norm_num [parameterDomain]
  have hr : (1 : ℝ) ∈ parameterDomain := by norm_num [parameterDomain]
  have hleft : u + 1 ≠ 0 := by linarith [hu.1]
  have hright : 1 - u ≠ 0 := by linarith [hu.2]
  have hd : 3 - u^2 ≠ 0 := by linarith [square_le hi]
  unfold medianRegression common
  simp only [coord, first, mul_one, intervalIntegral.integral_const, smul_eq_mul]
  rw [first_moment hl hi, first_moment hi hr]
  norm_num [moment₁]
  field_simp
  ring

private theorem second_regression (u : ℝ) (hu : u ∈ parameterInterior) :
    medianRegression coord second u = common u := by
  have hi : u ∈ parameterDomain := ⟨hu.1.le, hu.2.le⟩
  have hl : (-1 : ℝ) ∈ parameterDomain := by norm_num [parameterDomain]
  have hr : (1 : ℝ) ∈ parameterDomain := by norm_num [parameterDomain]
  have hd : 3 - u^2 ≠ 0 := by linarith [square_le hi]
  have hg : 1 + u^2 ≠ 0 := by positivity
  have hleft : rank₂ u + 1 = (u + 1)^2 / (1 + u^2) := by
    unfold rank₂
    field_simp
    ring
  have hright : 1 - rank₂ u = (1 - u)^2 / (1 + u^2) := by
    unfold rank₂
    field_simp
    ring
  have hlne : u + 1 ≠ 0 := by linarith [hu.1]
  have hrne : 1 - u ≠ 0 := by linarith [hu.2]
  unfold medianRegression common
  simp only [coord, second]
  rw [second_moment hl hi, second_moment hi hr, integral_weight₂ hl hi, integral_weight₂ hi hr]
  norm_num [moment₂, show rank₂ (-1) = -1 by norm_num [rank₂],
    show rank₂ 1 = 1 by norm_num [rank₂] ]
  rw [hleft, hright]
  field_simp
  ring

private theorem common_regression_is_nonlinear :
    ¬ ∃ (a b : ℝ), ∀ u ∈ parameterInterior, common u = a * location u + b := by
  rintro ⟨a, b, h⟩
  have h0 := h 0 (by norm_num [parameterInterior])
  have h1 := h (1/2) (by norm_num [parameterInterior])
  have h2 := h (1/3) (by norm_num [parameterInterior])
  norm_num [common, location] at h0 h1 h2
  linarith

/-- Two bounded continuous parent laws share a nonlinear median regression.
Their CDFs differ at the observation corresponding to parameter `1/2`. -/
theorem distinct_parents_with_same_nonlinear_regression :
    ∃ (C : Coordinate) (P Q : ParentDensity),
      (∀ u ∈ parameterInterior, medianRegression C P u = medianRegression C Q u) ∧
      (¬ ∃ (a b : ℝ), ∀ u ∈ parameterInterior, medianRegression C P u = a * C.value u + b) ∧
      cumulativeAt P (1/2) ≠ cumulativeAt Q (1/2) := by
  refine ⟨coord, first, second, ?_, ?_, ?_⟩
  · exact fun u hu => (first_regression u hu).trans (second_regression u hu).symm
  · rintro ⟨a, b, h⟩
    apply common_regression_is_nonlinear
    exact ⟨a, b, fun u hu => (first_regression u hu).symm.trans (h u hu)⟩
  · intro heq
    unfold cumulativeAt at heq
    simp only [first, second, intervalIntegral.integral_const, smul_eq_mul, mul_one] at heq
    rw [integral_weight₂ (by norm_num [parameterDomain]) (by norm_num [parameterDomain])] at heq
    norm_num [rank₂] at heq

theorem counterexample_parent : ¬ MedianRegressionIdentifiesParent := by
  intro h
  obtain ⟨C, P, Q, hsame, _, hdiff⟩ := distinct_parents_with_same_nonlinear_regression
  exact hdiff (h C P Q hsame (1/2) (by norm_num [parameterDomain]))

end

end OMA.S_arxiv_1903_08047

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1903_08047.main) := by
  exact OMA.S_arxiv_1903_08047.counterexample_parent
