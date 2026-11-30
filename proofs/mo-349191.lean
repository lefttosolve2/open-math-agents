import OMAStatements.S_mo_349191

namespace GaussianMomentAux

open MeasureTheory Set
open OMA.S_mo_349191

noncomputable def integrand (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2) * x ^ (2 * n)

lemma integrand_even (n : ℕ) (x : ℝ) : integrand n (-x) = integrand n x := by
  simp only [integrand, pow_mul, even_two.neg_pow]

lemma integrate_even (η : ℝ) (n : ℕ) :
    (∫ x in -η..η, integrand n x) = 2 * ∫ x in 0..η, integrand n x := by
  have hcont : Continuous (integrand n) := by unfold integrand; fun_prop
  have heq : (∫ x in -η..0, integrand n x) = ∫ x in 0..η, integrand n x := by
    have h := intervalIntegral.integral_comp_neg (integrand n) (a := -η) (b := 0)
    simpa only [integrand_even, neg_zero, neg_neg] using h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-η) 0)
    (hcont.intervalIntegrable 0 η), heq, two_mul]

lemma change_integrand (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x * (Real.exp (-(x ^ 2 / 2)) * (x ^ 2 / 2) ^ ((n : ℝ) + 1 / 2 - 1)) =
      (Real.sqrt 2 / 2 ^ n) * integrand n x := by
  have hpos : 0 < x ^ 2 / 2 := by positivity
  rw [show ((n : ℝ) + 1 / 2 - 1) = n - 1 / 2 by ring, Real.rpow_sub hpos,
    Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg x),
    Real.sqrt_sq hx.le, div_pow, ← pow_mul]
  unfold integrand
  rw [neg_div]
  field_simp

lemma half_integral {η : ℝ} (hη : 0 < η) (n : ℕ) :
    (Real.sqrt 2 / 2 ^ n) * (∫ x in 0..η, integrand n x) =
      Real.Gamma (n + 1 / 2) - upperGamma (n + 1 / 2) (η ^ 2 / 2) := by
  let g := fun t : ℝ => Real.exp (-t) * t ^ ((n : ℝ) + 1 / 2 - 1)
  have hs : (0 : ℝ) < n + 1 / 2 := by positivity
  have hg : IntegrableOn g (Ioi 0) := Real.GammaIntegral_convergent hs
  have htail : IntegrableOn g (Ioi (η ^ 2 / 2)) :=
    hg.mono_set (Ioi_subset_Ioi (by positivity))
  have hsplit := intervalIntegral.integral_interval_add_Ioi hg htail
  rw [← Real.Gamma_eq_integral hs] at hsplit
  have hsplit' : (∫ t in 0..η ^ 2 / 2, g t) =
      Real.Gamma (n + 1 / 2) - upperGamma (n + 1 / 2) (η ^ 2 / 2) :=
    eq_sub_of_add_eq hsplit
  let f := fun x : ℝ => x ^ 2 / 2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf' (x : ℝ) : HasDerivAt f x x := by
    have h : HasDerivAt (fun y : ℝ => y ^ 2 / 2) ((2 : ℝ) * x ^ (2 - 1 : ℕ) * 1 / 2) x :=
      ((hasDerivAt_id x).pow 2).div_const 2
    convert h using 1
    ring
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := 0) (b := η) (f := f) (f' := id) (g := g) hf.continuousOn
    (fun x _ => hf' x) (fun x hx => (hx.1.trans_le' (by simp [hη.le])).le)
  have hsub' : (∫ x in 0..η, x * g (x ^ 2 / 2)) = ∫ t in 0..η ^ 2 / 2, g t := by
    simpa [f, smul_eq_mul] using hsub
  rw [← hsplit', ← hsub', ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr_Ioo_of_le hη.le (fun x hx => (change_integrand n hx.1).symm)

lemma exact_formula {η : ℝ} (hη : 0 < η) (n : ℕ) :
    gaussianMoment η n =
      (1 / Real.sqrt Real.pi) * 2 ^ n * (1 / η ^ (2 * n)) *
        (Real.Gamma (n + 1 / 2) - upperGamma (n + 1 / 2) (η ^ 2 / 2)) := by
  have hη' : η ≠ 0 := hη.ne'
  have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h₂ : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsq : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold gaussianMoment
  change (1 / η ^ (2 * n)) * (1 / Real.sqrt (2 * Real.pi)) *
    (∫ x in -η..η, integrand n x) = _
  rw [integrate_even, ← half_integral hη, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  linear_combination -(∫ x in 0..η, integrand n x) * hsq

end GaussianMomentAux

theorem OMA.solution : type_of% @OMA.S_mo_349191.main := by
  intro η hη n
  exact GaussianMomentAux.exact_formula hη n
