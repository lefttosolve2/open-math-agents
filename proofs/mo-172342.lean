import OMAStatements.S_mo_172342

/-!
# Taylor expansion of the reciprocal Gamma function at 0 (MathOverflow 172342)

We prove `OMA.S_mo_172342.main` by letting `F z = (Complex.Gamma z)⁻¹`.
1. Since `F` is entire (`Complex.differentiable_one_div_Gamma`), `F` is `ContDiff ℂ 4 F`,
   with `F 0 = 0`, `F 1 = 1`, and `deriv F 1 = γ` (from `Complex.hasDerivAt_Gamma_one`).
2. Using Euler's reflection formula `Complex.Gamma_mul_Gamma_one_sub`, on `Metric.ball 0 (1 / 2)`
   we have `F z * F (1 - z) = Complex.sin (Real.pi * z) / Real.pi`; differentiating twice
   at `0` gives `iteratedDeriv 1 F 0 = 1` and `iteratedDeriv 2 F 0 = 2 * γ`.
3. Using `Complex.Gamma_add_one (-z)`, on `Metric.ball 0 (1 / 2)` we also have
   `F z * F (-z) = -z * Complex.sin (Real.pi * z) / Real.pi`; differentiating four times
   at `0` yields `-8 * iteratedDeriv 3 F 0 + 24 * γ ^ 2 = 4 * π ^ 2`, giving
   `iteratedDeriv 3 F 0 / 3! = γ ^ 2 / 2 - π ^ 2 / 12`.
-/

namespace OMA.P_mo_172342

open scoped ContDiff

private noncomputable def F (z : ℂ) : ℂ := (Complex.Gamma z)⁻¹

private noncomputable def S (z : ℂ) : ℂ := Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)

private lemma F_contDiff : ContDiff ℂ (4 : ℕ) F := by
  have hdiff : DifferentiableOn ℂ F Set.univ := Complex.differentiable_one_div_Gamma.differentiableOn
  have hana : AnalyticOnNhd ℂ F Set.univ := hdiff.analyticOnNhd isOpen_univ
  exact contDiffOn_univ.mp (hana.contDiffOn uniqueDiffOn_univ)

private lemma F_iteratedDeriv_hasDerivAt {m : ℕ} (hm : m < 4) (z : ℂ) :
    HasDerivAt (iteratedDeriv m F) (iteratedDeriv (m + 1) F z) z := by
  have hd : Differentiable ℂ (iteratedDeriv m F) :=
    F_contDiff.differentiable_iteratedDeriv m (by exact_mod_cast hm)
  rw [iteratedDeriv_succ]
  exact (hd z).hasDerivAt

private lemma F_zero : F 0 = 0 := by
  simp [F, Complex.Gamma_zero]

private lemma F_one : F 1 = 1 := by
  simp [F, Complex.Gamma_one]

private lemma deriv_F_one : iteratedDeriv 1 F 1 = (Real.eulerMascheroniConstant : ℂ) := by
  have hgamma : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) 1 :=
    Complex.hasDerivAt_Gamma_one
  have hinv : HasDerivAt F (-(-(Real.eulerMascheroniConstant : ℂ)) / Complex.Gamma 1 ^ 2) 1 :=
    hgamma.inv (by simp [Complex.Gamma_one])
  simp only [Complex.Gamma_one, one_pow, div_one, neg_neg] at hinv
  rw [iteratedDeriv_one]
  exact hinv.deriv

private lemma sin_mul_pi_ne_zero {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1 / 2) :
    Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
  intro hsin
  rw [Complex.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨k, hk⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzk : z = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    rw [hk]
    ring
  rcases eq_or_ne k 0 with rfl | hk0
  · exact hz0 (by simpa using hzk)
  · have hnorm : (1 : ℝ) ≤ ‖(k : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hk0
    rw [← hzk] at hnorm
    linarith

private lemma Gamma_ne_zero_of_norm_lt {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1 / 2) :
    Complex.Gamma z ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m => ?_
  intro hm
  rcases m with _ | m
  · exact hz0 (by simpa using hm)
  · have h1 : (1 : ℝ) ≤ ‖((-((m + 1 : ℕ) : ℂ)) : ℂ)‖ := by
      rw [norm_neg, Complex.norm_natCast]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    rw [← hm] at h1
    linarith

private lemma Gamma_one_sub_ne_zero_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    Complex.Gamma (1 - z) ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m => ?_
  intro hm
  have hre : (1 / 2 : ℝ) < (1 - z).re := by
    have hzr : z.re ≤ ‖z‖ := Complex.re_le_norm z
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hmre : ((-(m : ℂ)) : ℂ).re ≤ 0 := by simp
  rw [hm] at hre
  linarith

private lemma F_mul_F_one_sub_eq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    F z * F (1 - z) = S z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  by_cases hz0 : z = 0
  · subst hz0
    simp [F_zero, S]
  · have hrefl := Complex.Gamma_mul_Gamma_one_sub z
    have hgz : Complex.Gamma z ≠ 0 := Gamma_ne_zero_of_norm_lt hz0 hz
    have hg1z : Complex.Gamma (1 - z) ≠ 0 := Gamma_one_sub_ne_zero_of_norm_lt hz
    have hsin : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := sin_mul_pi_ne_zero hz0 hz
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [F, S]
    calc (Complex.Gamma z)⁻¹ * (Complex.Gamma (1 - z))⁻¹
        = (Complex.Gamma z * Complex.Gamma (1 - z))⁻¹ := by rw [mul_inv_rev, mul_comm]
      _ = ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z))⁻¹ := by rw [hrefl]
      _ = Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ) := by rw [inv_div]

private lemma F_mul_F_neg_eq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    F z * F (-z) = -z * S z := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  by_cases hz0 : z = 0
  · subst hz0
    simp [F_zero, S]
  · have hadd : Complex.Gamma (1 - z) = (-z) * Complex.Gamma (-z) := by
      have := Complex.Gamma_add_one (-z) (neg_ne_zero.mpr hz0)
      simpa [sub_eq_add_neg, add_comm] using this
    have hrefl : Complex.Gamma z * ((-z) * Complex.Gamma (-z)) =
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) := by
      rw [← hadd]
      exact Complex.Gamma_mul_Gamma_one_sub z
    have hgz : Complex.Gamma z ≠ 0 := Gamma_ne_zero_of_norm_lt hz0 hz
    have hgnz : Complex.Gamma (-z) ≠ 0 :=
      Gamma_ne_zero_of_norm_lt (neg_ne_zero.mpr hz0) (by simpa [norm_neg] using hz)
    simp only [F, S]
    calc (Complex.Gamma z)⁻¹ * (Complex.Gamma (-z))⁻¹
        = (-z) * (Complex.Gamma z * ((-z) * Complex.Gamma (-z)))⁻¹ := by
          field_simp [hgz, hgnz, neg_ne_zero.mpr hz0]
      _ = (-z) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z))⁻¹ := by rw [hrefl]
      _ = -z * (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) := by rw [inv_div]

private lemma deriv_sub_one_comp {f f' : ℂ → ℂ} {z : ℂ} (hf : HasDerivAt f (f' (1 - z)) (1 - z)) :
    HasDerivAt (fun w => f (1 - w)) (-f' (1 - z)) z := by
  have hsub : HasDerivAt (fun w : ℂ => 1 - w) (-1) z :=
    (((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp)).congr_deriv (by ring)
  exact ((hf.comp z hsub).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

private lemma deriv_neg_comp {f f' : ℂ → ℂ} {z : ℂ} (hf : HasDerivAt f (f' (-z)) (-z)) :
    HasDerivAt (fun w => f (-w)) (-f' (-z)) z :=
  ((hf.comp z (hasDerivAt_neg z)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

private lemma S_hasDerivAt (z : ℂ) :
    HasDerivAt S (Complex.cos ((Real.pi : ℂ) * z)) z := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (Real.pi : ℂ)
  have hsin := (Complex.hasDerivAt_sin ((Real.pi : ℂ) * z)).comp z hmul
  have hdiv := hsin.div_const (Real.pi : ℂ)
  exact (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
    (by field_simp [hpi])

private lemma cos_pi_hasDerivAt (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.cos ((Real.pi : ℂ) * w))
      (-(Real.pi : ℂ) * Complex.sin ((Real.pi : ℂ) * z)) z := by
  have hmul : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (Real.pi : ℂ)
  have hcos := (Complex.hasDerivAt_cos ((Real.pi : ℂ) * z)).comp z hmul
  exact (hcos.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
    (by ring)

private lemma sin_pi_hasDerivAt (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w))
      ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z)) z := by
  have hmul : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (Real.pi : ℂ)
  have hsin := (Complex.hasDerivAt_sin ((Real.pi : ℂ) * z)).comp z hmul
  exact (hsin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
    (by ring)

private lemma deriv1_and_deriv2_at_zero :
    iteratedDeriv 1 F 0 = 1 ∧ iteratedDeriv 2 F 0 = 2 * (Real.eulerMascheroniConstant : ℂ) := by
  let H0 : ℂ → ℂ := fun z => F z * F (1 - z)
  let H1 : ℂ → ℂ := fun z => iteratedDeriv 1 F z * F (1 - z) - F z * iteratedDeriv 1 F (1 - z)
  let H2 : ℂ → ℂ := fun z =>
    iteratedDeriv 2 F z * F (1 - z) - 2 * iteratedDeriv 1 F z * iteratedDeriv 1 F (1 - z) +
      F z * iteratedDeriv 2 F (1 - z)
  have hH0 : ∀ z, HasDerivAt H0 (H1 z) z := by
    intro z
    have h1 := F_iteratedDeriv_hasDerivAt (m := 0) (by norm_num) z
    have h2 := deriv_sub_one_comp (F_iteratedDeriv_hasDerivAt (m := 0) (by norm_num) (1 - z))
    refine ((h1.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)).congr_deriv ?_
    · dsimp only [H0]; simp only [Pi.mul_apply, iteratedDeriv_zero]
    · dsimp only [H1]; simp only [iteratedDeriv_zero]; ring
  have hH1 : ∀ z, HasDerivAt H1 (H2 z) z := by
    intro z
    have hf0 := F_iteratedDeriv_hasDerivAt (m := 0) (by norm_num) z
    have hf1 := F_iteratedDeriv_hasDerivAt (m := 1) (by norm_num) z
    have hg0 := deriv_sub_one_comp (F_iteratedDeriv_hasDerivAt (m := 0) (by norm_num) (1 - z))
    have hg1 := deriv_sub_one_comp (F_iteratedDeriv_hasDerivAt (m := 1) (by norm_num) (1 - z))
    refine (((hf1.mul hg0).sub (hf0.mul hg1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => ?_)).congr_deriv ?_
    · dsimp only [H1]; simp only [Pi.sub_apply, Pi.mul_apply, iteratedDeriv_zero]
    · dsimp only [H2]; simp only [iteratedDeriv_zero]; ring
  have heq0 : H0 =ᶠ[nhds 0] S :=
    Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
      fun z hz => F_mul_F_one_sub_eq hz
  have heq1 : H1 =ᶠ[nhds 0] (fun z => Complex.cos ((Real.pi : ℂ) * z)) := by
    filter_upwards [heq0.eventuallyEq_nhds] with z hz_nhds
    have hd1 : deriv H0 z = deriv S z := hz_nhds.deriv_eq
    rw [(hH0 z).deriv, (S_hasDerivAt z).deriv] at hd1
    exact hd1
  have h1_val : H1 0 = Complex.cos ((Real.pi : ℂ) * 0) := heq1.eq_of_nhds
  have hd2 : deriv H1 0 = deriv (fun z => Complex.cos ((Real.pi : ℂ) * z)) 0 := heq1.deriv_eq
  rw [(hH1 0).deriv, (cos_pi_hasDerivAt 0).deriv] at hd2
  simp only [H1, H2, sub_zero, F_zero, F_one, deriv_F_one, mul_zero, zero_mul, sub_zero,
    mul_one, Complex.cos_zero, Complex.sin_zero, add_zero] at h1_val hd2
  have h2_val : iteratedDeriv 2 F 0 = 2 * (Real.eulerMascheroniConstant : ℂ) := by
    linear_combination hd2 + 2 * (Real.eulerMascheroniConstant : ℂ) * h1_val
  exact ⟨h1_val, h2_val⟩

private lemma deriv3_at_zero :
    iteratedDeriv 3 F 0 =
      3 * (Real.eulerMascheroniConstant : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 / 2 := by
  rcases deriv1_and_deriv2_at_zero with ⟨hF1, hF2⟩
  let P0 : ℂ → ℂ := fun z => F z * F (-z)
  let P1 : ℂ → ℂ := fun z => iteratedDeriv 1 F z * F (-z) - F z * iteratedDeriv 1 F (-z)
  let P2 : ℂ → ℂ := fun z =>
    iteratedDeriv 2 F z * F (-z) - 2 * iteratedDeriv 1 F z * iteratedDeriv 1 F (-z) +
      F z * iteratedDeriv 2 F (-z)
  let P3 : ℂ → ℂ := fun z =>
    iteratedDeriv 3 F z * F (-z) - 3 * iteratedDeriv 2 F z * iteratedDeriv 1 F (-z) +
      3 * iteratedDeriv 1 F z * iteratedDeriv 2 F (-z) - F z * iteratedDeriv 3 F (-z)
  let P4 : ℂ → ℂ := fun z =>
    iteratedDeriv 4 F z * F (-z) - 4 * iteratedDeriv 3 F z * iteratedDeriv 1 F (-z) +
      6 * iteratedDeriv 2 F z * iteratedDeriv 2 F (-z) -
      4 * iteratedDeriv 1 F z * iteratedDeriv 3 F (-z) + F z * iteratedDeriv 4 F (-z)
  have hP0 : ∀ z, HasDerivAt P0 (P1 z) z := by
    intro z
    have hf0 := F_iteratedDeriv_hasDerivAt (m := 0) (by norm_num) z
    have hg0 := deriv_neg_comp (F_iteratedDeriv_hasDerivAt (m := 0) (by norm_num) (-z))
    refine ((hf0.mul hg0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)).congr_deriv ?_
    · dsimp only [P0]; simp only [Pi.mul_apply, iteratedDeriv_zero]
    · dsimp only [P1]; simp only [iteratedDeriv_zero]; ring
  have hP1 : ∀ z, HasDerivAt P1 (P2 z) z := by
    intro z
    have hf0 := F_iteratedDeriv_hasDerivAt (m := 0) (by norm_num) z
    have hf1 := F_iteratedDeriv_hasDerivAt (m := 1) (by norm_num) z
    have hg0 := deriv_neg_comp (F_iteratedDeriv_hasDerivAt (m := 0) (by norm_num) (-z))
    have hg1 := deriv_neg_comp (F_iteratedDeriv_hasDerivAt (m := 1) (by norm_num) (-z))
    refine (((hf1.mul hg0).sub (hf0.mul hg1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => ?_)).congr_deriv ?_
    · dsimp only [P1]; simp only [Pi.sub_apply, Pi.mul_apply, iteratedDeriv_zero]
    · dsimp only [P2]; simp only [iteratedDeriv_zero]; ring
  have hP2 : ∀ z, HasDerivAt P2 (P3 z) z := by
    intro z
    have hf0 := F_iteratedDeriv_hasDerivAt (m := 0) (by norm_num) z
    have hf1 := F_iteratedDeriv_hasDerivAt (m := 1) (by norm_num) z
    have hf2 := F_iteratedDeriv_hasDerivAt (m := 2) (by norm_num) z
    have hg0 := deriv_neg_comp (F_iteratedDeriv_hasDerivAt (m := 0) (by norm_num) (-z))
    have hg1 := deriv_neg_comp (F_iteratedDeriv_hasDerivAt (m := 1) (by norm_num) (-z))
    have hg2 := deriv_neg_comp (F_iteratedDeriv_hasDerivAt (m := 2) (by norm_num) (-z))
    have h21 : HasDerivAt (fun w => 2 * iteratedDeriv 1 F w * iteratedDeriv 1 F (-w))
        (2 * iteratedDeriv 2 F z * iteratedDeriv 1 F (-z) -
          2 * iteratedDeriv 1 F z * iteratedDeriv 2 F (-z)) z := by
      refine (((hf1.const_mul 2).mul hg1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => ?_)).congr_deriv ?_
      · simp only [Pi.mul_apply]
      · ring
    refine ((((hf2.mul hg0).sub h21).add (hf0.mul hg2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => ?_)).congr_deriv ?_
    · dsimp only [P2]; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, iteratedDeriv_zero]
    · dsimp only [P3]; simp only [iteratedDeriv_zero]; ring
  have hP3 : ∀ z, HasDerivAt P3 (P4 z) z := by
    intro z
    have hf0 := F_iteratedDeriv_hasDerivAt (m := 0) (by norm_num) z
    have hf1 := F_iteratedDeriv_hasDerivAt (m := 1) (by norm_num) z
    have hf2 := F_iteratedDeriv_hasDerivAt (m := 2) (by norm_num) z
    have hf3 := F_iteratedDeriv_hasDerivAt (m := 3) (by norm_num) z
    have hg0 := deriv_neg_comp (F_iteratedDeriv_hasDerivAt (m := 0) (by norm_num) (-z))
    have hg1 := deriv_neg_comp (F_iteratedDeriv_hasDerivAt (m := 1) (by norm_num) (-z))
    have hg2 := deriv_neg_comp (F_iteratedDeriv_hasDerivAt (m := 2) (by norm_num) (-z))
    have hg3 := deriv_neg_comp (F_iteratedDeriv_hasDerivAt (m := 3) (by norm_num) (-z))
    have h321 : HasDerivAt (fun w => 3 * iteratedDeriv 2 F w * iteratedDeriv 1 F (-w))
        (3 * iteratedDeriv 3 F z * iteratedDeriv 1 F (-z) -
          3 * iteratedDeriv 2 F z * iteratedDeriv 2 F (-z)) z := by
      refine (((hf2.const_mul 3).mul hg1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => ?_)).congr_deriv ?_
      · simp only [Pi.mul_apply]
      · ring
    have h312 : HasDerivAt (fun w => 3 * iteratedDeriv 1 F w * iteratedDeriv 2 F (-w))
        (3 * iteratedDeriv 2 F z * iteratedDeriv 2 F (-z) -
          3 * iteratedDeriv 1 F z * iteratedDeriv 3 F (-z)) z := by
      refine (((hf1.const_mul 3).mul hg2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => ?_)).congr_deriv ?_
      · simp only [Pi.mul_apply]
      · ring
    refine (((((hf3.mul hg0).sub h321).add h312).sub (hf0.mul hg3)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => ?_)).congr_deriv ?_
    · dsimp only [P3]; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, iteratedDeriv_zero]
    · dsimp only [P4]; simp only [iteratedDeriv_zero]; ring
  let Q0 : ℂ → ℂ := fun z => -z * S z
  let Q1 : ℂ → ℂ := fun z => -S z - z * Complex.cos ((Real.pi : ℂ) * z)
  let Q2 : ℂ → ℂ := fun z =>
    -2 * Complex.cos ((Real.pi : ℂ) * z) + (Real.pi : ℂ) * z * Complex.sin ((Real.pi : ℂ) * z)
  let Q3 : ℂ → ℂ := fun z =>
    3 * (Real.pi : ℂ) * Complex.sin ((Real.pi : ℂ) * z) +
      (Real.pi : ℂ) ^ 2 * z * Complex.cos ((Real.pi : ℂ) * z)
  let Q4 : ℂ → ℂ := fun z =>
    4 * (Real.pi : ℂ) ^ 2 * Complex.cos ((Real.pi : ℂ) * z) -
      (Real.pi : ℂ) ^ 3 * z * Complex.sin ((Real.pi : ℂ) * z)
  have hQ0 : ∀ z, HasDerivAt Q0 (Q1 z) z := by
    intro z
    refine (((hasDerivAt_neg z).mul (S_hasDerivAt z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => ?_)).congr_deriv ?_
    · dsimp only [Q0]; simp only [Pi.mul_apply]
    · dsimp only [Q1]; ring
  have hQ1 : ∀ z, HasDerivAt Q1 (Q2 z) z := by
    intro z
    have h1 := (S_hasDerivAt z).neg
    have h2 := (hasDerivAt_id z).mul (cos_pi_hasDerivAt z)
    refine ((h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)).congr_deriv ?_
    · dsimp only [Q1]; simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, id_eq]
    · dsimp only [Q2]; simp only [id_eq]; ring
  have hQ2 : ∀ z, HasDerivAt Q2 (Q3 z) z := by
    intro z
    have h1 := (cos_pi_hasDerivAt z).const_mul (-2 : ℂ)
    have h2 := ((hasDerivAt_id z).const_mul (Real.pi : ℂ)).mul (sin_pi_hasDerivAt z)
    refine ((h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)).congr_deriv ?_
    · dsimp only [Q2]; simp only [Pi.add_apply, Pi.mul_apply, id_eq]
    · dsimp only [Q3]; simp only [id_eq]; ring
  have hQ3 : ∀ z, HasDerivAt Q3 (Q4 z) z := by
    intro z
    have h1 := (sin_pi_hasDerivAt z).const_mul (3 * (Real.pi : ℂ))
    have h2 := ((hasDerivAt_id z).const_mul ((Real.pi : ℂ) ^ 2)).mul (cos_pi_hasDerivAt z)
    refine ((h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)).congr_deriv ?_
    · dsimp only [Q3]; simp only [Pi.add_apply, Pi.mul_apply, id_eq]
    · dsimp only [Q4]; simp only [id_eq]; ring
  have heq0 : P0 =ᶠ[nhds 0] Q0 :=
    Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
      fun z hz => F_mul_F_neg_eq hz
  have heq1 : P1 =ᶠ[nhds 0] Q1 := by
    filter_upwards [heq0.eventuallyEq_nhds] with z hz
    have hd := hz.deriv_eq
    rwa [(hP0 z).deriv, (hQ0 z).deriv] at hd
  have heq2 : P2 =ᶠ[nhds 0] Q2 := by
    filter_upwards [heq1.eventuallyEq_nhds] with z hz
    have hd := hz.deriv_eq
    rwa [(hP1 z).deriv, (hQ1 z).deriv] at hd
  have heq3 : P3 =ᶠ[nhds 0] Q3 := by
    filter_upwards [heq2.eventuallyEq_nhds] with z hz
    have hd := hz.deriv_eq
    rwa [(hP2 z).deriv, (hQ2 z).deriv] at hd
  have hP4Q4 : P4 0 = Q4 0 := by
    have hd := heq3.deriv_eq
    rwa [(hP3 0).deriv, (hQ3 0).deriv] at hd
  simp only [P4, Q4, neg_zero, F_zero, hF1, hF2, Complex.cos_zero, Complex.sin_zero,
    mul_zero, zero_mul, add_zero, sub_zero, mul_one] at hP4Q4
  linear_combination -hP4Q4 / 8

end OMA.P_mo_172342

theorem OMA.solution : type_of% @OMA.S_mo_172342.main := by
  rcases OMA.P_mo_172342.deriv1_and_deriv2_at_zero with ⟨h1, h2⟩
  have h3 := OMA.P_mo_172342.deriv3_at_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · change iteratedDeriv 0 OMA.P_mo_172342.F 0 / (Nat.factorial 0 : ℂ) = 0
    simp [iteratedDeriv_zero, OMA.P_mo_172342.F_zero]
  · change iteratedDeriv 1 OMA.P_mo_172342.F 0 / (Nat.factorial 1 : ℂ) = 1
    rw [h1]
    norm_num
  · change iteratedDeriv 2 OMA.P_mo_172342.F 0 / (Nat.factorial 2 : ℂ) =
      (Real.eulerMascheroniConstant : ℂ)
    rw [h2]
    norm_num
  · change iteratedDeriv 3 OMA.P_mo_172342.F 0 / (Nat.factorial 3 : ℂ) =
      (Real.eulerMascheroniConstant : ℂ) ^ 2 / 2 - (Real.pi : ℂ) ^ 2 / 12
    rw [h3]
    norm_num
    ring
