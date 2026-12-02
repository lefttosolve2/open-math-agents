import OMAStatements.S_mo_357204

open Complex Filter Topology

namespace OMA.X_mo_357204

open OMA.S_mo_357204

theorem sum_inv_sq_le (x : ℝ) (hx : 0 < x) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), 1 / (x + j) ^ 2 ≤ 1 / x ^ 2 + 1 / x - 1 / (x + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < x + n := by positivity
    have h2 : 0 < x + (n + 1 : ℕ) := by positivity
    have key : 1 / (x + (n + 1 : ℕ)) ^ 2 ≤ 1 / (x + n) - 1 / (x + (n + 1 : ℕ)) := by
      push_cast at h2 ⊢
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at key ih ⊢
    linarith

theorem norm_le_exp (a y : ℝ) (ha : 0 < a) :
    ‖((a : ℂ) + y * I)‖ ≤ a * Real.exp (y ^ 2 / (2 * a ^ 2)) := by
  rw [norm_add_mul_I]
  rw [Real.sqrt_le_left (by positivity)]
  have h := Real.add_one_le_exp (y ^ 2 / a ^ 2)
  have he : Real.exp (y ^ 2 / (2 * a ^ 2)) ^ 2 = Real.exp (y ^ 2 / a ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp; ring
  rw [mul_pow, he]
  have : a ^ 2 * (y ^ 2 / a ^ 2 + 1) = a ^ 2 + y ^ 2 := by field_simp; ring
  nlinarith [sq_nonneg a]

theorem gammaSeq_ratio (x y : ℝ) (hx : 0 < x) (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (-(y ^ 2 / 2) * (1 / x ^ 2 + 1 / x)) * Real.GammaSeq x n ≤
      ‖Complex.GammaSeq ((x : ℂ) + y * I) n‖ := by
  set c := Real.exp (-(y ^ 2 / 2) * (1 / x ^ 2 + 1 / x))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : ∀ j ∈ Finset.range (n + 1), 0 < x + j := fun j _ => by positivity
  have hPpos : 0 < ∏ j ∈ Finset.range (n + 1), (x + (j : ℝ)) := Finset.prod_pos hP
  -- norm of the complex product
  have hprod : ‖∏ j ∈ Finset.range (n + 1), ((x : ℂ) + y * I + j)‖ ≤
      (∏ j ∈ Finset.range (n + 1), (x + (j : ℝ))) *
        Real.exp (∑ j ∈ Finset.range (n + 1), y ^ 2 / (2 * (x + j) ^ 2)) := by
    rw [norm_prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun j _ => norm_nonneg _)
    intro j hj
    have := norm_le_exp (x + j) y (hP j hj)
    have e : (x : ℂ) + y * I + j = ((x + j : ℝ) : ℂ) + y * I := by push_cast; ring
    rw [e]; exact this
  have hsum : ∑ j ∈ Finset.range (n + 1), y ^ 2 / (2 * (x + j) ^ 2) ≤
      (y ^ 2 / 2) * (1 / x ^ 2 + 1 / x) := by
    have h := sum_inv_sq_le x hx n
    have h' : ∑ j ∈ Finset.range (n + 1), y ^ 2 / (2 * (x + j) ^ 2) =
        (y ^ 2 / 2) * ∑ j ∈ Finset.range (n + 1), 1 / (x + j) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
      have := hP j hj; field_simp
    rw [h']
    have : 0 < 1 / (x + n) := by positivity
    have hy : 0 ≤ y ^ 2 / 2 := by positivity
    nlinarith
  have hprod' : ‖∏ j ∈ Finset.range (n + 1), ((x : ℂ) + y * I + j)‖ ≤
      (∏ j ∈ Finset.range (n + 1), (x + (j : ℝ))) * c⁻¹ := by
    refine hprod.trans ?_
    apply mul_le_mul_of_nonneg_left _ hPpos.le
    rw [show c⁻¹ = Real.exp ((y ^ 2 / 2) * (1 / x ^ 2 + 1 / x)) by
      rw [← Real.exp_neg]; ring_nf]
    exact Real.exp_le_exp.mpr hsum
  have hcpos : 0 < c := Real.exp_pos _
  -- now compute both GammaSeq
  have hnorm_pow : ‖((n : ℂ) ^ ((x : ℂ) + y * I))‖ = (n : ℝ) ^ x := by
    have := norm_cpow_eq_rpow_re_of_pos hnpos ((x : ℂ) + y * I)
    simpa using this
  have hQpos : 0 < ‖∏ j ∈ Finset.range (n + 1), ((x : ℂ) + y * I + j)‖ := by
    rw [norm_pos_iff, Finset.prod_ne_zero_iff]
    intro j hj h
    have := congrArg Complex.re h
    simp at this
    linarith [hP j hj]
  rw [Complex.GammaSeq, Real.GammaSeq, norm_div, norm_mul, hnorm_pow]
  simp only [Complex.norm_natCast]
  rw [le_div_iff₀ hQpos]
  calc c * ((n : ℝ) ^ x * n.factorial / ∏ j ∈ Finset.range (n + 1), (x + (j : ℝ))) *
        ‖∏ j ∈ Finset.range (n + 1), ((x : ℂ) + y * I + j)‖
      ≤ c * ((n : ℝ) ^ x * n.factorial / ∏ j ∈ Finset.range (n + 1), (x + (j : ℝ))) *
        ((∏ j ∈ Finset.range (n + 1), (x + (j : ℝ))) * c⁻¹) := by
        apply mul_le_mul_of_nonneg_left hprod'; positivity
    _ = (n : ℝ) ^ x * n.factorial := by field_simp

theorem gamma_lower (x y : ℝ) (hx : 0 < x) :
    Real.Gamma x * Real.exp (-(y ^ 2 / 2) * (1 / x ^ 2 + 1 / x)) ≤
      ‖Complex.Gamma ((x : ℂ) + y * I)‖ := by
  have h1 := Complex.GammaSeq_tendsto_Gamma ((x : ℂ) + y * I)
  have h2 := Real.GammaSeq_tendsto_Gamma x
  have h1' := h1.norm
  have h2' := h2.const_mul (Real.exp (-(y ^ 2 / 2) * (1 / x ^ 2 + 1 / x)))
  rw [mul_comm]
  refine le_of_tendsto_of_tendsto h2' h1' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact gammaSeq_ratio x y hx n hn


noncomputable def Sser (w : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k / ((k.factorial : ℂ) * ∏ j ∈ Finset.range k, (w + 1 + j))

theorem add_nat_ne_zero (w : ℂ) (hw : w.im ≠ 0) (k : ℕ) : (k : ℂ) + w + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hw this

theorem gamma_shift (w : ℂ) (hw : w.im ≠ 0) (k : ℕ) :
    Gamma ((k : ℂ) + w + 1) = Gamma (w + 1) * ∏ j ∈ Finset.range k, (w + 1 + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have e : ((k + 1 : ℕ) : ℂ) + w + 1 = ((k : ℂ) + w + 1) + 1 := by push_cast; ring
    rw [e, Complex.Gamma_add_one _ (add_nat_ne_zero w hw k), ih]
    ring

theorem besselJ_two (w : ℂ) (hw : w.im ≠ 0) : besselJ w 2 = Sser w / Gamma (w + 1) := by
  unfold besselJ Sser
  rw [← tsum_div_const]
  apply tsum_congr
  intro k
  have h2 : ((2 : ℝ) : ℂ) / 2 = 1 := by push_cast; norm_num
  rw [h2, one_cpow, gamma_shift w hw k]
  ring

theorem term_norm_le (w : ℂ) (hw : 4 ≤ |w.im|) (k : ℕ) :
    ‖(-1 : ℂ) ^ k / ((k.factorial : ℂ) * ∏ j ∈ Finset.range k, (w + 1 + j))‖ ≤ (1 / 4 : ℝ) ^ k := by
  have hP : (4 : ℝ) ^ k ≤ ‖∏ j ∈ Finset.range k, (w + 1 + j)‖ := by
    rw [norm_prod]
    calc (4 : ℝ) ^ k = ∏ j ∈ Finset.range k, (4 : ℝ) := by simp
      _ ≤ ∏ j ∈ Finset.range k, ‖w + 1 + j‖ := by
        apply Finset.prod_le_prod (fun _ _ => by norm_num)
        intro j _
        refine hw.trans (le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _))
        simp
  have hf : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  rw [one_div_pow]
  apply one_div_le_one_div_of_le h4
  nlinarith

theorem Sser_close (w : ℂ) (hw : 4 ≤ |w.im|) : ‖Sser w - 1‖ ≤ 1 / 3 := by
  set t : ℕ → ℂ := fun k => (-1 : ℂ) ^ k / ((k.factorial : ℂ) * ∏ j ∈ Finset.range k, (w + 1 + j))
  have hsum : Summable t := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)) ?_
    intro k; exact term_norm_le w hw k
  have h0 : t 0 = 1 := by simp [t]
  have hS : Sser w = t 0 + ∑' k, t (k + 1) := hsum.tsum_eq_zero_add
  rw [hS, h0, add_sub_cancel_left]
  have hg : HasSum (fun k : ℕ => (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) ((1 / 4) * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine (tsum_of_norm_bounded hg (fun k => ?_)).trans (by norm_num)
  calc ‖t (k + 1)‖ ≤ (1 / 4 : ℝ) ^ (k + 1) := term_norm_le w hw (k + 1)
    _ = 1 / 4 * (1 / 4) ^ k := by ring

theorem Sser_lower (w : ℂ) (hw : 4 ≤ |w.im|) : 2 / 3 ≤ ‖Sser w‖ := by
  have h := Sser_close w hw
  have := norm_sub_norm_le (1 : ℂ) (1 - Sser w)
  rw [norm_sub_rev] at h
  simp at this
  linarith [norm_sub_norm_le (1 : ℂ) (Sser w), norm_sub_rev (1 : ℂ) (Sser w)]

theorem Sser_upper (w : ℂ) (hw : 4 ≤ |w.im|) : ‖Sser w‖ ≤ 4 / 3 := by
  have h := Sser_close w hw
  have := norm_le_insert' (Sser w) (1 : ℂ)
  calc ‖Sser w‖ = ‖(Sser w - 1) + 1‖ := by ring_nf
    _ ≤ ‖Sser w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 4 / 3 := by rw [norm_one]; linarith


theorem ne_zero_of_im (w : ℂ) (hw : w.im ≠ 0) : ∀ m : ℕ, w ≠ -m := by
  intro m h
  have := congrArg Complex.im h
  simp at this
  exact hw this

theorem key_identity (ν : ℂ) (hν : 4 ≤ ν.im) :
    hankel1 ν 2 / (2 * besselJ ν 2) - 1 =
      Sser (-ν) * ν * Gamma ν ^ 2 * sin ((Real.pi : ℂ) * ν) / ((Real.pi : ℂ) * Sser ν *
        (exp ((Real.pi : ℂ) * I * ν) - (exp ((Real.pi : ℂ) * I * ν))⁻¹)) -
        exp ((Real.pi : ℂ) * I * ν) ^ 2 / (exp ((Real.pi : ℂ) * I * ν) ^ 2 - 1) := by
  have him : ν.im ≠ 0 := by linarith
  have him' : (-ν).im ≠ 0 := by simp; exact him
  have hν0 : ν ≠ 0 := fun h => him (by rw [h]; simp)
  have hG : Gamma ν ≠ 0 := Complex.Gamma_ne_zero (ne_zero_of_im ν him)
  have hG1 : Gamma (1 - ν) ≠ 0 := Complex.Gamma_ne_zero (ne_zero_of_im (1 - ν) (by simp; exact him))
  set E := exp ((Real.pi : ℂ) * I * ν) with hE
  have hEn : ‖E‖ = Real.exp (-(Real.pi * ν.im)) := by
    rw [hE, Complex.norm_exp]; congr 1; simp [Complex.mul_re]
  have hEsmall : ‖E‖ ≤ 1 / 2 := by
    rw [hEn]
    have h1 : 1 ≤ Real.pi * ν.im := by nlinarith [Real.pi_gt_three]
    have h2 := Real.add_one_le_exp (Real.pi * ν.im)
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hE2 : E ^ 2 - 1 ≠ 0 := by
    intro h
    have : ‖E ^ 2‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
    rw [norm_pow] at this
    nlinarith [norm_nonneg E]
  have hsin : sin ((Real.pi : ℂ) * ν) = (E⁻¹ - E) * I / 2 := by
    have e1 : cexp (-((Real.pi : ℂ) * ν) * I) = E⁻¹ := by
      rw [hE, ← Complex.exp_neg]; congr 1; ring
    have e2 : cexp ((Real.pi : ℂ) * ν * I) = E := by rw [hE]; congr 1; ring
    rw [Complex.sin, e1, e2]
  have hsin0 : sin ((Real.pi : ℂ) * ν) ≠ 0 := by
    rw [hsin]
    have : E⁻¹ - E ≠ 0 := by
      intro h
      have h' : E * E = 1 := by
        have := congrArg (fun t => E * t) h
        simp only [mul_sub, mul_inv_cancel₀ hE0, mul_zero] at this
        linear_combination -this
      have : ‖E‖ * ‖E‖ = 1 := by rw [← norm_mul, h', norm_one]
      nlinarith [norm_nonneg E]
    exact div_ne_zero (mul_ne_zero this I_ne_zero) two_ne_zero
  have hJp : besselJ ν 2 = Sser ν / (ν * Gamma ν) := by
    rw [besselJ_two ν him, Complex.Gamma_add_one ν hν0]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub ν
  have hG1' : Gamma (1 - ν) = (Real.pi : ℂ) / (sin ((Real.pi : ℂ) * ν) * Gamma ν) := by
    rw [eq_div_iff (mul_ne_zero hsin0 hG)]
    have h := hrefl
    rw [eq_div_iff hsin0] at h
    linear_combination h
  have hJm : besselJ (-ν) 2 = Sser (-ν) * Gamma ν * sin ((Real.pi : ℂ) * ν) / (Real.pi : ℂ) := by
    rw [besselJ_two (-ν) him', show -ν + 1 = 1 - ν by ring, hG1']
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have hexp : exp (-((Real.pi : ℂ) * I * ν)) = E⁻¹ := by rw [hE, Complex.exp_neg]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hSp : Sser ν ≠ 0 := by
    intro h
    have := Sser_lower ν (by rw [abs_of_pos (by linarith)]; exact hν)
    rw [h, norm_zero] at this; norm_num at this
  have hIsin : I * sin ((Real.pi : ℂ) * ν) = (E - E⁻¹) / 2 := by
    rw [hsin]; ring_nf; rw [I_sq]; ring
  have hEE : E - E⁻¹ ≠ 0 := by
    intro h; apply hsin0
    have : I * sin ((Real.pi : ℂ) * ν) = 0 := by rw [hIsin, h]; simp
    simpa [I_ne_zero] using this
  have hE2' : 1 - E ^ 2 ≠ 0 := by intro h; apply hE2; linear_combination -h
  unfold hankel1
  rw [hexp, hJp, hJm, hIsin]
  field_simp
  ring

theorem sin_eq (ν : ℂ) : sin ((Real.pi : ℂ) * ν) =
    ((exp ((Real.pi : ℂ) * I * ν))⁻¹ - exp ((Real.pi : ℂ) * I * ν)) * I / 2 := by
  have e1 : cexp (-((Real.pi : ℂ) * ν) * I) = (exp ((Real.pi : ℂ) * I * ν))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have e2 : cexp ((Real.pi : ℂ) * ν * I) = exp ((Real.pi : ℂ) * I * ν) := by congr 1; ring
  rw [Complex.sin, e1, e2]

theorem E_small (ν : ℂ) (hν : 4 ≤ ν.im) : ‖exp ((Real.pi : ℂ) * I * ν)‖ ≤ 1 / 2 := by
  rw [Complex.norm_exp]
  have hre : ((Real.pi : ℂ) * I * ν).re = -(Real.pi * ν.im) := by simp [Complex.mul_re]
  rw [hre]
  have h1 : 1 ≤ Real.pi * ν.im := by nlinarith [Real.pi_gt_three]
  have h2 := Real.add_one_le_exp (Real.pi * ν.im)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

theorem key_lower (ν : ℂ) (hν : 4 ≤ ν.im) :
    ‖ν‖ * ‖Gamma ν‖ ^ 2 / (4 * Real.pi) - 1 ≤ ‖hankel1 ν 2 / (2 * besselJ ν 2) - 1‖ := by
  rw [key_identity ν hν]
  set E := exp ((Real.pi : ℂ) * I * ν) with hE
  have hEs := E_small ν hν
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have him : 4 ≤ |ν.im| := by rw [abs_of_pos (by linarith)]; exact hν
  have him' : 4 ≤ |(-ν).im| := by simp; exact him
  have ha := Sser_lower (-ν) him'
  have hb := Sser_lower ν him
  have hb' := Sser_upper ν him
  set a := ‖Sser (-ν)‖
  set b := ‖Sser ν‖
  set X := ‖ν‖ * ‖Gamma ν‖ ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hd : 0 < ‖E - E⁻¹‖ := by
    rw [norm_pos_iff]
    intro h
    have h' : E * E = 1 := by
      have := congrArg (fun t => E * t) h
      simp only [mul_sub, mul_inv_cancel₀ hE0, mul_zero] at this
      linear_combination this
    have : ‖E‖ * ‖E‖ = 1 := by rw [← norm_mul, h', norm_one]
    nlinarith [norm_nonneg E]
  have hsn : ‖sin ((Real.pi : ℂ) * ν)‖ = ‖E - E⁻¹‖ / 2 := by
    rw [sin_eq ν, ← hE, norm_div, norm_mul, Complex.norm_I, mul_one, norm_sub_rev]
    simp
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hA : ‖Sser (-ν) * ν * Gamma ν ^ 2 * sin ((Real.pi : ℂ) * ν) /
      ((Real.pi : ℂ) * Sser ν * (E - E⁻¹))‖ = a * X / (2 * Real.pi * b) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hsn, hpi, hX]
    have : 0 < b := by linarith
    generalize ‖E - E⁻¹‖ = d at hd ⊢
    field_simp
    change a * ‖ν‖ * ‖Gamma ν‖ ^ 2 * b / b = ‖ν‖ * ‖Gamma ν‖ ^ 2 * a
    field_simp
  have hA' : X / (4 * Real.pi) ≤ a * X / (2 * Real.pi * b) := by
    have hbpos : 0 < b := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : X * (2 * Real.pi * b) ≤ a * X * (4 * Real.pi) := by
      have h1 : 2 * b ≤ 4 * a := by linarith
      nlinarith [mul_nonneg (mul_nonneg hX0 (sub_nonneg.mpr h1)) Real.pi_pos.le]
    linarith
  have hB : ‖E ^ 2 / (E ^ 2 - 1)‖ ≤ 1 := by
    have hn : ‖E ^ 2‖ ≤ 1 / 4 := by
      rw [norm_pow]; nlinarith [norm_nonneg E]
    have hm : 3 / 4 ≤ ‖E ^ 2 - 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) (E ^ 2)
      rw [norm_one, norm_sub_rev] at this
      linarith
    rw [norm_div, div_le_one (by linarith)]
    linarith
  have := norm_sub_norm_le (Sser (-ν) * ν * Gamma ν ^ 2 * sin ((Real.pi : ℂ) * ν) /
      ((Real.pi : ℂ) * Sser ν * (E - E⁻¹))) (E ^ 2 / (E ^ 2 - 1))
  rw [hA] at this
  linarith

/-- Along `ν = (n+2) + (n+2) T i` the quantity `‖ν‖ ‖Γ(ν)‖²` eventually exceeds `8π`. -/
theorem growth (T : ℝ) (hT : 0 < T) :
    ∀ᶠ n : ℕ in atTop, 8 * Real.pi ≤
      ‖(((n : ℝ) + 2 : ℝ) : ℂ) + (((n : ℝ) + 2) * T : ℝ) * I‖ *
        ‖Gamma ((((n : ℝ) + 2 : ℝ) : ℂ) + (((n : ℝ) + 2) * T : ℝ) * I)‖ ^ 2 := by
  set K := Real.exp (T ^ 2)
  have hK := FloorSemiring.tendsto_pow_div_factorial_atTop K
  have hδ : 0 < 1 / (8 * Real.pi * Real.exp (3 * T ^ 2)) := by positivity
  filter_upwards [hK.eventually (gt_mem_nhds hδ)] with n hn
  set x : ℝ := (n : ℝ) + 2
  have hx : 0 < x := by positivity
  have hg := gamma_lower x (x * T) hx
  have hGx : Real.Gamma x = ((n + 1).factorial : ℝ) := by
    rw [show x = ((n + 1 : ℕ) : ℝ) + 1 by simp only [x]; push_cast; ring]
    exact Real.Gamma_nat_eq_factorial (n + 1)
  have hexp : -((x * T) ^ 2 / 2) * (1 / x ^ 2 + 1 / x) = -(T ^ 2 / 2) * (n + 3) := by
    simp only [x]; field_simp; ring
  rw [hGx, hexp] at hg
  have hnu : 1 ≤ ‖((x : ℂ)) + ((x * T : ℝ) : ℂ) * I‖ := by
    have h := Complex.abs_re_le_norm (((x : ℂ)) + ((x * T : ℝ) : ℂ) * I)
    rw [show (((x : ℂ)) + ((x * T : ℝ) : ℂ) * I).re = x by simp, abs_of_pos hx] at h
    have : 1 ≤ x := by simp only [x]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith
  -- factorial growth
  have hfac : ((n.factorial : ℝ)) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have hfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hKn : K ^ n = Real.exp (T ^ 2 * n) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hc : 0 < 8 * Real.pi * Real.exp (3 * T ^ 2) := by positivity
  have h2 : K ^ n * (8 * Real.pi * Real.exp (3 * T ^ 2)) < n.factorial := by
    rw [div_lt_iff₀ (by positivity)] at hn
    have := mul_lt_mul_of_pos_right hn hc
    calc K ^ n * (8 * Real.pi * Real.exp (3 * T ^ 2))
        < 1 / (8 * Real.pi * Real.exp (3 * T ^ 2)) * n.factorial *
            (8 * Real.pi * Real.exp (3 * T ^ 2)) := this
      _ = n.factorial := by field_simp
  -- lower bound on the Gamma factor
  set g := ‖Gamma ((x : ℂ) + ((x * T : ℝ) : ℂ) * I)‖
  have hg' : ((n + 1).factorial : ℝ) * Real.exp (-(T ^ 2 / 2) * (n + 3)) ≤ g := hg
  have hsq : ((n + 1).factorial : ℝ) ^ 2 * Real.exp (-(T ^ 2) * (n + 3)) ≤ g ^ 2 := by
    have h0 : 0 ≤ ((n + 1).factorial : ℝ) * Real.exp (-(T ^ 2 / 2) * (n + 3)) := by positivity
    have := pow_le_pow_left₀ h0 hg' 2
    calc ((n + 1).factorial : ℝ) ^ 2 * Real.exp (-(T ^ 2) * (n + 3))
        = (((n + 1).factorial : ℝ) * Real.exp (-(T ^ 2 / 2) * (n + 3))) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      _ ≤ g ^ 2 := this
  have hmain : 8 * Real.pi ≤ ((n + 1).factorial : ℝ) ^ 2 * Real.exp (-(T ^ 2) * (n + 3)) := by
    have e : Real.exp (-(T ^ 2) * (n + 3)) = (Real.exp (T ^ 2 * n) * Real.exp (3 * T ^ 2))⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]; ring_nf
    rw [e, ← hKn]
    rw [le_mul_inv_iff₀ (by positivity)]
    have h1 : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) ^ 2 := by nlinarith
    nlinarith [Real.exp_pos (3 * T ^ 2)]
  calc 8 * Real.pi ≤ g ^ 2 := hmain.trans hsq
    _ = 1 * g ^ 2 := by ring
    _ ≤ ‖((x : ℂ)) + ((x * T : ℝ) : ℂ) * I‖ * g ^ 2 := by gcongr

end OMA.X_mo_357204

open OMA.S_mo_357204 OMA.X_mo_357204 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357204.main) := by
  intro h
  have hθ1 : Real.pi / 3 < 2 * Real.pi / 5 := by nlinarith [Real.pi_pos]
  have hθ2 : 2 * Real.pi / 5 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  obtain ⟨h1, -⟩ := h 2 two_pos (2 * Real.pi / 5) hθ1 hθ2
  set θ : ℝ := 2 * Real.pi / 5 with hθ
  have hc : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  set T : ℝ := Real.sin θ / Real.cos θ with hTdef
  have hT : 0 < T := div_pos hs hc
  set r : ℕ → ℝ := fun n => ((n : ℝ) + 2) / Real.cos θ with hrdef
  have hr : Tendsto r atTop atTop := by
    apply Tendsto.atTop_div_const hc
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hν : ∀ n : ℕ, ((r n : ℝ) : ℂ) * exp ((θ : ℂ) * I) =
      (((n : ℝ) + 2 : ℝ) : ℂ) + ((((n : ℝ) + 2) * T : ℝ) : ℂ) * I := by
    intro n
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hc' : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hc'' : Complex.cos (θ : ℂ) ≠ 0 := by rw [← Complex.ofReal_cos]; exact hc'
    simp only [hrdef, hTdef]
    push_cast
    field_simp
  have hev := (h1.comp hr).eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  have him : ∀ᶠ n : ℕ in atTop, (4 : ℝ) / T ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨n, hn1, hn2, hn3⟩ := (hev.and (him.and (growth T hT))).exists
  simp only [Function.comp_apply, dist_eq_norm] at hn1
  rw [hν n] at hn1
  set ν : ℂ := (((n : ℝ) + 2 : ℝ) : ℂ) + ((((n : ℝ) + 2) * T : ℝ) : ℂ) * I with hνdef
  have himn : 4 ≤ ν.im := by
    have : ν.im = ((n : ℝ) + 2) * T := by simp [hνdef]
    rw [this]
    rw [div_le_iff₀ hT] at hn2
    nlinarith
  have hk := key_lower ν himn
  have hbig : 1 ≤ ‖ν‖ * ‖Gamma ν‖ ^ 2 / (4 * Real.pi) - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith
  linarith
