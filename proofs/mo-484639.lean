import OMAStatements.S_mo_484639

open scoped BigOperators
open Polynomial Complex

namespace MO484639Proof

/-! ### Part 1: 1D Fourier series of `cosh(π (1 - 2θ))` -/

private lemma summable_one_div_one_add_sq :
    Summable (fun m : ℤ => (1 : ℝ) / (1 + (m : ℝ) ^ 2)) := by
  have hnat : Summable (fun k : ℕ => (1 : ℝ) / (1 + (k : ℝ) ^ 2)) := by
    have hp : Summable (fun k : ℕ => ((k : ℝ) ^ (2 : ℕ))⁻¹) := by
      simpa using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    have h0 : Summable (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun k hk => if_neg (by simpa using hk))
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hp.add h0)
    · by_cases hk : k = 0
      · subst hk; norm_num
      · have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
        have h1 : (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤ ((k : ℝ) ^ 2)⁻¹ := by
          rw [one_div]; exact inv_anti₀ hkpos (by linarith)
        have h2 : (0 : ℝ) ≤ (if k = 0 then (1 : ℝ) else 0) := by positivity
        linarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa using hnat

private lemma summable_exp_div_one_add_sq (θ : ℝ) :
    Summable (fun m : ℤ => Complex.exp (2 * Real.pi * Complex.I * m * θ) / (1 + (m : ℂ) ^ 2)) := by
  refine Summable.of_norm_bounded (g := fun m : ℤ => (1 : ℝ) / (1 + (m : ℝ) ^ 2))
    summable_one_div_one_add_sq (fun m => ?_)
  rw [norm_div]
  have hnum : ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ))‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (θ : ℂ) =
      (((2 * Real.pi * (m : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hden : ‖(1 : ℂ) + (m : ℂ) ^ 2‖ = 1 + (m : ℝ) ^ 2 := by
    have h1 : (1 : ℂ) + (m : ℂ) ^ 2 = ((1 + (m : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_of_nonneg (by positivity)]
  rw [hnum, hden]

private lemma integral_exp_unit (c : ℂ) (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..1, Complex.exp (c * t) = (Complex.exp c - 1) / c := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
      simpa using h1.const_mul c
    have h3 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ))) (Complex.exp (c * (t : ℂ)) * c) t :=
      h2.cexp
    simpa [mul_div_cancel_right₀ _ hc] using h3.div_const c
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [sub_div]

private lemma fourier_cosh_series (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) / (1 + (m : ℂ) ^ 2) =
      ((Real.pi * Real.cosh (Real.pi * (1 - 2 * θ)) / Real.sinh Real.pi : ℝ) : ℂ) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let h : ℝ → ℂ := fun t => ((Real.cosh (Real.pi * (1 - 2 * t)) : ℝ) : ℂ)
  have hh_eq : h 0 = h (0 + 1) := by
    simp only [h, zero_add]
    congr 1
    have : Real.pi * (1 - 2 * (1 : ℝ)) = -(Real.pi * (1 - 2 * (0 : ℝ))) := by ring
    rw [this, Real.cosh_neg]
  have hh_cont : ContinuousOn h (Set.Icc 0 (0 + 1)) := by
    apply Continuous.continuousOn
    fun_prop
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 h, AddCircle.liftIco_continuous hh_eq hh_cont⟩
  have hcoeff : ∀ m : ℤ, fourierCoeff g m = ((Real.sinh Real.pi / (Real.pi * (1 + (m : ℝ) ^ 2)) : ℝ) : ℂ) := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral g m 0]
    simp only [div_one, one_smul, zero_add]
    have hcongr : ∫ t in (0 : ℝ)..1, fourier (-m) (t : AddCircle (1 : ℝ)) • g (t : AddCircle (1 : ℝ)) =
        ∫ t in (0 : ℝ)..1,
          (Complex.exp (Real.pi : ℂ) / 2) * Complex.exp ((-2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * m) * t) +
          (Complex.exp (-(Real.pi : ℂ)) / 2) * Complex.exp ((2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * m) * t) := by
      apply intervalIntegral.integral_congr_ae
      have hne1 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 1 := by
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [hne1] with t ht hmem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
      have ht_ico : t ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_of_lt hmem.1, by rw [zero_add]; exact lt_of_le_of_ne hmem.2 ht⟩
      change fourier (-m) (t : AddCircle (1 : ℝ)) * AddCircle.liftIco (1 : ℝ) 0 h (t : AddCircle (1 : ℝ)) = _
      rw [AddCircle.liftIco_coe_apply ht_ico, fourier_coe_apply]
      simp only [h, Int.cast_neg]
      rw [Real.cosh_eq]
      push_cast
      rw [div_one, mul_div_assoc', mul_add, add_div, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · rw [div_mul_eq_mul_div, ← Complex.exp_add]; congr 2; ring
      · rw [div_mul_eq_mul_div, ← Complex.exp_add]; congr 2; ring
    rw [hcongr]
    have hint1 : IntervalIntegrable (fun t : ℝ => (Complex.exp (Real.pi : ℂ) / 2) *
        Complex.exp ((-2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * m) * t)) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hint2 : IntervalIntegrable (fun t : ℝ => (Complex.exp (-(Real.pi : ℂ)) / 2) *
        Complex.exp ((2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * m) * t)) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hc1 : (-2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * m) ≠ 0 := by
      intro hc
      have hre := congr_arg Complex.re hc
      simp [Real.pi_ne_zero] at hre
    have hc2 : (2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * m) ≠ 0 := by
      intro hc
      have hre := congr_arg Complex.re hc
      simp [Real.pi_ne_zero] at hre
    rw [integral_exp_unit _ hc1, integral_exp_unit _ hc2]
    have hexp_int : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * m)) = 1 := by
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * m) = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-m)
    have hexp1 : Complex.exp (-2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * m) = Complex.exp (-2 * (Real.pi : ℂ)) := by
      rw [sub_eq_add_neg, Complex.exp_add, hexp_int, mul_one]
    have hexp2 : Complex.exp (2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * m) = Complex.exp (2 * (Real.pi : ℂ)) := by
      rw [sub_eq_add_neg, Complex.exp_add, hexp_int, mul_one]
    rw [hexp1, hexp2]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h1m : (1 : ℂ) + (m : ℂ) ^ 2 ≠ 0 := by
      have : (1 : ℂ) + (m : ℂ) ^ 2 = ((1 + (m : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
    have he1 : Complex.exp (Real.pi : ℂ) * Complex.exp (-2 * (Real.pi : ℂ)) = Complex.exp (-(Real.pi : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he2 : Complex.exp (-(Real.pi : ℂ)) * Complex.exp (2 * (Real.pi : ℂ)) = Complex.exp (Real.pi : ℂ) := by
      rw [← Complex.exp_add]; congr 1; ring
    push_cast
    rw [← Complex.ofReal_sinh, Real.sinh_eq]
    push_cast
    have h1pm : (1 : ℂ) + Complex.I * m ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this
    have h1mm : (1 : ℂ) - Complex.I * m ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this
    have hfac1 : -2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * m = -2 * Real.pi * (1 + Complex.I * m) := by ring
    have hfac2 : 2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * m = 2 * Real.pi * (1 - Complex.I * m) := by ring
    rw [hfac1, hfac2]
    field_simp [hpi, h1m, h1pm, h1mm]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hneg2 : -(2 * (Real.pi : ℂ)) = -2 * (Real.pi : ℂ) := by ring
    rw [hneg2]
    linear_combination
      -(1 - Complex.I * m) * (1 + (m : ℂ) ^ 2) * he1 +
      (1 + Complex.I * m) * (1 + (m : ℂ) ^ 2) * he2 +
      2 * (Complex.exp Real.pi - Complex.exp (-Real.pi)) * (m : ℂ) ^ 2 * hI2
  have hsumm : Summable (fourierCoeff g) := by
    have h1 : Summable (fun m : ℤ => ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) *
        (((1 : ℝ) / (1 + (m : ℝ) ^ 2) : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.summable summable_one_div_one_add_sq).mul_left _
    refine h1.congr (fun m => ?_)
    rw [hcoeff m]
    push_cast
    field_simp
  have hsum := hasSum_fourier_series_of_summable hsumm
  have heval := (ContinuousMap.evalCLM ℂ (θ : AddCircle (1 : ℝ))).hasSum hsum
  have htsum := heval.tsum_eq
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul] at htsum
  have hgθ : g (θ : AddCircle (1 : ℝ)) = h θ :=
    AddCircle.liftIco_coe_apply (f := h) (⟨hθ0, by linarith⟩ : θ ∈ Set.Ico (0 : ℝ) (0 + 1))
  rw [hgθ] at htsum
  have hterm : ∀ m : ℤ, fourierCoeff g m * fourier m (θ : AddCircle (1 : ℝ)) =
      ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * m * θ) / (1 + (m : ℂ) ^ 2)) := by
    intro m
    rw [hcoeff m, fourier_coe_apply]
    push_cast
    field_simp
  simp_rw [hterm, tsum_mul_left] at htsum
  have hsinh_ne : Complex.sinh (Real.pi : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sinh_pos_iff.mpr Real.pi_pos))
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfac_ne : ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) ≠ 0 := by
    push_cast; exact div_ne_zero hsinh_ne hpi_ne
  have hres : ∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) / (1 + (m : ℂ) ^ 2) =
      h θ / ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) := by
    rw [eq_div_iff_mul_eq hfac_ne, mul_comm, htsum]
  rw [hres]
  simp only [h]
  push_cast
  field_simp [hsinh_ne, hpi_ne]

/-! ### Part 2: Fubini for `tsum` of a product over `Fin n → ℤ` -/

private def piFinSuccEquiv (n : ℕ) : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) where
  toFun x := (x 0, fun j => x j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by ext j; refine Fin.cases ?_ ?_ j <;> simp
  right_inv p := by rcases p with ⟨m, y⟩; ext <;> simp

private lemma summable_pi_prod_of_summable {n : ℕ} (f : Fin n → ℤ → ℂ)
    (hf : ∀ j, Summable (f j)) :
    Summable (fun x : Fin n → ℤ => ∏ j, f j (x j)) := by
  induction n with
  | zero =>
    exact (hasSum_fintype _).summable
  | succ n ih =>
    let e := piFinSuccEquiv n
    rw [← e.symm.summable_iff]
    have hprod : (fun x : Fin (n + 1) → ℤ => ∏ j, f j (x j)) ∘ e.symm =
        (fun p : ℤ × (Fin n → ℤ) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) := by
      ext ⟨m, y⟩
      simp only [Function.comp_apply, e, piFinSuccEquiv, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
    rw [hprod]
    have h1 : Summable (fun m : ℤ => ‖f 0 m‖) := (hf 0).norm
    have h2 : Summable (fun y : Fin n → ℤ => ‖∏ j : Fin n, f j.succ (y j)‖) :=
      (ih (fun j => f j.succ) (fun j => hf j.succ)).norm
    refine Summable.of_norm ?_
    have hnorm : (fun p : ℤ × (Fin n → ℤ) => ‖f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)‖) =
        fun p => ‖f 0 p.1‖ * ‖∏ j : Fin n, f j.succ (p.2 j)‖ := by
      ext p; exact norm_mul _ _
    rw [hnorm]
    exact h1.mul_of_nonneg h2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private lemma tsum_pi_prod_of_summable {n : ℕ} (f : Fin n → ℤ → ℂ)
    (hf : ∀ j, Summable (f j)) :
    ∑' x : Fin n → ℤ, ∏ j, f j (x j) = ∏ j, ∑' m : ℤ, f j m := by
  induction n with
  | zero =>
    rw [tsum_fintype]; simp
  | succ n ih =>
    let e := piFinSuccEquiv n
    rw [← e.symm.tsum_eq]
    have hprod : (fun p : ℤ × (Fin n → ℤ) => ∏ j : Fin (n + 1), f j (e.symm p j)) =
        (fun p : ℤ × (Fin n → ℤ) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) := by
      ext ⟨m, y⟩
      simp only [e, piFinSuccEquiv, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
    rw [hprod]
    have hsum_all : Summable (fun p : ℤ × (Fin n → ℤ) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) := by
      rw [← hprod]
      exact (e.symm.summable_iff (f := fun x : Fin (n + 1) → ℤ => ∏ j, f j (x j))).mpr
        (summable_pi_prod_of_summable f hf)
    rw [hsum_all.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right, ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

/-! ### Part 3: Roots of unity parameterization -/

private lemma exists_root_of_pow_eq_one {d : ℕ} (hd : 0 < d) {u : ℂ} (hu : u ^ d = 1) :
    ∃ r : Fin d, u = Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) / (d : ℂ)) := by
  have hu0 : u ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hu; norm_num at hu
  have hexp : Complex.exp ((d : ℂ) * Complex.log u) = 1 := by
    rw [Complex.exp_nat_mul, Complex.exp_log hu0, hu]
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨k, hk⟩
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : Complex.log u = (k : ℂ) * (2 * Real.pi * Complex.I) / (d : ℂ) := by
    rw [eq_div_iff hd_ne, mul_comm, hk]
  let r_int : ℤ := k % (d : ℤ)
  have hr0 : 0 ≤ r_int := Int.emod_nonneg k (by omega)
  have hrlt : r_int < (d : ℤ) := Int.emod_lt_of_pos k (by omega)
  let r : Fin d := ⟨r_int.toNat, by omega⟩
  have hr_cast : (r.val : ℤ) = r_int := Int.toNat_of_nonneg hr0
  refine ⟨r, ?_⟩
  rw [← Complex.exp_log hu0, hlog]
  have hk_div : k = (d : ℤ) * (k / (d : ℤ)) + r_int := (Int.mul_ediv_add_emod k (d : ℤ)).symm
  have hdiff : (k : ℂ) * (2 * Real.pi * Complex.I) / (d : ℂ) =
      2 * Real.pi * Complex.I * (r.val : ℂ) / (d : ℂ) + ((k / (d : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hrC : (r.val : ℂ) = (r_int : ℂ) := by exact_mod_cast hr_cast
    have hkC : (k : ℂ) = (d : ℂ) * ((k / (d : ℤ) : ℤ) : ℂ) + (r_int : ℂ) := by exact_mod_cast hk_div
    rw [hrC, hkC]
    field_simp [hd_ne]
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Part 4: Main proof of `mo-484639` -/

private lemma addChar_map_sum {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ)
    {ι : Type*} (s : Finset ι) (f : ι → G) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma lattice_sum_from_quotient {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (hV_inj : Function.Injective V.mulVec)
    (d : ℕ) (hd_pos : 0 < d) (hd_real : (d : ℝ) = |(V.det : ℝ)|)
    (Q : Type) [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    (π : (Fin n → ℤ) →+ Q)
    (hπ_ker : ∀ x : Fin n → ℤ, π x = 0 ↔ x ∈ Set.range V.mulVec)
    (hcardQ : Fintype.card Q = d)
    (hd_smul_zero : ∀ q : Q, d • q = 0) :
    ∃ P : ℤ[X], OMA.S_mo_484639.S V = Real.pi ^ n / (Real.sinh Real.pi ^ n * |(V.det : ℝ)|) *
      (P.map (Int.castRingHom ℝ)).eval (Real.cosh (Real.pi / |(V.det : ℝ)|)) := by
  classical
  have hchar_root : ∀ (ψ : AddChar Q ℂ) (j : Fin n),
      ∃ r : Fin d, ψ (π (Pi.single j (1 : ℤ))) =
        Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) / (d : ℂ)) := by
    intro ψ j
    apply exists_root_of_pow_eq_one hd_pos
    rw [← AddChar.map_nsmul_eq_pow, hd_smul_zero, AddChar.map_zero_eq_one]
  choose r hr using hchar_root
  have hψ_eval : ∀ (ψ : AddChar Q ℂ) (x : Fin n → ℤ),
      ψ (π x) = ∏ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (x j : ℂ) * ((r ψ j).val / (d : ℝ) : ℝ)) := by
    intro ψ x
    have hx_sum : x = ∑ j : Fin n, (x j) • (Pi.single j (1 : ℤ) : Fin n → ℤ) := by
      ext i; simp [Pi.single_apply]
    have hq_sum : π x = ∑ j : Fin n, (x j) • π (Pi.single j (1 : ℤ)) := by
      conv_lhs => rw [hx_sum]
      rw [map_sum]
      congr 1; ext j
      exact map_zsmul π (x j) (Pi.single j 1)
    rw [hq_sum, addChar_map_sum]
    congr 1; ext j
    rw [AddChar.map_zsmul_eq_zpow, hr ψ j, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  let P : ℤ[X] := ∑ ψ : AddChar Q ℂ, ∏ j : Fin n,
    Polynomial.Chebyshev.T ℤ ((d : ℤ) - 2 * ((r ψ j).val : ℤ))
  refine ⟨P, ?_⟩
  apply Complex.ofReal_injective
  have hS_ind : ((OMA.S_mo_484639.S V : ℝ) : ℂ) =
      ∑' x : Fin n → ℤ, (if x ∈ Set.range V.mulVec then (1 : ℂ) else 0) *
        ∏ j : Fin n, (1 : ℂ) / (1 + (x j : ℂ) ^ 2) := by
    unfold OMA.S_mo_484639.S
    rw [Complex.ofReal_tsum]
    have h1 : (fun a : Fin n → ℤ => ((∏ j : Fin n, (1 : ℝ) / (1 + ((V.mulVec a j : ℤ) : ℝ) ^ 2) : ℝ) : ℂ)) =
        fun a => ∏ j : Fin n, (1 : ℂ) / (1 + (V.mulVec a j : ℂ) ^ 2) := by
      ext a; push_cast; rfl
    rw [h1, ← tsum_range (f := fun x : Fin n → ℤ => ∏ j : Fin n, (1 : ℂ) / (1 + (x j : ℂ) ^ 2)) hV_inj,
      tsum_subtype (Set.range V.mulVec) (fun x : Fin n → ℤ => ∏ j : Fin n, (1 : ℂ) / (1 + (x j : ℂ) ^ 2))]
    congr 1; ext x
    simp [Set.indicator]
  have hind_char : ∀ x : Fin n → ℤ,
      (if x ∈ Set.range V.mulVec then (1 : ℂ) else 0) = ((d : ℂ)⁻¹) * ∑ ψ : AddChar Q ℂ, ψ (π x) := by
    intro x
    have horth := AddChar.sum_apply_eq_ite (α := Q) (a := π x)
    rw [hcardQ] at horth
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [horth]
    by_cases hx : x ∈ Set.range V.mulVec
    · rw [if_pos hx, if_pos ((hπ_ker x).mpr hx), inv_mul_cancel₀ hdC]
    · rw [if_neg hx, if_neg (mt (hπ_ker x).mp hx), mul_zero]
  rw [hS_ind]
  simp_rw [hind_char, mul_assoc, tsum_mul_left, Finset.sum_mul]
  have hsumm_ψ : ∀ ψ : AddChar Q ℂ,
      Summable (fun x : Fin n → ℤ => ψ (π x) * ∏ j : Fin n, (1 : ℂ) / (1 + (x j : ℂ) ^ 2)) := by
    intro ψ
    have hrew : (fun x : Fin n → ℤ => ψ (π x) * ∏ j : Fin n, (1 : ℂ) / (1 + (x j : ℂ) ^ 2)) =
        fun x : Fin n → ℤ => ∏ j : Fin n,
          Complex.exp (2 * Real.pi * Complex.I * (x j : ℂ) * ((r ψ j).val / (d : ℝ) : ℝ)) / (1 + (x j : ℂ) ^ 2) := by
      ext x
      rw [hψ_eval ψ x, ← Finset.prod_mul_distrib]
      congr 1; ext j; ring
    rw [hrew]
    exact summable_pi_prod_of_summable
      (fun j m => Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((r ψ j).val / (d : ℝ) : ℝ)) / (1 + (m : ℂ) ^ 2))
      (fun j => summable_exp_div_one_add_sq ((r ψ j).val / (d : ℝ)))
  have hswap : (∑' x : Fin n → ℤ, ∑ ψ : AddChar Q ℂ, ψ (π x) * ∏ j : Fin n, (1 : ℂ) / (1 + (x j : ℂ) ^ 2)) =
      ∑ ψ : AddChar Q ℂ, ∑' x : Fin n → ℤ, ψ (π x) * ∏ j : Fin n, (1 : ℂ) / (1 + (x j : ℂ) ^ 2) :=
    Summable.tsum_finsetSum (s := (Finset.univ : Finset (AddChar Q ℂ)))
      (f := fun (ψ : AddChar Q ℂ) (x : Fin n → ℤ) => ψ (π x) * ∏ j : Fin n, (1 : ℂ) / (1 + (x j : ℂ) ^ 2))
      (fun ψ _ => hsumm_ψ ψ)
  rw [hswap]
  have hinner : ∀ ψ : AddChar Q ℂ,
      ∑' x : Fin n → ℤ, ψ (π x) * ∏ j : Fin n, (1 : ℂ) / (1 + (x j : ℂ) ^ 2) =
        ((Real.pi ^ n / Real.sinh Real.pi ^ n : ℝ) : ℂ) *
          ((∏ j : Fin n, ((Polynomial.Chebyshev.T ℤ ((d : ℤ) - 2 * ((r ψ j).val : ℤ))).map
            (Int.castRingHom ℝ)).eval (Real.cosh (Real.pi / (d : ℝ))) : ℝ) : ℂ) := by
    intro ψ
    have hrew : (fun x : Fin n → ℤ => ψ (π x) * ∏ j : Fin n, (1 : ℂ) / (1 + (x j : ℂ) ^ 2)) =
        fun x : Fin n → ℤ => ∏ j : Fin n,
          Complex.exp (2 * Real.pi * Complex.I * (x j : ℂ) * ((r ψ j).val / (d : ℝ) : ℝ)) / (1 + (x j : ℂ) ^ 2) := by
      ext x
      rw [hψ_eval ψ x, ← Finset.prod_mul_distrib]
      congr 1; ext j; ring
    rw [hrew, tsum_pi_prod_of_summable
      (fun j m => Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((r ψ j).val / (d : ℝ) : ℝ)) / (1 + (m : ℂ) ^ 2))
      (fun j => summable_exp_div_one_add_sq ((r ψ j).val / (d : ℝ)))]
    have hfac : ∀ j : Fin n,
        ∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((r ψ j).val / (d : ℝ) : ℝ)) / (1 + (m : ℂ) ^ 2) =
          ((Real.pi / Real.sinh Real.pi : ℝ) : ℂ) *
            ((((Polynomial.Chebyshev.T ℤ ((d : ℤ) - 2 * ((r ψ j).val : ℤ))).map
              (Int.castRingHom ℝ)).eval (Real.cosh (Real.pi / (d : ℝ))) : ℝ) : ℂ) := by
      intro j
      have h0 : (0 : ℝ) ≤ (r ψ j).val / (d : ℝ) := by positivity
      have h1 : (r ψ j).val / (d : ℝ) < 1 := by
        rw [div_lt_one (Nat.cast_pos.mpr hd_pos)]
        exact Nat.cast_lt.mpr (r ψ j).isLt
      rw [fourier_cosh_series _ h0 h1, Polynomial.Chebyshev.map_T, Polynomial.Chebyshev.T_real_cosh]
      have harg : Real.pi * (1 - 2 * ((r ψ j).val / (d : ℝ))) =
          (((d : ℤ) - 2 * ((r ψ j).val : ℤ) : ℤ) : ℝ) * (Real.pi / (d : ℝ)) := by
        have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hdR]
      rw [harg]
      push_cast
      ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [div_pow]
  simp_rw [hinner, ← Finset.mul_sum]
  have hP_eval : (P.map (Int.castRingHom ℝ)).eval (Real.cosh (Real.pi / (d : ℝ))) =
      ∑ ψ : AddChar Q ℂ, ∏ j : Fin n,
        ((Polynomial.Chebyshev.T ℤ ((d : ℤ) - 2 * ((r ψ j).val : ℤ))).map
          (Int.castRingHom ℝ)).eval (Real.cosh (Real.pi / (d : ℝ))) := by
    simp only [P, Polynomial.map_sum, Polynomial.map_prod, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  rw [← hd_real, hP_eval]
  push_cast
  ring

theorem main_proof : ∀ (n : ℕ) (V : Matrix (Fin n) (Fin n) ℤ), 1 ≤ n → V.det ≠ 0 →
    ∃ P : ℤ[X], OMA.S_mo_484639.S V = Real.pi ^ n / (Real.sinh Real.pi ^ n * |(V.det : ℝ)|) *
      (P.map (Int.castRingHom ℝ)).eval (Real.cosh (Real.pi / |(V.det : ℝ)|)) := by
  intro n V _hn hdet
  classical
  have hV_inj : Function.Injective V.mulVec := by
    intro a b hab
    have h1 : V.adjugate.mulVec (V.mulVec a) = V.adjugate.mulVec (V.mulVec b) :=
      congr_arg V.adjugate.mulVec hab
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    ext j
    have hj := congr_fun h1 j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    exact mul_left_cancel₀ hdet hj
  let N : AddSubgroup (Fin n → ℤ) := (LinearMap.range V.mulVecLin).toAddSubgroup
  let d : ℕ := V.det.natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr hdet
  have hd_real : (d : ℝ) = |(V.det : ℝ)| := by
    simp [d, Nat.cast_natAbs]
  have hindex : N.index = d := by
    have hV_lin_inj : Function.Injective V.mulVecLin := hV_inj
    let eN : (Fin n → ℤ) ≃ₗ[ℤ] LinearMap.range V.mulVecLin :=
      LinearEquiv.ofInjective V.mulVecLin hV_lin_inj
    let bE : Module.Basis (Fin n) ℤ (Fin n → ℤ) := Pi.basisFun ℤ (Fin n)
    let bN : Module.Basis (Fin n) ℤ N := bE.map eN
    have h1 := AddSubgroup.index_eq_natAbs_det bE N bN
    rw [h1]
    have hmat : bE.det (fun i => (bN i : Fin n → ℤ)) = V.det := by
      rw [Pi.basisFun_det_apply]
      have heq : Matrix.of (fun i j => (bN i : Fin n → ℤ) j) = V.transpose := by
        ext i j
        have hbi : (bN i : Fin n → ℤ) = V.mulVec (Pi.single i 1) := by
          rw [show bN i = eN (bE i) from Module.Basis.map_apply bE eN i]
          simp [bE, eN]
        rw [Matrix.of_apply, Matrix.transpose_apply, hbi, Matrix.mulVec, dotProduct]
        simp [Pi.single_apply]
      rw [heq, Matrix.det_transpose]
    rw [hmat]
  let Q := (Fin n → ℤ) ⧸ N
  have hcard_nat : Nat.card Q = d := by
    change Nat.card ((Fin n → ℤ) ⧸ N) = d
    rw [← AddSubgroup.index_eq_card, hindex]
  haveI : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcard_nat]; omega)
  letI : Fintype Q := Fintype.ofFinite Q
  have hcardQ : Fintype.card Q = d := by
    rw [← Nat.card_eq_fintype_card, hcard_nat]
  have hd_smul_zero : ∀ q : Q, d • q = 0 := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      change ((d • x : Fin n → ℤ) : Q) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      have hmem : (V.det • x) ∈ N := by
        refine ⟨V.adjugate.mulVec x, ?_⟩
        change V.mulVec (V.adjugate.mulVec x) = V.det • x
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      rcases Int.natAbs_eq V.det with hpos | hneg
      · have : (d : ℕ) • x = V.det • x := by
          rw [← natCast_zsmul]; congr 1; exact hpos.symm
        rw [this]; exact hmem
      · have : (d : ℕ) • x = -(V.det • x) := by
          rw [← natCast_zsmul, ← neg_smul]; congr 1; linarith
        rw [this]; exact N.neg_mem hmem
  exact lattice_sum_from_quotient V hV_inj d hd_pos hd_real Q (QuotientAddGroup.mk' N)
    (fun x => QuotientAddGroup.eq_zero_iff x) hcardQ hd_smul_zero

end MO484639Proof

theorem OMA.solution : type_of% @OMA.S_mo_484639.main :=
  MO484639Proof.main_proof
