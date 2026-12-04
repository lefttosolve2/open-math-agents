import OMAStatements.S_mo_504287

open scoped BigOperators
open MeasureTheory Filter Asymptotics

namespace OMA.S_mo_504287

lemma shifted_center_bound (f : ℝ → ℝ) (hf : Continuous f) (t K : ℝ)
    (h : ∀ d : ℝ, 0 < d → (∫ y in (t-d)..(t+d), f y) ≤ d*K) :
    2 * f t ≤ K := by
  by_contra! H
  let c : ℝ := (f t + K / 2) / 2
  have hc : c < f t := by dsimp [c]; linarith
  have he := (hf.continuousAt (x := t)).eventually (eventually_gt_nhds hc)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp he
  let d := r / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hm : (∫ _ in (t-d)..(t+d), c) ≤ ∫ y in (t-d)..(t+d), f y := by
    apply intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    intro y hy
    apply le_of_lt (hr' (y := y) ?_)
    rw [Real.dist_eq, abs_lt]
    have h₁ := hy.1
    have h₂ := hy.2
    dsimp [d] at *
    constructor <;> linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hk := hm.trans (h d hd)
  have hbad : 0 < d * (2*c-K) := mul_pos hd (by dsimp [c]; linarith)
  nlinarith only [hk, hbad]

noncomputable def chiFour : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma fourier_quarter (n : ℕ) :
    (Real.fourierChar ((n : ℝ) * (1/4)) : ℂ) = Complex.I ^ n := by
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, Circle.coe_pow, Real.fourierChar_apply]
  rw [show (2 * Real.pi * (1/4) : ℝ) = Real.pi / 2 by ring, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

lemma chiFour_ne : chiFour ≠ 1 := by
  intro h
  have h' := DFunLike.congr_fun h (-1 : ZMod 4)
  rw [MulChar.one_apply (isUnit_one.neg)] at h'
  have hm : (-1 : ZMod 4) = (3 : ZMod 4) := by decide
  rw [hm] at h'
  norm_num [chiFour, MulChar.ringHomComp_apply, ZMod.χ₄_apply] at h'

lemma chiFour_shift (n : ℕ) :
    chiFour (n : ZMod 4) * (Real.fourierChar ((n : ℝ) * (1/4)) : ℂ) =
    if n % 2 = 1 then Complex.I else 0 := by
  rw [fourier_quarter]
  have hpow : Complex.I ^ n = Complex.I ^ (n % 4) := calc
    _ = Complex.I ^ (n % 4 + 4 * (n / 4)) := congrArg _ (Nat.mod_add_div n 4).symm
    _ = _ := by rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
  have hcast : ((n % 4 : ℕ) : ZMod 4) = (n : ZMod 4) := ZMod.natCast_mod n 4
  rw [hpow, ← hcast, show n % 2 = (n % 4) % 2 by omega]
  have hI3 : Complex.I ^ (3 : ℕ) = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, Complex.I_sq, neg_one_mul]
  have hlt := Nat.mod_lt n (by decide : 0 < 4)
  interval_cases h : n % 4 <;> norm_num [chiFour, MulChar.ringHomComp_apply, ZMod.χ₄_apply, Complex.I_sq, hI3]

lemma norm_psi_four (n : ℕ) : ‖psi chiFour ((n : ℝ) + 1) (1/4)‖ =
    ∑ k ∈ Finset.Ico 1 (n+1) with k % 2 = 1, ArithmeticFunction.vonMangoldt k := by
  let s := Finset.Ico 1 (n+1)
  have hceil : ⌈(n : ℝ) + 1⌉₊ = n + 1 := by exact_mod_cast Nat.ceil_natCast (R := ℝ) (n+1)
  have heq : psi chiFour ((n : ℝ) + 1) (1/4) =
      ((∑ k ∈ s with k % 2 = 1, ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Complex.I := by
    rw [psi, hceil, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_assoc, chiFour_shift]
    split <;> simp_all
  rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma theta_le_odd_weight (n : ℕ) : Chebyshev.theta (n : ℝ) ≤ Real.log 2 +
    ∑ k ∈ Finset.Ico 1 (n+1) with k % 2 = 1, ArithmeticFunction.vonMangoldt k := by
  rw [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter, Finset.sum_filter]
  rw [show Finset.Ioc 0 n = Finset.Ico 1 (n+1) by ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega]
  let s := Finset.Ico 1 (n+1)
  have hi : ∑ k ∈ s, (if k = 2 then Real.log 2 else 0) ≤ Real.log 2 := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> linarith [log2_pos]
  have hm : ∑ k ∈ s, (if k.Prime then Real.log (k : ℝ) else 0) ≤
      ∑ k ∈ s, ((if k = 2 then Real.log 2 else 0) +
        (if k % 2 = 1 then ArithmeticFunction.vonMangoldt k else 0)) := by
    apply Finset.sum_le_sum
    intro k hk
    by_cases hp : k.Prime
    · rcases hp.eq_two_or_odd with rfl | hh
      · simp [hp]
      · have hne : k ≠ 2 := by omega
        simp [hp, hh, hne, ArithmeticFunction.vonMangoldt_apply_prime]
    · simp only [hp, if_false]
      exact add_nonneg (by split_ifs <;> linarith [log2_pos])
        (by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg])
  rw [Finset.sum_add_distrib] at hm
  exact hm.trans (add_le_add hi le_rfl)

lemma log_power_small (C K : ℝ) (hK : 0 < K) (A : ℕ) :
    ∀ᶠ y : ℝ in atTop, C * Real.log y ^ A < K * y := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := A)).const_mul_left C
  filter_upwards [h.bound (show 0 < K / 2 by positivity), eventually_gt_atTop (0 : ℝ)] with y hy hypos
  change ‖C * Real.log y ^ A‖ ≤ (K / 2) * ‖y‖ at hy
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hypos.le] at hy
  have hb := (le_abs_self (C * Real.log y ^ A)).trans hy
  nlinarith only [hb, mul_pos hK hypos]

lemma odd_weight_eventual : ∀ᶠ n : ℕ in atTop,
    Real.log 2 * (n : ℝ) / 2 ≤ ∑ k ∈ Finset.Ico 1 (n+1) with k % 2 = 1,
      ArithmeticFunction.vonMangoldt k := by
  have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc' : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) hc
  have hε : 0 < Real.log 2 / 16 := by linarith [log2_pos]
  have ha := hc'.eventually (log_power_small 1 (Real.log 2 / 16) hε 1)
  have hb := hc.eventually ((isLittleO_log_rpow_atTop (show 0 < (1/2 : ℝ) by norm_num)).bound hε)
  filter_upwards [ha, hb, eventually_ge_atTop (4 : ℕ)] with n hn₁ hn₂ hn
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h₁ : Real.log ((n : ℝ) + 1) ≤ Real.log 2 * (n : ℝ) / 8 := by
    simp only [one_mul, pow_one] at hn₁
    nlinarith only [hn₁, mul_nonneg log2_pos.le (show 0 ≤ (n : ℝ) - 1 by linarith)]
  have h₂ : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ Real.log 2 * (n : ℝ) / 8 := by
    change ‖Real.log (n : ℝ)‖ ≤ (Real.log 2 / 16) * ‖(n : ℝ) ^ (1/2 : ℝ)‖ at hn₂
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs] at hn₂
    have hh := (le_abs_self (Real.log (n : ℝ))).trans hn₂
    have hh' := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (n : ℝ))
    have hs := congrArg (fun z : ℝ => Real.log 2 * z) (Real.sq_sqrt hn0)
    nlinarith only [hh', hs]
  have ht := theta_le_odd_weight n
  have hθ := Chebyshev.theta_ge n
  nlinarith only [h₁, h₂, ht, hθ, mul_nonneg log2_pos.le (show 0 ≤ (n : ℝ) - 4 by linarith)]

end OMA.S_mo_504287

open OMA.S_mo_504287

theorem OMA.solution : type_of% @OMA.S_mo_504287.main := by
  intro _ h
  obtain ⟨C, A, _, h⟩ := h
  let K := Real.log 2 ^ 2 / 16
  have hK : 0 < K := by dsimp [K]; positivity [log2_pos]
  have ht : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 1)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hl := ht.eventually (log_power_small C (K/4) (by positivity) A)
  obtain ⟨n, hl, hw, hn⟩ := (hl.and (odd_weight_eventual.and (eventually_ge_atTop (1 : ℕ)))).exists
  let x : ℝ := (n : ℝ) + 1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 2 ≤ x := by dsimp [x]; linarith
  have hcont : Continuous (fun β : ℝ => ‖psi chiFour x β‖ ^ 2) := by
    apply Continuous.pow _ _
    apply Continuous.norm
    unfold psi
    apply continuous_finsetSum
    intro k _
    simp only [Real.fourierChar_apply]
    fun_prop
  have hu := shifted_center_bound _ hcont (1/4) (C*x*Real.log (4*x)^A) (by
    intro d hd
    have hh := h 4 chiFour chiFour_ne x (1/4) d hx hd
    convert hh using 1
    ring_nf)
  have hw' : Real.log 2 * x / 4 ≤ ‖psi chiFour x (1/4)‖ := by
    change Real.log 2 * x / 4 ≤ ‖psi chiFour ((n : ℝ) + 1) (1/4)‖
    rw [norm_psi_four]
    dsimp [x]
    nlinarith only [hw, mul_nonneg log2_pos.le (sub_nonneg.mpr hn')]
  have hs := pow_le_pow_left₀ (show 0 ≤ Real.log 2 * x / 4 by positivity [log2_pos, show 0 ≤ x by linarith]) hw' (2 : ℕ)
  change C * Real.log (4*x)^A < (K/4) * (4*x) at hl
  have hv := mul_lt_mul_of_pos_left hl (show 0 < x by linarith)
  dsimp [K] at hv
  nlinarith only [hs, hu, hv, sq_nonneg (Real.log 2 * x)]
