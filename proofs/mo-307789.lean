import OMAStatements.S_mo_307789

/-!
# Disproof of MathOverflow 307789

The claim asserts that `U / V` extends holomorphically to `{w₁.re > -1/2 ∧ w₂.re > -1/2} × ℂ²`.
Evaluating along the diagonal slice `(w, w, 0, 0)` for `w.re > -7/20`, the Euler factor ratio
splits off `ζ(2 + 3w)² / ζ(2 + 4w)` times a uniformly convergent holomorphic Euler product `H(w)`
satisfying `H(-1/3) ≠ 0`. By the identity theorem, `(2 + 3w - 1)² ((2 + 4w - 1) ζ(2 + 4w)) F(w, w, 0, 0)`
equals `(2 + 4w - 1) ((2 + 3w - 1) ζ(2 + 3w))² H(w)` on `{w.re > -7/20}`. Evaluating at
`w = -1/3` gives `0 = (-1/3) * 1² * H(-1/3) ≠ 0`, a contradiction.
-/

open Complex Filter Topology Set

private noncomputable def Hfac (p : Nat.Primes) (w : ℂ) : ℂ :=
  ((1 - 2 * (p : ℂ) ^ (-(1 + w)) + (p : ℂ) ^ (-(1 + 2 * w))) *
    (1 - (p : ℂ) ^ (-(1 + 2 * w))) *
    (1 - (p : ℂ) ^ (-(2 + 3 * w))) ^ 2) /
  ((1 - (p : ℂ) ^ (-(1 + w))) ^ 2 * (1 - (p : ℂ) ^ (-(2 + 4 * w))))

private def domD : Set ℂ :=
  {w : ℂ | -(7 : ℝ) / 20 < w.re}

private def smallPrimes : Set Nat.Primes :=
  {p : Nat.Primes | (p : ℕ) < 256}

private noncomputable instance : Fintype smallPrimes := by
  haveI : Finite smallPrimes :=
    Finite.of_injective (fun p : smallPrimes => (⟨p.1.1, p.2⟩ : Fin 256))
      fun a b h => Subtype.ext (Subtype.ext (congrArg Fin.val h))
  exact Fintype.ofFinite smallPrimes

private noncomputable def H (w : ℂ) : ℂ :=
  (∏ p : smallPrimes, Hfac p.1 w) *
    Complex.exp (∑' p : (smallPrimesᶜ : Set Nat.Primes), Complex.log (Hfac p.1 w))

private noncomputable def zeta1 : ℂ → ℂ :=
  Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1

private lemma norm_prime_cpow (p : Nat.Primes) (s : ℂ) :
    ‖(p : ℂ) ^ s‖ = (p : ℝ) ^ s.re := by
  have hp : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.prop.pos
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp]

private lemma prime_cpow_add (p : Nat.Primes) (a b : ℂ) :
    (p : ℂ) ^ (a + b) = (p : ℂ) ^ a * (p : ℂ) ^ b := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  exact Complex.cpow_add a b hp

private lemma norm_x_lt_one_of_dom (p : Nat.Primes) {w : ℂ} (hw : w ∈ domD) :
    ‖(p : ℂ) ^ (-(1 + w))‖ < 1 := by
  rw [norm_prime_cpow]
  have hp1 : (1 : ℝ) < (p : ℕ) := Nat.one_lt_cast.mpr p.prop.one_lt
  have hwre : -(7 : ℝ) / 20 < w.re := hw
  have hre : (-(1 + w)).re < 0 := by
    simp only [neg_re, add_re, one_re]
    linarith [hwre]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 hre

private lemma norm_z2_lt_one_of_dom (p : Nat.Primes) {w : ℂ} (hw : w ∈ domD) :
    ‖(p : ℂ) ^ (-(2 + 4 * w))‖ < 1 := by
  rw [norm_prime_cpow]
  have hp1 : (1 : ℝ) < (p : ℕ) := Nat.one_lt_cast.mpr p.prop.one_lt
  have hwre : -(7 : ℝ) / 20 < w.re := hw
  have hre : (-(2 + 4 * w)).re < 0 := by
    simp only [neg_re, add_re, re_ofNat, mul_re, im_ofNat, zero_mul, sub_zero]
    linarith [hwre]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 hre

private lemma Hfac_denom_ne_zero (p : Nat.Primes) {w : ℂ} (hw : w ∈ domD) :
    (1 - (p : ℂ) ^ (-(1 + w))) ^ 2 * (1 - (p : ℂ) ^ (-(2 + 4 * w))) ≠ 0 := by
  have h1 : 1 - (p : ℂ) ^ (-(1 + w)) ≠ 0 := by
    intro h
    have hx := norm_x_lt_one_of_dom p hw
    have heq : (p : ℂ) ^ (-(1 + w)) = 1 := (sub_eq_zero.mp h).symm
    rw [heq, norm_one] at hx
    exact lt_irrefl _ hx
  have h2 : 1 - (p : ℂ) ^ (-(2 + 4 * w)) ≠ 0 := by
    intro h
    have hz := norm_z2_lt_one_of_dom p hw
    have heq : (p : ℂ) ^ (-(2 + 4 * w)) = 1 := (sub_eq_zero.mp h).symm
    rw [heq, norm_one] at hz
    exact lt_irrefl _ hz
  exact mul_ne_zero (pow_ne_zero 2 h1) h2

private lemma Hfac_sub_one_eq (p : Nat.Primes) (w : ℂ) (hd :
    (1 - (p : ℂ) ^ (-(1 + w))) ^ 2 * (1 - (p : ℂ) ^ (-(2 + 4 * w))) ≠ 0) :
    Hfac p w - 1 =
      (let x : ℂ := (p : ℂ) ^ (-(1 + w))
       let z : ℂ := (p : ℂ) ^ (-(1 + 2 * w))
       (x ^ 2 * (-1 + 4 * z - 2 * z ^ 2 - z ^ 4) +
         x * z ^ 2 * (-2 + 2 * z - 2 * x ^ 2 + 2 * x ^ 2 * z)) /
       ((1 - x) ^ 2 * (1 - z ^ 2))) := by
  have hxz : (p : ℂ) ^ (-(2 + 3 * w)) = (p : ℂ) ^ (-(1 + w)) * (p : ℂ) ^ (-(1 + 2 * w)) := by
    rw [← prime_cpow_add]
    congr 1
    ring
  have hz2 : (p : ℂ) ^ (-(2 + 4 * w)) = ((p : ℂ) ^ (-(1 + 2 * w))) ^ 2 := by
    rw [sq, ← prime_cpow_add]
    congr 1
    ring
  unfold Hfac
  rw [hxz, hz2]
  rw [hz2] at hd
  rw [div_sub_one hd]
  congr 1
  ring

private lemma Hfac_sub_one_norm_le {p : Nat.Primes} (hp : 256 ≤ (p : ℕ)) {w : ℂ} (hw : w ∈ domD) :
    ‖Hfac p w - 1‖ ≤ 128 * (p : ℝ) ^ (-(5 : ℝ) / 4) := by
  have hp_real : (256 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℕ) := by linarith
  have hp_one_le : (1 : ℝ) ≤ (p : ℕ) := by linarith
  set x : ℂ := (p : ℂ) ^ (-(1 + w))
  set z : ℂ := (p : ℂ) ^ (-(1 + 2 * w))
  have hwre : -(7 : ℝ) / 20 < w.re := hw
  have hx_re : (-(1 + w)).re ≤ -(1 : ℝ) / 2 := by
    simp only [neg_re, add_re, one_re]
    linarith [hwre]
  have hz_re : (-(1 + 2 * w)).re ≤ -(1 : ℝ) / 4 := by
    simp only [neg_re, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith [hwre]
  have hx_le : ‖x‖ ≤ 1 / 2 := by
    rw [norm_prime_cpow]
    calc (p : ℝ) ^ (-(1 + w)).re
        ≤ (p : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hp_one_le hx_re
      _ ≤ (256 : ℝ) ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp_real (by norm_num)
      _ = 1 / 16 := by
          rw [show (256 : ℝ) = (16 : ℝ) ^ (2 : ℕ) by norm_num,
            ← Real.rpow_natCast 16 2, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ 1 / 2 := by norm_num
  have hz_le : ‖z‖ ≤ 1 / 2 := by
    rw [norm_prime_cpow]
    calc (p : ℝ) ^ (-(1 + 2 * w)).re
        ≤ (p : ℝ) ^ (-(1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hp_one_le hz_re
      _ ≤ (256 : ℝ) ^ (-(1 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp_real (by norm_num)
      _ = 1 / 4 := by
          rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num,
            ← Real.rpow_natCast 4 4, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ 1 / 2 := by norm_num
  have hz2_le : ‖z ^ 2‖ ≤ 1 / 2 := by
    rw [norm_pow]
    nlinarith [norm_nonneg z]
  have hd_norm : (1 : ℝ) / 8 ≤ ‖(1 - x) ^ 2 * (1 - z ^ 2)‖ := by
    have h1x : (1 : ℝ) / 2 ≤ ‖1 - x‖ := by
      have h := norm_sub_norm_le (1 : ℂ) x
      rw [norm_one] at h
      linarith
    have h1z : (1 : ℝ) / 2 ≤ ‖1 - z ^ 2‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (z ^ 2)
      rw [norm_one] at h
      linarith
    rw [norm_mul, norm_pow]
    nlinarith [norm_nonneg (1 - x), norm_nonneg (1 - z ^ 2)]
  have hx1 : ‖x‖ ≤ 1 := by linarith
  have hz1 : ‖z‖ ≤ 1 := by linarith
  have hnum_le :
      ‖x ^ 2 * (-1 + 4 * z - 2 * z ^ 2 - z ^ 4) +
        x * z ^ 2 * (-2 + 2 * z - 2 * x ^ 2 + 2 * x ^ 2 * z)‖ ≤
        8 * ‖x‖ ^ 2 + 8 * (‖x‖ * ‖z‖ ^ 2) := by
    have hA : ‖-1 + 4 * z - 2 * z ^ 2 - z ^ 4‖ ≤ 8 := by
      have hz2n : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      have hz4n : ‖z‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
      calc ‖-1 + 4 * z - 2 * z ^ 2 - z ^ 4‖
          ≤ ‖(-1 : ℂ) + 4 * z - 2 * z ^ 2‖ + ‖z ^ 4‖ := norm_sub_le _ _
        _ ≤ (‖(-1 : ℂ) + 4 * z‖ + ‖2 * z ^ 2‖) + ‖z‖ ^ 4 := by
            rw [norm_pow]
            gcongr
            exact norm_sub_le _ _
        _ ≤ ((‖(-1 : ℂ)‖ + ‖4 * z‖) + ‖(2 : ℂ)‖ * ‖z‖ ^ 2) + ‖z‖ ^ 4 := by
            rw [norm_mul, norm_pow]
            gcongr
            exact norm_add_le _ _
        _ ≤ ((1 + 4 * 1) + 2 * 1) + 1 := by
            rw [norm_neg, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]
            gcongr
        _ = 8 := by norm_num
    have hB : ‖-2 + 2 * z - 2 * x ^ 2 + 2 * x ^ 2 * z‖ ≤ 8 := by
      have h1 : ‖(-2 : ℂ)‖ = 2 := by norm_num
      have h2 : ‖2 * z‖ ≤ 2 := by rw [norm_mul, Complex.norm_ofNat]; linarith
      have h3 : ‖2 * x ^ 2‖ ≤ 2 := by
        rw [norm_mul, Complex.norm_ofNat, norm_pow]
        nlinarith [norm_nonneg x]
      have h4 : ‖2 * x ^ 2 * z‖ ≤ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
        nlinarith [norm_nonneg x, norm_nonneg z]
      have s1 : ‖(-2 : ℂ) + 2 * z‖ ≤ 4 := (norm_add_le _ _).trans (by linarith)
      have s2 : ‖(-2 : ℂ) + 2 * z - 2 * x ^ 2‖ ≤ 6 := (norm_sub_le _ _).trans (by linarith)
      exact (norm_add_le _ _).trans (by linarith)
    calc ‖x ^ 2 * (-1 + 4 * z - 2 * z ^ 2 - z ^ 4) +
            x * z ^ 2 * (-2 + 2 * z - 2 * x ^ 2 + 2 * x ^ 2 * z)‖
        ≤ ‖x ^ 2 * (-1 + 4 * z - 2 * z ^ 2 - z ^ 4)‖ +
            ‖x * z ^ 2 * (-2 + 2 * z - 2 * x ^ 2 + 2 * x ^ 2 * z)‖ := norm_add_le _ _
      _ = ‖x‖ ^ 2 * ‖-1 + 4 * z - 2 * z ^ 2 - z ^ 4‖ +
            ‖x‖ * ‖z‖ ^ 2 * ‖-2 + 2 * z - 2 * x ^ 2 + 2 * x ^ 2 * z‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      _ ≤ ‖x‖ ^ 2 * 8 + ‖x‖ * ‖z‖ ^ 2 * 8 := by gcongr
      _ = 8 * ‖x‖ ^ 2 + 8 * (‖x‖ * ‖z‖ ^ 2) := by ring
  have hpow_le : ‖x‖ ^ 2 + ‖x‖ * ‖z‖ ^ 2 ≤ 2 * (p : ℝ) ^ (-(5 : ℝ) / 4) := by
    have hx_p : ‖x‖ ^ 2 ≤ (p : ℝ) ^ (-(5 : ℝ) / 4) := by
      rw [norm_prime_cpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le]
      apply Real.rpow_le_rpow_of_exponent_le hp_one_le
      simp only [neg_re, add_re, one_re, Nat.cast_ofNat]
      linarith [hwre]
    have hxz_p : ‖x‖ * ‖z‖ ^ 2 ≤ (p : ℝ) ^ (-(5 : ℝ) / 4) := by
      rw [norm_prime_cpow, norm_prime_cpow, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
      apply Real.rpow_le_rpow_of_exponent_le hp_one_le
      simp only [neg_re, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
        Nat.cast_ofNat]
      linarith [hwre]
    linarith
  rw [Hfac_sub_one_eq p w (Hfac_denom_ne_zero p hw)]
  dsimp only
  rw [norm_div]
  calc ‖x ^ 2 * (-1 + 4 * z - 2 * z ^ 2 - z ^ 4) +
          x * z ^ 2 * (-2 + 2 * z - 2 * x ^ 2 + 2 * x ^ 2 * z)‖ /
          ‖(1 - x) ^ 2 * (1 - z ^ 2)‖
      ≤ (8 * ‖x‖ ^ 2 + 8 * (‖x‖ * ‖z‖ ^ 2)) / (1 / 8) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hd_norm
    _ = 64 * (‖x‖ ^ 2 + ‖x‖ * ‖z‖ ^ 2) := by ring
    _ ≤ 64 * (2 * (p : ℝ) ^ (-(5 : ℝ) / 4)) := by gcongr
    _ = 128 * (p : ℝ) ^ (-(5 : ℝ) / 4) := by ring

private lemma Hfac_sub_one_half {p : Nat.Primes} (hp : 256 ≤ (p : ℕ)) {w : ℂ} (hw : w ∈ domD) :
    ‖Hfac p w - 1‖ ≤ 1 / 2 := by
  have hp_real : (256 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hp
  have h1 := Hfac_sub_one_norm_le hp hw
  have h2 : (p : ℝ) ^ (-(5 : ℝ) / 4) ≤ (256 : ℝ) ^ (-(5 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp_real (by norm_num)
  have h3 : (256 : ℝ) ^ (-(5 : ℝ) / 4) = 1 / 1024 := by
    rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num,
      ← Real.rpow_natCast 4 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

private lemma Hfac_mem_slitPlane {p : Nat.Primes} (hp : 256 ≤ (p : ℕ)) {w : ℂ} (hw : w ∈ domD) :
    Hfac p w ∈ Complex.slitPlane := by
  have h := Hfac_sub_one_half hp hw
  have hlt : ‖Hfac p w - 1‖ < 1 := lt_of_le_of_lt h (by norm_num)
  simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one hlt

private lemma norm_log_Hfac_le {p : Nat.Primes} (hp : 256 ≤ (p : ℕ)) {w : ℂ} (hw : w ∈ domD) :
    ‖Complex.log (Hfac p w)‖ ≤ 192 * (p : ℝ) ^ (-(5 : ℝ) / 4) := by
  have hhalf := Hfac_sub_one_half hp hw
  have hle := Hfac_sub_one_norm_le hp hw
  have hlog := Complex.norm_log_one_add_half_le_self hhalf
  rw [add_sub_cancel] at hlog
  linarith

private lemma summable_prime_tail :
    Summable (fun p : (smallPrimesᶜ : Set Nat.Primes) => (192 : ℝ) * (p.1 : ℝ) ^ (-(5 : ℝ) / 4)) := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hinj : Function.Injective (fun p : (smallPrimesᶜ : Set Nat.Primes) => (p.1 : ℕ)) :=
    fun a b h => Subtype.ext (Subtype.ext h)
  have hs' : Summable (fun p : (smallPrimesᶜ : Set Nat.Primes) => (p.1 : ℝ) ^ (-(5 : ℝ) / 4)) := by
    refine (hs.comp_injective hinj).congr fun p => ?_
    let q : ℕ := p.1
    change ((q : ℝ) ^ ((5 : ℝ) / 4))⁻¹ = (q : ℝ) ^ (-(5 : ℝ) / 4)
    rw [← Real.rpow_neg (Nat.cast_nonneg q)]
    congr 1; ring
  exact hs'.mul_left 192

private lemma Hfac_differentiableAt (p : Nat.Primes) {w : ℂ} (hw : w ∈ domD) :
    DifferentiableAt ℂ (Hfac p) w := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (p : ℂ) ^ (-(1 + z))) w :=
    ((differentiableAt_const 1).add differentiableAt_id).neg.const_cpow (Or.inl hp)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (p : ℂ) ^ (-(1 + 2 * z))) w :=
    ((differentiableAt_const 1).add ((differentiableAt_const 2).mul differentiableAt_id)).neg.const_cpow
      (Or.inl hp)
  have h3 : DifferentiableAt ℂ (fun z : ℂ => (p : ℂ) ^ (-(2 + 3 * z))) w :=
    ((differentiableAt_const 2).add ((differentiableAt_const 3).mul differentiableAt_id)).neg.const_cpow
      (Or.inl hp)
  have h4 : DifferentiableAt ℂ (fun z : ℂ => (p : ℂ) ^ (-(2 + 4 * z))) w :=
    ((differentiableAt_const 2).add ((differentiableAt_const 4).mul differentiableAt_id)).neg.const_cpow
      (Or.inl hp)
  unfold Hfac
  refine DifferentiableAt.div ?_ ?_ (Hfac_denom_ne_zero p hw)
  · refine (((((differentiableAt_const 1).sub ((differentiableAt_const 2).mul h1)).add h2).mul
      ((differentiableAt_const 1).sub h2)).mul
      (((differentiableAt_const 1).sub h3).pow 2))
  · exact (((differentiableAt_const 1).sub h1).pow 2).mul ((differentiableAt_const 1).sub h4)

private lemma H_analyticOn_domD : AnalyticOnNhd ℂ H domD := by
  have hD_open : IsOpen domD := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hD_open
  have h_small : DifferentiableOn ℂ (fun w => ∏ p : smallPrimes, Hfac p.1 w) domD := by
    intro w hw
    exact (DifferentiableAt.fun_finsetProd fun p _ =>
      Hfac_differentiableAt p.1 hw).differentiableWithinAt
  have h_sum_diff : DifferentiableOn ℂ
      (fun w => ∑' p : (smallPrimesᶜ : Set Nat.Primes), Complex.log (Hfac p.1 w)) domD := by
    refine SummableLocallyUniformlyOn.differentiableOn hD_open ?_ ?_
    · refine SummableLocallyUniformlyOn_of_locally_bounded hD_open fun K hK _ => ?_
      refine ⟨fun p => 192 * (p.1 : ℝ) ^ (-(5 : ℝ) / 4), summable_prime_tail, ?_⟩
      intro p w hwK
      have hp : 256 ≤ (p.1 : ℕ) := by
        have hnot : ¬ (p.1 : ℕ) < 256 := p.2
        exact le_of_not_gt hnot
      exact norm_log_Hfac_le hp (hK hwK)
    · intro p w hw
      have hp : 256 ≤ (p.1 : ℕ) := by
        have hnot : ¬ (p.1 : ℕ) < 256 := p.2
        exact le_of_not_gt hnot
      exact ((Hfac_differentiableAt p.1 hw).clog (Hfac_mem_slitPlane hp hw))
  exact h_small.mul (h_sum_diff.cexp)

private lemma H_ne_zero_neg_one_third : H (-(1 : ℂ) / 3) ≠ 0 := by
  have hw : -(1 : ℂ) / 3 ∈ domD := by
    change -(7 : ℝ) / 20 < (-(1 : ℂ) / 3).re
    have hre : (-(1 : ℂ) / 3).re = -1 / 3 := by norm_num [div_re]
    linarith
  have h_fac_ne : ∀ p : Nat.Primes, Hfac p (-(1 : ℂ) / 3) ≠ 0 := by
    intro p
    let q : ℕ := p.1
    set t : ℝ := (q : ℝ) ^ (-(1 : ℝ) / 3)
    have hp1 : (1 : ℝ) < q := Nat.one_lt_cast.mpr p.prop.one_lt
    have hp_pos : (0 : ℝ) < q := by linarith
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hp_pos _
    have ht_lt : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
    have hqC : (q : ℂ) = ((q : ℝ) : ℂ) := (Complex.ofReal_natCast q).symm
    have hpow1 : (q : ℂ) ^ (-(1 + (-(1 : ℂ) / 3))) = ((t ^ 2 : ℝ) : ℂ) := by
      have hexp : -(1 + (-(1 : ℂ) / 3)) = (((-(2 : ℝ) / 3 : ℝ)) : ℂ) := by push_cast; ring
      rw [hexp, hqC, ← Complex.ofReal_cpow hp_pos.le]
      congr 1
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul hp_pos.le]
      congr 1; ring
    have hpow2 : (q : ℂ) ^ (-(1 + 2 * (-(1 : ℂ) / 3))) = (t : ℂ) := by
      have hexp : -(1 + 2 * (-(1 : ℂ) / 3)) = (((-(1 : ℝ) / 3 : ℝ)) : ℂ) := by push_cast; ring
      rw [hexp, hqC, ← Complex.ofReal_cpow hp_pos.le]
    have hpow3 : (q : ℂ) ^ (-(2 + 3 * (-(1 : ℂ) / 3))) = ((t ^ 3 : ℝ) : ℂ) := by
      have hexp : -(2 + 3 * (-(1 : ℂ) / 3)) = ((-1 : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, hqC, ← Complex.ofReal_cpow hp_pos.le]
      congr 1
      rw [← Real.rpow_natCast t 3, ← Real.rpow_mul hp_pos.le]
      congr 1; ring
    unfold Hfac
    refine div_ne_zero ?_ (Hfac_denom_ne_zero p hw)
    change ((1 - 2 * (q : ℂ) ^ (-(1 + (-(1 : ℂ) / 3))) + (q : ℂ) ^ (-(1 + 2 * (-(1 : ℂ) / 3)))) *
      (1 - (q : ℂ) ^ (-(1 + 2 * (-(1 : ℂ) / 3)))) *
      (1 - (q : ℂ) ^ (-(2 + 3 * (-(1 : ℂ) / 3)))) ^ 2) ≠ 0
    rw [hpow1, hpow2, hpow3]
    norm_cast
    have hA : (1 - 2 * t ^ 2 + t) ≠ 0 := by
      have : 1 - 2 * t ^ 2 + t = (1 - t) * (1 + 2 * t) := by ring
      rw [this]
      exact mul_ne_zero (by linarith) (by linarith)
    have hB : 1 - t ≠ 0 := by linarith
    have hC : (1 - t ^ 3) ^ 2 ≠ 0 := by
      have ht3 : t ^ 3 < 1 := pow_lt_one₀ ht_pos.le ht_lt (by norm_num)
      exact pow_ne_zero 2 (by linarith)
    exact mul_ne_zero (mul_ne_zero hA hB) hC
  unfold H
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [Finset.prod_ne_zero_iff]
  intro p _
  exact h_fac_ne p.1

private lemma hasProd_H_of_dom {w : ℂ} (hw : w ∈ domD) :
    HasProd (fun p : Nat.Primes => Hfac p w) (H w) := by
  have hsum_tail : Summable (fun p : (smallPrimesᶜ : Set Nat.Primes) => Complex.log (Hfac p.1 w)) := by
    refine Summable.of_norm_bounded (summable_prime_tail) fun p => ?_
    have hp : 256 ≤ (p.1 : ℕ) := by
      have hnot : ¬ (p.1 : ℕ) < 256 := p.2
      exact le_of_not_gt hnot
    exact norm_log_Hfac_le hp hw
  have hprod_tail : HasProd (fun p : (smallPrimesᶜ : Set Nat.Primes) => Hfac p.1 w)
      (Complex.exp (∑' p : (smallPrimesᶜ : Set Nat.Primes), Complex.log (Hfac p.1 w))) := by
    have h := hsum_tail.hasSum.cexp
    refine h.congr_fun fun p => ?_
    have hp : 256 ≤ (p.1 : ℕ) := by
      have hnot : ¬ (p.1 : ℕ) < 256 := p.2
      exact le_of_not_gt hnot
    have hmem := Hfac_mem_slitPlane hp hw
    have hne : Hfac p.1 w ≠ 0 := Complex.slitPlane_ne_zero hmem
    exact (Complex.exp_log hne).symm
  have hprod_small : HasProd (fun p : smallPrimes => Hfac p.1 w) (∏ p : smallPrimes, Hfac p.1 w) :=
    hasProd_fintype (fun p : smallPrimes => Hfac p.1 w)
  exact hprod_small.mul_compl hprod_tail

private lemma zeta1_analytic : AnalyticOnNhd ℂ zeta1 Set.univ := by
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_univ
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) Filter.univ_mem]
  refine ⟨?_, ?_⟩
  · intro s hs
    have hs1 : s ≠ 1 := by simpa using hs.2
    have hdiff : DifferentiableAt ℂ (fun z : ℂ => (z - 1) * riemannZeta z) s :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs1)
    have heq : zeta1 =ᶠ[𝓝 s] fun z : ℂ => (z - 1) * riemannZeta z := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
      exact Function.update_of_ne hz 1 _
    exact (hdiff.congr_of_eventuallyEq heq).differentiableWithinAt
  · exact continuousAt_update_same.mpr riemannZeta_residue_one

private lemma exp_logZeta_eq {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (OMA.S_mo_307789.logZeta s) = riemannZeta s := by
  have h := EulerProduct.exp_tsum_primes_log_eq_tsum (summable_riemannZetaSummand hs)
  rw [tsum_riemannZetaSummand hs] at h
  simpa only [OMA.S_mo_307789.logZeta, riemannZetaSummandHom, MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk] using h

private lemma V_zero_zero_eq {w : ℂ} (hw : 0 < w.re) :
    OMA.S_mo_307789.V w w 0 0 =
      (riemannZeta (1 + w))⁻¹ ^ 2 * riemannZeta (1 + 2 * w) := by
  have hw1 : 1 < (1 + w).re := by simp only [add_re, one_re]; linarith
  have hw2 : 1 < (1 + 2 * w).re := by
    simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  have h1 : OMA.S_mo_307789.zetaPow (1 + w) (-Complex.exp 0) = (riemannZeta (1 + w))⁻¹ := by
    simp only [OMA.S_mo_307789.zetaPow, Complex.exp_zero, neg_one_mul, Complex.exp_neg,
      exp_logZeta_eq hw1]
  have h2 : OMA.S_mo_307789.zetaPow (1 + 2 * w) (Complex.exp (0 + 0)) = riemannZeta (1 + 2 * w) := by
    simp only [OMA.S_mo_307789.zetaPow, add_zero, Complex.exp_zero, one_mul, exp_logZeta_eq hw2]
  unfold OMA.S_mo_307789.V
  rw [show 1 + w + w = 1 + 2 * w by ring, h1, h2]
  ring

private lemma hasProd_one_sub_zeta {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => 1 - (p : ℂ) ^ (-s)) (riemannZeta s)⁻¹ := by
  have hz := (riemannZeta_eulerProduct_hasProd hs).inv₀ (riemannZeta_ne_zero_of_one_le_re hs.le)
  simpa only [inv_inv] using hz

private lemma hasProd_U_of_two_lt {w : ℂ} (hw : 2 < w.re) :
    HasProd (fun p : Nat.Primes =>
      1 - 2 * (p : ℂ) ^ (-(1 + w)) + (p : ℂ) ^ (-(1 + 2 * w))) (OMA.S_mo_307789.U w w 0 0) := by
  let err (p : Nat.Primes) : ℂ := -2 * (p : ℂ) ^ (-(1 + w)) + (p : ℂ) ^ (-(1 + 2 * w))
  have h_sum_rpow : Summable (fun p : Nat.Primes => 3 * (p : ℝ) ^ (-(3 : ℝ))) := by
    have hs : Summable (fun n : ℕ => ((n : ℝ) ^ (3 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hs' : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-(3 : ℝ))) := by
      refine (hs.comp_injective Subtype.coe_injective).congr fun p => ?_
      rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _)]
    exact hs'.mul_left 3
  have h_err_sum : Summable err := by
    refine Summable.of_norm_bounded h_sum_rpow fun p => ?_
    have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.one_lt.le
    have hr1 : (-(1 + w)).re ≤ -3 := by simp only [neg_re, add_re, one_re]; linarith
    have hr2 : (-(1 + 2 * w)).re ≤ -3 := by
      simp only [neg_re, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
      linarith
    have hb1 : (p : ℝ) ^ (-(1 + w)).re ≤ (p : ℝ) ^ (-(3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp1 hr1
    have hb2 : (p : ℝ) ^ (-(1 + 2 * w)).re ≤ (p : ℝ) ^ (-(3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp1 hr2
    calc ‖err p‖
        ≤ ‖-2 * (p : ℂ) ^ (-(1 + w))‖ + ‖(p : ℂ) ^ (-(1 + 2 * w))‖ := norm_add_le _ _
      _ = 2 * (p : ℝ) ^ (-(1 + w)).re + (p : ℝ) ^ (-(1 + 2 * w)).re := by
          rw [norm_mul, norm_neg, Complex.norm_ofNat, norm_prime_cpow, norm_prime_cpow]
      _ ≤ 2 * (p : ℝ) ^ (-(3 : ℝ)) + (p : ℝ) ^ (-(3 : ℝ)) := by gcongr
      _ = 3 * (p : ℝ) ^ (-(3 : ℝ)) := by ring
  have h_err_lt : ∀ p : Nat.Primes, ‖err p‖ < 1 := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    have h1 : ‖(p : ℂ) ^ (-(1 + w))‖ ≤ 1 / 8 := by
      rw [norm_prime_cpow]
      calc (p : ℝ) ^ (-(1 + w)).re
          ≤ (p : ℝ) ^ (-(3 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [neg_re, add_re, one_re]; linarith)
        _ ≤ (2 : ℝ) ^ (-(3 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
        _ = 1 / 8 := by norm_num
    have h2 : ‖(p : ℂ) ^ (-(1 + 2 * w))‖ ≤ 1 / 32 := by
      rw [norm_prime_cpow]
      calc (p : ℝ) ^ (-(1 + 2 * w)).re
          ≤ (p : ℝ) ^ (-(5 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith)
              (by simp only [neg_re, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith)
        _ ≤ (2 : ℝ) ^ (-(5 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
        _ = 1 / 32 := by norm_num
    calc ‖err p‖
        ≤ 2 * ‖(p : ℂ) ^ (-(1 + w))‖ + ‖(p : ℂ) ^ (-(1 + 2 * w))‖ := by
          calc ‖err p‖ ≤ ‖-2 * (p : ℂ) ^ (-(1 + w))‖ + ‖(p : ℂ) ^ (-(1 + 2 * w))‖ := norm_add_le _ _
            _ = 2 * ‖(p : ℂ) ^ (-(1 + w))‖ + ‖(p : ℂ) ^ (-(1 + 2 * w))‖ := by
              rw [norm_mul, norm_neg, Complex.norm_ofNat]
      _ ≤ 2 * (1 / 8) + 1 / 32 := by gcongr
      _ < 1 := by norm_num
  have h_log_sum : Summable (fun p : Nat.Primes => Complex.log (1 + err p)) := by
    have h := h_err_sum.neg.clog_one_sub
    simpa only [sub_neg_eq_add] using h
  have h_prod : HasProd (fun p : Nat.Primes => 1 + err p)
      (Complex.exp (∑' p : Nat.Primes, Complex.log (1 + err p))) := by
    refine h_log_sum.hasSum.cexp.congr_fun fun p => ?_
    have hne : 1 + err p ≠ 0 := by
      intro hz
      have hlt := h_err_lt p
      have heq : err p = -1 := by linear_combination hz
      rw [heq, norm_neg, norm_one] at hlt
      exact lt_irrefl _ hlt
    exact (Complex.exp_log hne).symm
  have h_eq_fun : (fun p : Nat.Primes => 1 + err p) =
      (fun p : Nat.Primes => 1 - 2 * (p : ℂ) ^ (-(1 + w)) + (p : ℂ) ^ (-(1 + 2 * w))) := by
    ext p; dsimp only [err]; ring
  have h_U_fun : (fun p : Nat.Primes =>
      1 - Complex.exp 0 / (p : ℂ) ^ (1 + w) - Complex.exp 0 / (p : ℂ) ^ (1 + w) +
        Complex.exp (0 + 0) / (p : ℂ) ^ (1 + w + w)) =
      (fun p : Nat.Primes => 1 - 2 * (p : ℂ) ^ (-(1 + w)) + (p : ℂ) ^ (-(1 + 2 * w))) := by
    ext p
    simp only [Complex.exp_zero, add_zero, one_div, Complex.cpow_neg]
    rw [show 1 + w + w = 1 + 2 * w by ring]
    ring
  rw [h_eq_fun] at h_prod
  unfold OMA.S_mo_307789.U
  rw [h_U_fun]
  exact h_prod.multipliable.hasProd

/-- Refutes the holomorphic extension claim from MathOverflow 307789. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307789.main) := by
  intro hmain
  rcases hmain with ⟨F, hF_diff, hF_eq⟩
  let f : ℂ → ℂ := fun w => F (w, w, 0, 0)
  have h_dom_sub : domD ⊆ {w : ℂ | -(1 : ℝ) / 2 < w.re} := fun w hw => by
    change -(1 : ℝ) / 2 < w.re
    have : -(7 : ℝ) / 20 < w.re := hw
    linarith
  have hf_diff : DifferentiableOn ℂ f domD := by
    let g : ℂ → ℂ × ℂ × ℂ × ℂ := fun w => (w, w, 0, 0)
    have hg_diff : Differentiable ℂ g :=
      differentiable_id.prodMk (differentiable_id.prodMk ((differentiable_const 0).prodMk (differentiable_const 0)))
    exact hF_diff.comp hg_diff.differentiableOn fun w hw => ⟨h_dom_sub hw, h_dom_sub hw⟩
  have hD_open : IsOpen domD := isOpen_lt continuous_const Complex.continuous_re
  have hD_conn : IsPreconnected domD := (_root_.convex_halfSpace_re_gt _).isPreconnected
  have hf_ana : AnalyticOnNhd ℂ f domD := hf_diff.analyticOnNhd hD_open
  let Phi1 : ℂ → ℂ := fun w =>
    (2 + 3 * w - 1) ^ 2 * zeta1 (2 + 4 * w) * f w
  let Phi2 : ℂ → ℂ := fun w =>
    (2 + 4 * w - 1) * zeta1 (2 + 3 * w) ^ 2 * H w
  have hPhi1_ana : AnalyticOnNhd ℂ Phi1 domD := by
    have hp1 : AnalyticOnNhd ℂ (fun w : ℂ => (2 + 3 * w - 1) ^ 2) domD :=
      DifferentiableOn.analyticOnNhd (by fun_prop) hD_open
    have hz4 : AnalyticOnNhd ℂ (fun w : ℂ => zeta1 (2 + 4 * w)) domD :=
      zeta1_analytic.comp (DifferentiableOn.analyticOnNhd (by fun_prop) hD_open) fun _ _ => Set.mem_univ _
    exact (hp1.mul hz4).mul hf_ana
  have hPhi2_ana : AnalyticOnNhd ℂ Phi2 domD := by
    have hp2 : AnalyticOnNhd ℂ (fun w : ℂ => 2 + 4 * w - 1) domD :=
      DifferentiableOn.analyticOnNhd (by fun_prop) hD_open
    have hz3 : AnalyticOnNhd ℂ (fun w : ℂ => zeta1 (2 + 3 * w) ^ 2) domD :=
      (zeta1_analytic.comp (DifferentiableOn.analyticOnNhd (by fun_prop) hD_open)
        fun _ _ => Set.mem_univ _).pow 2
    exact (hp2.mul hz3).mul H_analyticOn_domD
  have h_eq_tail : ∀ w : ℂ, 2 < w.re → Phi1 w = Phi2 w := by
    intro w hw2
    have hw0 : 0 < w.re := by linarith
    have hwD : w ∈ domD := by change -(7 : ℝ) / 20 < w.re; linarith
    have hw1 : 1 < (1 + w).re := by simp only [add_re, one_re]; linarith
    have hw12 : 1 < (1 + 2 * w).re := by
      simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith
    have hw23 : 1 < (2 + 3 * w).re := by
      simp only [add_re, re_ofNat, mul_re, im_ofNat, zero_mul, sub_zero]; linarith
    have hw24 : 1 < (2 + 4 * w).re := by
      simp only [add_re, re_ofNat, mul_re, im_ofNat, zero_mul, sub_zero]; linarith
    have hz1_ne : riemannZeta (1 + w) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw1.le
    have hz12_ne : riemannZeta (1 + 2 * w) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw12.le
    have hz23_ne : riemannZeta (2 + 3 * w) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw23.le
    have hz24_ne : riemannZeta (2 + 4 * w) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw24.le
    have hL :=
      ((hasProd_U_of_two_lt hw2).mul (hasProd_one_sub_zeta hw12)).mul
        ((hasProd_one_sub_zeta hw23).mul (hasProd_one_sub_zeta hw23))
    have hR :=
      ((hasProd_H_of_dom hwD).mul ((hasProd_one_sub_zeta hw1).mul (hasProd_one_sub_zeta hw1))).mul
        (hasProd_one_sub_zeta hw24)
    have hfun : (fun p : Nat.Primes =>
        (1 - 2 * (p : ℂ) ^ (-(1 + w)) + (p : ℂ) ^ (-(1 + 2 * w))) *
          (1 - (p : ℂ) ^ (-(1 + 2 * w))) *
          ((1 - (p : ℂ) ^ (-(2 + 3 * w))) * (1 - (p : ℂ) ^ (-(2 + 3 * w))))) =
        (fun p : Nat.Primes =>
          Hfac p w * ((1 - (p : ℂ) ^ (-(1 + w))) * (1 - (p : ℂ) ^ (-(1 + w)))) *
            (1 - (p : ℂ) ^ (-(2 + 4 * w)))) := by
      ext p
      have hd := Hfac_denom_ne_zero p hwD
      rw [← sq (1 - (p : ℂ) ^ (-(2 + 3 * w))), ← sq (1 - (p : ℂ) ^ (-(1 + w))),
        mul_assoc (Hfac p w)]
      unfold Hfac
      rw [div_mul_cancel₀ _ hd]
    rw [hfun] at hL
    have hlim := hL.unique hR
    have hfval : f w = OMA.S_mo_307789.U w w 0 0 / OMA.S_mo_307789.V w w 0 0 := hF_eq w w 0 0 hw0 hw0
    have hVval := V_zero_zero_eq hw0
    have h23_ne1 : 2 + 3 * w ≠ 1 := fun h => by
      have := congr_arg Complex.re h
      rw [one_re] at this
      linarith
    have h24_ne1 : 2 + 4 * w ≠ 1 := fun h => by
      have := congr_arg Complex.re h
      rw [one_re] at this
      linarith
    dsimp only [Phi1, Phi2, zeta1]
    rw [Function.update_of_ne h24_ne1, Function.update_of_ne h23_ne1, hfval, hVval]
    have h_scaled := congr_arg
      (· * (riemannZeta (1 + w) ^ 2 * riemannZeta (2 + 3 * w) ^ 2 * riemannZeta (2 + 4 * w))) hlim
    have hz1_sq : (riemannZeta (1 + w))⁻¹ ^ 2 * riemannZeta (1 + w) ^ 2 = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hz1_ne)]
    have hz23_sq : (riemannZeta (2 + 3 * w))⁻¹ ^ 2 * riemannZeta (2 + 3 * w) ^ 2 = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hz23_ne)]
    have hz24_inv : (riemannZeta (2 + 4 * w))⁻¹ * riemannZeta (2 + 4 * w) = 1 :=
      inv_mul_cancel₀ hz24_ne
    have h_mid :
        OMA.S_mo_307789.U w w 0 0 / ((riemannZeta (1 + w))⁻¹ ^ 2 * riemannZeta (1 + 2 * w)) *
          riemannZeta (2 + 4 * w) = riemannZeta (2 + 3 * w) ^ 2 * H w := by
      rw [div_eq_mul_inv, mul_inv, inv_pow, inv_inv]
      calc OMA.S_mo_307789.U w w 0 0 * (riemannZeta (1 + w) ^ 2 * (riemannZeta (1 + 2 * w))⁻¹) *
            riemannZeta (2 + 4 * w)
          = OMA.S_mo_307789.U w w 0 0 * (riemannZeta (1 + 2 * w))⁻¹ *
              (((riemannZeta (2 + 3 * w))⁻¹ * (riemannZeta (2 + 3 * w))⁻¹) *
                riemannZeta (2 + 3 * w) ^ 2) *
              (riemannZeta (1 + w) ^ 2 * riemannZeta (2 + 4 * w)) := by
            rw [← sq (riemannZeta (2 + 3 * w))⁻¹, hz23_sq]; ring
        _ = (OMA.S_mo_307789.U w w 0 0 * (riemannZeta (1 + 2 * w))⁻¹ *
              ((riemannZeta (2 + 3 * w))⁻¹ * (riemannZeta (2 + 3 * w))⁻¹)) *
              (riemannZeta (1 + w) ^ 2 * riemannZeta (2 + 3 * w) ^ 2 * riemannZeta (2 + 4 * w)) := by
            ring
        _ = (H w * ((riemannZeta (1 + w))⁻¹ * (riemannZeta (1 + w))⁻¹) * (riemannZeta (2 + 4 * w))⁻¹) *
              (riemannZeta (1 + w) ^ 2 * riemannZeta (2 + 3 * w) ^ 2 * riemannZeta (2 + 4 * w)) := h_scaled
        _ = H w * (((riemannZeta (1 + w))⁻¹ * (riemannZeta (1 + w))⁻¹) * riemannZeta (1 + w) ^ 2) *
              ((riemannZeta (2 + 4 * w))⁻¹ * riemannZeta (2 + 4 * w)) *
              riemannZeta (2 + 3 * w) ^ 2 := by ring
        _ = riemannZeta (2 + 3 * w) ^ 2 * H w := by
            rw [← sq (riemannZeta (1 + w))⁻¹, hz1_sq, hz24_inv]; ring
    calc (2 + 3 * w - 1) ^ 2 * ((2 + 4 * w - 1) * riemannZeta (2 + 4 * w)) *
          (OMA.S_mo_307789.U w w 0 0 / ((riemannZeta (1 + w))⁻¹ ^ 2 * riemannZeta (1 + 2 * w)))
        = (2 + 3 * w - 1) ^ 2 * (2 + 4 * w - 1) *
            (OMA.S_mo_307789.U w w 0 0 / ((riemannZeta (1 + w))⁻¹ ^ 2 * riemannZeta (1 + 2 * w)) *
              riemannZeta (2 + 4 * w)) := by ring
      _ = (2 + 3 * w - 1) ^ 2 * (2 + 4 * w - 1) * (riemannZeta (2 + 3 * w) ^ 2 * H w) := by
          rw [h_mid]
      _ = (2 + 4 * w - 1) * ((2 + 3 * w - 1) * riemannZeta (2 + 3 * w)) ^ 2 * H w := by ring
  have h_open2 : IsOpen {w : ℂ | 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h_nhds3 : {w : ℂ | 2 < w.re} ∈ 𝓝 (3 : ℂ) :=
    h_open2.mem_nhds (by change (2 : ℝ) < (3 : ℂ).re; norm_num)
  have h3D : (3 : ℂ) ∈ domD := by change -(7 : ℝ) / 20 < (3 : ℂ).re; norm_num
  have hev : Phi1 =ᶠ[𝓝 (3 : ℂ)] Phi2 := Filter.eventually_of_mem h_nhds3 h_eq_tail
  have h_id := hPhi1_ana.eqOn_of_preconnected_of_eventuallyEq hPhi2_ana hD_conn h3D hev
  have hm13D : -(1 : ℂ) / 3 ∈ domD := by
    change -(7 : ℝ) / 20 < (-(1 : ℂ) / 3).re
    have hre : (-(1 : ℂ) / 3).re = -1 / 3 := by norm_num [div_re]
    linarith
  have h_at := h_id hm13D
  have hPhi1_zero : Phi1 (-(1 : ℂ) / 3) = 0 := by
    dsimp only [Phi1]
    have h0 : 2 + 3 * (-(1 : ℂ) / 3) - 1 = 0 := by ring
    rw [h0]
    ring
  have hPhi2_ne : Phi2 (-(1 : ℂ) / 3) ≠ 0 := by
    dsimp only [Phi2, zeta1]
    rw [show 2 + 3 * (-(1 : ℂ) / 3) = (1 : ℂ) by ring, Function.update_self]
    refine mul_ne_zero (mul_ne_zero ?_ (by norm_num)) H_ne_zero_neg_one_third
    intro h
    have hre : (2 + 4 * (-(1 : ℂ) / 3) - 1).re = -1 / 3 := by norm_num [div_re]
    rw [h, Complex.zero_re] at hre
    norm_num at hre
  exact hPhi2_ne (h_at.symm.trans hPhi1_zero)
