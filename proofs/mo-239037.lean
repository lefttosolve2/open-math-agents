import OMAStatements.S_mo_239037

namespace OMA.P_mo_239037

open Complex Real UpperHalfPlane EisensteinSeries ModularForm ModularGroup OMA.S_mo_239037

open scoped ArithmeticFunction.sigma

private noncomputable def LTx (x : ℝ) (k : ℕ) : ℂ :=
  (k : ℂ) * Complex.exp (-(x : ℂ) * k) / (1 - Complex.exp (-(x : ℂ) * k))

private noncomputable def LS (x : ℝ) : ℂ :=
  ∑' k : ℕ+, LTx x k

private lemma enl {x : ℝ} (hx : 0 < x) :
    ‖Complex.exp (-(x : ℂ))‖ < 1 := by
  rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  exact Real.exp_lt_one_iff.mpr (by linarith)

private lemma snP {f : ℕ → ℂ} (hp : Summable fun k : ℕ+ => f k) :
    Summable f := by
  rw [← summable_nat_add_iff 1]
  exact (summable_pnat_iff_summable_succ (f := f)).mp hp

private lemma sLS {x : ℝ} (hx : 0 < x) :
    Summable fun k : ℕ+ => LTx x k := by
  have hr : ‖Complex.exp (-(x : ℂ))‖ < 1 := enl hx
  have h_num : Summable fun k : ℕ+ => (k : ℂ) * Complex.exp (-(x : ℂ)) ^ (k : ℕ) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable.comp_injective PNat.coe_injective
  have h_bd : ∀ k : ℕ+, ‖(k : ℂ) * Complex.exp (-(x : ℂ) * k) /
      (1 - Complex.exp (-(x : ℂ) * k))‖ ≤
      (1 - Real.exp (-x))⁻¹ * ‖(k : ℂ) * Complex.exp (-(x : ℂ)) ^ (k : ℕ)‖ := by
    intro k
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast k.pos
    have h_exp_le : Real.exp (-x * k) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h_pos_den : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have h_den : 1 - Real.exp (-x) ≤ ‖1 - Complex.exp (-(x : ℂ) * k)‖ := by
      have h1 : ‖Complex.exp (-(x : ℂ) * k)‖ = Real.exp (-x * k) := by
        rw [show -(x : ℂ) * (k : ℂ) = (((-x * (k : ℝ)) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_ofReal]
      calc
        1 - Real.exp (-x) ≤ 1 - Real.exp (-x * k) := by linarith
        _ = ‖(1 : ℂ)‖ - ‖Complex.exp (-(x : ℂ) * k)‖ := by rw [norm_one, h1]
        _ ≤ ‖(1 : ℂ) - Complex.exp (-(x : ℂ) * k)‖ := norm_sub_norm_le _ _
    have hexp : Complex.exp (-(x : ℂ) * (k : ℂ)) = Complex.exp (-(x : ℂ)) ^ (k : ℕ) := by
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    rw [hexp] at h_den ⊢
    rw [norm_div, div_eq_mul_inv, mul_comm _ (‖1 - Complex.exp (-(x : ℂ)) ^ (k : ℕ)‖⁻¹)]
    gcongr
  exact Summable.of_norm_bounded (h_num.norm.mul_left (1 - Real.exp (-x))⁻¹) h_bd

private lemma Lsg {x : ℝ} (hx : 0 < x) :
    LS x = ∑' n : ℕ+, (σ 1 n : ℂ) * Complex.exp (-(x : ℂ)) ^ (n : ℕ) := by
  have hr : ‖Complex.exp (-(x : ℂ))‖ < 1 := enl hx
  have h := tsum_pow_div_one_sub_eq_tsum_sigma hr 1
  simp only [pow_one] at h
  refine Eq.trans ?_ h
  refine tsum_congr fun k => ?_
  have hexp : Complex.exp (-(x : ℂ) * (k : ℂ)) = Complex.exp (-(x : ℂ)) ^ (k : ℕ) := by
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  dsimp only [LTx]
  rw [hexp]

private lemma Lnat {x : ℝ} (hx : 0 < x) :
    LS x = ∑' k : ℕ, LTx x k := by
  have h_summ : Summable (LTx x) := snP (sLS hx)
  rw [← tsum_zero_pnat_eq_tsum_nat h_summ]
  simp [LS, LTx]

private noncomputable def ihp (y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨(y : ℂ) * Complex.I, by simp [hy]⟩

private lemma E2_ihp (y : ℝ) (hy : 0 < y) :
    E2 (ihp y hy) = 1 - 24 * LS (2 * Real.pi * y) := by
  rw [E2_eq_tsum_cexp, Lsg (by positivity)]
  congr 2
  refine tsum_congr fun n => ?_
  have hq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((ihp y hy : ℍ) : ℂ)) =
      Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ)) := by
    simp only [ihp, UpperHalfPlane.coe_mk]
    congr 1
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [hq]

private lemma S_smul_ihp (y : ℝ) (hy : 0 < y) :
    ModularGroup.S • ihp y hy = ihp (1 / y) (one_div_pos.mpr hy) := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul]
  simp only [ihp, UpperHalfPlane.coe_mk, one_div, Complex.ofReal_inv]
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  field_simp [hyc, Complex.I_ne_zero]
  simp [Complex.I_sq]

private lemma E2f {y : ℝ} (hy : 0 < y) :
    24 * LS (2 * Real.pi / y) =
      1 + (y : ℂ) ^ 2 - 6 * (y : ℂ) / (Real.pi : ℂ) -
        24 * (y : ℂ) ^ 2 * LS (2 * Real.pi * y) := by
  have hG := EisensteinSeries.G2_S_transform (ihp y hy)
  have h_scale : ∀ z : ℍ, G2 z = (2 * riemannZeta 2) * E2 z := by
    intro z
    have hz : riemannZeta 2 ≠ 0 := by
      rw [riemannZeta_two]
      exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
    simp only [E2, Pi.smul_apply, smul_eq_mul]
    field_simp [hz]
  have hz2 : (2 * riemannZeta 2 : ℂ) = (Real.pi : ℂ) ^ 2 / 3 := by
    rw [riemannZeta_two]
    ring
  rw [h_scale (ihp y hy), h_scale (ModularGroup.S • ihp y hy), hz2,
    S_smul_ihp y hy, E2_ihp y hy, E2_ihp (1 / y) (one_div_pos.mpr hy)] at hG
  have h_div : 2 * Real.pi * (1 / y) = 2 * Real.pi / y := by ring
  rw [h_div] at hG
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h_coe : ((ihp y hy : ℍ) : ℂ) = (y : ℂ) * Complex.I := rfl
  rw [h_coe] at hG
  have hG' : (1 - 24 * LS (2 * Real.pi * y)) =
      -(y : ℂ)⁻¹ ^ 2 * (1 - 24 * LS (2 * Real.pi / y)) + 6 / ((Real.pi : ℂ) * (y : ℂ)) := by
    have := congrArg (fun t : ℂ => t * (3 / (Real.pi : ℂ) ^ 2)) hG
    calc
      1 - 24 * LS (2 * Real.pi * y)
          = (Real.pi : ℂ) ^ 2 / 3 * (1 - 24 * LS (2 * Real.pi * y)) * (3 / (Real.pi : ℂ) ^ 2) := by
            field_simp [hpi]
      _ = ((((y : ℂ) * Complex.I) ^ 2)⁻¹ *
            ((Real.pi : ℂ) ^ 2 / 3 * (1 - 24 * LS (2 * Real.pi / y))) -
            -2 * (Real.pi : ℂ) * Complex.I / ((y : ℂ) * Complex.I)) *
            (3 / (Real.pi : ℂ) ^ 2) := this
      _ = -(y : ℂ)⁻¹ ^ 2 * (1 - 24 * LS (2 * Real.pi / y)) + 6 / ((Real.pi : ℂ) * (y : ℂ)) := by
            field_simp [hyc, hpi, Complex.I_ne_zero]
            ring_nf
            simp [Complex.I_sq]
            ring
  have h_mul := congrArg (fun t : ℂ => (y : ℂ) ^ 2 * t) hG'
  calc
    24 * LS (2 * Real.pi / y)
        = (y : ℂ) ^ 2 * (-(y : ℂ)⁻¹ ^ 2 * (1 - 24 * LS (2 * Real.pi / y)) +
            6 / ((Real.pi : ℂ) * (y : ℂ))) +
            (1 + (y : ℂ) ^ 2 - 6 * (y : ℂ) / (Real.pi : ℂ) - (y : ℂ) ^ 2) := by
          field_simp [hyc, hpi]
          ring
    _ = (y : ℂ) ^ 2 * (1 - 24 * LS (2 * Real.pi * y)) +
            (1 + (y : ℂ) ^ 2 - 6 * (y : ℂ) / (Real.pi : ℂ) - (y : ℂ) ^ 2) := by
          rw [← h_mul]
    _ = 1 + (y : ℂ) ^ 2 - 6 * (y : ℂ) / (Real.pi : ℂ) -
          24 * (y : ℂ) ^ 2 * LS (2 * Real.pi * y) := by ring

private lemma Lrel :
    LS (Real.pi / 2) - 2 * LS Real.pi =
      7 / 24 + 8 * (LS (4 * Real.pi) - 2 * LS (8 * Real.pi)) := by
  have h4 := E2f (y := 4) (by norm_num)
  have h2 := E2f (y := 2) (by norm_num)
  rw [show (2 * Real.pi / 4 : ℝ) = Real.pi / 2 by ring,
    show (2 * Real.pi * 4 : ℝ) = 8 * Real.pi by ring] at h4
  rw [show (2 * Real.pi / 2 : ℝ) = Real.pi by ring,
    show (2 * Real.pi * 2 : ℝ) = 4 * Real.pi by ring] at h2
  push_cast at h4 h2
  have h_comb : 24 * (LS (Real.pi / 2) - 2 * LS Real.pi) =
      7 + 192 * (LS (4 * Real.pi) - 2 * LS (8 * Real.pi)) := by
    linear_combination h4 - 2 * h2
  linear_combination h_comb / 24

private noncomputable def qQ (z : ℂ) (n m : ℕ) : ℂ :=
  (m : ℂ) * Complex.exp (-(2 * Real.pi : ℂ) * (m : ℂ) * z) *
    Complex.exp (-(2 * Real.pi : ℂ) * (m : ℂ)) ^ n

private noncomputable abbrev qT (z : ℂ) (m : ℕ+) : ℂ :=
  (m : ℂ) * Complex.exp (-(2 * Real.pi : ℂ) * m * z) /
    (1 - Complex.exp (-(2 * Real.pi : ℂ) * m))

private noncomputable abbrev qS (z : ℂ) : ℂ := ∑' m : ℕ+, qT z m

private noncomputable abbrev qC (m : ℕ+) : ℂ :=
  qT 1 m + qT (1 - Complex.I / 2) m - qT (1 + Complex.I / 4) m -
    qT (1 - Complex.I / 4) m

private lemma qQs {z : ℂ} (hz : 0 < z.re) :
    Summable fun p : ℕ × ℕ => qQ z p.1 p.2 := by
  have ha_norm : ∀ p : ℕ × ℕ, ‖qQ z p.1 p.2‖ ≤
      (Real.exp (-2 * Real.pi)) ^ p.1 * ((p.2 : ℝ) * (Real.exp (-2 * Real.pi * z.re)) ^ p.2) := by
    rintro ⟨n, m⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [qQ]
    simp only [qQ, norm_mul, norm_pow, Complex.norm_natCast]
    have hm_re : (-(2 * (Real.pi : ℂ)) * (m : ℂ) * z).re = -2 * Real.pi * (m : ℝ) * z.re := by
      simp [mul_assoc]
    have hp_re : (-(2 * (Real.pi : ℂ)) * (m : ℂ)).re = -2 * Real.pi * (m : ℝ) := by
      simp [mul_assoc]
    have h1 : ‖Complex.exp (-(2 * (Real.pi : ℂ)) * (m : ℂ) * z)‖ =
        (Real.exp (-2 * Real.pi * z.re)) ^ m := by
      rw [Complex.norm_exp, hm_re, ← Real.exp_nat_mul]
      congr 1; ring
    have h2 : ‖Complex.exp (-(2 * (Real.pi : ℂ)) * (m : ℂ))‖ ≤ Real.exp (-2 * Real.pi) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      rw [Complex.norm_exp, hp_re]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    rw [h1]
    calc
      (m : ℝ) * (Real.exp (-2 * Real.pi * z.re)) ^ m *
          ‖Complex.exp (-(2 * (Real.pi : ℂ)) * (m : ℂ))‖ ^ n
          ≤ (m : ℝ) * (Real.exp (-2 * Real.pi * z.re)) ^ m * (Real.exp (-2 * Real.pi)) ^ n := by
            gcongr
      _ = (Real.exp (-2 * Real.pi)) ^ n * ((m : ℝ) * (Real.exp (-2 * Real.pi * z.re)) ^ m) := by
            ring
  have hrz : ‖Real.exp (-2 * Real.pi * z.re)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hrp : Real.exp (-2 * Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hm_summ : Summable fun m : ℕ => (m : ℝ) * (Real.exp (-2 * Real.pi * z.re)) ^ m :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hrz).summable
  have hn_summ : Summable fun n : ℕ => (Real.exp (-2 * Real.pi)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hrp
  exact Summable.of_norm_bounded
    (hn_summ.mul_of_nonneg hm_summ (fun _ => by positivity) (fun _ => by positivity)) ha_norm

private lemma qTs {z : ℂ} (hz : 0 < z.re) :
    (∑' n : ℕ, Complex.exp (-(2 * (Real.pi : ℂ)) * ((n : ℂ) + z)) /
        (1 - Complex.exp (-(2 * (Real.pi : ℂ)) * ((n : ℂ) + z))) ^ 2) =
      ∑' m : ℕ+, qT z m := by
  have hw : ∀ n : ℕ, ‖Complex.exp (-(2 * (Real.pi : ℂ)) * ((n : ℂ) + z))‖ < 1 := by
    intro n
    have hre : (-(2 * (Real.pi : ℂ)) * ((n : ℂ) + z)).re = -2 * Real.pi * ((n : ℝ) + z.re) := by
      simp [mul_add]
    rw [Complex.norm_exp, hre, Real.exp_lt_one_iff]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [Real.pi_pos]
  have h_inner : ∀ n : ℕ,
      Complex.exp (-(2 * (Real.pi : ℂ)) * ((n : ℂ) + z)) /
        (1 - Complex.exp (-(2 * (Real.pi : ℂ)) * ((n : ℂ) + z))) ^ 2 =
      ∑' m : ℕ, qQ z n m := by
    intro n
    rw [(tsum_coe_mul_geometric_of_norm_lt_one (hw n)).symm]
    refine tsum_congr fun m => ?_
    dsimp only [qQ]
    rw [mul_assoc]
    congr 1
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  have h_dbl := qQs hz
  have h_lhs : (∑' n : ℕ, Complex.exp (-(2 * (Real.pi : ℂ)) * ((n : ℂ) + z)) /
      (1 - Complex.exp (-(2 * (Real.pi : ℂ)) * ((n : ℂ) + z))) ^ 2) =
      ∑' n : ℕ, ∑' m : ℕ, qQ z n m := tsum_congr h_inner
  have h_comm : (∑' n : ℕ, ∑' m : ℕ, qQ z n m) = ∑' m : ℕ, ∑' n : ℕ, qQ z n m :=
    Summable.tsum_comm h_dbl.prod_symm
  have hm_summ_nat : Summable fun m : ℕ => ∑' n : ℕ, qQ z n m := h_dbl.prod_symm.prod
  have h_pnat : (∑' m : ℕ, ∑' n : ℕ, qQ z n m) =
      (∑' n : ℕ, qQ z n 0) + ∑' m : ℕ+, ∑' n : ℕ, qQ z n m :=
    (tsum_zero_pnat_eq_tsum_nat hm_summ_nat).symm
  have h_zero : ∑' n : ℕ, qQ z n 0 = 0 := by simp [qQ]
  rw [h_lhs, h_comm, h_pnat, h_zero, zero_add]
  refine tsum_congr fun m => ?_
  have hm_lt : ‖Complex.exp (-(2 * (Real.pi : ℂ)) * (m : ℂ))‖ < 1 := by
    rw [show -(2 * (Real.pi : ℂ)) * (m : ℂ) = (((-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_ofReal, Real.exp_lt_one_iff]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast m.pos
    nlinarith [Real.pi_pos]
  dsimp only [qQ, qT]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hm_lt, div_eq_mul_inv]

private lemma qGam {z : ℂ} (hz : 0 < z.re) :
    qPolyGamma1 (Real.exp (2 * Real.pi)) z =
      (2 * Real.pi : ℂ) + (2 * Real.pi : ℂ) ^ 2 *
        ∑' m : ℕ+, qT z m := by
  have hq : 1 < Real.exp (2 * Real.pi) := Real.one_lt_exp_iff.mpr (by positivity)
  rw [qPolyGamma1, if_pos hq, Real.log_exp]
  push_cast
  rw [qTs hz]

private lemma sQP {z : ℂ} (hz : 0 < z.re) :
    Summable fun m : ℕ+ =>
      qT z m := by
  have hre : ‖Complex.exp (-(2 * Real.pi : ℂ) * z)‖ < 1 := by
    have hzre : (-(2 * (Real.pi : ℂ)) * z).re = -2 * Real.pi * z.re := by simp
    rw [Complex.norm_exp, hzre, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have h_num : Summable fun m : ℕ+ => (m : ℂ) * Complex.exp (-(2 * Real.pi : ℂ) * z) ^ (m : ℕ) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hre).summable.comp_injective PNat.coe_injective
  have h_bd : ∀ m : ℕ+,
      ‖qT z m‖ ≤
      (1 - Real.exp (-2 * Real.pi))⁻¹ *
        ‖(m : ℂ) * Complex.exp (-(2 * Real.pi : ℂ) * z) ^ (m : ℕ)‖ := by
    intro m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast m.pos
    have h_pos_den : 0 < 1 - Real.exp (-2 * Real.pi) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
    have h_den : 1 - Real.exp (-2 * Real.pi) ≤ ‖1 - Complex.exp (-(2 * Real.pi : ℂ) * m)‖ := by
      have h1 : ‖Complex.exp (-(2 * (Real.pi : ℂ)) * m)‖ = Real.exp (-2 * Real.pi * m) := by
        rw [show -(2 * (Real.pi : ℂ)) * (m : ℂ) = (((-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_exp_ofReal]
      calc
        1 - Real.exp (-2 * Real.pi) ≤ 1 - Real.exp (-2 * Real.pi * m) := by
          apply sub_le_sub_left
          apply Real.exp_le_exp.mpr
          nlinarith [Real.pi_pos]
        _ = ‖(1 : ℂ)‖ - ‖Complex.exp (-(2 * (Real.pi : ℂ)) * m)‖ := by rw [norm_one, h1]
        _ ≤ ‖(1 : ℂ) - Complex.exp (-(2 * (Real.pi : ℂ)) * m)‖ := norm_sub_norm_le _ _
    have h_eq : Complex.exp (-(2 * Real.pi : ℂ) * m * z) =
        Complex.exp (-(2 * Real.pi : ℂ) * z) ^ (m : ℕ) := by
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    rw [norm_div, h_eq, div_eq_mul_inv, mul_comm _ (‖1 - Complex.exp (-(2 * Real.pi : ℂ) * m)‖⁻¹)]
    gcongr
  exact Summable.of_norm_bounded (h_num.norm.mul_left (1 - Real.exp (-2 * Real.pi))⁻¹) h_bd

private lemma ecf (m : ℕ) :
    (Complex.exp (-(2 * Real.pi : ℂ) * m * 1) +
      Complex.exp (-(2 * Real.pi : ℂ) * m * (1 - Complex.I / 2)) -
      Complex.exp (-(2 * Real.pi : ℂ) * m * (1 + Complex.I / 4)) -
      Complex.exp (-(2 * Real.pi : ℂ) * m * (1 - Complex.I / 4))) =
    Complex.exp (-(2 * Real.pi : ℂ) * m) *
      (1 + (-1 : ℂ) ^ m - (-Complex.I) ^ m - Complex.I ^ m) := by
  have he2 : Complex.exp (-(2 * Real.pi : ℂ) * m * (1 - Complex.I / 2)) =
      Complex.exp (-(2 * Real.pi : ℂ) * m) * (-1 : ℂ) ^ m := by
    have h_mul : -(2 * Real.pi : ℂ) * m * (1 - Complex.I / 2) =
        -(2 * Real.pi : ℂ) * m + (m : ℕ) * ((Real.pi : ℂ) * Complex.I) := by ring
    rw [h_mul, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have he3 : Complex.exp (-(2 * Real.pi : ℂ) * m * (1 + Complex.I / 4)) =
      Complex.exp (-(2 * Real.pi : ℂ) * m) * (-Complex.I) ^ m := by
    have h_mul : -(2 * Real.pi : ℂ) * m * (1 + Complex.I / 4) =
        -(2 * Real.pi : ℂ) * m + (m : ℕ) * (-((Real.pi / 2 : ℂ) * Complex.I)) := by ring
    rw [h_mul, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]
  have he4 : Complex.exp (-(2 * Real.pi : ℂ) * m * (1 - Complex.I / 4)) =
      Complex.exp (-(2 * Real.pi : ℂ) * m) * Complex.I ^ m := by
    have h_mul : -(2 * Real.pi : ℂ) * m * (1 - Complex.I / 4) =
        -(2 * Real.pi : ℂ) * m + (m : ℕ) * ((Real.pi / 2 : ℂ) * Complex.I) := by ring
    rw [h_mul, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  rw [mul_one, he2, he3, he4]
  ring

private noncomputable def gT (m : ℕ) : ℂ :=
  LTx (2 * Real.pi) m * (1 + (-1 : ℂ) ^ m - (-Complex.I) ^ m - Complex.I ^ m)

private lemma qCmb :
    qPolyGamma1 (Real.exp (2 * Real.pi)) 1 +
      qPolyGamma1 (Real.exp (2 * Real.pi)) (1 - Complex.I / 2) -
      qPolyGamma1 (Real.exp (2 * Real.pi)) (1 + Complex.I / 4) -
      qPolyGamma1 (Real.exp (2 * Real.pi)) (1 - Complex.I / 4) =
    32 * (Real.pi : ℂ) ^ 2 * (LS (4 * Real.pi) - 2 * LS (8 * Real.pi)) := by
  have hz1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have hz2 : (0 : ℝ) < (1 - Complex.I / 2 : ℂ).re := by simp
  have hz3 : (0 : ℝ) < (1 + Complex.I / 4 : ℂ).re := by simp
  have hz4 : (0 : ℝ) < (1 - Complex.I / 4 : ℂ).re := by simp
  rw [qGam hz1, qGam hz2,
    qGam hz3, qGam hz4]
  have hs1 := sQP hz1
  have hs2 := sQP hz2
  have hs3 := sQP hz3
  have hs4 := sQP hz4
  have hg_pnat_eq : ∀ m : ℕ+, qC m = gT m := by
    intro m
    dsimp only [gT, LTx]
    push_cast
    have hm := ecf m
    calc
      qC m
          = (m : ℂ) * (Complex.exp (-(2 * Real.pi : ℂ) * m * 1) +
              Complex.exp (-(2 * Real.pi : ℂ) * m * (1 - Complex.I / 2)) -
              Complex.exp (-(2 * Real.pi : ℂ) * m * (1 + Complex.I / 4)) -
              Complex.exp (-(2 * Real.pi : ℂ) * m * (1 - Complex.I / 4))) /
              (1 - Complex.exp (-(2 * Real.pi : ℂ) * m)) := by ring
      _ = _ := by rw [hm]; ring
  have hg_summ : Summable gT :=
    snP (((hs1.add hs2).sub hs3).sub hs4 |>.congr hg_pnat_eq)
  have hg_comb :
      (qS 1 + qS (1 - Complex.I / 2) - qS (1 + Complex.I / 4) -
        qS (1 - Complex.I / 4)) = ∑' m : ℕ, gT m := by
    rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_sub hs3, ← ((hs1.add hs2).sub hs3).tsum_sub hs4]
    rw [tsum_congr hg_pnat_eq, ← tsum_zero_pnat_eq_tsum_nat hg_summ]
    simp [gT, LTx]
  have hg_even : Summable fun k : ℕ => gT (2 * k) :=
    hg_summ.comp_injective (fun a b h => by omega)
  have hg_odd : Summable fun k : ℕ => gT (2 * k + 1) :=
    hg_summ.comp_injective (fun a b h => by omega)
  have hg_ee : Summable fun j : ℕ => gT (2 * (2 * j)) :=
    hg_even.comp_injective (fun a b h => by omega)
  have hg_eo : Summable fun j : ℕ => gT (2 * (2 * j + 1)) :=
    hg_even.comp_injective (fun a b h => by omega)
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by simp [Complex.I_sq]
  have hnI4 : (-Complex.I) ^ 4 = 1 := by
    calc (-Complex.I) ^ 4 = Complex.I ^ 4 := by ring
      _ = 1 := hI4
  have h_odd_zero : ∀ k : ℕ, gT (2 * k + 1) = 0 := by
    intro k
    have hc : 1 + (-1 : ℂ) ^ (2 * k + 1) - (-Complex.I) ^ (2 * k + 1) - Complex.I ^ (2 * k + 1) = 0 := by
      simp only [pow_add, pow_mul, pow_one, neg_sq, Complex.I_sq]
      ring
    dsimp only [gT]; rw [hc, mul_zero]
  have h_ee_zero : ∀ j : ℕ, gT (2 * (2 * j)) = 0 := by
    intro j
    have hc : 1 + (-1 : ℂ) ^ (2 * (2 * j)) - (-Complex.I) ^ (2 * (2 * j)) -
        Complex.I ^ (2 * (2 * j)) = 0 := by
      rw [show 2 * (2 * j) = 4 * j by omega, pow_mul, pow_mul, pow_mul,
        show (-1 : ℂ) ^ 4 = 1 by norm_num, hI4, hnI4]
      norm_num
    dsimp only [gT]; rw [hc, mul_zero]
  have h_eo_val : ∀ j : ℕ, gT (2 * (2 * j + 1)) = 8 * LTx (4 * Real.pi) (2 * j + 1) := by
    intro j
    have hc : 1 + (-1 : ℂ) ^ (2 * (2 * j + 1)) - (-Complex.I) ^ (2 * (2 * j + 1)) -
        Complex.I ^ (2 * (2 * j + 1)) = 4 := by
      rw [show 2 * (2 * j + 1) = 4 * j + 2 by omega, pow_add, pow_add, pow_add,
        pow_mul, pow_mul, pow_mul, show (-1 : ℂ) ^ 4 = 1 by norm_num, hI4, hnI4]
      simp [Complex.I_sq]
      norm_num
    dsimp only [gT, LTx]; rw [hc]
    push_cast
    have hexp : -(2 * Real.pi : ℂ) * (2 * (2 * (j : ℂ) + 1)) =
        -(4 * Real.pi : ℂ) * (2 * (j : ℂ) + 1) := by ring
    rw [hexp]
    ring
  have hg_eval : ∑' m : ℕ, gT m = 8 * ∑' j : ℕ, LTx (4 * Real.pi) (2 * j + 1) := by
    have hsplit1 : ∑' m : ℕ, gT m = (∑' k : ℕ, gT (2 * k)) + ∑' k : ℕ, gT (2 * k + 1) :=
      (tsum_even_add_odd hg_even hg_odd).symm
    have hsplit2 : ∑' k : ℕ, gT (2 * k) =
        (∑' j : ℕ, gT (2 * (2 * j))) + ∑' j : ℕ, gT (2 * (2 * j + 1)) :=
      (tsum_even_add_odd (f := fun k => gT (2 * k)) hg_ee hg_eo).symm
    rw [hsplit1, hsplit2, tsum_congr h_odd_zero, tsum_congr h_ee_zero, tsum_zero,
      zero_add, add_zero, tsum_congr h_eo_val, tsum_mul_left]
  have h_diff_48 : LS (4 * Real.pi) - 2 * LS (8 * Real.pi) =
      ∑' j : ℕ, LTx (4 * Real.pi) (2 * j + 1) := by
    have hh4_summ : Summable (LTx (4 * Real.pi)) :=
      snP (sLS (by positivity : (0 : ℝ) < 4 * Real.pi))
    have hh4_even : Summable fun j : ℕ => LTx (4 * Real.pi) (2 * j) :=
      hh4_summ.comp_injective (fun a b h => by omega)
    have hh4_odd : Summable fun j : ℕ => LTx (4 * Real.pi) (2 * j + 1) :=
      hh4_summ.comp_injective (fun a b h => by omega)
    rw [Lnat (by positivity), Lnat (by positivity)]
    have h4_split : (∑' k : ℕ, LTx (4 * Real.pi) k) =
        (∑' j : ℕ, LTx (4 * Real.pi) (2 * j)) +
          ∑' j : ℕ, LTx (4 * Real.pi) (2 * j + 1) :=
      (tsum_even_add_odd hh4_even hh4_odd).symm
    have h8_eq : 2 * (∑' j : ℕ, LTx (8 * Real.pi) j) =
        ∑' j : ℕ, LTx (4 * Real.pi) (2 * j) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j => ?_
      dsimp only [LTx]
      push_cast
      have hexp : -(4 * Real.pi : ℂ) * (2 * (j : ℂ)) = -(8 * Real.pi : ℂ) * (j : ℂ) := by ring
      rw [hexp]
      ring
    rw [h4_split, h8_eq, add_sub_cancel_left]
  have h_lin : ∀ x1 x2 x3 x4 : ℂ,
      ((2 * Real.pi : ℂ) + (2 * Real.pi : ℂ) ^ 2 * x1) +
        ((2 * Real.pi : ℂ) + (2 * Real.pi : ℂ) ^ 2 * x2) -
        ((2 * Real.pi : ℂ) + (2 * Real.pi : ℂ) ^ 2 * x3) -
        ((2 * Real.pi : ℂ) + (2 * Real.pi : ℂ) ^ 2 * x4) =
      (2 * Real.pi : ℂ) ^ 2 * (x1 + x2 - x3 - x4) := fun _ _ _ _ => by ring
  rw [h_lin, hg_comb, hg_eval, ← h_diff_48]
  ring

private lemma tAlg (c u : ℂ) (hu0 : u ≠ 0) (h1mu : 1 - u ≠ 0) (h1pu : 1 + u ≠ 0)
    (h1mu2 : 1 - u ^ 2 ≠ 0) :
    c / (u⁻¹ + 1) = c * u / (1 - u) - 2 * (c * u ^ 2 / (1 - u ^ 2)) := by
  field_simp [hu0, h1mu, h1pu, h1mu2]
  ring

end OMA.P_mo_239037

open OMA.P_mo_239037 in
theorem OMA.solution : type_of% @OMA.S_mo_239037.main := by
  have h_summ_lhs : Summable fun k : ℕ => (k : ℝ) / (Real.exp (Real.pi * k / 2) + 1) := by
    have hr : ‖Real.exp (-Real.pi / 2)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      linarith [Real.pi_pos]
    have h_dom : Summable fun k : ℕ => (k : ℝ) * (Real.exp (-Real.pi / 2)) ^ k :=
      (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h_dom
    rw [← Real.exp_nat_mul]
    have h_den : Real.exp (Real.pi * k / 2) ≤ Real.exp (Real.pi * k / 2) + 1 := by linarith
    have h_inv : (Real.exp (Real.pi * k / 2) + 1)⁻¹ ≤ (Real.exp (Real.pi * k / 2))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) h_den
    calc
      (k : ℝ) / (Real.exp (Real.pi * k / 2) + 1)
          = (k : ℝ) * (Real.exp (Real.pi * k / 2) + 1)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (k : ℝ) * (Real.exp (Real.pi * k / 2))⁻¹ := by gcongr
      _ = (k : ℝ) * Real.exp ((k : ℕ) * (-Real.pi / 2)) := by
            rw [← Real.exp_neg]
            congr 2; ring
  have h_lhs : ((∑' k : ℕ, (k : ℝ) / (Real.exp (Real.pi * k / 2) + 1) : ℝ) : ℂ) =
      LS (Real.pi / 2) - 2 * LS Real.pi := by
    rw [Complex.ofReal_tsum, Lnat (by positivity), Lnat (by positivity)]
    have hs1 : Summable (LTx (Real.pi / 2)) :=
      snP (sLS (by positivity : (0 : ℝ) < Real.pi / 2))
    have hs2 : Summable fun k : ℕ => 2 * LTx Real.pi k :=
      (snP (sLS Real.pi_pos)).mul_left 2
    have h2_eq : 2 * ∑' k : ℕ, LTx Real.pi k = ∑' k : ℕ, 2 * LTx Real.pi k :=
      tsum_mul_left.symm
    have hsub := (hs1.tsum_sub hs2).symm
    rw [h2_eq, hsub]
    refine tsum_congr fun k => ?_
    rcases k with _ | k
    · simp [LTx]
    · dsimp only [LTx]
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      set u := Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ))
      have hu_norm : ‖u‖ < 1 := by
        dsimp only [u]
        rw [show -((Real.pi / 2 : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) =
          ((-Real.pi / 2 * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_ofReal, Real.exp_lt_one_iff]
        nlinarith [Real.pi_pos]
      have h1mu : 1 - u ≠ 0 := sub_ne_zero.mpr (by intro h; rw [← h, norm_one] at hu_norm; linarith)
      have h1pu : 1 + u ≠ 0 := by
        intro h
        have heq : u = -1 := eq_neg_of_add_eq_zero_right h
        rw [heq, norm_neg, norm_one] at hu_norm
        linarith
      have h1mu2 : 1 - u ^ 2 ≠ 0 := by
        rw [show (1 : ℂ) - u ^ 2 = (1 - u) * (1 + u) by ring]
        exact mul_ne_zero h1mu h1pu
      have hu2 : Complex.exp (-(Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ)) = u ^ 2 := by
        dsimp only [u]
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      have h_exp_pos : (Real.exp (Real.pi * ((k + 1 : ℕ) : ℝ) / 2) : ℂ) = u⁻¹ := by
        dsimp only [u]
        rw [Complex.ofReal_exp, ← Complex.exp_neg]
        congr 1
        push_cast; ring
      rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_natCast, hu2, h_exp_pos]
      simpa using tAlg ((k + 1 : ℕ) : ℂ) u (Complex.exp_ne_zero _) h1mu h1pu h1mu2
  rw [h_lhs, Lrel, qCmb]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring
