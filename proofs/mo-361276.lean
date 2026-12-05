import OMAStatements.S_mo_361276
import Mathlib

/-!
# Proof of OMA.S_mo_361276.main

For each `n ≥ 1`, the polynomial `t ↦ t ^ (n + 1) - t ^ n - 1` changes sign on `[1, 2]`
from `-1` to `2 ^ n - 1 ≥ 1`, giving a root `b > 1` with `b - 1 = (1 / b) ^ n`. Letting
`r = 1 / b` and `T k = ∑ j ∈ range k, r ^ (j + 1)`, choosing `a = b ^ (-(1 / (1 + T n)))`
yields `a * b = a ^ (-T n)` and `g^[k] x = a ^ (-T k) * x ^ (r ^ k)` for `g y = (y / a) ^ r`
on `(0, ∞)`, whence `(a * x ^ b)' = a * b * x ^ (b - 1) = g^[n] x`.
-/

namespace OMA.P_mo_361276

private lemma iterate_pow_formula {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∀ k : ℕ, ∀ x : ℝ, 0 < x →
      (fun y : ℝ => (y / a) ^ r)^[k] x =
        a ^ (- ∑ j ∈ Finset.range k, r ^ (j + 1)) * x ^ (r ^ k) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', ih x hx]
    have h1 : 0 < a ^ (- ∑ j ∈ Finset.range k, r ^ (j + 1)) := Real.rpow_pos_of_pos ha _
    have h2 : 0 < x ^ (r ^ k) := Real.rpow_pos_of_pos hx _
    have hdiv : a ^ (- ∑ j ∈ Finset.range k, r ^ (j + 1)) * x ^ (r ^ k) / a =
        a ^ (- (1 + ∑ j ∈ Finset.range k, r ^ (j + 1))) * x ^ (r ^ k) := by
      rw [div_eq_mul_inv, mul_right_comm, ← Real.rpow_neg_one a, ← Real.rpow_add ha]
      ring_nf
    rw [hdiv, Real.mul_rpow (Real.rpow_pos_of_pos ha _).le h2.le,
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hx.le]
    have hexp_a : - (1 + ∑ j ∈ Finset.range k, r ^ (j + 1)) * r =
        - ∑ j ∈ Finset.range (k + 1), r ^ (j + 1) := by
      rw [Finset.sum_range_succ', zero_add, pow_one, neg_mul, add_mul, one_mul, Finset.sum_mul,
        neg_add, neg_add, add_comm (-r)]
      simp only [← pow_succ]
    have hexp_x : r ^ k * r = r ^ (k + 1) := by rw [pow_succ]
    rw [hexp_a, hexp_x]

end OMA.P_mo_361276

theorem OMA.solution : type_of% @OMA.S_mo_361276.main := by
  intro n hn
  let P : ℝ → ℝ := fun t => t ^ (n + 1) - t ^ n - 1
  have hP_cont : ContinuousOn P (Set.Icc 1 2) :=
    ((continuous_pow (n + 1)).sub (continuous_pow n) |>.sub continuous_const).continuousOn
  have hP1 : P 1 = -1 := by simp [P]
  have hP2 : 0 < P 2 := by
    have h2n : (2 : ℝ) ≤ 2 ^ n := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)
    have hval : P 2 = 2 ^ n - 1 := by
      simp only [P, pow_succ]
      ring
    linarith
  obtain ⟨b, hbIcc, hPb⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hP_cont ⟨by rw [hP1]; norm_num, hP2.le⟩
  have hb_pos : 0 < b := by linarith [hbIcc.1]
  let r : ℝ := 1 / b
  have hr_pos : 0 < r := one_div_pos.mpr hb_pos
  let T : ℝ := ∑ j ∈ Finset.range n, r ^ (j + 1)
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun j _ => pow_nonneg hr_pos.le _
  have h1T_pos : 0 < 1 + T := by linarith
  let a : ℝ := b ^ (-(1 / (1 + T)))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hb_pos _
  have hrn : r ^ n = b - 1 := by
    have hpow : b ^ n * b = b ^ n + 1 := by
      have : b ^ (n + 1) - b ^ n - 1 = 0 := hPb
      rw [pow_succ] at this
      linarith
    have hbn_ne : b ^ n ≠ 0 := pow_ne_zero n hb_pos.ne'
    have hb_eq : b = 1 + (b ^ n)⁻¹ := by
      field_simp [hbn_ne]
      linarith
    rw [hb_eq]
    simp [r, one_div, inv_pow]
  have hab : a * b = a ^ (-T) := by
    have hL : a * b = b ^ (1 - 1 / (1 + T)) := by
      dsimp only [a]
      conv_lhs => rhs; rw [← Real.rpow_one b]
      rw [← Real.rpow_add hb_pos]
      ring_nf
    have hR : a ^ (-T) = b ^ (1 - 1 / (1 + T)) := by
      dsimp only [a]
      rw [← Real.rpow_mul hb_pos.le]
      congr 1
      field_simp [h1T_pos.ne']
      ring
    exact hL.trans hR.symm
  refine ⟨a, b, ha_pos, hb_pos, hPb, ?_, ?_, ?_⟩
  · intro x hx
    rw [mul_div_cancel_left₀ _ ha_pos.ne', ← Real.rpow_mul hx.le,
      mul_one_div_cancel hb_pos.ne', Real.rpow_one]
  · intro y hy
    rw [← Real.rpow_mul (div_pos hy ha_pos).le, one_div_mul_cancel hb_pos.ne',
      Real.rpow_one, mul_div_cancel₀ _ ha_pos.ne']
  · intro x hx
    have hderiv : HasDerivAt (fun t : ℝ => a * t ^ b) (a * (b * x ^ (b - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul a
    have hval : a * (b * x ^ (b - 1)) = (fun y : ℝ => (y / a) ^ (1 / b))^[n] x := by
      rw [OMA.P_mo_361276.iterate_pow_formula ha_pos hr_pos n x hx]
      dsimp only [r, T] at hab hrn
      rw [← mul_assoc, hab, hrn]
    exact hval ▸ hderiv
