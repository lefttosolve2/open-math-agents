import OMAStatements.S_oeis_a352654
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Tactic

namespace Conjectures.LegendreDiagonal
open Finset PowerSeries OMA.S_oeis_a352654
noncomputable section

private def g (R : Type*) [CommRing R] : PowerSeries R := (invOneSubPow R 1).val
private lemma g_pow {R} [CommRing R] (k) : g R ^ k = (invOneSubPow R k).val := by
  induction k with | zero => simp [invOneSubPow_zero] | succ k ih => rw [pow_succ, ih, invOneSubPow_add]; rfl
private lemma g_mul {R} [CommRing R] : (1 - X) * g R = 1 := by
  have h := (invOneSubPow R 1).inv_val; rw [invOneSubPow_inv_eq_one_sub_pow, pow_one] at h; exact h
private lemma bin_coeff {R} [CommRing R] (m j) : coeff j ((1 + X : PowerSeries R) ^ m) = m.choose j := by
  rw [show (1 + X : PowerSeries R) ^ m = ((1 + Polynomial.X : Polynomial R) ^ m).toPowerSeries by simp,
    Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private def yz : B := rescale (X : U) (g U)
private def nu : B := (1 + X) * C (1 + X : U)
private def G : T := mk fun m => nu ^ m * yz ^ (m + 1)

private lemma G_eq : (1 - x - x * y - y * z - x * z - x * y * z) * G = 1 := by
  have zy : (1 - C (X : U) * X) * yz = 1 := by
    simpa [yz, rescale_X] using congrArg (rescale (X : U)) (@g_mul U _)
  rw [show 1 - x - x * y - y * z - x * z - x * y * z = C (1 - C (X : U) * X) - C nu * X by
    simp only [x, y, z, nu, map_sub, map_add, map_mul, map_one]; ring,
    sub_mul, show C nu * X * G = C nu * G * X by ring]
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp [G, zy]
  | succ n =>
    rw [map_sub, coeff_C_mul, coeff_succ_mul_X, coeff_C_mul]
    simp only [G, coeff_mk, coeff_one, Nat.succ_ne_zero, if_false, pow_succ]
    linear_combination nu ^ n * nu * yz ^ (n + 1) * zy

private lemma coeff_G (m s t) : coeff t (coeff s (coeff m G)) =
    ∑ j ∈ range (min s t + 1), ((m + j).choose m : ℚ) * m.choose (s - j) * m.choose (t - j) := by
  rw [show coeff m G = C ((1 + X : U) ^ m) * (yz ^ (m + 1) * (1 + X) ^ m) by
    simp only [G, coeff_mk, nu, mul_pow, map_pow]; ring,
    coeff_C_mul, coeff_mul (n := s), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hyz (j) : coeff j (yz ^ (m + 1)) = X ^ j * ((m + j).choose m : U) := by
    rw [yz, ← map_pow, g_pow, coeff_rescale, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]
  simp only [hyz, bin_coeff, mul_sum, map_sum]
  rw [show range (min s t + 1) = (range (s + 1)).filter (· ≤ t) by ext; simp, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [show (1 + X : U) ^ m * (X ^ j * ((m + j).choose m : U) * (m.choose (s - j) : U)) =
      C (((m + j).choose m : ℚ) * m.choose (s - j)) * ((1 + X : U) ^ m * X ^ j) by simp; ring,
    coeff_C_mul, coeff_mul_X_pow', bin_coeff]
  split <;> simp

private def aff : Polynomial ℚ := Polynomial.C (1 / 2) * (1 - Polynomial.X)
private def leg (m : ℕ) : Polynomial ℚ := ((Polynomial.shiftedLegendre m).map (Int.castRingHom ℚ)).comp aff

private lemma iter_aff (p : Polynomial ℚ) (k) :
    Polynomial.derivative^[k] (p.comp aff) = Polynomial.C ((-1 / 2 : ℚ) ^ k) * (Polynomial.derivative^[k] p).comp aff := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul, Polynomial.derivative_comp,
      Function.iterate_succ_apply', show Polynomial.derivative aff = Polynomial.C (-1 / 2 : ℚ) by
        simp [aff, div_eq_mul_inv], pow_succ, map_mul, mul_assoc]

private lemma P_eq (m) : P m = leg m := by
  have h2 : (2 : Polynomial ℚ) * Polynomial.C (1 / 2) = 1 := by
    change Polynomial.C (2 : ℚ) * Polynomial.C (1 / 2) = Polynomial.C 1; rw [← map_mul]; norm_num
  have he : (Polynomial.X ^ 2 - 1 : Polynomial ℚ) = Polynomial.C (-4) * (aff * (1 - aff)) := by
    rw [aff, show Polynomial.C (-4 : ℚ) = -4 by simp only [map_neg, map_ofNat]]
    linear_combination -(Polynomial.X - 1) * (2 * Polynomial.C (1 / 2) * Polynomial.X - 2 * Polynomial.C (1 / 2) + Polynomial.X + 1) * h2
  have hs := congrArg (Polynomial.map (Int.castRingHom ℚ)) (Polynomial.factorial_mul_shiftedLegendre_eq m)
  rw [← Polynomial.iterate_derivative_map] at hs
  unfold P
  rw [he, mul_pow, ← map_pow, Polynomial.iterate_derivative_C_mul,
    show (aff * (1 - aff)) ^ m = ((Polynomial.X : Polynomial ℚ) ^ m * (1 - Polynomial.X) ^ m).comp aff by simp [mul_pow],
    iter_aff, show Polynomial.derivative^[m] ((Polynomial.X : Polynomial ℚ) ^ m * (1 - Polynomial.X) ^ m) =
      (m.factorial : Polynomial ℚ) * (Polynomial.shiftedLegendre m).map (Int.castRingHom ℚ) by simpa using hs.symm,
    Polynomial.mul_comp, Polynomial.natCast_comp, ← leg, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul,
    show ((2 : ℚ) ^ m * m.factorial)⁻¹ * (-4) ^ m * (-1 / 2) ^ m = (m.factorial : ℚ)⁻¹ by
      rw [mul_assoc, ← mul_pow]; norm_num,
    show (m.factorial : Polynomial ℚ) = Polynomial.C (m.factorial : ℚ) by simp,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]

private lemma diag_eq (m) : a m = coeff (m + 1) (coeff m (coeff m G)) := by
  have ha : Polynomial.aeval arg aff = -(X * g ℚ) := by
    simp only [aff, map_mul, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
    change C (1 / 2 : ℚ) * (1 - (1 + X) * g ℚ) = -(X * g ℚ)
    have h2 : (2 : U) * C (1 / 2) = 1 := by change C (2 : ℚ) * C (1 / 2) = C 1; rw [← map_mul]; norm_num
    linear_combination -C (1 / 2 : ℚ) * (@g_mul ℚ _) - X * g ℚ * h2
  rw [a, P_eq, leg, Polynomial.aeval_comp, ha, coeff_G, min_eq_left (by omega)]
  simp only [Polynomial.shiftedLegendre, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_neg, Polynomial.map_one, Polynomial.map_natCast, Polynomial.map_X,
    map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, Polynomial.aeval_X]
  refine sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  have ht : (-1 : U) ^ j * (m.choose j : U) * ((m + j).choose m : U) * (-(X * g ℚ)) ^ j =
      C ((m.choose j : ℚ) * (m + j).choose m) * (X * g ℚ) ^ j := by
    rw [show (-(X * g ℚ)) ^ j = (-1 : U) ^ j * (X * g ℚ) ^ j by rw [← mul_pow, neg_one_mul]]
    have hn : (-1 : U) ^ j * (-1 : U) ^ j = 1 := by rw [← mul_pow]; norm_num
    simp only [map_mul, map_natCast]
    linear_combination (m.choose j : U) * ((m + j).choose m : U) * (X * g ℚ) ^ j * hn
  rw [ht, coeff_C_mul, Nat.choose_symm hjm]
  cases j with
  | zero => simp [coeff_one]
  | succ k =>
    rw [mul_pow, g_pow, coeff_X_pow_mul', if_pos (by omega), invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk,
      show k + (m + 1 - (k + 1)) = m by omega, show m + 1 - (k + 1) = m - k by omega,
      Nat.choose_symm (by omega : k ≤ m)]
    ring

end
end Conjectures.LegendreDiagonal

open Conjectures.LegendreDiagonal in
theorem OMA.solution : type_of% @OMA.S_oeis_a352654.main := by
  refine ⟨G, G_eq, fun m => ⟨diag_eq m, ?_⟩⟩
  rw [diag_eq, coeff_G, coeff_G, min_comm]
  exact Finset.sum_congr rfl fun j _ => by ring
