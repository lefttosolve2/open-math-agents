import OMAStatements.S_arxiv_2112_11672
import Mathlib

open PowerSeries

namespace OMA.S_arxiv_2112_11672

lemma const_one (M : PowerSeries ℂ) (hM : constantCoeff M = 0) :
    constantCoeff (exponential M) = 1 := by
  unfold exponential
  have hs : HasSubst M := HasSubst.of_constantCoeff_zero' hM
  have := constantCoeff_subst hs (exp ℂ)
  rw [finsum_eq_single _ 0] at this
  · simp at this; exact this
  · intro d hd
    have : MvPowerSeries.constantCoeff (M ^ d) = 0 := by
      rw [map_pow]
      have h0 : MvPowerSeries.constantCoeff M = 0 := hM
      rw [h0, zero_pow hd]
    rw [this, smul_zero]

lemma deriv_exp (M : PowerSeries ℂ) (hM : constantCoeff M = 0) :
    d⁄dX ℂ (exponential M) = exponential M * d⁄dX ℂ M := by
  unfold exponential
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hM), derivative_exp]

lemma const_of_deriv_zero (f : PowerSeries ℂ) (hf : d⁄dX ℂ f = 0) : f = C (constantCoeff f) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have := congrArg (coeff n) hf
    rw [coeff_derivative, map_zero] at this
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [coeff_C, if_neg (Nat.succ_ne_zero n)]
    exact (mul_eq_zero.mp this).resolve_right (by simpa using hn)

lemma exp_mul_exp_neg (L : PowerSeries ℂ) (hL : constantCoeff L = 0) :
    exponential L * exponential (-L) = 1 := by
  have hL' : constantCoeff (-L) = 0 := by rw [map_neg, hL, neg_zero]
  have hd : d⁄dX ℂ (exponential L * exponential (-L)) = 0 := by
    rw [Derivation.leibniz, deriv_exp L hL, deriv_exp (-L) hL', map_neg, smul_eq_mul, smul_eq_mul]
    ring
  rw [const_of_deriv_zero _ hd, map_mul, const_one L hL, const_one (-L) hL', mul_one, map_one]

end OMA.S_arxiv_2112_11672

open OMA.S_arxiv_2112_11672 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11672.main := by
  intro a b L hL
  have hL' : constantCoeff (-L) = 0 := by rw [map_neg, hL, neg_zero]
  set E := exponential L with hE
  set F := exponential (-L) with hF
  have hEF : E * F = 1 := exp_mul_exp_neg L hL
  have hF0 : constantCoeff F = 1 := const_one (-L) hL'
  have hFd : d⁄dX ℂ F = -(F * d⁄dX ℂ L) := by
    rw [hF, deriv_exp (-L) hL', map_neg, mul_neg]
  set G := F + C a * X * F + C b * X ^ 2 * d⁄dX ℂ F with hG
  have hprod : F * (1 + C a * X - C b * X ^ 2 * d⁄dX ℂ L) = G := by
    rw [hG, hFd]; ring
  have key1 : (E = 1 + C a * X - C b * X ^ 2 * d⁄dX ℂ L) ↔ G = 1 := by
    constructor
    · intro h
      rw [← hprod, ← h, mul_comm, hEF]
    · intro h
      calc E = E * (F * (1 + C a * X - C b * X ^ 2 * d⁄dX ℂ L)) := by rw [hprod, h, mul_one]
        _ = (E * F) * (1 + C a * X - C b * X ^ 2 * d⁄dX ℂ L) := by ring
        _ = _ := by rw [hEF, one_mul]
  have hc0 : coeff 0 G = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, hG]
    simp [hF0]
  have hcs : ∀ n : ℕ, coeff (n + 1) G =
      coeff (n + 1) F + (a + b * (n : ℂ)) * coeff n F := by
    intro n
    rw [hG, map_add, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul, mul_assoc, coeff_C_mul,
      coeff_X_pow_mul']
    cases n with
    | zero => simp
    | succ k =>
      rw [if_pos (by omega), show k + 1 + 1 - 2 = k by omega, coeff_derivative]
      push_cast
      ring
  rw [key1]
  constructor
  · intro h n
    induction n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, hF0]; simp
    | succ n ih =>
      have := hcs n
      rw [h, coeff_one, if_neg (Nat.succ_ne_zero n)] at this
      have e : coeff (n + 1) F = -((a + b * (n : ℂ)) * coeff n F) := by linear_combination -this
      rw [e, ih, Finset.prod_range_succ, pow_succ]
      ring
  · intro h
    ext n
    cases n with
    | zero => rw [hc0, coeff_one, if_pos rfl]
    | succ n =>
      rw [hcs n, h, h, coeff_one, if_neg (Nat.succ_ne_zero n), Finset.prod_range_succ, pow_succ]
      ring
