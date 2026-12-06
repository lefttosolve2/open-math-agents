import OMAStatements.S_mo_404172
import Mathlib

open Polynomial

open OMA.S_mo_404172 in
theorem OMA.solution : type_of% @OMA.S_mo_404172.main := by
  intro h k l q b hk hl hq hb hh hkl
  dsimp only
  set k' := k / k.gcd l with hk'def
  set l' := l / k.gcd l with hl'def
  have hk' : 0 < k' := Nat.div_pos (Nat.gcd_le_left l hk) (Nat.gcd_pos_of_pos_left l hk)
  have hprim : IsPrimitiveRoot (root k') k' := by
    unfold root
    exact Complex.isPrimitiveRoot_exp k' hk'.ne'
  have hS : (∑ a ∈ exponents k' q b,
      Complex.exp (2 * Real.pi * Complex.I * (h * l' * a : ℕ) / (k' : ℂ))) =
      aeval (root k') (phasePolynomial h l' k' q b) := by
    unfold phasePolynomial
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aeval_X_pow]
    unfold root
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hmin : cyclotomic k' ℚ = minpoly ℚ (root k') := cyclotomic_eq_minpoly_rat hprim hk'
  have hroot : aeval (root k') (cyclotomic k' ℚ) = 0 := by
    rw [hmin]; exact minpoly.aeval ℚ _
  have hrem : aeval (root k') (phaseRemainder h l' k' q b) =
      aeval (root k') (phasePolynomial h l' k' q b) := by
    unfold phaseRemainder
    have e := modByMonic_add_div (phasePolynomial h l' k' q b) (q := cyclotomic k' ℚ)
    conv_rhs => rw [← e]
    rw [map_add, map_mul, hroot, zero_mul, add_zero]
  refine ⟨by rw [hS, hrem], ?_⟩
  rw [hS, ← hrem]
  constructor
  · intro h0 hR
    apply h0
    rw [hR, map_zero]
  · intro hR h0
    apply hR
    have hdvd := minpoly.dvd ℚ (root k') h0
    rw [← hmin] at hdvd
    exact eq_zero_of_dvd_of_degree_lt hdvd (degree_modByMonic_lt _ (cyclotomic.monic k' ℚ))
