import OMAStatements.S_mo_258493
import Mathlib

-- Problem: mo-258493
-- Upstream: https://mathoverflow.net/questions/258493
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_258493
open OMA.S_mo_258493 Polynomial

lemma sums (n : ℕ) (f : Poly) : natSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => rw [natSum, ih, Finset.sum_range_succ]

variable (P Q : ℤ[X])

lemma pc (a : ℤ) : pConst a = (C a).coeff := by
  funext n
  simp only [pConst, coeff_C]

lemma pv : pVar = (X : ℤ[X]).coeff := by
  funext n
  simp [pVar, coeff_X, eq_comm]

lemma pa : pAdd P.coeff Q.coeff = (P + Q).coeff := by
  funext n
  simp [pAdd]

lemma ps : pSub P.coeff Q.coeff = (P - Q).coeff := by
  funext n
  simp [pSub]

lemma pm : pMul P.coeff Q.coeff = (P * Q).coeff := by
  funext n
  rw [pMul, sums, coeff_mul]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * Q.coeff j) n).symm

lemma pp (n : ℕ) : pPow P.coeff n = (P ^ n).coeff := by
  induction n with
  | zero => simp [pPow, pc]
  | succ n ih => rw [pPow, ih, pm, pow_succ]

lemma congrPoly (p : ℕ) (h : P.map (Int.castRingHom (ZMod p)) =
    Q.map (Int.castRingHom (ZMod p))) : pModEq p P.coeff Q.coeff := by
  intro n
  have e := congrArg (fun R : (ZMod p)[X] => R.coeff n) h
  simp only [coeff_map, Int.coe_castRingHom] at e
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, e, sub_self]

lemma affine (p : ℕ) (hp : IsPrimeNat p) (ho : p % 2 = 1) :
    pModEq (p : Int) (affineInv p (pSub (pConst 2) pVar) (pConst 1))
        (affineInv p pVar (pConst 1)) ∧
      affineInv p pVar (pSub (pAdd pVar pVar) (pConst 1)) =
        affineInv p pVar (pConst 1) ∧
      ¬ pModEq (p : Int) (affineInv p pVar (pConst 1)) pZero ∧
      affineInv p (pSub (pConst 2) pVar) (pConst 1) ≠ affineInv p pVar (pConst 1) := by
  have : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
  have h2 := hp.1
  have he : Even (p - 1) := Nat.even_iff.mpr (by omega)
  simp only [affineInv, pc, pv, pa, ps, pm, pp, map_one, map_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply congrPoly
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      map_X, Polynomial.map_one, Polynomial.map_ofNat]
    have ht : (2 : (ZMod p)[X]) ^ p = 2 := by
      rw [show (2 : (ZMod p)[X]) = 1 + 1 by ring, add_pow_char, one_pow]
    rw [show (2 : (ZMod p)[X]) - X - 1 = -(X - 1) by ring, he.neg_pow,
      sub_pow_char, ht]
    have e : (X - 1 : (ZMod p)[X]) ^ (p - 1) * (X - 1) = X ^ p - 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), sub_pow_char, one_pow]
    linear_combination 2 * e
  · rw [show (X : ℤ[X]) - (X + X - 1) = -(X - 1) by ring, he.neg_pow]
  · intro h
    have e := h 1
    rw [coeff_sub, coeff_X_pow, if_neg (by omega : 1 ≠ p), coeff_X_mul _ 0,
      coeff_zero_eq_eval_zero] at e
    simp [pZero, he.neg_pow] at e
    have := Int.le_of_dvd (by norm_num : (0 : ℤ) < 1) e
    omega
  · intro h
    have e := congrFun h 0
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero] at e
    have hgt : (2 : ℤ) ^ 1 < 2 ^ p := pow_lt_pow_right₀ (by norm_num) (by omega)
    simp [show p ≠ 0 by omega] at e
    linarith

end OMA.Aux_mo_258493

open OMA.S_mo_258493 OMA.Aux_mo_258493 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_258493.main := by
  refine ⟨?_, ?_, affine, ?_, ?_⟩
  · intro m
    simp [mMul, mId, s1, s2, cox, mDet, actVec, cartanForm]
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> ring
  · have pow2 (k : ℕ) : mPow (cox 2) k =
        (1 + 2 * (k : ℤ), -(2 * (k : ℤ)), 2 * (k : ℤ), 1 - 2 * (k : ℤ)) := by
      induction k with
      | zero => simp [mPow, mId]
      | succ k ih =>
        rw [mPow, ih]
        simp [cox, s1, s2, mMul]
        ring_nf
        trivial
    refine ⟨pow2, ?_, ?_, ?_⟩
    · intro k hk h
      rw [pow2, mId, Prod.mk.injEq] at h
      omega
    · norm_num [matModEq, s1, s2, mId]
    · intro p _ ho k
      rw [pow2]
      simp [matModEq, mId, show (1 : ℤ) - 2 * k - 1 = -(2 * k) by ring]
      norm_cast
      constructor
      · exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)).symm.dvd_of_dvd_mul_left
      · exact fun h => dvd_mul_of_dvd_right h _
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have growth (k : ℕ) : 1 + (k : ℤ) ≤ (mPow (cox 3) k).1 ∧
          0 ≤ (mPow (cox 3) k).1 + (mPow (cox 3) k).2.1 := by
        induction k with
        | zero => norm_num [mPow, mId]
        | succ k ih =>
          rw [mPow]
          change 1 + (↑(k + 1) : ℤ) ≤ (mPow (cox 3) k).1 * 8 +
            (mPow (cox 3) k).2.1 * 3 ∧ 0 ≤ (mPow (cox 3) k).1 * 8 +
            (mPow (cox 3) k).2.1 * 3 + ((mPow (cox 3) k).1 * (-3) +
            (mPow (cox 3) k).2.1 * (-1))
          omega
      intro k hk h
      have e := (growth k).1
      rw [h, mId] at e
      omega
    · norm_num [matModEq, cox, mMul, mId, s1, s2, mPow]
    all_goals
      constructor
      · norm_num [matModEq, cox, mMul, mId, s1, s2, mPow]
      · intro k hk hl
        interval_cases k <;> norm_num [matModEq, cox, mMul, mId, s1, s2, mPow]
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [pp, ps, pc, pv]
      apply congrPoly _ _ 3
      simp only [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
      simp [show (3 : ZMod 3) = 0 by decide]
    · simp only [pp, ps, pc, pv, pm]
      apply congrPoly _ _ 3
      simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul, map_X, map_C]
      simp [show (3 : ZMod 3) = 0 by decide]
    · intro h
      have e := congrFun h 0
      norm_num [pPow, pMul, pSub, pConst, pVar, natSum] at e
    · intro v
      exact ⟨-v.1 * v.2, by unfold cartanForm; ring⟩
    · intro v
      exact ⟨v.2, by simp [actVec, s1]; ring⟩
    · intro v
      exact ⟨v.1, by simp [actVec, s2]; ring⟩
