import OMAStatements.S_mo_258493
import Mathlib

open OMA.S_mo_258493 Polynomial

namespace OMA.P_mo_258493

def coeffs (f : Polynomial Int) : Poly := f.coeff

lemma const_coeffs (a : Int) : coeffs (C a) = pConst a := by
  funext k
  exact coeff_C

lemma var_coeffs : coeffs X = pVar := by
  funext k
  simp [coeffs, coeff_X, pVar, eq_comm]

lemma zero_coeffs : coeffs 0 = pZero := by
  funext k
  simp [coeffs, pZero]

lemma sum_eq (n : Nat) (f : Nat → Int) : natSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => rw [natSum, ih, Finset.sum_range_succ]

lemma add_coeffs (f g : Polynomial Int) : coeffs (f + g) = pAdd (coeffs f) (coeffs g) := by
  funext k
  simp [coeffs, pAdd]

lemma sub_coeffs (f g : Polynomial Int) : coeffs (f - g) = pSub (coeffs f) (coeffs g) := by
  funext k
  simp [coeffs, pSub]

lemma mul_coeffs (f g : Polynomial Int) : coeffs (f * g) = pMul (coeffs f) (coeffs g) := by
  funext k
  rw [pMul, sum_eq]
  exact (coeff_mul f g k).trans
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j) k)

lemma pow_coeffs (f : Polynomial Int) (n : Nat) : coeffs (f ^ n) = pPow (coeffs f) n := by
  induction n with
  | zero => simpa [pPow] using const_coeffs 1
  | succ n ih => rw [pow_succ, mul_coeffs, ih, pPow]

lemma inv_coeffs (p : Nat) (f g : Polynomial Int) :
    coeffs (f ^ p - f * (f - g) ^ (p - 1)) = affineInv p (coeffs f) (coeffs g) := by
  rw [sub_coeffs, mul_coeffs, pow_coeffs, pow_coeffs, sub_coeffs, affineInv]

lemma mod_coeffs (p : Nat) (f g : Polynomial Int) :
    pModEq (p : Int) (coeffs f) (coeffs g) ↔
      f.map (Int.castRingHom (ZMod p)) = g.map (Int.castRingHom (ZMod p)) := by
  rw [pModEq, Polynomial.ext_iff]
  apply forall_congr'
  intro k
  rw [coeff_map, coeff_map]
  change (p : Int) ∣ (f.coeff k - g.coeff k) ↔
    (f.coeff k : ZMod p) = (g.coeff k : ZMod p)
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma affine_power (k : Nat) :
    mPow (cox 2) k = (1 + 2 * (k : Int), -(2 * (k : Int)), 2 * (k : Int), 1 - 2 * (k : Int)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mPow, ih]
    simp [cox, mMul, s1, s2, Nat.cast_succ]
    ring <;> simp

lemma indefinite_growth (k : Nat) :
    (k : Int) + 1 ≤ (mPow (cox 3) k).1 ∧
    -(mPow (cox 3) k).1 ≤ (mPow (cox 3) k).2.1 ∧ (mPow (cox 3) k).2.1 ≤ 0 := by
  induction k with
  | zero => norm_num [mPow, mId]
  | succ k ih =>
    obtain ⟨ha, hab, hb⟩ := ih
    let A := mPow (cox 3) k
    change (k : Int) + 1 ≤ A.1 at ha
    change -A.1 ≤ A.2.1 at hab
    change A.2.1 ≤ 0 at hb
    rw [mPow]
    change ((k + 1 : Nat) : Int) + 1 ≤ A.1 * 8 + A.2.1 * 3 ∧
      -(A.1 * 8 + A.2.1 * 3) ≤ A.1 * (-3) + A.2.1 * (-1) ∧
      A.1 * (-3) + A.2.1 * (-1) ≤ 0
    omega

lemma centered (p : Nat) [Fact (Nat.Prime p)] (f : Polynomial (ZMod p)) :
    f ^ p - f * (f - 1) ^ (p - 1) = 1 - (f - 1) ^ (p - 1) := by
  have hp : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
  have hpow : (f - 1) ^ p = (f - 1) ^ (p - 1) * (f - 1) := by
    calc
      _ = (f - 1) ^ ((p - 1) + 1) := congrArg (fun n : Nat => (f - 1) ^ n) (by omega)
      _ = _ := pow_succ _ _
  have hf : (f - 1) ^ p = f ^ p - 1 := by
    simpa only [one_pow] using sub_pow_char (p := p) f (1 : Polynomial (ZMod p))
  rw [hpow] at hf
  have h : f ^ p = (f - 1) ^ (p - 1) * (f - 1) + 1 := (eq_sub_iff_add_eq.mp hf).symm
  rw [h]
  ring

lemma affine_invariants (p : Nat) (hp : IsPrimeNat p) (ho : p % 2 = 1) :
    pModEq (p : Int) (affineInv p (pSub (pConst 2) pVar) (pConst 1))
        (affineInv p pVar (pConst 1)) ∧
    affineInv p pVar (pSub (pAdd pVar pVar) (pConst 1)) = affineInv p pVar (pConst 1) ∧
    ¬ pModEq (p : Int) (affineInv p pVar (pConst 1)) pZero ∧
    affineInv p (pSub (pConst 2) pVar) (pConst 1) ≠ affineInv p pVar (pConst 1) := by
  have hprime : Nat.Prime p := Nat.prime_def_lt.mpr ⟨hp.1, fun d h hd =>
    (hp.2 d hd).resolve_right (ne_of_lt h)⟩
  letI : Fact (Nat.Prime p) := ⟨hprime⟩
  have he : Even (p - 1) := by
    refine ⟨p / 2, ?_⟩
    omega
  have hpos : p - 1 ≠ 0 := by have := hp.1; omega
  simp only [← const_coeffs, ← var_coeffs, ← sub_coeffs, ← add_coeffs, ← inv_coeffs,
    ← zero_coeffs, mod_coeffs, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_zero, Polynomial.map_C, Int.coe_castRingHom,
    Int.cast_ofNat, Int.cast_one, map_ofNat, map_one, Polynomial.map_ofNat, Polynomial.map_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [centered, centered]
    rw [show 2 - (X : Polynomial (ZMod p)) - 1 = -(X - 1) by ring, he.neg_pow]
  · rw [show (X : Polynomial Int) - (X + X - 1) = -(X - 1) by ring, he.neg_pow]
  · rw [centered]
    intro h
    have hv := congrArg (Polynomial.eval (1 : ZMod p)) h
    simpa [hpos] using hv
  · intro h
    have hv := congrArg (fun f : Poly => f 0) h
    have hb : (2 : Int) ^ 2 ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp.1
    have hp0 : p ≠ 0 := by have := hp.1; omega
    norm_num [coeffs, coeff_zero_eq_eval_zero, hp0] at hv hb
    omega

end OMA.P_mo_258493

open OMA.P_mo_258493

theorem OMA.solution : type_of% @OMA.S_mo_258493.main := by
  refine ⟨?_, ⟨affine_power, ?_, by unfold matModEq; decide, ?_⟩, affine_invariants, ?_, ?_⟩
  · intro m
    simp [mMul, s1, s2, mId, mDet, cox, cartanForm, actVec]
    repeat' apply And.intro
    all_goals intros; first | trivial | ring
  · intro k hk h
    have hfirst := congrArg Prod.fst ((affine_power k).symm.trans h)
    change 1 + 2 * (k : Int) = 1 at hfirst
    omega
  · intro p _ hp k
    rw [affine_power]
    have hc : p.Coprime 2 := Nat.coprime_two_right.mpr (by rw [Nat.odd_iff]; exact hp)
    change ((p : Int) ∣ 1 + 2 * (k : Int) - 1) ∧
      ((p : Int) ∣ -(2 * (k : Int)) - 0) ∧ ((p : Int) ∣ 2 * (k : Int) - 0) ∧
      ((p : Int) ∣ 1 - 2 * (k : Int) - 1) ↔ p ∣ k
    have hl : 1 - 2 * (k : Int) - 1 = -(2 * (k : Int)) := by ring
    have hd : (p : Int) ∣ 2 * (k : Int) ↔ p ∣ 2 * k := by
      exact_mod_cast (Int.natCast_dvd_natCast (m := p) (n := 2 * k))
    simp only [hl, add_sub_cancel_left, sub_zero, Int.dvd_neg, hd, and_self]
    rw [Nat.mul_comm 2 k, hc.dvd_mul_right]
  · refine ⟨?_, by unfold matModEq; decide, ⟨by unfold matModEq; decide, ?_⟩, ⟨by unfold matModEq; decide, ?_⟩, ⟨by unfold matModEq; decide, ?_⟩⟩
    · intro k hk h
      have hg := (indefinite_growth k).1
      rw [h] at hg
      change (k : Int) + 1 ≤ 1 at hg
      omega
    all_goals intro k hlo hhi; interval_cases k <;> unfold matModEq <;> decide
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [← const_coeffs, ← var_coeffs, ← sub_coeffs, ← pow_coeffs]
      apply (mod_coeffs 3 _ _).2
      have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
        change C (3 : ZMod 3) = 0
        rw [show (3 : ZMod 3) = 0 by decide, map_zero]
      simp [Polynomial.map_sub, Polynomial.map_pow, h3]
    · simp only [← const_coeffs, ← var_coeffs, ← mul_coeffs, ← sub_coeffs, ← pow_coeffs]
      apply (mod_coeffs 3 _ _).2
      have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
        change C (3 : ZMod 3) = 0
        rw [show (3 : ZMod 3) = 0 by decide, map_zero]
      simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, h3]
    · intro h
      have hh := congrArg (fun f : Poly => f 0) h
      norm_num [pPow, pMul, natSum, pSub, pConst, pVar] at hh
    · intro v
      exact ⟨-(v.1 * v.2), by unfold cartanForm; ring⟩
    · intro v
      exact ⟨v.2, by simp [s1, actVec]; ring⟩
    · intro v
      exact ⟨v.1, by simp [s2, actVec]; ring⟩
