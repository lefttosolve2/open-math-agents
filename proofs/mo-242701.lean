import OMAStatements.S_mo_242701

/- Crux, the Horner bound:
For every R : Type with CommRing R, LinearOrder R, and IsStrictOrderedRing R,
every a : R with (n : R) < a for every n : ℕ, and every nonzero P : Polynomial ℤ,
1 ≤ |Polynomial.eval₂ (Int.castRingHom R) a P| and
P.coeff 0 = 0 → a ≤ |Polynomial.eval₂ (Int.castRingHom R) a P|.
-/

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.Ring.Abs

open Polynomial

private theorem hornerBound {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (a : R) (ha : ∀ n : ℕ, (n : R) < a)
    (P : Polynomial ℤ) (hP : P ≠ 0) :
    1 ≤ |eval₂ (Int.castRingHom R) a P| ∧
      (P.coeff 0 = 0 → a ≤ |eval₂ (Int.castRingHom R) a P|) := by
  have ha0 : 0 < a := by simpa only [Nat.cast_zero] using ha 0
  have ha1 : 1 < a := by simpa only [Nat.cast_one] using ha 1
  induction P using Polynomial.recOnHorner with
  | M0 => exact (hP rfl).elim
  | MC p c hzero hc ih =>
    have hcoeff : (p + C c).coeff 0 ≠ 0 := by
      simpa only [coeff_add, coeff_C_zero, hzero, zero_add] using hc
    refine ⟨?_, fun hz => (hcoeff hz).elim⟩
    rw [eval₂_add, eval₂_C]
    change 1 ≤ |eval₂ (Int.castRingHom R) a p + (c : R)|
    by_cases hp : p = 0
    · subst p
      rw [eval₂_zero, zero_add, ← Int.cast_abs]
      simpa only [Int.cast_one] using
        (Int.cast_le (R := R)).2 (Int.one_le_abs hc)
    · have hcast : (c.natAbs : R) = |(c : R)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have hcsmall : |(c : R)| + 1 < a := by
        simpa only [Nat.cast_add, Nat.cast_one, hcast] using ha (c.natAbs + 1)
      have hpbig := (ih hp).2 hzero
      have hcadd : 1 + |(c : R)| ≤ a := by
        simpa only [add_comm (1 : R)] using hcsmall.le
      calc
        1 ≤ |eval₂ (Int.castRingHom R) a p| - |(c : R)| :=
          le_sub_iff_add_le.mpr (hcadd.trans hpbig)
        _ ≤ |eval₂ (Int.castRingHom R) a p + (c : R)| := by
          simpa only [abs_neg, sub_neg_eq_add] using
            abs_sub_abs_le_abs_sub (eval₂ (Int.castRingHom R) a p) (-(c : R))
  | MX p hp ih =>
    have hmul : a ≤ |eval₂ (Int.castRingHom R) a (p * X)| := by
      rw [eval₂_mul, eval₂_X, abs_mul, abs_of_pos ha0]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (ih hp).1 ha0.le
    exact ⟨ha1.le.trans hmul, fun _ => hmul⟩

private theorem eqZeroOfEval₂EqZero {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (a : R) (ha : ∀ n : ℕ, (n : R) < a)
    (P : Polynomial ℤ) (hP : eval₂ (Int.castRingHom R) a P = 0) : P = 0 := by
  by_contra hp
  have hb := (hornerBound a ha P hp).1
  rw [hP, abs_zero] at hb
  exact (not_le_of_gt zero_lt_one) hb

theorem OMA.solution : type_of% @OMA.S_mo_242701.main := by
  constructor
  · exact @eqZeroOfEval₂EqZero
  · intro R _ _ _ hdisc a ha d hd
    have ha1 : 1 < a := by simpa only [Nat.cast_one] using ha 1
    have hd1 : 1 < d := hd
    let b := a ^ d
    have hab : a < b := by
      simpa only [pow_one] using pow_lt_pow_right₀ ha1 hd1
    let f := eval₂RingHom (Int.castRingHom R) b
    let S := f.range
    have hb : b ∈ S := RingHom.mem_range.mpr ⟨X, by
      change eval₂ (Int.castRingHom R) b X = b
      simp⟩
    have hcoeff (P : Polynomial ℤ) : (P.comp (X ^ d)).coeff 1 = 0 := by
      calc
        (P.comp (X ^ d)).coeff 1 = ((X * divX P + C (P.coeff 0)).comp (X ^ d)).coeff 1 :=
          congrArg (fun Q : Polynomial ℤ => (Q.comp (X ^ d)).coeff 1)
            (X_mul_divX_add P).symm
        _ = 0 := by
          rw [add_comp, mul_comp, X_comp, C_comp, coeff_add, coeff_X_pow_mul']
          simp only [if_neg (not_le_of_gt hd1), zero_add, coeff_C, Nat.one_ne_zero, if_false]
    have haNot : a ∉ S := by
      intro h
      obtain ⟨P, hP⟩ := RingHom.mem_range.mp h
      have hroot : eval₂ (Int.castRingHom R) a (P.comp (X ^ d) - X) = 0 := by
        simp only [eval₂_sub, eval₂_comp, eval₂_pow, eval₂_X]
        change f P - a = 0
        rw [hP, sub_self]
      have heq : P.comp (X ^ d) = X := sub_eq_zero.mp (eqZeroOfEval₂EqZero a ha _ hroot)
      have hc := congrArg (fun Q : Polynomial ℤ => Q.coeff 1) heq
      simp only [hcoeff P, coeff_X_one, zero_ne_one] at hc
    have ha0 : 0 < a := zero_lt_one.trans ha1
    refine ⟨{x : R | 0 ≤ x ∧ x ∈ S}, fun _ hx => hx.1,
      ⟨le_rfl, S.zero_mem⟩, ⟨zero_le_one, S.one_mem⟩, ?_, ?_, ?_, ?_,
      fun hx => haNot hx.2, ⟨b, ⟨(ha0.trans hab).le, hb⟩, hab⟩⟩
    · intro x hx y hy
      exact ⟨⟨add_nonneg hx.1 hy.1, S.add_mem hx.2 hy.2⟩,
        ⟨mul_nonneg hx.1 hy.1, S.mul_mem hx.2 hy.2⟩⟩
    · intro x hx y hy hxy
      exact ⟨y - x, ⟨sub_nonneg.mpr hxy, S.sub_mem hy.2 hx.2⟩, add_sub_cancel x y⟩
    · intro x hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (fun h => hx0 h.symm)
        exact Or.inr ⟨x - 1, ⟨sub_nonneg.mpr (hdisc x hxpos), S.sub_mem hx.2 S.one_mem⟩,
          sub_add_cancel x 1⟩
    · intro n
      exact ⟨Nat.cast_nonneg n, RingHom.mem_range.mpr ⟨(n : Polynomial ℤ), map_natCast f n⟩⟩
