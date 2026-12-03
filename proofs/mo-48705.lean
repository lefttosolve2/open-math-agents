import OMAStatements.S_mo_48705
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic

namespace D8Trinomial
open Polynomial

lemma cyclotomic_twelve (R : Type*) [CommRing R] :
    cyclotomic 12 R = X ^ 4 - X ^ 2 + 1 := by
  rw [show 12 = 6 * 2 by rfl,
    ← cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide : 2 ∣ 6) R,
    cyclotomic_six]
  simp only [map_add, map_sub, map_pow, map_one, expand_X]
  norm_num [← pow_mul]

lemma cyclotomic_thirtysix (R : Type*) [CommRing R] :
    cyclotomic 36 R = X ^ 12 - X ^ 6 + 1 := by
  rw [show 36 = 12 * 3 by rfl,
    ← cyclotomic_expand_eq_cyclotomic Nat.prime_three (by decide : 3 ∣ 12) R,
    cyclotomic_twelve]
  simp only [map_add, map_sub, map_pow, map_one, expand_X]
  norm_num [← pow_mul]

lemma irreducible_example : Irreducible ((X : (ZMod 7)[X]) ^ 6 + C 2) := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (p := 7) (n := 36) (by decide)
  · refine ⟨X ^ 6 + C 4, ?_⟩
    rw [cyclotomic_thirtysix]
    have ha : C (2 : ZMod 7) + C 4 = (-1 : (ZMod 7)[X]) := by
      rw [← map_add, show (2 : ZMod 7) + 4 = -1 by decide, map_neg, map_one]
    have hm : C (2 : ZMod 7) * C 4 = (1 : (ZMod 7)[X]) := by
      rw [← map_mul, show (2 : ZMod 7) * 4 = 1 by decide, map_one]
    have h : ((X : (ZMod 7)[X]) ^ 6 + C 2) * (X ^ 6 + C 4) =
        X ^ 12 + (C 2 + C 4) * X ^ 6 + C 2 * C 4 := by ring
    rw [ha, hm] at h
    simpa [sub_eq_add_neg] using h.symm
  · rw [natDegree_X_pow_add_C]
    symm
    apply (orderOf_eq_iff (by decide : 0 < 6)).mpr
    constructor
    · decide
    · intro m hm hpos
      interval_cases m <;> decide

end D8Trinomial

/-- The supplied universal reducibility claim fails at a=0,b=2. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by
  intro h
  apply h 0 2
  simpa using D8Trinomial.irreducible_example
