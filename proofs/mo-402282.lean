import OMAStatements.S_mo_402282
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic

/-!
# Proof of mo-402282 (Rational points on x^n + y^n = 1 for 4 ∣ n)

Writing `n = 4 * k` with `k > 0`, any nonzero solution `(x, y) ∈ ℚ²` to `x^n + y^n = 1`
gives `(x^k)^4 + (y^k)^4 = 1`, which after clearing denominators contradicts Mathlib's
`fermatLastTheoremFour : FermatLastTheoremFor 4`. Hence `x = 0` or `y = 0`, and since `n`
is positive and even, the remaining variable must be `±1`.
-/

namespace OMA.P_mo_402282

private lemma pow_four_natAbs_rat (z : ℤ) : ((z.natAbs : ℕ) : ℚ) ^ 4 = (z : ℚ) ^ 4 := by
  have hq : ((z.natAbs : ℕ) : ℚ) ^ 2 = (z : ℚ) ^ 2 := by
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (Int.cast (R := ℚ)) (Int.natAbs_sq z)
  calc
    ((z.natAbs : ℕ) : ℚ) ^ 4 = (((z.natAbs : ℕ) : ℚ) ^ 2) ^ 2 := by ring
    _ = ((z : ℚ) ^ 2) ^ 2 := by rw [hq]
    _ = (z : ℚ) ^ 4 := by ring

private lemma even_pow_eq_one_iff {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n) (z : ℚ) :
    z ^ n = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro hz
    have hpow : |z| ^ n = 1 := by rw [← abs_pow, hz, abs_one]
    have habs : |z| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg z) hn_pos.ne').mp hpow
    exact (abs_eq zero_le_one).mp habs
  · rintro (rfl | rfl)
    · exact one_pow n
    · exact hn_even.neg_one_pow

theorem main_proof : type_of% @OMA.S_mo_402282.main := by
  intro n hn_pos h4 x y
  obtain ⟨k, hk⟩ := h4
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    simp at hk
    omega
  have hn_even : Even n := by
    rw [hk]
    exact even_iff_two_dvd.mpr ⟨2 * k, by ring⟩
  constructor
  · intro hxy
    by_cases hx0 : x = 0
    · left
      refine ⟨hx0, ?_⟩
      rw [hx0, zero_pow hn_pos.ne', zero_add] at hxy
      exact (even_pow_eq_one_iff hn_pos hn_even y).mp hxy
    · by_cases hy0 : y = 0
      · right
        refine ⟨hy0, ?_⟩
        rw [hy0, zero_pow hn_pos.ne', add_zero] at hxy
        exact (even_pow_eq_one_iff hn_pos hn_even x).mp hxy
      · exfalso
        let u : ℚ := x ^ k
        let v : ℚ := y ^ k
        have hu0 : u ≠ 0 := pow_ne_zero k hx0
        have hv0 : v ≠ 0 := pow_ne_zero k hy0
        have huv : u ^ 4 + v ^ 4 = 1 := by
          dsimp [u, v]
          rw [← pow_mul, ← pow_mul, mul_comm k 4, ← hk]
          exact hxy
        let A : ℕ := u.num.natAbs * v.den
        let B : ℕ := v.num.natAbs * u.den
        let C : ℕ := u.den * v.den
        have hA : A ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hu0)) v.den_nz
        have hB : B ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hv0)) u.den_nz
        have hC : C ≠ 0 := mul_ne_zero u.den_nz v.den_nz
        have hu_eq : u = (u.num : ℚ) / (u.den : ℚ) := (Rat.num_div_den u).symm
        have hv_eq : v = (v.num : ℚ) / (v.den : ℚ) := (Rat.num_div_den v).symm
        have hud : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
        have hvd : (v.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v.den_nz
        have hq : ((A ^ 4 + B ^ 4 : ℕ) : ℚ) = ((C ^ 4 : ℕ) : ℚ) := by
          push_cast [A, B, C]
          rw [mul_pow, mul_pow, pow_four_natAbs_rat, pow_four_natAbs_rat]
          calc
            (u.num : ℚ) ^ 4 * (v.den : ℚ) ^ 4 + (v.num : ℚ) ^ 4 * (u.den : ℚ) ^ 4
              = ((u.den : ℚ) ^ 4 * (v.den : ℚ) ^ 4) *
                  (((u.num : ℚ) / (u.den : ℚ)) ^ 4 + ((v.num : ℚ) / (v.den : ℚ)) ^ 4) := by
                field_simp
            _ = ((u.den : ℚ) ^ 4 * (v.den : ℚ) ^ 4) * (u ^ 4 + v ^ 4) := by
                rw [← hu_eq, ← hv_eq]
            _ = ((u.den : ℚ) ^ 4 * (v.den : ℚ) ^ 4) * 1 := by rw [huv]
            _ = ((u.den : ℚ) * (v.den : ℚ)) ^ 4 := by ring
        have hnat : A ^ 4 + B ^ 4 = C ^ 4 := by exact_mod_cast hq
        exact fermatLastTheoremFour A B C hA hB hC hnat
  · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
    · rw [zero_pow hn_pos.ne', zero_add]
      exact (even_pow_eq_one_iff hn_pos hn_even y).mpr hy
    · rw [zero_pow hn_pos.ne', add_zero]
      exact (even_pow_eq_one_iff hn_pos hn_even x).mpr hx

end OMA.P_mo_402282

theorem OMA.solution : type_of% @OMA.S_mo_402282.main :=
  OMA.P_mo_402282.main_proof
