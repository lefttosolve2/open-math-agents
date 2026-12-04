import OMAStatements.S_mo_402282
import Mathlib.NumberTheory.FLT.Four

namespace OMA.P_mo_402282

open OMA.S_mo_402282

private lemma pow_four_eq_one_iff_rat {q : ℚ} : q ^ 4 = 1 ↔ q = 1 ∨ q = -1 := by
  constructor
  · intro h
    have h1 : (q ^ 2 - 1) * (q ^ 2 + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h1 with h2 | h2
    · have h3 : (q - 1) * (q + 1) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact Or.inl (sub_eq_zero.mp h4)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h4)
    · exfalso; nlinarith [sq_nonneg q]
  · rintro (rfl | rfl) <;> norm_num

private lemma pow_even_eq_one_iff_rat {q : ℚ} {n : ℕ} (hn : 0 < n) (heven : Even n) :
    q ^ n = 1 ↔ q = 1 ∨ q = -1 := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 0 < m := by omega
  constructor
  · intro h
    have habs : |q| ^ (m + m) = 1 := by
      rw [← abs_pow, h, abs_one]
    have hq1 : |q| = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : |q| ^ (m + m) < 1 ^ (m + m) := pow_lt_pow_left₀ hlt (abs_nonneg q) (by omega)
        rw [one_pow] at this; linarith
      · have : 1 ^ (m + m) < |q| ^ (m + m) := pow_lt_pow_left₀ hgt zero_le_one (by omega)
        rw [one_pow] at this; linarith
    exact abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp hq1
  · rintro (rfl | rfl)
    · exact one_pow _
    · rw [← two_mul, pow_mul]; norm_num

theorem solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn h4 x y
  obtain ⟨k, rfl⟩ := h4
  have hk : 0 < k := by omega
  have heven : Even (4 * k) := ⟨2 * k, by ring⟩
  constructor
  · intro h
    by_cases hx : x = 0
    · left
      refine ⟨hx, ?_⟩
      rw [hx, zero_pow (by omega), zero_add] at h
      exact (pow_even_eq_one_iff_rat (by omega) heven).mp h
    · by_cases hy : y = 0
      · right
        refine ⟨hy, ?_⟩
        rw [hy, zero_pow (by omega), add_zero] at h
        exact (pow_even_eq_one_iff_rat (by omega) heven).mp h
      · exfalso
        -- Clear denominators: write x = a / c, y = b / c with a, b, c : ℕ nonzero
        let a : ℕ := (x.num.natAbs * y.den) ^ k
        let b : ℕ := (y.num.natAbs * x.den) ^ k
        let c : ℕ := (x.den * y.den) ^ k
        have ha : a ≠ 0 := pow_ne_zero k (mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)) y.den_nz)
        have hb : b ≠ 0 := pow_ne_zero k (mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hy)) x.den_nz)
        have hc : c ≠ 0 := pow_ne_zero k (mul_ne_zero x.den_nz y.den_nz)
        have heq_rat : ((a ^ 4 + b ^ 4 : ℕ) : ℚ) = ((c ^ 4 : ℕ) : ℚ) := by
          have hx_eq : |x| = (x.num.natAbs : ℚ) / (x.den : ℚ) := by
            have hd : |(x.den : ℚ)⁻¹| = (x.den : ℚ)⁻¹ :=
              abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg x.den))
            conv_lhs => rw [← Rat.num_div_den x]
            rw [div_eq_mul_inv, abs_mul, hd, ← div_eq_mul_inv]
            congr 1
            rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
          have hy_eq : |y| = (y.num.natAbs : ℚ) / (y.den : ℚ) := by
            have hd : |(y.den : ℚ)⁻¹| = (y.den : ℚ)⁻¹ :=
              abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg y.den))
            conv_lhs => rw [← Rat.num_div_den y]
            rw [div_eq_mul_inv, abs_mul, hd, ← div_eq_mul_inv]
            congr 1
            rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
          have hpowx : x ^ (4 * k) = |x| ^ (4 * k) := by
            rw [← abs_pow]; exact (abs_of_nonneg (heven.pow_nonneg x)).symm
          have hpowy : y ^ (4 * k) = |y| ^ (4 * k) := by
            rw [← abs_pow]; exact (abs_of_nonneg (heven.pow_nonneg y)).symm
          rw [hpowx, hpowy, hx_eq, hy_eq, div_pow, div_pow] at h
          have hxden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
          have hyden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
          have hclear : (x.num.natAbs : ℚ) ^ (4 * k) * (y.den : ℚ) ^ (4 * k) +
              (y.num.natAbs : ℚ) ^ (4 * k) * (x.den : ℚ) ^ (4 * k) =
              (x.den : ℚ) ^ (4 * k) * (y.den : ℚ) ^ (4 * k) := by
            field_simp [hxden, hyden] at h
            linarith
          simp only [a, b, c, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, ← pow_mul, mul_comm k 4, mul_pow]
          exact hclear
        have heq : a ^ 4 + b ^ 4 = c ^ 4 := Nat.cast_injective heq_rat
        exact fermatLastTheoremFour a b c ha hb hc heq
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · rw [zero_pow (by omega), one_pow, zero_add]
    · rw [zero_pow (by omega), zero_add, (pow_even_eq_one_iff_rat (by omega) heven).mpr (Or.inr rfl)]
    · rw [zero_pow (by omega), one_pow, add_zero]
    · rw [zero_pow (by omega), add_zero, (pow_even_eq_one_iff_rat (by omega) heven).mpr (Or.inr rfl)]

end OMA.P_mo_402282

theorem OMA.solution : type_of% @OMA.S_mo_402282.main :=
  OMA.P_mo_402282.solution
