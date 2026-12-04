import OMAStatements.S_arxiv_1801_01878
import Mathlib

/-!
Coefficient n of the left side is the image of the complex number
sum over k < 4 of i ^ (-α k) i ^ (k n) / 4 times coeff n ψ. With w = i ^ (n - α) this number is
(1 + w + w ^ 2 + w ^ 3) / 4 and w ^ 4 = 1. If n = α mod 4 then w = 1 and the sum is 1; otherwise
w = i ^ ((n - α) mod 4) is not 1, and (w - 1) times the geometric sum is w ^ 4 - 1 = 0.
-/

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_01878.main := by
  intro R _ _ ψ α
  ext n
  rw [coeff_mk, map_sum]
  simp_rw [coeff_C_mul, coeff_rescale]
  have hterm : ∀ k : ℕ, Complex.I ^ (-α * (k : ℤ)) / 4 * (Complex.I ^ k) ^ n =
      (Complex.I ^ ((n : ℤ) - α)) ^ k / 4 := by
    intro k
    rw [div_mul_eq_mul_div, ← pow_mul, ← zpow_natCast Complex.I (k * n),
      ← zpow_add₀ Complex.I_ne_zero,
      show -α * (k : ℤ) + ((k * n : ℕ) : ℤ) = ((n : ℤ) - α) * (k : ℤ) by push_cast; ring,
      zpow_mul, zpow_natCast]
  have hw4 : (Complex.I ^ ((n : ℤ) - α)) ^ 4 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, Complex.I_pow_four,
      one_zpow]
  have hsc : ∑ k ∈ Finset.range 4, Complex.I ^ (-α * (k : ℤ)) / 4 * (Complex.I ^ k) ^ n =
      if (n : ℤ) ≡ α [ZMOD 4] then 1 else 0 := by
    rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.sum_div]
    split_ifs with h
    · have h0 : ((n : ℤ) - α) % 4 = 0 := by
        unfold Int.ModEq at h
        omega
      rw [Complex.I_zpow_eq_zpow_mod, h0, zpow_zero]
      norm_num
    · have hs : ((n : ℤ) - α) % 4 = 1 ∨ ((n : ℤ) - α) % 4 = 2 ∨ ((n : ℤ) - α) % 4 = 3 := by
        unfold Int.ModEq at h
        omega
      have hw : Complex.I ^ ((n : ℤ) - α) ≠ 1 := by
        rw [Complex.I_zpow_eq_zpow_mod]
        rcases hs with hs | hs | hs
        · rw [hs, zpow_one]
          intro h1
          have := congrArg Complex.re h1
          simp at this
        · rw [hs, zpow_ofNat, Complex.I_sq]
          norm_num
        · rw [hs, zpow_ofNat, Complex.I_pow_three]
          intro h1
          have := congrArg Complex.re h1
          simp at this
      have hgeom := mul_geom_sum (Complex.I ^ ((n : ℤ) - α)) 4
      rw [hw4, sub_self] at hgeom
      rw [(mul_eq_zero.1 hgeom).resolve_left (sub_ne_zero.2 hw), zero_div]
  have key : ∀ k : ℕ, algebraMap ℂ R (Complex.I ^ (-α * (k : ℤ)) / 4) *
      (algebraMap ℂ R (Complex.I ^ k) ^ n * coeff n ψ) =
      algebraMap ℂ R (Complex.I ^ (-α * (k : ℤ)) / 4 * (Complex.I ^ k) ^ n) * coeff n ψ :=
    fun k => by rw [map_mul, map_pow (algebraMap ℂ R) (Complex.I ^ k) n, mul_assoc]
  rw [Finset.sum_congr rfl (fun k _ => key k), ← Finset.sum_mul, ← map_sum, hsc]
  split_ifs <;> simp
