import OMAStatements.S_arxiv_1903_03869
import Mathlib

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03869.main := by
  intro f r
  ext n
  have ht : ((r % 4).toNat : ℤ) = r % 4 := Int.toNat_of_nonneg (Int.emod_nonneg r (by norm_num))
  generalize (r % 4).toNat = t at ht ⊢
  have hcond : ((n:ℤ) + r) % 4 = 0 ↔ (t + n) % 4 = 0 := by omega
  have hI : ∀ e : ℕ, Complex.I ^ e = Complex.I ^ (e % 4) := by
    intro e
    conv_lhs => rw [← Nat.div_add_mod e 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have h1 : Complex.I ^ (1 * t) * (Complex.I ^ 1) ^ n = Complex.I ^ ((t + n) % 4) := by
    rw [← pow_mul, ← pow_add, hI]; congr 1; omega
  have h2 : Complex.I ^ (2 * t) * (Complex.I ^ 2) ^ n = Complex.I ^ ((2 * ((t + n) % 4)) % 4) := by
    rw [← pow_mul, ← pow_add, hI]; congr 1; omega
  have h3 : Complex.I ^ (3 * t) * (Complex.I ^ 3) ^ n = Complex.I ^ ((3 * ((t + n) % 4)) % 4) := by
    rw [← pow_mul, ← pow_add, hI]; congr 1; omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, coeff_C_mul, coeff_rescale,
    coeff_mk, zero_add, map_zero]
  simp only [hcond]
  have e1 : ∀ (a b : ℂ), a / 4 * (b * coeff n f) = a * b / 4 * coeff n f := by intro a b; ring
  simp only [e1, h1, h2, h3, zero_mul, pow_zero, one_pow]
  have hs : (t + n) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize (t + n) % 4 = s at hs ⊢
  interval_cases s <;> simp <;> ring_nf <;> simp [Complex.I_sq, Complex.I_pow_four, pow_succ] <;> ring
