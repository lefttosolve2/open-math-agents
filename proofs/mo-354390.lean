import OMAStatements.S_mo_354390
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

-- Problem: When is floor(C^n) mod b efficiently computable? (MathOverflow 354390)
-- Credit: @yhay81
-- α^(n+3) - 2α^(n+2) + α^(n+1) - α^n = α^n (α^3 - 2α^2 + α - 1) = 0, so b(n) equals
-- 2 fract(α^(n+2)) + fract(α^n) - fract(α^(n+3)) - fract(α^(n+1)), which lies in (-2, 3).

namespace OMA.P354390

theorem sol :
    ∀ α : ℝ, 0 < α → α ^ 3 - 2 * α ^ 2 + α - 1 = 0 → ∀ n : ℕ,
      ∏ i ∈ Finset.Icc (-2 : ℤ) 3,
        ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋) - i) = 0 := by
  intro α _ hα n
  set b : ℤ := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ with hb
  have hsum : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
    have : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n
        = α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by ring
    rw [this, hα, mul_zero]
  have h3 := Int.floor_le (α ^ (n + 3))
  have h3' := Int.lt_floor_add_one (α ^ (n + 3))
  have h2 := Int.floor_le (α ^ (n + 2))
  have h2' := Int.lt_floor_add_one (α ^ (n + 2))
  have h1 := Int.floor_le (α ^ (n + 1))
  have h1' := Int.lt_floor_add_one (α ^ (n + 1))
  have h0 := Int.floor_le (α ^ n)
  have h0' := Int.lt_floor_add_one (α ^ n)
  have hbR : (b : ℝ) = (⌊α ^ (n + 3)⌋ : ℝ) - 2 * (⌊α ^ (n + 2)⌋ : ℝ) + (⌊α ^ (n + 1)⌋ : ℝ)
      - (⌊α ^ n⌋ : ℝ) := by
    rw [hb]; push_cast; ring
  have hlo : (-2 : ℝ) < b := by rw [hbR]; linarith
  have hhi : (b : ℝ) < 3 := by rw [hbR]; linarith
  have hlo' : (-2 : ℤ) < b := by exact_mod_cast hlo
  have hhi' : b < 3 := by exact_mod_cast hhi
  apply Finset.prod_eq_zero (i := b)
  · rw [Finset.mem_Icc]; omega
  · ring

end OMA.P354390

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := OMA.P354390.sol
