import OMAStatements.S_mo_354390
import Mathlib.Tactic

namespace D7Floor354390

lemma floor_range (x₀ x₁ x₂ x₃ : ℝ) (he : x₃ - 2*x₂ + x₁ - x₀ = 0) :
    -1 ≤ (⌊x₃⌋ - 2*⌊x₂⌋ + ⌊x₁⌋ - ⌊x₀⌋ : ℤ) ∧
      (⌊x₃⌋ - 2*⌊x₂⌋ + ⌊x₁⌋ - ⌊x₀⌋ : ℤ) ≤ 2 := by
  have h₀ := Int.floor_le x₀
  have h₁ := Int.floor_le x₁
  have h₂ := Int.floor_le x₂
  have h₃ := Int.floor_le x₃
  have g₀ := Int.lt_floor_add_one x₀
  have g₁ := Int.lt_floor_add_one x₁
  have g₂ := Int.lt_floor_add_one x₂
  have g₃ := Int.lt_floor_add_one x₃
  have hl : (-2 : ℝ) < ((⌊x₃⌋ - 2*⌊x₂⌋ + ⌊x₁⌋ - ⌊x₀⌋ : ℤ) : ℝ) := by
    push_cast
    linarith
  have hu : (((⌊x₃⌋ - 2*⌊x₂⌋ + ⌊x₁⌋ - ⌊x₀⌋ : ℤ) : ℝ)) < 3 := by
    push_cast
    linarith
  have hl' : (-2 : ℤ) < (⌊x₃⌋ - 2*⌊x₂⌋ + ⌊x₁⌋ - ⌊x₀⌋ : ℤ) := by exact_mod_cast hl
  have hu' : (⌊x₃⌋ - 2*⌊x₂⌋ + ⌊x₁⌋ - ⌊x₀⌋ : ℤ) < 3 := by exact_mod_cast hu
  omega

lemma root : ∀ α : ℝ, 0 < α → α ^ 3 - 2 * α ^ 2 + α - 1 = 0 → ∀ n : ℕ,
      ∏ i ∈ Finset.Icc (-2 : ℤ) 3,
        ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋) - i) = 0 := by
  intro α hα he n
  have hr : α^(n+3)-2*α^(n+2)+α^(n+1)-α^n = 0 := by
    calc
      _ = α^n*(α^3-2*α^2+α-1) := by simp only [pow_add, pow_one]; ring
      _ = 0 := by rw [he, mul_zero]
  have hd := floor_range (α^n) (α^(n+1)) (α^(n+2)) (α^(n+3)) hr
  apply Finset.prod_eq_zero (i := ⌊α^(n+3)⌋-2*⌊α^(n+2)⌋+⌊α^(n+1)⌋-⌊α^n⌋)
  · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · exact sub_self _

end D7Floor354390

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := D7Floor354390.root
