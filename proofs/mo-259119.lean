import OMAStatements.S_mo_259119
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y
  let S : ℝ → ℝ → ℝ := fun a b =>
    ∑' n : ℤ, ∑' m : ℤ,
      Real.exp (-z*Real.sqrt ((m:ℝ)^2+(n:ℝ)^2)) *
        Real.cos ((m:ℝ)*b) * Real.cos ((n:ℝ)*a)
  dsimp [S]
  have hper (k : ℤ) (t : ℝ) : Real.cos ((k : ℝ) * (t + 2 * Real.pi)) = Real.cos ((k : ℝ) * t) := by
    rw [mul_add]
    convert Real.cos_add_int_mul_two_pi ((k : ℝ) * t) k using 1 <;> ring
  have hneg (k : ℤ) (t : ℝ) : Real.cos ((k : ℝ) * (-t)) = Real.cos ((k : ℝ) * t) := by
    rw [mul_neg, Real.cos_neg]
  constructor
  · congr 2
    funext n
    congr 1
    funext m
    tauto
  constructor
  · congr 2
    funext n
    congr 1
    funext m
    rw [hneg n x]
  constructor
  · congr 2
    funext n
    congr 1
    funext m
    tauto
  · congr 2
    funext n
    congr 1
    funext m
    rw [hneg m y]
