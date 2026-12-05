import OMAStatements.S_arxiv_2509_02365
import Mathlib

/-!
The weights live in the commutative group of units of the complex numbers. There
`a * b * c * (c * d * e)⁻¹ = 1` is the same as `a * b = d * e`, and `o * i⁻¹ = 1` is the same
as `o = i`; the first clause on the left holds in any group.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_02365.main := by
  intro U Q A cross act invAct φ
  have key : ∀ a b c d e : ℂˣ, a * b * c * (c * d * e)⁻¹ = 1 ↔ a * b = d * e := by
    intro a b c d e
    rw [mul_inv_eq_one, mul_comm (a * b) c, mul_assoc c d e]
    exact mul_right_inj c
  constructor
  · rintro ⟨_, h2, h3⟩
    exact ⟨fun m => (key _ _ _ _ _).mp (h2 m), fun m => mul_inv_eq_one.mp (h3 m)⟩
  · rintro ⟨h2, h3⟩
    exact ⟨fun p => ⟨mul_inv_cancel _, inv_mul_cancel _⟩,
      fun m => (key _ _ _ _ _).mpr (h2 m), fun m => mul_inv_eq_one.mpr (h3 m)⟩
