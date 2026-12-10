import OMAStatements.S_mo_450720
import Mathlib

open OMA.S_mo_450720

open Quaternion

theorem OMA.solution : type_of% @OMA.S_mo_450720.main := by
  have h1 : ∀ q : ℍ[ℝ], (φ q).re = q.re := fun q => rfl
  have h2 : ∀ q : ℍ[ℝ], (φ q).imI = -q.imI := fun q => rfl
  have h3 : ∀ q : ℍ[ℝ], (φ q).imJ = q.imJ := fun q => rfl
  have h4 : ∀ q : ℍ[ℝ], (φ q).imK = q.imK := fun q => rfl
  have i1 : (qi).re = 0 := rfl
  have i2 : (qi).imI = 1 := rfl
  have i3 : (qi).imJ = 0 := rfl
  have i4 : (qi).imK = 0 := rfl
  have hinv : qi⁻¹ = -qi := by
    apply inv_eq_of_mul_eq_one_right
    ext <;> simp [i1, i2, i3, i4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    ext <;> simp [h1, h2, h3, h4] <;> ring
  · intro r q
    ext <;> simp [h1, h2, h3, h4]
  · ext <;> simp [h1, h2, h3, h4]
  · intro p q
    ext <;> simp [h1, h2, h3, h4] <;> ring
  · intro q
    ext <;> simp [h1, h2, h3, h4]
  · intro q
    rw [hinv]
    ext <;> simp [h1, h2, h3, h4, i1, i2, i3, i4] <;> ring
