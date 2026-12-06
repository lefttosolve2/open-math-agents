import OMAStatements.S_mo_414995
import Mathlib

/-!
# Proof of mo-414995: Endomorphism rings of two lattices in C

We verify `L ⊆ L'` by doubling the real coordinate, characterize `EndSet L` by testing at `1 ∈ L`,
characterize `EndSet L'` by testing at `1 / 2 ∈ L'`, and separate the two endomorphism sets using
`Complex.I`.
-/

namespace OMA.P_mo_414995

open OMA.S_mo_414995

theorem main_proof : type_of% @OMA.S_mo_414995.main := by
  have hsub : L ⊆ L' := by
    rintro z ⟨m, n, rfl⟩
    refine ⟨2 * m, n, ?_⟩
    push_cast
    ring
  have hendL : ∀ α : ℂ, α ∈ EndSet L ↔ ∃ m n : ℤ, α = (m : ℂ) + (n : ℂ) * Complex.I := by
    intro α
    constructor
    · intro h
      have h1 : (1 : ℂ) ∈ L := ⟨1, 0, by simp⟩
      have h1m : α ∈ L := by simpa using h 1 h1
      exact h1m
    · rintro ⟨m, n, rfl⟩ z ⟨a, b, rfl⟩
      refine ⟨m * a - n * b, m * b + n * a, ?_⟩
      push_cast
      linear_combination (b * n : ℂ) * Complex.I_sq
  have hendL' : ∀ α : ℂ,
      α ∈ EndSet L' ↔ ∃ m n : ℤ, α = (m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I := by
    intro α
    constructor
    · intro h
      have hhalf : ((1 : ℂ) / 2) ∈ L' := ⟨1, 0, by simp⟩
      rcases h ((1 : ℂ) / 2) hhalf with ⟨m, n, hmn⟩
      refine ⟨m, n, ?_⟩
      linear_combination 2 * hmn
    · rintro ⟨m, n, rfl⟩ z ⟨a, b, rfl⟩
      refine ⟨m * a - 4 * n * b, m * b + n * a, ?_⟩
      push_cast
      linear_combination (2 * (b * n : ℂ)) * Complex.I_sq
  have hneq : EndSet L ≠ EndSet L' := by
    intro h
    have hiL : Complex.I ∈ EndSet L := (hendL Complex.I).mpr ⟨0, 1, by simp⟩
    rw [h, hendL'] at hiL
    rcases hiL with ⟨m, n, hmn⟩
    have him := congrArg Complex.im hmn
    simp [Complex.add_im, Complex.mul_im] at him
    have himZ : (1 : ℤ) = 2 * n := Int.cast_injective (α := ℝ) (by simpa using him)
    omega
  exact ⟨hsub, hendL, hendL', hneq⟩

end OMA.P_mo_414995

theorem OMA.solution : type_of% @OMA.S_mo_414995.main := OMA.P_mo_414995.main_proof
