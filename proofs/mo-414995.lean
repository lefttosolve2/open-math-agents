import OMAStatements.S_mo_414995
import Mathlib

open OMA.S_mo_414995 Complex

theorem OMA.mo414995.endL (α : ℂ) : α ∈ EndSet L ↔ ∃ m n : ℤ, α = (m : ℂ) + (n : ℂ) * I := by
  constructor
  · intro h
    obtain ⟨m, n, hmn⟩ := h 1 ⟨1, 0, by simp⟩
    exact ⟨m, n, by simpa using hmn⟩
  · rintro ⟨m, n, rfl⟩ z ⟨a, b, rfl⟩
    refine ⟨m * a - n * b, m * b + n * a, ?_⟩
    push_cast
    ring_nf
    rw [I_sq]
    ring

theorem OMA.mo414995.endL' (α : ℂ) :
    α ∈ EndSet L' ↔ ∃ m n : ℤ, α = (m : ℂ) + ((2 : ℂ) * (n : ℂ)) * I := by
  constructor
  · intro h
    obtain ⟨m, n, hmn⟩ := h ((1 : ℤ) / 2 + (0 : ℤ) * I) ⟨1, 0, by simp⟩
    refine ⟨m, n, ?_⟩
    have : α = 2 * (α * ((1 : ℤ) / 2 + (0 : ℤ) * I)) := by push_cast; ring
    rw [this, hmn]
    ring
  · rintro ⟨m, n, rfl⟩ z ⟨a, b, rfl⟩
    refine ⟨m * a - 4 * n * b, m * b + n * a, ?_⟩
    push_cast
    ring_nf
    rw [I_sq]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_414995.main := by
  refine ⟨?_, OMA.mo414995.endL, OMA.mo414995.endL', ?_⟩
  · rintro z ⟨m, n, rfl⟩
    exact ⟨2 * m, n, by push_cast; ring⟩
  · intro h
    have hI : I ∈ EndSet L := (OMA.mo414995.endL I).mpr ⟨0, 1, by simp⟩
    rw [h, OMA.mo414995.endL'] at hI
    obtain ⟨m, n, hmn⟩ := hI
    have him := congrArg Complex.im hmn
    simp at him
    have h2 : ((1 : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ) := by push_cast; linarith
    have : (1 : ℤ) = 2 * n := Int.cast_injective h2
    omega
