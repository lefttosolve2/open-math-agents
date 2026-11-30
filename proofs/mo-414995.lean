import OMAStatements.S_mo_414995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_414995.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro z ⟨m, n, rfl⟩
    refine ⟨2 * m, n, ?_⟩
    push_cast
    ring
  · intro α
    constructor
    · intro h
      have hmem : (1 : ℂ) ∈ OMA.S_mo_414995.L := ⟨1, 0, by simp⟩
      have hα := h (1 : ℂ) hmem
      rw [mul_one] at hα
      exact hα
    · rintro ⟨m, n, rfl⟩
      intro z hz
      rcases hz with ⟨a, b, rfl⟩
      refine ⟨m * a - n * b, m * b + n * a, ?_⟩
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
  · intro α
    constructor
    · intro h
      have hmem : (1 : ℂ) / 2 ∈ OMA.S_mo_414995.L' := ⟨1, 0, by norm_num⟩
      rcases h ((1 : ℂ) / 2) hmem with ⟨m, n, hm⟩
      refine ⟨m, n, ?_⟩
      calc
        α = 2 * (α * (1 / 2)) := by ring
        _ = 2 * ((m : ℂ) / 2 + (n : ℂ) * Complex.I) := by rw [hm]
        _ = (m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I := by ring
    · rintro ⟨m, n, rfl⟩
      intro z hz
      rcases hz with ⟨a, b, rfl⟩
      refine ⟨m * a - 4 * n * b, m * b + n * a, ?_⟩
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
  · intro hEq
    have hi : Complex.I ∈ OMA.S_mo_414995.EndSet OMA.S_mo_414995.L := by
      intro z hz
      rcases hz with ⟨a, b, rfl⟩
      refine ⟨-b, a, ?_⟩
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hi' : Complex.I ∈ OMA.S_mo_414995.EndSet OMA.S_mo_414995.L' := by
      rw [← hEq]
      exact hi
    have hmem : (1 : ℂ) / 2 ∈ OMA.S_mo_414995.L' := ⟨1, 0, by norm_num⟩
    rcases hi' ((1 : ℂ) / 2) hmem with ⟨m, n, hm⟩
    have hrep : Complex.I = (m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I := by
      calc
        Complex.I = 2 * (Complex.I * (1 / 2)) := by ring
        _ = 2 * ((m : ℂ) / 2 + (n : ℂ) * Complex.I) := by rw [hm]
        _ = (m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I := by ring
    have him : (1 : ℝ) = 2 * (n : ℝ) := by
      simpa using congrArg Complex.im hrep
    have hn : (1 : ℤ) = 2 * n := by
      exact_mod_cast him
    omega
