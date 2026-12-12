-- Upstream: statements/mo-295336.lean (declaration OMA.S_mo_295336.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_295336
import Mathlib

open OMA.S_mo_295336

namespace SBmo295336

theorem pell_inv : ∀ n : ℕ, (pellSeq n).1 * (pellSeq n).1 - 2 * ((pellSeq n).2 * (pellSeq n).2) = 1 ∧
    1 ≤ (pellSeq n).1 ∧ 0 ≤ (pellSeq n).2
  | 0 => by simp [pellSeq]
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := pell_inv n
    simp only [pellSeq]
    refine ⟨by linear_combination h1, by linarith, by linarith⟩

theorem sq_two {k : Type} [Field k] (s : k) (h2 : (2 : k) ≠ 0) (hs : s * s = 2) : s ≠ 0 := by
  rintro rfl
  simp at hs
  exact h2 hs.symm

theorem split {k : Type} [Field k] (s u v : k) (hs : s * s = 2) (h : u * u - 2 * (v * v) = 0) :
    u = s * v ∨ u = -s * v := by
  have : (u - s * v) * (u + s * v) = 0 := by linear_combination h - v * v * hs
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

theorem not_pe1 {k : Type} [Field k] (s : k) (h2 : (2 : k) ≠ 0) (hs : s * s = 2) :
    ¬ projEq1 (s, (1 : k)) (-s, 1) := by
  intro h
  simp only [projEq1, mul_one] at h
  have : (2 : k) * s = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h'
  · exact h2 h'
  · exact sq_two s h2 hs h'

end SBmo295336

open SBmo295336 in
theorem OMA.solution : type_of% @OMA.S_mo_295336.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ u v
    simp only [pellHom, pellParam]
    ring
  · intro k _ s h2 hs
    refine ⟨?_, ?_, not_pe1 s h2 hs, ?_⟩
    · intro h
      exact not_pe1 s h2 hs h.1
    · intro X Y _ h
      simp only [pellHom, mul_zero, sub_zero] at h
      rcases split s X Y hs h with h1 | h1
      · left
        refine ⟨by rw [h1]; ring, by ring, by ring⟩
      · right
        refine ⟨by rw [h1]; ring, by ring, by ring⟩
    · intro u v _ h
      simp only [pellParam] at h
      rcases split s u v hs h with h1 | h1
      · left
        simp only [projEq1]
        rw [h1]; ring
      · right
        simp only [projEq1]
        rw [h1]; ring
  · intro n
    obtain ⟨h1, h2, h3⟩ := pell_inv n
    refine ⟨h1, ?_⟩
    simp only [pellSeq]
    linarith
  · intro R _ u v
    simp only [tacHom, tacParam]
    ring
  · intro k _ u v h2 hu hv hA
    simp only [tacParam]
    have hA2 : u ^ 2 - v ^ 2 * 2 ≠ 0 := by
      intro h; apply hA; linear_combination h
    have hA3 : u * u - 2 * (v * v) ≠ 0 := hA
    have key : 2 * u ^ 2 * ((u ^ 2 - v ^ 2 * 2) * (u ^ 2 - v ^ 2 * 2)⁻¹) = 2 * u ^ 2 := by
      rw [mul_inv_cancel₀ hA2, mul_one]
    field_simp
    linear_combination key
  · intro k _ h2
    refine ⟨by simp [tacHom], ?_⟩
    intro X Y _ h
    simp only [tacHom, mul_zero, add_zero, sub_zero] at h
    have hX : X = 0 := by
      rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' h2
      · simpa using h'
    subst hX
    refine ⟨by ring, by ring, by ring⟩
  · intro k _ s h2 hs
    refine ⟨?_, ?_, not_pe1 s h2 hs, ?_⟩
    · simp only [tacParam]
      rw [hs]; ring
    · simp only [tacParam]
      rw [neg_mul_neg, hs]; ring
    · intro u v _ h
      simp only [tacParam] at h
      have h' : u * u - 2 * (v * v) = 0 := mul_self_eq_zero.1 h
      rcases split s u v hs h' with h1 | h1
      · left
        simp only [projEq1]
        rw [h1]; ring
      · right
        simp only [projEq1]
        rw [h1]; ring
  · intro n
    obtain ⟨h1, h2, h3⟩ := pell_inv n
    simp only [tacIntSeq]
    refine ⟨by linear_combination (pellSeq n).2 * (pellSeq n).2 * h1, ?_⟩
    simp only [pellSeq]
    linarith
