import OMAStatements.S_mo_179414
import Mathlib

open OMA.S_mo_179414 in
-- Componentwise verification: q is a unit imaginary quaternion and phi is the induced embedding of C.
theorem OMA.solution : type_of% @OMA.S_mo_179414.main := by
  intro b c d h
  have q0 : (q b c d).re = 0 := rfl
  have q1 : (q b c d).imI = b := rfl
  have q2 : (q b c d).imJ = c := rfl
  have q3 : (q b c d).imK = d := rfl
  have f0 : ∀ z : ℂ, (φ b c d z).re = z.re := fun z => by simp [φ, q0]
  have f1 : ∀ z : ℂ, (φ b c d z).imI = z.im * b := fun z => by simp [φ, q1]
  have f2 : ∀ z : ℂ, (φ b c d z).imJ = z.im * c := fun z => by simp [φ, q2]
  have f3 : ∀ z : ℂ, (φ b c d z).imK = z.im * d := fun z => by simp [φ, q3]
  have o0 : (1 : Quaternion ℝ).re = 1 := rfl
  have o1 : (1 : Quaternion ℝ).imI = 0 := rfl
  have o2 : (1 : Quaternion ℝ).imJ = 0 := rfl
  have o3 : (1 : Quaternion ℝ).imK = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [q0, q1, q2, q3, o0, o1, o2, o3] <;>
      first | done | ring1 | linear_combination (-1 : ℝ) * h | linear_combination (1 : ℝ) * h
  · intro z w
    ext <;> simp [f0, f1, f2, f3] <;>
      first | done | ring1 | linear_combination (-(z.im * w.im)) * h | linear_combination (z.im * w.im) * h
  · ext <;> simp [f0, f1, f2, f3, o0, o1, o2, o3]
  · intro z hz
    rw [Quaternion.normSq_def', f0, f1, f2, f3]
    have hz2 : z.re * z.re + z.im * z.im = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this
      linarith
    nlinarith
