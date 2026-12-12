import OMAStatements.S_mo_332885
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  constructor
  · exact ⟨⟨1, 1⟩, rfl, by decide⟩
  · intro z h
    rw [Zsqrtd.norm_def] at h
    have e : 3 * z.im * z.im = 3 * (z.im * z.im) := by ring
    rw [e] at h
    have h3 : (z.re * z.re) % 3 = 2 := by omega
    have hc : z.re % 3 = 0 ∨ z.re % 3 = 1 ∨ z.re % 3 = 2 := by omega
    rcases hc with hc | hc | hc <;> simp [Int.mul_emod, hc] at h3
