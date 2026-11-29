import OMAStatements.S_oeis_a055191
import Mathlib

namespace OMA.S_oeis_a055191

private theorem stage_pos (n : ℕ) : ∀ x ∈ stage n, 0 < x := by
  induction n with
  | zero =>
    intro x hx
    simp [stage] at hx
    omega
  | succ n ih =>
    intro x hx
    rw [stage, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · rw [nextSegment, List.mem_flatMap] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      have hy' : y ∈ stage n := List.mem_eraseDups.mp hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with rfl | rfl
      · exact List.count_pos_iff.mpr hy'
      · exact ih _ hy'

end OMA.S_oeis_a055191

open OMA.S_oeis_a055191 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055191.main) := by
  intro h
  obtain ⟨n, hn⟩ := h 0
  exact absurd (stage_pos n 0 hn) (lt_irrefl 0)

