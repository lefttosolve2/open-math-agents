import Mathlib

namespace TriLower

/-- Equal rays count twice per fully matched edge. Every other ray ends at a
three-corner junction, with at most two rays per junction. -/
theorem perfect_full_edge_budget {six junction boundary full n : ℕ}
    (rays : 6*six+2*junction+2*boundary ≤ 2*full+2*junction)
    (matching : 2*full+2 ≤ n) (outside : 5 ≤ boundary) : 6*six+12 ≤ n := by omega

/-- A sum equal to the positive outer side requires at least two surviving
terms if each individual signed width is strictly below that side. -/
theorem two_unmatched_widths {α : Type*} {A : Finset α} {w : α → ℝ} {D : ℝ}
    (positive : 0<D) (shorter : ∀ i ∈ A, w i < D) (total : ∑ i ∈ A, w i = D) : 2 ≤ A.card := by
  by_contra! small
  rcases Nat.eq_zero_or_pos A.card with zero | pos
  · have e := Finset.card_eq_zero.mp zero
    simp [e] at total
    linarith
  · have one : A.card=1 := by omega
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
    simpa using (shorter i (by simp)).ne (by simpa using total)

end TriLower
#print axioms TriLower.perfect_full_edge_budget
#print axioms TriLower.two_unmatched_widths
