import OMAReductions.R_OeisA243512_conjecture_R1
import Mathlib
namespace OMA.R_OeisA243512_conjecture_R1_H1_R1
def H1 : Prop := ∀ p : ℕ, p.Prime → OeisA243512.a (p + 1) ≠ 0
def H2 : Prop := ∀ p : ℕ, p.Prime → (5 ≤ p → OeisA243512.a ((p + 3) / 2) ≠ 0)
theorem main : H1 → H2 → OMA.R_OeisA243512_conjecture_R1.H1 := by
  intro h1 h2 p hp
  exact ⟨h1 p hp, h2 p hp⟩
end OMA.R_OeisA243512_conjecture_R1_H1_R1
