import OMAStatements.S_mo_464059

-- Reduction mo-464059.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_464059_R1

open OMA.S_mo_464059

def H1 : Prop := (∀ a b c d t : ℝ, possible a b c d t ↔
      a^2 ≤ 1 ∧ d^2 ≤ 1 ∧ t^2 ≤ 1 ∧ determinant a b t = 0 ∧ determinant d c t = 0)

def H2 : Prop := (∀ a b c d t : ℝ, possible a b c d t → a*b ≠ c*d →
      t = (a^2+b^2-c^2-d^2)/(2*(a*b-c*d)))

def H3 : Prop := (possible 0 (3/5) 0 (3/5) (4/5) ∧ possible 0 (3/5) 0 (3/5) (-4/5))

def H4 : Prop := (∀ n d : ℕ, ∀ G : SimpleGraph (Fin n), determines G (d+2) isUnit ↔ G = ⊤) ∧ (∀ n : ℕ, ∀ G : SimpleGraph (Fin n), determines G 1 isUnit ↔ G.Preconnected) ∧ (∀ n d : ℕ, ∀ G : SimpleGraph (Fin (n+1)), ¬ determines G (d+2) (fun x => x ≠ 0)) ∧ (∀ n : ℕ, ∀ G : SimpleGraph (Fin (n+1)), determines G 1 (fun x => x ≠ 0) ↔
      G.Preconnected ∧ ¬ G.Colorable 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_464059.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_464059_R1
