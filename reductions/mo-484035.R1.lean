import OMAStatements.S_mo_484035

-- Reduction mo-484035.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_484035_R1

open OMA.S_mo_484035

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → (winners n).Nonempty

def H2 : Prop := ∀ n : ℕ, ∀ w ∈ winners n,
    w ⊆ ground n

def H3 : Prop := ∀ n : ℕ, w.Nonempty

def H4 : Prop := ∀ n : ℕ, (ground n \ w).Nonempty ∧ ∀ a : Finset ℕ, a ⊆ ground n → a.Nonempty → (ground n \ a).Nonempty →
      min (variance (stats a)) (variance (stats (ground n \ a))) ≤
      min (variance (stats w)) (variance (stats (ground n \ w)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_484035.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_484035_R1
