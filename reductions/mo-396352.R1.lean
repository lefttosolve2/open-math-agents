import OMAStatements.S_mo_396352

-- Reduction mo-396352.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_396352_R1

open OMA.S_mo_396352

def H1 : Prop := (∃ (p : Fin 4 → Equiv.Perm (Fin 6)) (w : Fin 4 → ℝ),
      Function.Injective p ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
        (mix p w)^2 = uniform 6)

def H2 : Prop := (∀ (p : Fin 3 → Equiv.Perm (Fin 6)) (w : Fin 3 → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (mix p w)^2 ≠ uniform 6)

def H3 : Prop := ∀ (n k : ℕ), 2 ≤ n → 0 < k → ∀ (p q : Equiv.Perm (Fin n)) (a : ℝ),
      0 ≤ a → a ≤ 1 → (a • p.permMatrix ℝ + (1-a) • q.permMatrix ℝ)^k = uniform n →
      a = 1/2

def H4 : Prop := n ∣ 2^k

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_396352.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_396352_R1
