import OMAStatements.S_mo_235776

-- Reduction mo-235776.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_235776_R1

open OMA.S_mo_235776

def H1 : Prop := (∀ n (p : Fin n → Point) size g, pruned p size g → 3 * edgeCount g ≤ n ^ 2)

def H2 : Prop := (∀ a b c d : Point, sideCertificate a b c d = 4 * turn a b c * turn a b d)

def H3 : Prop := (∀ n (p : Fin n → Point) a b, hullSide p a b ↔ numericalSide p a b)

def H4 : Prop := (∀ n : ℕ, ∃ p q : Label n → Point,
      Function.Injective p ∧ Function.Injective q ∧
      (∀ s t : Finset (Sym2 (Label n)), total p s ≤ total p t ↔ total q s ≤ total q t) ∧
      (∀ k, k ≠ .row 0 → k ≠ .moving → 0 < turn (p (.row 0)) (p .moving) (p k)) ∧
      (∃ i j, turn (q (.row 0)) (q .moving) (q i) < 0 ∧
        0 < turn (q (.row 0)) (q .moving) (q j)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_235776.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_235776_R1
