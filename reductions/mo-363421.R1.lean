import OMAStatements.S_mo_363421

-- Reduction mo-363421.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_363421_R1

open OMA.S_mo_363421

def H1 : Prop := ∀ n : ℕ, IsNilpotent (∑ c : MarkedCycle n, create c)

def H2 : Prop := ∀ n : ℕ, (∀ u : Finset (MarkedCycle n), cycleExp n u ∅ = if Compatible u then 1 else 0)

def H3 : Prop := ∀ n : ℕ, Function.Injective (markedCycles (n := n))

def H4 : Prop := ∀ n : ℕ, (∀ u : Finset (MarkedCycle n), Compatible u → u.biUnion labels = Finset.univ →
      ∃ p : Equiv.Perm (Fin n), markedCycles p = u) ∧ (∀ p : Equiv.Perm (Fin n),
      (markedCycles p).biUnion labels = Finset.univ ∧ cycleExp n (markedCycles p) ∅ = 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_363421.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_363421_R1
