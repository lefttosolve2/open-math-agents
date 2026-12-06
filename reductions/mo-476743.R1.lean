import OMAStatements.S_mo_476743

-- Reduction mo-476743.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_476743_R1

open OMA.S_mo_476743

def H1 : Prop := (∀ T : Tensor, assemble (evenPart T) (oddPart T) = T)

def H2 : Prop := (∀ e o : Entries 4, AllOrthogonal (assemble e o) ↔ o ∈ (sliceMap e).ker)

def H3 : Prop := (∀ e : Entries 4, 2 ≤ Module.finrank ℝ (sliceMap e).ker)

def H4 : Prop := (∀ e : Entries 4, ‖e 1‖ + ‖e 2‖ + ‖e 3‖ < ‖e 0‖ →
      ∀ w : ℂ, ∃! u : Entries 3, AllOrthogonal (assemble e (completeOdd u w)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_476743.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_476743_R1
