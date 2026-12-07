import OMAStatements.S_mo_90314

-- Reduction mo-90314.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_90314_R1

open OMA.S_mo_90314

def H1 : Prop := ∀ a b c : ℕ, (∀ h : PP a b c, MeasurableSet (cell h) ∧
    cell h ⊆ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) ∧
    volume (cell h) = ENNReal.ofReal ((1 / (c+1 : ℝ)) ^ (a*b)))

def H2 : Prop := ∀ a b c : ℕ, (∀ h k : PP a b c, h ≠ k → Disjoint (cell h) (cell k))

def H3 : Prop := ∀ a b c : ℕ, 0 < volume (region a b c)

def H4 : Prop := ∀ a b c : ℕ, volume (region a b c) < ⊤ ∧ (∀ h k : PP a b c,
    volume (cell h) / volume (region a b c) =
    volume (cell k) / volume (region a b c))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_90314.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_90314_R1
