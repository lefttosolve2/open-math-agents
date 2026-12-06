import OMAStatements.S_mo_93229

-- Reduction mo-93229.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_93229_R1

open OMA.S_mo_93229

def H1 : Prop := (∀ p, act 1 p = p)

def H2 : Prop := (∀ s t p, act (s*t) p = act s (act t p))

def H3 : Prop := fixed = {(0,0)}

def H4 : Prop := ∀ neg, (⋃ q ∈ fixed, basin neg q) ≠ Set.univ

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_93229.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_93229_R1
