import OMAStatements.S_mo_498723
import Mathlib

/-! An element that is not apart from zero equals zero, and zero is not strictly related to itself;
conversely an element different from zero is strictly comparable with it. -/

theorem OMA.solution : type_of% @OMA.S_mo_498723.main := by
  intro R zero strict hirr htri
  ext x
  constructor
  · intro hx
    have hx' : x = zero := by
      by_contra hne
      exact hx hne
    rw [hx']
    exact ⟨hirr zero, hirr zero⟩
  · rintro ⟨h1, h2⟩ hne
    rcases htri x hne with h | h
    · exact h2 h
    · exact h1 h
