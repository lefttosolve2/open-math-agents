import Lean.Elab.Tactic.Omega

namespace TernaryPairedCeiling

def expandingStep (x y : Int) : Prop :=
  3 * y = 4 * x ∨ 3 * y = 4 * x + 7

theorem residue_flips {x y : Int} (step : expandingStep x y) :
    (x + y) % 7 = 0 := by
  rcases step with h | h <;> omega

theorem paired_recurrence (c z w : Int) :
    (∃ y, expandingStep (7*z+c) y ∧ expandingStep y (7*w+c)) ↔
      ∃ d : Int, (d = 0 ∨ d = 3 ∨ d = 4 ∨ d = 7) ∧
        9*w = 16*z+c+d := by
  constructor
  · rintro ⟨y, first, second⟩
    rcases first with h | h <;> rcases second with g | g
    · exact ⟨0, Or.inl rfl, by omega⟩
    · exact ⟨3, Or.inr (Or.inl rfl), by omega⟩
    · exact ⟨4, Or.inr (Or.inr (Or.inl rfl)), by omega⟩
    · exact ⟨7, Or.inr (Or.inr (Or.inr rfl)), by omega⟩
  · rintro ⟨d, h | h | h | h, eq⟩
    · exact ⟨(4*(7*z+c))/3, Or.inl (by omega), Or.inl (by omega)⟩
    · exact ⟨(4*(7*z+c))/3, Or.inl (by omega), Or.inr (by omega)⟩
    · exact ⟨(4*(7*z+c)+7)/3, Or.inr (by omega), Or.inl (by omega)⟩
    · exact ⟨(4*(7*z+c)+7)/3, Or.inr (by omega), Or.inr (by omega)⟩

theorem paired_ceiling (c z w : Int) :
    (∃ y, expandingStep (7*z+c) y ∧ expandingStep y (7*w+c)) ↔
      w = (16*z+c+8)/9 ∧
        (let d := (-(16*z+c)) % 9
         d = 0 ∨ d = 3 ∨ d = 4 ∨ d = 7) := by
  rw [paired_recurrence]
  constructor
  · rintro ⟨d, hd, h⟩
    rcases hd with hd | hd | hd | hd <;> constructor <;> omega
  · rintro ⟨hw, hd⟩
    exact ⟨(-(16*z+c)) % 9, hd, by omega⟩

theorem multiple_of_seven (z w : Int) :
    expandingStep (7*z) (7*w) ↔
      w = (4*z+2)/3 ∧ z % 3 ≠ 1 := by
  constructor
  · intro h
    rcases h with h | h <;> constructor <;> omega
  · rintro ⟨hw, hz⟩
    unfold expandingStep
    omega

#print axioms residue_flips
#print axioms paired_ceiling
#print axioms multiple_of_seven

end TernaryPairedCeiling
