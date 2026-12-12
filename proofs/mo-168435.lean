import OMAStatements.S_mo_168435
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Real OMA.S_mo_168435

theorem OMA.solution : type_of% @OMA.S_mo_168435.main := by
  intro B f hB
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    simp [fieldY, hB]
  · intro t x h _ _
    unfold fieldY
    rw [show t+(1-2*x)*h-h^2+(x+h)^2 = t+x^2+h by ring,
        show x+h-(t+x^2+h) = x-(t+x^2) by ring,
        mul_assoc, ← exp_add]
    congr 2
    ring
  · intro Y hY t x ht
    let z := x-(t+x^2)
    have e := hY.2 (-(z^2)) z (t+x^2) (by simp) ht
    rw [hY.1, neg_add_cancel, zero_add, hB, zero_sub,
        show -(z^2)+(1-2*z)*(t+x^2)-(t+x^2)^2 = t by unfold z; ring,
        show z+(t+x^2) = x by unfold z; ring] at e
    exact e
  · intro n a b
    simp only [sub_add_cancel, pow_two]
