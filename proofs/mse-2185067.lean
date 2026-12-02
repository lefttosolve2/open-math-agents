import OMAStatements.S_mse_2185067
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2185067.main := by
  intro p hp h2
  haveI := Fact.mk hp
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have w := ZMod.wilsons_lemma (p := p)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
  have e : q + 3 - 1 = (q + 1) + 1 := by omega
  rw [e, Nat.factorial_succ, Nat.factorial_succ] at w
  have e2 : q + 3 - 3 = q := by omega
  rw [e2]
  have c : (q : ZMod (q + 3)) + 3 = 0 := by
    have := ZMod.natCast_self (q + 3)
    push_cast at this
    exact this
  push_cast at w ⊢
  linear_combination w - ((q : ZMod (q + 3)) * (q.factorial : ZMod (q + 3))) * c
