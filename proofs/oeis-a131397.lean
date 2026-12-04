import OMAStatements.S_oeis_a131397

namespace OMA.S_oeis_a131397

lemma a131394_initial_zero : a131394 0 = 0 := by
  rfl

end OMA.S_oeis_a131397

open OMA.S_oeis_a131397

theorem OMA.solution : type_of% @OMA.S_oeis_a131397.main := by
  intro h
  ext m
  change a131394 (m : ℕ) < 0 ↔ ¬ (0 < a131394 (m : ℕ))
  have hn : a131394 (m : ℕ) ≠ 0 := by
    intro hz
    exact (Nat.ne_of_gt m.pos) (h.1 (hz.trans a131394_initial_zero.symm))
  omega
