import OMAStatements.S_mo_97949
import Mathlib

/-!
# Proof of mo-97949

In the order-two de Bruijn graph over `A`, two length-two words `u` and `v` are
adjacent iff `u 1 = v 0` (witnessed by `![u 0, u 1, v 1]`). Consequently, a
length-two word `w : Fin 2 → A` satisfies `adj u w ∧ adj w v` iff `w 0 = u 1`
and `w 1 = v 0`, which uniquely determines `w = ![u 1, v 0]`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_97949.main := by
  intro A u v
  refine ⟨![u 1, v 0], ⟨⟨![u 0, u 1, v 0], by simp⟩, ⟨![u 1, v 0, v 1], by simp⟩⟩, ?_⟩
  intro w ⟨⟨_, _, ht₁1, ht₁1', _⟩, ⟨_, _, ht₂1, ht₂1', _⟩⟩
  ext i
  fin_cases i
  · simpa using ht₁1'.symm.trans ht₁1
  · simpa using ht₂1.symm.trans ht₂1'
