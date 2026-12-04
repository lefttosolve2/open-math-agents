import OMAReductions.R_oeis_a001013_R2
import Mathlib.Tactic
-- Step oeis-a001013.R2.H1: hypothesis H1 of reduction oeis-a001013.R2
-- Credit: @ehsanmok
-- If k - 1 is a part, cancelling (k - 1)! from k! = k * (k - 1)! leaves the factorials of the other
-- parts multiplying to k, so k is a Jordan-Polya number with witness s.erase (k - 1).

open OMA.S_oeis_a001013

theorem OMA.solution : OMA.R_oeis_a001013_R2.H1 := by
  intro k s hk hs hprod hmem
  refine ⟨s.erase (k - 1), fun j hj => (hs j (Multiset.mem_of_mem_erase hj)).1, ?_⟩
  have h1 : (k - 1).factorial * ((s.erase (k - 1)).map Nat.factorial).prod = k.factorial := by
    rw [← Multiset.prod_cons, ← Multiset.map_cons, Multiset.cons_erase hmem, hprod]
  have h2 : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
  have hpos : 0 < (k - 1).factorial := Nat.factorial_pos _
  have := h1.trans h2.symm
  rw [mul_comm k] at this
  exact Nat.eq_of_mul_eq_mul_left hpos this
