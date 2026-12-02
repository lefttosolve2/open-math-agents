import OMAStatements.S_mo_400612
import Mathlib

-- For 2 <= n <= 25 no m with 1 <= m <= n has 2^n - 1 dividing 3^m - 1 (bounded check), so any m
-- with 2^n - 1 dividing 3^m - 1 exceeds n.
-- Credit: @t1c1
-- Author: Thomas Ciszek

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  have key : ∀ n ∈ Finset.Icc 2 25, ∀ m ∈ Finset.Icc 1 n, ¬ (2 ^ n - 1) ∣ (3 ^ m - 1) := by
    decide
  intro n m h2 h25 hm hd
  by_contra hlt
  exact key n (Finset.mem_Icc.mpr ⟨h2, h25⟩) m (Finset.mem_Icc.mpr ⟨hm, by omega⟩) hd
