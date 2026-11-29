import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Associated

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3
-- Credit: @aribradshaw
-- H2 := ∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3.H2 := by
  intro m p hm hp hmp
  rw [Nat.factorization_eq_zero_iff]
  refine Or.inr (Or.inl ?_)
  rw [Nat.descFactorial_eq_prod_range]
  intro hdv
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun j : ℕ => m - j)).1 hdv
  have hi9 : i < 9 := Finset.mem_range.mp hi
  exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < m - i) (by omega : m - i < p) hpi

