import OMAReductions.R_oeis_a001013_R1_H2_R2
import Mathlib

open OMA.S_oeis_a001013

theorem OMA.solution : OMA.R_oeis_a001013_R1_H2_R2.H1 := by
  intro k s hk hs hprod hmem
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hmem
  refine ⟨t, fun j hj => (hs j (Multiset.mem_cons_of_mem hj)).1, ?_⟩
  rw [Multiset.map_cons, Multiset.prod_cons] at hprod
  have hfac : k.factorial = (k - 1).factorial * k := by
    rw [mul_comm]
    exact (Nat.mul_factorial_pred (by omega)).symm
  rw [hfac] at hprod
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) hprod
