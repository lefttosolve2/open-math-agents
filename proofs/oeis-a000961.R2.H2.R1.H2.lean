import OMAReductions.R_oeis_a000961_R2_H2_R1
import Mathlib

open Finset

private lemma prod_le_prod_sub_one_add_sum (T : Finset ℕ) (h1 : ∀ r ∈ T, 1 ≤ r) :
    (∏ r ∈ T, (r : ℤ)) ≤
      (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert m T' hm ih =>
    have h1' : ∀ r ∈ T', 1 ≤ r := fun r hr => h1 r (mem_insert_of_mem hr)
    have ih' := ih h1'
    have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast h1 m (mem_insert_self m T')
    have hA_le_N : (∏ r ∈ T', ((r : ℤ) - 1)) ≤ ∏ r ∈ T', (r : ℤ) := by
      apply Finset.prod_le_prod
      · intro r hr
        have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast h1' r hr
        omega
      · intro r _; omega
    rw [Finset.prod_insert hm, Finset.prod_insert (f := fun r : ℕ => ((r : ℤ) - 1)) hm,
      OMA.R_oeis_a000961_R2.deletion_sum_insert T' m hm]
    calc (m : ℤ) * ∏ r ∈ T', (r : ℤ)
        ≤ (m : ℤ) * ((∏ r ∈ T', ((r : ℤ) - 1)) + ∑ r ∈ T', ∏ q ∈ T'.erase r, (q : ℤ)) :=
          mul_le_mul_of_nonneg_left ih' (by omega)
      _ = ((m : ℤ) - 1) * (∏ r ∈ T', ((r : ℤ) - 1)) +
            ((∏ r ∈ T', (r : ℤ)) + (m : ℤ) * ∑ r ∈ T', ∏ q ∈ T'.erase r, (q : ℤ)) -
            ((∏ r ∈ T', (r : ℤ)) - ∏ r ∈ T', ((r : ℤ) - 1)) := by ring
      _ ≤ ((m : ℤ) - 1) * (∏ r ∈ T', ((r : ℤ) - 1)) +
            ((∏ r ∈ T', (r : ℤ)) + (m : ℤ) * ∑ r ∈ T', ∏ q ∈ T'.erase r, (q : ℤ)) := by linarith

theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  intro T _ hall
  exact prod_le_prod_sub_one_add_sum T (fun r hr => (hall r hr).1.one_le)
