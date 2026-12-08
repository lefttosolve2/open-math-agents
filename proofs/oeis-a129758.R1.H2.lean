import OMAReductions.R_oeis_a129758_R1
import Mathlib

lemma oma_a129758_a_le (n : ℕ) : OMA.S_oeis_a129758.a n ≤ OMA.S_oeis_a129758.prime n := by
  have h : OMA.S_oeis_a129758.a n ≤ OMA.S_oeis_a129758.prime n - 1 := by
    unfold OMA.S_oeis_a129758.a
    exact Nat.findGreatest_le _
  omega

lemma oma_a129758_prime_mono (n : ℕ) :
    OMA.S_oeis_a129758.prime n ≤ OMA.S_oeis_a129758.prime (n + 2) := by
  unfold OMA.S_oeis_a129758.prime
  exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)

lemma oma_a129758_sum_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 3 N, OMA.S_oeis_a129758.a n ≤
      ∑ n ∈ Finset.Icc 1 N, OMA.S_oeis_a129758.prime (n + 2) := by
  calc ∑ n ∈ Finset.Icc 3 N, OMA.S_oeis_a129758.a n
      ≤ ∑ n ∈ Finset.Icc 3 N, OMA.S_oeis_a129758.prime (n + 2) :=
        Finset.sum_le_sum (fun n _ =>
          le_trans (oma_a129758_a_le n) (oma_a129758_prime_mono n))
    _ ≤ ∑ n ∈ Finset.Icc 1 N, OMA.S_oeis_a129758.prime (n + 2) :=
        Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by norm_num) le_rfl)

theorem OMA.solution : OMA.R_oeis_a129758_R1.H2 := by
  unfold OMA.R_oeis_a129758_R1.H2
  refine Filter.Eventually.of_forall (fun N => ?_)
  exact_mod_cast oma_a129758_sum_le N
