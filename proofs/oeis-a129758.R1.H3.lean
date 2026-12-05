import OMAReductions.R_oeis_a129758_R1
import Mathlib

lemma oma_a129758_prime_ge (k : ℕ) : k + 4 ≤ OMA.S_oeis_a129758.prime (k + 1 + 2) := by
  unfold OMA.S_oeis_a129758.prime
  have h1 : k + 1 + 2 - 1 = k + 2 := by omega
  rw [h1]
  have h2 := Nat.add_two_le_nth_prime (k + 2)
  omega

lemma oma_a129758_key (N : ℕ) :
    N * N ≤ 2 * ∑ n ∈ Finset.Icc 1 N, OMA.S_oeis_a129758.prime (n + 2) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have h := oma_a129758_prime_ge k
    nlinarith

theorem OMA.solution : OMA.R_oeis_a129758_R1.H3 := by
  unfold OMA.R_oeis_a129758_R1.H3
  refine Filter.Eventually.of_forall (fun N => ?_)
  have h : (N : ℝ) * (N : ℝ) ≤
      2 * ((∑ n ∈ Finset.Icc 1 N, OMA.S_oeis_a129758.prime (n + 2) : ℕ) : ℝ) := by
    exact_mod_cast oma_a129758_key N
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith [h]
