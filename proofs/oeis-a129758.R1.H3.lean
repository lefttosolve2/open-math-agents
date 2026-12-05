import OMAReductions.R_oeis_a129758_R1

-- Step oeis-a129758.R1.H3: hypothesis H3 of reduction oeis-a129758.R1
-- Credit: @sbkoth
-- H3 := ∀ᶠ N : ℕ in atTop,   (N : ℝ) ^ 2 / 2 ≤ ((∑ n ∈ Finset.Icc 1 N, prime (n + 2) : ℕ) : ℝ)
-- Elementary: prime (n + 2) = nth Prime (n + 1) ≥ n, and 2 * (1 + ... + N) ≥ N ^ 2; holds for every N.

namespace OMA.A129758H3

lemma sq_le_two_sum (N : ℕ) : N * N ≤ 2 * ∑ n ∈ Finset.Icc 1 N, n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    nlinarith

lemma le_prime_shift (n : ℕ) : n ≤ OMA.S_oeis_a129758.prime (n + 2) := by
  unfold OMA.S_oeis_a129758.prime
  have := Nat.add_two_le_nth_prime (n + 2 - 1)
  omega

end OMA.A129758H3

theorem OMA.solution : OMA.R_oeis_a129758_R1.H3 := by
  refine Filter.Eventually.of_forall (fun N => ?_)
  have hsum : ∑ n ∈ Finset.Icc 1 N, n ≤
      ∑ n ∈ Finset.Icc 1 N, OMA.S_oeis_a129758.prime (n + 2) :=
    Finset.sum_le_sum (fun n _ => OMA.A129758H3.le_prime_shift n)
  have h1 : N * N ≤ 2 * ∑ n ∈ Finset.Icc 1 N, OMA.S_oeis_a129758.prime (n + 2) :=
    le_trans (OMA.A129758H3.sq_le_two_sum N) (by omega)
  generalize (∑ n ∈ Finset.Icc 1 N, OMA.S_oeis_a129758.prime (n + 2)) = S at h1 ⊢
  have h2 : ((N * N : ℕ) : ℝ) ≤ ((2 * S : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  have h3 : (N : ℝ) ^ 2 = (N : ℝ) * N := sq _
  rw [h3]
  linarith
