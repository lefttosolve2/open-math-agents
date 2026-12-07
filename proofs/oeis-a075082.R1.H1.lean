import OMAReductions.R_oeis_a075082_R1
import Mathlib

/-!
# Proof of `oeis-a075082.R1.H1`

If `n = ∏ kᵢ!` with `n ≥ 3`, then every `kᵢ < n` (since `kᵢ! ≤ n < n!`), and
`n! = (n-1)! · n = (n-1)! · ∏ kᵢ!` with `2 ≤ n - 1 < n`. For `n = 1` use the empty product.
-/

open OMA.S_oeis_a075082 in
theorem OMA.solution : OMA.R_oeis_a075082_R1.H1 := by
  intro n hn h2 hjp
  obtain ⟨s, hs, hprod⟩ := hjp
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · have h1 : n = 1 := by omega
    subst h1
    exact ⟨0, by simp, by simp⟩
  · refine ⟨(n - 1) ::ₘ s, ?_, ?_⟩
    · intro k hk
      rcases Multiset.mem_cons.mp hk with rfl | hk
      · omega
      · refine ⟨hs k hk, ?_⟩
        by_contra hge
        rw [not_lt] at hge
        have hdvd : k.factorial ∣ n := by
          rw [hprod]
          exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hk)
        have hle : k.factorial ≤ n := Nat.le_of_dvd (by omega) hdvd
        have hnf : n.factorial ≤ k.factorial := Nat.factorial_le hge
        have hpred : 2 ≤ (n - 1).factorial := by
          have := Nat.self_le_factorial (n - 1)
          omega
        have hmul : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
        nlinarith
    · rw [Multiset.map_cons, Multiset.prod_cons, ← hprod, mul_comm]
      exact (Nat.mul_factorial_pred (by omega)).symm
