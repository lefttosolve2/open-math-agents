import OMAReductions.R_oeis_a391538_R1

/-!
The opponent always selects a chest with the smallest current total.
The sum of all chest totals plus the value of the unused coins is invariant.
Each updated chest therefore stays below the claimed upper bound.
The least-total strategy for the 2025-coin instance is due to
Fabien Nießen and Silas Rathke (MATH+ Advent Calendar, 2025).
-/

namespace OMA.ChestGameUpperBound

open OMA.S_oeis_a391538

private theorem sum_update (score : Fin 3 → ℕ) (i : Fin 3) (coin : ℕ) :
    (∑ j, Function.update score i (score i + coin) j) = (∑ j, score j) + coin := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> omega

private theorem bound_for_strategy {target : ℕ} {coins : Finset ℕ} {score : Fin 3 → ℕ}
    (strategy : CanForce target coins score) (largest total : ℕ) :
    (∀ coin ∈ coins, coin ≤ largest) →
    (∑ i, score i) + (∑ coin ∈ coins, coin) = total →
    (∀ i, 3 * score i ≤ total + 2 * largest) →
    3 * target ≤ total + 2 * largest := by
  induction strategy with
  | finish reached =>
      intro _ _ bounded
      obtain ⟨i, hi⟩ := reached
      exact (Nat.mul_le_mul_left 3 hi).trans (bounded i)
  | @turn coins score choice legal play inductionStep =>
      intro maximum mass bounded
      obtain ⟨i, _, minScore⟩ :=
        Finset.exists_min_image Finset.univ score (by simp)
      have timesThree : 3 * score i ≤ ∑ j, score j := by
        rw [Fin.sum_univ_three]
        have h0 := minScore 0 (Finset.mem_univ 0)
        have h1 := minScore 1 (Finset.mem_univ 1)
        have h2 := minScore 2 (Finset.mem_univ 2)
        omega
      have oldCoins := Finset.sum_erase_add coins (fun coin => coin) (legal i)
      have legalValue := maximum (choice i) (legal i)
      apply inductionStep i
      · intro coin hcoin
        exact maximum coin (Finset.mem_of_mem_erase hcoin)
      · rw [sum_update]
        omega
      · intro j
        by_cases same : j = i
        · subst j
          rw [Function.update_self]
          omega
        · simpa only [Function.update_of_ne same] using bounded j

private theorem sum_initial (n : ℕ) :
    (∑ coin ∈ Finset.Icc 1 n, coin) = (n + 1) * n / 2 := by
  calc
    (∑ coin ∈ Finset.Icc 1 n, coin) = ∑ coin ∈ Finset.range (n + 1), coin := by
      apply Finset.sum_subset
      · intro coin hcoin
        exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hcoin; omega)
      · intro coin inRange outside
        have := Finset.mem_range.mp inRange
        by_contra nonzero
        exact outside (Finset.mem_Icc.mpr (by omega))
    _ = (n + 1) * n / 2 := by rw [Finset.sum_range_id, Nat.add_sub_cancel]

theorem upper {n target : ℕ} (hn : 1 ≤ n)
    (strategy : CanForce target (Finset.Icc 1 n) (fun _ => 0)) :
    target ≤ n + n * (n - 1) / 6 := by
  have scaled := bound_for_strategy strategy n ((n + 1) * n / 2)
    (fun _ hcoin => (Finset.mem_Icc.mp hcoin).2) (by simp [sum_initial])
    (by simp)
  have num : (n + 1) * n = n * (n - 1) + 2 * n := by
    calc
      (n + 1) * n = ((n - 1) + 2) * n := by congr 1; omega
      _ = n * (n - 1) + 2 * n := by rw [Nat.add_mul, Nat.mul_comm (n - 1) n]
  rw [num] at scaled
  omega

end OMA.ChestGameUpperBound

theorem OMA.solution : OMA.R_oeis_a391538_R1.H2 := by
  intro n hn t strategy
  exact OMA.ChestGameUpperBound.upper (by omega) strategy
