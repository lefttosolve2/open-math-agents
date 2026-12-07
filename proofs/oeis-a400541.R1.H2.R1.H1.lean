import OMAReductions.R_oeis_a400541_R1_H2_R1

-- Step oeis-a400541.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a400541.R1.H2.R1
-- Credit: @manolosake
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 450 → 2 ≤ n →     ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧       Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y)

-- The parent reduction proves H1_holds by enumerating pairs. Here a single
-- small summand per index suffices, and the certificate continues to n = 500.
private theorem primeSplits301to500 (n : ℕ) (lo : 301 ≤ n) (hi : n ≤ 500) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
  let small : List ℕ := [
    3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 3, 5, 3,
    5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17,
    11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7,
    13, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3,
    5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11,
    13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13,
    19, 17, 19, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3,
    5, 7, 3, 5, 7, 43, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 73, 3, 5, 7, 3]
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have checked : (List.range 200).all (fun i =>
      let p := small.getD i 0
      decide (p.Prime ∧ (2 * (301 + i) - p).Prime ∧ p ≤ 2 * (301 + i))) = true := by
    unfold small
    decide +kernel
  have h := List.all_eq_true.mp checked (n - 301) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [decide_eq_true_eq, show 301 + (n - 301) = n by omega] at h
  exact ⟨_, _, h.1, h.2.1, Nat.add_sub_of_le h.2.2⟩

theorem OMA.solution : OMA.R_oeis_a400541_R1_H2_R1.H1 := by
  intro n hlo hhi _
  obtain ⟨p, q, hp, hq, he⟩ := primeSplits301to500 n hlo (by omega)
  refine ⟨p, q, hp.pos, hq.pos, he, ?_, ?_⟩
  · rw [ArithmeticFunction.cardFactors_apply_prime hp]
    decide
  · rw [ArithmeticFunction.cardFactors_apply_prime hq]
    decide
