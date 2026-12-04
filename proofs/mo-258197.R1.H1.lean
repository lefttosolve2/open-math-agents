import OMAReductions.R_mo_258197_R1

-- Step mo-258197.R1.H1: hypothesis H1 of reduction mo-258197.R1
-- Credit: @walterreade

namespace Mo258197H1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def isPrime10200 (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun d => n ≤ d || n % d != 0)

private lemma smallPrimes_cover : ∀ q < 101, q.Prime → q ∈ smallPrimes := by decide +kernel

private lemma isPrime10200_sound (n : ℕ) (hn : n ≤ 10200) (h : isPrime10200 n = true) : n.Prime := by
  simp only [isPrime10200, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
  have hq_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hq_lt101 : n.minFac < 101 := by nlinarith
  rcases hall n.minFac (smallPrimes_cover _ hq_lt101 hq_prime) with hle | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)


private def witnesses : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 2), (1, 4), (0, 3), (0, 2), (1, 2), (0, 3), (3, 5), (1, 8), (2, 3), (0, 3), (4, 5), (0, 6), (0, 5), (2, 4), (0, 2), (2, 3), (1, 4), (0, 5), (0, 2), (1, 7), (2, 5), (0, 3), (1, 4), (3, 8), (0, 2), (4, 5), (3, 5), (3, 5), (2, 8), (2, 3), (0, 3), (1, 5), (8, 9), (14, 17), (1, 8), (0, 2), (3, 5), (8, 11), (0, 5), (2, 8), (4, 7), (3, 6), (5, 6), (8, 20), (5, 6), (2, 9), (4, 8), (0, 3), (2, 3), (5, 10), (8, 12), (0, 14), (1, 4), (5, 8), (0, 3), (5, 13), (0, 3), (5, 6), (5, 7), (0, 2), (8, 9), (8, 20), (3, 18), (0, 9), (2, 5), (5, 14), (0, 15), (1, 8), (0, 3), (2, 8), (2, 5), (3, 6), (0, 5), (2, 4), (0, 2), (0, 5), (1, 4), (0, 5), (5, 8), (8, 10), (2, 5), (5, 9), (5, 10), (2, 3), (6, 8), (4, 10), (0, 3), (0, 9), (2, 7), (3, 8), (2, 5), (1, 5), (3, 6), (3, 5), (2, 7), (8, 9), (0, 3)]

private def checkAll : Bool :=
  (List.range 99).all (fun idx =>
    let n := idx + 2
    let w := witnesses.getD idx (0, 0)
    let p1 := n ^ 2 - n + 1 + 2 * w.1
    let p2 := n ^ 2 - n + 1 + 2 * w.2
    w.1 < w.2 && w.2 < n && p1 ≤ 10200 && p2 ≤ 10200 && isPrime10200 p1 && isPrime10200 p2)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end Mo258197H1

theorem OMA.solution : OMA.R_mo_258197_R1.H1 := by
  intro n h2 h100
  have h := List.all_eq_true.mp Mo258197H1.checkAll_ok (n - 2) (List.mem_range.mpr (by omega))
  have hneq : n - 2 + 2 = n := by omega
  dsimp only at h
  rw [hneq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hlt12, hlt2n⟩, hp1b⟩, hp2b⟩, hp1⟩, hp2⟩
  set w := Mo258197H1.witnesses.getD (n - 2) (0, 0)
  have hsub : ({w.1, w.2} : Finset ℕ) ⊆ (Finset.range n).filter (fun i => (n ^ 2 - n + 1 + 2 * i).Prime) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hi with rfl | rfl
    · exact ⟨by omega, Mo258197H1.isPrime10200_sound _ hp1b hp1⟩
    · exact ⟨hlt2n, Mo258197H1.isPrime10200_sound _ hp2b hp2⟩
  have hcard : ({w.1, w.2} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  convert hle
