import OMAReductions.R_oeis_a090680_R1

-- Step oeis-a090680.R1.H1: hypothesis H1 of reduction oeis-a090680.R1
-- Credit: @rubencampanacho

open OMA.S_oeis_a090680

private def primes101 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private def nextP (n : ℕ) : ℕ :=
  (primes101.find? (fun p => decide (n < p))).getD 101

private lemma primes101_prime : ∀ p ∈ primes101, p.Prime := by
  decide

private lemma nextP_mem (n : ℕ) : nextP n ∈ primes101 := by
  unfold nextP
  cases h : primes101.find? (fun p => decide (n < p)) with
  | none => simp [primes101]
  | some p => exact List.mem_of_find?_eq_some h

private lemma nextP_prime (n : ℕ) : (nextP n).Prime :=
  primes101_prime _ (nextP_mem n)

private lemma nextP_gt_all : ∀ n ∈ Finset.Icc 2 100, n < nextP n := by
  decide

private lemma div_check (n : ℕ) :
    ∀ d ∈ Finset.Icc 1 n, d ∣ n → n ≤ d * d → nextP n < n + d → True :=
  fun _ _ _ _ _ => trivial

private lemma nextP_lt_all :
    ∀ n ∈ Finset.Icc 2 100,
      (nextP n - n) ^ 2 < n ∨
        ∀ d ∈ Finset.Icc 1 n, d ∣ n → n ≤ d * d → nextP n < n + d := by
  decide

theorem OMA.solution : OMA.R_oeis_a090680_R1.H1 := by
  intro n hn2 hn100
  have hne : {d : ℕ | d ∣ n ∧ n ≤ d * d}.Nonempty :=
    ⟨n, dvd_refl n, Nat.le_mul_self n⟩
  have hmem : A033677 n ∈ {d : ℕ | d ∣ n ∧ n ≤ d * d} := Nat.sInf_mem hne
  have hgt : n < nextP n := nextP_gt_all n (Finset.mem_Icc.mpr ⟨hn2, hn100⟩)
  refine ⟨nextP n, nextP_prime n, hgt, ?_⟩
  rcases nextP_lt_all n (Finset.mem_Icc.mpr ⟨hn2, hn100⟩) with hsq | hall
  · have hlt : nextP n - n < A033677 n := by
      by_contra hge
      have h1 : A033677 n ≤ nextP n - n := by omega
      have h2 := Nat.mul_le_mul h1 h1
      have h3 : n ≤ (nextP n - n) ^ 2 := by rw [sq]; exact hmem.2.trans h2
      omega
    omega
  · have hd_pos : 1 ≤ A033677 n := by
      rcases Nat.eq_zero_or_pos (A033677 n) with h0 | hpos
      · have := hmem.2; rw [h0] at this; omega
      · exact hpos
    have hd_le : A033677 n ≤ n := Nat.le_of_dvd (by omega) hmem.1
    exact hall (A033677 n) (Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩) hmem.1 hmem.2
