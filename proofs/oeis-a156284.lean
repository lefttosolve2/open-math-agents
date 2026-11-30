import OMAStatements.S_oeis_a156284

open OMA.S_oeis_a156284

/-
Proof. Suppose p + q = 2^k with p, q terms and, by symmetry, q ≤ p. If p = q then 2p = 2^k makes p a
power of 2, impossible for an odd prime. So q < p, and q ≥ 3 gives 2^(k-1) < p < 2^k with k ≥ 3. At
step k the sieve examined p, and 2^k - p = q is a prime that survived, so p was removed: a contradiction.
-/
theorem OMA.solution : type_of% @OMA.S_oeis_a156284.main := by
  intro k p q hp hq hsum
  wlog hle : q ≤ p generalizing p q
  · exact this q p hq hp (by omega) (by omega)
  simp only [A156284, Set.mem_setOf_eq] at hp hq
  obtain ⟨hpp, hpodd, hps⟩ := hp
  obtain ⟨hqp, hqodd, hqs⟩ := hq
  rw [Nat.odd_iff] at hpodd hqodd
  have hq2 := hqp.two_le
  have hp2 := hpp.two_le
  -- p ≠ q: otherwise 2p = 2^k and the odd prime p would be a power of 2
  have hne : q ≠ p := by
    rintro rfl
    have hk : k ≠ 0 := by
      rintro rfl; simp at hsum; omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ] at hsum
    have : q = 2 ^ j := by omega
    rcases j with _ | j
    · simp at this; omega
    · rw [pow_succ] at this; omega
  have hlt : q < p := lt_of_le_of_ne hle hne
  have hq3 : 3 ≤ q := by omega
  have hp5 : 5 ≤ p := by omega
  have hk3 : 3 ≤ k := by
    by_contra h
    push_neg at h
    interval_cases k <;> simp at hsum <;> omega
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  -- p lies in the interval of step k, and its partner 2^k - p = q is a surviving prime
  unfold Survives at hps
  apply hps k hk3 (by omega) (by omega)
  have : 2 ^ k - p = q := by omega
  rw [this]
  exact ⟨hqp, hqs⟩
