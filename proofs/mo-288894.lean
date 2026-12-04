import OMAStatements.S_mo_288894

open OMA.S_mo_288894
namespace D7Output

lemma distinct_bits (out : List ℕ) : (∑ p ∈ out.toFinset, digits p) ≤ bits out := by
  classical
  induction out with
  | nil => simp [bits]
  | cons a out ih =>
    by_cases ha : a ∈ out.toFinset
    · simp only [List.toFinset_cons, Finset.insert_eq_of_mem ha]
      exact ih.trans (by
        simpa only [bits, List.map_cons, List.sum_cons] using
          Nat.le_add_left ((out.map digits).sum) (digits a))
    · rw [List.toFinset_cons, Finset.sum_insert ha]
      simpa only [bits, List.map_cons, List.sum_cons] using Nat.add_le_add_left ih (digits a)

lemma prime_bits (out : List ℕ) : (∑ p ∈ primes out, digits p) ≤ bits out := by
  classical
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.zero_le _)).trans (distinct_bits out)

lemma counting_bound (out : List ℕ) (K : ℕ) :
    K * (primes out).card ≤ bits out + K * 2 ^ K := by
  classical
  have hpoint : (∑ p ∈ primes out, K) ≤
      ∑ p ∈ primes out, (digits p + if p < 2 ^ K then K else 0) := by
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : p < 2 ^ K
    · simp only [if_pos hp]
      omega
    · simp only [if_neg hp, add_zero]
      have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) (Nat.le_of_not_gt hp)
      unfold digits
      omega
  have hsmall : (∑ p ∈ primes out, if p < 2 ^ K then K else 0) ≤ K * 2 ^ K := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, Nat.nsmul_eq_mul]
    have hc : ((primes out).filter (fun p => p < 2 ^ K)).card ≤ 2 ^ K := by
      calc
        _ ≤ (Finset.range (2 ^ K)).card := Finset.card_le_card (by
          intro p hp
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
        _ = _ := Finset.card_range _
    simpa only [mul_comm] using Nat.mul_le_mul_left K hc
  rw [Finset.sum_add_distrib] at hpoint
  simp only [Finset.sum_const, Nat.nsmul_eq_mul] at hpoint
  calc
    K * (primes out).card = (primes out).card * K := mul_comm _ _
    _ ≤ (∑ p ∈ primes out, digits p) +
        (∑ p ∈ primes out, if p < 2 ^ K then K else 0) := hpoint
    _ ≤ bits out + K * 2 ^ K := Nat.add_le_add (prime_bits out) hsmall

theorem whole : type_of% @OMA.S_mo_288894.main := by
  intro rate hunbounded h
  obtain ⟨C, D, B, N, h⟩ := h
  let K := C * D * B + 1
  obtain ⟨n, hn, hlarge⟩ := hunbounded (D * B * K * 2 ^ K) N
  obtain ⟨out, hbits, hr, hc⟩ := h n hn
  have hbound := counting_bound out K
  have hchain : K * rate n ≤ D * B * (bits out + K * 2 ^ K) := by
    calc
      K * rate n ≤ K * (D * out.length) := Nat.mul_le_mul_left K hr
      _ ≤ K * (D * (B * (primes out).card)) :=
        Nat.mul_le_mul_left K (Nat.mul_le_mul_left D hc)
      _ = D * B * (K * (primes out).card) := by ring
      _ ≤ D * B * (bits out + K * 2 ^ K) := Nat.mul_le_mul_left (D * B) hbound
  have hlast := hchain.trans (Nat.mul_le_mul_left (D * B)
    (Nat.add_le_add_right hbits (K * 2 ^ K)))
  dsimp only [K] at hlast hlarge
  nlinarith

end D7Output

theorem OMA.solution : type_of% @OMA.S_mo_288894.main := D7Output.whole
