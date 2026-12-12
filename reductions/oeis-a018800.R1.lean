import OMAStatements.S_oeis_a018800

-- Reduction oeis-a018800.R1 of A018800: Smallest prime that begins with n.

namespace OMA.R_oeis_a018800_R1

open OMA.S_oeis_a018800

/-- Every large composite prefix has a prime in a decimal block at or before the first
block whose width exceeds the prefix. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 ≤ n → ¬ n.Prime →
    ∃ e ≤ (Nat.log 10 n).succ, ∃ s < 10 ^ e, (n * 10 ^ e + s).Prime

/-- If the first block containing a prime is the first block wider than the prefix,
one of its first `n` entries is prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 ≤ n → ¬ n.Prime →
    (∀ e < (Nat.log 10 n).succ, ∀ s < 10 ^ e, ¬ (n * 10 ^ e + s).Prime) →
    (∃ s < 10 ^ (Nat.log 10 n).succ, (n * 10 ^ (Nat.log 10 n).succ + s).Prime) →
    ∃ s < n, (n * 10 ^ (Nat.log 10 n).succ + s).Prime

theorem suffix_lt_of_prime_witness {n d k e s : ℕ} (hn : 2 ≤ n)
    (ha : BeginsWith n (a n) d k) (he : e ≤ (Nat.log 10 n).succ)
    (hs : s < 10 ^ e) (hsn : s < n) (hp : (n * 10 ^ e + s).Prime) : k < n := by
  have hmin : a n ≤ n * 10 ^ e + s :=
    Nat.sInf_le ⟨hp, e, s, hs, rfl⟩
  rcases ha with ⟨hk, ha⟩
  have hde : d ≤ e := by
    by_contra! hed
    have hpow : 10 ^ (e + 1) ≤ (10 : ℕ) ^ d :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hsep : n * 10 ^ e + s < n * 10 ^ d := calc
      n * 10 ^ e + s < n * 10 ^ e + 10 ^ e := Nat.add_lt_add_left hs _
      _ = (n + 1) * 10 ^ e := by ring
      _ ≤ (n * 10) * 10 ^ e := Nat.mul_le_mul_right _ (by omega)
      _ = n * 10 ^ (e + 1) := by rw [pow_succ]; ring
      _ ≤ n * 10 ^ d := Nat.mul_le_mul_left _ hpow
    omega
  rcases lt_or_eq_of_le hde with hlt | rfl
  · have hlog : d ≤ Nat.log 10 n := by omega
    have hpow : 10 ^ d ≤ n :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mp hlog
    exact hk.trans_le hpow
  · omega

set_option maxHeartbeats 600000 in
private theorem small_prefix_certificates (n : ℕ) (hn : 2 ≤ n) (hsmall : n < 100) :
    ∃ e ≤ (Nat.log 10 n).succ, ∃ s < 10 ^ e, s < n ∧ (n * 10 ^ e + s).Prime := by
  have he1 : 1 ≤ (Nat.log 10 n).succ := Nat.succ_le_succ (Nat.zero_le _)
  have he2 : 10 ≤ n → 2 ≤ (Nat.log 10 n).succ := by
    intro ht
    apply Nat.succ_le_succ
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using ht)
  -- Every prefix in this range has a prime witness among these eight suffix choices.
  interval_cases n <;> first
  | (refine ⟨0, Nat.zero_le _, 0, ?_, ?_, ?_⟩ <;> norm_num); done
  | (refine ⟨1, he1, 1, ?_, ?_, ?_⟩ <;> norm_num); done
  | (refine ⟨1, he1, 3, ?_, ?_, ?_⟩ <;> norm_num); done
  | (refine ⟨1, he1, 7, ?_, ?_, ?_⟩ <;> norm_num); done
  | (refine ⟨1, he1, 9, ?_, ?_, ?_⟩ <;> norm_num); done
  | (refine ⟨2, he2 (by decide), 1, ?_, ?_, ?_⟩ <;> norm_num); done
  | (refine ⟨2, he2 (by decide), 3, ?_, ?_, ?_⟩ <;> norm_num); done
  | (refine ⟨2, he2 (by decide), 19, ?_, ?_, ?_⟩ <;> norm_num); done

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a018800.main := by
  intro h1 h2 n hn d k ha
  by_cases hnPrime : n.Prime
  · exact suffix_lt_of_prime_witness hn ha (e := 0) (s := 0) (Nat.zero_le _)
      (by decide) (by omega) (by simpa using hnPrime)
  by_cases hnSmall : n < 100
  · obtain ⟨e, he, s, hs, hsn, hp⟩ := small_prefix_certificates n hn hnSmall
    exact suffix_lt_of_prime_witness hn ha he hs hsn hp
  have hnLarge : 100 ≤ n := by omega
  by_cases earlier : ∃ e < (Nat.log 10 n).succ, ∃ s < 10 ^ e, (n * 10 ^ e + s).Prime
  · obtain ⟨e, he, s, hs, hp⟩ := earlier
    have hpow : 10 ^ e ≤ n :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mp (by omega)
    exact suffix_lt_of_prime_witness hn ha he.le hs (hs.trans_le hpow) hp
  · have hnone : ∀ e < (Nat.log 10 n).succ, ∀ s < 10 ^ e, ¬ (n * 10 ^ e + s).Prime :=
      fun e he s hs hp => earlier ⟨e, he, s, hs, hp⟩
    obtain ⟨e, he, s, hs, hp⟩ := h1 n hnLarge hnPrime
    have heq : e = (Nat.log 10 n).succ := by
      by_contra hne
      exact hnone e (lt_of_le_of_ne he hne) s hs hp
    subst e
    obtain ⟨t, ht, htp⟩ := h2 n hnLarge hnPrime hnone ⟨s, hs, hp⟩
    exact suffix_lt_of_prime_witness hn ha le_rfl
      (ht.trans (Nat.lt_pow_succ_log_self (by decide) n)) ht htp

end OMA.R_oeis_a018800_R1
