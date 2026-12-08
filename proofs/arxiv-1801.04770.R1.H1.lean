import OMAReductions.R_arxiv_1801_04770_R1

theorem OMA.solution : OMA.R_arxiv_1801_04770_R1.H1 := by
  intro a b n x ha hab hn ⟨k, hk⟩ heq
  subst hk
  have ha_pow : a ^ (k + k) = (a ^ k) ^ 2 := by rw [pow_add, sq]
  have hb_pow : b ^ (k + k) = (b ^ k) ^ 2 := by rw [pow_add, sq]
  have hak : 3 ≤ a ^ k := le_trans (by omega) (Nat.le_self_pow (by omega) a)
  have hbk : 3 ≤ b ^ k := le_trans (by omega) (Nat.le_self_pow (by omega) b)
  have ha2 : 4 ≤ a ^ (k + k) := ha_pow ▸ le_trans (by decide) (Nat.pow_le_pow_left hak 2)
  have hb2 : 4 ≤ b ^ (k + k) := hb_pow ▸ le_trans (by decide) (Nat.pow_le_pow_left hbk 2)
  set A := a ^ (k + k) - 2
  set B := b ^ (k + k) - 2
  have hA0 : A ≠ 0 := by omega
  have hB0 : B ≠ 0 := by omega
  have hAB : A * B = x ^ 2 := by
    have : ((A * B : ℕ) : ℤ) = ((x ^ 2 : ℕ) : ℤ) := by
      simpa [A, B, Nat.cast_sub (show 2 ≤ a ^ (k + k) by omega),
        Nat.cast_sub (show 2 ≤ b ^ (k + k) by omega)] using heq
    exact Int.ofNat.inj this
  suffices hA : ∃ q, q.Prime ∧ q ≠ 2 ∧ Odd (A.factorization q) by
    obtain ⟨q, hq, hq2, hodd⟩ := hA
    have h1 := congrArg (·.factorization q) hAB
    simp [Nat.factorization_mul hA0 hB0, Nat.factorization_pow] at h1
    exact ⟨q, hq, hq2, hodd, by rw [Nat.odd_iff] at hodd ⊢; omega⟩
  by_contra hno
  have he : ∀ q, q.Prime → q ≠ 2 → Even (A.factorization q) :=
    fun q hq hq2 => Nat.not_odd_iff_even.mp fun ho => hno ⟨q, hq, hq2, ho⟩
  set y := ∏ p ∈ A.primeFactors, p ^ (A.factorization p / 2)
  have hA_eq : A = 2 ^ (A.factorization 2 % 2) * y ^ 2 := by
    have hrem : ∏ p ∈ A.primeFactors, p ^ (A.factorization p % 2) = 2 ^ (A.factorization 2 % 2) :=
      Finset.prod_eq_single 2
        (fun p hp h2 => by simp [Nat.even_iff.mp (he p (Nat.prime_of_mem_primeFactors hp) h2)])
        (fun h2 => by simp [Nat.factorization_eq_zero_of_not_dvd fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hA0⟩)])
    rw [← hrem, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hA0]
    exact Finset.prod_congr rfl fun p _ => by rw [← pow_mul, ← pow_add, mul_comm, Nat.mod_add_div]
  rcases Nat.mod_two_eq_zero_or_one (A.factorization 2) with h2 | h2
  · rw [h2, pow_zero, one_mul] at hA_eq
    have hlt : y < a ^ k := by
      by_contra h
      have := Nat.pow_le_pow_left (Nat.not_lt.mp h) 2
      omega
    have hsq : y ^ 2 + 2 * y + 1 ≤ (a ^ k) ^ 2 := by
      simpa [add_sq] using Nat.pow_le_pow_left (show y + 1 ≤ a ^ k by omega) 2
    have hy0 : y = 0 := by omega
    simp [hy0] at hA_eq
    omega
  · rw [h2, pow_one] at hA_eq
    have h2a : 2 ∣ a := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (show 2 ∣ a ^ (k + k) from ⟨y ^ 2 + 1, by omega⟩)
    obtain ⟨t, ht⟩ : 8 ∣ a ^ (k + k) :=
      dvd_trans (Nat.pow_dvd_pow 2 (show 3 ≤ k + k by omega)) (pow_dvd_pow_of_dvd h2a _)
    have hmod : (y % 4) ^ 2 % 4 = 3 := by rw [← Nat.pow_mod]; omega
    exact (by decide : ∀ r < 4, r ^ 2 % 4 ≠ 3) (y % 4) (by omega) hmod
