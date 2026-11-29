import OMAStatements.S_oeis_a114847

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a114847

private lemma mem_terms_iff (p : ℕ) :
    p ∈ terms ↔ p.Prime ∧ HasPrimePartition p (digitCount p) := by
  constructor
  · rintro ⟨n, -, rfl, hpart⟩
    exact ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1), hpart⟩
  · rintro ⟨hp, hpart⟩
    refine ⟨Nat.count Nat.Prime p + 1, by omega, ?_, hpart⟩
    simpa [prime] using Nat.nth_count hp

private lemma digitCount_of_lt_ten {p : ℕ} (hp0 : 0 < p) (hp10 : p < 10) :
    digitCount p = 1 := by
  simp [digitCount, Nat.digits_of_lt 10 p (by omega) hp10]

private lemma digitCount_of_two_digits {p : ℕ} (hp10 : 10 ≤ p) (hp100 : p < 100) :
    digitCount p = 2 := by
  rw [digitCount, Nat.digits_def' (by norm_num) (by omega),
    Nat.digits_of_lt 10 (p / 10) (by omega) (by omega)]
  rfl

private lemma hasPrimePartition_two_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    HasPrimePartition p 2 ↔ (p - 2).Prime := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact (hp2 rfl).elim
    · exact h
  constructor
  · rintro ⟨parts, hlen, hmem, hsum⟩
    match parts, hlen, hmem, hsum with
    | [a, b], _, hmem, hsum =>
      have ha : a.Prime := hmem a (by simp)
      have hb : b.Prime := hmem b (by simp)
      have hab : a + b = p := by simpa using hsum
      rcases ha.eq_two_or_odd with rfl | ha_odd
      · have : b = p - 2 := by omega
        rwa [← this]
      · rcases hb.eq_two_or_odd with rfl | hb_odd
        · have : a = p - 2 := by omega
          rwa [← this]
        · omega
  · intro hpm2
    refine ⟨[2, p - 2], rfl, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact Nat.prime_two
      · exact hpm2
    · have := hp.two_le
      simp only [List.sum_cons, List.sum_nil, add_zero]
      omega

private lemma two_mul_add_five_lt_ten_pow (k : ℕ) (hk : 3 ≤ k) :
    2 * k + 5 < 10 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 10 ^ (m + 1 - 1) = 10 ^ (m - 1) * 10 := by
      have : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [this, pow_succ]
    omega

private lemma not_mem_exceptions_of_lt_ten : ∀ p < 10, p ∉ exceptions := by
  decide

private lemma two_digit_iff_not_mem_exceptions :
    ∀ p < 100, 10 ≤ p → p.Prime → ((p - 2).Prime ↔ p ∉ exceptions) := by
  decide

private lemma lt_hundred_of_mem_exceptions : ∀ x ∈ exceptions, x < 100 := by
  decide

private lemma main_proof :
    WeakGoldbach → terms = {p : ℕ | p.Prime} \ (exceptions : Set ℕ) := by
  intro hWG
  ext p
  rw [mem_terms_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe]
  refine ⟨fun ⟨hp, hpart⟩ => ⟨hp, ?_⟩, fun ⟨hp, hne⟩ => ⟨hp, ?_⟩⟩
  · by_cases h10 : p < 10
    · exact not_mem_exceptions_of_lt_ten p h10
    · by_cases h100 : p < 100
      · rw [digitCount_of_two_digits (by omega) h100] at hpart
        have hpm2 := (hasPrimePartition_two_iff hp (by omega)).mp hpart
        exact (two_digit_iff_not_mem_exceptions p h100 (by omega) hp).mp hpm2
      · intro hmem
        have := lt_hundred_of_mem_exceptions p hmem
        omega
  · by_cases h10 : p < 10
    · rw [digitCount_of_lt_ten hp.pos h10]
      refine ⟨[p], rfl, ?_, by simp⟩
      intro q hq
      rw [List.mem_singleton.mp hq]
      exact hp
    · by_cases h100 : p < 100
      · rw [digitCount_of_two_digits (by omega) h100, hasPrimePartition_two_iff hp (by omega)]
        exact (two_digit_iff_not_mem_exceptions p h100 (by omega) hp).mpr hne
      · set k := digitCount p
        have hk_eq : k = Nat.log 10 p + 1 :=
          Nat.length_digits 10 p (by norm_num) (by omega)
        have hlog2 : 2 ≤ Nat.log 10 p :=
          Nat.le_log_of_pow_le (by norm_num) (by omega)
        have hk3 : 3 ≤ k := by omega
        have hpow_le : 10 ^ (k - 1) ≤ p := by
          have : k - 1 = Nat.log 10 p := by omega
          rw [this]
          exact Nat.pow_log_le_self 10 (by omega)
        have hbound : 2 * k + 5 < p :=
          lt_of_lt_of_le (two_mul_add_five_lt_ten_pow k hk3) hpow_le
        set m := p - 2 * (k - 3)
        have hp_odd : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with h2 | h
          · omega
          · exact h
        have hm_odd : Odd m := ⟨m / 2, by omega⟩
        obtain ⟨a, b, c, ha, hb, hc, habc⟩ := hWG m (by omega) hm_odd
        refine ⟨[a, b, c] ++ List.replicate (k - 3) 2, ?_, ?_, ?_⟩
        · simp
          omega
        · intro q hq
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_replicate] at hq
          rcases hq with (rfl | rfl | rfl) | ⟨-, rfl⟩
          · exact ha
          · exact hb
          · exact hc
          · exact Nat.prime_two
        · simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero,
            List.sum_replicate, smul_eq_mul]
          omega

end OMA.S_oeis_a114847

theorem OMA.solution : type_of% @OMA.S_oeis_a114847.main :=
  OMA.S_oeis_a114847.main_proof
