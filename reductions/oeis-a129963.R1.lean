import OMAStatements.S_oeis_a129963

namespace OMA.R_oeis_a129963_R1

open OMA.S_oeis_a129963 (S)

private theorem value_gt (k : ℕ) : k < 4 ^ k + k := by
  have := pow_pos (show 0 < (4 : ℕ) by decide) k
  omega

private theorem three_dvd_iff (k : ℕ) : 3 ∣ 4 ^ k + k ↔ k % 3 = 2 := by
  have hpow : 4 ^ k ≡ 1 [MOD 3] := by
    simpa using (show 4 ≡ 1 [MOD 3] by decide).pow k
  rw [Nat.dvd_iff_mod_eq_zero, hpow.add (Nat.ModEq.refl k)]
  omega

/-- A prime value at a positive index must have index 1 or 3 modulo 6. -/
theorem prime_index_mod_six {k : ℕ} (hk : 0 < k) (h : (4 ^ k + k).Prime) :
    k % 6 = 1 ∨ k % 6 = 3 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hm : 4 ≤ 4 ^ (j + 1) + (j + 1) := by
    rw [pow_succ]
    have := pow_pos (show 0 < (4 : ℕ) by decide) j
    omega
  have htwo : 2 ∣ 4 ^ (j + 1) := dvd_pow (by decide) (by omega)
  have hm2 := h.eq_two_or_odd.resolve_left (by omega)
  have hd : ¬ 3 ∣ 4 ^ (j + 1) + (j + 1) := by
    intro hdiv
    rcases (Nat.dvd_prime h).mp hdiv with h1 | he <;> omega
  rw [three_dvd_iff] at hd
  omega

private theorem four_not_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 4 := by
  intro h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by exact h)))

/-- For each odd prime p, each exponent class modulo (p−1)/2 has a single forbidden
class modulo p. The two moduli are coprime, so each pair gives one progression. -/
theorem forbidden_residue {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    p ∣ 4 ^ k + k ↔ (k : ZMod p) = -(4 : ZMod p) ^ (k % ((p - 1) / 2)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let d := (p - 1) / 2
  have hpo := hp.eq_two_or_odd.resolve_left hp2
  have hd : d * 2 = p - 1 := by dsimp [d]; omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hf : (4 : ZMod p) ^ d = 1 := by
    rw [show (4 : ZMod p) = 2 ^ 2 by ring, ← pow_mul, Nat.mul_comm, hd]
    exact ZMod.pow_card_sub_one_eq_one h2
  have hpow : (4 : ZMod p) ^ k = (4 : ZMod p) ^ (k % d) := by
    conv_lhs => rw [← Nat.mod_add_div k d]
    rw [pow_add, pow_mul, hf, one_pow, mul_one]
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hpow]
  change (4 : ZMod p) ^ (k % d) + (k : ZMod p) = 0 ↔ _
  rw [add_comm, add_eq_zero_iff_eq_neg]

/-- Every fixed finite set of primes is avoided cofinally in each eligible class modulo 6. -/
theorem fixed_sieve (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (B r : ℕ)
    (hr : r = 1 ∨ r = 3) : ∃ k > B, k % 6 = r ∧ ∀ p ∈ T, ¬ p ∣ 4 ^ k + k := by
  let U := T.filter fun p => p ≠ 2 ∧ p ≠ 3
  let D : ℕ := ∏ p ∈ U, p
  have hD : 0 < D := Finset.prod_pos fun p hp => (hT p (Finset.mem_filter.mp hp).1).pos
  have hno (q : ℕ) (hq : q.Prime) (hq23 : q = 2 ∨ q = 3) : ¬ q ∣ D := by
    intro hd
    obtain ⟨p, hp, hqpd⟩ := (hq.prime.dvd_finsetProd_iff id).mp hd
    obtain ⟨hpT, hp2, hp3⟩ := Finset.mem_filter.mp hp
    have he := (Nat.prime_dvd_prime_iff_eq hq (hT p hpT)).mp hqpd
    rcases hq23 with heq | heq
    · exact hp2 (he.symm.trans heq)
    · exact hp3 (he.symm.trans heq)
  have hD2 := hno 2 Nat.prime_two (Or.inl rfl)
  have hD3 := hno 3 Nat.prime_three (Or.inr rfl)
  have hD6 : D % 6 = 1 ∨ D % 6 = 5 := by omega
  have hsq : D ^ 2 % 6 = 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases hD6 with h | h <;> rw [h]
  let k := D ^ 2 * (6 * B + r)
  have hk : B < k := by
    have hDsq := pow_pos hD 2
    have hle := Nat.mul_le_mul_right (6 * B + r) (show 1 ≤ D ^ 2 by omega)
    simp only [one_mul] at hle
    rcases hr with h | h <;> omega
  have hk6 : k % 6 = r := by
    dsimp [k]
    rw [Nat.mul_mod, hsq, one_mul]
    rcases hr with h | h <;> omega
  refine ⟨k, hk, hk6, fun p hp hd => ?_⟩
  have hprime := hT p hp
  by_cases hp2 : p = 2
  · subst p
    have ha : 2 ∣ 4 ^ k := dvd_pow (by decide) (by omega)
    have hb := (Nat.dvd_add_iff_right ha).mpr hd
    rcases hr with h | h <;> omega
  by_cases hp3 : p = 3
  · subst p
    rw [three_dvd_iff] at hd
    rcases hr with h | h <;> omega
  have hpD : p ∣ D := Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hp, hp2, hp3⟩)
  have hpk : p ∣ k := dvd_mul_of_dvd_left (dvd_pow hpD (by decide : 2 ≠ 0)) _
  have hpow := (Nat.dvd_add_iff_left hpk).mpr hd
  exact four_not_dvd hprime hp2 (hprime.dvd_of_dvd_pow hpow)

private theorem prime_passes {k : ℕ} (hk : 0 < k) (h : (4 ^ k + k).Prime) :
    (k % 6 = 1 ∨ k % 6 = 3) ∧ ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ 4 ^ k + k := by
  refine ⟨prime_index_mod_six hk h, fun p hp hpk hd => ?_⟩
  rcases (Nat.dvd_prime h).mp hd with he | he
  · have := hp.two_le
    omega
  · exact (not_lt_of_ge hpk) (he ▸ value_gt k)

private theorem large_factor_test {k : ℕ} (hk : 0 < k)
    (hs : ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ 4 ^ k + k) :
    (4 ^ k + k).Prime ↔
    ∀ p : ℕ, p.Prime → k < p → p ^ 2 ≤ 4 ^ k + k → ¬ p ∣ 4 ^ k + k := by
  have hm : 1 < 4 ^ k + k := by
    have := value_gt k
    omega
  constructor
  · intro hmprime p hp _ hsq hd
    rcases (Nat.dvd_prime hmprime).mp hd with he | he
    · have := hp.two_le
      omega
    · have hp2 := hp.two_le
      rw [← he] at hsq
      nlinarith
  · intro h
    by_contra hnot
    let p := (4 ^ k + k).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ 4 ^ k + k := Nat.minFac_dvd _
    have hsq : p ^ 2 ≤ 4 ^ k + k := Nat.minFac_sq_le_self (by omega) hnot
    by_cases hpk : p ≤ k
    · exact hs p hp hpk hd
    · exact h p hp (by omega) hsq hd

/-- The sieve by primes at most the index has arbitrarily large survivors. -/
def H1 : Prop := ∀ B : ℕ, ∃ k > B,
  (k % 6 = 1 ∨ k % 6 = 3) ∧ ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ 4 ^ k + k

/-- After arbitrarily large cutoffs, the first small-sieve survivor also avoids the
prime divisors between its index and the square root of its value. -/
def H2 : Prop := ∀ B : ℕ, ∃ C ≥ B, ∀ k > C,
  ((k % 6 = 1 ∨ k % 6 = 3) ∧ ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ 4 ^ k + k) →
  (∀ j > C, ((j % 6 = 1 ∨ j % 6 = 3) ∧ ∀ p : ℕ, p.Prime → p ≤ j → ¬ p ∣ 4 ^ j + j) → k ≤ j) →
  ∀ p : ℕ, p.Prime → k < p → p ^ 2 ≤ 4 ^ k + k → ¬ p ∣ 4 ^ k + k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a129963.main := by
  classical
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨C, hBC, hC⟩ := h₂ B
  let k := Nat.find (h₁ C)
  have hk := Nat.find_spec (h₁ C)
  change C < k ∧ _ at hk
  have hout := hC k hk.1 hk.2 (fun j hj hs => Nat.find_min' (h₁ C) ⟨hj, hs⟩)
  have hkprime := (large_factor_test (by omega) hk.2.2).mpr hout
  exact ⟨4 ^ k + k, ⟨hkprime, k, rfl⟩, (hBC.trans_lt hk.1).trans (value_gt k)⟩

/-- The two sieve statements together are equivalent to the infinitude conjecture. -/
theorem target_iff_sieves : (type_of% @OMA.S_oeis_a129963.main) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  have hlarge (B : ℕ) : ∃ k > B, (4 ^ k + k).Prime := by
    obtain ⟨m, ⟨hm, k, rfl⟩, hB⟩ := h.exists_gt (4 ^ B + B)
    refine ⟨k, ?_, hm⟩
    by_contra! hk
    have := Nat.pow_le_pow_right (by decide : 0 < 4) hk
    omega
  constructor
  · intro B
    obtain ⟨k, hk, hp⟩ := hlarge B
    exact ⟨k, hk, prime_passes (by omega) hp⟩
  · intro B
    obtain ⟨k, hk, hp⟩ := hlarge B
    have hs := prime_passes (by omega) hp
    refine ⟨k - 1, by omega, fun j hj _ hmin => ?_⟩
    have hjk := hmin k (by omega) hs
    have he : j = k := by omega
    subst j
    exact (large_factor_test (by omega) hs.2).mp hp

end OMA.R_oeis_a129963_R1
