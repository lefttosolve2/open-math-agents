import OMAStatements.S_oeis_a164512

/-!
The sieve counts distinct orders, not divisors. Several small prime factors
of the same composite Mersenne number must eliminate just one exponent.
H3 asks for a deficit in the set of orders on some interval above each cutoff.
-/
namespace OMA.R_oeis_a164512_R1

/-- Prime divisors at odd prime exponents have prescribed order and progression. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → 2 < p → q.Prime → q ∣ mersenne p →
    orderOf (2 : ZMod q) = p ∧ 2 * p ∣ q - 1

/-- An odd order forces 2 to be a quadratic residue. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → Odd (orderOf (2 : ZMod q)) → q % 8 = 1 ∨ q % 8 = 7

/-- Count the prime orders realized by admissible small primes q.
The cutoff q² < 2^d is exactly the trial division bound for order d. -/
def H3 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ,
    (((Finset.range (2 ^ N)).filter fun q =>
      q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) ∧
      let d := orderOf (2 : ZMod q)
      d ∈ Finset.Ioc (B + 2) N ∧ d.Prime ∧ 2 * d ∣ q - 1 ∧ q ^ 2 < 2 ^ d).image
        (fun q => orderOf (2 : ZMod q))).card <
    ((Finset.Ioc (B + 2) N).filter Nat.Prime).card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a164512.main := by
  intro h₁ h₂ h₃
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N, hN⟩ := h₃ B
  obtain ⟨p, hp, miss⟩ := Finset.exists_mem_notMem_of_card_lt_card hN
  obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hB, hle⟩ := Finset.mem_Ioc.mp hI
  refine ⟨p, ⟨hp, ?_⟩, by omega⟩
  by_contra hc
  let q := (mersenne p).minFac
  have hq : q.Prime := Nat.minFac_prime (one_lt_mersenne.mpr hp.one_lt).ne'
  have hsq : q ^ 2 < 2 ^ p := by
    rw [← succ_mersenne]
    exact Nat.lt_succ_of_le (Nat.minFac_sq_le_self (mersenne_pos.mpr hp.pos) hc)
  obtain ⟨hd, hdvd⟩ := h₁ p q hp (by omega) hq (Nat.minFac_dvd _)
  have h8 := h₂ q hq (by rw [hd]; exact hp.odd_of_ne_two (by omega))
  have hbound : q < 2 ^ N :=
    lt_of_le_of_lt (by nlinarith : q ≤ q ^ 2)
      (hsq.trans_le (Nat.pow_le_pow_right (by decide) hle))
  apply miss
  refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hbound, hq, h8, ?_⟩, hd⟩
  dsimp only
  rw [hd]
  exact ⟨hI, hp, hdvd, hsq⟩

end OMA.R_oeis_a164512_R1
