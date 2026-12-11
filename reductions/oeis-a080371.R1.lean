import OMAStatements.S_oeis_a080371

-- Reduction oeis-a080371.R1 of A080371.
-- Credit: @para1lel
-- Earlier desk work by @arod19 and @HamsaOmar-dev identified the odd-base obstruction.

namespace OMA.R_oeis_a080371_R1

open OMA.S_oeis_a080371 (a)

/-- A prime divisor of the divisor count forces a prime power in the original number. -/
theorem prime_power_of_dvd_count {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p ∣ n.divisors.card) : ∃ q : ℕ, q.Prime ∧ q ^ (p - 1) ∣ n := by
  rw [Nat.card_divisors hn.ne'] at hd
  obtain ⟨q, hq, hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun q => n.factorization q + 1)).mp hd
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hle := Nat.le_of_dvd (by positivity) hdiv
  exact ⟨q, hqprime, (hqprime.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)⟩

private theorem odd_base_of_competitor {p x : ℕ} (hp : p.Prime)
    (hx : (x + 1).divisors.card = p * x.divisors.card) (h2 : ¬ 2 ^ (p - 1) ∣ x + 1) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ^ (p - 1) ∣ x + 1 := by
  obtain ⟨q, hq, hd⟩ := prime_power_of_dvd_count hp (Nat.succ_pos x)
    (by rw [hx]; exact dvd_mul_right _ _)
  have hq2 := hq.two_le
  have hqne : q ≠ 2 := by
    intro heq
    exact h2 (heq ▸ hd)
  exact ⟨q, hq, by omega, hd⟩

/-- Before the first possible odd prime power, any ratio witness lies in the power-of-two progression. -/
theorem power_two_dvd_of_small_witness {p x : ℕ} (hp : p.Prime)
    (hx : (x + 1).divisors.card = p * x.divisors.card) (hlt : x + 1 < 3 ^ (p - 1)) :
    2 ^ (p - 1) ∣ x + 1 := by
  by_contra h2
  obtain ⟨q, _, hq, hd⟩ := odd_base_of_competitor hp hx h2
  have hqle := Nat.le_of_dvd (Nat.succ_pos x) hd
  exact (not_le_of_gt hlt) ((Nat.pow_le_pow_left hq _).trans hqle)

/-- Every prime ratio has a witness in the power-of-two progression. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ y : ℕ, 0 < y ∧
  2 ^ (p - 1) ∣ y + 1 ∧ (y + 1).divisors.card = p * y.divisors.card

/-- Every competing odd-base prime-power witness has an earlier witness in the progression. -/
def H2 : Prop := ∀ p q x : ℕ, p.Prime → q.Prime → 3 ≤ q → 0 < x →
  q ^ (p - 1) ∣ x + 1 → ¬ 2 ^ (p - 1) ∣ x + 1 →
  (x + 1).divisors.card = p * x.divisors.card →
  ∃ y : ℕ, 0 < y ∧ y < x ∧ 2 ^ (p - 1) ∣ y + 1 ∧
    (y + 1).divisors.card = p * y.divisors.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080371.main := by
  intro h₁ h₂ p hp
  let C : Set ℕ := {x | 0 < x ∧ (x + 1).divisors.card = p * x.divisors.card}
  obtain ⟨y, hy, _, hyr⟩ := h₁ p hp
  have hyC : y ∈ C := ⟨hy, hyr⟩
  have hmem : a p ∈ C := Nat.sInf_mem ⟨y, hyC⟩
  have hd : 2 ^ (p - 1) ∣ a p + 1 := by
    by_contra hn
    obtain ⟨q, hq, hq3, hqpow⟩ := odd_base_of_competitor hp hmem.2 hn
    obtain ⟨z, hz, hlt, _, hzr⟩ := h₂ p q (a p) hp hq hq3 hmem.1 hqpow hn hmem.2
    have hzC : z ∈ C := ⟨hz, hzr⟩
    exact (not_le_of_gt hlt) (Nat.sInf_le hzC)
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_, by omega⟩
  by_contra! h0
  have : k = 0 := by omega
  rw [this, mul_zero] at hk
  omega

/-- The exact conjecture implies both the existence and comparison obligations. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a080371.main) : H1 ∧ H2 := by
  have best (p : ℕ) (hp : p.Prime) :
      (0 < a p ∧ (a p + 1).divisors.card = p * (a p).divisors.card) ∧
        2 ^ (p - 1) ∣ a p + 1 := by
    obtain ⟨k, hk, heq⟩ := h p hp
    have hp2 := hp.two_le
    have hpow : 2 ≤ 2 ^ (p - 1) := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    have hprod : 2 ≤ 2 ^ (p - 1) * k := by
      calc
        2 ≤ 2 ^ (p - 1) := hpow
        _ ≤ _ := Nat.le_mul_of_pos_right _ hk
    have hpos : 0 < a p := by omega
    have hsum : a p + 1 = 2 ^ (p - 1) * k := by omega
    let C : Set ℕ := {x | 0 < x ∧ (x + 1).divisors.card = p * x.divisors.card}
    have hn : C.Nonempty := Nat.nonempty_of_sInf_eq_succ (k := a p - 1)
      (show a p = a p - 1 + 1 by omega)
    have hm : a p ∈ C := Nat.sInf_mem hn
    exact ⟨hm, ⟨k, hsum⟩⟩
  constructor
  · intro p hp
    obtain ⟨⟨hpos, hr⟩, hd⟩ := best p hp
    exact ⟨a p, hpos, hd, hr⟩
  · intro p q x hp _ _ hx _ hnot hr
    obtain ⟨⟨hpos, ha⟩, hd⟩ := best p hp
    let C : Set ℕ := {z | 0 < z ∧ (z + 1).divisors.card = p * z.divisors.card}
    have hxC : x ∈ C := ⟨hx, hr⟩
    have hle : a p ≤ x := Nat.sInf_le hxC
    have hne : a p ≠ x := fun e => hnot (e ▸ hd)
    exact ⟨a p, hpos, lt_of_le_of_ne hle hne, hd, ha⟩

end OMA.R_oeis_a080371_R1
