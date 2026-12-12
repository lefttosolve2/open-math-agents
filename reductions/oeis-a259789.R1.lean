import OMAStatements.S_oeis_a259789

namespace OMA.R_oeis_a259789_R1

private theorem square_iff_even_factors {m : ℕ} (hm : m ≠ 0) :
    IsSquare m ↔ ∀ p : ℕ, Even (m.factorization p) := by
  constructor
  · rintro ⟨a, rfl⟩ p
    rw [← pow_two, Nat.factorization_pow, Finsupp.smul_apply]
    exact even_two_mul _
  · intro h
    let a := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
    refine ⟨a, ?_⟩
    rw [← pow_two]
    calc
      m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        Nat.prod_primeFactors_pow_factorization hm
      _ = a ^ 2 := by
        dsimp only [a]
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro p _
        rw [← pow_mul]
        congr 1
        obtain ⟨j, hj⟩ := h p
        omega

/-- The product of positive prime counts is square exactly when their exponents have matching parity. -/
theorem square_product_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsSquare (a * b) ↔ ∀ p : ℕ, a.factorization p % 2 = b.factorization p % 2 := by
  rw [square_iff_even_factors (Nat.mul_pos ha hb).ne', Nat.factorization_mul ha.ne' hb.ne']
  simp only [Finsupp.add_apply]
  constructor
  · intro h p
    obtain ⟨j, hj⟩ := h p
    omega
  · intro h p
    have hp := h p
    exact ⟨(a.factorization p + b.factorization p) / 2, by omega⟩

private theorem prime_rank {a k : ℕ} (ha : 0 < a) :
    Nat.primeCounting k = a ↔ Nat.nth Nat.Prime (a - 1) ≤ k ∧ k < Nat.nth Nat.Prime a := by
  change Nat.count Nat.Prime (k + 1) = a ↔ _
  have h₁ : a - 1 < Nat.count Nat.Prime (k + 1) ↔ Nat.nth Nat.Prime (a - 1) < k + 1 :=
    Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime
  have h₂ : Nat.count Nat.Prime (k + 1) ≤ a ↔ k + 1 ≤ Nat.nth Nat.Prime a :=
    Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime
  constructor
  · intro h
    exact ⟨by have := h₁.mp (by omega); omega, by have := h₂.mp (by omega); omega⟩
  · rintro ⟨hl, hr⟩
    have := h₁.mpr (by omega)
    have := h₂.mpr (by omega)
    omega

private theorem lower_scaled {n p k : ℕ} (hn : 0 < n) (hp : 0 < p) :
    (p - 1) / n + 1 ≤ k ↔ p ≤ k * n := by
  rw [← Nat.lt_iff_add_one_le, Nat.div_lt_iff_lt_mul hn]
  omega

/-- For fixed positive ranks, their joint interval is nonempty exactly when its least
candidate lies strictly below both upper endpoints; the square test uses only the ranks.
Bertrand's postulate forces the two ranks to be distinct when the multiplier exceeds one. -/
theorem square_witness_iff {n : ℕ} (hn : 1 < n) :
    (∃ k : ℕ, 1 < k ∧ IsSquare (Nat.primeCounting k * Nat.primeCounting (k * n))) ↔
      ∃ a b : ℕ, 0 < a ∧ a < b ∧
        let p := Nat.nth Nat.Prime
        let L := max (p (a - 1)) ((p (b - 1) - 1) / n + 1)
        L < p a ∧ L * n < p b ∧
        ∀ r : ℕ, a.factorization r % 2 = b.factorization r % 2 := by
  let p := Nat.nth Nat.Prime
  constructor
  · rintro ⟨k, hk, hs⟩
    let a := Nat.primeCounting k
    let b := Nat.primeCounting (k * n)
    have ha : 0 < a := by
      have h : Nat.primeCounting k ≠ 0 := fun h => (by omega : ¬ k ≤ 1)
        (Nat.primeCounting_eq_zero_iff.mp h)
      exact Nat.pos_of_ne_zero h
    obtain ⟨q, hq, hkq, hq₂⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
    have hqn : q ≤ k * n := hq₂.trans (by
      rw [Nat.mul_comm 2 k]
      exact Nat.mul_le_mul_left k (by omega))
    have hab : a < b := by
      change Nat.count Nat.Prime (k + 1) < Nat.count Nat.Prime (k * n + 1)
      exact (Nat.count_monotone Nat.Prime (show k + 1 ≤ q by omega)).trans_lt
        (Nat.count_strict_mono hq (by omega))
    have hb := ha.trans hab
    obtain ⟨hal, hau⟩ := (prime_rank ha).mp (rfl : Nat.primeCounting k = a)
    obtain ⟨hbl, hbu⟩ := (prime_rank hb).mp (rfl : Nat.primeCounting (k * n) = b)
    have hl : max (p (a - 1)) ((p (b - 1) - 1) / n + 1) ≤ k :=
      max_le hal ((lower_scaled (by omega : 0 < n) (Nat.prime_nth_prime _).pos).mpr hbl)
    exact ⟨a, b, ha, hab, hl.trans_lt hau, (Nat.mul_le_mul_right n hl).trans_lt hbu,
      (square_product_iff ha hb).mp hs⟩
  · rintro ⟨a, b, ha, hab, h⟩
    let L := max (p (a - 1)) ((p (b - 1) - 1) / n + 1)
    have hb := ha.trans hab
    have hal : p (a - 1) ≤ L := le_max_left _ _
    have hbl : p (b - 1) ≤ L * n :=
      (lower_scaled (by omega : 0 < n) (Nat.prime_nth_prime _).pos).mp (le_max_right _ _)
    have ha' := (prime_rank ha).mpr ⟨hal, h.1⟩
    have hb' := (prime_rank hb).mpr ⟨hbl, h.2.1⟩
    have hL := (Nat.prime_nth_prime (a - 1)).two_le.trans hal
    refine ⟨L, by omega, ?_⟩
    rw [ha', hb']
    exact (square_product_iff ha hb).mpr h.2.2

/-- The small initial multipliers have explicit square witnesses. -/
theorem initial_witnesses (n : ℕ) (hn : 0 < n) (hn' : n ≤ 8) :
    ∃ k : ℕ, 1 < k ∧ IsSquare (Nat.primeCounting k * Nat.primeCounting (k * n)) := by
  interval_cases n
  · exact ⟨2, by decide, 1, by decide +kernel⟩
  · exact ⟨27, by decide, 12, by decide +kernel⟩
  · exact ⟨8, by decide, 6, by decide +kernel⟩
  · exact ⟨2, by decide, 2, by decide +kernel⟩
  · exact ⟨2, by decide, 2, by decide +kernel⟩
  · exact ⟨9, by decide, 8, by decide +kernel⟩
  · exact ⟨3, by decide, 4, by decide +kernel⟩
  · exact ⟨5, by decide, 6, by decide +kernel⟩

/-- Every remaining even multiplier has overlapping prime-rank intervals with matching valuations. -/
def H1 : Prop := ∀ n : ℕ, 8 < n → Even n → ∃ a b : ℕ, 0 < a ∧ a < b ∧
  let p := Nat.nth Nat.Prime
  let L := max (p (a - 1)) ((p (b - 1) - 1) / n + 1)
  L < p a ∧ L * n < p b ∧ ∀ r : ℕ, a.factorization r % 2 = b.factorization r % 2

/-- Every remaining odd multiplier has overlapping prime-rank intervals with matching valuations. -/
def H2 : Prop := ∀ n : ℕ, 8 < n → Odd n → ∃ a b : ℕ, 0 < a ∧ a < b ∧
  let p := Nat.nth Nat.Prime
  let L := max (p (a - 1)) ((p (b - 1) - 1) / n + 1)
  L < p a ∧ L * n < p b ∧ ∀ r : ℕ, a.factorization r % 2 = b.factorization r % 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259789.main := by
  intro h₁ h₂ n hn
  by_cases h : n ≤ 8
  · exact initial_witnesses n hn h
  · apply (square_witness_iff (by omega : 1 < n)).mpr
    exact n.even_or_odd.elim (h₁ n (by omega)) (h₂ n (by omega))

/-- The original claim implies the two rank-interval obligations. -/
theorem target_iff_rank_intervals : (type_of% @OMA.S_oeis_a259789.main) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  · intro n hn _
    exact (square_witness_iff (by omega)).mp (h n (by omega))
  · intro n hn _
    exact (square_witness_iff (by omega)).mp (h n (by omega))

end OMA.R_oeis_a259789_R1
