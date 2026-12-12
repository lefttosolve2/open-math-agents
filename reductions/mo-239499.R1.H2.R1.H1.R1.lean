import OMAReductions.R_mo_239499_R1_H2_R1

/-!
A passing prime factor of `n² + 4` must have binary order exactly 4 modulo 8.
That order divides `n² + 3`. The latter integer is never a multiple of 9,
and its prime divisors other than 2 and 3 are 1 modulo 3, as witnessed by
`(n - 1) / 2` in the corresponding prime field, a root of `X² + X + 1`.
If `n` is prime to 3, even a single factor of 3 in the order is excluded.
The order constraint extends the exponent analysis of the semiprime reduction
`mo-239499.R2.H1.R1.H2.R2` to all prime factors.
-/

namespace OMA.R_mo_239499_R1_H2_R1_H1_R1

private theorem odd_square_mod_eight {n : ℕ} (hn : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h | h <;> norm_num [h]

private theorem nine_not_dvd (n : ℕ) : ¬ 9 ∣ n ^ 2 + 3 := by
  intro hd
  have ht : ∀ a : Fin 9, ((a.val : ℕ) ^ 2 + 3) % 9 ≠ 0 := by decide
  apply ht ⟨n % 9, Nat.mod_lt _ (by decide)⟩
  change ((n % 9) ^ 2 + 3) % 9 = 0
  rw [Nat.add_mod _ 3 9, ← Nat.pow_mod n, ← Nat.add_mod]
  exact Nat.mod_eq_zero_of_dvd hd

private theorem prime_support {n r : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (h : r ∣ n ^ 2 + 3) : r = 3 ∨ r % 3 = 1 := by
  by_cases hr3 : r = 3
  · exact Or.inl hr3
  right
  let : Fact r.Prime := ⟨hr⟩
  have htwo : (2 : ZMod r) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast hz)
    exact (not_le_of_gt hr2) (Nat.le_of_dvd (by decide) hd)
  let z := ((n : ZMod r) - 1) / 2
  have hn : (n : ZMod r) ^ 2 + 3 = 0 := by
    have hh := (ZMod.natCast_eq_zero_iff _ r).mpr h
    push_cast at hh
    exact hh
  have hz : z ^ 2 + z + 1 = 0 := by
    dsimp [z]
    field_simp
    linear_combination hn
  have hcube : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have hone : z ≠ 1 := by
    intro he
    rw [he] at hz
    have hzero : (3 : ZMod r) = 0 := by linear_combination hz
    have hd := (ZMod.natCast_eq_zero_iff 3 r).mp (by exact_mod_cast hzero)
    exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hd)
  have hord : orderOf z = 3 := orderOf_eq_prime hcube hone
  have hnonzero : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hcube
    exact zero_ne_one hcube
  have hd := ZMod.orderOf_dvd_card_sub_one hnonzero
  rw [hord] at hd
  have := Nat.mod_eq_zero_of_dvd hd
  omega

private theorem order_constraints {n p : ℕ} (hn : n % 2 = 1) (hp : p.Prime)
    (hpd : p ∣ 4 + n ^ 2) (hpass : (2 : ZMod p) ^ ((4 + n ^ 2 - 1) / 2) = -1) :
    orderOf (2 : ZMod p) % 8 = 4 ∧ orderOf (2 : ZMod p) ∣ n ^ 2 + 3 := by
  have h8 : (n ^ 2 + 3) % 8 = 4 := by have := odd_square_mod_eight hn; omega
  have hp2 : 2 < p := by
    have hmin := hp.two_le
    by_contra! h
    have he : p = 2 := by omega
    subst p
    have := Nat.mod_eq_zero_of_dvd hpd
    omega
  let : Fact p.Prime := ⟨hp⟩
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro he
    have hz : (2 : ZMod p) = 0 := by linear_combination -he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hd)
  let d := orderOf (2 : ZMod p)
  let e := (4 + n ^ 2 - 1) / 2
  have he : 2 * e = n ^ 2 + 3 := by dsimp [e]; omega
  have hd : d ∣ n ^ 2 + 3 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← he, mul_comm 2 e, pow_mul, show (2 : ZMod p) ^ e = -1 from hpass, neg_one_sq]
  have hnd : ¬ d ∣ e := fun h => hneg (hpass.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨k, hk⟩ := hd
  have hko : k % 2 = 1 := by
    by_contra hkodd
    have hkd : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨j, hj⟩ := hkd
    apply hnd
    refine ⟨j, ?_⟩
    rw [← he, hj, ← Nat.mul_left_comm] at hk
    omega
  have ht : ∀ i j : Fin 8, j.val % 2 = 1 → (i.val * j.val) % 8 = 4 → i.val = 4 := by decide
  refine ⟨ht ⟨d % 8, Nat.mod_lt _ (by decide)⟩ ⟨k % 8, Nat.mod_lt _ (by decide)⟩ ?_ ?_, ⟨k, hk⟩⟩
  · change k % 8 % 2 = 1
    omega
  · change (d % 8 * (k % 8)) % 8 = 4
    rw [← Nat.mul_mod, ← hk, h8]

private def admissible (n p : ℕ) : Prop :=
  let d := orderOf (2 : ZMod p)
  d % 8 = 4 ∧ ¬ 9 ∣ d ∧ (3 ∣ d → 3 ∣ n) ∧
    ∀ r : ℕ, r.Prime → 2 < r → r ∣ d → r = 3 ∨ r % 3 = 1

private theorem admissible_of_pass {n p : ℕ} (hn : n % 2 = 1) (hp : p.Prime)
    (hpd : p ∣ 4 + n ^ 2) (hpass : (2 : ZMod p) ^ ((4 + n ^ 2 - 1) / 2) = -1) :
    admissible n p := by
  obtain ⟨h8, hd⟩ := order_constraints hn hp hpd hpass
  refine ⟨h8, fun h => nine_not_dvd n (h.trans hd), ?_, ?_⟩
  · intro h
    have hh := Nat.mod_eq_zero_of_dvd (h.trans hd)
    have hsq : n ^ 2 % 3 = 0 := by omega
    exact Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hsq)
  · intro r hr hr2 h
    exact prime_support hr hr2 (h.trans hd)

/-- Candidates whose index is divisible by 3 can have a single factor of 3 in each binary order. -/
def H1 : Prop := ∀ n : ℕ, n % 2 = 1 → 3 ∣ n → ¬ 17 ∣ 4 + n ^ 2 →
  Squarefree (4 + n ^ 2) → ¬ (4 + n ^ 2).Prime →
  (∀ p : ℕ, p.Prime → p ∣ 4 + n ^ 2 → admissible n p) →
  ∃ q : ℕ, q.Prime ∧ q ∣ 4 + n ^ 2 ∧ ¬ orderOf (2 : ZMod q) ∣ n ^ 2 + 3

/-- Candidates whose index is prime to 3 have binary orders supported only on 2 and primes 1 modulo 3. -/
def H2 : Prop := ∀ n : ℕ, n % 2 = 1 → ¬ 3 ∣ n → ¬ 17 ∣ 4 + n ^ 2 →
  Squarefree (4 + n ^ 2) → ¬ (4 + n ^ 2).Prime →
  (∀ p : ℕ, p.Prime → p ∣ 4 + n ^ 2 → admissible n p) →
  ∃ q : ℕ, q.Prime ∧ q ∣ 4 + n ^ 2 ∧ ¬ orderOf (2 : ZMod q) ∣ n ^ 2 + 3

theorem main : H1 → H2 → OMA.R_mo_239499_R1_H2_R1.H1 := by
  intro h1 h2 n hn
  dsimp only
  intro h17 hs hc
  by_contra h
  push Not at h
  have ha (p : ℕ) (hp : p.Prime) (hd : p ∣ 4 + n ^ 2) : admissible n p :=
    admissible_of_pass hn hp hd (h p hp hd)
  by_cases h3 : 3 ∣ n
  · obtain ⟨q, hq, hd, hbad⟩ := h1 n hn h3 h17 hs hc ha
    exact hbad (order_constraints hn hq hd (h q hq hd)).2
  · obtain ⟨q, hq, hd, hbad⟩ := h2 n hn h3 h17 hs hc ha
    exact hbad (order_constraints hn hq hd (h q hq hd)).2

end OMA.R_mo_239499_R1_H2_R1_H1_R1
