import OMAStatements.S_oeis_a240167

-- Reduction oeis-a240167.R1 of A240167: Lesser of the first cousin prime pair with n digits.
-- Credit: @HamsaOmar-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a240167_R1

open OMA.S_oeis_a240167

private theorem crossing {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hl : p < 10 ^ n) (hu : 10 ^ n ≤ p + 4) : p = 10 ^ n - 3 := by
  have hten : 10 ≤ 10 ^ n := by
    simpa using (pow_le_pow_right' (by decide : 1 ≤ (10 : ℕ)) hn)
  have heven : 10 ^ n % 2 = 0 := Nat.even_iff.mp
    ((show Even (10 : ℕ) by decide).pow_of_ne_zero (by omega))
  have hmod : 10 ^ n % 3 = 1 := by
    simpa [Nat.ModEq] using (show (10 : ℕ) ≡ 1 [MOD 3] by decide).pow n
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have offsets : 10 ^ n = p + 1 ∨ 10 ^ n = p + 2 ∨ 10 ^ n = p + 3 ∨ 10 ^ n = p + 4 := by omega
  rcases offsets with h | h | h | h
  · rw [h] at hmod
    have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have : 3 = p := ((Nat.dvd_prime hp).mp h3).resolve_left (by decide)
    omega
  · rw [h, Nat.add_mod, hpodd] at heven
    contradiction
  · omega
  · rw [h, Nat.add_mod, hpodd] at heven
    contradiction

private theorem power_two_index {n : ℕ} (hn : 1 ≤ n) (hp : (10 ^ n + 1).Prime) :
    ∃ k : ℕ, n = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd n with h | ⟨r, hr, ⟨t, ht⟩, ho⟩
  · exact h
  · have htpos : 0 < t := by
      by_contra! hz
      have : t = 0 := by omega
      simp [this] at ht
      omega
    have htlt : t < n := by
      have htwo := hr.two_le
      nlinarith [Nat.mul_le_mul_right t htwo]
    have hdiv : 10 ^ t + 1 ∣ 10 ^ n + 1 := by
      have h := ho.nat_add_dvd_pow_add_pow (10 ^ t) 1
      simpa [one_pow, ← pow_mul, ht, Nat.mul_comm t r] using h
    have hpos : 0 < (10 : ℕ) ^ t := by positivity
    have hlt : (10 : ℕ) ^ t < 10 ^ n := Nat.pow_lt_pow_right (by decide) htlt
    rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega

private theorem mod_thirteen (j : ℕ) : 10 ^ (4 * 4 ^ j) ≡ 3 [MOD 13] := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, ← Nat.mul_assoc, pow_mul]
    exact (ih.pow 4).trans (by decide)

private theorem exceptional_index {n : ℕ} (hn : 2 ≤ n)
    (hminus : (10 ^ n - 3).Prime) (hplus : (10 ^ n + 1).Prime) :
    ∃ j : ℕ, n = 2 * 4 ^ j := by
  obtain ⟨k, hk⟩ := power_two_index (by omega) hplus
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · cases t with
    | zero => simp_all
    | succ t =>
      have heq : n = 4 * 4 ^ t := by
        rw [hk, ht, show t + 1 + (t + 1) = 2 * t + 2 by omega, pow_add, pow_mul]
        simp [Nat.mul_comm]
      have hmod := mod_thirteen t
      rw [← heq] at hmod
      change 10 ^ n % 13 = 3 at hmod
      have hbig : 100 ≤ 10 ^ n := by
        simpa using (pow_le_pow_right' (by decide : 1 ≤ (10 : ℕ)) hn)
      have hd : 13 ∣ 10 ^ n - 3 := Nat.dvd_of_mod_eq_zero (by omega)
      rcases (Nat.dvd_prime hminus).mp hd with h | h <;> omega
  · refine ⟨t, ?_⟩
    rw [hk, ht, pow_succ, pow_mul]
    simp [Nat.mul_comm]

/-- The count of cousin pairs, indexed by the lesser prime, increases in each decade. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ,
  p.Prime ∧ (p + 4).Prime ∧ 10 ^ (n - 1) ≤ p ∧ p < 10 ^ n

/-- A second start is needed only at these possible boundary pairs. -/
def H2 : Prop := ∀ j : ℕ, let n := 2 * 4 ^ j
  (10 ^ n - 3).Prime → (10 ^ n + 1).Prime → ∃ p : ℕ,
    p.Prime ∧ (p + 4).Prime ∧ 10 ^ (n - 1) ≤ p ∧ p < 10 ^ n ∧ p ≠ 10 ^ n - 3

theorem exact_split : (type_of% @OMA.S_oeis_a240167.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro n hn
      obtain ⟨p, hp, hp4, hlo, hhi⟩ := h n hn
      exact ⟨p, hp, hp4, hlo, by omega⟩
    · intro j n _ _
      have hn : 1 ≤ n := by
        change 0 < 2 * 4 ^ j
        positivity
      obtain ⟨p, hp1, hp4, hlo, hhi⟩ := h n hn
      exact ⟨p, hp1, hp4, hlo, by omega, by omega⟩
  · rintro ⟨increment, second⟩ n hn
    by_cases h1 : n = 1
    · subst n
      exact ⟨3, by unfold IsCousinPairWithDigits; decide⟩
    obtain ⟨p, hp, hp4, hlo, hhi⟩ := increment n hn
    by_cases inside : p + 4 < 10 ^ n
    · exact ⟨p, hp, hp4, hlo, inside⟩
    have hcross := crossing hn hp hhi (by omega)
    have hten : 10 ≤ 10 ^ n := by
      simpa using (pow_le_pow_right' (by decide : 1 ≤ (10 : ℕ)) hn)
    have hplus : (10 ^ n + 1).Prime := by rwa [show 10 ^ n + 1 = p + 4 by omega]
    have hminus : (10 ^ n - 3).Prime := hcross ▸ hp
    obtain ⟨j, hj⟩ := exceptional_index (by omega) hminus hplus
    subst n
    obtain ⟨q, hq, hq4, hql, hqu, hne⟩ := second j hminus hplus
    refine ⟨q, hq, hq4, hql, ?_⟩
    by_contra! h
    exact hne (crossing hn hq hqu h)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240167.main := by
  intro h₁ h₂
  exact exact_split.mpr ⟨h₁, h₂⟩

end OMA.R_oeis_a240167_R1
