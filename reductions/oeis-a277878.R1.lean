import OMAStatements.S_oeis_a277878

-- A residue-class reduction of Rassias's conjecture (OEIS A277878).
-- Credit: @para1lel

namespace OMA.R_oeis_a277878_R1

private theorem prime_mod_ne_zero {q m : ℕ} (hq : q.Prime) (hm : 2 ≤ m) (hlt : m < q) :
    q % m ≠ 0 := by
  intro hzero
  exact hlt.ne ((Nat.dvd_prime_two_le hq hm).mp (Nat.dvd_of_mod_eq_zero hzero))

private theorem prime_mod_six {p : ℕ} (hp : p.Prime) (hlt : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hthree := prime_mod_ne_zero hp (show 2 ≤ 3 by decide) hlt
  omega

private theorem mul_sub_one_add {p r : ℕ} (hp : 1 ≤ p) :
    (p - 1) * r + r = p * r := by
  simpa only [Nat.add_mul, one_mul] using
    congrArg (fun k : ℕ => k * r) (Nat.sub_add_cancel hp)

private theorem witness {p r : ℕ} (hp : 3 ≤ p) (hr : r.Prime)
    (hq : ((p - 1) * r - 1).Prime) :
    ∃ q s : ℕ, q.Prime ∧ s.Prime ∧ s < q ∧ p * s = q + s + 1 := by
  have hr₂ := hr.two_le
  have hle : 2 * r ≤ (p - 1) * r := Nat.mul_le_mul_right r (by omega)
  have heq := mul_sub_one_add (r := r) (show 1 ≤ p by omega)
  exact ⟨(p - 1) * r - 1, r, hq, hr, by omega, by omega⟩

private theorem residual_witness {p : ℕ} (h : type_of% @OMA.S_oeis_a277878.main)
    (hp : p.Prime) (hp₃ : 3 < p)
    (hsmall : ∀ s ∈ ({2, 3, 5, 7} : Finset ℕ), ¬ ((p - 1) * s - 1).Prime) :
    ∃ r : ℕ, 11 ≤ r ∧ r.Prime ∧ ((p - 1) * r) % 5 ≠ 1 ∧ ((p - 1) * r - 1).Prime := by
  obtain ⟨q, r, hq, hr, hlt, hproduct⟩ := h p hp (by omega)
  have hsum := mul_sub_one_add (r := r) (show 1 ≤ p by omega)
  have hqeq : (p - 1) * r - 1 = q := by omega
  have hlarge : 11 ≤ r := by
    by_contra! hbound
    have htwo := hr.two_le
    have hmem : r ∈ ({2, 3, 5, 7} : Finset ℕ) := by
      interval_cases r <;> first | decide | exact False.elim ((by decide : ¬ Nat.Prime _) hr)
    exact hsmall r hmem (hqeq.symm ▸ hq)
  have hmod := prime_mod_ne_zero hq (show 2 ≤ 5 by decide) (show 5 < q by omega)
  exact ⟨r, hlarge, hr, by omega, hqeq.symm ▸ hq⟩

/-- For input primes congruent to 1 modulo 6, a residual witness is a prime
at least 11 whose linear candidate is prime and passes the test modulo 5. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 6 = 1 →
  (∀ s ∈ ({2, 3, 5, 7} : Finset ℕ), ¬ ((p - 1) * s - 1).Prime) →
  ∃ r : ℕ, 11 ≤ r ∧ r.Prime ∧ ((p - 1) * r) % 5 ≠ 1 ∧ ((p - 1) * r - 1).Prime

/-- For input primes congruent to 5 modulo 6, a residual witness must itself
be congruent to 5 modulo 6, with the same test modulo 5. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 6 = 5 →
  (∀ s ∈ ({2, 3, 5, 7} : Finset ℕ), ¬ ((p - 1) * s - 1).Prime) →
  ∃ k : ℕ, 1 ≤ k ∧ (6 * k + 5).Prime ∧
    ((p - 1) * (6 * k + 5)) % 5 ≠ 1 ∧ ((p - 1) * (6 * k + 5) - 1).Prime

/-- The residual cases are together equivalent to the original statement. -/
theorem reduction_iff : (H1 ∧ H2) ↔ type_of% @OMA.S_oeis_a277878.main := by
  constructor
  · rintro ⟨h₁, h₂⟩ p hp hp₃
    by_cases hsmall : ∀ s ∈ ({2, 3, 5, 7} : Finset ℕ), ¬ ((p - 1) * s - 1).Prime
    · have hp' : 3 < p := by
        by_contra! hle
        have heq : p = 3 := by omega
        subst p
        exact hsmall 2 (by decide) (by decide)
      rcases prime_mod_six hp hp' with hmod | hmod
      · obtain ⟨r, _, hr, _, hq⟩ := h₁ p hp hmod hsmall
        exact witness hp₃ hr hq
      · obtain ⟨k, _, hr, _, hq⟩ := h₂ p hp hmod hsmall
        exact witness hp₃ hr hq
    · push_neg at hsmall
      obtain ⟨r, hmem, hq⟩ := hsmall
      have hr : r.Prime := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> decide
      exact witness hp₃ hr hq
  · intro h
    constructor
    · intro p hp hp₆ hsmall
      have hp₂ := hp.two_le
      exact residual_witness h hp (by omega) hsmall
    · intro p hp hp₆ hsmall
      obtain ⟨r, hlarge, hr, hfive, hq⟩ := residual_witness h hp (by omega) hsmall
      have hqgt : 3 < (p - 1) * r - 1 := by
        have hle : 2 * r ≤ (p - 1) * r := Nat.mul_le_mul_right r (by omega)
        omega
      have hthree := prime_mod_ne_zero hq (show 2 ≤ 3 by decide) hqgt
      have hprod : ((p - 1) * r) % 3 = r % 3 := by
        rw [Nat.mul_mod, show (p - 1) % 3 = 1 by omega, one_mul, Nat.mod_mod]
      have hr₆ : r % 6 = 5 := by
        rcases prime_mod_six hr (by omega) with h₁ | h₅
        · omega
        · exact h₅
      have heq : 6 * (r / 6) + 5 = r := by omega
      exact ⟨r / 6, by omega, by simpa only [heq] using hr,
        by simpa only [heq] using hfive, by simpa only [heq] using hq⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a277878.main := by
  intro h₁ h₂
  exact reduction_iff.mp ⟨h₁, h₂⟩

end OMA.R_oeis_a277878_R1
