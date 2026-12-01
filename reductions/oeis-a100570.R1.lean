import OMAStatements.S_oeis_a100570

-- Reduction oeis-a100570.R1 of A100570: numbers that are not a square plus a semiprime.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a100570_R1

/-- Every positive number outside the twelve listed ones is a square plus a semiprime
(the open core). -/
def H1 : Prop :=
  ∀ m : ℕ, (0 < m ∧ ¬ ∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ m = k ^ 2 + p * q) → (m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 12 ∨ m = 17 ∨ m = 28 ∨ m = 32 ∨ m = 72 ∨ m = 108 ∨
      m = 117 ∨ m = 297 ∨ m = 657)

/-- None of the twelve listed numbers is (a finite check: the square part is at most m, and for
each choice the remainder either is or is not a product of two primes). -/
def H2 : Prop :=
  ∀ m : ℕ, (m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 12 ∨ m = 17 ∨ m = 28 ∨ m = 32 ∨ m = 72 ∨ m = 108 ∨
      m = 117 ∨ m = 297 ∨ m = 657) → (0 < m ∧ ¬ ∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ m = k ^ 2 + p * q)

/-- A product of two primes has exactly two prime factors counted with multiplicity. -/
lemma len_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).primeFactorsList.length = 2 := by
  have h := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
  rw [h.length_eq, List.length_append, Nat.primeFactorsList_prime hp,
    Nat.primeFactorsList_prime hq]
  rfl

/-- Turning the three-variable representation into a check on the single variable k: the
remainder m - k ^ 2 must have exactly two prime factors. -/
lemma bridge {m : ℕ}
    (hsearch : ∀ k : ℕ, k ^ 2 ≤ m → (m - k ^ 2).primeFactorsList.length ≠ 2) :
    ¬ ∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ m = k ^ 2 + p * q := by
  rintro ⟨k, p, q, hp, hq, heq⟩
  have hk : k ^ 2 ≤ m := by omega
  have hsub : m - k ^ 2 = p * q := by omega
  exact hsearch k hk (by rw [hsub]; exact len_two hp hq)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
lemma h2_true : H2 := by
  intro m hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, bridge ?_⟩
    intro k hk
    have hkb : k ≤ 1 := by nlinarith
    interval_cases k <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro k hk
    have hkb : k ≤ 1 := by nlinarith
    interval_cases k <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro k hk
    have hkb : k ≤ 1 := by nlinarith
    interval_cases k <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro k hk
    have hkb : k ≤ 3 := by nlinarith
    interval_cases k <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro k hk
    have hkb : k ≤ 4 := by nlinarith
    interval_cases k <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro k hk
    have hkb : k ≤ 5 := by nlinarith
    interval_cases k <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro k hk
    have hkb : k ≤ 5 := by nlinarith
    interval_cases k <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro k hk
    have hkb : k ≤ 8 := by nlinarith
    interval_cases k <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro k hk
    have hkb : k ≤ 10 := by nlinarith
    interval_cases k <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro k hk
    have hkb : k ≤ 10 := by nlinarith
    interval_cases k <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro k hk
    have hkb : k ≤ 17 := by nlinarith
    interval_cases k <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro k hk
    have hkb : k ≤ 25 := by nlinarith
    interval_cases k <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100570.main := by
  intro h1 h2
  ext m
  simp only [Set.mem_setOf_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_singleton,
    Set.mem_singleton_iff]
  exact ⟨fun h => h1 m h, fun h => h2 m h⟩

end OMA.R_oeis_a100570_R1
