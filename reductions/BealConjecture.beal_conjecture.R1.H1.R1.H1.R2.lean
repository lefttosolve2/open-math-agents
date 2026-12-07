import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1

-- Credit: @Cylonyx

/-!
Pacetti–Villagra Torcomian, Theorem B, https://arxiv.org/abs/2512.17845,
excludes the mixed signature when the variable-power base is odd and divisible
by 3 or 5, outside an explicit set of exceptional primes.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R2

/-- The nonzero primitive part of Pacetti–Villagra Torcomian's Theorem B. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → p ∉ ({2, 7, 11, 13, 19, 29, 31, 41, 61} : Finset ℕ) →
    ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1 →
      a ^ 5 + b ^ p + c ^ 3 = 0 → Odd b → ((3 : ℤ) ∣ b ∨ (5 : ℤ) ∣ b) → False

/-- The signatures and base conditions outside the scope of Theorem B. -/
def H2 : Prop :=
  ∀ {a b c x y z : ℕ}, 0 < a → 0 < b → 0 < c → a.Coprime b →
    2 < x → 2 < y → 2 < z → x.Prime → y.Prime → z.Prime → x ≤ y →
    (x ≠ 5 ∨ y ≤ 109 ∨ z ≠ 3 ∨ b % 2 ≠ 1 ∨ ¬ b.Coprime 15 ∨ 3 ∣ c) →
    ¬ (x = 5 ∧ z = 3 ∧ Odd b ∧ (3 ∣ b ∨ 5 ∣ b) ∧
      y ∉ ({2, 7, 11, 13, 19, 29, 31, 41, 61} : Finset ℕ)) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1.H1 := by
  intro h1 h2 a b c x y z ha hb hc hab hx hy hz hxP hyP hzP hxy hres heq
  by_cases covered : x = 5 ∧ z = 3 ∧ Odd b ∧ (3 ∣ b ∨ 5 ∣ b) ∧
      y ∉ ({2, 7, 11, 13, 19, 29, 31, 41, 61} : Finset ℕ)
  · obtain ⟨rfl, rfl, hodd, hdiv, hex⟩ := covered
    have heqZ : (a : ℤ) ^ 5 + (b : ℤ) ^ y = (c : ℤ) ^ 3 := by exact_mod_cast heq
    have hsum : (a : ℤ) ^ 5 + (b : ℤ) ^ y + (-(c : ℤ)) ^ 3 = 0 := by
      rw [heqZ]
      ring
    have hg : Nat.gcd (Nat.gcd (a : ℤ).natAbs (b : ℤ).natAbs) (-(c : ℤ)).natAbs = 1 := by
      simp [hab.gcd_eq_one]
    have hdivZ : (3 : ℤ) ∣ (b : ℤ) ∨ (5 : ℤ) ∣ (b : ℤ) := by
      obtain h | h := hdiv
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    exact h1 y hyP hex a b (-c : ℤ) (by omega) (by omega) (by omega)
      hg hsum (by exact_mod_cast hodd) hdivZ
  · exact h2 ha hb hc hab hx hy hz hxP hyP hzP hxy hres covered heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R2
