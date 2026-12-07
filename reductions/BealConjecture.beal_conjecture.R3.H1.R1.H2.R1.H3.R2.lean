import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1

-- Credit: @Cylonyx

/-!
Separate unit summands from the case of three nonunit bases. Pairwise
coprimality forces at least three distinct base primes in the nonunit case.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R2

private theorem no_coprime_triple_two_prime_support {A B C p q : ℕ}
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C)
    (hAB : Nat.Coprime A B) (hAC : Nat.Coprime A C) (hBC : Nat.Coprime B C)
    (hsupp : ∀ r : ℕ, r.Prime → r ∣ A * B * C → r = p ∨ r = q) : False := by
  obtain ⟨pa, hpa, hdA⟩ := Nat.exists_prime_and_dvd (by omega : A ≠ 1)
  obtain ⟨pb, hpb, hdB⟩ := Nat.exists_prime_and_dvd (by omega : B ≠ 1)
  obtain ⟨pc, hpc, hdC⟩ := Nat.exists_prime_and_dvd (by omega : C ≠ 1)
  have ca : pa = p ∨ pa = q :=
    hsupp pa hpa (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdA B) C)
  have cb : pb = p ∨ pb = q :=
    hsupp pb hpb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdB A) C)
  have cc : pc = p ∨ pc = q :=
    hsupp pc hpc (dvd_mul_of_dvd_right hdC (A * B))
  have clash : ∀ {X Y r : ℕ}, Nat.Coprime X Y → r.Prime → r ∣ X → r ∣ Y → False := by
    intro X Y r hco hr h1 h2
    have : r ∣ 1 := by
      rw [← hco]
      exact Nat.dvd_gcd h1 h2
    exact hr.ne_one (Nat.dvd_one.mp this)
  rcases ca with ha | ha <;> rcases cb with hb | hb <;> rcases cc with hc | hc
  · exact clash hAB hpa hdA (by rwa [ha, ← hb])
  · exact clash hAB hpa hdA (by rwa [ha, ← hb])
  · exact clash hAC hpa hdA (by rwa [ha, ← hc])
  · exact clash hBC hpb hdB (by rwa [hb, ← hc])
  · exact clash hBC hpb hdB (by rwa [hb, ← hc])
  · exact clash hAC hpa hdA (by rwa [ha, ← hc])
  · exact clash hAB hpa hdA (by rwa [ha, ← hb])
  · exact clash hAB hpa hdA (by rwa [ha, ← hb])

/-- Unit summands reduce to the consecutive-powers case of Mihăilescu's theorem. -/
def H1 : Prop :=
  ∀ b c y z : ℕ, 2 ≤ b → 2 ≤ c → 3 ≤ y → 3 ≤ z → 1 + b ^ y ≠ c ^ z

/-- The nonunit branch needs at least three distinct prime divisors. -/
def H2 : Prop :=
  ∀ a b c i j r : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → a.Coprime b →
    (i.Prime ∧ Odd i) → (j.Prime ∧ Odd j) → (r.Prime ∧ Odd r) → i < j →
    (a.Coprime c ∧ b.Coprime c) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → 8 ∣ a + b) →
    (¬ ∃ p q : ℕ, ∀ l : ℕ, l.Prime → l ∣ a * b * c → l = p ∨ l = q) →
    a ^ i + b ^ j ≠ c ^ r

private theorem ge_three_of_odd_prime {n : ℕ} (h : n.Prime ∧ Odd n) : 3 ≤ n := by
  have h2 := h.1.two_le
  obtain ⟨k, hk⟩ := h.2
  omega

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1.H3 := by
  intro h1 h2 a b c i j r ha hb _ hab hi hj hr hij hcop ⟨hc, hmax⟩ hpar hres heq
  by_cases hua : a = 1
  · have hb2 : 2 ≤ b := by simpa [hua, max_eq_right (show 1 ≤ b by omega)] using hmax
    exact h1 b c j r hb2 hc (ge_three_of_odd_prime hj) (ge_three_of_odd_prime hr)
      (by simpa [hua] using heq)
  by_cases hub : b = 1
  · have ha2 : 2 ≤ a := by simpa [hub, max_eq_left (show 1 ≤ a by omega)] using hmax
    exact h1 a c i r ha2 hc (ge_three_of_odd_prime hi) (ge_three_of_odd_prime hr)
      (by simpa [hub, Nat.add_comm] using heq)
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  have hsupport : ¬ ∃ p q : ℕ, ∀ l : ℕ, l.Prime → l ∣ a * b * c → l = p ∨ l = q := by
    rintro ⟨p, q, hpq⟩
    exact no_coprime_triple_two_prime_support ha2 hb2 hc hab hcop.1 hcop.2 hpq
  exact h2 a b c i j r ha2 hb2 hc hab hi hj hr hij hcop hpar hres hsupport heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R2
