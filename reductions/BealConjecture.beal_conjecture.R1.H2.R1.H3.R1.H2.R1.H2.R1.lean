import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1

-- Credit: @Cylonyx

/-!
For the cubic summand, the small weighted defect gives a finite collection
of integral Mordell curves. The finite prime certificates are proved here.
The completeness input for the 27 pairs comes from Bennett and Ghadermarzi,
*Mordell's equation: a classical approach*, with the corrected tables.
https://doi.org/10.1112/S1461157015000182
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-- The corridor defect maps to a Mordell curve with small coefficient. -/
private theorem corridor_mordell_identity (A B : ℤ) :
    (117 * B ^ 2) ^ 2 = (39 * A) ^ 3 - 4563 * (13 * A ^ 3 - 3 * B ^ 4) := by
  ring

/-- The singular zero-defect case is impossible for coprime bases.
Modulo 3 first forces 3|A; modulo 27 then forces 3|B. -/
private theorem corridor_zero_not_coprime (A B : ℕ)
    (h : 13 * A ^ 3 = 3 * B ^ 4) (hcop : Nat.Coprime A B) : False := by
  have hmod := congrArg (fun n : ℕ => n % 27) h
  have hsmall : ∀ a b : Fin 27,
      (13 * a.val ^ 3) % 27 = (3 * b.val ^ 4) % 27 →
      a.val % 3 = 0 ∧ b.val % 3 = 0 := by decide
  have hh : (13 * (A % 27) ^ 3) % 27 = (3 * (B % 27) ^ 4) % 27 := by
    simpa only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using hmod
  have hab := hsmall ⟨A % 27, Nat.mod_lt _ (by decide)⟩
    ⟨B % 27, Nat.mod_lt _ (by decide)⟩ hh
  simp only [Nat.mod_mod_of_dvd A (by decide : 3 ∣ 27),
    Nat.mod_mod_of_dvd B (by decide : 3 ∣ 27)] at hab
  have hg : 3 ∣ Nat.gcd A B := Nat.dvd_gcd
    (Nat.dvd_of_mod_eq_zero hab.1) (Nat.dvd_of_mod_eq_zero hab.2)
  rw [hcop] at hg
  norm_num at hg

/-- A prime occurring to exponent one or two excludes every power exponent ≥3. -/
private theorem prime_obstruction_no_power (n C z p : ℕ) (hp : Nat.Prime p)
    (hpn : p ∣ n) (hp3 : ¬ p ^ 3 ∣ n) (hz : 3 ≤ z) (heq : n = C ^ z) : False := by
  have hc : p ∣ C := hp.dvd_of_dvd_pow (heq ▸ hpn)
  apply hp3
  rw [heq]
  exact (pow_dvd_pow_of_dvd hc 3).trans (pow_dvd_pow C hz)

set_option maxRecDepth 8192 in
/-- Prime-divisibility certificates; the two large primes use `norm_num`. -/
private theorem corridorPairs_prime_obstruction (A B : ℕ) (hmem : (A,B) ∈ ({(1,1), (1,2), (1,3), (1,4), (1,5), (2,1), (2,3), (2,5),
   (3,1), (3,2), (3,4), (3,5), (4,1), (4,3), (4,5),
   (5,1), (5,2), (5,3), (5,4), (6,5), (7,6), (8,7),
   (13,10), (15,11), (17,12), (29,18), (107,48)} : Finset (ℕ × ℕ))) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ A ^ 3 + B ^ 4 ∧ ¬ p ^ 3 ∣ A ^ 3 + B ^ 4 := by
  have hprimes : Nat.Prime 12197 ∧ Nat.Prime 6533459 := by norm_num
  have hcert : ∀ ab : ℕ × ℕ, ab ∈ ({(1,1), (1,2), (1,3), (1,4), (1,5), (2,1), (2,3), (2,5),
   (3,1), (3,2), (3,4), (3,5), (4,1), (4,3), (4,5),
   (5,1), (5,2), (5,3), (5,4), (6,5), (7,6), (8,7),
   (13,10), (15,11), (17,12), (29,18), (107,48)} : Finset (ℕ × ℕ)) →
      ∃ p ∈ ({2,3,5,11,13,17,29,43,89,257,283,563,12197,6533459} : Finset ℕ),
        (p = 12197 ∨ p = 6533459 ∨ Nat.Prime p) ∧
          p ∣ ab.1 ^ 3 + ab.2 ^ 4 ∧ ¬ p ^ 3 ∣ ab.1 ^ 3 + ab.2 ^ 4 := by decide
  obtain ⟨p, _, hp, hpn, hp3⟩ := hcert (A,B) hmem
  refine ⟨p, ?_, hpn, hp3⟩
  rcases hp with rfl | rfl | hp
  · exact hprimes.1
  · exact hprimes.2
  · exact hp

/-- The finite manual list contains no perfect power of exponent ≥3. -/
private theorem corridorPairs_no_power (A B C z : ℕ) (hmem : (A,B) ∈ ({(1,1), (1,2), (1,3), (1,4), (1,5), (2,1), (2,3), (2,5),
   (3,1), (3,2), (3,4), (3,5), (4,1), (4,3), (4,5),
   (5,1), (5,2), (5,3), (5,4), (6,5), (7,6), (8,7),
   (13,10), (15,11), (17,12), (29,18), (107,48)} : Finset (ℕ × ℕ)))
    (hz : 3 ≤ z) : A ^ 3 + B ^ 4 ≠ C ^ z := by
  obtain ⟨p, hp, hpn, hp3⟩ := corridorPairs_prime_obstruction A B hmem
  exact prime_obstruction_no_power (A ^ 3 + B ^ 4) C z p hp hpn hp3 hz

/-- Completeness of the positive primitive pairs from the small-defect Mordell curves. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (d : ℤ), 0 < a → 0 < b → a.Coprime b →
    d = 13 * (a : ℤ) ^ 3 - 3 * (b : ℤ) ^ 4 →
    d ≠ 0 → d.natAbs ≤ 2191 →
    (117 * (b : ℤ) ^ 2) ^ 2 = (39 * (a : ℤ)) ^ 3 - 4563 * d →
    (a, b) ∈ ({(1,1), (1,2), (1,3), (1,4), (1,5), (2,1), (2,3), (2,5),
   (3,1), (3,2), (3,4), (3,5), (4,1), (4,3), (4,5),
   (5,1), (5,2), (5,3), (5,4), (6,5), (7,6), (8,7),
   (13,10), (15,11), (17,12), (29,18), (107,48)} : Finset (ℕ × ℕ))

/-- Cubic summand outside the classified defect window. -/
def H2 : Prop :=
  ∀ A B C q : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 → 5 ≤ q → q.Prime →
    A.Coprime B → A.Coprime C → B.Coprime C → 2 ≤ C → 2 ≤ max A B →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 8 = C % 8) → (Even B → C % 8 = 1) →
    (Even C → B % 8 = 7 ∧ B % 16 = 15) →
    2191 < (13 * (B : ℤ) ^ 3 - 3 * (A : ℤ) ^ 4).natAbs →
    A ^ 4 + B ^ 3 ≠ C ^ q

/-- Cubic output with another odd prime as the other summand exponent. -/
def H3 : Prop :=
  ∀ A B C p : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 → 5 ≤ p → p.Prime →
    A.Coprime B → A.Coprime C → B.Coprime C → 2 ≤ C → 2 ≤ max A B →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 8 = C % 8) → (Even B → C % 8 = 1 ∧ C % 16 = 1) →
    (Even C → B % 8 = 7) →
    A ^ 4 + B ^ p ≠ C ^ 3

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 A B C p q hA hB hC hp hpp hq hqp hpq hcubic hab hacbc hsize
    hpar hEvenA hEvenB hEvenC he
  obtain ⟨hac, hbc⟩ := hacbc
  obtain ⟨hC2, hmax⟩ := hsize
  have prime_ge_five {n : ℕ} (hn : n.Prime) (hn2 : 2 < n) (hn3 : n ≠ 3) : 5 ≤ n := by
    have hOdd := Nat.odd_iff.mp (hn.odd_of_ne_two (by omega))
    omega
  rcases hcubic with rfl | rfl
  · have hq5 := prime_ge_five hqp hq hpq.symm
    let d := 13 * (B : ℤ) ^ 3 - 3 * (A : ℤ) ^ 4
    by_cases hd : d.natAbs ≤ 2191
    · have hd0 : d ≠ 0 := by
        intro h
        have hNat : 13 * B ^ 3 = 3 * A ^ 4 := by
          have hInt : 13 * (B : ℤ) ^ 3 = 3 * (A : ℤ) ^ 4 := sub_eq_zero.mp h
          exact_mod_cast hInt
        exact corridor_zero_not_coprime B A hNat (Nat.Coprime.symm hab)
      have hmem := h1 B A d (Nat.pos_of_ne_zero hB) (Nat.pos_of_ne_zero hA)
        (Nat.Coprime.symm hab) rfl hd0 hd (corridor_mordell_identity B A)
      exact corridorPairs_no_power B A C q hmem (by omega) (by simpa only [add_comm] using he)
    · exact h2 A B C q hA hB hC hq5 hqp hab hac hbc hC2 hmax hpar hEvenA
        (fun h => (hEvenB h).1) (fun h => ⟨(hEvenC h).1, (hEvenC h).2 hq5⟩)
        (Nat.lt_of_not_ge hd) he
  · have hp5 := prime_ge_five hpp hp hpq
    exact h3 A B C p hA hB hC hp5 hpp hab hac hbc hC2 hmax hpar hEvenA
      (fun h => ⟨(hEvenB h).1, (hEvenB h).2 hp5⟩) (fun h => (hEvenC h).1) he

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1
