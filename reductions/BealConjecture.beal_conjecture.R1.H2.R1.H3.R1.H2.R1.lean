import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H3.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H2.R1.H3.R1.H2
-- Credit: @susysutskevar

/-!
# Local Obstructions and Equal-Exponent Cyclotomic Descent for `A^4 + B^p = C^q`

Reduces `OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1.H2` (`A^4 + B^p ≠ C^q` for positive
`A, B, C` with `Nat.gcd A B = 1` and odd primes `p, q > 2`) into three pieces:

* `H1`: Unconditional local invariants (pairwise coprimality, exact 2-adic/mod-8/mod-16 parity
  obstructions, mod-3 and mod-5 obstructions) plus exact cyclotomic cofactor descent when `p = q`
  (`C - B = u^4` and `(C^p - B^p) / (C - B) = v^4` when `¬ p ∣ C - B`, or `p * (C - B) = u^4`
  and `(C^p - B^p) / (C - B) = p * v^4` when `p ∣ C - B`, with `u * v = A`, `u.Coprime v`, and
  every prime `l ∣ v` satisfying `2 * p ∣ l - 1`).
* `H2`: Equal-exponent `(4, p, p)` core equipped with all local and cyclotomic descent invariants.
* `H3`: Distinct-exponent `(4, p, q)` core (`p ≠ q`) equipped with all local invariants.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1

/-- Local parity/mod-8/mod-16/mod-3/mod-5 obstructions and equal-exponent cyclotomic cofactor
descent for primitive solutions to `A^4 + B^p = C^q` with odd primes `p, q > 2`. -/
def H1 : Prop :=
  ∀ {A B C p q : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    2 < p → p.Prime → 2 < q → q.Prime →
    Nat.gcd A B = 1 → A ^ 4 + B ^ p = C ^ q →
    A.Coprime C ∧ B.Coprime C ∧ 2 ∣ A * B * C ∧
    ((2 ∣ A ∧ B % 2 = 1 ∧ C % 2 = 1 ∧ B % 8 = C % 8 ∧ B ^ p % 16 = C ^ q % 16) ∨
     (2 ∣ B ∧ A % 2 = 1 ∧ C % 2 = 1 ∧ C % 8 = 1 ∧ (B ^ p + 1) % 16 = C ^ q % 16) ∨
     (2 ∣ C ∧ A % 2 = 1 ∧ B % 2 = 1 ∧ B % 8 = 7 ∧ (B ^ p + 1) % 16 = C ^ q % 16)) ∧
    (C ^ q % 3 = B ^ p % 3 ∨ C ^ q % 3 = (B ^ p + 1) % 3) ∧
    (C ^ q % 5 = B ^ p % 5 ∨ C ^ q % 5 = (B ^ p + 1) % 5) ∧
    (p = q → B < C ∧
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v = A ∧ u.Coprime v ∧
        (∀ l : ℕ, l.Prime → l ∣ v → 2 * p ∣ l - 1) ∧
        ((¬ p ∣ C - B ∧ C - B = u ^ 4 ∧ (C ^ p - B ^ p) / (C - B) = v ^ 4) ∨
         (p ∣ C - B ∧ p ∣ u ∧ ¬ p ∣ v ∧ p * (C - B) = u ^ 4 ∧
          (C ^ p - B ^ p) / (C - B) = p * v ^ 4)))

/-- Equal-exponent `(4, p, p)` core equipped with local congruences and cyclotomic descent. -/
def H2 : Prop :=
  ∀ {A B C p : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    2 < p → p.Prime → Nat.gcd A B = 1 →
    A.Coprime C → B.Coprime C → 2 ∣ A * B * C →
    ((2 ∣ A ∧ B % 2 = 1 ∧ C % 2 = 1 ∧ B % 8 = C % 8 ∧ B ^ p % 16 = C ^ p % 16) ∨
     (2 ∣ B ∧ A % 2 = 1 ∧ C % 2 = 1 ∧ C % 8 = 1 ∧ (B ^ p + 1) % 16 = C ^ p % 16) ∨
     (2 ∣ C ∧ A % 2 = 1 ∧ B % 2 = 1 ∧ B % 8 = 7 ∧ (B ^ p + 1) % 16 = C ^ p % 16)) →
    (C ^ p % 3 = B ^ p % 3 ∨ C ^ p % 3 = (B ^ p + 1) % 3) →
    (C ^ p % 5 = B ^ p % 5 ∨ C ^ p % 5 = (B ^ p + 1) % 5) →
    B < C →
    (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v = A ∧ u.Coprime v ∧
      (∀ l : ℕ, l.Prime → l ∣ v → 2 * p ∣ l - 1) ∧
      ((¬ p ∣ C - B ∧ C - B = u ^ 4 ∧ (C ^ p - B ^ p) / (C - B) = v ^ 4) ∨
       (p ∣ C - B ∧ p ∣ u ∧ ¬ p ∣ v ∧ p * (C - B) = u ^ 4 ∧
        (C ^ p - B ^ p) / (C - B) = p * v ^ 4))) →
    A ^ 4 + B ^ p ≠ C ^ p

/-- Distinct-exponent `(4, p, q)` core equipped with pairwise coprimality and local congruences. -/
def H3 : Prop :=
  ∀ {A B C p q : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    2 < p → p.Prime → 2 < q → q.Prime → p ≠ q → Nat.gcd A B = 1 →
    A.Coprime C → B.Coprime C → 2 ∣ A * B * C →
    ((2 ∣ A ∧ B % 2 = 1 ∧ C % 2 = 1 ∧ B % 8 = C % 8 ∧ B ^ p % 16 = C ^ q % 16) ∨
     (2 ∣ B ∧ A % 2 = 1 ∧ C % 2 = 1 ∧ C % 8 = 1 ∧ (B ^ p + 1) % 16 = C ^ q % 16) ∨
     (2 ∣ C ∧ A % 2 = 1 ∧ B % 2 = 1 ∧ B % 8 = 7 ∧ (B ^ p + 1) % 16 = C ^ q % 16)) →
    (C ^ q % 3 = B ^ p % 3 ∨ C ^ q % 3 = (B ^ p + 1) % 3) →
    (C ^ q % 5 = B ^ p % 5 ∨ C ^ q % 5 = (B ^ p + 1) % 5) →
    A ^ 4 + B ^ p ≠ C ^ q

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 A B C p q hA hB hC hp hpprime hq hqprime hgcd heq
  obtain ⟨hAC, hBC, hev, h2c, h3m, h5m, hcyc⟩ :=
    h1 hA hB hC hp hpprime hq hqprime hgcd heq
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨hBC_lt, hdesc⟩ := hcyc rfl
    exact h2 hA hB hC hp hpprime hgcd hAC hBC hev h2c h3m h5m hBC_lt hdesc heq
  · exact h3 hA hB hC hp hpprime hq hqprime hpq hgcd hAC hBC hev h2c h3m h5m heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1
