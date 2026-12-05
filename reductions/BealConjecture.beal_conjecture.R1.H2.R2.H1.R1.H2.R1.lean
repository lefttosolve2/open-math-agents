import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1

-- Reduction BealConjecture.beal_conjecture.R1.H2.R2.H1.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H2.R2.H1.R1.H2
-- Credit: @susysutskevar

/-!
# Local Obstructions and Equal-Exponent Cyclotomic Descent for Pure-`ℕ` `(p, q, 4)` Equations

Reduces `OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1.H2` (`a^p + b^q ≠ w^4`,
`a^p ≠ b^q + w^4`, and `b^q ≠ a^p + w^4` for pairwise coprime positive `a, b, w` with
`2 ∣ a * b * w` and odd primes `2 < p ≤ q`) into four hypotheses:

* `H1`: Unconditional local congruences (mod 8, mod 16, mod 3, mod 5) and equal-exponent (`p = q`)
  cyclotomic cofactor descent for the sum equation `a^p + b^q = w^4`.
* `H2`: Unconditional local congruences (mod 8, mod 16, mod 3, mod 5) and equal-exponent (`r = s`)
  cyclotomic cofactor descent for the difference equation `x^r = y^s + w^4`.
* `H3`: Equal-exponent `(p, p, 4)` core (both sum and difference) equipped with `H1` and `H2`.
* `H4`: Distinct-exponent `(p, q, 4)` core (`p ≠ q`, both sum and difference) equipped with `H1`
  and `H2`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1

/-- Local mod-8/16/3/5 obstructions and equal-exponent cyclotomic descent for `a^p + b^q = w^4`. -/
def H1 : Prop :=
  ∀ {p q a b w : ℕ}, p.Prime → q.Prime → 2 < p → 2 < q →
    0 < a → 0 < b → 0 < w → a.Coprime b → a.Coprime w → b.Coprime w → 2 ∣ a * b * w →
    a ^ p + b ^ q = w ^ 4 →
    ((2 ∣ w ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ (a ^ p + b ^ q) % 16 = 0) ∨
     (2 ∣ a ∧ b % 2 = 1 ∧ w % 2 = 1 ∧ b % 8 = 1 ∧ (a ^ p + b ^ q) % 16 = 1) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ w % 2 = 1 ∧ a % 8 = 1 ∧ (a ^ p + b ^ q) % 16 = 1)) ∧
    ((a ^ p + b ^ q) % 3 = 0 ∨ (a ^ p + b ^ q) % 3 = 1) ∧
    ((a ^ p + b ^ q) % 5 = 0 ∨ (a ^ p + b ^ q) % 5 = 1) ∧
    (p = q →
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v = w ∧ u.Coprime v ∧
        (∀ l : ℕ, l.Prime → l ∣ v → 2 * p ∣ l - 1) ∧
        ((¬ p ∣ a + b ∧ a + b = u ^ 4 ∧ (a ^ p + b ^ p) / (a + b) = v ^ 4) ∨
         (p ∣ a + b ∧ p ∣ u ∧ ¬ p ∣ v ∧ p * (a + b) = u ^ 4 ∧
          (a ^ p + b ^ p) / (a + b) = p * v ^ 4)))

/-- Local mod-8/16/3/5 obstructions and equal-exponent cyclotomic descent for `x^r = y^s + w^4`. -/
def H2 : Prop :=
  ∀ {r s x y w : ℕ}, r.Prime → s.Prime → 2 < r → 2 < s →
    0 < x → 0 < y → 0 < w → x.Coprime y → x.Coprime w → y.Coprime w → 2 ∣ x * y * w →
    x ^ r = y ^ s + w ^ 4 →
    ((2 ∣ w ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ x % 8 = y % 8 ∧ x ^ r % 16 = y ^ s % 16) ∨
     (2 ∣ x ∧ y % 2 = 1 ∧ w % 2 = 1 ∧ y % 8 = 7 ∧ (y ^ s + 1) % 16 = x ^ r % 16) ∨
     (2 ∣ y ∧ x % 2 = 1 ∧ w % 2 = 1 ∧ x % 8 = 1 ∧ (y ^ s + 1) % 16 = x ^ r % 16)) ∧
    (x ^ r % 3 = y ^ s % 3 ∨ x ^ r % 3 = (y ^ s + 1) % 3) ∧
    (x ^ r % 5 = y ^ s % 5 ∨ x ^ r % 5 = (y ^ s + 1) % 5) ∧
    (r = s → y < x ∧
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v = w ∧ u.Coprime v ∧
        (∀ l : ℕ, l.Prime → l ∣ v → 2 * r ∣ l - 1) ∧
        ((¬ r ∣ x - y ∧ x - y = u ^ 4 ∧ (x ^ r - y ^ r) / (x - y) = v ^ 4) ∨
         (r ∣ x - y ∧ r ∣ u ∧ ¬ r ∣ v ∧ r * (x - y) = u ^ 4 ∧
          (x ^ r - y ^ r) / (x - y) = r * v ^ 4)))

/-- Equal-exponent `(p, p, 4)` core (sum and difference) equipped with local and cyclotomic
invariants. -/
def H3 : Prop :=
  (∀ {p a b w : ℕ}, p.Prime → 2 < p → 0 < a → 0 < b → 0 < w →
    a.Coprime b → a.Coprime w → b.Coprime w → 2 ∣ a * b * w →
    ((2 ∣ w ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ (a ^ p + b ^ p) % 16 = 0) ∨
     (2 ∣ a ∧ b % 2 = 1 ∧ w % 2 = 1 ∧ b % 8 = 1 ∧ (a ^ p + b ^ p) % 16 = 1) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ w % 2 = 1 ∧ a % 8 = 1 ∧ (a ^ p + b ^ p) % 16 = 1)) →
    ((a ^ p + b ^ p) % 3 = 0 ∨ (a ^ p + b ^ p) % 3 = 1) →
    ((a ^ p + b ^ p) % 5 = 0 ∨ (a ^ p + b ^ p) % 5 = 1) →
    (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v = w ∧ u.Coprime v ∧
      (∀ l : ℕ, l.Prime → l ∣ v → 2 * p ∣ l - 1) ∧
      ((¬ p ∣ a + b ∧ a + b = u ^ 4 ∧ (a ^ p + b ^ p) / (a + b) = v ^ 4) ∨
       (p ∣ a + b ∧ p ∣ u ∧ ¬ p ∣ v ∧ p * (a + b) = u ^ 4 ∧
        (a ^ p + b ^ p) / (a + b) = p * v ^ 4))) →
    a ^ p + b ^ p ≠ w ^ 4) ∧
  (∀ {r x y w : ℕ}, r.Prime → 2 < r → 0 < x → 0 < y → 0 < w →
    x.Coprime y → x.Coprime w → y.Coprime w → 2 ∣ x * y * w →
    ((2 ∣ w ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ x % 8 = y % 8 ∧ x ^ r % 16 = y ^ r % 16) ∨
     (2 ∣ x ∧ y % 2 = 1 ∧ w % 2 = 1 ∧ y % 8 = 7 ∧ (y ^ r + 1) % 16 = x ^ r % 16) ∨
     (2 ∣ y ∧ x % 2 = 1 ∧ w % 2 = 1 ∧ x % 8 = 1 ∧ (y ^ r + 1) % 16 = x ^ r % 16)) →
    (x ^ r % 3 = y ^ r % 3 ∨ x ^ r % 3 = (y ^ r + 1) % 3) →
    (x ^ r % 5 = y ^ r % 5 ∨ x ^ r % 5 = (y ^ r + 1) % 5) →
    y < x →
    (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v = w ∧ u.Coprime v ∧
      (∀ l : ℕ, l.Prime → l ∣ v → 2 * r ∣ l - 1) ∧
      ((¬ r ∣ x - y ∧ x - y = u ^ 4 ∧ (x ^ r - y ^ r) / (x - y) = v ^ 4) ∨
       (r ∣ x - y ∧ r ∣ u ∧ ¬ r ∣ v ∧ r * (x - y) = u ^ 4 ∧
        (x ^ r - y ^ r) / (x - y) = r * v ^ 4))) →
    x ^ r ≠ y ^ r + w ^ 4)

/-- Distinct-exponent `(p, q, 4)` core (`p ≠ q`, sum and difference) equipped with local
congruences. -/
def H4 : Prop :=
  (∀ {p q a b w : ℕ}, p.Prime → q.Prime → 2 < p → p < q →
    0 < a → 0 < b → 0 < w → a.Coprime b → a.Coprime w → b.Coprime w → 2 ∣ a * b * w →
    ((2 ∣ w ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ (a ^ p + b ^ q) % 16 = 0) ∨
     (2 ∣ a ∧ b % 2 = 1 ∧ w % 2 = 1 ∧ b % 8 = 1 ∧ (a ^ p + b ^ q) % 16 = 1) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ w % 2 = 1 ∧ a % 8 = 1 ∧ (a ^ p + b ^ q) % 16 = 1)) →
    ((a ^ p + b ^ q) % 3 = 0 ∨ (a ^ p + b ^ q) % 3 = 1) →
    ((a ^ p + b ^ q) % 5 = 0 ∨ (a ^ p + b ^ q) % 5 = 1) →
    a ^ p + b ^ q ≠ w ^ 4) ∧
  (∀ {r s x y w : ℕ}, r.Prime → s.Prime → 2 < r → 2 < s → r ≠ s →
    0 < x → 0 < y → 0 < w → x.Coprime y → x.Coprime w → y.Coprime w → 2 ∣ x * y * w →
    ((2 ∣ w ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ x % 8 = y % 8 ∧ x ^ r % 16 = y ^ s % 16) ∨
     (2 ∣ x ∧ y % 2 = 1 ∧ w % 2 = 1 ∧ y % 8 = 7 ∧ (y ^ s + 1) % 16 = x ^ r % 16) ∨
     (2 ∣ y ∧ x % 2 = 1 ∧ w % 2 = 1 ∧ x % 8 = 1 ∧ (y ^ s + 1) % 16 = x ^ r % 16)) →
    (x ^ r % 3 = y ^ s % 3 ∨ x ^ r % 3 = (y ^ s + 1) % 3) →
    (x ^ r % 5 = y ^ s % 5 ∨ x ^ r % 5 = (y ^ s + 1) % 5) →
    x ^ r ≠ y ^ s + w ^ 4)

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 p q a b w hp hq hp2 hpq ha hb hw hab haw hbw hev
  have hq2 : 2 < q := lt_of_lt_of_le hp2 hpq
  have hev_swap : 2 ∣ b * a * w := by rwa [mul_comm b a]
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    obtain ⟨h2c, h3c, h5c, hcyc⟩ := h1 hp hq hp2 hq2 ha hb hw hab haw hbw hev heq
    by_cases hpeq : p = q
    · subst hpeq
      exact h3.1 hp hp2 ha hb hw hab haw hbw hev h2c h3c h5c (hcyc rfl) heq
    · have hplt : p < q := lt_of_le_of_ne hpq hpeq
      exact h4.1 hp hq hp2 hplt ha hb hw hab haw hbw hev h2c h3c h5c heq
  · intro heq
    obtain ⟨h2c, h3c, h5c, hcyc⟩ := h2 hp hq hp2 hq2 ha hb hw hab haw hbw hev heq
    by_cases hpeq : p = q
    · subst hpeq
      obtain ⟨hba, hdesc⟩ := hcyc rfl
      exact h3.2 hp hp2 ha hb hw hab haw hbw hev h2c h3c h5c hba hdesc heq
    · exact h4.2 hp hq hp2 hq2 hpeq ha hb hw hab haw hbw hev h2c h3c h5c heq
  · intro heq
    obtain ⟨h2c, h3c, h5c, hcyc⟩ := h2 hq hp hq2 hp2 hb ha hw hab.symm hbw haw hev_swap heq
    by_cases hqeq : q = p
    · subst hqeq
      obtain ⟨hab_lt, hdesc⟩ := hcyc rfl
      exact h3.2 hq hq2 hb ha hw hab.symm hbw haw hev_swap h2c h3c h5c hab_lt hdesc heq
    · exact h4.2 hq hp hq2 hp2 hqeq hb ha hw hab.symm hbw haw hev_swap h2c h3c h5c heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1
