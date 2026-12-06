import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1

/-!
# Beal's Conjecture (`R3.H1.R1.H2`): Exponent-Signature Split, Mod-16 Obstructions, and Equal-Exponent Cyclotomic Descent

Reduction of `BealConjecture.beal_conjecture.R3.H1.R1.H2` (`a ^ i + b ^ j ≠ c ^ r` with `i < j`,
`i, j, r ∈ {4} ∪ {odd primes}`, and the six structural/mod-8 invariants from `R3.H1.R1`).

This reduction establishes unconditional mod-16 obstructions (for `r = 4`) and the full unramified
or ramified cyclotomic cofactor descent whenever `r = i` or `r = j` is an odd prime (`c ^ p - a ^ p = b ^ j`
or `c ^ p - b ^ p = a ^ i`), then separates the remaining problem into three distinct exponent regimes:
* `H1`: Unconditional proof of the mod-16 obstruction (`r = 4 → Even c → 16 ∣ a ^ i + b ^ j`) and
  the full cyclotomic cofactor descent when `r = i` or `r = j` is an odd prime.
* `H2`: Quartic right-hand side (`r = 4`, `a ^ i + b ^ j ≠ c ^ 4`) with mod-16 obstruction.
* `H3`: Equal-exponent odd-prime right-hand side (`r = i` or `r = j`, odd prime `r`) equipped with
  the full unramified/ramified cyclotomic cofactor descent (`2 * r ∣ l - 1` for every prime `l ∣ t`).
* `H4`: Three pairwise distinct exponents with odd prime right-hand side (`i < j`, `r ≠ i`, `r ≠ j`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1

/-- Every hypothetical solution to `a ^ i + b ^ j = c ^ r` satisfies `16 ∣ a ^ i + b ^ j` when
`r = 4` and `Even c`, and the full cyclotomic cofactor descent whenever `r = i` or `r = j` is
an odd prime. -/
def H1 : Prop :=
  ∀ a b c i j r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    (i = 4 ∨ (i.Prime ∧ Odd i)) → (j = 4 ∨ (j.Prime ∧ Odd j)) →
    (r = 4 ∨ (r.Prime ∧ Odd r)) → i < j →
    (a.Coprime c ∧ b.Coprime c) → a ^ i + b ^ j = c ^ r →
    (r = 4 → Even c → 16 ∣ a ^ i + b ^ j) ∧
    (r = i → i.Prime → Odd i → a < c ∧
      ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ s * t = b ∧ s.Coprime t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * i ∣ l - 1) ∧
        ((¬ i ∣ c - a ∧ c - a = s ^ j ∧ (c ^ i - a ^ i) / (c - a) = t ^ j) ∨
         (i ∣ c - a ∧ i ∣ s ∧ ¬ i ∣ t ∧ i * (c - a) = s ^ j ∧
           (c ^ i - a ^ i) / (c - a) = i * t ^ j))) ∧
    (r = j → j.Prime → Odd j → b < c ∧
      ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ s * t = a ∧ s.Coprime t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * j ∣ l - 1) ∧
        ((¬ j ∣ c - b ∧ c - b = s ^ i ∧ (c ^ j - b ^ j) / (c - b) = t ^ i) ∨
         (j ∣ c - b ∧ j ∣ s ∧ ¬ j ∣ t ∧ j * (c - b) = s ^ i ∧
           (c ^ j - b ^ j) / (c - b) = j * t ^ i)))

/-- Quartic right-hand side (`r = 4`): `a ^ i + b ^ j ≠ c ^ 4` with `i < j` and mod-16 obstruction. -/
def H2 : Prop :=
  ∀ a b c i j : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    (i = 4 ∨ (i.Prime ∧ Odd i)) → (j = 4 ∨ (j.Prime ∧ Odd j)) → i < j →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((j = 4 → i = 3) ∧ (i = 4 → j.Prime ∧ 5 ≤ j)) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i = 4 → b % 8 = 7) ∧ (j = 4 → a % 8 = 7) ∧
      (Odd i → Odd j → 8 ∣ a + b) ∧ 16 ∣ a ^ i + b ^ j) →
    ((Even a → Odd j → b % 8 = 1) ∧ (Even b → Odd i → a % 8 = 1)) →
    a ^ i + b ^ j ≠ c ^ 4

/-- Equal-exponent odd-prime right-hand side (`r = i` or `r = j`): equipped with the full
cyclotomic cofactor descent. -/
def H3 : Prop :=
  ∀ a b c p e : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → Odd p → (e = 4 ∨ (e.Prime ∧ Odd e)) → p ≠ e → a < c →
    (∃ s t : ℕ, 0 < s ∧ 0 < t ∧ s * t = b ∧ s.Coprime t ∧
      (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
      ((¬ p ∣ c - a ∧ c - a = s ^ e ∧ (c ^ p - a ^ p) / (c - a) = t ^ e) ∨
       (p ∣ c - a ∧ p ∣ s ∧ ¬ p ∣ t ∧ p * (c - a) = s ^ e ∧
         (c ^ p - a ^ p) / (c - a) = p * t ^ e))) →
    a ^ p + b ^ e ≠ c ^ p

/-- Three pairwise distinct normalized exponents with odd prime right-hand side (`i < j`,
`r ≠ i`, `r ≠ j`). -/
def H4 : Prop :=
  ∀ a b c i j r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    (i = 4 ∨ (i.Prime ∧ Odd i)) → (j = 4 ∨ (j.Prime ∧ Odd j)) →
    r.Prime → Odd r → i < j → r ≠ i → r ≠ j →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((j = 4 → i = 3) ∧ (i = 4 → j.Prime ∧ 5 ≤ j)) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i = 4 → b % 8 = 7) ∧ (j = 4 → a % 8 = 7) ∧ (Odd i → Odd j → 8 ∣ a + b)) →
    a ^ i + b ^ j ≠ c ^ r

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1.H2 := by
  intro h1 h2 h3 h4 a b c i j r ha hb hc hab hi hj hr hij hcop hsz hexp hpar hmodc hmodr heq
  obtain ⟨hm16, hri, hrj⟩ := h1 a b c i j r ha hb hc hab hi hj hr hij hcop heq
  rcases hr with rfl | ⟨hrp, hro⟩
  · refine h2 a b c i j ha hb hc hab hi hj hij hcop hsz hexp hpar ?_ (hmodr rfl) heq
    intro hec
    obtain ⟨h1', h2', h3'⟩ := hmodc hec
    exact ⟨h1', h2', h3', hm16 rfl hec⟩
  · by_cases h1eq : r = i
    · have hi' : i.Prime ∧ Odd i := ⟨h1eq ▸ hrp, h1eq ▸ hro⟩
      obtain ⟨hac, hdesc⟩ := hri h1eq hi'.1 hi'.2
      subst h1eq
      exact h3 a b c r j ha hb hc hab hcop.1 hcop.2 hrp hro hj (Nat.ne_of_lt hij) hac hdesc heq
    · by_cases h2eq : r = j
      · have hj' : j.Prime ∧ Odd j := ⟨h2eq ▸ hrp, h2eq ▸ hro⟩
        obtain ⟨hbc, hdesc⟩ := hrj h2eq hj'.1 hj'.2
        subst h2eq
        exact h3 b a c r i hb ha hc hab.symm hcop.2 hcop.1 hrp hro hi (Nat.ne_of_gt hij) hbc hdesc
          (by rw [add_comm]; exact heq)
      · exact h4 a b c i j r ha hb hc hab hi hj hrp hro hij h1eq h2eq hcop hsz hexp hpar hmodc heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1
