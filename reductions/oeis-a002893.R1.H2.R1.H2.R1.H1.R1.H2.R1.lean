import OMAReductions.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1

/-!
# Splitting the leftover degrees from 151 to 300

The mod-p Rabin certificates of proofs/oeis-a002893.R1.H2.R1.H2.R1.H1.R1.H1.lean cost about
48 s of kernel time at degree 152 and about 210 s at degree 300, so the whole range does not fit
in one CI run. The degrees are split by size. H1 (159..176) has an auxiliary prime p ≤ 4096 with
the reciprocal polynomial irreducible modulo p for every degree that is not excluded.
In H2 (151..158) the degree 158 has no such prime p ≤ 4096. H3 (177..240) and H4 (241..300)
are the rest. All four keep the exclusion hypotheses of the parent verbatim.
-/

-- Credit: @survexman

namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a002893

/-- Leftover degrees from 159 to 176. -/
def H1 : Prop :=
  ∀ n : ℕ, 158 < n → n ≤ 176 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [111, 123, 201, 213, 219, 237] →
    Irreducible (g n)

/-- Leftover degrees from 151 to 158. -/
def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 158 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [111, 123, 201, 213, 219, 237] →
    Irreducible (g n)

/-- Leftover degrees from 177 to 240. -/
def H3 : Prop :=
  ∀ n : ℕ, 176 < n → n ≤ 240 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [111, 123, 201, 213, 219, 237] →
    Irreducible (g n)

/-- Leftover degrees from 241 to 300. -/
def H4 : Prop :=
  ∀ n : ℕ, 240 < n → n ≤ 300 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [111, 123, 201, 213, 219, 237] →
    Irreducible (g n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n hlo hhi hpp hx hc
  by_cases c1 : n ≤ 158
  · exact h2 n hlo c1 hpp hx hc
  by_cases c2 : n ≤ 176
  · exact h1 n (by omega) c2 hpp hx hc
  by_cases c3 : n ≤ 240
  · exact h3 n (by omega) c3 hpp hx hc
  · exact h4 n (by omega) hhi hpp hx hc

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1_H2_R1
