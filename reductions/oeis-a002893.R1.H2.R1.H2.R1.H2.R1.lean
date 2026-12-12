import OMAReductions.R_oeis_a002893_R1_H2_R1_H2_R1

/-!
# Splitting the leftover degrees from 301 to 600

The mod-p Rabin certificates of proofs/oeis-a002893.R1.H2.R1.H2.R1.H1.R1.H1.lean cost about
210 s of kernel time at degree 300 and grow roughly like n^2.2, so only about four degrees fit
in one CI run. Degrees 302 and 305 have no auxiliary prime p ≤ 4096 with the reciprocal
polynomial irreducible modulo p. H1 (306..313) is proved by four certificates (306, 308, 310,
312), H2 (301..305) holds the two hard degrees, H3 (314..450) and H4 (451..600) are the rest. All four keep the exclusion
hypotheses of the parent verbatim.
-/

-- Credit: @survexman

namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a002893

/-- Leftover degrees from 306 to 313. -/
def H1 : Prop :=
  ∀ n : ℕ, 305 < n → n ≤ 313 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [309, 363, 393, 411, 417, 447, 471, 501, 537, 579] →
    Irreducible (g n)

/-- Leftover degrees from 301 to 305. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 305 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [309, 363, 393, 411, 417, 447, 471, 501, 537, 579] →
    Irreducible (g n)

/-- Leftover degrees from 314 to 450. -/
def H3 : Prop :=
  ∀ n : ℕ, 313 < n → n ≤ 450 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [309, 363, 393, 411, 417, 447, 471, 501, 537, 579] →
    Irreducible (g n)

/-- Leftover degrees from 451 to 600. -/
def H4 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 600 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [309, 363, 393, 411, 417, 447, 471, 501, 537, 579] →
    Irreducible (g n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002893_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hlo hhi hpp hx hc
  by_cases c1 : n ≤ 305
  · exact h2 n hlo c1 hpp hx hc
  by_cases c2 : n ≤ 313
  · exact h1 n (by omega) c2 hpp hx hc
  by_cases c3 : n ≤ 450
  · exact h3 n (by omega) c3 hpp hx hc
  · exact h4 n (by omega) hhi hpp hx hc

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H2_R1
