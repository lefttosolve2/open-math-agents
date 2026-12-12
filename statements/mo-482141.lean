import Mathlib

/-!
# Why Hermite's two modulus equations have degrees four and eight

Source https://mathoverflow.net/questions/482141 by Tito Piezas III
Credit @cole-dexter and GPT-6 via Codex

Question V asks for the reason for the different degrees in III. We take
the two algebraic identities of II as hypotheses on the nonzero modular
values a, b, d, where d denotes the function written c(τ) in the post.
The free parameter c below is the constant of the Bring quintic.

The change of lambda value sends k² to r² = k²/(k²−1). The octic is the
cleared product over the two choices of r after rotating the quintic.
The theorem includes the exact root correspondence over ℂ. The question
takes the analytic solution formulas as given.
-/

namespace OMA.S_mo_482141

open Polynomial

noncomputable def quartic (c : ℂ) : ℂ[X] :=
  4 * X ^ 4 + C (c ^ 2) * X ^ 3 + 8 * X ^ 2 - C (c ^ 2) * X + 4

noncomputable def octic (c : ℂ) : ℂ[X] :=
  256 * X ^ 8 - 512 * X ^ 6 + C (384 + c ^ 4) * X ^ 4 -
    C (128 + c ^ 4) * X ^ 2 + 16

noncomputable def jValue (x : ℂ) : ℂ :=
  256 * (x ^ 2 - x + 1) ^ 3 / (x ^ 2 - x) ^ 2

def Related (k r : ℂ) : Prop := (k ^ 2 - 1) * r ^ 2 = k ^ 2

theorem main :
    (∃ t : ℂ, t ^ 4 = -1) ∧
    (∀ a b d k : ℂ, a ≠ 0 → d ≠ 0 →
      a ^ 8 + d ^ 8 = 1 → -(b ^ 8) + 1 / d ^ 8 = 1 → k ^ 2 = a ^ 8 →
      -(b ^ 8) = k ^ 2 / (k ^ 2 - 1) ∧ jValue (-(b ^ 8)) = jValue (k ^ 2)) ∧
    ∀ t : ℂ, t ^ 4 = -1 → ∀ c : ℂ,
      (∀ y : ℂ, (t * y) ^ 5 - 5 * (t * y) - t * c = -t * (y ^ 5 + 5 * y + c)) ∧
      (quartic (t * c)).natDegree = 4 ∧ (octic c).natDegree = 8 ∧
      (∀ k r : ℂ, Related k r →
        (octic c).eval k = (k ^ 2 - 1) ^ 4 *
          (quartic (t * c)).eval r * (quartic (t * c)).eval (-r)) ∧
      (∀ k : ℂ, (octic c).eval k = 0 ↔
        ∃ r : ℂ, Related k r ∧ (quartic (t * c)).eval r = 0) ∧
      (c ≠ 0 → ∀ k : ℂ, (octic c).eval k = 0 →
        ∃! r : ℂ, Related k r ∧ (quartic (t * c)).eval r = 0) ∧
      (∀ r : ℂ, (quartic (t * c)).eval r = 0 →
        ∃ k : ℂ, k ≠ -k ∧ (octic c).eval k = 0 ∧ (octic c).eval (-k) = 0 ∧
          ∀ z : ℂ, Related z r ↔ z = k ∨ z = -k) := by
  sorry

end OMA.S_mo_482141
