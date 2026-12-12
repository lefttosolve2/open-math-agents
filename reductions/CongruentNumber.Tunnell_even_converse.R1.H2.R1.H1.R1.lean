import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1

-- Reduction CongruentNumber.Tunnell_even_converse.R1.H2.R1.H1.R1 of step CongruentNumber.Tunnell_even_converse.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Mod-8 Root-Number Separation & Odd-`z` Tunnell Bijection for Even Congruent Numbers

Reduces `OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1.H1` (Tunnell's central vanishing
implication `2 * |C n| = |D n| → 1 ≤ ord_{s=1} L(E_n, s)` for squarefree even `n ≥ 127`) by
splitting into its two distinct mod-8 parity classes and simplifying the arithmetic counting
hypothesis:

* `H1`: **Mod-8 Classification & Odd-`z` Tunnell Bijection** —
  1. Every squarefree even `n` satisfies `n % 8 = 2 ∨ n % 8 = 6`.
  2. For `n % 8 = 6`, both ternary quadratic form sets `CongruentNumber.C n` and
     `CongruentNumber.D n` are empty (`8x² + 2y² + 16z²` takes only residues `0, 2 (mod 8)`).
  3. For every `n : ℕ`, partitioning `D n` by the parity of `z` and mapping `(x, y, z) ↦ (x, y, 2z)`
     bijectively from `C n` onto the even-`z` part of `D n` yields
     `(D n).ncard = (C n).ncard + ({p ∈ D n | Odd p.2.2}).ncard`.
* `H2`: **Root-Number `-1` Branch (`n % 8 = 6`)** — completely drops the representation-count
  hypothesis `2 * |C n| = |D n|` (which holds vacuously as `0 = 0` for `n ≡ 6 (mod 8)`), leaving
  pure analytic central vanishing of `L(E_n, s)` at `s = 1`.
* `H3`: **Root-Number `+1` Arithmetic Branch (`n % 8 = 2`)** — replaces `2 * |C n| = |D n|` by the
  sharp odd-`z` equality `(C n).ncard = ({p ∈ D n | Odd p.2.2}).ncard`.
-/

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H1_R1

/-- Mod-8 classification of squarefree even numbers, emptiness of `C n` and `D n` for `n % 8 = 6`,
and the exact parity partition `(D n).ncard = (C n).ncard + ({p ∈ D n | Odd p.2.2}).ncard`. -/
def H1 : Prop :=
  (∀ n : ℕ, Squarefree n → Even n → n % 8 = 2 ∨ n % 8 = 6) ∧
  (∀ n : ℕ, n % 8 = 6 → CongruentNumber.C n = ∅ ∧ CongruentNumber.D n = ∅) ∧
  (∀ n : ℕ,
    (CongruentNumber.D n).ncard =
      (CongruentNumber.C n).ncard +
        ({p : ℤ × ℤ × ℤ | p ∈ CongruentNumber.D n ∧ Odd p.2.2}).ncard)

/-- Root-number `-1` central vanishing branch (`n % 8 = 6`, squarefree `127 ≤ n`), with no
quadratic-form counting condition. -/
def H2 : Prop :=
  ∀ n : ℕ, 127 ≤ n → Squarefree n → n % 8 = 6 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩
    ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- Root-number `+1` arithmetic central vanishing branch (`n % 8 = 2`, squarefree `127 ≤ n`),
with Tunnell's condition reduced to equality of `|C n|` and the odd-`z` subset of `D n`. -/
def H3 : Prop :=
  ∀ n : ℕ, 127 ≤ n → Squarefree n → n % 8 = 2 →
    (CongruentNumber.C n).ncard =
      ({p : ℤ × ℤ × ℤ | p ∈ CongruentNumber.D n ∧ Odd p.2.2}).ncard →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩
    ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1

theorem main :
    H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1.H1 := by
  intro h1 h2 h3 n hn hsq heven hcount
  obtain ⟨hmod8, _, hsplit⟩ := h1
  rcases hmod8 n hsq heven with h2mod | h6mod
  · have hodd_eq :
        (CongruentNumber.C n).ncard =
          ({p : ℤ × ℤ × ℤ | p ∈ CongruentNumber.D n ∧ Odd p.2.2}).ncard := by
      have hs := hsplit n
      omega
    exact h3 n hn hsq h2mod hodd_eq
  · exact h2 n hn hsq h6mod

end OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H1_R1
