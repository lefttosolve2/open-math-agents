import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1

-- Reduction Bunyakovsky.bunyakovsky_conjecture.R1.H2.R1.H2.R1 of step Bunyakovsky.bunyakovsky_conjecture.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Shift-Automorphism Single-Prime Reduction of Bunyakovsky's Conjecture

Eliminates both the eventual positivity threshold `M` and the universal lower-bound quantifier
`∀ N, ∃ n ≥ N` from `OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1.H2` by applying the
translation automorphism `f ↦ f.comp (X + C (K : ℤ))` of `ℤ[X]` at `K = max N M`:

* `H1`: **Shift-Automorphism Preservation** — for any Bunyakovsky-admissible polynomial `f : ℤ[X]`
  (degree `≥ 2`, irreducible, positive leading coefficient, nonzero constant term, no fixed prime
  divisor, eventually positive from `M`) and any `N : ℕ`, there exists `K ≥ N` such that the
  shifted polynomial `g = f.comp (X + C (K : ℤ))` preserves degree `≥ 2`, irreducibility, positive
  leading coefficient, and local non-divisibility at every prime, while achieving strict positivity
  `0 < g.eval (n : ℤ)` for all `n : ℕ` (and in particular `0 < g.coeff 0`).
* `H2`: **Single-Prime Globally-Positive Core** — every globally-positive irreducible polynomial
  `g : ℤ[X]` with `2 ≤ g.natDegree`, `0 < g.leadingCoeff`, `0 < g.coeff 0`, and no fixed prime
  divisor attains at least one prime value `g.eval (m : ℤ) = (p : ℤ)` at some `m : ℕ`.
-/

namespace OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1_H2_R1

open Polynomial

/-- Shift-automorphism invariance on `ℤ[X]`: shifting `f` by `K ≥ max N M` preserves all
Bunyakovsky hypotheses while upgrading eventual positivity to global positivity on `ℕ`. -/
def H1 : Prop :=
  ∀ f : ℤ[X], 2 ≤ f.natDegree → Irreducible f → 0 < f.leadingCoeff → f.coeff 0 ≠ 0 →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ¬ (p : ℤ) ∣ f.eval (r : ℤ)) →
    (∃ M : ℕ, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ)) →
    ∀ N : ℕ, ∃ K : ℕ, N ≤ K ∧
      let g := f.comp (X + C (K : ℤ))
      2 ≤ g.natDegree ∧ Irreducible g ∧ 0 < g.leadingCoeff ∧ 0 < g.coeff 0 ∧
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ¬ (p : ℤ) ∣ g.eval (r : ℤ)) ∧
      (∀ n : ℕ, 0 < g.eval (n : ℤ))

/-- Single-prime-value core for globally-positive Bunyakovsky polynomials on `ℕ`. -/
def H2 : Prop :=
  ∀ g : ℤ[X], 2 ≤ g.natDegree → Irreducible g → 0 < g.leadingCoeff → 0 < g.coeff 0 →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ¬ (p : ℤ) ∣ g.eval (r : ℤ)) →
    (∀ n : ℕ, 0 < g.eval (n : ℤ)) →
    ∃ m : ℕ, ∃ p : ℕ, p.Prime ∧ g.eval (m : ℤ) = (p : ℤ)

theorem main : H1 → H2 → OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 f hdeg hirr hlc hc0 hloc hpos N
  obtain ⟨K, hNK, hdeg', hirr', hlc', hc0', hloc', hpos'⟩ :=
    h1 f hdeg hirr hlc hc0 hloc hpos N
  obtain ⟨m, p, hp, heval⟩ :=
    h2 (f.comp (X + C (K : ℤ))) hdeg' hirr' hlc' hc0' hloc' hpos'
  refine ⟨m + K, by omega, p, hp, ?_⟩
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    ← Nat.cast_add] at heval
  exact heval

end OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1_H2_R1
