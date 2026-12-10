import OMAReductions.R_RiemannHypothesis_robin_criterion_R1
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing

-- Reduction RiemannHypothesis.robin_criterion.R1.H2.R1 of step RiemannHypothesis.robin_criterion.R1.H2

/-!
# Critical-strip confinement and functional-equation reflection for the converse of Robin's criterion

The target step `OMA.R_RiemannHypothesis_robin_criterion_R1.H2` asks that if Robin's inequality
`σ 1 n < exp γ * n * log (log n)` holds for all `n > 5040`, then `RiemannHypothesis` holds.

Inside this reduction we prove unconditionally:
1. **Non-vanishing of `riemannZeta` at negative odd integers** (`riemannZeta_neg_odd_ne_zero`):
   combining `riemannZeta_two_mul_nat` with `riemannZeta_ne_zero_of_one_le_re` proves
   `bernoulli (2 * (k + 1)) ≠ 0`, and `riemannZeta_neg_nat_eq_bernoulli` yields
   `riemannZeta (-((2 * k + 1 : ℕ) : ℂ)) ≠ 0` for every `k : ℕ`.
2. **Critical-strip confinement** (`nontrivial_zero_in_critical_strip`): every nontrivial zero
   `s : ℂ` (`riemannZeta s = 0`, `¬∃ n, s = -2 * (n + 1)`, `s ≠ 1`) satisfies `0 < s.re ∧ s.re < 1`
   via `riemannZeta_ne_zero_of_one_le_re`, `riemannZeta_zero`, and `riemannZeta_one_sub`.
3. **Functional-equation and conjugation reflection** (`reflect_off_line_zero`): any nontrivial
   zero `s` with `s.re ≠ 1 / 2` reflects via `s ↦ 1 - s` and `s ↦ conj s` to a zero `ρ` in the
   upper right half-strip `1 / 2 < ρ.re < 1, 0 ≤ ρ.im`.

This reduces the converse of Robin's criterion cleanly to two complementary exclusions:
- `H1`: Exclusion of real zeros `σ ∈ (1/2, 1)` under Robin's inequality.
- `H2`: Exclusion of complex zeros in the open upper right half-strip `1/2 < ρ.re < 1, 0 < ρ.im`
  under Robin's inequality (Robin 1984, Theorem 2).
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1

open Real ComplexConjugate
open scoped ArithmeticFunction.sigma

/-- Exclusion of real zeros of `riemannZeta` on `(1/2, 1)` under Robin's inequality. -/
def H1 : Prop :=
  (∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n)) →
    ∀ x : ℝ, (1 : ℝ) / 2 < x → x < 1 → riemannZeta (x : ℂ) ≠ 0

/-- Robin (1984, Theorem 2): Robin's inequality for all `n > 5040` excludes zeros of
`riemannZeta` in the open upper right half-strip `1/2 < ρ.re < 1, 0 < ρ.im`. -/
def H2 : Prop :=
  (∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n)) →
    ∀ ρ : ℂ, (1 : ℝ) / 2 < ρ.re → ρ.re < 1 → 0 < ρ.im → riemannZeta ρ ≠ 0

section Proof

private lemma bernoulli_two_succ_ne_zero (k : ℕ) : (bernoulli (2 * (k + 1)) : ℂ) ≠ 0 := by
  intro hb
  have hval := riemannZeta_two_mul_nat (k := k + 1) (Nat.succ_ne_zero k)
  have hne : riemannZeta (2 * ((k + 1 : ℕ) : ℂ)) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    have : (2 * ((k + 1 : ℕ) : ℂ)).re = 2 * ((k : ℝ) + 1) := by
      simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hb, mul_zero, zero_div] at hval
  exact hne hval

private lemma riemannZeta_neg_odd_ne_zero (k : ℕ) :
    riemannZeta (-((2 * k + 1 : ℕ) : ℂ)) ≠ 0 := by
  rw [riemannZeta_neg_nat_eq_bernoulli (2 * k + 1)]
  have hnum : (-1 : ℂ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hb : (bernoulli (2 * k + 1 + 1) : ℂ) ≠ 0 := by
    have heq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [heq]
    exact bernoulli_two_succ_ne_zero k
  have hden : (((2 * k + 1 : ℕ) : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show 2 * k + 1 + 1 ≠ 0 by omega)
  exact div_ne_zero (mul_ne_zero hnum hb) hden

private lemma nontrivial_zero_ne_neg_nat {s : ℂ} (hz : riemannZeta s = 0)
    (hnot_triv : ¬∃ n : ℕ, s = -2 * (↑n + 1)) : ∀ n : ℕ, s ≠ -(n : ℂ) := by
  intro n hsn
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · cases k with
    | zero =>
      simp only [mul_zero, Nat.cast_zero, neg_zero] at hsn
      rw [hsn, riemannZeta_zero] at hz
      norm_num at hz
    | succ m =>
      apply hnot_triv
      refine ⟨m, ?_⟩
      rw [hsn]
      push_cast
      ring
  · rw [hsn] at hz
    exact riemannZeta_neg_odd_ne_zero k hz

private lemma nontrivial_zero_in_critical_strip {s : ℂ} (hz : riemannZeta s = 0)
    (hnot_triv : ¬∃ n : ℕ, s = -2 * (↑n + 1)) (hs1 : s ≠ 1) :
    0 < s.re ∧ s.re < 1 := by
  have hlt1 : s.re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hge) hz
  have hgt0 : 0 < s.re := by
    by_contra hle
    have hre_ge1 : 1 ≤ (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith [le_of_not_gt hle]
    have hfe := riemannZeta_one_sub (nontrivial_zero_ne_neg_nat hz hnot_triv) hs1
    rw [hz, mul_zero] at hfe
    exact riemannZeta_ne_zero_of_one_le_re hre_ge1 hfe
  exact ⟨hgt0, hlt1⟩

private lemma reflect_off_line_zero {s : ℂ} (hz : riemannZeta s = 0)
    (hnot_triv : ¬∃ n : ℕ, s = -2 * (↑n + 1)) (hs1 : s ≠ 1) (hne : s.re ≠ (1 : ℝ) / 2) :
    ∃ ρ : ℂ, (1 : ℝ) / 2 < ρ.re ∧ ρ.re < 1 ∧ 0 ≤ ρ.im ∧ riemannZeta ρ = 0 := by
  obtain ⟨h0, h1⟩ := nontrivial_zero_in_critical_strip hz hnot_triv hs1
  have hright : ∃ w : ℂ, (1 : ℝ) / 2 < w.re ∧ w.re < 1 ∧ riemannZeta w = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfe := riemannZeta_one_sub (nontrivial_zero_ne_neg_nat hz hnot_triv) hs1
      rw [hz, mul_zero] at hfe
      refine ⟨1 - s, ?_, ?_, hfe⟩
      · rw [Complex.sub_re, Complex.one_re]; linarith
      · rw [Complex.sub_re, Complex.one_re]; linarith
    · exact ⟨s, hgt, h1, hz⟩
  obtain ⟨w, hw_lo, hw_hi, hwz⟩ := hright
  by_cases him : 0 ≤ w.im
  · exact ⟨w, hw_lo, hw_hi, him, hwz⟩
  · refine ⟨conj w, ?_, ?_, ?_, ?_⟩
    · rwa [Complex.conj_re]
    · rwa [Complex.conj_re]
    · rw [Complex.conj_im]; linarith
    · rw [riemannZeta_conj, hwz, map_zero]

end Proof

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_R1.H2 := by
  intro h1 h2 hrobin s hz hnot_triv hs1
  by_contra hne
  obtain ⟨ρ, hρ_lo, hρ_hi, hρ_im, hρz⟩ := reflect_off_line_zero hz hnot_triv hs1 hne
  rcases eq_or_lt_of_le hρ_im with him0 | him_pos
  · have hρ_eq : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [him0.symm])
    rw [hρ_eq] at hρz
    exact h1 hrobin ρ.re hρ_lo hρ_hi hρz
  · exact h2 hrobin ρ hρ_lo hρ_hi him_pos hρz

end OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1
