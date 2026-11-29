import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4
import Mathlib

/-!
H1 proves the equivalence between a double-exponential lower threshold and
a log-log lower bound when x>1. H2 retains the open polynomial-patch source
with its size condition written as an explicit double-exponential threshold
on N. Main uses H1 to pass the parent's log-log budget to that condition.
The patch estimate itself remains an open hypothesis.
-/
-- Credit: @weed1231
-- Patch statement adapted from mucoucah's parent reduction; its source credits
-- remain in the imported module. No patch proof is supplied here.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R2

open Filter Real

def H1 : Prop :=
  ∀ x t : ℝ, 1 < x → (exp (exp t) ≤ x ↔ t ≤ log (log x))

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (s : ℕ) (ν c B D p₀ C₁ : ℝ), 0 < ν ∧ ν < 1 ∧ 0 < c ∧ 0 ≤ B ∧ 0 ≤ D ∧
    ∀ (N : ℕ) (S : Finset ℕ) (p : ℝ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      p = max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) →
      p₀ ≤ p → Real.exp (Real.exp (p ^ (1 - ν / 2) + C₁)) ≤ (N : ℝ) →
      ∃ (d M a q : ℕ) (U G : ℝ) (w : Fin d → ℕ)
        (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
        (Φ : (Fin d → ℝ) → ℝ) (L : NNReal),
        (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ Monotone w ∧
        (∀ i, P i ∈ MvPolynomial.restrictSupport ℝ
          {m | Finsupp.weight (Sum.elim (fun _ : Unit ↦ (1 : ℕ))
            (fun j : Fin i.val ↦ w ⟨j.val, lt_trans j.isLt i.isLt⟩)) m ≤ w i}) ∧
        (∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1) ∧ (∀ x, Φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧
        LipschitzWith L Φ ∧
        0 < q ∧ (∀ n < M, a + q * n ∈ Finset.Icc 1 N) ∧ 1 ≤ U ∧
        Real.log (N : ℝ) - U ≤ Real.log (M : ℝ) ∧ (L : ℝ) + 1 ≤ Real.exp U ∧
        Real.log ((d : ℝ) + 1) ≤ B * Real.log (2 + p) ∧
        Real.log U ≤ D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) ∧
        0 < G ∧ c * p ^ ν ≤ Real.log G ∧
        Real.exp (-U) ≤ (∑ n ∈ Finset.range M,
          ((if a + q * n ∈ S then (1 : ℝ) else 0) - G * ((S.card : ℝ) / (N : ℝ))) *
            ∑' b : Fin d → ℤ, Φ (fun i ↦ (b i : ℝ) - MvPolynomial.aeval
              (Sum.elim (fun _ : Unit ↦ (n : ℝ))
                (fun j : Fin i.val ↦ (b ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℝ))) (P i))) /
          (M : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4.H1 := by
  intro inverse core k hk
  obtain ⟨s, ν, c, B, D, p₀, C₁, hν, hν1, hc, hB, hD, hstep⟩ := core k hk
  refine ⟨s, ν, c, B, D, p₀, C₁, hν, hν1, hc, hB, hD, ?_⟩
  intro N S p hN hS hcard hfree hp hp0 hbudget
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hsize := (inverse (N : ℝ) (p ^ (1 - ν / 2) + C₁) hN1).mpr hbudget
  exact hstep N S p hN hS hcard hfree hp hp0 hsize

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R2
