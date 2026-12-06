import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1

/-!
# Finite rational certificates for the even logarithmic moments

Credit: @Krissy-H

H1 is an abstract compactness and approximation lemma for real Dirichlet
coefficients. H2 asks for finite rational vectors. Only the integer bounds
must work across cutoffs. The entries may vary independently with the cutoff.
For fixed bounds and cutoff these are finite strict real linear inequalities
after resolving the absolute values. No convergence or pole data are required
as arithmetic input. The existence of uniform bounds in H2 remains open.
-/

open scoped NNReal

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ f : ℕ → ℝ,
    let a : ℕ → ℂ := fun j ↦ (f j : ℂ)
    let c : ℕ → ℂ := fun m ↦
      let v := (-1 : ℂ)^m * LSeries (LSeries.logMul^[m] a) 4
      (v + (-1 : ℂ)^m * v) / m.factorial
    (
    ∃ M : ℕ → ℕ, ∀ N : ℕ, ∃ v : Fin (N+1) → ℚ, v 0 = 1 ∧
      (∀ j, Odd j.val → v j = 0) ∧
      let b := fun k : ℕ ↦ if h : k < N+1 then (v ⟨k,h⟩ : ℝ) else 0
      ∀ r ≤ N, ∀ n ≤ N, |b n| * ((r:ℝ)+1)^n < M r ∧
        |∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * (c ij.2).re| *
          ((r:ℝ)+1)^n < M r
    ) →
    ∃ b : ℕ → ℂ, b 0 = 1 ∧
      (∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r:ℝ)^n ≤ C) ∧
      ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n,
        ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * c ij.2‖ * (r:ℝ)^n ≤ C

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let c : ℕ → ℂ := fun m ↦
      let v := (-1 : ℂ)^m * LSeries (LSeries.logMul^[m] a) 4
      (v + (-1 : ℂ)^m * v) / m.factorial
    ∃ M : ℕ → ℕ, ∀ N : ℕ, ∃ v : Fin (N+1) → ℚ, v 0 = 1 ∧
      (∀ j, Odd j.val → v j = 0) ∧
      let b := fun k : ℕ ↦ if h : k < N+1 then (v ⟨k,h⟩ : ℝ) else 0
      ∀ r ≤ N, ∀ n ≤ N, |b n| * ((r:ℝ)+1)^n < M r ∧
        |∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * (c ij.2).re| *
          ((r:ℝ)+1)^n < M r

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro hlift hcert K _ _ _ E _ hdeg
  have h := hlift (fun n ↦ (E.LFunction n : ℝ))
  simp only [Complex.ofReal_intCast] at h
  exact h (hcert K E hdeg)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1_H2_R1