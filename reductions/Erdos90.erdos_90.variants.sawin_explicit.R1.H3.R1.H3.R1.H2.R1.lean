import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Order.Interval.Set.Defs

-- Reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1 of step Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2
-- Credit: @theopavlove

/-! This splits Louboutin's bound for the quotient of the two Dedekind zeta
residues of a CM pair (S. Louboutin, "Explicit bounds for residues of Dedekind
zeta functions, values of L-functions at s = 1, and relative class numbers",
J. Number Theory 85 (2000), Theorem 2, in the form used by W. Sawin, "An
explicit lower bound for the unit distance problem", arXiv:2605.20579,
Lemma 9) into four steps, all stated for a "CM pair": a totally real number
field `F` and a totally complex quadratic extension `K` of `F` (for a CM
field `K` the pair `(maximalRealSubfield K, K)` is of this shape).

* `H1` is the analytic input: the existence of an entire symmetric continuation
  of the completed relative series, with exponential-quadratic growth in the
  strip `-2 < Re s < 3` (Hecke's continuation and functional equation for the
  quadratic character of the CM extension; the symmetry is that of the ratio of
  the two completed Dedekind zeta functions).
* `H2` is the Mellin machinery: given such a continuation, the contour shift,
  the reciprocal kernel identity and the Dedekind zeta majorant give the
  pointwise bound at every real `σ > 1`.
* `H3` optimizes the pointwise bound when `2 ≤ log(rd)/d` where
  `rd = |discr K| / |discr F|` and `d = finrank ℚ F` (choose `t = 2/r`).
* `H4` is the complementary case `log(rd)/d < 2`, where the paper optimizes
  over `1 < σ ≤ 6`; there the arithmetic lower bounds on the relative
  discriminant enter (`rd = |discr F| · N(𝔇_{K/F}) ≥ |discr F|` by the tower
  formula, and `|discr F|` is bounded below by Minkowski's discriminant bound). -/

namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1

open NumberField Module

/-- The entire symmetric relative completion with growth in the strip. -/
def H1 : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F]
      [Field K] [NumberField K] [IsTotallyComplex K]
      [Algebra F K] [Algebra.IsQuadraticExtension F K],
    let d : ℕ := finrank ℚ F
    let A : ℝ := Real.exp ((Real.log |(discr K : ℝ)| -
        Real.log |(discr F : ℝ)| -
        (finrank ℚ F : ℝ) * Real.log Real.pi) / 2)
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      (∀ z : ℂ, H (1 - z) = H z) ∧
      (∀ z : ℂ, 1 < z.re →
        H z = (A : ℂ) ^ z * Complex.Gamma ((z + 1) / 2) ^ d *
          (dedekindZeta K z / dedekindZeta F z)) ∧
      ∃ D B : ℝ, 0 ≤ D ∧ 0 ≤ B ∧
        ∀ z : ℂ, z.re ∈ Set.Ioo (-2 : ℝ) (3 : ℝ) →
          ‖H z‖ ≤ D * Real.exp (B * (1 + |z.im|) ^ 2)

/-- The pointwise bound at every real `σ > 1`, from the completed relative
series and its continuation. -/
def H2 : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F]
      [Field K] [NumberField K] [IsTotallyComplex K]
      [Algebra F K] [Algebra.IsQuadraticExtension F K],
    let d : ℕ := finrank ℚ F
    let A : ℝ := Real.exp ((Real.log |(discr K : ℝ)| -
        Real.log |(discr F : ℝ)| -
        (finrank ℚ F : ℝ) * Real.log Real.pi) / 2)
    ∀ H : ℂ → ℂ, Differentiable ℂ H →
      (∀ z : ℂ, H (1 - z) = H z) →
      (∀ z : ℂ, 1 < z.re →
        H z = (A : ℂ) ^ z * Complex.Gamma ((z + 1) / 2) ^ d *
          (dedekindZeta K z / dedekindZeta F z)) →
      (∃ D B : ℝ, 0 ≤ D ∧ 0 ≤ B ∧
        ∀ z : ℂ, z.re ∈ Set.Ioo (-2 : ℝ) (3 : ℝ) →
          ‖H z‖ ≤ D * Real.exp (B * (1 + |z.im|) ^ 2)) →
      ∀ σ : ℝ, 1 < σ →
        dedekindZeta_residue K / dedekindZeta_residue F ≤
          2 * (A ^ (σ - 1) * (riemannZeta (σ : ℂ)).re ^ d *
            Real.Gamma ((σ + 1) / 2) ^ d)

/-- The explicit discriminant bound when the logarithmic relative root
discriminant is at least two. -/
def H3 : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F]
      [Field K] [NumberField K] [IsTotallyComplex K]
      [Algebra F K] [Algebra.IsQuadraticExtension F K],
    let d : ℕ := finrank ℚ F
    let A : ℝ := Real.exp ((Real.log |(discr K : ℝ)| -
        Real.log |(discr F : ℝ)| -
        (finrank ℚ F : ℝ) * Real.log Real.pi) / 2)
    2 ≤ Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|) / (finrank ℚ F : ℝ) →
    (∀ σ : ℝ, 1 < σ →
        dedekindZeta_residue K / dedekindZeta_residue F ≤
          2 * (A ^ (σ - 1) * (riemannZeta (σ : ℂ)).re ^ d *
            Real.Gamma ((σ + 1) / 2) ^ d)) →
    dedekindZeta_residue K / dedekindZeta_residue F ≤
      2 * (Real.exp 1 * Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|) /
        (2 * (finrank ℚ F : ℝ))) ^ d

/-- The explicit discriminant bound in the complementary range of the
logarithmic relative root discriminant. -/
def H4 : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F]
      [Field K] [NumberField K] [IsTotallyComplex K]
      [Algebra F K] [Algebra.IsQuadraticExtension F K],
    let d : ℕ := finrank ℚ F
    let A : ℝ := Real.exp ((Real.log |(discr K : ℝ)| -
        Real.log |(discr F : ℝ)| -
        (finrank ℚ F : ℝ) * Real.log Real.pi) / 2)
    Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|) / (finrank ℚ F : ℝ) < 2 →
    (∀ σ : ℝ, 1 < σ →
        dedekindZeta_residue K / dedekindZeta_residue F ≤
          2 * (A ^ (σ - 1) * (riemannZeta (σ : ℂ)).re ^ d *
            Real.Gamma ((σ + 1) / 2) ^ d)) →
    dedekindZeta_residue K / dedekindZeta_residue F ≤
      2 * (Real.exp 1 * Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|) /
        (2 * (finrank ℚ F : ℝ))) ^ d

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1.H2 := by
  intro hcont hmell hbig hsmall K _ _ _ _
  unfold H1 at hcont
  unfold H2 at hmell
  unfold H3 at hbig
  unfold H4 at hsmall
  show dedekindZeta_residue K ≤ dedekindZeta_residue (maximalRealSubfield K) *
    (2 * (Real.exp 1 * Real.log (|(discr K : ℝ)| /
      |(discr (maximalRealSubfield K) : ℝ)|) /
      (2 * (finrank ℚ (maximalRealSubfield K) : ℝ))) ^
      (finrank ℚ (maximalRealSubfield K)))
  obtain ⟨H, hH, hSym, hRight, hGrow⟩ := hcont (maximalRealSubfield K) K
  have hpoint := hmell (maximalRealSubfield K) K H hH hSym hRight hGrow
  by_cases h : 2 ≤ Real.log (|(discr K : ℝ)| /
      |(discr (maximalRealSubfield K) : ℝ)|) /
      (finrank ℚ (maximalRealSubfield K) : ℝ)
  · have hr := hbig (maximalRealSubfield K) K h hpoint
    rw [div_le_iff₀ (dedekindZeta_residue_pos (maximalRealSubfield K))] at hr
    exact hr.trans_eq (mul_comm _ _)
  · have h' := lt_of_not_ge h
    have hr := hsmall (maximalRealSubfield K) K h' hpoint
    rw [div_le_iff₀ (dedekindZeta_residue_pos (maximalRealSubfield K))] at hr
    exact hr.trans_eq (mul_comm _ _)

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1
