import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
Source: https://mathoverflow.net/questions/385777

For independent uniform spherical design rows and an independent sign
response, the squared ridge coefficients satisfy a finite-sample lower
tail bound simultaneously over positive regularization up to a fixed
upper bound. The same result holds for unit-row laws invariant under
coordinate signs and permutations, and for any independent distribution
of the response signs. The matrices and the normalization are those in
the source question. Taking L = log(n + 1) gives a bound of order
n / log(n + 1)^2 with failure probability tending to zero when n / d
stays bounded and both dimensions grow.
-/

namespace OMA.S_mo_385777

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators Matrix

abbrev UnitRow (d : ℕ) := {x : Fin d → ℝ // ∑ k, x k ^ 2 = 1}

def coord {d : ℕ} (i : Fin d) (x : UnitRow d) : ℝ := x.val i

private def coord_measurable {d : ℕ} (i : Fin d) : Measurable (coord i) :=
  (measurable_pi_apply i).comp measurable_subtype_coe

private def signedRow {d : ℕ} (s : Fin d → Bool) (x : UnitRow d) : UnitRow d :=
  ⟨fun k => if s k then -coord k x else coord k x, by
    calc
      _ = ∑ k : Fin d, coord k x ^ 2 := by
        apply sum_congr rfl
        intro k _
        cases h : s k <;> simp [h]
      _ = 1 := x.property⟩

def rowSigns {d : ℕ} (s : Fin d → Bool) : UnitRow d ≃ᵐ UnitRow d where
  toFun := signedRow s
  invFun := signedRow s
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    cases h : s i <;> simp [signedRow, coord, h]
  right_inv := by
    intro x
    apply Subtype.ext
    funext i
    cases h : s i <;> simp [signedRow, coord, h]
  measurable_toFun := by
    apply Measurable.subtype_mk
    apply measurable_pi_lambda
    intro i
    cases h : s i
    · simpa only [h, Bool.false_eq_true, if_false] using coord_measurable i
    · simp only [h, if_true]
      change Measurable ((fun a : ℝ => -a) ∘ coord i)
      exact measurable_neg.comp (coord_measurable i)
  measurable_invFun := by
    apply Measurable.subtype_mk
    apply measurable_pi_lambda
    intro i
    cases h : s i
    · simpa only [h, Bool.false_eq_true, if_false] using coord_measurable i
    · simp only [h, if_true]
      change Measurable ((fun a : ℝ => -a) ∘ coord i)
      exact measurable_neg.comp (coord_measurable i)

private def permutedRow {d : ℕ} (e : Equiv.Perm (Fin d)) (x : UnitRow d) : UnitRow d :=
  ⟨fun i => coord (e i) x, by
    calc
      _ = ∑ i : Fin d, coord i x ^ 2 := Equiv.sum_comp e (fun i => coord i x ^ 2)
      _ = 1 := x.property⟩

def rowPerm {d : ℕ} (e : Equiv.Perm (Fin d)) : UnitRow d ≃ᵐ UnitRow d where
  toFun := permutedRow e
  invFun := permutedRow e.symm
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    simp [permutedRow, coord]
  right_inv := by
    intro x
    apply Subtype.ext
    funext i
    simp [permutedRow, coord]
  measurable_toFun := (measurable_pi_lambda _ fun i => coord_measurable (e i)).subtype_mk
  measurable_invFun := (measurable_pi_lambda _ fun i => coord_measurable (e.symm i)).subtype_mk

/-- Each uniform spherical row law has these symmetries. -/
def SphericalSymmetry {d : ℕ} (ν : Measure (UnitRow d)) : Prop :=
  (∀ s, MeasurePreserving (rowSigns s) ν ν) ∧ (∀ e, MeasurePreserving (rowPerm e) ν ν)

abbrev Design (n d : ℕ) := Fin n → UnitRow d

noncomputable def designLaw {d : ℕ} (n : ℕ) (ν : Measure (UnitRow d)) :
    Measure (Design n d) := Measure.pi fun _ : Fin n => ν

instance {n d : ℕ} (ν : Measure (UnitRow d)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (designLaw n ν) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => ν))

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Signs (n : ℕ) := Fin n → Bool

def signValue {n : ℕ} (s : Signs n) (i : Fin n) : ℝ :=
  if s i then -1 else 1

def designMatrix {n d : ℕ} (x : Design n d) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i a => coord a (x i)

noncomputable def ridgeCoefficient {n d : ℕ} (x : Design n d) (s : Signs n) (lam : ℝ) : Vec d :=
  let X := designMatrix x
  WithLp.toLp 2 (Xᵀ *ᵥ ((X * Xᵀ + lam • 1)⁻¹ *ᵥ signValue s))

theorem main :
    ∀ (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (ν : Measure (UnitRow d)) [IsProbabilityMeasure ν] (hν : SphericalSymmetry ν)
    (ρ : Measure (Signs n)) [IsProbabilityMeasure ρ]
    (bound L : ℝ) (hbound : 0 ≤ bound) (hL : 0 < L),
    ((designLaw n ν).prod ρ) {p : Design n d × Signs n |
      ∃ lam : ℝ, 0 < lam ∧ lam ≤ bound ∧ ‖ridgeCoefficient p.1 p.2 lam‖ ^ 2 < n / (8 * L ^ 2)} ≤
      ENNReal.ofReal (8 * ((n : ℝ) - 1) / ((d : ℝ) * n)) +
      ENNReal.ofReal ((1 + bound + ((n : ℝ) - 1) / d) / L) := by
  sorry

end OMA.S_mo_385777
