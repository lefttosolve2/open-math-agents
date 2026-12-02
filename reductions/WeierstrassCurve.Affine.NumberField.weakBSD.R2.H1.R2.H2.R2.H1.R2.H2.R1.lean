import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R2.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R2.H2
-- Credit: @LiJiaHua1024

/-! Reduce the bounded-support integer Fourier-relation test for elliptic curves over
arbitrary degree-one number fields to two steps:
- `H1`: descent of positive Hasse-Weil L-function coefficients from any degree-one
  number field `K` to an elliptic curve `E₀` defined over `ℚ`.
- `H2`: the bounded-support integer Fourier-relation test directly for elliptic curves
  defined over `ℚ`. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2_H2_R1

open Filter Asymptotics Complex UpperHalfPlane Finset Set
open scoped MatrixGroups ModularForm Topology

/-- Every elliptic curve over a degree-one number field has the same positive
Hasse-Weil L-function coefficients as some elliptic curve over `ℚ`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K = 1 →
    ∃ (E₀ : WeierstrassCurve.Affine ℚ) (_ : E₀.IsElliptic),
      ∀ n : ℕ, E.LFunction (n + 1) = E₀.LFunction (n + 1)

/-- For every elliptic curve over `ℚ`, some positive level `N` makes the positive
L-function coefficients satisfy every integer linear relation among weight-two
cusp-form Fourier coefficients supported on `insert k T` for Sturm-interval sets `T`. -/
def H2 : Prop :=
  ∀ (E₀ : WeierstrassCurve.Affine ℚ) [E₀.IsElliptic],
    ∃ N : ℕ, ∃ _ : NeZero N, ∀ T : Finset ℕ,
      (∀ i ∈ T, i < (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).relIndex 𝒮ℒ / 6 - 1) →
      T.card ≤ Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) →
      ∀ k : ℕ, ∀ c : ↥(insert k T) → ℤ,
        (∀ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
          ∑ i, (c i : ℂ) * (qExpansion 1 f).coeff (i.val + 1) = 0) →
        ∑ i, c i * E₀.LFunction (i.val + 1) = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2.H2 := by
  intro h1 h2 K _ _ _ E _ hd
  obtain ⟨E₀, hE₀, hL⟩ := h1 K E hd
  let _ : E₀.IsElliptic := hE₀
  obtain ⟨N, hN, hrel⟩ := h2 E₀
  refine ⟨N, hN, fun T hT hcard k c hc ↦ ?_⟩
  have h0 : (∑ i : ↥(insert k T), c i * E₀.LFunction (i.val + 1)) = 0 :=
    hrel T hT hcard k c hc
  have hsum : (∑ i : ↥(insert k T), c i * E.LFunction (i.val + 1)) =
      ∑ i : ↥(insert k T), c i * E₀.LFunction (i.val + 1) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·) (hL i.val)
  exact hsum.trans h0

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2_H2_R1
