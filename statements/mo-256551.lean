import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A constant-coefficient whole-space equation for the half-space stress field

Source https://mathoverflow.net/questions/256551
Question by Martin. Argument and formalization by @siddsg7.

Use the edited normal form A₀ D_z² + A₁ D_z + A₂, with D = i ∂ as in the post.
At fixed time a slice consists of six functions of x,y. A₀ is the matrix on
this slice, A₁,A₂ the given tangential differential operators. Only their
action on slices and preservation of zero matter. No inverse or rank condition
is needed. In particular the argument covers the symmetric rank-three symbol.
We use the classical trace reading, allowing distributions for the resulting
whole-space equation. The source is supported on z=0 and is exactly

    F(0) δ₀ + A₀ f δ₀' ,     F = ∂z(A₀σ) - i A₁σ .

Thus this is a reformulation. The conormal trace, or equivalently the weighted
normal derivative in addition to f, is needed in using this formula. It does
not purport to determine that derivative from the prescribed stress trace.
At each x,y,t and component we test in z alone. The zero initial data are
retained, and the source transform is F(0) + i ξ A₀ f. The last identity
includes the exact upper endpoint term, so requires no decay assumption.
When F and A₀σ tend to zero at infinity this correction tends to zero.
-/

namespace OMA.S_mo_256551

open Set Complex Filter
open scoped Topology

abbrev Point := ℝ × ℝ
abbrev Slice := Point → Fin 6 → ℂ
abbrev Op := Slice → Slice
abbrev Field := ℝ → ℝ → Slice

noncomputable def acc (u : Field) (z t : ℝ) (p : Point) (j : Fin 6) : ℂ :=
  deriv (deriv (fun s => u z s p j)) t

def TwiceTime (u : Field) : Prop :=
  ∀ z p j, Differentiable ℝ (fun t => u z t p j) ∧
    Differentiable ℝ (deriv (fun t => u z t p j))

def InitiallyZero (u : Field) : Prop :=
  ∀ z, u z 0 = 0 ∧ ∀ p j, HasDerivAt (fun t => u z t p j) 0 0

/-- The classical equation in normal flux form. The first row defines F.
The second is equivalent to σ_tt = -A₀ σ_zz + i A₁ σ_z + A₂ σ.
The traces are from the right and the equation is imposed in the open half-space. -/
def HalfSpace (A B C : Op) (u F : Field) : Prop :=
  ∀ t p j,
    ContinuousOn (fun z => B (u z t) p j) (Ici (0 : ℝ)) ∧
    ContinuousOn (fun z => F z t p j) (Ici (0 : ℝ)) ∧
    ContinuousOn (fun z => acc u z t p j - C (u z t) p j) (Ici (0 : ℝ)) ∧
    (∀ z ≥ 0, HasDerivWithinAt (fun s => A (u s t) p j)
      (F z t p j + I * B (u z t) p j) (Ici 0) z) ∧
    (∀ z > 0, HasDerivAt (fun s => F s t p j)
      (C (u z t) p j - acc u z t p j) z)

/-- Pair (∂tt - A(D))v with a normal test function and its two derivatives.
There are no reflected or variable-coefficient terms. -/
noncomputable def pairing (A B C : Op) (v : Field) (t : ℝ) (p : Point)
    (j : Fin 6) (R : ℝ) (φ ψ χ : ℝ → ℂ) : ℂ :=
  ∫ z in -R..R, (acc v z t p j - C (v z t) p j) * φ z +
    A (v z t) p j * χ z + I * B (v z t) p j * ψ z

noncomputable def mode (ξ z : ℝ) : ℂ := Complex.exp (-I * ξ * z)

/-- Testing on exp(-i ξ z) replaces D_z in the differential expression by -ξ. -/
noncomputable def transform (A B C : Op) (v : Field) (t : ℝ) (p : Point)
    (j : Fin 6) (ξ R : ℝ) : ℂ :=
  ∫ z in -R..R, (acc v z t p j - C (v z t) p j -
    (ξ : ℂ)^2 * A (v z t) p j + (ξ : ℂ) * B (v z t) p j) * mode ξ z

/-- The limiting Fourier identity when the endpoint traces decay. -/
def FourierLaw (A B C : Op) (u v F : Field) (f : ℝ → Slice) : Prop :=
  ∀ t p j, Tendsto (fun R => F R t p j) atTop (𝓝 0) →
    Tendsto (fun R => A (u R t) p j) atTop (𝓝 0) →
    ∀ ξ, Tendsto (transform A B C v t p j ξ) atTop (𝓝 (F 0 t p j + I * ξ * A (f t) p j))

def Claim : Prop :=
  ∀ (A B C : Op), A 0 = 0 → B 0 = 0 → C 0 = 0 →
  ∀ (u F : Field) (f : ℝ → Slice), (∀ t, u 0 t = f t) → HalfSpace A B C u F →
    (∀ z ≥ 0, ∀ p j, Differentiable ℝ (fun t => u z t p j) ∧
      Differentiable ℝ (deriv (fun t => u z t p j))) →
    (∀ z ≥ 0, u z 0 = 0 ∧ ∀ p j, HasDerivAt (fun t => u z t p j) 0 0) →
    (f 0 = 0 ∧ ∀ p j, HasDerivAt (fun t => f t p j) 0 0) ∧
    ∃ v : Field, (∀ z ≥ 0, v z = u z) ∧ (∀ z < 0, v z = 0) ∧ TwiceTime v ∧ InitiallyZero v ∧
    FourierLaw A B C u v F f ∧
    ∀ t p j (R : ℝ), 0 < R →
      (∀ φ ψ χ : ℝ → ℂ, (∀ z, HasDerivAt φ (ψ z) z) →
        (∀ z, HasDerivAt ψ (χ z) z) → Continuous χ → φ R = 0 → ψ R = 0 →
        pairing A B C v t p j R φ ψ χ = F 0 t p j * φ 0 - A (f t) p j * ψ 0) ∧
      (∀ ξ : ℝ, transform A B C v t p j ξ R =
          F 0 t p j + I * ξ * A (f t) p j -
          (F R t p j + I * ξ * A (u R t) p j) * mode ξ R)

theorem main : Claim := by
  sorry

end OMA.S_mo_256551
