import Mathlib

/-!
# Eigenvalues and spectrum of the adjoint

MathOverflow question https://mathoverflow.net/questions/349310.
On a complex Hilbert space the conjugate of an eigenvalue of a densely
defined adjoint corresponds to a shift of the original operator with
non-dense range. For a closed operator the same relation holds in the
opposite direction and the spectra are complex conjugates.
-/

namespace OMA.S_mo_349310

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The graph of `z I - T` from the graph of `T`. -/
def shift (g : Submodule ℂ (H × H)) (z : ℂ) : Submodule ℂ (H × H) :=
  g.comap ((LinearMap.fst ℂ H H).prod
    (z • LinearMap.fst ℂ H H - LinearMap.snd ℂ H H))

def graphRange (g : Submodule ℂ (H × H)) : Submodule ℂ H :=
  g.map (LinearMap.snd ℂ H H)

def hasEigenvalue (g : Submodule ℂ (H × H)) (z : ℂ) : Prop :=
  ∃ x : H, x ≠ 0 ∧ (x, 0) ∈ shift g z

def inSpectrum (g : Submodule ℂ (H × H)) (z : ℂ) : Prop :=
  ¬ ∃ B : H →L[ℂ] H, ∀ x y : H, (x, y) ∈ shift g z ↔ B y = x

theorem main :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : H →ₗ.[ℂ] H), Dense (T.domain : Set H) → ∀ z : ℂ,
      (hasEigenvalue T.adjoint.graph (starRingEnd ℂ z) ↔
        ¬ Dense (graphRange (shift T.graph z) : Set H)) ∧
      (T.IsClosed →
        (hasEigenvalue T.graph z ↔
          ¬ Dense (graphRange (shift T.adjoint.graph (starRingEnd ℂ z)) : Set H)) ∧
        (inSpectrum T.graph z ↔ inSpectrum T.adjoint.graph (starRingEnd ℂ z))) := by
  sorry

end OMA.S_mo_349310
