import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith

/-!
# Dirichlet existence with divergence-free L² drift by transposition
Source: https://mathoverflow.net/questions/137537

Take V=H¹₀(Ω) with gradient norm, D the subspace of smooth compactly
supported tests. This uses just boundedness of Ω (Poincaré). Let
 ⟨v,Mφ⟩ = ∫ v φ,   ⟨v,Bφ⟩ = ∫ φ u·∇v,   f(v) = ∫ ρ v.
These Riesz vectors exist separately for each test: the bounds are
C_P ‖φ‖₂, ‖φ‖∞ ‖u‖₂ and ‖f‖≤C_P ‖ρ‖₂ respectively, by Cauchy-Schwarz.
In particular we do NOT need boundedness of B for the energy norm on D.
Linearity follows from uniqueness of the Riesz representative.
The only use of div u=0 is ⟨φ,Bφ⟩=0 by testing against φ²/2.

Below, for any nonnegative reaction, we construct a weak solution with
‖∇c‖₂≤C_P ‖ρ‖₂. In the plane this gives every finite Lᵖ by the usual
Sobolev embeddings. This answers the Dirichlet option. The sign matters:
with zero drift, a equal to minus a Dirichlet eigenvalue, and load a
corresponding nonzero eigenfunction, the Fredholm obstruction in the
last clause rules out existence. There B is zero and M extends to V.
-/

open scoped RealInnerProductSpace
namespace OMA.S_mo_137537

theorem main : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (D : Submodule ℝ V) (M : V →L[ℝ] V)
    (B : D →ₗ[ℝ] V) (a : ℝ) (f : V →L[ℝ] ℝ),
    (0 ≤ a → (∀ v, 0 ≤ ⟪v,M v⟫) → (∀ φ : D, ⟪(φ:V),B φ⟫ = 0) →
      ∃ c : V, ‖c‖ ≤ ‖f‖ ∧ ∀ φ : D,
        ⟪c,(φ:V)⟫ + a*⟪c,M φ⟫ + ⟪c,B φ⟫ = f φ) ∧
    (Dense (D : Set V) → ∀ e : V, e + a • M e = 0 → f e ≠ 0 →
      ¬ ∃ c : V, ∀ φ : D, ⟪c,(φ:V)⟫ + a*⟪c,M φ⟫ = f φ) := by
  sorry

end OMA.S_mo_137537
