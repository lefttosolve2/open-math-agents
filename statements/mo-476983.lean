import Mathlib

/-!
# Besov spaces containing piecewise linear functions

Source: https://mathoverflow.net/questions/476983
Credit: @bufoproover

Let `Ω` be a bounded, nonempty, regular open domain in `ℝ^d`, where `d` is a
positive integer. Here a domain is connected, and regular open means that
`Ω` is the interior of its closure. For `1 ≤ p, q ≤ ∞` and real `s > 0`,
determine exactly when `PW(Ω) ⊆ B^s_{p,q}(Ω)`.

The set `PW(Ω)` consists of the pointwise restrictions to `Ω` of continuous
functions on `ℝ^d` that are affine on each member of a finite cover by closed
polyhedra. Each polyhedron is given by finitely many affine inequalities.
Coordinates, pieces, and inequalities use zero-based finite indices.

The inhomogeneous Besov space on `Ω` is taken in the restriction sense:
a function belongs if it has a representative of a global Besov function
that agrees with it pointwise on `Ω`. Global membership is expressed by the
dyadic finite-difference criterion. The extension must be in Lebesgue `L^p`.
For some integer `m > s`, at each scale `2^(-j)`, `j = 0, 1, …`, take the
supremum over `‖h‖ ≤ 2^(-j)` of the `L^p` norm of the `m`-fold iterate of
the forward difference `F(x + h) - F(x)`, and multiply by `2^(js)`.
The resulting sequence must have finite sum of `q`-th powers for finite `q`,
or finite supremum for `q = ∞`. At `p = ∞` the spatial norm is the essential
supremum. In particular, the endpoint singled out in the question,
`p = q = ∞` and `s = 1`, is interpreted by this Besov criterion, not by
identifying the space with the Lipschitz class.

The requested classification is that the inclusion holds exactly when
`s < 1 + 1/p`, or when `s = 1 + 1/p` and `q = ∞`, with `1/∞ = 0`.
-/

namespace OMA.S_mo_476983

open MeasureTheory
open scoped BigOperators ENNReal Function

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsClosedPolyhedron {d : ℕ} (P : Set (E d)) : Prop :=
  ∃ (n : ℕ) (a : Fin n → AffineMap ℝ (E d) ℝ),
    P = {x | ∀ i : Fin n, a i x ≤ 0}

def IsPiecewiseAffine {d : ℕ} (F : E d → ℝ) : Prop :=
  Continuous F ∧
    ∃ (n : ℕ) (P : Fin n → Set (E d)) (a : Fin n → AffineMap ℝ (E d) ℝ),
      (⋃ i, P i) = Set.univ ∧
        ∀ i, IsClosedPolyhedron (P i) ∧ Set.EqOn F (a i) (P i)

def PW {d : ℕ} (Ω : Set (E d)) : Set (Ω → ℝ) :=
  {f | ∃ F : E d → ℝ, IsPiecewiseAffine F ∧ Ω.domRestrict F = f}

noncomputable def dyadicTerm {d : ℕ} (p : ℝ≥0∞) (s : ℝ) (m : ℕ)
    (F : E d → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.rpow 2 (s * (j : ℝ))) *
    (⨆ h : {v : E d // ‖v‖ ≤ Real.rpow 2 (-(j : ℝ))},
      eLpNorm (((fwdDiff h.1)^[m]) F) p (volume : Measure (E d)))

def IsGlobalBesov {d : ℕ} (p q : ℝ≥0∞) (s : ℝ) (F : E d → ℝ) : Prop :=
  MemLp F p (volume : Measure (E d)) ∧
    ∃ m : ℕ, s < (m : ℝ) ∧
      (q < ⊤ → (∑' j : ℕ, (dyadicTerm p s m F j) ^ q.toReal) < ⊤) ∧
      (q = ⊤ → (⨆ j : ℕ, dyadicTerm p s m F j) < ⊤)

def Besov {d : ℕ} (Ω : Set (E d)) (p q : ℝ≥0∞) (s : ℝ) : Set (Ω → ℝ) :=
  {f | ∃ F : E d → ℝ, IsGlobalBesov p q s F ∧ Ω.domRestrict F = f}

theorem main :
    ∀ (d : ℕ), 0 < d →
      ∀ (Ω : Set (E d)), Bornology.IsBounded Ω → Ω.Nonempty →
        IsOpen Ω → IsPreconnected Ω → interior (closure Ω) = Ω →
        ∀ (p q : ℝ≥0∞) (s : ℝ), 1 ≤ p → 1 ≤ q → 0 < s →
          (PW Ω ⊆ Besov Ω p q s ↔
            s < 1 + (p⁻¹).toReal ∨ (s = 1 + (p⁻¹).toReal ∧ q = ⊤)) := by
  sorry

end OMA.S_mo_476983
