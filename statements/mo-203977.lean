import Mathlib

/-!
# Koopman representation, weakly compact action, Ozawa–Popa

Source: https://mathoverflow.net/questions/203977

Question (Florin Radulescu): Given a weakly compact action (in the sense of Ozawa–Popa) of a
discrete group `Γ` on a probability measure space `(X, μ)`, consider the Koopman representation `π`
on `L²(X, μ)` and compose it with the Calkin projection `B(L²(X, μ)) → B(L²(X, μ)) / K(L²(X, μ))`.
Is the resulting representation of `Γ` weakly contained in the left regular representation `λ_Γ` of
`Γ`, perhaps under suitable conditions?

Conventions:
- We formalize the standard Ozawa–Popa ergodic-theory setting (Ozawa–Popa, Ann. of Math. 172, 2010,
  Definition 3.1): a countable discrete group `Γ` acting by a free, ergodic, measure-preserving,
  weakly compact action on a non-atomic probability measure space `(X, μ)`.
- `koopmanOp` is the left Koopman unitary representation `(π(g) f)(x) = f(g⁻¹ • x)` on `L²(X, μ)`.
- `calkinNorm T` is the Calkin quotient norm `inf {‖T - K‖ | K compact}` on `B(H) / K(H)`.
- `leftRegNorm S c` is the operator norm of `∑_{g ∈ S} c_g λ_Γ(g)` on `ℓ²(Γ)`.
- Weak containment of `q ∘ π` in `λ_Γ` is the standard C*-norm inequality
  `‖q(∑_{g ∈ S} c_g π(g))‖_{Calkin} ≤ ‖∑_{g ∈ S} c_g λ_Γ(g)‖_{B(ℓ²(Γ))}` for all finitely supported
  `c : Γ → ℂ`.
-/

open MeasureTheory

namespace OMA.S_mo_203977

/-- The left Koopman unitary operator `(π(g) f)(x) = f(g⁻¹ • x)` on `L²(X, μ)`. -/
noncomputable def koopmanOp {Γ X : Type} [Group Γ] [MeasurableSpace X] {μ : Measure X}
    [MulAction Γ X] (hmp : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ)
    (g : Γ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ (p := 2) (μ := μ) (μb := μ) ℂ
    (fun x : X => g⁻¹ • x) (hmp g⁻¹)).toContinuousLinearMap

/-- The Calkin quotient norm `inf {‖T - K‖ | K compact}` on `B(H) / K(H)`. -/
noncomputable def calkinNorm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ K : H →L[ℂ] H, IsCompactOperator K ∧ r = ‖T - K‖}

/-- The operator norm of `∑_{g ∈ S} c_g λ_Γ(g)` acting on `ℓ²(Γ)` by left translation. -/
noncomputable def leftRegNorm {Γ : Type} [Group Γ] (S : Finset Γ) (c : Γ → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ f : lp (fun _ : Γ => ℂ) 2, ‖f‖ ≤ 1 ∧
    r = Real.sqrt (∑' h : Γ, ‖∑ g ∈ S, c g * f (g⁻¹ * h)‖ ^ 2)}

/-- Weak containment of `q ∘ ρ` (composition with the Calkin projection) in `λ_Γ`. -/
def CalkinWeaklyContainedInLeftReg {Γ : Type} [Group Γ]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ρ : Γ → (H →L[ℂ] H)) : Prop :=
  ∀ (S : Finset Γ) (c : Γ → ℂ),
    calkinNorm (∑ g ∈ S, c g • ρ g) ≤ leftRegNorm S c

/-- Everywhere-free group action: non-identity elements have no fixed points. -/
def IsFreeAction (Γ X : Type) [Group Γ] [MulAction Γ X] : Prop :=
  ∀ g : Γ, g ≠ 1 → ∀ x : X, g • x ≠ x

/-- Ergodic measure-preserving action: every almost-invariant measurable set has measure 0 or 1. -/
def IsErgodicAction (Γ : Type) {X : Type} [Group Γ] [MeasurableSpace X] (μ : Measure X)
    [MulAction Γ X] : Prop :=
  ∀ s : Set X, MeasurableSet s →
    (∀ g : Γ, μ (symmDiff ((fun x : X => g • x) ⁻¹' s) s) = 0) →
    μ s = 0 ∨ μ s = 1

/-- Ozawa–Popa weak compactness (Ann. of Math. 172, 2010, Definition 3.1) for a p.m.p. action of a
discrete group `Γ` on `(X, μ)`: net of positive unit vectors `η ∈ L²(X × X, μ × μ)_+` that are
asymptotically `(v ⊗ v̄)`-invariant for unitaries `v ∈ U(L∞(X, μ))`, asymptotically
`(σ_g ⊗ σ̄_g)`-invariant for `g ∈ Γ`, and have exact marginals `μ`. -/
def IsWeaklyCompactAction (Γ : Type) {X : Type} [Group Γ] [MeasurableSpace X] (μ : Measure X)
    [MulAction Γ X] : Prop :=
  ∀ (F : Finset Γ) (m : ℕ) (v : Fin m → X → ℂ),
    (∀ i, Measurable (v i) ∧ ∀ x, ‖v i x‖ = 1) →
    ∀ ε : ℝ, 0 < ε →
      ∃ η : X × X → ℝ,
        Measurable η ∧
        (∀ p, 0 ≤ η p) ∧
        Integrable (fun p => (η p) ^ 2) (μ.prod μ) ∧
        (∫ p, (η p) ^ 2 ∂(μ.prod μ) = 1) ∧
        (∀ i : Fin m,
          ∫ p, ‖(η p : ℂ) - v i p.1 * starRingEnd ℂ (v i p.2) * (η p : ℂ)‖ ^ 2
            ∂(μ.prod μ) < ε ^ 2) ∧
        (∀ g ∈ F,
          ∫ p, (η p - η (g⁻¹ • p.1, g⁻¹ • p.2)) ^ 2 ∂(μ.prod μ) < ε ^ 2) ∧
        (∀ a : X → ℂ, Measurable a → (∃ C : ℝ, ∀ x, ‖a x‖ ≤ C) →
          (∫ p, a p.1 * ((η p : ℂ) ^ 2) ∂(μ.prod μ) = ∫ x, a x ∂μ) ∧
          (∫ p, a p.2 * ((η p : ℂ) ^ 2) ∂(μ.prod μ) = ∫ x, a x ∂μ))

/-- Main question of MathOverflow 203977 (in the standard Ozawa–Popa free, ergodic, non-atomic
setting): is the Calkin-projected Koopman representation always weakly contained in `λ_Γ`? -/
theorem main :
    ∀ (Γ : Type) [Group Γ] [Countable Γ]
      (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      [MulAction Γ X]
      (hmp : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ),
      (∀ x : X, μ {x} = 0) →
      IsFreeAction Γ X →
      IsErgodicAction Γ μ →
      IsWeaklyCompactAction Γ μ →
      CalkinWeaklyContainedInLeftReg (koopmanOp hmp) := by
  sorry

end OMA.S_mo_203977
