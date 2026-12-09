import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Bounded holomorphic section

Source: https://mathoverflow.net/questions/346513
Author: Misha (Mikhail Khristoforov)
Date: 2019-11-20

Is it possible that there exists a multivalued holomorphic function phi (not identically 0) from
CP^1 to C^k that has monodromies A_1, ..., A_n in GL_k(C) around points u_1, ..., u_n
respectively such that:
1. A_j^3 = Id for every j;
2. phi(z) = o(1) for z near any u_j?
-/

namespace OMA.S_mo_346513

/-- The complex projective line (Riemann sphere) CP^1 = C union {infty}. -/
abbrev CP1 : Type := OnePoint ℂ

/-- Standard holomorphic chart around infty in CP^1 sending 0 to infty and w != 0 to w^(-1). -/
noncomputable def invChart (w : ℂ) : CP1 :=
  if w = 0 then OnePoint.infty else ((w⁻¹ : ℂ) : CP1)

/-- Standard local holomorphic coordinate centered at p in CP^1: w |-> z + w for finite p = z
and w |-> invChart w for p = infty. -/
noncomputable def localChart (p : CP1) (w : ℂ) : CP1 :=
  OnePoint.rec (invChart w) (fun z : ℂ => ((z + w : ℂ) : CP1)) p

/-- A C^k-valued function f is holomorphic at p in CP^1 if its composition with the standard
local holomorphic coordinate at p is complex-differentiable at 0. -/
def IsHolomorphicAtCP1 {k : ℕ} (f : CP1 → Fin k → ℂ) (p : CP1) : Prop :=
  DifferentiableAt ℂ (fun w : ℂ => f (localChart p w)) 0

/-- A C^k-valued function f is holomorphic on an open subset V of CP^1. -/
def IsHolomorphicOnCP1 {k : ℕ} (f : CP1 → Fin k → ℂ) (V : Set CP1) : Prop :=
  IsOpen V ∧ ∀ q ∈ V, IsHolomorphicAtCP1 f q

/-- A germ g at p in CP^1 is holomorphic if it is represented by a function holomorphic on an
open neighborhood of p. -/
def IsHolomorphicGerm {k : ℕ} (p : CP1) (g : Filter.Germ (nhds p) (Fin k → ℂ)) : Prop :=
  ∃ (V : Set CP1) (f : CP1 → Fin k → ℂ),
    IsHolomorphicOnCP1 f V ∧ p ∈ V ∧ (f : Filter.Germ (nhds p) (Fin k → ℂ)) = g

/-- Evaluation of a germ at its basepoint. -/
noncomputable def germEval {k : ℕ} {p : CP1} (g : Filter.Germ (nhds p) (Fin k → ℂ)) : Fin k → ℂ :=
  Quotient.liftOn g (fun f => f p) (fun _ _ h => Filter.EventuallyEq.eq_of_nhds h)

/-- Linear action of A in GL_k(C) on germs of C^k-valued functions at p in CP^1. -/
noncomputable def germAct {k : ℕ} (A : Matrix.GeneralLinearGroup (Fin k) ℂ) {p : CP1}
    (g : Filter.Germ (nhds p) (Fin k → ℂ)) : Filter.Germ (nhds p) (Fin k → ℂ) :=
  Filter.Germ.map A.1.mulVec g

/-- A continuous path gamma : [0, 1] -> U in U subseteq CP^1. -/
def IsPathIn (U : Set CP1) (γ : ℝ → CP1) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U

/-- Analytic continuation of a holomorphic germ g_0 at gamma(0) to g_1 at gamma(1) along a
continuous path gamma : [0, 1] -> U in U subseteq CP^1. -/
def AnalyticContinuation {k : ℕ} (U : Set CP1) (γ : ℝ → CP1)
    (g₀ : Filter.Germ (nhds (γ 0)) (Fin k → ℂ))
    (g₁ : Filter.Germ (nhds (γ 1)) (Fin k → ℂ)) : Prop :=
  IsPathIn U γ ∧
    ∃ G : (t : ℝ) → Filter.Germ (nhds (γ t)) (Fin k → ℂ),
      G 0 = g₀ ∧ G 1 = g₁ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ (V : Set CP1) (f : CP1 → Fin k → ℂ),
          IsHolomorphicOnCP1 f V ∧ V ⊆ U ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - t| < δ →
            γ s ∈ V ∧ G s = (f : Filter.Germ (nhds (γ s)) (Fin k → ℂ))

/-- Analytic continuation from (p_0, g_0) to (p_1, g_1) along a path gamma with gamma(0) = p_0
and gamma(1) = p_1. -/
def ContAlong {k : ℕ} (U : Set CP1) {p₀ p₁ : CP1} (γ : ℝ → CP1)
    (g₀ : Filter.Germ (nhds p₀) (Fin k → ℂ))
    (g₁ : Filter.Germ (nhds p₁) (Fin k → ℂ)) : Prop :=
  ∃ (h₀ : γ 0 = p₀) (h₁ : γ 1 = p₁),
    AnalyticContinuation U γ (h₀.symm ▸ g₀) (h₁.symm ▸ g₁)

/-- Punctured local coordinate disk {localChart p w | 0 < ||w|| < r} around p in CP^1. -/
def punctDisk (p : CP1) (r : ℝ) : Set CP1 :=
  localChart p '' {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < r}

/-- Positively oriented circle of radius r around p in CP^1 in its local holomorphic chart. -/
noncomputable def circleLoop (p : CP1) (r : ℝ) (t : ℝ) : CP1 :=
  localChart p ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))

/-- Simple lollipop loop based at alpha(0) traversing alpha to circleLoop p r 0, encircling p
once positively along circleLoop p r, and returning along the reverse of alpha. -/
noncomputable def lollipopLoop (α : ℝ → CP1) (p : CP1) (r : ℝ) (t : ℝ) : CP1 :=
  if t ≤ 1 / 3 then α (3 * t)
  else if t ≤ 2 / 3 then circleLoop p r (3 * t - 1)
  else α (3 - 3 * t)

/-- A holomorphic germ g_0 at p_0 in CP^1 \ {u_1, ..., u_n} defines a multivalued holomorphic
function CP^1 -> C^k branched at most at u_1, ..., u_n with monodromies A_1, ..., A_n in GL_k(C)
around u_1, ..., u_n respectively. -/
def IsMultivaluedHolomorphicWithMonodromies {k n : ℕ} (u : Fin n → CP1)
    (A : Fin n → Matrix.GeneralLinearGroup (Fin k) ℂ) (p₀ : CP1)
    (g₀ : Filter.Germ (nhds p₀) (Fin k → ℂ)) : Prop :=
  let U : Set CP1 := (Set.range u)ᶜ
  p₀ ∈ U ∧
  IsHolomorphicGerm p₀ g₀ ∧
  (∀ γ : ℝ → CP1, IsPathIn U γ → γ 0 = p₀ →
    ∃ g₁ : Filter.Germ (nhds (γ 1)) (Fin k → ℂ), ContAlong U γ g₀ g₁) ∧
  (∀ γ : ℝ → CP1, IsPathIn U γ → γ 0 = p₀ → γ 1 = p₀ →
    ∃ M : Matrix.GeneralLinearGroup (Fin k) ℂ, ContAlong U γ g₀ (germAct M g₀)) ∧
  (∀ j : Fin n, ∃ r₀ : ℝ, 0 < r₀ ∧ punctDisk (u j) r₀ ⊆ U ∧
    (∃ r ∈ Set.Ioo (0 : ℝ) r₀, ∃ α : ℝ → CP1,
      IsPathIn U α ∧ α 0 = p₀ ∧ α 1 = circleLoop (u j) r 0 ∧
      ContAlong U (lollipopLoop α (u j) r) g₀ (germAct (A j) g₀)) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) r₀, ∀ α : ℝ → CP1,
      IsPathIn U α → α 0 = p₀ → α 1 = circleLoop (u j) r 0 →
      ∃ S : Matrix.GeneralLinearGroup (Fin k) ℂ,
        ContAlong U (lollipopLoop α (u j) r) g₀ (germAct (S * A j * S⁻¹) g₀)))

/-- Asymptotic condition phi(z) = o(1) for z near any puncture u_j: on an isolating punctured
disk around u_j, every local branch of phi obtained by analytic continuation from g_0 tends to 0
as the local holomorphic coordinate w tends to 0. -/
def HasLittleONearPunctures {k n : ℕ} (u : Fin n → CP1) (p₀ : CP1)
    (g₀ : Filter.Germ (nhds p₀) (Fin k → ℂ)) : Prop :=
  let U : Set CP1 := (Set.range u)ᶜ
  ∀ j : Fin n, ∃ r : ℝ, 0 < r ∧ punctDisk (u j) r ⊆ U ∧
    ∀ (α : ℝ → CP1) (g₁ : Filter.Germ (nhds (α 1)) (Fin k → ℂ)),
      ContAlong U α g₀ g₁ → α 1 ∈ punctDisk (u j) r →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < r → ‖w‖ < δ →
          ∀ (β : ℝ → CP1) (g₂ : Filter.Germ (nhds (localChart (u j) w)) (Fin k → ℂ)),
            IsPathIn (punctDisk (u j) r) β → β 0 = α 1 → β 1 = localChart (u j) w →
            ContAlong U β g₁ g₂ → ‖germEval g₂‖ < ε

/-- There exists a nonzero multivalued holomorphic function phi : CP^1 -> C^k with monodromies
A_1, ..., A_n in GL_k(C) around distinct points u_1, ..., u_n in CP^1 such that A_j^3 = Id and
phi(z) = o(1) near u_j for every j. -/
theorem main :
    ∃ (k n : ℕ) (u : Fin n → CP1) (A : Fin n → Matrix.GeneralLinearGroup (Fin k) ℂ)
      (p₀ : CP1) (g₀ : Filter.Germ (nhds p₀) (Fin k → ℂ)),
      1 ≤ k ∧ 1 ≤ n ∧ Function.Injective u ∧ g₀ ≠ 0 ∧
      IsMultivaluedHolomorphicWithMonodromies u A p₀ g₀ ∧
      (∀ j : Fin n, A j ^ 3 = 1) ∧
      HasLittleONearPunctures u p₀ g₀ := by
  sorry

end OMA.S_mo_346513
