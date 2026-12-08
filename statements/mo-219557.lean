import Mathlib

/-!
# Isometric domain of a unital completely positive map with respect to $L_p$-norms

Source: https://mathoverflow.net/questions/219557
Credit: @SirMacke

Setting (matrix algebras, as in the question). `M = Mₘ(ℂ)`, `N = Mₖ(ℂ)`, `ρ` a faithful state
(positive definite density matrix of trace one) on `M`, and `φ : N → M` a unital completely positive
map such that the state `ρ₀ = φ*(ρ)`, characterized by `Tr (ρ₀ a) = Tr (ρ φ(a))` for all `a ∈ N`,
is faithful. For `1 ≤ p < ∞` the `L_p`-norm with respect to a faithful state `ρ` is
`‖a‖_{p,ρ} = (Tr |ρ^{1/(2p)} a ρ^{1/(2p)}|^p)^{1/p}`, where `|x| = (x* x)^{1/2}` (the source writes
`Tr (ρ^{1/2p} a ρ^{1/2p})^p`; for non-selfadjoint `a` this is the Schatten `p`-norm, which is the
standard meaning of the Kosaki/Haagerup `L_p`-norm the question uses). The inner product is
`⟨a, b⟩_ρ = Tr (a* ρ^{1/2} b ρ^{1/2})`.

`𝓘_p = {a ∈ N : ‖φ(a)‖_{p,ρ} = ‖a‖_{p,ρ₀}}` and `𝓕` is the set of fixed points of `φ*_ρ ∘ φ`, where
`φ*_ρ : M → N` is the adjoint of `φ` with respect to `⟨·,·⟩_ρ` and `⟨·,·⟩_{ρ₀}`
(`⟨φ(a), b⟩_ρ = ⟨a, φ*_ρ(b)⟩_{ρ₀}` for all `a ∈ N`, `b ∈ M`; it exists and is unique since `ρ₀` is
faithful, so we quantify over any linear map with this property).

Question 1 of the source: is `𝓘_p = 𝓕` for every `1 < p < ∞` (it holds for `p = 2`)?
This file states the affirmative answer. (Question 2, about the structure of `𝓘_p` if the answer is
negative, is not a single proposition and is not formalized.)

Complete positivity is stated directly: for every `r`, the amplification `id_{M_r} ⊗ φ` sends
positive semidefinite block matrices to positive semidefinite block matrices.
-/

namespace OMA.S_mo_219557

open Matrix
open scoped ComplexOrder

/-- The amplification `id_{M_r} ⊗ φ`, acting blockwise on `r × r` block matrices with blocks in
`Mₖ(ℂ)`. -/
def amplify {k m : ℕ} (φ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) (r : ℕ)
    (X : Matrix (Fin r × Fin k) (Fin r × Fin k) ℂ) : Matrix (Fin r × Fin m) (Fin r × Fin m) ℂ :=
  fun x y => φ (fun a b => X (x.1, a) (y.1, b)) x.2 y.2

/-- `φ` is completely positive. -/
def IsCompletelyPositive {k m : ℕ}
    (φ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ (r : ℕ) (X : Matrix (Fin r × Fin k) (Fin r × Fin k) ℂ), X.PosSemidef →
    (amplify φ r X).PosSemidef

/-- A faithful state on `Mₙ(ℂ)`: a positive definite density matrix of trace one. -/
def IsFaithfulState {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ρ.PosDef ∧ ρ.trace = 1

/-- The real power `ρ ^ s` of a positive (semi)definite matrix, by functional calculus. -/
noncomputable def rpow {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  cfc (fun t : ℝ => t ^ s) ρ

/-- The `L_p`-norm `‖a‖_{p,ρ} = (Tr |ρ^{1/(2p)} a ρ^{1/(2p)}|^p)^{1/p}`, with `|x|^p = (x* x)^{p/2}`. -/
noncomputable def lpNorm {n : ℕ} (p : ℝ) (ρ a : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  let x := rpow ρ (1 / (2 * p)) * a * rpow ρ (1 / (2 * p))
  (RCLike.re (rpow (xᴴ * x) (p / 2)).trace) ^ (1 / p)

/-- The inner product `⟨a, b⟩_ρ = Tr (a* ρ^{1/2} b ρ^{1/2})`. -/
noncomputable def inner {n : ℕ} (ρ a b : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (aᴴ * rpow ρ (1 / 2) * b * rpow ρ (1 / 2)).trace

/-- MathOverflow 219557, question 1: for a ucp map `φ : N → M` between matrix algebras with
`φ*(ρ)` faithful, the set `𝓘_p` of elements where `φ` is isometric for the `L_p`-norms equals the
fixed-point set `𝓕` of `φ*_ρ ∘ φ`, for every `1 < p < ∞`. -/
theorem main :
    ∀ (m k : ℕ) (ρ : Matrix (Fin m) (Fin m) ℂ)
      (φ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
      (ρ₀ : Matrix (Fin k) (Fin k) ℂ) (φstar : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ),
      IsFaithfulState ρ →
      IsCompletelyPositive φ → φ 1 = 1 →
      (∀ a, (ρ₀ * a).trace = (ρ * φ a).trace) → IsFaithfulState ρ₀ →
      (∀ a b, inner ρ (φ a) b = inner ρ₀ a (φstar b)) →
      ∀ p : ℝ, 1 < p →
        {a | lpNorm p ρ (φ a) = lpNorm p ρ₀ a} = {a | φstar (φ a) = a} := by
  sorry

end OMA.S_mo_219557
