import Mathlib

/-!
# Approximating compactly supported L^2 functions by Schwartz functions from within

Source: https://mathoverflow.net/questions/378234
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question asks: if `f ∈ L²(ℝ)` has compact support, can we find Schwartz functions `f_k` with
`‖f - f_k‖₂ → 0` and `supp(f_k) ⊆ supp(f)` for all `k`? `main` formalises this claim for every
such `f` (the answer shows it is false).

Conventions.
* `f` is a real function on `ℝ` that is in `L²` for Lebesgue measure; only its class modulo null
  sets matters, so the support of `f` is taken as the essential support (the strongest reading:
  the answer's counterexample works even then).
* `f` has compact support: there is `R` with `f = 0` almost everywhere outside `[-R, R]`.
* `supp(f_k) ⊆ ess-supp(f)` is expressed as: on every open set `U` where `f = 0` almost
  everywhere, `f_k` vanishes. (For continuous `f_k` this is equivalent to the inclusion of the
  closed support in the essential support of `f`.)
* The functions `f_k` are real Schwartz functions on `ℝ`.
-/

namespace OMA.S_mo_378234

open MeasureTheory Filter Topology

theorem main : ∀ f : ℝ → ℝ, MemLp f 2 volume → (∃ R : ℝ, ∀ᵐ x ∂volume, R ≤ |x| → f x = 0) →
    ∃ g : ℕ → SchwartzMap ℝ ℝ,
      (∀ k, ∀ U : Set ℝ, IsOpen U → (∀ᵐ x ∂volume, x ∈ U → f x = 0) → ∀ x ∈ U, g k x = 0) ∧
      Tendsto (fun k => eLpNorm (fun x => f x - g k x) 2 volume) atTop (𝓝 0) := by sorry

end OMA.S_mo_378234
