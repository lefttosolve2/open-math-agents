import Mathlib

/-!
# Fermat's Last Theorem in model spaces of infinite Blaschke products

Source: https://mathoverflow.net/questions/396492

Question: let `u` be an inner function, `H²` the Hardy space of the open unit disc `𝔻` and
`K_u = (u H²)^⊥` the model space of `u` (orthogonal complement in `H²`). Say that FLT holds in `K_u`
if there are no `f, g, h ∈ K_u` with `fⁿ + gⁿ = hⁿ` for some integer `n > 2` and
`dim span {f, g, h} > 1`. FLT holds in `K_u` when `u` is a finite Blaschke product (Garcia,
Mashreghi and Ross, *Introduction to Model Spaces and their Operators*, p. 125). The question asks
whether FLT still holds in `K_u` when `u` is an infinite Blaschke product. `main` states the positive
answer: FLT holds in `K_u` for every infinite Blaschke product `u`.

This is Dyakonov's problem (arXiv:1401.8031) for this class of inner functions. arXiv:2608.11653
proves FLT for exponents `n ≥ 4` when the spectrum of the inner function meets the unit circle in a
set of logarithmic capacity zero (for instance Blaschke products whose zeros accumulate only at
countably many points); general infinite Blaschke products, and the exponent `n = 3`, remain open.

Conventions:
* `H²` is realised through Taylor coefficients: an element of `H²` is a square-summable sequence
  `(cₖ) ∈ ℓ²(ℕ)` (Mathlib's `lp (fun _ : ℕ => ℂ) 2`, with its Hilbert space inner product), standing
  for the function `eval c z = ∑ cₖ zᵏ` on `𝔻`. This is the standard isometric identification of `H²`
  with `ℓ²`; a holomorphic function on `𝔻` determines its Taylor coefficients, so `eval` is linear
  and injective.
* An infinite Blaschke product is given by its zeros, repeated according to multiplicity: a sequence
  `a : ℕ → ℂ` with `‖aₖ‖ < 1` and `∑ (1 - ‖aₖ‖) < ∞` (the Blaschke condition). Its value at `z ∈ 𝔻`
  is the absolutely convergent product `∏ b_{aₖ}(z)`, where `b_a(z) = (|a|/a) (a - z)/(1 - ā z)` for
  `a ≠ 0` and `b_0(z) = z`. A unimodular constant factor does not change `K_u`, so it is omitted.
* `K_u` is the set of `f ∈ H²` orthogonal to `u g` for every `g ∈ H²`. Here `u g` is the element `c`
  of `H²` with `eval c = u · eval g` on `𝔻`; it exists and is unique because `u` is holomorphic and
  bounded by `1` on `𝔻`, so quantifying over all such pairs `g, c` describes exactly `(u H²)^⊥`.
* The equation `fⁿ + gⁿ = hⁿ` is required at every point of `𝔻`, the exponent is a natural number
  `n ≥ 3`, and the conclusion negates `dim span {f, g, h} > 1` as
  `finrank ℂ (span ℂ {f, g, h}) ≤ 1`, the span being taken in `H²`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_396492

/-- The Hardy space `H²` of the unit disc, through Taylor coefficients. -/
noncomputable abbrev H2 := lp (fun _ : ℕ => ℂ) 2

/-- The function `z ↦ ∑ cₖ zᵏ` on the unit disc represented by `c ∈ H²`. -/
noncomputable def eval (c : H2) (z : ℂ) : ℂ := ∑' k, c k * z ^ k

/-- The Blaschke factor with zero `a`, normalised to be positive at `0` when `a ≠ 0`. -/
noncomputable def blaschkeFactor (a z : ℂ) : ℂ :=
  if a = 0 then z else ((‖a‖ : ℂ) / a) * ((a - z) / (1 - (starRingEnd ℂ) a * z))

/-- Zeros of an infinite Blaschke product: points of the disc satisfying the Blaschke condition. -/
def IsBlaschkeSeq (a : ℕ → ℂ) : Prop :=
  (∀ k, ‖a k‖ < 1) ∧ Summable (fun k => 1 - ‖a k‖)

/-- The Blaschke product with zero sequence `a`. -/
noncomputable def blaschke (a : ℕ → ℂ) (z : ℂ) : ℂ := ∏' k, blaschkeFactor (a k) z

/-- The model space `K_u = (u H²)^⊥` of a bounded holomorphic function `u` on the disc. -/
def modelSpace (u : ℂ → ℂ) : Set H2 :=
  {f | ∀ g c : H2, (∀ z : ℂ, ‖z‖ < 1 → eval c z = u z * eval g z) → inner ℂ c f = 0}

theorem main : ∀ a : ℕ → ℂ, IsBlaschkeSeq a → ∀ n : ℕ, 3 ≤ n → ∀ f g h : H2,
    f ∈ modelSpace (blaschke a) → g ∈ modelSpace (blaschke a) → h ∈ modelSpace (blaschke a) →
    (∀ z : ℂ, ‖z‖ < 1 → eval f z ^ n + eval g z ^ n = eval h z ^ n) →
    Module.finrank ℂ (Submodule.span ℂ ({f, g, h} : Set H2)) ≤ 1 := by
  sorry

end OMA.S_mo_396492
