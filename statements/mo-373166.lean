import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Weak Time Derivatives in Bochner–Sobolev Spaces (Interpretation A vs. B)

MathOverflow 373166 asks how to interpret the condition
`u ∈ L²(0, T; H₀¹(Ω))` with `u' ∈ L²(0, T; H⁻¹(Ω))` in Evans' PDE textbook:
- **(A)** `u'` exists in `L¹(0, T; H₀¹(Ω))` and happens to belong to
  `L²(0, T; H⁻¹(Ω))` via the continuous embedding `ι : H₀¹(Ω) ↪ H⁻¹(Ω)`;
- **(B)** viewing `u` as a function in `L¹(0, T; H⁻¹(Ω))` via `ι`, `u'` is
  the weak time derivative of `ι ∘ u` in `H⁻¹(Ω)`.

We formalize the complete answer:
1. **(A) implies (B)** unconditionally for any continuous linear embedding
   `ι : V →L[ℝ] W` between real normed spaces (by commutation of Bochner
   interval integrals with continuous linear maps).
2. **Duality pairing**: any Bochner weak time derivative in `W` satisfies the
   scalar weak time derivative identity after composing with every continuous
   linear functional `ℓ : W →L[ℝ] ℝ`.
3. **(B) does not imply (A)** (concrete Gelfand triple `h¹ ↪ ℓ² ↪ h⁻¹`):
   the explicit Fourier-mode evolution
   `u_k(t) = (cos((k+1)² t) / (k+1)², sin((k+1)² t) / (k+1)²)` and
   `v_k(t) = (-sin((k+1)² t), cos((k+1)² t))`
   satisfies `u(t) ∈ h¹` and `v(t) ∈ h⁻¹` with constant norms for all `t`,
   satisfies the weak time derivative identity in every mode `k` and under
   every `h¹` duality pairing `w ∈ h¹` (so (B) holds), yet `v(t) ∉ h¹` for
   every `t ∈ ℝ` (so (A) fails everywhere).
4. **Energy-pairing consistency**: `‖u(t)‖_{ℓ²}²` is constant in `t` and
   `⟨v(t), u(t)⟩ = 0` for all `t ∈ ℝ`.
-/

namespace OMA.S_mo_373166

/-- Weak time derivative on `[0, T]` in a real normed space `E`:
`∫₀ᵀ φ'(t) • u(t) dt = -∫₀ᵀ φ(t) • v(t) dt` for all `C¹` test functions `φ`
vanishing at `0` and `T`. -/
def isWeakTimeDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (u v : ℝ → E) : Prop :=
  ∀ φ φ' : ℝ → ℝ,
    (∀ t ∈ Set.uIcc 0 T, HasDerivAt φ (φ' t) t) →
    ContinuousOn φ' (Set.uIcc 0 T) →
    φ 0 = 0 →
    φ T = 0 →
    (∫ t in (0 : ℝ)..T, φ' t • u t) = -(∫ t in (0 : ℝ)..T, φ t • v t)

/-- Concrete `h¹` membership on paired Fourier modes `ℕ → ℝ × ℝ` with weight
`(k + 1)²`. -/
def inH1 (x : ℕ → ℝ × ℝ) : Prop :=
  Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ((x k).1 ^ 2 + (x k).2 ^ 2))

/-- Concrete `h⁻¹` membership on paired Fourier modes `ℕ → ℝ × ℝ` with weight
`(k + 1)⁻²`. -/
def inHNeg1 (x : ℕ → ℝ × ℝ) : Prop :=
  Summable (fun k : ℕ => ((x k).1 ^ 2 + (x k).2 ^ 2) / ((k : ℝ) + 1) ^ 2)

/-- Duality pairing `⟨x, w⟩ = ∑' k, (x_k · w_k)` between `h⁻¹` and `h¹`. -/
noncomputable def gelfandPair (x w : ℕ → ℝ × ℝ) : ℝ :=
  ∑' k : ℕ, ((x k).1 * (w k).1 + (x k).2 * (w k).2)

/-- Explicit counterexample trajectory `u(t) ∈ h¹` with high-frequency modes
`ω_k = (k + 1)²`. -/
noncomputable def counterU (t : ℝ) (k : ℕ) : ℝ × ℝ :=
  (Real.cos (((k : ℝ) + 1) ^ 2 * t) / ((k : ℝ) + 1) ^ 2,
   Real.sin (((k : ℝ) + 1) ^ 2 * t) / ((k : ℝ) + 1) ^ 2)

/-- Explicit weak time derivative `v(t) ∈ h⁻¹ \ h¹` of `counterU`. -/
noncomputable def counterV (t : ℝ) (k : ℕ) : ℝ × ℝ :=
  (-Real.sin (((k : ℝ) + 1) ^ 2 * t),
    Real.cos (((k : ℝ) + 1) ^ 2 * t))

/-- Main theorem for MO 373166: (A) implies (B), duality pairing holds,
(B) is strictly weaker than (A) via the concrete `h¹ ↪ ℓ² ↪ h⁻¹` evolution
`(counterU, counterV)`, and the energy pairing vanishes identically. -/
theorem main :
    -- Part 1: Interpretation (A) implies Interpretation (B) under any
    -- continuous linear embedding `ι : V →L[ℝ] W`.
    (∀ {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
        (ι : V →L[ℝ] W) (T : ℝ) (u v : ℝ → V),
        IntervalIntegrable u MeasureTheory.volume 0 T →
        IntervalIntegrable v MeasureTheory.volume 0 T →
        isWeakTimeDeriv T u v →
        isWeakTimeDeriv T (fun t => ι (u t)) (fun t => ι (v t))) ∧
    -- Part 2: Weak time derivative in `W` implies scalar weak time derivative
    -- after pairing with every continuous linear functional `ℓ : W →L[ℝ] ℝ`.
    (∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
        (ℓ : W →L[ℝ] ℝ) (T : ℝ) (u v : ℝ → W),
        IntervalIntegrable u MeasureTheory.volume 0 T →
        IntervalIntegrable v MeasureTheory.volume 0 T →
        isWeakTimeDeriv T u v →
        isWeakTimeDeriv T (fun t => ℓ (u t)) (fun t => ℓ (v t))) ∧
    -- Part 3: Concrete separation (B) ⊬ (A) in `h¹ ↪ ℓ² ↪ h⁻¹`:
    -- `counterU(t) ∈ h¹` and `counterV(t) ∈ h⁻¹` with constant norms,
    -- weak derivative holds mode-by-mode and under every `h¹` pairing,
    -- yet `counterV(t) ∉ h¹` for every `t ∈ ℝ`.
    ((∀ t : ℝ, inH1 (counterU t) ∧
        (∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * ((counterU t k).1 ^ 2 + (counterU t k).2 ^ 2)) =
          ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) ∧
     (∀ t : ℝ, inHNeg1 (counterV t) ∧
        (∑' k : ℕ, ((counterV t k).1 ^ 2 + (counterV t k).2 ^ 2) / ((k : ℝ) + 1) ^ 2) =
          ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) ∧
     (∀ (T : ℝ) (k : ℕ),
        isWeakTimeDeriv T (fun t => (counterU t k).1) (fun t => (counterV t k).1) ∧
        isWeakTimeDeriv T (fun t => (counterU t k).2) (fun t => (counterV t k).2)) ∧
     (∀ (T : ℝ) (w : ℕ → ℝ × ℝ), inH1 w →
        isWeakTimeDeriv T (fun t => gelfandPair (counterU t) w)
          (fun t => gelfandPair (counterV t) w)) ∧
     (∀ t : ℝ, ¬ inH1 (counterV t))) ∧
    -- Part 4: Energy-pairing consistency for `(counterU, counterV)`.
    (∀ t : ℝ,
        (∑' k : ℕ, ((counterU t k).1 ^ 2 + (counterU t k).2 ^ 2)) =
          ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 4 ∧
        gelfandPair (counterV t) (counterU t) = 0) := by
  sorry

end OMA.S_mo_373166
