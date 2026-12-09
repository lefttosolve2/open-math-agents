import Mathlib

/-!
# Which operations commute with fractional translation?

Source: https://mathoverflow.net/questions/398524

Formalization of MathOverflow 398524 on `l^2(Z, C)` (and real signals therein) for the
sinc-interpolated fractional translation operator `T_s`:
1. Existence, uniqueness, real-preservation, and integer-shift agreement of `T_s` for all `s : R`.
2. Complete characterization of the bounded linear commutant `{T_s}'` for every `s != 0` as
   fiberwise bounded measurable matrix multipliers over the level sets of
   `omega |-> exp(-i * s * omega)` on `(-pi, pi]` (period `2 * pi / |s|`, `ceil |s|` slices).
3. Sharp dichotomy at `|s| = 1`: for `0 < |s| <= 1`, `{T_s}'` equals the set of bounded Fourier
   multipliers (convolutions); for `|s| > 1`, there exists a real-preserving bounded linear
   operator commuting with `T_s` that is not a Fourier multiplier.
4. Simultaneous commutant across all `s : R` consists exclusively of Fourier multipliers.
5. For every non-integer `s`, the componentwise operations `v |-> (g (v i))_i` on real `l^2(Z)`
   signals commuting with `T_s` are precisely scalar multiplications `x |-> c * x`.
-/

namespace OMA.S_mo_398524

noncomputable section

open scoped Classical

/-- Normalized sinc filter kernel `phi(x) = sin(pi * x) / (pi * x)` with `phi(0) = 1`. -/
def sincFilter (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)

/-- A signal in `l^2(Z, C)` is real-valued when all imaginary parts vanish. -/
def RealSignal (v : lp (fun _ : ℤ => ℂ) 2) : Prop :=
  ∀ j : ℤ, (v j).im = 0

/-- An operator on `l^2(Z, C)` preserves real signals. -/
def PreservesRealSignals
    (A : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2) : Prop :=
  ∀ v : lp (fun _ : ℤ => ℂ) 2, RealSignal v → RealSignal (A v)

/-- `T` is the sinc-interpolated fractional translation by `s` on `l^2(Z, C)`:
`(T v)_i = sum_{j in Z} v_j * phi(i + s - j)`. -/
def IsFractionalTranslation (s : ℝ)
    (T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2) : Prop :=
  ∀ (v : lp (fun _ : ℤ => ℂ) 2) (i : ℤ),
    T v i = ∑' j : ℤ, v j * (sincFilter ((i : ℝ) + s - (j : ℝ)) : ℂ)

/-- Bounded Fourier multiplier (equivalently, bounded convolution operator) on `l^2(Z, C)`. -/
def IsFourierMultiplier
    (A : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2) : Prop :=
  ∃ m : AddCircle (2 * Real.pi) → ℂ,
    Measurable m ∧
    (∃ C : ℝ, ∀ θ : AddCircle (2 * Real.pi), ‖m θ‖ ≤ C) ∧
    ∀ v : lp (fun _ : ℤ => ℂ) 2,
      ∀ᵐ (θ : AddCircle (2 * Real.pi))
        ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨mul_pos two_pos Real.pi_pos⟩),
        (((@fourierBasis (2 * Real.pi) ⟨mul_pos two_pos Real.pi_pos⟩).repr.symm (A v) :
            AddCircle (2 * Real.pi) → ℂ) θ) =
          m θ * (((@fourierBasis (2 * Real.pi) ⟨mul_pos two_pos Real.pi_pos⟩).repr.symm v :
            AddCircle (2 * Real.pi) → ℂ) θ)

/-- Fiber period `2 * pi / |s|` of the frequency symbol `omega |-> exp(-i * s * omega)`. -/
def fiberPeriod (s : ℝ) : ℝ := 2 * Real.pi / |s|

/-- Number `ceil |s|` of period slices partitioning `(-pi, pi]`. -/
def fiberCount (s : ℝ) : ℕ := Nat.ceil |s|

/-- The `j`-th slice of `(-pi, pi]` under the period `2 * pi / |s|`. -/
def fiberInterval (s : ℝ) (j : Fin (fiberCount s)) : Set ℝ :=
  Set.Ioc (-Real.pi + (j : ℝ) * fiberPeriod s)
    (min Real.pi (-Real.pi + ((j : ℝ) + 1) * fiberPeriod s))

/-- Fiberwise bounded measurable matrix multiplier over the level sets of
`omega |-> exp(-i * s * omega)` on `(-pi, pi]`. -/
def IsFiberMultiplier (s : ℝ)
    (A : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2) : Prop :=
  ∃ H : Fin (fiberCount s) → Fin (fiberCount s) → ℝ → ℂ,
    (∀ j k, Measurable (H j k)) ∧
    (∃ C : ℝ, ∀ j k t, ‖H j k t‖ ≤ C) ∧
    ∀ v : lp (fun _ : ℤ => ℂ) 2,
      ∀ᵐ (ω : ℝ) ∂(MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
        (((@fourierBasis (2 * Real.pi) ⟨mul_pos two_pos Real.pi_pos⟩).repr.symm (A v) :
            AddCircle (2 * Real.pi) → ℂ) (ω : AddCircle (2 * Real.pi))) =
          ∑ j : Fin (fiberCount s),
            if ω ∈ fiberInterval s j then
              ∑ k : Fin (fiberCount s),
                if ω - (j : ℝ) * fiberPeriod s + (k : ℝ) * fiberPeriod s ≤ Real.pi then
                  H j k (ω - (j : ℝ) * fiberPeriod s) *
                    (((@fourierBasis (2 * Real.pi) ⟨mul_pos two_pos Real.pi_pos⟩).repr.symm v :
                        AddCircle (2 * Real.pi) → ℂ)
                      ((ω - (j : ℝ) * fiberPeriod s + (k : ℝ) * fiberPeriod s : ℝ) :
                        AddCircle (2 * Real.pi)))
                else 0
            else 0

/-- Componentwise operation `v |-> (g (v i))_i` on real `l^2(Z)` signals commuting with `T`. -/
def CommutesComponentwise
    (T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2) (g : ℝ → ℝ) : Prop :=
  (∀ v : lp (fun _ : ℤ => ℝ) 2, Memℓp (fun i : ℤ => g (v i)) 2) ∧
  (∀ (v gv : lp (fun _ : ℤ => ℂ) 2),
    RealSignal v → (∀ j : ℤ, gv j = (g (v j).re : ℂ)) →
    ∀ i : ℤ, (g (T v i).re : ℂ) = T gv i)

/-- Complete characterization of operations commuting with fractional translation `T_s`. -/
theorem main :
  (∀ s : ℝ,
    ∃! T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
      IsFractionalTranslation s T ∧
      PreservesRealSignals T ∧
      (∀ m : ℤ, s = (m : ℝ) → ∀ (v : lp (fun _ : ℤ => ℂ) 2) (i : ℤ), T v i = v (i + m))) ∧
  (∀ s : ℝ, s ≠ 0 →
    ∀ T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
      IsFractionalTranslation s T →
      ∀ A : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
        A.comp T = T.comp A ↔ IsFiberMultiplier s A) ∧
  (∀ s : ℝ, 0 < |s| → |s| ≤ 1 →
    ∀ T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
      IsFractionalTranslation s T →
      ∀ A : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
        A.comp T = T.comp A ↔ IsFourierMultiplier A) ∧
  (∀ s : ℝ, 1 < |s| →
    ∀ T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
      IsFractionalTranslation s T →
      ∃ A : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
        PreservesRealSignals A ∧ A.comp T = T.comp A ∧ ¬ IsFourierMultiplier A) ∧
  (∀ A : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
    (∀ (s : ℝ) (T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2),
      IsFractionalTranslation s T → A.comp T = T.comp A) ↔
    IsFourierMultiplier A) ∧
  (∀ s : ℝ, (∀ m : ℤ, s ≠ (m : ℝ)) →
    ∀ T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
      IsFractionalTranslation s T →
      ∀ g : ℝ → ℝ, CommutesComponentwise T g ↔ ∃ c : ℝ, ∀ x : ℝ, g x = c * x)
 := by
  sorry

end

end OMA.S_mo_398524
