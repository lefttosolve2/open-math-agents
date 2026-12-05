import Mathlib

/-!
# Rigidity of Diophantine torus translations

Source: https://mathoverflow.net/questions/58546 (posed by Andrey Gogolev, 2011)
Listed on the desk as https://lefttosolve.com/p/mo-58546

The source asks: let `T_a : x ↦ x + a` be a Diophantine translation on the torus `𝕋^d`,
`d > 1`. Let `h` be a `C^1` diffeomorphism of `𝕋^d` such that `g = h ∘ T_a ∘ h⁻¹` is `C^∞`.
Is `h` then `C^∞`?

What is stated. `main` states the question as asked, in its universal reading: for every
`d > 1`, every Diophantine translation `T_a`, every `C^1` diffeomorphism `h` of `𝕋^d`, and every
`C^∞` map `g` equal to `h ∘ T_a ∘ h⁻¹`, the map `h` is `C^∞`. A proof answers the source's
question yes; a counterexample refutes this reading.

Conventions.
- The torus `𝕋^d` is `UnitAddTorus (Fin d)` = `Fin d → ℝ/ℤ` (Mathlib's `UnitAddTorus`).
  The projection from `ℝ^d` is `x ↦ (fun i => (x i : ℝ/ℤ))`.
- `a : Fin d → ℝ` is a lift of the translation vector; `T_a y = y + (fun i => (a i : ℝ/ℤ))`.
- Diophantine (standard definition, exponent-form): there are `C > 0` and `τ ≥ 0` with
  `C ≤ |⟨k, a⟩ - m| · ‖k‖^τ` for all `k ∈ ℤ^d \ {0}` and `m ∈ ℤ`, where `‖k‖` is the sup norm.
  This does not depend on the choice of lift of `a`.
- `C^k` for a map `φ` of the torus means it has a `C^k` lift: there is a `C^k` map
  `F : ℝ^d → ℝ^d` with `π ∘ F = φ ∘ π`. This is equivalent to the usual smoothness on the torus,
  since `π` is a covering map. A `C^1` diffeomorphism is an equivalence `h` whose map and inverse
  are both `C^1`.
- `C^∞` is `∞ : WithTop ℕ∞` (not analytic).
-/

open scoped ContDiff

namespace OMA.S_mo_58546

/-- The covering projection `π : ℝ^d → 𝕋^d`. -/
noncomputable def proj {d : ℕ} (x : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun i => QuotientAddGroup.mk (x i)

/-- A map `φ` of `𝕋^d` is `C^k` if it has a `C^k` lift `F : ℝ^d → ℝ^d` with `π ∘ F = φ ∘ π`. -/
def IsCTorusMap {d : ℕ} (k : WithTop ℕ∞) (φ : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) :
    Prop :=
  ∃ F : (Fin d → ℝ) → (Fin d → ℝ), ContDiff ℝ k F ∧ ∀ x : Fin d → ℝ, proj (F x) = φ (proj x)

/-- The vector `a ∈ ℝ^d` is Diophantine: there are `C > 0` and `τ ≥ 0` with
`C ≤ |∑ kᵢ aᵢ - m| · ‖k‖^τ` for all nonzero `k ∈ ℤ^d` and all `m ∈ ℤ`. -/
def IsDiophantine {d : ℕ} (a : Fin d → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ τ : ℝ, 0 ≤ τ ∧
    ∀ k : Fin d → ℤ, k ≠ 0 → ∀ m : ℤ,
      C ≤ |(∑ i, (k i : ℝ) * a i) - (m : ℝ)| * ‖k‖ ^ τ

/-- The translation `T_a(y) = y + a` of `𝕋^d` (with `a` given by a lift in `ℝ^d`). -/
noncomputable def translation {d : ℕ} (a : Fin d → ℝ) (y : UnitAddTorus (Fin d)) :
    UnitAddTorus (Fin d) :=
  y + proj a

/-- For every `d > 1`, every Diophantine translation `T_a` on `𝕋^d`, every `C^1`
diffeomorphism `h` of `𝕋^d` (with `C^1` inverse) and every `C^∞` map `g = h ∘ T_a ∘ h⁻¹`,
the map `h` is `C^∞`. -/
theorem main :
    ∀ (d : ℕ), 1 < d → ∀ a : Fin d → ℝ, IsDiophantine a →
      ∀ h : UnitAddTorus (Fin d) ≃ UnitAddTorus (Fin d),
        IsCTorusMap 1 h → IsCTorusMap 1 h.symm →
        ∀ g : UnitAddTorus (Fin d) → UnitAddTorus (Fin d),
          IsCTorusMap ∞ g →
          g = (fun x => h (translation a (h.symm x))) →
          IsCTorusMap ∞ h := by
  sorry

end OMA.S_mo_58546
