import Mathlib

/-!
# Lorentz duality on arbitrary measure spaces

The question asks whether the usual integral pairing identifies the continuous dual of real
$L^{p,q}$ with $L^{p',q'}$ when both indices are strictly between one and infinity, with
equivalence of norms. The measure space is arbitrary and the functions are taken modulo
almost-everywhere equality.

The extended-real Lorentz size is the distribution-function form of the usual rearrangement
quasinorm. Its finite part represents the Lorentz space, and the continuous dual is written as
real-linear functionals on that finite part bounded by the size. The forward pairing estimate
and the estimate for the unique representing function express the two bounds for equivalence of
norms. Integrability is explicit in the pairing.

Source [MathOverflow 326081](https://mathoverflow.net/questions/326081).
-/

namespace OMA.S_mo_326081

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X]

def lorentzSize (μ : Measure X) (p q : ℝ) (f : X →ₘ[μ] ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal p * (∫⁻ t in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p))) ^ (1 / q)

def MemLorentz (μ : Measure X) (p q : ℝ) (f : X →ₘ[μ] ℝ) : Prop :=
  lorentzSize μ p q f < ∞

def LinearOnLorentz (μ : Measure X) (p q : ℝ) (L : (X →ₘ[μ] ℝ) → ℝ) : Prop :=
  (∀ f g, MemLorentz μ p q f → MemLorentz μ p q g → L (f + g) = L f + L g) ∧
  ∀ (a : ℝ) f, MemLorentz μ p q f → L (a • f) = a * L f

def Represents (μ : Measure X) (p q : ℝ) (L : (X →ₘ[μ] ℝ) → ℝ)
    (g : X →ₘ[μ] ℝ) : Prop :=
  ∀ f, MemLorentz μ p q f →
    Integrable (fun x => f x * g x) μ ∧ L f = ∫ x, f x * g x ∂μ

theorem main :
    ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) (p q : ℝ),
      1 < p → 1 < q →
      let p' := p / (p - 1)
      let q' := q / (q - 1)
      ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
        (∀ f g, MemLorentz μ p q f → MemLorentz μ p' q' g →
          Integrable (fun x => f x * g x) μ ∧
          |∫ x, f x * g x ∂μ| ≤ C * (lorentzSize μ p q f).toReal *
            (lorentzSize μ p' q' g).toReal) ∧
        (∀ (L : (X →ₘ[μ] ℝ) → ℝ) (M : ℝ), LinearOnLorentz μ p q L → 0 ≤ M →
          (∀ f, MemLorentz μ p q f → |L f| ≤ M * (lorentzSize μ p q f).toReal) →
          ∃ g, MemLorentz μ p' q' g ∧ Represents μ p q L g ∧
            (∀ h, MemLorentz μ p' q' h → Represents μ p q L h → h = g) ∧
            (lorentzSize μ p' q' g).toReal ≤ D * M) := by
  sorry

end

end OMA.S_mo_326081
