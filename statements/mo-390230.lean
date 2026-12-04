import Mathlib

/-!
# Equality in Riesz rearrangement for a signed radial kernel

Source <https://mathoverflow.net/questions/390230>

The two outer functions are measurable and nonnegative, with finite measure
superlevel sets at each positive threshold. Each is positive on a set of
positive measure, since a zero function would give equality for every partner.
Their rearrangements are radially nonincreasing and have the same superlevel
measures at positive thresholds.

The middle kernel is a strictly decreasing real-valued function of positive
radius and may change sign. The same radial kernel is used in both integrals.
Its value at radius zero is arbitrary because the diagonal has product
Lebesgue measure zero in positive dimension. Both pair integrands are
absolutely integrable. The equality criterion uses one common translation and
identifies functions up to Lebesgue almost-everywhere equality.
-/

namespace OMA.S_mo_390230

open MeasureTheory

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

def Admissible {d : ℕ} (f : Space d → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ 0 < volume {x | 0 < f x} ∧
    ∀ a : ℝ, 0 < a → volume {x | a < f x} < ⊤

def IsRearrangement {d : ℕ} (f fStar : Space d → ℝ) : Prop :=
  Measurable fStar ∧ (∀ x, 0 ≤ fStar x) ∧
    (∃ profile : ℝ → ℝ, AntitoneOn profile (Set.Ioi 0) ∧
      ∀ x : Space d, x ≠ 0 → fStar x = profile ‖x‖) ∧
    ∀ a : ℝ, 0 < a → volume {x | a < f x} = volume {x | a < fStar x}

noncomputable def integrand {d : ℕ} (f k h : Space d → ℝ) :
    Space d × Space d → ℝ :=
  fun z => f z.1 * k (z.1 - z.2) * h z.2

theorem main :
    ∀ (d : ℕ) (f h fStar hStar : Space d → ℝ) (profile : ℝ → ℝ),
      Admissible f → Admissible h →
      IsRearrangement f fStar → IsRearrangement h hStar →
      Measurable profile → StrictAntiOn profile (Set.Ioi 0) →
      let μ : Measure (Space d × Space d) := volume.prod volume
      let k : Space d → ℝ := fun x => profile ‖x‖
      Integrable (integrand f k h) μ → Integrable (integrand fStar k hStar) μ →
      (((∫ z, integrand f k h z ∂μ) = (∫ z, integrand fStar k hStar z ∂μ)) ↔
        ∃ b : Space d,
          (f =ᵐ[volume] fun x => fStar (x - b)) ∧
          (h =ᵐ[volume] fun x => hStar (x - b))) := by
  sorry

end OMA.S_mo_390230
