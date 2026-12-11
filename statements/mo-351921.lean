import Mathlib

/-!
# Field-space representatives of the local-to-global block product

https://mathoverflow.net/questions/351921
David C. Brydges, Lectures on the Renormalisation Group, Section 2.5.
https://personal.math.ubc.ca/~db5d/Seminars/PCMILectures/lectures.pdf

An observable measurable with respect to the field on its block support has a measurable
representative on those field coordinates. The product therefore lifts from the probability
space to the full field space. Integrating over the fluctuation field leaves a measurable
function of the retained field. The field coordinate type admits both the summed field
and the pair of fields used in the enlarged sigma algebra of Lemma 2.9.
-/

open MeasureTheory

namespace OMA.S_mo_351921

theorem main :
    ∀ {Ω Λ B E : Type*} [Fintype Λ] [Fintype B] [MeasurableSpace E]
      (X : B → Finset Λ) (φ : Ω → Λ → E) (F : B → Ω → ℝ),
    (∀ b, Measurable[(inferInstance : MeasurableSpace (X b → E)).comap
        (fun ω (i : X b) => φ ω i)] (F b)) →
    ∃ (f : (b : B) → (X b → E) → ℝ) (G : (Λ → E) → ℝ),
      (∀ b, Measurable (f b)) ∧ Measurable G ∧
      (∀ b ω, F b ω = f b (fun i => φ ω i)) ∧
      (∀ η, G η = ∏ b, f b (fun i => η i)) ∧
      (∀ ω, (∏ b, F b ω) = G (φ ω)) ∧
      ∀ (μ : Measure (Λ → ℝ)) [SFinite μ]
        (assemble : (Λ → ℝ) × (Λ → ℝ) → Λ → E), Measurable assemble →
          Measurable (fun η => ∫ ζ, G (assemble (η, ζ)) ∂μ) := by
  sorry

end OMA.S_mo_351921
