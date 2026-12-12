import Mathlib

/-!
# How does dependence among stick-breaking atoms change the prior?

Source: https://mathoverflow.net/questions/342969
Credit: @woud420

The question asks for the mathematical role of iid atoms, highlighting
conditionally iid atoms with a random common distribution. We answer that
part for every infinite exchangeable sequence, including all such mixtures.
No residual allocation assumption is made. The weights and the atoms are
sampled independently, represented by the two probability spaces Λ and Ω.

For each measurable A, the observable variance of P(A) has a sharp lower
bound, the iid value k p(1-p). Here k is the expected sum of squared weights
and p the common probability of A. The excess over this lower bound controls
the error in replacing any finite joint probability of the atoms by the
product of its marginals. In particular, equality for every A characterizes
iid. No existence theorem for directing measures is needed.

Exchangeability is stated on finite rectangles by replacing a single index
by any other unused index. Repeating this via fresh indices gives arbitrary
finite reindexings. The marginal is therefore common, so independence is
equivalent to iid here.
-/

namespace OMA.S_mo_342969
open MeasureTheory ProbabilityTheory

variable {Ω Λ E : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace E]

def rect (X : ℕ → Ω → E) (s : Finset ℕ) (A : ℕ → Set E) : Set Ω :=
  ⋂ i ∈ s, X i ⁻¹' A i

def Exchangeable (μ : Measure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ (s : Finset ℕ) (A : ℕ → Set E), (∀ i ∈ s, MeasurableSet (A i)) →
    ∀ (B : Set E), MeasurableSet B → ∀ i j : ℕ, i ∉ s → j ∉ s →
      μ.real ((X i ⁻¹' B) ∩ rect X s A) = μ.real ((X j ⁻¹' B) ∩ rect X s A)

noncomputable def marg (μ : Measure Ω) (X : ℕ → Ω → E) (A : Set E) : ℝ :=
  μ.real (X 0 ⁻¹' A)

noncomputable def hit (X : ℕ → Ω → E) (A : Set E) (i : ℕ) (ω : Ω) : ℝ :=
  (X i ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω

noncomputable def mass (X : ℕ → Ω → E) (w : ℕ → Λ → ℝ) (A : Set E) (l : Λ) (ω : Ω) : ℝ :=
  ∑' i, w i l * hit X A i ω

noncomputable def collision (ν : Measure Λ) (w : ℕ → Λ → ℝ) : ℝ :=
  ∫ l, (∑' i, (w i l) ^ 2) ∂ν

noncomputable def excess (μ : Measure Ω) (ν : Measure Λ) (X : ℕ → Ω → E)
    (w : ℕ → Λ → ℝ) (A : Set E) : ℝ :=
  (∫ l, ∫ ω, (mass X w A l ω - marg μ X A) ^ 2 ∂μ ∂ν) -
    collision ν w * (marg μ X A * (1 - marg μ X A))

theorem main :
    ∀ {Ω Λ E : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace E]
      (μ : Measure Ω) (ν : Measure Λ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (X : ℕ → Ω → E) (w : ℕ → Λ → ℝ),
      (∀ i, Measurable (X i)) → Exchangeable μ X →
      (∀ i, Measurable (w i)) →
      (∀ᵐ l ∂ν, (∀ i, 0 < w i l) ∧ HasSum (fun i => w i l) 1) →
      collision ν w < 1 ∧
      (∀ A : Set E, MeasurableSet A →
        (∫ l, ∫ ω, mass X w A l ω ∂μ ∂ν) = marg μ X A ∧
        0 ≤ excess μ ν X w A ∧
        excess μ ν X w A = (1 - collision ν w) *
          (μ.real ((X 0 ⁻¹' A) ∩ (X 1 ⁻¹' A)) - marg μ X A ^ 2)) ∧
      (∀ (s : Finset ℕ) (A : ℕ → Set E), (∀ i ∈ s, MeasurableSet (A i)) →
        |μ.real (rect X s A) - ∏ i ∈ s, marg μ X (A i)| ≤
          ∑ i ∈ s, Real.sqrt (excess μ ν X w (A i) / (1 - collision ν w))) ∧
      (iIndepFun X μ ↔ ∀ A : Set E, MeasurableSet A → excess μ ν X w A = 0) := by
  sorry

end OMA.S_mo_342969
