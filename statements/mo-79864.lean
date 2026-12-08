import Mathlib

/-!
# Regularity class of certain diffeomorphisms of the real line

Source: https://mathoverflow.net/questions/79864
Credit: @bufoproover

Let λ be Lebesgue measure on ℝ. A homeomorphism φ : ℝ → ℝ is compactly
supported if there is a real N > 0 such that φ(x) = x for every real x
with |x| > N.

Such a homeomorphism belongs to C^? if λ and the pullback φ^*λ are
mutually absolutely continuous and the kernel
`1 / (x - y) - sqrt(φ'(x) * φ'(y)) / (φ(x) - φ(y))`
belongs to L² for the product measure λ × λ on ℝ × ℝ.

The pullback is the pushforward by the inverse homeomorphism. Here φ'
denotes the Radon–Nikodym derivative of φ^*λ with respect to λ, taken
as a real-valued function by setting any infinite values to zero.
It agrees almost everywhere with the ordinary derivative when φ is smooth.
The kernel is set to zero on the diagonal x = y.

The source asks for a more concrete description of C^?, notes that
some C¹ homeomorphism does not belong to C^?, and asks whether C^? is
contained in C¹. The statement below is the affirmative inclusion:
every member of C^? is continuously differentiable as a function on ℝ,
with no differentiability requirement on its inverse.
-/

namespace OMA.S_mo_79864

open MeasureTheory

noncomputable def pullbackVolume (φ : ℝ ≃ₜ ℝ) : Measure ℝ :=
  Measure.map (φ.symm : ℝ → ℝ) volume

noncomputable def density (φ : ℝ ≃ₜ ℝ) (x : ℝ) : ℝ :=
  ((pullbackVolume φ).rnDeriv volume x).toReal

noncomputable def kernel (φ : ℝ ≃ₜ ℝ) (p : ℝ × ℝ) : ℝ := by
  classical
  exact
    if p.1 = p.2 then 0
    else
      1 / (p.1 - p.2) -
        Real.sqrt (density φ p.1 * density φ p.2) / (φ p.1 - φ p.2)

def IsCQuestion (φ : ℝ ≃ₜ ℝ) : Prop :=
  (∃ N : ℝ, 0 < N ∧ ∀ x : ℝ, N < |x| → φ x = x) ∧
    (pullbackVolume φ).AbsolutelyContinuous volume ∧
    (volume : Measure ℝ).AbsolutelyContinuous (pullbackVolume φ) ∧
    MemLp (kernel φ) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))

theorem main : ∀ φ : ℝ ≃ₜ ℝ, IsCQuestion φ → ContDiff ℝ 1 (φ : ℝ → ℝ) := by
  sorry

end OMA.S_mo_79864
