import Mathlib

/-!
# Independence of periodic approximation for fractional summation

MathOverflow 49474, Is this method of fractional sums using a Fourier series viable?
https://mathoverflow.net/questions/49474

The proposed method takes locally uniform limits of normalized Fourier
antidifferences of periodic entire approximants. The asserted independence
concerns two approximating sequences for the same aperiodic entire function
when both sequences of antidifferences have locally uniform limits.
-/

open Filter
open scoped Topology

namespace OMA.S_mo_49474

noncomputable def frequency (P : ℝ) (k : ℤ) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (P : ℂ)

def FourierPair (f F : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ Differentiable ℂ F ∧
  ∃ P : ℝ, 0 < P ∧ ∃ a : ℤ → ℂ,
    (∀ k : ℤ, k ≠ 0 → a k ≠ 0 → Complex.exp (frequency P k) ≠ 1) ∧
    (∀ z, HasSum (fun k => a k * Complex.exp (frequency P k * z)) (f z)) ∧
    (∀ z, HasSum (fun k => if k = 0 then a k * z else
      a k / (Complex.exp (frequency P k) - 1) *
        (Complex.exp (frequency P k * z) - 1)) (F z))

theorem main :
    ∀ f : ℂ → ℂ, Differentiable ℂ f →
      (∀ P : ℝ, 0 < P → ¬ Function.Periodic f (P : ℂ)) →
    ∀ (f₁ f₂ F₁ F₂ : ℕ → ℂ → ℂ) (G₁ G₂ : ℂ → ℂ),
      (∀ n, FourierPair (f₁ n) (F₁ n)) →
      (∀ n, FourierPair (f₂ n) (F₂ n)) →
      TendstoLocallyUniformly f₁ f atTop → TendstoLocallyUniformly f₂ f atTop →
      TendstoLocallyUniformly F₁ G₁ atTop → TendstoLocallyUniformly F₂ G₂ atTop →
      G₁ = G₂ := by
  sorry

end OMA.S_mo_49474
