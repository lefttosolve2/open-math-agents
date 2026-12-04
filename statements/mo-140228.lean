import Mathlib
/-! # Rational interpolation: Error bounds for coefficients
https://mathoverflow.net/questions/140228
-/
namespace OMA.S_mo_140228

noncomputable def rat (a b x : ℝ) := a / (1+b*x)

/-- Already for type (0,1), arbitrarily small uniform errors can force a unit
coefficient error, at every choice of distinct sites. Even exact function data
do not distinguish the two indicated integer coefficient pairs. -/
theorem main : (∀ δ : ℝ, 0 < δ → ∃ g : ℝ → ℝ,
  (∀ x ∈ Set.Icc (0:ℝ) 1, |g x - rat 0 0 x| < δ) ∧
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1, u ≠ v →
  (∃ a b, (∀ x ∈ Set.Icc (0:ℝ) 1, 1+b*x ≠ 0) ∧ rat a b u = g u ∧ rat a b v = g v) ∧
  (∀ a b, 1+b*u ≠ 0 → 1+b*v ≠ 0 → rat a b u = g u → rat a b v = g v → |b-0| = 1)) ∧
  (∀ x ∈ Set.Icc (0:ℝ) 1, rat 0 0 x = rat 0 1 x ∧ 1+(1:ℝ)*x ≠ 0) := by sorry
end OMA.S_mo_140228
