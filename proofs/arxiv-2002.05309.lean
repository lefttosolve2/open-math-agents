import OMAStatements.S_arxiv_2002_05309
import Mathlib

/-!
Strong convexity at the midpoint of `u₁` and `x₀`, together with the minimality of `u₁` for
`f · y₁`, gives `μ / 4 * ‖u₁ - x₀‖ ^ 2 ≤ f x₀ y₁ - f u₁ y₁`. In the same way strong concavity at the
midpoint of `v₁` and `y₀` gives `lam / 4 * ‖v₁ - y₀‖ ^ 2 ≤ f x₁ v₁ - f x₁ y₀`. Finally
`f x₀ y₁ ≤ f x₀ v₀` and `f u₀ y₀ ≤ f x₁ y₀` by the two other best responses.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_05309.main := by
  intro E F _ _ _ _ X Y f μ lam _ _ hconv hconc xs x₀ x₁ u₀ u₁ ys y₀ y₁ v₀ v₁ _ _ hx₀ hx₁ hy₀ hy₁
    _ hu₁ _ hv₁ _ _ hmin₀ hmin₁ hmax₀ hmax₁
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  obtain ⟨cx, sx⟩ : UniformConvexOn X (fun r => μ / (2 : ℝ) * r ^ 2) (fun x => f x y₁) :=
    hconv y₁ hy₁
  obtain ⟨cy, sy⟩ : UniformConcaveOn Y (fun r => lam / (2 : ℝ) * r ^ 2) (f x₁) := hconc x₁ hx₁
  have a1 := sx hu₁ hx₀ hh hh h1
  have a2 := hmin₁ _ (cx hu₁ hx₀ hh hh h1)
  have b1 := sy hv₁ hy₀ hh hh h1
  have b2 := hmax₁ _ (cy hv₁ hy₀ hh hh h1)
  have c1 := hmax₀ y₁ hy₁
  have c2 := hmin₀ x₁ hx₁
  simp only [smul_eq_mul] at a1 b1
  linarith
