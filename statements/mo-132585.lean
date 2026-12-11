import Mathlib

/-!
# MO 132585: Existence of solutions to a reaction-diffusion problem

Source: https://mathoverflow.net/questions/132585

Consider the Cauchy problem for the 1D semilinear reaction-diffusion equation
`u_t - u_{xx} = f(u)` on `ℝ × (0, T]`, `u(x, 0) = u₀(x)` for all `x ∈ ℝ`,
where `u₀ : ℝ → ℝ` is bounded and continuous and `f : ℝ → ℝ` is bounded and
continuous, but not locally Hölder continuous of any degree. Does this Cauchy
problem always admit a local bounded classical solution `u : ℝ × [0, T] → ℝ`
(continuous on `ℝ × [0, T]`, with `u_t`, `u_x`, `u_{xx}` existing and
continuous on `ℝ × (0, T]`) for some `T > 0`?
-/

namespace OMA.S_mo_132585

/-- `g : ℝ → ℝ` is bounded on `ℝ`. -/
def IsBoundedFun (g : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x : ℝ, |g x| ≤ M

/-- `f : ℝ → ℝ` is locally Hölder continuous of degree `α` at `x`. -/
def IsLocallyHolderAt (f : ℝ → ℝ) (α x : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ y z : ℝ,
    |y - x| < δ → |z - x| < δ → |f y - f z| ≤ C * |y - z| ^ α

/-- `u : ℝ → ℝ → ℝ` (spatial variable first, time variable second) is a bounded
classical solution to `u_t - u_{xx} = f(u)` on `ℝ × (0, T]` with initial datum
`u(x, 0) = u₀(x)`. -/
def IsClassicalSolution (u₀ f : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∃ M : ℝ, ∀ x t : ℝ, t ∈ Set.Icc 0 T → |u x t| ≤ M) ∧
  ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T) ∧
  (∀ x : ℝ, u x 0 = u₀ x) ∧
  ∃ ut ux uxx : ℝ → ℝ → ℝ,
    ContinuousOn (fun p : ℝ × ℝ => ut p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 T) ∧
    ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 T) ∧
    ContinuousOn (fun p : ℝ × ℝ => uxx p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 T) ∧
    (∀ x t : ℝ, t ∈ Set.Ioc 0 T →
      HasDerivWithinAt (fun s => u x s) (ut x t) (Set.Ioc 0 T) t) ∧
    (∀ x t : ℝ, t ∈ Set.Ioc 0 T → HasDerivAt (fun y => u y t) (ux x t) x) ∧
    (∀ x t : ℝ, t ∈ Set.Ioc 0 T → HasDerivAt (fun y => ux y t) (uxx x t) x) ∧
    (∀ x t : ℝ, t ∈ Set.Ioc 0 T → ut x t - uxx x t = f (u x t))

/-- Local existence of bounded classical solutions for bounded continuous `u₀`
and bounded continuous `f` that is not locally Hölder continuous of any degree. -/
theorem main :
    ∀ u₀ f : ℝ → ℝ,
      Continuous u₀ → IsBoundedFun u₀ →
      Continuous f → IsBoundedFun f →
      (∀ x α : ℝ, 0 < α → ¬ IsLocallyHolderAt f α x) →
      ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution u₀ f T u := by
  sorry

end OMA.S_mo_132585
