import Mathlib

/-!
# Is -13/36 the minimum of E[f(a,b,c)f(b,c,d) + f(a,b,c)f(c,d,e)] over symmetric sign functions?

Source: https://mathoverflow.net/questions/413150
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question takes `f : [0,1]^3 → {+1, -1}` with `f(x,y,z) = f(z,y,x)` and the expectation
`E[f(a,b,c) f(b,c,d) + f(a,b,c) f(c,d,e)]` over independent uniform `a,b,c,d,e ∈ [0,1]`. The
asker is "quite sure the optimal value is -4/9 + 1/12 = -13/36" and asks how to prove that this is
optimal among all such `f`. `main` is exactly that claim: the set of attainable values (over
measurable `f`) has least element `-13/36`.

Conventions.
* `f` is a function `ℝ → ℝ → ℝ → ℝ`; only its values on `[0,1]^3` matter. The sign and symmetry
  conditions are required on `[0,1]^3`, and `f` is jointly (Borel) measurable.
* The expectation over five independent uniform variables is written as the iterated integral
  over `[0,1]` (Lebesgue measure), which for bounded measurable integrands equals the joint
  expectation by Fubini.

The answer gives a step function with value `-47/128 < -13/36`, so the claim is false.
-/

namespace OMA.S_mo_413150

/-- The expectation `E[f(a,b,c) f(b,c,d) + f(a,b,c) f(c,d,e)]` for iid uniform `a,...,e` on
`[0,1]`, as an iterated integral. -/
noncomputable def E (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ a in Set.Icc (0:ℝ) 1, ∫ b in Set.Icc (0:ℝ) 1, ∫ c in Set.Icc (0:ℝ) 1,
    ∫ d in Set.Icc (0:ℝ) 1, ∫ e in Set.Icc (0:ℝ) 1,
      (f a b c * f b c d + f a b c * f c d e)

/-- `f` is measurable, takes values `±1` on the cube, and satisfies `f x y z = f z y x` there. -/
def Admissible (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) ∧
  (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1,
    f x y z = 1 ∨ f x y z = -1) ∧
  (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1, f x y z = f z y x)

theorem main : IsLeast {v : ℝ | ∃ f, Admissible f ∧ v = E f} (-13/36) := by sorry

end OMA.S_mo_413150
