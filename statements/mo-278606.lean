import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Fin

/-!
Source: https://mathoverflow.net/questions/278606
Exact-existence interpretation of the proposed modification: a smooth
square-conformal torus of revolution with a two-sheeted branched conformal
map to the sphere respecting all planes through the x-axis.
No numerical meaning is assigned to "slightly different".
-/
open scoped ContDiff

namespace OMA.S_mo_278606

abbrev V := Fin 3 → ℝ
abbrev P := ℝ × ℝ

noncomputable def period : ℝ := 2 * Real.pi

def Cell : Set P := Set.Ico 0 period ×ˢ Set.Ico 0 period

def sqNorm (x : V) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

def dot (x y : V) : ℝ := x 0*y 0 + x 1*y 1 + x 2*y 2

def sphere : Set V := {x | sqNorm x = 1}

noncomputable def rev (r z : ℝ → ℝ) (p : P) : V :=
  fun i => if i = 0 then r p.1 * Real.cos p.2
           else if i = 1 then r p.1 * Real.sin p.2 else z p.1

def GeneratingCurve (r z : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ z ∧
  Function.Periodic r period ∧ Function.Periodic z period ∧
  Set.InjOn (fun u => (r u, z u)) (Set.Ico 0 period) ∧
  (∀ u, 0 < r u) ∧
  (∀ u, (deriv r u)^2 + (deriv z u)^2 = (r u)^2) ∧
  z 0 = 0 ∧ ∀ u, r u ≤ r 0

noncomputable def dU (f : P → V) (p : P) : V :=
  fun i => deriv (fun u => f (u, p.2) i) p.1

noncomputable def dV (f : P → V) (p : P) : V :=
  fun i => deriv (fun v => f (p.1, v) i) p.2

def branch (f : P → V) : Set P := {p ∈ Cell | sqNorm (dU f p) = 0}

def Cover (f : P → V) : Prop :=
  (∀ i, ContDiff ℝ ∞ (fun p => f p i)) ∧
  (∀ u v, f (u + period, v) = f (u, v) ∧ f (u, v + period) = f (u, v)) ∧
  (∀ p, f p ∈ sphere ∧ sqNorm (dU f p) = sqNorm (dV f p) ∧ dot (dU f p) (dV f p) = 0) ∧
  (branch f).ncard = 4 ∧
  (∀ w ∈ sphere, let S := {p ∈ Cell | f p = w}
    S.Finite ∧ (w ∈ f '' branch f → S.ncard = 1) ∧
      (w ∉ f '' branch f → S.ncard = 2)) ∧
  f (0, 0) 0 = 1 ∧ f (0, Real.pi) 0 = -1

def PreservesSections (f : P → V) (r z : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
    f '' {p ∈ Cell | a * rev r z p 1 + b * rev r z p 2 = 0} =
      {w ∈ sphere | a*w 1 + b*w 2 = 0}

theorem main :
    ∃ (r z : ℝ → ℝ) (f : P → V), GeneratingCurve r z ∧ Cover f ∧ PreservesSections f r z := by
  sorry

end OMA.S_mo_278606
