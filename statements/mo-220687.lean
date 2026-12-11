import Mathlib

/-!
# "Nicely" strong measure zero sets (MO 220687)

Source: https://mathoverflow.net/questions/220687
Author: Noah Schweber (2015-10-12)

A set `X ⊆ ℝ` has strong measure zero if for every `f : ℕ → ℕ` there exists a sequence of
rational open intervals `I_n` covering `X` with width `2 ^ (-f n)`. Fixing any bijection `e`
between the set of rational open intervals and `ℕ`, a modulus for `X` is a function
`F : (ℕ → ℕ) → (ℕ → ℕ)` sending each `f` to a sequence of codes of rational open intervals
covering `X` whose `n`-th interval has width `2 ^ (-f n)`.

This statement formalizes both ZFC questions of MO 220687:
1. Primary question ("does continuous smz imply countability?"): for every bijection `e` and
   every `X ⊆ ℝ`, `X` has a continuous modulus (for the standard Baire product topology on
   `ℕ → ℕ`) if and only if `X` is countable. In particular, it is refutable in ZFC that there
   exists an uncountable strong measure zero set with a continuous modulus.
2. Converse ZFC question: assuming the Continuum Hypothesis (`Cardinal.mk ℝ = Cardinal.aleph 1`),
   for every bijection `e` there exists a strong measure zero set `X ⊆ ℝ` with no continuous
   modulus (constructed as a Luzin set).
-/

namespace OMA.S_mo_220687

/-- A rational open interval `(a, b)` with `a < b` in `ℚ`. -/
abbrev RatInterval : Type := { p : ℚ × ℚ // p.1 < p.2 }

/-- The real open interval `(a, b) ⊆ ℝ` associated to a rational open interval. -/
def RatInterval.toSet (I : RatInterval) : Set ℝ :=
  Set.Ioo (I.1.1 : ℝ) (I.1.2 : ℝ)

/-- The width `b - a` of a rational open interval `(a, b)`. -/
def RatInterval.width (I : RatInterval) : ℝ :=
  (I.1.2 : ℝ) - (I.1.1 : ℝ)

/-- `X ⊆ ℝ` has strong measure zero: for every `f : ℕ → ℕ`, there is a sequence of rational open
intervals `I_n` covering `X` with `width (I n) = 2 ^ (-f n)`. -/
def IsStrongMeasureZero (X : Set ℝ) : Prop :=
  ∀ f : ℕ → ℕ, ∃ I : ℕ → RatInterval,
    X ⊆ ⋃ n : ℕ, (I n).toSet ∧ ∀ n : ℕ, (I n).width = (2 : ℝ) ^ (-(f n : ℤ))

/-- Relative to a bijection `e : RatInterval ≃ ℕ`, `F : (ℕ → ℕ) → (ℕ → ℕ)` is a modulus for `X`
if `(f, F f) ∈ N_X` for every `f : ℕ → ℕ`. -/
def IsModulus (e : RatInterval ≃ ℕ) (X : Set ℝ) (F : (ℕ → ℕ) → (ℕ → ℕ)) : Prop :=
  ∀ f : ℕ → ℕ,
    X ⊆ ⋃ n : ℕ, (e.symm (F f n)).toSet ∧
    ∀ n : ℕ, (e.symm (F f n)).width = (2 : ℝ) ^ (-(f n : ℤ))

/-- `X ⊆ ℝ` has a continuous modulus (with respect to the standard Baire product topology on
`ℕ → ℕ`, induced by the discrete topology on `ℕ`). -/
def HasContinuousModulus (e : RatInterval ≃ ℕ) (X : Set ℝ) : Prop :=
  ∃ F : (ℕ → ℕ) → (ℕ → ℕ), Continuous F ∧ IsModulus e X F

/-- Complete resolution of both ZFC questions of MO 220687:
(1) Continuous strong measure zero characterizes countability in ZFC.
(2) Under CH, strong measure zero sets without a continuous modulus exist. -/
theorem main :
    (∀ (e : RatInterval ≃ ℕ) (X : Set ℝ), HasContinuousModulus e X ↔ X.Countable) ∧
    (Cardinal.mk ℝ = Cardinal.aleph 1 →
      ∀ e : RatInterval ≃ ℕ, ∃ X : Set ℝ, IsStrongMeasureZero X ∧ ¬ HasContinuousModulus e X) := by
  sorry

end OMA.S_mo_220687
