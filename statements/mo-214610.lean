import Mathlib

/-!
# Time-one map of a suspension flow over the full shift: a sufficient condition for non-ergodicity
Source: https://mathoverflow.net/questions/214610

The asker conjectures that the time-one map of the suspension flow (over the full shift, with a
Holder roof function f) is ergodic unless f is cohomologous to a rational constant.
We settle this guess in the negative, and give the correct kind of obstruction.

Setting: the full shift on k symbols is `ℕ → Fin k`, `shiftMap` is the left shift, the roof `f`
satisfies `1 ≤ f`, the suspension space is `{(a,t) : 0 ≤ t < f a}` with the measure
`(μ × Leb)` restricted to it (the asker's `μ_f`, up to the gluing of the top to the bottom,
which is a null set), and `timeOne f` is the time-one map of the suspension flow
(since `f ≥ 1`, flowing for time 1 crosses the roof at most once).

Part 1. If `f = g + u - u ∘ shift` with `g` integer valued and `u` measurable (so `f` is
cohomologous to an integer valued function), then the time-one map is NOT ergodic
(there is an invariant set that is neither null nor conull; `PreErgodic` fails),
for every probability measure μ on the shift space.
Part 2. Example: for `f a = 1 + a 0` on the shift on two symbols (a locally constant, hence
Holder, roof) f is not cohomologous to any constant c (not even by an arbitrary function u),
and yet the time-one map is not ergodic. So "ergodic unless cohomologous to a constant" fails;
the obstruction is cohomology to a lattice valued function (an eigenvalue `2 π k` of the flow).
-/

open MeasureTheory

namespace OMA.S_mo_214610

/-- The left shift on the full shift space. -/
def shiftMap {k : ℕ} (a : ℕ → Fin k) : ℕ → Fin k := fun n => a (n + 1)

/-- The time-one map of the suspension flow with roof `f` (for `f ≥ 1`). -/
noncomputable def timeOne {k : ℕ} (f : (ℕ → Fin k) → ℝ) (p : (ℕ → Fin k) × ℝ) :
    (ℕ → Fin k) × ℝ :=
  if p.2 + 1 < f p.1 then (p.1, p.2 + 1) else (shiftMap p.1, p.2 + 1 - f p.1)

/-- The suspension space `{(a,t) : 0 ≤ t < f a}`. -/
def suspSet {k : ℕ} (f : (ℕ → Fin k) → ℝ) : Set ((ℕ → Fin k) × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 < f p.1}

/-- The measure `μ_f = (μ × Leb)` restricted to the suspension space. -/
noncomputable def suspMeasure {k : ℕ} (μ : Measure (ℕ → Fin k)) (f : (ℕ → Fin k) → ℝ) :
    Measure ((ℕ → Fin k) × ℝ) :=
  (μ.prod volume).restrict (suspSet f)

theorem main :
    (∀ (k : ℕ) (μ : Measure (ℕ → Fin k)), IsProbabilityMeasure μ →
      ∀ f : (ℕ → Fin k) → ℝ, Measurable f → (∀ a, 1 ≤ f a) →
      ∀ (g : (ℕ → Fin k) → ℤ) (u : (ℕ → Fin k) → ℝ), Measurable u →
      (∀ a, f a = g a + u (shiftMap a) - u a) →
      ¬ PreErgodic (timeOne f) (suspMeasure μ f)) ∧
    (∀ (μ : Measure (ℕ → Fin 2)), IsProbabilityMeasure μ →
      (¬ ∃ (c : ℝ) (u : (ℕ → Fin 2) → ℝ),
        ∀ a, (1 + ((a 0 : ℕ) : ℝ)) = c + u (shiftMap a) - u a) ∧
      ¬ PreErgodic (timeOne fun a : ℕ → Fin 2 => 1 + ((a 0 : ℕ) : ℝ))
        (suspMeasure μ fun a : ℕ → Fin 2 => 1 + ((a 0 : ℕ) : ℝ))) := by
  sorry

end OMA.S_mo_214610
