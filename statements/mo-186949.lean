import Mathlib

/-!
# Skorokhod-type asymmetric distance vanishes only on equal functions

Source: https://mathoverflow.net/questions/186949
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question: Omega = D([0,1], R) is the set of cadlag functions on [0,1] and Lambda is the set of
non-decreasing continuous onto maps [0,1] -> [0,1]. Put
rho(x, x') = inf over lambda in Lambda of max(||x o lambda - x'||, ||lambda - I||)
(sup norms). The question asks: does rho(x, x') = 0 imply x = x' ?
`main` formalises exactly this sentence for all cadlag x, x'.

Conventions: the interval is `unitInterval`. Cadlag means right-continuous at every point
(`ContinuousWithinAt x (Ici t) t`) and having a left limit at every t different from 0.
The sup norms are taken as suprema in `ENNReal` using `edist`, and the infimum is over the
subtype of such lambda. The answer (via a Math.SE argument) says the implication is true.
-/

namespace OMA.S_mo_186949

open Filter Topology

/-- Cadlag real function on the unit interval. -/
def IsCadlag (x : unitInterval → ℝ) : Prop :=
  (∀ t : unitInterval, ContinuousWithinAt x (Set.Ici t) t) ∧
  (∀ t : unitInterval, t ≠ 0 → ∃ L : ℝ, Tendsto x (𝓝[<] t) (𝓝 L))

/-- The time changes: non-decreasing continuous onto maps of the unit interval. -/
def IsTimeChange (l : unitInterval → unitInterval) : Prop :=
  Monotone l ∧ Continuous l ∧ Function.Surjective l

/-- The asymmetric Skorokhod-type quantity rho. -/
noncomputable def rho (x x' : unitInterval → ℝ) : ENNReal :=
  ⨅ l : {l : unitInterval → unitInterval // IsTimeChange l},
    ⨆ t : unitInterval, max (edist (x (l.1 t)) (x' t)) (edist (l.1 t) t)

theorem main : ∀ x x' : unitInterval → ℝ, IsCadlag x → IsCadlag x' → rho x x' = 0 → x = x' := by sorry

end OMA.S_mo_186949
