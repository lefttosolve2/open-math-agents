import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3
import Mathlib

/-!
# Analytic-rank regime decomposition of the unit-slack Mordell-Weil upper bound

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3`
(`(Module.finrank ℤ E.Point : ℤ) ≤ a + 1` whenever `meromorphicOrderAt L 1 = a`) to four
mathematically distinct subproblems:

1. `H1` (Central holomorphy at `s = 1`): `L(E/K, s)` has no pole at `s = 1`, i.e., `0 ≤ a`.
2. `H2` (Analytic rank `0`, Kolyvagin/Kato regime): if `meromorphicOrderAt L 1 = (0 : ℤ)`, then
   `Module.finrank ℤ E.Point ≤ 1`.
3. `H3` (Analytic rank `1`, Gross-Zagier-Kolyvagin/YZZ regime): if `meromorphicOrderAt L 1 = (1 : ℤ)`,
   then `Module.finrank ℤ E.Point ≤ 2`.
4. `H4` (Higher analytic rank `2 ≤ a`): if `meromorphicOrderAt L 1 = a` with `2 ≤ a`, then
   `(Module.finrank ℤ E.Point : ℤ) ≤ a + 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R3

/-- Absence of a pole of `L(E/K, s)` at the central point `s = 1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → (0 : ℤ) ≤ a

/-- Weak upper bound in analytic rank `0` (Kolyvagin/Kato regime). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = ((0 : ℤ) : WithTop ℤ) →
    Module.finrank ℤ E.Point ≤ 1

/-- Weak upper bound in analytic rank `1` (Gross-Zagier-Kolyvagin/YZZ regime). -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = ((1 : ℤ) : WithTop ℤ) →
    Module.finrank ℤ E.Point ≤ 2

/-- Unit-slack Mordell-Weil upper bound in higher analytic rank `a ≥ 2`. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → (2 : ℤ) ≤ a →
      (Module.finrank ℤ E.Point : ℤ) ≤ a + 1

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3.H3 := by
  intro h1 h2 h3 h4 K _ _ _ E _ L hL a ha
  have hnonneg : (0 : ℤ) ≤ a := h1 K E L hL a ha
  by_cases ha0 : a = 0
  · have ha0' : meromorphicOrderAt L 1 = ((0 : ℤ) : WithTop ℤ) := by
      rw [ha, ha0]
    have hr : Module.finrank ℤ E.Point ≤ 1 := h2 K E L hL ha0'
    have hr' : (Module.finrank ℤ E.Point : ℤ) ≤ 1 := by exact_mod_cast hr
    omega
  · by_cases ha1 : a = 1
    · have ha1' : meromorphicOrderAt L 1 = ((1 : ℤ) : WithTop ℤ) := by
        rw [ha, ha1]
      have hr : Module.finrank ℤ E.Point ≤ 2 := h3 K E L hL ha1'
      have hr' : (Module.finrank ℤ E.Point : ℤ) ≤ 2 := by exact_mod_cast hr
      omega
    · have ha2 : (2 : ℤ) ≤ a := by omega
      exact h4 K E L hL a ha ha2

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R3
