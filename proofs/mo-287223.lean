import OMAStatements.S_mo_287223
import Mathlib

/-!
One step preserves `[0, 1]`. Write `v = u p` and `Σ` for the sum of the four neighbours, all in
`[0, 1]`. The step value is `(1 - 4a) v + a Σ + b v (1 - v) ≥ 0`, since `1 - 4a ≥ b ≥ 0`. Also
`1 - (step) = (1 - v)(1 - 4a - b v) + a (4 - Σ) ≥ 0`, because `b v ≤ b ≤ 1 - 4a`. Induction on
the number of steps finishes the proof.
-/

open OMA.S_mo_287223 in
theorem OMA.solution : type_of% @OMA.S_mo_287223.main := by
  intro a b ha hb hab u hu n
  have key : ∀ v : ℤ × ℤ → ℝ, (∀ p, 0 ≤ v p ∧ v p ≤ 1) →
      ∀ p, 0 ≤ fkppStep a b v p ∧ fkppStep a b v p ≤ 1 := by
    intro v hv p
    obtain ⟨h0, h1⟩ := hv p
    obtain ⟨a0, a1⟩ := hv (p.1 + 1, p.2)
    obtain ⟨b0, b1⟩ := hv (p.1 - 1, p.2)
    obtain ⟨c0, c1⟩ := hv (p.1, p.2 + 1)
    obtain ⟨d0, d1⟩ := hv (p.1, p.2 - 1)
    have hbv : b * v p ≤ b := mul_le_of_le_one_right hb h1
    have hS0 : 0 ≤ v (p.1 + 1, p.2) + v (p.1 - 1, p.2) + v (p.1, p.2 + 1) + v (p.1, p.2 - 1) := by
      linarith
    have hS4 : v (p.1 + 1, p.2) + v (p.1 - 1, p.2) + v (p.1, p.2 + 1) + v (p.1, p.2 - 1) ≤ 4 := by
      linarith
    unfold fkppStep
    constructor
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 4 * a) h0, mul_nonneg ha hS0,
        mul_nonneg hb (mul_nonneg h0 (sub_nonneg.mpr h1))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℝ) ≤ 1 - 4 * a - b * v p),
        mul_nonneg ha (sub_nonneg.mpr hS4)]
  have hall : ∀ m : ℕ, ∀ p, 0 ≤ (fkppStep a b)^[m] u p ∧ (fkppStep a b)^[m] u p ≤ 1 := by
    intro m
    induction m with
    | zero => simpa using hu
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact key _ ih
  exact hall n
