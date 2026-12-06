import OMAStatements.S_mo_331760
import Mathlib

/-!
# Proof of mo-331760

Exhibits `P x = 2 * x` and `Q x = if 1 / 2 < x then 2 * x else 2 * x - 1`,
verifying all five circle-intersection, strict-inequality, infinitude, and
injectivity clauses on `(0, 1)`.
-/

open OMA.S_mo_331760

theorem OMA.solution : type_of% @OMA.S_mo_331760.main := by
  refine ⟨fun x => 2 * x, fun x => if (1 / 2 : ℝ) < x then 2 * x else 2 * x - 1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨by linarith [hx.1], by ring⟩
  · intro x hx
    have hgt : (1 / 2 : ℝ) < x := hx.1
    simp only [hgt, ↓reduceIte]
    exact ⟨by linarith, by ring, by nlinarith, trivial⟩
  · intro x hx
    have hnot : ¬ (1 / 2 : ℝ) < x := not_lt.mpr (le_of_lt hx.2)
    simp only [hnot, ↓reduceIte]
    exact ⟨by linarith [hx.2], by ring, by nlinarith [hx.2], by linarith⟩
  · exact Set.Ioo_infinite (by norm_num)
  · intro a ha b hb hab
    have hsq : (a - b) * (a + b) = 0 := by linarith
    rcases mul_eq_zero.mp hsq with h | h
    · exact sub_eq_zero.mp h
    · linarith [ha.1, hb.1]
