import OMAStatements.S_mo_293357
import Mathlib

namespace OMA.P293357

open OMA.S_mo_293357

/-- Above every `x` there is a sum of two squares within `2c + 1`, where `c ^ 4 ≤ 4 x`. -/
theorem key (x : ℕ) : ∃ c u : ℕ, c ^ 4 ≤ 4 * x ∧ x < u ∧ u ≤ x + 2 * c + 1 ∧ IsSumTwoSq u := by
  set a := Nat.sqrt x with ha
  have ha1 : a * a ≤ x := Nat.sqrt_le x
  have ha2 : x < (a + 1) * (a + 1) := Nat.lt_succ_sqrt x
  set r := x - a * a with hr
  have hxr : x = a * a + r := by omega
  have hr2 : r ≤ 2 * a := by nlinarith
  set c := Nat.sqrt r with hc
  have hc1 : c * c ≤ r := Nat.sqrt_le r
  have hc2 : r < (c + 1) * (c + 1) := Nat.lt_succ_sqrt r
  refine ⟨c, a * a + (c + 1) * (c + 1), ?_, ?_, ?_, ⟨a, c + 1, by ring⟩⟩
  · have h1 : c * c * (c * c) ≤ r * r := Nat.mul_le_mul hc1 hc1
    have h2 : r * r ≤ 2 * a * (2 * a) := Nat.mul_le_mul hr2 hr2
    nlinarith
  · nlinarith
  · nlinarith

end OMA.P293357

open OMA.S_mo_293357 OMA.P293357 in
theorem OMA.solution : type_of% @OMA.S_mo_293357.main := by
  refine ⟨5, fun s s' hs _ _ hlt hcons => ?_⟩
  obtain ⟨c, u, hc4, hsu, hu, hsq⟩ := key s
  have hs'u : s' ≤ u := by
    by_contra h
    exact hcons u hsu (by omega) hsq
  have hgap : s' - s ≤ 2 * c + 1 := by omega
  have hgapR : ((s' - s : ℕ) : ℝ) ≤ 2 * (c : ℝ) + 1 := by exact_mod_cast hgap
  set y : ℝ := (s : ℝ) ^ ((1 : ℝ) / 4) with hy
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hy4 : y ^ 4 = s := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hs0]
    norm_num
  have hy1 : 1 ≤ y := Real.one_le_rpow (by exact_mod_cast hs) (by norm_num)
  have hc4R : (c : ℝ) ^ 4 ≤ 4 * s := by exact_mod_cast hc4
  have hcy : (c : ℝ) ≤ 3 / 2 * y := by
    by_contra h
    have h' := not_le.mp h
    have hp : (3 / 2 * y) ^ 4 < (c : ℝ) ^ 4 :=
      pow_lt_pow_left₀ h' (by positivity) (by norm_num)
    nlinarith
  linarith
