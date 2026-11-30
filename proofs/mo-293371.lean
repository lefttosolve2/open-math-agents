import OMAStatements.S_mo_293371
import Mathlib

-- `[√2, ∞)` is invariant: `√x ≥ √2` for `x ≥ 2`, and `x / (2 - x) ≥ √2` for `√2 ≤ x < 2`.
-- `x₁ = 2 + √5`.

namespace OMA.P293371

open OMA.S_mo_293371

theorem inv (y : ℝ) (hy : Real.sqrt 2 ≤ y) : Real.sqrt 2 ≤ f y := by
  unfold f
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hlt : Real.sqrt 2 < 2 := by nlinarith
  split_ifs with h
  · exact Real.sqrt_le_sqrt h
  · push Not at h
    have hpos : 0 < 2 - y := by linarith
    rw [le_div_iff₀ hpos]
    nlinarith

theorem x1 : x 1 = 2 + Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hlt : Real.sqrt 5 < 3 := by nlinarith
  simp only [x, Function.iterate_one, f]
  rw [if_neg (by linarith)]
  have hne : (2 - (1 + Real.sqrt 5) / 2) ≠ 0 := by linarith
  rw [div_eq_iff hne]
  nlinarith

theorem bound (n : ℕ) (hn : 1 ≤ n) : Real.sqrt 2 ≤ x n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [x1]
    have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.sqrt_nonneg 5]
  | succ n _ ih =>
    have : x (n + 1) = f (x n) := by
      simp only [x]; rw [Function.iterate_succ_apply']
    rw [this]
    exact inv _ ih

end OMA.P293371

open OMA.P293371 OMA.S_mo_293371 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  have hs : 0 < Real.sqrt 2 := by positivity
  refine ⟨bound, fun h => ?_, fun h => ?_⟩
  · linarith [bound 11 (by norm_num)]
  · have := (h.eventually (gt_mem_nhds hs))
    obtain ⟨N, hN⟩ := eventually_atTop.1 this
    have a := hN (N + 1) (by omega)
    have b := bound (N + 1) (by omega)
    linarith
