import OMAStatements.S_mo_293371
import Mathlib

/-!
# Proof for mo-293371: Invariant lower bound `[√2, ∞)` for the dynamical system

Starting from `x₀ = (1 + √5) / 2 < 2`, we evaluate `x₁ = f x₀ = 2 + √5 ≥ √2`.
Moreover `f` maps `[√2, ∞)` into itself: for `y ≥ 2`, `f y = √y ≥ √2`; for `√2 ≤ y < 2`,
`y - √2 * (2 - y) = (y - √2) * (1 + √2) + (2 - √2) > 0`, so `f y = y / (2 - y) ≥ √2`.
By induction, `√2 ≤ x n` for all `n ≥ 1`, immediately yielding `¬ x 11 < 0` and `¬ Tendsto x atTop (𝓝 0)`.
-/

namespace OMA.P_mo_293371

open Filter Topology OMA.S_mo_293371

private lemma sqrt2_lt_two : Real.sqrt 2 < 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

private lemma f_mem_Ici {y : ℝ} (hy : Real.sqrt 2 ≤ y) : Real.sqrt 2 ≤ f y := by
  unfold f
  split_ifs with h2
  · exact Real.sqrt_le_sqrt h2
  · have h2lt : y < 2 := not_le.mp h2
    have hden : 0 < 2 - y := by linarith
    rw [le_div_iff₀ hden]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hl2 : Real.sqrt 2 < 2 := sqrt2_lt_two
    nlinarith

private lemma sqrt2_le_x_one : Real.sqrt 2 ≤ x 1 := by
  have hx1 : x 1 = f ((1 + Real.sqrt 5) / 2) := rfl
  rw [hx1]
  unfold f
  have hs5_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_lt : Real.sqrt 5 < 3 := by nlinarith
  have hlt2 : (1 + Real.sqrt 5) / 2 < 2 := by linarith
  rw [if_neg (not_le.mpr hlt2)]
  have hden : 0 < 2 - (1 + Real.sqrt 5) / 2 := by linarith
  rw [le_div_iff₀ hden]
  have hs2 : Real.sqrt 2 < 2 := sqrt2_lt_two
  nlinarith

end OMA.P_mo_293371

/-- Complete proof of `OMA.S_mo_293371.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  open Filter Topology OMA.P_mo_293371 OMA.S_mo_293371 in
  have hge : ∀ n : ℕ, 1 ≤ n → Real.sqrt 2 ≤ x n := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    induction k with
    | zero => exact sqrt2_le_x_one
    | succ k ih =>
      have hk : Real.sqrt 2 ≤ x (k + 1) := ih (by omega)
      have hsucc : x (k + 1 + 1) = f (x (k + 1)) := by
        simp only [x, Function.iterate_succ_apply']
      rw [hsucc]
      exact f_mem_Ici hk
  refine ⟨hge, ?_, ?_⟩
  · have h11 := hge 11 (by omega)
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith
  · intro htend
    have hev1 : ∀ᶠ n in atTop, x n < 1 := htend.eventually (Iio_mem_nhds one_pos)
    have hev2 : ∀ᶠ n in atTop, 1 ≤ n := eventually_ge_atTop 1
    obtain ⟨n, hn1, hn2⟩ := (hev2.and hev1).exists
    have hge_n := hge n hn1
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
