import OMAStatements.S_mo_293371
import Mathlib

-- Credit: @Oceanswave

/-!
Lower bound `√2 ≤ xₙ` for `n ≥ 1` on the piecewise orbit `xₙ = f^[n]((1 + √5)/2)`
(`mo-293371`).

We verify directly that `x₁ = f((1 + √5)/2) ≥ √2` and that `[√2, ∞)` is forward-invariant
under `f` (for `y ≥ 2`, `√y ≥ √2`; for `√2 ≤ y < 2`, `y / (2 - y) ≥ √2` follows from
`(1 + √2)(y - √2) + (2 - √2) ≥ 0`). Induction gives `√2 ≤ xₙ` for all `n ≥ 1`, which
immediately rules out `x₁₁ < 0` and `Tendsto x atTop (𝓝 0)` via `ge_of_tendsto`.
-/

open OMA.S_mo_293371 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_le2 : Real.sqrt 2 ≤ 2 := by
    by_contra h
    push Not at h
    nlinarith
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsq5_lt3 : Real.sqrt 5 < 3 := by
    by_contra h
    push Not at h
    nlinarith
  have hsq5_gt2 : 2 < Real.sqrt 5 := by
    by_contra h
    push Not at h
    nlinarith
  have hx1 : Real.sqrt 2 ≤ x 1 := by
    have hx1_eq : x 1 = f ((1 + Real.sqrt 5) / 2) := by simp [x]
    rw [hx1_eq, f, if_neg (by linarith)]
    have hden : 0 < 2 - (1 + Real.sqrt 5) / 2 := by linarith
    rw [le_div_iff₀ hden]
    nlinarith
  have hf_inv : ∀ y : ℝ, Real.sqrt 2 ≤ y → Real.sqrt 2 ≤ f y := by
    intro y hy
    unfold f
    split_ifs with h2
    · exact Real.sqrt_le_sqrt h2
    · push Not at h2
      have hden : 0 < 2 - y := by linarith
      rw [le_div_iff₀ hden]
      have hprod : 0 ≤ (1 + Real.sqrt 2) * (y - Real.sqrt 2) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hy)
      nlinarith
  have hge : ∀ n : ℕ, 1 ≤ n → Real.sqrt 2 ≤ x n := by
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      clear hn
      induction k with
      | zero => exact hx1
      | succ k ih =>
        have hstep : x (k + 2) = f (x (k + 1)) := Function.iterate_succ_apply' f (k + 1) _
        rw [hstep]
        exact hf_inv _ ih
  refine ⟨hge, ?_, ?_⟩
  · have h11 : Real.sqrt 2 ≤ x 11 := hge 11 (by norm_num)
    linarith
  · intro htend
    have hev : ∀ᶠ n in atTop, Real.sqrt 2 ≤ x n :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn => hge n hn⟩
    have hle : Real.sqrt 2 ≤ 0 := ge_of_tendsto htend hev
    linarith
