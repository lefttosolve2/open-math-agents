import OMAStatements.S_mo_314180
import Mathlib

/-!
A continuous f would have f (1 / (n + 1)) converging to f 0. The hypothesis with a = n + 1 and
b = 1 forces f (1 / (n + 1)) = sqrt ((n + 1) ^ 2 + 1), which is at least n, hence unbounded.
-/

theorem OMA.solution : type_of% @OMA.S_mo_314180.main := by
  rintro ⟨f, hf, h⟩
  have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Filter.Tendsto (fun n : ℕ => f (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (f 0)) :=
    (hf.tendsto 0).comp h0
  have h2 : ∀ n : ℕ, (n : ℝ) ≤ f (1 / ((n : ℝ) + 1)) := by
    intro n
    have h3 := h ((n : ℤ) + 1) 1 (by omega) isCoprime_one_right
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at h3
    rw [h3]
    apply Real.le_sqrt_of_sq_le
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  exact not_tendsto_atTop_of_tendsto_nhds h1
    (Filter.tendsto_atTop_mono h2 tendsto_natCast_atTop_atTop)
