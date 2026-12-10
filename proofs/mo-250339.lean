import OMAStatements.S_mo_250339
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  have hb0 : 0 < 1 / b := by positivity
  have hb1 : 1 / b < 1 := by rw [div_lt_one (by linarith)]; exact hb
  have hpos : ∀ i : ℕ, 0 < a ^ i * (1 / b) ^ (2 ^ i) := fun i => by positivity
  have h2 : Tendsto (fun i : ℕ => (2:ℕ) ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlim : Tendsto (fun i : ℕ => a * (1 / b) ^ (2 ^ i)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hb0.le hb1).comp h2
    simpa using this.const_mul a
  refine summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num)
    (Eventually.of_forall fun i => (hpos i).ne') ?_
  refine hlim.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (hpos (i+1)).le, Real.norm_of_nonneg (hpos i).le]
  have hne : (a ^ i * (1 / b) ^ (2 ^ i)) ≠ 0 := (hpos i).ne'
  rw [eq_div_iff hne]
  have : (2:ℕ) ^ (i+1) = 2 ^ i + 2 ^ i := by ring
  simp only [Function.comp, this, pow_add, pow_succ]
  ring
