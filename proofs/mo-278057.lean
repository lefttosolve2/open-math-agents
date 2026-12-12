import OMAStatements.S_mo_278057
import Mathlib

-- Problem: Convergence of the rational Heron sequence to sqrt q
-- Upstream: statements/mo-278057.lean (declaration OMA.S_mo_278057.main)
-- Credit: @taka12167

open OMA.S_mo_278057 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_278057.main := by
  intro q hq
  set x : ℕ → ℝ := fun n => (heronSeq q n : ℝ) with hxdef
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hsucc : ∀ n, x (n + 1) = (x n + q / x n) / 2 := by
    intro n
    simp only [hxdef, heronSeq]
    push_cast
    ring
  have pos : ∀ n, 0 < x n := by
    intro n
    induction n with
    | zero => simp [hxdef, heronSeq]
    | succ n ih => rw [hsucc]; positivity
  set s := Real.sqrt (q : ℝ) with hsdef
  have hs : s ^ 2 = q := Real.sq_sqrt hq'.le
  have key : ∀ n, x (n + 1) - s = (x n - s) ^ 2 / (2 * x n) := by
    intro n
    have := pos n
    rw [hsucc]
    field_simp
    rw [← hs]
    ring
  have ge : ∀ n, s ≤ x (n + 1) := by
    intro n
    have h := key n
    have : 0 ≤ (x n - s) ^ 2 / (2 * x n) := by have := pos n; positivity
    linarith
  have half : ∀ n, x (n + 2) - s ≤ (x (n + 1) - s) / 2 := by
    intro n
    have h := key (n + 1)
    have hp := pos (n + 1)
    have hd := ge n
    rw [h, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hs, Real.sqrt_nonneg (q : ℝ)]
  have bound : ∀ n, x (n + 1) - s ≤ (x 1 - s) * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := half n
      rw [pow_succ]
      linarith
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hup : Tendsto (fun n : ℕ => s + (x 1 - s) * (1 / 2 : ℝ) ^ n) atTop (𝓝 s) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (x 1 - s)
    simpa using tendsto_const_nhds.add this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => ge n)
    (fun n => ?_)
  have := bound n
  show x (n + 1) ≤ _
  linarith
