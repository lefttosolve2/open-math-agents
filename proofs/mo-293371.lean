import OMAStatements.S_mo_293371
import Mathlib

open OMA.S_mo_293371 Filter Topology

theorem OMA.inv293371 (t : ℝ) (ht : Real.sqrt 2 ≤ t) : Real.sqrt 2 ≤ f t := by
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold f
  split_ifs with h
  · exact Real.sqrt_le_sqrt h
  · have h2 : t < 2 := not_le.1 h
    rw [le_div_iff₀ (by linarith)]
    nlinarith

theorem OMA.all293371 : ∀ n : ℕ, Real.sqrt 2 ≤ x n := by
  intro n
  induction n with
  | zero =>
    show Real.sqrt 2 ≤ (1 + Real.sqrt 5) / 2
    have h5 : (2 : ℝ) ≤ Real.sqrt 5 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  | succ n ih =>
    have e : x (n + 1) = f (x n) := Function.iterate_succ_apply' f n _
    rw [e]
    exact OMA.inv293371 _ ih

theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  have hs1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨fun n _ => OMA.all293371 n, ?_, ?_⟩
  · have := OMA.all293371 11
    intro h
    linarith
  · intro h
    have hev := (tendsto_order.1 h).2 1 one_pos
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    have h1 := hN N le_rfl
    have h2 := OMA.all293371 N
    linarith
