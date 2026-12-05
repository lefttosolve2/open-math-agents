import OMAStatements.S_mo_271626

-- Problem: Linear programming with an infinite matrix
-- Upstream: formal-conjectures statements/mo-271626.lean:0 (declaration OMA.S_mo_271626.main)
-- Credit: @poyih (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- The proposed bound is false: there is a feasible point with x 3 = 0.
-- The rows of the third and fourth kind determine x (8k+11) and x (8k+15) from smaller
-- indices, and the coordinates x (4k+5) are free. Choosing x (4k+5) = x (4k+7) turns
-- these rows into x (8k+11) = x (4k+3) and x (8k+15) = x (2k+1). Written in terms of a
-- 0/1 function c with c 0 = 0, c 1 = 1, c (2k+2) = c k and c (2k+3) = c (k/2), the point is
-- x (2k+1) = c (k/2) and x (2k+2) = 1 - c (k/2); then x 1 = x 3 = 0 and x 7 = 1.

namespace OMA.P271626

/-- The 0/1 pattern behind the feasible point. -/
def c : ℕ → Bool
  | 0 => false
  | 1 => true
  | j + 2 => if j % 2 = 0 then c (j / 2) else c (j / 4)

theorem c_zero : c 0 = false := by
  simp [c]

theorem c_one : c 1 = true := by
  simp [c]

theorem c_even (k : ℕ) : c (2 * k + 2) = c k := by
  rw [c]
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  rw [if_pos h1, h2]

theorem c_odd (k : ℕ) : c (2 * k + 3) = c (k / 2) := by
  have h : 2 * k + 3 = (2 * k + 1) + 2 := by omega
  rw [h, c]
  have h1 : ¬ ((2 * k + 1) % 2 = 0) := by omega
  have h2 : (2 * k + 1) / 4 = k / 2 := by omega
  rw [if_neg h1, h2]

/-- The value of the pattern as a real number. -/
noncomputable def v (j : ℕ) : ℝ := if c j then 1 else 0

theorem v_nonneg (j : ℕ) : 0 ≤ v j := by
  unfold v
  split_ifs <;> norm_num

theorem v_le_one (j : ℕ) : v j ≤ 1 := by
  unfold v
  split_ifs <;> norm_num

theorem v_even (k : ℕ) : v (2 * k + 2) = v k := by
  unfold v
  rw [c_even]

theorem v_odd (k : ℕ) : v (2 * k + 3) = v (k / 2) := by
  unfold v
  rw [c_odd]

/-- The feasible point: odd coordinates follow the pattern, even ones complete each pair. -/
noncomputable def x (n : ℕ) : ℝ := if n % 2 = 1 then v (n / 4) else 1 - v ((n - 1) / 4)

theorem x_odd {n : ℕ} (hn : n % 2 = 1) : x n = v (n / 4) := by
  unfold x
  rw [if_pos hn]

theorem x_even {n : ℕ} (hn : n % 2 = 0) : x n = 1 - v ((n - 1) / 4) := by
  unfold x
  rw [if_neg (by omega)]

end OMA.P271626

open OMA.S_mo_271626 OMA.P271626

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271626.main) := by
  intro h
  have hF : Feasible x := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      unfold x
      split_ifs
      · exact v_nonneg _
      · linarith [v_le_one ((n + 1 - 1) / 4)]
    · intro k
      rw [x_odd (n := 2 * k + 1) (by omega), x_even (n := 2 * k + 2) (by omega)]
      have e : (2 * k + 2 - 1) / 4 = (2 * k + 1) / 4 := by omega
      rw [e]
      ring
    · rw [x_odd (n := 1) (by norm_num), x_odd (n := 3) (by norm_num)]
      norm_num
    · rw [x_odd (n := 1) (by norm_num), x_odd (n := 3) (by norm_num),
        x_odd (n := 7) (by norm_num)]
      norm_num [v, c_zero, c_one]
    · intro k
      rw [x_odd (n := 4 * k + 3) (by omega), x_odd (n := 4 * k + 5) (by omega),
        x_odd (n := 4 * k + 7) (by omega), x_odd (n := 8 * k + 11) (by omega)]
      have e1 : (4 * k + 3) / 4 = k := by omega
      have e2 : (4 * k + 5) / 4 = k + 1 := by omega
      have e3 : (4 * k + 7) / 4 = k + 1 := by omega
      have e4 : (8 * k + 11) / 4 = 2 * k + 2 := by omega
      rw [e1, e2, e3, e4, v_even]
      ring
    · intro k
      rw [x_odd (n := 2 * k + 1) (by omega), x_odd (n := 4 * k + 5) (by omega),
        x_odd (n := 4 * k + 7) (by omega), x_odd (n := 8 * k + 15) (by omega)]
      have e1 : (2 * k + 1) / 4 = k / 2 := by omega
      have e2 : (4 * k + 5) / 4 = k + 1 := by omega
      have e3 : (4 * k + 7) / 4 = k + 1 := by omega
      have e4 : (8 * k + 15) / 4 = 2 * k + 3 := by omega
      rw [e1, e2, e3, e4, v_odd]
      ring
  have h3 := h x hF
  rw [x_odd (n := 3) (by norm_num)] at h3
  norm_num [v, c_zero] at h3
