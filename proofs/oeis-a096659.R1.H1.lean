import OMAReductions.R_oeis_a096659_R1

-- Step oeis-a096659.R1.H1: hypothesis H1 of reduction oeis-a096659.R1
-- Credit: @58trgrgy2s-oss
-- For 1 ≤ n ≤ 20, explicit C (3, 3, 5, 23, ..., 421) such that x^2 + (2n-1)x + C is prime for all x ≤ n; each value checked by norm_num.

theorem OMA.solution : OMA.R_oeis_a096659_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · refine ⟨3, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨3, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨5, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨23, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨31, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨47, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨59, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨13, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨29, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨17, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨37, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨23, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨47, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨73, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨251, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨281, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨313, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨347, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨383, fun x hx => ?_⟩
    interval_cases x <;> norm_num
  · refine ⟨421, fun x hx => ?_⟩
    interval_cases x <;> norm_num
