import OMAStatements.S_mo_38992

-- Problem: Combinatorial identity involving the Coxeter numbers of root systems
-- Upstream: formal-conjectures statements/mo-38992.lean:0 (declaration OMA.S_mo_38992.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_38992

lemma fork_total (a : ℕ) : total (fork a) = 1 := by
  unfold fork total
  split_ifs with h
  · norm_num
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast
    rw [div_eq_one_iff_eq (by positivity)]
    ring

lemma total_append (l m : List (ℕ × ℕ)) : total (l ++ m) = total l + total m := by
  unfold total; simp

theorem OMA.solution : type_of% @OMA.S_mo_38992.main := by
  intro x hx
  cases x with
  | Binter a b =>
    simp only [parts, selectedLabel]
    rw [total_append, fork_total]
    unfold total
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hb : ((2 * (b + 1) : ℕ) : ℚ) ≠ 0 := by positivity
    rw [div_self hb]; norm_num
  | Bend a =>
    simp only [parts, selectedLabel]
    rw [fork_total]; norm_num
  | Cinter a b =>
    simp only [parts, selectedLabel, total]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast
    field_simp
    ring
  | Dinter a b =>
    simp only [parts, selectedLabel]
    rw [total_append, fork_total, fork_total]; norm_num
  | Ecentre t =>
    fin_cases t <;> simp [parts, selectedLabel, total, arms, centre, armLabels, List.range_succ, List.range_zero] <;> norm_num
  | Earm t a p =>
    fin_cases t <;> fin_cases a <;> fin_cases p <;>
      simp_all [eligible, parts, selectedLabel, total, arms, centre, armLabels, starH, List.range_succ, List.range_zero,
        List.insertionSort, List.orderedInsert] <;> norm_num
  | F p =>
    fin_cases p <;> simp [parts, selectedLabel, total] <;> norm_num
  | G p =>
    fin_cases p <;> simp [parts, selectedLabel, total] <;> norm_num
