import OMAStatements.S_mo_96347
open OMA.S_mo_96347
private theorem sm (a : ℝ) (l : List ℝ) : (l.map (a*·)).sum = a*l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]
private theorem ea (l k : List ℝ) : entropy (l ++ k) = entropy l + entropy k := by
  induction l with
  | nil => simp [entropy]
  | cons x xs ih => simp [entropy, ih, add_assoc]
private theorem entropy_map_scale (a : ℝ) (ha : a ≠ 0) (l : List ℝ) : entropy (l.map (a*·)) = a*entropy l - a*Real.log a*l.sum := by
  induction l with
  | nil => simp [entropy]
  | cons x xs ih =>
    by_cases hx : x = 0
    · simp [hx, entropy, ih]
    · simp [entropy, ih, Real.log_mul ha hx]; ring
theorem OMA.solution : type_of% @OMA.S_mo_96347.main := by
  intro p hp hp' n
  induction n with
  | zero => simp [weights, entropy]
  | succ n ih =>
    have h : 1-p ≠ 0 := by linarith
    constructor
    · simp [weights, List.sum_append, sm, ih.1]
    · simp only [weights, ea, entropy_map_scale _ h, entropy_map_scale _ hp.ne', ih.1, ih.2, Nat.cast_succ]; ring
