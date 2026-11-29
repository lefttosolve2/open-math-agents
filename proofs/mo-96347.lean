import OMAStatements.S_mo_96347

open OMA.S_mo_96347

private theorem positiveWeights (p : ℝ) (hp : 0 < p) (hp' : p < 1) (n : ℕ) :
    ∀ x ∈ weights p n, 0 < x := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    intro x hx
    rw [weights] at hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact mul_pos (sub_pos.mpr hp') (ih y hy)
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact mul_pos hp (ih y hy)

private theorem massScale (c : ℝ) (xs : List ℝ) :
    (xs.map (c*·)).sum=c*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,mul_add]

private theorem entropyAppend (xs ys : List ℝ) :
    entropy (xs++ys)=entropy xs+entropy ys := by
  induction xs with
  | nil => simp [entropy]
  | cons x xs ih => simp [entropy,ih,add_assoc]

private theorem entropyScale (c : ℝ) (hc : 0 < c) (xs : List ℝ)
    (h : ∀ x ∈ xs, 0 < x) :
    entropy (xs.map (c*·)) = c*entropy xs-c*Real.log c*xs.sum := by
  induction xs with
  | nil => simp [entropy]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, 0 < y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons,entropy,List.sum_cons]
    rw [Real.log_mul hc.ne' hx.ne',ih hs]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_96347.main := by
  intro p hp hp' n
  induction n with
  | zero => simp [weights,entropy]
  | succ n ih =>
    rw [weights,List.sum_append,massScale,massScale,ih.1,entropyAppend,
      entropyScale (1-p) (sub_pos.mpr hp') _ (positiveWeights p hp hp' n),
      entropyScale p hp _ (positiveWeights p hp hp' n),ih.1,ih.2,Nat.cast_succ]
    constructor <;> ring