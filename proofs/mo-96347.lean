import OMAStatements.S_mo_96347

open OMA.S_mo_96347


namespace OMA.S_mo_96347

lemma entropy_append (l₁ l₂ : List ℝ) :
    entropy (l₁ ++ l₂) = entropy l₁ + entropy l₂ := by
  induction l₁ with
  | nil => simp [entropy]
  | cons x xs ih => simp [entropy, ih, add_assoc]

lemma sum_map_mul (l : List ℝ) (c : ℝ) :
    (l.map (fun x => c * x)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

lemma entropy_map_mul (l : List ℝ) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x ∈ l, 0 < x) :
    entropy (l.map (fun x => c * x)) =
      -c * Real.log c * l.sum + c * entropy l := by
  induction l with
  | nil => simp [entropy]
  | cons x xs ih =>
      have hx : 0 < x := hpos x (by simp)
      have hxs : ∀ y ∈ xs, 0 < y := by
        intro y hy
        exact hpos y (by simp [hy])
      have ih' := ih hxs
      simp only [List.map_cons, entropy]
      rw [Real.log_mul hc.ne' hx.ne', ih']
      simp only [List.sum_cons]
      ring

lemma weights_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∀ n, ∀ x ∈ weights p n, 0 < x := by
  intro n
  induction n with
  | zero =>
      intro x hx
      simp [weights] at hx
      subst x
      norm_num
  | succ n ih =>
      intro x hx
      simp [weights] at hx
      rcases hx with hx | hx
      · rcases hx with ⟨y, hy, rfl⟩
        exact mul_pos (by linarith) (ih y hy)
      · rcases hx with ⟨y, hy, rfl⟩
        exact mul_pos hp (ih y hy)

end OMA.S_mo_96347

theorem OMA.solution : type_of% @OMA.S_mo_96347.main := by
  intro p hp hp' n
  induction n with
  | zero =>
      constructor
      · simp [weights]
      · simp [weights, entropy]
  | succ n ih =>
      have hpos := weights_pos hp hp' n
      constructor
      · simp [weights, List.sum_append, sum_map_mul, ih.1]
      · rw [weights, entropy_append,
          entropy_map_mul _ (1 - p) (by linarith) hpos,
          entropy_map_mul _ p hp hpos, ih.1, ih.2]
        push_cast
        ring
