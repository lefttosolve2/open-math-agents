import OMAStatements.S_mo_96347

theorem OMA.solution : type_of% @OMA.S_mo_96347.main := by
  intro p hp hp'
  have h1p : 0 < 1 - p := by linarith
  have hent_append : ∀ l₁ l₂ : List ℝ,
      OMA.S_mo_96347.entropy (l₁ ++ l₂) = OMA.S_mo_96347.entropy l₁ + OMA.S_mo_96347.entropy l₂ := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [OMA.S_mo_96347.entropy]
    | cons x xs ih =>
      simp only [List.cons_append, OMA.S_mo_96347.entropy, ih]
      ring
  have hent_map : ∀ (c : ℝ), 0 < c → ∀ l : List ℝ, (∀ x ∈ l, 0 < x) →
      OMA.S_mo_96347.entropy (l.map (c * ·)) =
        c * OMA.S_mo_96347.entropy l - c * Real.log c * l.sum := by
    intro c hc l hl
    induction l with
    | nil => simp [OMA.S_mo_96347.entropy]
    | cons x xs ih =>
      have hx : 0 < x := hl x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hl y (List.mem_cons_of_mem x hy)
      simp only [List.map_cons, OMA.S_mo_96347.entropy, List.sum_cons, ih hxs,
        Real.log_mul hc.ne' hx.ne']
      ring
  have hsum_map : ∀ (c : ℝ) (l : List ℝ), (l.map (c * ·)).sum = c * l.sum := by
    intro c l
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih]; ring
  have hpos : ∀ n : ℕ, ∀ x ∈ OMA.S_mo_96347.weights p n, 0 < x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simp only [OMA.S_mo_96347.weights, List.mem_singleton] at hx
      linarith
    | succ n ih =>
      intro x hx
      simp only [OMA.S_mo_96347.weights, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact mul_pos h1p (ih y hy)
      · exact mul_pos hp (ih y hy)
  intro n
  induction n with
  | zero =>
    simp [OMA.S_mo_96347.weights, OMA.S_mo_96347.entropy]
  | succ n ih =>
    obtain ⟨hsum, hent⟩ := ih
    constructor
    · simp only [OMA.S_mo_96347.weights, List.sum_append, hsum_map, hsum]
      ring
    · simp only [OMA.S_mo_96347.weights, hent_append, hent_map (1 - p) h1p _ (hpos n),
        hent_map p hp _ (hpos n), hsum, hent]
      push_cast
      ring
