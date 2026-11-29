import OMAStatements.S_arxiv_2310_09184

open OMA.S_arxiv_2310_09184

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09184.main := by
  intro p hp0 hp1
  have hmap : ∀ (c : ℝ) (l : List ℝ), (l.map (c * ·)).sum = c * l.sum := fun c l => by
    induction l with | nil => simp | cons a t ih => simp [ih, mul_add]
  have hsum : ∀ T : Tree, (weights p T).sum = 1 := fun T => by
    induction T with | leaf => simp [weights] | fork l r ihl ihr => rw [weights, List.sum_append, hmap, hmap, ihl, ihr]; ring
  have hpos : ∀ T : Tree, ∀ x ∈ weights p T, 0 < x := fun T => by
    induction T with
    | leaf => intro x hx; rw [weights, List.mem_singleton] at hx; linarith
    | fork l r ihl ihr =>
      intro x hx; rw [weights, List.mem_append] at hx
      rcases hx with hx | hx
      · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact mul_pos hp0 (ihl y hy)
      · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact mul_pos (by linarith) (ihr y hy)
  have hnonneg : ∀ l : List ℝ, (∀ x ∈ l, 0 < x) → 0 ≤ l.sum := fun l => by
    induction l with | nil => intro _; simp | cons a t ih =>
      intro h; rw [List.sum_cons]; linarith [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
  have hlen : ∀ T : Tree, 1 ≤ (weights p T).length := fun T => by
    induction T with | leaf => exact le_rfl | fork l r ihl ihr => rw [weights, List.length_append, List.length_map, List.length_map]; omega
  have hsplit : ∀ {l₁ l₂ r₁ r₂ : List ℝ}, l₁ ++ r₁ = l₂ ++ r₂ → l₁.sum = l₂.sum →
      (∀ x ∈ l₁, 0 < x) → (∀ x ∈ l₂, 0 < x) → l₁ = l₂ ∧ r₁ = r₂ := by
    intro l₁; induction l₁ with
    | nil => intro l₂ r₁ r₂ happ hs _ h2; cases l₂ with
      | nil => exact ⟨rfl, happ⟩
      | cons b t₂ => rw [List.sum_nil, List.sum_cons] at hs; linarith [h2 b List.mem_cons_self, hnonneg t₂ fun x hx => h2 x (List.mem_cons_of_mem _ hx)]
    | cons a t₁ ih => intro l₂ r₁ r₂ happ hs h1 h2; cases l₂ with
      | nil => rw [List.sum_nil, List.sum_cons] at hs; linarith [h1 a List.mem_cons_self, hnonneg t₁ fun x hx => h1 x (List.mem_cons_of_mem _ hx)]
      | cons b t₂ =>
        simp only [List.cons_append, List.cons.injEq] at happ; rcases happ with ⟨rfl, ht⟩; rw [List.sum_cons, List.sum_cons] at hs
        rcases ih ht (by linarith) (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  intro T U; refine ⟨?_, fun h => by rw [h]⟩
  induction T generalizing U with
  | leaf => cases U with
    | leaf => intro _; rfl
    | fork l r => intro h; have hl := congrArg List.length h; rw [weights, weights, List.length_append, List.length_map, List.length_map] at hl; have := hlen l; have := hlen r; change 1 = _ at hl; omega
  | fork l₁ r₁ ihl ihr => cases U with
    | leaf => intro h; have hl := congrArg List.length h; rw [weights, weights, List.length_append, List.length_map, List.length_map] at hl; have := hlen l₁; have := hlen r₁; change _ = 1 at hl; omega
    | fork l₂ r₂ =>
      intro h; dsimp only [weights] at h
      have hs : ((weights p l₁).map (p * ·)).sum = ((weights p l₂).map (p * ·)).sum := by rw [hmap, hmap, hsum, hsum]
      have hp' : ∀ l, ∀ x ∈ (weights p l).map (p * ·), 0 < x := fun l x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact mul_pos hp0 (hpos l y hy)
      rcases hsplit h hs (hp' l₁) (hp' l₂) with ⟨hl, hr⟩
      rw [ihl l₂ ((List.map_injective_iff.mpr (mul_right_injective₀ (ne_of_gt hp0))) hl),
        ihr r₂ ((List.map_injective_iff.mpr (mul_right_injective₀ (ne_of_gt (by linarith)))) hr)]
