import OMAStatements.S_arxiv_2410_07261

open OMA.S_arxiv_2410_07261

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_07261.main := by
  have ser (l : List ℚ) : (l.map series).sum = l.sum + l.length := by
    rw [show series = (· + 1) from rfl, List.sum_map_add]; simp
  have par {l : List ℚ} (hp : ∀ r ∈ l, 0 < r) (hr : l.map (·⁻¹) = l.reverse) :
      (l.map parallel).sum = (l.length : ℚ) / 2 := by
    have h : (l.map parallel).sum + (l.map (parallel ∘ (·⁻¹))).sum =
        (l.map fun _ => (1 : ℚ)).sum := by
      rw [← List.sum_map_add]
      congr 1; exact List.map_congr_left fun r h => by
        have := hp r h; simp [parallel]; field_simp <;> ring
    rw [← List.map_map, hr, List.map_reverse, List.sum_reverse] at h
    simp at h; linarith
  have all : ∀ n, (∀ r ∈ resistances n, 0 < r) ∧
      (resistances n).map (·⁻¹) = (resistances n).reverse ∧
      (resistances n).length = 2 ^ n ∧
      (resistances n).sum = 3 * 2 ^ n / 2 - 1 / 2 := by
    intro n; induction n with
    | zero => simp [resistances] <;> norm_num
    | succ n ih =>
      rcases ih with ⟨hp, hr, hl, hs⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [resistances, List.mem_append, List.mem_map, series, parallel]
        rintro x (⟨r, h, rfl⟩ | ⟨r, h, rfl⟩) <;> (have := hp r h; positivity)
      · simp only [resistances, List.map_append, List.reverse_append, ← List.map_reverse, ← hr,
          List.map_map]
        congr 1 <;> exact List.map_congr_left fun r h => by
          have := hp r h; simp [series, parallel]; field_simp <;> ring
      · simp [resistances, hl] <;> ring
      · rw [resistances, List.sum_append, ser, par hp hr, hs, hl]; push_cast; ring
  intro n
  rcases all n with ⟨hp, hr, hl, hs⟩
  rw [ser, par hp hr, hs, hl]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
