import OMAStatements.S_arxiv_2410_07261

open OMA.S_arxiv_2410_07261

private theorem positive (n : ℕ) (r : ℚ) (hr : r ∈ resistances n) : 0 < r := by
  induction n generalizing r with
  | zero =>
    have h : r = 1 := by simpa [resistances] using hr
    rw [h]
    norm_num
  | succ n ih =>
    simp only [resistances, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · unfold series
      linarith [ih r hr]
    · unfold parallel
      have := ih r hr
      positivity

private theorem inv_sum (n : ℕ) (f : ℚ → ℚ) :
    ((resistances n).map (fun r => f r⁻¹)).sum = ((resistances n).map f).sum := by
  induction n generalizing f with
  | zero => simp [resistances]
  | succ n ih =>
    simp only [resistances, List.map_append, List.sum_append, List.map_map,
      Function.comp_def]
    have hs : (resistances n).map (fun r => f (series r)⁻¹) =
        (resistances n).map (fun r => f (parallel r⁻¹)) := by
      apply List.map_congr_left
      intro r hr
      congr 1
      have hp := positive n r hr
      have h₁ : r ≠ 0 := ne_of_gt hp
      have h₂ : r + 1 ≠ 0 := by positivity
      have h₃ : r⁻¹ + 1 ≠ 0 := by positivity
      unfold series parallel
      field_simp
      ring
    have hp : (resistances n).map (fun r => f (parallel r)⁻¹) =
        (resistances n).map (fun r => f (series r⁻¹)) := by
      apply List.map_congr_left
      intro r hr
      congr 1
      have h := positive n r hr
      have h₁ : r ≠ 0 := ne_of_gt h
      have h₂ : r + 1 ≠ 0 := by positivity
      unfold series parallel
      field_simp
      <;> ring
    rw [hs, hp, ih (fun r => f (parallel r)), ih (fun r => f (series r)), add_comm]

private theorem sum_add (l : List ℚ) (f g : ℚ → ℚ) :
    (l.map (fun r => f r + g r)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

private theorem parallel_sum (n : ℕ) :
    ((resistances n).map parallel).sum = (resistances n).length / (2 : ℚ) := by
  have h := inv_sum n parallel
  have h' : ((resistances n).map (fun r => parallel r + parallel r⁻¹)).sum =
      (resistances n).length := by
    have hm : (resistances n).map (fun r => parallel r + parallel r⁻¹) =
        (resistances n).map (fun _ => (1 : ℚ)) := by
      apply List.map_congr_left
      intro r hr
      have hp := positive n r hr
      have h₁ : r ≠ 0 := ne_of_gt hp
      have h₂ : r + 1 ≠ 0 := by positivity
      have h₃ : r⁻¹ + 1 ≠ 0 := by positivity
      unfold parallel
      field_simp
      <;> ring
    rw [hm]
    simp
  rw [sum_add, h] at h'
  linarith

private theorem series_sum (n : ℕ) :
    ((resistances n).map series).sum = (resistances n).sum + (resistances n).length := by
  unfold series
  rw [sum_add]
  simp

private theorem length_pos (n : ℕ) : 0 < (resistances n).length := by
  induction n with
  | zero => decide
  | succ n ih => simp [resistances]; omega

private theorem mean (n : ℕ) :
    (resistances n).sum / (resistances n).length = 3 / 2 - 1 / (2 : ℚ)^(n + 1) := by
  induction n with
  | zero => norm_num [resistances]
  | succ n ih =>
    have hn : (0 : ℚ) < (resistances n).length := by exact_mod_cast length_pos n
    have hr := (div_eq_iff (ne_of_gt hn)).mp ih
    simp only [resistances, List.sum_append, List.length_append, List.length_map, Nat.cast_add]
    rw [series_sum, parallel_sum, hr, pow_succ _ (n + 1)]
    field_simp
    <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_07261.main := by
  intro n
  have hn : (0 : ℚ) < (resistances n).length := by exact_mod_cast length_pos n
  have hm := mean n
  refine ⟨hm, ?_, ?_⟩
  · rw [series_sum, add_div, div_self (ne_of_gt hn), hm]
    ring
  · rw [parallel_sum]
    field_simp
