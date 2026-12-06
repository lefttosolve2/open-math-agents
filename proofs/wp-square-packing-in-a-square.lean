import OMAStatements.S_wp_square_packing_in_a_square

theorem OMA.solution : type_of% @OMA.S_wp_square_packing_in_a_square.main := by
  intro a
  constructor
  · rintro ⟨p, hbox, hsep⟩
    by_contra hlt
    push Not at hlt
    let cell : Fin 12 → Fin 3 × Fin 3 := fun i =>
      (⟨min 2 ⌊(p i).1⌋₊, by omega⟩, ⟨min 2 ⌊(p i).2⌋₊, by omega⟩)
    have hcard : Fintype.card (Fin 3 × Fin 3) < Fintype.card (Fin 12) := by decide
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard
    have h1_lt : (p i).1 < 3 := by linarith [(hbox i).2.1]
    have h2_lt : (p i).2 < 3 := by linarith [(hbox i).2.2.2]
    have h3_lt : (p j).1 < 3 := by linarith [(hbox j).2.1]
    have h4_lt : (p j).2 < 3 := by linarith [(hbox j).2.2.2]
    have hf1 : ⌊(p i).1⌋₊ ≤ 2 := Nat.lt_succ_iff.mp (Nat.floor_lt (hbox i).1 |>.mpr (by norm_num; exact h1_lt))
    have hf2 : ⌊(p i).2⌋₊ ≤ 2 := Nat.lt_succ_iff.mp (Nat.floor_lt (hbox i).2.2.1 |>.mpr (by norm_num; exact h2_lt))
    have hf3 : ⌊(p j).1⌋₊ ≤ 2 := Nat.lt_succ_iff.mp (Nat.floor_lt (hbox j).1 |>.mpr (by norm_num; exact h3_lt))
    have hf4 : ⌊(p j).2⌋₊ ≤ 2 := Nat.lt_succ_iff.mp (Nat.floor_lt (hbox j).2.2.1 |>.mpr (by norm_num; exact h4_lt))
    have hfx : ⌊(p i).1⌋₊ = ⌊(p j).1⌋₊ := by
      have := congr_arg (fun z => z.1.val) heq
      simp only [cell, min_eq_right hf1, min_eq_right hf3] at this
      exact this
    have hfy : ⌊(p i).2⌋₊ = ⌊(p j).2⌋₊ := by
      have := congr_arg (fun z => z.2.val) heq
      simp only [cell, min_eq_right hf2, min_eq_right hf4] at this
      exact this
    have hdx : |(p i).1 - (p j).1| < 1 := by
      have hi1 : (⌊(p i).1⌋₊ : ℝ) ≤ (p i).1 := Nat.floor_le (hbox i).1
      have hi2 : (p i).1 < (⌊(p i).1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj1 : (⌊(p j).1⌋₊ : ℝ) ≤ (p j).1 := Nat.floor_le (hbox j).1
      have hj2 : (p j).1 < (⌊(p j).1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [← hfx] at hj1 hj2
      rw [abs_lt]; constructor <;> linarith
    have hdy : |(p i).2 - (p j).2| < 1 := by
      have hi1 : (⌊(p i).2⌋₊ : ℝ) ≤ (p i).2 := Nat.floor_le (hbox i).2.2.1
      have hi2 : (p i).2 < (⌊(p i).2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj1 : (⌊(p j).2⌋₊ : ℝ) ≤ (p j).2 := Nat.floor_le (hbox j).2.2.1
      have hj2 : (p j).2 < (⌊(p j).2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [← hfy] at hj1 hj2
      rw [abs_lt]; constructor <;> linarith
    rcases hsep i j hij with h | h <;> linarith
  · intro ha
    refine ⟨fun i => (((i.val % 4 : ℕ) : ℝ), ((i.val / 4 : ℕ) : ℝ)), ?_, ?_⟩
    · intro i
      have h1 : i.val % 4 ≤ 3 := by omega
      have h2 : i.val / 4 ≤ 2 := by omega
      have h1R : ((i.val % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast h1
      have h2R : ((i.val / 4 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h2
      exact ⟨by positivity, by linarith, by positivity, by linarith⟩
    · intro i j hij
      by_cases hx : i.val % 4 = j.val % 4
      · right
        have hy : i.val / 4 ≠ j.val / 4 := by
          intro h; apply hij; ext; omega
        rcases Nat.lt_or_gt_of_ne hy with h | h
        · have : ((i.val / 4 : ℕ) : ℝ) + 1 ≤ ((j.val / 4 : ℕ) : ℝ) := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have : ((j.val / 4 : ℕ) : ℝ) + 1 ≤ ((i.val / 4 : ℕ) : ℝ) := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]; linarith
      · left
        rcases Nat.lt_or_gt_of_ne hx with h | h
        · have : ((i.val % 4 : ℕ) : ℝ) + 1 ≤ ((j.val % 4 : ℕ) : ℝ) := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have : ((j.val % 4 : ℕ) : ℝ) + 1 ≤ ((i.val % 4 : ℕ) : ℝ) := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]; linarith
