import OMAStatements.S_mse_253518

open OMA.S_mse_253518

private lemma lower_union_upper : lower ∪ upper = square := by
  ext p
  constructor
  · intro hp
    rcases hp with hp | hp
    · simp [lower] at hp
      rcases hp with ⟨hx, hy, hxy⟩
      exact ⟨hx, by linarith, hy, by linarith⟩
    · simp [upper] at hp
      rcases hp with ⟨hx1, hy1, hxy⟩
      have hx0 : 0 ≤ p.1 := by linarith
      have hy0 : 0 ≤ p.2 := by linarith
      exact ⟨hx0, hx1, hy0, hy1⟩
  · intro hp
    simp [square] at hp
    rcases hp with ⟨hx0, hx1, hy0, hy1⟩
    by_cases h : p.1 + p.2 ≤ 1
    · left
      exact ⟨hx0, hy0, h⟩
    · right
      exact ⟨hx1, hy1, by linarith⟩

private lemma halfTurn_image_lower : upper = halfTurn '' lower := by
  ext p
  constructor
  · intro hp
    simp [upper] at hp
    rcases hp with ⟨hx1, hy1, hxy⟩
    refine ⟨halfTurn p, ?_, ?_⟩
    · change 0 ≤ 1 - p.1 ∧ 0 ≤ 1 - p.2 ∧ (1 - p.1) + (1 - p.2) ≤ 1
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · ext <;> simp [halfTurn] <;> ring
  · rintro ⟨q, hq, hqp⟩
    simp [lower] at hq
    rcases hq with ⟨hx, hy, hxy⟩
    rw [← hqp]
    show (1 - q.1 ≤ 1) ∧ (1 - q.2 ≤ 1) ∧ 1 ≤ (1 - q.1) + (1 - q.2)
    refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma rotate0_lower {p : Point} (h : p ∈ rotate 0 '' lower) :
    0 ≤ p.1 ∧ 0 ≤ p.2 := by
  rcases h with ⟨q, hq, hqp⟩
  simp [lower] at hq
  rcases hq with ⟨h1, h2, h3⟩
  rw [← hqp]
  simp [rotate]
  exact ⟨h1, h2⟩

private lemma rotate1_lower {p : Point} (h : p ∈ rotate 1 '' lower) :
    p.1 ≤ 0 ∧ 0 ≤ p.2 := by
  rcases h with ⟨q, hq, hqp⟩
  simp [lower] at hq
  rcases hq with ⟨h1, h2, h3⟩
  rw [← hqp]
  simp [rotate]
  constructor <;> linarith

private lemma rotate2_lower {p : Point} (h : p ∈ rotate 2 '' lower) :
    p.1 ≤ 0 ∧ p.2 ≤ 0 := by
  rcases h with ⟨q, hq, hqp⟩
  simp [lower] at hq
  rcases hq with ⟨h1, h2, h3⟩
  rw [← hqp]
  simp [rotate]
  constructor <;> linarith

private lemma rotate3_lower {p : Point} (h : p ∈ rotate 3 '' lower) :
    0 ≤ p.1 ∧ p.2 ≤ 0 := by
  rcases h with ⟨q, hq, hqp⟩
  simp [lower] at hq
  rcases hq with ⟨h1, h2, h3⟩
  rw [← hqp]
  simp [rotate]
  constructor <;> linarith

private lemma mem_diamond_iff_rotated :
    ∀ p : Point, p ∈ diamond ↔ ∃ i : Fin 4, p ∈ rotate i '' lower := by
  intro p
  constructor
  · intro hp
    have hd : |p.1| + |p.2| ≤ 1 := by simpa [diamond] using hp
    by_cases hx : 0 ≤ p.1
    · by_cases hy : 0 ≤ p.2
      · refine ⟨0, ?_⟩
        refine ⟨p, ?_, ?_⟩
        · change 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1
          refine ⟨hx, hy, ?_⟩
          have h1 : |p.1| = p.1 := abs_of_nonneg hx
          have h2 : |p.2| = p.2 := abs_of_nonneg hy
          linarith
        · ext <;> simp [rotate]
      · have hyneg : p.2 < 0 := not_le.mp hy
        refine ⟨3, ?_⟩
        refine ⟨(-p.2, p.1), ?_, ?_⟩
        · change 0 ≤ -p.2 ∧ 0 ≤ p.1 ∧ (-p.2) + p.1 ≤ 1
          have h1 : |p.1| = p.1 := abs_of_nonneg hx
          have h2 : |p.2| = -p.2 := abs_of_neg hyneg
          refine ⟨by linarith, hx, ?_⟩
          linarith
        · ext <;> simp [rotate]
    · have hxneg : p.1 < 0 := not_le.mp hx
      by_cases hy : 0 ≤ p.2
      · refine ⟨1, ?_⟩
        refine ⟨(p.2, -p.1), ?_, ?_⟩
        · change 0 ≤ p.2 ∧ 0 ≤ -p.1 ∧ p.2 + (-p.1) ≤ 1
          have h1 : |p.1| = -p.1 := abs_of_neg hxneg
          have h2 : |p.2| = p.2 := abs_of_nonneg hy
          refine ⟨hy, by linarith, ?_⟩
          linarith
        · ext <;> simp [rotate]
      · have hyneg : p.2 < 0 := not_le.mp hy
        refine ⟨2, ?_⟩
        refine ⟨(-p.1, -p.2), ?_, ?_⟩
        · change 0 ≤ -p.1 ∧ 0 ≤ -p.2 ∧ (-p.1) + (-p.2) ≤ 1
          have h1 : |p.1| = -p.1 := abs_of_neg hxneg
          have h2 : |p.2| = -p.2 := abs_of_neg hyneg
          refine ⟨by linarith, by linarith, ?_⟩
          linarith
        · ext <;> simp [rotate]
  · rintro ⟨i, hi⟩
    fin_cases i
    · rcases hi with ⟨q, hq, hqp⟩
      simp [lower] at hq
      rcases hq with ⟨hqx, hqy, hqxy⟩
      rw [← hqp]
      simp [diamond, rotate, abs_of_nonneg hqx, abs_of_nonneg hqy]
      linarith
    · rcases hi with ⟨q, hq, hqp⟩
      simp [lower] at hq
      rcases hq with ⟨hqx, hqy, hqxy⟩
      rw [← hqp]
      simp [diamond, rotate, abs_neg, abs_of_nonneg hqx, abs_of_nonneg hqy]
      linarith
    · rcases hi with ⟨q, hq, hqp⟩
      simp [lower] at hq
      rcases hq with ⟨hqx, hqy, hqxy⟩
      rw [← hqp]
      simp [diamond, rotate, abs_neg, abs_of_nonneg hqx, abs_of_nonneg hqy]
      linarith
    · rcases hi with ⟨q, hq, hqp⟩
      simp [lower] at hq
      rcases hq with ⟨hqx, hqy, hqxy⟩
      rw [← hqp]
      simp [diamond, rotate, abs_neg, abs_of_nonneg hqx, abs_of_nonneg hqy]
      linarith

private lemma rotated_lower_unique {p : Point} {i j : Fin 4}
    (hx : p.1 ≠ 0) (hy : p.2 ≠ 0)
    (hi : p ∈ rotate i '' lower) (hj : p ∈ rotate j '' lower) : i = j := by
  fin_cases i
  · have hi0 : 0 ≤ p.1 ∧ 0 ≤ p.2 := rotate0_lower hi
    fin_cases j
    · rfl
    · have hj1 : p.1 ≤ 0 ∧ 0 ≤ p.2 := rotate1_lower hj
      exfalso
      exact hx (le_antisymm hj1.1 hi0.1)
    · have hj2 : p.1 ≤ 0 ∧ p.2 ≤ 0 := rotate2_lower hj
      exfalso
      exact hx (le_antisymm hj2.1 hi0.1)
    · have hj3 : 0 ≤ p.1 ∧ p.2 ≤ 0 := rotate3_lower hj
      exfalso
      exact hy (le_antisymm hj3.2 hi0.2)
  · have hi1 : p.1 ≤ 0 ∧ 0 ≤ p.2 := rotate1_lower hi
    fin_cases j
    · have hj0 : 0 ≤ p.1 ∧ 0 ≤ p.2 := rotate0_lower hj
      exfalso
      exact hx (le_antisymm hi1.1 hj0.1)
    · rfl
    · have hj2 : p.1 ≤ 0 ∧ p.2 ≤ 0 := rotate2_lower hj
      exfalso
      exact hy (le_antisymm hj2.2 hi1.2)
    · have hj3 : 0 ≤ p.1 ∧ p.2 ≤ 0 := rotate3_lower hj
      exfalso
      exact hx (le_antisymm hi1.1 hj3.1)
  · have hi2 : p.1 ≤ 0 ∧ p.2 ≤ 0 := rotate2_lower hi
    fin_cases j
    · have hj0 : 0 ≤ p.1 ∧ 0 ≤ p.2 := rotate0_lower hj
      exfalso
      exact hx (le_antisymm hi2.1 hj0.1)
    · have hj1 : p.1 ≤ 0 ∧ 0 ≤ p.2 := rotate1_lower hj
      exfalso
      exact hy (le_antisymm hi2.2 hj1.2)
    · rfl
    · have hj3 : 0 ≤ p.1 ∧ p.2 ≤ 0 := rotate3_lower hj
      exfalso
      exact hx (le_antisymm hi2.1 hj3.1)
  · have hi3 : 0 ≤ p.1 ∧ p.2 ≤ 0 := rotate3_lower hi
    fin_cases j
    · have hj0 : 0 ≤ p.1 ∧ 0 ≤ p.2 := rotate0_lower hj
      exfalso
      exact hy (le_antisymm hi3.2 hj0.2)
    · have hj1 : p.1 ≤ 0 ∧ 0 ≤ p.2 := rotate1_lower hj
      exfalso
      exact hx (le_antisymm hj1.1 hi3.1)
    · have hj2 : p.1 ≤ 0 ∧ p.2 ≤ 0 := rotate2_lower hj
      exfalso
      exact hx (le_antisymm hj2.1 hi3.1)
    · rfl

theorem OMA.solution : type_of% @OMA.S_mse_253518.main := by
  constructor
  · exact lower_union_upper
  constructor
  · exact halfTurn_image_lower
  constructor
  · exact mem_diamond_iff_rotated
  · intro p i j hx hy hi hj
    exact rotated_lower_unique hx hy hi hj
