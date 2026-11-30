import OMAStatements.S_arxiv_2512_25058

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_25058.main := by
  intro e₀ e₁ h d hd
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hA : ∀ z : ℤ, ⌈e₀ / 2⌉ ≤ z ↔ e₀ ≤ 2 * (z : ℝ) := fun z => by
    rw [Int.ceil_le]; constructor <;> intro _ <;> linarith
  have hB : ∀ z : ℤ, ⌈(e₁ - 1) / 2⌉ ≤ z ↔ e₁ ≤ 2 * (z : ℝ) + 1 := fun z => by
    rw [Int.ceil_le]; constructor <;> intro _ <;> linarith
  have hC : ∀ z : ℤ, ⌊e₀ / 2⌋ < z ↔ e₀ < 2 * (z : ℝ) := fun z => by
    rw [Int.floor_lt]; constructor <;> intro _ <;> linarith
  have hD : ∀ z : ℤ, ⌊(e₁ + 1) / 2⌋ < z ↔ e₁ < 2 * (z : ℝ) - 1 := fun z => by
    rw [Int.floor_lt]; constructor <;> intro _ <;> linarith
  generalize ⌈e₀ / 2⌉ = a at hA
  generalize ⌈(e₁ - 1) / 2⌉ = b at hB
  generalize ⌊e₀ / 2⌋ = f at hC
  generalize ⌊(e₁ + 1) / 2⌋ = g at hD
  rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have p1 : Even (k + k) := ⟨k, rfl⟩
    have p2 : ¬ Odd (k + k) := by rw [Int.not_odd_iff_even]; exact p1
    have a1 := hA k
    have b1 := hB (k - 1)
    have c1 := hC k
    have d1 := hD k
    push_cast at b1 ⊢
    refine ⟨⟨fun hm => ⟨fun _ => ?_, fun ho => absurd ho p2⟩, fun hm => ?_⟩,
      ⟨fun hm => ⟨fun _ => ?_, fun ho => absurd ho p2⟩, fun hm => ?_⟩⟩
    · rcases min_le_iff.mp hm with q | q
      · have := a1.mp (by omega); linarith
      · have := b1.mp (by omega); linarith
    · have := a1.mpr (by have := hm.1 p1; linarith)
      exact min_le_iff.mpr (Or.inl (by omega))
    · rcases min_le_iff.mp hm with q | q
      · have := c1.mp (by omega); linarith
      · have := d1.mp (by omega); linarith
    · have := c1.mpr (by have := hm.1 p1; linarith)
      exact min_le_iff.mpr (Or.inl (by omega))
  · have p1 : Odd (2 * k + 1) := ⟨k, rfl⟩
    have p2 : ¬ Even (2 * k + 1) := by rw [Int.not_even_iff_odd]; exact p1
    have a1 := hA k
    have b1 := hB k
    have c1 := hC k
    have d1 := hD (k + 1)
    push_cast at d1 ⊢
    refine ⟨⟨fun hm => ⟨fun he => absurd he p2, fun _ => ?_⟩, fun hm => ?_⟩,
      ⟨fun hm => ⟨fun he => absurd he p2, fun _ => ?_⟩, fun hm => ?_⟩⟩
    · rcases min_le_iff.mp hm with q | q
      · have := a1.mp (by omega); linarith
      · have := b1.mp (by omega); linarith
    · have := b1.mpr (by have := hm.2 p1; linarith)
      exact min_le_iff.mpr (Or.inr (by omega))
    · rcases min_le_iff.mp hm with q | q
      · have := c1.mp (by omega); linarith
      · have := d1.mp (by omega); linarith
    · have := d1.mpr (by have := hm.2 p1; linarith)
      exact min_le_iff.mpr (Or.inr (by omega))
