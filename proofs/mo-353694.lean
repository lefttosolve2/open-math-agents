import OMAStatements.S_mo_353694

theorem OMA.solution : type_of% @OMA.S_mo_353694.main := by
  classical
  intro A ι _ e hp he
  have rightComponent {i j : ι} {x : A} (hx : ∃ b : A, x = b * e i) :
      x * e j = if i = j then x else 0 := by
    obtain ⟨b, rfl⟩ := hx
    by_cases h : i = j
    · subst j
      simp [mul_assoc, (hp i).1]
    · simp [h, mul_assoc, he i j h]
  have leftComponent {i j : ι} {x : A} (hx : ∃ b : A, x = e i * b) :
      e j * x = if i = j then x else 0 := by
    obtain ⟨b, rfl⟩ := hx
    by_cases h : i = j
    · subst j
      simp [← mul_assoc, (hp i).1]
    · simp [h, ← mul_assoc, he j i (Ne.symm h)]
  constructor
  · rintro ⟨⟨rightSpan, _⟩, ⟨leftSpan, _⟩⟩ a
    obtain ⟨s, f, hf, hs⟩ := rightSpan a
    obtain ⟨t, g, hg, ht⟩ := leftSpan a
    refine ⟨s ∪ t, ?_, ?_⟩
    · rw [← ht, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · simp [leftComponent (hg i hi)]
      · intro j hj hji
        simp [leftComponent (hg i hi), hji.symm]
      · intro h
        exact (h (Finset.mem_union.mpr (Or.inr hi))).elim
    · rw [← hs, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · simp [rightComponent (hf i hi)]
      · intro j hj hji
        simp [rightComponent (hf i hi), hji.symm]
      · intro h
        exact (h (Finset.mem_union.mpr (Or.inl hi))).elim
  · intro localUnits
    constructor
    · constructor
      · intro a
        obtain ⟨s, _, hs⟩ := localUnits a
        exact ⟨s, fun i => a * e i, fun _ _ => ⟨a, rfl⟩, by
          rw [← Finset.mul_sum]
          exact hs⟩
      · intro s f hf hzero i hi
        have h := congrArg (fun x : A => x * e i) hzero
        simp only [Finset.sum_mul, zero_mul] at h
        rw [Finset.sum_eq_single i] at h
        · simpa [rightComponent (hf i hi)] using h
        · intro j hj hji
          simp [rightComponent (hf j hj), hji]
        · intro h
          exact (h hi).elim
    · constructor
      · intro a
        obtain ⟨s, hs, _⟩ := localUnits a
        exact ⟨s, fun i => e i * a, fun _ _ => ⟨a, rfl⟩, by
          rw [← Finset.sum_mul]
          exact hs⟩
      · intro s f hf hzero i hi
        have h := congrArg (fun x : A => e i * x) hzero
        simp only [Finset.mul_sum, mul_zero] at h
        rw [Finset.sum_eq_single i] at h
        · simpa [leftComponent (hf i hi)] using h
        · intro j hj hji
          simp [leftComponent (hf j hj), hji]
        · intro h
          exact (h hi).elim
