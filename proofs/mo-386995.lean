import OMAStatements.S_mo_386995

theorem OMA.solution : type_of% @OMA.S_mo_386995.main := by
  refine ⟨?_, ?_⟩
  · intro G H _ _ f
    have h1 : f 1 = 1 := by
      have : f 1 * f 1 = f 1 * 1 := by rw [← map_mul, mul_one, mul_one]
      exact mul_left_cancel this
    refine ⟨h1, fun x => ?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, inv_mul_cancel, h1]
  · intro S _ _ hL hR
    obtain ⟨a⟩ := ‹Nonempty S›
    obtain ⟨e, he⟩ := (hL a).2 a
    obtain ⟨e', he'⟩ := (hR a).2 a
    simp only at he he'
    have hre : ∀ x, x * e = x := by
      intro x
      obtain ⟨y, rfl⟩ := (hR a).2 x
      simp only
      rw [mul_assoc, he]
    have hle : ∀ x, e' * x = x := by
      intro x
      obtain ⟨y, rfl⟩ := (hL a).2 x
      simp only
      rw [← mul_assoc, he']
    have hee : e' = e := by
      have := hre e'
      rw [hle e] at this
      exact this.symm
    subst hee
    refine ⟨e', fun x => ⟨hle x, hre x⟩, fun x => ?_⟩
    obtain ⟨y, hy⟩ := (hL x).2 e'
    simp only at hy
    refine ⟨y, hy, ?_⟩
    apply (hR y).1
    simp only
    rw [mul_assoc, hy, hre, hle]
