import OMAStatements.S_mo_224710
-- Credit: @Oceanswave

/-! Unique representation of integers `≤ m < a * b` as `a * x + b * y` yields the pair count. -/

open OMA.S_mo_224710 (represented)

theorem OMA.solution : type_of% @OMA.S_mo_224710.main := by
  intro a b m ha hb hcop _ _ hm
  let P : Finset ((_ : ℕ) × ℕ) :=
    (Finset.range (min (min a b) (m / a) + 1)).sigma fun x =>
      Finset.range (min (min a b) ((m - a * x) / b) + 1)
  let f : ((_ : ℕ) × ℕ) → ℕ := fun p => a * p.1 + b * p.2
  have himg : P.image f = insert 0 (represented a b m) := by
    ext t
    simp only [P, f, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.mem_insert,
      represented, Finset.mem_filter, Finset.mem_Icc, Nat.lt_succ_iff, le_min_iff,
      Nat.le_div_iff_mul_le ha, Nat.le_div_iff_mul_le hb]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, hxm⟩, hy, hym⟩, rfl⟩
      dsimp only at *
      rw [mul_comm x a] at hxm; rw [mul_comm y b] at hym
      by_cases h0 : a * x + b * y = 0
      · exact Or.inl h0
      · exact Or.inr ⟨⟨by omega, by omega⟩, x, y, hx, hy, rfl⟩
    · rintro (rfl | ⟨⟨_, htm⟩, x, y, hx, hy, rfl⟩)
      · exact ⟨⟨0, 0⟩, ⟨⟨⟨Nat.zero_le _, Nat.zero_le _⟩, by simp⟩,
          ⟨Nat.zero_le _, Nat.zero_le _⟩, by simp⟩, by simp⟩
      · exact ⟨⟨x, y⟩, ⟨⟨hx, by dsimp only; rw [mul_comm x a]; omega⟩, hy, by dsimp only; rw [mul_comm y b]; omega⟩, rfl⟩
  have hinj : Set.InjOn f P := by
    rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
    dsimp only [f] at heq
    have hlt : ∀ {u1 v1 u2 v2 : ℕ}, u1 < u2 → a * u1 + b * v1 = a * u2 + b * v2 →
        u2 * a ≤ m → False := fun {u1 v1 u2 v2} hu heq' hu2m => by
      have hv : v2 ≤ v1 := by
        by_contra h; push Not at h
        have := Nat.mul_lt_mul_of_pos_left hu ha
        have := Nat.mul_lt_mul_of_pos_left h hb; omega
      have hsub : a * (u2 - u1) = b * (v1 - v2) := by zify [Nat.le_of_lt hu, hv]; linarith
      have hble : b ≤ u2 - u1 :=
        Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_left ⟨v1 - v2, hsub⟩)
      have hba : b * a ≤ u2 * a := Nat.mul_le_mul_right a (by omega)
      rw [mul_comm b a] at hba; omega
    simp only [P, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff,
      le_min_iff, Nat.le_div_iff_mul_le ha] at h1 h2
    rcases lt_trichotomy x1 x2 with h | rfl | h
    · exact (hlt h heq h2.1.2).elim
    · have hy : y1 = y2 := Nat.mul_left_cancel hb (by omega); subst hy; rfl
    · exact (hlt h heq.symm h1.1.2).elim
  have h0 : 0 ∉ represented a b m := by
    simp only [represented, Finset.mem_filter, Finset.mem_Icc]; omega
  calc (represented a b m).card + 1
      = (P.image f).card := by rw [← Finset.card_insert_of_notMem h0, himg]
    _ = P.card := Finset.card_image_of_injOn hinj
    _ = ∑ x ∈ Finset.range (min (min a b) (m / a) + 1),
          (min (min a b) ((m - a * x) / b) + 1) := by
        simp only [P, Finset.card_sigma, Finset.card_range]
