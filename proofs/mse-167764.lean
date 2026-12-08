import OMAStatements.S_mse_167764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_167764.main := by
  have e1 : (1 - Real.cos (4 * Real.pi * (1 / 4))) / 2 = 1 := by
    rw [show 4 * Real.pi * (1 / 4) = Real.pi by ring, Real.cos_pi]
    norm_num
  have e2 : (1 - Real.cos (4 * Real.pi * (1 / 2))) / 2 = 0 := by
    rw [show 4 * Real.pi * (1 / 2) = 2 * Real.pi by ring, Real.cos_two_pi]
    norm_num
  refine ⟨⟨fun x => (1 - Real.cos (4 * Real.pi * x)) / 2, by fun_prop, ?_⟩, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, -, rfl⟩
      simp only [Set.mem_Icc]
      constructor <;> linarith [Real.neg_one_le_cos (4 * Real.pi * x), Real.cos_le_one (4 * Real.pi * x)]
    · intro y hy
      have hcont : ContinuousOn (fun x : ℝ => (1 - Real.cos (4 * Real.pi * x)) / 2) (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
        fun_prop
      have hy' : y ∈ Set.Icc ((fun x : ℝ => (1 - Real.cos (4 * Real.pi * x)) / 2) (1 / 2))
          ((fun x : ℝ => (1 - Real.cos (4 * Real.pi * x)) / 2) (1 / 4)) := by
        simp only [e1, e2]
        exact hy
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hcont hy'
      exact ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hfx⟩
  · rintro ⟨f, hc, hinj, himg⟩
    have hmem : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1 := fun x hx => by
      rw [← himg]
      exact ⟨x, hx, rfl⟩
    have h0 : (0 : ℝ) ∈ f '' Set.Ioo 0 1 := by
      rw [himg]
      exact ⟨le_refl _, zero_le_one⟩
    obtain ⟨a, ⟨ha0, ha1⟩, hfa⟩ := h0
    have hb : a / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hc' : (a + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have ha : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0, ha1⟩
    have hfb : 0 < f (a / 2) := by
      rcases (hmem _ hb).1.lt_or_eq with h | h
      · exact h
      · exact absurd (hinj hb ha (by rw [hfa, ← h])) (by intro h'; linarith)
    have hfc : 0 < f ((a + 1) / 2) := by
      rcases (hmem _ hc').1.lt_or_eq with h | h
      · exact h
      · exact absurd (hinj hc' ha (by rw [hfa, ← h])) (by intro h'; linarith)
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = min (f (a / 2)) (f ((a + 1) / 2)) / 2 := ⟨_, rfl⟩
    have hy0 : 0 < y := by
      rw [hy]
      exact half_pos (lt_min hfb hfc)
    have hy1 : y ≤ f (a / 2) := by
      rw [hy]
      linarith [min_le_left (f (a / 2)) (f ((a + 1) / 2))]
    have hy2 : y ≤ f ((a + 1) / 2) := by
      rw [hy]
      linarith [min_le_right (f (a / 2)) (f ((a + 1) / 2))]
    have hsub1 : Set.Icc (a / 2) a ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub2 : Set.Icc a ((a + 1) / 2) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨p, hp, hfp⟩ := intermediate_value_Icc' (by linarith : a / 2 ≤ a) (hc.mono hsub1)
      (show y ∈ Set.Icc (f a) (f (a / 2)) from ⟨by rw [hfa]; exact hy0.le, hy1⟩)
    obtain ⟨q, hq, hfq⟩ := intermediate_value_Icc (by linarith : a ≤ (a + 1) / 2) (hc.mono hsub2)
      (show y ∈ Set.Icc (f a) (f ((a + 1) / 2)) from ⟨by rw [hfa]; exact hy0.le, hy2⟩)
    have hpq : p = q := hinj (hsub1 hp) (hsub2 hq) (by rw [hfp, hfq])
    have hpa : p = a := le_antisymm hp.2 (by rw [hpq]; exact hq.1)
    have : y = 0 := by rw [← hfp, hpa, hfa]
    linarith
