import OMAStatements.S_arxiv_2510_05640

namespace OMA.P_arxiv_2510_05640

open OMA.S_arxiv_2510_05640

private lemma exists_two_ne_fin3 (a : Fin 3) : ∃ b c : Fin 3, b ≠ c ∧ a ≠ b ∧ a ≠ c := by
  fin_cases a
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma covers_of_adj {n : ℕ} (crown : ℕ → Bool) (x y : Point n)
    (hstep : x.1.val + 1 = y.1.val) (hlt : sectionLT crown x y) :
    Covers crown x y := by
  refine ⟨hlt, ?_⟩
  rintro ⟨z, hxz, hzy⟩
  rcases hxz with h1 | ⟨h1, _⟩ <;> rcases hzy with h2 | ⟨h2, _⟩ <;> omega

theorem solution : type_of% @OMA.S_arxiv_2510_05640.main := by
  intro n crown hn h0 hn1
  constructor
  · -- No unique upper cover
    rintro ⟨i, a⟩ ⟨y, hy, huniq⟩
    have hi_lt : i.val < n := by
      have hy_lt := y.1.isLt
      rcases hy.1 with h | ⟨h, _⟩ <;> dsimp only at h <;> omega
    by_cases hcr : crown i.val = true
    · -- Two distinct covers at level i + 1
      obtain ⟨b, c, hbc, hab, hac⟩ := exists_two_ne_fin3 a
      let yb : Point n := (⟨i.val + 1, by omega⟩, b)
      let yc : Point n := (⟨i.val + 1, by omega⟩, c)
      have hyb : Covers crown (i, a) yb :=
        covers_of_adj crown (i, a) yb rfl (Or.inr ⟨rfl, by simp [yb, hcr, hab]⟩)
      have hyc : Covers crown (i, a) yc :=
        covers_of_adj crown (i, a) yc rfl (Or.inr ⟨rfl, by simp [yc, hcr, hac]⟩)
      have heq : yb = yc := (huniq yb hyb).trans (huniq yc hyc).symm
      exact hbc (congrArg Prod.snd heq)
    · -- crown i.val = false, so i.val < n - 1 (since crown (n-1) = true)
      have hcr_f : crown i.val = false := Bool.eq_false_iff.mpr hcr
      have hi_lt' : i.val + 2 ≤ n := by
        by_contra hge
        have heq : i.val = n - 1 := by omega
        rw [heq] at hcr_f
        rw [hn1] at hcr_f
        exact Bool.false_ne_true hcr_f.symm
      -- Only one element at level i+1 is above (i, a), namely (i+1, a)
      -- At level i+2, let's check which elements are NOT above (i+1, a)
      by_cases hcr1 : crown (i.val + 1) = true
      · -- (i+1, a) covers to (i+2, b) for b ≠ a, NOT to (i+2, a)!
        -- So BOTH (i+1, a) AND (i+2, a) are upper covers of (i, a)!
        let y1 : Point n := (⟨i.val + 1, by omega⟩, a)
        let y2 : Point n := (⟨i.val + 2, by omega⟩, a)
        have hy1 : Covers crown (i, a) y1 :=
          covers_of_adj crown (i, a) y1 rfl (Or.inr ⟨rfl, by simp [y1, hcr_f]⟩)
        have hy2 : Covers crown (i, a) y2 := by
          refine ⟨Or.inl (le_refl _), ?_⟩
          rintro ⟨⟨k, c⟩, h1, h2⟩
          have hk : k.val = i.val + 1 := by
            rcases h1 with h1a | ⟨h1a, _⟩ <;> rcases h2 with h2a | ⟨h2a, _⟩ <;>
              dsimp only [y2] at h1a h2a <;> omega
          rcases h1 with h1a | ⟨_, h1b⟩
          · dsimp only at h1a; omega
          · rcases h2 with h2a | ⟨_, h2b⟩
            · dsimp only [y2] at h2a; omega
            · simp only [hcr_f, Bool.false_eq_true, ite_false] at h1b
              simp only [hk, hcr1, ite_true] at h2b
              exact h2b h1b.symm
        have heq : y1 = y2 := (huniq y1 hy1).trans (huniq y2 hy2).symm
        have hval := congrArg (fun p : Point n => p.1.val) heq
        dsimp only [y1, y2] at hval
        omega
      · -- crown (i.val + 1) = false, so (i+1, a) is only below (i+2, a),
        -- hence (i+2, b) for b ≠ a are ALSO covers of (i, a)!
        have hcr1_f : crown (i.val + 1) = false := Bool.eq_false_iff.mpr hcr1
        obtain ⟨b, _, _, hab, _⟩ := exists_two_ne_fin3 a
        let y1 : Point n := (⟨i.val + 1, by omega⟩, a)
        let y2 : Point n := (⟨i.val + 2, by omega⟩, b)
        have hy1 : Covers crown (i, a) y1 :=
          covers_of_adj crown (i, a) y1 rfl (Or.inr ⟨rfl, by simp [y1, hcr_f]⟩)
        have hy2 : Covers crown (i, a) y2 := by
          refine ⟨Or.inl (le_refl _), ?_⟩
          rintro ⟨⟨k, c⟩, h1, h2⟩
          have hk : k.val = i.val + 1 := by
            rcases h1 with h1a | ⟨h1a, _⟩ <;> rcases h2 with h2a | ⟨h2a, _⟩ <;>
              dsimp only [y2] at h1a h2a <;> omega
          rcases h1 with h1a | ⟨_, h1b⟩
          · dsimp only at h1a; omega
          · rcases h2 with h2a | ⟨_, h2b⟩
            · dsimp only [y2] at h2a; omega
            · simp only [hcr_f, Bool.false_eq_true, ite_false] at h1b
              simp only [hk, hcr1_f, Bool.false_eq_true, ite_false] at h2b
              exact hab (h1b.trans h2b)
        have heq : y1 = y2 := (huniq y1 hy1).trans (huniq y2 hy2).symm
        have hval := congrArg (fun p : Point n => p.1.val) heq
        dsimp only [y1, y2] at hval
        omega
  · -- No unique lower cover (dual argument)
    rintro ⟨i, a⟩ ⟨y, hy, huniq⟩
    have hi_pos : 0 < i.val := by
      rcases hy.1 with h | ⟨h, _⟩ <;> dsimp only at h <;> omega
    by_cases hcr : crown (i.val - 1) = true
    · obtain ⟨b, c, hbc, hab, hac⟩ := exists_two_ne_fin3 a
      let yb : Point n := (⟨i.val - 1, by omega⟩, b)
      let yc : Point n := (⟨i.val - 1, by omega⟩, c)
      have hyb : Covers crown yb (i, a) :=
        covers_of_adj crown yb (i, a) (by dsimp only [yb]; omega)
          (Or.inr ⟨by dsimp only [yb]; omega, by simp [yb, hcr, hab.symm]⟩)
      have hyc : Covers crown yc (i, a) :=
        covers_of_adj crown yc (i, a) (by dsimp only [yc]; omega)
          (Or.inr ⟨by dsimp only [yc]; omega, by simp [yc, hcr, hac.symm]⟩)
      have heq : yb = yc := (huniq yb hyb).trans (huniq yc hyc).symm
      exact hbc (congrArg Prod.snd heq)
    · have hcr_f : crown (i.val - 1) = false := Bool.eq_false_iff.mpr hcr
      have hi_ge2 : 2 ≤ i.val := by
        by_contra hlt
        have heq : i.val - 1 = 0 := by omega
        rw [heq, h0] at hcr_f
        exact Bool.false_ne_true hcr_f.symm
      by_cases hcr2 : crown (i.val - 2) = true
      · let y1 : Point n := (⟨i.val - 1, by omega⟩, a)
        let y2 : Point n := (⟨i.val - 2, by omega⟩, a)
        have hy1 : Covers crown y1 (i, a) :=
          covers_of_adj crown y1 (i, a) (by dsimp only [y1]; omega)
            (Or.inr ⟨by dsimp only [y1]; omega, by simp [y1, hcr_f]⟩)
        have hy2 : Covers crown y2 (i, a) := by
          refine ⟨Or.inl (by dsimp only [y2]; omega), ?_⟩
          rintro ⟨⟨k, c⟩, h1, h2⟩
          have hk : k.val = i.val - 1 := by
            rcases h1 with h1a | ⟨h1a, _⟩ <;> rcases h2 with h2a | ⟨h2a, _⟩ <;>
              dsimp only [y2] at h1a h2a <;> omega
          rcases h1 with h1a | ⟨_, h1b⟩
          · dsimp only [y2] at h1a; omega
          · rcases h2 with h2a | ⟨_, h2b⟩
            · dsimp only at h2a; omega
            · simp only [y2, hcr2, ite_true] at h1b
              simp only [hk, hcr_f, Bool.false_eq_true, ite_false] at h2b
              exact h1b h2b.symm
        have heq : y1 = y2 := (huniq y1 hy1).trans (huniq y2 hy2).symm
        have hval := congrArg (fun p : Point n => p.1.val) heq
        dsimp only [y1, y2] at hval
        omega
      · have hcr2_f : crown (i.val - 2) = false := Bool.eq_false_iff.mpr hcr2
        obtain ⟨b, _, _, hab, _⟩ := exists_two_ne_fin3 a
        let y1 : Point n := (⟨i.val - 1, by omega⟩, a)
        let y2 : Point n := (⟨i.val - 2, by omega⟩, b)
        have hy1 : Covers crown y1 (i, a) :=
          covers_of_adj crown y1 (i, a) (by dsimp only [y1]; omega)
            (Or.inr ⟨by dsimp only [y1]; omega, by simp [y1, hcr_f]⟩)
        have hy2 : Covers crown y2 (i, a) := by
          refine ⟨Or.inl (by dsimp only [y2]; omega), ?_⟩
          rintro ⟨⟨k, c⟩, h1, h2⟩
          have hk : k.val = i.val - 1 := by
            rcases h1 with h1a | ⟨h1a, _⟩ <;> rcases h2 with h2a | ⟨h2a, _⟩ <;>
              dsimp only [y2] at h1a h2a <;> omega
          rcases h1 with h1a | ⟨_, h1b⟩
          · dsimp only [y2] at h1a; omega
          · rcases h2 with h2a | ⟨_, h2b⟩
            · dsimp only at h2a; omega
            · simp only [y2, hcr2_f, Bool.false_eq_true, ite_false] at h1b
              simp only [hk, hcr_f, Bool.false_eq_true, ite_false] at h2b
              exact hab (h1b.trans h2b).symm
        have heq : y1 = y2 := (huniq y1 hy1).trans (huniq y2 hy2).symm
        have hval := congrArg (fun p : Point n => p.1.val) heq
        dsimp only [y1, y2] at hval
        omega

end OMA.P_arxiv_2510_05640

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05640.main :=
  OMA.P_arxiv_2510_05640.solution
