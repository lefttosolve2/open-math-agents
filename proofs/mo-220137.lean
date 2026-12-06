import OMAStatements.S_mo_220137
import Mathlib

open MeasureTheory Set OMA.S_mo_220137

noncomputable def mo220137L (A : Set ℝ) : ℝ := (volume A).toReal

open Classical in
noncomputable def mo220137f (A : Set ℝ) : ℝ :=
  if mo220137L (A ∩ Icc 0 (1 / 2)) = 1 / 2 then 1 / 2 + mo220137L A / 2 else mo220137L A / 4

lemma mo220137_fin (A : Set ℝ) (h : A ⊆ Icc 0 1) : volume A ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (measure_mono h)

lemma mo220137_L_le (A : Set ℝ) (h : A ⊆ Icc 0 1) : mo220137L A ≤ 1 := by
  unfold mo220137L
  have := ENNReal.toReal_mono (by simp) (measure_mono (μ := volume) h)
  simpa using this

lemma mo220137_L_nonneg (A : Set ℝ) : 0 ≤ mo220137L A := ENNReal.toReal_nonneg

lemma mo220137_L_mono (A B : Set ℝ) (hB : B ⊆ Icc 0 1) (h : A ⊆ B) : mo220137L A ≤ mo220137L B :=
  ENNReal.toReal_mono (mo220137_fin B hB) (measure_mono h)

lemma mo220137_mu_le (A : Set ℝ) : mo220137L (A ∩ Icc 0 (1 / 2)) ≤ 1 / 2 := by
  have := mo220137_L_mono (A ∩ Icc 0 (1 / 2)) (Icc 0 (1 / 2))
    (Icc_subset_Icc le_rfl (by norm_num)) inter_subset_right
  have e : mo220137L (Icc 0 (1 / 2)) = 1 / 2 := by
    unfold mo220137L; rw [Real.volume_Icc]; norm_num
  linarith

lemma mo220137_branch (A : Set ℝ) (hA : A ⊆ Icc 0 1) :
    (mo220137L (A ∩ Icc 0 (1 / 2)) = 1 / 2 ∧ mo220137f A = 1 / 2 + mo220137L A / 2) ∨
    (mo220137L (A ∩ Icc 0 (1 / 2)) ≠ 1 / 2 ∧ mo220137f A = mo220137L A / 4) := by
  unfold mo220137f
  by_cases h : mo220137L (A ∩ Icc 0 (1 / 2)) = 1 / 2
  · left; exact ⟨h, by rw [if_pos h]⟩
  · right; exact ⟨h, by rw [if_neg h]⟩

lemma mo220137_union (A B : Set ℝ) (hA : Adm A) (hB : Adm B) (hd : Disjoint A B) :
    mo220137L (A ∪ B) = mo220137L A + mo220137L B := by
  unfold mo220137L
  rw [measure_union hd hB.1, ENNReal.toReal_add (mo220137_fin A hA.2) (mo220137_fin B hB.2)]

lemma mo220137_diff (A B : Set ℝ) (hA : Adm A) (hB : Adm B) (h : A ⊆ B) :
    mo220137L (B \ A) = mo220137L B - mo220137L A := by
  unfold mo220137L
  rw [measure_diff h hA.1.nullMeasurableSet (mo220137_fin A hA.2),
    ENNReal.toReal_sub_of_le (measure_mono h) (mo220137_fin B hB.2)]

lemma mo220137_adm_diff (A B : Set ℝ) (hA : Adm A) (hB : Adm B) : Adm (B \ A) :=
  ⟨hB.1.diff hA.1, diff_subset.trans hB.2⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220137.main) := by
  intro H
  have hcont : ∀ A, Adm A → volume A = 0 → mo220137f A = 0 := by
    intro A hA h0
    have hL : mo220137L A = 0 := by simp [mo220137L, h0]
    have hm : mo220137L (A ∩ Icc 0 (1 / 2)) = 0 := by
      have := mo220137_L_mono (A ∩ Icc 0 (1 / 2)) A hA.2 inter_subset_left
      linarith [mo220137_L_nonneg (A ∩ Icc 0 (1 / 2))]
    rcases mo220137_branch A hA.2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hm] at h1; norm_num at h1
    · rw [h2, hL]; norm_num
  have hmono : ∀ A B, Adm A → Adm B → A ⊆ B → mo220137f A ≤ mo220137f B := by
    intro A B hA hB hAB
    have hl := mo220137_L_mono A B hB.2 hAB
    have hmu := mo220137_L_mono (A ∩ Icc 0 (1 / 2)) (B ∩ Icc 0 (1 / 2))
      (inter_subset_left.trans hB.2) (inter_subset_inter_left (Icc (0 : ℝ) (1 / 2)) hAB)
    have hmuB := mo220137_mu_le B
    have hLA := mo220137_L_le A hA.2
    have hLA0 := mo220137_L_nonneg A
    rcases mo220137_branch A hA.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases mo220137_branch B hB.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [a2, b2]; linarith
    · exact absurd (le_antisymm hmuB (by linarith)) b1
    · rw [a2, b2]; linarith [mo220137_L_nonneg B]
    · rw [a2, b2]; linarith
  have hI : Adm (Icc (0 : ℝ) 1) := ⟨measurableSet_Icc, subset_rfl⟩
  have hfull : mo220137f (Icc 0 1) = 1 := by
    have e1 : Icc (0 : ℝ) 1 ∩ Icc 0 (1 / 2) = Icc 0 (1 / 2) :=
      inter_eq_right.mpr (Icc_subset_Icc le_rfl (by norm_num))
    have e2 : mo220137L (Icc 0 (1 / 2)) = 1 / 2 := by
      unfold mo220137L; rw [Real.volume_Icc]; norm_num
    have e3 : mo220137L (Icc 0 1) = 1 := by
      unfold mo220137L; rw [Real.volume_Icc]; norm_num
    unfold mo220137f
    rw [e1, if_pos e2, e3]; norm_num
  have hg : ∃ g : Set ℝ → ℝ, Additive g ∧
      (∀ A, Adm A → mo220137f A = 0 → g A = 0) ∧
      (∀ A, Adm A → mo220137f A = 1 → g A = 1) ∧
      (∀ A B C, Adm A → Adm B → Adm C → A ⊆ B → B ⊆ C → mo220137f (C \ B) = mo220137f (B \ A) →
        g B = (g C + g A) / 2) := by
    refine ⟨mo220137L, fun A B hA hB hd => mo220137_union A B hA hB hd, ?_, ?_, ?_⟩
    · intro A hA h0
      have := mo220137_L_nonneg A
      rcases mo220137_branch A hA.2 with ⟨_, a2⟩ | ⟨_, a2⟩
      · rw [a2] at h0; linarith
      · rw [a2] at h0; linarith
    · intro A hA h1
      have := mo220137_L_le A hA.2
      rcases mo220137_branch A hA.2 with ⟨_, a2⟩ | ⟨_, a2⟩
      · rw [a2] at h1; linarith
      · rw [a2] at h1; linarith
    · intro A B C hA hB hC hAB hBC heq
      have hd1 := mo220137_diff B C hB hC hBC
      have hd2 := mo220137_diff A B hA hB hAB
      have hX := mo220137_adm_diff B C hB hC
      have hY := mo220137_adm_diff A B hA hB
      have hXl := mo220137_L_le (C \ B) hX.2
      have hYl := mo220137_L_le (B \ A) hY.2
      have hX0 := mo220137_L_nonneg (C \ B)
      have hY0 := mo220137_L_nonneg (B \ A)
      have hLeq : mo220137L (C \ B) = mo220137L (B \ A) := by
        rcases mo220137_branch (C \ B) hX.2 with ⟨_, x2⟩ | ⟨_, x2⟩ <;>
          rcases mo220137_branch (B \ A) hY.2 with ⟨_, y2⟩ | ⟨_, y2⟩ <;>
          rw [x2, y2] at heq <;> linarith
      rw [hd1, hd2] at hLeq
      linarith
  obtain ⟨ν, hν, φ, hφ, hfν⟩ := H mo220137f hcont hmono hfull hg
  -- the two pieces
  have hP : Adm (Icc (0 : ℝ) (1 / 4)) := ⟨measurableSet_Icc, Icc_subset_Icc le_rfl (by norm_num)⟩
  have hI1 : Adm (Ioc (1 / 4 : ℝ) (1 / 2)) :=
    ⟨measurableSet_Ioc, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hI2 : Adm (Ioc (1 / 2 : ℝ) (3 / 4)) :=
    ⟨measurableSet_Ioc, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have d1 : Disjoint (Icc (0 : ℝ) (1 / 4)) (Ioc (1 / 4) (1 / 2)) :=
    Set.disjoint_left.mpr fun x hx hy => by linarith [hx.2, hy.1]
  have d2 : Disjoint (Icc (0 : ℝ) (1 / 4)) (Ioc (1 / 2) (3 / 4)) :=
    Set.disjoint_left.mpr fun x hx hy => by linarith [hx.2, hy.1]
  have LI1 : mo220137L (Ioc (1 / 4 : ℝ) (1 / 2)) = 1 / 4 := by
    unfold mo220137L; rw [Real.volume_Ioc]; norm_num
  have LI2 : mo220137L (Ioc (1 / 2 : ℝ) (3 / 4)) = 1 / 4 := by
    unfold mo220137L; rw [Real.volume_Ioc]; norm_num
  have LP : mo220137L (Icc (0 : ℝ) (1 / 4)) = 1 / 4 := by
    unfold mo220137L; rw [Real.volume_Icc]; norm_num
  have f1 : mo220137f (Ioc (1 / 4 : ℝ) (1 / 2)) = 1 / 16 := by
    have e : Ioc (1 / 4 : ℝ) (1 / 2) ∩ Icc 0 (1 / 2) = Ioc (1 / 4) (1 / 2) :=
      inter_eq_left.mpr fun x hx => ⟨by linarith [hx.1], hx.2⟩
    unfold mo220137f; rw [e, LI1, if_neg (by norm_num)]; norm_num
  have f2 : mo220137f (Ioc (1 / 2 : ℝ) (3 / 4)) = 1 / 16 := by
    have e : Ioc (1 / 2 : ℝ) (3 / 4) ∩ Icc 0 (1 / 2) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => by linarith [hx.1.1, hx.2.2]
    unfold mo220137f; rw [e, LI2]; simp [mo220137L]; norm_num
  have fA : mo220137f (Icc 0 (1 / 4) ∪ Ioc (1 / 4) (1 / 2)) = 3 / 4 := by
    have e0 : Icc (0 : ℝ) (1 / 4) ∪ Ioc (1 / 4) (1 / 2) = Icc 0 (1 / 2) :=
      Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)
    have e2 : mo220137L (Icc 0 (1 / 2)) = 1 / 2 := by
      unfold mo220137L; rw [Real.volume_Icc]; norm_num
    unfold mo220137f; rw [e0, inter_self, if_pos e2, e2]; norm_num
  have fB : mo220137f (Icc 0 (1 / 4) ∪ Ioc (1 / 2) (3 / 4)) = 1 / 8 := by
    have e : (Icc (0 : ℝ) (1 / 4) ∪ Ioc (1 / 2) (3 / 4)) ∩ Icc 0 (1 / 2) = Icc 0 (1 / 4) := by
      ext x; simp only [mem_inter_iff, mem_union, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h'.2 (by linarith [h.1])
      · intro h; exact ⟨Or.inl h, h.1, by linarith [h.2]⟩
    have hu := mo220137_union _ _ hP hI2 d2
    unfold mo220137f; rw [e, LP, if_neg (by norm_num), hu, LP, LI2]; norm_num
  have hν1 : ν (Ioc (1 / 4 : ℝ) (1 / 2)) = ν (Ioc (1 / 2) (3 / 4)) := by
    apply hφ.injective
    rw [← hfν _ hI1, ← hfν _ hI2, f1, f2]
  have hAadm : Adm (Icc 0 (1 / 4) ∪ Ioc (1 / 4) (1 / 2)) :=
    ⟨hP.1.union hI1.1, union_subset hP.2 hI1.2⟩
  have hBadm : Adm (Icc 0 (1 / 4) ∪ Ioc (1 / 2) (3 / 4)) :=
    ⟨hP.1.union hI2.1, union_subset hP.2 hI2.2⟩
  have hAB : ν (Icc 0 (1 / 4) ∪ Ioc (1 / 4) (1 / 2)) = ν (Icc 0 (1 / 4) ∪ Ioc (1 / 2) (3 / 4)) := by
    rw [hν _ _ hP hI1 d1, hν _ _ hP hI2 d2, hν1]
  have := hfν _ hAadm
  rw [fA, hAB, ← hfν _ hBadm, fB] at this
  norm_num at this
