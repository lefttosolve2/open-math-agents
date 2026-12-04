import OMAStatements.S_arxiv_2510_05640
import Mathlib

open OMA.S_arxiv_2510_05640

theorem lvl {n : ℕ} {crown : ℕ → Bool} {x y : Point n} (h : sectionLT crown x y) :
    x.1.val + 1 ≤ y.1.val := by
  unfold sectionLT at h
  rcases h with h | ⟨h, _⟩ <;> omega

theorem not_unique {α : Type*} {P : α → Prop} (a b : α) (hab : a ≠ b) (ha : P a) (hb : P b) :
    ¬ ∃! x, P x := by
  rintro ⟨c, _, hc⟩
  exact hab ((hc a ha).trans (hc b hb).symm)

theorem cover_adj {n : ℕ} {crown : ℕ → Bool} (x y : Point n) (hl : x.1.val + 1 = y.1.val)
    (hc : if crown x.1.val then x.2 ≠ y.2 else x.2 = y.2) : Covers crown x y := by
  refine ⟨Or.inr ⟨hl, hc⟩, ?_⟩
  rintro ⟨z, h1, h2⟩
  have := lvl h1
  have := lvl h2
  omega

theorem cover_two {n : ℕ} {crown : ℕ → Bool} (x y : Point n) (hl : x.1.val + 2 = y.1.val)
    (hno : ∀ z : Point n, z.1.val = x.1.val + 1 → sectionLT crown x z →
      sectionLT crown z y → False) : Covers crown x y := by
  refine ⟨Or.inl (by omega), ?_⟩
  rintro ⟨z, h1, h2⟩
  have := lvl h1
  have := lvl h2
  exact hno z (by omega) h1 h2

theorem fin3_ne1 (a : Fin 3) : a ≠ a + 1 := by fin_cases a <;> decide
theorem fin3_ne2 (a : Fin 3) : a ≠ a + 2 := by fin_cases a <;> decide
theorem fin3_ne12 (a : Fin 3) : a + 1 ≠ a + 2 := by fin_cases a <;> decide

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05640.main := by
  intro n crown hn hc0 hcn
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨l, hl⟩, a⟩
    by_cases hln : l = n
    · rintro ⟨y, hy, _⟩
      have h1 := lvl hy.1
      have h2 := y.1.isLt
      change l + 1 ≤ y.1.val at h1
      omega
    have hl' : l < n := by omega
    by_cases hc : crown l = true
    · apply not_unique ((⟨l + 1, by omega⟩, a + 1) : Point n) (⟨l + 1, by omega⟩, a + 2)
      · intro h
        exact fin3_ne12 a (congrArg Prod.snd h)
      · exact cover_adj _ _ rfl (by simp only [hc, if_true]; exact fin3_ne1 a)
      · exact cover_adj _ _ rfl (by simp only [hc, if_true]; exact fin3_ne2 a)
    · have hc' : crown l = false := by simpa using hc
      have hl2 : l + 2 ≤ n := by
        by_contra h
        have : l = n - 1 := by omega
        rw [this, hcn] at hc'
        exact absurd hc' (by decide)
      by_cases hc1 : crown (l + 1) = true
      · apply not_unique ((⟨l + 1, by omega⟩, a) : Point n) (⟨l + 2, by omega⟩, a)
        · intro h
          have := congrArg (fun p : Point n => p.1.val) h
          simp at this
        · exact cover_adj _ _ rfl (by simp only [hc', Bool.false_eq_true, if_false])
        · refine cover_two _ _ rfl ?_
          rintro ⟨⟨zl, hzl⟩, zc⟩ hz h1 h2
          simp only at hz
          subst hz
          unfold sectionLT at h1 h2
          simp only [hc', hc1, Bool.false_eq_true, if_false, if_true] at h1 h2
          rcases h1 with h1 | ⟨_, h1⟩
          · simp at h1
          rcases h2 with h2 | ⟨_, h2⟩
          · simp at h2
          exact h2 h1.symm
      · have hc1' : crown (l + 1) = false := by simpa using hc1
        apply not_unique ((⟨l + 1, by omega⟩, a) : Point n) (⟨l + 2, by omega⟩, a + 1)
        · intro h
          have := congrArg (fun p : Point n => p.1.val) h
          simp at this
        · exact cover_adj _ _ rfl (by simp only [hc', Bool.false_eq_true, if_false])
        · refine cover_two _ _ rfl ?_
          rintro ⟨⟨zl, hzl⟩, zc⟩ hz h1 h2
          simp only at hz
          subst hz
          unfold sectionLT at h1 h2
          simp only [hc', hc1', Bool.false_eq_true, if_false] at h1 h2
          rcases h1 with h1 | ⟨_, h1⟩
          · simp at h1
          rcases h2 with h2 | ⟨_, h2⟩
          · simp at h2
          exact fin3_ne1 a (h1.trans h2)
  · rintro ⟨⟨l, hl⟩, a⟩
    by_cases hl0 : l = 0
    · rintro ⟨y, hy, _⟩
      have := lvl hy.1
      simp at this
      omega
    by_cases hc : crown (l - 1) = true
    · apply not_unique ((⟨l - 1, by omega⟩, a + 1) : Point n) (⟨l - 1, by omega⟩, a + 2)
      · intro h
        exact fin3_ne12 a (congrArg Prod.snd h)
      · refine cover_adj _ _ (by simp; omega) ?_
        simp only [hc, if_true]
        exact (fin3_ne1 a).symm
      · refine cover_adj _ _ (by simp; omega) ?_
        simp only [hc, if_true]
        exact (fin3_ne2 a).symm
    · have hc' : crown (l - 1) = false := by simpa using hc
      have hl2 : 2 ≤ l := by
        by_contra h
        have : l - 1 = 0 := by omega
        rw [this, hc0] at hc'
        exact absurd hc' (by decide)
      by_cases hc1 : crown (l - 2) = true
      · apply not_unique ((⟨l - 1, by omega⟩, a) : Point n) (⟨l - 2, by omega⟩, a)
        · intro h
          have := congrArg (fun p : Point n => p.1.val) h
          simp at this
          omega
        · refine cover_adj _ _ (by simp; omega) ?_
          simp only [hc', Bool.false_eq_true, if_false]
        · refine cover_two _ _ (by simp; omega) ?_
          rintro ⟨⟨zl, hzl⟩, zc⟩ hz h1 h2
          simp only at hz
          have hzl' : zl = l - 1 := by omega
          subst hzl'
          unfold sectionLT at h1 h2
          simp only [hc', hc1, Bool.false_eq_true, if_false, if_true] at h1 h2
          rcases h1 with h1 | ⟨_, h1⟩
          · omega
          rcases h2 with h2 | ⟨_, h2⟩
          · omega
          exact h1 h2.symm
      · have hc1' : crown (l - 2) = false := by simpa using hc1
        apply not_unique ((⟨l - 1, by omega⟩, a) : Point n) (⟨l - 2, by omega⟩, a + 1)
        · intro h
          have := congrArg (fun p : Point n => p.1.val) h
          simp at this
          omega
        · refine cover_adj _ _ (by simp; omega) ?_
          simp only [hc', Bool.false_eq_true, if_false]
        · refine cover_two _ _ (by simp; omega) ?_
          rintro ⟨⟨zl, hzl⟩, zc⟩ hz h1 h2
          simp only at hz
          have hzl' : zl = l - 1 := by omega
          subst hzl'
          unfold sectionLT at h1 h2
          simp only [hc', hc1', Bool.false_eq_true, if_false] at h1 h2
          rcases h1 with h1 | ⟨_, h1⟩
          · omega
          rcases h2 with h2 | ⟨_, h2⟩
          · omega
          exact fin3_ne1 a (h1.trans h2).symm
