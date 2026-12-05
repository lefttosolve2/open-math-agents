import OMAStatements.S_arxiv_2510_05640
import Mathlib

namespace OMA.P_arxiv_2510_05640

open OMA.S_arxiv_2510_05640

lemma lt_level {n : ℕ} {crown : ℕ → Bool} {x y : Point n} (h : sectionLT crown x y) :
    x.1.val + 1 ≤ y.1.val := by
  rcases h with h | ⟨h, _⟩ <;> omega

lemma cov_adj {n : ℕ} {crown : ℕ → Bool} {x y : Point n} (hl : y.1.val = x.1.val + 1)
    (h : sectionLT crown x y) : Covers crown x y := by
  refine ⟨h, ?_⟩
  rintro ⟨z, h1, h2⟩
  have := lt_level h1
  have := lt_level h2
  omega

lemma cov_two {n : ℕ} {crown : ℕ → Bool} {x y : Point n} (hl : y.1.val = x.1.val + 2)
    (hz : ∀ z : Point n, z.1.val = x.1.val + 1 → sectionLT crown x z → ¬ sectionLT crown z y) :
    Covers crown x y := by
  refine ⟨Or.inl (by omega), ?_⟩
  rintro ⟨z, h1, h2⟩
  have := lt_level h1
  have := lt_level h2
  exact hz z (by omega) h1 h2

lemma adj_iff {n : ℕ} {crown : ℕ → Bool} {x y : Point n} (hl : y.1.val = x.1.val + 1) :
    sectionLT crown x y ↔ (if crown x.1.val then x.2 ≠ y.2 else x.2 = y.2) := by
  unfold sectionLT
  constructor
  · rintro (h | ⟨_, h⟩)
    · omega
    · exact h
  · intro h
    exact Or.inr ⟨hl.symm, h⟩

lemma fin3 (c : Fin 3) : c ≠ c + 1 ∧ c ≠ c + 2 ∧ c + 1 ≠ c + 2 := by
  fin_cases c <;> decide

end OMA.P_arxiv_2510_05640

open OMA.S_arxiv_2510_05640 OMA.P_arxiv_2510_05640 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05640.main := by
  intro n crown hn h0 hn1
  constructor
  · rintro x ⟨y, hy, huniq⟩
    have hyl := lt_level hy.1
    have hi : x.1.val < n := by have := y.1.isLt; omega
    by_cases hc : crown x.1.val = true
    · let y1 : Point n := (⟨x.1.val + 1, by omega⟩, x.2 + 1)
      let y2 : Point n := (⟨x.1.val + 1, by omega⟩, x.2 + 2)
      have c1 : Covers crown x y1 := cov_adj rfl ((adj_iff rfl).2 (by
        simp only [hc, if_true, y1]; exact (fin3 x.2).1))
      have c2 : Covers crown x y2 := cov_adj rfl ((adj_iff rfl).2 (by
        simp only [hc, if_true, y2]; exact (fin3 x.2).2.1))
      have e := (huniq y1 c1).trans (huniq y2 c2).symm
      exact (fin3 x.2).2.2 (congrArg Prod.snd e)
    · have hc' : crown x.1.val = false := by simpa using hc
      have hi2 : x.1.val + 1 < n := by
        by_contra hh
        have : x.1.val = n - 1 := by omega
        rw [this, hn1] at hc'
        exact Bool.noConfusion hc'
      let y1 : Point n := (⟨x.1.val + 1, by omega⟩, x.2)
      let w : Fin 3 := if crown (x.1.val + 1) then x.2 else x.2 + 1
      let y2 : Point n := (⟨x.1.val + 2, by omega⟩, w)
      have c1 : Covers crown x y1 := cov_adj rfl ((adj_iff rfl).2 (by
        simp [hc', y1]))
      have c2 : Covers crown x y2 := cov_two rfl (by
        intro z hz h1 h2
        rw [adj_iff hz] at h1
        rw [adj_iff (by simp only [y2]; omega)] at h2
        simp only [hc'] at h1
        rw [hz] at h2
        simp only [y2, w] at h2
        cases hcc : crown (x.1.val + 1)
        · simp only [hcc] at h2
          rw [← h1] at h2
          exact (fin3 x.2).1 h2
        · simp only [hcc] at h2
          exact h2 h1.symm)
      have e := (huniq y1 c1).trans (huniq y2 c2).symm
      have := congrArg (fun p : Point n => p.1.val) e
      simp only [y1, y2] at this
      omega
  · rintro x ⟨y, hy, huniq⟩
    have hyl := lt_level hy.1
    have hi : 1 ≤ x.1.val := by omega
    by_cases hc : crown (x.1.val - 1) = true
    · let y1 : Point n := (⟨x.1.val - 1, by omega⟩, x.2 + 1)
      let y2 : Point n := (⟨x.1.val - 1, by omega⟩, x.2 + 2)
      have c1 : Covers crown y1 x := cov_adj (by simp only [y1]; omega) ((adj_iff
        (by simp only [y1]; omega)).2 (by
          simp only [hc, if_true, y1]; exact fun h => (fin3 x.2).1 h.symm))
      have c2 : Covers crown y2 x := cov_adj (by simp only [y2]; omega) ((adj_iff
        (by simp only [y2]; omega)).2 (by
          simp only [hc, if_true, y2]; exact fun h => (fin3 x.2).2.1 h.symm))
      have e := (huniq y1 c1).trans (huniq y2 c2).symm
      exact (fin3 x.2).2.2 (congrArg Prod.snd e)
    · have hc' : crown (x.1.val - 1) = false := by simpa using hc
      have hi2 : 2 ≤ x.1.val := by
        by_contra hh
        have : x.1.val - 1 = 0 := by omega
        rw [this, h0] at hc'
        exact Bool.noConfusion hc'
      let y1 : Point n := (⟨x.1.val - 1, by omega⟩, x.2)
      let w : Fin 3 := if crown (x.1.val - 2) then x.2 else x.2 + 1
      let y2 : Point n := (⟨x.1.val - 2, by omega⟩, w)
      have c1 : Covers crown y1 x := cov_adj (by simp only [y1]; omega) ((adj_iff
        (by simp only [y1]; omega)).2 (by simp [hc', y1]))
      have c2 : Covers crown y2 x := cov_two (by simp only [y2]; omega) (by
        intro z hz h1 h2
        rw [adj_iff hz] at h1
        rw [adj_iff (by simp only [y2] at hz ⊢; omega)] at h2
        have hz' : z.1.val = x.1.val - 1 := by simp only [y2] at hz; omega
        rw [hz', hc'] at h2
        simp only [y2, w] at h1
        cases hcc : crown (x.1.val - 2)
        · simp only [hcc, Bool.false_eq_true, if_false] at h1
          exact (fin3 x.2).1 (h1.trans h2).symm
        · simp only [hcc] at h1
          exact h1 h2.symm)
      have e := (huniq y1 c1).trans (huniq y2 c2).symm
      have := congrArg (fun p : Point n => p.1.val) e
      simp only [y1, y2] at this
      omega
