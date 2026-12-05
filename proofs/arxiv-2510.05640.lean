import OMAStatements.S_arxiv_2510_05640
import Mathlib

namespace OMAHelper

open OMA.S_arxiv_2510_05640

lemma fin3 : ∀ c : Fin 3, c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 1 ≠ c + 2 := by decide

lemma not_existsUnique_of_two {α : Type} {P : α → Prop} (a b : α) (hab : a ≠ b)
    (ha : P a) (hb : P b) : ¬ ∃! y, P y := by
  rintro ⟨y, _, hy⟩
  exact hab ((hy a ha).trans (hy b hb).symm)

lemma not_existsUnique_of_none {α : Type} {P : α → Prop} (h : ∀ y, ¬ P y) :
    ¬ ∃! y, P y := by
  rintro ⟨y, hy, _⟩
  exact h y hy

lemma lt_of_sectionLT {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (h : sectionLT crown x y) : x.1.val < y.1.val := by
  rcases h with h | ⟨h, _⟩ <;> omega

lemma covers_of_succ {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (h : sectionLT crown x y) (hxy : y.1.val = x.1.val + 1) : Covers crown x y := by
  refine ⟨h, ?_⟩
  rintro ⟨z, h1, h2⟩
  have := lt_of_sectionLT h1
  have := lt_of_sectionLT h2
  omega

lemma covers_of_two {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (hxy : y.1.val = x.1.val + 2)
    (hno : ∀ z : Point n, z.1.val = x.1.val + 1 → sectionLT crown x z →
      sectionLT crown z y → False) : Covers crown x y := by
  refine ⟨Or.inl (by omega), ?_⟩
  rintro ⟨z, h1, h2⟩
  have := lt_of_sectionLT h1
  have := lt_of_sectionLT h2
  exact hno z (by omega) h1 h2

lemma sectionLT_succ_true {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (hxy : x.1.val + 1 = y.1.val) (hc : crown x.1.val = true) (hne : x.2 ≠ y.2) :
    sectionLT crown x y := by
  refine Or.inr ⟨hxy, ?_⟩
  rw [if_pos hc]
  exact hne

lemma sectionLT_succ_false {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (hxy : x.1.val + 1 = y.1.val) (hc : crown x.1.val = false) (he : x.2 = y.2) :
    sectionLT crown x y := by
  refine Or.inr ⟨hxy, ?_⟩
  rw [if_neg (by simp [hc])]
  exact he

lemma snd_ne_of_sectionLT_true {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (h : sectionLT crown x y) (hxy : y.1.val ≤ x.1.val + 1) (hc : crown x.1.val = true) :
    x.2 ≠ y.2 := by
  rcases h with h | ⟨_, h⟩
  · omega
  · rw [if_pos hc] at h
    exact h

lemma snd_eq_of_sectionLT_false {n : ℕ} {crown : ℕ → Bool} {x y : Point n}
    (h : sectionLT crown x y) (hxy : y.1.val ≤ x.1.val + 1) (hc : crown x.1.val = false) :
    x.2 = y.2 := by
  rcases h with h | ⟨_, h⟩
  · omega
  · rw [if_neg (by simp [hc])] at h
    exact h

end OMAHelper

open OMA.S_arxiv_2510_05640

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05640.main := by
  intro n crown hn h0 hlast
  constructor
  · rintro ⟨⟨i, hi⟩, c⟩
    obtain ⟨hc1, hc2, hc12⟩ := OMAHelper.fin3 c
    by_cases hin : i = n
    · apply OMAHelper.not_existsUnique_of_none
      intro y hy
      have h1 : i < y.1.val := OMAHelper.lt_of_sectionLT hy.1
      have h2 := y.1.isLt
      omega
    · have hi' : i + 1 < n + 1 := by omega
      cases hcr : crown i with
      | true =>
        refine OMAHelper.not_existsUnique_of_two
          ((⟨i + 1, hi'⟩, c + 1) : Point n) ((⟨i + 1, hi'⟩, c + 2) : Point n) ?_ ?_ ?_
        · intro h
          exact hc12 (congrArg Prod.snd h)
        · exact OMAHelper.covers_of_succ
            (OMAHelper.sectionLT_succ_true rfl hcr (fun h => hc1 h.symm)) rfl
        · exact OMAHelper.covers_of_succ
            (OMAHelper.sectionLT_succ_true rfl hcr (fun h => hc2 h.symm)) rfl
      | false =>
        have hi2 : i + 2 < n + 1 := by
          by_contra hcon
          have hlast' : crown i = true := by
            rw [show i = n - 1 by omega]
            exact hlast
          exact absurd (hcr.symm.trans hlast') (by decide)
        have hy1 : Covers crown ((⟨i, hi⟩, c) : Point n) ((⟨i + 1, hi'⟩, c) : Point n) :=
          OMAHelper.covers_of_succ (OMAHelper.sectionLT_succ_false rfl hcr rfl) rfl
        cases hcr2 : crown (i + 1) with
        | true =>
          refine OMAHelper.not_existsUnique_of_two
            ((⟨i + 1, hi'⟩, c) : Point n) ((⟨i + 2, hi2⟩, c) : Point n) ?_ hy1 ?_
          · intro h
            have h' : i + 1 = i + 2 := congrArg (fun p : Point n => p.1.val) h
            omega
          · refine OMAHelper.covers_of_two rfl ?_
            intro z hz h1 h2
            have hz' : z.1.val = i + 1 := hz
            have e1 : c = z.2 := OMAHelper.snd_eq_of_sectionLT_false h1 (le_of_eq hz) hcr
            have e2 : z.2 ≠ c := OMAHelper.snd_ne_of_sectionLT_true h2
              (by show i + 2 ≤ z.1.val + 1; omega) (by rw [hz']; exact hcr2)
            exact e2 e1.symm
        | false =>
          refine OMAHelper.not_existsUnique_of_two
            ((⟨i + 1, hi'⟩, c) : Point n) ((⟨i + 2, hi2⟩, c + 1) : Point n) ?_ hy1 ?_
          · intro h
            have h' : i + 1 = i + 2 := congrArg (fun p : Point n => p.1.val) h
            omega
          · refine OMAHelper.covers_of_two rfl ?_
            intro z hz h1 h2
            have hz' : z.1.val = i + 1 := hz
            have e1 : c = z.2 := OMAHelper.snd_eq_of_sectionLT_false h1 (le_of_eq hz) hcr
            have e2 : z.2 = c + 1 := OMAHelper.snd_eq_of_sectionLT_false h2
              (by show i + 2 ≤ z.1.val + 1; omega) (by rw [hz']; exact hcr2)
            exact hc1 (e1.trans e2).symm
  · rintro ⟨⟨j, hj⟩, c⟩
    obtain ⟨hc1, hc2, hc12⟩ := OMAHelper.fin3 c
    by_cases hj0 : j = 0
    · apply OMAHelper.not_existsUnique_of_none
      intro y hy
      have h1 : y.1.val < j := OMAHelper.lt_of_sectionLT hy.1
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hk : k < n + 1 := by omega
      cases hcr : crown k with
      | true =>
        refine OMAHelper.not_existsUnique_of_two
          ((⟨k, hk⟩, c + 1) : Point n) ((⟨k, hk⟩, c + 2) : Point n) ?_ ?_ ?_
        · intro h
          exact hc12 (congrArg Prod.snd h)
        · exact OMAHelper.covers_of_succ
            (OMAHelper.sectionLT_succ_true rfl hcr hc1) rfl
        · exact OMAHelper.covers_of_succ
            (OMAHelper.sectionLT_succ_true rfl hcr hc2) rfl
      | false =>
        have hk0 : k ≠ 0 := by
          rintro rfl
          exact absurd (hcr.symm.trans h0) (by decide)
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have hm : m < n + 1 := by omega
        have hy1 : Covers crown ((⟨m + 1, hk⟩, c) : Point n)
            ((⟨m + 1 + 1, hj⟩, c) : Point n) :=
          OMAHelper.covers_of_succ (OMAHelper.sectionLT_succ_false rfl hcr rfl) rfl
        cases hcr2 : crown m with
        | true =>
          refine OMAHelper.not_existsUnique_of_two
            ((⟨m + 1, hk⟩, c) : Point n) ((⟨m, hm⟩, c) : Point n) ?_ hy1 ?_
          · intro h
            have h' : m + 1 = m := congrArg (fun p : Point n => p.1.val) h
            omega
          · refine OMAHelper.covers_of_two rfl ?_
            intro z hz h1 h2
            have hz' : z.1.val = m + 1 := hz
            have e1 : c ≠ z.2 := OMAHelper.snd_ne_of_sectionLT_true h1 (le_of_eq hz) hcr2
            have e2 : z.2 = c := OMAHelper.snd_eq_of_sectionLT_false h2
              (by show m + 1 + 1 ≤ z.1.val + 1; omega) (by rw [hz']; exact hcr)
            exact e1 e2.symm
        | false =>
          refine OMAHelper.not_existsUnique_of_two
            ((⟨m + 1, hk⟩, c) : Point n) ((⟨m, hm⟩, c + 1) : Point n) ?_ hy1 ?_
          · intro h
            have h' : m + 1 = m := congrArg (fun p : Point n => p.1.val) h
            omega
          · refine OMAHelper.covers_of_two rfl ?_
            intro z hz h1 h2
            have hz' : z.1.val = m + 1 := hz
            have e1 : c + 1 = z.2 := OMAHelper.snd_eq_of_sectionLT_false h1 (le_of_eq hz) hcr2
            have e2 : z.2 = c := OMAHelper.snd_eq_of_sectionLT_false h2
              (by show m + 1 + 1 ≤ z.1.val + 1; omega) (by rw [hz']; exact hcr)
            exact hc1 (e1.trans e2)
