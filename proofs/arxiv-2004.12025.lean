import OMAStatements.S_arxiv_2004_12025
import Mathlib

namespace OMA.P_arxiv_2004_12025

open OMA.S_arxiv_2004_12025

lemma bracket (χ : ℝ → ℝ)
    (hI : ∀ s, χ s ∈ Set.Icc (-1 : ℝ) 1)
    (hm : ∀ s ≤ -1, χ s = -1)
    (hp : ∀ s ≥ 1, χ s = 1)
    (hneg : ∀ s ∈ Set.Icc (-1 : ℝ) 0, χ s ≤ s)
    (hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≤ χ s)
    (a b : ℝ) (hab : a ≤ b) :
    (0 ≤ a ∧ regularize χ a b = b) ∨ (b ≤ 0 ∧ regularize χ a b = a) ∨
    (a ≤ 0 ∧ 0 ≤ b ∧ 0 ≤ b + a ∧ b + a ≤ regularize χ a b ∧ regularize χ a b ≤ b) ∨
    (a ≤ 0 ∧ 0 ≤ b ∧ b + a ≤ 0 ∧ a ≤ regularize χ a b ∧ regularize χ a b ≤ b + a) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h
    have hF : regularize χ a a = a := by simp [regularize]
    rcases le_total 0 a with h0 | h0
    · left; exact ⟨h0, hF⟩
    · right; left; exact ⟨h0, hF⟩
  · have hd : 0 < b - a := by linarith
    have hs : (b - a) / 2 * ((b + a) / (b - a)) = (b + a) / 2 := by field_simp
    have hF : regularize χ a b = (b + a) / 2 + (b - a) / 2 * χ ((b + a) / (b - a)) := rfl
    generalize (b + a) / (b - a) = s at hs hF
    have hd2 : (0 : ℝ) ≤ (b - a) / 2 := by linarith
    rcases le_or_gt 0 a with h0 | h0
    · left
      refine ⟨h0, ?_⟩
      have h1 : 1 ≤ s := by
        by_contra hlt
        push_neg at hlt
        nlinarith
      rw [hF, hp s h1]; ring
    · rcases le_or_gt b 0 with hb | hb
      · right; left
        refine ⟨hb, ?_⟩
        have h1 : s ≤ -1 := by
          by_contra hlt
          push_neg at hlt
          nlinarith
        rw [hF, hm s h1]; ring
      · right; right
        rcases le_total 0 (b + a) with hs0 | hs0
        · left
          have h1 : 0 ≤ s := by
            by_contra hlt
            push_neg at hlt
            nlinarith
          have h2 : s ≤ 1 := by
            by_contra hlt
            push_neg at hlt
            nlinarith
          have h3 := hpos s ⟨h1, h2⟩
          have h4 := (hI s).2
          refine ⟨h0.le, hb.le, hs0, ?_, ?_⟩
          · rw [hF]; nlinarith [mul_le_mul_of_nonneg_left h3 hd2]
          · rw [hF]; nlinarith [mul_le_mul_of_nonneg_left h4 hd2]
        · right
          have h1 : s ≤ 0 := by
            by_contra hlt
            push_neg at hlt
            nlinarith
          have h2 : -1 ≤ s := by
            by_contra hlt
            push_neg at hlt
            nlinarith
          have h3 := hneg s ⟨h2, h1⟩
          have h4 := (hI s).1
          refine ⟨h0.le, hb.le, hs0, ?_, ?_⟩
          · rw [hF]; nlinarith [mul_le_mul_of_nonneg_left h4 hd2]
          · rw [hF]; nlinarith [mul_le_mul_of_nonneg_left h3 hd2]

lemma key (χ : ℝ → ℝ)
    (hI : ∀ s, χ s ∈ Set.Icc (-1 : ℝ) 1)
    (hm : ∀ s ≤ -1, χ s = -1)
    (hp : ∀ s ≥ 1, χ s = 1)
    (hneg : ∀ s ∈ Set.Icc (-1 : ℝ) 0, χ s ≤ s)
    (hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≤ χ s)
    (a b : ℝ) (hab : a ≤ b) (z : ℝ) :
    |regularize χ (min z a) (max z b) - regularize χ a b| ≤ 2 * |z| := by
  rcases lt_or_ge b z with hbz | hzb
  · rw [min_eq_right (by linarith : a ≤ z), max_eq_left hbz.le]
    have h1 := bracket χ hI hm hp hneg hpos a b hab
    have h2 := bracket χ hI hm hp hneg hpos a z (by linarith)
    rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
      (rw [abs_le]; constructor <;> cases abs_cases z <;> linarith)
  · rcases lt_or_ge z a with hza | haz
    · rw [min_eq_left hza.le, max_eq_right hzb]
      have h1 := bracket χ hI hm hp hneg hpos a b hab
      have h2 := bracket χ hI hm hp hneg hpos z b (by linarith)
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
        (rw [abs_le]; constructor <;> cases abs_cases z <;> linarith)
    · rw [min_eq_right haz, max_eq_right hzb]
      simp

lemma minmax (xs : List ℝ) (h : xs ≠ []) :
    ∃ a b, a ≤ b ∧ xs.min? = some a ∧ xs.max? = some b := by
  induction xs with
  | nil => exact absurd rfl h
  | cons x t ih =>
    rcases t with _ | ⟨y, t'⟩
    · exact ⟨x, x, le_refl _, by simp, by simp⟩
    · obtain ⟨a, b, hab, ha, hb⟩ := ih (by simp)
      refine ⟨min x a, max x b, ?_, ?_, ?_⟩
      · exact le_trans (min_le_right _ _) (le_trans hab (le_max_right _ _))
      · rw [List.min?_cons, ha]; rfl
      · rw [List.max?_cons, hb]; rfl

end OMA.P_arxiv_2004_12025

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12025.main := by
  intro χ _ _ hI hm hp _ hneg hpos z xs
  by_cases hxs : xs = []
  · subst hxs
    have h1 : OMA.S_arxiv_2004_12025.multiplier χ [] = 0 := by simp [OMA.S_arxiv_2004_12025.multiplier]
    have h2 : OMA.S_arxiv_2004_12025.multiplier χ [z] = z := by simp [OMA.S_arxiv_2004_12025.multiplier, OMA.S_arxiv_2004_12025.regularize]
    rw [h1, h2]
    have := abs_nonneg z
    simp only [sub_zero]
    linarith
  · obtain ⟨a, b, hab, ha, hb⟩ := OMA.P_arxiv_2004_12025.minmax xs hxs
    have h1 : OMA.S_arxiv_2004_12025.multiplier χ xs = OMA.S_arxiv_2004_12025.regularize χ a b := by
      simp only [OMA.S_arxiv_2004_12025.multiplier, ha, hb]
    have ha' : (z :: xs).min? = some (min z a) := by
      rw [List.min?_cons, ha]; rfl
    have hb' : (z :: xs).max? = some (max z b) := by
      rw [List.max?_cons, hb]; rfl
    have h2 : OMA.S_arxiv_2004_12025.multiplier χ (z :: xs) = OMA.S_arxiv_2004_12025.regularize χ (min z a) (max z b) := by
      simp only [OMA.S_arxiv_2004_12025.multiplier, ha', hb']
    rw [h1, h2]
    exact OMA.P_arxiv_2004_12025.key χ hI hm hp hneg hpos a b hab z
