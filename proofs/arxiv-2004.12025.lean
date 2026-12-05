import OMAStatements.S_arxiv_2004_12025

namespace OMA.Aux
open OMA.S_arxiv_2004_12025

lemma reg_self (χ : ℝ → ℝ) (a : ℝ) : regularize χ a a = a := by
  unfold regularize; simp

lemma reg_bounds (χ : ℝ → ℝ) (hb : ∀ s, χ s ∈ Set.Icc (-1) 1) (a b : ℝ) (h : a ≤ b) :
    a ≤ regularize χ a b ∧ regularize χ a b ≤ b := by
  unfold regularize
  obtain ⟨h1, h2⟩ := hb ((b + a) / (b - a))
  have h3 : 0 ≤ b - a := by linarith
  constructor <;> nlinarith [mul_nonneg h3 (by linarith : (0:ℝ) ≤ χ ((b + a) / (b - a)) + 1),
    mul_nonneg h3 (by linarith : (0:ℝ) ≤ 1 - χ ((b + a) / (b - a)))]

lemma reg_left (χ : ℝ → ℝ) (hb : ∀ s, χ s ∈ Set.Icc (-1) 1)
    (hm : ∀ s ≤ -1, χ s = -1) (hl : ∀ s ∈ Set.Icc (-1) 0, χ s ≤ s)
    (a y : ℝ) (ha : a < 0) (hy : a ≤ y) (hy2 : y ≤ -a) :
    a ≤ regularize χ a y ∧ regularize χ a y ≤ a + max y 0 := by
  refine ⟨(reg_bounds χ hb a y hy).1, ?_⟩
  rcases eq_or_lt_of_le hy with h | h
  · subst h; rw [reg_self]; linarith [le_max_right a 0]
  have hp : 0 < y - a := by linarith
  have key : (y - a) * ((y + a) / (y - a)) = y + a := by field_simp
  rcases le_or_gt y 0 with hy0 | hy0
  · have : (y + a) / (y - a) ≤ -1 := by
      rw [div_le_iff₀ hp]; linarith
    unfold regularize; rw [hm _ this]; linarith [le_max_right y 0]
  · have t1 : -1 ≤ (y + a) / (y - a) := by rw [le_div_iff₀ hp]; linarith
    have t2 : (y + a) / (y - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    have := hl _ ⟨t1, t2⟩
    unfold regularize
    nlinarith [mul_le_mul_of_nonneg_left this hp.le, le_max_left y 0]

lemma reg_right (χ : ℝ → ℝ) (hb : ∀ s, χ s ∈ Set.Icc (-1) 1)
    (hp1 : ∀ s ≥ 1, χ s = 1) (hr : ∀ s ∈ Set.Icc 0 1, s ≤ χ s)
    (y b : ℝ) (hb0 : 0 < b) (hy : y ≤ b) (hy2 : -b ≤ y) :
    b - max (-y) 0 ≤ regularize χ y b ∧ regularize χ y b ≤ b := by
  refine ⟨?_, (reg_bounds χ hb y b hy).2⟩
  rcases eq_or_lt_of_le hy with h | h
  · subst h; rw [reg_self]; linarith [le_max_right (-y) 0]
  have hp : 0 < b - y := by linarith
  have key : (b - y) * ((b + y) / (b - y)) = b + y := by field_simp
  rcases le_or_gt 0 y with hy0 | hy0
  · have : 1 ≤ (b + y) / (b - y) := by
      rw [le_div_iff₀ hp]; linarith
    unfold regularize; rw [hp1 _ this]; linarith [le_max_right (-y) 0]
  · have t1 : (b + y) / (b - y) ≤ 1 := by rw [div_le_iff₀ hp]; linarith
    have t2 : 0 ≤ (b + y) / (b - y) := div_nonneg (by linarith) hp.le
    have := hr _ ⟨t2, t1⟩
    unfold regularize
    nlinarith [mul_le_mul_of_nonneg_left this hp.le, le_max_left (-y) 0]

end OMA.Aux

open OMA.S_arxiv_2004_12025 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12025.main := by
  intro χ _ hodd hb hm hp1 _ hl hr z xs
  have h0 : χ 0 = 0 := by have := hodd 0; simp at this; linarith
  rcases hmin : xs.min? with _ | a
  · have : xs = [] := List.min?_eq_none_iff.mp hmin
    subst this
    simp [multiplier, OMA.Aux.reg_self]; linarith [abs_nonneg z]
  · rcases hmax : xs.max? with _ | b
    · have : xs = [] := List.max?_eq_none_iff.mp hmax
      subst this; simp at hmin
    have hmin' : (z::xs).min? = some (min z a) := by simp [List.min?_cons, hmin]
    have hmax' : (z::xs).max? = some (max z b) := by simp [List.max?_cons, hmax]
    have hab : a ≤ b := by
      obtain ⟨_, hall⟩ := List.min?_eq_some_iff.mp hmin
      exact hall b (List.max?_eq_some_iff.mp hmax).1
    simp only [multiplier, hmin, hmax, hmin', hmax']
    have Bab := OMA.Aux.reg_bounds χ hb a b hab
    rcases le_or_gt a z with haz | haz
    · rcases le_or_gt z b with hzb | hzb
      · rw [min_eq_right haz, max_eq_right hzb]; simp
      · rw [min_eq_right haz, max_eq_left hzb.le]
        have Baz := OMA.Aux.reg_bounds χ hb a z haz
        by_cases hc : -|z| ≤ a
        · rw [abs_le]; constructor <;> cases abs_cases z <;> linarith
        · push Not at hc
          have hz := neg_abs_le z
          have hz2 := le_abs_self z
          have L1 := OMA.Aux.reg_left χ hb hm hl a b (by linarith) hab (by linarith)
          have L2 := OMA.Aux.reg_left χ hb hm hl a z (by linarith) haz (by linarith)
          rw [abs_le]; constructor <;>
            nlinarith [max_le_iff.mpr ⟨hz2, abs_nonneg z⟩, le_max_left b 0, le_max_right b 0,
              max_le_max_right 0 hzb.le]
    · rw [min_eq_left haz.le, max_eq_right (by linarith : z ≤ b)]
      have Bzb := OMA.Aux.reg_bounds χ hb z b (by linarith)
      by_cases hc : b ≤ |z|
      · rw [abs_le]; constructor <;> cases abs_cases z <;> linarith
      · push Not at hc
        have hz := neg_abs_le z
        have hz2 := neg_le_abs z
        have L1 := OMA.Aux.reg_right χ hb hp1 hr a b (by linarith) hab (by linarith)
        have L2 := OMA.Aux.reg_right χ hb hp1 hr z b (by linarith) (by linarith) (by linarith)
        rw [abs_le]; constructor <;>
          nlinarith [max_le_iff.mpr ⟨hz2, abs_nonneg z⟩, le_max_left (-a) 0, le_max_right (-a) 0,
            max_le_max_right 0 (by linarith : -a ≤ -z)]
