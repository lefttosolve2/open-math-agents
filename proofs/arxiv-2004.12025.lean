import OMAStatements.S_arxiv_2004_12025

namespace OMA.P_arxiv_2004_12025

open OMA.S_arxiv_2004_12025 Set
open scoped ContDiff

private lemma regularize_self (χ : ℝ → ℝ) (a : ℝ) : regularize χ a a = a := by
  dsimp only [regularize]
  ring

private lemma regularize_neg (χ : ℝ → ℝ) (hodd : Function.Odd χ) (a b : ℝ) :
    regularize χ (-b) (-a) = -regularize χ a b := by
  dsimp only [regularize]
  have h1 : (-a + -b) / (-a - -b) = -((b + a) / (b - a)) := by ring
  rw [h1, hodd]
  ring

private lemma regularize_of_nonneg (χ : ℝ → ℝ) (hge : ∀ s ≥ 1, χ s = 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : regularize χ a b = b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact regularize_self χ a
  · dsimp only [regularize]
    have hge1 : 1 ≤ (b + a) / (b - a) := by
      rw [one_le_div (by linarith)]; linarith
    rw [hge _ hge1]
    ring

private lemma regularize_of_nonpos (χ : ℝ → ℝ) (hle : ∀ s ≤ -1, χ s = -1) {a b : ℝ}
    (hb : b ≤ 0) (hab : a ≤ b) : regularize χ a b = a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact regularize_self χ a
  · dsimp only [regularize]
    have hle1 : (b + a) / (b - a) ≤ -1 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [hle _ hle1]
    ring

private lemma regularize_right_lip {χ : ℝ → ℝ} (hcd : ContDiff ℝ ∞ χ)
    (hIcc : ∀ s, χ s ∈ Icc (-1) 1)
    (hderiv : ∀ s, deriv χ s ∈ Icc 0 2)
    (hneg : ∀ s ∈ Icc (-1) 0, χ s ≤ s)
    {a b₁ b₂ : ℝ} (ha : a < 0) (hb1 : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    |regularize χ a b₂ - regularize χ a b₁| ≤ 2 * (b₂ - b₁) := by
  have hdiff : ∀ t ∈ Icc b₁ b₂,
      HasDerivAt (fun x => regularize χ a x)
        ((1 + χ ((t + a) / (t - a)) + (1 - (t + a) / (t - a)) * deriv χ ((t + a) / (t - a))) / 2) t := by
    intro t ht
    have hta : t - a ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun x : ℝ => (x + a) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).add_const a).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => (x - a) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).sub_const a).div_const 2
    have hq : HasDerivAt (fun x : ℝ => (x + a) / (x - a)) ((-2 * a) / (t - a) ^ 2) t := by
      have := ((hasDerivAt_id t).add_const a).div ((hasDerivAt_id t).sub_const a) hta
      exact this.congr_deriv (by dsimp only [id_eq]; ring)
    have hχd : HasDerivAt χ (deriv χ ((t + a) / (t - a))) ((t + a) / (t - a)) :=
      (hcd.differentiable (by norm_num) _).hasDerivAt
    have hcomp := hχd.comp t hq
    have htot := h1.fun_add (h2.fun_mul hcomp)
    refine htot.congr_deriv ?_
    dsimp only [Function.comp_apply]
    have h1ms : 1 - (t + a) / (t - a) = -2 * a / (t - a) := by
      field_simp [hta]; ring
    rw [h1ms]
    field_simp [hta]
    ring
  have hbound : ∀ t ∈ Icc b₁ b₂,
      ‖(1 + χ ((t + a) / (t - a)) + (1 - (t + a) / (t - a)) * deriv χ ((t + a) / (t - a))) / 2‖ ≤ 2 := by
    intro t ht
    set s : ℝ := (t + a) / (t - a)
    have hta_pos : 0 < t - a := by linarith [ht.1]
    have hs_ge : -1 ≤ s := by
      dsimp only [s]; rw [le_div_iff₀ hta_pos]; linarith [ht.1]
    have hs_le : s ≤ 1 := by
      dsimp only [s]; rw [div_le_iff₀ hta_pos]; linarith [ht.1]
    have hχ_mem := hIcc s
    have hd_mem := hderiv s
    have hlow : 0 ≤ 1 + χ s + (1 - s) * deriv χ s := by
      have : 0 ≤ (1 - s) * deriv χ s := mul_nonneg (by linarith) hd_mem.1
      linarith [hχ_mem.1]
    have hhigh : 1 + χ s + (1 - s) * deriv χ s ≤ 4 := by
      by_cases hs0 : s ≤ 0
      · have hχs : χ s ≤ s := hneg s ⟨hs_ge, hs0⟩
        have : (1 - s) * deriv χ s ≤ (1 - s) * 2 :=
          mul_le_mul_of_nonneg_left hd_mem.2 (by linarith)
        linarith
      · have : (1 - s) * deriv χ s ≤ (1 - s) * 2 :=
          mul_le_mul_of_nonneg_left hd_mem.2 (by linarith)
        linarith [hχ_mem.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => regularize χ a x)
    (f' := fun t => (1 + χ ((t + a) / (t - a)) + (1 - (t + a) / (t - a)) * deriv χ ((t + a) / (t - a))) / 2)
    (s := Icc b₁ b₂) (C := 2)
    (fun t ht => (hdiff t ht).hasDerivWithinAt) hbound (convex_Icc b₁ b₂)
    (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hb)] using hmv

private lemma regularize_right_step {χ : ℝ → ℝ} (hcd : ContDiff ℝ ∞ χ)
    (hIcc : ∀ s, χ s ∈ Icc (-1) 1) (hle : ∀ s ≤ -1, χ s = -1) (hge : ∀ s ≥ 1, χ s = 1)
    (hderiv : ∀ s, deriv χ s ∈ Icc 0 2) (hneg : ∀ s ∈ Icc (-1) 0, χ s ≤ s)
    {a b z : ℝ} (hab : a ≤ b) (hbz : b ≤ z) :
    |regularize χ a z - regularize χ a b| ≤ 2 * |z| := by
  by_cases ha0 : 0 ≤ a
  · rw [regularize_of_nonneg χ hge ha0 (hab.trans hbz), regularize_of_nonneg χ hge ha0 hab]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · push Not at ha0
    by_cases hz0 : z ≤ 0
    · rw [regularize_of_nonpos χ hle hz0 (hab.trans hbz),
        regularize_of_nonpos χ hle (hbz.trans hz0) hab, sub_self, abs_zero]
      positivity
    · push Not at hz0
      by_cases hb0 : 0 ≤ b
      · have h := regularize_right_lip hcd hIcc hderiv hneg ha0 hb0 hbz
        rw [abs_of_pos hz0]
        linarith
      · push Not at hb0
        have h1 : regularize χ a b = regularize χ a 0 := by
          rw [regularize_of_nonpos χ hle hb0.le hab, regularize_of_nonpos χ hle le_rfl ha0.le]
        rw [h1]
        have h := regularize_right_lip hcd hIcc hderiv hneg ha0 le_rfl hz0.le
        rw [sub_zero] at h
        rw [abs_of_pos hz0]
        exact h

private lemma list_min_max_cons (z : ℝ) (xs : List ℝ) (a b : ℝ)
    (hmin : xs.min? = some a) (hmax : xs.max? = some b) :
    (z :: xs).min? = some (min z a) ∧ (z :: xs).max? = some (max z b) := by
  constructor
  · rw [List.min?_cons, hmin]; rfl
  · rw [List.max?_cons, hmax]; rfl

theorem solution : type_of% @OMA.S_arxiv_2004_12025.main := by
  intro χ hcd hodd hIcc hle hge hderiv hneg _ z xs
  cases hxs : xs with
  | nil =>
    dsimp only [multiplier]
    simp only [List.min?_nil, List.max?_nil, List.min?_cons, List.max?_cons,
      Option.elim_none, regularize_self, sub_zero]
    linarith [abs_nonneg z]
  | cons x rest =>
    cases hmin : (x :: rest).min? with
    | none => simp at hmin
    | some a =>
      cases hmax : (x :: rest).max? with
      | none => simp at hmax
      | some b =>
        have hab : a ≤ b := by
          have ha_mem : a ∈ x :: rest := List.min?_mem hmin
          exact (List.max?_eq_some_iff.mp hmax).2 a ha_mem
        have ⟨hmin', hmax'⟩ := list_min_max_cons z (x :: rest) a b hmin hmax
        dsimp only [multiplier]
        rw [hmin, hmax, hmin', hmax']
        dsimp only
        by_cases hzb : b ≤ z
        · have h1 : min z a = a := min_eq_right (hab.trans hzb)
          have h2 : max z b = z := max_eq_left hzb
          rw [h1, h2]
          exact regularize_right_step hcd hIcc hle hge hderiv hneg hab hzb
        · push Not at hzb
          by_cases hza : z ≤ a
          · have h1 : min z a = z := min_eq_left hza
            have h2 : max z b = b := max_eq_right hzb.le
            rw [h1, h2]
            have hsym1 : regularize χ z b = -regularize χ (-b) (-z) := by
              rw [regularize_neg χ hodd z b, neg_neg]
            have hsym2 : regularize χ a b = -regularize χ (-b) (-a) := by
              rw [regularize_neg χ hodd a b, neg_neg]
            rw [hsym1, hsym2]
            have heq : -regularize χ (-b) (-z) - -regularize χ (-b) (-a) =
                -(regularize χ (-b) (-z) - regularize χ (-b) (-a)) := by ring
            rw [heq, abs_neg]
            have hstep := regularize_right_step hcd hIcc hle hge hderiv hneg
              (neg_le_neg hab) (neg_le_neg hza)
            rwa [abs_neg] at hstep
          · push Not at hza
            have h1 : min z a = a := min_eq_right hza.le
            have h2 : max z b = b := max_eq_right hzb.le
            rw [h1, h2, sub_self, abs_zero]
            positivity

end OMA.P_arxiv_2004_12025

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12025.main :=
  OMA.P_arxiv_2004_12025.solution
