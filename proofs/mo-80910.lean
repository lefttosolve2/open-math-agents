import OMAStatements.S_mo_80910
import Mathlib

-- Disproof with A = ∅ and the non-convex domain D = {re < 0} ∪ {im > 10} ∪ {re > 0}
-- (the plane minus the slit re = 0, im ≤ 10). A path in D from -1 to 1 crosses re = 0 at a
-- point with im > 10, so its length exceeds 10 > dist(-1, 1) + 1.

open Set MeasureTheory

open OMA.S_mo_80910 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80910.main) := by
  intro H
  set D : Set ℂ := ({z : ℂ | z.re < 0} ∪ {z : ℂ | 10 < z.im}) ∪ {z : ℂ | 0 < z.re} with hDdef
  have hD : Domain D := by
    refine ⟨?_, ⟨⟨-1, by simp [D]⟩, ?_⟩, ⟨-1, by simp [D]⟩⟩
    · exact ((isOpen_lt Complex.continuous_re continuous_const).union
        (isOpen_lt continuous_const Complex.continuous_im)).union
        (isOpen_lt continuous_const Complex.continuous_re)
    · have h1 : IsPreconnected ({z : ℂ | z.re < 0} ∪ {z : ℂ | 10 < z.im}) :=
        IsPreconnected.union (⟨-1, 11⟩ : ℂ) (by simp) (by norm_num)
          (convex_halfSpace_re_lt 0).isPreconnected (convex_halfSpace_im_gt 10).isPreconnected
      exact IsPreconnected.union (⟨1, 11⟩ : ℂ) (by norm_num) (by simp) h1
        (convex_halfSpace_re_gt 0).isPreconnected
  have hA : NullProjections (∅ : Set ℂ) := by simp [NullProjections]
  obtain ⟨p, hpc, hp0, hp1, hpD, hvar⟩ :=
    H D ∅ hD (empty_subset _) hA (-1) 1 (by simp [D]) (by simp [D]) 1 one_pos
  have hcont : ContinuousOn (fun t => (p t).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn hpc
  obtain ⟨t, ht, hre⟩ := intermediate_value_Icc zero_le_one hcont
    (show (0 : ℝ) ∈ Icc ((p 0).re) ((p 1).re) by rw [hp0, hp1]; norm_num)
  have hpt := (hpD t ht).1
  simp [D, hre] at hpt
  have he : edist (p 0) (p t) ≤ eVariationOn p (Icc 0 1) :=
    eVariationOn.edist_le p (left_mem_Icc.2 zero_le_one) ht
  rw [hp0] at he
  have hd : (3 : ℝ) < dist (-1 : ℂ) (p t) := by
    rw [Complex.dist_eq]
    have := Complex.abs_im_le_norm (-1 - p t)
    simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, zero_sub, abs_neg] at this
    have := le_abs_self (p t).im
    linarith
  have h3 : dist (-1 : ℂ) 1 + 1 = 3 := by
    rw [Complex.dist_eq]
    norm_num
  have hlt : ENNReal.ofReal (dist (-1 : ℂ) 1 + 1) < edist (-1 : ℂ) (p t) := by
    rw [h3, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hd
  exact absurd (he.trans hvar) (not_le.2 hlt)
