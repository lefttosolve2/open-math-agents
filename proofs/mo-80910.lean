import OMAStatements.S_mo_80910
import Mathlib

open OMA.S_mo_80910 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80910.main) := by
  intro h
  have hsc : StarConvex ℝ (1:ℂ) Complex.slitPlane := by
    intro z hz a b ha hb hab
    (first | simp only [Complex.mem_slitPlane_iff] at hz ⊢ | exact T9)
    (first | simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.one_re, Complex.one_im, smul_eq_mul] | exact T10)
    rcases hz with h1 | h1
    · left
      by_cases hr : z.re ≤ 1
      · nlinarith [mul_nonneg ha (sub_nonneg.2 hr), mul_nonneg hb h1.le]
      · push_neg at hr; nlinarith [mul_nonneg hb (sub_nonneg.2 hr.le)]
    · by_cases hb0 : b = 0
      · left; subst hb0; nlinarith
      · right; (first | simpa [hb0] using h1 | exact T18)
  have h1mem : (1:ℂ) ∈ Complex.slitPlane := by (first | simp [Complex.mem_slitPlane_iff] | exact T19)
  have hD : Domain Complex.slitPlane :=
    ⟨Complex.isOpen_slitPlane, ⟨⟨1, h1mem⟩, (isPreconnected_of_forall (1:ℂ) (fun y hy => ⟨segment ℝ 1 y, fun z ⟨a, b, ha, hb, hab, hz⟩ => hz ▸ hsc hy ha hb hab, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _, (convex_segment _ _).isPreconnected⟩))⟩, ⟨1, h1mem⟩⟩
  have hx : (⟨-1, 1⟩ : ℂ) ∈ Complex.slitPlane \ ∅ := by
    (first | simp [Complex.mem_slitPlane_iff] | exact T23)
  have hy : (⟨-1, -1⟩ : ℂ) ∈ Complex.slitPlane \ ∅ := by
    (first | simp [Complex.mem_slitPlane_iff] | exact T25)
  have hnull : NullProjections (∅ : Set ℂ) := by (first | simp [NullProjections] | exact T26)
  obtain ⟨p, hc, h0, h1, hmem, hv⟩ :=
    h Complex.slitPlane ∅ hD (Set.empty_subset _) hnull ⟨-1, 1⟩ ⟨-1, -1⟩ hx hy (1/2) (by norm_num)
  have hcim : ContinuousOn (fun t => (p t).im) (Set.Icc (0:ℝ) 1) :=
    Complex.continuous_im.comp_continuousOn hc
  have hivt := intermediate_value_Icc' (zero_le_one' ℝ) hcim
  have h0m : (0:ℝ) ∈ Set.Icc (p 1).im (p 0).im := by
    rw [h0, h1]; (first | simp | exact T33)
  obtain ⟨t, ht, hte⟩ := hivt h0m
  replace hte : (p t).im = 0 := hte
  have hpt := hmem t ht
  have hre : 0 < (p t).re := by
    have := hpt.1
    rw [Complex.mem_slitPlane_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd hte h
  have hsum := eVariationOn.sum_le (f := p) (s := Set.Icc (0:ℝ) 1) (n := 2)
    (u := fun i : ℕ => if i = 0 then (0:ℝ) else if i = 1 then t else 1)
    (monotone_nat_of_le_succ (by
      intro n
      rcases Nat.lt_or_ge n 2 with hn | hn
      · interval_cases n
        · (first | simp [ht.1] | exact T49)
        · (first | simp [ht.2] | exact T50)
      · have : n ≠ 0 := by omega
        have : n ≠ 1 := by omega
        (first | simp [this, ‹n ≠ 0›] | exact T53)))
    (by
      intro i
      split_ifs
      · (first | simp | exact T57)
      · exact ht
      · (first | simp | exact T59))
  have h2 : edist (p t) (p 0) + edist (p 1) (p t) ≤ eVariationOn p (Set.Icc (0:ℝ) 1) := by
    (first | simpa [Finset.sum_range_succ] using hsum | exact T61)
  have hle := h2.trans hv
  rw [h0, h1] at hle
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have key : ∀ w : ℂ, 0 < w.re → w.im = 0 → 1.4 < dist w ⟨-1,1⟩ ∧ 1.4 < dist w ⟨-1,-1⟩ := by
    intro w hw hi
    constructor
    · by_contra hh
      push_neg at hh
      have e : dist w ⟨-1,1⟩ ^ 2 = (w.re+1)^2 + (w.im-1)^2 := by
        rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]; simp <;> ring
      rw [hi] at e
      nlinarith [mul_le_mul hh hh dist_nonneg (by norm_num), dist_nonneg (x := w) (y := (⟨-1,1⟩:ℂ))]
    · by_contra hh
      push_neg at hh
      have e : dist w ⟨-1,-1⟩ ^ 2 = (w.re+1)^2 + (w.im+1)^2 := by
        rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]; simp <;> ring
      rw [hi] at e
      nlinarith [mul_le_mul hh hh dist_nonneg (by norm_num), dist_nonneg (x := w) (y := (⟨-1,-1⟩:ℂ))]
  have hxy : dist (⟨-1,1⟩:ℂ) ⟨-1,-1⟩ = 2 := by
    rw [Complex.dist_eq_re_im]
    norm_num
    try rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨k1, k2⟩ := key (p t) hre hte
  rw [hxy] at hle
  linarith [dist_comm (p t) (⟨-1,1⟩:ℂ), dist_comm (p t) (⟨-1,-1⟩:ℂ)]
