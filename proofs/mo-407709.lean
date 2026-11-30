import OMAStatements.S_mo_407709

open Set Filter Topology Metric MeasureTheory intervalIntegral
open scoped NNReal

namespace OMA.S_mo_407709.Disproof

private abbrev State := ℝ × ℝ × ℝ

private def Rval : ℝ := 300000
private def Tval : ℝ := 41

private def clampR (x : ℝ) : ℝ := max (-Rval) (min Rval x)

private def vecField (p : State) : State :=
  (clampR p.2.1, clampR p.2.2, -(clampR p.1) ^ 2)

private lemma Rval_pos : (0 : ℝ) < Rval := by norm_num [Rval]
private lemma Tval_pos : (0 : ℝ) < Tval := by norm_num [Tval]

private lemma abs_clampR_le (x : ℝ) : |clampR x| ≤ Rval := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num [Rval]) (min_le_left _ _)

private lemma clampR_eq_self {x : ℝ} (hx : |x| ≤ Rval) : clampR x = x := by
  rw [abs_le] at hx
  unfold clampR
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma clampR_neg (x : ℝ) : clampR (-x) = -clampR x := by
  unfold clampR
  by_cases h1 : x ≤ -Rval
  · have h2 : Rval ≤ -x := by linarith
    have h3 : -Rval ≤ Rval := by norm_num [Rval]
    rw [min_eq_left h2, max_eq_right h3, min_eq_right (by linarith), max_eq_left h1]
    ring
  · push Not at h1
    by_cases h2 : Rval ≤ x
    · have h3 : -x ≤ -Rval := by linarith
      have h4 : -Rval ≤ Rval := by norm_num [Rval]
      rw [min_eq_right (by linarith), max_eq_left h3, min_eq_left h2, max_eq_right h4]
    · push Not at h2
      rw [min_eq_right (by linarith), max_eq_right (by linarith),
          min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma clampR_nonpos {x : ℝ} (hx : x ≤ 0) : clampR x ≤ 0 := by
  unfold clampR
  exact max_le (by norm_num [Rval]) (le_trans (min_le_right _ _) hx)

private lemma clampR_le_one {x : ℝ} (hx : x ≤ 1) : clampR x ≤ 1 := by
  unfold clampR
  exact max_le (by norm_num [Rval]) (le_trans (min_le_right _ _) hx)

private lemma abs_min_sub_min_le (c x y : ℝ) : |min c x - min c y| ≤ |x - y| := by
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hx, min_eq_right hy]

private lemma abs_max_sub_max_le (c x y : ℝ) : |max c x - max c y| ≤ |x - y| := by
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _

private lemma abs_clampR_sub_le (x y : ℝ) : |clampR x - clampR y| ≤ |x - y| :=
  le_trans (abs_max_sub_max_le (-Rval) (min Rval x) (min Rval y)) (abs_min_sub_min_le Rval x y)

private lemma vecField_norm_le (p : State) : ‖vecField p‖ ≤ Rval ^ 2 := by
  have hR1 : (1 : ℝ) ≤ Rval := by norm_num [Rval]
  have hRR : Rval ≤ Rval ^ 2 := by nlinarith
  simp only [vecField, Prod.norm_def, Real.norm_eq_abs, abs_neg, abs_pow]
  refine max_le (le_trans (abs_clampR_le _) hRR) (max_le (le_trans (abs_clampR_le _) hRR) ?_)
  have h := abs_clampR_le p.1
  nlinarith [abs_nonneg (clampR p.1)]

private def Kval : ℝ≥0 := ⟨2 * Rval, by norm_num [Rval]⟩
private def Mval : ℝ≥0 := ⟨Rval ^ 2, by norm_num [Rval]⟩
private def Aval : ℝ≥0 := ⟨Rval ^ 2 * Tval, by norm_num [Rval, Tval]⟩

private lemma vecField_lipschitz : LipschitzWith Kval vecField := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  have hR1 : (1 : ℝ) ≤ 2 * Rval := by norm_num [Rval]
  have hK : (Kval : ℝ) = 2 * Rval := rfl
  rw [hK]
  simp only [vecField, Prod.dist_eq, Real.dist_eq]
  have hp1 : |p.1 - q.1| ≤ max |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|) := le_max_left _ _
  have hp2 : |p.2.1 - q.2.1| ≤ max |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hp3 : |p.2.2 - q.2.2| ≤ max |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hnonneg : 0 ≤ max |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|) :=
    le_trans (abs_nonneg _) hp1
  refine max_le ?_ (max_le ?_ ?_)
  · calc |clampR p.2.1 - clampR q.2.1|
      _ ≤ |p.2.1 - q.2.1| := abs_clampR_sub_le _ _
      _ ≤ 1 * max |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|) := by linarith
      _ ≤ 2 * Rval * max |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|) := by nlinarith
  · calc |clampR p.2.2 - clampR q.2.2|
      _ ≤ |p.2.2 - q.2.2| := abs_clampR_sub_le _ _
      _ ≤ 1 * max |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|) := by linarith
      _ ≤ 2 * Rval * max |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|) := by nlinarith
  · have hsq : |-(clampR p.1) ^ 2 - -(clampR q.1) ^ 2| =
        |clampR p.1 + clampR q.1| * |clampR p.1 - clampR q.1| := by
      have : -(clampR p.1) ^ 2 - -(clampR q.1) ^ 2 =
          -(clampR p.1 + clampR q.1) * (clampR p.1 - clampR q.1) := by ring
      rw [this, abs_mul, abs_neg]
    rw [hsq]
    have hsum : |clampR p.1 + clampR q.1| ≤ 2 * Rval := by
      calc |clampR p.1 + clampR q.1|
        _ ≤ |clampR p.1| + |clampR q.1| := abs_add_le _ _
        _ ≤ Rval + Rval := add_le_add (abs_clampR_le _) (abs_clampR_le _)
        _ = 2 * Rval := by ring
    calc |clampR p.1 + clampR q.1| * |clampR p.1 - clampR q.1|
      _ ≤ (2 * Rval) * |p.1 - q.1| :=
        mul_le_mul hsum (abs_clampR_sub_le _ _) (abs_nonneg _) (by positivity)
      _ ≤ (2 * Rval) * max |p.1 - q.1| (max |p.2.1 - q.2.1| |p.2.2 - q.2.2|) := by
        gcongr

private lemma exists_global_sol :
    ∃ α : ℝ → State, α 0 = (0, 1, 0) ∧
      ∀ t ∈ Icc (-Tval) Tval, HasDerivWithinAt α (vecField (α t)) (Icc (-Tval) Tval) t := by
  have hpl : IsPicardLindelof (fun _ : ℝ => vecField)
      (tmin := -Tval) (tmax := Tval)
      ⟨0, ⟨by norm_num [Tval], by norm_num [Tval]⟩⟩ (0, 1, 0) Aval 0 Mval Kval := by
    apply IsPicardLindelof.of_time_independent
    · intro x _; exact vecField_norm_le x
    · exact vecField_lipschitz.lipschitzOnWith
    · change Rval ^ 2 * max (Tval - 0) (0 - (-Tval)) ≤ Rval ^ 2 * Tval - 0
      rw [sub_zero, sub_neg_eq_add, zero_add, max_self, sub_zero]
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma mon_nonpos_of_derivWithin {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, ∃ d ≤ (0 : ℝ), HasDerivWithinAt f d (Icc a b) t) :
    ∀ t ∈ Icc a b, f t ≤ f a := by
  classical
  let df : ℝ → ℝ := fun x => if hx : x ∈ Icc a b then (hf x hx).choose else 0
  have hdf : ∀ x ∈ Icc a b, HasDerivWithinAt f (df x) (Icc a b) x := by
    intro x hx
    simp only [df, dif_pos hx]
    exact (hf x hx).choose_spec.2
  have hanti : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact HasDerivWithinAt.continuousOn hdf
    · intro x hx
      rw [interior_Icc] at hx
      have hopen : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
      exact ((hdf x (Ioo_subset_Icc_self hx)).hasDerivAt hopen).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hopen : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
      have hd := (hdf x (Ioo_subset_Icc_self hx)).hasDerivAt hopen
      rw [hd.deriv]
      simp only [df, dif_pos (Ioo_subset_Icc_self hx)]
      exact (hf x (Ioo_subset_Icc_self hx)).choose_spec.1
  intro t ht
  exact hanti ⟨le_rfl, hab⟩ ht ht.1

private lemma mon_nonneg_of_derivWithin {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, ∃ d ≥ (0 : ℝ), HasDerivWithinAt f d (Icc a b) t) :
    ∀ t ∈ Icc a b, f a ≤ f t := by
  have h := mon_nonpos_of_derivWithin (f := fun x => -f x) hab (fun t ht => by
    obtain ⟨d, hd, hfd⟩ := hf t ht
    exact ⟨-d, by linarith, hfd.neg⟩)
  intro t ht
  linarith [h t ht]

private lemma smoothBoundary_Ioo {L : ℝ} (hL : 0 < L) :
    SmoothBoundary (Ioo (-L) L) := by
  intro x hx
  rw [frontier_Ioo (by linarith)] at hx
  rcases hx with hx | hx
  · rw [hx]
    refine ⟨fun y => -L - y, (contDiff_const.sub contDiff_id).contDiffAt, by ring, ?_, ?_⟩
    · intro h0
      have hd : HasDerivAt (fun y : ℝ => -L - y) (-1) (-L) :=
        ((hasDerivAt_const (-L) (-L)).sub (hasDerivAt_id' (-L))).congr_deriv (by norm_num)
      have hf := hd.hasFDerivAt.fderiv
      rw [hf] at h0
      have h1 := congr_arg (fun f : ℝ →L[ℝ] ℝ => f 1) h0
      simp at h1
    · filter_upwards [Iio_mem_nhds (show -L < L by linarith)] with y hy
      simp only [mem_Ioo, mem_Iio] at hy ⊢
      constructor
      · intro h; linarith [h.1]
      · intro h; exact ⟨by linarith, hy⟩
  · rw [hx]
    refine ⟨fun y => y - L, (contDiff_id.sub contDiff_const).contDiffAt, by ring, ?_, ?_⟩
    · intro h0
      have hd : HasDerivAt (fun y : ℝ => y - L) 1 L :=
        ((hasDerivAt_id' L).sub (hasDerivAt_const L L)).congr_deriv (by norm_num)
      have hf := hd.hasFDerivAt.fderiv
      rw [hf] at h0
      have h1 := congr_arg (fun f : ℝ →L[ℝ] ℝ => f 1) h0
      simp at h1
    · filter_upwards [Ioi_mem_nhds (show -L < L by linarith)] with y hy
      simp only [mem_Ioo, mem_Ioi] at hy ⊢
      constructor
      · intro h; linarith [h.2]
      · intro h; exact ⟨hy, by linarith⟩

private lemma exists_odd_sol :
    ∃ (L : ℝ) (w w₁ w₂ : ℝ → ℝ),
      0 < L ∧ L < Tval ∧
      ContinuousOn w (Icc (-Tval) Tval) ∧
      (∀ t ∈ Icc (-Tval) Tval, w (-t) = -w t) ∧
      w L = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) L, 0 < w t) ∧
      (∀ t ∈ Ioo (-L) L, HasDerivAt w (w₁ t) t) ∧
      (∀ t ∈ Ioo (-L) L, HasDerivAt w₁ (w₂ t) t) ∧
      (∀ t ∈ Ioo (-L) L, HasDerivAt w₂ (-(w t) ^ 2) t) := by
  obtain ⟨α, hα0, hα'⟩ := exists_global_sol
  let w : ℝ → ℝ := fun t => (α t).1
  let w₁ : ℝ → ℝ := fun t => (α t).2.1
  let w₂ : ℝ → ℝ := fun t => (α t).2.2
  have hw0 : w 0 = 0 := congr_arg Prod.fst hα0
  have hw10 : w₁ 0 = 1 := congr_arg (fun p : State => p.2.1) hα0
  have hw20 : w₂ 0 = 0 := congr_arg (fun p : State => p.2.2) hα0
  have hw' : ∀ t ∈ Icc (-Tval) Tval, HasDerivWithinAt w (clampR (w₁ t)) (Icc (-Tval) Tval) t :=
    fun t ht => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t (hα' t ht)
  have hw1' : ∀ t ∈ Icc (-Tval) Tval, HasDerivWithinAt w₁ (clampR (w₂ t)) (Icc (-Tval) Tval) t :=
    fun t ht => ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t (hα' t ht)
  have hw2' : ∀ t ∈ Icc (-Tval) Tval, HasDerivWithinAt w₂ (-(clampR (w t)) ^ 2) (Icc (-Tval) Tval) t :=
    fun t ht => ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t (hα' t ht)
  have hα_cont : ContinuousOn α (Icc (-Tval) Tval) := HasDerivWithinAt.continuousOn hα'
  have hw_cont : ContinuousOn w (Icc (-Tval) Tval) := continuous_fst.comp_continuousOn hα_cont
  -- Symmetry: β(t) = (-w(-t), w₁(-t), -w₂(-t)) solves the same ODE
  let β : ℝ → State := fun t => (-w (-t), w₁ (-t), -w₂ (-t))
  have hβ_eq_α : EqOn β α (Icc (-Tval) Tval) := by
    apply ODE_solution_unique_of_mem_Icc (v := fun _ => vecField) (s := fun _ => univ)
      (K := Kval) (t₀ := 0)
    · intro _ _; exact vecField_lipschitz.lipschitzOnWith
    · exact ⟨by norm_num [Tval], by norm_num [Tval]⟩
    · refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_)
      · exact (hw_cont.comp continuousOn_neg (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)).neg
      · exact ((continuous_fst.comp continuous_snd).comp_continuousOn hα_cont).comp
          continuousOn_neg (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      · exact (((continuous_snd.comp continuous_snd).comp_continuousOn hα_cont).comp
          continuousOn_neg (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)).neg
    · intro t ht
      have hnt : -t ∈ Ioo (-Tval) Tval := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hnhds : Icc (-Tval) Tval ∈ 𝓝 (-t) := Icc_mem_nhds hnt.1 hnt.2
      have h1 : HasDerivAt (fun s => -w (-s)) (clampR (w₁ (-t))) t :=
        ((((hw' (-t) (Ioo_subset_Icc_self hnt)).hasDerivAt hnhds).comp t
          (hasDerivAt_neg t)).neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => w₁ (-s)) (clampR (-w₂ (-t))) t :=
        (((hw1' (-t) (Ioo_subset_Icc_self hnt)).hasDerivAt hnhds).comp t
          (hasDerivAt_neg t)).congr_deriv (by rw [clampR_neg]; ring)
      have h3 : HasDerivAt (fun s => -w₂ (-s)) (-(clampR (-w (-t))) ^ 2) t :=
        ((((hw2' (-t) (Ioo_subset_Icc_self hnt)).hasDerivAt hnhds).comp t
          (hasDerivAt_neg t)).neg).congr_deriv (by rw [clampR_neg]; ring)
      exact h1.prodMk (h2.prodMk h3)
    · intro _ _; trivial
    · exact hα_cont
    · intro t ht
      exact (hα' t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    · intro _ _; trivial
    · simp [β, hw0, hw10, hw20, hα0]
  have hw_odd : ∀ t ∈ Icc (-Tval) Tval, w (-t) = -w t := by
    intro t ht
    have := congr_arg Prod.fst (hβ_eq_α ht)
    dsimp [β, w] at this
    linarith
  have hw1_even : ∀ t ∈ Icc (-Tval) Tval, w₁ (-t) = w₁ t := by
    intro t ht
    have := congr_arg (fun p : State => p.2.1) (hβ_eq_α ht)
    exact this
  have hw2_odd : ∀ t ∈ Icc (-Tval) Tval, w₂ (-t) = -w₂ t := by
    intro t ht
    have := congr_arg (fun p : State => p.2.2) (hβ_eq_α ht)
    dsimp [β, w₂] at this
    linarith
  -- Upper bounds on [0, Tval]
  have hsub0 : Icc (0 : ℝ) Tval ⊆ Icc (-Tval) Tval :=
    fun t ht => ⟨by linarith [ht.1, Tval_pos], ht.2⟩
  have hw2_nonpos : ∀ t ∈ Icc (0 : ℝ) Tval, w₂ t ≤ 0 := by
    have h := mon_nonpos_of_derivWithin (a := 0) (b := Tval) (le_of_lt Tval_pos) (fun t ht =>
      ⟨-(clampR (w t)) ^ 2, by nlinarith, (hw2' t (hsub0 ht)).mono hsub0⟩)
    intro t ht; linarith [h t ht, hw20]
  have hw1_le_one : ∀ t ∈ Icc (0 : ℝ) Tval, w₁ t ≤ 1 := by
    have h := mon_nonpos_of_derivWithin (a := 0) (b := Tval) (le_of_lt Tval_pos) (fun t ht =>
      ⟨clampR (w₂ t), clampR_nonpos (hw2_nonpos t ht), (hw1' t (hsub0 ht)).mono hsub0⟩)
    intro t ht; linarith [h t ht, hw10]
  have hw_le_id : ∀ t ∈ Icc (0 : ℝ) Tval, w t ≤ t := by
    have h := mon_nonpos_of_derivWithin (f := fun t => w t - t) (a := 0) (b := Tval)
      (le_of_lt Tval_pos) (fun t ht =>
      ⟨clampR (w₁ t) - 1, by linarith [clampR_le_one (hw1_le_one t ht)],
        ((hw' t (hsub0 ht)).mono hsub0).sub (hasDerivWithinAt_id t _)⟩)
    intro t ht; linarith [h t ht, hw0]
  -- Lower bounds whenever w ≥ 0 on [0, s]
  have hbounds : ∀ s ∈ Icc (0 : ℝ) Tval, (∀ t ∈ Icc (0 : ℝ) s, 0 ≤ w t) →
      (∀ t ∈ Icc (0 : ℝ) s, -t ^ 3 / 3 ≤ w₂ t ∧ 1 - t ^ 4 / 12 ≤ w₁ t ∧ t - t ^ 5 / 60 ≤ w t) := by
    intro s hs hpos
    have hsub : Icc (0 : ℝ) s ⊆ Icc (-Tval) Tval :=
      fun t ht => ⟨by linarith [ht.1, Tval_pos], le_trans ht.2 hs.2⟩
    have hsub' : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) Tval :=
      fun t ht => ⟨ht.1, le_trans ht.2 hs.2⟩
    have hclamp_w : ∀ t ∈ Icc (0 : ℝ) s, clampR (w t) = w t := by
      intro t ht
      apply clampR_eq_self
      rw [abs_of_nonneg (hpos t ht)]
      have := hw_le_id t (hsub' ht)
      have := ht.2; have := hs.2; norm_num [Tval, Rval] at *; linarith
    have hw2_lb : ∀ t ∈ Icc (0 : ℝ) s, -t ^ 3 / 3 ≤ w₂ t := by
      have h := mon_nonneg_of_derivWithin (f := fun t => w₂ t + t ^ 3 / 3) (a := 0) (b := s) hs.1
        (fun t ht => by
          refine ⟨-(clampR (w t)) ^ 2 + t ^ 2, ?_, ?_⟩
          · rw [hclamp_w t ht]
            have h1 := hpos t ht
            have h2 := hw_le_id t (hsub' ht)
            nlinarith
          · have hd1 := (hw2' t (hsub ht)).mono hsub
            have hd2 : HasDerivWithinAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) (Icc 0 s) t :=
              (((hasDerivAt_pow 3 t).div_const (3 : ℝ)).hasDerivWithinAt).congr_deriv
                (by norm_num)
            exact hd1.add hd2)
      intro t ht; linarith [h t ht, hw20]
    have hclamp_w2 : ∀ t ∈ Icc (0 : ℝ) s, clampR (w₂ t) = w₂ t := by
      intro t ht
      apply clampR_eq_self
      rw [abs_le]
      have h1 := hw2_lb t ht
      have h2 := hw2_nonpos t (hsub' ht)
      have hcube : t ^ 3 ≤ Tval ^ 3 := pow_le_pow_left₀ ht.1 (le_trans ht.2 hs.2) 3
      constructor <;> norm_num [Tval, Rval] at * <;> linarith
    have hw1_lb : ∀ t ∈ Icc (0 : ℝ) s, 1 - t ^ 4 / 12 ≤ w₁ t := by
      have h := mon_nonneg_of_derivWithin (f := fun t => w₁ t + t ^ 4 / 12) (a := 0) (b := s) hs.1
        (fun t ht => by
          refine ⟨clampR (w₂ t) + t ^ 3 / 3, ?_, ?_⟩
          · rw [hclamp_w2 t ht]; linarith [hw2_lb t ht]
          · have hd1 := (hw1' t (hsub ht)).mono hsub
            have hd2 : HasDerivWithinAt (fun x : ℝ => x ^ 4 / 12) (t ^ 3 / 3) (Icc 0 s) t :=
              (((hasDerivAt_pow 4 t).div_const (12 : ℝ)).hasDerivWithinAt).congr_deriv
                (by norm_num; ring)
            exact hd1.add hd2)
      intro t ht; linarith [h t ht, hw10]
    have hclamp_w1 : ∀ t ∈ Icc (0 : ℝ) s, clampR (w₁ t) = w₁ t := by
      intro t ht
      apply clampR_eq_self
      rw [abs_le]
      have h1 := hw1_lb t ht
      have h2 := hw1_le_one t (hsub' ht)
      have h4 : t ^ 4 ≤ Tval ^ 4 := pow_le_pow_left₀ ht.1 (le_trans ht.2 hs.2) 4
      constructor <;> norm_num [Tval, Rval] at * <;> linarith
    have hw_lb : ∀ t ∈ Icc (0 : ℝ) s, t - t ^ 5 / 60 ≤ w t := by
      have h := mon_nonneg_of_derivWithin (f := fun t => w t - t + t ^ 5 / 60) (a := 0) (b := s) hs.1
        (fun t ht => by
          refine ⟨clampR (w₁ t) - 1 + t ^ 4 / 12, ?_, ?_⟩
          · rw [hclamp_w1 t ht]; linarith [hw1_lb t ht]
          · have hd1 := ((hw' t (hsub ht)).mono hsub).sub (hasDerivWithinAt_id t _)
            have hd2 : HasDerivWithinAt (fun x : ℝ => x ^ 5 / 60) (t ^ 4 / 12) (Icc 0 s) t :=
              (((hasDerivAt_pow 5 t).div_const (60 : ℝ)).hasDerivWithinAt).congr_deriv
                (by norm_num; ring)
            exact hd1.add hd2)
      intro t ht; linarith [h t ht, hw0]
    intro t ht
    exact ⟨hw2_lb t ht, hw1_lb t ht, hw_lb t ht⟩
  -- w is strictly positive near 0+
  have hw_pos_near_zero : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t ∈ Ioo (0 : ℝ) δ, 0 < w t := by
    have hnhds : Icc (-Tval) Tval ∈ 𝓝 (0 : ℝ) :=
      Icc_mem_nhds (by norm_num [Tval]) (by norm_num [Tval])
    have hd0 : HasDerivAt w 1 0 := by
      have h := (hw' 0 ⟨by norm_num [Tval], by norm_num [Tval]⟩).hasDerivAt hnhds
      rw [hw10, clampR_eq_self (by norm_num [Rval])] at h
      exact h
    have hslope := hd0.tendsto_slope_zero_right
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t⁻¹ • (w (0 + t) - w 0) :=
      hslope.eventually (Ioi_mem_nhds (by norm_num))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hε_prop⟩ := hev
    refine ⟨min ε 1, lt_min hε zero_lt_one, min_le_right _ _, fun t ht => ?_⟩
    have hdist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 (min_le_left _ _)
    have hpos := hε_prop hdist ht.1
    simp only [zero_add, hw0, sub_zero, smul_eq_mul] at hpos
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht.1
    nlinarith
  obtain ⟨δ, hδ_pos, hδ_le, hδ_prop⟩ := hw_pos_near_zero
  -- Define the set of zeros in [δ, 40]
  let S : Set ℝ := {t ∈ Icc δ 40 | w t ≤ 0}
  have hS_nonempty : S.Nonempty := by
    by_contra hS_empty
    rw [Set.not_nonempty_iff_eq_empty] at hS_empty
    have hw_nonneg_40 : ∀ t ∈ Icc (0 : ℝ) 40, 0 ≤ w t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · rw [hw0]
      · by_cases hlt : t < δ
        · exact le_of_lt (hδ_prop t ⟨htpos, hlt⟩)
        · push Not at hlt
          by_contra hneg
          push Not at hneg
          have : t ∈ S := ⟨⟨hlt, ht.2⟩, le_of_lt hneg⟩
          rw [hS_empty] at this
          exact this
    have hb40 := hbounds 40 ⟨by norm_num, by norm_num [Tval]⟩ hw_nonneg_40
    have hsub40 : Icc (0 : ℝ) 40 ⊆ Icc (-Tval) Tval :=
      fun t ht => ⟨by linarith [ht.1, Tval_pos], by norm_num [Tval] at *; linarith [ht.2]⟩
    -- On [1/2, 1], w(t) ≥ 1/3 so w₂'(t) ≤ -1/9
    have hw2_at_1 : w₂ 1 ≤ -1 / 18 := by
      have hsub_half : Icc (1 / 2 : ℝ) 1 ⊆ Icc (-Tval) Tval :=
        fun t ht => ⟨by norm_num [Tval]; linarith [ht.1], by norm_num [Tval]; linarith [ht.2]⟩
      have h := mon_nonpos_of_derivWithin (f := fun t => w₂ t + t / 9) (a := 1 / 2) (b := 1)
        (by norm_num) (fun t ht => by
          refine ⟨-(clampR (w t)) ^ 2 + 1 / 9, ?_, ?_⟩
          · have ht40 : t ∈ Icc (0 : ℝ) 40 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have hw_lb := (hb40 t ht40).2.2
            have hw_ub := hw_le_id t (hsub40 ht40 |> fun h => ⟨ht40.1, h.2⟩)
            have hcl : clampR (w t) = w t := by
              apply clampR_eq_self
              rw [abs_of_nonneg (hw_nonneg_40 t ht40)]
              norm_num [Rval]; linarith [ht.2]
            rw [hcl]
            have ht5 : t ^ 5 ≤ 1 := by
              have h1 := pow_le_pow_left₀ (by linarith [ht.1] : (0 : ℝ) ≤ t) ht.2 5
              simpa using h1
            have hw_ge : 1 / 3 ≤ w t := by linarith [ht.1]
            nlinarith
          · exact ((hw2' t (hsub_half ht)).mono hsub_half).add
              (((hasDerivAt_id t).div_const (9 : ℝ)).hasDerivWithinAt))
      have h1 := h 1 ⟨by norm_num, le_rfl⟩
      have h2 := hw2_nonpos (1 / 2) ⟨by norm_num, by norm_num [Tval]⟩
      linarith
    -- On [1, 40], w₂(t) ≤ -1/18
    have hw2_le_neg : ∀ t ∈ Icc (1 : ℝ) 40, w₂ t ≤ -1 / 18 := by
      have hsub_1 : Icc (1 : ℝ) 40 ⊆ Icc (-Tval) Tval :=
        fun t ht => ⟨by norm_num [Tval]; linarith [ht.1], by norm_num [Tval]; linarith [ht.2]⟩
      have h := mon_nonpos_of_derivWithin (f := w₂) (a := 1) (b := 40) (by norm_num)
        (fun t ht => ⟨-(clampR (w t)) ^ 2, by nlinarith, (hw2' t (hsub_1 ht)).mono hsub_1⟩)
      intro t ht; linarith [h t ht, hw2_at_1]
    -- On [1, 40], w₁(t) ≤ 1 - (t - 1) / 18
    have hw1_ub : ∀ t ∈ Icc (1 : ℝ) 40, w₁ t ≤ 1 - (t - 1) / 18 := by
      have hsub_1 : Icc (1 : ℝ) 40 ⊆ Icc (-Tval) Tval :=
        fun t ht => ⟨by norm_num [Tval]; linarith [ht.1], by norm_num [Tval]; linarith [ht.2]⟩
      have h := mon_nonpos_of_derivWithin (f := fun t => w₁ t + (t - 1) / 18) (a := 1) (b := 40)
        (by norm_num) (fun t ht => by
          refine ⟨clampR (w₂ t) + 1 / 18, ?_, ?_⟩
          · have ht40 : t ∈ Icc (0 : ℝ) 40 := ⟨by linarith [ht.1], ht.2⟩
            have hlb := (hb40 t ht40).1
            have hub := hw2_le_neg t ht
            have hcl : clampR (w₂ t) = w₂ t := by
              apply clampR_eq_self
              rw [abs_le]
              have hcube : t ^ 3 ≤ 40 ^ 3 := pow_le_pow_left₀ ht40.1 ht.2 3
              constructor <;> norm_num [Rval] <;> linarith
            rw [hcl]; linarith
          · have hd2 : HasDerivWithinAt (fun x : ℝ => (x - 1) / 18) (1 / 18) (Icc 1 40) t := by
              have := (((hasDerivAt_id t).sub_const 1).div_const (18 : ℝ)).hasDerivWithinAt
                (s := Icc 1 40)
              simpa using this
            exact ((hw1' t (hsub_1 ht)).mono hsub_1).add hd2)
      intro t ht
      have h1 := hw1_le_one 1 ⟨by norm_num, by norm_num [Tval]⟩
      linarith [h t ht]
    -- On [1, 40], w(t) ≤ t - (t - 1)^2 / 36
    have hw_ub : ∀ t ∈ Icc (1 : ℝ) 40, w t ≤ t - (t - 1) ^ 2 / 36 := by
      have hsub_1 : Icc (1 : ℝ) 40 ⊆ Icc (-Tval) Tval :=
        fun t ht => ⟨by norm_num [Tval]; linarith [ht.1], by norm_num [Tval]; linarith [ht.2]⟩
      have h := mon_nonpos_of_derivWithin (f := fun t => w t - t + (t - 1) ^ 2 / 36) (a := 1)
        (b := 40) (by norm_num) (fun t ht => by
          refine ⟨clampR (w₁ t) - 1 + (t - 1) / 18, ?_, ?_⟩
          · have ht40 : t ∈ Icc (0 : ℝ) 40 := ⟨by linarith [ht.1], ht.2⟩
            have hlb := (hb40 t ht40).2.1
            have hub := hw1_ub t ht
            have hcl : clampR (w₁ t) = w₁ t := by
              apply clampR_eq_self
              rw [abs_le]
              have h4 : t ^ 4 ≤ 40 ^ 4 := pow_le_pow_left₀ ht40.1 ht.2 4
              constructor <;> norm_num [Rval] <;> linarith [ht.1]
            rw [hcl]; linarith
          · have hd2 : HasDerivWithinAt (fun x : ℝ => (x - 1) ^ 2 / 36) ((t - 1) / 18) (Icc 1 40) t :=
              ((((hasDerivAt_id' t).sub_const 1).pow 2 |>.div_const (36 : ℝ)).hasDerivWithinAt).congr_deriv
                (by norm_num; ring)
            exact (((hw' t (hsub_1 ht)).mono hsub_1).sub (hasDerivWithinAt_id t _)).add hd2)
      intro t ht
      have h1 := hw_le_id 1 ⟨by norm_num, by norm_num [Tval]⟩
      have ht_res := h t ht
      norm_num at ht_res
      linarith
    have h40 := hw_ub 40 ⟨by norm_num, le_rfl⟩
    have h40_pos := hw_nonneg_40 40 ⟨by norm_num, le_rfl⟩
    linarith
  -- Let L = sInf S
  let L : ℝ := sInf S
  have hS_bdd : BddBelow S := ⟨δ, fun t ht => ht.1.1⟩
  have hS_closed : IsClosed S := by
    have hsub_δ : Icc δ 40 ⊆ Icc (-Tval) Tval :=
      fun t ht => ⟨by linarith [ht.1, hδ_pos, Tval_pos], by norm_num [Tval]; linarith [ht.2]⟩
    have hcont : ContinuousOn w (Icc δ 40) := hw_cont.mono hsub_δ
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hL_mem : L ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
  have hL_pos : 0 < L := lt_of_lt_of_le hδ_pos hL_mem.1.1
  have hL_le_40 : L ≤ 40 := hL_mem.1.2
  have hL_lt_T : L < Tval := by norm_num [Tval]; linarith
  have hw_pos_Ioo : ∀ t ∈ Ioo (0 : ℝ) L, 0 < w t := by
    intro t ht
    by_cases hlt : t < δ
    · exact hδ_prop t ⟨ht.1, hlt⟩
    · push Not at hlt
      by_contra hle
      push Not at hle
      have htS : t ∈ S := ⟨⟨hlt, le_trans (le_of_lt ht.2) hL_le_40⟩, hle⟩
      exact not_le_of_gt ht.2 (csInf_le hS_bdd htS)
  have hwL : w L = 0 := by
    apply le_antisymm hL_mem.2
    have hsub_L : Icc (0 : ℝ) L ⊆ Icc (-Tval) Tval :=
      fun t ht => ⟨by linarith [ht.1, Tval_pos], le_trans ht.2 (le_of_lt hL_lt_T)⟩
    have hcont_L : ContinuousWithinAt w (Ioo 0 L) L :=
      (hw_cont L (hsub_L ⟨le_of_lt hL_pos, le_rfl⟩)).mono (Ioo_subset_Icc_self.trans hsub_L)
    have hne : (𝓝[Ioo (0 : ℝ) L] L).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT hL_pos]
      infer_instance
    exact ge_of_tendsto hcont_L (eventually_nhdsWithin_of_forall fun t ht => le_of_lt (hw_pos_Ioo t ht))
  have hw_nonneg_L : ∀ t ∈ Icc (0 : ℝ) L, 0 ≤ w t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · rw [hw0]
    · rcases eq_or_lt_of_le ht.2 with rfl | h2
      · rw [hwL]
      · exact le_of_lt (hw_pos_Ioo t ⟨h1, h2⟩)
  have hbL := hbounds L ⟨le_of_lt hL_pos, le_of_lt hL_lt_T⟩ hw_nonneg_L
  have hsub_sym : Icc (-L) L ⊆ Icc (-Tval) Tval :=
    fun t ht => ⟨by linarith [ht.1, hL_lt_T], by linarith [ht.2, hL_lt_T]⟩
  have hclamp_sym : ∀ t ∈ Icc (-L) L,
      clampR (w t) = w t ∧ clampR (w₁ t) = w₁ t ∧ clampR (w₂ t) = w₂ t := by
    intro t ht
    have habs_mem : |t| ∈ Icc (0 : ℝ) L := ⟨abs_nonneg t, abs_le.mpr ht⟩
    have h1 := hbL |t| habs_mem
    have h2 := hw_le_id |t| ⟨abs_nonneg t, le_trans habs_mem.2 (le_of_lt hL_lt_T)⟩
    have h3 := hw1_le_one |t| ⟨abs_nonneg t, le_trans habs_mem.2 (le_of_lt hL_lt_T)⟩
    have h4 := hw2_nonpos |t| ⟨abs_nonneg t, le_trans habs_mem.2 (le_of_lt hL_lt_T)⟩
    have hpos_abs := hw_nonneg_L |t| habs_mem
    have hw_abs : |w t| = |w (|t|)| := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hw_odd t (hsub_sym ht), abs_neg]
    have hw1_abs : |w₁ t| = |w₁ (|t|)| := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hw1_even t (hsub_sym ht)]
    have hw2_abs : |w₂ t| = |w₂ (|t|)| := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hw2_odd t (hsub_sym ht), abs_neg]
    have ht_le : |t| ≤ 40 := le_trans habs_mem.2 hL_le_40
    have hcube : |t| ^ 3 ≤ 40 ^ 3 := pow_le_pow_left₀ (abs_nonneg t) ht_le 3
    have h4pow : |t| ^ 4 ≤ 40 ^ 4 := pow_le_pow_left₀ (abs_nonneg t) ht_le 4
    refine ⟨clampR_eq_self ?_, clampR_eq_self ?_, clampR_eq_self ?_⟩
    · rw [hw_abs, abs_of_nonneg hpos_abs]; norm_num [Rval]; linarith
    · rw [hw1_abs, abs_le]; constructor <;> norm_num [Rval] <;> linarith [h1.2.1]
    · rw [hw2_abs, abs_le]; constructor <;> norm_num [Rval] <;> linarith [h1.1]
  refine ⟨L, w, w₁, w₂, hL_pos, hL_lt_T, hw_cont, hw_odd, hwL, hw_pos_Ioo, ?_, ?_, ?_⟩
  · intro x hx
    have hxT : x ∈ Ioo (-Tval) Tval := ⟨by linarith [hx.1, hL_lt_T], by linarith [hx.2, hL_lt_T]⟩
    have h := (hw' x (Ioo_subset_Icc_self hxT)).hasDerivAt (Icc_mem_nhds hxT.1 hxT.2)
    rwa [(hclamp_sym x (Ioo_subset_Icc_self hx)).2.1] at h
  · intro x hx
    have hxT : x ∈ Ioo (-Tval) Tval := ⟨by linarith [hx.1, hL_lt_T], by linarith [hx.2, hL_lt_T]⟩
    have h := (hw1' x (Ioo_subset_Icc_self hxT)).hasDerivAt (Icc_mem_nhds hxT.1 hxT.2)
    rwa [(hclamp_sym x (Ioo_subset_Icc_self hx)).2.2] at h
  · intro x hx
    have hxT : x ∈ Ioo (-Tval) Tval := ⟨by linarith [hx.1, hL_lt_T], by linarith [hx.2, hL_lt_T]⟩
    have h := (hw2' x (Ioo_subset_Icc_self hxT)).hasDerivAt (Icc_mem_nhds hxT.1 hxT.2)
    rwa [(hclamp_sym x (Ioo_subset_Icc_self hx)).1] at h

private lemma exists_counterexample :
    ∃ (L : ℝ), 0 < L ∧ ∃ (u : ℝ → ℝ),
      ContDiffOn ℝ 4 u (Ioo (-L) L) ∧
      ContDiffOn ℝ 1 u (closure (Ioo (-L) L)) ∧
      (∀ x ∈ frontier (Ioo (-L) L), u x = 0 ∧ fderivWithin ℝ u (closure (Ioo (-L) L)) x = 0) ∧
      (∀ x ∈ Ioo (-L) L, (Laplacian.laplacian (Laplacian.laplacian u)) x + ‖fderiv ℝ u x‖ ^ (2 : ℝ) = 0) ∧
      ∃ x ∈ Ioo (-L) L, u x ≠ 0 := by
  obtain ⟨L, w, w₁, w₂, hL_pos, hL_lt_T, hw_cont, hw_odd, hwL, hw_pos_Ioo,
    hw_deriv_Ω, hw1_deriv_Ω, hw2_deriv_Ω⟩ := exists_odd_sol
  have hsub_sym : Icc (-L) L ⊆ Icc (-Tval) Tval :=
    fun t ht => ⟨by linarith [ht.1, hL_lt_T], by linarith [ht.2, hL_lt_T]⟩
  let u : ℝ → ℝ := fun x => ∫ t in L..x, w t
  have hu_deriv : ∀ x ∈ Ioo (-Tval) Tval, HasDerivAt u (w x) x := by
    intro x hx
    apply intervalIntegral.integral_hasDerivAt_right
    · apply hw_cont.mono (uIcc_subset_Icc ⟨by linarith [hL_lt_T], le_of_lt hL_lt_T⟩
        (Ioo_subset_Icc_self hx)) |>.intervalIntegrable
    · exact (hw_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    · exact hw_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hΩ_open : IsOpen (Ioo (-L) L) := isOpen_Ioo
  have hΩ_uniq : UniqueDiffOn ℝ (Ioo (-L) L) := hΩ_open.uniqueDiffOn
  have hw_C0 : ContDiffOn ℝ 0 w (Ioo (-L) L) :=
    contDiffOn_zero.mpr (hw_cont.mono (Ioo_subset_Icc_self.trans hsub_sym))
  have hw2_C1 : ContDiffOn ℝ 1 w₂ (Ioo (-L) L) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hΩ_uniq]
    refine ⟨fun x hx => (hw2_deriv_Ω x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hneg_sq : ContDiffOn ℝ 0 (fun x => -(w x) ^ 2) (Ioo (-L) L) := (hw_C0.pow 2).neg
    exact hneg_sq.congr fun x hx =>
      (hw2_deriv_Ω x hx).hasDerivWithinAt.derivWithin (hΩ_uniq.uniqueDiffWithinAt hx)
  have hw1_C2 : ContDiffOn ℝ 2 w₁ (Ioo (-L) L) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hΩ_uniq]
    refine ⟨fun x hx => (hw1_deriv_Ω x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hw2_C1.congr fun x hx =>
      (hw1_deriv_Ω x hx).hasDerivWithinAt.derivWithin (hΩ_uniq.uniqueDiffWithinAt hx)
  have hw_C3 : ContDiffOn ℝ 3 w (Ioo (-L) L) := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hΩ_uniq]
    refine ⟨fun x hx => (hw_deriv_Ω x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hw1_C2.congr fun x hx =>
      (hw_deriv_Ω x hx).hasDerivWithinAt.derivWithin (hΩ_uniq.uniqueDiffWithinAt hx)
  have hu_C4 : ContDiffOn ℝ 4 u (Ioo (-L) L) := by
    rw [show (4 : WithTop ℕ∞) = (3 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hΩ_uniq]
    refine ⟨fun x hx => (hu_deriv x ⟨by linarith [hx.1, hL_lt_T], by linarith [hx.2, hL_lt_T]⟩).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact hw_C3.congr fun x hx =>
      (hu_deriv x ⟨by linarith [hx.1, hL_lt_T], by linarith [hx.2, hL_lt_T]⟩).hasDerivWithinAt.derivWithin
        (hΩ_uniq.uniqueDiffWithinAt hx)
  have hcl_eq : closure (Ioo (-L) L) = Icc (-L) L := closure_Ioo (by linarith)
  have hu_C1 : ContDiffOn ℝ 1 u (closure (Ioo (-L) L)) := by
    rw [hcl_eq, show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc (by linarith))]
    refine ⟨fun x hx => (hu_deriv x ⟨by linarith [hx.1, hL_lt_T], by linarith [hx.2, hL_lt_T]⟩).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (contDiffOn_zero.mpr (hw_cont.mono hsub_sym)).congr fun x hx =>
      (hu_deriv x ⟨by linarith [hx.1, hL_lt_T], by linarith [hx.2, hL_lt_T]⟩).hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Icc (by linarith)).uniqueDiffWithinAt hx)
  have hbc : ∀ x ∈ frontier (Ioo (-L) L), u x = 0 ∧ fderivWithin ℝ u (closure (Ioo (-L) L)) x = 0 := by
    intro x hx
    rw [frontier_Ioo (by linarith)] at hx
    rw [hcl_eq]
    rcases hx with hx | hx
    · rw [hx]
      constructor
      · dsimp [u]
        have hodd_int : ∫ t in (-L)..L, w t = 0 := by
          have h1 : ∫ t in (-L)..L, w (-t) = ∫ t in (-L)..L, w t := by
            simp [intervalIntegral.integral_comp_neg]
          have h2 : ∫ t in (-L)..L, w (-t) = ∫ t in (-L)..L, -w t := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_le (by linarith)] at ht
            exact hw_odd t (hsub_sym ht)
          rw [h2, intervalIntegral.integral_neg] at h1
          linarith
        rw [intervalIntegral.integral_symm, hodd_int, neg_zero]
      · have hd : HasDerivAt u 0 (-L) := by
          have h := hu_deriv (-L) ⟨by linarith [hL_lt_T], by linarith [hL_lt_T]⟩
          rwa [hw_odd L (hsub_sym ⟨by linarith, le_rfl⟩), hwL, neg_zero] at h
        rw [hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin
          ((uniqueDiffOn_Icc (by linarith)).uniqueDiffWithinAt ⟨le_rfl, by linarith⟩)]
        simp
    · rw [hx]
      constructor
      · simp [u]
      · have hd : HasDerivAt u 0 L := by
          have h := hu_deriv L ⟨by linarith [hL_lt_T], by linarith [hL_lt_T]⟩
          rwa [hwL] at h
        rw [hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin
          ((uniqueDiffOn_Icc (by linarith)).uniqueDiffWithinAt ⟨by linarith, le_rfl⟩)]
        simp
  have hpde : ∀ x ∈ Ioo (-L) L,
      (Laplacian.laplacian (Laplacian.laplacian u)) x + ‖fderiv ℝ u x‖ ^ (2 : ℝ) = 0 := by
    intro x hx
    have hΔu_ev : Laplacian.laplacian u =ᶠ[𝓝 x] w₁ := by
      filter_upwards [hΩ_open.mem_nhds hx] with y hy
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
      have hdu_y : deriv u =ᶠ[𝓝 y] w := by
        filter_upwards [hΩ_open.mem_nhds hy] with z hz
        exact (hu_deriv z ⟨by linarith [hz.1, hL_lt_T], by linarith [hz.2, hL_lt_T]⟩).deriv
      rw [hdu_y.deriv_eq, (hw_deriv_Ω y hy).deriv]
    have hΔΔu : (Laplacian.laplacian (Laplacian.laplacian u)) x = -(w x) ^ 2 := by
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
      have h1 : deriv (Laplacian.laplacian u) =ᶠ[𝓝 x] w₂ := by
        filter_upwards [hΔu_ev.eventually_nhds, hΩ_open.mem_nhds hx] with y hy_eq hy
        rw [Filter.EventuallyEq.deriv_eq hy_eq, (hw1_deriv_Ω y hy).deriv]
      rw [h1.deriv_eq, (hw2_deriv_Ω x hx).deriv]
    have hfderiv_norm : ‖fderiv ℝ u x‖ ^ (2 : ℝ) = (w x) ^ 2 := by
      have hd := hu_deriv x ⟨by linarith [hx.1, hL_lt_T], by linarith [hx.2, hL_lt_T]⟩
      rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hΔΔu, hfderiv_norm]
    ring
  have hnonzero : ∃ x ∈ Ioo (-L) L, u x ≠ 0 := by
    refine ⟨0, ⟨by linarith, hL_pos⟩, ?_⟩
    dsimp [u]
    rw [intervalIntegral.integral_symm]
    have hint_pos : 0 < ∫ t in (0 : ℝ)..L, w t := by
      apply intervalIntegral.integral_pos hL_pos
      · exact hw_cont.mono fun t ht => hsub_sym ⟨by linarith [ht.1], ht.2⟩
      · intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · rw [hwL]
        · exact le_of_lt (hw_pos_Ioo t ⟨ht.1, hlt⟩)
      · exact ⟨L / 2, ⟨by linarith, by linarith⟩, hw_pos_Ioo (L / 2) ⟨by linarith, by linarith⟩⟩
    linarith
  exact ⟨L, hL_pos, u, hu_C4, hu_C1, hbc, hpde, hnonzero⟩

end OMA.S_mo_407709.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407709.main) := by
  intro hmain
  obtain ⟨L, hL, u, hu4, hu1, hbc, hpde, x₀, hx₀, hne⟩ :=
    OMA.S_mo_407709.Disproof.exists_counterexample
  have hzero := hmain ℝ (Set.Ioo (-L) L) isOpen_Ioo (Metric.isBounded_Ioo (-L) L)
    (isConnected_Ioo (by linarith)) (OMA.S_mo_407709.Disproof.smoothBoundary_Ioo hL)
    2 (by norm_num) u hu4 hu1 hbc hpde x₀ hx₀
  exact hne hzero
