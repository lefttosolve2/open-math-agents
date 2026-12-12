import OMAStatements.S_mo_299043
open MeasureTheory Filter Set OMA.S_mo_299043
open scoped BoundedContinuousFunction

private lemma shrink {c t x y : ℝ} {X Y : ℝ → ℝ}
    (hc : 0 < c) (ht : 0 < t) (h : PairFlow c t x y X Y) :
    (x ≤ y → X t ≤ Y t) ∧ |X t - Y t| ≤ Real.sqrt (2/(c*t)) := by
  obtain ⟨hx,hy,hcon,hd⟩ := h
  let d (s : ℝ) := X s - Y s
  let z (s : ℝ) := (d s)^2
  let z' (s : ℝ) := 2 * d s * (-c*(X s^3 - Y s^3))
  have hz (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt z (z' s) s := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hd s hs).fun_pow 2
  have hneg (s : ℝ) : z' s ≤ -(c/2) * (z s)^2 := by
    have e : z' s + (c/2) * (z s)^2 =
        -(3/2) * c * (X s-Y s)^2 * (X s+Y s)^2 := by unfold z' z d; ring
    have hn : 0 ≤ (3/2) * c * (X s-Y s)^2 * (X s+Y s)^2 := by positivity
    linarith
  have hm : AntitoneOn z (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcon.pow 2) ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hz s hs).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    rw [(hz s hs).deriv]
    exact (hneg s).trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have hend : t ∈ Icc (0 : ℝ) t := right_mem_Icc.mpr ht.le
  constructor
  · intro hxy
    by_contra! hbad
    obtain ⟨s,hs,hzero⟩ := intermediate_value_Icc ht.le hcon
      (show (0:ℝ) ∈ Icc (X 0 - Y 0) (X t - Y t) from
        ⟨by rw [hx,hy]; linarith,by linarith⟩)
    have he := hm hs hend hs.2
    change (X t - Y t)^2 ≤ (X s - Y s)^2 at he
    change X s - Y s = 0 at hzero
    rw [hzero] at he
    nlinarith [sq_pos_of_pos (sub_pos.mpr hbad)]
  apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  change z t ≤ _
  by_cases he : z t = 0
  · rw [he]; positivity
  have hp (s : ℝ) (hs : s ∈ Icc 0 t) : 0 < z s :=
    lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm he)) (hm hs hend hs.2)
  obtain ⟨s,hs,hslope⟩ := exists_hasDerivAt_eq_slope (fun u => (z u)⁻¹)
    (fun u => -z' u / (z u)^2) ht
    ((hcon.pow 2).inv₀ (fun u hu => (hp u hu).ne'))
    (fun u hu => (hz u hu).inv (hp u (Ioo_subset_Icc_self hu)).ne')
  have lower : c/2 ≤ -z' s / (z s)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (hp s (Ioo_subset_Icc_self hs)))]
    linarith [hneg s]
  rw [hslope,sub_zero,le_div_iff₀ ht] at lower
  have hinv : c/2*t ≤ (z t)⁻¹ := by
    linarith [inv_pos.mpr (hp 0 (left_mem_Icc.mpr ht.le))]
  rw [← one_div,le_div_iff₀ (hp t hend)] at hinv
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma packed {S : Set (ℝ →ᵇ ℝ)} (m : ℝ → ℝ) (M : ℝ)
    (hm : ∀ x, |m x| ≤ M)
    (hb : ∀ f ∈ S, ∀ x, |f x| ≤ 1)
    (hl : ∀ f ∈ S, ∀ x y, |f x - f y| ≤ |m x - m y|) :
    TotallyBounded S := by
  classical
  apply Metric.totallyBounded_of_finite_discretization
  intro ε he
  have hp : 0 < ε/6 := by positivity
  have hmr : TotallyBounded (Set.range m) := by
    apply (isCompact_Icc (a := -M) (b := M)).totallyBounded.subset
    rintro _ ⟨x,rfl⟩
    exact abs_le.mp (hm x)
  obtain ⟨A,hA,hAf,ha⟩ := Metric.finite_approx_of_totallyBounded hmr _ hp
  obtain ⟨B,_,hBf,hb'⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc (a := (-1:ℝ)) (b := 1)).totallyBounded _ hp
  let _ : Fintype A := hAf.fintype
  let _ : Fintype B := hBf.fintype
  choose v hv using fun a : A => hA a.property
  have digit (f : S) (a : A) : ∃ b : B, dist (f.val (v a)) b.val < ε/6 := by
    obtain ⟨b,h⟩ := mem_iUnion.mp (hb' (abs_le.mp (hb f.val f.property (v a))))
    obtain ⟨hmem,hd⟩ := mem_iUnion.mp h
    exact ⟨⟨b,hmem⟩,hd⟩
  choose code hcode using digit
  refine ⟨A → B,inferInstance,code,?_⟩
  intro f g hfg
  apply lt_of_le_of_lt _ (show 4*(ε/6) < ε by linarith)
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  intro x
  obtain ⟨a,ha'⟩ := mem_iUnion.mp (ha (mem_range_self x))
  obtain ⟨haA,hh⟩ := mem_iUnion.mp ha'
  let z : A := ⟨a,haA⟩
  have hh' : |m x - m (v z)| < ε/6 := by
    rw [hv z,← Real.dist_eq]
    exact hh
  have hf := hcode f z
  have hg := hcode g z
  rw [hfg] at hf
  rw [Real.dist_eq] at hf hg ⊢
  have h1 := abs_le.mp ((hl f.val f.property x (v z)).trans hh'.le)
  have h2 := abs_le.mp ((hl g.val g.property x (v z)).trans hh'.le)
  rw [abs_lt] at hf hg
  exact abs_le.mpr ⟨by linarith,by linarith⟩


theorem OMA.solution : type_of% @OMA.S_mo_299043.main := by
  intro c t hc ht Ω I _ μ _ X hf hmeas B P L hL hB hl hp
  let M := Real.sqrt (2/(c*t))
  let D (x : ℝ) (ω : Ω) := X x ω t - X 0 ω t
  have hd (x y : ℝ) : ∀ᵐ ω ∂μ, |X x ω t - X y ω t| ≤ M := by
    filter_upwards [hf x y] with ω h
    exact (shrink hc ht h).2
  refine ⟨hd,?_⟩
  have hi (x : ℝ) : Integrable (D x) μ := by
    apply (integrable_const M).mono' ((hmeas x).sub (hmeas 0)).aestronglyMeasurable
    exact hd x 0
  let m (x : ℝ) := L * ∫ ω, D x ω ∂μ
  have hm (x : ℝ) : |m x| ≤ L * M := by
    unfold m
    rw [abs_mul,abs_of_pos hL]
    apply mul_le_mul_of_nonneg_left _ hL.le
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := D x)
      (C := M) (hd x 0)
    simpa [Real.norm_eq_abs] using h
  have hInt (i : I) (x : ℝ) : Integrable (fun ω => B i (X x ω t)) μ := by
    apply (integrable_const (1:ℝ)).mono'
      (((B i).continuous.measurable.comp (hmeas x)).aestronglyMeasurable)
    exact ae_of_all _ (fun _ => hB i _)
  have bound (i : I) (x y : ℝ) (hxy : x ≤ y) :
      |P i y - P i x| ≤ |m y - m x| := by
    rw [hp,hp,← integral_sub (hInt i y) (hInt i x)]
    apply abs_integral_le_integral_abs.trans
    refine le_trans ?_ (le_abs_self (m y - m x))
    unfold m
    rw [← mul_sub,← integral_sub (hi y) (hi x),← integral_const_mul]
    apply integral_mono_ae ((hInt i y).sub (hInt i x)).abs
      (((hi y).sub (hi x)).const_mul L)
    filter_upwards [hf x y] with ω h
    have hle := (shrink hc ht h).1 hxy
    have he := hl i (X y ω t) (X x ω t)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at he
    change |B i (X y ω t) - B i (X x ω t)| ≤ L * (D y ω - D x ω)
    unfold D
    rwa [sub_sub_sub_cancel_right]
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_,
    isClosed_closure.isComplete⟩
  apply packed m (L*M) hm
  · rintro _ ⟨i,rfl⟩ x
    rw [hp]
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun ω => B i (X x ω t)) (C := 1) (ae_of_all _ (fun _ => hB i _))
    simpa [Real.norm_eq_abs] using h
  rintro _ ⟨i,rfl⟩ x y
  rcases le_total y x with h|h
  · exact bound i y x h
  · rw [abs_sub_comm (P i x),abs_sub_comm (m x)]
    exact bound i x y h


