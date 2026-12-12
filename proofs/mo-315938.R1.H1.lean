import OMAReductions.R_mo_315938_R1

/-!
# Comparison for the planar Monge–Ampère equation

Fix a reference solution v = u(t) and a constant M > max v.
For any other solution u = u(s) the quotient (M-u)/(M-v) is
continuous on the closure and is 1 on the boundary. At an interior
extremum with value a, compare the Hessians of u and a v.
The determinant comparison traps the quotient between 1 and √s/√t.
This gives a global bound with a constant depending only on v and t.
-/

open OMA.S_mo_315938 Set Filter
open scoped ContDiff Topology

namespace PlanarComparison

private def Second (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t) ∧ HasDerivAt g a 0

private lemma Second.add {f g : ℝ → ℝ} {a b : ℝ} (hf : Second f a) (hg : Second g b) :
    Second (fun t => f t + g t) (a+b) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  exact ⟨fun r => p r + q r,(hp.and hq).mono fun _ h => h.1.add h.2,hp'.add hq'⟩

private lemma Second.diff {f g : ℝ → ℝ} {a b : ℝ} (hf : Second f a) (hg : Second g b)
    (r s : ℝ) : Second (fun t => r * f t - s * g t) (r * a - s * b) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  exact ⟨fun t => r*p t-s*q t, (hp.and hq).mono fun _ h =>
    (h.1.const_mul r).sub (h.2.const_mul s), (hp'.const_mul r).sub (hq'.const_mul s)⟩

/-- The scalar second derivative test, proved by the mean value theorem. -/
private lemma Second.nonneg {f : ℝ → ℝ} {a : ℝ} (h : Second f a)
    (hm : IsLocalMin f 0) : 0 ≤ a := by
  obtain ⟨g,hg,hg'⟩ := h
  have hz := hm.hasDerivAt_eq_zero hg.self_of_nhds
  by_contra! ha
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → g t < 0 := by
    have h₁ := hg'.tendsto_slope.eventually (gt_mem_nhds ha)
    filter_upwards [eventually_nhdsWithin_iff.mp h₁] with t ht hpos
    have hn : slope g 0 t < 0 := ht (show t ≠ 0 from hpos.ne')
    rw [slope_def_field,hz,sub_zero,sub_zero] at hn
    by_contra! hn'
    exact hn.not_ge (div_nonneg hn' hpos.le)
  have hm' : ∀ᶠ t in 𝓝 (0:ℝ), f 0 ≤ f t := hm
  obtain ⟨δ,hδ,hu⟩ := Metric.eventually_nhds_iff.mp (hg.and (hd.and hm'))
  have hx {t : ℝ} (ht : t ∈ Icc 0 (δ/2)) : dist t 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    linarith [ht.2]
  have hδ' : 0 < δ/2 := half_pos hδ
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g hδ'
    (fun _ h => (hu (hx h)).1.continuousAt.continuousWithinAt)
    (fun _ h => (hu (hx (Ioo_subset_Icc_self h))).1)
  have hgt := (hu (hx (Ioo_subset_Icc_self ht))).2.1 ht.1
  have hle := (hu (hx (right_mem_Icc.mpr hδ'.le))).2.2
  exact hgt.not_ge (he.symm ▸ div_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hδ'.le))

variable {Ω : Set Plane} {x : Plane} {f g : Plane → ℝ}

private noncomputable def H (f : Plane → ℝ) (x d : Plane) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x d d

private lemma line_in (ho : IsOpen Ω) (hx : x ∈ Ω) (d : Plane) :
    ∀ᶠ t : ℝ in 𝓝 0, x+t • d ∈ Ω := by
  have hc : Continuous fun t : ℝ => x + t • d := by fun_prop
  exact hc.continuousAt.eventually (ho.eventually_mem (by simpa using hx))

private lemma line (ho : IsOpen Ω) (hx : x ∈ Ω) (hf : ContDiffOn ℝ ∞ f Ω) (d : Plane) :
    Second (fun t => f (x+t • d)) (H f x d) := by
  let L : ℝ → Plane := fun t => x + t • d
  have hl (t : ℝ) : HasDerivAt L d t := by
    simpa [L] using ((hasDerivAt_id' t).smul_const d).const_add x
  refine ⟨fun t => fderiv ℝ f (L t) d, ?_, ?_⟩
  · filter_upwards [line_in ho hx d] with t ht
    exact ((hf.contDiffAt (ho.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)
  · have h₂ : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
      (hf.contDiffAt (ho.mem_nhds hx)).fderiv_right (by
        exact WithTop.coe_le_coe.mpr (show (1:ℕ∞)+1 ≤ ⊤ from le_top))
    have h₃ := (h₂.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hl 0)
      (by simp [L])
    simpa only [Function.comp_apply,map_zero,add_zero,H] using
      h₃.clm_apply (hasDerivAt_const (0:ℝ) d)

private lemma convex_nonneg (ho : IsOpen Ω) (hx : x ∈ Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hc : ConvexOn ℝ Ω f) (d : Plane) : 0 ≤ H f x d := by
  have h : IsLocalMin (fun t : ℝ => f (x+t • d) + f (x+t • (-d))) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, f (x+(0:ℝ) • d) + f (x+(0:ℝ) • (-d)) ≤
      f (x+t • d) + f (x+t • (-d))
    filter_upwards [line_in ho hx d, line_in ho hx (-d)] with t ht ht'
    have hmid := hc.2 ht ht' (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [← smul_add,smul_neg,add_add_add_comm,add_neg_cancel,add_zero,← two_smul ℝ x,
      smul_smul,show (1:ℝ)/2*2 = 1 by norm_num,one_smul] at hmid
    simp only [smul_eq_mul] at hmid
    simp only [zero_smul,add_zero,smul_neg,neg_zero]
    linarith
  have hs := ((line ho hx hf d).add (line ho hx hf (-d))).nonneg h
  have he : H f x (-d) = H f x d := by simp [H]
  linarith

private noncomputable def e (i : Fin 2) : Plane := Pi.single i 1

private lemma mixed (hf : ContDiffAt ℝ ∞ f x) :
    hessian f x 1 0 = hessian f x 0 1 :=
  (hf.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).eq (e 1) (e 0)

private lemma expand (hf : ContDiffAt ℝ ∞ f x) (a b : ℝ) :
    H f x (a • e 0 + b • e 1) =
      hessian f x 0 0 * a^2 + 2 * hessian f x 0 1 * a*b + hessian f x 1 1 * b^2 := by
  have h : fderiv ℝ (fderiv ℝ f) x (e 1) (e 0) = fderiv ℝ (fderiv ℝ f) x (e 0) (e 1) :=
    mixed hf
  simp only [H,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,h]
  unfold e hessian
  ring

private lemma positive_entry (ho : IsOpen Ω) (hx : x ∈ Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hc : ConvexOn ℝ Ω f) (hp : 0 < (hessian f x).det) :
    0 < hessian f x 0 0 := by
  have h₀ : 0 ≤ hessian f x 0 0 := convex_nonneg ho hx hf hc (e 0)
  rw [Matrix.det_fin_two,mixed (hf.contDiffAt (ho.mem_nhds hx))] at hp
  refine h₀.lt_of_ne ?_
  intro h
  rw [← h,zero_mul] at hp
  nlinarith [sq_nonneg (hessian f x 0 1)]

/-- Test the ordered quadratic forms at (1,0) and at (-e,d).
Completing the square proves monotonicity of the determinant. -/
private lemma det_mono (a b c d e f : ℝ) (ha : 0 < a) (hp : 0 < a*c-b*b)
    (hd : a ≤ d)
    (h : a*(-e)^2 + 2*b*(-e)*d + c*d^2 ≤ d*(-e)^2 + 2*e*(-e)*d + f*d^2) :
    a*c-b*b ≤ d*f-e*e := by
  have h₁ : d*(a*c-b*b) ≤ a*(d*f-e*e) := by
    apply le_of_mul_le_mul_left _ (ha.trans_le hd)
    nlinarith only [mul_le_mul_of_nonneg_left h ha.le,sq_nonneg (a*e-b*d)]
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hd hp.le).trans h₁) ha

private lemma touch (ho : IsOpen Ω) (hx : x ∈ Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hc : ConvexOn ℝ Ω f) (hp : 0 < (hessian f x).det)
    (hg : ContDiffOn ℝ ∞ g Ω) (hc' : ConvexOn ℝ Ω g) (hp' : 0 < (hessian g x).det)
    {r s : ℝ} (hr : 0 < r) (hm : IsLocalMin (fun y => s*g y-r*f y) x) :
    0 < s ∧ r^2*(hessian f x).det ≤ s^2*(hessian g x).det := by
  have hq (d : Plane) : r * H f x d ≤ s * H g x d := by
    apply sub_nonneg.mp
    apply ((line ho hx hg d).diff (line ho hx hf d) s r).nonneg
    have hl : Tendsto (fun t : ℝ => x+t • d) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun t : ℝ => x+t • d) by fun_prop).tendsto 0
    have h : ∀ᶠ y in 𝓝 x, s*g x-r*f x ≤ s*g y-r*f y := hm
    simpa only [IsLocalMin,IsMinFilter,zero_smul,add_zero] using hl.eventually h
  have h₁ : r * hessian f x 0 0 ≤ s * hessian g x 0 0 := hq (e 0)
  have h₀ := mul_pos hr (positive_entry ho hx hf hc hp)
  refine ⟨pos_of_mul_pos_left (h₀.trans_le h₁) (positive_entry ho hx hg hc' hp').le,?_⟩
  have hfx := hf.contDiffAt (ho.mem_nhds hx)
  have hgx := hg.contDiffAt (ho.mem_nhds hx)
  rw [Matrix.det_fin_two,Matrix.det_fin_two,mixed hfx,mixed hgx]
  have h₃ : 0 < r*hessian f x 0 0 * (r*hessian f x 1 1) -
      r*hessian f x 0 1 * (r*hessian f x 0 1) := by
    rw [Matrix.det_fin_two,mixed hfx] at hp
    nlinarith only [mul_pos (sq_pos_of_pos hr) hp]
  have h := hq ((-(s*hessian g x 0 1)) • e 0 + (s*hessian g x 0 0) • e 1)
  rw [expand hfx,expand hgx] at h
  have h' := det_mono _ _ _ _ (s*hessian g x 0 1) (s*hessian g x 1 1)
    h₀ h₃ h₁ (by linarith only [h])
  linarith only [h']

private lemma compare {u v φ F : Plane → ℝ} {s t M : ℝ}
    (ho : IsOpen Ω) (hn : Ω.Nonempty) (hb : Bornology.IsBounded Ω)
    (hp : ∀ y ∈ Ω, 0 < F y) (hs : 0 < s) (ht : 0 < t)
    (hu : solves Ω F φ u s) (hv : solves Ω F φ v t)
    (hM : ∀ y ∈ closure Ω, v y < M) (hx : x ∈ Ω) :
    |u x - v x| * Real.sqrt t ≤ (M-v x) * |Real.sqrt s - Real.sqrt t| := by
  let R (y : Plane) := (M-u y)/(M-v y)
  have hden (y : Plane) (hy : y ∈ closure Ω) : 0 < M-v y := sub_pos.mpr (hM y hy)
  have hc : ContinuousOn R (closure Ω) :=
    (continuousOn_const.sub hu.1).div (continuousOn_const.sub hv.1) (fun y hy => (hden y hy).ne')
  have heq (y : Plane) (hy : y ∈ closure Ω) : R y*(M-v y) = M-u y :=
    div_mul_cancel₀ _ (hden y hy).ne'
  have hfront (y : Plane) (hy : y ∈ closure Ω) (h : y ∉ Ω) : R y = 1 := by
    have hf : y ∈ frontier Ω := by
      rw [frontier,ho.interior_eq]
      exact ⟨hy,h⟩
    have he : u y = v y := (hu.2.2.2.1 hf).trans (hv.2.2.2.1 hf).symm
    unfold R
    rw [he,div_self (hden y hy).ne']
  have hu' (y : Plane) (hy : y ∈ Ω) : 0 < (hessian u y).det := by
    rw [hu.2.2.2.2 y hy]
    exact mul_pos hs (hp y hy)
  have hv' (y : Plane) (hy : y ∈ Ω) : 0 < (hessian v y).det := by
    rw [hv.2.2.2.2 y hy]
    exact mul_pos ht (hp y hy)
  have hst := Real.sqrt_pos_of_pos ht
  have hhigh : R x * Real.sqrt t ≤ max (Real.sqrt t) (Real.sqrt s) := by
    obtain ⟨y,hy,hmax⟩ := hb.isCompact_closure.exists_isMaxOn hn.closure hc
    refine (mul_le_mul_of_nonneg_right (hmax (subset_closure hx)) hst.le).trans ?_
    by_cases h : R y ≤ 1
    · exact (mul_le_of_le_one_left hst.le h).trans (le_max_left _ _)
    have hi : y ∈ Ω := Classical.byContradiction fun hh => h (hfront y hy hh).le
    have hm : IsLocalMin (fun z => 1 * u z - R y * v z) y := by
      change ∀ᶠ z in 𝓝 y, 1*u y-R y*v y ≤ 1*u z-R y*v z
      filter_upwards [ho.mem_nhds hi] with z hz
      have hzc := subset_closure hz
      have hz' := mul_le_mul_of_nonneg_right (hmax hzc) (hden z hzc).le
      rw [heq z hzc] at hz'
      linarith only [hz',heq y hy]
    have hdet := (touch ho hi hv.2.2.1 hv.2.1 (hv' y hi)
      hu.2.2.1 hu.2.1 (hu' y hi) (show 0 < R y by linarith) hm).2
    rw [hu.2.2.2.2 y hi,hv.2.2.2.2 y hi,one_pow,one_mul,← mul_assoc] at hdet
    have hsq := le_of_mul_le_mul_right hdet (hp y hi)
    apply le_max_of_le_right
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rwa [mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hs.le]
  have hlow : min (Real.sqrt t) (Real.sqrt s) ≤ R x * Real.sqrt t := by
    obtain ⟨y,hy,hmin⟩ := hb.isCompact_closure.exists_isMinOn hn.closure hc
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hmin (subset_closure hx)) hst.le)
    by_cases h : 1 ≤ R y
    · exact (min_le_left _ _).trans (le_mul_of_one_le_left hst.le h)
    have hi : y ∈ Ω := Classical.byContradiction fun hh => h (hfront y hy hh).ge
    have hm : IsLocalMin (fun z => R y * v z - 1 * u z) y := by
      change ∀ᶠ z in 𝓝 y, R y*v y-1*u y ≤ R y*v z-1*u z
      filter_upwards [ho.mem_nhds hi] with z hz
      have hzc := subset_closure hz
      have hz' := mul_le_mul_of_nonneg_right (hmin hzc) (hden z hzc).le
      rw [heq z hzc] at hz'
      linarith only [hz',heq y hy]
    obtain ⟨hpos,hdet⟩ := touch ho hi hu.2.2.1 hu.2.1 (hu' y hi)
      hv.2.2.1 hv.2.1 (hv' y hi) zero_lt_one hm
    rw [hu.2.2.2.2 y hi,hv.2.2.2.2 y hi,one_pow,one_mul,← mul_assoc] at hdet
    have hsq := le_of_mul_le_mul_right hdet (hp y hi)
    refine (min_le_right _ _).trans ?_
    apply le_of_sq_le_sq _ (mul_pos hpos hst).le
    rwa [mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hs.le]
  have hbound : |Real.sqrt t - R x*Real.sqrt t| ≤ |Real.sqrt s - Real.sqrt t| := by
    rw [abs_le]
    rcases le_total (Real.sqrt s) (Real.sqrt t) with h|h
    · rw [min_eq_right h] at hlow
      rw [max_eq_left h] at hhigh
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      constructor <;> linarith
    · rw [min_eq_left h] at hlow
      rw [max_eq_right h] at hhigh
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      constructor <;> linarith
  have hpos := (hden x (subset_closure hx)).le
  have he : (u x-v x)*Real.sqrt t = (M-v x)*(Real.sqrt t-R x*Real.sqrt t) := by
    linear_combination Real.sqrt t * heq x (subset_closure hx)
  rw [← abs_of_pos hst,← abs_mul,he,abs_mul,abs_of_nonneg hpos,abs_of_pos hst]
  exact mul_le_mul_of_nonneg_left hbound hpos

end PlanarComparison

theorem OMA.solution : OMA.R_mo_315938_R1.H1 := by
  intro Ω F φ u ho hn hb _ _ hp _ hu t ht
  obtain ⟨p,_,hmax⟩ := hb.isCompact_closure.exists_isMaxOn hn.closure (hu t ht).1.1
  obtain ⟨q,_,hmin⟩ := hb.isCompact_closure.exists_isMinOn hn.closure (hu t ht).1.1
  let M := u t p + 1
  have hM : ∀ y ∈ closure Ω, u t y < M := by
    intro y hy
    exact lt_of_le_of_lt (hmax hy) (lt_add_one _)
  refine ⟨(M-u t q)/Real.sqrt t,?_⟩
  intro s hs x hx
  have h := PlanarComparison.compare ho hn hb hp hs ht (hu s hs).1 (hu t ht).1 hM hx
  rw [Real.dist_eq,div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos_of_pos ht)]
  exact h.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (hmin (subset_closure hx)) _) (abs_nonneg _))
