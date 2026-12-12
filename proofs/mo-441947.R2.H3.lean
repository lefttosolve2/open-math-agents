import OMAReductions.R_mo_441947_R2

-- Step mo-441947.R2.H3
-- Credit: @para1lel
-- Thanks to @ordinarybob (note #2398122) for the idea of integrating a gap near zero.

open Set intervalIntegral

private noncomputable def lobe (c x : ℝ) : ℝ := (1 - x^2) * Real.exp (-c*x^2)

private lemma lobe_antitone {c x y : ℝ} (hc : 0 ≤ c) (hx : x^2 ≤ 1)
    (hxy : x^2 ≤ y^2) : lobe c y ≤ lobe c x := by
  unfold lobe
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hxy 1) (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr hc)))
    (sub_nonneg.mpr hx)

/-- At each height one of the original sides is at least as far from zero
as the corresponding point on the centered triangle. -/
private lemma centered {c l u a h : ℝ} (hc : 0 ≤ c) (hl : -1 ≤ l) (hu : u ≤ 1)
    (hlu : l < u)
    (hL : ∀ t ∈ Icc (0:ℝ) 1, t*h ≤ lobe c ((1-t)*l+t*a))
    (hU : ∀ t ∈ Icc (0:ℝ) 1, t*h ≤ lobe c ((1-t)*u+t*a)) :
    ∀ t ∈ Icc (0:ℝ) 1, (1-t)*h ≤ lobe c ((u-l)/2*t) := by
  intro t ht
  have hm : 1-t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h₀ : 0 ≤ (u-l)/2*t := mul_nonneg (by linarith) ht.1
  have h₁ : (u-l)/2*t ≤ 1 := mul_le_one₀ (by linarith) ht.1 ht.2
  have hx : ((u-l)/2*t)^2 ≤ 1 := by nlinarith
  let y := (1-(1-t))*l+(1-t)*a
  let z := (1-(1-t))*u+(1-t)*a
  have e : (u-l)/2*t = (z-y)/2 := by dsimp [y,z]; ring
  by_cases hy : ((u-l)/2*t)^2 ≤ y^2
  · exact (hL _ hm).trans (lobe_antitone hc hx hy)
  · apply (hU _ hm).trans (lobe_antitone hc hx ?_)
    change ((u-l)/2*t)^2 ≤ z^2
    rw [e] at hy ⊢
    nlinarith only [hy, sq_nonneg (y+z)]

private lemma lobe_bounds {c x : ℝ} (hc : 0 ≤ c) (hx : x^2 ≤ 1) :
    1-(1+c)*x^2 ≤ lobe c x ∧ lobe c x * ((1+c)*x^2) ≤ 1 := by
  unfold lobe
  constructor
  · have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-c*x^2)) (sub_nonneg.mpr hx)
    nlinarith only [h, mul_nonneg hc (sq_nonneg (x^2))]
  · rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_le_iff₀ (Real.exp_pos _), one_mul]
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith only [hx, sq_nonneg (x^2), mul_nonneg hc (sq_nonneg (x^2))]

private lemma line_integral (a b p q : ℝ) :
    (∫ t in a..b, p - q*t) = (b-a)*p - q*((b^2-a^2)/2) := by
  rw [integral_sub (continuous_const.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const, smul_eq_mul,
    integral_const_mul q (fun t : ℝ => t), integral_id]

/-- After scaling the half-base to one, the midpoint bound gives `B*h ≤ 8`.
On `[0,h/16]` the parabola `1-B*t²` thus lies above the line `1-t/2`. -/
private lemma normalized_area {B h : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hB : 0 ≤ B) (hh : 0 < h) (h₁ : h ≤ 1) (h₂ : B*h ≤ 8)
    (ht : ∀ t ∈ Icc (0:ℝ) 1, (1-t)*h ≤ f t)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 1-B*t^2 ≤ f t) :
    513*h/1024 ≤ ∫ t in (0:ℝ)..1, f t := by
  have h₀ : 0 ≤ h/16 := by positivity
  have hd : h/16 ≤ 1 := by linarith
  have left : (∫ t in (0:ℝ)..h/16, 1 - (1/2)*t) ≤ ∫ t in (0:ℝ)..h/16, f t := by
    apply integral_mono_on h₀ (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hf.intervalIntegrable _ _)
    intro t htm
    apply le_trans _ (hp t ⟨htm.1, htm.2.trans hd⟩)
    have htB : B*t ≤ 1/2 := by linarith only [mul_le_mul_of_nonneg_left htm.2 hB, h₂]
    nlinarith only [mul_le_mul_of_nonneg_right htB htm.1]
  have right : (∫ t in h/16..1, h - h*t) ≤ ∫ t in h/16..1, f t := by
    apply integral_mono_on hd (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hf.intervalIntegrable _ _)
    intro t htm
    linarith only [ht t ⟨h₀.trans htm.1, htm.2⟩]
  rw [line_integral] at left right
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 (h/16))
    (hf.intervalIntegrable (h/16) 1)]
  apply le_trans _ (add_le_add left right)
  have he : 0 ≤ h*(1-h)*(63-2*h) :=
    mul_nonneg (mul_nonneg hh.le (sub_nonneg.mpr h₁)) (by linarith)
  linarith only [he]

private lemma half_area {c b h : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hh : 0 < h) (ht : ∀ t ∈ Icc (0:ℝ) 1, (1-t)*h ≤ lobe c (b*t)) :
    b*(513*h/1024) ≤ ∫ x in (0:ℝ)..b, lobe c x := by
  let B := (1+c)*b^2
  have hB : 0 ≤ B := by unfold B; positivity
  have hs (t : ℝ) (hm : t ∈ Icc (0:ℝ) 1) : (b*t)^2 ≤ 1 := by
    have hu := mul_le_one₀ hb₁ hm.1 hm.2
    nlinarith [mul_nonneg hb.le hm.1]
  have h₁ : h ≤ 1 := by simpa [lobe] using ht 0 (by simp)
  have h₂ : B*h ≤ 8 := by
    have hm : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
    have hmid := (lobe_bounds hc (hs _ hm)).2
    have hmul := mul_le_mul_of_nonneg_right (ht _ hm)
      (show 0 ≤ (1+c)*(b*(1/2))^2 by positivity)
    unfold B
    linarith only [hmul.trans hmid]
  have hp (t : ℝ) (hm : t ∈ Icc (0:ℝ) 1) : 1-B*t^2 ≤ lobe c (b*t) := by
    simpa only [B, mul_pow, mul_assoc] using (lobe_bounds hc (hs _ hm)).1
  have hi := normalized_area (by unfold lobe; fun_prop) hB hh h₁ h₂ ht hp
  apply (mul_le_mul_of_nonneg_left hi hb.le).trans_eq
  simpa only [smul_eq_mul, mul_zero, mul_one] using
    (smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1) (lobe c) b)

theorem OMA.solution : OMA.R_mo_441947_R2.H3 := by
  refine ⟨512/513, by norm_num, ?_⟩
  rintro r ⟨c,l,u,a,h,hc,hl,hlu,hu,_,hh,hL,hU,rfl⟩
  let b := (u-l)/2
  have hb : 0 < b := by unfold b; linarith
  have hb₁ : b ≤ 1 := by unfold b; linarith
  have hi := half_area hc hb hb₁ hh (centered hc hl hu hlu hL hU)
  have hf : Continuous (lobe c) := by unfold lobe; fun_prop
  have htail : 0 ≤ ∫ x in b..1, lobe c x := by
    apply integral_nonneg hb₁
    intro x hx
    exact mul_nonneg (sub_nonneg.mpr (by nlinarith [hx.2, hb.trans_le hx.1]))
      (Real.exp_pos _).le
  have hhalf : b*(513*h/1024) ≤ ∫ x in (0:ℝ)..1, lobe c x := by
    rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 b) (hf.intervalIntegrable b 1)]
    exact le_add_of_le_of_nonneg hi htail
  have heven : (∫ x in (-1:ℝ)..0, lobe c x) = ∫ x in (0:ℝ)..1, lobe c x := by
    simpa only [lobe, neg_sq, neg_zero] using
      (integral_comp_neg (a := (0:ℝ)) (b := 1) (lobe c)).symm
  have hfull : b*(513*h/512) ≤ ∫ x in (-1:ℝ)..1, lobe c x := by
    rw [← integral_add_adjacent_intervals (hf.intervalIntegrable (-1) 0) (hf.intervalIntegrable 0 1),
      heven]
    linarith only [hhalf]
  have hpos : 0 < ∫ x in (-1:ℝ)..1, lobe c x := lt_of_lt_of_le (by positivity) hfull
  apply (div_le_iff₀ hpos).mpr
  unfold b at hfull
  linarith only [hfull]
