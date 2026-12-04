import OMAStatements.S_mo_473372

open Complex Polynomial Real Set Filter Topology MeasureTheory intervalIntegral

namespace OMA.MO473372

/-! ### Section 1: Rectangle contour integral and logarithmic derivative -/

noncomputable def rectIntegral (f : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ) : ℂ :=
  (∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (y₀ : ℂ) * I)) -
  (∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (y₁ : ℂ) * I)) +
  I • (∫ y : ℝ in y₀..y₁, f ((x₁ : ℂ) + (y : ℂ) * I)) -
  I • (∫ y : ℝ in y₀..y₁, f ((x₀ : ℂ) + (y : ℂ) * I))

lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hf : DifferentiableOn ℂ f (uIcc x₀ x₁ ×ℂ uIcc y₀ y₁)) :
    rectIntegral f x₀ x₁ y₀ y₁ = 0 := by
  let z : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * I
  let w : ℂ := (x₁ : ℂ) + (y₁ : ℂ) * I
  have hzre : z.re = x₀ := by simp [z]
  have hzim : z.im = y₀ := by simp [z]
  have hwre : w.re = x₁ := by simp [w]
  have hwim : w.im = y₁ := by simp [w]
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w (by
    simpa [hzre, hzim, hwre, hwim] using hf)
  simpa [rectIntegral, hzre, hzim, hwre, hwim] using h

lemma rectIntegral_eq_zero_of_continuousOn_diff_off_singleton {f : ℂ → ℂ}
    {x₀ x₁ y₀ y₁ : ℝ} {s₀ : ℂ}
    (hc : ContinuousOn f (uIcc x₀ x₁ ×ℂ uIcc y₀ y₁))
    (hd : ∀ s ∈ (Ioo (min x₀ x₁) (max x₀ x₁) ×ℂ Ioo (min y₀ y₁) (max y₀ y₁)) \ {s₀},
      DifferentiableAt ℂ f s) :
    rectIntegral f x₀ x₁ y₀ y₁ = 0 := by
  let z : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * I
  let w : ℂ := (x₁ : ℂ) + (y₁ : ℂ) * I
  have hzre : z.re = x₀ := by simp [z]
  have hzim : z.im = y₀ := by simp [z]
  have hwre : w.re = x₁ := by simp [w]
  have hwim : w.im = y₁ := by simp [w]
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    f z w {s₀} (Set.countable_singleton s₀)
    (by simpa [hzre, hzim, hwre, hwim] using hc)
    (by simpa [hzre, hzim, hwre, hwim] using hd)
  simpa [rectIntegral, hzre, hzim, hwre, hwim] using h

lemma rectIntegral_congr_boundary {f g : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hb : ∀ x ∈ uIcc x₀ x₁, f ((x : ℂ) + (y₀ : ℂ) * I) = g ((x : ℂ) + (y₀ : ℂ) * I))
    (ht : ∀ x ∈ uIcc x₀ x₁, f ((x : ℂ) + (y₁ : ℂ) * I) = g ((x : ℂ) + (y₁ : ℂ) * I))
    (hr : ∀ y ∈ uIcc y₀ y₁, f ((x₁ : ℂ) + (y : ℂ) * I) = g ((x₁ : ℂ) + (y : ℂ) * I))
    (hl : ∀ y ∈ uIcc y₀ y₁, f ((x₀ : ℂ) + (y : ℂ) * I) = g ((x₀ : ℂ) + (y : ℂ) * I)) :
    rectIntegral f x₀ x₁ y₀ y₁ = rectIntegral g x₀ x₁ y₀ y₁ := by
  unfold rectIntegral
  rw [intervalIntegral.integral_congr hb, intervalIntegral.integral_congr ht,
      intervalIntegral.integral_congr hr, intervalIntegral.integral_congr hl]

lemma rectIntegral_add {f g : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hfb : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₀ : ℂ) * I)) volume x₀ x₁)
    (hgb : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y₀ : ℂ) * I)) volume x₀ x₁)
    (hft : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₁ : ℂ) * I)) volume x₀ x₁)
    (hgt : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y₁ : ℂ) * I)) volume x₀ x₁)
    (hfr : IntervalIntegrable (fun y : ℝ => f ((x₁ : ℂ) + (y : ℂ) * I)) volume y₀ y₁)
    (hgr : IntervalIntegrable (fun y : ℝ => g ((x₁ : ℂ) + (y : ℂ) * I)) volume y₀ y₁)
    (hfl : IntervalIntegrable (fun y : ℝ => f ((x₀ : ℂ) + (y : ℂ) * I)) volume y₀ y₁)
    (hgl : IntervalIntegrable (fun y : ℝ => g ((x₀ : ℂ) + (y : ℂ) * I)) volume y₀ y₁) :
    rectIntegral (fun s => f s + g s) x₀ x₁ y₀ y₁ =
      rectIntegral f x₀ x₁ y₀ y₁ + rectIntegral g x₀ x₁ y₀ y₁ := by
  unfold rectIntegral
  rw [intervalIntegral.integral_add hfb hgb, intervalIntegral.integral_add hft hgt,
      intervalIntegral.integral_add hfr hgr, intervalIntegral.integral_add hfl hgl]
  simp only [smul_eq_mul]
  ring

lemma rectIntegral_sub {f g : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hfb : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₀ : ℂ) * I)) volume x₀ x₁)
    (hgb : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y₀ : ℂ) * I)) volume x₀ x₁)
    (hft : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₁ : ℂ) * I)) volume x₀ x₁)
    (hgt : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y₁ : ℂ) * I)) volume x₀ x₁)
    (hfr : IntervalIntegrable (fun y : ℝ => f ((x₁ : ℂ) + (y : ℂ) * I)) volume y₀ y₁)
    (hgr : IntervalIntegrable (fun y : ℝ => g ((x₁ : ℂ) + (y : ℂ) * I)) volume y₀ y₁)
    (hfl : IntervalIntegrable (fun y : ℝ => f ((x₀ : ℂ) + (y : ℂ) * I)) volume y₀ y₁)
    (hgl : IntervalIntegrable (fun y : ℝ => g ((x₀ : ℂ) + (y : ℂ) * I)) volume y₀ y₁) :
    rectIntegral (fun s => f s - g s) x₀ x₁ y₀ y₁ =
      rectIntegral f x₀ x₁ y₀ y₁ - rectIntegral g x₀ x₁ y₀ y₁ := by
  unfold rectIntegral
  rw [intervalIntegral.integral_sub hfb hgb, intervalIntegral.integral_sub hft hgt,
      intervalIntegral.integral_sub hfr hgr, intervalIntegral.integral_sub hfl hgl]
  simp only [smul_eq_mul]
  ring

lemma rectIntegral_const (c : ℂ) (x₀ x₁ y₀ y₁ : ℝ) :
    rectIntegral (fun _ => c) x₀ x₁ y₀ y₁ = 0 := by
  unfold rectIntegral
  simp

lemma intervalIntegrable_multiset_sum {α : Type*} (m : Multiset α) (g : α → ℝ → ℂ) (u v : ℝ)
    (hg : ∀ a ∈ m, IntervalIntegrable (g a) volume u v) :
    IntervalIntegrable (fun t => (m.map fun a => g a t).sum) volume u v := by
  induction m using Multiset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hg a (Multiset.mem_cons_self a s)).add
      (ih (fun b hb => hg b (Multiset.mem_cons_of_mem hb)))

lemma rectIntegral_multiset_sum {α : Type*} (m : Multiset α) (f : α → ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ)
    (hb : ∀ a ∈ m, IntervalIntegrable (fun x : ℝ => f a ((x : ℂ) + (y₀ : ℂ) * I)) volume x₀ x₁)
    (ht : ∀ a ∈ m, IntervalIntegrable (fun x : ℝ => f a ((x : ℂ) + (y₁ : ℂ) * I)) volume x₀ x₁)
    (hr : ∀ a ∈ m, IntervalIntegrable (fun y : ℝ => f a ((x₁ : ℂ) + (y : ℂ) * I)) volume y₀ y₁)
    (hl : ∀ a ∈ m, IntervalIntegrable (fun y : ℝ => f a ((x₀ : ℂ) + (y : ℂ) * I)) volume y₀ y₁) :
    rectIntegral (fun s => (m.map fun a => f a s).sum) x₀ x₁ y₀ y₁ =
      (m.map fun a => rectIntegral (f a) x₀ x₁ y₀ y₁).sum := by
  induction m using Multiset.induction_on with
  | empty =>
    simp [rectIntegral]
  | cons a s ih =>
    have hb_s : ∀ b ∈ s, IntervalIntegrable (fun x : ℝ => f b ((x : ℂ) + (y₀ : ℂ) * I)) volume x₀ x₁ :=
      fun b h => hb b (Multiset.mem_cons_of_mem h)
    have ht_s : ∀ b ∈ s, IntervalIntegrable (fun x : ℝ => f b ((x : ℂ) + (y₁ : ℂ) * I)) volume x₀ x₁ :=
      fun b h => ht b (Multiset.mem_cons_of_mem h)
    have hr_s : ∀ b ∈ s, IntervalIntegrable (fun y : ℝ => f b ((x₁ : ℂ) + (y : ℂ) * I)) volume y₀ y₁ :=
      fun b h => hr b (Multiset.mem_cons_of_mem h)
    have hl_s : ∀ b ∈ s, IntervalIntegrable (fun y : ℝ => f b ((x₀ : ℂ) + (y : ℂ) * I)) volume y₀ y₁ :=
      fun b h => hl b (Multiset.mem_cons_of_mem h)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [rectIntegral_add
      (hb a (Multiset.mem_cons_self a s)) (intervalIntegrable_multiset_sum s _ _ _ hb_s)
      (ht a (Multiset.mem_cons_self a s)) (intervalIntegrable_multiset_sum s _ _ _ ht_s)
      (hr a (Multiset.mem_cons_self a s)) (intervalIntegrable_multiset_sum s _ _ _ hr_s)
      (hl a (Multiset.mem_cons_self a s)) (intervalIntegrable_multiset_sum s _ _ _ hl_s),
      ih hb_s ht_s hr_s hl_s]

lemma integral_arctan_kernel {u v t₀ c : ℝ} (hc : c ≠ 0) :
    ∫ t in u..v, c / ((t - t₀) ^ 2 + c ^ 2) =
      Real.arctan ((v - t₀) / c) - Real.arctan ((u - t₀) / c) := by
  have hderiv : ∀ t ∈ uIcc u v,
      HasDerivAt (fun t : ℝ => Real.arctan ((t - t₀) / c)) (c / ((t - t₀) ^ 2 + c ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (t - t₀) / c) (1 / c) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).div_const c
    have h2 := h1.arctan
    convert h2 using 1
    field_simp [hc]
    ring
  have hcont : ContinuousOn (fun t : ℝ => c / ((t - t₀) ^ 2 + c ^ 2)) (uIcc u v) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
    intro t _
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    linarith [sq_nonneg (t - t₀)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)

lemma rectIntegral_inv_sub_im {x₀ x₁ y₀ y₁ a b : ℝ}
    (ha0 : x₀ < a) (ha1 : a < x₁) (hb0 : y₀ < b) (hb1 : b < y₁) :
    (rectIntegral (fun s => (s - ((a : ℂ) + (b : ℂ) * I))⁻¹) x₀ x₁ y₀ y₁).im = 2 * Real.pi := by
  set s₀ : ℂ := (a : ℂ) + (b : ℂ) * I
  have hinv_re : ∀ x y : ℝ, (((x : ℂ) + (y : ℂ) * I - s₀)⁻¹).re =
      (x - a) / ((x - a) ^ 2 + (y - b) ^ 2) := by
    intro x y
    have hsub : (x : ℂ) + (y : ℂ) * I - s₀ = ((x - a : ℝ) : ℂ) + ((y - b : ℝ) : ℂ) * I := by
      simp only [s₀, ofReal_sub]; ring
    rw [hsub, Complex.inv_re, Complex.normSq_apply]
    simp [pow_two]
  have hinv_im : ∀ x y : ℝ, (((x : ℂ) + (y : ℂ) * I - s₀)⁻¹).im =
      (b - y) / ((x - a) ^ 2 + (y - b) ^ 2) := by
    intro x y
    have hsub : (x : ℂ) + (y : ℂ) * I - s₀ = ((x - a : ℝ) : ℂ) + ((y - b : ℝ) : ℂ) * I := by
      simp only [s₀, ofReal_sub]; ring
    rw [hsub, Complex.inv_im, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, neg_sub]
    ring
  have hcont_x : ∀ y : ℝ, y ≠ b →
      ContinuousOn (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I - s₀)⁻¹) (uIcc x₀ x₁) := by
    intro y hy
    refine ContinuousOn.inv₀ (by fun_prop) ?_
    intro x _ h0
    have him := congr_arg Complex.im h0
    simp [s₀] at him
    exact hy (sub_eq_zero.mp him)
  have hcont_y : ∀ x : ℝ, x ≠ a →
      ContinuousOn (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I - s₀)⁻¹) (uIcc y₀ y₁) := by
    intro x hx
    refine ContinuousOn.inv₀ (by fun_prop) ?_
    intro y _ h0
    have hre := congr_arg Complex.re h0
    simp [s₀] at hre
    exact hx (sub_eq_zero.mp hre)
  have h1 : (∫ x : ℝ in x₀..x₁, ((x : ℂ) + (y₀ : ℂ) * I - s₀)⁻¹).im =
      Real.arctan ((x₁ - a) / (b - y₀)) - Real.arctan ((x₀ - a) / (b - y₀)) := by
    rw [← Complex.imCLM_apply,
        ← Complex.imCLM.intervalIntegral_comp_comm ((hcont_x y₀ (ne_of_lt hb0)).intervalIntegrable)]
    simp only [Complex.imCLM_apply, hinv_im]
    have hsq : ∀ x : ℝ, (x - a) ^ 2 + (y₀ - b) ^ 2 = (x - a) ^ 2 + (b - y₀) ^ 2 := fun x => by ring
    simp_rw [hsq]
    exact integral_arctan_kernel (sub_ne_zero.mpr (ne_of_gt hb0))
  have h2 : (∫ x : ℝ in x₀..x₁, ((x : ℂ) + (y₁ : ℂ) * I - s₀)⁻¹).im =
      -(Real.arctan ((x₁ - a) / (y₁ - b)) - Real.arctan ((x₀ - a) / (y₁ - b))) := by
    rw [← Complex.imCLM_apply,
        ← Complex.imCLM.intervalIntegral_comp_comm ((hcont_x y₁ (ne_of_gt hb1)).intervalIntegrable)]
    simp only [Complex.imCLM_apply, hinv_im]
    have hneg : ∀ x : ℝ, (b - y₁) / ((x - a) ^ 2 + (y₁ - b) ^ 2) =
        -((y₁ - b) / ((x - a) ^ 2 + (y₁ - b) ^ 2)) := fun x => by ring
    simp_rw [hneg, intervalIntegral.integral_neg]
    rw [integral_arctan_kernel (sub_ne_zero.mpr (ne_of_gt hb1))]
  have h3 : (∫ y : ℝ in y₀..y₁, ((x₁ : ℂ) + (y : ℂ) * I - s₀)⁻¹).re =
      Real.arctan ((y₁ - b) / (x₁ - a)) - Real.arctan ((y₀ - b) / (x₁ - a)) := by
    rw [← Complex.reCLM_apply,
        ← Complex.reCLM.intervalIntegral_comp_comm ((hcont_y x₁ (ne_of_gt ha1)).intervalIntegrable)]
    simp only [Complex.reCLM_apply, hinv_re]
    have hcomm : ∀ y : ℝ, (x₁ - a) ^ 2 + (y - b) ^ 2 = (y - b) ^ 2 + (x₁ - a) ^ 2 := fun y => by ring
    simp_rw [hcomm]
    exact integral_arctan_kernel (sub_ne_zero.mpr (ne_of_gt ha1))
  have h4 : (∫ y : ℝ in y₀..y₁, ((x₀ : ℂ) + (y : ℂ) * I - s₀)⁻¹).re =
      -(Real.arctan ((y₁ - b) / (a - x₀)) - Real.arctan ((y₀ - b) / (a - x₀))) := by
    rw [← Complex.reCLM_apply,
        ← Complex.reCLM.intervalIntegral_comp_comm ((hcont_y x₀ (ne_of_lt ha0)).intervalIntegrable)]
    simp only [Complex.reCLM_apply, hinv_re]
    have hneg : ∀ y : ℝ, (x₀ - a) / ((x₀ - a) ^ 2 + (y - b) ^ 2) =
        -((a - x₀) / ((y - b) ^ 2 + (a - x₀) ^ 2)) := fun y => by ring
    simp_rw [hneg, intervalIntegral.integral_neg]
    rw [integral_arctan_kernel (sub_ne_zero.mpr (ne_of_gt ha0))]
  unfold rectIntegral
  simp only [sub_im, add_im, smul_eq_mul, mul_im, I_re, zero_mul, I_im, one_mul, zero_add]
  rw [h1, h2, h3, h4]
  have hp1 : 0 < (x₁ - a) / (b - y₀) := div_pos (sub_pos.mpr ha1) (sub_pos.mpr hb0)
  have hp2 : 0 < (a - x₀) / (b - y₀) := div_pos (sub_pos.mpr ha0) (sub_pos.mpr hb0)
  have hp3 : 0 < (x₁ - a) / (y₁ - b) := div_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)
  have hp4 : 0 < (a - x₀) / (y₁ - b) := div_pos (sub_pos.mpr ha0) (sub_pos.mpr hb1)
  have hi1 : Real.arctan ((b - y₀) / (x₁ - a)) = Real.pi / 2 - Real.arctan ((x₁ - a) / (b - y₀)) := by
    simpa [inv_div] using Real.arctan_inv_of_pos hp1
  have hi2 : Real.arctan ((b - y₀) / (a - x₀)) = Real.pi / 2 - Real.arctan ((a - x₀) / (b - y₀)) := by
    simpa [inv_div] using Real.arctan_inv_of_pos hp2
  have hi3 : Real.arctan ((y₁ - b) / (x₁ - a)) = Real.pi / 2 - Real.arctan ((x₁ - a) / (y₁ - b)) := by
    simpa [inv_div] using Real.arctan_inv_of_pos hp3
  have hi4 : Real.arctan ((y₁ - b) / (a - x₀)) = Real.pi / 2 - Real.arctan ((a - x₀) / (y₁ - b)) := by
    simpa [inv_div] using Real.arctan_inv_of_pos hp4
  have hn1 : Real.arctan ((x₀ - a) / (b - y₀)) = -Real.arctan ((a - x₀) / (b - y₀)) := by
    rw [← Real.arctan_neg]; congr 1; ring
  have hn2 : Real.arctan ((x₀ - a) / (y₁ - b)) = -Real.arctan ((a - x₀) / (y₁ - b)) := by
    rw [← Real.arctan_neg]; congr 1; ring
  have hn3 : Real.arctan ((y₀ - b) / (x₁ - a)) = -Real.arctan ((b - y₀) / (x₁ - a)) := by
    rw [← Real.arctan_neg]; congr 1; ring
  have hn4 : Real.arctan ((y₀ - b) / (a - x₀)) = -Real.arctan ((b - y₀) / (a - x₀)) := by
    rw [← Real.arctan_neg]; congr 1; ring
  rw [hn1, hn2, hn3, hn4, hi1, hi2, hi3, hi4]
  ring

lemma tendsto_exp_div_sub_inv_zero :
    Tendsto (fun h : ℂ => Complex.exp h / (Complex.exp h - 1) - h⁻¹) (𝓝[≠] 0) (𝓝 ((1 / 2 : ℂ))) := by
  have hrem : ∀ h : ℂ, ‖h‖ ≤ 1 →
      ‖Complex.exp h - (1 + h + h ^ 2 / 2)‖ ≤ ‖h‖ ^ 3 := by
    intro h hh
    have hb := Complex.exp_bound hh (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    calc ‖Complex.exp h - (1 + h + h ^ 2 / 2)‖
        ≤ ‖h‖ ^ 3 * ((Nat.succ 3 : ℝ) * (Nat.factorial 3 * 3 : ℝ)⁻¹) := hb
      _ ≤ ‖h‖ ^ 3 * 1 := by
          gcongr
          norm_num [Nat.factorial]
      _ = ‖h‖ ^ 3 := mul_one _
  have h1 : Tendsto (fun h : ℂ => (h * Complex.exp h - (Complex.exp h - 1)) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / 2 : ℂ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (show 0 < min (1 / 2) (ε / 4) by positivity))] with h hh0 hball
    rw [Metric.mem_ball, dist_zero_right] at hball
    have hh1 : ‖h‖ ≤ 1 := by linarith [lt_of_lt_of_le hball (min_le_left _ _)]
    have hε4 : ‖h‖ < ε / 4 := lt_of_lt_of_le hball (min_le_right _ _)
    have hh0' : h ≠ 0 := hh0
    set R : ℂ := Complex.exp h - (1 + h + h ^ 2 / 2)
    have hR : ‖R‖ ≤ ‖h‖ ^ 3 := hrem h hh1
    have hdiff : (h * Complex.exp h - (Complex.exp h - 1)) / h ^ 2 - 1 / 2 =
        h / 2 + (h - 1) * R / h ^ 2 := by
      have hexp : Complex.exp h = 1 + h + h ^ 2 / 2 + R := by simp [R]
      rw [hexp]
      field_simp [hh0']
      ring
    rw [dist_eq_norm, hdiff]
    have hnorm1 : ‖h - 1‖ ≤ 2 := by
      calc ‖h - 1‖ ≤ ‖h‖ + ‖(1 : ℂ)‖ := norm_sub_le h 1
        _ ≤ 1 + 1 := by simp [hh1]
        _ = 2 := by norm_num
    have hnorm2 : ‖(h - 1) * R / h ^ 2‖ ≤ 2 * ‖h‖ := by
      rw [norm_div, norm_mul, norm_pow]
      have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0'
      rw [div_le_iff₀ (pow_pos hpos 2)]
      calc ‖h - 1‖ * ‖R‖ ≤ 2 * ‖h‖ ^ 3 := mul_le_mul hnorm1 hR (norm_nonneg R) (by norm_num)
        _ = 2 * ‖h‖ * ‖h‖ ^ 2 := by ring
    calc ‖h / 2 + (h - 1) * R / h ^ 2‖
        ≤ ‖h / 2‖ + ‖(h - 1) * R / h ^ 2‖ := norm_add_le _ _
      _ ≤ ‖h‖ / 2 + 2 * ‖h‖ := by
          rw [norm_div, Complex.norm_ofNat]
          linarith
      _ = 5 / 2 * ‖h‖ := by ring
      _ < ε := by linarith
  have h2 : Tendsto (fun h : ℂ => (Complex.exp h - 1) / h) (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
    have hd := (Complex.hasDerivAt_exp 0).tendsto_slope_zero
    simpa [smul_eq_mul, div_eq_inv_mul] using hd
  have hquot := h1.div h2 one_ne_zero
  simp only [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 by norm_num))] with h hh0 hball
  have hh0' : h ≠ 0 := hh0
  rw [Metric.mem_ball, dist_zero_right] at hball
  have hexp_ne : Complex.exp h - 1 ≠ 0 := by
    intro h0
    have heq : Complex.exp h = Complex.exp 0 := by rw [Complex.exp_zero]; exact sub_eq_zero.mp h0
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    rcases heq with ⟨k, hk⟩
    simp only [zero_add] at hk
    have hk0 : k = 0 := by
      by_contra hne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hnorm : ‖h‖ = |(k : ℝ)| * (2 * Real.pi) := by
        rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    subst hk0
    simp at hk
    exact hh0' hk
  dsimp only [Pi.div_apply]
  field_simp [hh0', hexp_ne]

lemma rectIntegral_exp_div_sub_of_ne {x₀ x₁ y₀ y₁ : ℝ} {w : ℂ}
    (hne : ∀ s ∈ uIcc x₀ x₁ ×ℂ uIcc y₀ y₁, Complex.exp s ≠ w) :
    rectIntegral (fun s => Complex.exp s / (Complex.exp s - w)) x₀ x₁ y₀ y₁ = 0 := by
  apply rectIntegral_eq_zero_of_differentiableOn
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  exact Complex.differentiableAt_exp.div (Complex.differentiableAt_exp.sub (differentiableAt_const w))
    (sub_ne_zero.mpr (hne s hs))

lemma rectIntegral_exp_div_sub_im_of_mem {x₀ x₁ y₀ y₁ : ℝ} {s₀ : ℂ}
    (hx : x₀ < x₁) (hy : y₀ < y₁) (hy2 : y₁ < y₀ + 2 * Real.pi)
    (hre0 : x₀ < s₀.re) (hre1 : s₀.re < x₁) (him0 : y₀ < s₀.im) (him1 : s₀.im < y₁) :
    (rectIntegral (fun s => Complex.exp s / (Complex.exp s - Complex.exp s₀)) x₀ x₁ y₀ y₁).im =
      2 * Real.pi := by
  have hinj : ∀ s ∈ uIcc x₀ x₁ ×ℂ uIcc y₀ y₁, Complex.exp s = Complex.exp s₀ → s = s₀ := by
    intro s hs heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    rcases heq with ⟨k, hk⟩
    have him : s.im = s₀.im + k * (2 * Real.pi) := by
      have := congr_arg Complex.im hk
      simpa [mul_assoc] using this
    have hs_im : s.im ∈ Icc y₀ y₁ := by
      rw [uIcc_of_le hy.le] at hs
      exact hs.2
    have hk0 : k = 0 := by
      by_contra hne
      have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rcases le_or_gt (k : ℝ) 0 with hk_le | hk_gt
      · have : (k : ℝ) ≤ -1 := by
          rw [abs_of_nonpos hk_le] at habs; linarith
        nlinarith [hs_im.1, him1, Real.pi_pos]
      · have : (1 : ℝ) ≤ (k : ℝ) := by
          rw [abs_of_pos hk_gt] at habs; linarith
        nlinarith [hs_im.2, him0, Real.pi_pos]
    subst hk0
    simpa using hk
  let g : ℂ → ℂ := fun s =>
    if s = s₀ then (1 / 2 : ℂ) else Complex.exp s / (Complex.exp s - Complex.exp s₀) - (s - s₀)⁻¹
  have hg_cont : ContinuousOn g (uIcc x₀ x₁ ×ℂ uIcc y₀ y₁) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hss : s = s₀
    · rw [hss, continuousAt_iff_punctured_nhds, show g s₀ = (1 / 2 : ℂ) from if_pos rfl]
      have hcomp : Tendsto (fun z : ℂ => z - s₀) (𝓝[≠] s₀) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have : Tendsto (fun z : ℂ => z - s₀) (𝓝 s₀) (𝓝 (s₀ - s₀)) :=
            (continuous_id.sub continuous_const).continuousAt
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hzne
          exact sub_ne_zero.mpr hzne
      have ht := tendsto_exp_div_sub_inv_zero.comp hcomp
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hzne
      have hzne' : z ≠ s₀ := hzne
      simp only [Function.comp_def, g]
      rw [if_neg hzne']
      have hfactor : Complex.exp z / (Complex.exp z - Complex.exp s₀) =
          Complex.exp (z - s₀) / (Complex.exp (z - s₀) - 1) := by
        have hne0 : Complex.exp s₀ ≠ 0 := Complex.exp_ne_zero s₀
        have heq1 : Complex.exp z = Complex.exp (z - s₀) * Complex.exp s₀ := by
          rw [← Complex.exp_add, sub_add_cancel]
        rw [heq1]
        have hsub : Complex.exp (z - s₀) * Complex.exp s₀ - Complex.exp s₀ =
            (Complex.exp (z - s₀) - 1) * Complex.exp s₀ := by ring
        rw [hsub, mul_div_mul_right _ _ hne0]
      rw [hfactor]
    · have hne_exp : Complex.exp s ≠ Complex.exp s₀ := fun h => hss (hinj s hs h)
      have hcont_at : ContinuousAt
          (fun z => Complex.exp z / (Complex.exp z - Complex.exp s₀) - (z - s₀)⁻¹) s := by
        refine (Complex.continuous_exp.continuousAt.div
          (Complex.continuous_exp.continuousAt.sub continuousAt_const)
          (sub_ne_zero.mpr hne_exp)).sub ?_
        exact (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hss)
      refine hcont_at.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hss] with z hz
      simp [g, if_neg hz]
  have hg_diff : ∀ s ∈ (Ioo (min x₀ x₁) (max x₀ x₁) ×ℂ Ioo (min y₀ y₁) (max y₀ y₁)) \ {s₀},
      DifferentiableAt ℂ g s := by
    intro s hs
    have hsne : s ≠ s₀ := hs.2
    have hsmem : s ∈ uIcc x₀ x₁ ×ℂ uIcc y₀ y₁ := by
      rw [uIcc_of_le hx.le, uIcc_of_le hy.le]
      rw [min_eq_left hx.le, max_eq_right hx.le, min_eq_left hy.le, max_eq_right hy.le] at hs
      exact ⟨Ioo_subset_Icc_self hs.1.1, Ioo_subset_Icc_self hs.1.2⟩
    have hne_exp : Complex.exp s ≠ Complex.exp s₀ := fun h => hsne (hinj s hsmem h)
    have hda : DifferentiableAt ℂ
        (fun z => Complex.exp z / (Complex.exp z - Complex.exp s₀) - (z - s₀)⁻¹) s := by
      refine (Complex.differentiableAt_exp.div
        (Complex.differentiableAt_exp.sub (differentiableAt_const _))
        (sub_ne_zero.mpr hne_exp)).sub ?_
      exact (differentiableAt_id.sub (differentiableAt_const _)).inv (sub_ne_zero.mpr hsne)
    refine hda.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hsne] with z hz
    simp [g, if_neg hz]
  have hg_zero : rectIntegral g x₀ x₁ y₀ y₁ = 0 :=
    rectIntegral_eq_zero_of_continuousOn_diff_off_singleton hg_cont hg_diff
  have hneq_b : ∀ x ∈ uIcc x₀ x₁, ((x : ℂ) + (y₀ : ℂ) * I) ≠ s₀ := by
    intro x _ h; have := congr_arg Complex.im h; simp at this; linarith
  have hneq_t : ∀ x ∈ uIcc x₀ x₁, ((x : ℂ) + (y₁ : ℂ) * I) ≠ s₀ := by
    intro x _ h; have := congr_arg Complex.im h; simp at this; linarith
  have hneq_r : ∀ y ∈ uIcc y₀ y₁, ((x₁ : ℂ) + (y : ℂ) * I) ≠ s₀ := by
    intro y _ h; have := congr_arg Complex.re h; simp at this; linarith
  have hneq_l : ∀ y ∈ uIcc y₀ y₁, ((x₀ : ℂ) + (y : ℂ) * I) ≠ s₀ := by
    intro y _ h; have := congr_arg Complex.re h; simp at this; linarith
  have hcongr : rectIntegral g x₀ x₁ y₀ y₁ =
      rectIntegral (fun s => Complex.exp s / (Complex.exp s - Complex.exp s₀) - (s - s₀)⁻¹)
        x₀ x₁ y₀ y₁ := by
    apply rectIntegral_congr_boundary
    · intro x hx'; exact if_neg (hneq_b x hx')
    · intro x hx'; exact if_neg (hneq_t x hx')
    · intro y hy'; exact if_neg (hneq_r y hy')
    · intro y hy'; exact if_neg (hneq_l y hy')
  have hcont_exp : ContinuousOn (fun s => Complex.exp s / (Complex.exp s - Complex.exp s₀))
      (uIcc x₀ x₁ ×ℂ uIcc y₀ y₁ \ {s₀}) := by
    intro s hs
    refine (DifferentiableAt.continuousAt (𝕜 := ℂ) ?_).continuousWithinAt
    have hne_exp : Complex.exp s ≠ Complex.exp s₀ := fun h => hs.2 (hinj s hs.1 h)
    exact Complex.differentiableAt_exp.div
      (Complex.differentiableAt_exp.sub (differentiableAt_const _))
      (sub_ne_zero.mpr hne_exp)
  have hint_exp_b : IntervalIntegrable
      (fun x : ℝ => Complex.exp ((x : ℂ) + (y₀ : ℂ) * I) / (Complex.exp ((x : ℂ) + (y₀ : ℂ) * I) - Complex.exp s₀))
      volume x₀ x₁ := by
    have hmaps : Set.MapsTo (fun x : ℝ => (x : ℂ) + (y₀ : ℂ) * I) (uIcc x₀ x₁)
        (uIcc x₀ x₁ ×ℂ uIcc y₀ y₁ \ {s₀}) :=
      fun x hx' => ⟨⟨by simpa using hx', by simp⟩, hneq_b x hx'⟩
    exact (hcont_exp.comp (by fun_prop) hmaps).intervalIntegrable
  have hint_exp_t : IntervalIntegrable
      (fun x : ℝ => Complex.exp ((x : ℂ) + (y₁ : ℂ) * I) / (Complex.exp ((x : ℂ) + (y₁ : ℂ) * I) - Complex.exp s₀))
      volume x₀ x₁ := by
    have hmaps : Set.MapsTo (fun x : ℝ => (x : ℂ) + (y₁ : ℂ) * I) (uIcc x₀ x₁)
        (uIcc x₀ x₁ ×ℂ uIcc y₀ y₁ \ {s₀}) :=
      fun x hx' => ⟨⟨by simpa using hx', by simp⟩, hneq_t x hx'⟩
    exact (hcont_exp.comp (by fun_prop) hmaps).intervalIntegrable
  have hint_exp_r : IntervalIntegrable
      (fun y : ℝ => Complex.exp ((x₁ : ℂ) + (y : ℂ) * I) / (Complex.exp ((x₁ : ℂ) + (y : ℂ) * I) - Complex.exp s₀))
      volume y₀ y₁ := by
    have hmaps : Set.MapsTo (fun y : ℝ => (x₁ : ℂ) + (y : ℂ) * I) (uIcc y₀ y₁)
        (uIcc x₀ x₁ ×ℂ uIcc y₀ y₁ \ {s₀}) :=
      fun y hy' => ⟨⟨by simp, by simpa using hy'⟩, hneq_r y hy'⟩
    exact (hcont_exp.comp (by fun_prop) hmaps).intervalIntegrable
  have hint_exp_l : IntervalIntegrable
      (fun y : ℝ => Complex.exp ((x₀ : ℂ) + (y : ℂ) * I) / (Complex.exp ((x₀ : ℂ) + (y : ℂ) * I) - Complex.exp s₀))
      volume y₀ y₁ := by
    have hmaps : Set.MapsTo (fun y : ℝ => (x₀ : ℂ) + (y : ℂ) * I) (uIcc y₀ y₁)
        (uIcc x₀ x₁ ×ℂ uIcc y₀ y₁ \ {s₀}) :=
      fun y hy' => ⟨⟨by simp, by simpa using hy'⟩, hneq_l y hy'⟩
    exact (hcont_exp.comp (by fun_prop) hmaps).intervalIntegrable
  have hint_inv_b : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (y₀ : ℂ) * I - s₀)⁻¹) volume x₀ x₁ :=
    (ContinuousOn.inv₀ (by fun_prop) (fun x hx' => sub_ne_zero.mpr (hneq_b x hx'))).intervalIntegrable
  have hint_inv_t : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (y₁ : ℂ) * I - s₀)⁻¹) volume x₀ x₁ :=
    (ContinuousOn.inv₀ (by fun_prop) (fun x hx' => sub_ne_zero.mpr (hneq_t x hx'))).intervalIntegrable
  have hint_inv_r : IntervalIntegrable (fun y : ℝ => ((x₁ : ℂ) + (y : ℂ) * I - s₀)⁻¹) volume y₀ y₁ :=
    (ContinuousOn.inv₀ (by fun_prop) (fun y hy' => sub_ne_zero.mpr (hneq_r y hy'))).intervalIntegrable
  have hint_inv_l : IntervalIntegrable (fun y : ℝ => ((x₀ : ℂ) + (y : ℂ) * I - s₀)⁻¹) volume y₀ y₁ :=
    (ContinuousOn.inv₀ (by fun_prop) (fun y hy' => sub_ne_zero.mpr (hneq_l y hy'))).intervalIntegrable
  rw [hcongr, rectIntegral_sub hint_exp_b hint_inv_b hint_exp_t hint_inv_t
      hint_exp_r hint_inv_r hint_exp_l hint_inv_l] at hg_zero
  have heq : rectIntegral (fun s => Complex.exp s / (Complex.exp s - Complex.exp s₀)) x₀ x₁ y₀ y₁ =
      rectIntegral (fun s => (s - s₀)⁻¹) x₀ x₁ y₀ y₁ := sub_eq_zero.mp hg_zero
  rw [heq]
  have hs₀ : s₀ = (s₀.re : ℂ) + (s₀.im : ℂ) * I := (Complex.re_add_im s₀).symm
  conv_lhs => rw [hs₀]
  exact rectIntegral_inv_sub_im hre0 hre1 him0 him1

/-! ### Section 2: Continuous argument along a C^1 curve -/

noncomputable def argDelta (γ γ' : ℝ → ℂ) (a t : ℝ) : ℝ :=
  (∫ s in a..t, γ' s / γ s).im

lemma hasDerivAt_argDelta {γ γ' : ℝ → ℂ} {U : Set ℝ} {a b : ℝ}
    (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hγ0 : ∀ t ∈ U, γ t ≠ 0)
    (hd : ∀ t ∈ U, HasDerivAt γ (γ' t) t)
    (hc : ContinuousOn γ' U) :
    ∀ t ∈ Icc a b, HasDerivAt (fun u => argDelta γ γ' a u) ((γ' t / γ t).im) t := by
  have hγc : ContinuousOn γ U := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hqc : ContinuousOn (fun s => γ' s / γ s) U := hc.div hγc hγ0
  intro t ht
  have hint : IntervalIntegrable (fun s => γ' s / γ s) volume a t := by
    refine (hqc.mono ?_).intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (Icc_subset_Icc_right ht.2).trans hsub
  have hmeas : StronglyMeasurableAtFilter (fun s => γ' s / γ s) (𝓝 t) volume :=
    hqc.stronglyMeasurableAtFilter hU t (hsub ht)
  have hca : ContinuousAt (fun s => γ' s / γ s) t := hqc.continuousAt (hU.mem_nhds (hsub ht))
  have hL := intervalIntegral.integral_hasDerivAt_right hint hmeas hca
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hL

lemma curve_phase_identity {γ γ' : ℝ → ℂ} {U : Set ℝ} {a b Ψ₀ : ℝ}
    (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hγ0 : ∀ t ∈ U, γ t ≠ 0)
    (hd : ∀ t ∈ U, HasDerivAt γ (γ' t) t)
    (hc : ContinuousOn γ' U)
    (hinit : γ a = (‖γ a‖ : ℂ) * Complex.exp ((Ψ₀ : ℂ) * I)) :
    ∀ t ∈ Icc a b, γ t = (‖γ t‖ : ℂ) * Complex.exp (((Ψ₀ + argDelta γ γ' a t : ℝ) : ℂ) * I) := by
  have hγc : ContinuousOn γ U := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hqc : ContinuousOn (fun s => γ' s / γ s) U := hc.div hγc hγ0
  let L : ℝ → ℂ := fun t => ∫ s in a..t, γ' s / γ s
  have hL_deriv : ∀ t ∈ Icc a b, HasDerivAt L (γ' t / γ t) t := by
    intro t ht
    have hint : IntervalIntegrable (fun s => γ' s / γ s) volume a t := by
      refine (hqc.mono ?_).intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact (Icc_subset_Icc_right ht.2).trans hsub
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hqc.stronglyMeasurableAtFilter hU t (hsub ht))
      (hqc.continuousAt (hU.mem_nhds (hsub ht)))
  let h : ℝ → ℂ := fun t => γ t * Complex.exp (-L t)
  have hh_deriv : ∀ t ∈ Icc a b, HasDerivAt h 0 t := by
    intro t ht
    have h1 := hd t (hsub ht)
    have h2 := (hL_deriv t ht).neg.cexp
    have h3 : HasDerivAt h
        (γ' t * Complex.exp (-L t) + γ t * (Complex.exp (-L t) * -(γ' t / γ t))) t := h1.mul h2
    have hne : γ t ≠ 0 := hγ0 t (hsub ht)
    have hzero : γ' t * Complex.exp (-L t) + γ t * (Complex.exp (-L t) * -(γ' t / γ t)) = 0 := by
      field_simp [hne]; ring
    rwa [hzero] at h3
  intro t ht
  have hht : h t = h a := by
    rcases eq_or_lt_of_le (le_trans ht.1 ht.2) with hab | hab
    · have hta : t = a := le_antisymm (hab ▸ ht.2) ht.1
      rw [hta]
    · exact Convex.is_const_of_fderivWithin_eq_zero (convex_Icc a b)
        (fun x hx => (hh_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (((hh_deriv x hx).hasFDerivAt.hasFDerivWithinAt).fderivWithin
          (uniqueDiffOn_Icc hab x hx)).trans (by simp))
        ht ⟨le_rfl, hab.le⟩
  have hLa : L a = 0 := intervalIntegral.integral_same
  have hγt : γ t = γ a * Complex.exp (L t) := by
    have h1 : γ t * Complex.exp (-L t) = γ a := by simpa [h, hLa] using hht
    calc γ t = γ t * Complex.exp (-L t) * Complex.exp (L t) := by
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = γ a * Complex.exp (L t) := by rw [h1]
  have hLsplit : Complex.exp (L t) = (Real.exp (L t).re : ℂ) * Complex.exp (((L t).im : ℂ) * I) := by
    conv_lhs => rw [← Complex.re_add_im (L t)]
    rw [Complex.exp_add, Complex.ofReal_exp]
  have hnorm_t : ‖γ t‖ = ‖γ a‖ * Real.exp (L t).re := by
    rw [hγt, norm_mul, Complex.norm_exp]
  rw [hnorm_t]
  conv_lhs => rw [hγt, hinit, hLsplit]
  push_cast [argDelta, L]
  rw [add_mul, Complex.exp_add]
  ring

lemma canonical_neg_angle {z : ℂ} (hz : z.re < 0) :
    ∃ α : ℝ, Real.pi / 2 < α ∧ α < 3 * Real.pi / 2 ∧
      z = (‖z‖ : ℂ) * Complex.exp ((α : ℂ) * I) := by
  refine ⟨Complex.arg (-z) + Real.pi, ?_, ?_, ?_⟩
  · have hpos : 0 < (-z).re := by simp; linarith
    have habs : |Complex.arg (-z)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos)
    linarith [(abs_lt.mp habs).1]
  · have hpos : 0 < (-z).re := by simp; linarith
    have habs : |Complex.arg (-z)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos)
    linarith [(abs_lt.mp habs).2]
  · have h1 := Complex.norm_mul_exp_arg_mul_I (-z)
    rw [norm_neg] at h1
    have h2 : Complex.exp (((Complex.arg (-z) + Real.pi : ℝ) : ℂ) * I) =
        -Complex.exp ((Complex.arg (-z) : ℂ) * I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [h2, mul_neg, h1, neg_neg]

lemma angle_eq_of_exp_eq_of_abs_lt {α β : ℝ} (h : Complex.exp ((α : ℂ) * I) = Complex.exp ((β : ℂ) * I))
    (hdist : |α - β| < 2 * Real.pi) : α = β := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨k, hk⟩
  have him : α = β + k * (2 * Real.pi) := by
    have := congr_arg Complex.im hk
    simpa [mul_assoc] using this
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hdiff : |α - β| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [him, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  subst hk0
  simp at him
  exact him

lemma re_norm_mul_exp (r θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * I)).re = r * Real.cos θ := by
  rw [Complex.exp_mul_I]
  simp [mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_im]

lemma im_norm_mul_exp (r θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * I)).im = r * Real.sin θ := by
  rw [Complex.exp_mul_I]
  simp [mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_im]

lemma barrier_avoid_gt {Ψ : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn Ψ (Icc a b)) (ha : c < Ψ a) (hne : ∀ t ∈ Icc a b, Ψ t ≠ c) :
    c < Ψ b := by
  by_contra hle
  push Not at hle
  have hmem : c ∈ Icc (Ψ b) (Ψ a) := ⟨hle, ha.le⟩
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc' hab hc hmem
  exact hne t ht htc

lemma barrier_avoid_lt {Ψ : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn Ψ (Icc a b)) (ha : Ψ a < c) (hne : ∀ t ∈ Icc a b, Ψ t ≠ c) :
    Ψ b < c := by
  by_contra hge
  push Not at hge
  have hmem : c ∈ Icc (Ψ a) (Ψ b) := ⟨ha.le, hge⟩
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc hab hc hmem
  exact hne t ht htc

lemma barrier_upward {Ψ Ψ' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt Ψ (Ψ' t) t)
    (ha : c < Ψ a)
    (hup : ∀ t ∈ Icc a b, Ψ t = c → 0 < Ψ' t) :
    c < Ψ b := by
  by_contra hle
  push Not at hle
  let S : Set ℝ := {t ∈ Icc a b | Ψ t ≤ c}
  have hSne : S.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hle⟩
  have hSbd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  have hΨc : ContinuousOn Ψ (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hSclosed : IsClosed S :=
    hΨc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set t₀ : ℝ := sInf S
  have ht₀S : t₀ ∈ S := hSclosed.csInf_mem hSne hSbd
  have ht₀_gt : a < t₀ := by
    rcases eq_or_lt_of_le ht₀S.1.1 with heq | hlt
    · exfalso; rw [← heq] at ht₀S; linarith [ht₀S.2]
    · exact hlt
  have hgt_left : ∀ t ∈ Ico a t₀, c < Ψ t := by
    intro t ht
    by_contra hle'
    push Not at hle'
    have htS : t ∈ S := ⟨⟨ht.1, le_trans ht.2.le ht₀S.1.2⟩, hle'⟩
    exact not_le_of_gt ht.2 (csInf_le hSbd htS)
  have ht₀_eq : Ψ t₀ = c := by
    apply le_antisymm ht₀S.2
    have htend : Tendsto Ψ (𝓝[<] t₀) (𝓝 (Ψ t₀)) :=
      (hd t₀ ht₀S.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[<] t₀, c ≤ Ψ t := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_gt] with t ht
      exact (hgt_left t ⟨ht.1.le, ht.2⟩).le
    exact ge_of_tendsto htend hev
  have hpos : 0 < Ψ' t₀ := hup t₀ ht₀S.1 ht₀_eq
  have hslope : Tendsto (fun t => (Ψ t - Ψ t₀) / (t - t₀)) (𝓝[<] t₀) (𝓝 (Ψ' t₀)) := by
    have h1 := (hd t₀ ht₀S.1).tendsto_slope
    have h2 : Tendsto (slope Ψ t₀) (𝓝[<] t₀) (𝓝 (Ψ' t₀)) :=
      h1.mono_left (nhdsWithin_mono t₀ (fun t ht => ne_of_lt ht))
    have h3 : (fun t => (Ψ t - Ψ t₀) / (t - t₀)) = slope Ψ t₀ := by
      ext t; simp [slope_def_field]
    rw [h3]
    exact h2
  have hev_pos : ∀ᶠ t in 𝓝[<] t₀, 0 < (Ψ t - Ψ t₀) / (t - t₀) :=
    hslope.eventually (Ioi_mem_nhds hpos)
  have hev_both : ∀ᶠ t in 𝓝[<] t₀, t ∈ Ioo a t₀ ∧ 0 < (Ψ t - Ψ t₀) / (t - t₀) := by
    filter_upwards [Ioo_mem_nhdsLT ht₀_gt, hev_pos] with t h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨t, ht_ioo, hdiv⟩ := hev_both.exists
  have hlt_neg : t - t₀ < 0 := sub_neg.mpr ht_ioo.2
  have hnum_neg : Ψ t - Ψ t₀ < 0 := by
    have hmul := mul_neg_of_pos_of_neg hdiv hlt_neg
    rw [div_mul_cancel₀ _ (ne_of_lt hlt_neg)] at hmul
    exact hmul
  have hgt_t : c < Ψ t := hgt_left t ⟨ht_ioo.1.le, ht_ioo.2⟩
  linarith

lemma argDelta_of_re_neg {γ γ' : ℝ → ℂ} {U : Set ℝ} {a b αa αb : ℝ} (hab : a ≤ b)
    (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hγ0 : ∀ t ∈ U, γ t ≠ 0)
    (hd : ∀ t ∈ U, HasDerivAt γ (γ' t) t)
    (hc : ContinuousOn γ' U)
    (hre : ∀ t ∈ Icc a b, (γ t).re < 0)
    (hαa1 : Real.pi / 2 < αa) (hαa2 : αa < 3 * Real.pi / 2)
    (hinit : γ a = (‖γ a‖ : ℂ) * Complex.exp ((αa : ℂ) * I))
    (hαb1 : Real.pi / 2 < αb) (hαb2 : αb < 3 * Real.pi / 2)
    (hend : γ b = (‖γ b‖ : ℂ) * Complex.exp ((αb : ℂ) * I)) :
    argDelta γ γ' a b = αb - αa := by
  let Ψ : ℝ → ℝ := fun t => αa + argDelta γ γ' a t
  have hΨ_deriv : ∀ t ∈ Icc a b, HasDerivAt Ψ ((γ' t / γ t).im) t := by
    intro t ht
    simpa [Ψ] using (hasDerivAt_argDelta hU hsub hγ0 hd hc t ht).const_add αa
  have hΨ_cont : ContinuousOn Ψ (Icc a b) := fun t ht => (hΨ_deriv t ht).continuousAt.continuousWithinAt
  have hphase := curve_phase_identity hU hsub hγ0 hd hc hinit
  have hΨa : Ψ a = αa := by simp [Ψ, argDelta]
  have hne1 : ∀ t ∈ Icc a b, Ψ t ≠ Real.pi / 2 := by
    intro t ht heq
    have hpt := hphase t ht
    have hrt := hre t ht
    have h1 : (γ t).re = ‖γ t‖ * Real.cos (Ψ t) := by
      conv_lhs => rw [hpt]
      exact re_norm_mul_exp ‖γ t‖ (Ψ t)
    rw [heq, Real.cos_pi_div_two, mul_zero] at h1
    linarith
  have hne2 : ∀ t ∈ Icc a b, Ψ t ≠ 3 * Real.pi / 2 := by
    intro t ht heq
    have hpt := hphase t ht
    have hrt := hre t ht
    have h1 : (γ t).re = ‖γ t‖ * Real.cos (Ψ t) := by
      conv_lhs => rw [hpt]
      exact re_norm_mul_exp ‖γ t‖ (Ψ t)
    rw [heq] at h1
    have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
      have : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    rw [hcos, mul_zero] at h1
    linarith
  have hgt : Real.pi / 2 < Ψ b := barrier_avoid_gt hab hΨ_cont (hΨa ▸ hαa1) hne1
  have hlt : Ψ b < 3 * Real.pi / 2 := barrier_avoid_lt hab hΨ_cont (hΨa ▸ hαa2) hne2
  have hexp_eq : Complex.exp (((Ψ b : ℝ) : ℂ) * I) = Complex.exp ((αb : ℂ) * I) := by
    have h1 := hphase b ⟨hab, le_rfl⟩
    have hnorm_ne : (‖γ b‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hγ0 b (hsub ⟨hab, le_rfl⟩)))
    exact mul_left_cancel₀ hnorm_ne (h1.symm.trans hend)
  have hΨb_eq : Ψ b = αb := angle_eq_of_exp_eq_of_abs_lt hexp_eq (by
    rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
  linarith [show Ψ b = αa + argDelta γ γ' a b from rfl]

/-! ### Section 3: Poisson kernels and properties of F(s) = 2 e^s p'(e^s)/p(e^s) -/

noncomputable def P_ker (r α : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos α + r ^ 2)

noncomputable def Q_ker (r α : ℝ) : ℝ :=
  (2 * r * Real.sin α) / (1 - 2 * r * Real.cos α + r ^ 2)

lemma denom_pos_of_nonneg_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    0 < 1 - 2 * r * Real.cos α + r ^ 2 := by
  have hcos : Real.cos α ≤ 1 := Real.cos_le_one α
  nlinarith [sq_nonneg (1 - r)]

lemma cos_sin_sub_arg_exp (y θ : ℝ) :
    Real.cos (y - Complex.arg (Complex.exp ((θ : ℂ) * I))) = Real.cos (y - θ) ∧
    Real.sin (y - Complex.arg (Complex.exp ((θ : ℂ) * I))) = Real.sin (y - θ) := by
  have ha := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((θ : ℂ) * I))
  rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at ha
  set α : ℝ := y - Complex.arg (Complex.exp ((θ : ℂ) * I))
  set β : ℝ := y - θ
  have heq : Complex.exp ((α : ℂ) * I) = Complex.exp ((β : ℂ) * I) := by
    simp only [α, β, ofReal_sub, sub_mul, Complex.exp_sub, ha]
  have hre : (Complex.exp ((α : ℂ) * I)).re = (Complex.exp ((β : ℂ) * I)).re :=
    congr_arg Complex.re heq
  have him : (Complex.exp ((α : ℂ) * I)).im = (Complex.exp ((β : ℂ) * I)).im :=
    congr_arg Complex.im heq
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at hre
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at him
  exact ⟨hre, him⟩

lemma denom_eq_normSq (r y θ : ℝ) :
    Complex.normSq ((r : ℂ) * Complex.exp ((y : ℂ) * I) - Complex.exp ((θ : ℂ) * I)) =
      1 - 2 * r * Real.cos (y - θ) + r ^ 2 := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.normSq_apply]
  have hre : ((r : ℂ) * (Complex.cos y + Complex.sin y * I) -
      (Complex.cos θ + Complex.sin θ * I)).re = r * Real.cos y - Real.cos θ := by
    simp [mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
          Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have him : ((r : ℂ) * (Complex.cos y + Complex.sin y * I) -
      (Complex.cos θ + Complex.sin θ * I)).im = r * Real.sin y - Real.sin θ := by
    simp [mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
          Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  rw [hre, him, Real.cos_sub]
  have h1 := Real.cos_sq_add_sin_sq y
  have h2 := Real.cos_sq_add_sin_sq θ
  nlinarith

lemma cayley_re_im (r y θ : ℝ) :
    let z : ℂ := (r : ℂ) * Complex.exp ((y : ℂ) * I)
    let a : ℂ := Complex.exp ((θ : ℂ) * I)
    ((z + a) / (z - a)).re = -P_ker r (y - θ) ∧
    ((z + a) / (z - a)).im = -Q_ker r (y - θ) := by
  intro z a
  rw [Complex.div_re, Complex.div_im, denom_eq_normSq]
  have hzre : z.re = r * Real.cos y := re_norm_mul_exp r y
  have hzim : z.im = r * Real.sin y := im_norm_mul_exp r y
  have hare : a.re = Real.cos θ := by
    simp [a, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have haim : a.im = Real.sin θ := by
    simp [a, Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have h1 := Real.cos_sq_add_sin_sq y
  have h2 := Real.cos_sq_add_sin_sq θ
  constructor
  · simp only [add_re, add_im, sub_re, sub_im, hzre, hzim, hare, haim, P_ker]
    have hnum : (r * Real.cos y + Real.cos θ) * (r * Real.cos y - Real.cos θ) +
        (r * Real.sin y + Real.sin θ) * (r * Real.sin y - Real.sin θ) = -(1 - r ^ 2) := by
      nlinarith
    have hd : (r * Real.cos y + Real.cos θ) * (r * Real.cos y - Real.cos θ) /
          (1 - 2 * r * Real.cos (y - θ) + r ^ 2) +
        (r * Real.sin y + Real.sin θ) * (r * Real.sin y - Real.sin θ) /
          (1 - 2 * r * Real.cos (y - θ) + r ^ 2) =
        ((r * Real.cos y + Real.cos θ) * (r * Real.cos y - Real.cos θ) +
         (r * Real.sin y + Real.sin θ) * (r * Real.sin y - Real.sin θ)) /
          (1 - 2 * r * Real.cos (y - θ) + r ^ 2) := (add_div _ _ _).symm
    rw [hd, hnum, neg_div]
  · simp only [add_re, add_im, sub_re, sub_im, hzre, hzim, hare, haim, Q_ker]
    have hnum : (r * Real.sin y + Real.sin θ) * (r * Real.cos y - Real.cos θ) -
        (r * Real.cos y + Real.cos θ) * (r * Real.sin y - Real.sin θ) =
        -(2 * r * Real.sin (y - θ)) := by
      rw [Real.sin_sub]
      ring
    have hd : (r * Real.sin y + Real.sin θ) * (r * Real.cos y - Real.cos θ) /
          (1 - 2 * r * Real.cos (y - θ) + r ^ 2) -
        (r * Real.cos y + Real.cos θ) * (r * Real.sin y - Real.sin θ) /
          (1 - 2 * r * Real.cos (y - θ) + r ^ 2) =
        ((r * Real.sin y + Real.sin θ) * (r * Real.cos y - Real.cos θ) -
         (r * Real.cos y + Real.cos θ) * (r * Real.sin y - Real.sin θ)) /
          (1 - 2 * r * Real.cos (y - θ) + r ^ 2) := (sub_div _ _ _).symm
    rw [hd, hnum, neg_div]

lemma hasDerivAt_neg_Q_ker {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (y θ : ℝ) :
    HasDerivAt (fun t : ℝ => -Q_ker r (t - θ))
      (r * (4 * r - 2 * Real.cos (y - θ) * (1 + r ^ 2)) /
        (1 - 2 * r * Real.cos (y - θ) + r ^ 2) ^ 2) y := by
  have hden : 1 - 2 * r * Real.cos (y - θ) + r ^ 2 ≠ 0 :=
    ne_of_gt (denom_pos_of_nonneg_lt_one hr0 hr1 (y - θ))
  have hsub : HasDerivAt (fun t : ℝ => t - θ) 1 y := (hasDerivAt_id y).sub_const θ
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (t - θ)) (Real.cos (y - θ)) y := by
    have h1 := (Real.hasDerivAt_sin (y - θ)).comp y hsub
    simpa [Function.comp_def] using h1
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (t - θ)) (-Real.sin (y - θ)) y := by
    have h1 := (Real.hasDerivAt_cos (y - θ)).comp y hsub
    simpa [Function.comp_def] using h1
  have hnum : HasDerivAt (fun t : ℝ => -(2 * r * Real.sin (t - θ)))
      (-(2 * r * Real.cos (y - θ))) y := (hsin.const_mul (2 * r)).neg
  have hden_d : HasDerivAt (fun t : ℝ => 1 - 2 * r * Real.cos (t - θ) + r ^ 2)
      (2 * r * Real.sin (y - θ)) y := by
    have h1 := ((hasDerivAt_const y (1 : ℝ)).sub (hcos.const_mul (2 * r))).add_const (r ^ 2)
    have hval : 0 - 2 * r * -Real.sin (y - θ) = 2 * r * Real.sin (y - θ) := by ring
    rwa [hval] at h1
  have hq := hnum.div hden_d hden
  have hfun : (fun t : ℝ => -Q_ker r (t - θ)) =
      (fun t : ℝ => -(2 * r * Real.sin (t - θ)) / (1 - 2 * r * Real.cos (t - θ) + r ^ 2)) := by
    ext t; simp [Q_ker, neg_div]
  have hval : (-(2 * r * Real.cos (y - θ)) * (1 - 2 * r * Real.cos (y - θ) + r ^ 2) -
        -(2 * r * Real.sin (y - θ)) * (2 * r * Real.sin (y - θ))) /
        (1 - 2 * r * Real.cos (y - θ) + r ^ 2) ^ 2 =
      r * (4 * r - 2 * Real.cos (y - θ) * (1 + r ^ 2)) /
        (1 - 2 * r * Real.cos (y - θ) + r ^ 2) ^ 2 := by
    congr 1
    have hsc := Real.cos_sq_add_sin_sq (y - θ)
    nlinarith
  rw [hfun, ← hval]
  exact hq

lemma P_ker_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) : 0 < P_ker r α :=
  div_pos (by nlinarith) (denom_pos_of_nonneg_lt_one hr0 hr1 α)

lemma P_ker_ge_min {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    (1 - r) / (1 + r) ≤ P_ker r α := by
  unfold P_ker
  have hd : 0 < 1 - 2 * r * Real.cos α + r ^ 2 := denom_pos_of_nonneg_lt_one hr0 hr1 α
  have h1r : 0 < 1 + r := by linarith
  rw [div_le_div_iff₀ h1r hd]
  have hcos : -1 ≤ Real.cos α := Real.neg_one_le_cos α
  have hmul : 0 ≤ (1 - r) * (2 * r * (1 + Real.cos α)) := by
    exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  nlinarith

lemma key_deriv_term_nonneg {r α : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hP : P_ker r α ≤ (1 + r ^ 2) / (1 - r ^ 2)) :
    0 ≤ 4 * r - 2 * Real.cos α * (1 + r ^ 2) := by
  unfold P_ker at hP
  have hd : 0 < 1 - 2 * r * Real.cos α + r ^ 2 := denom_pos_of_nonneg_lt_one hr0.le hr1 α
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hd h1r2] at hP
  nlinarith

lemma key_algebraic_bound {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr0 : 1 - 1 / (n : ℝ) ≤ r) (hr1 : r < 1) :
    (n : ℝ) - ((n : ℝ) - 1) * ((1 - r) / (1 + r)) ≤ (1 + r ^ 2) / (1 - r ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : 0 < r := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    linarith
  have h1r : 0 < 1 + r := by linarith
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hnr : (n : ℝ) - 1 ≤ (n : ℝ) * r := by
    have h1 := mul_le_mul_of_nonneg_left hr0 hn_pos.le
    rw [mul_sub, mul_one, mul_one_div_cancel (ne_of_gt hn_pos)] at h1
    exact h1
  rw [sub_le_iff_le_add]
  have hrhs : (1 + r ^ 2) / (1 - r ^ 2) + ((n : ℝ) - 1) * ((1 - r) / (1 + r)) =
      ((1 + r ^ 2) + ((n : ℝ) - 1) * (1 - r) ^ 2) / (1 - r ^ 2) := by
    have hne1 : 1 + r ≠ 0 := ne_of_gt h1r
    have hne2 : 1 - r ≠ 0 := by linarith
    have hne3 : 1 - r ^ 2 ≠ 0 := ne_of_gt h1r2
    field_simp [hne1, hne2, hne3]
    ring
  rw [hrhs, le_div_iff₀ h1r2]
  nlinarith

lemma outer_arc_Q_lower_bound {n : ℕ} {r t δ M : ℝ}
    (hn : 2 ≤ n) (hr_pos : 0 < r) (hr_lt : r < 1)
    (h1mr_n : 1 - r ≤ 1 / (4 * (n : ℝ)))
    (ht0 : 0 ≤ t) (htδ : t ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_M : 2 * δ * M < 1)
    (hP : P_ker r t ≤ (n : ℝ)) :
    M < Q_ker r t := by
  have hden_id : 1 - 2 * r * Real.cos t + r ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin (t / 2) ^ 2 := by
    have hcos2 := Real.cos_two_mul (t / 2)
    have h2t : 2 * (t / 2) = t := by ring
    rw [h2t] at hcos2
    have hsc := Real.cos_sq_add_sin_sq (t / 2)
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hden_ge : (1 - r ^ 2) / (n : ℝ) ≤ (1 - r) ^ 2 + 4 * r * Real.sin (t / 2) ^ 2 := by
    rw [← hden_id]
    unfold P_ker at hP
    have hd := denom_pos_of_nonneg_lt_one hr_pos.le hr_lt t
    rw [div_le_iff₀ hn_pos]
    rw [div_le_iff₀ hd] at hP
    linarith
  have hsin_sq_big : (1 - r) ^ 2 < 4 * r * Real.sin (t / 2) ^ 2 := by
    have h1r : 0 < 1 - r := by linarith
    have h4 : 4 * (n : ℝ) * (1 - r) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1mr_n (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
      rw [mul_one_div_cancel (by positivity)] at this; exact this
    have h2 : 2 * (1 - r) ^ 2 < (1 - r ^ 2) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]
      have h1pr : 1 < 1 + r := by linarith
      have hmul : 2 * (1 - r) * (n : ℝ) * (1 - r) ≤ (1 - r) / 2 := by nlinarith
      nlinarith
    linarith
  have hsin_pos : 0 < Real.sin (t / 2) := by
    have hne : Real.sin (t / 2) ≠ 0 := by
      intro h0; rw [h0] at hsin_sq_big
      have hsq : 0 ≤ (1 - r) ^ 2 := sq_nonneg _
      linarith
    have hnn : 0 ≤ Real.sin (t / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Real.pi_gt_three])
    exact lt_of_le_of_ne hnn hne.symm
  unfold Q_ker
  rw [hden_id]
  have hsin_t : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have := Real.sin_two_mul (t / 2)
    have h2t : 2 * (t / 2) = t := by ring
    rwa [h2t] at this
  rw [hsin_t]
  have hcos_ge : 1 / 2 ≤ Real.cos (t / 2) := by
    have ht2 : t / 2 ≤ 1 / 4 := by linarith
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t / 2)
    nlinarith
  have hsin_le : Real.sin (t / 2) ≤ δ / 2 := by
    have := Real.sin_le (by linarith : 0 ≤ t / 2)
    linarith
  have hden_pos : 0 < (1 - r) ^ 2 + 4 * r * Real.sin (t / 2) ^ 2 := by
    rw [← hden_id]; exact denom_pos_of_nonneg_lt_one hr_pos.le hr_lt t
  have hgt1 : Real.cos (t / 2) / (2 * Real.sin (t / 2)) <
      (2 * r * (2 * Real.sin (t / 2) * Real.cos (t / 2))) /
        ((1 - r) ^ 2 + 4 * r * Real.sin (t / 2) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) hden_pos]
    have hden_lt : (1 - r) ^ 2 + 4 * r * Real.sin (t / 2) ^ 2 < 8 * r * Real.sin (t / 2) ^ 2 := by linarith
    have hcos_pos : 0 < Real.cos (t / 2) := by linarith
    have hmul := mul_lt_mul_of_pos_left hden_lt hcos_pos
    linarith
  have hδ_pos : 0 < δ := by
    have : 0 < t := by
      by_contra h0; push Not at h0
      have ht_eq : t = 0 := le_antisymm h0 ht0
      rw [ht_eq] at hsin_pos; simp at hsin_pos
    linarith
  have hgt2 : 1 / (2 * δ) ≤ Real.cos (t / 2) / (2 * Real.sin (t / 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hgt3 : M < 1 / (2 * δ) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  linarith

noncomputable def F_fun (p : ℂ[X]) (s : ℂ) : ℂ :=
  2 * Complex.exp s * (p.derivative.eval (Complex.exp s) / p.eval (Complex.exp s))

lemma eval_ne_zero_of_norm_lt_one {p : ℂ[X]} (hp : p ≠ 0) (hroots : ∀ a ∈ p.roots, ‖a‖ = 1)
    {z : ℂ} (hz : ‖z‖ < 1) : p.eval z ≠ 0 := by
  intro h0
  have hmem : z ∈ p.roots := (Polynomial.mem_roots hp).mpr h0
  linarith [hroots z hmem]

lemma F_fun_eq_cayley_sum {p : ℂ[X]} {n : ℕ} (hdeg : p.natDegree = n) (hn : 1 ≤ n)
    (hroots : ∀ a ∈ p.roots, ‖a‖ = 1) {s : ℂ} (hs : s.re < 0) :
    F_fun p s = (n : ℂ) + (p.roots.map fun a => (Complex.exp s + a) / (Complex.exp s - a)).sum := by
  have hp0 : p ≠ 0 := by
    intro h0; subst h0; simp at hdeg; omega
  have hnorm : ‖Complex.exp s‖ < 1 := by
    rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hs
  have heval : p.eval (Complex.exp s) ≠ 0 := eval_ne_zero_of_norm_lt_one hp0 hroots hnorm
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hld := hsplits.eval_derivative_div_eval_of_ne_zero heval
  unfold F_fun
  rw [hld]
  have hmul_sum : ∀ (m : Multiset ℂ),
      (∀ a ∈ m, Complex.exp s ≠ a) →
      2 * Complex.exp s * (m.map fun a => 1 / (Complex.exp s - a)).sum =
      (m.card : ℂ) + (m.map fun a => (Complex.exp s + a) / (Complex.exp s - a)).sum := by
    intro m hm
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      rw [mul_add, ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))]
      have hne : Complex.exp s - a ≠ 0 := sub_ne_zero.mpr (hm a (Multiset.mem_cons_self a t))
      have hterm : 2 * Complex.exp s * (1 / (Complex.exp s - a)) =
          1 + (Complex.exp s + a) / (Complex.exp s - a) := by
        field_simp [hne]; ring
      rw [hterm]; ring
  rw [hmul_sum p.roots (fun a ha heq => by
    have := hroots a ha; rw [← heq] at this; linarith), hcard]

lemma F_fun_re_im {p : ℂ[X]} {n : ℕ} (hdeg : p.natDegree = n) (hn : 1 ≤ n)
    (hroots : ∀ a ∈ p.roots, ‖a‖ = 1) {x y : ℝ} (hx : x < 0) :
    (F_fun p ((x : ℂ) + (y : ℂ) * I)).re =
      (n : ℝ) - (p.roots.map fun a => P_ker (Real.exp x) (y - Complex.arg a)).sum ∧
    (F_fun p ((x : ℂ) + (y : ℂ) * I)).im =
      -(p.roots.map fun a => Q_ker (Real.exp x) (y - Complex.arg a)).sum := by
  have hsre : ((x : ℂ) + (y : ℂ) * I).re < 0 := by simp [hx]
  rw [F_fun_eq_cayley_sum hdeg hn hroots hsre]
  have hexp : Complex.exp ((x : ℂ) + (y : ℂ) * I) =
      (Real.exp x : ℂ) * Complex.exp ((y : ℂ) * I) := by
    rw [Complex.exp_add, Complex.ofReal_exp]
  have hsum_re : ∀ (m : Multiset ℂ), (∀ a ∈ m, ‖a‖ = 1) →
      ((m.map fun a => (Complex.exp ((x : ℂ) + (y : ℂ) * I) + a) /
          (Complex.exp ((x : ℂ) + (y : ℂ) * I) - a)).sum).re =
      -(m.map fun a => P_ker (Real.exp x) (y - Complex.arg a)).sum := by
    intro m hm
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, add_re]
      rw [ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))]
      have ha : a = Complex.exp ((Complex.arg a : ℂ) * I) := by
        have := Complex.norm_mul_exp_arg_mul_I a
        rw [hm a (Multiset.mem_cons_self a t), Complex.ofReal_one, one_mul] at this
        exact this.symm
      rw [hexp]; conv_lhs => rw [ha]
      rw [(cayley_re_im (Real.exp x) y (Complex.arg a)).1]
      ring
  have hsum_im : ∀ (m : Multiset ℂ), (∀ a ∈ m, ‖a‖ = 1) →
      ((m.map fun a => (Complex.exp ((x : ℂ) + (y : ℂ) * I) + a) /
          (Complex.exp ((x : ℂ) + (y : ℂ) * I) - a)).sum).im =
      -(m.map fun a => Q_ker (Real.exp x) (y - Complex.arg a)).sum := by
    intro m hm
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, add_im]
      rw [ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))]
      have ha : a = Complex.exp ((Complex.arg a : ℂ) * I) := by
        have := Complex.norm_mul_exp_arg_mul_I a
        rw [hm a (Multiset.mem_cons_self a t), Complex.ofReal_one, one_mul] at this
        exact this.symm
      rw [hexp]; conv_lhs => rw [ha]
      rw [(cayley_re_im (Real.exp x) y (Complex.arg a)).2]
      ring
  constructor
  · simp only [add_re, natCast_re]
    rw [hsum_re p.roots hroots]
    ring
  · simp only [add_im, natCast_im, zero_add]
    exact hsum_im p.roots hroots

lemma re_F_neg_of_root {p : ℂ[X]} {n : ℕ} (hdeg : p.natDegree = n) (hn : 2 ≤ n)
    (hroots : ∀ a ∈ p.roots, ‖a‖ = 1) {θ x : ℝ}
    (hroot : p.IsRoot (Complex.exp ((θ : ℂ) * I)))
    (hx0 : 1 - 1 / (n : ℝ) ≤ Real.exp x) (hx1 : x < 0) :
    (F_fun p ((x : ℂ) + (θ : ℂ) * I)).re < 0 := by
  have hp0 : p ≠ 0 := by intro h0; subst h0; simp at hdeg; omega
  have hmem : Complex.exp ((θ : ℂ) * I) ∈ p.roots := (Polynomial.mem_roots hp0).mpr hroot
  rw [(F_fun_re_im hdeg (by omega) hroots hx1).1]
  set r := Real.exp x
  have hr0 : 0 ≤ r := (Real.exp_pos x).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr hx1
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
  rw [ht, Multiset.map_cons, Multiset.sum_cons]
  have hP0 : P_ker r (θ - Complex.arg (Complex.exp ((θ : ℂ) * I))) = (1 + r) / (1 - r) := by
    have hcos : Real.cos (θ - Complex.arg (Complex.exp ((θ : ℂ) * I))) = 1 := by
      rw [(cos_sin_sub_arg_exp θ θ).1, sub_self, Real.cos_zero]
    unfold P_ker
    rw [hcos]
    have hden_eq : 1 - 2 * r * 1 + r ^ 2 = (1 - r) ^ 2 := by ring
    rw [hden_eq]
    have hne : 1 - r ≠ 0 := by linarith
    field_simp [hne]; ring
  have ht_nonneg : 0 ≤ (t.map fun a => P_ker r (θ - Complex.arg a)).sum := by
    apply Multiset.sum_nonneg
    intro v hv
    rcases Multiset.mem_map.mp hv with ⟨a, _, rfl⟩
    exact (P_ker_pos hr0 hr1 _).le
  have hbig : (n : ℝ) < (1 + r) / (1 - r) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1r : 0 < 1 - r := by linarith
    rw [lt_div_iff₀ h1r]
    have hnr : (n : ℝ) - 1 ≤ (n : ℝ) * r := by
      have h1 := mul_le_mul_of_nonneg_left hx0 hn_pos.le
      rw [mul_sub, mul_one, mul_one_div_cancel (ne_of_gt hn_pos)] at h1
      exact h1
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  linarith

lemma deriv_im_F_pos {p : ℂ[X]} {n : ℕ} (hdeg : p.natDegree = n) (hn : 2 ≤ n)
    (hroots : ∀ a ∈ p.roots, ‖a‖ = 1) {x y : ℝ}
    (hx0 : 1 - 1 / (n : ℝ) ≤ Real.exp x) (hx1 : x < 0)
    (hre : 0 ≤ (F_fun p ((x : ℂ) + (y : ℂ) * I)).re) :
    0 < deriv (fun t : ℝ => (F_fun p ((x : ℂ) + (t : ℂ) * I)).im) y := by
  set r := Real.exp x
  have hr0 : 0 < r := Real.exp_pos x
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr hx1
  have him_eq : (fun t : ℝ => (F_fun p ((x : ℂ) + (t : ℂ) * I)).im) =
      (fun t : ℝ => (p.roots.map fun a => -Q_ker r (t - Complex.arg a)).sum) := by
    ext t
    rw [(F_fun_re_im hdeg (by omega) hroots hx1).2]
    clear hre
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]; ring
  rw [him_eq]
  have hderiv_sum : ∀ (m : Multiset ℂ),
      HasDerivAt (fun t : ℝ => (m.map fun a => -Q_ker r (t - Complex.arg a)).sum)
        (m.map fun a => r * (4 * r - 2 * Real.cos (y - Complex.arg a) * (1 + r ^ 2)) /
          (1 - 2 * r * Real.cos (y - Complex.arg a) + r ^ 2) ^ 2).sum y := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simpa using hasDerivAt_const y (0 : ℝ)
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (hasDerivAt_neg_Q_ker hr0.le hr1 y (Complex.arg a)).add ih
  rw [(hderiv_sum p.roots).deriv]
  have hsum_le : (p.roots.map fun a => P_ker r (y - Complex.arg a)).sum ≤ (n : ℝ) := by
    rw [(F_fun_re_im hdeg (by omega) hroots hx1).1] at hre
    linarith
  have hcard : p.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hterm_nonneg : ∀ a ∈ p.roots,
      0 ≤ r * (4 * r - 2 * Real.cos (y - Complex.arg a) * (1 + r ^ 2)) /
        (1 - 2 * r * Real.cos (y - Complex.arg a) + r ^ 2) ^ 2 := by
    intro a ha
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
    have ht_card : t.card = n - 1 := by
      have : (a ::ₘ t).card = n := ht ▸ hcard
      simp at this; omega
    have ht_ge : ((n : ℝ) - 1) * ((1 - r) / (1 + r)) ≤
        (t.map fun b => P_ker r (y - Complex.arg b)).sum := by
      have h1 : ∀ (m : Multiset ℂ),
          (m.card : ℝ) * ((1 - r) / (1 + r)) ≤ (m.map fun b => P_ker r (y - Complex.arg b)).sum := by
        intro m
        induction m using Multiset.induction_on with
        | empty => simp
        | cons b s ih =>
          simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
            Multiset.map_cons, Multiset.sum_cons]
          linarith [P_ker_ge_min hr0.le hr1 (y - Complex.arg b)]
      have h2 := h1 t
      have hcast : (t.card : ℝ) = (n : ℝ) - 1 := by
        rw [ht_card, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at h2
      exact h2
    have hPa : P_ker r (y - Complex.arg a) ≤ (1 + r ^ 2) / (1 - r ^ 2) := by
      rw [ht, Multiset.map_cons, Multiset.sum_cons] at hsum_le
      have hkey := key_algebraic_bound hn hx0 hr1
      linarith
    have hnum := key_deriv_term_nonneg hr0 hr1 hPa
    have hden_pos : 0 < (1 - 2 * r * Real.cos (y - Complex.arg a) + r ^ 2) ^ 2 :=
      pow_pos (denom_pos_of_nonneg_lt_one hr0.le hr1 _) 2
    exact div_nonneg (mul_nonneg hr0.le hnum) hden_pos.le
  have hex_pos : ∃ a ∈ p.roots,
      0 < r * (4 * r - 2 * Real.cos (y - Complex.arg a) * (1 + r ^ 2)) /
        (1 - 2 * r * Real.cos (y - Complex.arg a) + r ^ 2) ^ 2 := by
    by_contra hall
    push Not at hall
    have hP_eq : ∀ a ∈ p.roots, P_ker r (y - Complex.arg a) = (1 + r ^ 2) / (1 - r ^ 2) := by
      intro a ha
      have hge := hterm_nonneg a ha
      have hle := hall a ha
      have h0 : r * (4 * r - 2 * Real.cos (y - Complex.arg a) * (1 + r ^ 2)) /
          (1 - 2 * r * Real.cos (y - Complex.arg a) + r ^ 2) ^ 2 = 0 := le_antisymm hle hge
      have hden_ne : (1 - 2 * r * Real.cos (y - Complex.arg a) + r ^ 2) ^ 2 ≠ 0 :=
        ne_of_gt (pow_pos (denom_pos_of_nonneg_lt_one hr0.le hr1 _) 2)
      rw [div_eq_zero_iff] at h0
      have hnum0 : 4 * r - 2 * Real.cos (y - Complex.arg a) * (1 + r ^ 2) = 0 := by
        rcases h0 with hmul | hd0
        · exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hr0)
        · exact absurd hd0 hden_ne
      unfold P_ker
      have hd1 : 1 - 2 * r * Real.cos (y - Complex.arg a) + r ^ 2 ≠ 0 :=
        ne_of_gt (denom_pos_of_nonneg_lt_one hr0.le hr1 _)
      have hd2 : 1 - r ^ 2 ≠ 0 := by nlinarith
      rw [div_eq_div_iff hd1 hd2]
      nlinarith
    have hsum_eq : (p.roots.map fun a => P_ker r (y - Complex.arg a)).sum =
        (n : ℝ) * ((1 + r ^ 2) / (1 - r ^ 2)) := by
      have hmap : (p.roots.map fun a => P_ker r (y - Complex.arg a)) =
          p.roots.map (fun _ => (1 + r ^ 2) / (1 - r ^ 2)) :=
        Multiset.map_congr rfl hP_eq
      rw [hmap, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard]
    have hgt1 : 1 < (1 + r ^ 2) / (1 - r ^ 2) := by
      rw [one_lt_div (by nlinarith : 0 < 1 - r ^ 2)]
      nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    nlinarith
  obtain ⟨a₀, ha₀, hpos₀⟩ := hex_pos
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha₀
  rw [ht, Multiset.map_cons, Multiset.sum_cons]
  have ht_nonneg : 0 ≤ (t.map fun a => r * (4 * r - 2 * Real.cos (y - Complex.arg a) * (1 + r ^ 2)) /
      (1 - 2 * r * Real.cos (y - Complex.arg a) + r ^ 2) ^ 2).sum := by
    apply Multiset.sum_nonneg
    intro v hv
    rcases Multiset.mem_map.mp hv with ⟨a, ha, rfl⟩
    exact hterm_nonneg a (ht ▸ Multiset.mem_cons_of_mem ha)
  linarith

lemma norm_exp_I_sub_le (u v : ℝ) :
    ‖Complex.exp ((u : ℂ) * I) - Complex.exp ((v : ℂ) * I)‖ ≤ |u - v| := by
  have h1 : Complex.exp ((u : ℂ) * I) - Complex.exp ((v : ℂ) * I) =
      (Complex.exp (((u - v : ℝ) : ℂ) * I) - 1) * Complex.exp ((v : ℂ) * I) := by
    have hexp : Complex.exp (((u - v : ℝ) : ℂ) * I) =
        Complex.exp ((u : ℂ) * I) / Complex.exp ((v : ℂ) * I) := by
      rw [ofReal_sub, sub_mul, Complex.exp_sub]
    rw [hexp]
    have hne := Complex.exp_ne_zero ((v : ℂ) * I)
    field_simp [hne]
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 : ‖Complex.exp (((u - v : ℝ) : ℂ) * I) - 1‖ = 2 * |Real.sin ((u - v) / 2)| := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.exp_mul_I,
        Complex.normSq_apply]
    simp only [sub_re, add_re, Complex.cos_ofReal_re, mul_re, Complex.sin_ofReal_re, I_re,
      mul_zero, Complex.sin_ofReal_im, I_im, mul_one, sub_self, add_zero, zero_add, one_re,
      sub_im, add_im, Complex.cos_ofReal_im, mul_im, one_im, sub_zero]
    have hsc := Real.cos_sq_add_sin_sq (u - v)
    have hhalf : 1 - Real.cos (u - v) = 2 * Real.sin ((u - v) / 2) ^ 2 := by
      have := Real.cos_two_mul ((u - v) / 2)
      have h2' : 2 * ((u - v) / 2) = u - v := by ring
      rw [h2'] at this
      have hsc2 := Real.cos_sq_add_sin_sq ((u - v) / 2)
      nlinarith
    have hsq : (Real.cos (u - v) - 1) * (Real.cos (u - v) - 1) +
        Real.sin (u - v) * Real.sin (u - v) = (2 * |Real.sin ((u - v) / 2)|) ^ 2 := by
      rw [mul_pow, sq_abs]; nlinarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [h2]
  have hsin : |Real.sin ((u - v) / 2)| ≤ |(u - v) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

lemma outer_arc_Q_other_bound {r y θ δ d : ℝ} {a : ℂ}
    (hr_pos : 0 < r) (hr_lt : r < 1) (hd_pos : 0 < d) (ha : ‖a‖ = 1)
    (hdist : d ≤ ‖Complex.exp ((θ : ℂ) * I) - a‖)
    (hy_dist : |y - θ| ≤ δ) (hδ_d : δ ≤ d / 4) (h1mr_d : 1 - r ≤ d / 8) :
    |Q_ker r (y - Complex.arg a)| ≤ 32 / d ^ 2 := by
  have hlip : ‖Complex.exp ((y : ℂ) * I) - Complex.exp ((θ : ℂ) * I)‖ ≤ δ :=
    le_trans (norm_exp_I_sub_le y θ) hy_dist
  have hdiff_r : ‖Complex.exp ((y : ℂ) * I) - (r : ℂ) * Complex.exp ((y : ℂ) * I)‖ = 1 - r := by
    have : Complex.exp ((y : ℂ) * I) - (r : ℂ) * Complex.exp ((y : ℂ) * I) =
        ((1 - r : ℝ) : ℂ) * Complex.exp ((y : ℂ) * I) := by push_cast; ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hdist_r : d / 4 ≤ ‖(r : ℂ) * Complex.exp ((y : ℂ) * I) - a‖ := by
    have htri1 : ‖Complex.exp ((θ : ℂ) * I) - a‖ ≤
        ‖Complex.exp ((θ : ℂ) * I) - Complex.exp ((y : ℂ) * I)‖ +
        ‖Complex.exp ((y : ℂ) * I) - (r : ℂ) * Complex.exp ((y : ℂ) * I)‖ +
        ‖(r : ℂ) * Complex.exp ((y : ℂ) * I) - a‖ := by
      have hstep2 := norm_add_le
        (Complex.exp ((y : ℂ) * I) - (r : ℂ) * Complex.exp ((y : ℂ) * I))
        ((r : ℂ) * Complex.exp ((y : ℂ) * I) - a)
      calc ‖Complex.exp ((θ : ℂ) * I) - a‖
          = ‖(Complex.exp ((θ : ℂ) * I) - Complex.exp ((y : ℂ) * I)) +
              ((Complex.exp ((y : ℂ) * I) - (r : ℂ) * Complex.exp ((y : ℂ) * I)) +
               ((r : ℂ) * Complex.exp ((y : ℂ) * I) - a))‖ := by congr 1; ring
        _ ≤ ‖Complex.exp ((θ : ℂ) * I) - Complex.exp ((y : ℂ) * I)‖ +
            ‖(Complex.exp ((y : ℂ) * I) - (r : ℂ) * Complex.exp ((y : ℂ) * I)) +
             ((r : ℂ) * Complex.exp ((y : ℂ) * I) - a)‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    rw [norm_sub_rev (Complex.exp ((θ : ℂ) * I)) (Complex.exp ((y : ℂ) * I)), hdiff_r] at htri1
    linarith
  have hnorm_rz : ‖(r : ℂ) * Complex.exp ((y : ℂ) * I) - a‖ ^ 2 =
      1 - 2 * r * Real.cos (y - Complex.arg a) + r ^ 2 := by
    have ha_exp : a = Complex.exp ((Complex.arg a : ℂ) * I) := by
      have := Complex.norm_mul_exp_arg_mul_I a
      rw [ha, Complex.ofReal_one, one_mul] at this
      exact this.symm
    rw [← Complex.normSq_eq_norm_sq]
    conv_lhs => rw [ha_exp]
    exact denom_eq_normSq r y (Complex.arg a)
  have hden_ge : (d / 4) ^ 2 ≤ 1 - 2 * r * Real.cos (y - Complex.arg a) + r ^ 2 := by
    rw [← hnorm_rz]
    exact pow_le_pow_left₀ (by positivity) hdist_r 2
  unfold Q_ker
  rw [abs_div, abs_of_pos (denom_pos_of_nonneg_lt_one hr_pos.le hr_lt _)]
  rw [div_le_div_iff₀ (denom_pos_of_nonneg_lt_one hr_pos.le hr_lt _) (by positivity)]
  have hnum_le : |2 * r * Real.sin (y - Complex.arg a)| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hr_pos]
    nlinarith [Real.abs_sin_le_one (y - Complex.arg a)]
  nlinarith

lemma outer_arc_estimates {p : ℂ[X]} {n : ℕ} (hdeg : p.natDegree = n) (hn : 2 ≤ n)
    (hroots : ∀ a ∈ p.roots, ‖a‖ = 1) {θm θp : ℝ}
    (hθ : θm < θp) (hθ2 : θp < θm + 2 * Real.pi)
    (hrm : p.IsRoot (Complex.exp ((θm : ℂ) * I)))
    (hrp : p.IsRoot (Complex.exp ((θp : ℂ) * I)))
    (hno : ∀ φ : ℝ, θm < φ → φ < θp → ¬ p.IsRoot (Complex.exp ((φ : ℂ) * I))) :
    ∃ δ r_bd : ℝ, 0 < δ ∧ θm + δ < θp - δ ∧ 0 < r_bd ∧ r_bd < 1 ∧
      ∀ r : ℝ, r_bd ≤ r → r < 1 →
        (∀ y ∈ Icc (θm + δ) (θp - δ), 0 < (F_fun p ((Real.log r : ℂ) + (y : ℂ) * I)).re) ∧
        (∀ y ∈ Icc θm (θm + δ), 0 ≤ (F_fun p ((Real.log r : ℂ) + (y : ℂ) * I)).re →
          (F_fun p ((Real.log r : ℂ) + (y : ℂ) * I)).im < 0) ∧
        (∀ y ∈ Icc (θp - δ) θp, 0 ≤ (F_fun p ((Real.log r : ℂ) + (y : ℂ) * I)).re →
          0 < (F_fun p ((Real.log r : ℂ) + (y : ℂ) * I)).im) := by
  have hp0 : p ≠ 0 := by intro h0; subst h0; simp at hdeg; omega
  set zm : ℂ := Complex.exp ((θm : ℂ) * I)
  set zp : ℂ := Complex.exp ((θp : ℂ) * I)
  have hzm_ne_zp : zm ≠ zp := by
    intro heq
    have := angle_eq_of_exp_eq_of_abs_lt heq (by rw [abs_lt]; constructor <;> linarith)
    linarith
  have hzm_mem : zm ∈ p.roots := (Polynomial.mem_roots hp0).mpr hrm
  have hzp_mem : zp ∈ p.roots := (Polynomial.mem_roots hp0).mpr hrp
  have hex_dm : ∃ dm : ℝ, 0 < dm ∧ ∀ a ∈ p.roots, a ≠ zm → dm ≤ ‖zm - a‖ := by
    let S := (p.roots.toFinset.filter (· ≠ zm))
    have hSne : S.Nonempty := ⟨zp, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hzp_mem, hzm_ne_zp.symm⟩⟩
    obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image S (fun a => ‖zm - a‖) hSne
    refine ⟨‖zm - a₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp ha₀).2.symm), ?_⟩
    intro a ha hane
    exact hmin a (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha, hane⟩)
  have hex_dp : ∃ dp : ℝ, 0 < dp ∧ ∀ a ∈ p.roots, a ≠ zp → dp ≤ ‖zp - a‖ := by
    let S := (p.roots.toFinset.filter (· ≠ zp))
    have hSne : S.Nonempty := ⟨zm, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hzm_mem, hzm_ne_zp⟩⟩
    obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image S (fun a => ‖zp - a‖) hSne
    refine ⟨‖zp - a₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp ha₀).2.symm), ?_⟩
    intro a ha hane
    exact hmin a (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha, hane⟩)
  obtain ⟨dm, hdm_pos, hdm⟩ := hex_dm
  obtain ⟨dp, hdp_pos, hdp⟩ := hex_dp
  set M_m : ℝ := 32 * (n : ℝ) / dm ^ 2
  set M_p : ℝ := 32 * (n : ℝ) / dp ^ 2
  set δ : ℝ := min (min ((θp - θm) / 4) (1 / 2))
    (min (min (dm / 4) (dp / 4)) (1 / (4 * (M_m + M_p + 1))))
  have hδ_pos : 0 < δ := by positivity
  have hδ_gap : θm + δ < θp - δ := by
    have : δ ≤ (θp - θm) / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hδ_half : δ ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_dm : δ ≤ dm / 4 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ_dp : δ ≤ dp / 4 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ_M : δ ≤ 1 / (4 * (M_m + M_p + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hδ_Mm : 2 * δ * M_m < 1 := by
    have h1 := mul_le_mul_of_nonneg_left hδ_M (by positivity : (0 : ℝ) ≤ 4 * (M_m + M_p + 1))
    rw [mul_one_div_cancel (by positivity)] at h1
    have hMp_nn : 0 ≤ M_p := by positivity
    nlinarith
  have hδ_Mp : 2 * δ * M_p < 1 := by
    have h1 := mul_le_mul_of_nonneg_left hδ_M (by positivity : (0 : ℝ) ≤ 4 * (M_m + M_p + 1))
    rw [mul_one_div_cancel (by positivity)] at h1
    have hMm_nn : 0 ≤ M_m := by positivity
    nlinarith
  have hex_dmid : ∃ dmid : ℝ, 0 < dmid ∧ ∀ y ∈ Icc (θm + δ) (θp - δ), ∀ a ∈ p.roots,
      dmid ≤ ‖Complex.exp ((y : ℂ) * I) - a‖ := by
    have hcomp : IsCompact (Icc (θm + δ) (θp - δ)) := isCompact_Icc
    have hne_mid : (Icc (θm + δ) (θp - δ)).Nonempty := ⟨θm + δ, le_rfl, hδ_gap.le⟩
    have hfor_a : ∀ a ∈ p.roots, ∃ da : ℝ, 0 < da ∧ ∀ y ∈ Icc (θm + δ) (θp - δ),
        da ≤ ‖Complex.exp ((y : ℂ) * I) - a‖ := by
      intro a ha
      have hcont_a : ContinuousOn (fun y : ℝ => ‖Complex.exp ((y : ℂ) * I) - a‖)
          (Icc (θm + δ) (θp - δ)) := by fun_prop
      obtain ⟨y₀, hy₀, hmin⟩ := hcomp.exists_isMinOn hne_mid hcont_a
      refine ⟨‖Complex.exp ((y₀ : ℂ) * I) - a‖, ?_, fun y hy => hmin hy⟩
      refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
      intro heq
      have hroot_y₀ : p.IsRoot (Complex.exp ((y₀ : ℂ) * I)) := by
        rw [heq]; exact (Polynomial.mem_roots hp0).mp ha
      exact hno y₀ (by linarith [hy₀.1]) (by linarith [hy₀.2]) hroot_y₀
    choose da hda_pos hda using hfor_a
    let S := p.roots.toFinset
    have hSne : S.Nonempty := ⟨zm, Multiset.mem_toFinset.mpr hzm_mem⟩
    let f : ℂ → ℝ := fun a => if h : a ∈ p.roots then da a h else 1
    obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image S f hSne
    have ha₀' : a₀ ∈ p.roots := Multiset.mem_toFinset.mp ha₀
    refine ⟨f a₀, ?_, ?_⟩
    · simp only [f, dif_pos ha₀']; exact hda_pos a₀ ha₀'
    · intro y hy a ha
      have hle := hmin a (Multiset.mem_toFinset.mpr ha)
      simp only [f, dif_pos ha] at hle
      exact le_trans hle (hda a ha y hy)
  obtain ⟨dmid, hdmid_pos, hdmid⟩ := hex_dmid
  set ε_r : ℝ := min (min (1 / (4 * (n : ℝ))) (min (dm / 8) (dp / 8)))
    (min (dmid / 4) (dmid ^ 2 / (16 * (n : ℝ))))
  have hε_pos : 0 < ε_r := by positivity
  have hε_lt_half : ε_r < 1 / 2 := by
    have h1 : ε_r ≤ 1 / (4 * (n : ℝ)) := le_trans (min_le_left _ _) (min_le_left _ _)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 / (4 * (n : ℝ)) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set r_bd : ℝ := 1 - ε_r
  refine ⟨δ, r_bd, hδ_pos, hδ_gap, by linarith, by linarith, ?_⟩
  intro r hr_ge hr_lt
  have hr_pos : 0 < r := by linarith
  have hlog_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt
  have hexp_log : Real.exp (Real.log r) = r := Real.exp_log hr_pos
  have h1mr_le : 1 - r ≤ ε_r := by linarith
  have h1mr_n : 1 - r ≤ 1 / (4 * (n : ℝ)) :=
    le_trans h1mr_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hcard : p.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hnorm_rz : ∀ (y : ℝ) (a : ℂ), ‖a‖ = 1 →
      ‖(r : ℂ) * Complex.exp ((y : ℂ) * I) - a‖ ^ 2 =
        1 - 2 * r * Real.cos (y - Complex.arg a) + r ^ 2 := by
    intro y a ha
    have ha_exp : a = Complex.exp ((Complex.arg a : ℂ) * I) := by
      have := Complex.norm_mul_exp_arg_mul_I a
      rw [ha, Complex.ofReal_one, one_mul] at this
      exact this.symm
    rw [← Complex.normSq_eq_norm_sq]
    conv_lhs => rw [ha_exp]
    exact denom_eq_normSq r y (Complex.arg a)
  have hdiff_r : ∀ y : ℝ, ‖Complex.exp ((y : ℂ) * I) - (r : ℂ) * Complex.exp ((y : ℂ) * I)‖ = 1 - r := by
    intro y
    have : Complex.exp ((y : ℂ) * I) - (r : ℂ) * Complex.exp ((y : ℂ) * I) =
        ((1 - r : ℝ) : ℂ) * Complex.exp ((y : ℂ) * I) := by push_cast; ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: On [θm + δ, θp - δ], re > 0
    intro y hy
    rw [(F_fun_re_im hdeg (by omega) hroots hlog_neg).1, hexp_log]
    have hP_le : ∀ a ∈ p.roots, P_ker r (y - Complex.arg a) ≤ 1 / 2 := by
      intro a ha
      have hd1 : dmid ≤ ‖Complex.exp ((y : ℂ) * I) - a‖ := hdmid y hy a ha
      have htri : dmid / 2 ≤ ‖(r : ℂ) * Complex.exp ((y : ℂ) * I) - a‖ := by
        have hsum : ‖Complex.exp ((y : ℂ) * I) - a‖ ≤
            ‖Complex.exp ((y : ℂ) * I) - (r : ℂ) * Complex.exp ((y : ℂ) * I)‖ +
            ‖(r : ℂ) * Complex.exp ((y : ℂ) * I) - a‖ := by
          calc ‖Complex.exp ((y : ℂ) * I) - a‖
              = ‖(Complex.exp ((y : ℂ) * I) - (r : ℂ) * Complex.exp ((y : ℂ) * I)) +
                  ((r : ℂ) * Complex.exp ((y : ℂ) * I) - a)‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
        rw [hdiff_r y] at hsum
        have h1mr_dmid : 1 - r ≤ dmid / 4 :=
          le_trans h1mr_le (le_trans (min_le_right _ _) (min_le_left _ _))
        linarith
      have hden_ge : (dmid / 2) ^ 2 ≤ 1 - 2 * r * Real.cos (y - Complex.arg a) + r ^ 2 := by
        rw [← hnorm_rz y a (hroots a ha)]
        exact pow_le_pow_left₀ (by positivity) htri 2
      unfold P_ker
      rw [div_le_iff₀ (denom_pos_of_nonneg_lt_one hr_pos.le hr_lt _)]
      have h1mr_sq : 1 - r ≤ dmid ^ 2 / (16 * (n : ℝ)) :=
        le_trans h1mr_le (le_trans (min_le_right _ _) (min_le_right _ _))
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h1mr_sq' : 1 - r ≤ dmid ^ 2 / 32 := by
        have : dmid ^ 2 / (16 * (n : ℝ)) ≤ dmid ^ 2 / 32 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg dmid]
        exact le_trans h1mr_sq this
      nlinarith
    have hsum_le : (p.roots.map fun a => P_ker r (y - Complex.arg a)).sum ≤ (n : ℝ) / 2 := by
      have h1 : ∀ (m : Multiset ℂ), (∀ a ∈ m, P_ker r (y - Complex.arg a) ≤ 1 / 2) →
          (m.map fun a => P_ker r (y - Complex.arg a)).sum ≤ (m.card : ℝ) * (1 / 2) := by
        intro m hm
        induction m using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
          linarith [hm a (Multiset.mem_cons_self a s), ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))]
      have h2 := h1 p.roots hP_le
      rw [hcard] at h2; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    linarith
  · -- Part 2: On [θm, θm + δ], re ≥ 0 → im < 0
    intro y hy hre
    rw [(F_fun_re_im hdeg (by omega) hroots hlog_neg).1, hexp_log] at hre
    rw [(F_fun_re_im hdeg (by omega) hroots hlog_neg).2, hexp_log]
    have hP_zm : P_ker r (y - θm) ≤ (n : ℝ) := by
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hzm_mem
      rw [ht, Multiset.map_cons, Multiset.sum_cons] at hre
      have hP_eq : P_ker r (y - Complex.arg zm) = P_ker r (y - θm) := by
        unfold P_ker; rw [(cos_sin_sub_arg_exp y θm).1]
      have ht_nn : 0 ≤ (t.map fun a => P_ker r (y - Complex.arg a)).sum := by
        apply Multiset.sum_nonneg
        intro v hv; rcases Multiset.mem_map.mp hv with ⟨a, _, rfl⟩
        exact (P_ker_pos hr_pos.le hr_lt _).le
      rw [hP_eq] at hre
      linarith
    have hQ_zm_big : M_m < Q_ker r (y - θm) :=
      outer_arc_Q_lower_bound hn hr_pos hr_lt h1mr_n (by linarith [hy.1]) (by linarith [hy.2])
        hδ_half hδ_Mm hP_zm
    have hQ_other : ∀ a ∈ p.roots, a ≠ zm → |Q_ker r (y - Complex.arg a)| ≤ 32 / dm ^ 2 := by
      intro a ha hane
      have h1mr_dm : 1 - r ≤ dm / 8 :=
        le_trans h1mr_le (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      exact outer_arc_Q_other_bound hr_pos hr_lt hdm_pos (hroots a ha) (hdm a ha hane)
        (by rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]) hδ_dm h1mr_dm
    have hQ_zm_eq : Q_ker r (y - Complex.arg zm) = Q_ker r (y - θm) := by
      unfold Q_ker
      rw [(cos_sin_sub_arg_exp y θm).1, (cos_sin_sub_arg_exp y θm).2]
    obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hzm_mem
    have hrest_ge : -M_m ≤ (rest.map fun a => Q_ker r (y - Complex.arg a)).sum := by
      have hbound : ∀ (m : Multiset ℂ), (∀ a ∈ m, a ∈ p.roots) →
          -((m.card : ℝ) * (32 / dm ^ 2)) ≤ (m.map fun a => Q_ker r (y - Complex.arg a)).sum := by
        intro m hm
        induction m using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
          have hih := ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))
          by_cases haz : a = zm
          · subst haz; rw [hQ_zm_eq]
            have hMm_nn : 0 ≤ M_m := by positivity
            have : 0 ≤ 32 / dm ^ 2 := by positivity
            linarith
          · have habs := hQ_other a (hm a (Multiset.mem_cons_self a s)) haz
            have hge := (abs_le.mp habs).1
            linarith
      have h1 := hbound rest (fun a ha => hrest ▸ Multiset.mem_cons_of_mem ha)
      have hrcard : (rest.card : ℝ) ≤ (n : ℝ) := by
        have : (zm ::ₘ rest).card = n := hrest ▸ hcard
        simp at this; exact_mod_cast (by omega : rest.card ≤ n)
      have h2 : (rest.card : ℝ) * (32 / dm ^ 2) ≤ M_m := by
        have : M_m = (n : ℝ) * (32 / dm ^ 2) := by simp [M_m]; ring
        rw [this]; exact mul_le_mul_of_nonneg_right hrcard (by positivity)
      linarith
    rw [hrest, Multiset.map_cons, Multiset.sum_cons, hQ_zm_eq]
    linarith
  · -- Part 3: On [θp - δ, θp], re ≥ 0 → im > 0
    intro y hy hre
    rw [(F_fun_re_im hdeg (by omega) hroots hlog_neg).1, hexp_log] at hre
    rw [(F_fun_re_im hdeg (by omega) hroots hlog_neg).2, hexp_log]
    have hP_zp : P_ker r (θp - y) ≤ (n : ℝ) := by
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hzp_mem
      rw [ht, Multiset.map_cons, Multiset.sum_cons] at hre
      have hP_eq : P_ker r (y - Complex.arg zp) = P_ker r (θp - y) := by
        unfold P_ker
        rw [(cos_sin_sub_arg_exp y θp).1, ← Real.cos_neg]
        congr 2; ring
      have ht_nn : 0 ≤ (t.map fun a => P_ker r (y - Complex.arg a)).sum := by
        apply Multiset.sum_nonneg
        intro v hv; rcases Multiset.mem_map.mp hv with ⟨a, _, rfl⟩
        exact (P_ker_pos hr_pos.le hr_lt _).le
      rw [hP_eq] at hre
      linarith
    have hQ_zp_big : M_p < Q_ker r (θp - y) :=
      outer_arc_Q_lower_bound hn hr_pos hr_lt h1mr_n (by linarith [hy.2]) (by linarith [hy.1])
        hδ_half hδ_Mp hP_zp
    have hQ_other : ∀ a ∈ p.roots, a ≠ zp → |Q_ker r (y - Complex.arg a)| ≤ 32 / dp ^ 2 := by
      intro a ha hane
      have h1mr_dp : 1 - r ≤ dp / 8 :=
        le_trans h1mr_le (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      exact outer_arc_Q_other_bound hr_pos hr_lt hdp_pos (hroots a ha) (hdp a ha hane)
        (by rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.1]) hδ_dp h1mr_dp
    have hQ_zp_eq : Q_ker r (y - Complex.arg zp) = -Q_ker r (θp - y) := by
      unfold Q_ker
      have hc : Real.cos (y - Complex.arg zp) = Real.cos (θp - y) := by
        rw [(cos_sin_sub_arg_exp y θp).1, ← Real.cos_neg]; congr 1; ring
      have hs : Real.sin (y - Complex.arg zp) = -Real.sin (θp - y) := by
        rw [(cos_sin_sub_arg_exp y θp).2, ← Real.sin_neg]; congr 1; ring
      rw [hc, hs]; ring
    obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hzp_mem
    have hrest_le : (rest.map fun a => Q_ker r (y - Complex.arg a)).sum ≤ M_p := by
      have hbound : ∀ (m : Multiset ℂ), (∀ a ∈ m, a ∈ p.roots) →
          (m.map fun a => Q_ker r (y - Complex.arg a)).sum ≤ (m.card : ℝ) * (32 / dp ^ 2) := by
        intro m hm
        induction m using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
          have hih := ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))
          by_cases haz : a = zp
          · subst haz; rw [hQ_zp_eq]
            have hMp_nn : 0 ≤ M_p := by positivity
            have : 0 ≤ 32 / dp ^ 2 := by positivity
            linarith
          · have habs := hQ_other a (hm a (Multiset.mem_cons_self a s)) haz
            have hle := (abs_le.mp habs).2
            linarith
      have h1 := hbound rest (fun a ha => hrest ▸ Multiset.mem_cons_of_mem ha)
      have hrcard : (rest.card : ℝ) ≤ (n : ℝ) := by
        have : (zp ::ₘ rest).card = n := hrest ▸ hcard
        simp at this; exact_mod_cast (by omega : rest.card ≤ n)
      have h2 : (rest.card : ℝ) * (32 / dp ^ 2) ≤ M_p := by
        have : M_p = (n : ℝ) * (32 / dp ^ 2) := by simp [M_p]; ring
        rw [this]; exact mul_le_mul_of_nonneg_right hrcard (by positivity)
      linarith
    rw [hrest, Multiset.map_cons, Multiset.sum_cons, hQ_zp_eq]
    linarith

/-! ### Section 4: Main theorem -/

lemma hasDerivAt_comp_real {f : ℂ → ℂ} {g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) (hf : HasDerivAt f f' (g t)) :
    HasDerivAt (fun s : ℝ => f (g s)) (g' * f') t := by
  have h := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hg
  simpa [Function.comp_def, smul_eq_mul] using h

lemma hasDerivAt_F_fun {p : ℂ[X]} {s : ℂ} (hp : p.eval (Complex.exp s) ≠ 0) :
    HasDerivAt (F_fun p)
      (2 * Complex.exp s * ((p.derivative.eval (Complex.exp s) +
        Complex.exp s * p.derivative.derivative.eval (Complex.exp s)) / p.eval (Complex.exp s) -
        Complex.exp s * p.derivative.eval (Complex.exp s) ^ 2 / p.eval (Complex.exp s) ^ 2)) s := by
  have he := Complex.hasDerivAt_exp s
  have hp_d : HasDerivAt (fun s => p.eval (Complex.exp s))
      (p.derivative.eval (Complex.exp s) * Complex.exp s) s :=
    (p.hasDerivAt (Complex.exp s)).comp s he
  have hpd_d : HasDerivAt (fun s => p.derivative.eval (Complex.exp s))
      (p.derivative.derivative.eval (Complex.exp s) * Complex.exp s) s :=
    (p.derivative.hasDerivAt (Complex.exp s)).comp s he
  have h1 : HasDerivAt (fun s => 2 * Complex.exp s) (2 * Complex.exp s) s := by
    simpa using he.const_mul 2
  have h2 := hpd_d.div hp_d hp
  have h3 : HasDerivAt (F_fun p)
      (2 * Complex.exp s * (p.derivative.eval (Complex.exp s) / p.eval (Complex.exp s)) +
        2 * Complex.exp s * ((p.derivative.derivative.eval (Complex.exp s) * Complex.exp s *
          p.eval (Complex.exp s) - p.derivative.eval (Complex.exp s) *
          (p.derivative.eval (Complex.exp s) * Complex.exp s)) / p.eval (Complex.exp s) ^ 2)) s :=
    h1.mul h2
  have hval : 2 * Complex.exp s * (p.derivative.eval (Complex.exp s) / p.eval (Complex.exp s)) +
        2 * Complex.exp s * ((p.derivative.derivative.eval (Complex.exp s) * Complex.exp s *
          p.eval (Complex.exp s) - p.derivative.eval (Complex.exp s) *
          (p.derivative.eval (Complex.exp s) * Complex.exp s)) / p.eval (Complex.exp s) ^ 2) =
      2 * Complex.exp s * ((p.derivative.eval (Complex.exp s) +
        Complex.exp s * p.derivative.derivative.eval (Complex.exp s)) / p.eval (Complex.exp s) -
        Complex.exp s * p.derivative.eval (Complex.exp s) ^ 2 / p.eval (Complex.exp s) ^ 2) := by
    field_simp [hp]
    ring
  rwa [hval] at h3

lemma F_fun_logDeriv_eq {p : ℂ[X]} {s : ℂ}
    (hp : p.eval (Complex.exp s) ≠ 0) (hpd : p.derivative.eval (Complex.exp s) ≠ 0) :
    deriv (F_fun p) s / F_fun p s =
      1 + (p.derivative.roots.map fun w => Complex.exp s / (Complex.exp s - w)).sum -
        (p.roots.map fun a => Complex.exp s / (Complex.exp s - a)).sum := by
  rw [(hasDerivAt_F_fun hp).deriv]
  unfold F_fun
  have hexp0 : Complex.exp s ≠ 0 := Complex.exp_ne_zero s
  have h1 : (2 * Complex.exp s * ((p.derivative.eval (Complex.exp s) +
        Complex.exp s * p.derivative.derivative.eval (Complex.exp s)) / p.eval (Complex.exp s) -
        Complex.exp s * p.derivative.eval (Complex.exp s) ^ 2 / p.eval (Complex.exp s) ^ 2)) /
      (2 * Complex.exp s * (p.derivative.eval (Complex.exp s) / p.eval (Complex.exp s))) =
      1 + Complex.exp s * (p.derivative.derivative.eval (Complex.exp s) /
          p.derivative.eval (Complex.exp s)) -
        Complex.exp s * (p.derivative.eval (Complex.exp s) / p.eval (Complex.exp s)) := by
    field_simp [hexp0, hp, hpd]
  rw [h1]
  rw [(IsAlgClosed.splits p.derivative).eval_derivative_div_eval_of_ne_zero hpd,
      (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hp]
  have hmul : ∀ (m : Multiset ℂ),
      Complex.exp s * (m.map fun w => 1 / (Complex.exp s - w)).sum =
      (m.map fun w => Complex.exp s / (Complex.exp s - w)).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons w t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, ih, mul_one_div]
  rw [hmul, hmul]

lemma argDelta_right_edge {γ γ' : ℝ → ℂ} {U : Set ℝ} {θm θp δ αb αt : ℝ}
    (hδ : 0 < δ) (hgap : θm + δ < θp - δ)
    (hU : IsOpen U) (hsub : Icc θm θp ⊆ U)
    (hγ0 : ∀ y ∈ U, γ y ≠ 0)
    (hd : ∀ y ∈ U, HasDerivAt γ (γ' y) y)
    (hc : ContinuousOn γ' U)
    (hαb1 : Real.pi / 2 < αb) (hαb2 : αb < 3 * Real.pi / 2)
    (hinit : γ θm = (‖γ θm‖ : ℂ) * Complex.exp ((αb : ℂ) * I))
    (hαt1 : Real.pi / 2 < αt) (hαt2 : αt < 3 * Real.pi / 2)
    (hend : γ θp = (‖γ θp‖ : ℂ) * Complex.exp ((αt : ℂ) * I))
    (hmid : ∀ y ∈ Icc (θm + δ) (θp - δ), 0 < (γ y).re)
    (hbot : ∀ y ∈ Icc θm (θm + δ), 0 ≤ (γ y).re → (γ y).im < 0)
    (htop : ∀ y ∈ Icc (θp - δ) θp, 0 ≤ (γ y).re → 0 < (γ y).im)
    (hre_p : (γ θp).re < 0) :
    argDelta γ γ' θm θp = αt + 2 * Real.pi - αb := by
  let Ψ : ℝ → ℝ := fun y => αb + argDelta γ γ' θm y
  have hθ : θm ≤ θp := by linarith
  have hΨ_deriv : ∀ y ∈ Icc θm θp, HasDerivAt Ψ ((γ' y / γ y).im) y := fun y hy => by
    simpa [Ψ] using (hasDerivAt_argDelta hU hsub hγ0 hd hc y hy).const_add αb
  have hΨ_cont : ContinuousOn Ψ (Icc θm θp) := fun y hy => (hΨ_deriv y hy).continuousAt.continuousWithinAt
  have hphase := curve_phase_identity hU hsub hγ0 hd hc hinit
  have hre_cos : ∀ y ∈ Icc θm θp, (γ y).re = ‖γ y‖ * Real.cos (Ψ y) := fun y hy => by
    conv_lhs => rw [hphase y hy]
    exact re_norm_mul_exp ‖γ y‖ (Ψ y)
  have him_sin : ∀ y ∈ Icc θm θp, (γ y).im = ‖γ y‖ * Real.sin (Ψ y) := fun y hy => by
    conv_lhs => rw [hphase y hy]
    exact im_norm_mul_exp ‖γ y‖ (Ψ y)
  have hΨ_m : Ψ θm = αb := by simp [Ψ, argDelta]
  have hbot_sub : Icc θm (θm + δ) ⊆ Icc θm θp := Icc_subset_Icc_right (by linarith)
  have hne_0 : ∀ y ∈ Icc θm (θm + δ), Ψ y ≠ 0 := by
    intro y hy heq
    have hr := hre_cos y (hbot_sub hy)
    have hi := him_sin y (hbot_sub hy)
    rw [heq, Real.cos_zero, mul_one] at hr
    rw [heq, Real.sin_zero, mul_zero] at hi
    have := hbot y hy (by linarith [norm_nonneg (γ y)])
    linarith
  have hne_2pi_bot : ∀ y ∈ Icc θm (θm + δ), Ψ y ≠ 2 * Real.pi := by
    intro y hy heq
    have hr := hre_cos y (hbot_sub hy)
    have hi := him_sin y (hbot_sub hy)
    rw [heq, Real.cos_two_pi, mul_one] at hr
    rw [heq, Real.sin_two_pi, mul_zero] at hi
    have := hbot y hy (by linarith [norm_nonneg (γ y)])
    linarith
  have hΨ_md_gt0 : 0 < Ψ (θm + δ) :=
    barrier_avoid_gt (by linarith) (hΨ_cont.mono hbot_sub) (by linarith [Real.pi_pos]) hne_0
  have hΨ_md_lt2pi : Ψ (θm + δ) < 2 * Real.pi :=
    barrier_avoid_lt (by linarith) (hΨ_cont.mono hbot_sub) (by linarith [Real.pi_pos]) hne_2pi_bot
  have hΨ_md_gt3 : 3 * Real.pi / 2 < Ψ (θm + δ) := by
    have hre_pos := hmid (θm + δ) ⟨le_rfl, hgap.le⟩
    have him_neg := hbot (θm + δ) ⟨by linarith, le_rfl⟩ hre_pos.le
    have hnorm_pos : 0 < ‖γ (θm + δ)‖ := norm_pos_iff.mpr (hγ0 _ (hsub ⟨by linarith, by linarith⟩))
    have hcos_pos : 0 < Real.cos (Ψ (θm + δ)) := by
      have := hre_cos (θm + δ) ⟨by linarith, by linarith⟩; nlinarith
    have hsin_neg : Real.sin (Ψ (θm + δ)) < 0 := by
      have := him_sin (θm + δ) ⟨by linarith, by linarith⟩; nlinarith
    by_contra hle; push Not at hle
    rcases le_or_gt (Ψ (θm + δ)) Real.pi with h1 | h1
    · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hΨ_md_gt0.le h1]
    · have h2 : Real.cos (Ψ (θm + δ)) ≤ 0 := by
        have hsub' : Ψ (θm + δ) - Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos], by linarith⟩
        have h3 := Real.cos_nonneg_of_mem_Icc hsub'
        have h4 : Real.cos (Ψ (θm + δ)) = -Real.cos (Ψ (θm + δ) - Real.pi) := by
          have : Ψ (θm + δ) = (Ψ (θm + δ) - Real.pi) + Real.pi := by ring
          conv_lhs => rw [this]
          rw [Real.cos_add_pi]
        linarith
      linarith
  have hmid_sub : Icc (θm + δ) (θp - δ) ⊆ Icc θm θp :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hne_3 : ∀ y ∈ Icc (θm + δ) (θp - δ), Ψ y ≠ 3 * Real.pi / 2 := by
    intro y hy heq
    have hr := hre_cos y (hmid_sub hy)
    have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
      have : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    rw [heq, hcos, mul_zero] at hr
    linarith [hmid y hy]
  have hne_5 : ∀ y ∈ Icc (θm + δ) (θp - δ), Ψ y ≠ 5 * Real.pi / 2 := by
    intro y hy heq
    have hr := hre_cos y (hmid_sub hy)
    have hcos : Real.cos (5 * Real.pi / 2) = 0 := by
      have : (5 * Real.pi / 2 : ℝ) = Real.pi / 2 + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi, Real.cos_pi_div_two]
    rw [heq, hcos, mul_zero] at hr
    linarith [hmid y hy]
  have hΨ_pd_gt3 : 3 * Real.pi / 2 < Ψ (θp - δ) :=
    barrier_avoid_gt hgap.le (hΨ_cont.mono hmid_sub) hΨ_md_gt3 hne_3
  have hΨ_pd_lt5 : Ψ (θp - δ) < 5 * Real.pi / 2 :=
    barrier_avoid_lt hgap.le (hΨ_cont.mono hmid_sub) (by linarith [Real.pi_pos]) hne_5
  have hΨ_pd_gt2pi : 2 * Real.pi < Ψ (θp - δ) := by
    have hre_pos := hmid (θp - δ) ⟨hgap.le, le_rfl⟩
    have him_pos := htop (θp - δ) ⟨le_rfl, by linarith⟩ hre_pos.le
    have hnorm_pos : 0 < ‖γ (θp - δ)‖ := norm_pos_iff.mpr (hγ0 _ (hsub ⟨by linarith, by linarith⟩))
    have hsin_pos : 0 < Real.sin (Ψ (θp - δ)) := by
      have := him_sin (θp - δ) ⟨by linarith, by linarith⟩; nlinarith
    by_contra hle; push Not at hle
    have hsin_le : Real.sin (Ψ (θp - δ)) ≤ 0 := by
      have h1 : Real.sin (Ψ (θp - δ)) = -Real.sin (2 * Real.pi - Ψ (θp - δ)) := by
        have : 2 * Real.pi - Ψ (θp - δ) = -(Ψ (θp - δ) - 2 * Real.pi) := by ring
        rw [this, Real.sin_neg, Real.sin_sub_two_pi, neg_neg]
      have h2 : 0 ≤ Real.sin (2 * Real.pi - Ψ (θp - δ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      linarith
    linarith
  have htop_sub : Icc (θp - δ) θp ⊆ Icc θm θp := Icc_subset_Icc_left (by linarith)
  have hne_2pi_top : ∀ y ∈ Icc (θp - δ) θp, Ψ y ≠ 2 * Real.pi := by
    intro y hy heq
    have hr := hre_cos y (htop_sub hy)
    have hi := him_sin y (htop_sub hy)
    rw [heq, Real.cos_two_pi, mul_one] at hr
    rw [heq, Real.sin_two_pi, mul_zero] at hi
    have := htop y hy (by linarith [norm_nonneg (γ y)])
    linarith
  have hne_4pi_top : ∀ y ∈ Icc (θp - δ) θp, Ψ y ≠ 4 * Real.pi := by
    intro y hy heq
    have hr := hre_cos y (htop_sub hy)
    have hi := him_sin y (htop_sub hy)
    have hc4 : Real.cos (4 * Real.pi) = 1 := by
      have : (4 * Real.pi : ℝ) = 2 * Real.pi + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi, Real.cos_two_pi]
    have hs4 : Real.sin (4 * Real.pi) = 0 := by
      have : (4 * Real.pi : ℝ) = 2 * Real.pi + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi, Real.sin_two_pi]
    rw [heq, hc4, mul_one] at hr
    rw [heq, hs4, mul_zero] at hi
    have := htop y hy (by linarith [norm_nonneg (γ y)])
    linarith
  have hΨ_p_gt2pi : 2 * Real.pi < Ψ θp :=
    barrier_avoid_gt (by linarith) (hΨ_cont.mono htop_sub) hΨ_pd_gt2pi hne_2pi_top
  have hΨ_p_lt4pi : Ψ θp < 4 * Real.pi :=
    barrier_avoid_lt (by linarith) (hΨ_cont.mono htop_sub) (by linarith [Real.pi_pos]) hne_4pi_top
  have hΨ_p_gt5 : 5 * Real.pi / 2 < Ψ θp := by
    by_contra hle; push Not at hle
    have hcos_nn : 0 ≤ Real.cos (Ψ θp) := by
      have : Real.cos (Ψ θp) = Real.cos (Ψ θp - 2 * Real.pi) := (Real.cos_sub_two_pi _).symm
      rw [this]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    have := hre_cos θp ⟨hθ, le_rfl⟩
    nlinarith [norm_nonneg (γ θp)]
  have hΨ_p_lt7 : Ψ θp < 7 * Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hcos_nn : 0 ≤ Real.cos (Ψ θp) := by
      have : Real.cos (Ψ θp) = Real.cos (Ψ θp - 4 * Real.pi) := by
        have h1 : Ψ θp = (Ψ θp - 4 * Real.pi) + 2 * Real.pi + 2 * Real.pi := by ring
        conv_lhs => rw [h1]
        rw [Real.cos_add_two_pi, Real.cos_add_two_pi]
      rw [this]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
    have := hre_cos θp ⟨hθ, le_rfl⟩
    nlinarith [norm_nonneg (γ θp)]
  have hexp_eq : Complex.exp (((Ψ θp : ℝ) : ℂ) * I) = Complex.exp (((αt + 2 * Real.pi : ℝ) : ℂ) * I) := by
    have h1 := hphase θp ⟨hθ, le_rfl⟩
    have hnorm_ne : (‖γ θp‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hγ0 θp (hsub ⟨hθ, le_rfl⟩)))
    have h2 : Complex.exp (((αt + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((αt : ℂ) * I) := by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h2]
    exact mul_left_cancel₀ hnorm_ne (h1.symm.trans hend)
  have hΨp_eq : Ψ θp = αt + 2 * Real.pi := angle_eq_of_exp_eq_of_abs_lt hexp_eq (by
    rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
  linarith [show Ψ θp = αb + argDelta γ γ' θm θp from rfl]

lemma argDelta_left_edge {γ γ' : ℝ → ℂ} {U : Set ℝ} {θm θp αb αt : ℝ} (hθ : θm ≤ θp)
    (hU : IsOpen U) (hsub : Icc θm θp ⊆ U)
    (hγ0 : ∀ y ∈ U, γ y ≠ 0)
    (hd : ∀ y ∈ U, HasDerivAt γ (γ' y) y)
    (hc : ContinuousOn γ' U)
    (hαb1 : Real.pi / 2 < αb)
    (hinit : γ θm = (‖γ θm‖ : ℂ) * Complex.exp ((αb : ℂ) * I))
    (hαt2 : αt < 3 * Real.pi / 2)
    (hend : γ θp = (‖γ θp‖ : ℂ) * Complex.exp ((αt : ℂ) * I))
    (hup : ∀ y ∈ Icc θm θp, 0 ≤ (γ y).re → 0 < (γ' y).im) :
    αt - αb ≤ argDelta γ γ' θm θp := by
  let Ψ : ℝ → ℝ := fun y => αb + argDelta γ γ' θm y
  have hΨ_deriv : ∀ y ∈ Icc θm θp, HasDerivAt Ψ ((γ' y / γ y).im) y := fun y hy => by
    simpa [Ψ] using (hasDerivAt_argDelta hU hsub hγ0 hd hc y hy).const_add αb
  have hphase := curve_phase_identity hU hsub hγ0 hd hc hinit
  have hΨ_m : Ψ θm = αb := by simp [Ψ, argDelta]
  have hΨ_pos : 0 < Ψ θp := by
    refine barrier_upward hθ hΨ_deriv (by linarith [Real.pi_pos]) ?_
    intro y hy h0
    have hpt : γ y = (‖γ y‖ : ℂ) * Complex.exp (((Ψ y : ℝ) : ℂ) * I) := hphase y hy
    rw [h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hpt
    have hnorm_pos : 0 < ‖γ y‖ := norm_pos_iff.mpr (hγ0 y (hsub hy))
    have hre_nn : 0 ≤ (γ y).re := by
      conv_rhs => rw [hpt]
      simp [hnorm_pos.le]
    have him_pos : 0 < (γ' y).im := hup y hy hre_nn
    have hdiv_im : (γ' y / γ y).im = (γ' y).im / ‖γ y‖ := by
      conv_lhs => rw [hpt]
      exact Complex.div_ofReal_im _ _
    rw [hdiv_im]
    exact div_pos him_pos hnorm_pos
  have hexp_eq : Complex.exp (((Ψ θp : ℝ) : ℂ) * I) = Complex.exp ((αt : ℂ) * I) := by
    have h1 := hphase θp ⟨hθ, le_rfl⟩
    have hnorm_ne : (‖γ θp‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hγ0 θp (hsub ⟨hθ, le_rfl⟩)))
    exact mul_left_cancel₀ hnorm_ne (h1.symm.trans hend)
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
  rcases hexp_eq with ⟨k, hk⟩
  have him : Ψ θp = αt + k * (2 * Real.pi) := by
    have := congr_arg Complex.im hk
    simpa [mul_assoc] using this
  have hk_nn : (0 : ℤ) ≤ k := by
    by_contra hlt
    push Not at hlt
    have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    nlinarith [Real.pi_pos]
  have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_nn
  have : αt ≤ Ψ θp := by nlinarith [Real.pi_pos]
  linarith [show Ψ θp = αb + argDelta γ γ' θm θp from rfl]

lemma case_full_circle {n : ℕ} {p : ℂ[X]} {θm θp : ℝ}
    (hn : 1 ≤ n) (hn2 : 2 ≤ n) (hdeg : p.natDegree = n)
    (hroots : ∀ z ∈ p.roots, ‖z‖ = 1) (hθeq : θp = θm + 2 * Real.pi)
    (hno : ∀ φ : ℝ, θm < φ → φ < θp → ¬ p.IsRoot (Complex.exp ((φ : ℂ) * I)))
    (hp0 : p ≠ 0) (hpd0 : p.derivative ≠ 0) :
    (open Classical in (p.derivative.roots.filter (· ∈ OMA.S_mo_473372.sector n θm θp)).card) ≤ 1 := by
  classical
  have hall_eq : ∀ a ∈ p.roots, a = Complex.exp ((θm : ℂ) * I) := by
    intro a ha
    have hna := hroots a ha
    set w := a / Complex.exp ((θm : ℂ) * I)
    have hnw : ‖w‖ = 1 := by simp [w, hna]
    set φ0 := Complex.arg w
    set φ := if 0 ≤ φ0 then θm + φ0 else θm + φ0 + 2 * Real.pi
    have hexp_φ : Complex.exp ((φ : ℂ) * I) = a := by
      have hw := Complex.norm_mul_exp_arg_mul_I w
      rw [hnw, Complex.ofReal_one, one_mul] at hw
      have h1 : a = Complex.exp ((θm : ℂ) * I) * Complex.exp ((φ0 : ℂ) * I) := by
        rw [hw]
        exact (mul_div_cancel₀ a (Complex.exp_ne_zero _)).symm
      by_cases h0 : 0 ≤ φ0
      · simp only [φ, if_pos h0]; push_cast; rw [add_mul, Complex.exp_add, ← h1]
      · simp only [φ, if_neg h0]; push_cast
        rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, ← h1]
    have hroot_φ : p.IsRoot (Complex.exp ((φ : ℂ) * I)) := by
      rw [hexp_φ]; exact (Polynomial.mem_roots hp0).mp ha
    by_cases h0 : 0 ≤ φ0
    · rcases eq_or_lt_of_le h0 with hφ0 | hφ0
      · rw [← hexp_φ]; simp [φ, if_pos h0, ← hφ0]
      · exfalso
        have hlt : φ < θp := by
          have hle := Complex.arg_le_pi w
          simp only [φ, if_pos h0]; linarith [Real.pi_pos]
        exact hno φ (by simp only [φ, if_pos h0]; linarith) hlt hroot_φ
    · push Not at h0
      exfalso
      have hgt : θm < φ := by
        have := Complex.neg_pi_lt_arg w
        simp only [φ, if_neg (not_le.mpr h0)]; linarith [Real.pi_pos]
      have hlt : φ < θp := by
        simp only [φ, if_neg (not_le.mpr h0)]; linarith
      exact hno φ hgt hlt hroot_φ
  have hpmap : p.roots = Multiset.replicate n (Complex.exp ((θm : ℂ) * I)) := by
    have hcard : p.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
    rw [← hcard]
    exact Multiset.eq_replicate_card.mpr hall_eq
  have hp_eq : p = C p.leadingCoeff * (X - C (Complex.exp ((θm : ℂ) * I))) ^ n := by
    have hsp := (IsAlgClosed.splits p).eq_prod_roots
    rw [hpmap, Multiset.map_replicate, Multiset.prod_replicate] at hsp
    exact hsp
  have hpd_eq : p.derivative =
      C ((n : ℂ) * p.leadingCoeff) * (X - C (Complex.exp ((θm : ℂ) * I))) ^ (n - 1) := by
    conv_lhs => rw [hp_eq]
    rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow,
        derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, C_mul, C_eq_natCast]
    ring
  have hpd_roots_norm : ∀ w ∈ p.derivative.roots, ‖w‖ = 1 := by
    intro w hw
    have hne1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have heval : p.derivative.eval w = 0 := (Polynomial.mem_roots hpd0).mp hw
    rw [hpd_eq] at heval
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, mul_eq_zero, pow_eq_zero_iff'] at heval
    rcases heval with (h0 | h0) | ⟨h0, _⟩
    · exact absurd h0 hne1
    · exact absurd h0 hne2
    · rw [sub_eq_zero.mp h0, Complex.norm_exp_ofReal_mul_I]
  have hfilt : p.derivative.roots.filter (· ∈ OMA.S_mo_473372.sector n θm θp) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro w hw hsec
    rcases hsec with ⟨r, φ, _, hr1, _, _, rfl⟩
    have h1 := hpd_roots_norm _ hw
    have hpos : 0 ≤ r := by
      have : (1 : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hn
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
    linarith
  simp [hfilt]

theorem main_proof : type_of% @OMA.S_mo_473372.main := by
  intro n hn p hdeg hroots θm θp hθ hθ2 hrm hrp hno
  classical
  have hp0 : p ≠ 0 := by intro h0; subst h0; simp at hdeg; omega
  -- Case 1: n = 1
  by_cases hn1 : n = 1
  · have hd0 : p.derivative.natDegree = 0 := by
      have := Polynomial.natDegree_derivative_le p
      omega
    have hroots0 : p.derivative.roots = 0 :=
      Multiset.card_eq_zero.mp (by rw [IsAlgClosed.card_roots_eq_natDegree, hd0])
    simp [hroots0]
  have hn2 : 2 ≤ n := by omega
  have hpd0 : p.derivative ≠ 0 := by
    intro h0
    have hcoeff : p.derivative.coeff (n - 1) = (n : ℂ) * p.leadingCoeff := by
      rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega, ← hdeg,
          Polynomial.coeff_natDegree, hdeg]
      have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
        exact_mod_cast (show n - 1 + 1 = n by omega)
      rw [hcast, mul_comm]
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Polynomial.leadingCoeff_ne_zero.mpr hp0)
      hcoeff.symm
  -- Case 2: θp = θm + 2π (p has only one distinct root exp(θm * I))
  by_cases hθeq : θp = θm + 2 * Real.pi
  · exact case_full_circle hn hn2 hdeg hroots hθeq hno hp0 hpd0
  -- Case 3: General case: n ≥ 2 and θp < θm + 2π
  have hθ2_lt : θp < θm + 2 * Real.pi := lt_of_le_of_ne hθ2 hθeq
  obtain ⟨δ, r_bd, hδ_pos, hδ_gap, hr_bd_pos, hr_bd_lt, houter⟩ :=
    outer_arc_estimates hdeg hn2 hroots hθ hθ2_lt hrm hrp hno
  set S_sec := p.derivative.roots.filter (· ∈ OMA.S_mo_473372.sector n θm θp)
  have hsec_norm : ∀ w ∈ S_sec, 1 - 1 / (n : ℝ) < ‖w‖ ∧ ‖w‖ < 1 := by
    intro w hw
    rcases (Multiset.mem_filter.mp hw).2 with ⟨r, φ, hr0, hr1, _, _, rfl⟩
    have hr_nn : 0 ≤ r := by
      have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hn
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨hr0, hr1⟩
  have hex_r0 : ∃ r₀ : ℝ, 1 - 1 / (n : ℝ) < r₀ ∧ r₀ < 1 ∧ ∀ w ∈ S_sec, r₀ < ‖w‖ := by
    by_cases hS : S_sec = 0
    · refine ⟨1 - 1 / (2 * (n : ℝ)), ?_, ?_, by simp [hS]⟩
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hn_pos]; linarith
        linarith
      · have : 0 < 1 / (2 * (n : ℝ)) := by positivity
        linarith
    · have hSne : S_sec.toFinset.Nonempty := by
        obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hS
        exact ⟨w, Multiset.mem_toFinset.mpr hw⟩
      obtain ⟨w₀, hw₀, hmin⟩ := Finset.exists_min_image S_sec.toFinset (fun w => ‖w‖) hSne
      have hw₀' := hsec_norm w₀ (Multiset.mem_toFinset.mp hw₀)
      refine ⟨(1 - 1 / (n : ℝ) + ‖w₀‖) / 2, by linarith, by linarith, ?_⟩
      intro w hw
      have := hmin w (Multiset.mem_toFinset.mpr hw)
      linarith
  obtain ⟨r₀, hr₀_gt, hr₀_lt, hr₀_roots⟩ := hex_r0
  have hex_r1 : ∃ r₁ : ℝ, max r₀ r_bd < r₁ ∧ r₁ < 1 ∧ ∀ w ∈ S_sec, ‖w‖ < r₁ := by
    by_cases hS : S_sec = 0
    · refine ⟨(max r₀ r_bd + 1) / 2, ?_, ?_, by simp [hS]⟩
      · linarith [max_lt hr₀_lt hr_bd_lt]
      · linarith [max_lt hr₀_lt hr_bd_lt]
    · have hSne : S_sec.toFinset.Nonempty := by
        obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hS
        exact ⟨w, Multiset.mem_toFinset.mpr hw⟩
      obtain ⟨w₁, hw₁, hmax⟩ := Finset.exists_max_image S_sec.toFinset (fun w => ‖w‖) hSne
      have hw₁' := hsec_norm w₁ (Multiset.mem_toFinset.mp hw₁)
      set m := max (max r₀ r_bd) ‖w₁‖
      have hm_lt : m < 1 := max_lt (max_lt hr₀_lt hr_bd_lt) hw₁'.2
      refine ⟨(m + 1) / 2, by linarith [le_max_left (max r₀ r_bd) ‖w₁‖], by linarith, ?_⟩
      intro w hw
      have := hmax w (Multiset.mem_toFinset.mpr hw)
      linarith [le_max_right (max r₀ r_bd) ‖w₁‖]
  obtain ⟨r₁, hr₁_gt, hr₁_lt, hr₁_roots⟩ := hex_r1
  have hr₀_pos : 0 < r₀ := by
    have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have : 1 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hr₁_pos : 0 < r₁ := lt_trans hr₀_pos (lt_of_le_of_lt (le_max_left _ _) hr₁_gt)
  set x₀ : ℝ := Real.log r₀
  set x₁ : ℝ := Real.log r₁
  have hx₀_lt_x₁ : x₀ < x₁ := Real.log_lt_log hr₀_pos (lt_of_le_of_lt (le_max_left _ _) hr₁_gt)
  have hx₁_neg : x₁ < 0 := Real.log_neg hr₁_pos hr₁_lt
  have hx₀_neg : x₀ < 0 := lt_trans hx₀_lt_x₁ hx₁_neg
  have hno_edge_re : ∀ x ∈ Icc x₀ x₁,
      (F_fun p ((x : ℂ) + (θm : ℂ) * I)).re < 0 ∧ (F_fun p ((x : ℂ) + (θp : ℂ) * I)).re < 0 := by
    intro x hx
    have hexp_ge : 1 - 1 / (n : ℝ) ≤ Real.exp x := by
      have : r₀ ≤ Real.exp x := by rw [← Real.exp_log hr₀_pos]; exact Real.exp_le_exp.mpr hx.1
      linarith
    have hx_neg : x < 0 := lt_of_le_of_lt hx.2 hx₁_neg
    exact ⟨re_F_neg_of_root hdeg hn2 hroots hrm hexp_ge hx_neg,
           re_F_neg_of_root hdeg hn2 hroots hrp hexp_ge hx_neg⟩
  have hS_interior : ∀ w ∈ S_sec, ∃ s₀ : ℂ,
      x₀ < s₀.re ∧ s₀.re < x₁ ∧ θm < s₀.im ∧ s₀.im < θp ∧ Complex.exp s₀ = w := by
    intro w hw
    rcases (Multiset.mem_filter.mp hw).2 with ⟨r, φ, hr0', hr1', hφm, hφp, hweq⟩
    have hr_pos : 0 < r := by
      have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hn
      linarith
    have hr_eq : r = ‖w‖ := by
      rw [hweq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have hrx0 : r₀ < r := hr_eq ▸ hr₀_roots w hw
    have hrx1 : r < r₁ := hr_eq ▸ hr₁_roots w hw
    set s₀ : ℂ := (Real.log r : ℂ) + (φ : ℂ) * I
    have hexp_s₀ : Complex.exp s₀ = w := by
      rw [hweq, show s₀ = (Real.log r : ℂ) + (φ : ℂ) * I from rfl,
          Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos]
    have hre_s₀ : s₀.re = Real.log r := by simp [s₀]
    have him_s₀ : s₀.im = φ := by simp [s₀]
    have hx_in : Real.log r ∈ Icc x₀ x₁ :=
      ⟨(Real.log_lt_log hr₀_pos hrx0).le, (Real.log_lt_log hr_pos hrx1).le⟩
    have hpd_zero : p.derivative.eval (Complex.exp s₀) = 0 := by
      rw [hexp_s₀]
      exact (Polynomial.mem_roots hpd0).mp (Multiset.mem_filter.mp hw).1
    have hF0 : F_fun p s₀ = 0 := by simp [F_fun, hpd_zero]
    have hφm_lt : θm < φ := by
      rcases eq_or_lt_of_le hφm with hφeq | hlt
      · exfalso
        have h1 := (hno_edge_re (Real.log r) hx_in).1
        have h2 : (Real.log r : ℂ) + (θm : ℂ) * I = s₀ := by simp [s₀, hφeq]
        rw [h2, hF0] at h1
        simp at h1
      · exact hlt
    have hφp_lt : φ < θp := by
      rcases eq_or_lt_of_le hφp with hφeq | hlt
      · exfalso
        have h1 := (hno_edge_re (Real.log r) hx_in).2
        have h2 : (Real.log r : ℂ) + (θp : ℂ) * I = s₀ := by simp [s₀, hφeq]
        rw [h2, hF0] at h1
        simp at h1
      · exact hlt
    exact ⟨s₀, by rw [hre_s₀]; exact Real.log_lt_log hr₀_pos hrx0,
      by rw [hre_s₀]; exact Real.log_lt_log hr_pos hrx1,
      by rw [him_s₀]; exact hφm_lt, by rw [him_s₀]; exact hφp_lt, hexp_s₀⟩
  have hnotS_disjoint : ∀ w ∈ p.derivative.roots, w ∉ OMA.S_mo_473372.sector n θm θp →
      ∀ s ∈ uIcc x₀ x₁ ×ℂ uIcc θm θp, Complex.exp s ≠ w := by
    intro w _ hnot s hs heq
    rw [uIcc_of_le hx₀_lt_x₁.le, uIcc_of_le hθ.le] at hs
    apply hnot
    refine ⟨Real.exp s.re, s.im, ?_, ?_, hs.2.1, hs.2.2, ?_⟩
    · have : r₀ ≤ Real.exp s.re := by
        rw [← Real.exp_log hr₀_pos]; exact Real.exp_le_exp.mpr hs.1.1
      linarith
    · have : Real.exp s.re ≤ r₁ := by
        rw [← Real.exp_log hr₁_pos]; exact Real.exp_le_exp.mpr hs.1.2
      linarith
    · rw [← heq]; conv_lhs => rw [← Complex.re_add_im s]
      rw [Complex.exp_add, Complex.ofReal_exp]
  have hp_ne_rect : ∀ s ∈ uIcc x₀ x₁ ×ℂ uIcc θm θp, p.eval (Complex.exp s) ≠ 0 := by
    intro s hs
    rw [uIcc_of_le hx₀_lt_x₁.le, uIcc_of_le hθ.le] at hs
    have hnorm : ‖Complex.exp s‖ < 1 := by
      rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr (lt_of_le_of_lt hs.1.2 hx₁_neg)
    exact eval_ne_zero_of_norm_lt_one hp0 hroots hnorm
  have hpd_ne_bdry : ∀ s : ℂ,
      ((s.re ∈ Icc x₀ x₁ ∧ (s.im = θm ∨ s.im = θp)) ∨
       ((s.re = x₀ ∨ s.re = x₁) ∧ s.im ∈ Icc θm θp)) →
      p.derivative.eval (Complex.exp s) ≠ 0 := by
    intro s hs h0
    have hmem : Complex.exp s ∈ p.derivative.roots := (Polynomial.mem_roots hpd0).mpr h0
    have hre_in : s.re ∈ Icc x₀ x₁ := by
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · rcases h1 with h1 | h1
        · rw [h1]; exact ⟨le_rfl, hx₀_lt_x₁.le⟩
        · rw [h1]; exact ⟨hx₀_lt_x₁.le, le_rfl⟩
    have him_in : s.im ∈ Icc θm θp := by
      rcases hs with ⟨_, h1⟩ | ⟨_, h1⟩
      · rcases h1 with h1 | h1
        · rw [h1]; exact ⟨le_rfl, hθ.le⟩
        · rw [h1]; exact ⟨hθ.le, le_rfl⟩
      · exact h1
    have hsec : Complex.exp s ∈ OMA.S_mo_473372.sector n θm θp := by
      refine ⟨Real.exp s.re, s.im, ?_, ?_, him_in.1, him_in.2, ?_⟩
      · have : r₀ ≤ Real.exp s.re := by rw [← Real.exp_log hr₀_pos]; exact Real.exp_le_exp.mpr hre_in.1
        linarith
      · have : Real.exp s.re ≤ r₁ := by rw [← Real.exp_log hr₁_pos]; exact Real.exp_le_exp.mpr hre_in.2
        linarith
      · conv_lhs => rw [← Complex.re_add_im s]
        rw [Complex.exp_add, Complex.ofReal_exp]
    have hSmem : Complex.exp s ∈ S_sec := Multiset.mem_filter.mpr ⟨hmem, hsec⟩
    rcases hs with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hF0 : F_fun p s = 0 := by simp [F_fun, h0]
      rcases h2 with h2 | h2
      · have := (hno_edge_re s.re h1).1
        have hs_eq : (s.re : ℂ) + (θm : ℂ) * I = s := by rw [← h2]; exact Complex.re_add_im s
        rw [hs_eq, hF0] at this; simp at this
      · have := (hno_edge_re s.re h1).2
        have hs_eq : (s.re : ℂ) + (θp : ℂ) * I = s := by rw [← h2]; exact Complex.re_add_im s
        rw [hs_eq, hF0] at this; simp at this
    · rcases h1 with h1 | h1
      · have := hr₀_roots (Complex.exp s) hSmem
        rw [Complex.norm_exp, h1, Real.exp_log hr₀_pos] at this
        linarith
      · have := hr₁_roots (Complex.exp s) hSmem
        rw [Complex.norm_exp, h1, Real.exp_log hr₁_pos] at this
        linarith
  have hrect_eq_card :
      (rectIntegral (fun s => deriv (F_fun p) s / F_fun p s) x₀ x₁ θm θp).im =
        (S_sec.card : ℝ) * (2 * Real.pi) := by
    have hcongr : rectIntegral (fun s => deriv (F_fun p) s / F_fun p s) x₀ x₁ θm θp =
        rectIntegral (fun s =>
          1 + (p.derivative.roots.map fun w => Complex.exp s / (Complex.exp s - w)).sum -
            (p.roots.map fun a => Complex.exp s / (Complex.exp s - a)).sum) x₀ x₁ θm θp := by
      apply rectIntegral_congr_boundary
      · intro x hx
        exact F_fun_logDeriv_eq
          (hp_ne_rect _ ⟨by simpa using hx, by simp⟩)
          (hpd_ne_bdry _ (Or.inl ⟨by simpa [uIcc_of_le hx₀_lt_x₁.le] using hx, Or.inl (by simp)⟩))
      · intro x hx
        exact F_fun_logDeriv_eq
          (hp_ne_rect _ ⟨by simpa using hx, by simp⟩)
          (hpd_ne_bdry _ (Or.inl ⟨by simpa [uIcc_of_le hx₀_lt_x₁.le] using hx, Or.inr (by simp)⟩))
      · intro y hy
        exact F_fun_logDeriv_eq
          (hp_ne_rect _ ⟨by simp, by simpa using hy⟩)
          (hpd_ne_bdry _ (Or.inr ⟨Or.inr (by simp), by simpa [uIcc_of_le hθ.le] using hy⟩))
      · intro y hy
        exact F_fun_logDeriv_eq
          (hp_ne_rect _ ⟨by simp, by simpa using hy⟩)
          (hpd_ne_bdry _ (Or.inr ⟨Or.inl (by simp), by simpa [uIcc_of_le hθ.le] using hy⟩))
    have hne_pd_bdry : ∀ w ∈ p.derivative.roots, ∀ s : ℂ,
        ((s.re ∈ Icc x₀ x₁ ∧ (s.im = θm ∨ s.im = θp)) ∨
         ((s.re = x₀ ∨ s.re = x₁) ∧ s.im ∈ Icc θm θp)) →
        Complex.exp s ≠ w := by
      intro w hw s hs heq
      have h0 : p.derivative.eval (Complex.exp s) = 0 := by
        rw [heq]; exact (Polynomial.mem_roots hpd0).mp hw
      exact hpd_ne_bdry s hs h0
    have hne_p_rect : ∀ a ∈ p.roots, ∀ s ∈ uIcc x₀ x₁ ×ℂ uIcc θm θp, Complex.exp s ≠ a := by
      intro a ha s hs heq
      exact hp_ne_rect s hs (by rw [heq]; exact (Polynomial.mem_roots hp0).mp ha)
    have hint_term_x : ∀ (y : ℝ) (w : ℂ),
        (∀ x ∈ uIcc x₀ x₁, Complex.exp ((x : ℂ) + (y : ℂ) * I) ≠ w) →
        IntervalIntegrable (fun x : ℝ => Complex.exp ((x : ℂ) + (y : ℂ) * I) /
          (Complex.exp ((x : ℂ) + (y : ℂ) * I) - w)) volume x₀ x₁ := by
      intro y w hne
      refine (ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun x hx => sub_ne_zero.mpr (hne x hx))).intervalIntegrable
    have hint_term_y : ∀ (x : ℝ) (w : ℂ),
        (∀ y ∈ uIcc θm θp, Complex.exp ((x : ℂ) + (y : ℂ) * I) ≠ w) →
        IntervalIntegrable (fun y : ℝ => Complex.exp ((x : ℂ) + (y : ℂ) * I) /
          (Complex.exp ((x : ℂ) + (y : ℂ) * I) - w)) volume θm θp := by
      intro x w hne
      refine (ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun y hy => sub_ne_zero.mpr (hne y hy))).intervalIntegrable
    have hpd_int_b : ∀ w ∈ p.derivative.roots, IntervalIntegrable
        (fun x : ℝ => Complex.exp ((x : ℂ) + (θm : ℂ) * I) / (Complex.exp ((x : ℂ) + (θm : ℂ) * I) - w))
        volume x₀ x₁ := fun w hw => hint_term_x θm w (fun x hx => by
      rw [uIcc_of_le hx₀_lt_x₁.le] at hx
      exact hne_pd_bdry w hw _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩))
    have hpd_int_t : ∀ w ∈ p.derivative.roots, IntervalIntegrable
        (fun x : ℝ => Complex.exp ((x : ℂ) + (θp : ℂ) * I) / (Complex.exp ((x : ℂ) + (θp : ℂ) * I) - w))
        volume x₀ x₁ := fun w hw => hint_term_x θp w (fun x hx => by
      rw [uIcc_of_le hx₀_lt_x₁.le] at hx
      exact hne_pd_bdry w hw _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩))
    have hpd_int_r : ∀ w ∈ p.derivative.roots, IntervalIntegrable
        (fun y : ℝ => Complex.exp ((x₁ : ℂ) + (y : ℂ) * I) / (Complex.exp ((x₁ : ℂ) + (y : ℂ) * I) - w))
        volume θm θp := fun w hw => hint_term_y x₁ w (fun y hy => by
      rw [uIcc_of_le hθ.le] at hy
      exact hne_pd_bdry w hw _ (Or.inr ⟨Or.inr (by simp), by simpa using hy⟩))
    have hpd_int_l : ∀ w ∈ p.derivative.roots, IntervalIntegrable
        (fun y : ℝ => Complex.exp ((x₀ : ℂ) + (y : ℂ) * I) / (Complex.exp ((x₀ : ℂ) + (y : ℂ) * I) - w))
        volume θm θp := fun w hw => hint_term_y x₀ w (fun y hy => by
      rw [uIcc_of_le hθ.le] at hy
      exact hne_pd_bdry w hw _ (Or.inr ⟨Or.inl (by simp), by simpa using hy⟩))
    have hp_int_b : ∀ a ∈ p.roots, IntervalIntegrable
        (fun x : ℝ => Complex.exp ((x : ℂ) + (θm : ℂ) * I) / (Complex.exp ((x : ℂ) + (θm : ℂ) * I) - a))
        volume x₀ x₁ := fun a ha => hint_term_x θm a (fun x hx =>
      hne_p_rect a ha _ ⟨by simpa using hx, by simp⟩)
    have hp_int_t : ∀ a ∈ p.roots, IntervalIntegrable
        (fun x : ℝ => Complex.exp ((x : ℂ) + (θp : ℂ) * I) / (Complex.exp ((x : ℂ) + (θp : ℂ) * I) - a))
        volume x₀ x₁ := fun a ha => hint_term_x θp a (fun x hx =>
      hne_p_rect a ha _ ⟨by simpa using hx, by simp⟩)
    have hp_int_r : ∀ a ∈ p.roots, IntervalIntegrable
        (fun y : ℝ => Complex.exp ((x₁ : ℂ) + (y : ℂ) * I) / (Complex.exp ((x₁ : ℂ) + (y : ℂ) * I) - a))
        volume θm θp := fun a ha => hint_term_y x₁ a (fun y hy =>
      hne_p_rect a ha _ ⟨by simp, by simpa using hy⟩)
    have hp_int_l : ∀ a ∈ p.roots, IntervalIntegrable
        (fun y : ℝ => Complex.exp ((x₀ : ℂ) + (y : ℂ) * I) / (Complex.exp ((x₀ : ℂ) + (y : ℂ) * I) - a))
        volume θm θp := fun a ha => hint_term_y x₀ a (fun y hy =>
      hne_p_rect a ha _ ⟨by simp, by simpa using hy⟩)
    rw [hcongr]
    have hint_1b : IntervalIntegrable (fun _ : ℝ => (1 : ℂ)) volume x₀ x₁ := intervalIntegrable_const
    have hint_1y : IntervalIntegrable (fun _ : ℝ => (1 : ℂ)) volume θm θp := intervalIntegrable_const
    rw [rectIntegral_sub
      (f := fun s => 1 + (p.derivative.roots.map fun w => Complex.exp s / (Complex.exp s - w)).sum)
      (g := fun s => (p.roots.map fun a => Complex.exp s / (Complex.exp s - a)).sum)
      (hint_1b.add (intervalIntegrable_multiset_sum _ _ _ _ hpd_int_b))
      (intervalIntegrable_multiset_sum _ _ _ _ hp_int_b)
      (hint_1b.add (intervalIntegrable_multiset_sum _ _ _ _ hpd_int_t))
      (intervalIntegrable_multiset_sum _ _ _ _ hp_int_t)
      (hint_1y.add (intervalIntegrable_multiset_sum _ _ _ _ hpd_int_r))
      (intervalIntegrable_multiset_sum _ _ _ _ hp_int_r)
      (hint_1y.add (intervalIntegrable_multiset_sum _ _ _ _ hpd_int_l))
      (intervalIntegrable_multiset_sum _ _ _ _ hp_int_l)]
    rw [rectIntegral_add
      (f := fun _ => (1 : ℂ))
      (g := fun s => (p.derivative.roots.map fun w => Complex.exp s / (Complex.exp s - w)).sum)
      hint_1b (intervalIntegrable_multiset_sum _ _ _ _ hpd_int_b)
      hint_1b (intervalIntegrable_multiset_sum _ _ _ _ hpd_int_t)
      hint_1y (intervalIntegrable_multiset_sum _ _ _ _ hpd_int_r)
      hint_1y (intervalIntegrable_multiset_sum _ _ _ _ hpd_int_l)]
    rw [rectIntegral_const, zero_add]
    rw [rectIntegral_multiset_sum _ _ _ _ _ _ hpd_int_b hpd_int_t hpd_int_r hpd_int_l]
    rw [rectIntegral_multiset_sum _ _ _ _ _ _ hp_int_b hp_int_t hp_int_r hp_int_l]
    have hp_zero : (p.roots.map fun a =>
        rectIntegral (fun s => Complex.exp s / (Complex.exp s - a)) x₀ x₁ θm θp).sum = 0 := by
      have hmap : (p.roots.map fun a =>
          rectIntegral (fun s => Complex.exp s / (Complex.exp s - a)) x₀ x₁ θm θp) =
          p.roots.map (fun _ => (0 : ℂ)) :=
        Multiset.map_congr rfl (fun a ha => rectIntegral_exp_div_sub_of_ne (hne_p_rect a ha))
      rw [hmap, Multiset.map_const', Multiset.sum_replicate, smul_zero]
    rw [hp_zero, sub_zero]
    have him_msum : ∀ (m : Multiset ℂ), (m.sum).im = (m.map Complex.im).sum := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
    rw [him_msum, Multiset.map_map]
    have hterm_im : ∀ w ∈ p.derivative.roots,
        (Complex.im ∘ fun w => rectIntegral (fun s => Complex.exp s / (Complex.exp s - w)) x₀ x₁ θm θp) w =
        if w ∈ OMA.S_mo_473372.sector n θm θp then 2 * Real.pi else 0 := by
      intro w hw
      simp only [Function.comp_def]
      by_cases hsec : w ∈ OMA.S_mo_473372.sector n θm θp
      · rw [if_pos hsec]
        obtain ⟨s₀, hre0, hre1, him0, him1, hexp_s₀⟩ :=
          hS_interior w (Multiset.mem_filter.mpr ⟨hw, hsec⟩)
        rw [← hexp_s₀]
        exact rectIntegral_exp_div_sub_im_of_mem hx₀_lt_x₁ hθ hθ2_lt hre0 hre1 him0 him1
      · rw [if_neg hsec]
        rw [rectIntegral_exp_div_sub_of_ne (hnotS_disjoint w hw hsec), Complex.zero_im]
    rw [Multiset.map_congr rfl hterm_im]
    have hsum_ite : ∀ (m : Multiset ℂ) (P : ℂ → Prop) [DecidablePred P] (c : ℝ),
        (m.map fun w => if P w then c else 0).sum = ((m.filter P).card : ℝ) * c := by
      intro m P _ c
      induction m using Multiset.induction_on with
      | empty => simp
      | cons w s ih =>
        by_cases hw : P w
        · simp [Multiset.filter_cons_of_pos, hw, ih, add_mul]; ring
        · simp [Multiset.filter_cons_of_neg, hw, ih]
    exact hsum_ite p.derivative.roots (· ∈ OMA.S_mo_473372.sector n θm θp) (2 * Real.pi)
  obtain ⟨α_BL, hBL1, hBL2, hBL_eq⟩ := canonical_neg_angle (hno_edge_re x₀ ⟨le_rfl, hx₀_lt_x₁.le⟩).1
  obtain ⟨α_BR, hBR1, hBR2, hBR_eq⟩ := canonical_neg_angle (hno_edge_re x₁ ⟨hx₀_lt_x₁.le, le_rfl⟩).1
  obtain ⟨α_TL, hTL1, hTL2, hTL_eq⟩ := canonical_neg_angle (hno_edge_re x₀ ⟨le_rfl, hx₀_lt_x₁.le⟩).2
  obtain ⟨α_TR, hTR1, hTR2, hTR_eq⟩ := canonical_neg_angle (hno_edge_re x₁ ⟨hx₀_lt_x₁.le, le_rfl⟩).2
  have hF_diff : ∀ s : ℂ, s.re < 0 → HasDerivAt (F_fun p) (deriv (F_fun p) s) s := by
    intro s hs
    have hp_ne : p.eval (Complex.exp s) ≠ 0 :=
      eval_ne_zero_of_norm_lt_one hp0 hroots (by rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hs)
    have hda := hasDerivAt_F_fun hp_ne
    rw [hda.deriv]
    exact hda
  have hF_deriv_cont : ContinuousOn (deriv (F_fun p)) {s : ℂ | s.re < 0} := by
    have hopen : IsOpen {s : ℂ | s.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    have hdiff_on : DifferentiableOn ℂ (F_fun p) {s : ℂ | s.re < 0} :=
      fun s hs => (hF_diff s hs).differentiableAt.differentiableWithinAt
    exact (hdiff_on.deriv hopen).continuousOn
  have hF_ne_of_bdry : ∀ s : ℂ,
      ((s.re ∈ Icc x₀ x₁ ∧ (s.im = θm ∨ s.im = θp)) ∨
       ((s.re = x₀ ∨ s.re = x₁) ∧ s.im ∈ Icc θm θp)) →
      F_fun p s ≠ 0 := by
    intro s hs
    have hre_in : s.re ∈ Icc x₀ x₁ := by
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · rcases h1 with h1 | h1
        · rw [h1]; exact ⟨le_rfl, hx₀_lt_x₁.le⟩
        · rw [h1]; exact ⟨hx₀_lt_x₁.le, le_rfl⟩
    have hp_ne : p.eval (Complex.exp s) ≠ 0 :=
      eval_ne_zero_of_norm_lt_one hp0 hroots
        (by rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr (lt_of_le_of_lt hre_in.2 hx₁_neg))
    have hpd_ne := hpd_ne_bdry s hs
    unfold F_fun
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero s)) (div_ne_zero hpd_ne hp_ne)
  have hhoriz : ∀ (y : ℝ) (αl αr : ℝ), (y = θm ∨ y = θp) →
      (∀ x ∈ Icc x₀ x₁, (F_fun p ((x : ℂ) + (y : ℂ) * I)).re < 0) →
      Real.pi / 2 < αl → αl < 3 * Real.pi / 2 →
      F_fun p ((x₀ : ℂ) + (y : ℂ) * I) = (‖F_fun p ((x₀ : ℂ) + (y : ℂ) * I)‖ : ℂ) * Complex.exp ((αl : ℂ) * I) →
      Real.pi / 2 < αr → αr < 3 * Real.pi / 2 →
      F_fun p ((x₁ : ℂ) + (y : ℂ) * I) = (‖F_fun p ((x₁ : ℂ) + (y : ℂ) * I)‖ : ℂ) * Complex.exp ((αr : ℂ) * I) →
      (∫ x : ℝ in x₀..x₁, deriv (F_fun p) ((x : ℂ) + (y : ℂ) * I) / F_fun p ((x : ℂ) + (y : ℂ) * I)).im =
        αr - αl := by
    intro y αl αr hy hre hαl1 hαl2 hinit hαr1 hαr2 hend
    let γ : ℝ → ℂ := fun x => F_fun p ((x : ℂ) + (y : ℂ) * I)
    let γ' : ℝ → ℂ := fun x => deriv (F_fun p) ((x : ℂ) + (y : ℂ) * I)
    let U : Set ℝ := {x : ℝ | x < 0 ∧ γ x ≠ 0}
    have hd_neg : ∀ x : ℝ, x < 0 → HasDerivAt γ (γ' x) x := by
      intro x hx
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
      have h2 := hasDerivAt_comp_real h1 (hF_diff ((x : ℂ) + (y : ℂ) * I) (by simpa using hx))
      simpa [γ, γ'] using h2
    have hγ_cont_neg : ContinuousOn γ {x : ℝ | x < 0} :=
      fun x hx => (hd_neg x hx).continuousAt.continuousWithinAt
    have hU_open : IsOpen U := by
      have h1 : IsOpen {x : ℝ | x < 0} := isOpen_Iio
      have h2 : IsOpen ({x : ℝ | x < 0} ∩ γ ⁻¹' {0}ᶜ) :=
        hγ_cont_neg.isOpen_inter_preimage h1 isOpen_ne
      have hU_eq : U = {x : ℝ | x < 0} ∩ γ ⁻¹' {0}ᶜ := by ext x; simp [U]
      rw [hU_eq]
      exact h2
    have hsub : Icc x₀ x₁ ⊆ U := fun x hx =>
      ⟨lt_of_le_of_lt hx.2 hx₁_neg, hF_ne_of_bdry _ (Or.inl ⟨by simpa using hx, by simpa using hy⟩)⟩
    have hc : ContinuousOn γ' U := by
      have hmaps : Set.MapsTo (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) U {s : ℂ | s.re < 0} :=
        fun t ht => by simpa using ht.1
      exact hF_deriv_cont.comp (by fun_prop) hmaps
    exact argDelta_of_re_neg hx₀_lt_x₁.le hU_open hsub (fun x hx => hx.2) (fun x hx => hd_neg x hx.1)
      hc hre hαl1 hαl2 hinit hαr1 hαr2 hend
  have hΔ_bot : (∫ x : ℝ in x₀..x₁, deriv (F_fun p) ((x : ℂ) + (θm : ℂ) * I) /
      F_fun p ((x : ℂ) + (θm : ℂ) * I)).im = α_BR - α_BL :=
    hhoriz θm α_BL α_BR (Or.inl rfl) (fun x hx => (hno_edge_re x hx).1)
      hBL1 hBL2 hBL_eq hBR1 hBR2 hBR_eq
  have hΔ_top : (∫ x : ℝ in x₀..x₁, deriv (F_fun p) ((x : ℂ) + (θp : ℂ) * I) /
      F_fun p ((x : ℂ) + (θp : ℂ) * I)).im = α_TR - α_TL :=
    hhoriz θp α_TL α_TR (Or.inr rfl) (fun x hx => (hno_edge_re x hx).2)
      hTL1 hTL2 hTL_eq hTR1 hTR2 hTR_eq
  have hΔ_right : (I • ∫ y : ℝ in θm..θp, deriv (F_fun p) ((x₁ : ℂ) + (y : ℂ) * I) /
      F_fun p ((x₁ : ℂ) + (y : ℂ) * I)).im = α_TR + 2 * Real.pi - α_BR := by
    let γ : ℝ → ℂ := fun y => F_fun p ((x₁ : ℂ) + (y : ℂ) * I)
    let γ' : ℝ → ℂ := fun y => I * deriv (F_fun p) ((x₁ : ℂ) + (y : ℂ) * I)
    let U : Set ℝ := {y : ℝ | γ y ≠ 0}
    have hγ_deriv : ∀ y : ℝ, HasDerivAt γ (γ' y) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ => (x₁ : ℂ) + (t : ℂ) * I) I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x₁ : ℂ)
      exact hasDerivAt_comp_real h1 (hF_diff ((x₁ : ℂ) + (y : ℂ) * I) (by simpa using hx₁_neg))
    have hU_open : IsOpen U := isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun y => (hγ_deriv y).continuousAt)
    have hsub : Icc θm θp ⊆ U := fun y hy =>
      hF_ne_of_bdry _ (Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)
    have hc : ContinuousOn γ' U := by
      have hmaps : Set.MapsTo (fun t : ℝ => (x₁ : ℂ) + (t : ℂ) * I) U {s : ℂ | s.re < 0} :=
        fun t _ => by simpa using hx₁_neg
      exact continuousOn_const.mul (hF_deriv_cont.comp (by fun_prop) hmaps)
    have hout := houter r₁ (le_trans (le_max_right r₀ r_bd) hr₁_gt.le) hr₁_lt
    have hΔ := argDelta_right_edge hδ_pos hδ_gap hU_open hsub (fun y hy => hy)
      (fun y _ => hγ_deriv y) hc hBR1 hBR2 hBR_eq hTR1 hTR2 hTR_eq
      hout.1 hout.2.1 hout.2.2 (hno_edge_re x₁ ⟨hx₀_lt_x₁.le, le_rfl⟩).2
    have hmul_I : (I • ∫ y : ℝ in θm..θp, deriv (F_fun p) ((x₁ : ℂ) + (y : ℂ) * I) /
        F_fun p ((x₁ : ℂ) + (y : ℂ) * I)) = ∫ y : ℝ in θm..θp, γ' y / γ y := by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      congr 1; ext y; simp [γ, γ', mul_div_assoc]
    rw [hmul_I]
    exact hΔ
  have hΔ_left : α_TL - α_BL ≤ (I • ∫ y : ℝ in θm..θp, deriv (F_fun p) ((x₀ : ℂ) + (y : ℂ) * I) /
      F_fun p ((x₀ : ℂ) + (y : ℂ) * I)).im := by
    let γ : ℝ → ℂ := fun y => F_fun p ((x₀ : ℂ) + (y : ℂ) * I)
    let γ' : ℝ → ℂ := fun y => I * deriv (F_fun p) ((x₀ : ℂ) + (y : ℂ) * I)
    let U : Set ℝ := {y : ℝ | γ y ≠ 0}
    have hγ_deriv : ∀ y : ℝ, HasDerivAt γ (γ' y) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ => (x₀ : ℂ) + (t : ℂ) * I) I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x₀ : ℂ)
      exact hasDerivAt_comp_real h1 (hF_diff ((x₀ : ℂ) + (y : ℂ) * I) (by simpa using hx₀_neg))
    have hU_open : IsOpen U := isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun y => (hγ_deriv y).continuousAt)
    have hsub : Icc θm θp ⊆ U := fun y hy =>
      hF_ne_of_bdry _ (Or.inr ⟨Or.inl (by simp), by simpa using hy⟩)
    have hc : ContinuousOn γ' U := by
      have hmaps : Set.MapsTo (fun t : ℝ => (x₀ : ℂ) + (t : ℂ) * I) U {s : ℂ | s.re < 0} :=
        fun t _ => by simpa using hx₀_neg
      exact continuousOn_const.mul (hF_deriv_cont.comp (by fun_prop) hmaps)
    have hup : ∀ y ∈ Icc θm θp, 0 ≤ (γ y).re → 0 < (γ' y).im := by
      intro y _ hre_nn
      have hda_im : HasDerivAt (fun t : ℝ => (γ t).im) ((γ' y).im) y :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hγ_deriv y)
      rw [← hda_im.deriv]
      exact deriv_im_F_pos hdeg hn2 hroots (by rw [Real.exp_log hr₀_pos]; linarith) hx₀_neg hre_nn
    have hΔ := argDelta_left_edge hθ.le hU_open hsub (fun y hy => hy)
      (fun y _ => hγ_deriv y) hc hBL1 hBL_eq hTL2 hTL_eq hup
    have hmul_I : (I • ∫ y : ℝ in θm..θp, deriv (F_fun p) ((x₀ : ℂ) + (y : ℂ) * I) /
        F_fun p ((x₀ : ℂ) + (y : ℂ) * I)) = ∫ y : ℝ in θm..θp, γ' y / γ y := by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      congr 1; ext y; simp [γ, γ', mul_div_assoc]
    rw [hmul_I]
    exact hΔ
  have hrect_im : (rectIntegral (fun s => deriv (F_fun p) s / F_fun p s) x₀ x₁ θm θp).im ≤
      2 * Real.pi := by
    unfold rectIntegral
    simp only [sub_im, add_im]
    linarith
  rw [hrect_eq_card] at hrect_im
  have hcard_le : (S_sec.card : ℝ) ≤ 1 := by
    nlinarith [Real.pi_pos]
  exact_mod_cast hcard_le

end OMA.MO473372

theorem OMA.solution : type_of% @OMA.S_mo_473372.main :=
  OMA.MO473372.main_proof
