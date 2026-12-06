import OMAReductions.R_mo_107534_R2

open Finset MeasureTheory intervalIntegral

namespace PowerSumHOne

private noncomputable def gap (m t : ℝ) : ℝ := Real.log m - Real.log t

-- The polynomial combines the zeroth, first, and second log-gap moments.
private noncomputable def poly (x g : ℝ) : ℝ := (x+1)^2*g^2 - 4*(x+1)*g + 2

private noncomputable def curve (x g : ℝ) : ℝ :=
  -x*(1-x)*(x+1)^2*g^2 + (x+1)*(2+2*x-8*x^2)*g + 12*x^2+6*x-2

private noncomputable def budget (x g : ℝ) : ℝ := 8*(x+1)*(1-x)*g + 16*x

private noncomputable def integrand (x m t : ℝ) : ℝ := t^x * poly x (gap m t)

private noncomputable def first (x m t : ℝ) : ℝ :=
  t^(x-1) * (x * poly x (gap m t) - (2*(x+1)^2*gap m t - 4*(x+1)))

private noncomputable def second (x m t : ℝ) : ℝ := t^(x-1) / t * curve x (gap m t)

private lemma gap_deriv {m t : ℝ} (ht : 0 < t) :
    HasDerivAt (gap m) (-t⁻¹) t :=
  (Real.hasDerivAt_log ht.ne').const_sub (Real.log m)

private lemma poly_deriv (x m : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => poly x (gap m u))
      (-(2*(x+1)^2*gap m t - 4*(x+1))*t⁻¹) t := by
  have hg := gap_deriv (m := m) ht
  refine ((((hg.pow 2).const_mul ((x+1)^2)).fun_sub
    (hg.const_mul (4*(x+1)))).add_const 2).congr_deriv ?_
  ring

private lemma integrand_deriv (x m : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (integrand x m) (first x m t) t := by
  refine ((Real.hasDerivAt_rpow_const (p := x) (Or.inl ht.ne')).fun_mul
    (poly_deriv x m ht)).congr_deriv ?_
  unfold first
  rw [Real.rpow_sub ht x 1, Real.rpow_one]
  simp only [div_eq_mul_inv]
  ring

private lemma first_deriv (x m : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (first x m) (second x m t) t := by
  have hg := gap_deriv (m := m) ht
  have hp := ((poly_deriv x m ht).const_mul x).fun_sub
    ((hg.const_mul (2*(x+1)^2)).sub_const (4*(x+1)))
  refine ((Real.hasDerivAt_rpow_const (p := x-1) (Or.inl ht.ne')).fun_mul hp).congr_deriv ?_
  unfold second curve poly
  rw [Real.rpow_sub ht (x-1) 1, Real.rpow_one]
  simp only [div_eq_mul_inv]
  ring

private lemma primitive_deriv (x m : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => u^(x+1)*((x+1)*(gap m u)^2 - 2*gap m u))
      (integrand x m t) t := by
  have hg := gap_deriv (m := m) ht
  refine ((Real.hasDerivAt_rpow_const (p := x+1) (Or.inl ht.ne')).fun_mul
    (((hg.pow 2).const_mul (x+1)).fun_sub (hg.const_mul 2))).congr_deriv ?_
  rw [show x+1-1 = x by ring, Real.rpow_add ht x 1, Real.rpow_one]
  field_simp
  unfold integrand poly
  simp only [Pi.pow_apply]
  ring

-- Bound the curvature by a linear budget, with a stricter bound for small gaps.
private lemma curve_bounds {x g : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hg : 0 ≤ g) :
    0 ≤ budget x g ∧ curve x g ≤ budget x g ∧
      (g ≤ 3/2 → 0 ≤ budget x g - (22/3)*g ∧ curve x g ≤ budget x g - (22/3)*g) := by
  have hr : 0 ≤ 1-x := sub_nonneg.mpr hx'
  refine ⟨by unfold budget; positivity, ?_, ?_⟩
  · apply sub_nonneg.mp
    have hxr : x*(1-x) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith : 1-x ≤ 1) hx).trans (by simpa using hx')
    have hrem : 0 ≤ 1-x*(1-x) := sub_nonneg.mpr hxr
    calc
      0 ≤ x*(1-x)*(x+1)^2*g^2 + (8*x*(1-x*(1-x)) + 6*(1-x)^2)*g
          + 2*(1-x) + 12*x*(1-x) := by positivity
      _ = budget x g - curve x g := by unfold budget curve; ring
  · intro hg'
    have htwo : 0 ≤ 2-g := by linarith
    have hsmall : 0 ≤ 2-(4/3)*g := by linarith
    have hA : 0 ≤ 3-2*g := by linarith
    have hB : 0 ≤ 4-2*g := by linarith
    have hC : 0 ≤ 8-(x+3)*g := by
      have h := mul_le_mul_of_nonneg_right (show x+3 ≤ 4 by linarith) hg
      linarith
    have hP : 0 ≤ (x+1)^2*g^2 - (8*x+6)*g + 12 := by
      calc
        0 ≤ (3-2*g)*(4-2*g) + (1-x)*g*(8-(x+3)*g) := by positivity
        _ = _ := by ring
    constructor
    · calc
        0 ≤ (2/3)*g + 8*x*(1-x)*g + 8*x*(2-g) := by positivity
        _ = _ := by unfold budget; ring
    · apply sub_nonneg.mp
      calc
        0 ≤ x*((2/3)*g) + (1-x)*(2-(4/3)*g) +
            x*(1-x)*((x+1)^2*g^2 - (8*x+6)*g + 12) := by positivity
        _ = _ := by unfold budget curve; ring

-- Unit cell error from differentiating the expression K f' - K' f.
private lemma cell_error_le (f d e : ℝ → ℝ) (a : ℝ)
    (hf : ∀ t ∈ Set.Icc a (a+1), HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Set.Icc a (a+1), HasDerivAt d (e t) t)
    (he : ContinuousOn e (Set.Icc a (a+1))) :
    (f a + f (a+1))/2 - (∫ t in a..(a+1), f t) ≤
      (∫ t in a..(a+1), max (e t) 0)/8 := by
  let K (t : ℝ) := (t-a)*(1-(t-a))
  let L (t : ℝ) := 1 - 2*(t-a)
  have hab : a ≤ a+1 := by linarith
  have hK : Continuous K := by unfold K; fun_prop
  have hK' (t : ℝ) : HasDerivAt K (L t) t := by
    have h := (hasDerivAt_id t).sub_const a
    refine (h.fun_mul (h.const_sub 1)).congr_deriv ?_
    simp only [L, id_eq]
    ring
  have hL' (t : ℝ) : HasDerivAt L (-2) t := by
    simpa [L] using (((hasDerivAt_id t).sub_const a).const_mul (2:ℝ)).const_sub 1
  have hF : IntervalIntegrable f volume a (a+1) :=
    (show ContinuousOn f (Set.Icc a (a+1)) from fun t ht =>
      (hf t ht).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc hab
  have hKe : IntervalIntegrable (fun t => K t * e t) volume a (a+1) :=
    (hK.continuousOn.mul he).intervalIntegrable_of_Icc hab
  have hmax : IntervalIntegrable (fun t => max (e t) 0) volume a (a+1) :=
    (he.sup' continuousOn_const).intervalIntegrable_of_Icc hab
  have hFTC := integral_eq_sub_of_hasDerivAt
    (f := fun t => K t * d t - L t * f t)
    (f' := fun t => K t * e t + 2 * f t)
    (by
      rw [Set.uIcc_of_le hab]
      intro t ht
      refine (((hK' t).fun_mul (hd t ht)).fun_sub
        ((hL' t).fun_mul (hf t ht))).congr_deriv ?_
      ring)
    (hKe.add (hF.const_mul 2))
  rw [integral_add hKe (hF.const_mul 2), intervalIntegral.integral_const_mul] at hFTC
  have hends : K (a+1) * d (a+1) - L (a+1) * f (a+1) - (K a * d a - L a * f a) =
      f a + f (a+1) := by
    simp only [K, L, sub_self, show a+1-a = 1 by ring]
    ring
  rw [hends] at hFTC
  have hbound : (∫ t in a..(a+1), K t * e t) ≤
      1/4 * (∫ t in a..(a+1), max (e t) 0) := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on hab hKe (hmax.const_mul _)
    intro t ht
    have ht1 : 0 ≤ t-a := sub_nonneg.mpr ht.1
    have ht2 : 0 ≤ 1-(t-a) := by have := ht.2; linarith
    have h0 : 0 ≤ K t := mul_nonneg ht1 ht2
    have h1 : K t ≤ 1/4 := by
      dsimp only [K]
      nlinarith only [sq_nonneg (t-a-1/2)]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) h0).trans
      (mul_le_mul_of_nonneg_right h1 (le_max_right _ _))
  linarith only [hFTC, hbound]

private lemma grid_error_le (f d e : ℝ → ℝ) (n : ℕ)
    (hf : ∀ t ∈ Set.Icc 1 ((n:ℝ)+1), HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Set.Icc 1 ((n:ℝ)+1), HasDerivAt d (e t) t)
    (he : ContinuousOn e (Set.Icc 1 ((n:ℝ)+1))) :
    (∑ k ∈ Finset.Icc 1 n, f k) + (f ((n:ℝ)+1) - f 1)/2 -
      (∫ t in (1:ℝ)..((n:ℝ)+1), f t) ≤
        (∫ t in (1:ℝ)..((n:ℝ)+1), max (e t) 0)/8 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ] at hf hd he ⊢
    let a : ℝ := (n:ℝ)+1
    have ha : 1 ≤ a := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hab : a ≤ a+1 := by linarith
    have hLeft : Set.Icc 1 a ⊆ Set.Icc 1 (a+1) := Set.Icc_subset_Icc_right hab
    have hRight : Set.Icc a (a+1) ⊆ Set.Icc 1 (a+1) := Set.Icc_subset_Icc_left ha
    have hprev := ih (fun t ht => hf t (hLeft ht)) (fun t ht => hd t (hLeft ht))
      (he.mono hLeft)
    have hcell := cell_error_le f d e a (fun t ht => hf t (hRight ht))
      (fun t ht => hd t (hRight ht)) (he.mono hRight)
    have hF : ContinuousOn f (Set.Icc 1 (a+1)) :=
      fun t ht => (hf t ht).continuousAt.continuousWithinAt
    have hM : ContinuousOn (fun t => max (e t) 0) (Set.Icc 1 (a+1)) :=
      he.sup' continuousOn_const
    have hsumF := integral_add_adjacent_intervals (μ := volume)
      ((hF.mono hLeft).intervalIntegrable_of_Icc ha)
      ((hF.mono hRight).intervalIntegrable_of_Icc hab)
    have hsumM := integral_add_adjacent_intervals (μ := volume)
      ((hM.mono hLeft).intervalIntegrable_of_Icc ha)
      ((hM.mono hRight).intervalIntegrable_of_Icc hab)
    rw [Finset.sum_Icc_succ_top (by omega)]
    simp only [Nat.cast_succ]
    change (∑ k ∈ Finset.Icc 1 n, f k) + f a + (f (a+1) - f 1)/2 -
      (∫ t in (1:ℝ)..(a+1), f t) ≤ (∫ t in (1:ℝ)..(a+1), max (e t) 0)/8
    rw [← hsumF, ← hsumM]
    change (∑ k ∈ Finset.Icc 1 n, f k) + (f a - f 1)/2 -
      (∫ t in (1:ℝ)..a, f t) ≤ (∫ t in (1:ℝ)..a, max (e t) 0)/8 at hprev
    linarith only [hprev, hcell]


private noncomputable def envelope (x m c t : ℝ) : ℝ :=
  (budget x (gap m t) - c * gap m t) / t

private lemma second_le_envelope {x m t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ht : 1 ≤ t) (htm : t ≤ m) :
    max (second x m t) 0 ≤ envelope x m 0 t ∧
      (gap m t ≤ 3/2 → max (second x m t) 0 ≤ envelope x m (22/3) t) := by
  have ht0 : 0 < t := by linarith
  have hgap : 0 ≤ gap m t := sub_nonneg.mpr (Real.log_le_log ht0 htm)
  obtain ⟨hpos, hle, hsmall⟩ := curve_bounds hx hx' hgap
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos ht (sub_nonpos.mpr hx')
  have hbound (b : ℝ) (hb : 0 ≤ b) (hqb : curve x (gap m t) ≤ b) :
      max (second x m t) 0 ≤ b/t := by
    refine max_le ?_ (div_nonneg hb ht0.le)
    calc
      second x m t ≤ t^(x-1)/t*b := by
        unfold second
        exact mul_le_mul_of_nonneg_left hqb (by positivity)
      _ = t^(x-1)*b/t := by ring
      _ ≤ b/t := div_le_div_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow hb) ht0.le
  refine ⟨?_, ?_⟩
  · simpa only [envelope, zero_mul, sub_zero] using hbound _ hpos hle
  · intro hg
    exact hbound _ (hsmall hg).1 (hsmall hg).2

private lemma envelope_continuous (x m c : ℝ) :
    ContinuousOn (envelope x m c) (Set.Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  have htne := ht0.ne'
  exact (show ContinuousAt (envelope x m c) t by
    unfold envelope budget gap
    fun_prop (disch := assumption)).continuousWithinAt

private lemma envelope_integral (x m c : ℝ) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    (∫ t in l..r, envelope x m c t) =
      (8*(x+1)*(1-x)-c)/2 * ((gap m l)^2 - (gap m r)^2) +
        16*x*(gap m l-gap m r) := by
  let A := (8*(x+1)*(1-x)-c)/2
  have hcont : ContinuousOn (envelope x m c) (Set.Icc l r) :=
    (envelope_continuous x m c).mono (fun t ht => hl.trans_le ht.1)
  have h := integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -A*(gap m t)^2 - (16*x)*gap m t)
    (f' := envelope x m c)
    (by
      rw [Set.uIcc_of_le hlr]
      intro t ht
      have hg := gap_deriv (m := m) (hl.trans_le ht.1)
      refine (((hg.pow 2).const_mul (-A)).fun_sub (hg.const_mul (16*x))).congr_deriv ?_
      simp only [A, envelope, budget, div_eq_mul_inv]
      ring)
    (hcont.intervalIntegrable_of_Icc hlr)
  rw [h]
  dsimp only [A]
  ring

-- Keep the improvement over the last 3/2 units in log coordinates.
private lemma second_integral_le (x m : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hm : 1 ≤ m) (hlog : 3/2 ≤ Real.log m)
    (he : ContinuousOn (second x m) (Set.Icc 1 m)) :
    (∫ t in (1:ℝ)..m, max (second x m t) 0) ≤
      4*(x+1)*(1-x)*(Real.log m)^2 + 16*x*Real.log m - 33/4 := by
  let b := Real.exp (Real.log m - 3/2)
  have hm0 : 0 < m := by linarith
  have hb : 1 ≤ b := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (sub_nonneg.mpr hlog)
  have hbm : b ≤ m := by
    rw [← Real.exp_log hm0]
    exact Real.exp_le_exp.mpr (by linarith)
  have hgb : gap m b = 3/2 := by
    unfold gap b
    rw [Real.log_exp]
    ring
  have hgm : gap m m = 0 := sub_self _
  have hg1 : gap m 1 = Real.log m := by simp [gap]
  have hL : Set.Icc 1 b ⊆ Set.Icc 1 m := Set.Icc_subset_Icc_right hbm
  have hR : Set.Icc b m ⊆ Set.Icc 1 m := Set.Icc_subset_Icc_left hb
  have hmax : ContinuousOn (fun t => max (second x m t) 0) (Set.Icc 1 m) :=
    he.sup continuousOn_const
  have hIntL := (hmax.mono hL).intervalIntegrable_of_Icc (μ := volume) hb
  have hIntR := (hmax.mono hR).intervalIntegrable_of_Icc (μ := volume) hbm
  have hI (c : ℝ) : ContinuousOn (envelope x m c) (Set.Icc 1 m) :=
    (envelope_continuous x m c).mono (fun t ht => zero_lt_one.trans_le ht.1)
  have hLeft := integral_mono_on hb hIntL
    (((hI 0).mono hL).intervalIntegrable_of_Icc hb) (fun t ht =>
      (second_le_envelope hx hx' (hL ht).1 (hL ht).2).1)
  have hRight := integral_mono_on hbm hIntR
    (((hI (22/3)).mono hR).intervalIntegrable_of_Icc hbm) (fun t ht =>
      (second_le_envelope hx hx' (hR ht).1 ht.2).2 (by
        rw [← hgb]
        exact sub_le_sub_left (Real.log_le_log (by linarith) ht.1) _))
  rw [envelope_integral x m 0 zero_lt_one hb, hg1, hgb] at hLeft
  rw [envelope_integral x m (22/3) (by linarith) hbm, hgb, hgm] at hRight
  rw [← integral_add_adjacent_intervals hIntL hIntR]
  linarith only [hLeft, hRight]

-- The primitive accounts for the missing left endpoint. Only positive inputs
-- are needed for the derivative and quadrature estimates.
private lemma grid_poly_nonpos {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let m : ℝ := (n:ℝ)+1
    (∑ k ∈ Finset.Icc 1 n, integrand x m k) + m^x ≤ 0 := by
  let m : ℝ := (n:ℝ)+1
  change (∑ k ∈ Finset.Icc 1 n, integrand x m k) + m^x ≤ 0
  have hm5 : 5 ≤ m := by
    have h : (4:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    dsimp [m]
    linarith
  have hm : 1 ≤ m := by linarith
  have hlog : 3/2 ≤ Real.log m :=
    (show (3/2:ℝ) ≤ Real.log 5 by linarith only [Real.log_five_gt_d9]).trans
      (Real.log_le_log (by norm_num) hm5)
  have hF (t : ℝ) (ht : t ∈ Set.Icc 1 m) : HasDerivAt (integrand x m) (first x m t) t :=
    integrand_deriv x m (zero_lt_one.trans_le ht.1)
  have hD (t : ℝ) (ht : t ∈ Set.Icc 1 m) : HasDerivAt (first x m) (second x m t) t :=
    first_deriv x m (zero_lt_one.trans_le ht.1)
  have hE : ContinuousOn (second x m) (Set.Icc 1 m) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    have hpow : ContinuousAt (fun u : ℝ => u^(x-1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).continuousAt
    have hcurve : Continuous (curve x) := by unfold curve; fun_prop
    exact ((hpow.div continuousAt_id ht0.ne').mul
      (hcurve.continuousAt.comp (gap_deriv (m := m) ht0).continuousAt)).continuousWithinAt
  have hQ := grid_error_le (integrand x m) (first x m) (second x m) n hF hD hE
  change (∑ k ∈ Finset.Icc 1 n, integrand x m k) +
    (integrand x m m - integrand x m 1)/2 -
      (∫ t in (1:ℝ)..m, integrand x m t) ≤
        (∫ t in (1:ℝ)..m, max (second x m t) 0)/8 at hQ
  have hP : (∫ t in (1:ℝ)..m, integrand x m t) =
      -((x+1)*(Real.log m)^2 - 2*Real.log m) := by
    have hcont : ContinuousOn (integrand x m) (Set.Icc 1 m) :=
      fun t ht => (hF t ht).continuousAt.continuousWithinAt
    have h := integral_eq_sub_of_hasDerivAt
      (f' := integrand x m)
      (by rw [Set.uIcc_of_le hm]; exact fun _ ht => primitive_deriv x m (zero_lt_one.trans_le ht.1))
      (hcont.intervalIntegrable_of_Icc hm)
    rw [h]
    simp [gap]
  have hFm : integrand x m m = 2*m^x := by simp [integrand, poly, gap, mul_comm]
  have hF1 : integrand x m 1 = poly x (Real.log m) := by simp [integrand, gap]
  rw [hP, hFm, hF1] at hQ
  have hB := second_integral_le x m hx hx' hm hlog hE
  unfold poly at hQ
  nlinarith only [hQ, hB]

-- Complete the square after writing the total mass as S + 1/2.
private lemma moment_algebra {a S U V : ℝ} (ha : 0 < a) (hS : 0 ≤ S) (hV : 0 ≤ V)
    (h : a^2*V - 4*a*U + 2*S + 1 ≤ 0) :
    0 ≤ (1+2*S)*U^2 - S*(1+S)*V := by
  let T := S + 1/2
  have hT : 0 ≤ T := by dsimp [T]; linarith
  have hP : 0 ≤ 4*a*U - a^2*V - 2*T := by dsimp [T]; linarith only [h]
  have hSQ : 0 ≤ a^2 * (2*U^2 - T*V) := by
    calc
      0 ≤ 2*(a*U-T)^2 + T*(4*a*U-a^2*V-2*T) := by positivity
      _ = _ := by ring
  have hMain := nonneg_of_mul_nonneg_right hSQ (sq_pos_of_pos ha)
  calc
    0 ≤ T*(2*U^2-T*V) + V/4 := by positivity
    _ = _ := by unfold T; ring

end PowerSumHOne

open PowerSumHOne in
theorem OMA.solution : OMA.R_mo_107534_R2.H1 := by
  intro n hn x hx hx'
  let m : ℝ := (n:ℝ)+1
  let w (k : ℕ) := Real.exp (x*(Real.log k-Real.log m))
  let g (k : ℕ) := gap m k
  let S := ∑ k ∈ Finset.Icc 1 n, w k
  let U := ∑ k ∈ Finset.Icc 1 n, w k * g k
  let V := ∑ k ∈ Finset.Icc 1 n, w k * (g k)^2
  change 0 ≤ (1+2*S)*U^2 - S*(1+S)*V
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hV : 0 ≤ V := Finset.sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg (g k))
  apply moment_algebra (a := x+1) (by positivity) hS hV
  let c := Real.exp (-x * Real.log m)
  have hmul (t : ℝ) (ht : 0 < t) : c*t^x = Real.exp (x*(Real.log t-Real.log m)) := by
    rw [Real.rpow_def_of_pos ht, ← Real.exp_add]
    congr 1
    ring
  have hc : c*m^x = 1 := by rw [hmul m (by positivity), sub_self, mul_zero, Real.exp_zero]
  have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ c from (Real.exp_pos _).le)
    (grid_poly_nonpos hn hx hx')
  change c*((∑ k ∈ Finset.Icc 1 n, integrand x m k)+m^x) ≤ 0 at h
  rw [mul_add, hc, Finset.mul_sum] at h
  have heq : (∑ k ∈ Finset.Icc 1 n, c*integrand x m k) =
      (x+1)^2*V - 4*(x+1)*U + 2*S := by
    dsimp only [V, U, S]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    unfold integrand
    rw [← mul_assoc, hmul k hk0]
    dsimp only [poly, w, g]
    ring
  rwa [heq] at h
