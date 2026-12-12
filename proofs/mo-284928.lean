import OMAStatements.S_mo_284928

open OMA.S_mo_284928
open Set

namespace OMA.P_mo_284928

lemma sqrt_gap {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt |u - v| := by
  have aux : ∀ x y : ℝ, 0 ≤ y → y ≤ x → Real.sqrt x - Real.sqrt y ≤ Real.sqrt (x-y) := by
    intro x y hy hyx
    have hx := Real.sq_sqrt (hy.trans hyx)
    have hy' := Real.sq_sqrt hy
    have hxy := Real.sq_sqrt (sub_nonneg.mpr hyx)
    have hm := Real.sqrt_le_sqrt hyx
    have hn := Real.sqrt_nonneg (x-y)
    have hp := mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr hm)
    by_contra! h
    have := mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt x - Real.sqrt y + Real.sqrt (x-y) by linarith)
    nlinarith
  rw [abs_le]
  constructor
  · rcases le_total u v with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      linarith [aux v u hu h]
    · linarith [Real.sqrt_le_sqrt h, Real.sqrt_nonneg |u-v|]
  · rcases le_total v u with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact aux u v hv h
    · linarith [Real.sqrt_le_sqrt h, Real.sqrt_nonneg |u-v|]

lemma small_power {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/4 ∧ C * h ^ q < 1 := by
  let r : ℝ := 1 / (C+1)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨min (1/4) (r ^ q⁻¹), lt_min (by norm_num) (by positivity), min_le_left .., ?_⟩
  have h := Real.rpow_le_rpow (show 0 ≤ min (1/4) (r ^ q⁻¹) by positivity)
    (min_le_right (1/4) (r ^ q⁻¹)) hq.le
  rw [Real.rpow_inv_rpow hr.le hq.ne'] at h
  calc
    _ ≤ C * r := mul_le_mul_of_nonneg_left h hC
    _ < 1 := by dsimp [r]; rw [mul_one_div, div_lt_one (by positivity)]; linarith

end OMA.P_mo_284928

open OMA.P_mo_284928

theorem OMA.solution : type_of% @OMA.S_mo_284928.main := by
  intro a ha hb
  let b : ℝ → ℝ := fun t => 1 + Real.sqrt (max (t-1) 0)
  let f : ℝ → ℝ := fun y => Real.sqrt (min |y-1| 1)
  refine ⟨b, f, ?_⟩
  intro g hg ⟨K,hK,hgK⟩ hg0 x A B Y
  have xc : Continuous x := by
    dsimp [x,b]
    fun_prop
  have xH : Holder a (Icc 0 3) x := by
    refine ⟨2+K, by positivity, ?_⟩
    intro s hs t ht
    have hm := abs_max_sub_max_le_abs (t-1) (s-1) (0:ℝ)
    rw [show t-1-(s-1) = t-s by ring] at hm
    have h := (sqrt_gap (le_max_right (t-1) 0) (le_max_right (s-1) 0)).trans
      (Real.sqrt_le_sqrt hm)
    have hsqrt : Real.sqrt |t-s| ≤ 2 * |t-s| ^ a := by
      by_cases hd : |t-s| ≤ 1
      · have hh := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (t-s)) hd (by linarith : 0 ≤ a) hb.le
        rw [← Real.sqrt_eq_rpow] at hh
        linarith [Real.rpow_nonneg (abs_nonneg (t-s)) a]
      · have h3 : |t-s| ≤ 3 := abs_le.mpr ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
        have hh := Real.sq_sqrt (abs_nonneg (t-s))
        have h1 : 1 ≤ |t-s| ^ a := by
          simpa using Real.rpow_le_rpow (show (0:ℝ) ≤ 1 by norm_num) (le_of_lt (lt_of_not_ge hd)) (by linarith : 0 ≤ a)
        nlinarith [Real.sqrt_nonneg |t-s|]
    have he : x t - x s = (Real.sqrt (max (t-1) 0) - Real.sqrt (max (s-1) 0)) + (g t-g s) := by
      dsimp [x,b]; ring
    rw [he]
    exact (abs_add_le ..).trans (by linarith [h.trans hsqrt, hgK s hs t ht])
  have flat (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x t = 1 := by
    simp [x, b, hg0 t ⟨ht.1, by linarith [ht.2]⟩, max_eq_right (sub_nonpos.mpr ht.2)]
  have integral_flat (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : B t = t := by
    dsimp [B]
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) ?_, intervalIntegral.integral_const]
    · simp
    · rw [uIcc_of_le ht.1]
      exact fun z hz => flat z ⟨hz.1, hz.2.trans ht.2⟩
  have unit : (1:ℝ) ∈ Icc 0 1 := by norm_num
  have unit' : (1:ℝ) ∈ Icc 0 3 := by norm_num
  have yunit : Y 1 = 0 := by simp [Y, integral_flat 1 unit, f]
  have left (h : ℝ) (hh : 0 < h) (h4 : h ≤ 1/4) :
      let s := 1-h^2
      s ∈ Icc 0 3 ∧ x s = 1 ∧ Y s = h := by
    dsimp
    have hsq : h^2 ≤ 1 := by nlinarith [mul_nonneg hh.le (show 0 ≤ 1-h by linarith)]
    have hs : 1-h^2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by nlinarith⟩
    refine ⟨⟨hs.1, hs.2.trans (by norm_num)⟩, flat _ hs, ?_⟩
    dsimp [Y]
    rw [integral_flat _ hs]
    simp [f, show 1-h^2-1 = -(h^2) by ring, abs_of_nonneg (sq_nonneg h),
      min_eq_left hsq, Real.sqrt_sq hh.le]
  refine ⟨⟨xc.continuousOn, xH, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro s u t
    dsimp [A]; ring
  · rcases xH with ⟨L,hL,hxL⟩
    refine ⟨L^2/2, by positivity, ?_⟩
    intro s hs t ht
    have h := hxL s hs t ht
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [mul_pow, sq_abs, ← Real.rpow_mul_natCast (abs_nonneg (t-s)) a 2] at hsq
    dsimp [A]
    rw [abs_of_nonneg (by positivity)]
    change (x t - x s)^2 ≤ L^2 * |t-s| ^ (a*2) at hsq
    rw [mul_comm a 2] at hsq
    linarith
  · intro β hβ hβ'
    refine ⟨1, zero_le_one, ?_⟩
    intro s _ t _
    rw [one_mul]
    by_cases hd : |t-s| ≤ 1
    · refine (sqrt_gap (le_min (abs_nonneg _) zero_le_one) (le_min (abs_nonneg _) zero_le_one)).trans ?_
      have hm := abs_min_sub_min_le_max |t-1| (1:ℝ) |s-1| 1
      simp only [sub_self, abs_zero, max_eq_left (abs_nonneg (|t-1| - |s-1|))] at hm
      have hh : |(|t-1| - |s-1|)| ≤ |t-s| := by
        simpa only [show t-1-(s-1) = t-s by ring] using abs_abs_sub_abs_le_abs_sub (t-1) (s-1)
      exact (Real.sqrt_le_sqrt (hm.trans hh)).trans (by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hd hβ.le hβ'.le)
    · have hf (y : ℝ) : 0 ≤ f y ∧ f y ≤ 1 :=
        ⟨Real.sqrt_nonneg _, by simpa [f] using Real.sqrt_le_sqrt (min_le_right |y-1| (1:ℝ))⟩
      have h1 : 1 ≤ |t-s| ^ β := by
        simpa using Real.rpow_le_rpow (show (0:ℝ) ≤ 1 by norm_num) (le_of_lt (lt_of_not_ge hd)) hβ.le
      exact (abs_le.mpr ⟨by linarith [(hf t).1, (hf s).2], by linarith [(hf s).1, (hf t).2]⟩).trans h1
  · rintro ⟨D, _, C, hC, hc⟩
    obtain ⟨h,hh,h4,hsmall⟩ := small_power (show 0 < 4*a-1 by linarith) hC
    obtain ⟨hs,hxs,hys⟩ := left h hh h4
    have hsq : 0 < h^2 := by positivity
    have H := hc (1-h^2) hs 1 unit' (by linarith)
    rw [hxs, flat 1 unit, yunit, hys] at H
    simp only [sub_self, mul_zero, sub_zero, zero_sub, abs_neg, abs_of_pos hh] at H
    rw [show 1-(1-h^2) = h^2 by ring, ← Real.rpow_natCast_mul hh.le 2 (2*a)] at H
    change h ≤ C * h ^ ((2:ℝ)*(2*a)) at H
    rw [show (2:ℝ)*(2*a) = 1+(4*a-1) by ring, Real.rpow_add hh, Real.rpow_one] at H
    exact (not_le_of_gt (mul_lt_of_lt_one_right hh hsmall)) (by simpa [mul_comm, mul_left_comm] using H)
  · rintro ⟨D,I,_,p,C,hp,hC,hE⟩
    obtain ⟨h,hh,h4,hsmall⟩ := small_power (show 0 < 2*p-2 by linarith)
      (show 0 ≤ 15*C*(5:ℝ)^p by positivity)
    let s : ℝ := 1-h^2
    obtain ⟨hs,hxs,hys⟩ : s ∈ Icc 0 3 ∧ x s = 1 ∧ Y s = h := left h hh h4
    have hsq : 0 < h^2 := by positivity
    have hs1 : s < 1 := by dsimp [s]; linarith
    let M : ℝ := C * (5*h^2)^p
    have err (u v : ℝ) (hu : u ∈ Icc 0 3) (hv : v ∈ Icc 0 3)
        (huv : u < v) (hd : v-u ≤ 5*h^2) :
        |I v-I u-Y u*(x v-x u)-D u*A u v| ≤ M :=
      (hE u hu v hv huv).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr huv.le) hd (by linarith)) hC)
    have head := err s 1 hs unit' hs1 (by dsimp [s]; linarith)
    simp [A, flat 1 unit, hxs] at head
    have pair (k : ℝ) (hk : 0 < k) (hk2 : k ≤ 2) :
        |k*h^2 + (D s-D 1)*(k*h)^2/2| ≤ 3*M := by
      let t : ℝ := 1+(k*h)^2
      have kh : 0 < k*h := mul_pos hk hh
      have kh2 : k*h ≤ 2*h := mul_le_mul_of_nonneg_right hk2 hh.le
      have ht1 : 1 < t := by dsimp [t]; nlinarith [sq_pos_of_pos kh]
      have ht2 : (k*h)^2 ≤ 4*h^2 := by
        simpa only [mul_pow, show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ kh.le kh2 2
      have ht : t ∈ Icc (0:ℝ) 2 :=
        ⟨by linarith, by dsimp [t]; nlinarith [mul_nonneg hh.le (show 0 ≤ 1/4-h by linarith)]⟩
      have ht' : t ∈ Icc (0:ℝ) 3 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      have xt : x t = 1+k*h := by
        simp [x,b,hg0 t ht, show t-1 = (k*h)^2 by dsimp [t]; ring,
          max_eq_left (sq_nonneg (k*h)), Real.sqrt_sq kh.le]
      have e1 := err s t hs ht' (hs1.trans ht1) (by dsimp [t,s]; linarith)
      have e2 := err 1 t unit' ht' ht1 (by dsimp [t]; linarith)
      simp only [A, xt, hxs, hys, flat 1 unit, yunit, zero_mul, sub_zero, add_sub_cancel_left] at e1 e2
      rw [abs_le]
      obtain ⟨e1l,e1u⟩ := abs_le.mp e1
      obtain ⟨e2l,e2u⟩ := abs_le.mp e2
      obtain ⟨hl,hu⟩ := abs_le.mp head
      constructor <;> linarith
    have P := (abs_le.mp (pair 1 (by norm_num) (by norm_num))).2
    have Q := (abs_le.mp (pair 2 (by norm_num) (by norm_num))).1
    have H : 2*h^2 ≤ 15*M := by linarith
    have HM : 15*M = h^2 * ((15*C*(5:ℝ)^p) * h^(2*p-2)) := by
      dsimp [M]
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) hsq.le,
        ← Real.rpow_natCast_mul hh.le 2 p]
      change _ * (C * (5^p * h^((2:ℝ)*p))) = _
      rw [show (2:ℝ)*p = 2+(2*p-2) by ring, Real.rpow_add hh,
        show h ^ (2:ℝ) = h^2 by exact Real.rpow_natCast h 2]
      ring
    rw [HM] at H
    linarith [mul_lt_of_lt_one_right hsq hsmall]
