import OMAStatements.S_mo_315834
import Mathlib

namespace OMA.MO315834P

open Real

noncomputable def sF (x : ℝ) : ℝ := x - Real.sin x

noncomputable def fF (x : ℝ) : ℝ := 1 - Real.cos x + sF x ^ 2 / (1 + sF x ^ 2)

noncomputable def f1 (x : ℝ) : ℝ :=
  Real.sin x + 2 * sF x * (1 - Real.cos x) / (1 + sF x ^ 2) ^ 2

noncomputable def f2 (x : ℝ) : ℝ :=
  Real.cos x + (2 * (1 - Real.cos x) ^ 2 + 2 * sF x * Real.sin x) / (1 + sF x ^ 2) ^ 2
    - 8 * sF x ^ 2 * (1 - Real.cos x) ^ 2 / (1 + sF x ^ 2) ^ 3

lemma hasDerivAt_sF (x : ℝ) : HasDerivAt sF (1 - Real.cos x) x :=
  (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)

lemma u_pos (x : ℝ) : 0 < 1 + sF x ^ 2 := by positivity

lemma hasDerivAt_sq (x : ℝ) :
    HasDerivAt (fun y => sF y ^ 2) (2 * sF x * (1 - Real.cos x)) x := by
  exact ((hasDerivAt_sF x).fun_pow 2).congr_deriv (by norm_num)

lemma hasDerivAt_u (x : ℝ) :
    HasDerivAt (fun y => 1 + sF y ^ 2) (2 * sF x * (1 - Real.cos x)) x := by
  simpa using (hasDerivAt_sq x).const_add 1

lemma hasDerivAt_fF (x : ℝ) : HasDerivAt fF (f1 x) x := by
  have hq := (hasDerivAt_sq x).fun_div (hasDerivAt_u x) (u_pos x).ne'
  have hc : HasDerivAt (fun y => 1 - Real.cos y) (Real.sin x) x := by
    simpa using (Real.hasDerivAt_cos x).const_sub 1
  have h := hc.fun_add hq
  have hu0 : (1 + sF x ^ 2) ≠ 0 := (u_pos x).ne'
  refine h.congr_deriv ?_
  unfold f1
  field_simp
  ring

lemma deriv_fF : deriv fF = f1 := funext fun x => (hasDerivAt_fF x).deriv

lemma hasDerivAt_f1 (x : ℝ) : HasDerivAt f1 (f2 x) x := by
  have hu2 : HasDerivAt (fun y => (1 + sF y ^ 2) ^ 2)
      (2 * (1 + sF x ^ 2) * (2 * sF x * (1 - Real.cos x))) x := by
    exact ((hasDerivAt_u x).fun_pow 2).congr_deriv (by norm_num)
  have hc : HasDerivAt (fun y => 1 - Real.cos y) (Real.sin x) x := by
    simpa using (Real.hasDerivAt_cos x).const_sub 1
  have hN : HasDerivAt (fun y => 2 * sF y * (1 - Real.cos y))
      (2 * (1 - Real.cos x) * (1 - Real.cos x) + 2 * sF x * Real.sin x) x := by
    exact ((hasDerivAt_sF x).const_mul 2).fun_mul hc
  have hu0 : (1 + sF x ^ 2) ≠ 0 := (u_pos x).ne'
  have hq := hN.fun_div hu2 (pow_ne_zero 2 hu0)
  have h := (Real.hasDerivAt_sin x).fun_add hq
  refine h.congr_deriv ?_
  unfold f2
  field_simp
  ring

lemma two_abs_le (s : ℝ) : 2 * |s| ≤ 1 + s ^ 2 := by
  nlinarith [sq_abs s, sq_nonneg (|s| - 1)]

lemma f1_bound (x : ℝ) : |f1 x| ≤ 3 := by
  unfold f1
  have hc1 := Real.cos_le_one x
  have hc2 := Real.neg_one_le_cos x
  have hsn := Real.abs_sin_le_one x
  have hu : 1 ≤ 1 + sF x ^ 2 := by nlinarith [sq_nonneg (sF x)]
  have h2s := two_abs_le (sF x)
  have hA : |2 * sF x * (1 - Real.cos x) / (1 + sF x ^ 2) ^ 2| ≤ 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (1 + sF x ^ 2) ^ 2),
      div_le_iff₀ (by positivity)]
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - Real.cos x),
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_nonneg (abs_nonneg (sF x)) (by linarith : (0:ℝ) ≤ 1 + Real.cos x),
      mul_nonneg (sq_nonneg (sF x)) (by positivity : (0:ℝ) ≤ 1 + sF x ^ 2)]
  have a1 := abs_le.mp hsn
  have a2 := abs_le.mp hA
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

lemma f2_bound (x : ℝ) : |f2 x| ≤ 42 := by
  unfold f2
  have hc1 := Real.cos_le_one x
  have hc2 := Real.neg_one_le_cos x
  have hsn := Real.abs_sin_le_one x
  have hcabs := Real.abs_cos_le_one x
  have hu : 1 ≤ 1 + sF x ^ 2 := by nlinarith [sq_nonneg (sF x)]
  have h2s := two_abs_le (sF x)
  have hP : |(2 * (1 - Real.cos x) ^ 2 + 2 * sF x * Real.sin x) / (1 + sF x ^ 2) ^ 2| ≤ 9 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (1 + sF x ^ 2) ^ 2),
      div_le_iff₀ (by positivity)]
    have e1 : |2 * (1 - Real.cos x) ^ 2| ≤ 8 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    have e2 : |2 * sF x * Real.sin x| ≤ 2 * |sF x| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      nlinarith [abs_nonneg (sF x), abs_nonneg (Real.sin x)]
    have e3 := abs_add_le (2 * (1 - Real.cos x) ^ 2) (2 * sF x * Real.sin x)
    nlinarith [mul_nonneg (sq_nonneg (sF x)) (by positivity : (0:ℝ) ≤ 1 + sF x ^ 2)]
  have hQ : |8 * sF x ^ 2 * (1 - Real.cos x) ^ 2 / (1 + sF x ^ 2) ^ 3| ≤ 32 := by
    rw [abs_div, abs_of_nonneg (by positivity), abs_of_pos (by positivity : (0:ℝ) < (1 + sF x ^ 2) ^ 3),
      div_le_iff₀ (by positivity)]
    have h1 : (1 - Real.cos x) ^ 2 ≤ 4 := by nlinarith
    have h2 : 8 * sF x ^ 2 * (1 - Real.cos x) ^ 2 ≤ 32 * sF x ^ 2 := by
      nlinarith [sq_nonneg (sF x)]
    have h3 : sF x ^ 2 ≤ (1 + sF x ^ 2) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (sF x)) (by positivity : (0:ℝ) ≤ 2 + sF x ^ 2))
        (by positivity : (0:ℝ) ≤ 1 + sF x ^ 2)]
    nlinarith
  have a1 := abs_le.mp hcabs
  have a2 := abs_le.mp hP
  have a3 := abs_le.mp hQ
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

lemma phi_diff (a b : ℝ) : a ^ 2 / (1 + a ^ 2) - b ^ 2 / (1 + b ^ 2)
    = (a - b) * (a + b) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
  have ha : (1 + a ^ 2) ≠ 0 := by positivity
  have hb : (1 + b ^ 2) ≠ 0 := by positivity
  field_simp
  ring

lemma phi_mono (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    b ^ 2 / (1 + b ^ 2) ≤ a ^ 2 / (1 + a ^ 2) := by
  have e := phi_diff a b
  have : 0 ≤ (a - b) * (a + b) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
    apply div_nonneg
    · apply mul_nonneg <;> linarith
    · positivity
  linarith

lemma phi_lip (a b : ℝ) (hab : b ≤ a) :
    a ^ 2 / (1 + a ^ 2) - b ^ 2 / (1 + b ^ 2) ≤ a - b := by
  rw [phi_diff, div_le_iff₀ (by positivity)]
  have h1 : a + b ≤ (1 + a ^ 2) * (1 + b ^ 2) := by
    nlinarith [sq_nonneg (2 * a - 1), sq_nonneg (2 * b - 1), mul_nonneg (sq_nonneg a) (sq_nonneg b)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hab)]

lemma isLocalMin_at (a : ℝ) (hs : Real.sin a = 0) (hc : Real.cos a = 1) (ha : 1 ≤ a) :
    IsLocalMin fF a := by
  have hmem : Set.Ioo (a - 1) (a + 1) ∈ nhds a := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hmem] with x hx
  obtain ⟨t, rfl⟩ : ∃ t, x = a + t := ⟨x - a, by ring⟩
  have hsx : Real.sin (a + t) = Real.sin t := by rw [Real.sin_add, hs, hc]; ring
  have hcx : Real.cos (a + t) = Real.cos t := by rw [Real.cos_add, hs, hc]; ring
  have hfa : fF a = a ^ 2 / (1 + a ^ 2) := by simp [fF, sF, hs, hc]
  have hfx : fF (a + t) = (1 - Real.cos t) + (a + t - Real.sin t) ^ 2 / (1 + (a + t - Real.sin t) ^ 2) := by
    unfold fF sF; rw [hsx, hcx]
  rw [hfa, hfx]
  have hcos : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
  have ht1 : -1 < t := by linarith [hx.1]
  have ht2 : t < 1 := by linarith [hx.2]
  rcases le_or_gt 0 t with h0 | h0
  · have : Real.sin t ≤ t := Real.sin_le h0
    have := phi_mono (a + t - Real.sin t) a (by linarith) (by linarith)
    linarith
  · have hst : t ≤ Real.sin t := by
      have := Real.sin_le (by linarith : 0 ≤ -t); rw [Real.sin_neg] at this; linarith
    have htabs : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hsb := (abs_le.mp (Real.sin_bound htabs)).2
    have hcb := (abs_le.mp (Real.cos_bound htabs)).2
    rw [abs_of_neg h0] at hsb hcb
    have q2 : t ^ 2 ≤ 1 := by nlinarith
    have q3 : -t ^ 3 ≤ t ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : -t ≤ 1) (sq_nonneg t)]
    have q4 : t ^ 4 ≤ t ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left q2 (sq_nonneg t)]
    have q5 : -t ^ 5 ≤ t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : -t ≤ 1) (pow_nonneg (sq_nonneg t) 2)]
    have hd : Real.sin t - t ≤ 1 - Real.cos t := by nlinarith
    have hd2 : 1 - Real.cos t ≤ 1 / 2 := by
      have := Real.one_sub_sq_div_two_le_cos (x := t); nlinarith
    have hlip := phi_lip a (a + t - Real.sin t) (by linarith)
    linarith

lemma fF_zero : fF 0 = 0 := by simp [fF, sF]

lemma sF_ne (x : ℝ) (hx : x ≠ 0) : sF x ≠ 0 := by
  unfold sF
  intro h0
  rcases lt_or_gt_of_ne hx with h | h
  · have := Real.sin_lt (by linarith : 0 < -x); rw [Real.sin_neg] at this; linarith
  · have := Real.sin_lt h; linarith

lemma fF_pos (x : ℝ) (hx : x ≠ 0) : 0 < fF x := by
  have hs := sF_ne x hx
  unfold fF
  have h1 : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
  have h2 : 0 < sF x ^ 2 / (1 + sF x ^ 2) := by
    apply div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))) (by positivity)
  linarith

lemma lm1 : IsLocalMin fF (2 * π) :=
  isLocalMin_at (2 * π) Real.sin_two_pi Real.cos_two_pi (by linarith [Real.pi_gt_three])

lemma lm2 : IsLocalMin fF (2 * π + 2 * π) :=
  isLocalMin_at _ (by rw [Real.sin_add_two_pi, Real.sin_two_pi])
    (by rw [Real.cos_add_two_pi, Real.cos_two_pi]) (by linarith [Real.pi_gt_three])

theorem solved : type_of% @OMA.S_mo_315834.main := by
  refine ⟨fF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; exact (hasDerivAt_fF x).differentiableAt
  · rw [deriv_fF]; intro x; exact (hasDerivAt_f1 x).differentiableAt
  · intro hconv
    have h1 := IsMinOn.of_isLocalMin_of_convex_univ lm1 hconv 0
    have h2 := fF_pos (2 * π) (by positivity)
    rw [fF_zero] at h1
    linarith
  · intro x hx; rw [fF_zero]; exact fF_pos x hx
  · refine ⟨2 * π, 2 * π + 2 * π, ?_, by positivity, by positivity, lm1, lm2⟩
    intro h; linarith [Real.pi_pos]
  · exact ⟨3, fun x => by rw [deriv_fF, Real.norm_eq_abs]; exact f1_bound x⟩
  · refine ⟨42, ?_⟩
    rw [deriv_fF]
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_f1 x).differentiableAt)
    intro x
    rw [(hasDerivAt_f1 x).deriv]
    have := f2_bound x
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    simpa using this

end OMA.MO315834P

theorem OMA.solution : type_of% @OMA.S_mo_315834.main := OMA.MO315834P.solved
