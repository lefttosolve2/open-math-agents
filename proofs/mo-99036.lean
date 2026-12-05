import OMAStatements.S_mo_99036
import Mathlib

namespace MO99036

open Real

-- The counterexample curve.
noncomputable def rr (θ : ℝ) : ℝ := 1 + (2 - 100 * θ) ^ 12 * (sin (1 / 50) / sin θ - 1)

-- Its derivative.
noncomputable def DD (θ : ℝ) : ℝ :=
  12 * (2 - 100 * θ) ^ 11 * (-100) * (sin (1 / 50) / sin θ - 1)
    + (2 - 100 * θ) ^ 12 * (-(sin (1 / 50) * cos θ) / sin θ ^ 2)

lemma sin_lb {θ : ℝ} (h1 : 1 / 100 ≤ θ) (h2 : θ ≤ 1 / 50) : 9 / 1000 ≤ sin θ := by
  have h := Real.sin_gt_sub_cube (x := θ) (by linarith)
  have h3 : θ ^ 3 ≤ (1 / 50) ^ 3 := pow_le_pow_left₀ (by linarith) h2 3
  norm_num at h3
  linarith

lemma sin_lb' {θ : ℝ} (h1 : 3 / 200 ≤ θ) (h2 : θ ≤ 1 / 50) : 1 / 100 ≤ sin θ := by
  have h := Real.sin_gt_sub_cube (x := θ) (by linarith)
  have h3 : θ ^ 3 ≤ (1 / 50) ^ 3 := pow_le_pow_left₀ (by linarith) h2 3
  norm_num at h3
  linarith

lemma sin_ub {θ : ℝ} (h1 : 1 / 100 ≤ θ) (h2 : θ ≤ 1 / 50) : sin θ ≤ 1 / 50 :=
  (Real.sin_le (by linarith)).trans h2

lemma sin_le_s2 {θ : ℝ} (h1 : 1 / 100 ≤ θ) (h2 : θ ≤ 1 / 50) : sin θ ≤ sin (1 / 50) := by
  apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith [Real.pi_gt_three]

lemma s2_pos : 0 < sin (1 / 50 : ℝ) := by
  have := sin_lb (θ := 1 / 50) (by norm_num) le_rfl
  linarith

lemma s2_le : sin (1 / 50 : ℝ) ≤ 1 / 50 := sin_ub (by norm_num) le_rfl

lemma hasDerivAt_rr {θ : ℝ} (h : sin θ ≠ 0) : HasDerivAt rr (DD θ) θ := by
  unfold DD
  have h1 : HasDerivAt (fun θ : ℝ => (2 - 100 * θ) ^ 12) (12 * (2 - 100 * θ) ^ 11 * (-100)) θ :=
    ((((hasDerivAt_id θ).const_mul (100 : ℝ)).const_sub 2).pow 12).congr_deriv (by simp)
  have h2 : HasDerivAt (fun θ : ℝ => sin (1 / 50) / sin θ - 1)
      (-(sin (1 / 50) * cos θ) / sin θ ^ 2) θ :=
    (((hasDerivAt_const θ (sin (1 / 50))).div (Real.hasDerivAt_sin θ) h).sub_const 1).congr_deriv
      (by ring)
  have := (h1.mul h2).const_add 1
  exact this

lemma deriv_rr {θ : ℝ} (h1 : 1 / 100 ≤ θ) (h2 : θ ≤ 1 / 50) : deriv rr θ = DD θ := by
  have := sin_lb h1 h2
  exact (hasDerivAt_rr (by linarith)).deriv

lemma contDiffOn_rr (n : WithTop ℕ∞) : ContDiffOn ℝ n rr (Set.Ioo 0 3) := by
  unfold rr
  apply ContDiffOn.add contDiffOn_const
  apply ContDiffOn.mul
  · exact (by fun_prop : ContDiff ℝ n (fun θ : ℝ => (2 - 100 * θ) ^ 12)).contDiffOn
  · apply ContDiffOn.sub _ contDiffOn_const
    exact ContDiffOn.div contDiffOn_const Real.contDiff_sin.contDiffOn
      (fun x hx => (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_gt_three])).ne')

lemma Icc_sub : Set.Icc (1 / 100 : ℝ) (1 / 50) ⊆ Set.Ioo 0 3 := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma rr_ge_one {θ : ℝ} (h1 : 1 / 100 ≤ θ) (h2 : θ ≤ 1 / 50) : 1 ≤ rr θ := by
  unfold rr
  have hs := sin_lb h1 h2
  have hs2 := sin_le_s2 h1 h2
  have : 0 ≤ sin (1 / 50) / sin θ - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by linarith)]
    linarith
  have hp : 0 ≤ (2 - 100 * θ) ^ 12 := by positivity
  nlinarith [mul_nonneg hp this]

lemma adm : OMA.S_mo_99036.Admissible (1 / 100) (1 / 50) (sin (1 / 50)) rr := by
  refine ⟨(contDiffOn_rr _).mono Icc_sub, ?_, ?_, ?_, ?_⟩
  · intro θ hθ
    have := rr_ge_one hθ.1 hθ.2
    linarith
  · have hs := sin_lb (θ := 1 / 100) le_rfl (by norm_num)
    have hs' : sin (1 / 100 : ℝ) ≠ 0 := by linarith
    unfold rr
    norm_num
    field_simp
  · unfold rr
    norm_num
  · intro θ hθ
    have hs := sin_lb hθ.1 hθ.2
    have hs2 := sin_le_s2 hθ.1 hθ.2
    have hs' : sin θ ≠ 0 := by linarith
    have ht0 : 0 ≤ 2 - 100 * θ := by linarith [hθ.2]
    have ht1 : 2 - 100 * θ ≤ 1 := by linarith [hθ.1]
    have hp0 : 0 ≤ (2 - 100 * θ) ^ 12 := by positivity
    have hp1 : (2 - 100 * θ) ^ 12 ≤ 1 := pow_le_one₀ ht0 ht1
    have e : rr θ * sin θ = sin θ + (2 - 100 * θ) ^ 12 * (sin (1 / 50) - sin θ) := by
      unfold rr
      field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hp1 (sub_nonneg.2 hs2)]

lemma DD_bound {θ : ℝ} (h1 : 3 / 200 ≤ θ) (h2 : θ ≤ 1 / 50) : |DD θ| ≤ 1 := by
  have hs := sin_lb' h1 h2
  have hs2 := sin_le_s2 (by linarith) h2
  have hsu := s2_le
  have hsp : 0 < sin θ := by linarith
  have ht0 : 0 ≤ 2 - 100 * θ := by linarith
  have ht1 : 2 - 100 * θ ≤ 1 / 2 := by linarith
  have a0 : 0 ≤ (2 - 100 * θ) ^ 11 := by positivity
  have a1 : (2 - 100 * θ) ^ 11 ≤ (1 / 2) ^ 11 := pow_le_pow_left₀ ht0 ht1 11
  have b0 : 0 ≤ (2 - 100 * θ) ^ 12 := by positivity
  have b1 : (2 - 100 * θ) ^ 12 ≤ (1 / 2) ^ 12 := pow_le_pow_left₀ ht0 ht1 12
  have A0 : 0 ≤ sin (1 / 50) / sin θ - 1 := by
    rw [sub_nonneg, le_div_iff₀ hsp]
    linarith
  have A1 : sin (1 / 50) / sin θ - 1 ≤ 1 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hsp]
    linarith
  have B : |(-(sin (1 / 50) * cos θ) / sin θ ^ 2)| ≤ 200 := by
    rw [abs_div, abs_neg, abs_mul, abs_of_pos s2_pos, abs_of_pos (by positivity : (0:ℝ) < sin θ ^ 2),
      div_le_iff₀ (by positivity)]
    have hc : |cos θ| ≤ 1 := abs_cos_le_one θ
    have hsq : (1 / 100 : ℝ) ^ 2 ≤ sin θ ^ 2 := pow_le_pow_left₀ (by norm_num) hs 2
    nlinarith [abs_nonneg (cos θ), s2_pos]
  have p1 : 0 ≤ (2 - 100 * θ) ^ 11 * (sin (1 / 50) / sin θ - 1) := mul_nonneg a0 A0
  have p2 : (2 - 100 * θ) ^ 11 * (sin (1 / 50) / sin θ - 1) ≤ (1 / 2) ^ 11 * 1 :=
    mul_le_mul a1 A1 A0 (by positivity)
  have p3 : |(2 - 100 * θ) ^ 12 * (-(sin (1 / 50) * cos θ) / sin θ ^ 2)| ≤ (1 / 2) ^ 12 * 200 := by
    rw [abs_mul, abs_of_nonneg b0]
    exact mul_le_mul b1 B (abs_nonneg _) (by positivity)
  have e : DD θ = -1200 * ((2 - 100 * θ) ^ 11 * (sin (1 / 50) / sin θ - 1))
      + (2 - 100 * θ) ^ 12 * (-(sin (1 / 50) * cos θ) / sin θ ^ 2) := by
    unfold DD
    ring
  rw [e]
  have p3' := abs_le.mp p3
  norm_num at p2 p3'
  rw [abs_le]
  constructor <;> linarith [p3'.1, p3'.2]

-- Generic lower bound.
lemma lower_bound (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (1 / 100) (1 / 50)))
    (h0 : ∀ θ ∈ Set.Icc (1 / 100 : ℝ) (1 / 50), 0 ≤ f θ)
    (h1 : ∀ θ ∈ Set.Icc (3 / 200 : ℝ) (1 / 50), 1250 ≤ f θ) :
    25 / 4 ≤ ∫ θ in (1 / 100 : ℝ)..(1 / 50), f θ := by
  have hint1 : IntervalIntegrable f MeasureTheory.volume (1 / 100) (3 / 200) :=
    (hf.mono (Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have hint2 : IntervalIntegrable f MeasureTheory.volume (3 / 200) (1 / 50) :=
    (hf.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have a1 : 0 ≤ ∫ θ in (1 / 100 : ℝ)..(3 / 200), f θ :=
    intervalIntegral.integral_nonneg (by norm_num)
      (fun u hu => h0 u ⟨hu.1, by linarith [hu.2]⟩)
  have a2 : (25 / 4 : ℝ) ≤ ∫ θ in (3 / 200 : ℝ)..(1 / 50), f θ := by
    have := intervalIntegral.integral_mono_on (by norm_num : (3 / 200 : ℝ) ≤ 1 / 50)
      (intervalIntegrable_const (c := (1250 : ℝ))) hint2 (fun x hx => h1 x hx)
    rw [intervalIntegral.integral_const] at this
    norm_num at this
    linarith
  linarith

lemma cont_rr : ContinuousOn rr (Set.Icc (1 / 100) (1 / 50)) :=
  ((contDiffOn_rr 1).mono Icc_sub).continuousOn

lemma cont_deriv_rr : ContinuousOn (deriv rr) (Set.Icc (1 / 100) (1 / 50)) :=
  ((contDiffOn_rr 1).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono Icc_sub

lemma J_rr_lb : 25 / 4 ≤ OMA.S_mo_99036.J (1 / 100) (1 / 50) rr := by
  unfold OMA.S_mo_99036.J
  apply lower_bound
  · apply ContinuousOn.div continuousOn_const
    · exact (Real.continuous_sin.continuousOn.pow 2).mul
        (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.add ((cont_deriv_rr.div cont_rr
            (fun x hx => by have := rr_ge_one hx.1 hx.2; linarith)).pow 2)))
    · intro x hx
      have hs := sin_lb hx.1 hx.2
      have : 0 < √(1 + (deriv rr x / rr x) ^ 2) := Real.sqrt_pos.2 (by positivity)
      positivity
  · intro θ hθ
    positivity
  · intro θ hθ
    have hθ1 : (1 / 100 : ℝ) ≤ θ := by linarith [hθ.1]
    rw [deriv_rr hθ1 hθ.2]
    have hr := rr_ge_one hθ1 hθ.2
    have hD := DD_bound hθ.1 hθ.2
    have hs := sin_lb' hθ.1 hθ.2
    have hsu := sin_ub hθ1 hθ.2
    have hx : (DD θ / rr θ) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]
      have := sq_abs (DD θ)
      nlinarith [abs_nonneg (DD θ)]
    have hq : √(1 + (DD θ / rr θ) ^ 2) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have hq0 : 0 < √(1 + (DD θ / rr θ) ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hsq : sin θ ^ 2 ≤ (1 / 50) ^ 2 := pow_le_pow_left₀ (by linarith) hsu 2
    have hsq0 : 0 < sin θ ^ 2 := by positivity
    rw [le_div_iff₀ (by positivity)]
    nlinarith

lemma J'_rr_lb : 25 / 4 ≤ OMA.S_mo_99036.J' (1 / 100) (1 / 50) rr := by
  unfold OMA.S_mo_99036.J'
  apply lower_bound
  · apply ContinuousOn.mul
    · apply ContinuousOn.div continuousOn_const
      · exact Real.continuous_sqrt.comp_continuousOn ((cont_rr.pow 2).add (cont_deriv_rr.pow 2))
      · intro x hx
        have := rr_ge_one hx.1 hx.2
        exact (Real.sqrt_pos.2 (by positivity)).ne'
    · apply ContinuousOn.div (cont_rr.pow 2) (Real.continuous_sin.continuousOn.pow 2)
      intro x hx
      have hs := sin_lb hx.1 hx.2
      have hsp : 0 < sin x := by linarith
      exact (pow_pos hsp 2).ne'
  · intro θ hθ
    positivity
  · intro θ hθ
    have hθ1 : (1 / 100 : ℝ) ≤ θ := by linarith [hθ.1]
    rw [deriv_rr hθ1 hθ.2]
    have hr := rr_ge_one hθ1 hθ.2
    have hD := DD_bound hθ.1 hθ.2
    have hs := sin_lb' hθ.1 hθ.2
    have hsu := sin_ub hθ1 hθ.2
    have hD2 : DD θ ^ 2 ≤ 1 := by
      have := sq_abs (DD θ)
      nlinarith [abs_nonneg (DD θ)]
    have hq : √(rr θ ^ 2 + DD θ ^ 2) ≤ 2 * rr θ := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hq0 : 0 < √(rr θ ^ 2 + DD θ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hsq : sin θ ^ 2 ≤ (1 / 50) ^ 2 := pow_le_pow_left₀ (by linarith) hsu 2
    have hsq0 : 0 < sin θ ^ 2 := by positivity
    rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
    have h3 : √(rr θ ^ 2 + DD θ ^ 2) * sin θ ^ 2 ≤ 2 * rr θ * (1 / 50) ^ 2 :=
      mul_le_mul hq hsq hsq0.le (by linarith)
    nlinarith

lemma deriv_line (l : ℝ) {θ : ℝ} (h : sin θ ≠ 0) :
    deriv (fun θ => l / sin θ) θ = -(l * cos θ) / sin θ ^ 2 := by
  have h1 : HasDerivAt (fun θ => l / sin θ) (-(l * cos θ) / sin θ ^ 2) θ :=
    ((hasDerivAt_const θ l).div (Real.hasDerivAt_sin θ) h).congr_deriv (by ring)
  exact h1.deriv

lemma J_line_integrand {l θ : ℝ} (hl : 0 < l) (h : 0 < sin θ) :
    1 / (sin θ ^ 2 * √(1 + (deriv (fun θ => l / sin θ) θ / (l / sin θ)) ^ 2)) = 1 / sin θ := by
  rw [deriv_line l h.ne']
  have e : 1 + (-(l * cos θ) / sin θ ^ 2 / (l / sin θ)) ^ 2 = (1 / sin θ) ^ 2 := by
    have := sin_sq_add_cos_sq θ
    field_simp
    linarith
  rw [e, Real.sqrt_sq (by positivity)]
  field_simp

lemma J'_line_integrand {l θ : ℝ} (hl : 0 < l) (h : 0 < sin θ) :
    (1 / √((l / sin θ) ^ 2 + deriv (fun θ => l / sin θ) θ ^ 2)) * ((l / sin θ) ^ 2 / sin θ ^ 2)
      = l / sin θ ^ 2 := by
  rw [deriv_line l h.ne']
  have e : (l / sin θ) ^ 2 + (-(l * cos θ) / sin θ ^ 2) ^ 2 = (l / sin θ ^ 2) ^ 2 := by
    have := sin_sq_add_cos_sq θ
    field_simp
    nlinarith
  rw [e, Real.sqrt_sq (by positivity)]
  field_simp

lemma J_line_ub : OMA.S_mo_99036.J (1 / 100) (1 / 50) (fun θ => sin (1 / 50) / sin θ) ≤ 2 := by
  unfold OMA.S_mo_99036.J
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 100 : ℝ)) (b := 1 / 50)
    (C := 1000 / 9)
    (f := fun θ => 1 / (sin θ ^ 2 *
      √(1 + (deriv (fun θ => sin (1 / 50) / sin θ) θ / (sin (1 / 50) / sin θ)) ^ 2))) ?_
  · rw [Real.norm_eq_abs] at h
    have h' := (le_abs_self _).trans h
    have e : |(1 / 50 : ℝ) - 1 / 100| = 1 / 100 := by norm_num [abs_of_pos]
    rw [e] at h'
    exact h'.trans (by norm_num)
  · intro x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hs := sin_lb hx.1.le hx.2
    rw [J_line_integrand s2_pos (by linarith), Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

lemma J'_line_ub : OMA.S_mo_99036.J' (1 / 100) (1 / 50) (fun θ => sin (1 / 50) / sin θ) ≤ 3 := by
  unfold OMA.S_mo_99036.J'
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 100 : ℝ)) (b := 1 / 50)
    (C := 250)
    (f := fun θ => (1 / √((sin (1 / 50) / sin θ) ^ 2 +
      deriv (fun θ => sin (1 / 50) / sin θ) θ ^ 2)) * ((sin (1 / 50) / sin θ) ^ 2 / sin θ ^ 2)) ?_
  · rw [Real.norm_eq_abs] at h
    have h' := (le_abs_self _).trans h
    have e : |(1 / 50 : ℝ) - 1 / 100| = 1 / 100 := by norm_num [abs_of_pos]
    rw [e] at h'
    exact h'.trans (by norm_num)
  · intro x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hs := sin_lb hx.1.le hx.2
    have hsp : 0 < sin x := by linarith
    have hs2 := s2_le
    have hsq : (9 / 1000 : ℝ) ^ 2 ≤ sin x ^ 2 := pow_le_pow_left₀ (by norm_num) hs 2
    rw [J'_line_integrand s2_pos hsp, Real.norm_eq_abs, abs_of_pos (div_pos s2_pos (by positivity)),
      div_le_iff₀ (by positivity)]
    nlinarith

end MO99036

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99036.main) := by
  intro h
  have hadm := MO99036.adm
  have hpi : (1 / 50 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  rcases h with h | h
  · have := h (1 / 100) (1 / 50) (Real.sin (1 / 50)) (by norm_num) (by norm_num) hpi MO99036.rr hadm
    linarith [MO99036.J_rr_lb, MO99036.J_line_ub]
  · have := h (1 / 100) (1 / 50) (Real.sin (1 / 50)) (by norm_num) (by norm_num) hpi MO99036.rr hadm
    linarith [MO99036.J'_rr_lb, MO99036.J'_line_ub]
