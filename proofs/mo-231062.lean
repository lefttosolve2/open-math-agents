import OMAStatements.S_mo_231062

/-!
# Disproof of OMA.S_mo_231062.main

Constructs an explicit symmetric circular lens `K = closedBall c₁ R ∩ closedBall c₂ R`
with `c₁ = (0, -8/15)`, `c₂ = (0, 8/15)`, and `R = 17/15`. Its horizontal diameter is `2`
while its vertical width is `6/5`, giving width ratio `3/5 < 1/√2`, and every boundary
point produces a unimodal distance curve around the boundary.
-/

namespace OMA.P_mo_231062

open OMA.S_mo_231062
open scoped RealInnerProductSpace

private noncomputable def R : ℝ := 17 / 15
private noncomputable def yc : ℝ := 8 / 15
private noncomputable def α : ℝ := Real.arccos (8 / 17)

private noncomputable def pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma pt_zero (x y : ℝ) : pt x y 0 = x := by simp [pt]
private lemma pt_one (x y : ℝ) : pt x y 1 = y := by simp [pt]

private lemma pt_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private noncomputable def reflX (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt (-p 0) (p 1)

private noncomputable def c₁ : EuclideanSpace ℝ (Fin 2) := pt 0 (-yc)
private noncomputable def c₂ : EuclideanSpace ℝ (Fin 2) := pt 0 yc

private noncomputable def K : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall c₁ R ∩ Metric.closedBall c₂ R

private lemma dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma dist_le_of_sq_le {p q p' q' : EuclideanSpace ℝ (Fin 2)}
    (h : dist p q ^ 2 ≤ dist p' q' ^ 2) : dist p q ≤ dist p' q' := by
  nlinarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := p') (y := q')]

private lemma inner_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma mem_closedBall_iff (p c : EuclideanSpace ℝ (Fin 2)) :
    p ∈ Metric.closedBall c R ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ R ^ 2 := by
  rw [Metric.mem_closedBall, ← dist_sq_eq]
  have hR : 0 ≤ R := by norm_num [R]
  constructor
  · intro h
    nlinarith [dist_nonneg (x := p) (y := c)]
  · intro h
    nlinarith [dist_nonneg (x := p) (y := c)]

private lemma cos_α : Real.cos α = 8 / 17 :=
  Real.cos_arccos (by norm_num) (by norm_num)

private lemma sin_α : Real.sin α = 15 / 17 := by
  rw [α, Real.sin_arccos]
  norm_num

private lemma α_pos : 0 < α := by
  refine lt_of_le_of_ne (Real.arccos_nonneg _) ?_
  intro h0
  have hc := cos_α
  rw [← h0, Real.cos_zero] at hc
  norm_num at hc

private lemma α_lt_half_pi : α < Real.pi / 2 := by
  by_contra hle
  push Not at hle
  dsimp only [α] at hle ⊢
  have hpi : Real.arccos (8 / 17 : ℝ) ≤ Real.pi + Real.pi / 2 := by
    linarith [Real.arccos_le_pi (8 / 17 : ℝ), Real.pi_pos]
  have hnonpos := Real.cos_nonpos_of_pi_div_two_le_of_le hle hpi
  rw [show Real.arccos (8 / 17 : ℝ) = α from rfl, cos_α] at hnonpos
  norm_num at hnonpos

private lemma R_mul_cos_α : R * Real.cos α = yc := by
  rw [cos_α]; norm_num [R, yc]

private lemma R_mul_sin_α : R * Real.sin α = 1 := by
  rw [sin_α]; norm_num [R]

private noncomputable def topPt (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt (R * Real.sin φ) (R * Real.cos φ - yc)

private noncomputable def botPt (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt (-R * Real.sin ψ) (yc - R * Real.cos ψ)

private noncomputable def γ (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if 0 ≤ Real.sin (Real.pi * t) then topPt (-α * Real.cos (Real.pi * t))
  else botPt (α * Real.cos (Real.pi * t))

private lemma topPt_botPt_at_boundary {c : ℝ} (hc : c = 1 ∨ c = -1) :
    topPt (-α * c) = botPt (α * c) := by
  rcases hc with rfl | rfl
  · apply pt_ext <;> simp [topPt, botPt, pt_zero, pt_one, Real.sin_neg, R_mul_sin_α, R_mul_cos_α]
  · apply pt_ext <;> simp [topPt, botPt, pt_zero, pt_one, Real.sin_neg, R_mul_sin_α, R_mul_cos_α]

private lemma continuous_pt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => pt (f t) (g t)) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa using hf
  · simpa using hg

private lemma continuous_γ : Continuous γ := by
  have hf : Continuous (fun t : ℝ => topPt (-α * Real.cos (Real.pi * t))) :=
    continuous_pt (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))))
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).sub continuous_const)
  have hg : Continuous (fun t : ℝ => botPt (α * Real.cos (Real.pi * t))) :=
    continuous_pt (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))))
      (continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))))
  refine Continuous.if ?_ hf hg
  intro t ht
  have hsin0 : Real.sin (Real.pi * t) = 0 := by
    have hcl : t ∈ closure {x : ℝ | 0 ≤ Real.sin (Real.pi * x)} := ht.1
    have hnot : t ∉ interior {x : ℝ | 0 ≤ Real.sin (Real.pi * x)} := ht.2
    have h1 : 0 ≤ Real.sin (Real.pi * t) :=
      (isClosed_le continuous_const (Real.continuous_sin.comp (continuous_const.mul continuous_id))).closure_subset hcl
    have h2 : ¬ (0 < Real.sin (Real.pi * t)) := by
      intro hpos
      apply hnot
      refine mem_interior.mpr ⟨{x : ℝ | 0 < Real.sin (Real.pi * x)}, ?_, ?_, hpos⟩
      · intro x hx
        change 0 < Real.sin (Real.pi * x) at hx
        exact le_of_lt hx
      · exact isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    linarith
  have hsq : Real.cos (Real.pi * t) ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  have hc : Real.cos (Real.pi * t) = 1 ∨ Real.cos (Real.pi * t) = -1 := sq_eq_one_iff.mp hsq
  exact topPt_botPt_at_boundary hc

private lemma γ_periodic : Function.Periodic γ 2 := by
  intro t
  have hs : Real.sin (Real.pi * (t + 2)) = Real.sin (Real.pi * t) := by
    rw [mul_add, mul_comm Real.pi 2]
    exact Real.sin_add_two_pi _
  have hc : Real.cos (Real.pi * (t + 2)) = Real.cos (Real.pi * t) := by
    rw [mul_add, mul_comm Real.pi 2]
    exact Real.cos_add_two_pi _
  simp only [γ, hs, hc]

private lemma γ_Icc_zero_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    γ t = topPt (-α * Real.cos (Real.pi * t)) := by
  have hsin : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht0)
      (by nlinarith [Real.pi_pos])
  simp [γ, hsin]

private lemma γ_Icc_one_two {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    γ t = botPt (α * Real.cos (Real.pi * t)) := by
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · rw [γ, mul_one, Real.sin_pi, if_pos le_rfl, Real.cos_pi]
    exact topPt_botPt_at_boundary (Or.inr rfl)
  · rcases eq_or_lt_of_le ht2 with rfl | ht2'
    · have hsin2 : Real.sin (Real.pi * 2) = 0 := by
        simpa [mul_comm] using Real.sin_two_pi
      have hcos2 : Real.cos (Real.pi * 2) = 1 := by
        simpa [mul_comm] using Real.cos_two_pi
      rw [γ, hsin2, if_pos le_rfl, hcos2]
      exact topPt_botPt_at_boundary (Or.inl rfl)
    · have hsin_neg : Real.sin (Real.pi * t) < 0 := by
        have h1 : 0 < Real.pi * (t - 1) := mul_pos Real.pi_pos (by linarith)
        have h2 : Real.pi * (t - 1) < Real.pi := by nlinarith [Real.pi_pos]
        have hspos : 0 < Real.sin (Real.pi * (t - 1)) := Real.sin_pos_of_pos_of_lt_pi h1 h2
        have heq : Real.sin (Real.pi * t) = -Real.sin (Real.pi * (t - 1)) := by
          have : Real.pi * t = Real.pi * (t - 1) + Real.pi := by ring
          rw [this, Real.sin_add_pi]
        linarith
      simp [γ, not_le_of_gt hsin_neg]

private lemma γ_zero_eq (t : ℝ) : (γ t) 0 = R * Real.sin (-α * Real.cos (Real.pi * t)) := by
  by_cases h : 0 ≤ Real.sin (Real.pi * t)
  · simp [γ, h, topPt, pt_zero]
  · simp [γ, h, botPt, pt_zero, Real.sin_neg]

private lemma cos_pi_injOn_Icc_zero_one :
    Set.InjOn (fun t : ℝ => Real.cos (Real.pi * t)) (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have h1 : Real.pi * t₁ ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le ht₁.1, by nlinarith [Real.pi_pos, ht₁.2]⟩
  have h2 : Real.pi * t₂ ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le ht₂.1, by nlinarith [Real.pi_pos, ht₂.2]⟩
  have hpi := Real.strictAntiOn_cos.injOn h1 h2 heq
  exact mul_left_cancel₀ Real.pi_pos.ne' hpi

private lemma γ_injOn : Set.InjOn γ (Set.Ico 0 2) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have h0 : (γ t₁) 0 = (γ t₂) 0 := congrArg (fun p => p 0) heq
  rw [γ_zero_eq, γ_zero_eq] at h0
  have hR : (0 : ℝ) < R := by norm_num [R]
  have hsin : Real.sin (-α * Real.cos (Real.pi * t₁)) = Real.sin (-α * Real.cos (Real.pi * t₂)) :=
    mul_left_cancel₀ hR.ne' h0
  have hbd : ∀ t : ℝ, -α * Real.cos (Real.pi * t) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro t
    have hc := Real.cos_le_one (Real.pi * t)
    have hcn := Real.neg_one_le_cos (Real.pi * t)
    have hα : α ≤ Real.pi / 2 := α_lt_half_pi.le
    constructor <;> nlinarith [α_pos]
  have hang := Real.strictMonoOn_sin.injOn (hbd t₁) (hbd t₂) hsin
  have hcos : Real.cos (Real.pi * t₁) = Real.cos (Real.pi * t₂) := by
    have : -α ≠ 0 := by linarith [α_pos]
    exact mul_left_cancel₀ this hang
  by_cases h1 : t₁ ≤ 1 <;> by_cases h2 : t₂ ≤ 1
  · exact cos_pi_injOn_Icc_zero_one ⟨ht₁.1, h1⟩ ⟨ht₂.1, h2⟩ hcos
  · have ht2' : 1 < t₂ := lt_of_not_ge h2
    have h2sub : 2 - t₂ ∈ Set.Icc 0 1 := ⟨by linarith [ht₂.2], by linarith⟩
    have hcos2 : Real.cos (Real.pi * (2 - t₂)) = Real.cos (Real.pi * t₂) := by
      have : Real.pi * (2 - t₂) = 2 * Real.pi - Real.pi * t₂ := by ring
      rw [this, Real.cos_two_pi_sub]
    have ht1_eq : t₁ = 2 - t₂ :=
      cos_pi_injOn_Icc_zero_one ⟨ht₁.1, h1⟩ h2sub (hcos.trans hcos2.symm)
    have h1_lt : t₁ < 1 := by linarith
    have h1_gt0 : 0 < t₁ := by linarith [ht₂.2]
    have hpos1 : 0 < Real.sin (Real.pi * t₁) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h1_gt0)
        (by nlinarith [Real.pi_pos])
    have hc_lt1 : Real.cos (Real.pi * t₁) < 1 := by
      by_contra hc1
      have : Real.cos (Real.pi * t₁) = 1 := le_antisymm (Real.cos_le_one _) (le_of_not_gt hc1)
      have := Real.sin_sq_add_cos_sq (Real.pi * t₁)
      nlinarith
    have hc_gt_m1 : -1 < Real.cos (Real.pi * t₁) := by
      by_contra hc1
      have : Real.cos (Real.pi * t₁) = -1 := le_antisymm (le_of_not_gt hc1) (Real.neg_one_le_cos _)
      have := Real.sin_sq_add_cos_sq (Real.pi * t₁)
      nlinarith
    have hy1_pos : 0 < (γ t₁) 1 := by
      rw [γ_Icc_zero_one ht₁.1 h1, topPt, pt_one]
      have habs : |(-α * Real.cos (Real.pi * t₁))| < α := by
        rw [abs_mul, abs_of_neg (by linarith [α_pos])]
        have : |Real.cos (Real.pi * t₁)| < 1 := abs_lt.mpr ⟨hc_gt_m1, hc_lt1⟩
        nlinarith [α_pos]
      have hcos_gt : Real.cos α < Real.cos (-α * Real.cos (Real.pi * t₁)) := by
        rw [← Real.cos_abs (-α * Real.cos (Real.pi * t₁)), ← Real.cos_abs α, abs_of_pos α_pos]
        exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [α_lt_half_pi, Real.pi_pos, habs]⟩
          ⟨α_pos.le, by linarith [α_lt_half_pi, Real.pi_pos]⟩ habs
      have hRpos : (0 : ℝ) < R := by norm_num [R]
      nlinarith [R_mul_cos_α]
    have hy1_eq : (γ t₁) 1 = R * Real.cos (-α * Real.cos (Real.pi * t₁)) - yc := by
      rw [γ_Icc_zero_one ht₁.1 h1, topPt, pt_one]
    have hy2_neg : (γ t₂) 1 < 0 := by
      rw [γ_Icc_one_two ht2'.le ht₂.2.le, botPt, pt_one]
      have hcos_eq_y : Real.cos (α * Real.cos (Real.pi * t₂)) = Real.cos (-α * Real.cos (Real.pi * t₁)) := by
        rw [hcos, ← Real.cos_neg]; congr 1; ring
      rw [hcos_eq_y]
      linarith [hy1_pos, hy1_eq]
    have hy_eq : (γ t₁) 1 = (γ t₂) 1 := congrArg (fun p => p 1) heq
    linarith
  · have ht1' : 1 < t₁ := lt_of_not_ge h1
    have h1sub : 2 - t₁ ∈ Set.Icc 0 1 := ⟨by linarith [ht₁.2], by linarith⟩
    have hcos1 : Real.cos (Real.pi * (2 - t₁)) = Real.cos (Real.pi * t₁) := by
      have : Real.pi * (2 - t₁) = 2 * Real.pi - Real.pi * t₁ := by ring
      rw [this, Real.cos_two_pi_sub]
    have ht2_eq : t₂ = 2 - t₁ :=
      cos_pi_injOn_Icc_zero_one ⟨ht₂.1, h2⟩ h1sub (hcos.symm.trans hcos1.symm)
    have ht2_lt : t₂ < 1 := by linarith
    have ht2_gt0 : 0 < t₂ := by linarith [ht₁.2]
    have hc_lt1 : Real.cos (Real.pi * t₂) < 1 := by
      by_contra hc1
      have : Real.cos (Real.pi * t₂) = 1 := le_antisymm (Real.cos_le_one _) (le_of_not_gt hc1)
      have hsin0 : Real.sin (Real.pi * t₂) = 0 := by
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t₂)]
      have hpos : 0 < Real.sin (Real.pi * t₂) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht2_gt0)
          (by nlinarith [Real.pi_pos])
      linarith
    have hc_gt_m1 : -1 < Real.cos (Real.pi * t₂) := by
      by_contra hc1
      have : Real.cos (Real.pi * t₂) = -1 := le_antisymm (le_of_not_gt hc1) (Real.neg_one_le_cos _)
      have hpos : 0 < Real.sin (Real.pi * t₂) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht2_gt0)
          (by nlinarith [Real.pi_pos])
      have := Real.sin_sq_add_cos_sq (Real.pi * t₂)
      nlinarith
    have hy2_pos : 0 < (γ t₂) 1 := by
      rw [γ_Icc_zero_one ht₂.1 h2, topPt, pt_one]
      have habs : |(-α * Real.cos (Real.pi * t₂))| < α := by
        rw [abs_mul, abs_of_neg (by linarith [α_pos])]
        have : |Real.cos (Real.pi * t₂)| < 1 := abs_lt.mpr ⟨hc_gt_m1, hc_lt1⟩
        nlinarith [α_pos]
      have hcos_gt : Real.cos α < Real.cos (-α * Real.cos (Real.pi * t₂)) := by
        rw [← Real.cos_abs (-α * Real.cos (Real.pi * t₂)), ← Real.cos_abs α, abs_of_pos α_pos]
        exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [α_lt_half_pi, Real.pi_pos, habs]⟩
          ⟨α_pos.le, by linarith [α_lt_half_pi, Real.pi_pos]⟩ habs
      have hRpos : (0 : ℝ) < R := by norm_num [R]
      nlinarith [R_mul_cos_α]
    have hy2_eq : (γ t₂) 1 = R * Real.cos (-α * Real.cos (Real.pi * t₂)) - yc := by
      rw [γ_Icc_zero_one ht₂.1 h2, topPt, pt_one]
    have hy1_neg : (γ t₁) 1 < 0 := by
      rw [γ_Icc_one_two ht1'.le ht₁.2.le, botPt, pt_one]
      have hcos_eq_y : Real.cos (α * Real.cos (Real.pi * t₁)) = Real.cos (-α * Real.cos (Real.pi * t₂)) := by
        rw [← hcos, ← Real.cos_neg]; congr 1; ring
      rw [hcos_eq_y]
      linarith [hy2_pos, hy2_eq]
    have hy_eq : (γ t₁) 1 = (γ t₂) 1 := congrArg (fun p => p 1) heq
    linarith
  · have ht1' : 1 < t₁ := lt_of_not_ge h1
    have ht2' : 1 < t₂ := lt_of_not_ge h2
    have h1sub : 2 - t₁ ∈ Set.Icc 0 1 := ⟨by linarith [ht₁.2], by linarith⟩
    have h2sub : 2 - t₂ ∈ Set.Icc 0 1 := ⟨by linarith [ht₂.2], by linarith⟩
    have hcos1 : Real.cos (Real.pi * (2 - t₁)) = Real.cos (Real.pi * t₁) := by
      have : Real.pi * (2 - t₁) = 2 * Real.pi - Real.pi * t₁ := by ring
      rw [this, Real.cos_two_pi_sub]
    have hcos2 : Real.cos (Real.pi * (2 - t₂)) = Real.cos (Real.pi * t₂) := by
      have : Real.pi * (2 - t₂) = 2 * Real.pi - Real.pi * t₂ := by ring
      rw [this, Real.cos_two_pi_sub]
    have heq' := cos_pi_injOn_Icc_zero_one h1sub h2sub (by dsimp only; rw [hcos1, hcos2, hcos])
    linarith

private lemma K_compact : IsCompact K :=
  (isCompact_closedBall c₁ R).inter (isCompact_closedBall c₂ R)

private lemma K_convex : Convex ℝ K :=
  (convex_closedBall c₁ R).inter (convex_closedBall c₂ R)

private lemma zero_mem_interior_K : pt 0 0 ∈ interior K := by
  have hint : interior K = Metric.ball c₁ R ∩ Metric.ball c₂ R := by
    rw [K, interior_inter, interior_closedBall _ (by norm_num [R]), interior_closedBall _ (by norm_num [R])]
  rw [hint]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball]
    have hdsq : dist (pt 0 0) c₁ ^ 2 < R ^ 2 := by
      rw [dist_sq_eq, pt_zero, pt_one, c₁, pt_zero, pt_one]
      norm_num [yc, R]
    nlinarith [dist_nonneg (x := pt 0 0) (y := c₁), show (0 : ℝ) < R by norm_num [R]]
  · rw [Metric.mem_ball]
    have hdsq : dist (pt 0 0) c₂ ^ 2 < R ^ 2 := by
      rw [dist_sq_eq, pt_zero, pt_one, c₂, pt_zero, pt_one]
      norm_num [yc, R]
    nlinarith [dist_nonneg (x := pt 0 0) (y := c₂), show (0 : ℝ) < R by norm_num [R]]

private lemma frontier_K_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ frontier K ↔ p ∈ K ∧ (dist p c₁ = R ∨ dist p c₂ = R) := by
  have hcl : closure K = K := K_compact.isClosed.closure_eq
  have hint : interior K = Metric.ball c₁ R ∩ Metric.ball c₂ R := by
    rw [K, interior_inter, interior_closedBall _ (by norm_num [R]), interior_closedBall _ (by norm_num [R])]
  rw [show frontier K = closure K \ interior K from rfl, hcl, hint, Set.mem_sdiff]
  constructor
  · rintro ⟨hpK, hpnot⟩
    refine ⟨hpK, ?_⟩
    rcases hpK with ⟨hp1, hp2⟩
    rw [Metric.mem_closedBall] at hp1 hp2
    by_contra hneither
    push Not at hneither
    apply hpnot
    exact ⟨lt_of_le_of_ne hp1 hneither.1, lt_of_le_of_ne hp2 hneither.2⟩
  · rintro ⟨hpK, hbd⟩
    refine ⟨hpK, ?_⟩
    rintro ⟨hb1, hb2⟩
    rw [Metric.mem_ball] at hb1 hb2
    rcases hbd with h1 | h2 <;> linarith

private lemma topPt_mem_frontier_K {φ : ℝ} (hφ1 : -α ≤ φ) (hφ2 : φ ≤ α) :
    topPt φ ∈ frontier K := by
  have habs : |φ| ≤ α := abs_le.mpr ⟨hφ1, hφ2⟩
  have hcos_ge : Real.cos α ≤ Real.cos φ := by
    rw [← Real.cos_abs φ, ← Real.cos_abs α, abs_of_pos α_pos]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, by linarith [α_lt_half_pi, Real.pi_pos, habs]⟩
      ⟨α_pos.le, by linarith [α_lt_half_pi, Real.pi_pos]⟩ habs
  have hRcos : yc ≤ R * Real.cos φ := by
    have : (0 : ℝ) < R := by norm_num [R]
    nlinarith [R_mul_cos_α]
  have hd1 : dist (topPt φ) c₁ ^ 2 = R ^ 2 := by
    rw [dist_sq_eq, topPt, c₁, pt_zero, pt_one, pt_zero, pt_one]
    calc (R * Real.sin φ - 0) ^ 2 + (R * Real.cos φ - yc - -yc) ^ 2
        = R ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hd2 : dist (topPt φ) c₂ ^ 2 ≤ R ^ 2 := by
    rw [dist_sq_eq, topPt, c₂, pt_zero, pt_one, pt_zero, pt_one]
    have hcalc : (R * Real.sin φ - 0) ^ 2 + (R * Real.cos φ - yc - yc) ^ 2
        = R ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) - 4 * yc * (R * Real.cos φ - yc) := by ring
    rw [hcalc, Real.sin_sq_add_cos_sq, mul_one]
    have hyc : (0 : ℝ) < yc := by norm_num [yc]
    nlinarith
  have hd1' : dist (topPt φ) c₁ = R := by
    nlinarith [dist_nonneg (x := topPt φ) (y := c₁), show (0 : ℝ) < R by norm_num [R]]
  have hd2' : dist (topPt φ) c₂ ≤ R := by
    nlinarith [dist_nonneg (x := topPt φ) (y := c₂), show (0 : ℝ) < R by norm_num [R]]
  rw [frontier_K_iff]
  exact ⟨⟨Metric.mem_closedBall.mpr hd1'.le, Metric.mem_closedBall.mpr hd2'⟩, Or.inl hd1'⟩

private lemma botPt_mem_frontier_K {ψ : ℝ} (hψ1 : -α ≤ ψ) (hψ2 : ψ ≤ α) :
    botPt ψ ∈ frontier K := by
  have habs : |ψ| ≤ α := abs_le.mpr ⟨hψ1, hψ2⟩
  have hcos_ge : Real.cos α ≤ Real.cos ψ := by
    rw [← Real.cos_abs ψ, ← Real.cos_abs α, abs_of_pos α_pos]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, by linarith [α_lt_half_pi, Real.pi_pos, habs]⟩
      ⟨α_pos.le, by linarith [α_lt_half_pi, Real.pi_pos]⟩ habs
  have hRcos : yc ≤ R * Real.cos ψ := by
    have : (0 : ℝ) < R := by norm_num [R]
    nlinarith [R_mul_cos_α]
  have hd2 : dist (botPt ψ) c₂ ^ 2 = R ^ 2 := by
    rw [dist_sq_eq, botPt, c₂, pt_zero, pt_one, pt_zero, pt_one]
    calc (-R * Real.sin ψ - 0) ^ 2 + (yc - R * Real.cos ψ - yc) ^ 2
        = R ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hd1 : dist (botPt ψ) c₁ ^ 2 ≤ R ^ 2 := by
    rw [dist_sq_eq, botPt, c₁, pt_zero, pt_one, pt_zero, pt_one]
    have hcalc : (-R * Real.sin ψ - 0) ^ 2 + (yc - R * Real.cos ψ - -yc) ^ 2
        = R ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) - 4 * yc * (R * Real.cos ψ - yc) := by ring
    rw [hcalc, Real.sin_sq_add_cos_sq, mul_one]
    have hyc : (0 : ℝ) < yc := by norm_num [yc]
    nlinarith
  have hd2' : dist (botPt ψ) c₂ = R := by
    nlinarith [dist_nonneg (x := botPt ψ) (y := c₂), show (0 : ℝ) < R by norm_num [R]]
  have hd1' : dist (botPt ψ) c₁ ≤ R := by
    nlinarith [dist_nonneg (x := botPt ψ) (y := c₁), show (0 : ℝ) < R by norm_num [R]]
  rw [frontier_K_iff]
  exact ⟨⟨Metric.mem_closedBall.mpr hd1', Metric.mem_closedBall.mpr hd2'.le⟩, Or.inr hd2'⟩

private lemma γ_image_eq_frontier_K : γ '' Set.Ico 0 2 = frontier K := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases h : t ≤ 1
    · rw [γ_Icc_zero_one ht.1 h]
      refine topPt_mem_frontier_K ?_ ?_ <;>
        nlinarith [α_pos, Real.cos_le_one (Real.pi * t), Real.neg_one_le_cos (Real.pi * t)]
    · rw [γ_Icc_one_two (le_of_not_ge h) ht.2.le]
      refine botPt_mem_frontier_K ?_ ?_ <;>
        nlinarith [α_pos, Real.cos_le_one (Real.pi * t), Real.neg_one_le_cos (Real.pi * t)]
  · intro hp
    rw [frontier_K_iff] at hp
    rcases hp with ⟨hpK, hbd⟩
    have hmem1 := hpK.1
    have hmem2 := hpK.2
    rw [mem_closedBall_iff, c₁, pt_zero, pt_one] at hmem1
    rw [mem_closedBall_iff, c₂, pt_zero, pt_one] at hmem2
    have hxsq : p 0 ^ 2 ≤ 1 := by
      have : p 0 ^ 2 + yc ^ 2 ≤ R ^ 2 := by nlinarith
      norm_num [yc, R] at this
      linarith
    have hxle : -1 ≤ p 0 ∧ p 0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hdiv_bd : -(15 / 17 : ℝ) ≤ p 0 / R ∧ p 0 / R ≤ 15 / 17 := by
      constructor <;> [rw [le_div_iff₀ (by norm_num [R])]; rw [div_le_iff₀ (by norm_num [R])]] <;>
        norm_num [R] <;> linarith
    let φ : ℝ := Real.arcsin (p 0 / R)
    have hφ_le_α : φ ≤ α := by
      have : p 0 / R ≤ Real.sin α := by rw [sin_α]; exact hdiv_bd.2
      calc φ = Real.arcsin (p 0 / R) := rfl
        _ ≤ Real.arcsin (Real.sin α) := Real.arcsin_le_arcsin this
        _ = α := Real.arcsin_sin (by linarith [α_pos, α_lt_half_pi, Real.pi_pos])
            (by linarith [α_lt_half_pi, Real.pi_pos])
    have hα_le_φ : -α ≤ φ := by
      have : Real.sin (-α) ≤ p 0 / R := by rw [Real.sin_neg, sin_α]; exact hdiv_bd.1
      calc -α = Real.arcsin (Real.sin (-α)) :=
          (Real.arcsin_sin (by linarith [α_lt_half_pi, Real.pi_pos])
            (by linarith [α_pos, α_lt_half_pi, Real.pi_pos])).symm
        _ ≤ Real.arcsin (p 0 / R) := Real.arcsin_le_arcsin this
    have hsinφ : R * Real.sin φ = p 0 := by
      rw [show φ = Real.arcsin (p 0 / R) from rfl, Real.sin_arcsin (by linarith) (by linarith)]
      field_simp [show R ≠ 0 by norm_num [R]]
    have hcosφ_sq : (R * Real.cos φ) ^ 2 = R ^ 2 - p 0 ^ 2 := by
      rw [mul_pow]
      nlinarith [Real.sin_sq_add_cos_sq φ, hsinφ]
    have hcosφ_pos : 0 ≤ R * Real.cos φ := by
      refine mul_nonneg (by norm_num [R]) ?_
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [α_lt_half_pi, hα_le_φ],
        by linarith [α_lt_half_pi, hφ_le_α]⟩
    rcases hbd with hd1 | hd2
    · have hdsq1 : (p 0 - 0) ^ 2 + (p 1 + yc) ^ 2 = R ^ 2 := by
        rw [← hd1, dist_sq_eq, c₁, pt_zero, pt_one]; ring
      have hy_nonneg : 0 ≤ p 1 := by
        have hdsq2 : (p 0 - 0) ^ 2 + (p 1 - yc) ^ 2 ≤ R ^ 2 := by
          simpa using hmem2
        have hyc : (0 : ℝ) < yc := by norm_num [yc]
        nlinarith
      have hy_eq : p 1 + yc = R * Real.cos φ := by
        have : (p 1 + yc) ^ 2 = (R * Real.cos φ) ^ 2 := by linarith
        nlinarith [show 0 ≤ p 1 + yc by norm_num [yc] at *; linarith]
      have hp_eq : p = topPt φ := pt_ext hsinφ.symm (by rw [topPt, pt_one]; linarith)
      let t : ℝ := Real.arccos (-φ / α) / Real.pi
      have ht_bd : -1 ≤ -φ / α ∧ -φ / α ≤ 1 := by
        constructor <;> [rw [le_div_iff₀ α_pos]; rw [div_le_iff₀ α_pos]] <;> linarith
      have ht_mem : t ∈ Set.Ico 0 2 :=
        ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
          lt_of_le_of_lt ((div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)) (by norm_num)⟩
      have ht_le1 : t ≤ 1 := (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)
      refine ⟨t, ht_mem, ?_⟩
      rw [γ_Icc_zero_one ht_mem.1 ht_le1, hp_eq]
      congr 1
      have hcos_eq : Real.cos (Real.pi * t) = -φ / α := by
        have : Real.pi * t = Real.arccos (-φ / α) := by
          dsimp only [t]; field_simp [Real.pi_pos.ne']
        rw [this, Real.cos_arccos ht_bd.1 ht_bd.2]
      rw [hcos_eq]
      field_simp [α_pos.ne']
    · have hdsq2 : (p 0 - 0) ^ 2 + (p 1 - yc) ^ 2 = R ^ 2 := by
        rw [← hd2, dist_sq_eq, c₂, pt_zero, pt_one]
      have hy_nonpos : p 1 ≤ 0 := by
        have hdsq1 : (p 0 - 0) ^ 2 + (p 1 + yc) ^ 2 ≤ R ^ 2 := by
          simpa using hmem1
        have hyc : (0 : ℝ) < yc := by norm_num [yc]
        nlinarith
      have hy_eq : yc - p 1 = R * Real.cos φ := by
        have : (yc - p 1) ^ 2 = (R * Real.cos φ) ^ 2 := by linarith
        nlinarith [show 0 ≤ yc - p 1 by norm_num [yc] at *; linarith]
      let ψ : ℝ := -φ
      have hψ_bd : -α ≤ ψ ∧ ψ ≤ α := ⟨by linarith, by linarith⟩
      have hp_eq : p = botPt ψ := by
        refine pt_ext ?_ ?_
        · rw [botPt, pt_zero, show ψ = -φ from rfl, Real.sin_neg]; linarith
        · rw [botPt, pt_one, show ψ = -φ from rfl, Real.cos_neg]; linarith
      by_cases hψ_eq : ψ = α
      · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
        rw [γ_Icc_zero_one le_rfl (by norm_num), mul_zero, Real.cos_zero,
          topPt_botPt_at_boundary (Or.inl rfl), mul_one, hp_eq, hψ_eq]
      · have hψ_lt : ψ < α := lt_of_le_of_ne hψ_bd.2 hψ_eq
        let t : ℝ := 1 + Real.arccos (-ψ / α) / Real.pi
        have hdiv_bd' : -1 < -ψ / α ∧ -ψ / α ≤ 1 := by
          constructor <;> [rw [lt_div_iff₀ α_pos]; rw [div_le_iff₀ α_pos]] <;> linarith
        have harc_lt : Real.arccos (-ψ / α) < Real.pi := by
          have : -Real.cos 0 < -ψ / α := by simpa using hdiv_bd'.1
          by_contra hge
          have heq_pi : Real.arccos (-ψ / α) = Real.pi :=
            le_antisymm (Real.arccos_le_pi _) (le_of_not_gt hge)
          have hcos_eq := congrArg Real.cos heq_pi
          rw [Real.cos_arccos hdiv_bd'.1.le hdiv_bd'.2, Real.cos_pi] at hcos_eq
          linarith
        have ht_mem : t ∈ Set.Ico 0 2 := by
          constructor
          · have := div_nonneg (Real.arccos_nonneg (-ψ / α)) Real.pi_pos.le
            linarith
          · have : Real.arccos (-ψ / α) / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr harc_lt
            linarith
        have ht_ge1 : 1 ≤ t := by
          have := div_nonneg (Real.arccos_nonneg (-ψ / α)) Real.pi_pos.le
          linarith
        refine ⟨t, ht_mem, ?_⟩
        rw [γ_Icc_one_two ht_ge1 ht_mem.2.le, hp_eq]
        congr 1
        have hcos_eq : Real.cos (Real.pi * t) = ψ / α := by
          have : Real.pi * t = Real.arccos (-ψ / α) + Real.pi := by
            dsimp only [t]; field_simp [Real.pi_pos.ne']; ring
          rw [this, Real.cos_add_pi, Real.cos_arccos hdiv_bd'.1.le hdiv_bd'.2]
          ring
        rw [hcos_eq]
        field_simp [α_pos.ne']

private lemma K_nonempty : K.Nonempty :=
  ⟨pt 0 0, interior_subset zero_mem_interior_K⟩

private lemma inner_image_bddAbove (u : EuclideanSpace ℝ (Fin 2)) :
    BddAbove ((fun x => ⟪x, u⟫) '' K) :=
  (K_compact.image (continuous_id.inner continuous_const)).bddAbove

private lemma inner_image_bddBelow (u : EuclideanSpace ℝ (Fin 2)) :
    BddBelow ((fun x => ⟪x, u⟫) '' K) :=
  (K_compact.image (continuous_id.inner continuous_const)).bddBelow

private lemma width_nonneg (u : EuclideanSpace ℝ (Fin 2)) : 0 ≤ width K u := by
  obtain ⟨x₀, hx₀⟩ := K_nonempty
  have h1 : sInf ((fun x => ⟪x, u⟫) '' K) ≤ ⟪x₀, u⟫ :=
    csInf_le (inner_image_bddBelow u) ⟨x₀, hx₀, rfl⟩
  have h2 : ⟪x₀, u⟫ ≤ sSup ((fun x => ⟪x, u⟫) '' K) :=
    le_csSup (inner_image_bddAbove u) ⟨x₀, hx₀, rfl⟩
  rw [width]
  linarith

private lemma width_le_two_R (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    width K u.val ≤ 2 * R := by
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.prop
  have hsup : sSup ((fun x => ⟪x, u.val⟫) '' K) ≤ ⟪c₁, u.val⟫ + R := by
    refine csSup_le (Set.Nonempty.image _ K_nonempty) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x - c₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.1
    have hcs : ⟪x - c₁, u.val⟫ ≤ ‖x - c₁‖ * ‖u.val‖ := real_inner_le_norm _ _
    have hid : ⟪x, u.val⟫ = ⟪c₁, u.val⟫ + ⟪x - c₁, u.val⟫ := by
      rw [← inner_add_left]; congr 1; abel
    rw [hu, mul_one] at hcs
    linarith
  have hinf : ⟪c₁, u.val⟫ - R ≤ sInf ((fun x => ⟪x, u.val⟫) '' K) := by
    refine le_csInf (Set.Nonempty.image _ K_nonempty) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖c₁ - x‖ ≤ R := by
      rw [← dist_eq_norm, dist_comm]
      exact Metric.mem_closedBall.mp hx.1
    have hcs : ⟪c₁ - x, u.val⟫ ≤ ‖c₁ - x‖ * ‖u.val‖ := real_inner_le_norm _ _
    have hid : ⟪x, u.val⟫ = ⟪c₁, u.val⟫ - ⟪c₁ - x, u.val⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [hu, mul_one] at hcs
    linarith
  rw [width]
  linarith

private lemma maxWidth_ge_two : 2 ≤ maxWidth K := by
  let u₁ : EuclideanSpace ℝ (Fin 2) := pt 1 0
  have hu₁ : u₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hns : ‖u₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [u₁, pt_zero, pt_one]
    nlinarith [norm_nonneg u₁]
  have hm1 : pt (-1) 0 ∈ K := by
    refine ⟨(mem_closedBall_iff _ _).mpr ?_, (mem_closedBall_iff _ _).mpr ?_⟩ <;>
      simp [pt_zero, pt_one, c₁, c₂, yc, R] <;> norm_num
  have hp1 : pt 1 0 ∈ K := by
    refine ⟨(mem_closedBall_iff _ _).mpr ?_, (mem_closedBall_iff _ _).mpr ?_⟩ <;>
      simp [pt_zero, pt_one, c₁, c₂, yc, R] <;> norm_num
  have hw : 2 ≤ width K u₁ := by
    have hs : 1 ≤ sSup ((fun x => ⟪x, u₁⟫) '' K) := by
      have h := le_csSup (inner_image_bddAbove u₁) ⟨pt 1 0, hp1, rfl⟩
      dsimp only [u₁] at h
      rw [inner_eq, pt_zero, pt_one] at h
      linarith
    have hi : sInf ((fun x => ⟪x, u₁⟫) '' K) ≤ -1 := by
      have h := csInf_le (inner_image_bddBelow u₁) ⟨pt (-1) 0, hm1, rfl⟩
      dsimp only [u₁] at h
      rw [inner_eq, pt_zero, pt_one, pt_zero, pt_one] at h
      linarith
    rw [width]
    linarith
  have hbdd : BddAbove (Set.range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => width K u.val) :=
    ⟨2 * R, by rintro _ ⟨u, rfl⟩; exact width_le_two_R u⟩
  exact le_trans hw (le_ciSup hbdd ⟨u₁, hu₁⟩)

private lemma minWidth_le_six_fifths : minWidth K ≤ 6 / 5 := by
  let u₂ : EuclideanSpace ℝ (Fin 2) := pt 0 1
  have hu₂ : u₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hns : ‖u₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [u₂, pt_zero, pt_one]
    nlinarith [norm_nonneg u₂]
  have hw : width K u₂ ≤ 6 / 5 := by
    have hs : sSup ((fun x => ⟪x, u₂⟫) '' K) ≤ 3 / 5 := by
      refine csSup_le (Set.Nonempty.image _ K_nonempty) ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 := (mem_closedBall_iff x c₁).mp hx.1
      rw [c₁, pt_zero, pt_one] at h1
      have hy : (x 1 + yc) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (x 0)]
      have hle : x 1 + yc ≤ R := by norm_num [R] at *; nlinarith
      dsimp only [u₂]
      rw [inner_eq, pt_zero, pt_one]
      norm_num [yc, R] at *
      linarith
    have hi : -(3 / 5 : ℝ) ≤ sInf ((fun x => ⟪x, u₂⟫) '' K) := by
      refine le_csInf (Set.Nonempty.image _ K_nonempty) ?_
      rintro _ ⟨x, hx, rfl⟩
      have h2 := (mem_closedBall_iff x c₂).mp hx.2
      rw [c₂, pt_zero, pt_one] at h2
      have hy : (x 1 - yc) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (x 0)]
      have hge : -R ≤ x 1 - yc := by norm_num [R] at *; nlinarith
      dsimp only [u₂]
      rw [inner_eq, pt_zero, pt_one]
      norm_num [yc, R] at *
      linarith
    rw [width]
    linarith
  have hbdd : BddBelow (Set.range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => width K u.val) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact width_nonneg u.val⟩
  exact le_trans (ciInf_le hbdd ⟨u₂, hu₂⟩) hw

private lemma γ_add_one (t : ℝ) : γ (t + 1) = -γ t := by
  have hs : Real.sin (Real.pi * (t + 1)) = -Real.sin (Real.pi * t) := by
    rw [mul_add, mul_one, Real.sin_add_pi]
  have hc : Real.cos (Real.pi * (t + 1)) = -Real.cos (Real.pi * t) := by
    rw [mul_add, mul_one, Real.cos_add_pi]
  by_cases h : Real.sin (Real.pi * t) = 0
  · have hsq : Real.cos (Real.pi * t) ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    have hc1 : Real.cos (Real.pi * t) = 1 ∨ Real.cos (Real.pi * t) = -1 := sq_eq_one_iff.mp hsq
    have h1 : γ (t + 1) = topPt (-α * (-Real.cos (Real.pi * t))) := by
      rw [γ, hs, hc, h, neg_zero, if_pos le_rfl]
    have h2 : γ t = topPt (-α * Real.cos (Real.pi * t)) := by
      rw [γ, h, if_pos le_rfl]
    rw [h1, h2]
    rcases hc1 with hc_eq | hc_eq
    · apply pt_ext <;> simp [topPt, pt_zero, pt_one, hc_eq, Real.sin_neg, R_mul_sin_α, R_mul_cos_α]
    · apply pt_ext <;> simp [topPt, pt_zero, pt_one, hc_eq, Real.sin_neg, R_mul_sin_α, R_mul_cos_α]
  · by_cases hp : 0 < Real.sin (Real.pi * t)
    · have hn : ¬ (0 ≤ -Real.sin (Real.pi * t)) := by linarith
      have h1 : γ (t + 1) = botPt (α * (-Real.cos (Real.pi * t))) := by
        rw [γ, hs, hc, if_neg hn]
      have h2 : γ t = topPt (-α * Real.cos (Real.pi * t)) := by
        rw [γ, if_pos hp.le]
      rw [h1, h2]
      apply pt_ext <;> simp [topPt, botPt, pt_zero, pt_one, mul_neg]
    · have hp' : Real.sin (Real.pi * t) < 0 := lt_of_le_of_ne (le_of_not_gt hp) h
      have hn1 : ¬ (0 ≤ Real.sin (Real.pi * t)) := not_le_of_gt hp'
      have hp2 : 0 ≤ -Real.sin (Real.pi * t) := by linarith
      have h1 : γ (t + 1) = topPt (-α * (-Real.cos (Real.pi * t))) := by
        rw [γ, hs, hc, if_pos hp2]
      have h2 : γ t = botPt (α * Real.cos (Real.pi * t)) := by
        rw [γ, if_neg hn1]
      rw [h1, h2]
      apply pt_ext <;> simp [topPt, botPt, pt_zero, pt_one, mul_neg]

private lemma γ_one_sub (t : ℝ) : γ (1 - t) = reflX (γ t) := by
  have hs : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  have hc : Real.cos (Real.pi * (1 - t)) = -Real.cos (Real.pi * t) := by
    rw [mul_sub, mul_one, Real.cos_pi_sub]
  by_cases hp : 0 ≤ Real.sin (Real.pi * t)
  · simp only [γ, hs, hc, hp, ↓reduceIte]
    apply pt_ext <;> simp [reflX, topPt, pt_zero, pt_one, mul_neg, Real.sin_neg, Real.cos_neg]
  · simp only [γ, hs, hc, hp, ↓reduceIte]
    apply pt_ext <;> simp [reflX, botPt, pt_zero, pt_one, mul_neg, Real.sin_neg, Real.cos_neg]

private lemma dist_reflX (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (reflX p) (reflX q) = dist p q := by
  have hsq : dist (reflX p) (reflX q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq, reflX, reflX, pt_zero, pt_one, pt_zero, pt_one]
    ring
  nlinarith [dist_nonneg (x := reflX p) (y := reflX q), dist_nonneg (x := p) (y := q)]

private lemma monotoneOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf1 : MonotoneOn f (Set.Icc a b)) (hf2 : MonotoneOn f (Set.Icc b c)) :
    MonotoneOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_total y b with hyb | hby
  · exact hf1 ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_total x b with hxb | hbx
    · exact (hf1 ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb).trans (hf2 ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby)
    · exact hf2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy, hy.2⟩ hxy

private lemma antitoneOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf1 : AntitoneOn f (Set.Icc a b)) (hf2 : AntitoneOn f (Set.Icc b c)) :
    AntitoneOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_total y b with hyb | hby
  · exact hf1 ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_total x b with hxb | hbx
    · exact (hf2 ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby).trans (hf1 ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb)
    · exact hf2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy, hy.2⟩ hxy

private lemma dist_sq_topPt (φ₀ φ : ℝ) :
    dist (topPt φ₀) (topPt φ) ^ 2 = 2 * R ^ 2 * (1 - Real.cos (φ - φ₀)) := by
  rw [dist_sq_eq, topPt, topPt, pt_zero, pt_one, pt_zero, pt_one]
  calc (R * Real.sin φ₀ - R * Real.sin φ) ^ 2 + (R * Real.cos φ₀ - yc - (R * Real.cos φ - yc)) ^ 2
      = R ^ 2 * ((Real.sin φ ^ 2 + Real.cos φ ^ 2) + (Real.sin φ₀ ^ 2 + Real.cos φ₀ ^ 2)
          - 2 * (Real.cos φ * Real.cos φ₀ + Real.sin φ * Real.sin φ₀)) := by ring
    _ = R ^ 2 * (1 + 1 - 2 * Real.cos (φ - φ₀)) := by
        rw [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq φ₀, ← Real.cos_sub]
    _ = 2 * R ^ 2 * (1 - Real.cos (φ - φ₀)) := by ring

private lemma monotoneOn_cos_Icc_neg_pi_zero :
    MonotoneOn Real.cos (Set.Icc (-Real.pi) 0) := by
  intro x hx y hy hxy
  rw [← Real.cos_neg x, ← Real.cos_neg y]
  exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

private lemma unimodal_half {t₀ : ℝ} (ht0 : 0 ≤ t₀) (hthalf : t₀ ≤ 1 / 2) :
    UnimodalOn (fun s => dist (γ t₀) (γ (t₀ + s))) 0 2 := by
  let f : ℝ → ℝ := fun s => dist (γ t₀) (γ (t₀ + s))
  let φ₀ : ℝ := -α * Real.cos (Real.pi * t₀)
  have hγt0 : γ t₀ = topPt φ₀ := γ_Icc_zero_one ht0 (by linarith)
  have hφ₀_le0 : φ₀ ≤ 0 := by
    have hcos_nn : 0 ≤ Real.cos (Real.pi * t₀) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith only [Real.pi_pos, ht0], by nlinarith only [Real.pi_pos, hthalf]⟩
    dsimp only [φ₀]
    nlinarith only [α_pos, hcos_nn]
  have hα_le_φ₀ : -α ≤ φ₀ := by
    dsimp only [φ₀]
    have hc := Real.cos_le_one (Real.pi * t₀)
    nlinarith only [α_pos, hc]
  have hpiece1 : MonotoneOn f (Set.Icc 0 (1 - t₀)) := by
    intro s₁ hs₁ s₂ hs₂ hs12
    refine dist_le_of_sq_le ?_
    change dist (γ t₀) (γ (t₀ + s₁)) ^ 2 ≤ dist (γ t₀) (γ (t₀ + s₂)) ^ 2
    rw [hγt0, γ_Icc_zero_one (by linarith [hs₁.1]) (by linarith [hs₁.2]),
      γ_Icc_zero_one (by linarith [hs₂.1]) (by linarith [hs₂.2]),
      dist_sq_topPt, dist_sq_topPt]
    have hR : 0 ≤ 2 * R ^ 2 := by positivity
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) hR
    have ht1 : Real.pi * (t₀ + s₁) ∈ Set.Icc 0 Real.pi :=
      ⟨by nlinarith only [Real.pi_pos, ht0, hs₁.1], by nlinarith only [Real.pi_pos, hs₁.2]⟩
    have ht2 : Real.pi * (t₀ + s₂) ∈ Set.Icc 0 Real.pi :=
      ⟨by nlinarith only [Real.pi_pos, ht0, hs₂.1], by nlinarith only [Real.pi_pos, hs₂.2]⟩
    have hc1 : Real.cos (Real.pi * (t₀ + s₁)) ≤ Real.cos (Real.pi * t₀) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by nlinarith only [Real.pi_pos, ht0], by nlinarith only [Real.pi_pos, hthalf]⟩
        ht1 (by nlinarith only [Real.pi_pos, hs₁.1])
    have hc2 : Real.cos (Real.pi * (t₀ + s₂)) ≤ Real.cos (Real.pi * (t₀ + s₁)) :=
      Real.strictAntiOn_cos.antitoneOn ht1 ht2 (by nlinarith only [Real.pi_pos, hs12])
    have hdiff1 : -α * Real.cos (Real.pi * (t₀ + s₁)) - φ₀ ∈ Set.Icc 0 Real.pi := by
      have hnc1 := Real.neg_one_le_cos (Real.pi * (t₀ + s₁))
      constructor
      · dsimp only [φ₀]; nlinarith only [α_pos, hc1]
      · have hle : -α * Real.cos (Real.pi * (t₀ + s₁)) ≤ α := by nlinarith only [α_pos, hnc1]
        linarith only [α_lt_half_pi, Real.pi_pos, hα_le_φ₀, hle]
    have hdiff2 : -α * Real.cos (Real.pi * (t₀ + s₂)) - φ₀ ∈ Set.Icc 0 Real.pi := by
      have hnc2 := Real.neg_one_le_cos (Real.pi * (t₀ + s₂))
      constructor
      · dsimp only [φ₀]; nlinarith only [α_pos, hc1, hc2]
      · have hle : -α * Real.cos (Real.pi * (t₀ + s₂)) ≤ α := by nlinarith only [α_pos, hnc2]
        linarith only [α_lt_half_pi, Real.pi_pos, hα_le_φ₀, hle]
    exact Real.strictAntiOn_cos.antitoneOn hdiff1 hdiff2 (by nlinarith only [α_pos, hc2])
  have hpiece3 : AntitoneOn f (Set.Icc (2 - t₀) 2) := by
    intro s₁ hs₁ s₂ hs₂ hs12
    refine dist_le_of_sq_le ?_
    change dist (γ t₀) (γ (t₀ + s₂)) ^ 2 ≤ dist (γ t₀) (γ (t₀ + s₁)) ^ 2
    have hp1 : γ (t₀ + s₁) = γ (t₀ + s₁ - 2) := by
      simpa [show t₀ + s₁ - 2 + 2 = t₀ + s₁ by ring] using γ_periodic (t₀ + s₁ - 2)
    have hp2 : γ (t₀ + s₂) = γ (t₀ + s₂ - 2) := by
      simpa [show t₀ + s₂ - 2 + 2 = t₀ + s₂ by ring] using γ_periodic (t₀ + s₂ - 2)
    rw [hp1, hp2, hγt0,
      γ_Icc_zero_one (by linarith [hs₂.1]) (by linarith [hs₂.2, hthalf]),
      γ_Icc_zero_one (by linarith [hs₁.1]) (by linarith [hs₁.2, hthalf]),
      dist_sq_topPt, dist_sq_topPt]
    have hR : 0 ≤ 2 * R ^ 2 := by positivity
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) hR
    have hu1 : Real.pi * (t₀ + s₁ - 2) ∈ Set.Icc 0 Real.pi :=
      ⟨by nlinarith only [Real.pi_pos, hs₁.1], by nlinarith only [Real.pi_pos, hs₁.2, hthalf]⟩
    have hu2 : Real.pi * (t₀ + s₂ - 2) ∈ Set.Icc 0 Real.pi :=
      ⟨by nlinarith only [Real.pi_pos, hs₂.1], by nlinarith only [Real.pi_pos, hs₂.2, hthalf]⟩
    have hc2 : Real.cos (Real.pi * t₀) ≤ Real.cos (Real.pi * (t₀ + s₂ - 2)) :=
      Real.strictAntiOn_cos.antitoneOn hu2
        ⟨by nlinarith only [Real.pi_pos, ht0], by nlinarith only [Real.pi_pos, hthalf]⟩
        (by nlinarith only [Real.pi_pos, hs₂.2])
    have hc12 : Real.cos (Real.pi * (t₀ + s₂ - 2)) ≤ Real.cos (Real.pi * (t₀ + s₁ - 2)) :=
      Real.strictAntiOn_cos.antitoneOn hu1 hu2 (by nlinarith only [Real.pi_pos, hs12])
    have hdiff1 : -α * Real.cos (Real.pi * (t₀ + s₁ - 2)) - φ₀ ∈ Set.Icc (-Real.pi) 0 := by
      have hc_le := Real.cos_le_one (Real.pi * (t₀ + s₁ - 2))
      constructor
      · have hge : -α ≤ -α * Real.cos (Real.pi * (t₀ + s₁ - 2)) := by nlinarith only [α_pos, hc_le]
        linarith only [α_lt_half_pi, Real.pi_pos, hφ₀_le0, hge]
      · dsimp only [φ₀]; nlinarith only [α_pos, hc2, hc12]
    have hdiff2 : -α * Real.cos (Real.pi * (t₀ + s₂ - 2)) - φ₀ ∈ Set.Icc (-Real.pi) 0 := by
      have hc_le := Real.cos_le_one (Real.pi * (t₀ + s₂ - 2))
      constructor
      · have hge : -α ≤ -α * Real.cos (Real.pi * (t₀ + s₂ - 2)) := by nlinarith only [α_pos, hc_le]
        linarith only [α_lt_half_pi, Real.pi_pos, hφ₀_le0, hge]
      · dsimp only [φ₀]; nlinarith only [α_pos, hc2]
    exact monotoneOn_cos_Icc_neg_pi_zero hdiff1 hdiff2 (by nlinarith only [α_pos, hc12])
  -- Polar coordinates of `γ t₀ - c₂` for Piece 2 (`t₀ + s ∈ [1, 2]`):
  let x₀ : ℝ := (γ t₀) 0
  let y₀ : ℝ := (γ t₀) 1
  have hx₀_nonpos : x₀ ≤ 0 := by
    rw [show x₀ = (γ t₀) 0 from rfl, hγt0, topPt, pt_zero]
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hφ₀_le0
      (by linarith [α_lt_half_pi, Real.pi_pos, hα_le_φ₀])
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num [R]) this
  have hx₀_ge_m1 : -1 ≤ x₀ := by
    rw [show x₀ = (γ t₀) 0 from rfl, hγt0, topPt, pt_zero]
    have hsge : Real.sin (-α) ≤ Real.sin φ₀ :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [α_lt_half_pi, Real.pi_pos], by linarith [α_pos, α_lt_half_pi, Real.pi_pos]⟩
        ⟨by linarith [α_lt_half_pi, Real.pi_pos, hα_le_φ₀],
          by linarith [α_lt_half_pi, Real.pi_pos, hφ₀_le0]⟩ hα_le_φ₀
    rw [Real.sin_neg] at hsge
    have : (0 : ℝ) < R := by norm_num [R]
    nlinarith [R_mul_sin_α]
  have hy₀_nonneg : 0 ≤ y₀ := by
    rw [show y₀ = (γ t₀) 1 from rfl, hγt0, topPt, pt_one]
    have habs₀ : |φ₀| ≤ α := abs_le.mpr ⟨hα_le_φ₀, by linarith [α_pos]⟩
    have hcos_ge : Real.cos α ≤ Real.cos φ₀ := by
      rw [← Real.cos_abs φ₀, ← Real.cos_abs α, abs_of_pos α_pos]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, by linarith [α_lt_half_pi, Real.pi_pos, habs₀]⟩
        ⟨α_pos.le, by linarith [α_lt_half_pi, Real.pi_pos]⟩ habs₀
    have : (0 : ℝ) < R := by norm_num [R]
    nlinarith only [this, hcos_ge, R_mul_cos_α]
  have hcircle0 : x₀ ^ 2 + (y₀ + yc) ^ 2 = R ^ 2 := by
    have := dist_sq_eq (γ t₀) c₁
    have ht0K := topPt_mem_frontier_K hα_le_φ₀ (by linarith [α_pos])
    rw [← hγt0, frontier_K_iff] at ht0K
    rw [show x₀ = (γ t₀) 0 from rfl, show y₀ = (γ t₀) 1 from rfl]
    have hdsq : (γ t₀ 0 - 0) ^ 2 + (γ t₀ 1 + yc) ^ 2 = R ^ 2 := by
      have hd_c1 : dist (topPt φ₀) c₁ ^ 2 = R ^ 2 := by
        rw [dist_sq_eq, topPt, c₁, pt_zero, pt_one, pt_zero, pt_one]
        calc (R * Real.sin φ₀ - 0) ^ 2 + (R * Real.cos φ₀ - yc - -yc) ^ 2
            = R ^ 2 * (Real.sin φ₀ ^ 2 + Real.cos φ₀ ^ 2) := by ring
          _ = R ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      rw [hγt0]; simpa [dist_sq_eq, c₁, pt_zero, pt_one] using hd_c1
    linarith
  let r : ℝ := Real.sqrt (x₀ ^ 2 + (y₀ - yc) ^ 2)
  have hr_pos : 0 < r := by
    refine Real.sqrt_pos.mpr ?_
    have hne : 0 < x₀ ^ 2 + (y₀ - yc) ^ 2 := by
      by_contra hle
      have hx0 : x₀ = 0 := by nlinarith
      have hy0 : y₀ = yc := by nlinarith
      rw [hx0, hy0] at hcircle0
      norm_num [yc, R] at hcircle0
    exact hne
  have hr_sq : r ^ 2 = x₀ ^ 2 + (y₀ - yc) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hline : 15 * (yc - y₀) ≤ 8 * (-x₀) := by
    have hpoly : (15 * x₀) ^ 2 + (15 * y₀ + 8) ^ 2 = 289 := by
      have : (15 * x₀) ^ 2 + (15 * y₀ + 15 * yc) ^ 2 = (15 * R) ^ 2 := by
        nlinarith only [hcircle0]
      norm_num [yc, R] at this
      linarith
    have hsq_diff : (15 * y₀ + 8) ^ 2 - (8 * x₀ + 16) ^ 2 = (1 + x₀) * (33 - 289 * x₀) := by
      nlinarith only [hpoly]
    have hnn : 0 ≤ (1 + x₀) * (33 - 289 * x₀) :=
      mul_nonneg (by linarith only [hx₀_ge_m1]) (by linarith only [hx₀_nonpos])
    have hpos1 : 0 ≤ 15 * y₀ + 8 := by linarith only [hy₀_nonneg]
    have hpos2 : 0 ≤ 8 * x₀ + 16 := by linarith only [hx₀_ge_m1]
    have hle : 8 * x₀ + 16 ≤ 15 * y₀ + 8 := by nlinarith only [hsq_diff, hnn, hpos1, hpos2]
    norm_num [yc]
    linarith only [hle]
  let ψ₀ : ℝ := -Real.arccos ((y₀ - yc) / r)
  have hquot_bd : -(8 / 17 : ℝ) ≤ (y₀ - yc) / r ∧ (y₀ - yc) / r ≤ 1 := by
    constructor
    · rw [le_div_iff₀ hr_pos]
      by_cases hyc : 0 ≤ y₀ - yc
      · nlinarith only [hr_pos, hyc]
      · have hyc' : 0 < yc - y₀ := by linarith only [hyc]
        have hsq1 : (17 * (yc - y₀)) ^ 2 ≤ (8 * r) ^ 2 := by
          have h225 : 225 * (yc - y₀) ^ 2 ≤ 64 * x₀ ^ 2 := by
            nlinarith only [hline, hyc', hx₀_nonpos]
          nlinarith only [h225, hr_sq]
        nlinarith only [hsq1, hyc', hr_pos]
    · rw [div_le_iff₀ hr_pos]
      have hle_sq : (y₀ - yc) ^ 2 ≤ r ^ 2 := by nlinarith only [hr_sq, sq_nonneg x₀]
      nlinarith only [hle_sq, hr_pos]
  have hψ₀_le0 : ψ₀ ≤ 0 := by
    dsimp only [ψ₀]; linarith [Real.arccos_nonneg ((y₀ - yc) / r)]
  have hψ₀_ge : -(Real.pi - α) ≤ ψ₀ := by
    have hle : Real.arccos ((y₀ - yc) / r) ≤ Real.arccos (-8 / 17) :=
      Real.arccos_le_arccos (by linarith [hquot_bd.1])
    have hneg : Real.arccos (-8 / 17 : ℝ) = Real.pi - α := by
      dsimp only [α]
      rw [show (-8 / 17 : ℝ) = -(8 / 17) by norm_num, Real.arccos_neg]
    dsimp only [ψ₀]
    linarith
  have hrcos : r * Real.cos ψ₀ = y₀ - yc := by
    dsimp only [ψ₀]
    rw [Real.cos_neg, Real.cos_arccos (by linarith [hquot_bd.1]) hquot_bd.2]
    field_simp [hr_pos.ne']
  have hrsin : r * Real.sin ψ₀ = x₀ := by
    dsimp only [ψ₀]
    rw [Real.sin_neg, Real.sin_arccos]
    have hsqrt : Real.sqrt (1 - ((y₀ - yc) / r) ^ 2) = -x₀ / r := by
      rw [Real.sqrt_eq_iff_eq_sq]
      · field_simp [hr_pos.ne']
        linarith only [hr_sq]
      · have hq_abs : ((y₀ - yc) / r) ^ 2 ≤ 1 := by
          nlinarith only [hquot_bd]
        linarith only [hq_abs]
      · exact div_nonneg (by linarith only [hx₀_nonpos]) hr_pos.le
    rw [hsqrt]
    field_simp [hr_pos.ne']
  have hdist_bot : ∀ ψ : ℝ, dist (γ t₀) (botPt ψ) ^ 2 =
      r ^ 2 + R ^ 2 + 2 * R * r * Real.cos (ψ - ψ₀) := by
    intro ψ
    rw [dist_sq_eq, botPt, pt_zero, pt_one]
    change (x₀ - -R * Real.sin ψ) ^ 2 + (y₀ - (yc - R * Real.cos ψ)) ^ 2 =
      r ^ 2 + R ^ 2 + 2 * R * r * Real.cos (ψ - ψ₀)
    have htrig : r * Real.cos (ψ - ψ₀) = x₀ * Real.sin ψ + (y₀ - yc) * Real.cos ψ := by
      rw [Real.cos_sub]
      linear_combination (Real.cos ψ) * hrcos + (Real.sin ψ) * hrsin
    calc (x₀ - -R * Real.sin ψ) ^ 2 + (y₀ - (yc - R * Real.cos ψ)) ^ 2
        = (x₀ ^ 2 + (y₀ - yc) ^ 2) + R ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2)
            + 2 * R * (x₀ * Real.sin ψ + (y₀ - yc) * Real.cos ψ) := by ring
      _ = r ^ 2 + R ^ 2 + 2 * R * (r * Real.cos (ψ - ψ₀)) := by
          rw [hr_sq, Real.sin_sq_add_cos_sq, mul_one, htrig]
      _ = r ^ 2 + R ^ 2 + 2 * R * r * Real.cos (ψ - ψ₀) := by ring
  have hcos_inc_on : ∀ {a b : ℝ}, 1 - t₀ ≤ a → b ≤ 2 - t₀ →
      MonotoneOn (fun s => α * Real.cos (Real.pi * (t₀ + s))) (Set.Icc a b) := by
    intro a b ha hb s₁ hs₁ s₂ hs₂ hs12
    refine mul_le_mul_of_nonneg_left ?_ α_pos.le
    have hu1 : Real.pi * (t₀ + s₁ - 1) ∈ Set.Icc 0 Real.pi :=
      ⟨by nlinarith only [Real.pi_pos, ha, hs₁.1], by nlinarith only [Real.pi_pos, hb, hs₁.2]⟩
    have hu2 : Real.pi * (t₀ + s₂ - 1) ∈ Set.Icc 0 Real.pi :=
      ⟨by nlinarith only [Real.pi_pos, ha, hs₂.1], by nlinarith only [Real.pi_pos, hb, hs₂.2]⟩
    have hc : Real.cos (Real.pi * (t₀ + s₂ - 1)) ≤ Real.cos (Real.pi * (t₀ + s₁ - 1)) :=
      Real.strictAntiOn_cos.antitoneOn hu1 hu2 (by nlinarith only [Real.pi_pos, hs12])
    have he1 : Real.cos (Real.pi * (t₀ + s₁)) = -Real.cos (Real.pi * (t₀ + s₁ - 1)) := by
      have : Real.pi * (t₀ + s₁) = Real.pi * (t₀ + s₁ - 1) + Real.pi := by ring
      rw [this, Real.cos_add_pi]
    have he2 : Real.cos (Real.pi * (t₀ + s₂)) = -Real.cos (Real.pi * (t₀ + s₂ - 1)) := by
      have : Real.pi * (t₀ + s₂) = Real.pi * (t₀ + s₂ - 1) + Real.pi := by ring
      rw [this, Real.cos_add_pi]
    linarith only [hc, he1, he2]
  have hf_bot : ∀ {s : ℝ}, s ∈ Set.Icc (1 - t₀) (2 - t₀) →
      f s ^ 2 = r ^ 2 + R ^ 2 + 2 * R * r * Real.cos (α * Real.cos (Real.pi * (t₀ + s)) - ψ₀) := by
    intro s hs
    dsimp only [f]
    have hγs : γ (t₀ + s) = botPt (α * Real.cos (Real.pi * (t₀ + s))) :=
      γ_Icc_one_two (by linarith [hs.1]) (by linarith [hs.2])
    rw [hγs, hdist_bot]
  have h2Rr : 0 ≤ 2 * R * r := by
    have : (0 : ℝ) < R := by norm_num [R]
    positivity
  by_cases hcase : ψ₀ ≤ -α
  · have hpiece2 : AntitoneOn f (Set.Icc (1 - t₀) (2 - t₀)) := by
      intro s₁ hs₁ s₂ hs₂ hs12
      refine dist_le_of_sq_le ?_
      change dist (γ t₀) (γ (t₀ + s₂)) ^ 2 ≤ dist (γ t₀) (γ (t₀ + s₁)) ^ 2
      have h1 : f s₁ ^ 2 = _ := hf_bot hs₁
      have h2 : f s₂ ^ 2 = _ := hf_bot hs₂
      change f s₂ ^ 2 ≤ f s₁ ^ 2
      rw [h1, h2]
      have hψ1 : α * Real.cos (Real.pi * (t₀ + s₁)) - ψ₀ ∈ Set.Icc 0 Real.pi := by
        have hnc := Real.neg_one_le_cos (Real.pi * (t₀ + s₁))
        have hc := Real.cos_le_one (Real.pi * (t₀ + s₁))
        constructor <;> nlinarith only [α_pos, hnc, hc, hcase, hψ₀_ge]
      have hψ2 : α * Real.cos (Real.pi * (t₀ + s₂)) - ψ₀ ∈ Set.Icc 0 Real.pi := by
        have hnc := Real.neg_one_le_cos (Real.pi * (t₀ + s₂))
        have hc := Real.cos_le_one (Real.pi * (t₀ + s₂))
        constructor <;> nlinarith only [α_pos, hnc, hc, hcase, hψ₀_ge]
      have hinc := hcos_inc_on le_rfl le_rfl hs₁ hs₂ hs12
      have hcos_le := Real.strictAntiOn_cos.antitoneOn hψ1 hψ2 (by linarith only [hinc])
      nlinarith only [h2Rr, hcos_le]
    refine ⟨1 - t₀, ⟨by linarith, by linarith⟩, hpiece1, ?_⟩
    exact antitoneOn_Icc_union (by linarith) (by linarith) hpiece2 hpiece3
  · have hψ₀_gt : -α < ψ₀ := lt_of_not_ge hcase
    let sstar : ℝ := 1 - t₀ + Real.arccos (-ψ₀ / α) / Real.pi
    have hdiv_bd : -1 ≤ -ψ₀ / α ∧ -ψ₀ / α ≤ 1 := by
      constructor <;> [rw [le_div_iff₀ α_pos]; rw [div_le_iff₀ α_pos]] <;> linarith
    have hsstar_ge : 1 - t₀ ≤ sstar := by
      have := div_nonneg (Real.arccos_nonneg (-ψ₀ / α)) Real.pi_pos.le
      dsimp only [sstar]; linarith
    have hsstar_le : sstar ≤ 2 - t₀ := by
      have := (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi (-ψ₀ / α))
      dsimp only [sstar]; linarith
    have hψ_at_sstar : α * Real.cos (Real.pi * (t₀ + sstar)) = ψ₀ := by
      have harg : Real.pi * (t₀ + sstar) = Real.arccos (-ψ₀ / α) + Real.pi := by
        dsimp only [sstar]; field_simp [Real.pi_pos.ne']; ring
      rw [harg, Real.cos_add_pi, Real.cos_arccos hdiv_bd.1 hdiv_bd.2]
      field_simp [α_pos.ne']
    have hpiece2a : MonotoneOn f (Set.Icc (1 - t₀) sstar) := by
      intro s₁ hs₁ s₂ hs₂ hs12
      refine dist_le_of_sq_le ?_
      change f s₁ ^ 2 ≤ f s₂ ^ 2
      rw [hf_bot ⟨hs₁.1, hs₁.2.trans hsstar_le⟩, hf_bot ⟨hs₂.1, hs₂.2.trans hsstar_le⟩]
      have hmono := hcos_inc_on le_rfl hsstar_le
      have hle1 : α * Real.cos (Real.pi * (t₀ + s₁)) ≤ ψ₀ :=
        hψ_at_sstar ▸ hmono hs₁ ⟨hsstar_ge, le_rfl⟩ hs₁.2
      have hle2 : α * Real.cos (Real.pi * (t₀ + s₂)) ≤ ψ₀ :=
        hψ_at_sstar ▸ hmono hs₂ ⟨hsstar_ge, le_rfl⟩ hs₂.2
      have hψ1 : α * Real.cos (Real.pi * (t₀ + s₁)) - ψ₀ ∈ Set.Icc (-Real.pi) 0 := by
        have hnc := Real.neg_one_le_cos (Real.pi * (t₀ + s₁))
        constructor <;> nlinarith only [α_pos, α_lt_half_pi, Real.pi_pos, hnc, hψ₀_le0, hle1]
      have hψ2 : α * Real.cos (Real.pi * (t₀ + s₂)) - ψ₀ ∈ Set.Icc (-Real.pi) 0 := by
        have hnc := Real.neg_one_le_cos (Real.pi * (t₀ + s₂))
        constructor <;> nlinarith only [α_pos, α_lt_half_pi, Real.pi_pos, hnc, hψ₀_le0, hle2]
      have hcos_le := monotoneOn_cos_Icc_neg_pi_zero hψ1 hψ2 (by linarith only [hmono hs₁ hs₂ hs12])
      nlinarith only [h2Rr, hcos_le]
    have hpiece2b : AntitoneOn f (Set.Icc sstar (2 - t₀)) := by
      intro s₁ hs₁ s₂ hs₂ hs12
      refine dist_le_of_sq_le ?_
      change f s₂ ^ 2 ≤ f s₁ ^ 2
      rw [hf_bot ⟨hsstar_ge.trans hs₁.1, hs₁.2⟩, hf_bot ⟨hsstar_ge.trans hs₂.1, hs₂.2⟩]
      have hmono := hcos_inc_on hsstar_ge le_rfl
      have hge1 : ψ₀ ≤ α * Real.cos (Real.pi * (t₀ + s₁)) :=
        hψ_at_sstar ▸ hmono ⟨le_rfl, hsstar_le⟩ hs₁ hs₁.1
      have hge2 : ψ₀ ≤ α * Real.cos (Real.pi * (t₀ + s₂)) :=
        hψ_at_sstar ▸ hmono ⟨le_rfl, hsstar_le⟩ hs₂ hs₂.1
      have hψ1 : α * Real.cos (Real.pi * (t₀ + s₁)) - ψ₀ ∈ Set.Icc 0 Real.pi := by
        have hc := Real.cos_le_one (Real.pi * (t₀ + s₁))
        constructor <;> nlinarith only [α_pos, hc, hψ₀_ge, hge1]
      have hψ2 : α * Real.cos (Real.pi * (t₀ + s₂)) - ψ₀ ∈ Set.Icc 0 Real.pi := by
        have hc := Real.cos_le_one (Real.pi * (t₀ + s₂))
        constructor <;> nlinarith only [α_pos, hc, hψ₀_ge, hge2]
      have hcos_le := Real.strictAntiOn_cos.antitoneOn hψ1 hψ2 (by linarith only [hmono hs₁ hs₂ hs12])
      nlinarith only [h2Rr, hcos_le]
    refine ⟨sstar, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · exact monotoneOn_Icc_union (by linarith) hsstar_ge hpiece1 hpiece2a
    · exact antitoneOn_Icc_union hsstar_le (by linarith) hpiece2b hpiece3

private lemma dist_γ_add_int (k : ℤ) (a b : ℝ) :
    dist (γ (a + k)) (γ (b + k)) = dist (γ a) (γ b) := by
  induction k using Int.induction_on generalizing a b with
  | zero => simp
  | succ k ih =>
    have h1 : dist (γ (a + ((k : ℤ) + 1 : ℤ))) (γ (b + ((k : ℤ) + 1 : ℤ))) =
        dist (γ ((a + k) + 1)) (γ ((b + k) + 1)) := by
      push_cast; simp only [add_assoc]
    rw [h1, γ_add_one, γ_add_one, dist_neg_neg]
    exact ih a b
  | pred k ih =>
    have hstep : ∀ u v : ℝ, dist (γ (u - 1)) (γ (v - 1)) = dist (γ u) (γ v) := by
      intro u v
      have hu : γ u = -γ (u - 1) := by simpa [sub_add_cancel] using γ_add_one (u - 1)
      have hv : γ v = -γ (v - 1) := by simpa [sub_add_cancel] using γ_add_one (v - 1)
      rw [hu, hv, dist_neg_neg]
    have hrew : ∀ x : ℝ, x + ((-(k : ℤ) - 1 : ℤ) : ℝ) = (x + ((-(k : ℤ) : ℤ) : ℝ)) - 1 := by
      intro x; push_cast; ring
    rw [hrew a, hrew b, hstep]
    exact ih a b

private lemma isUnimodalCurve_K : IsUnimodalCurve K := by
  refine ⟨γ, 2, ⟨by norm_num, continuous_γ, γ_periodic, γ_injOn, γ_image_eq_frontier_K⟩, ?_⟩
  intro t₀
  let u : ℝ := Int.fract t₀
  have hu0 : 0 ≤ u := Int.fract_nonneg t₀
  have hu1 : u ≤ 1 := (Int.fract_lt_one t₀).le
  have hfrac : ∀ s : ℝ, dist (γ t₀) (γ (t₀ + s)) = dist (γ u) (γ (u + s)) := by
    intro s
    have ht : t₀ = u + (⌊t₀⌋ : ℤ) := by
      dsimp only [u]; rw [Int.fract_add_floor]
    have hts : t₀ + s = (u + s) + (⌊t₀⌋ : ℤ) := by linarith
    rw [← dist_γ_add_int ⌊t₀⌋ u (u + s), ← ht, ← hts]
  simp_rw [hfrac]
  by_cases huhalf : u ≤ 1 / 2
  · exact unimodal_half hu0 huhalf
  · have hv0 : 0 ≤ 1 - u := by linarith
    have hvhalf : 1 - u ≤ 1 / 2 := by linarith
    obtain ⟨m, hm, hinc, hdec⟩ := unimodal_half hv0 hvhalf
    have hsym : ∀ s : ℝ, dist (γ u) (γ (u + s)) = dist (γ (1 - u)) (γ (1 - u + (2 - s))) := by
      intro s
      have h1 : γ u = reflX (γ (1 - u)) := by
        simpa [sub_sub_cancel] using γ_one_sub (1 - u)
      have h2 : γ (u + s) = reflX (γ (1 - u + (2 - s))) := by
        have ha : γ (1 - u + (2 - s)) = γ (1 - (u + s) + 2) := by ring_nf
        rw [ha, γ_periodic, γ_one_sub]
        have : reflX (reflX (γ (u + s))) = γ (u + s) := by
          apply pt_ext <;> simp [reflX, pt_zero, pt_one]
        exact this.symm
      rw [h1, h2, dist_reflX]
    simp_rw [hsym]
    refine ⟨2 - m, ⟨by linarith [hm.2], by linarith [hm.1]⟩, ?_, ?_⟩
    · intro s₁ hs₁ s₂ hs₂ hs12
      exact hdec ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
        ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩ (by linarith)
    · intro s₁ hs₁ s₂ hs₂ hs12
      exact hinc ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
        ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩ (by linarith)

theorem main :
    ¬ (∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      IsUnimodalCurve K → maxWidth K / Real.sqrt 2 ≤ minWidth K) := by
  intro h
  have hineq := h K K_compact K_convex ⟨pt 0 0, zero_mem_interior_K⟩ isUnimodalCurve_K
  have hmax := maxWidth_ge_two
  have hmin := minWidth_le_six_fifths
  have hsqrt : Real.sqrt 2 < 5 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos_sqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : 6 / 5 < maxWidth K / Real.sqrt 2 := by
    rw [lt_div_iff₀ hpos_sqrt]
    nlinarith
  linarith

end OMA.P_mo_231062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231062.main) :=
  OMA.P_mo_231062.main
