import OMAStatements.S_mo_129248
import Mathlib
open MeasureTheory

noncomputable def wb : ContDiffBump (1 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

lemma wb_cs : HasCompactSupport (wb : ℝ → ℝ) := wb.hasCompactSupport
lemma wb_smooth : ContDiff ℝ (⊤ : ℕ∞) (wb : ℝ → ℝ) := wb.contDiff

noncomputable def wS : SchwartzMap ℝ ℝ := wb_cs.toSchwartzMap wb_smooth

lemma wS_apply (s : ℝ) : wS s = wb s := rfl

lemma wb_one (s : ℝ) (h : |s - 1| ≤ 1/4) : wb s = 1 := by
  apply wb.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]; exact h

lemma wb_zero (s : ℝ) (h : 1/2 ≤ |s - 1|) : wb s = 0 := by
  apply wb.zero_of_le_dist
  rw [Real.dist_eq]; exact h

lemma pick (t : ℝ) (ht : 0 < t) (c : ℝ) (hc : c = 1 ∨ c = -1) :
    ∃ a : ℝ, Real.sqrt 2 ≤ a ∧ a ≤ Real.sqrt 2 + 1/10 ∧ Real.cos (t * a) ≠ c := by
  by_cases h : Real.cos (t * Real.sqrt 2) = c
  · set δ := min (1/10) (1 / t) with hδ
    have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ ≤ 1/10 := min_le_left _ _
    have htδ : t * δ ≤ 1 := by
      have : δ ≤ 1 / t := min_le_right _ _
      calc t * δ ≤ t * (1 / t) := mul_le_mul_of_nonneg_left this ht.le
        _ = 1 := by field_simp
    have htδpos : 0 < t * δ := by positivity
    refine ⟨Real.sqrt 2 + δ, by linarith, by linarith, ?_⟩
    have hsin : Real.sin (t * Real.sqrt 2) = 0 := by
      have := Real.sin_sq_add_cos_sq (t * Real.sqrt 2)
      rw [h] at this
      have hc2 : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
      have : Real.sin (t * Real.sqrt 2) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hcos1 : Real.cos (t * δ) ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
      have hpi := Real.pi_gt_three
      rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
        nlinarith
      · rw [hn0] at hn; simp at hn; rcases hn with hn | hn <;> linarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
        nlinarith
    rw [mul_add, Real.cos_add, h, hsin, zero_mul, sub_zero]
    intro h2
    apply hcos1
    rcases hc with rfl | rfl
    · linarith
    · linarith
  · exact ⟨Real.sqrt 2, le_rfl, by linarith, h⟩

lemma w_pos_at (n : ℕ) (a : ℝ) (ha1 : Real.sqrt 2 ≤ a) (ha2 : a ≤ Real.sqrt 2 + 1/10) :
    let x : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 a
    (x 0) ^ 2 * wS (‖x‖ ^ 2 / 2) = a ^ 2 := by
  intro x
  have hx0 : x 0 = a := by simp [x]
  have hn : ‖x‖ = |a| := by simp [x]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hw : wS (‖x‖ ^ 2 / 2) = 1 := by
    rw [wS_apply, hn, sq_abs]
    apply wb_one
    have hsq0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hA : 2 ≤ a ^ 2 := by nlinarith
    have hB : a ^ 2 ≤ 2.31 := by nlinarith
    rw [abs_le]; constructor <;> linarith
  rw [hx0, hw, mul_one]

theorem w_main :
    ∃ w : SchwartzMap ℝ ℝ,
      (∀ s : ℝ, 0 ≤ w s) ∧
      (¬ ∀ k : ℕ, ∀ s : ℝ, 0 < s → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k (⇑w) s) ∧
      ∀ (n : ℕ) (t : ℝ), 0 < t →
        |∫ x : EuclideanSpace ℝ (Fin (n + 1)),
            (x 0) ^ 2 * w (‖x‖ ^ 2 / 2) * Real.cos (t * x 0)| <
          ∫ x : EuclideanSpace ℝ (Fin (n + 1)), (x 0) ^ 2 * w (‖x‖ ^ 2 / 2) := by
  refine ⟨wS, fun s => by rw [wS_apply]; exact wb.nonneg, ?_, ?_⟩
  · intro hcm
    have hd : ∀ s : ℝ, 0 < s → deriv wS s ≤ 0 := by
      intro s hs
      have := hcm 1 s hs
      simp only [pow_one, iteratedDeriv_one, neg_one_mul, neg_nonneg] at this
      exact this
    have hanti : AntitoneOn wS (Set.Ici (1/2 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _) wS.continuous.continuousOn
        (wS.differentiable.differentiableOn)
      intro x hx
      rw [interior_Ici] at hx
      exact hd x (by simp at hx; linarith)
    have m1 : (1/2 : ℝ) ∈ Set.Ici (1/2 : ℝ) := Set.mem_Ici.2 le_rfl
    have m2 : (1 : ℝ) ∈ Set.Ici (1/2 : ℝ) := Set.mem_Ici.2 (by norm_num)
    have h := hanti m1 m2 (by norm_num)
    rw [wS_apply, wS_apply, wb_one 1 (by norm_num), wb_zero (1/2) (by norm_num [abs_of_neg])] at h
    norm_num at h
  · intro n t ht
    set F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x => (x 0) ^ 2 * wS (‖x‖ ^ 2 / 2) with hF
    have hFc : Continuous F := by
      simp only [hF]
      have := wS.continuous
      fun_prop
    have hFs : HasCompactSupport F := by
      apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2)
      intro x hx
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      simp only [hF, wS_apply]
      rw [wb_zero, mul_zero]
      rw [abs_of_pos (by nlinarith)]
      nlinarith
    have hF0 : ∀ x, 0 ≤ F x := fun x => mul_nonneg (sq_nonneg _) (by rw [wS_apply]; exact wb.nonneg)
    have hcosc : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) => Real.cos (t * x 0) := by fun_prop
    have hG : HasCompactSupport fun x => F x * Real.cos (t * x 0) := hFs.mul_right
    have iF : Integrable F := hFc.integrable_of_hasCompactSupport hFs
    have iG : Integrable fun x => F x * Real.cos (t * x 0) :=
      (hFc.mul hcosc).integrable_of_hasCompactSupport hG
    obtain ⟨a1, ha1, hb1, hc1⟩ := pick t ht 1 (Or.inl rfl)
    obtain ⟨a2, ha2, hb2, hc2⟩ := pick t ht (-1) (Or.inr rfl)
    have hs : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have p1 : 0 < ∫ x, F x * (1 - Real.cos (t * x 0)) := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (x := EuclideanSpace.single 0 a1) (hFc.mul (continuous_const.sub hcosc)) hFs.mul_right
        (fun x => mul_nonneg (hF0 x) (by linarith [Real.cos_le_one (t * x 0)])) ?_
      have := w_pos_at n a1 ha1 hb1
      simp only [hF] at this ⊢
      rw [this]
      have h0 : (EuclideanSpace.single (0 : Fin (n + 1)) a1 : EuclideanSpace ℝ (Fin (n + 1))) 0 = a1 := by simp
      rw [h0]
      apply mul_ne_zero (pow_pos (by linarith) 2).ne'
      intro h; apply hc1; linarith
    have p2 : 0 < ∫ x, F x * (1 + Real.cos (t * x 0)) := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (x := EuclideanSpace.single 0 a2) (hFc.mul (continuous_const.add hcosc)) hFs.mul_right
        (fun x => mul_nonneg (hF0 x) (by linarith [Real.neg_one_le_cos (t * x 0)])) ?_
      have := w_pos_at n a2 ha2 hb2
      simp only [hF] at this ⊢
      rw [this]
      have h0 : (EuclideanSpace.single (0 : Fin (n + 1)) a2 : EuclideanSpace ℝ (Fin (n + 1))) 0 = a2 := by simp
      rw [h0]
      apply mul_ne_zero (pow_pos (by linarith) 2).ne'
      intro h; apply hc2; linarith
    have e1 : ∫ x, F x * (1 - Real.cos (t * x 0)) = (∫ x, F x) - ∫ x, F x * Real.cos (t * x 0) := by
      rw [← integral_sub iF iG]; congr 1; funext x; ring
    have e2 : ∫ x, F x * (1 + Real.cos (t * x 0)) = (∫ x, F x) + ∫ x, F x * Real.cos (t * x 0) := by
      rw [← integral_add iF iG]; congr 1; funext x; ring
    rw [abs_lt]
    constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_129248.main := by
  exact w_main
