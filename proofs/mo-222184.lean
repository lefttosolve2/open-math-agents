import OMAStatements.S_mo_222184

namespace OMA.S_mo_222184.Aux

lemma kern (m u v : ℝ) :
    Real.cos (u - v) = Real.cos (u - m) * Real.cos (v - m) + Real.sin (u - m) * Real.sin (v - m) := by
  have h : u - v = (u - m) - (v - m) := by ring
  rw [h, Real.cos_sub]

lemma decomp (a b m : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (u : ℝ) :
    (∫ v in a..b, Real.cos (u - v) * g v) =
      Real.cos (u - m) * (∫ v in a..b, Real.cos (v - m) * g v) +
      Real.sin (u - m) * (∫ v in a..b, Real.sin (v - m) * g v) := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add]
  · congr 1
    funext v
    rw [kern m u v]; ring
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)

lemma intCC (a b : ℝ) :
    (∫ v in a..b, Real.cos (v - (a+b)/2) * Real.cos (v - (a+b)/2)) = ((b-a) + Real.sin (b-a))/2 := by
  have h : ∀ v ∈ Set.uIcc a b, HasDerivAt (fun v : ℝ => (v-(a+b)/2)/2 + Real.sin (2*(v-(a+b)/2))/4)
      (Real.cos (v - (a+b)/2) * Real.cos (v - (a+b)/2)) v := by
    intro v _
    have h1 : HasDerivAt (fun v : ℝ => v - (a+b)/2) 1 v := (hasDerivAt_id v).sub_const _
    have h2 : HasDerivAt (fun v : ℝ => 2*(v - (a+b)/2)) (2*1) v := h1.const_mul 2
    have h4 := (h1.div_const 2).add (h2.sin.div_const 4)
    refine HasDerivAt.congr_deriv h4 ?_
    rw [Real.cos_two_mul]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e1 : 2*(b-(a+b)/2) = b - a := by ring
  have e2 : 2*(a-(a+b)/2) = -(b - a) := by ring
  rw [e1, e2, Real.sin_neg]; ring

lemma intSS (a b : ℝ) :
    (∫ v in a..b, Real.sin (v - (a+b)/2) * Real.sin (v - (a+b)/2)) = ((b-a) - Real.sin (b-a))/2 := by
  have h : ∀ v ∈ Set.uIcc a b, HasDerivAt (fun v : ℝ => (v-(a+b)/2)/2 - Real.sin (2*(v-(a+b)/2))/4)
      (Real.sin (v - (a+b)/2) * Real.sin (v - (a+b)/2)) v := by
    intro v _
    have h1 : HasDerivAt (fun v : ℝ => v - (a+b)/2) 1 v := (hasDerivAt_id v).sub_const _
    have h2 : HasDerivAt (fun v : ℝ => 2*(v - (a+b)/2)) (2*1) v := h1.const_mul 2
    have h4 := (h1.div_const 2).sub (h2.sin.div_const 4)
    refine HasDerivAt.congr_deriv h4 ?_
    rw [Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (v - (a+b)/2)
    linear_combination (-1 : ℝ) * this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e1 : 2*(b-(a+b)/2) = b - a := by ring
  have e2 : 2*(a-(a+b)/2) = -(b - a) := by ring
  rw [e1, e2, Real.sin_neg]; ring

lemma intSC (a b : ℝ) :
    (∫ v in a..b, Real.sin (v - (a+b)/2) * Real.cos (v - (a+b)/2)) = 0 := by
  have h : ∀ v ∈ Set.uIcc a b, HasDerivAt (fun v : ℝ => Real.sin (v-(a+b)/2) * Real.sin (v-(a+b)/2) / 2)
      (Real.sin (v - (a+b)/2) * Real.cos (v - (a+b)/2)) v := by
    intro v _
    have h1 : HasDerivAt (fun v : ℝ => v - (a+b)/2) 1 v := (hasDerivAt_id v).sub_const _
    have h4 := (h1.sin.mul h1.sin).div_const 2
    refine HasDerivAt.congr_deriv h4 ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e1 : b-(a+b)/2 = (b - a)/2 := by ring
  have e2 : a-(a+b)/2 = -((b - a)/2) := by ring
  rw [e1, e2, Real.sin_neg]; ring

lemma intCS (a b : ℝ) :
    (∫ v in a..b, Real.cos (v - (a+b)/2) * Real.sin (v - (a+b)/2)) = 0 := by
  rw [← intSC a b]
  congr 1; funext v; ring

lemma neg_lt_sin {x : ℝ} (hx : 0 < x) : -x < Real.sin x := by
  have := Real.sin_lt hx
  have h2 : Real.sin (-x) ≤ 1 := Real.sin_le_one _
  by_cases h : x ≤ Real.pi
  · have := Real.sin_nonneg_of_nonneg_of_le_pi hx.le h
    linarith
  · have := Real.neg_one_le_sin x
    have := Real.pi_gt_three
    linarith

end OMA.S_mo_222184.Aux

open OMA.S_mo_222184.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_222184.main := by
  intro a b hab m C S p q T
  have hC : Continuous C := Real.continuous_cos.comp (continuous_id.sub continuous_const)
  have hS : Continuous S := Real.continuous_sin.comp (continuous_id.sub continuous_const)
  have key : ∀ g, Continuous g → ∀ u, T g u =
      C u * (∫ v in a..b, C v * g v) + S u * (∫ v in a..b, S v * g v) :=
    fun g hg u => decomp a b m g hg u
  have hCC : (∫ v in a..b, C v * C v) = p := intCC a b
  have hSS : (∫ v in a..b, S v * S v) = q := intSS a b
  have hSC : (∫ v in a..b, S v * C v) = 0 := intSC a b
  have hCS : (∫ v in a..b, C v * S v) = 0 := intCS a b
  have hCm : C m = 1 := by show Real.cos (m - m) = 1; simp
  have hSm : S m = 0 := by show Real.sin (m - m) = 0; simp
  have hCm2 : C (m + Real.pi/2) = 0 := by show Real.cos (m + Real.pi/2 - m) = 0; simp
  have hSm2 : S (m + Real.pi/2) = 1 := by show Real.sin (m + Real.pi/2 - m) = 1; simp
  have hTC : ∀ u, T C u = p * C u := by
    intro u; rw [key C hC u, hCC, hSC]; ring
  have hTS : ∀ u, T S u = q * S u := by
    intro u; rw [key S hS u, hCS, hSS]; ring
  have hba : 0 < b - a := by linarith
  refine ⟨?_, ?_, hTC, hTS, key, ?_, ?_⟩
  · have := neg_lt_sin hba
    show 0 < ((b-a) + Real.sin (b-a))/2
    linarith
  · have := Real.sin_lt hba
    show 0 < ((b-a) - Real.sin (b-a))/2
    linarith
  · intro g hg
    constructor
    · intro h
      have h1 := h m
      have h2 := h (m + Real.pi/2)
      rw [key g hg] at h1 h2
      rw [hCm, hSm] at h1
      rw [hCm2, hSm2] at h2
      constructor <;> linarith
    · rintro ⟨h1, h2⟩ u
      rw [key g hg u, h1, h2]; ring
  · intro l hl
    constructor
    · rintro ⟨g, hg, hg0, hT⟩
      have hlg : ∀ v, l * g v = C v * (∫ v in a..b, C v * g v) + S v * (∫ v in a..b, S v * g v) := by
        intro v; rw [← hT v, key g hg v]
      generalize hα : (∫ v in a..b, C v * g v) = α at hlg
      generalize hβ : (∫ v in a..b, S v * g v) = β at hlg
      have iCC : IntervalIntegrable (fun v => C v * C v) MeasureTheory.volume a b :=
        (hC.mul hC).intervalIntegrable _ _
      have iSS : IntervalIntegrable (fun v => S v * S v) MeasureTheory.volume a b :=
        (hS.mul hS).intervalIntegrable _ _
      have iCS : IntervalIntegrable (fun v => C v * S v) MeasureTheory.volume a b :=
        (hC.mul hS).intervalIntegrable _ _
      have iSC : IntervalIntegrable (fun v => S v * C v) MeasureTheory.volume a b :=
        (hS.mul hC).intervalIntegrable _ _
      have e1 : l * α = α * p := by
        rw [← hα, ← intervalIntegral.integral_const_mul]
        have : (fun v => l * (C v * g v)) = fun v => α * (C v * C v) + β * (C v * S v) := by
          funext v
          have := hlg v
          linear_combination (C v) * this
        rw [this, intervalIntegral.integral_add (iCC.const_mul _) (iCS.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hCC, hCS, hα]
        ring
      have e2 : l * β = β * q := by
        rw [← hβ, ← intervalIntegral.integral_const_mul]
        have : (fun v => l * (S v * g v)) = fun v => α * (S v * C v) + β * (S v * S v) := by
          funext v
          have := hlg v
          linear_combination (S v) * this
        rw [this, intervalIntegral.integral_add (iSC.const_mul _) (iSS.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hSC, hSS, hβ]
        ring
      by_cases ha : α = 0
      · by_cases hb : β = 0
        · exfalso
          apply hg0
          funext v
          have := hlg v
          rw [ha, hb] at this
          have h0 : l * g v = 0 := by rw [this]; ring
          rcases mul_eq_zero.mp h0 with h | h
          · exact absurd h hl
          · exact h
        · right
          have : (l - q) * β = 0 := by linear_combination e2
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · exact absurd h hb
      · left
        have : (l - p) * α = 0 := by linear_combination e1
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact absurd h ha
    · rintro (h | h)
      · refine ⟨C, hC, ?_, ?_⟩
        · intro h0
          have := congrFun h0 m
          rw [hCm] at this
          simp at this
        · intro u; rw [h]; exact hTC u
      · refine ⟨S, hS, ?_, ?_⟩
        · intro h0
          have := congrFun h0 (m + Real.pi/2)
          rw [hSm2] at this
          simp at this
        · intro u; rw [h]; exact hTS u
