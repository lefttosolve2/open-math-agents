import OMAStatements.S_mo_222184
import Mathlib

/-!
The kernel factorises: cos (u - v) = C u * C v + S u * S v with C, S the shifted cosine and sine,
so T g = C * (∫ C g) + S * (∫ S g). The Gram integrals ∫ C C = p, ∫ S S = q, ∫ C S = 0 are computed
with antiderivatives; everything else is linear algebra on the two coefficients.
-/

theorem OMA.solution : type_of% @OMA.S_mo_222184.main := by
  intro a b hab m C S p q T
  have hm : m = (a + b) / 2 := rfl
  have hδ : 0 < b - a := sub_pos.mpr hab
  have hC : Continuous C := Real.continuous_cos.comp (continuous_id.sub continuous_const)
  have hS : Continuous S := Real.continuous_sin.comp (continuous_id.sub continuous_const)
  have hpt : ∀ g : ℝ → ℝ, ∀ u v : ℝ,
      Real.cos (u - v) * g v = C u * (C v * g v) + S u * (S v * g v) := by
    intro g u v
    show Real.cos (u - v) * g v = Real.cos (u - m) * (Real.cos (v - m) * g v)
      + Real.sin (u - m) * (Real.sin (v - m) * g v)
    have h : u - v = (u - m) - (v - m) := by ring
    rw [h, Real.cos_sub (u - m) (v - m)]
    ring
  have hF : ∀ g, Continuous g → ∀ u,
      T g u = C u * (∫ v in a..b, C v * g v) + S u * (∫ v in a..b, S v * g v) := by
    intro g hg u
    calc T g u = ∫ v in a..b, (C u * (C v * g v) + S u * (S v * g v)) :=
          intervalIntegral.integral_congr (fun v _ => hpt g u v)
      _ = C u * (∫ v in a..b, C v * g v) + S u * (∫ v in a..b, S v * g v) := by
          have i1 : IntervalIntegrable (fun v => C u * (C v * g v)) MeasureTheory.volume a b :=
            (continuous_const.mul (hC.mul hg)).intervalIntegrable a b
          have i2 : IntervalIntegrable (fun v => S u * (S v * g v)) MeasureTheory.volume a b :=
            (continuous_const.mul (hS.mul hg)).intervalIntegrable a b
          rw [intervalIntegral.integral_add i1 i2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have ICC : (∫ v in a..b, C v * C v) = p := by
    have hd : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun v => (v - m) / 2 + Real.sin (2 * (v - m)) / 4) (C x * C x) x := by
      intro x _
      have h1 := ((hasDerivAt_id' x).sub_const m).const_mul (2 : ℝ)
      have h2 := (Real.hasDerivAt_sin (2 * (x - m))).comp x h1
      have h3 := (((hasDerivAt_id' x).sub_const m).div_const 2).add (h2.div_const 4)
      refine h3.congr_deriv ?_
      show _ = Real.cos (x - m) * Real.cos (x - m)
      rw [Real.cos_two_mul]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hC.mul hC).intervalIntegrable a b)]
    show (b - m) / 2 + Real.sin (2 * (b - m)) / 4 - ((a - m) / 2 + Real.sin (2 * (a - m)) / 4)
      = ((b - a) + Real.sin (b - a)) / 2
    have hb : 2 * (b - m) = b - a := by rw [hm]; ring
    have ha : 2 * (a - m) = -(b - a) := by rw [hm]; ring
    rw [hb, ha, Real.sin_neg, hm]
    ring
  have ISS : (∫ v in a..b, S v * S v) = q := by
    have hd : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun v => (v - m) / 2 - Real.sin (2 * (v - m)) / 4) (S x * S x) x := by
      intro x _
      have h1 := ((hasDerivAt_id' x).sub_const m).const_mul (2 : ℝ)
      have h2 := (Real.hasDerivAt_sin (2 * (x - m))).comp x h1
      have h3 := (((hasDerivAt_id' x).sub_const m).div_const 2).sub (h2.div_const 4)
      refine h3.congr_deriv ?_
      show _ = Real.sin (x - m) * Real.sin (x - m)
      rw [Real.cos_two_mul]
      linear_combination -(Real.sin_sq_add_cos_sq (x - m))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hS.mul hS).intervalIntegrable a b)]
    show (b - m) / 2 - Real.sin (2 * (b - m)) / 4 - ((a - m) / 2 - Real.sin (2 * (a - m)) / 4)
      = ((b - a) - Real.sin (b - a)) / 2
    have hb : 2 * (b - m) = b - a := by rw [hm]; ring
    have ha : 2 * (a - m) = -(b - a) := by rw [hm]; ring
    rw [hb, ha, Real.sin_neg, hm]
    ring
  have ICS : (∫ v in a..b, C v * S v) = 0 := by
    have hd : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun v => Real.sin (v - m) * Real.sin (v - m) / 2) (C x * S x) x := by
      intro x _
      have h1 := (Real.hasDerivAt_sin (x - m)).comp x ((hasDerivAt_id' x).sub_const m)
      have h3 := (h1.mul h1).div_const 2
      refine h3.congr_deriv ?_
      show (Real.cos (x - m) * 1 * Real.sin (x - m) + Real.sin (x - m) * (Real.cos (x - m) * 1)) / 2
        = Real.cos (x - m) * Real.sin (x - m)
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hC.mul hS).intervalIntegrable a b)]
    show Real.sin (b - m) * Real.sin (b - m) / 2 - Real.sin (a - m) * Real.sin (a - m) / 2 = 0
    have hb : b - m = (b - a) / 2 := by rw [hm]; ring
    have ha : a - m = -((b - a) / 2) := by rw [hm]; ring
    rw [hb, ha, Real.sin_neg]
    ring
  have ISC : (∫ v in a..b, S v * C v) = 0 :=
    (intervalIntegral.integral_congr (fun v _ => mul_comm (S v) (C v))).trans ICS
  have hp : 0 < p := by
    show 0 < ((b - a) + Real.sin (b - a)) / 2
    rcases le_or_gt (b - a) 1 with h | h
    · have := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_gt_three])
      linarith
    · linarith [Real.neg_one_le_sin (b - a)]
  have hq : 0 < q := by
    show 0 < ((b - a) - Real.sin (b - a)) / 2
    linarith [Real.sin_lt hδ]
  have h3 : ∀ u, T C u = p * C u := by
    intro u
    rw [hF C hC u, ICC, ISC]
    ring
  have h4 : ∀ u, T S u = q * S u := by
    intro u
    rw [hF S hS u, ICS, ISS]
    ring
  have c1 : C m = 1 := by
    show Real.cos (m - m) = 1
    rw [sub_self, Real.cos_zero]
  have s1 : S m = 0 := by
    show Real.sin (m - m) = 0
    rw [sub_self, Real.sin_zero]
  have c2 : C (m + Real.pi / 2) = 0 := by
    show Real.cos (m + Real.pi / 2 - m) = 0
    rw [add_sub_cancel_left, Real.cos_pi_div_two]
  have s2 : S (m + Real.pi / 2) = 1 := by
    show Real.sin (m + Real.pi / 2 - m) = 1
    rw [add_sub_cancel_left, Real.sin_pi_div_two]
  have h6 : ∀ g, Continuous g → ((∀ u, T g u = 0) ↔
      (∫ v in a..b, C v * g v) = 0 ∧ (∫ v in a..b, S v * g v) = 0) := by
    intro g hg
    constructor
    · intro h
      have e1 := (hF g hg m).symm.trans (h m)
      have e2 := (hF g hg (m + Real.pi / 2)).symm.trans (h (m + Real.pi / 2))
      rw [c1, s1] at e1
      rw [c2, s2] at e2
      constructor
      · linarith
      · linarith
    · rintro ⟨h1, h2⟩ u
      rw [hF g hg u, h1, h2]
      ring
  have h7 : ∀ l, l ≠ 0 → ((∃ g, Continuous g ∧ g ≠ 0 ∧ ∀ u, T g u = l * g u) ↔ l = p ∨ l = q) := by
    intro l hl
    constructor
    · rintro ⟨g, hg, hg0, hT⟩
      have key : ∀ v, l * g v = C v * (∫ w in a..b, C w * g w) + S v * (∫ w in a..b, S w * g w) :=
        fun v => (hT v).symm.trans (hF g hg v)
      obtain ⟨α, hα⟩ : ∃ α, (∫ w in a..b, C w * g w) = α := ⟨_, rfl⟩
      obtain ⟨β, hβ⟩ : ∃ β, (∫ w in a..b, S w * g w) = β := ⟨_, rfl⟩
      rw [hα, hβ] at key
      have hlα : l * α = α * p + β * 0 := by
        calc l * α = ∫ v in a..b, C v * (l * g v) := by
                rw [← hα, ← intervalIntegral.integral_const_mul]
                exact intervalIntegral.integral_congr (fun v _ => mul_left_comm l (C v) (g v))
          _ = ∫ v in a..b, C v * (C v * α + S v * β) :=
                intervalIntegral.integral_congr (fun v _ => congrArg (fun t => C v * t) (key v))
          _ = ∫ v in a..b, (α * (C v * C v) + β * (C v * S v)) :=
                intervalIntegral.integral_congr (fun v _ => by ring)
          _ = α * p + β * 0 := by
                have i1 : IntervalIntegrable (fun v => α * (C v * C v)) MeasureTheory.volume a b :=
                  (continuous_const.mul (hC.mul hC)).intervalIntegrable a b
                have i2 : IntervalIntegrable (fun v => β * (C v * S v)) MeasureTheory.volume a b :=
                  (continuous_const.mul (hC.mul hS)).intervalIntegrable a b
                rw [intervalIntegral.integral_add i1 i2,
                  intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ICC, ICS]
      have hlβ : l * β = α * 0 + β * q := by
        calc l * β = ∫ v in a..b, S v * (l * g v) := by
                rw [← hβ, ← intervalIntegral.integral_const_mul]
                exact intervalIntegral.integral_congr (fun v _ => mul_left_comm l (S v) (g v))
          _ = ∫ v in a..b, S v * (C v * α + S v * β) :=
                intervalIntegral.integral_congr (fun v _ => congrArg (fun t => S v * t) (key v))
          _ = ∫ v in a..b, (α * (S v * C v) + β * (S v * S v)) :=
                intervalIntegral.integral_congr (fun v _ => by ring)
          _ = α * 0 + β * q := by
                have i1 : IntervalIntegrable (fun v => α * (S v * C v)) MeasureTheory.volume a b :=
                  (continuous_const.mul (hS.mul hC)).intervalIntegrable a b
                have i2 : IntervalIntegrable (fun v => β * (S v * S v)) MeasureTheory.volume a b :=
                  (continuous_const.mul (hS.mul hS)).intervalIntegrable a b
                rw [intervalIntegral.integral_add i1 i2,
                  intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ISC, ISS]
      by_contra hne
      rw [not_or] at hne
      obtain ⟨hnp, hnq⟩ := hne
      have hα0 : α = 0 := by
        have hz : α * (l - p) = 0 := by linear_combination hlα
        rcases mul_eq_zero.mp hz with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h) hnp
      have hβ0 : β = 0 := by
        have hz : β * (l - q) = 0 := by linear_combination hlβ
        rcases mul_eq_zero.mp hz with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h) hnq
      apply hg0
      funext v
      have hv := key v
      rw [hα0, hβ0, mul_zero, mul_zero, add_zero] at hv
      exact (mul_eq_zero.mp hv).resolve_left hl
    · rintro (h | h)
      · refine ⟨C, hC, ?_, fun u => by rw [h3 u, h]⟩
        intro h0
        have h00 : C m = 0 := congrFun h0 m
        rw [c1] at h00
        exact one_ne_zero h00
      · refine ⟨S, hS, ?_, fun u => by rw [h4 u, h]⟩
        intro h0
        have h00 : S (m + Real.pi / 2) = 0 := congrFun h0 (m + Real.pi / 2)
        rw [s2] at h00
        exact one_ne_zero h00
  exact ⟨hp, hq, h3, h4, hF, h6, h7⟩
