import OMAStatements.S_arxiv_2611_37818
import Mathlib

/-!
arxiv-2611.37818: the KdV soliton profile `Q_c(y) = 3 c sech^2 (sqrt c y / 2)` and its dual chain
(arXiv 2611.37818, Lemma 3.1 and equations (1.2), (3.2), (3.4)).

Write `E = sech (sqrt c y / 2)`, `T = tanh (sqrt c y / 2)`, `s = sqrt c`.  Then `E' = -(s/2) E T`,
`T' = (s/2) E^2` and `T^2 = 1 - E^2`, so every function in the statement is a polynomial in
`y, E, T`; all derivative clauses are polynomial identities modulo `T^2 + E^2 = 1` (first part of
the proof, done for abstract `E, T`).  `Qdot_c = 3 E^2 - (3/2) s y E^2 T` by the chain rule in `c`.
The limits of `Z_c` use `tanh -> ±1` and `|y| sech^2 (s y / 2) <= 4 / (c |y|)` (from
`|u| <= sinh |u| < cosh u`).  The integrals use the antiderivatives `6 s T` of `Q_c` and
`18 s^3 (T - T^3/3)` of `Q_c^2` with the fundamental theorem of calculus on the whole line.

AI-assisted (Claude). Credit @timlantin.
-/

open OMA.S_arxiv_2611_37818 MeasureTheory Filter Topology in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_37818.main := by
  -- abstract sech/tanh calculus
  have gen : ∀ (s c : ℝ) (E T : ℝ → ℝ), s ≠ 0 → c = s ^ 2 →
      (∀ y, HasDerivAt E (-(s / 2) * E y * T y) y) →
      (∀ y, HasDerivAt T (s / 2 * E y ^ 2) y) →
      (∀ y, T y ^ 2 = 1 - E y ^ 2) →
      (∀ y, deriv (deriv (fun y => 3 * c * E y ^ 2)) y - c * (3 * c * E y ^ 2)
        + (3 * c * E y ^ 2) ^ 2 / 2 = 0) ∧
      (∀ y, -deriv (deriv (deriv (fun y => 3 * c * E y ^ 2))) y
        + c * deriv (fun y => 3 * c * E y ^ 2) y
        - 3 * c * E y ^ 2 * deriv (fun y => 3 * c * E y ^ 2) y = 0) ∧
      (∀ y, -deriv (deriv (fun y => 3 * E y ^ 2 - 3 / 2 * s * y * E y ^ 2 * T y)) y
        + c * (3 * E y ^ 2 - 3 / 2 * s * y * E y ^ 2 * T y)
        - 3 * c * E y ^ 2 * (3 * E y ^ 2 - 3 / 2 * s * y * E y ^ 2 * T y)
        = -(3 * c * E y ^ 2)) ∧
      (∀ y, HasDerivAt (fun y => 3 / s * (1 + T y) + y / (2 * c) * (3 * c * E y ^ 2))
        (3 * E y ^ 2 - 3 / 2 * s * y * E y ^ 2 * T y) y) ∧
      (∀ y, HasDerivAt (fun y => 6 * s * T y) (3 * c * E y ^ 2) y) ∧
      (∀ y, HasDerivAt (fun y => 18 * s ^ 3 * (T y - T y ^ 3 / 3)) ((3 * c * E y ^ 2) ^ 2) y) := by
    intro s c E T hs hc hE hT hTE
    subst hc
    have m1 : ∀ y, HasDerivAt (fun y => E y ^ 2) (-s * E y ^ 2 * T y) y := fun y => by
      have h : HasDerivAt (fun y => E y * E y) _ y := (hE y).mul (hE y)
      have e : (fun y => E y ^ 2) = fun y => E y * E y := by funext z; ring
      rw [e]; exact h.congr_deriv (by ring)
    have m2 : ∀ y, HasDerivAt (fun y => E y ^ 2 * T y)
        (s / 2 * (E y ^ 4 - 2 * E y ^ 2 * T y ^ 2)) y := fun y => by
      have h : HasDerivAt (fun y => E y ^ 2 * T y) _ y := (m1 y).mul (hT y)
      exact h.congr_deriv (by ring)
    have m3 : ∀ y, HasDerivAt (fun y => E y ^ 4) (-2 * s * E y ^ 4 * T y) y := fun y => by
      have h : HasDerivAt (fun y => E y ^ 2 * E y ^ 2) _ y := (m1 y).mul (m1 y)
      have e : (fun y => E y ^ 4) = fun y => E y ^ 2 * E y ^ 2 := by funext z; ring
      rw [e]; exact h.congr_deriv (by ring)
    have m4 : ∀ y, HasDerivAt (fun y => E y ^ 2 * T y ^ 2)
        (s * E y ^ 4 * T y - s * E y ^ 2 * T y ^ 3) y := fun y => by
      have h : HasDerivAt (fun y => E y ^ 2 * T y * T y) _ y := (m2 y).mul (hT y)
      have e : (fun y => E y ^ 2 * T y ^ 2) = fun y => E y ^ 2 * T y * T y := by funext z; ring
      rw [e]; exact h.congr_deriv (by ring)
    have m5 : ∀ y, HasDerivAt (fun y => E y ^ 4 - 2 * E y ^ 2 * T y ^ 2)
        (s * (2 * E y ^ 2 * T y ^ 3 - 4 * E y ^ 4 * T y)) y := fun y => by
      have h : HasDerivAt (fun y => E y ^ 4 - 2 * (E y ^ 2 * T y ^ 2)) _ y :=
        (m3 y).sub ((m4 y).const_mul 2)
      have e : (fun y => E y ^ 4 - 2 * E y ^ 2 * T y ^ 2)
          = fun y => E y ^ 4 - 2 * (E y ^ 2 * T y ^ 2) := by funext z; ring
      rw [e]; exact h.congr_deriv (by ring)
    -- the Q chain
    have q0 : ∀ y, HasDerivAt (fun y => 3 * s ^ 2 * E y ^ 2) (-3 * s ^ 3 * E y ^ 2 * T y) y :=
      fun y => by
        have h : HasDerivAt (fun y => 3 * s ^ 2 * E y ^ 2) _ y := (m1 y).const_mul (3 * s ^ 2)
        exact h.congr_deriv (by ring)
    have q1 : ∀ y, HasDerivAt (fun y => -3 * s ^ 3 * E y ^ 2 * T y)
        (-3 / 2 * s ^ 4 * (E y ^ 4 - 2 * E y ^ 2 * T y ^ 2)) y := fun y => by
      have h : HasDerivAt (fun y => -3 * s ^ 3 * (E y ^ 2 * T y)) _ y :=
        (m2 y).const_mul (-3 * s ^ 3)
      have e : (fun y => -3 * s ^ 3 * E y ^ 2 * T y)
          = fun y => -3 * s ^ 3 * (E y ^ 2 * T y) := by funext z; ring
      rw [e]; exact h.congr_deriv (by ring)
    have q2 : ∀ y, HasDerivAt (fun y => -3 / 2 * s ^ 4 * (E y ^ 4 - 2 * E y ^ 2 * T y ^ 2))
        (-3 / 2 * s ^ 4 * (s * (2 * E y ^ 2 * T y ^ 3 - 4 * E y ^ 4 * T y))) y := fun y =>
      (m5 y).const_mul (-3 / 2 * s ^ 4)
    have dq0 : deriv (fun y => 3 * s ^ 2 * E y ^ 2) = fun y => -3 * s ^ 3 * E y ^ 2 * T y :=
      funext fun y => (q0 y).deriv
    have dq1 : deriv (fun y => -3 * s ^ 3 * E y ^ 2 * T y)
        = fun y => -3 / 2 * s ^ 4 * (E y ^ 4 - 2 * E y ^ 2 * T y ^ 2) :=
      funext fun y => (q1 y).deriv
    have d1q : ∀ y, deriv (fun y => 3 * s ^ 2 * E y ^ 2) y = -3 * s ^ 3 * E y ^ 2 * T y :=
      fun y => (q0 y).deriv
    have d2q : ∀ y, deriv (deriv (fun y => 3 * s ^ 2 * E y ^ 2)) y
        = -3 / 2 * s ^ 4 * (E y ^ 4 - 2 * E y ^ 2 * T y ^ 2) := fun y => by
      rw [dq0]; exact (q1 y).deriv
    have d3q : ∀ y, deriv (deriv (deriv (fun y => 3 * s ^ 2 * E y ^ 2))) y
        = -3 / 2 * s ^ 4 * (s * (2 * E y ^ 2 * T y ^ 3 - 4 * E y ^ 4 * T y)) := fun y => by
      rw [dq0, dq1]; exact (q2 y).deriv
    -- the Qdot chain
    have r0 : ∀ y, HasDerivAt (fun y => 3 * E y ^ 2 - 3 / 2 * s * y * E y ^ 2 * T y)
        (-9 / 2 * s * E y ^ 2 * T y - 3 / 4 * s ^ 2 * y * (E y ^ 4 - 2 * E y ^ 2 * T y ^ 2)) y :=
      fun y => by
        have h : HasDerivAt (fun y => 3 * E y ^ 2 - 3 / 2 * s * (y * (E y ^ 2 * T y))) _ y :=
          ((m1 y).const_mul 3).sub (((hasDerivAt_id' y).mul (m2 y)).const_mul (3 / 2 * s))
        have e : (fun y => 3 * E y ^ 2 - 3 / 2 * s * y * E y ^ 2 * T y)
            = fun y => 3 * E y ^ 2 - 3 / 2 * s * (y * (E y ^ 2 * T y)) := by funext z; ring
        rw [e]; exact h.congr_deriv (by ring)
    have r1 : ∀ y, HasDerivAt
        (fun y => -9 / 2 * s * E y ^ 2 * T y
          - 3 / 4 * s ^ 2 * y * (E y ^ 4 - 2 * E y ^ 2 * T y ^ 2))
        (-3 * s ^ 2 * (E y ^ 4 - 2 * E y ^ 2 * T y ^ 2)
          - 3 / 4 * s ^ 3 * y * (2 * E y ^ 2 * T y ^ 3 - 4 * E y ^ 4 * T y)) y := fun y => by
      have h : HasDerivAt (fun y => -9 / 2 * s * (E y ^ 2 * T y)
          - 3 / 4 * s ^ 2 * (y * (E y ^ 4 - 2 * E y ^ 2 * T y ^ 2))) _ y :=
        ((m2 y).const_mul (-9 / 2 * s)).sub
          (((hasDerivAt_id' y).mul (m5 y)).const_mul (3 / 4 * s ^ 2))
      have e : (fun y => -9 / 2 * s * E y ^ 2 * T y
          - 3 / 4 * s ^ 2 * y * (E y ^ 4 - 2 * E y ^ 2 * T y ^ 2))
          = fun y => -9 / 2 * s * (E y ^ 2 * T y)
          - 3 / 4 * s ^ 2 * (y * (E y ^ 4 - 2 * E y ^ 2 * T y ^ 2)) := by funext z; ring
      rw [e]; exact h.congr_deriv (by ring)
    have dr0 : deriv (fun y => 3 * E y ^ 2 - 3 / 2 * s * y * E y ^ 2 * T y)
        = fun y => -9 / 2 * s * E y ^ 2 * T y
          - 3 / 4 * s ^ 2 * y * (E y ^ 4 - 2 * E y ^ 2 * T y ^ 2) :=
      funext fun y => (r0 y).deriv
    have d2r : ∀ y, deriv (deriv (fun y => 3 * E y ^ 2 - 3 / 2 * s * y * E y ^ 2 * T y)) y
        = -3 * s ^ 2 * (E y ^ 4 - 2 * E y ^ 2 * T y ^ 2)
          - 3 / 4 * s ^ 3 * y * (2 * E y ^ 2 * T y ^ 3 - 4 * E y ^ 4 * T y) := fun y => by
      rw [dr0]; exact (r1 y).deriv
    refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
    · rw [d2q]; linear_combination (3 * s ^ 4 * E y ^ 2) * hTE y
    · rw [d3q, d1q]; linear_combination (3 * s ^ 5 * E y ^ 2 * T y) * hTE y
    · rw [d2r]
      linear_combination (-6 * s ^ 2 * E y ^ 2 + 3 / 2 * s ^ 3 * y * E y ^ 2 * T y) * hTE y
    · have h : HasDerivAt (fun y => 3 / s * (1 + T y) + y / (2 * s ^ 2) * (3 * s ^ 2 * E y ^ 2))
          _ y :=
        (((hT y).const_add 1).const_mul (3 / s)).add
          (((hasDerivAt_id' y).div_const (2 * s ^ 2)).mul (q0 y))
      exact h.congr_deriv (by field_simp; ring)
    · have h : HasDerivAt (fun y => 6 * s * T y) _ y := (hT y).const_mul (6 * s)
      exact h.congr_deriv (by ring)
    · have t2 : HasDerivAt (fun y => T y * T y)
          (s / 2 * E y ^ 2 * T y + T y * (s / 2 * E y ^ 2)) y := (hT y).mul (hT y)
      have t3 : HasDerivAt (fun y => T y * T y * T y)
          ((s / 2 * E y ^ 2 * T y + T y * (s / 2 * E y ^ 2)) * T y
            + T y * T y * (s / 2 * E y ^ 2)) y := t2.mul (hT y)
      have h : HasDerivAt (fun y => 18 * s ^ 3 * (T y - T y * T y * T y / 3)) _ y :=
        ((hT y).sub (t3.div_const 3)).const_mul (18 * s ^ 3)
      have e : (fun y => 18 * s ^ 3 * (T y - T y ^ 3 / 3))
          = fun y => 18 * s ^ 3 * (T y - T y * T y * T y / 3) := by funext z; ring
      rw [e]; exact h.congr_deriv (by linear_combination (-9 * s ^ 4 * E y ^ 2) * hTE y)
  -- concrete sech / tanh facts
  have hE0 : ∀ s y : ℝ, HasDerivAt (fun y => (Real.cosh (s * y / 2))⁻¹)
      (-(s / 2) * (Real.cosh (s * y / 2))⁻¹ * Real.tanh (s * y / 2)) y := by
    intro s y
    have h1 : HasDerivAt (fun y : ℝ => s * y / 2) (s * 1 / 2) y :=
      ((hasDerivAt_id' y).const_mul s).div_const 2
    have hne : Real.cosh (s * y / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have h : HasDerivAt (fun y => (Real.cosh (s * y / 2))⁻¹) _ y := h1.cosh.inv hne
    refine h.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  have hT0 : ∀ s y : ℝ, HasDerivAt (fun y => Real.tanh (s * y / 2))
      (s / 2 * ((Real.cosh (s * y / 2))⁻¹) ^ 2) y := by
    intro s y
    have h1 : HasDerivAt (fun y : ℝ => s * y / 2) (s * 1 / 2) y :=
      ((hasDerivAt_id' y).const_mul s).div_const 2
    have hne : Real.cosh (s * y / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have h : HasDerivAt (fun y => Real.sinh (s * y / 2) / Real.cosh (s * y / 2)) _ y :=
      h1.sinh.div h1.cosh hne
    have e : (fun y => Real.tanh (s * y / 2))
        = fun y => Real.sinh (s * y / 2) / Real.cosh (s * y / 2) := by
      funext z; rw [Real.tanh_eq_sinh_div_cosh]
    rw [e]; refine h.congr_deriv ?_
    have hc2 := Real.cosh_sq (s * y / 2)
    have hA : Real.cosh (s * y / 2) * (s * 1 / 2) * Real.cosh (s * y / 2)
        - Real.sinh (s * y / 2) * (Real.sinh (s * y / 2) * (s * 1 / 2)) = s / 2 := by
      linear_combination (s / 2) * hc2
    rw [hA, inv_pow, div_eq_mul_inv]
  have hTE0 : ∀ u : ℝ, Real.tanh u ^ 2 = 1 - ((Real.cosh u)⁻¹) ^ 2 := by
    intro u
    have hne : Real.cosh u ≠ 0 := (Real.cosh_pos _).ne'
    have hc2 := Real.cosh_sq u
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linarith
  have tt : Tendsto Real.tanh atTop (𝓝 1) := by
    have e : ∀ u : ℝ, Real.tanh u = 1 - 2 / (Real.exp (2 * u) + 1) := by
      intro u
      rw [Real.tanh_eq, show 2 * u = u + u by ring, Real.exp_add, Real.exp_neg]
      have := Real.exp_pos u
      field_simp
      ring
    have l : Tendsto (fun u : ℝ => Real.exp (2 * u) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
    have h2 : Tendsto (fun u : ℝ => (2:ℝ) / (Real.exp (2 * u) + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (2:ℝ))).div_atTop l
    have h3 : Tendsto (fun u : ℝ => 1 - (2:ℝ) / (Real.exp (2 * u) + 1)) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1:ℝ))).sub h2
    rw [sub_zero] at h3
    exact h3.congr (fun u => (e u).symm)
  have tb : Tendsto Real.tanh atBot (𝓝 (-1)) := by
    have h : Tendsto (fun u : ℝ => -Real.tanh (-u)) atBot (𝓝 (-1)) :=
      (tt.comp tendsto_neg_atBot_atTop).neg
    exact h.congr (fun u => by rw [Real.tanh_neg, neg_neg])
  have key : ∀ (F f : ℝ → ℝ) (B : ℝ), (∀ x, HasDerivAt F (f x) x) → Continuous f →
      (∀ x, 0 ≤ f x) → (∀ x, |F x| ≤ B) → Integrable f := by
    intro F f B hd hcn h0 hB
    refine integrable_of_intervalIntegral_norm_bounded (l := atTop) (a := fun i : ℝ => -i)
      (b := fun i : ℝ => i) (2 * B) (fun i => hcn.integrableOn_Ioc) tendsto_neg_atTop_atBot
      tendsto_id (Eventually.of_forall fun i => ?_)
    have h1 : ∫ x in (-i)..i, ‖f x‖ = F i - F (-i) := by
      have e : (fun x => ‖f x‖) = f := by
        funext x; rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
      rw [e]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (hcn.intervalIntegrable _ _)
    rw [h1]
    have := abs_le.mp (hB i)
    have := abs_le.mp (hB (-i))
    linarith
  intro c hc
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hcs : c = Real.sqrt c ^ 2 := (Real.sq_sqrt hc.le).symm
  have G := gen (Real.sqrt c) c (fun y => (Real.cosh (Real.sqrt c * y / 2))⁻¹)
    (fun y => Real.tanh (Real.sqrt c * y / 2)) hs.ne' hcs (hE0 _) (hT0 _) (fun y => hTE0 _)
  beta_reduce at G
  obtain ⟨C1, C2, C3, C4, C5, C6⟩ := G
  -- Qdot in closed form
  have val : ∀ (σ y Ch Sh : ℝ), σ ≠ 0 → Ch ≠ 0 →
      3 * 1 * (Ch⁻¹ * Ch⁻¹) + 3 * σ ^ 2 * ((-(Sh * (1 / (2 * σ) * y / 2)) / Ch ^ 2) * Ch⁻¹
        + Ch⁻¹ * (-(Sh * (1 / (2 * σ) * y / 2)) / Ch ^ 2))
      = 3 * Ch⁻¹ ^ 2 - 3 / 2 * σ * y * Ch⁻¹ ^ 2 * (Sh / Ch) := by
    intro σ y Ch Sh h1 h2
    field_simp
    ring
  have hQd : ∀ y, Qdot c y = 3 * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2
      - 3 / 2 * Real.sqrt c * y * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2
        * Real.tanh (Real.sqrt c * y / 2) := by
    intro y
    have hsq : HasDerivAt (fun c' : ℝ => Real.sqrt c') (1 / (2 * Real.sqrt c)) c :=
      Real.hasDerivAt_sqrt hc.ne'
    have hu : HasDerivAt (fun c' : ℝ => Real.sqrt c' * y / 2) (1 / (2 * Real.sqrt c) * y / 2) c :=
      (hsq.mul_const y).div_const 2
    have hne : Real.cosh (Real.sqrt c * y / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hinv : HasDerivAt (fun c' : ℝ => (Real.cosh (Real.sqrt c' * y / 2))⁻¹) _ c :=
      hu.cosh.inv hne
    have hfull : HasDerivAt (fun c' : ℝ => 3 * c' * ((Real.cosh (Real.sqrt c' * y / 2))⁻¹
        * (Real.cosh (Real.sqrt c' * y / 2))⁻¹)) _ c :=
      ((hasDerivAt_id' c).const_mul 3).mul (hinv.mul hinv)
    have e : (fun c' : ℝ => Q c' y) = fun c' : ℝ => 3 * c' *
        ((Real.cosh (Real.sqrt c' * y / 2))⁻¹ * (Real.cosh (Real.sqrt c' * y / 2))⁻¹) := by
      funext z; unfold Q; ring
    have hv := val (Real.sqrt c) y (Real.cosh (Real.sqrt c * y / 2))
      (Real.sinh (Real.sqrt c * y / 2)) hs.ne' hne
    rw [← hcs] at hv
    show deriv (fun c' : ℝ => Q c' y) c = _
    rw [e, hfull.deriv, Real.tanh_eq_sinh_div_cosh]
    linear_combination hv
  have hQd' : (fun y => Qdot c y) = fun y => 3 * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2
      - 3 / 2 * Real.sqrt c * y * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2
        * Real.tanh (Real.sqrt c * y / 2) := funext hQd
  -- limits
  have linT : Tendsto (fun y : ℝ => Real.sqrt c * y / 2) atTop atTop := by
    have h : Tendsto (fun y : ℝ => Real.sqrt c / 2 * y) atTop atTop :=
      tendsto_id.const_mul_atTop (half_pos hs)
    exact h.congr (fun y => by ring)
  have linB : Tendsto (fun y : ℝ => Real.sqrt c * y / 2) atBot atBot := by
    have h : Tendsto (fun y : ℝ => Real.sqrt c / 2 * y) atBot atBot :=
      tendsto_id.const_mul_atBot (half_pos hs)
    exact h.congr (fun y => by ring)
  have tT : Tendsto (fun y : ℝ => Real.tanh (Real.sqrt c * y / 2)) atTop (𝓝 1) := tt.comp linT
  have tB : Tendsto (fun y : ℝ => Real.tanh (Real.sqrt c * y / 2)) atBot (𝓝 (-1)) :=
    tb.comp linB
  have bound : ∀ y : ℝ, ‖y * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2‖ ≤ 4 / c / |y| := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp
    have hy' : 0 < |y| := abs_pos.mpr hy
    have h1 : |Real.sqrt c * y / 2| ≤ Real.sinh |Real.sqrt c * y / 2| :=
      Real.self_le_sinh_iff.mpr (abs_nonneg _)
    have h2 : Real.sinh |Real.sqrt c * y / 2| < Real.cosh |Real.sqrt c * y / 2| :=
      Real.sinh_lt_cosh _
    rw [Real.cosh_abs] at h2
    have h3 : |Real.sqrt c * y / 2| ^ 2 ≤ Real.cosh (Real.sqrt c * y / 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2.le) 2
    have h4 : |Real.sqrt c * y / 2| ^ 2 = c * |y| ^ 2 / 4 := by
      rw [sq_abs, sq_abs, div_pow, mul_pow, ← hcs]; norm_num
    rw [h4] at h3
    have hpos : 0 < c * |y| ^ 2 / 4 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
      (0:ℝ) ≤ ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2), inv_pow]
    calc |y| * (Real.cosh (Real.sqrt c * y / 2) ^ 2)⁻¹
        ≤ |y| * (c * |y| ^ 2 / 4)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hpos h3) hy'.le
      _ = 4 / c / |y| := by field_simp
  have eT : Tendsto (fun y : ℝ => y * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2) atTop (𝓝 0) :=
    squeeze_zero_norm bound
      ((tendsto_const_nhds (x := 4 / c)).div_atTop tendsto_abs_atTop_atTop)
  have eB : Tendsto (fun y : ℝ => y * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2) atBot (𝓝 0) :=
    squeeze_zero_norm bound
      ((tendsto_const_nhds (x := 4 / c)).div_atTop tendsto_abs_atBot_atTop)
  have hZ : ∀ y, 3 / Real.sqrt c * (1 + Real.tanh (Real.sqrt c * y / 2))
      + 3 / 2 * (y * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2) = Z c y := by
    intro y
    unfold Z Q
    field_simp
  have hEc : Continuous (fun y : ℝ => (Real.cosh (Real.sqrt c * y / 2))⁻¹) :=
    (Real.continuous_cosh.comp (by fun_prop)).inv₀ (fun y => (Real.cosh_pos _).ne')
  have hTlt : ∀ u : ℝ, |Real.tanh u| ≤ 1 := fun u => (Real.abs_tanh_lt_one u).le
  refine ⟨C1, C2, fun y => ?_, fun y => ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun f => L c f y) hQd').trans (C3 y)
  · rw [hQd y]; exact C4 y
  · have h := ((tB.const_add 1).const_mul (3 / Real.sqrt c)).add (eB.const_mul (3 / 2))
    have e0 : (0:ℝ) = 3 / Real.sqrt c * (1 + -1) + 3 / 2 * 0 := by ring
    rw [e0]
    exact h.congr hZ
  · have h := ((tT.const_add 1).const_mul (3 / Real.sqrt c)).add (eT.const_mul (3 / 2))
    have e0 : 6 / Real.sqrt c = 3 / Real.sqrt c * (1 + 1) + 3 / 2 * 0 := by ring
    rw [e0]
    exact h.congr hZ
  · have hint : Integrable (fun y : ℝ => 3 * c * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2) :=
      key _ _ (6 * Real.sqrt c) C5 (continuous_const.mul (hEc.pow 2)) (fun y => by positivity)
        (fun y => by
          rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 6 * Real.sqrt c)]
          nlinarith [hTlt (Real.sqrt c * y / 2)])
    have I1 : ∫ y : ℝ, 3 * c * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2
        = 6 * Real.sqrt c * 1 - 6 * Real.sqrt c * (-1) :=
      integral_of_hasDerivAt_of_tendsto C5 hint (tB.const_mul (6 * Real.sqrt c))
        (tT.const_mul (6 * Real.sqrt c))
    show ∫ y : ℝ, 3 * c * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2 = _
    rw [I1]; ring
  · have hint : Integrable
        (fun y : ℝ => (3 * c * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2) ^ 2) :=
      key _ _ (36 * Real.sqrt c ^ 3) C6 ((continuous_const.mul (hEc.pow 2)).pow 2)
        (fun y => by positivity)
        (fun y => by
          have hT1 := hTlt (Real.sqrt c * y / 2)
          have hT3 : |Real.tanh (Real.sqrt c * y / 2) ^ 3| ≤ 1 := by
            rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hT1
          have hX : |Real.tanh (Real.sqrt c * y / 2) - Real.tanh (Real.sqrt c * y / 2) ^ 3 / 3|
              ≤ 2 := by
            have a1 := abs_le.mp hT1
            have a3 := abs_le.mp hT3
            rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a3.1, a3.2]
          have hp : (0:ℝ) < 18 * Real.sqrt c ^ 3 := by positivity
          rw [abs_mul, abs_of_pos hp]
          nlinarith [hX, hp])
    have I2 : ∫ y : ℝ, (3 * c * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2) ^ 2
        = 18 * Real.sqrt c ^ 3 * (1 - 1 ^ 3 / 3) - 18 * Real.sqrt c ^ 3 * (-1 - (-1) ^ 3 / 3) :=
      integral_of_hasDerivAt_of_tendsto C6 hint
        ((tB.sub ((tB.pow 3).div_const 3)).const_mul (18 * Real.sqrt c ^ 3))
        ((tT.sub ((tT.pow 3).div_const 3)).const_mul (18 * Real.sqrt c ^ 3))
    show ∫ y : ℝ, (3 * c * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2) ^ 2 = _
    rw [I2]; ring
