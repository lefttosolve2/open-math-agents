import OMAStatements.S_mo_223016
import Mathlib

/-!
The statement is false. Take f(t,x,y) = 1 + (x cos t + y sin t)^2. Then
K f t a b = -2 (w₁ cos t + w₂ sin t)^2 with w the last two components of a × b, a vector of
norm at most 1, so v(t) = (0, cos t, sin t) is a smooth minimizing field. A constant minimizing
vector v would be a unit vector with v₂² ≥ 1 (t = 0) and v₃² ≥ 1 (t = π/2), which is impossible.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223016.main) := by
  intro h
  have hd1 : ∀ c : ℝ, deriv (fun s : ℝ => 1 + c * (s * s)) = fun s => 2 * c * s := by
    intro c
    funext s
    have h0 : HasDerivAt (fun x : ℝ => 1 + c * (x * x)) (c * (1 * s + s * 1)) s :=
      (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).const_mul c).const_add 1
    rw [h0.deriv]
    ring
  have hd2 : ∀ c : ℝ, deriv (deriv (fun s : ℝ => 1 + c * (s * s))) 0 = 2 * c := by
    intro c
    rw [hd1]
    have h0 : HasDerivAt (fun s : ℝ => 2 * c * s) (2 * c * 1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_mul (2 * c)
    rw [h0.deriv, mul_one]
  have key : ∀ (a1 a2 a3 b1 b2 b3 c s : ℝ), a1 * a1 + a2 * a2 + a3 * a3 = 1 →
      b1 * b1 + b2 * b2 + b3 * b3 = 1 → a1 * b1 + a2 * b2 + a3 * b3 = 0 → c ^ 2 + s ^ 2 = 1 →
      ((a1 * b2 - b1 * a2) * c + (a1 * b3 - b1 * a3) * s) ^ 2 ≤ 1 := by
    intro a1 a2 a3 b1 b2 b3 c s ha hb hab hcs
    have e : (a1 * b2 - b1 * a2) ^ 2 + (a1 * b3 - b1 * a3) ^ 2 + (a2 * b3 - a3 * b2) ^ 2 = 1 := by
      linear_combination (b1 * b1 + b2 * b2 + b3 * b3) * ha + hb -
        (a1 * b1 + a2 * b2 + a3 * b3) * hab
    have e2 : ((a1 * b2 - b1 * a2) * c + (a1 * b3 - b1 * a3) * s) ^ 2 +
        ((a1 * b2 - b1 * a2) * s - (a1 * b3 - b1 * a3) * c) ^ 2 + (a2 * b3 - a3 * b2) ^ 2 = 1 := by
      linear_combination ((a1 * b2 - b1 * a2) ^ 2 + (a1 * b3 - b1 * a3) ^ 2) * hcs + e
    nlinarith [sq_nonneg ((a1 * b2 - b1 * a2) * s - (a1 * b3 - b1 * a3) * c),
      sq_nonneg (a2 * b3 - a3 * b2)]
  obtain ⟨f, hf⟩ : ∃ f : OMA.S_mo_223016.V → ℝ,
      f = fun q => 1 + (q.2.1 * Real.cos q.1 + q.2.2 * Real.sin q.1) ^ 2 := ⟨_, rfl⟩
  have hfs : ∀ t x y : ℝ, (fun s : ℝ => f (t, s * x, s * y)) =
      fun s => 1 + (x * Real.cos t + y * Real.sin t) ^ 2 * (s * s) := by
    intro t x y
    funext s
    rw [hf]
    show 1 + (s * x * Real.cos t + s * y * Real.sin t) ^ 2 = _
    ring
  have hK : ∀ (t : ℝ) (a b : OMA.S_mo_223016.V), OMA.S_mo_223016.K f t a b =
      -(2 * ((a.1 * b.2.1 - b.1 * a.2.1) * Real.cos t +
        (a.1 * b.2.2 - b.1 * a.2.2) * Real.sin t) ^ 2) := by
    intro t a b
    show -deriv (deriv (fun s : ℝ => f (t, s * (a.1 * b.2.1 - b.1 * a.2.1),
      s * (a.1 * b.2.2 - b.1 * a.2.2)))) 0 = _
    rw [hfs, hd2]
  have hex := h f ?_ ?_ ?_ ?_ ?_
  · obtain ⟨v, hv⟩ := hex
    have hfr0 : OMA.S_mo_223016.frame OMA.S_mo_223016.axis (0, 1, 0) :=
      ⟨by show (1 : ℝ) * 1 + 0 * 0 + 0 * 0 = 1; ring,
        by show (0 : ℝ) * 0 + 1 * 1 + 0 * 0 = 1; ring,
        by show (1 : ℝ) * 0 + 0 * 1 + 0 * 0 = 0; ring⟩
    have hfr1 : OMA.S_mo_223016.frame OMA.S_mo_223016.axis (0, 0, 1) :=
      ⟨by show (1 : ℝ) * 1 + 0 * 0 + 0 * 0 = 1; ring,
        by show (0 : ℝ) * 0 + 0 * 0 + 1 * 1 = 1; ring,
        by show (1 : ℝ) * 0 + 0 * 0 + 0 * 1 = 0; ring⟩
    have hA := (hv 0).2 OMA.S_mo_223016.axis (0, 1, 0) hfr0
    have hB := (hv (Real.pi / 2)).2 OMA.S_mo_223016.axis (0, 0, 1) hfr1
    rw [hK, hK] at hA hB
    have hA' : -(2 * ((1 * v.2.1 - v.1 * 0) * Real.cos 0 +
        (1 * v.2.2 - v.1 * 0) * Real.sin 0) ^ 2) ≤
        -(2 * ((1 * 1 - 0 * 0) * Real.cos 0 + (1 * 0 - 0 * 0) * Real.sin 0) ^ 2) := hA
    have hB' : -(2 * ((1 * v.2.1 - v.1 * 0) * Real.cos (Real.pi / 2) +
        (1 * v.2.2 - v.1 * 0) * Real.sin (Real.pi / 2)) ^ 2) ≤
        -(2 * ((1 * 0 - 0 * 0) * Real.cos (Real.pi / 2) +
          (1 * 1 - 0 * 0) * Real.sin (Real.pi / 2)) ^ 2) := hB
    rw [Real.cos_zero, Real.sin_zero] at hA'
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at hB'
    have hv1 : v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2 = 1 := (hv 0).1.2.1
    nlinarith [mul_self_nonneg v.1]
  · rw [hf]
    fun_prop
  · intro q
    rw [hf]
    show (0 : ℝ) < 1 + (q.2.1 * Real.cos q.1 + q.2.2 * Real.sin q.1) ^ 2
    positivity
  · intro t
    rw [hf]
    show 1 + ((0 : ℝ) * Real.cos t + 0 * Real.sin t) ^ 2 = 1
    ring
  · intro t x y
    rw [hfs, hd1]
    simp
  · refine ⟨fun t => (0, Real.cos t, Real.sin t), by fun_prop, fun t => ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
    · show (1 : ℝ) * 1 + 0 * 0 + 0 * 0 = 1
      ring
    · show (0 : ℝ) * 0 + Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1
      linear_combination Real.cos_sq_add_sin_sq t
    · show (1 : ℝ) * 0 + 0 * Real.cos t + 0 * Real.sin t = 0
      ring
    · intro a b hab
      have hk := key a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 (Real.cos t) (Real.sin t)
        hab.1 hab.2.1 hab.2.2 (Real.cos_sq_add_sin_sq t)
      rw [hK, hK]
      show -(2 * ((1 * Real.cos t - 0 * 0) * Real.cos t +
          (1 * Real.sin t - 0 * 0) * Real.sin t) ^ 2) ≤
        -(2 * ((a.1 * b.2.1 - b.1 * a.2.1) * Real.cos t +
          (a.1 * b.2.2 - b.1 * a.2.2) * Real.sin t) ^ 2)
      have hl : (1 * Real.cos t - 0 * 0) * Real.cos t + (1 * Real.sin t - 0 * 0) * Real.sin t
          = 1 := by
        linear_combination Real.cos_sq_add_sin_sq t
      rw [hl]
      linarith
