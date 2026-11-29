import OMAStatements.S_mo_218595
import Mathlib

open OMA.S_mo_218595

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218595.main) := by
  intro h
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 - Real.exp (-x)) (Real.exp (-x)) x := by
    intro x
    have := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_sub 2
    simpa using this
  have hderiv : deriv (fun x : ℝ => 2 - Real.exp (-x)) = fun x => Real.exp (-x) := by
    funext x; exact (hd x).deriv
  have hpos : ∀ x : ℝ, 0 ≤ x → 1 ≤ 2 - Real.exp (-x) := by
    intro x hx
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hle : ∀ x : ℝ, 2 - Real.exp (-x) ≤ 2 := by
    intro x; have := Real.exp_pos (-x); linarith
  have key := h (fun x => 2 - Real.exp (-x)) 0 le_rfl
    (fun x hx => by linarith [hpos x hx])
    (fun x _ => (hd x).differentiableAt)
    ⟨⟨0, fun x hx => by linarith [hpos x hx]⟩, fun c hc => by
      constructor
      · refine Asymptotics.IsBigO.of_bound 2 ?_
        filter_upwards [Filter.eventually_ge_atTop 0] with x hx
        have h1 := hpos (c * x) (by positivity)
        have h2 := hle (c * x)
        have h3 := hpos x hx
        rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
        linarith
      · refine Asymptotics.IsBigO.of_bound 2 ?_
        filter_upwards [Filter.eventually_ge_atTop 0] with x hx
        have h1 := hpos (c * x) (by positivity)
        have h2 := hle x
        have h3 := hpos x hx
        rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
        linarith⟩
    ⟨0, fun x _ => by rw [hderiv]; exact Real.exp_pos _⟩
    ⟨0, Or.inr (by
      rw [hderiv]
      intro x _ y _ hxy
      exact Real.exp_le_exp.mpr (by linarith))⟩
  rw [hderiv] at key
  obtain ⟨_, hth⟩ := key
  have hO := (hth 2 (by norm_num)).2
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  set x := max N (|C| + 1) with hx
  have hxN : N ≤ x := le_max_left _ _
  have hxC : |C| + 1 ≤ x := le_max_right _ _
  have := hN x hxN
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  -- exp(-x) ≤ C * exp(-(2x))  ⇒  exp x ≤ C
  have e1 : Real.exp (-x) = Real.exp x * Real.exp (-(2 * x)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1] at this
  have hp := Real.exp_pos (-(2 * x))
  have h2 : Real.exp x ≤ C := le_of_mul_le_mul_right this hp
  have h3 := Real.add_one_le_exp x
  have h4 := le_abs_self C
  linarith

