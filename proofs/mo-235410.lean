import OMAStatements.S_mo_235410

open OMA.S_mo_235410

theorem OMA.solution : type_of% @OMA.S_mo_235410.main := by
  intro a t x h
  constructor
  · have ht : deriv (fun s => u a s x) t =
        (-a * Real.exp (-t) * Real.cos x) / (1 + a * Real.exp (-t) * Real.cos x) := by
      unfold u
      rw [deriv.log (f := fun s : ℝ => 1 + a * Real.exp (-s) * Real.cos x) (by fun_prop) h]
      simp [div_eq_mul_inv, deriv_exp (x := t) (f := fun s : ℝ => -s) (by fun_prop)]
      <;> ring
    have hx : ∀ y : ℝ, 1 + a * Real.exp (-t) * Real.cos y ≠ 0 →
        deriv (fun z => u a t z) y =
          (-a * Real.exp (-t) * Real.sin y) / (1 + a * Real.exp (-t) * Real.cos y) := by
      intro y hy
      simp [u, Real.deriv_log, hy, div_eq_mul_inv]
      <;> ring
    have heq : deriv (fun y => u a t y) =ᶠ[nhds x]
        (fun y => (-a * Real.exp (-t) * Real.sin y) / (1 + a * Real.exp (-t) * Real.cos y)) := by
      have hc : Continuous (fun y : ℝ => 1 + a * Real.exp (-t) * Real.cos y) := by fun_prop
      filter_upwards [hc.continuousAt.eventually_ne h] with y hy
      exact hx y hy
    rw [ht, Filter.EventuallyEq.deriv_eq heq, hx x h]
    rw [deriv_fun_div (c := fun y : ℝ => -a * Real.exp (-t) * Real.sin y) (d := fun y : ℝ => 1 + a * Real.exp (-t) * Real.cos y) (by fun_prop) (by fun_prop) h]
    simp [div_eq_mul_inv]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq x]
  · simp [u, Real.cos_add]