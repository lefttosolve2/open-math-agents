import OMAStatements.S_mo_89044
import Mathlib

theorem OMA.aux_first (c x : ℝ) :
    HasDerivAt (fun x => c / Real.cosh x) (-(c * Real.sinh x) / Real.cosh x ^ 2) x := by
  have h := (hasDerivAt_const x c).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  refine h.congr_deriv ?_
  ring

theorem OMA.aux_second (c : ℝ) :
    HasDerivAt (fun x => -(c * Real.sinh x) / Real.cosh x ^ 2) (-c) 0 := by
  have hn : HasDerivAt (fun x => -(c * Real.sinh x)) (-(c * Real.cosh 0)) 0 :=
    ((Real.hasDerivAt_sinh 0).const_mul c).neg
  have hden : HasDerivAt (fun x => Real.cosh x ^ 2)
      ((2 : ℕ) * Real.cosh 0 ^ (2 - 1) * Real.sinh 0) 0 :=
    (Real.hasDerivAt_cosh 0).fun_pow 2
  have hne : Real.cosh 0 ^ 2 ≠ 0 := by simp [Real.cosh_zero]
  have h := hn.fun_div hden hne
  refine h.congr_deriv ?_
  simp [Real.cosh_zero, Real.sinh_zero]

theorem OMA.aux_dd (c : ℝ) : deriv (deriv (fun x => c / Real.cosh x)) 0 = -c := by
  have hd : deriv (fun x => c / Real.cosh x)
      = fun x => -(c * Real.sinh x) / Real.cosh x ^ 2 := by
    funext x
    exact (OMA.aux_first c x).deriv
  rw [hd]
  exact (OMA.aux_second c).deriv

theorem OMA.solution : type_of% @OMA.S_mo_89044.main := by
  intro u
  have hc_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hc_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hdd : deriv (deriv u) 0 = -(1 / Real.sqrt 2) := OMA.aux_dd (1 / Real.sqrt 2)
  have hu0 : u 0 = 1 / Real.sqrt 2 := by
    show (1 / Real.sqrt 2) / Real.cosh 0 = 1 / Real.sqrt 2
    rw [Real.cosh_zero, div_one]
  rw [hdd, hu0]
  intro h
  nlinarith [hc_pos, hc_sq]
