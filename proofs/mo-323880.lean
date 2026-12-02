import OMAStatements.S_mo_323880

theorem OMA.solution : type_of% @OMA.S_mo_323880.main := by
  intro u p q f rho E hbc hu0 hq hpde
  have hu_zero : (fun t => u t 0) = fun _ => (0 : ℝ) := funext fun t => (hbc t).1
  have hu_one : (fun t => u t 1) = fun _ => (0 : ℝ) := funext fun t => (hbc t).2
  have hu0_eq : u 0 = p := funext hu0
  have hd0 : deriv (fun t => u t 0) = fun _ => (0 : ℝ) := by
    rw [hu_zero]; ext t; exact deriv_const t (0 : ℝ)
  have hd1 : deriv (fun t => u t 1) = fun _ => (0 : ℝ) := by
    rw [hu_one]; ext t; exact deriv_const t (0 : ℝ)
  have hdd0 : deriv (deriv (fun t => u t 0)) 0 = 0 := by
    rw [hd0]; exact deriv_const 0 (0 : ℝ)
  have hdd1 : deriv (deriv (fun t => u t 1)) 0 = 0 := by
    rw [hd1]; exact deriv_const 0 (0 : ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hq 0, hd0]
  · rw [← hq 1, hd1]
  · have h := hpde 0
    rw [hdd0, hu0_eq, mul_zero, zero_sub] at h
    linarith
  · have h := hpde 1
    rw [hdd1, hu0_eq, mul_zero, zero_sub] at h
    linarith
