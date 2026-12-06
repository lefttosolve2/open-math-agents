import OMAStatements.S_mo_182053

open OMA.S_mo_182053 in
theorem OMA.solution : type_of% @OMA.S_mo_182053.main := by
  rintro ⟨A, h⟩
  have hpq := h (fun _ => 0) ![1, 3/5, 0, 0] (by simp) (by simp [interval]; norm_num)
  have hqr := h ![1, 3/5, 0, 0] ![2, 0, 0, 0] (by simp) (by simp [interval]; norm_num)
  have hpr := h (fun _ => 0) ![2, 0, 0, 0] (by simp) (by simp [interval])
  have e1 : Real.sqrt (interval (fun _ => 0) ![1, 3/5, 0, 0]) = 4/5 := by
    rw [show interval (fun _ => 0) ![1, 3/5, 0, 0] = (4/5 : ℝ)^2 by simp [interval]; norm_num]
    exact Real.sqrt_sq (by norm_num)
  have e2 : Real.sqrt (interval ![1, 3/5, 0, 0] ![2, 0, 0, 0]) = 4/5 := by
    rw [show interval ![1, 3/5, 0, 0] ![2, 0, 0, 0] = (4/5 : ℝ)^2 by simp [interval]; norm_num]
    exact Real.sqrt_sq (by norm_num)
  have e3 : Real.sqrt (interval (fun _ => 0) ![2, 0, 0, 0]) = 2 := by
    rw [show interval (fun _ => 0) ![2, 0, 0, 0] = (2 : ℝ)^2 by simp [interval]]
    exact Real.sqrt_sq (by norm_num)
  rw [e1] at hpq
  rw [e2] at hqr
  rw [e3] at hpr
  have ub : (8/5 : ℝ) ∈ upperBounds ((fun f : Event → ℝ => |f ![2, 0, 0, 0] - f (fun _ => 0)|) '' A) := by
    rintro _ ⟨f, hf, rfl⟩
    have h1 := hpq.1 ⟨f, hf, rfl⟩
    have h2 := hqr.1 ⟨f, hf, rfl⟩
    simp only at h1 h2 ⊢
    have := abs_add_le (f ![2, 0, 0, 0] - f ![1, 3/5, 0, 0]) (f ![1, 3/5, 0, 0] - f (fun _ => 0))
    rw [show f ![2, 0, 0, 0] - f ![1, 3/5, 0, 0] + (f ![1, 3/5, 0, 0] - f (fun _ => 0))
      = f ![2, 0, 0, 0] - f (fun _ => 0) by ring] at this
    linarith
  have := hpr.2 ub
  norm_num at this
