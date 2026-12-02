import OMAStatements.S_mo_38790

theorem OMA.solution : type_of% @OMA.S_mo_38790.main := by
  intro g₀ g₁ g₂ h₁ d d₀ d₂ h hg0 hg1 hg2 hh0 hd0 hd1 hd2 hdh hrec
  have hl := hd1.add ((hasDerivAt_id (0 : ℝ)).mul hdh)
  have hr := ((hasDerivAt_id (0 : ℝ)).div_const 2).mul (hd2.add hd0)
  have heq : (fun t : ℝ => g₁ t + t*h₁ t) = (fun t : ℝ => (t/2)*(g₂ t+g₀ t)) := by
    funext t
    exact hrec t
  change HasDerivAt (fun t : ℝ => g₁ t + t*h₁ t) (d + (1*h₁ 0 + 0*h)) 0 at hl
  change HasDerivAt (fun t : ℝ => (t/2)*(g₂ t+g₀ t)) ((1/2)*(g₂ 0+g₀ 0) + (0/2)*(d₂+d₀)) 0 at hr
  rw [heq] at hl
  have hu := hl.unique hr
  simp [hg0, hg1, hg2, hh0] at hu
  linarith