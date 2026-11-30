import OMAStatements.S_mo_66613

theorem OMA.solution : type_of% @OMA.S_mo_66613.main := by
  intro ε hε m
  let k : ℝ := (Real.sqrt 2 + 2) / ε
  let a (x : ℝ) := 4*x*(1-x)
  let F (x : ℝ) := ε/2 * (1 + Real.sin (k*(x-1/2)))
  let H (x : ℝ) := (a x)^m * F x
  refine ⟨H, by dsimp [H, a, F]; fun_prop, ?_, ⟨F, by dsimp [F]; fun_prop, fun _ => rfl⟩, ?_⟩
  · intro x hx
    have h₀ : 0 ≤ a x := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    have h₁ : a x ≤ 1 := by dsimp [a]; nlinarith only [sq_nonneg (2*x-1)]
    have hF₀ : 0 ≤ F x := mul_nonneg (by positivity) (by linarith [Real.neg_one_le_sin (k*(x-1/2))])
    have hF₁ : F x ≤ ε := by
      dsimp [F]
      nlinarith only [hε, mul_nonneg hε.le (sub_nonneg.mpr (Real.sin_le_one (k*(x-1/2))))]
    exact ⟨mul_nonneg (pow_nonneg h₀ _) hF₀,
      (mul_le_of_le_one_left hF₀ (pow_le_one₀ h₀ h₁)).trans hF₁⟩
  · have hId := hasDerivAt_id (1/2 : ℝ)
    have ha : HasDerivAt a 0 (1/2) := by
      have ht := (hId.const_mul 4).mul (hId.const_sub 1)
      have he : (4 : ℝ)*1*(1-id (1/2 : ℝ)) + 4*id (1/2 : ℝ)*(-1) = 0 := by norm_num [id]
      rw [he] at ht
      exact ht
    have hb : HasDerivAt (fun x => k*(x-1/2)) k (1/2) := by
      simpa only [id_eq, mul_one] using (hId.sub_const (1/2)).const_mul k
    have hF : HasDerivAt F (ε/2*k) (1/2) := by
      simpa [F] using (hb.sin.const_add 1).const_mul (ε/2)
    have he : a (1/2) = 1 := by norm_num [a]
    have hd := ((ha.pow m).mul hF).deriv
    simp only [Pi.pow_apply, he, one_pow, mul_zero, zero_mul, zero_add, one_mul] at hd
    change deriv H (1/2) = ε/2*k at hd
    rw [hd]
    dsimp [k]
    have he : ε/2 * ((Real.sqrt 2 + 2)/ε) = (Real.sqrt 2 + 2)/2 := by field_simp
    rw [he]
    linarith