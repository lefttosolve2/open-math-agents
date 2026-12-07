import OMAStatements.S_mo_66613

namespace OMA.S_mo_66613

theorem whole : ∀ (ε : ℝ) (hε : 0 < ε) (m : ℕ),
    ∃ H : ℝ → ℝ, ContDiff ℝ ⊤ H ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ H x ∧ H x ≤ ε) ∧
      (∃ F : ℝ → ℝ, ContDiff ℝ ⊤ F ∧ ∀ x, H x = (4*x*(1-x))^m * F x) ∧
      deriv H (1/2) > Real.sqrt 2 / 2 := by
  intro ε hε m
  let N : ℝ := (Real.sqrt 2 + 2) / ε
  let F : ℝ → ℝ := fun x => ε / 2 * (1 + Real.sin (N * (x - 1/2)))
  let H : ℝ → ℝ := fun x => (4*x*(1-x))^m * F x
  have hF : ContDiff ℝ ⊤ F := by dsimp [F]; fun_prop
  refine ⟨H, ?_, ?_, ⟨F, hF, fun _ => rfl⟩, ?_⟩
  · dsimp [H, F]
    fun_prop
  · intro x hx
    have ha0 : 0 ≤ 4*x*(1-x) := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    have ha1 : 4*x*(1-x) ≤ 1 := by nlinarith [sq_nonneg (2*x-1)]
    have hp0 : 0 ≤ (4*x*(1-x))^m := pow_nonneg ha0 m
    have hp1 : (4*x*(1-x))^m ≤ 1 := pow_le_one₀ ha0 ha1
    have hf0 : 0 ≤ F x := by
      dsimp [F]
      exact mul_nonneg (by positivity) (by linarith [Real.neg_one_le_sin (N * (x - 1/2))])
    have hf1 : F x ≤ ε := by
      dsimp [F]
      nlinarith [Real.sin_le_one (N * (x - 1/2))]
    refine ⟨mul_nonneg hp0 hf0, ?_⟩
    calc H x ≤ 1 * F x := mul_le_mul_of_nonneg_right hp1 hf0
         _ ≤ ε := by simpa using hf1
  · have ha : HasDerivAt (fun x : ℝ => 4*x*(1-x)) 0 (1/2) := by
      have h := (((hasDerivAt_id (1/2 : ℝ)).const_mul 4).mul
        ((hasDerivAt_const (1/2 : ℝ) 1).sub (hasDerivAt_id (1/2 : ℝ))))
      norm_num at h
      exact h
    have hs : HasDerivAt (fun x : ℝ => Real.sin (N * (x - 1/2))) N (1/2) := by
      have h := (((hasDerivAt_id (1/2 : ℝ)).sub_const (1/2)).const_mul N).sin
      simpa using h
    have hf : HasDerivAt F (ε/2*N) (1/2) := by
      simpa [F] using ((hasDerivAt_const (1/2 : ℝ) 1).add hs).const_mul (ε/2)
    have hh : HasDerivAt H (ε/2*N) (1/2) := by
      have h := (ha.pow m).mul hf
      norm_num at h
      exact h
    rw [hh.deriv]
    have he : ε/2*N = (Real.sqrt 2 + 2)/2 := by
      dsimp [N]
      field_simp
      <;> ring
    rw [he]
    linarith

end OMA.S_mo_66613

theorem OMA.solution : type_of% @OMA.S_mo_66613.main := OMA.S_mo_66613.whole
