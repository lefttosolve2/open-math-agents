import OMAStatements.S_arxiv_1907_04714

open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04714.main := by
  intro E F _ _ _ _ _ _ a b ha hb h
  have ha' : ‖a†‖ ≤ 1 := by simpa using ha
  have heq : a† = b := by
    apply ContinuousLinearMap.ext
    intro x
    have hbx : ‖b x‖ ≤ ‖x‖ := by simpa using b.le_of_opNorm_le hb x
    have hax : ‖(a†) x‖ ≤ ‖x‖ := by simpa using (a†).le_of_opNorm_le ha' x
    have habx : a (b x) = x := congrArg (fun T : F →L[ℂ] F => T x) h
    have hi : inner ℂ ((a†) x) (b x) = inner ℂ x x := by rw [adjoint_inner_left, habx]
    have hn := norm_sub_sq (𝕜 := ℂ) ((a†) x) (b x)
    rw [hi, ← norm_sq_eq_re_inner] at hn
    have hs₁ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hax
    have hs₂ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hbx
    have hz : ‖(a†) x - b x‖ = 0 := by nlinarith [norm_nonneg ((a†) x - b x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  have he : a = b† := by
    simpa using congrArg (fun T : F →L[ℂ] E => T†) heq
  refine ⟨?_, he⟩
  rwa [he] at h
