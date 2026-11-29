import OMAStatements.S_mo_391898

theorem OMA.solution : type_of% @OMA.S_mo_391898.main := by
  intro A B C D u v k hk hD
  let e := k*u/(1+k)
  let E := A+e • (B-A)
  let F := A-(k*v) • (C-A)
  have hscalar : e+k*e = k*u := by
    dsimp only [e]
    have hd : 1+k ≠ 0 := by positivity
    field_simp [hd] <;> ring
  have heq : -e = e*k-k*u := calc
    -e = e*k-(e+k*e) := by ring
    _ = e*k-k*u := by rw [hscalar]
  have h : F-E = (-k) • (D-E) := by
    dsimp [E,F]
    rw [hD]
    match_scalars <;> (first | ring1 | exact heq | (linear_combination hscalar; done) | linear_combination -hscalar)
  refine ⟨E,F,rfl,rfl,h,?_⟩
  intro hne
  rw [h, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hk]
  exact mul_div_cancel_right₀ k (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))