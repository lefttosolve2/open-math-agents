import OMAStatements.S_mo_255272

theorem OMA.solution : type_of% @OMA.S_mo_255272.main := by
  intro U _ _ _ Q hsym
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [Submodule.mem_orthogonal, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      LinearMap.mem_ker]
    constructor
    · intro hx
      have h0 : inner ℝ (Q x) (Q x) = 0 :=
        (hsym (Q x) x).symm.trans (hx (Q (Q x)) ⟨Q x, rfl⟩)
      exact inner_self_eq_zero.mp h0
    · rintro hx y ⟨z, rfl⟩
      rw [hsym, hx, inner_zero_right]
  · intro x hx z hz
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hz
    rw [real_inner_comm, hsym, hz, inner_zero_right]
  · intro x y hxy
    apply Subtype.ext
    have hker : x.1 - y.1 ∈ LinearMap.ker Q.toLinearMap := by
      dsimp only at hxy
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hxy, sub_self]
    have horth : x.1 - y.1 ∈ (LinearMap.ker Q.toLinearMap)ᗮ := Submodule.sub_mem _ x.2 y.2
    have h0 : inner ℝ (x.1 - y.1) (x.1 - y.1) = 0 := horth (x.1 - y.1) hker
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
