import OMAStatements.S_mo_355873

theorem OMA.solution : type_of% @OMA.S_mo_355873.main := by
  intro K L _ _ _ _ B i
  letI : FiniteDimensional K L := B.finite
  let f := B.basis.coord i
  have hf : f (B.basis i) = 1 := by simp only [f,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same]
  have hc : IsClosed (f.ker : Set L) := isClosed_singleton.preimage f.continuous_of_finiteDimensional
  have hn : (f.ker : Set L).Nonempty := ⟨0,f.ker.zero_mem⟩
  have hm : B.basis i ∉ (f.ker : Set L) := by
    change f (B.basis i) ≠ 0
    rw [hf]
    exact one_ne_zero
  let r := Metric.infDist (B.basis i) (f.ker : Set L)
  have hr : 0 < r := by
    apply lt_of_le_of_ne Metric.infDist_nonneg
    intro he
    exact hm (hc.mem_iff_infDist_zero hn |>.2 he.symm)
  refine ⟨hr,fun a => ?_⟩
  let u : L := ∑ j, a j • B.basis j
  have hu : f u = a i := by
    simp only [u,f,map_sum,map_smul,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
    simp [smul_eq_mul]
  have hu' : u = ∑ j, a j • B.gen ^ (j : ℕ) := by simp [u,B.basis_eq_pow]
  rw [← hu']
  change ‖a i‖ ≤ r⁻¹ * ‖u‖
  by_cases ha : a i = 0
  · simp only [ha,norm_zero]
    positivity
  let z := B.basis i - (a i)⁻¹ • u
  have hz : z ∈ f.ker := by
    change f z = 0
    simp only [z,map_sub,map_smul,hf,hu,smul_eq_mul,inv_mul_cancel₀ ha,sub_self]
  have hrz : r ≤ ‖a i‖⁻¹ * ‖u‖ := by
    have he := Metric.infDist_le_dist_of_mem hz (x := B.basis i)
    simpa [r,z,dist_eq_norm,norm_smul] using he
  have hp := mul_le_mul_of_nonneg_left hrz (norm_nonneg (a i))
  rw [← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.2 ha),one_mul] at hp
  exact (le_inv_mul_iff₀ hr).2 (by simpa [mul_comm] using hp)
