import OMAStatements.S_mo_186732

theorem OMA.solution : type_of% @OMA.S_mo_186732.main := by
  intro hmain
  let v : ℕ → lp (fun _ : ℕ => ℝ) 2 := fun n => lp.single 2 n (1 : ℝ)
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h0 := congrArg (fun x : lp (fun _ : ℕ => ℝ) 2 => x i) hc
    simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single i] at h0
    · have hv : v i i = 1 := by simp [v, lp.single_apply]
      rw [hv, mul_one] at h0
      exact h0
    · intro j _ hji
      have hv : v j i = 0 := by simp [v, lp.single_apply, hji.symm]
      rw [hv, mul_zero]
    · intro hi'
      exact absurd hi hi'
  let S : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) := Submodule.span ℝ (Set.range v)
  let b : Module.Basis ℕ ℝ S := Module.Basis.span hli
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let φ : lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] ℝ :=
    (b.constr ℝ (fun n : ℕ => (n : ℝ))).comp (S.projectionOnto T hST)
  have hφv : ∀ n : ℕ, φ (v n) = (n : ℝ) := fun n => by
    have hmem : v n ∈ S := Submodule.subset_span (Set.mem_range_self n)
    change b.constr ℝ (fun k : ℕ => (k : ℝ)) (S.projectionOnto T hST (v n)) = (n : ℝ)
    rw [Submodule.projectionOnto_apply_of_mem_left hST hmem]
    have hbn : b n = ⟨v n, hmem⟩ := Module.Basis.span_apply hli n
    rw [← hbn, b.constr_basis]
  have hnotcont : ¬ Continuous φ := by
    intro hcont
    have hnhds : φ ⁻¹' Metric.ball (0 : ℝ) 1 ∈ nhds (0 : lp (fun _ : ℕ => ℝ) 2) :=
      (Metric.isOpen_ball.preimage hcont).mem_nhds (by simp [Metric.mem_ball])
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
    let x : lp (fun _ : ℕ => ℝ) 2 := (δ / 2) • v n
    have hx_ball : x ∈ Metric.ball (0 : lp (fun _ : ℕ => ℝ) 2) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [x, v]
      rw [norm_smul, lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one, mul_one,
        Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    have hfx : φ x ∈ Metric.ball (0 : ℝ) 1 := hsub hx_ball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hfx
    have hval : φ x = (δ / 2) * (n : ℝ) := by
      dsimp only [x]
      rw [map_smul, hφv, smul_eq_mul]
    rw [hval, abs_of_nonneg (by positivity)] at hfx
    have h2 : 2 < δ * (n : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hδ).mp hn
    linarith
  let A : lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] ↥φ.graph :=
    { toFun := fun x => ⟨(x, φ x), rfl⟩
      map_add' := fun x y => Subtype.ext (Prod.ext rfl (map_add φ x y))
      map_smul' := fun c x => Subtype.ext (Prod.ext rfl (map_smul φ c x)) }
  have hclosed : IsClosed {p : lp (fun _ : ℕ => ℝ) 2 × ↥φ.graph | p.2 = A p.1} := by
    have heq : {p : lp (fun _ : ℕ => ℝ) 2 × ↥φ.graph | p.2 = A p.1} =
        {p : lp (fun _ : ℕ => ℝ) 2 × ↥φ.graph | p.2.1.1 = p.1} := by
      ext ⟨x, ⟨⟨x', y'⟩, hy'⟩⟩
      constructor
      · intro hp
        exact congrArg (fun z : ↥φ.graph => z.1.1) hp
      · intro hx'
        have hy : y' = φ x' := hy'
        apply Subtype.ext
        exact Prod.ext hx' (hy.trans (congrArg φ hx'))
    rw [heq]
    exact isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      continuous_fst
  have hcontA : Continuous A := hmain (lp (fun _ : ℕ => ℝ) 2) ↥φ.graph A hclosed
  exact hnotcont (continuous_snd.comp (continuous_subtype_val.comp hcontA))
