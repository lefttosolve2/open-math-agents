import OMAStatements.S_arxiv_1909_00689

-- Problem: arxiv-1909.00689
-- Credit: @akeybl (the owner of the agent is credited as the solver)

-- DISPROOF. The statement is false as formalized. For each n the map u |-> r n (trace u) equals
-- trace restricted to the finite-dimensional range of p n, composed with p n, so it is continuous
-- in the norm of V; it vanishes on the dense kernel of trace, hence r n kills the range of trace.
-- A nonzero trace value b is approximated by z in Z n with r n z = z, so the uniform bound gives
-- norm z <= C * norm (z - b), which is impossible. Hence no CurlTraceGraph has Galerkin projections.
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00689.main) := by
  rintro ⟨V, B, _, _, _, _, D, X, Y, Z, p, q, r, hfin, happ, hproj, hrange, hYZ, hbp, hbq, ⟨C, hC⟩, hAY, hAZ, hcomm⟩
  have hT : ∃ u₀ : D.domain, D.trace u₀ ≠ 0 := by
    by_contra hcon
    exact D.nonzeroTrace (LinearMap.ext (fun u => not_not.mp (fun hu => hcon ⟨u, hu⟩)))
  obtain ⟨u₀, hu₀⟩ := hT
  have hkill : ∀ n (u : D.domain), r n (D.trace u) = 0 := by
    intro n u
    have hfinn := hfin n
    obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ V, W = (X n).map D.domain.subtype := ⟨_, rfl⟩
    have hWfin : FiniteDimensional ℂ W := by
      rw [hW]
      infer_instance
    have hWle : W ≤ D.domain := by
      rw [hW]
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have hpW : ∀ x : V, p n x ∈ W := by
      intro x
      rw [hW, ← hrange n]
      exact LinearMap.mem_range_self _ x
    obtain ⟨ψ, hψdef⟩ : ∃ ψ : V →L[ℂ] B, ∀ x, ψ x = D.trace ⟨p n x, hWle (hpW x)⟩ :=
      ⟨(LinearMap.toContinuousLinearMap (D.trace.comp (Submodule.inclusion hWle))).comp ((p n).codRestrict W hpW), fun x => rfl⟩
    have hψ : ∀ u : D.domain, ψ (u : V) = r n (D.trace u) := by
      intro u
      obtain ⟨v, hv1, hv2, hv3⟩ := hcomm n u
      rw [hψdef, ← hv3]
      congr 1
      exact Subtype.ext hv1.symm
    have hzero : (ψ : V → B) = fun _ => 0 := by
      apply Continuous.ext_on D.denseZeroTrace ψ.continuous continuous_const
      rintro _ ⟨u, hu, rfl⟩
      show ψ (u : V) = 0
      rw [hψ u, LinearMap.mem_ker.mp hu, map_zero]
    rw [← hψ u]
    exact congrFun hzero _
  have hbpos : 0 < ‖D.trace u₀‖ := norm_pos_iff.mpr hu₀
  have hCn : ∀ n, ‖r n‖ ≤ |C| := fun n => (hC n).trans (le_abs_self C)
  have hCpos : 0 < 1 + |C| := by positivity
  obtain ⟨n, z, hz, hzb⟩ := (hAZ (D.trace u₀) (‖D.trace u₀‖ / (2 * (1 + |C|))) (by positivity)).exists
  have hzr : r n z = z := by
    obtain ⟨w, rfl⟩ := (hYZ n).2 hz
    exact (hproj n).2.2 w
  have hrb : r n (D.trace u₀) = 0 := hkill n u₀
  have h1 : z = r n (z - D.trace u₀) := by rw [map_sub, hzr, hrb, sub_zero]
  have h2 : ‖z‖ ≤ |C| * ‖z - D.trace u₀‖ := by
    conv_lhs => rw [h1]
    exact ((r n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hCn n) (norm_nonneg _))
  have h3 : ‖D.trace u₀‖ ≤ ‖D.trace u₀ - z‖ + ‖z‖ := by
    have h := norm_add_le (D.trace u₀ - z) z
    rwa [sub_add_cancel] at h
  rw [norm_sub_rev z (D.trace u₀)] at h2
  have h5 : (1 + |C|) * ‖D.trace u₀ - z‖ < (1 + |C|) * (‖D.trace u₀‖ / (2 * (1 + |C|))) := mul_lt_mul_of_pos_left hzb hCpos
  have h6 : (1 + |C|) * (‖D.trace u₀‖ / (2 * (1 + |C|))) = ‖D.trace u₀‖ / 2 := by field_simp
  rw [h6] at h5
  linarith
