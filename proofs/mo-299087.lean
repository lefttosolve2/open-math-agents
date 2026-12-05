import OMAStatements.S_mo_299087

-- Problem: Lagrangian foliation for a holomorphic symplectic manifold
-- Upstream: formal-conjectures statements/mo-299087.lean:0 (declaration OMA.S_mo_299087.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_299087

private noncomputable def omega0 : V [⋀^Fin 2]→L[ℂ] ℂ :=
  AlternatingMap.mkContinuous
    { toFun := fun v => (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1
      map_update_add' := fun [hdec : DecidableEq (Fin 2)] v i x y => by
        cases Subsingleton.elim hdec inferInstance
        fin_cases i <;> simp <;> ring
      map_update_smul' := fun [hdec : DecidableEq (Fin 2)] v i c x => by
        cases Subsingleton.elim hdec inferInstance
        fin_cases i <;> simp <;> ring
      map_eq_zero_of_eq' := fun v i j h hij => by
        fin_cases i <;> fin_cases j <;> simp_all <;> ring }
    2 (fun v => by
      have h01 : ‖(v 0).1‖ ≤ ‖v 0‖ := norm_fst_le (v 0)
      have h02 : ‖(v 0).2‖ ≤ ‖v 0‖ := norm_snd_le (v 0)
      have h11 : ‖(v 1).1‖ ≤ ‖v 1‖ := norm_fst_le (v 1)
      have h12 : ‖(v 1).2‖ ≤ ‖v 1‖ := norm_snd_le (v 1)
      calc
        ‖(v 0).1 * (v 1).2 - (v 0).2 * (v 1).1‖
            ≤ ‖(v 0).1 * (v 1).2‖ + ‖(v 0).2 * (v 1).1‖ := norm_sub_le _ _
        _ = ‖(v 0).1‖ * ‖(v 1).2‖ + ‖(v 0).2‖ * ‖(v 1).1‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖v 0‖ * ‖v 1‖ + ‖v 0‖ * ‖v 1‖ := by gcongr
        _ = 2 * ∏ i : Fin 2, ‖v i‖ := by
          rw [Fin.prod_univ_two]
          ring)

private lemma omega0_apply (v w : V) : omega0 ![v, w] = v.1 * w.2 - v.2 * w.1 := by
  simp [omega0]

theorem OMA.solution : type_of% @OMA.S_mo_299087.main := by
  refine ⟨Metric.isOpen_ball.prod Metric.isOpen_ball, ⟨(0, 0), by simp [X, disk]⟩,
    fun _ => omega0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p v w
    exact omega0_apply v w
  · exact differentiable_const omega0
  · intro p
    rw [extDeriv, fderiv_const_apply]
    rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
    exact map_zero _
  · intro p v hv
    have h1 := hv (0, 1)
    have h2 := hv (1, 0)
    rw [omega0_apply] at h1 h2
    simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
    exact Prod.ext h1 h2
  · intro a ha
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, X, Set.mem_prod, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, hy⟩, rfl⟩
      exact ⟨y, hy, rfl, rfl⟩
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨⟨ha, hz⟩, rfl⟩
  · intro a z
    have h : ContinuousLinearMap.inr ℂ ℂ ℂ =
        (0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ) := by
      ext <;> simp
    rw [h]
    exact (hasFDerivAt_const a z).prodMk (hasFDerivAt_id z)
  · intro p
    exact (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
  · intro p _ v
    constructor
    · intro hv
      have h1 := hv (0, 1) rfl
      rw [omega0_apply] at h1
      simpa using h1
    · intro hv1 w hw1
      rw [omega0_apply, hv1, hw1]
      ring
  · intro f hf hrange z
    exact hf.apply_eq_apply_of_bounded
      ((Metric.isBounded_ball.prod Metric.isBounded_ball).subset hrange) z 0
