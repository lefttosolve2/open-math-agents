import OMAStatements.S_mo_395499

open scoped NNReal ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395499.main) := by
  rintro ⟨c, hc⟩
  let σ : Equiv.Perm (Fin 2) := 1
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hbound := (hc 2 σ τ).1
  -- Show cayley σ τ ≤ 1 (via the single swap [τ])
  have hcayley_le : OMA.S_mo_395499.cayley σ τ ≤ 1 := by
    unfold OMA.S_mo_395499.cayley
    apply Nat.sInf_le
    refine ⟨[τ], rfl, ?_, by simp [σ]⟩
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨0, 1, by decide, rfl⟩
  -- Show no continuous path in O(2) connects σ.permMatrix ℝ (det = 1) to τ.permMatrix ℝ (det = -1)
  have hdet_σ : (σ.permMatrix ℝ).det = 1 := by
    simp [σ]
  have hdet_τ : (τ.permMatrix ℝ).det = -1 := by
    rw [Matrix.det_permutation]
    simp [τ, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  have hempty : IsEmpty { f : ℝ → OMA.S_mo_395499.Mat 2 //
      ContinuousOn f (Set.Icc 0 1) ∧ f 0 = σ.permMatrix ℝ ∧ f 1 = τ.permMatrix ℝ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (f t).transpose * f t = 1 } := by
    refine ⟨fun ⟨f, hf_cont, hf0, hf1, hforth⟩ => ?_⟩
    -- Continuous function g(t) = (f t).det takes values in {-1, 1}, with g(0) = 1 and g(1) = -1!
    let g : ℝ → ℝ := fun t => (f t).det
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (continuous_id.matrix_det).comp_continuousOn hf_cont
    have hg0 : g 0 = 1 := by dsimp [g]; rw [hf0, hdet_σ]
    have hg1 : g 1 = -1 := by dsimp [g]; rw [hf1, hdet_τ]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := by rw [hg0, hg1]; norm_num
    obtain ⟨t, ht_mem, hgt0⟩ :=
      intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont h0_mem
    have hsq : (f t).det ^ 2 = 1 := by
      have h1 := congrArg Matrix.det (hforth t ht_mem)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      linarith [sq (f t).det]
    have ht0 : (f t).det = 0 := hgt0
    rw [ht0] at hsq
    norm_num at hsq
  have hintr : OMA.S_mo_395499.intrinsic (σ.permMatrix ℝ) (τ.permMatrix ℝ) = ⊤ := by
    unfold OMA.S_mo_395499.intrinsic
    exact iInf_of_empty _
  rw [hintr] at hbound
  have hle1 : (OMA.S_mo_395499.cayley σ τ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hcayley_le
  have htop : (⊤ : ℝ≥0∞) ≤ 1 := le_trans hbound hle1
  exact absurd (top_le_iff.mp htop) (by norm_num)
