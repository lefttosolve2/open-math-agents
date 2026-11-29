import OMAStatements.S_mo_415004

-- Credit: @Oceanswave
/-! Direct refutation of `mo-415004`: on the complex Banach space `E = BoundedContinuousFunction ℕ ℂ`,
the rank-1 perturbations `T n x = x + x (n + 1) • e 0` are injective (in fact bijective) and satisfy
`T n x ∈ span ℂ {x, e 0}` for every `x`, yet `{T n | n : ℕ}` is linearly independent, so it lies in
no finite-dimensional subspace of `E →L[ℂ] E`. -/

private lemma not_fin_of_linind {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {u : ℕ → W} (hli : LinearIndependent ℂ u) : False :=
  @not_finite ℕ inferInstance hli.finite

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415004.main) := by
  intro h
  let E := BoundedContinuousFunction ℕ ℂ
  let e (k : ℕ) : E :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun m => if m = k then (1 : ℂ) else 0, continuous_of_discreteTopology⟩ 1 fun x y => by
        rw [dist_eq_norm]
        by_cases hx : x = k <;> by_cases hy : y = k <;> simp [hx, hy]
  have he_apply (k m : ℕ) : e k m = if m = k then 1 else 0 := rfl
  let T (n : ℕ) : E →L[ℂ] E :=
    ContinuousLinearMap.id ℂ E + (BoundedContinuousFunction.evalCLM ℂ (n + 1)).smulRight (e 0)
  have hT_apply (n : ℕ) (x : E) : T n x = x + x (n + 1) • e 0 := rfl
  have hS_inj : ∀ A ∈ Set.range T, Function.Injective A := by
    rintro _ ⟨n, rfl⟩ x y hxy
    have hcoord : (T n x) (n + 1) = (T n y) (n + 1) := congrArg (fun f : E => f (n + 1)) hxy
    rw [hT_apply, hT_apply] at hcoord hxy
    have h0 : e 0 (n + 1) = 0 := by
      rw [he_apply, if_neg (Nat.succ_ne_zero n)]
    change x (n + 1) + x (n + 1) * e 0 (n + 1) = y (n + 1) + y (n + 1) * e 0 (n + 1) at hcoord
    rw [h0, mul_zero, add_zero, mul_zero, add_zero] at hcoord
    rw [hcoord] at hxy
    exact add_right_cancel hxy
  have hS_fin : ∀ x : E, ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ ∀ A ∈ Set.range T, A x ∈ V := by
    intro x
    refine ⟨Submodule.span ℂ ({x, e 0} : Set E),
      FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton (e 0)).insert x), ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [hT_apply]
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert x _))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton _))))
  obtain ⟨W, hWfin, hSW⟩ := h E (Set.range T) hS_inj hS_fin
  let u : ℕ → W := fun n => ⟨T n, hSW ⟨n, rfl⟩⟩
  have hli : LinearIndependent ℂ u := by
    refine linearIndependent_iff'.mpr fun s c hrel i hi => ?_
    have hrel' : ∑ j ∈ s, c j • T j = 0 := by
      have hsub := congrArg W.subtype hrel
      simpa only [map_sum, map_smul, map_zero, Submodule.coe_subtype, u] using hsub
    let L : (E →L[ℂ] E) →ₗ[ℂ] ℂ :=
      { toFun := fun A => A (e (i + 1)) 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h0 : L (∑ j ∈ s, c j • T j) = 0 := by rw [hrel', map_zero]
    rw [map_sum] at h0
    simp only [map_smul, smul_eq_mul] at h0
    have hterm : ∀ j : ℕ, L (T j) = if j = i then 1 else 0 := fun j => by
      change (T j (e (i + 1))) 0 = if j = i then 1 else 0
      rw [hT_apply]
      change e (i + 1) 0 + e (i + 1) (j + 1) * e 0 0 = if j = i then 1 else 0
      rw [he_apply, he_apply, he_apply, if_neg (Nat.succ_ne_zero i).symm, if_pos rfl, zero_add,
        mul_one]
      by_cases hji : j = i
      · subst hji; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (fun hm => hji (Nat.succ.inj hm)), if_neg hji]
    simp only [hterm] at h0
    rw [Finset.sum_eq_single i] at h0
    · simpa only [ite_true, mul_one] using h0
    · intro j _ hne
      rw [if_neg hne, mul_zero]
    · intro hnot
      exact (hnot hi).elim
  exact @not_fin_of_linind W _ _ hWfin u hli
