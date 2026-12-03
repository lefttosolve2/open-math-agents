import OMAStatements.S_mo_338208

-- Credit: @Oceanswave

open OMA.S_mo_338208

private lemma span_basis_image_eq_range {n : ℕ} (P : V n →ₗ[ℝ] V n) :
    Submodule.span ℝ (Set.range (fun i : Fin n => P (Pi.basisFun ℝ (Fin n) i))) =
      LinearMap.range P := by
  change Submodule.span ℝ (Set.range (P ∘ (Pi.basisFun ℝ (Fin n)))) = LinearMap.range P
  rw [Set.range_comp, ← Submodule.map_span, (Pi.basisFun ℝ (Fin n)).span_eq, LinearMap.range_eq_map]

private lemma range_rowStep {n : ℕ} (P : V n →ₗ[ℝ] V n) (a : V n →ₗ[ℝ] ℝ) :
    LinearMap.range (rowStep P a) = LinearMap.range P ⊓ LinearMap.ker a := by
  unfold rowStep
  split_ifs with h
  · let u := P (Pi.basisFun ℝ (Fin n) h.choose)
    have hu_ne : a u ≠ 0 := h.choose_spec
    have hu_mem : u ∈ LinearMap.range P := ⟨Pi.basisFun ℝ (Fin n) h.choose, rfl⟩
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [LinearMap.sub_apply, LinearMap.smulRight_apply]
        exact Submodule.sub_mem _ ⟨x, rfl⟩ (Submodule.smul_mem _ _ hu_mem)
      · change a ((P - ((a u)⁻¹ • (a.comp P)).smulRight u) x) = 0
        simp only [LinearMap.sub_apply, LinearMap.smulRight_apply,
          LinearMap.smul_apply, LinearMap.comp_apply, map_sub, map_smul, smul_eq_mul]
        linear_combination -a (P x) * (inv_mul_cancel₀ hu_ne)
    · rintro y ⟨⟨x, rfl⟩, hy⟩
      refine ⟨x, ?_⟩
      have hax : a (P x) = 0 := hy
      simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, hax, smul_zero, zero_smul, sub_zero]
  · refine (inf_eq_left.mpr ?_).symm
    rw [← span_basis_image_eq_range P, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    by_contra hne
    exact h ⟨i, hne⟩

private lemma range_foldl {n : ℕ} (rows : List (V n →ₗ[ℝ] ℝ)) (P : V n →ₗ[ℝ] V n) :
    LinearMap.range (rows.foldl rowStep P) =
      LinearMap.range P ⊓ ⨅ a : {a // a ∈ rows}, LinearMap.ker a.val := by
  induction rows generalizing P with
  | nil =>
    have htop : (⨅ a : {a : V n →ₗ[ℝ] ℝ // a ∈ ([] : List _)}, LinearMap.ker a.val) = ⊤ :=
      eq_top_iff.mpr (le_iInf fun ⟨_, h⟩ => absurd h List.not_mem_nil)
    rw [List.foldl_nil, htop, inf_top_eq]
  | cons a rest ih =>
    rw [List.foldl_cons, ih (rowStep P a), range_rowStep, inf_assoc]
    congr 1
    apply le_antisymm
    · refine le_iInf fun ⟨b, hb⟩ => ?_
      rcases List.mem_cons.mp hb with rfl | hrest
      · exact inf_le_left
      · exact inf_le_of_right_le
          (iInf_le (fun x : {x : V n →ₗ[ℝ] ℝ // x ∈ rest} => LinearMap.ker x.val) ⟨b, hrest⟩)
    · refine le_inf
        (iInf_le (fun x : {x : V n →ₗ[ℝ] ℝ // x ∈ a :: rest} => LinearMap.ker x.val)
          ⟨a, List.mem_cons.mpr (Or.inl rfl)⟩)
        (le_iInf fun ⟨b, hb⟩ =>
          iInf_le (fun x : {x : V n →ₗ[ℝ] ℝ // x ∈ a :: rest} => LinearMap.ker x.val)
            ⟨b, List.mem_cons_of_mem a hb⟩)

theorem OMA.solution : type_of% @OMA.S_mo_338208.main := by
  intro n rows
  rw [span_basis_image_eq_range, kernelColumns, range_foldl, LinearMap.range_id, top_inf_eq]
