import OMAStatements.S_mo_338208

open OMA.S_mo_338208

private lemma range_step {n : ℕ} (P : V n →ₗ[ℝ] V n) (a : V n →ₗ[ℝ] ℝ) :
    (rowStep P a).range = P.range ⊓ a.ker := by
  classical
  unfold rowStep
  split_ifs with h
  · let u := P (Pi.basisFun ℝ (Fin n) h.choose)
    have hnu : a u ≠ 0 := h.choose_spec
    change (P - ((a u)⁻¹ • (a.comp P)).smulRight u).range = _
    have hform (x : V n) :
        (P - ((a u)⁻¹ • (a.comp P)).smulRight u) x =
          P x - ((a u)⁻¹ * a (P x)) • u := rfl
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [hform]
      refine ⟨Submodule.sub_mem _ ⟨x, rfl⟩
        (Submodule.smul_mem _ _ ⟨_, rfl⟩), LinearMap.mem_ker.mpr ?_⟩
      simp only [map_sub, map_smul, smul_eq_mul]
      field_simp <;> ring
    · rintro ⟨⟨x, rfl⟩, hx⟩
      refine ⟨x, ?_⟩
      simp [hform, LinearMap.mem_ker.mp hx]
  · have hh : a.comp P = 0 := by
      apply (Pi.basisFun ℝ (Fin n)).ext
      intro i
      exact not_not.mp (fun hi => h ⟨i, hi⟩)
    apply le_antisymm ?_ inf_le_left
    refine le_inf le_rfl ?_
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (congrFun (congrArg DFunLike.coe hh) x)

private lemma mem_fold {n : ℕ} (rows : List (V n →ₗ[ℝ] ℝ))
    (P : V n →ₗ[ℝ] V n) (x : V n) :
    x ∈ (rows.foldl rowStep P).range ↔ x ∈ P.range ∧ ∀ a ∈ rows, a x = 0 := by
  induction rows generalizing P with
  | nil => simp
  | cons a rows ih =>
    rw [List.foldl_cons, ih, range_step]
    simp only [Submodule.mem_inf, LinearMap.mem_ker, List.mem_cons, forall_eq_or_imp]
    exact and_assoc

theorem OMA.solution : type_of% @OMA.S_mo_338208.main := by
  intro n rows
  let P := kernelColumns rows
  change Submodule.span ℝ (Set.range (P ∘ Pi.basisFun ℝ (Fin n))) = _
  rw [Set.range_comp, ← Submodule.map_span, (Pi.basisFun ℝ (Fin n)).span_eq,
    Submodule.map_top]
  ext x
  change x ∈ (rows.foldl rowStep LinearMap.id).range ↔ _
  rw [mem_fold, LinearMap.range_id]
  simp only [Submodule.mem_top, true_and, Submodule.mem_iInf, LinearMap.mem_ker]
  exact ⟨fun h a => h a.val a.property, fun h a ha => h ⟨a, ha⟩⟩
