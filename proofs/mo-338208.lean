import OMAStatements.S_mo_338208

open OMA.S_mo_338208

namespace RowKernelProof

lemma rowStep_range {n : ℕ} (P : V n →ₗ[ℝ] V n) (a : V n →ₗ[ℝ] ℝ) :
    LinearMap.range (rowStep P a) = LinearMap.range P ⊓ LinearMap.ker a := by
  classical
  unfold rowStep
  split_ifs with h
  · let e := Pi.basisFun ℝ (Fin n) h.choose
    have hp : a (P e) ≠ 0 := h.choose_spec
    change LinearMap.range (P - ((a (P e))⁻¹ • (a.comp P)).smulRight (P e)) = _
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      constructor
      · refine ⟨x - ((a (P e))⁻¹ * a (P x)) • e, ?_⟩
        simp
      · change a (P x - ((a (P e))⁻¹ * a (P x)) • P e) = 0
        simp only [map_sub, map_smul, smul_eq_mul]
        field_simp
        simp
    · rintro ⟨⟨x, rfl⟩, hx⟩
      have hx0 : a (P x) = 0 := hx
      refine ⟨x, ?_⟩
      simp [hx0]
  · have hz : a.comp P = 0 := by
      apply (Pi.basisFun ℝ (Fin n)).ext
      intro i
      have hi : a (P (Pi.basisFun ℝ (Fin n) i)) = 0 := by
        by_contra hi
        exact h ⟨i, hi⟩
      simpa using hi
    ext y
    constructor
    · intro hy
      refine ⟨hy, ?_⟩
      obtain ⟨x, rfl⟩ := hy
      change (a.comp P) x = 0
      rw [hz]
      rfl
    · exact fun hy => hy.1

lemma fold_range {n : ℕ} (rows : List (V n →ₗ[ℝ] ℝ))
    (P : V n →ₗ[ℝ] V n) (y : V n) :
    y ∈ LinearMap.range (rows.foldl rowStep P) ↔
      y ∈ LinearMap.range P ∧ ∀ a ∈ rows, a y = 0 := by
  induction rows generalizing P with
  | nil => simp
  | cons a rows ih =>
      rw [List.foldl_cons, ih, rowStep_range]
      simp [Submodule.mem_inf, LinearMap.mem_ker, and_assoc]

end RowKernelProof

theorem OMA.solution : type_of% @OMA.S_mo_338208.main := by
  intro n rows
  have hs := Submodule.map_span (kernelColumns rows)
    (Set.range (Pi.basisFun ℝ (Fin n)))
  rw [(Pi.basisFun ℝ (Fin n)).span_eq, Submodule.map_top] at hs
  rw [← Set.range_comp'] at hs
  rw [← hs]
  ext y
  change y ∈ LinearMap.range (rows.foldl rowStep LinearMap.id) ↔ _
  rw [RowKernelProof.fold_range]
  simp [Submodule.mem_iInf, LinearMap.mem_ker]
