import OMAStatements.S_mo_338208
import Mathlib

namespace OMA.S_mo_338208

lemma range_step {n : ℕ} (P : V n →ₗ[ℝ] V n) (a : V n →ₗ[ℝ] ℝ) :
    LinearMap.range (rowStep P a) = LinearMap.range P ⊓ LinearMap.ker a := by
  classical
  unfold rowStep
  split_ifs with h
  · dsimp only
    set u := P (Pi.basisFun ℝ (Fin n) h.choose) with hu
    have hau : a u ≠ 0 := h.choose_spec
    have hP' : ∀ v, (P - ((a u)⁻¹ • (a.comp P)).smulRight u) v = P v - ((a u)⁻¹ * a (P v)) • u := by
      intro v; simp [LinearMap.smulRight_apply]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hP']
        exact Submodule.sub_mem _ ⟨v, rfl⟩ (Submodule.smul_mem _ _ ⟨_, rfl⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, hP', map_sub, map_smul, smul_eq_mul]
        field_simp
        ring
    · rintro w ⟨⟨v, rfl⟩, hw⟩
      refine ⟨v, ?_⟩
      rw [hP']
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hw
      simp [hw]
  · push_neg at h
    have hz : a.comp P = 0 := (Pi.basisFun ℝ (Fin n)).ext (fun i => by simpa using h i)
    have : LinearMap.range P ≤ LinearMap.ker a := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      exact congrArg (fun f => f v) hz
    exact (inf_eq_left.mpr this).symm

lemma range_fold {n : ℕ} (rows : List (V n →ₗ[ℝ] ℝ)) : ∀ P : V n →ₗ[ℝ] V n,
    LinearMap.range (rows.foldl rowStep P) = LinearMap.range P ⊓ ⨅ a ∈ rows, LinearMap.ker a := by
  induction rows with
  | nil => intro P; simp
  | cons r rows ih =>
    intro P
    rw [List.foldl_cons, ih, range_step]
    simp only [List.mem_cons, iInf_or, iInf_inf_eq, iInf_iInf_eq_left]
    rw [inf_assoc]

theorem sol : type_of% @OMA.S_mo_338208.main := by
  intro n rows
  have h1 : Submodule.span ℝ (Set.range (fun i : Fin n =>
      kernelColumns rows (Pi.basisFun ℝ (Fin n) i))) = LinearMap.range (kernelColumns rows) := by
    have e : Set.range (fun i : Fin n => kernelColumns rows (Pi.basisFun ℝ (Fin n) i)) =
        (kernelColumns rows) '' Set.range (Pi.basisFun ℝ (Fin n)) := by
      rw [← Set.range_comp]; rfl
    rw [e, Submodule.span_image, (Pi.basisFun ℝ (Fin n)).span_eq, Submodule.map_top]
  rw [h1, kernelColumns, range_fold, LinearMap.range_id, top_inf_eq, iInf_subtype]

end OMA.S_mo_338208

theorem OMA.solution : type_of% @OMA.S_mo_338208.main := OMA.S_mo_338208.sol
