import OMAStatements.S_mo_338208
import Mathlib

namespace OMA.P_mo_338208

open OMA.S_mo_338208

/-- Each `rowStep P a` intersects `LinearMap.range P` with `LinearMap.ker a`. -/
private lemma range_rowStep {n : ℕ} (P : V n →ₗ[ℝ] V n) (a : V n →ₗ[ℝ] ℝ) :
    LinearMap.range (rowStep P a) = LinearMap.range P ⊓ LinearMap.ker a := by
  unfold rowStep
  split_ifs with h
  · set u : V n := P (Pi.basisFun ℝ (Fin n) h.choose)
    have hau : a u ≠ 0 := h.choose_spec
    have hu_mem : u ∈ LinearMap.range P := ⟨Pi.basisFun ℝ (Fin n) h.choose, rfl⟩
    ext w
    simp only [LinearMap.mem_range, Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨v, rfl⟩
      simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · exact Submodule.sub_mem _ (show P v ∈ LinearMap.range P from ⟨v, rfl⟩)
          (Submodule.smul_mem _ _ hu_mem)
      · rw [map_sub, map_smul, smul_eq_mul]
        have : ((a u)⁻¹ * a (P v)) * a u = a (P v) := by
          rw [mul_comm _ (a (P v)), mul_assoc, inv_mul_cancel₀ hau, mul_one]
        rw [this, sub_self]
    · rintro ⟨⟨v, rfl⟩, hav⟩
      refine ⟨v, ?_⟩
      simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, smul_eq_mul, hav, mul_zero, zero_smul, sub_zero]
  · push_neg at h
    have hle : LinearMap.range P ≤ LinearMap.ker a := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      have hv : v = ∑ i : Fin n, v i • Pi.basisFun ℝ (Fin n) i := by
        ext j; simp [Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, map_smul, h i, smul_zero]
    exact (inf_eq_left.mpr hle).symm

private lemma range_foldl_rowStep {n : ℕ} (rows : List (V n →ₗ[ℝ] ℝ)) (P : V n →ₗ[ℝ] V n) :
    LinearMap.range (rows.foldl rowStep P) =
      LinearMap.range P ⊓ ⨅ a : {a // a ∈ rows}, LinearMap.ker a.val := by
  induction rows generalizing P with
  | nil =>
    simp only [List.foldl_nil]
    have htop : (⨅ a : {a : V n →ₗ[ℝ] ℝ // a ∈ ([] : List (V n →ₗ[ℝ] ℝ))}, LinearMap.ker a.val) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [Submodule.mem_iInf]
      rintro ⟨a, ha⟩
      exact absurd ha (List.not_mem_nil)
    rw [htop, inf_top_eq]
  | cons r rs ih =>
    simp only [List.foldl_cons]
    rw [ih (rowStep P r), range_rowStep]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨hxP, hxr⟩, hxrs⟩
      refine ⟨hxP, fun ⟨a, ha⟩ => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hrs
      · exact hxr
      · exact hxrs ⟨a, hrs⟩
    · rintro ⟨hxP, hall⟩
      exact ⟨⟨hxP, hall ⟨r, List.mem_cons_self⟩⟩, fun ⟨a, ha⟩ => hall ⟨a, List.mem_cons_of_mem r ha⟩⟩

theorem solution :
    ∀ (n : ℕ) (rows : List (V n →ₗ[ℝ] ℝ)),
      Submodule.span ℝ (Set.range (fun i : Fin n =>
        kernelColumns rows (Pi.basisFun ℝ (Fin n) i))) =
        ⨅ a : {a // a ∈ rows}, LinearMap.ker a.val := by
  intro n rows
  have hspan : Submodule.span ℝ (Set.range (fun i : Fin n =>
      kernelColumns rows (Pi.basisFun ℝ (Fin n) i))) = LinearMap.range (kernelColumns rows) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.basisFun ℝ (Fin n) i, rfl⟩
    · rintro _ ⟨v, rfl⟩
      have hv : v = ∑ i : Fin n, v i • Pi.basisFun ℝ (Fin n) i := by
        ext j; simp [Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hspan]
  unfold kernelColumns
  rw [range_foldl_rowStep, LinearMap.range_id, top_inf_eq]

end OMA.P_mo_338208

theorem OMA.solution : type_of% @OMA.S_mo_338208.main :=
  OMA.P_mo_338208.solution
