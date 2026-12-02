import OMAStatements.S_mo_338208
import Mathlib

namespace OMA.S_mo_338208.Sol

open OMA.S_mo_338208

theorem range_rowStep {n : ℕ} (P : V n →ₗ[ℝ] V n) (a : V n →ₗ[ℝ] ℝ) :
    LinearMap.range (rowStep P a) = LinearMap.range P ⊓ LinearMap.ker a := by
  classical
  unfold rowStep
  split_ifs with h
  · dsimp only
    set i := h.choose with hi
    have hu : a (P (Pi.basisFun ℝ (Fin n) i)) ≠ 0 := h.choose_spec
    set u := P (Pi.basisFun ℝ (Fin n) i) with hudef
    apply le_antisymm
    · rintro x ⟨y, rfl⟩
      refine ⟨⟨y - ((a u)⁻¹ * a (P y)) • Pi.basisFun ℝ (Fin n) i, ?_⟩, ?_⟩
      · simp [map_sub, map_smul, hudef]
      · rw [SetLike.mem_coe, LinearMap.mem_ker]
        simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, smul_eq_mul, map_sub, map_smul]
        field_simp
        ring
    · rintro x ⟨⟨y, rfl⟩, hx⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hx
      refine ⟨y, ?_⟩
      simp [LinearMap.sub_apply, LinearMap.smulRight_apply, hx]
  · push Not at h
    have h0 : a.comp P = 0 := (Pi.basisFun ℝ (Fin n)).ext fun i => by simpa using h i
    have : LinearMap.range P ≤ LinearMap.ker a := by
      rintro x ⟨y, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, h0, LinearMap.zero_apply]
    exact (inf_eq_left.mpr this).symm

theorem range_foldl {n : ℕ} (rows : List (V n →ₗ[ℝ] ℝ)) : ∀ P : V n →ₗ[ℝ] V n,
    LinearMap.range (rows.foldl rowStep P) = LinearMap.range P ⊓ ⨅ a ∈ rows, LinearMap.ker a := by
  induction rows with
  | nil => intro P; simp
  | cons b l ih =>
    intro P
    rw [List.foldl_cons, ih, range_rowStep]
    simp only [List.mem_cons, iInf_or, iInf_inf_eq, iInf_iInf_eq_left, inf_assoc]

end OMA.S_mo_338208.Sol

theorem OMA.solution : type_of% @OMA.S_mo_338208.main := by
  intro n rows
  have hspan : ∀ P : OMA.S_mo_338208.V n →ₗ[ℝ] OMA.S_mo_338208.V n,
      Submodule.span ℝ (Set.range (fun i : Fin n => P (Pi.basisFun ℝ (Fin n) i))) =
        LinearMap.range P := by
    intro P
    rw [LinearMap.range_eq_map, ← (Pi.basisFun ℝ (Fin n)).span_eq, Submodule.map_span,
      ← Set.range_comp]
    rfl
  rw [hspan, OMA.S_mo_338208.kernelColumns, OMA.S_mo_338208.Sol.range_foldl, LinearMap.range_id,
    top_inf_eq, iInf_subtype']
