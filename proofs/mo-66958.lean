import OMAStatements.S_mo_66958
import Mathlib

open scoped MatrixGroups in
theorem OMA.solution : type_of% @OMA.S_mo_66958.main := by
  intro N hN W hW
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  let U : SL(2, ℤ) := ⟨!![1, (N : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
  let L : SL(2, ℤ) := ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two]⟩
  have hU : U ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]
    simp [U]
  have hL : L ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]
    simp [L]
  have hu : ∀ w ∈ W, ![(N : ℚ) * w 1, 0] ∈ W := by
    intro w hw
    have h1 := hW U hU w hw
    have h2 := W.sub_mem h1 hw
    convert h2 using 1
    funext i
    fin_cases i <;> simp [U]
  have hl : ∀ w ∈ W, ![0, (N : ℚ) * w 0] ∈ W := by
    intro w hw
    have h1 := hW L hL w hw
    have h2 := W.sub_mem h1 hw
    convert h2 using 1
    funext i
    fin_cases i <;> simp [L]
  rcases eq_or_ne W ⊥ with h | h
  · exact Or.inl h
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have e1e2 : ![(1 : ℚ), 0] ∈ W ∧ ![(0 : ℚ), 1] ∈ W := by
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h0; apply hv0; funext i; fin_cases i <;> simp [h0, h1]
      have a := W.smul_mem ((N : ℚ) * v 0)⁻¹ (hl v hv)
      have e2 : ![(0 : ℚ), 1] ∈ W := by
        convert a using 1; funext i; fin_cases i <;> simp <;> field_simp
      have b := W.smul_mem ((N : ℚ))⁻¹ (hu _ e2)
      refine ⟨?_, e2⟩
      convert b using 1; funext i; fin_cases i <;> simp [hNq]
    · have a := W.smul_mem ((N : ℚ) * v 1)⁻¹ (hu v hv)
      have e1 : ![(1 : ℚ), 0] ∈ W := by
        convert a using 1; funext i; fin_cases i <;> simp <;> field_simp
      have b := W.smul_mem ((N : ℚ))⁻¹ (hl _ e1)
      refine ⟨e1, ?_⟩
      convert b using 1; funext i; fin_cases i <;> simp [hNq]
  rw [eq_top_iff]
  intro x _
  have : x = x 0 • ![(1 : ℚ), 0] + x 1 • ![(0 : ℚ), 1] := by
    funext i; fin_cases i <;> simp
  rw [this]
  exact W.add_mem (W.smul_mem _ e1e2.1) (W.smul_mem _ e1e2.2)
