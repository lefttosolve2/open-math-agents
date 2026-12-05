import OMAStatements.S_mo_202096
open OMA.S_mo_202096
namespace OMAAux_S_mo_202096
-- qualify: matrix
theorem main_aux :
    (∀ s : Fin 3 → Bool, (OMA.S_mo_202096.matrix s).det = 0 ∧ ∀ i, OMA.S_mo_202096.matrix s i i = 1) ∧
    (∀ s : Fin 3 → Bool, ∀ i j, i ≠ j → -1 < OMA.S_mo_202096.matrix s i j ∧ OMA.S_mo_202096.matrix s i j < 1) ∧
    (∀ i j : Fin 3, i ≠ j → ∑ s : Fin 3 → Bool, OMA.S_mo_202096.matrix s i j = 0) ∧
    (∀ i j k l : Fin 3, i ≠ j → k ≠ l →
      ¬ (i = k ∧ j = l) → ¬ (i = l ∧ j = k) → ∀ u v : Bool,
      (Finset.univ.filter (fun s : Fin 3 → Bool =>
        decide (s i = s j) = u ∧ decide (s k = s l) = v)).card = 2)  := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨?_, fun i => by simp [OMA.S_mo_202096.matrix]⟩
    rw [Matrix.det_fin_three]
    cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;>
      simp [OMA.S_mo_202096.matrix, h0, h1, h2] <;> norm_num
  · intro s i j hij
    simp only [OMA.S_mo_202096.matrix, if_neg hij]
    split <;> norm_num
  · intro i j hij
    have e : (Finset.univ : Finset (Fin 3 → Bool)) = {![true,true,true], ![true,true,false], ![true,false,true], ![true,false,false], ![false,true,true], ![false,true,false], ![false,false,true], ![false,false,false]} := by decide
    rw [e]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp (config := {decide := false}) [OMA.S_mo_202096.matrix, Finset.sum_insert] <;> norm_num)
  · decide
end OMAAux_S_mo_202096

theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by exact @OMAAux_S_mo_202096.main_aux
