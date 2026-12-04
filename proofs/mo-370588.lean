import OMAStatements.S_mo_370588

namespace OMA.X_mo_370588

open OMA.S_mo_370588

lemma applyBraid (s : Bool) (t : Term) :
    braided s (value t) = value (if s then braid₂ t else braid₁ t) := by
  rcases t with ⟨k, a, b, c⟩
  cases s <;>
    simp [braided, value, braid₁, braid₂, smul_smul, Int.cast_mul]

lemma applyWord (w : List Bool) (t : Term) : braidWord w (value t) = value (word w t) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [braidWord, LinearMap.comp_apply, ih, applyBraid]
    rfl

end OMA.X_mo_370588

open OMA.S_mo_370588 OMA.X_mo_370588 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_mo_370588.main := by
  refine ⟨⟨witness, by decide, by decide⟩, ?_, by decide⟩
  have hmap : lifts.map (fun w => braidWord w (tensorBasis witness)) =
      (lifts.map fun w => word w (1, witness)).map value := by
    rw [List.map_map]
    apply List.map_congr_left
    intro w _
    simpa [value] using applyWord w (1, witness)
  have hwords : (lifts.map fun w => word w (1, witness)) =
      [(1,0,2,1), (1,1,0,1), (-1,0,0,2), (1,0,0,2), (1,1,2,0), (1,0,1,0)] := by decide
  have hpos (j : Triple) : value (1, j) = tensorBasis j := by
    change ((1 : ℤ) : ℂ) • tensorBasis j = tensorBasis j
    rw [Int.cast_one, one_smul]
  have hneg (j : Triple) : value (-1, j) = -tensorBasis j := by
    change ((-1 : ℤ) : ℂ) • tensorBasis j = -tensorBasis j
    rw [Int.cast_neg, Int.cast_one]
    exact neg_one_smul ℂ (tensorBasis j)
  rw [hmap, hwords]
  simp only [chains, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpos, hneg]
  abel
