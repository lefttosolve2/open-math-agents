import OMAStatements.S_mo_370588

open OMA.S_mo_370588

private theorem braided_value (s : Bool) (t : Term) :
    braided s (value t) = value (if s then braid₂ t else braid₁ t) := by
  obtain ⟨n, a, b, c⟩ := t
  have hb (j : Triple) :
      braided s (tensorBasis j) = value (if s then braid₂ (1, j) else braid₁ (1, j)) :=
    Module.Basis.constr_basis _ _ _ _
  cases s <;> simp [value, hb, braid₁, braid₂, Int.cast_mul, smul_smul]

private theorem braidWord_value (w : List Bool) (t : Term) :
    braidWord w (value t) = value (word w t) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
      simp only [braidWord, LinearMap.comp_apply, ih, braided_value]
      rfl

-- The two occurrences of (0, 0, 2) have opposite signs.
private theorem witness_terms :
    lifts.map (fun w => word w (1, witness)) =
      [(1, (0, 2, 1)), (1, (1, 0, 1)), (-1, (0, 0, 2)),
        (1, (0, 0, 2)), (1, (1, 2, 0)), (1, (0, 1, 0))] := by
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_370588.main := by
  refine ⟨⟨witness, by decide, by decide⟩, ?_, by decide⟩
  have lift_value (w : List Bool) :
      braidWord w (tensorBasis witness) = value (word w (1, witness)) := by
    simpa [value] using braidWord_value w (1, witness)
  simp_rw [lift_value]
  have mapped :
      (lifts.map (fun w => word w (1, witness))).map value =
        lifts.map (fun w => value (word w (1, witness))) := by
    simp only [List.map_map, Function.comp_def]
  rw [← mapped, witness_terms]
  have pos_value (p : Triple) : value (1, p) = tensorBasis p := by
    change ((1 : ℤ) : ℂ) • tensorBasis p = tensorBasis p
    rw [Int.cast_one, one_smul]
  have neg_value (p : Triple) : value (-1, p) = -tensorBasis p := by
    change ((-1 : ℤ) : ℂ) • tensorBasis p = -tensorBasis p
    rw [Int.cast_neg, Int.cast_one]
    exact neg_one_smul ℂ (tensorBasis p)
  simp only [chains, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pos_value, neg_value]
  abel
