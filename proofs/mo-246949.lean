import OMAStatements.S_mo_246949

open OMA.S_mo_246949

private lemma mo246949_double (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_246949.main := by
  intro R I J _ _ A _ p q d i j a
  refine ⟨?_, ?_, ?_⟩
  · intro ha M hM k l
    by_cases hk : k = i
    · subst k
      have h := SetLike.mul_mem_graded ha (hM j l)
      have he : (p i + p j) + (p j + q l + d) = p i + q l + d := by
        calc
          _ = (p i + q l + d) + (p j + p j) := by ac_rfl
          _ = _ := by rw [mo246949_double, add_zero]
      rw [he] at h
      simpa [rowAdd] using (A (p i + q l + d)).add_mem (hM i l) h
    · simpa [rowAdd, hk] using hM k l
  · intro hij M
    have hji : j ≠ i := Ne.symm hij
    ext k l
    by_cases hk : k = i
    · subst k
      simp [rowAdd, hji, neg_mul, add_assoc]
    · simp [rowAdd, hk]
  · intro hij
    constructor
    · intro h
      simpa [Matrix.one_apply, Matrix.single_apply, hij] using h i j
    · intro ha k l
      apply (A (p k + p l + 0)).add_mem
      · by_cases hkl : k = l
        · subst l
          simpa [Matrix.one_apply, mo246949_double] using
            (SetLike.one_mem_graded A : (1 : R) ∈ A 0)
        · simpa [Matrix.one_apply, hkl] using (A (p k + p l + 0)).zero_mem
      · by_cases hki : k = i
        · subst k
          by_cases hlj : l = j
          · subst l
            simpa [Matrix.single_apply] using ha
          · simpa [Matrix.single_apply, hlj, Ne.symm hlj] using
              (A (p i + p l + 0)).zero_mem
        · simpa [Matrix.single_apply, hki, Ne.symm hki] using
            (A (p k + p l + 0)).zero_mem
