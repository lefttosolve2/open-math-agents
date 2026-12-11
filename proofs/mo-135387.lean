import OMAStatements.S_mo_135387

private lemma mat_pow_inv (k : ℕ) :
    ∃ a b c d : ℕ,
      (!![(5 : ℂ), 2; 2, 1] ^ (k + 1)) = !![(a : ℂ), (b : ℂ); (c : ℂ), (d : ℂ)] ∧
      a * d = b * c + 1 ∧ 5 ≤ a ∧ 1 ≤ d := by
  induction k with
  | zero =>
      refine ⟨5, 2, 2, 1, ?_, by decide, by decide, by decide⟩
      simp [pow_one]
  | succ k ih =>
      rcases ih with ⟨a, b, c, d, hpow, hdet, ha, hd⟩
      refine ⟨5 * a + 2 * b, 2 * a + b, 5 * c + 2 * d, 2 * c + d, ?_, ?_, by omega, by omega⟩
      · rw [pow_succ, hpow]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
      · zify
        linear_combination (by exact_mod_cast hdet : (a : ℤ) * d = b * c + 1)

theorem OMA.solution : type_of% @OMA.S_mo_135387.main := by
  intro U V hU hV
  have hUV : U * V = !![5, 2; 2, 1] := by
    rw [hU, hV]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  refine ⟨hUV, fun k hk ⟨m, hm⟩ => ?_⟩
  rw [hUV] at hm
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨a, b, c, d, hpow, hdet, ha, hd⟩ := mat_pow_inv k'
  have hdetA : ((!![(5 : ℂ), 2; 2, 1] ^ (k' + 1) - 1)).det ≠ 0 := by
    rw [hpow]
    have hcalc : (!![(a : ℂ), (b : ℂ); (c : ℂ), (d : ℂ)] - 1).det =
        ((a : ℂ) - 1) * ((d : ℂ) - 1) - (b : ℂ) * (c : ℂ) := by
      simp [Matrix.det_fin_two]
    rw [hcalc]
    have hdetC : (a : ℂ) * (d : ℂ) = (b : ℂ) * (c : ℂ) + 1 := by exact_mod_cast hdet
    have heq : ((a : ℂ) - 1) * ((d : ℂ) - 1) - (b : ℂ) * (c : ℂ) =
        -((↑(a + d - 2) : ℕ) : ℂ) := by
      have had : 2 ≤ a + d := by omega
      have hcast : ((a + d - 2 : ℕ) : ℂ) = (a : ℂ) + (d : ℂ) - 2 := by
        rw [Nat.cast_sub had]
        push_cast
        ring
      rw [hcast]
      linear_combination hdetC
    rw [heq, neg_ne_zero]
    exact_mod_cast (by omega : a + d - 2 ≠ 0)
  have hdetm : (((!![(5 : ℂ), 2; 2, 1] ^ (k' + 1) - 1) ^ m)).det = 0 := by
    rw [hm]
    simp
  rw [Matrix.det_pow] at hdetm
  exact pow_ne_zero m hdetA hdetm
