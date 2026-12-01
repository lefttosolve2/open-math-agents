import OMAStatements.S_mo_135387

namespace OMA.P135387

def Mz : Matrix (Fin 2) (Fin 2) ℤ := !![5, 2; 2, 1]

theorem inv (k : ℕ) (hk : 1 ≤ k) : 5 ≤ (Mz ^ k) 0 0 ∧ 1 ≤ (Mz ^ k) 1 1 ∧
    0 ≤ (Mz ^ k) 0 1 ∧ 0 ≤ (Mz ^ k) 1 0 := by
  induction k, hk using Nat.le_induction with
  | base => simp [Mz]
  | succ k hk ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [pow_succ]
    have e00 : Mz 0 0 = 5 := rfl
    have e01 : Mz 0 1 = 2 := rfl
    have e10 : Mz 1 0 = 2 := rfl
    have e11 : Mz 1 1 = 1 := rfl
    simp only [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

end OMA.P135387

theorem OMA.solution : type_of% @OMA.S_mo_135387.main := by
  intro U V hU hV
  have hUV : U * V = !![5, 2; 2, 1] := by
    subst hU hV
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hUV, fun k hk hnil => ?_⟩
  rw [hUV] at hnil
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at ht
  have hmap : (!![5, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℂ) =
      (Int.castRingHom ℂ).mapMatrix OMA.P135387.Mz := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.P135387.Mz]
  rw [hmap, ← map_pow] at ht
  obtain ⟨h1, h2, _, _⟩ := OMA.P135387.inv k hk
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag, RingHom.mapMatrix_apply,
    Matrix.map_apply, eq_intCast] at ht
  have : ((OMA.P135387.Mz ^ k) 0 0 + (OMA.P135387.Mz ^ k) 1 1 : ℤ) = 2 := by
    have : (((OMA.P135387.Mz ^ k) 0 0 + (OMA.P135387.Mz ^ k) 1 1 : ℤ) : ℂ) = 2 := by
      push_cast; linear_combination ht
    exact_mod_cast this
  omega
