import OMAStatements.S_mo_453712

/-!
Disproof for `mo-453712`.

Take the three primitive integer vectors
  `v 0 = (1, 1, 1)`, `v 1 = (1, -1, 1)`, `v 2 = (1, 1, -1)`.
They have determinant `-4 ≠ 0` and every `v i` is primitive (all entries are `±1`).
For any distinct `i ≠ j`, every coordinate of `v i + v j` is even, so for any
integer matrix `B : Matrix (Fin 3) (Fin 3) ℤ`, coordinate `0` of
`B.mulVec (v i) + B.mulVec (v j) = B.mulVec (v i + v j)` is even.
However, coordinate `0` of `Pi.single 0 1 + Pi.single 1 1` is `1`, contradiction.
-/

namespace OMA_mo_453712

open OMA.S_mo_453712

private def v : Fin 3 → Fin 3 → ℤ
  | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => 1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1
  | 2, 0 => 1 | 2, 1 => 1  | 2, 2 => -1

private lemma det_v_ne_zero : (Matrix.of fun r c => v c r).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  norm_num [v]

private lemma primitive_v (i : Fin 3) : Primitive (v i) := by
  intro k u hu
  have h0 : v i 0 = k * u 0 := congrFun hu 0
  have hv0 : v i 0 = 1 := by fin_cases i <;> rfl
  rw [hv0] at h0
  have hdvd : k ∣ 1 := ⟨u 0, h0⟩
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)

private lemma even_add (i j : Fin 3) (hij : i ≠ j) (r : Fin 3) :
    Even (v i r + v j r) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (fin_cases r <;> simp [v])

end OMA_mo_453712

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453712.main) := by
  intro hmain
  rcases hmain OMA_mo_453712.v OMA_mo_453712.det_v_ne_zero OMA_mo_453712.primitive_v with
    ⟨B, _, i, j, hij, hi, hj⟩
  have hsum : (B.mulVec (OMA_mo_453712.v i) + B.mulVec (OMA_mo_453712.v j)) 0 = 1 := by
    rw [hi, hj]
    simp
  have heven : Even ((B.mulVec (OMA_mo_453712.v i) + B.mulVec (OMA_mo_453712.v j)) 0) := by
    rw [← Matrix.mulVec_add]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Fin.sum_univ_three]
    have h0 := OMA_mo_453712.even_add i j hij 0
    have h1 := OMA_mo_453712.even_add i j hij 1
    have h2 := OMA_mo_453712.even_add i j hij 2
    exact ((h0.mul_left _).add (h1.mul_left _)).add (h2.mul_left _)
  rw [hsum] at heven
  exact Int.not_even_one heven
