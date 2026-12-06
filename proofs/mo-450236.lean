import OMAStatements.S_mo_450236

/-!
# Spherical realization of four equidistant points (`MO 450236`)

Proves `OMA.S_mo_450236.main` for the four normalized regular-tetrahedron vertices in `ℝ³`:
each unit vertex has unit norm (`dot i i = 1`), any two distinct unit vertices have inner product
`-1 / 3`, and scaling the spherical arc distance by `radius = 1 / arccos (-1 / 3) > 0` makes every
pairwise spherical distance equal to `1`.
-/

namespace OMA.P_mo_450236

private lemma dot_eq (i j : Fin 4) :
    OMA.S_mo_450236.dot i j = (∑ k : Fin 3, OMA.S_mo_450236.vertices i k * OMA.S_mo_450236.vertices j k) / 3 := by
  unfold OMA.S_mo_450236.dot OMA.S_mo_450236.unitVertex
  have hterm : ∀ k : Fin 3,
      (OMA.S_mo_450236.vertices i k / Real.sqrt 3) * (OMA.S_mo_450236.vertices j k / Real.sqrt 3) =
        (OMA.S_mo_450236.vertices i k * OMA.S_mo_450236.vertices j k) / 3 := by
    intro k
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  simp_rw [hterm]
  rw [← Finset.sum_div]

private lemma main_aux :
    (∀ i : Fin 4, OMA.S_mo_450236.dot i i = 1) ∧
    OMA.S_mo_450236.radius > 0 ∧
    (∀ i j : Fin 4, i ≠ j → OMA.S_mo_450236.dot i j = -1 / 3 ∧
      OMA.S_mo_450236.radius * Real.arccos (OMA.S_mo_450236.dot i j) = 1) := by
  have harccos_pos : 0 < Real.arccos (-1 / 3 : ℝ) := by
    refine lt_of_le_of_ne (Real.arccos_nonneg _) (fun h0 => ?_)
    have hcos : Real.cos (Real.arccos (-1 / 3 : ℝ)) = (-1 / 3 : ℝ) :=
      Real.cos_arccos (by norm_num) (by norm_num)
    rw [← h0, Real.cos_zero] at hcos
    norm_num at hcos
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [dot_eq]
    fin_cases i <;> simp [Fin.sum_univ_three, OMA.S_mo_450236.vertices] <;> norm_num
  · unfold OMA.S_mo_450236.radius
    exact one_div_pos.mpr harccos_pos
  · intro i j hij
    have hd : OMA.S_mo_450236.dot i j = -1 / 3 := by
      rw [dot_eq]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_three, OMA.S_mo_450236.vertices] at hij ⊢ <;> try norm_num
    refine ⟨hd, ?_⟩
    rw [hd, OMA.S_mo_450236.radius, one_div_mul_cancel (ne_of_gt harccos_pos)]

end OMA.P_mo_450236

theorem OMA.solution : type_of% @OMA.S_mo_450236.main := OMA.P_mo_450236.main_aux
