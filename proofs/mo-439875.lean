import OMAStatements.S_mo_439875

namespace OMA.S_mo_439875

def P : DiagramPair 7 :=
  ( ![[1], [2], [3], [4], [5], [6], [3,2,1,1]],
    ![[1], [2], [3], [4], [5], [6], [3,2,1,1]] )

def v : Fin 3 → DiagramPair 7 :=
  ![ ( ![[1], [2], [3], [4], [5], [6], [3,3,1]],
       ![[1], [2], [3], [4], [5], [6], [3,3,1]] ),
     ( ![[1], [2], [3], [4], [5], [6], [3,2,2]],
       ![[1], [2], [3], [4], [5], [6], [3,2,2]] ),
     ( ![[1], [2], [3], [4], [5], [6], [2,1,1,1,1,1]],
       ![[1], [2], [3], [4], [5], [6], [2,1,1,1,1,1]] ) ]

def a : Fin 3 → ℕ := fun _ => 1

private lemma admissible_P : Admissible P := by
  unfold Admissible partitionRows
  decide

private lemma admissible_v (j : Fin 3) : Admissible (v j) := by
  fin_cases j <;> (simp only [Fin.eta]; unfold Admissible partitionRows; decide)

private lemma injective_v : Function.Injective v := by decide

private lemma v_ne_P (j : Fin 3) : v j ≠ P := by
  fin_cases j <;> decide

private lemma coeff2_0 : rowCount (v 0) (false, (1 : Fin 7)) - rowCount P (false, (1 : Fin 7)) = -1 := by decide
private lemma coeff2_1 : rowCount (v 1) (false, (1 : Fin 7)) - rowCount P (false, (1 : Fin 7)) = 1 := by decide
private lemma coeff2_2 : rowCount (v 2) (false, (1 : Fin 7)) - rowCount P (false, (1 : Fin 7)) = 0 := by decide
private lemma coeff3_0 : rowCount (v 0) (false, (2 : Fin 7)) - rowCount P (false, (2 : Fin 7)) = 1 := by decide
private lemma coeff3_1 : rowCount (v 1) (false, (2 : Fin 7)) - rowCount P (false, (2 : Fin 7)) = 0 := by decide
private lemma coeff3_2 : rowCount (v 2) (false, (2 : Fin 7)) - rowCount P (false, (2 : Fin 7)) = -1 := by decide

private lemma balanced : Balanced P v a := by
  intro d
  obtain ⟨b, i⟩ := d
  fin_cases i <;> cases b <;> decide

private lemma minimal : Minimal P v := by
  intro b hb hbal j
  have h2 := hbal (false, (1 : Fin 7))
  have h3 := hbal (false, (2 : Fin 7))
  simp only [Fin.sum_univ_three, coeff2_0, coeff2_1, coeff2_2] at h2
  simp only [Fin.sum_univ_three, coeff3_0, coeff3_1, coeff3_2] at h3
  have h01 : b 0 = b 1 := by omega
  have h02 : b 0 = b 2 := by omega
  have hb0 : b 0 ≠ 0 := by
    rcases hb with ⟨k, hk⟩
    fin_cases k
    · exact hk
    · exact h01.symm ▸ hk
    · exact h02.symm ▸ hk
  have hpos : 0 < b 0 := Nat.pos_of_ne_zero hb0
  fin_cases j
  · exact hpos
  · exact h01 ▸ hpos
  · exact h02 ▸ hpos

end OMA.S_mo_439875

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439875.main) := by
  intro h
  have hbin := h.2
  have hcontra := hbin 7 (by decide) OMA.S_mo_439875.P OMA.S_mo_439875.admissible_P 3 (by decide) OMA.S_mo_439875.v OMA.S_mo_439875.injective_v OMA.S_mo_439875.admissible_v OMA.S_mo_439875.v_ne_P OMA.S_mo_439875.a (by decide) (by decide) OMA.S_mo_439875.balanced OMA.S_mo_439875.minimal
  norm_num at hcontra
