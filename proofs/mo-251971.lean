import OMAStatements.S_mo_251971
import Mathlib

open OMA.S_mo_251971 Matrix MvPolynomial

private def L : Fin 4 → Fin 4 → Fin 4 :=
  !![0, 1, 3, 2; 1, 0, 2, 3; 3, 2, 0, 1; 2, 3, 1, 0]

private theorem latin : IsLatin L := by
  constructor
  · intro i
    fin_cases i <;> decide
  · intro j
    fin_cases j <;> decide

private abbrev P := MvPolynomial (Fin 4) ℂ
private noncomputable def Xv (i : Fin 4) : P := X i

private noncomputable def factors : Fin 4 → P :=
  ![Xv 0 + Xv 1 + Xv 2 + Xv 3, Xv 0 + Xv 1 - Xv 2 - Xv 3,
    Xv 0 - Xv 1 + Xv 2 - Xv 3, Xv 0 - Xv 1 - Xv 2 + Xv 3]

private def signs : Fin 4 → Fin 4 → ℂ :=
  !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

private theorem ev (i j : Fin 4) : eval (signs i) (factors j) = if i = j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [signs, factors, Xv, Matrix.cons_val_two, Matrix.cons_val_three]

set_option maxHeartbeats 1500000 in
private theorem degree (i : Fin 4) : (factors i).totalDegree = 1 := by
  have hX (a : Fin 4) : (Xv a).totalDegree ≤ 1 := (totalDegree_X a).le
  have hadd (a b : P) (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1) :
      (a + b).totalDegree ≤ 1 := (totalDegree_add a b).trans (max_le ha hb)
  have hsub (a b : P) (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1) :
      (a - b).totalDegree ≤ 1 := (totalDegree_sub a b).trans (max_le ha hb)
  have hle : (factors i).totalDegree ≤ 1 := by
    fin_cases i
    · change (Xv 0 + Xv 1 + Xv 2 + Xv 3).totalDegree ≤ 1
      exact hadd _ _ (hadd _ _ (hadd _ _ (hX 0) (hX 1)) (hX 2)) (hX 3)
    · change (Xv 0 + Xv 1 - Xv 2 - Xv 3).totalDegree ≤ 1
      exact hsub _ _ (hsub _ _ (hadd _ _ (hX 0) (hX 1)) (hX 2)) (hX 3)
    · change (Xv 0 - Xv 1 + Xv 2 - Xv 3).totalDegree ≤ 1
      exact hsub _ _ (hadd _ _ (hsub _ _ (hX 0) (hX 1)) (hX 2)) (hX 3)
    · change (Xv 0 - Xv 1 - Xv 2 + Xv 3).totalDegree ≤ 1
      exact hadd _ _ (hsub _ _ (hsub _ _ (hX 0) (hX 1)) (hX 2)) (hX 3)
  by_contra hne
  have hzero : (factors i).totalDegree = 0 := by omega
  have hconst := totalDegree_eq_zero_iff_eq_C.mp hzero
  have hc : constantCoeff (factors i) = 0 := by
    fin_cases i <;> simp [factors, Xv]
  change factors i = C (constantCoeff (factors i)) at hconst
  rw [hc, map_zero] at hconst
  have h := ev i i
  rw [hconst] at h
  norm_num at h

set_option maxHeartbeats 1200000 in
private theorem det_formula : tableDet L = ∏ i, factors i := by
  have hcast : (2 : Fin 3).castSucc = (2 : Fin 4) := by decide
  change (Matrix.of (fun i j : Fin 4 => Xv (L i j))).det = _
  rw [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four]
  simp only [det_fin_three, submatrix_apply, Fin.prod_univ_four]
  norm_num [L, factors, Matrix.cons_val_two, Matrix.cons_val_three, Fin.succAbove, Fin.lt_def, hcast]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251971.main) := by
  intro h
  have hpat : FrobeniusPattern (tableDet L) := by
    refine ⟨4, factors, ?_, ?_, ?_⟩
    · intro i
      apply irreducible_of_totalDegree_eq_one (degree i)
      intro c hc
      apply isUnit_iff_ne_zero.mpr
      rintro rfl
      have hz : factors i = 0 := by
        ext m
        simpa using hc m
      have hd := degree i
      simp [hz] at hd
    · intro i j hij hA
      obtain ⟨u, hu⟩ := hA.symm
      have he := congrArg (eval (signs i)) hu
      simp [map_mul, ev, hij] at he
    · simpa only [degree, pow_one] using det_formula
  obtain ⟨σ, G, he⟩ := h 4 L latin hpat
  let e : Fin 4 := @One.one _ G.toOne
  have hid (j : Fin 4) : L (σ e) j = j := (he e j).trans (@one_mul _ G.toMulOneClass j)
  have hno (i : Fin 4) : ∃ j, L i j ≠ j := by
    fin_cases i
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨j, hj⟩ := hno (σ e)
  exact hj (hid j)
