import OMAStatements.S_mo_159999
import Mathlib

open MvPolynomial OMA.S_mo_159999 Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159999.main) := by
  intro h
  let x : MvPolynomial (Fin 2) ℂ := X 0
  let y : MvPolynomial (Fin 2) ℂ := X 1
  let s := y + x ^ 2
  let F : Fin 2 → MvPolynomial (Fin 2) ℂ := ![s, s - s ^ 2]
  have hF : Nonreducible F := by
    intro i
    fin_cases i
    · refine ⟨![0, 0], ![0, 1], rfl, ?_⟩
      norm_num [F, s, x, y, Fin.isValue]
    · refine ⟨![0, 0], ![2, 0], rfl, ?_⟩
      norm_num [F, s, x, y, Fin.isValue]
  have h_iter (k : ℕ) : coordinates F (k + 1) = F := by
    induction k with
    | zero =>
      funext i
      change eval₂Hom C X (F i) = F i
      simp
    | succ k ih =>
      change (fun i => eval₂Hom C (coordinates F (k + 1)) (F i)) = F
      rw [ih]
      have hs : eval₂Hom C F s = s := by
        simp [s, x, y, F]
      funext i
      fin_cases i
      · exact hs
      · change eval₂Hom C F (s - s ^ 2) = s - s ^ 2
        rw [map_sub, map_pow, hs]
  have hd : s.totalDegree = 2 := by
    change (y + x ^ 2).totalDegree = 2
    rw [totalDegree_add_eq_right_of_totalDegree_lt]
    · simp [x, totalDegree_X_pow]
    · simp [x, y, totalDegree_X_pow]
  have hd_sq : (s ^ 2).totalDegree = 4 := by
    change ((y + x ^ 2) ^ 2).totalDegree = 4
    have h_exp : (y + x ^ 2) ^ 2 = (y ^ 2 + (y + y) * x ^ 2) + x ^ 4 := by ring
    rw [h_exp, totalDegree_add_eq_right_of_totalDegree_lt]
    · simp [x, totalDegree_X_pow]
    · have hy : (y + y).totalDegree ≤ 1 := by
        simpa [y] using totalDegree_add y y
      have hm : ((y + y) * x ^ 2).totalDegree ≤ 3 := by
        refine (totalDegree_mul _ _).trans ?_
        simpa [x] using Nat.add_le_add_right hy 2
      have h_sum := totalDegree_add (y ^ 2) ((y + y) * x ^ 2)
      have h_y : (y ^ 2).totalDegree = 2 := totalDegree_X_pow _ _
      have h_x : (x ^ 4).totalDegree = 4 := totalDegree_X_pow _ _
      rw [h_y] at h_sum
      rw [h_x]
      omega
  have hd' : (s - s ^ 2).totalDegree = 4 := by
    rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt]
    · simp [hd_sq]
    · simp [hd_sq, hd]
  have hc : Real.log (2 : ℝ) / Real.log (4 : ℝ) = 1 / 2 := by
    have hz : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hl : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hl]
    field_simp
  have ht := (h F hF).comp (tendsto_add_atTop_nat 1)
  have hfun : (fun k => Real.log (totalDegree (coordinates F (k + 1) 0) : ℝ) /
      Real.log (totalDegree (coordinates F (k + 1) 1) : ℝ)) = fun _ : ℕ => (1 / 2 : ℝ) := by
    funext k
    rw [h_iter]
    change Real.log (s.totalDegree : ℝ) / Real.log ((s - s ^ 2).totalDegree : ℝ) = _
    simpa [hd, hd'] using hc
  change Tendsto (fun k : ℕ => Real.log (totalDegree (coordinates F (k + 1) 0) : ℝ) /
    Real.log (totalDegree (coordinates F (k + 1) 1) : ℝ)) atTop (nhds 1) at ht
  rw [hfun] at ht
  have he : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at he
