import OMAStatements.S_mo_460923

/-!
# Disproof of MathOverflow 460923 (displacement inequality in SL(d, ℝ)/SO(d))

We disprove `OMA.S_mo_460923.main` at `n = 2` using the parabolic shear
`A = !![1, 3 / 2; 0, 1]` and diagonal matrix `M = !![3, 0; 0, 1 / 3]`.
- At the identity `1`, `1⁻¹ * (A * 1 * Aᵀ) = !![13 / 4, 3 / 2; 3 / 2, 1]` has characteristic
  polynomial `(X - 4) * (X - 1 / 4)`, so `distance 1 (A * 1 * Aᵀ) = Real.sqrt (2 * (Real.log 4) ^ 2) / 2`.
- At `M`, `M⁻¹ * (A * M * Aᵀ) = !![5 / 4, 1 / 6; 3 / 2, 1]` has characteristic polynomial
  `X ^ 2 - (9 / 4) * X + 1`, whose roots all lie in `(1 / 2, 2)`, giving
  `distance M (A * M * Aᵀ) ≤ Real.sqrt (2 * (Real.log 2) ^ 2) / 2 < distance 1 (A * 1 * Aᵀ)`.
-/

namespace OMA.P_mo_460923

open OMA.S_mo_460923

private noncomputable def matA : Mat 2 := !![(1 : ℝ), 3 / 2; 0, 1]

private noncomputable def matM : Mat 2 := !![(3 : ℝ), 0; 0, 1 / 3]

private noncomputable def matMinv : Mat 2 := !![(1 / 3 : ℝ), 0; 0, 3]

private lemma matA_det : matA.det = 1 := by
  rw [Matrix.det_fin_two]
  norm_num [matA]

private lemma matM_inSymm : InSymmetricSpace matM := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [matM]
  · intro x hx
    have hinner : ∀ (i : Fin 2) (xi : ℝ),
        (x.sum fun j xj => star xi * matM i j * xj) =
          xi * (matM i 0 * x 0 + matM i 1 * x 1) := by
      intro i xi
      rw [Finsupp.sum_fintype]
      · rw [Fin.sum_univ_two]
        simp only [star_trivial]
        ring
      · intro j
        simp
    have hdot : (x.sum fun i xi => x.sum fun j xj => star xi * matM i j * xj) =
        3 * x 0 ^ 2 + (1 / 3) * x 1 ^ 2 := by
      simp only [hinner]
      rw [Finsupp.sum_fintype]
      · rw [Fin.sum_univ_two]
        have h00 : matM 0 0 = 3 := by norm_num [matM]
        have h01 : matM 0 1 = 0 := by norm_num [matM]
        have h10 : matM 1 0 = 0 := by norm_num [matM]
        have h11 : matM 1 1 = 1 / 3 := by norm_num [matM]
        rw [h00, h01, h10, h11]
        ring
      · intro i
        simp
    rw [hdot]
    by_contra hle
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    apply hx
    ext i
    fin_cases i <;> assumption
  · rw [Matrix.det_fin_two]
    norm_num [matM]

private lemma matM_inv : matM⁻¹ = matMinv := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matM, matMinv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma charpoly_at_one :
    (1⁻¹ * (matA * 1 * matA.transpose)).charpoly =
      (Polynomial.X - Polynomial.C 4) * (Polynomial.X - Polynomial.C (1 / 4)) := by
  set B : Mat 2 := 1⁻¹ * (matA * 1 * matA.transpose)
  have hB00 : B 0 0 = 13 / 4 := by
    simp [B, matA, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; norm_num
  have hB01 : B 0 1 = 3 / 2 := by
    simp [B, matA, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hB10 : B 1 0 = 3 / 2 := by
    simp [B, matA, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hB11 : B 1 1 = 1 := by
    simp [B, matA, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.charmatrix, hB00, hB01, hB10, hB11]
  have h1 : (1 : Polynomial ℝ) + Polynomial.C (13 / 4 : ℝ) =
      Polynomial.C (4 : ℝ) + Polynomial.C (1 / 4 : ℝ) := by
    rw [← map_one Polynomial.C, ← map_add, ← map_add]; norm_num
  have h2 : Polynomial.C (13 / 4 : ℝ) - Polynomial.C (3 / 2 : ℝ) ^ 2 =
      Polynomial.C (4 : ℝ) * Polynomial.C (1 / 4 : ℝ) := by
    rw [← map_pow, ← map_sub, ← map_mul]; norm_num
  simp only [one_div] at h1 h2 ⊢
  linear_combination -Polynomial.X * h1 + h2

private lemma charpoly_at_M :
    (matM⁻¹ * (matA * matM * matA.transpose)).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (9 / 4) * Polynomial.X + 1 := by
  set B : Mat 2 := matM⁻¹ * (matA * matM * matA.transpose)
  have hB00 : B 0 0 = 5 / 4 := by
    dsimp [B]; rw [matM_inv]
    simp [matMinv, matA, matM, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    norm_num
  have hB01 : B 0 1 = 1 / 6 := by
    dsimp [B]; rw [matM_inv]
    simp [matMinv, matA, matM, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    norm_num
  have hB10 : B 1 0 = 3 / 2 := by
    dsimp [B]; rw [matM_inv]
    simp [matMinv, matA, matM, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hB11 : B 1 1 = 1 := by
    dsimp [B]; rw [matM_inv]
    simp [matMinv, matA, matM, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.charmatrix, hB00, hB01, hB10, hB11]
  have h1 : (1 : Polynomial ℝ) + Polynomial.C (5 / 4 : ℝ) = Polynomial.C (9 / 4 : ℝ) := by
    rw [← map_one Polynomial.C, ← map_add]; norm_num
  have h2 : Polynomial.C (5 / 4 : ℝ) - Polynomial.C (1 / 6 : ℝ) * Polynomial.C (3 / 2 : ℝ) = 1 := by
    rw [← map_mul, ← map_sub, ← map_one Polynomial.C]; norm_num
  simp only [one_div] at h1 h2 ⊢
  linear_combination -Polynomial.X * h1 + h2

private lemma sum_at_one :
    ((1⁻¹ * (matA * 1 * matA.transpose)).charpoly.roots.map
      (fun t => Real.log t ^ 2)).sum = 2 * Real.log 4 ^ 2 := by
  rw [charpoly_at_one]
  have hne : (Polynomial.X - Polynomial.C (4 : ℝ)) *
      (Polynomial.X - Polynomial.C (1 / 4)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero 4) (Polynomial.X_sub_C_ne_zero (1 / 4))
  rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton]
  have hlog : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
    rw [one_div, Real.log_inv]
  rw [hlog]
  ring

private lemma sum_at_M_le :
    ((matM⁻¹ * (matA * matM * matA.transpose)).charpoly.roots.map
      (fun t => Real.log t ^ 2)).sum ≤ 2 * Real.log 2 ^ 2 := by
  rw [charpoly_at_M]
  set P : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C (9 / 4) * Polynomial.X + 1
  have hP_ne : P ≠ 0 := by
    intro h
    have hev := congrArg (Polynomial.eval 0) h
    norm_num [P] at hev
  have hdeg : P.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_mul_le) (by simp)
  have hcard : P.roots.card ≤ 2 := le_trans (Polynomial.card_roots' P) hdeg
  have hmem : ∀ s ∈ P.roots.map (fun t => Real.log t ^ 2), s ≤ Real.log 2 ^ 2 := by
    rintro s hs
    rcases Multiset.mem_map.mp hs with ⟨t, ht, rfl⟩
    have hroot : t ^ 2 - (9 / 4) * t + 1 = 0 := by
      have hr := (Polynomial.mem_roots hP_ne).mp ht
      simpa [P] using hr
    have ht_pos : 0 < t := by nlinarith [sq_nonneg t]
    have hprod : (t - 1 / 2) * (t - 2) < 0 := by nlinarith
    rcases mul_neg_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ht_gt : 1 / 2 < t := by linarith
      have ht_lt : t < 2 := by linarith
      have hlog_upper : Real.log t < Real.log 2 := Real.log_lt_log ht_pos ht_lt
      have hlog_lower : -Real.log 2 < Real.log t := by
        rw [← Real.log_inv, ← one_div]
        exact Real.log_lt_log (by norm_num) ht_gt
      have habs : |Real.log t| ≤ Real.log 2 := abs_le.mpr ⟨hlog_lower.le, hlog_upper.le⟩
      have hsq : |Real.log t| ^ 2 ≤ Real.log 2 ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (Real.log t)]) habs
      simpa [sq_abs] using hsq
    · linarith
  calc (P.roots.map (fun t => Real.log t ^ 2)).sum
      ≤ (P.roots.map (fun t => Real.log t ^ 2)).card • Real.log 2 ^ 2 :=
        Multiset.sum_le_card_nsmul _ _ hmem
    _ = (P.roots.card : ℝ) * Real.log 2 ^ 2 := by simp
    _ ≤ 2 * Real.log 2 ^ 2 := by
        have hc : (P.roots.card : ℝ) ≤ 2 := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

end OMA.P_mo_460923

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main) := by
  intro hmain
  have hle := hmain 2 OMA.P_mo_460923.matA OMA.P_mo_460923.matM
    OMA.P_mo_460923.matA_det OMA.P_mo_460923.matM_inSymm
  simp only [OMA.S_mo_460923.distance, OMA.P_mo_460923.sum_at_one] at hle
  have hsum_lt :
      ((OMA.P_mo_460923.matM⁻¹ * (OMA.P_mo_460923.matA * OMA.P_mo_460923.matM *
          OMA.P_mo_460923.matA.transpose)).charpoly.roots.map
        (fun t => Real.log t ^ 2)).sum < 2 * Real.log 4 ^ 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog24 : Real.log 2 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
    have hsq : Real.log 2 ^ 2 < Real.log 4 ^ 2 := by nlinarith
    linarith [OMA.P_mo_460923.sum_at_M_le]
  have hsqrt :
      Real.sqrt ((OMA.P_mo_460923.matM⁻¹ * (OMA.P_mo_460923.matA * OMA.P_mo_460923.matM *
          OMA.P_mo_460923.matA.transpose)).charpoly.roots.map
        (fun t => Real.log t ^ 2)).sum < Real.sqrt (2 * Real.log 4 ^ 2) :=
    Real.sqrt_lt_sqrt (Multiset.sum_nonneg fun _ hs => by
      rcases Multiset.mem_map.mp hs with ⟨t, _, rfl⟩; exact sq_nonneg _) hsum_lt
  linarith
