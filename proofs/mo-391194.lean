import OMAStatements.S_mo_391194

open OMA.S_mo_391194 Polynomial

namespace OMA.P_mo_391194

noncomputable section

section PolynomialCertificates

private def h9Z : Polynomial ℤ :=
  X ^ 9 + (2 : Polynomial ℤ) * X ^ 8 - (5 : Polynomial ℤ) * X ^ 7 -
    (18 : Polynomial ℤ) * X ^ 6 - (2 : Polynomial ℤ) * X ^ 5 + (44 : Polynomial ℤ) * X ^ 4 +
    (41 : Polynomial ℤ) * X ^ 3 - (26 : Polynomial ℤ) * X ^ 2 - (49 : Polynomial ℤ) * X -
    (14 : Polynomial ℤ)

private def R1Z : Polynomial ℤ :=
  X ^ 8 + X ^ 7 - (5 : Polynomial ℤ) * X ^ 6 - (10 : Polynomial ℤ) * X ^ 5 +
    (5 : Polynomial ℤ) * X ^ 4 + (21 : Polynomial ℤ) * X ^ 3 + (7 : Polynomial ℤ) * X ^ 2 -
    (12 : Polynomial ℤ) * X - (6 : Polynomial ℤ)

private def R2Z : Polynomial ℤ :=
  X ^ 7 + (3 : Polynomial ℤ) * X ^ 6 - (3 : Polynomial ℤ) * X ^ 5 -
    (18 : Polynomial ℤ) * X ^ 4 - (13 : Polynomial ℤ) * X ^ 3 + (21 : Polynomial ℤ) * X ^ 2 +
    (31 : Polynomial ℤ) * X + (10 : Polynomial ℤ)

private def R3Z : Polynomial ℤ :=
  -X ^ 7 - X ^ 6 + (5 : Polynomial ℤ) * X ^ 5 + (8 : Polynomial ℤ) * X ^ 4 -
    (5 : Polynomial ℤ) * X ^ 3 - (13 : Polynomial ℤ) * X ^ 2 - X + (2 : Polynomial ℤ)

private def A4Z : Polynomial ℤ :=
  X ^ 6 + (2 : Polynomial ℤ) * X ^ 5 - (3 : Polynomial ℤ) * X ^ 4 -
    (11 : Polynomial ℤ) * X ^ 3 - (3 : Polynomial ℤ) * X ^ 2 + (14 : Polynomial ℤ) * X +
    (11 : Polynomial ℤ)

private def B4Z : Polynomial ℤ :=
  X ^ 5 + X ^ 4 - (3 : Polynomial ℤ) * X ^ 3 - (5 : Polynomial ℤ) * X ^ 2 +
    (3 : Polynomial ℤ) * X + (5 : Polynomial ℤ)

private def sAZ : Polynomial ℤ :=
  X ^ 4 - (2 : Polynomial ℤ) * X ^ 2 - X + (2 : Polynomial ℤ)

private def tAZ : Polynomial ℤ :=
  -X ^ 5 - X ^ 4 + (3 : Polynomial ℤ) * X ^ 3 + (5 : Polynomial ℤ) * X ^ 2 - X -
    (4 : Polynomial ℤ)

private def sHZ : Polynomial ℤ :=
  -(29691198 : Polynomial ℤ) * X ^ 7 + (110202255 : Polynomial ℤ) * X ^ 6 +
    (271065459 : Polynomial ℤ) * X ^ 5 - (170385267 : Polynomial ℤ) * X ^ 4 -
    (852234155 : Polynomial ℤ) * X ^ 3 - (486791913 : Polynomial ℤ) * X ^ 2 +
    (175478853 : Polynomial ℤ) * X + (295858560 : Polynomial ℤ)

private def tHZ : Polynomial ℤ :=
  (3299022 : Polynomial ℤ) * X ^ 8 - (11511579 : Polynomial ℤ) * X ^ 7 -
    (37808325 : Polynomial ℤ) * X ^ 6 + (22571819 : Polynomial ℤ) * X ^ 5 +
    (175321043 : Polynomial ℤ) * X ^ 4 + (105684843 : Polynomial ℤ) * X ^ 3 -
    (166024375 : Polynomial ℤ) * X ^ 2 - (246824006 : Polynomial ℤ) * X -
    (93449944 : Polynomial ℤ)

private def q_ABZ : Polynomial ℤ :=
  X ^ 5 + X ^ 4 - (3 : Polynomial ℤ) * X ^ 3 - (5 : Polynomial ℤ) * X ^ 2 + X +
    (4 : Polynomial ℤ)

private def q_F1Z : Polynomial ℤ :=
  X ^ 7 - (4 : Polynomial ℤ) * X ^ 5 - (4 : Polynomial ℤ) * X ^ 4 +
    (5 : Polynomial ℤ) * X ^ 3 + (6 : Polynomial ℤ) * X ^ 2 - (2 : Polynomial ℤ) * X -
    (2 : Polynomial ℤ)

private def q_F2Z : Polynomial ℤ :=
  X ^ 5 + (4 : Polynomial ℤ) * X ^ 4 - (16 : Polynomial ℤ) * X ^ 2 -
    (19 : Polynomial ℤ) * X - (6 : Polynomial ℤ)

private def q_F3Z : Polynomial ℤ :=
  X ^ 5 - (4 : Polynomial ℤ) * X ^ 3 + X

private def q_F4Z : Polynomial ℤ :=
  X ^ 6 + (2 : Polynomial ℤ) * X ^ 5 - (4 : Polynomial ℤ) * X ^ 4 -
    (10 : Polynomial ℤ) * X ^ 3 - (3 : Polynomial ℤ) * X ^ 2 + (8 : Polynomial ℤ) * X +
    (4 : Polynomial ℤ)

private lemma h9Z_monic : h9Z.Monic := by
  unfold h9Z
  monicity!

private lemma h9Z_natDegree : h9Z.natDegree = 9 := by
  unfold h9Z
  compute_degree!

private lemma h9Z_bezout : sHZ * h9Z + tHZ * derivative h9Z = (437027416 : Polynomial ℤ) := by
  unfold sHZ h9Z tHZ
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
    derivative_X, derivative_ofNat, Nat.cast_ofNat, Polynomial.C_ofNat]
  ring

private lemma A4Z_B4Z_bezout : sAZ * A4Z + tAZ * B4Z = (2 : Polynomial ℤ) := by
  unfold sAZ A4Z tAZ B4Z
  ring

private lemma elim_resZ :
    B4Z ^ 2 - (X ^ 2 - (2 : Polynomial ℤ)) * A4Z * B4Z + (X - 1) * A4Z ^ 2 = -h9Z := by
  unfold B4Z A4Z h9Z
  ring

private lemma R2Z_rel : R2Z - (R1Z * (X + 1) + (2 : Polynomial ℤ)) = -h9Z := by
  unfold R2Z R1Z h9Z
  ring

private lemma AB_rel : A4Z * R1Z + (2 : Polynomial ℤ) * B4Z = q_ABZ * h9Z := by
  unfold A4Z R1Z B4Z q_ABZ h9Z
  ring

private lemma F1_rel :
    R1Z * (R1Z - (2 : Polynomial ℤ)) + (2 : Polynomial ℤ) * R2Z * (X - 1) = q_F1Z * h9Z := by
  unfold R1Z R2Z q_F1Z h9Z
  ring

private lemma F2_rel :
    R2Z * (R2Z - (2 : Polynomial ℤ)) + (2 : Polynomial ℤ) * R3Z * (X + 1) = q_F2Z * h9Z := by
  unfold R2Z R3Z q_F2Z h9Z
  ring

private lemma F3_rel :
    R3Z * (R3Z - (2 : Polynomial ℤ)) + (2 : Polynomial ℤ) * R1Z * X = q_F3Z * h9Z := by
  unfold R3Z R1Z q_F3Z h9Z
  ring

private lemma F4_rel : R1Z * R2Z + (2 : Polynomial ℤ) * R3Z = q_F4Z * h9Z := by
  unfold R1Z R2Z R3Z q_F4Z h9Z
  ring

private def poly9 (v : Fin 9 → ℤ) : Polynomial ℤ :=
  ∑ k : Fin 9, Polynomial.C (v k) * X ^ k.1

private lemma poly9_coeff (v : Fin 9 → ℤ) (k : ℕ) :
    (poly9 v).coeff k = if h : k < 9 then v ⟨k, h⟩ else 0 := by
  unfold poly9
  rw [finsetSum_coeff]
  by_cases hk : k < 9
  · rw [dif_pos hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have hne : b.1 ≠ k := fun h => hb (Fin.ext h)
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dif_neg hk, Finset.sum_eq_zero]
    intro b _
    have hne : b.1 ≠ k := fun h => hk (h ▸ b.2)
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]

private lemma poly9_natDegree_lt (v : Fin 9 → ℤ) : (poly9 v).natDegree < 9 := by
  by_cases hv : poly9 v = 0
  · simp [hv]
  · rw [natDegree_lt_iff_degree_lt hv]
    unfold poly9
    refine (degree_sum_le Finset.univ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe 9)]
    intro b _
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr b.2)

private def vec_x1 : Fin 9 → ℤ := ![-12, -24, 14, 42, 10, -20, -10, 2, 2]
private def vec_x2 : Fin 9 → ℤ := ![20, 62, 42, -26, -36, -6, 6, 2, 0]
private def vec_x3 : Fin 9 → ℤ := ![4, -2, -26, -10, 16, 10, -2, -2, 0]
private def vec_x1sq : Fin 9 → ℤ := ![8, 18, -6, -26, 0, 10, 2, -2, 0]
private def vec_x1x2 : Fin 9 → ℤ := ![-4, 2, 26, 10, -16, -10, 2, 2, 0]
private def vec_x1x3 : Fin 9 → ℤ := ![16, 52, 16, -32, -20, 4, 4, 0, 0]
private def vec_x1x4 : Fin 9 → ℤ := ![28, 86, 28, -68, -46, 14, 16, 0, -2]
private def vec_x2sq : Fin 9 → ℤ := ![16, 60, 70, 10, -42, -32, -2, 6, 2]
private def vec_x2x3 : Fin 9 → ℤ := ![20, 66, 42, -26, -36, -6, 6, 2, 0]
private def vec_x2x4 : Fin 9 → ℤ := ![0, 20, 62, 42, -26, -36, -6, 6, 2]
private def vec_x3sq : Fin 9 → ℤ := ![-24, -88, -54, 58, 62, -4, -18, -2, 2]
private def vec_x3x4 : Fin 9 → ℤ := ![0, 4, -2, -26, -10, 16, 10, -2, -2]

private def q_x1sq : Polynomial ℤ :=
  X ^ 7 - (4 : Polynomial ℤ) * X ^ 5 - (4 : Polynomial ℤ) * X ^ 4 +
    (5 : Polynomial ℤ) * X ^ 3 + (6 : Polynomial ℤ) * X ^ 2 - (2 : Polynomial ℤ) * X -
    (2 : Polynomial ℤ)

private def q_x1x2 : Polynomial ℤ :=
  X ^ 6 + (2 : Polynomial ℤ) * X ^ 5 - (4 : Polynomial ℤ) * X ^ 4 -
    (10 : Polynomial ℤ) * X ^ 3 - (3 : Polynomial ℤ) * X ^ 2 + (8 : Polynomial ℤ) * X +
    (4 : Polynomial ℤ)

private def q_x1x3 : Polynomial ℤ :=
  -X ^ 6 + (4 : Polynomial ℤ) * X ^ 4 + (2 : Polynomial ℤ) * X ^ 3 -
    (3 : Polynomial ℤ) * X ^ 2 - (2 : Polynomial ℤ) * X + (2 : Polynomial ℤ)

private def q_x2sq : Polynomial ℤ :=
  X ^ 5 + (4 : Polynomial ℤ) * X ^ 4 - (16 : Polynomial ℤ) * X ^ 2 -
    (19 : Polynomial ℤ) * X - (6 : Polynomial ℤ)

private def q_x2x3 : Polynomial ℤ :=
  -X ^ 5 - (2 : Polynomial ℤ) * X ^ 4 + (4 : Polynomial ℤ) * X ^ 3 +
    (8 : Polynomial ℤ) * X ^ 2 + X

private def q_x3sq : Polynomial ℤ :=
  X ^ 5 - (4 : Polynomial ℤ) * X ^ 3 + X - (2 : Polynomial ℤ)

private lemma poly9_expand (v : Fin 9 → ℤ) :
    poly9 v = Polynomial.C (v 0) + Polynomial.C (v 1) * X + Polynomial.C (v 2) * X ^ 2 +
      Polynomial.C (v 3) * X ^ 3 + Polynomial.C (v 4) * X ^ 4 + Polynomial.C (v 5) * X ^ 5 +
      Polynomial.C (v 6) * X ^ 6 + Polynomial.C (v 7) * X ^ 7 + Polynomial.C (v 8) * X ^ 8 := by
  unfold poly9
  simp [Fin.sum_univ_succ]
  ring

private lemma mod_x1 : (2 : Polynomial ℤ) * R1Z = poly9 vec_x1 := by
  rw [poly9_expand]
  unfold R1Z vec_x1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma mod_x2 : (2 : Polynomial ℤ) * R2Z = poly9 vec_x2 := by
  rw [poly9_expand]
  unfold R2Z vec_x2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma mod_x3 : (2 : Polynomial ℤ) * R3Z = poly9 vec_x3 := by
  rw [poly9_expand]
  unfold R3Z vec_x3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma mod_x1sq : R1Z ^ 2 = q_x1sq * h9Z + poly9 vec_x1sq := by
  rw [poly9_expand]
  unfold R1Z q_x1sq h9Z vec_x1sq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma mod_x1x2 : R1Z * R2Z = q_x1x2 * h9Z + poly9 vec_x1x2 := by
  rw [poly9_expand]
  unfold R1Z R2Z q_x1x2 h9Z vec_x1x2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma mod_x1x3 : R1Z * R3Z = q_x1x3 * h9Z + poly9 vec_x1x3 := by
  rw [poly9_expand]
  unfold R1Z R3Z q_x1x3 h9Z vec_x1x3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma mod_x1x4 : (2 : Polynomial ℤ) * R1Z * X = (2 : Polynomial ℤ) * h9Z + poly9 vec_x1x4 := by
  rw [poly9_expand]
  unfold R1Z h9Z vec_x1x4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma mod_x2sq : R2Z ^ 2 = q_x2sq * h9Z + poly9 vec_x2sq := by
  rw [poly9_expand]
  unfold R2Z q_x2sq h9Z vec_x2sq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma mod_x2x3 : R2Z * R3Z = q_x2x3 * h9Z + poly9 vec_x2x3 := by
  rw [poly9_expand]
  unfold R2Z R3Z q_x2x3 h9Z vec_x2x3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma mod_x2x4 : (2 : Polynomial ℤ) * R2Z * X = poly9 vec_x2x4 := by
  rw [poly9_expand]
  unfold R2Z vec_x2x4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma mod_x3sq : R3Z ^ 2 = q_x3sq * h9Z + poly9 vec_x3sq := by
  rw [poly9_expand]
  unfold R3Z q_x3sq h9Z vec_x3sq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma mod_x3x4 : (2 : Polynomial ℤ) * R3Z * X = poly9 vec_x3x4 := by
  rw [poly9_expand]
  unfold R3Z vec_x3x4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

end PolynomialCertificates

section GeometryAndSetTheory

private noncomputable def h9C : Polynomial ℂ := h9Z.map (Int.castRingHom ℂ)
private noncomputable def R1C : Polynomial ℂ := R1Z.map (Int.castRingHom ℂ)
private noncomputable def R2C : Polynomial ℂ := R2Z.map (Int.castRingHom ℂ)
private noncomputable def R3C : Polynomial ℂ := R3Z.map (Int.castRingHom ℂ)
private noncomputable def A4C : Polynomial ℂ := A4Z.map (Int.castRingHom ℂ)
private noncomputable def B4C : Polynomial ℂ := B4Z.map (Int.castRingHom ℂ)

private lemma h9C_monic : h9C.Monic :=
  h9Z_monic.map (Int.castRingHom ℂ)

private lemma h9C_natDegree : h9C.natDegree = 9 := by
  rw [h9C, h9Z_monic.natDegree_map]
  exact h9Z_natDegree

private lemma h9C_separable : h9C.Separable := by
  have hmap := congrArg (Polynomial.map (Int.castRingHom ℂ)) h9Z_bezout
  simp only [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
    Polynomial.map_ofNat] at hmap
  have hmap' : sHZ.map (Int.castRingHom ℂ) * h9C +
      tHZ.map (Int.castRingHom ℂ) * derivative h9C = (437027416 : Polynomial ℂ) := by
    simpa [h9C] using hmap
  refine ⟨Polynomial.C ((437027416 : ℂ)⁻¹) * sHZ.map (Int.castRingHom ℂ),
    Polynomial.C ((437027416 : ℂ)⁻¹) * tHZ.map (Int.castRingHom ℂ), ?_⟩
  have h1 :
      Polynomial.C ((437027416 : ℂ)⁻¹) * sHZ.map (Int.castRingHom ℂ) * h9C +
        Polynomial.C ((437027416 : ℂ)⁻¹) * tHZ.map (Int.castRingHom ℂ) * derivative h9C =
        Polynomial.C ((437027416 : ℂ)⁻¹) *
          (sHZ.map (Int.castRingHom ℂ) * h9C + tHZ.map (Int.castRingHom ℂ) * derivative h9C) := by
    ring
  rw [h1, hmap', ← Polynomial.C_ofNat, ← Polynomial.C_mul]
  have hinv : (437027416 : ℂ)⁻¹ * 437027416 = 1 := by norm_num
  rw [hinv, map_one]

private lemma h9C_roots_card : h9C.roots.toFinset.card = 9 := by
  have hsplits : h9C.Splits := IsAlgClosed.splits h9C
  have hcard : h9C.roots.card = h9C.natDegree := hsplits.natDegree_eq_card_roots.symm
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots h9C_separable),
    hcard, h9C_natDegree]

private noncomputable def F1 : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) + MvPolynomial.X 1 * (MvPolynomial.X 3 - 1)

private noncomputable def F2 : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 1 * (MvPolynomial.X 1 - 1) + MvPolynomial.X 2 * (MvPolynomial.X 3 + 1)

private noncomputable def F3 : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 2 * (MvPolynomial.X 2 - 1) + MvPolynomial.X 0 * MvPolynomial.X 3

private noncomputable def F4 : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2

private noncomputable def S₀ : Finset (MvPolynomial (Fin 4) ℂ) := {F1, F2, F3, F4}

private lemma totalDegree_X_le {n : ℕ} (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) ℂ).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_X i).le

private lemma totalDegree_F1 : F1.totalDegree ≤ 2 := by
  unfold F1
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ).totalDegree ≤ 1 := totalDegree_X_le 0
    have h2 : ((MvPolynomial.X 0 - 1 : MvPolynomial (Fin 4) ℂ)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le h1 (by simp))
    omega
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ).totalDegree ≤ 1 := totalDegree_X_le 1
    have h2 : ((MvPolynomial.X 3 - 1 : MvPolynomial (Fin 4) ℂ)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (totalDegree_X_le 3) (by simp))
    omega

private lemma totalDegree_F2 : F2.totalDegree ≤ 2 := by
  unfold F2
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ).totalDegree ≤ 1 := totalDegree_X_le 1
    have h2 : ((MvPolynomial.X 1 - 1 : MvPolynomial (Fin 4) ℂ)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le h1 (by simp))
    omega
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℂ).totalDegree ≤ 1 := totalDegree_X_le 2
    have h2 : ((MvPolynomial.X 3 + 1 : MvPolynomial (Fin 4) ℂ)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le 3) (by simp))
    omega

private lemma totalDegree_F3 : F3.totalDegree ≤ 2 := by
  unfold F3
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℂ).totalDegree ≤ 1 := totalDegree_X_le 2
    have h2 : ((MvPolynomial.X 2 - 1 : MvPolynomial (Fin 4) ℂ)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le h1 (by simp))
    omega
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_X_le (n := 4) 0
    have h2 := totalDegree_X_le (n := 4) 3
    omega

private lemma totalDegree_F4 : F4.totalDegree ≤ 2 := by
  unfold F4
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_X_le (n := 4) 0
    have h2 := totalDegree_X_le (n := 4) 1
    omega
  · exact (totalDegree_X_le (n := 4) 2).trans (by decide)

private lemma S₀_deg_le : ∀ f ∈ S₀, f.totalDegree ≤ 2 := by
  intro f hf
  simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact totalDegree_F1
  · exact totalDegree_F2
  · exact totalDegree_F3
  · exact totalDegree_F4

private def V₀ : Set (Fin 4 → ℂ) :=
  zeroLocus (S₀ : Set (MvPolynomial (Fin 4) ℂ))

private def L₀ : Set (Fin 4 → ℂ) :=
  {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0}

private noncomputable def rPt (t : ℂ) : Fin 4 → ℂ :=
  ![R1C.eval t / 2, R2C.eval t / 2, R3C.eval t / 2, t]

private noncomputable def pA : Fin 4 → ℂ := ![1, 0, 0, 0]
private noncomputable def pB : Fin 4 → ℂ := ![0, 1, 0, 1]

private def P₀ : Set (Fin 4 → ℂ) :=
  {pA, pB} ∪ {x | ∃ t : ℂ, h9C.eval t = 0 ∧ x = rPt t}

private lemma eval_polyZ_map (p : Polynomial ℤ) (t : ℂ) :
    (p.map (Int.castRingHom ℂ)).eval t = Polynomial.eval₂ (Int.castRingHom ℂ) t p := by
  rw [Polynomial.eval_map]

private lemma eval_h9_lift {p q : Polynomial ℤ} (h : p = q) (t : ℂ) :
    (p.map (Int.castRingHom ℂ)).eval t = (q.map (Int.castRingHom ℂ)).eval t := by
  rw [h]

private lemma P₀_finite : P₀.Finite := by
  have h1 : ({pA, pB} : Set (Fin 4 → ℂ)).Finite := Set.toFinite _
  have h2 : {x | ∃ t : ℂ, h9C.eval t = 0 ∧ x = rPt t} ⊆
      rPt '' (h9C.roots.toFinset : Set ℂ) := by
    rintro x ⟨t, ht, rfl⟩
    refine ⟨t, ?_, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h9C_monic.ne_zero]
    exact ht
  exact h1.union ((h9C.roots.toFinset.finite_toSet.image rPt).subset h2)

private lemma P₀_disjoint_L₀ : ∀ x ∈ P₀, x ∉ L₀ := by
  intro x hx hxL
  rcases hx with (rfl | rfl) | ⟨t, ht, rfl⟩
  · have : (1 : ℂ) = 0 := hxL.1
    norm_num at this
  · have : (1 : ℂ) = 0 := hxL.2.1
    norm_num at this
  · have hr1 : R1C.eval t = 0 := by
      have h0 := hxL.1
      change R1C.eval t / 2 = 0 at h0
      linear_combination 2 * h0
    have hr2 : R2C.eval t = 0 := by
      have h1 := hxL.2.1
      change R2C.eval t / 2 = 0 at h1
      linear_combination 2 * h1
    have hrel := eval_h9_lift R2Z_rel t
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_ofNat] at hrel
    change R2C.eval t - (R1C.eval t * (t + 1) + 2) = -h9C.eval t at hrel
    rw [hr1, hr2, ht] at hrel
    norm_num at hrel

private lemma eval_F1 (x : Fin 4 → ℂ) :
    MvPolynomial.eval x F1 = x 0 * (x 0 - 1) + x 1 * (x 3 - 1) := by
  simp [F1]

private lemma eval_F2 (x : Fin 4 → ℂ) :
    MvPolynomial.eval x F2 = x 1 * (x 1 - 1) + x 2 * (x 3 + 1) := by
  simp [F2]

private lemma eval_F3 (x : Fin 4 → ℂ) :
    MvPolynomial.eval x F3 = x 2 * (x 2 - 1) + x 0 * x 3 := by
  simp [F3]

private lemma eval_F4 (x : Fin 4 → ℂ) :
    MvPolynomial.eval x F4 = x 0 * x 1 + x 2 := by
  simp [F4]

private lemma V₀_eq_L₀_union_P₀ : V₀ = L₀ ∪ P₀ := by
  ext x
  simp only [V₀, zeroLocus, S₀, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, eval_F1, eval_F2, eval_F3, eval_F4, Set.mem_union]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hx0 : x 0 = 0
    · by_cases hx1 : x 1 = 0
      · have hx2 : x 2 = 0 := by rw [hx0, zero_mul, zero_add] at h4; exact h4
        exact Or.inl ⟨hx0, hx1, hx2⟩
      · have hx2 : x 2 = 0 := by rw [hx0, zero_mul, zero_add] at h4; exact h4
        have hx1_1 : x 1 = 1 := by
          rw [hx2, zero_mul, add_zero, mul_eq_zero] at h2
          exact sub_eq_zero.mp (h2.resolve_left hx1)
        have hx3_1 : x 3 = 1 := by
          rw [hx0, hx1_1] at h1
          linear_combination h1
        refine Or.inr (Or.inl (Or.inr ?_))
        ext i; fin_cases i <;> simp [pB, hx0, hx1_1, hx2, hx3_1]
    · by_cases hx1 : x 1 = 0
      · have hx2 : x 2 = 0 := by rw [hx1, mul_zero, zero_add] at h4; exact h4
        have hx0_1 : x 0 = 1 := by
          rw [hx1, zero_mul, add_zero, mul_eq_zero] at h1
          exact sub_eq_zero.mp (h1.resolve_left hx0)
        have hx3_0 : x 3 = 0 := by
          rw [hx2, hx0_1] at h3
          linear_combination h3
        refine Or.inr (Or.inl (Or.inl ?_))
        ext i; fin_cases i <;> simp [pA, hx0_1, hx1, hx2, hx3_0]
      · refine Or.inr (Or.inr ⟨x 3, ?_⟩)
        have hx2_eq : x 2 = -(x 0 * x 1) := by linear_combination h4
        have hf2 : x 1 = x 0 * (x 3 + 1) + 1 := by
          have hf2' : x 1 * (x 1 - 1 - x 0 * (x 3 + 1)) = 0 := by
            linear_combination h2 - (x 3 + 1) * hx2_eq
          exact sub_eq_zero.mp ((mul_eq_zero.mp hf2').resolve_left hx1) |> fun h => by
            linear_combination h
        have heq1 : x 0 ^ 2 + (x 3 ^ 2 - 2) * x 0 + (x 3 - 1) = 0 := by
          linear_combination h1 - (x 3 - 1) * hf2
        have heq3 : x 0 * x 1 ^ 2 + x 1 + x 3 = 0 := by
          have h3' : x 0 * (x 0 * x 1 ^ 2 + x 1 + x 3) = 0 := by
            linear_combination h3 - (x 2 - x 0 * x 1 - 1) * hx2_eq
          exact (mul_eq_zero.mp h3').resolve_left hx0
        have heq3' : x 0 ^ 3 * (x 3 ^ 2 + 2 * x 3 + 1) + x 0 ^ 2 * (2 * x 3 + 2) +
            x 0 * (x 3 + 2) + (x 3 + 1) = 0 := by
          rw [hf2] at heq3
          linear_combination heq3
        have hlin : A4C.eval (x 3) * x 0 + B4C.eval (x 3) = 0 := by
          have hA : A4C.eval (x 3) =
              x 3 ^ 6 + 2 * x 3 ^ 5 - 3 * x 3 ^ 4 - 11 * x 3 ^ 3 - 3 * x 3 ^ 2 +
                14 * x 3 + 11 := by
            simp [A4C, A4Z]
          have hB : B4C.eval (x 3) =
              x 3 ^ 5 + x 3 ^ 4 - 3 * x 3 ^ 3 - 5 * x 3 ^ 2 + 3 * x 3 + 5 := by
            simp [B4C, B4Z]
          rw [hA, hB]
          linear_combination heq3' -
            (x 0 * (x 3 ^ 2 + 2 * x 3 + 1) -
              (x 3 ^ 4 + 2 * x 3 ^ 3 - x 3 ^ 2 - 6 * x 3 - 4)) * heq1
        have hh9 : h9C.eval (x 3) = 0 := by
          have hres := eval_h9_lift elim_resZ (x 3)
          simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
            Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_X,
            Polynomial.map_ofNat, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_X,
            Polynomial.eval_ofNat] at hres
          change B4C.eval (x 3) ^ 2 - (x 3 ^ 2 - 2) * A4C.eval (x 3) * B4C.eval (x 3) +
              (x 3 - 1) * A4C.eval (x 3) ^ 2 = -h9C.eval (x 3) at hres
          linear_combination hres - A4C.eval (x 3) ^ 2 * heq1 +
            (A4C.eval (x 3) * x 0 + (x 3 ^ 2 - 2) * A4C.eval (x 3) - B4C.eval (x 3)) * hlin
        have hA_ne : A4C.eval (x 3) ≠ 0 := by
          intro hA0
          have hB0 : B4C.eval (x 3) = 0 := by
            rw [hA0, zero_mul, zero_add] at hlin
            exact hlin
          have hbez := eval_h9_lift A4Z_B4Z_bezout (x 3)
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] at hbez
          change (sAZ.map (Int.castRingHom ℂ)).eval (x 3) * A4C.eval (x 3) +
              (tAZ.map (Int.castRingHom ℂ)).eval (x 3) * B4C.eval (x 3) = 2 at hbez
          rw [hA0, hB0, mul_zero, mul_zero, add_zero] at hbez
          norm_num at hbez
        have hx0_val : x 0 = R1C.eval (x 3) / 2 := by
          have hAB := eval_h9_lift AB_rel (x 3)
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] at hAB
          change A4C.eval (x 3) * R1C.eval (x 3) + 2 * B4C.eval (x 3) =
              (q_ABZ.map (Int.castRingHom ℂ)).eval (x 3) * h9C.eval (x 3) at hAB
          rw [hh9, mul_zero] at hAB
          have hdiff : A4C.eval (x 3) * (2 * x 0 - R1C.eval (x 3)) = 0 := by
            linear_combination 2 * hlin - hAB
          have h2 : 2 * x 0 - R1C.eval (x 3) = 0 := (mul_eq_zero.mp hdiff).resolve_left hA_ne
          linear_combination h2 / 2
        have hx1_val : x 1 = R2C.eval (x 3) / 2 := by
          have hr2 := eval_h9_lift R2Z_rel (x 3)
          simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg,
            Polynomial.map_one, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_sub,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_one,
            Polynomial.eval_X, Polynomial.eval_ofNat] at hr2
          change R2C.eval (x 3) - (R1C.eval (x 3) * (x 3 + 1) + 2) = -h9C.eval (x 3) at hr2
          rw [hh9, neg_zero] at hr2
          linear_combination hf2 + (x 3 + 1) * hx0_val - hr2 / 2
        have hx2_val : x 2 = R3C.eval (x 3) / 2 := by
          have hf4_rel := eval_h9_lift F4_rel (x 3)
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] at hf4_rel
          change R1C.eval (x 3) * R2C.eval (x 3) + 2 * R3C.eval (x 3) =
              (q_F4Z.map (Int.castRingHom ℂ)).eval (x 3) * h9C.eval (x 3) at hf4_rel
          rw [hh9, mul_zero] at hf4_rel
          rw [hx0_val, hx1_val] at hx2_eq
          linear_combination hx2_eq - hf4_rel / 4
        refine ⟨hh9, ?_⟩
        ext i; fin_cases i <;> simp [rPt, hx0_val, hx1_val, hx2_val]
  · rintro (⟨hx0, hx1, hx2⟩ | ((rfl | rfl) | ⟨t, ht, rfl⟩))
    · simp [hx0, hx1, hx2]
    · simp [pA]
    · simp [pB]
    · have hf1 := eval_h9_lift F1_rel t
      have hf2 := eval_h9_lift F2_rel t
      have hf3 := eval_h9_lift F3_rel t
      have hf4 := eval_h9_lift F4_rel t
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_ofNat, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] at hf1 hf2 hf3 hf4
      change R1C.eval t * (R1C.eval t - 2) + 2 * R2C.eval t * (t - 1) =
          (q_F1Z.map (Int.castRingHom ℂ)).eval t * h9C.eval t at hf1
      change R2C.eval t * (R2C.eval t - 2) + 2 * R3C.eval t * (t + 1) =
          (q_F2Z.map (Int.castRingHom ℂ)).eval t * h9C.eval t at hf2
      change R3C.eval t * (R3C.eval t - 2) + 2 * R1C.eval t * t =
          (q_F3Z.map (Int.castRingHom ℂ)).eval t * h9C.eval t at hf3
      change R1C.eval t * R2C.eval t + 2 * R3C.eval t =
          (q_F4Z.map (Int.castRingHom ℂ)).eval t * h9C.eval t at hf4
      rw [ht, mul_zero] at hf1 hf2 hf3 hf4
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [rPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination hf1 / 4
      · simp only [rPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination hf2 / 4
      · simp only [rPt, Matrix.cons_val_zero, Matrix.cons_val]
        linear_combination hf3 / 4
      · simp only [rPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination hf4 / 4

end GeometryAndSetTheory

section ZariskiDimension

private lemma isClosed_zeroLocus {n : ℕ} (S : Set (MvPolynomial (Fin n) ℂ)) :
    @IsClosed _ (zariskiTopology n) (zeroLocus S) := by
  let _ := zariskiTopology n
  rw [← isOpen_compl_iff]
  exact ⟨S, compl_compl _⟩

private lemma isClosed_iff_zeroLocus {n : ℕ} (Z : Set (Fin n → ℂ)) :
    @IsClosed _ (zariskiTopology n) Z ↔ ∃ S : Set (MvPolynomial (Fin n) ℂ), Z = zeroLocus S := by
  let _ := zariskiTopology n
  rw [← isOpen_compl_iff]
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S, by rw [← hS, compl_compl]⟩
  · rintro ⟨S, rfl⟩
    exact ⟨S, compl_compl _⟩

private lemma isClosed_singleton {n : ℕ} (p : Fin n → ℂ) :
    @IsClosed _ (zariskiTopology n) ({p} : Set (Fin n → ℂ)) := by
  rw [isClosed_iff_zeroLocus]
  refine ⟨Set.range (fun i : Fin n => MvPolynomial.X i - MvPolynomial.C (p i)), ?_⟩
  ext x
  simp only [Set.mem_singleton_iff, zeroLocus, Set.mem_ofPred_eq, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, sub_eq_zero]
  constructor
  · rintro rfl i; rfl
  · intro h; exact funext h

private lemma isClosed_finite {n : ℕ} {F : Set (Fin n → ℂ)} (hF : F.Finite) :
    @IsClosed _ (zariskiTopology n) F := by
  rw [← hF.coe_toFinset]
  induction hF.toFinset using Finset.induction with
  | empty =>
    rw [Finset.coe_empty]
    exact @isClosed_empty _ (zariskiTopology n)
  | insert a s _ hs =>
    rw [Finset.coe_insert, Set.insert_eq, ← @isOpen_compl_iff _ _ (zariskiTopology n),
      Set.compl_union]
    exact (zariskiTopology n).isOpen_inter _ _ (isClosed_singleton a).isOpen_compl hs.isOpen_compl

private lemma isClosed_L₀ : @IsClosed _ (zariskiTopology 4) L₀ := by
  rw [isClosed_iff_zeroLocus]
  refine ⟨{MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2}, ?_⟩
  ext x
  simp [L₀, zeroLocus]

private lemma isClosed_P₀ : @IsClosed _ (zariskiTopology 4) P₀ :=
  isClosed_finite P₀_finite

private noncomputable def linePt (t : ℂ) : Fin 4 → ℂ := ![0, 0, 0, t]

private noncomputable def linePoly (f : MvPolynomial (Fin 4) ℂ) : Polynomial ℂ :=
  f.eval₂ Polynomial.C ![0, 0, 0, Polynomial.X]

private lemma eval_linePt (f : MvPolynomial (Fin 4) ℂ) (t : ℂ) :
    MvPolynomial.eval (linePt t) f = (linePoly f).eval t := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q hp hq => simp [linePoly, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval_X]
    unfold linePoly at hp ⊢
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, hp]
    congr 1
    fin_cases i <;> simp [linePt]

private lemma mem_L₀_iff (x : Fin 4 → ℂ) : x ∈ L₀ ↔ ∃ t : ℂ, x = linePt t := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨x 3, ?_⟩
    ext i; fin_cases i <;> simp [linePt, h0, h1, h2]
  · rintro ⟨t, rfl⟩
    simp [L₀, linePt]

private lemma isIrreducible_L₀ : @IsIrreducible _ (zariskiTopology 4) L₀ := by
  let _ := zariskiTopology 4
  refine ⟨⟨linePt 0, by simp [L₀, linePt]⟩, ?_⟩
  intro U₁ U₂ hU₁ hU₂ ⟨x₁, hx₁L, hx₁U⟩ ⟨x₂, hx₂L, hx₂U⟩
  rcases hU₁ with ⟨S₁, hS₁⟩
  rcases hU₂ with ⟨S₂, hS₂⟩
  rcases (mem_L₀_iff x₁).mp hx₁L with ⟨t₁, rfl⟩
  rcases (mem_L₀_iff x₂).mp hx₂L with ⟨t₂, rfl⟩
  have h1 : linePt t₁ ∉ zeroLocus S₁ := by rw [← hS₁]; exact Set.notMem_compl_iff.mpr hx₁U
  have h2 : linePt t₂ ∉ zeroLocus S₂ := by rw [← hS₂]; exact Set.notMem_compl_iff.mpr hx₂U
  simp only [zeroLocus, Set.mem_ofPred_eq, not_forall] at h1 h2
  rcases h1 with ⟨f₁, hf₁S, hf₁nz⟩
  rcases h2 with ⟨f₂, hf₂S, hf₂nz⟩
  have hp1 : linePoly f₁ ≠ 0 := fun h => hf₁nz (by rw [eval_linePt, h, Polynomial.eval_zero])
  have hp2 : linePoly f₂ ≠ 0 := fun h => hf₂nz (by rw [eval_linePt, h, Polynomial.eval_zero])
  have hmul : linePoly f₁ * linePoly f₂ ≠ 0 := mul_ne_zero hp1 hp2
  have hfin : ((linePoly f₁ * linePoly f₂).roots.toFinset : Set ℂ).Finite :=
    Finset.finite_toSet _
  have huniv : (Set.univ : Set ℂ).Infinite := Set.infinite_univ
  rcases (huniv.sdiff hfin).nonempty with ⟨t, _, ht⟩
  have hnt : (linePoly f₁).eval t ≠ 0 ∧ (linePoly f₂).eval t ≠ 0 := by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmul, Polynomial.IsRoot,
      Polynomial.eval_mul, mul_eq_zero, not_or] at ht
    exact ht
  refine ⟨linePt t, by simp [L₀, linePt], ?_, ?_⟩
  · by_contra hc
    have hzc : linePt t ∈ zeroLocus S₁ := by rw [← hS₁]; exact hc
    exact hnt.1 (by rw [← eval_linePt]; exact hzc f₁ hf₁S)
  · by_contra hc
    have hzc : linePt t ∈ zeroLocus S₂ := by rw [← hS₂]; exact hc
    exact hnt.2 (by rw [← eval_linePt]; exact hzc f₂ hf₂S)

private lemma irredClosed_closed_split {n : ℕ} {C Z₁ Z₂ : Set (Fin n → ℂ)}
    (hCi : @IsIrreducible _ (zariskiTopology n) C)
    (hZ₁ : @IsClosed _ (zariskiTopology n) Z₁) (hZ₂ : @IsClosed _ (zariskiTopology n) Z₂)
    (hsub : C ⊆ Z₁ ∪ Z₂) : C ⊆ Z₁ ∨ C ⊆ Z₂ := by
  let _ := zariskiTopology n
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  rw [Set.not_subset] at h1 h2
  rcases h1 with ⟨x₁, hx₁C, hx₁Z⟩
  rcases h2 with ⟨x₂, hx₂C, hx₂Z⟩
  have hU := hCi.isPreirreducible Z₁ᶜ Z₂ᶜ hZ₁.isOpen_compl hZ₂.isOpen_compl
    ⟨x₁, hx₁C, hx₁Z⟩ ⟨x₂, hx₂C, hx₂Z⟩
  rcases hU with ⟨z, hzC, hz1, hz2⟩
  rcases hsub hzC with hz | hz
  · exact hz1 hz
  · exact hz2 hz

private lemma irredClosed_finite_eq_singleton {n : ℕ} {F C : Set (Fin n → ℂ)}
    (hF : F.Finite) (hCF : C ⊆ F) (hCi : @IsIrreducible _ (zariskiTopology n) C) :
    ∃ p ∈ F, C = {p} := by
  rcases @IsIrreducible.nonempty _ (zariskiTopology n) _ hCi with ⟨p, hp⟩
  refine ⟨p, hCF hp, Set.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => ?_⟩⟩
  by_contra hne
  have hsub : C ⊆ ({p} : Set (Fin n → ℂ)) ∪ (C \ {p}) := by
    intro z hz
    by_cases hzp : z = p
    · exact Or.inl hzp
    · exact Or.inr ⟨hz, hzp⟩
  have hfinC : C.Finite := hF.subset hCF
  have hsplit := irredClosed_closed_split hCi (isClosed_singleton p)
    (isClosed_finite (hfinC.subset Set.sdiff_subset)) hsub
  rcases hsplit with hL | hR
  · exact hne (hL hq)
  · exact (hR hp).2 rfl

private lemma irredClosed_L₀_eq {C : Set (Fin 4 → ℂ)} (hC : C ⊆ L₀)
    (hCc : @IsClosed _ (zariskiTopology 4) C)
    (hCi : @IsIrreducible _ (zariskiTopology 4) C) :
    C = L₀ ∨ ∃ p ∈ L₀, C = {p} := by
  by_cases hEq : C = L₀
  · exact Or.inl hEq
  · right
    have hne : ∃ t₀, linePt t₀ ∉ C := by
      by_contra h
      push Not at h
      apply hEq
      refine Set.Subset.antisymm hC fun x hx => ?_
      rcases (mem_L₀_iff x).mp hx with ⟨t, rfl⟩
      exact h t
    rcases hne with ⟨t₀, ht₀⟩
    rw [isClosed_iff_zeroLocus] at hCc
    rcases hCc with ⟨T, rfl⟩
    simp only [zeroLocus, Set.mem_ofPred_eq, not_forall] at ht₀
    rcases ht₀ with ⟨f, hfT, hfnz⟩
    have hp : linePoly f ≠ 0 := fun h => hfnz (by rw [eval_linePt, h, Polynomial.eval_zero])
    have hfin : zeroLocus T ⊆ linePt '' ((linePoly f).roots.toFinset : Set ℂ) := by
      intro x hx
      rcases (mem_L₀_iff x).mp (hC hx) with ⟨t, rfl⟩
      refine ⟨t, ?_, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot,
        ← eval_linePt]
      exact hx f hfT
    rcases irredClosed_finite_eq_singleton ((linePoly f).roots.toFinset.finite_toSet.image linePt)
      hfin hCi with ⟨p, _, hpC⟩
    rw [hpC] at hC
    exact ⟨p, hC rfl, hpC⟩

private lemma closedDim_singleton_eq_zero {n : ℕ} (p : Fin n → ℂ) :
    closedDim ({p} : Set (Fin n → ℂ)) = 0 := by
  unfold closedDim
  have : Nonempty (IrredClosed ({p} : Set (Fin n → ℂ))) :=
    ⟨⟨{p}, Set.Subset.rfl, isClosed_singleton p, @isIrreducible_singleton _ (zariskiTopology n) _⟩⟩
  rw [Order.krullDim_eq_iSup_length]
  apply le_antisymm
  · change ((⨆ c : LTSeries (IrredClosed ({p} : Set (Fin n → ℂ))), (c.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) ≤
      ((0 : ℕ∞) : WithBot ℕ∞)
    rw [WithBot.coe_le_coe]
    refine iSup_le fun c => ?_
    by_contra hlt
    have h1 : 1 ≤ c.length := by
      have : ¬ c.length ≤ 0 := fun h => hlt (by exact_mod_cast h)
      omega
    have hstep := c.step ⟨0, by omega⟩
    have ha : c 0 = c ⟨1, by omega⟩ := by
      have hsub0 := irredClosed_finite_eq_singleton (Set.finite_singleton p)
        (c 0).2.1 (c 0).2.2.2
      have hsub1 := irredClosed_finite_eq_singleton (Set.finite_singleton p)
        (c ⟨1, by omega⟩).2.1 (c ⟨1, by omega⟩).2.2.2
      rcases hsub0 with ⟨a0, ha0, h0⟩
      rcases hsub1 with ⟨a1, ha1, h1'⟩
      rw [Set.mem_singleton_iff] at ha0 ha1
      apply Subtype.ext
      rw [h0, h1', ha0, ha1]
    exact ne_of_lt hstep ha
  · exact WithBot.coe_le_coe.mpr bot_le

private lemma closedDim_L₀_le_one : closedDim L₀ ≤ 1 := by
  unfold closedDim
  have : Nonempty (IrredClosed L₀) :=
    ⟨⟨L₀, Set.Subset.rfl, isClosed_L₀, isIrreducible_L₀⟩⟩
  rw [Order.krullDim_eq_iSup_length]
  change ((⨆ c : LTSeries (IrredClosed L₀), (c.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) ≤
    ((1 : ℕ∞) : WithBot ℕ∞)
  rw [WithBot.coe_le_coe]
  refine iSup_le fun c => ?_
  by_contra hlt
  have h2 : 2 ≤ c.length := by
    have : ¬ c.length ≤ 1 := fun h => hlt (by exact_mod_cast h)
    omega
  have h01 : c 0 < c ⟨1, by omega⟩ := c.step ⟨0, by omega⟩
  have h12 : c ⟨1, by omega⟩ < c ⟨2, by omega⟩ := c.step ⟨1, by omega⟩
  have h0_ne : (c 0).1 ≠ L₀ := by
    intro h
    have hc1 : (c ⟨1, by omega⟩).1 ⊆ L₀ := (c ⟨1, by omega⟩).2.1
    have hsub : (c ⟨1, by omega⟩).1 ⊆ (c 0).1 := by
      intro z hz
      have hzL : z ∈ L₀ := hc1 hz
      rwa [h]
    exact ne_of_lt h01 (Subtype.ext (Set.Subset.antisymm h01.le hsub))
  have h1_ne : (c ⟨1, by omega⟩).1 ≠ L₀ := by
    intro h
    have hc2 : (c ⟨2, by omega⟩).1 ⊆ L₀ := (c ⟨2, by omega⟩).2.1
    have hsub : (c ⟨2, by omega⟩).1 ⊆ (c ⟨1, by omega⟩).1 := by
      intro z hz
      have hzL : z ∈ L₀ := hc2 hz
      rwa [h]
    exact ne_of_lt h12 (Subtype.ext (Set.Subset.antisymm h12.le hsub))
  rcases irredClosed_L₀_eq (c 0).2.1 (c 0).2.2.1 (c 0).2.2.2 with h | ⟨p0, _, hp0⟩
  · exact h0_ne h
  · rcases irredClosed_L₀_eq (c ⟨1, by omega⟩).2.1 (c ⟨1, by omega⟩).2.2.1
        (c ⟨1, by omega⟩).2.2.2 with h | ⟨p1, _, hp1⟩
    · exact h1_ne h
    · have hsub : ({p0} : Set (Fin 4 → ℂ)) ⊆ {p1} := by
        rw [← hp0, ← hp1]
        exact h01.le
      have hp_eq : p0 = p1 := hsub rfl
      exact ne_of_lt h01 (Subtype.ext (by rw [hp0, hp1, hp_eq]))

private lemma one_le_closedDim_of_L₀_sub {V : Set (Fin 4 → ℂ)} (hLV : L₀ ⊆ V) :
    1 ≤ closedDim V := by
  unfold closedDim
  have hpt : (linePt 0 : Fin 4 → ℂ) ∈ V := hLV (by simp [L₀, linePt])
  let c₀ : IrredClosed V :=
    ⟨{linePt 0}, Set.singleton_subset_iff.mpr hpt, isClosed_singleton _,
      @isIrreducible_singleton _ (zariskiTopology 4) _⟩
  let c₁ : IrredClosed V := ⟨L₀, hLV, isClosed_L₀, isIrreducible_L₀⟩
  have : Nonempty (IrredClosed V) := ⟨c₁⟩
  have hlt : c₀ < c₁ := by
    refine lt_of_le_of_ne (Set.singleton_subset_iff.mpr (by simp [c₁, L₀, linePt])) ?_
    intro heq
    have hmem : linePt 1 ∈ c₀.1 := by
      have h1L : linePt 1 ∈ c₁.1 := by simp [c₁, L₀, linePt]
      rwa [heq]
    have h01 : linePt 1 = linePt 0 := hmem
    have : (1 : ℂ) = 0 := congrFun h01 3
    norm_num at this
  let hseries : LTSeries (IrredClosed V) :=
    ⟨1, ![c₀, c₁], fun i => by fin_cases i; exact hlt⟩
  rw [Order.krullDim_eq_iSup_length]
  change ((1 : ℕ∞) : WithBot ℕ∞) ≤ ((⨆ c : LTSeries (IrredClosed V), (c.length : ℕ∞) : ℕ∞) : WithBot ℕ∞)
  rw [WithBot.coe_le_coe]
  exact le_iSup (fun c : LTSeries (IrredClosed V) => (c.length : ℕ∞)) hseries

private lemma closedDim_L₀_eq_one : closedDim L₀ = 1 :=
  le_antisymm closedDim_L₀_le_one (one_le_closedDim_of_L₀_sub Set.Subset.rfl)

private lemma irredClosed_V₀_dichotomy {C : Set (Fin 4 → ℂ)} (hCV : C ⊆ V₀)
    (hCi : @IsIrreducible _ (zariskiTopology 4) C) :
    C ⊆ L₀ ∨ C ⊆ P₀ := by
  rw [V₀_eq_L₀_union_P₀] at hCV
  exact irredClosed_closed_split hCi isClosed_L₀ isClosed_P₀ hCV

private lemma isIrredComponent_V₀_iff {C : Set (Fin 4 → ℂ)} :
    IsIrredComponent V₀ C ↔ C = L₀ ∨ ∃ p ∈ P₀, C = {p} := by
  constructor
  · rintro ⟨hC, hmax⟩
    have hV : C ⊆ V₀ := hC.1
    rcases irredClosed_V₀_dichotomy hV hC.2.2 with hCL | hCP
    · left
      have h_le : (⟨C, hC⟩ : IrredClosed V₀) ≤
          ⟨L₀, by rw [V₀_eq_L₀_union_P₀]; exact Set.subset_union_left,
          isClosed_L₀, isIrreducible_L₀⟩ := hCL
      exact congrArg Subtype.val (le_antisymm h_le (hmax h_le))
    · right
      exact irredClosed_finite_eq_singleton P₀_finite hCP hC.2.2
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · refine ⟨⟨by rw [V₀_eq_L₀_union_P₀]; exact Set.subset_union_left,
        isClosed_L₀, isIrreducible_L₀⟩, ?_⟩
      intro D hLD
      rcases irredClosed_V₀_dichotomy D.2.1 D.2.2.2 with hDL | hDP
      · exact hDL
      · exfalso
        have h0L : linePt 0 ∈ L₀ := by simp [L₀, linePt]
        exact P₀_disjoint_L₀ (linePt 0) (hDP (hLD h0L)) h0L
    · refine ⟨⟨by rw [V₀_eq_L₀_union_P₀]; exact Set.singleton_subset_iff.mpr (Or.inr hp),
        isClosed_singleton p, @isIrreducible_singleton _ (zariskiTopology 4) _⟩, ?_⟩
      intro D hpD
      rcases irredClosed_V₀_dichotomy D.2.1 D.2.2.2 with hDL | hDP
      · exfalso
        exact P₀_disjoint_L₀ p hp (hDL (hpD rfl))
      · rcases irredClosed_finite_eq_singleton P₀_finite hDP D.2.2.2 with ⟨q, _, hDq⟩
        have hpq : p = q := by
          have hmem : p ∈ D.1 := hpD rfl
          rwa [hDq, Set.mem_singleton_iff] at hmem
        change D.1 ⊆ {p}
        rw [hDq, hpq]

private lemma closedDim_V₀_eq_one : closedDim V₀ = 1 := by
  apply le_antisymm
  · unfold closedDim
    have : Nonempty (IrredClosed V₀) :=
      ⟨⟨L₀, by rw [V₀_eq_L₀_union_P₀]; exact Set.subset_union_left,
        isClosed_L₀, isIrreducible_L₀⟩⟩
    rw [Order.krullDim_eq_iSup_length]
    change ((⨆ c : LTSeries (IrredClosed V₀), (c.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) ≤
      ((1 : ℕ∞) : WithBot ℕ∞)
    rw [WithBot.coe_le_coe]
    refine iSup_le fun c => ?_
    by_contra hlt
    have h2 : 2 ≤ c.length := by
      have : ¬ c.length ≤ 1 := fun h => hlt (by exact_mod_cast h)
      omega
    let ctop := c ⟨c.length, Nat.lt_succ_self _⟩
    rcases irredClosed_V₀_dichotomy ctop.2.1 ctop.2.2.2 with hCL | hCP
    · have h0top : (c 0).1 ⊆ ctop.1 := c.strictMono.monotone (Fin.zero_le _)
      have h1top : (c ⟨1, by omega⟩).1 ⊆ ctop.1 :=
        c.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
      have h2top : (c ⟨2, by omega⟩).1 ⊆ ctop.1 :=
        c.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
      have hc0 : (c 0).1 ⊆ L₀ := h0top.trans hCL
      have hc1 : (c ⟨1, by omega⟩).1 ⊆ L₀ := h1top.trans hCL
      have hc2 : (c ⟨2, by omega⟩).1 ⊆ L₀ := h2top.trans hCL
      have h01 : c 0 < c ⟨1, by omega⟩ := c.step ⟨0, by omega⟩
      have h12 : c ⟨1, by omega⟩ < c ⟨2, by omega⟩ := c.step ⟨1, by omega⟩
      have h0_ne : (c 0).1 ≠ L₀ := by
        intro h
        have hsub : (c ⟨1, by omega⟩).1 ⊆ (c 0).1 := by
          intro z hz
          have hzL : z ∈ L₀ := hc1 hz
          rwa [h]
        exact ne_of_lt h01 (Subtype.ext (Set.Subset.antisymm h01.le hsub))
      have h1_ne : (c ⟨1, by omega⟩).1 ≠ L₀ := by
        intro h
        have hsub : (c ⟨2, by omega⟩).1 ⊆ (c ⟨1, by omega⟩).1 := by
          intro z hz
          have hzL : z ∈ L₀ := hc2 hz
          rwa [h]
        exact ne_of_lt h12 (Subtype.ext (Set.Subset.antisymm h12.le hsub))
      rcases irredClosed_L₀_eq hc0 (c 0).2.2.1 (c 0).2.2.2 with h | ⟨p0, _, hp0⟩
      · exact h0_ne h
      · rcases irredClosed_L₀_eq hc1 (c ⟨1, by omega⟩).2.2.1
            (c ⟨1, by omega⟩).2.2.2 with h | ⟨p1, _, hp1⟩
        · exact h1_ne h
        · have hsub : ({p0} : Set (Fin 4 → ℂ)) ⊆ {p1} := by
            rw [← hp0, ← hp1]
            exact h01.le
          exact ne_of_lt h01 (Subtype.ext (by rw [hp0, hp1, hsub rfl]))
    · rcases irredClosed_finite_eq_singleton P₀_finite hCP ctop.2.2.2 with ⟨q, _, hq⟩
      have h0top : (c 0).1 ⊆ ctop.1 := c.strictMono.monotone (Fin.zero_le _)
      have hc0 : (c 0).1 ⊆ {q} := fun z hz => by
        have hztop : z ∈ ctop.1 := h0top hz
        rwa [hq] at hztop
      rcases @IsIrreducible.nonempty _ (zariskiTopology 4) _ (c 0).2.2.2 with ⟨p, hp0⟩
      have hpq : p = q := hc0 hp0
      have h0_eq : (c 0).1 = ctop.1 := by
        rw [hq]
        exact Set.Subset.antisymm hc0 (Set.singleton_subset_iff.mpr (hpq ▸ hp0))
      have h0lt : (0 : Fin (c.length + 1)) < ⟨c.length, Nat.lt_succ_self _⟩ := by
        simp only [Fin.lt_def, Fin.val_zero]
        omega
      have hlt0 : c 0 < ctop := c.strictMono h0lt
      exact ne_of_lt hlt0 (Subtype.ext h0_eq)
  · exact one_le_closedDim_of_L₀_sub (by rw [V₀_eq_L₀_union_P₀]; exact Set.subset_union_left)

private lemma not_isPureDimensional_V₀ : ¬ IsPureDimensional V₀ := by
  intro hpure
  have hL : IsIrredComponent V₀ L₀ := isIrredComponent_V₀_iff.mpr (Or.inl rfl)
  have hpA : IsIrredComponent V₀ {pA} :=
    isIrredComponent_V₀_iff.mpr (Or.inr ⟨pA, Or.inl (Or.inl rfl), rfl⟩)
  have heq := hpure L₀ {pA} hL hpA
  rw [closedDim_L₀_eq_one, closedDim_singleton_eq_zero] at heq
  norm_num at heq

private lemma lowerUnion_V₀_eq_P₀ : lowerUnion V₀ = P₀ := by
  ext x
  simp only [lowerUnion, Set.mem_sUnion, Set.mem_ofPred_eq, isIrredComponent_V₀_iff,
    closedDim_V₀_eq_one]
  constructor
  · rintro ⟨C, ⟨rfl | ⟨p, hp, rfl⟩, hdim⟩, hxC⟩
    · rw [closedDim_L₀_eq_one] at hdim
      exact absurd hdim (lt_irrefl _)
    · rw [Set.mem_singleton_iff.mp hxC]
      exact hp
  · intro hx
    refine ⟨{x}, ⟨Or.inr ⟨x, hx, rfl⟩, ?_⟩, rfl⟩
    rw [closedDim_singleton_eq_zero]
    exact zero_lt_one

private lemma lowerMaxDim_V₀_eq_zero : lowerMaxDim V₀ = 0 := by
  unfold lowerMaxDim
  have hset :
      {closedDim C | (C : Set (Fin 4 → ℂ)) (_ : IsIrredComponent V₀ C ∧ closedDim C < closedDim V₀)} =
        {0} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isIrredComponent_V₀_iff,
      closedDim_V₀_eq_one]
    constructor
    · rintro ⟨C, ⟨rfl | ⟨p, _, rfl⟩, hdim⟩, rfl⟩
      · rw [closedDim_L₀_eq_one] at hdim
        exact absurd hdim (lt_irrefl _)
      · exact closedDim_singleton_eq_zero p
    · rintro rfl
      refine ⟨{pA}, ⟨Or.inr ⟨pA, Or.inl (Or.inl rfl), rfl⟩, ?_⟩, closedDim_singleton_eq_zero pA⟩
      rw [closedDim_singleton_eq_zero]
      exact zero_lt_one
  rw [hset, csSup_singleton]

end ZariskiDimension

section DegreeTwoVanishing

private def deg2Idx : Fin 15 → (Fin 4 →₀ ℕ)
  | 0 => 0
  | 1 => Finsupp.single 3 1
  | 2 => Finsupp.single 3 2
  | 3 => Finsupp.single 0 1
  | 4 => Finsupp.single 1 1
  | 5 => Finsupp.single 2 1
  | 6 => Finsupp.single 0 2
  | 7 => Finsupp.single 0 1 + Finsupp.single 1 1
  | 8 => Finsupp.single 0 1 + Finsupp.single 2 1
  | 9 => Finsupp.single 0 1 + Finsupp.single 3 1
  | 10 => Finsupp.single 1 2
  | 11 => Finsupp.single 1 1 + Finsupp.single 2 1
  | 12 => Finsupp.single 1 1 + Finsupp.single 3 1
  | 13 => Finsupp.single 2 2
  | 14 => Finsupp.single 2 1 + Finsupp.single 3 1

private lemma deg2Idx_injective : Function.Injective deg2Idx := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (
    exfalso
    have := fun k => congrFun (congrArg DFunLike.coe hij) k
    have h0 := this 0
    have h1 := this 1
    have h2 := this 2
    have h3 := this 3
    simp [deg2Idx] at h0 h1 h2 h3
  )

private lemma mem_range_deg2Idx {d : Fin 4 →₀ ℕ} (hd : d.sum (fun _ k => k) ≤ 2) :
    d ∈ Finset.image deg2Idx Finset.univ := by
  have hsum : d 0 + d 1 + d 2 + d 3 ≤ 2 := by
    have hs : d.sum (fun _ k => k) = ∑ i : Fin 4, d i := Finsupp.sum_fintype _ _ (fun _ => rfl)
    rw [hs, Fin.sum_univ_four] at hd
    exact hd
  have mk_eq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) +
      Finsupp.single 2 (d 2) + Finsupp.single 3 (d 3) := by
    ext i; fin_cases i <;> simp
  rw [Finset.mem_image]
  have h0 : d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2 := by omega
  have h1 : d 1 = 0 ∨ d 1 = 1 ∨ d 1 = 2 := by omega
  have h2 : d 2 = 0 ∨ d 2 = 1 ∨ d 2 = 2 := by omega
  have h3 : d 3 = 0 ∨ d 3 = 1 ∨ d 3 = 2 := by omega
  rcases h0 with ha | ha | ha <;> rcases h1 with hb | hb | hb <;>
    rcases h2 with hc | hc | hc <;> rcases h3 with he | he | he
  all_goals
    try omega
  · exact ⟨0, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩
  · exact ⟨1, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩
  · exact ⟨2, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩
  · exact ⟨5, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩
  · exact ⟨14, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩
  · exact ⟨13, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩
  · exact ⟨4, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩
  · exact ⟨12, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩
  · exact ⟨11, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩
  · exact ⟨10, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩
  · exact ⟨3, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩
  · exact ⟨9, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩
  · exact ⟨8, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩
  · exact ⟨7, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩
  · exact ⟨6, Finset.mem_univ _, by rw [mk_eq, ha, hb, hc, he]; simp [deg2Idx]⟩

private lemma deg2_decomp (g : MvPolynomial (Fin 4) ℂ) (hg : g.totalDegree ≤ 2) :
    g = ∑ i : Fin 15, MvPolynomial.C (g.coeff (deg2Idx i)) * MvPolynomial.monomial (deg2Idx i) 1 := by
  have hsum : g = ∑ d ∈ g.support, MvPolynomial.C (g.coeff d) * MvPolynomial.monomial d 1 := by
    conv_lhs => rw [MvPolynomial.as_sum (p := g)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.C_mul_monomial, mul_one]
  have hsub : g.support ⊆ Finset.image deg2Idx Finset.univ := by
    intro d hd
    exact mem_range_deg2Idx ((MvPolynomial.le_totalDegree hd).trans hg)
  have h1 :
      ∑ d ∈ g.support, MvPolynomial.C (g.coeff d) * MvPolynomial.monomial d 1 =
        ∑ d ∈ Finset.image deg2Idx Finset.univ,
          MvPolynomial.C (g.coeff d) * MvPolynomial.monomial d 1 := by
    refine Finset.sum_subset hsub fun d _ hdn => ?_
    rw [MvPolynomial.notMem_support_iff.mp hdn, map_zero, zero_mul]
  conv_lhs => rw [hsum, h1, Finset.sum_image (fun i _ j _ hij => deg2Idx_injective hij)]

private noncomputable def subR (g : MvPolynomial (Fin 4) ℂ) : Polynomial ℂ :=
  (4 : Polynomial ℂ) * g.eval₂ Polynomial.C
    ![Polynomial.C (2⁻¹ : ℂ) * R1C, Polynomial.C (2⁻¹ : ℂ) * R2C,
      Polynomial.C (2⁻¹ : ℂ) * R3C, Polynomial.X]

private lemma subR_eq_eval (g : MvPolynomial (Fin 4) ℂ) (t : ℂ) :
    (subR g).eval t = 4 * MvPolynomial.eval (rPt t) g := by
  unfold subR
  rw [Polynomial.eval_mul, Polynomial.eval_ofNat]
  congr 1
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul,
      map_mul, MvPolynomial.eval_X, hp]
    congr 1
    fin_cases i <;> simp [rPt, div_eq_inv_mul]

private def liftC (p : Polynomial ℤ) : Polynomial ℂ :=
  p.map (Int.castRingHom ℂ)

private lemma liftC_poly9_natDegree_lt (v : Fin 9 → ℤ) : (liftC (poly9 v)).natDegree < 9 :=
  (Polynomial.natDegree_map_le).trans_lt (poly9_natDegree_lt v)

private lemma liftC_poly9_coeff (v : Fin 9 → ℤ) (k : Fin 9) :
    (liftC (poly9 v)).coeff k.1 = (v k : ℂ) := by
  unfold liftC
  rw [Polynomial.coeff_map, poly9_coeff, dif_pos k.2]
  simp

private noncomputable def remPoly (c : Fin 15 → ℂ) : Polynomial ℂ :=
  Polynomial.C (4 * c 0) + Polynomial.C (4 * c 1) * Polynomial.X +
    Polynomial.C (4 * c 2) * Polynomial.X ^ 2 +
    Polynomial.C (c 3) * liftC (poly9 vec_x1) +
    Polynomial.C (c 4) * liftC (poly9 vec_x2) +
    Polynomial.C (c 5) * liftC (poly9 vec_x3) +
    Polynomial.C (c 6) * liftC (poly9 vec_x1sq) +
    Polynomial.C (c 7) * liftC (poly9 vec_x1x2) +
    Polynomial.C (c 8) * liftC (poly9 vec_x1x3) +
    Polynomial.C (c 9) * liftC (poly9 vec_x1x4) +
    Polynomial.C (c 10) * liftC (poly9 vec_x2sq) +
    Polynomial.C (c 11) * liftC (poly9 vec_x2x3) +
    Polynomial.C (c 12) * liftC (poly9 vec_x2x4) +
    Polynomial.C (c 13) * liftC (poly9 vec_x3sq) +
    Polynomial.C (c 14) * liftC (poly9 vec_x3x4)

private noncomputable def quoPoly (c : Fin 15 → ℂ) : Polynomial ℂ :=
  Polynomial.C (c 6) * liftC q_x1sq +
    Polynomial.C (c 7) * liftC q_x1x2 +
    Polynomial.C (c 8) * liftC q_x1x3 +
    Polynomial.C (c 9) * (2 : Polynomial ℂ) +
    Polynomial.C (c 10) * liftC q_x2sq +
    Polynomial.C (c 11) * liftC q_x2x3 +
    Polynomial.C (c 13) * liftC q_x3sq

private lemma four_mul_half :
    (4 : Polynomial ℂ) * Polynomial.C (2⁻¹ : ℂ) = (2 : Polynomial ℂ) := by
  rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]
  have : (4 : ℂ) * 2⁻¹ = 2 := by norm_num
  rw [this, Polynomial.C_ofNat]

private lemma four_mul_half_sq :
    (4 : Polynomial ℂ) * (Polynomial.C (2⁻¹ : ℂ) * Polynomial.C (2⁻¹ : ℂ)) = 1 := by
  rw [← Polynomial.C_ofNat, ← Polynomial.C_mul, ← Polynomial.C_mul]
  have : (4 : ℂ) * (2⁻¹ * 2⁻¹) = 1 := by norm_num
  rw [this, map_one]

private lemma sum_fin15 {M : Type*} [AddCommMonoid M] (f : Fin 15 → M) :
    ∑ i : Fin 15, f i =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 +
        (f 12 + (f 13 + f 14))))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private lemma monomial_add_single (a b : Fin 4) :
    MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : ℂ) =
      MvPolynomial.X a * MvPolynomial.X b := by
  have h :
      MvPolynomial.monomial (Finsupp.single a 1) (1 : ℂ) *
          MvPolynomial.monomial (Finsupp.single b 1) (1 : ℂ) =
        MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) ((1 : ℂ) * 1) :=
    MvPolynomial.monomial_mul
  rw [mul_one] at h
  exact h.symm

private lemma monomial_single_two (a : Fin 4) :
    MvPolynomial.monomial (Finsupp.single a 2) (1 : ℂ) = MvPolynomial.X a * MvPolynomial.X a := by
  rw [← monomial_add_single, ← Finsupp.single_add]

private lemma eval_monomial_deg2Idx (i : Fin 15) (x : Fin 4 → ℂ) :
    MvPolynomial.eval x (MvPolynomial.monomial (deg2Idx i) (1 : ℂ)) =
      match i with
      | 0 => 1
      | 1 => x 3
      | 2 => x 3 ^ 2
      | 3 => x 0
      | 4 => x 1
      | 5 => x 2
      | 6 => x 0 ^ 2
      | 7 => x 0 * x 1
      | 8 => x 0 * x 2
      | 9 => x 0 * x 3
      | 10 => x 1 ^ 2
      | 11 => x 1 * x 2
      | 12 => x 1 * x 3
      | 13 => x 2 ^ 2
      | 14 => x 2 * x 3 := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_four, one_mul]
  fin_cases i <;> simp [deg2Idx]

private lemma subR_decomp (g : MvPolynomial (Fin 4) ℂ) (hg : g.totalDegree ≤ 2) :
    let c := fun i : Fin 15 => g.coeff (deg2Idx i)
    subR g = quoPoly c * h9C + remPoly c := by
  intro c
  let vec : Fin 4 → Polynomial ℂ :=
    ![Polynomial.C (2⁻¹ : ℂ) * R1C, Polynomial.C (2⁻¹ : ℂ) * R2C,
      Polynomial.C (2⁻¹ : ℂ) * R3C, Polynomial.X]
  have hv0 : vec 0 = Polynomial.C (2⁻¹ : ℂ) * R1C := by simp [vec]
  have hv1 : vec 1 = Polynomial.C (2⁻¹ : ℂ) * R2C := by simp [vec]
  have hv2 : vec 2 = Polynomial.C (2⁻¹ : ℂ) * R3C := by simp [vec]
  have hv3 : vec 3 = Polynomial.X := by simp [vec]
  have hdeg := deg2_decomp g hg
  have hsub_sum :
      subR g = ∑ i : Fin 15,
        Polynomial.C (c i) *
          ((4 : Polynomial ℂ) *
            (MvPolynomial.monomial (deg2Idx i) (1 : ℂ)).eval₂ Polynomial.C vec) := by
    unfold subR
    change (4 : Polynomial ℂ) * g.eval₂ Polynomial.C vec = _
    conv_lhs => rw [hdeg]
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (4 : Polynomial ℂ) * (Polynomial.C (c i) * _) = _
    ring
  rw [hsub_sum, sum_fin15]
  have hm0 : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 0) (1 : ℂ)).eval₂ Polynomial.C
      vec) = 4 := by
    simp [deg2Idx]
  have hm1 : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 1) (1 : ℂ)).eval₂ Polynomial.C
      vec) = 4 * Polynomial.X := by
    have hm : (MvPolynomial.monomial (deg2Idx 1) (1 : ℂ)) = MvPolynomial.X 3 := rfl
    rw [hm, MvPolynomial.eval₂_X, hv3]
  have hm2 : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 2) (1 : ℂ)).eval₂ Polynomial.C
      vec) = 4 * Polynomial.X ^ 2 := by
    have hm : (MvPolynomial.monomial (deg2Idx 2) (1 : ℂ)) = MvPolynomial.X 3 * MvPolynomial.X 3 :=
      monomial_single_two 3
    rw [hm, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hv3]
    ring
  have hx1 : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 3) (1 : ℂ)).eval₂ Polynomial.C
      vec) = liftC (poly9 vec_x1) := by
    have h : (2 : Polynomial ℂ) * R1C = liftC (poly9 vec_x1) := by
      simpa only [liftC, R1C, Polynomial.map_mul, Polynomial.map_ofNat] using congrArg liftC mod_x1
    have hm : (MvPolynomial.monomial (deg2Idx 3) (1 : ℂ)) = MvPolynomial.X 0 := rfl
    rw [hm, MvPolynomial.eval₂_X, hv0, ← h, ← mul_assoc, four_mul_half]
  have hx2 : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 4) (1 : ℂ)).eval₂ Polynomial.C
      vec) = liftC (poly9 vec_x2) := by
    have h : (2 : Polynomial ℂ) * R2C = liftC (poly9 vec_x2) := by
      simpa only [liftC, R2C, Polynomial.map_mul, Polynomial.map_ofNat] using congrArg liftC mod_x2
    have hm : (MvPolynomial.monomial (deg2Idx 4) (1 : ℂ)) = MvPolynomial.X 1 := rfl
    rw [hm, MvPolynomial.eval₂_X, hv1, ← h, ← mul_assoc, four_mul_half]
  have hx3 : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 5) (1 : ℂ)).eval₂ Polynomial.C
      vec) = liftC (poly9 vec_x3) := by
    have h : (2 : Polynomial ℂ) * R3C = liftC (poly9 vec_x3) := by
      simpa only [liftC, R3C, Polynomial.map_mul, Polynomial.map_ofNat] using congrArg liftC mod_x3
    have hm : (MvPolynomial.monomial (deg2Idx 5) (1 : ℂ)) = MvPolynomial.X 2 := rfl
    rw [hm, MvPolynomial.eval₂_X, hv2, ← h, ← mul_assoc, four_mul_half]
  have hx1sq : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 6) (1 : ℂ)).eval₂ Polynomial.C
      vec) = liftC q_x1sq * h9C + liftC (poly9 vec_x1sq) := by
    have h : R1C ^ 2 = liftC q_x1sq * h9C + liftC (poly9 vec_x1sq) := by
      simpa only [liftC, R1C, h9C, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
        using congrArg liftC mod_x1sq
    have hm : (MvPolynomial.monomial (deg2Idx 6) (1 : ℂ)) = MvPolynomial.X 0 * MvPolynomial.X 0 :=
      monomial_single_two 0
    rw [hm, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hv0, ← h]
    calc (4 : Polynomial ℂ) * ((Polynomial.C (2⁻¹ : ℂ) * R1C) * (Polynomial.C (2⁻¹ : ℂ) * R1C))
        = (4 * (Polynomial.C (2⁻¹ : ℂ) * Polynomial.C (2⁻¹ : ℂ))) * (R1C * R1C) := by ring
      _ = R1C ^ 2 := by rw [four_mul_half_sq, one_mul, ← sq]
  have hx1x2 : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 7) (1 : ℂ)).eval₂ Polynomial.C
      vec) = liftC q_x1x2 * h9C + liftC (poly9 vec_x1x2) := by
    have h : R1C * R2C = liftC q_x1x2 * h9C + liftC (poly9 vec_x1x2) := by
      simpa only [liftC, R1C, R2C, h9C, Polynomial.map_add, Polynomial.map_mul]
        using congrArg liftC mod_x1x2
    have hm : (MvPolynomial.monomial (deg2Idx 7) (1 : ℂ)) = MvPolynomial.X 0 * MvPolynomial.X 1 :=
      monomial_add_single 0 1
    rw [hm, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, hv0, hv1, ← h]
    calc (4 : Polynomial ℂ) * ((Polynomial.C (2⁻¹ : ℂ) * R1C) * (Polynomial.C (2⁻¹ : ℂ) * R2C))
        = (4 * (Polynomial.C (2⁻¹ : ℂ) * Polynomial.C (2⁻¹ : ℂ))) * (R1C * R2C) := by ring
      _ = R1C * R2C := by rw [four_mul_half_sq, one_mul]
  have hx1x3 : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 8) (1 : ℂ)).eval₂ Polynomial.C
      vec) = liftC q_x1x3 * h9C + liftC (poly9 vec_x1x3) := by
    have h : R1C * R3C = liftC q_x1x3 * h9C + liftC (poly9 vec_x1x3) := by
      simpa only [liftC, R1C, R3C, h9C, Polynomial.map_add, Polynomial.map_mul]
        using congrArg liftC mod_x1x3
    have hm : (MvPolynomial.monomial (deg2Idx 8) (1 : ℂ)) = MvPolynomial.X 0 * MvPolynomial.X 2 :=
      monomial_add_single 0 2
    rw [hm, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, hv0, hv2, ← h]
    calc (4 : Polynomial ℂ) * ((Polynomial.C (2⁻¹ : ℂ) * R1C) * (Polynomial.C (2⁻¹ : ℂ) * R3C))
        = (4 * (Polynomial.C (2⁻¹ : ℂ) * Polynomial.C (2⁻¹ : ℂ))) * (R1C * R3C) := by ring
      _ = R1C * R3C := by rw [four_mul_half_sq, one_mul]
  have hx1x4 : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 9) (1 : ℂ)).eval₂ Polynomial.C
      vec) = (2 : Polynomial ℂ) * h9C + liftC (poly9 vec_x1x4) := by
    have h : (2 : Polynomial ℂ) * R1C * Polynomial.X =
        (2 : Polynomial ℂ) * h9C + liftC (poly9 vec_x1x4) := by
      simpa only [liftC, R1C, h9C, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.map_ofNat] using congrArg liftC mod_x1x4
    have hm : (MvPolynomial.monomial (deg2Idx 9) (1 : ℂ)) = MvPolynomial.X 0 * MvPolynomial.X 3 :=
      monomial_add_single 0 3
    rw [hm, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, hv0, hv3, ← h]
    calc (4 : Polynomial ℂ) * ((Polynomial.C (2⁻¹ : ℂ) * R1C) * Polynomial.X)
        = ((4 : Polynomial ℂ) * Polynomial.C (2⁻¹ : ℂ)) * R1C * Polynomial.X := by ring
      _ = 2 * R1C * Polynomial.X := by rw [four_mul_half]
  have hx2sq : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 10) (1 : ℂ)).eval₂ Polynomial.C
      vec) = liftC q_x2sq * h9C + liftC (poly9 vec_x2sq) := by
    have h : R2C ^ 2 = liftC q_x2sq * h9C + liftC (poly9 vec_x2sq) := by
      simpa only [liftC, R2C, h9C, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
        using congrArg liftC mod_x2sq
    have hm : (MvPolynomial.monomial (deg2Idx 10) (1 : ℂ)) = MvPolynomial.X 1 * MvPolynomial.X 1 :=
      monomial_single_two 1
    rw [hm, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hv1, ← h]
    calc (4 : Polynomial ℂ) * ((Polynomial.C (2⁻¹ : ℂ) * R2C) * (Polynomial.C (2⁻¹ : ℂ) * R2C))
        = (4 * (Polynomial.C (2⁻¹ : ℂ) * Polynomial.C (2⁻¹ : ℂ))) * (R2C * R2C) := by ring
      _ = R2C ^ 2 := by rw [four_mul_half_sq, one_mul, ← sq]
  have hx2x3 : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 11) (1 : ℂ)).eval₂ Polynomial.C
      vec) = liftC q_x2x3 * h9C + liftC (poly9 vec_x2x3) := by
    have h : R2C * R3C = liftC q_x2x3 * h9C + liftC (poly9 vec_x2x3) := by
      simpa only [liftC, R2C, R3C, h9C, Polynomial.map_add, Polynomial.map_mul]
        using congrArg liftC mod_x2x3
    have hm : (MvPolynomial.monomial (deg2Idx 11) (1 : ℂ)) = MvPolynomial.X 1 * MvPolynomial.X 2 :=
      monomial_add_single 1 2
    rw [hm, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, hv1, hv2, ← h]
    calc (4 : Polynomial ℂ) * ((Polynomial.C (2⁻¹ : ℂ) * R2C) * (Polynomial.C (2⁻¹ : ℂ) * R3C))
        = (4 * (Polynomial.C (2⁻¹ : ℂ) * Polynomial.C (2⁻¹ : ℂ))) * (R2C * R3C) := by ring
      _ = R2C * R3C := by rw [four_mul_half_sq, one_mul]
  have hx2x4 : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 12) (1 : ℂ)).eval₂ Polynomial.C
      vec) = liftC (poly9 vec_x2x4) := by
    have h : (2 : Polynomial ℂ) * R2C * Polynomial.X = liftC (poly9 vec_x2x4) := by
      simpa only [liftC, R2C, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_ofNat]
        using congrArg liftC mod_x2x4
    have hm : (MvPolynomial.monomial (deg2Idx 12) (1 : ℂ)) = MvPolynomial.X 1 * MvPolynomial.X 3 :=
      monomial_add_single 1 3
    rw [hm, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, hv1, hv3, ← h]
    calc (4 : Polynomial ℂ) * ((Polynomial.C (2⁻¹ : ℂ) * R2C) * Polynomial.X)
        = ((4 : Polynomial ℂ) * Polynomial.C (2⁻¹ : ℂ)) * R2C * Polynomial.X := by ring
      _ = 2 * R2C * Polynomial.X := by rw [four_mul_half]
  have hx3sq : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 13) (1 : ℂ)).eval₂ Polynomial.C
      vec) = liftC q_x3sq * h9C + liftC (poly9 vec_x3sq) := by
    have h : R3C ^ 2 = liftC q_x3sq * h9C + liftC (poly9 vec_x3sq) := by
      simpa only [liftC, R3C, h9C, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
        using congrArg liftC mod_x3sq
    have hm : (MvPolynomial.monomial (deg2Idx 13) (1 : ℂ)) = MvPolynomial.X 2 * MvPolynomial.X 2 :=
      monomial_single_two 2
    rw [hm, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hv2, ← h]
    calc (4 : Polynomial ℂ) * ((Polynomial.C (2⁻¹ : ℂ) * R3C) * (Polynomial.C (2⁻¹ : ℂ) * R3C))
        = (4 * (Polynomial.C (2⁻¹ : ℂ) * Polynomial.C (2⁻¹ : ℂ))) * (R3C * R3C) := by ring
      _ = R3C ^ 2 := by rw [four_mul_half_sq, one_mul, ← sq]
  have hx3x4 : ((4 : Polynomial ℂ) * (MvPolynomial.monomial (deg2Idx 14) (1 : ℂ)).eval₂ Polynomial.C
      vec) = liftC (poly9 vec_x3x4) := by
    have h : (2 : Polynomial ℂ) * R3C * Polynomial.X = liftC (poly9 vec_x3x4) := by
      simpa only [liftC, R3C, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_ofNat]
        using congrArg liftC mod_x3x4
    have hm : (MvPolynomial.monomial (deg2Idx 14) (1 : ℂ)) = MvPolynomial.X 2 * MvPolynomial.X 3 :=
      monomial_add_single 2 3
    rw [hm, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, hv2, hv3, ← h]
    calc (4 : Polynomial ℂ) * ((Polynomial.C (2⁻¹ : ℂ) * R3C) * Polynomial.X)
        = ((4 : Polynomial ℂ) * Polynomial.C (2⁻¹ : ℂ)) * R3C * Polynomial.X := by ring
      _ = 2 * R3C * Polynomial.X := by rw [four_mul_half]
  rw [hm0, hm1, hm2, hx1, hx2, hx3, hx1sq, hx1x2, hx1x3, hx1x4, hx2sq, hx2x3, hx2x4,
    hx3sq, hx3x4]
  unfold quoPoly remPoly
  simp only [Polynomial.C_mul, Polynomial.C_ofNat]
  ring

private lemma remPoly_natDegree_lt (c : Fin 15 → ℂ) : (remPoly c).natDegree < 9 := by
  unfold remPoly
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by
    exact (natDegree_C_mul_le _ _).trans_lt (liftC_poly9_natDegree_lt _)))
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by
    exact (natDegree_C_mul_le _ _).trans_lt (liftC_poly9_natDegree_lt _)))
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by
    exact (natDegree_C_mul_le _ _).trans_lt (liftC_poly9_natDegree_lt _)))
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by
    exact (natDegree_C_mul_le _ _).trans_lt (liftC_poly9_natDegree_lt _)))
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by
    exact (natDegree_C_mul_le _ _).trans_lt (liftC_poly9_natDegree_lt _)))
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by
    exact (natDegree_C_mul_le _ _).trans_lt (liftC_poly9_natDegree_lt _)))
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by
    exact (natDegree_C_mul_le _ _).trans_lt (liftC_poly9_natDegree_lt _)))
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by
    exact (natDegree_C_mul_le _ _).trans_lt (liftC_poly9_natDegree_lt _)))
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by
    exact (natDegree_C_mul_le _ _).trans_lt (liftC_poly9_natDegree_lt _)))
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by
    exact (natDegree_C_mul_le _ _).trans_lt (liftC_poly9_natDegree_lt _)))
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by
    exact (natDegree_C_mul_le _ _).trans_lt (liftC_poly9_natDegree_lt _)))
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by
    exact (natDegree_C_mul_le _ _).trans_lt (liftC_poly9_natDegree_lt _)))
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by
    exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_X_pow_le 2).trans_lt (by decide))))
  refine (natDegree_add_le _ _).trans_lt (max_lt
    ((Polynomial.natDegree_C (4 * c 0)).trans_lt (by decide)) ?_)
  rw [← pow_one Polynomial.X]
  exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_X_pow_le 1).trans_lt (by decide))

private def w0 : Fin 9 → ℤ := ![1, 0, 0, 2, 0, 6, 6, 16, 36]
private def w1 : Fin 9 → ℤ := ![0, 1, 0, 3, 3, 8, 18, 30, 72]
private def w2 : Fin 9 → ℤ := ![0, 0, 1, 0, 2, 3, 3, 15, 13]

private noncomputable def evalW (w : Fin 9 → ℤ) (u v : ℤ) (c : Fin 15 → ℂ)
    (gA gB : ℂ) : ℂ :=
  (∑ k : Fin 9, (w k : ℂ) * (remPoly c).coeff k.1) + (u : ℂ) * (4 * gA) + (v : ℂ) * (4 * gB)

private lemma coeff_remPoly (c : Fin 15 → ℂ) (k : Fin 9) :
    (remPoly c).coeff k.1 =
      (if k.1 = 0 then 4 * c 0 else 0) +
      (if k.1 = 1 then 4 * c 1 else 0) +
      (if k.1 = 2 then 4 * c 2 else 0) +
      c 3 * (vec_x1 k : ℂ) + c 4 * (vec_x2 k : ℂ) + c 5 * (vec_x3 k : ℂ) +
      c 6 * (vec_x1sq k : ℂ) + c 7 * (vec_x1x2 k : ℂ) + c 8 * (vec_x1x3 k : ℂ) +
      c 9 * (vec_x1x4 k : ℂ) + c 10 * (vec_x2sq k : ℂ) + c 11 * (vec_x2x3 k : ℂ) +
      c 12 * (vec_x2x4 k : ℂ) + c 13 * (vec_x3sq k : ℂ) + c 14 * (vec_x3x4 k : ℂ) := by
  have hC0 : (Polynomial.C (4 * c 0)).coeff k.1 = if k.1 = 0 then 4 * c 0 else 0 :=
    Polynomial.coeff_C
  have hX1 : (Polynomial.C (4 * c 1) * Polynomial.X).coeff k.1 = if k.1 = 1 then 4 * c 1 else 0 := by
    rw [coeff_C_mul, coeff_X]
    by_cases h1 : k.1 = 1
    · simp [h1]
    · have h1' : 1 ≠ k.1 := Ne.symm h1
      simp [h1, h1']
  have hX2 : (Polynomial.C (4 * c 2) * Polynomial.X ^ 2).coeff k.1 =
      if k.1 = 2 then 4 * c 2 else 0 := by
    rw [coeff_C_mul, coeff_X_pow]
    by_cases h2 : k.1 = 2 <;> simp [h2]
  unfold remPoly
  simp only [coeff_add, hC0, hX1, hX2, coeff_C_mul, liftC_poly9_coeff]

private lemma sum_fin9_ite (w : Fin 9 → ℤ) (a : Fin 9) (z : ℂ) :
    ∑ k : Fin 9, (w k : ℂ) * (if k.1 = a.1 then z else 0) = (w a : ℂ) * z := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    have hne : b.1 ≠ a.1 := fun h => hb (Fin.ext h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma evalW_linear (w : Fin 9 → ℤ) (uA uB : ℤ) (c : Fin 15 → ℂ) :
    evalW w uA uB c (c 0 + c 3 + c 6) (c 0 + c 1 + c 2 + c 4 + c 10 + c 12) =
      c 0 * (4 * (w 0 : ℂ) + 4 * (uA : ℂ) + 4 * (uB : ℂ)) +
      c 1 * (4 * (w 1 : ℂ) + 4 * (uB : ℂ)) +
      c 2 * (4 * (w 2 : ℂ) + 4 * (uB : ℂ)) +
      c 3 * ↑((∑ k : Fin 9, w k * vec_x1 k) + 4 * uA) +
      c 4 * ↑((∑ k : Fin 9, w k * vec_x2 k) + 4 * uB) +
      c 5 * ↑(∑ k : Fin 9, w k * vec_x3 k) +
      c 6 * ↑((∑ k : Fin 9, w k * vec_x1sq k) + 4 * uA) +
      c 7 * ↑(∑ k : Fin 9, w k * vec_x1x2 k) +
      c 8 * ↑(∑ k : Fin 9, w k * vec_x1x3 k) +
      c 9 * ↑(∑ k : Fin 9, w k * vec_x1x4 k) +
      c 10 * ↑((∑ k : Fin 9, w k * vec_x2sq k) + 4 * uB) +
      c 11 * ↑(∑ k : Fin 9, w k * vec_x2x3 k) +
      c 12 * ↑((∑ k : Fin 9, w k * vec_x2x4 k) + 4 * uB) +
      c 13 * ↑(∑ k : Fin 9, w k * vec_x3sq k) +
      c 14 * ↑(∑ k : Fin 9, w k * vec_x3x4 k) := by
  unfold evalW
  simp_rw [coeff_remPoly, mul_add, Finset.sum_add_distrib]
  have h0 : ∑ k : Fin 9, (w k : ℂ) * (if k.1 = 0 then 4 * c 0 else 0) = (w 0 : ℂ) * (4 * c 0) :=
    sum_fin9_ite w 0 (4 * c 0)
  have h1 : ∑ k : Fin 9, (w k : ℂ) * (if k.1 = 1 then 4 * c 1 else 0) = (w 1 : ℂ) * (4 * c 1) :=
    sum_fin9_ite w 1 (4 * c 1)
  have h2 : ∑ k : Fin 9, (w k : ℂ) * (if k.1 = 2 then 4 * c 2 else 0) = (w 2 : ℂ) * (4 * c 2) :=
    sum_fin9_ite w 2 (4 * c 2)
  rw [h0, h1, h2]
  have hmul : ∀ (v : Fin 9 → ℤ) (z : ℂ),
      ∑ k : Fin 9, (w k : ℂ) * (z * (v k : ℂ)) = z * ↑(∑ k : Fin 9, w k * v k) := by
    intro v z
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hmul]
  push_cast
  ring

private lemma eval_pA_deg2 (g : MvPolynomial (Fin 4) ℂ) (hg : g.totalDegree ≤ 2) :
    let c := fun i : Fin 15 => g.coeff (deg2Idx i)
    MvPolynomial.eval pA g = c 0 + c 3 + c 6 := by
  intro c
  conv_lhs => rw [deg2_decomp g hg]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_monomial_deg2Idx]
  rw [sum_fin15]
  dsimp only [c]
  simp [pA]
  ring

private lemma eval_pB_deg2 (g : MvPolynomial (Fin 4) ℂ) (hg : g.totalDegree ≤ 2) :
    let c := fun i : Fin 15 => g.coeff (deg2Idx i)
    MvPolynomial.eval pB g = c 0 + c 1 + c 2 + c 4 + c 10 + c 12 := by
  intro c
  conv_lhs => rw [deg2_decomp g hg]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_monomial_deg2Idx]
  rw [sum_fin15]
  dsimp only [c]
  simp [pB]
  ring

private lemma eval_linePt_deg2 (g : MvPolynomial (Fin 4) ℂ) (hg : g.totalDegree ≤ 2) (t : ℂ) :
    let c := fun i : Fin 15 => g.coeff (deg2Idx i)
    MvPolynomial.eval (linePt t) g = c 0 + t * c 1 + t ^ 2 * c 2 := by
  intro c
  conv_lhs => rw [deg2_decomp g hg]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_monomial_deg2Idx]
  rw [sum_fin15]
  dsimp only [c]
  simp [linePt]
  ring

private lemma evalW_w0_eq (c : Fin 15 → ℂ) :
    evalW w0 1 0 c (c 0 + c 3 + c 6) (c 0 + c 1 + c 2 + c 4 + c 10 + c 12) = 8 * c 0 := by
  rw [evalW_linear]
  have d3 : (∑ k : Fin 9, w0 k * vec_x1 k) + 4 * 1 = 0 := by decide
  have d4 : (∑ k : Fin 9, w0 k * vec_x2 k) + 4 * 0 = 0 := by decide
  have d5 : (∑ k : Fin 9, w0 k * vec_x3 k) = 0 := by decide
  have d6 : (∑ k : Fin 9, w0 k * vec_x1sq k) + 4 * 1 = 0 := by decide
  have d7 : (∑ k : Fin 9, w0 k * vec_x1x2 k) = 0 := by decide
  have d8 : (∑ k : Fin 9, w0 k * vec_x1x3 k) = 0 := by decide
  have d9 : (∑ k : Fin 9, w0 k * vec_x1x4 k) = 0 := by decide
  have d10 : (∑ k : Fin 9, w0 k * vec_x2sq k) + 4 * 0 = 0 := by decide
  have d11 : (∑ k : Fin 9, w0 k * vec_x2x3 k) = 0 := by decide
  have d12 : (∑ k : Fin 9, w0 k * vec_x2x4 k) + 4 * 0 = 0 := by decide
  have d13 : (∑ k : Fin 9, w0 k * vec_x3sq k) = 0 := by decide
  have d14 : (∑ k : Fin 9, w0 k * vec_x3x4 k) = 0 := by decide
  rw [d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14]
  have hw00 : (w0 0 : ℂ) = 1 := by simp [w0]
  have hw01 : (w0 1 : ℂ) = 0 := by simp [w0]
  have hw02 : (w0 2 : ℂ) = 0 := by simp [w0]
  rw [hw00, hw01, hw02]
  norm_num
  ring

private lemma evalW_w1_eq (c : Fin 15 → ℂ) :
    evalW w1 1 1 c (c 0 + c 3 + c 6) (c 0 + c 1 + c 2 + c 4 + c 10 + c 12) =
      8 * c 0 + 8 * c 1 + 4 * c 2 := by
  rw [evalW_linear]
  have d3 : (∑ k : Fin 9, w1 k * vec_x1 k) + 4 * 1 = 0 := by decide
  have d4 : (∑ k : Fin 9, w1 k * vec_x2 k) + 4 * 1 = 0 := by decide
  have d5 : (∑ k : Fin 9, w1 k * vec_x3 k) = 0 := by decide
  have d6 : (∑ k : Fin 9, w1 k * vec_x1sq k) + 4 * 1 = 0 := by decide
  have d7 : (∑ k : Fin 9, w1 k * vec_x1x2 k) = 0 := by decide
  have d8 : (∑ k : Fin 9, w1 k * vec_x1x3 k) = 0 := by decide
  have d9 : (∑ k : Fin 9, w1 k * vec_x1x4 k) = 0 := by decide
  have d10 : (∑ k : Fin 9, w1 k * vec_x2sq k) + 4 * 1 = 0 := by decide
  have d11 : (∑ k : Fin 9, w1 k * vec_x2x3 k) = 0 := by decide
  have d12 : (∑ k : Fin 9, w1 k * vec_x2x4 k) + 4 * 1 = 0 := by decide
  have d13 : (∑ k : Fin 9, w1 k * vec_x3sq k) = 0 := by decide
  have d14 : (∑ k : Fin 9, w1 k * vec_x3x4 k) = 0 := by decide
  rw [d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14]
  have hw10 : (w1 0 : ℂ) = 0 := by simp [w1]
  have hw11 : (w1 1 : ℂ) = 1 := by simp [w1]
  have hw12 : (w1 2 : ℂ) = 0 := by simp [w1]
  rw [hw10, hw11, hw12]
  norm_num
  ring

private lemma evalW_w2_eq (c : Fin 15 → ℂ) :
    evalW w2 0 0 c (c 0 + c 3 + c 6) (c 0 + c 1 + c 2 + c 4 + c 10 + c 12) = 4 * c 2 := by
  rw [evalW_linear]
  have d3 : (∑ k : Fin 9, w2 k * vec_x1 k) + 4 * 0 = 0 := by decide
  have d4 : (∑ k : Fin 9, w2 k * vec_x2 k) + 4 * 0 = 0 := by decide
  have d5 : (∑ k : Fin 9, w2 k * vec_x3 k) = 0 := by decide
  have d6 : (∑ k : Fin 9, w2 k * vec_x1sq k) + 4 * 0 = 0 := by decide
  have d7 : (∑ k : Fin 9, w2 k * vec_x1x2 k) = 0 := by decide
  have d8 : (∑ k : Fin 9, w2 k * vec_x1x3 k) = 0 := by decide
  have d9 : (∑ k : Fin 9, w2 k * vec_x1x4 k) = 0 := by decide
  have d10 : (∑ k : Fin 9, w2 k * vec_x2sq k) + 4 * 0 = 0 := by decide
  have d11 : (∑ k : Fin 9, w2 k * vec_x2x3 k) = 0 := by decide
  have d12 : (∑ k : Fin 9, w2 k * vec_x2x4 k) + 4 * 0 = 0 := by decide
  have d13 : (∑ k : Fin 9, w2 k * vec_x3sq k) = 0 := by decide
  have d14 : (∑ k : Fin 9, w2 k * vec_x3x4 k) = 0 := by decide
  rw [d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14]
  have hw20 : (w2 0 : ℂ) = 0 := by simp [w2]
  have hw21 : (w2 1 : ℂ) = 0 := by simp [w2]
  have hw22 : (w2 2 : ℂ) = 1 := by simp [w2]
  rw [hw20, hw21, hw22]
  norm_num
  ring

private lemma vanishes_on_P₀_imp_vanishes_on_L₀ (g : MvPolynomial (Fin 4) ℂ)
    (hg : g.totalDegree ≤ 2) (hP : ∀ x ∈ P₀, MvPolynomial.eval x g = 0) :
    ∀ x ∈ L₀, MvPolynomial.eval x g = 0 := by
  let c : Fin 15 → ℂ := fun i => g.coeff (deg2Idx i)
  have hrem_zero : remPoly c = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (remPoly c) h9C.roots.toFinset ?_ ?_
    · intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots h9C_monic.ne_zero, Polynomial.IsRoot] at ht
      have hsub := congrArg (Polynomial.eval t) (subR_decomp g hg)
      rw [subR_eq_eval, hP (rPt t) (Or.inr ⟨t, ht, rfl⟩), mul_zero,
        Polynomial.eval_add, Polynomial.eval_mul, ht, mul_zero, zero_add] at hsub
      exact hsub.symm
    · rw [h9C_roots_card]
      exact remPoly_natDegree_lt c
  have hgA : MvPolynomial.eval pA g = 0 := hP pA (Or.inl (Or.inl rfl))
  have hgB : MvPolynomial.eval pB g = 0 := hP pB (Or.inl (Or.inr rfl))
  have hpA_eval := eval_pA_deg2 g hg
  have hpB_eval := eval_pB_deg2 g hg
  have hev0 : evalW w0 1 0 c (MvPolynomial.eval pA g) (MvPolynomial.eval pB g) = 0 := by
    simp [evalW, hrem_zero, hgA, hgB]
  have hev1 : evalW w1 1 1 c (MvPolynomial.eval pA g) (MvPolynomial.eval pB g) = 0 := by
    simp [evalW, hrem_zero, hgA, hgB]
  have hev2 : evalW w2 0 0 c (MvPolynomial.eval pA g) (MvPolynomial.eval pB g) = 0 := by
    simp [evalW, hrem_zero, hgA, hgB]
  have h_w0 : evalW w0 1 0 c (MvPolynomial.eval pA g) (MvPolynomial.eval pB g) = 8 * c 0 := by
    rw [hpA_eval, hpB_eval]; exact evalW_w0_eq c
  have h_w1 : evalW w1 1 1 c (MvPolynomial.eval pA g) (MvPolynomial.eval pB g) =
      8 * c 0 + 8 * c 1 + 4 * c 2 := by
    rw [hpA_eval, hpB_eval]; exact evalW_w1_eq c
  have h_w2 : evalW w2 0 0 c (MvPolynomial.eval pA g) (MvPolynomial.eval pB g) = 4 * c 2 := by
    rw [hpA_eval, hpB_eval]; exact evalW_w2_eq c
  have hc0 : c 0 = 0 := by
    rw [h_w0] at hev0
    linear_combination hev0 / 8
  have hc2 : c 2 = 0 := by
    rw [h_w2] at hev2
    linear_combination hev2 / 4
  have hc1 : c 1 = 0 := by
    rw [h_w1, hc0, hc2] at hev1
    linear_combination hev1 / 8
  intro x hxL
  rcases (mem_L₀_iff x).mp hxL with ⟨t, rfl⟩
  rw [eval_linePt_deg2 g hg t]
  change c 0 + t * c 1 + t ^ 2 * c 2 = 0
  rw [hc0, hc1, hc2]
  ring

end DegreeTwoVanishing

section HigherDimCounterexample

/-! ### Part A: Explicit annihilating linear functional `mu` on degree-≤ 2 polynomials -/

private noncomputable def lagrangeBasis (t : ℂ) : Polynomial ℂ :=
  ∏ s ∈ h9C.roots.toFinset.erase t, Polynomial.C ((t - s)⁻¹) * (Polynomial.X - Polynomial.C s)

private lemma lagrangeBasis_natDegree_lt {t : ℂ} (ht : t ∈ h9C.roots.toFinset) :
    (lagrangeBasis t).natDegree < 9 := by
  have hdeg_fac : ∀ s : ℂ, (Polynomial.C ((t - s)⁻¹) * (Polynomial.X - Polynomial.C s)).natDegree ≤ 1 :=
    fun s => by
      refine (natDegree_C_mul_le _ _).trans ?_
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      rw [← pow_one Polynomial.X]
      exact natDegree_X_pow_le 1
  have hle : (lagrangeBasis t).natDegree ≤
      ∑ s ∈ h9C.roots.toFinset.erase t,
        (Polynomial.C ((t - s)⁻¹) * (Polynomial.X - Polynomial.C s)).natDegree :=
    Polynomial.natDegree_prod_le _ _
  have hsum : ∑ s ∈ h9C.roots.toFinset.erase t,
      (Polynomial.C ((t - s)⁻¹) * (Polynomial.X - Polynomial.C s)).natDegree ≤
      (h9C.roots.toFinset.erase t).card := by
    have hle2 :
        ∑ s ∈ h9C.roots.toFinset.erase t,
          (Polynomial.C ((t - s)⁻¹) * (Polynomial.X - Polynomial.C s)).natDegree ≤
          ∑ _s ∈ h9C.roots.toFinset.erase t, 1 :=
      Finset.sum_le_sum fun s _ => hdeg_fac s
    simpa using hle2
  have hcard : (h9C.roots.toFinset.erase t).card = 8 := by
    rw [Finset.card_erase_of_mem ht, h9C_roots_card]
  omega

private lemma lagrangeBasis_eval {t u : ℂ} (ht : t ∈ h9C.roots.toFinset)
    (hu : u ∈ h9C.roots.toFinset) :
    (lagrangeBasis t).eval u = if u = t then 1 else 0 := by
  by_cases hut : u = t
  · rw [if_pos hut, lagrangeBasis, Polynomial.eval_prod]
    subst hut
    refine Finset.prod_eq_one fun s hs => ?_
    have hne : u - s ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hs))
    simp [inv_mul_cancel₀ hne]
  · rw [if_neg hut, lagrangeBasis, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hut, hu⟩) (by simp)

private noncomputable def interpPoly (φ : (Fin 4 → ℂ) → ℂ) : Polynomial ℂ :=
  ∑ t ∈ h9C.roots.toFinset, Polynomial.C (4 * φ (rPt t)) * lagrangeBasis t

private lemma interpPoly_natDegree_lt (φ : (Fin 4 → ℂ) → ℂ) :
    (interpPoly φ).natDegree < 9 := by
  by_cases h0 : interpPoly φ = 0
  · simp [h0]
  · rw [natDegree_lt_iff_degree_lt h0]
    unfold interpPoly
    refine (degree_sum_le h9C.roots.toFinset _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe 9)]
    intro t ht
    have hdeg_t : (Polynomial.C (4 * φ (rPt t)) * lagrangeBasis t).degree ≤
        ((lagrangeBasis t).natDegree : WithBot ℕ) := by
      have h1 := (Polynomial.degree_mul_le (Polynomial.C (4 * φ (rPt t))) (lagrangeBasis t)).trans
        (add_le_add Polynomial.degree_C_le Polynomial.degree_le_natDegree)
      simpa using h1
    exact hdeg_t.trans_lt (WithBot.coe_lt_coe.mpr (lagrangeBasis_natDegree_lt ht))

private lemma interpPoly_eval (φ : (Fin 4 → ℂ) → ℂ) {u : ℂ} (hu : u ∈ h9C.roots.toFinset) :
    (interpPoly φ).eval u = 4 * φ (rPt u) := by
  have heval_sum : ∀ (s : Finset ℂ) (f : ℂ → Polynomial ℂ),
      (∑ t ∈ s, f t).eval u = ∑ t ∈ s, (f t).eval u := by
    intro s f
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  unfold interpPoly
  rw [heval_sum, Finset.sum_eq_single u]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, lagrangeBasis_eval hu hu, if_pos rfl, mul_one]
  · intro t ht hne
    rw [Polynomial.eval_mul, Polynomial.eval_C, lagrangeBasis_eval ht hu, if_neg hne.symm, mul_zero]
  · intro hmem
    exact absurd hu hmem

private lemma interpPoly_eq_remPoly (g : MvPolynomial (Fin 4) ℂ) (hg : g.totalDegree ≤ 2) :
    interpPoly (fun x => MvPolynomial.eval x g) = remPoly (fun i => g.coeff (deg2Idx i)) := by
  let c := fun i : Fin 15 => g.coeff (deg2Idx i)
  rw [← sub_eq_zero]
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ h9C.roots.toFinset ?_ ?_
  · intro t ht
    have hroot : h9C.eval t = 0 := by
      rwa [Multiset.mem_toFinset, Polynomial.mem_roots h9C_monic.ne_zero, Polynomial.IsRoot] at ht
    have hsub := congrArg (Polynomial.eval t) (subR_decomp g hg)
    rw [subR_eq_eval, Polynomial.eval_add, Polynomial.eval_mul, hroot, mul_zero, zero_add] at hsub
    rw [Polynomial.eval_sub, interpPoly_eval _ ht, hsub, sub_self]
  · rw [h9C_roots_card]
    exact (natDegree_sub_le _ _).trans_lt
      (max_lt (interpPoly_natDegree_lt _) (remPoly_natDegree_lt c))

private lemma interpPoly_add (φ₁ φ₂ : (Fin 4 → ℂ) → ℂ) :
    interpPoly (fun x => φ₁ x + φ₂ x) = interpPoly φ₁ + interpPoly φ₂ := by
  unfold interpPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_add, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_ofNat]
  ring

private lemma interpPoly_smul (a : ℂ) (φ : (Fin 4 → ℂ) → ℂ) :
    interpPoly (fun x => a * φ x) = Polynomial.C a * interpPoly φ := by
  unfold interpPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Polynomial.C_mul, Polynomial.C_ofNat]
  ring

private noncomputable def evalW_fn (w : Fin 9 → ℤ) (u v : ℤ) (φ : (Fin 4 → ℂ) → ℂ) : ℂ :=
  (∑ k : Fin 9, (w k : ℂ) * (interpPoly φ).coeff k.1) + (u : ℂ) * (4 * φ pA) + (v : ℂ) * (4 * φ pB)

private lemma evalW_fn_add (w : Fin 9 → ℤ) (u v : ℤ) (φ₁ φ₂ : (Fin 4 → ℂ) → ℂ) :
    evalW_fn w u v (fun x => φ₁ x + φ₂ x) = evalW_fn w u v φ₁ + evalW_fn w u v φ₂ := by
  unfold evalW_fn
  simp only [interpPoly_add, Polynomial.coeff_add, mul_add, Finset.sum_add_distrib]
  ring

private lemma evalW_fn_smul (w : Fin 9 → ℤ) (u v : ℤ) (a : ℂ) (φ : (Fin 4 → ℂ) → ℂ) :
    evalW_fn w u v (fun x => a * φ x) = a * evalW_fn w u v φ := by
  unfold evalW_fn
  simp only [interpPoly_smul, Polynomial.coeff_C_mul]
  have hsum : ∑ k : Fin 9, (w k : ℂ) * (a * (interpPoly φ).coeff k.1) =
      a * ∑ k : Fin 9, (w k : ℂ) * (interpPoly φ).coeff k.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum]
  ring

private noncomputable def Phi2 (φ : (Fin 4 → ℂ) → ℂ) : ℂ :=
  evalW_fn w2 0 0 φ / 4

private noncomputable def Phi0 (φ : (Fin 4 → ℂ) → ℂ) : ℂ :=
  evalW_fn w0 1 0 φ / 8

private noncomputable def Phi1 (φ : (Fin 4 → ℂ) → ℂ) : ℂ :=
  (evalW_fn w1 1 1 φ - 8 * Phi0 φ - 4 * Phi2 φ) / 8

private noncomputable def mu (t : ℂ) (φ : (Fin 4 → ℂ) → ℂ) : ℂ :=
  φ (linePt t) - (Phi0 φ + t * Phi1 φ + t ^ 2 * Phi2 φ)

private lemma mu_add (t : ℂ) (φ₁ φ₂ : (Fin 4 → ℂ) → ℂ) :
    mu t (fun x => φ₁ x + φ₂ x) = mu t φ₁ + mu t φ₂ := by
  unfold mu Phi1 Phi0 Phi2
  simp only [evalW_fn_add]
  ring

private lemma mu_smul (t : ℂ) (a : ℂ) (φ : (Fin 4 → ℂ) → ℂ) :
    mu t (fun x => a * φ x) = a * mu t φ := by
  unfold mu Phi1 Phi0 Phi2
  simp only [evalW_fn_smul]
  ring

private lemma mu_mul_const (t : ℂ) (φ : (Fin 4 → ℂ) → ℂ) (c : ℂ) :
    mu t (fun x => φ x * c) = mu t φ * c := by
  have h : (fun x => φ x * c) = fun x => c * φ x := funext fun x => mul_comm _ _
  rw [h, mu_smul, mul_comm]

private lemma mu_zero (t : ℂ) : mu t (fun _ => 0) = 0 := by
  have h := mu_smul t 0 (fun _ => 0)
  simpa using h

private lemma mu_sum {α : Type*} (t : ℂ) (s : Finset α) (F : α → (Fin 4 → ℂ) → ℂ) :
    mu t (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, mu t (F a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [mu_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [mu_add, ih]

private lemma mu_eq_eval_linePt (t : ℂ) (φ : (Fin 4 → ℂ) → ℂ) (hP : ∀ x ∈ P₀, φ x = 0) :
    mu t φ = φ (linePt t) := by
  have hI : interpPoly φ = 0 := by
    unfold interpPoly
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h9C_monic.ne_zero, Polynomial.IsRoot] at hu
    rw [hP (rPt u) (Or.inr ⟨u, hu, rfl⟩)]
    simp
  have hA : φ pA = 0 := hP pA (Or.inl (Or.inl rfl))
  have hB : φ pB = 0 := hP pB (Or.inl (Or.inr rfl))
  have hev : ∀ w u v, evalW_fn w u v φ = 0 := fun w u v => by
    simp [evalW_fn, hI, hA, hB]
  simp [mu, Phi0, Phi1, Phi2, hev]

private lemma mu_zero_of_zero_on_V₀ (t : ℂ) (φ : (Fin 4 → ℂ) → ℂ) (hV : ∀ x ∈ V₀, φ x = 0) :
    mu t φ = 0 := by
  rw [mu_eq_eval_linePt t φ fun x hx => hV x (by rw [V₀_eq_L₀_union_P₀]; exact Or.inr hx)]
  exact hV (linePt t) (by rw [V₀_eq_L₀_union_P₀]; exact Or.inl (by simp [L₀, linePt]))

private lemma mu_eval_deg_le_two (t : ℂ) (g : MvPolynomial (Fin 4) ℂ) (hg : g.totalDegree ≤ 2) :
    mu t (fun x => MvPolynomial.eval x g) = 0 := by
  let φ : (Fin 4 → ℂ) → ℂ := fun x => MvPolynomial.eval x g
  let c : Fin 15 → ℂ := fun i => g.coeff (deg2Idx i)
  have hev_fn : ∀ w u v, evalW_fn w u v φ = evalW w u v c (φ pA) (φ pB) := by
    intro w u v
    unfold evalW_fn evalW
    rw [interpPoly_eq_remPoly g hg]
  have hφA : φ pA = c 0 + c 3 + c 6 := eval_pA_deg2 g hg
  have hφB : φ pB = c 0 + c 1 + c 2 + c 4 + c 10 + c 12 := eval_pB_deg2 g hg
  have h0 : Phi0 φ = c 0 := by
    unfold Phi0
    rw [hev_fn, hφA, hφB, evalW_w0_eq]
    ring
  have h2 : Phi2 φ = c 2 := by
    unfold Phi2
    rw [hev_fn, hφA, hφB, evalW_w2_eq]
    ring
  have h1 : Phi1 φ = c 1 := by
    unfold Phi1
    rw [hev_fn, hφA, hφB, evalW_w1_eq, h0, h2]
    ring
  unfold mu
  rw [h0, h1, h2]
  dsimp only [φ]
  rw [eval_linePt_deg2 g hg t]
  change c 0 + t * c 1 + t ^ 2 * c 2 - (c 0 + t * c 1 + t ^ 2 * c 2) = 0
  ring

/-! ### Part B: `k`-fold recursive application `applyMu` -/

private noncomputable def applyMu :
    ∀ (k : ℕ), (Fin k → ℂ) → ((Fin k → Fin 4 → ℂ) → ℂ) → ℂ
  | 0, _, F => F finZeroElim
  | k + 1, t, F =>
    mu (t 0) (fun x₀ => applyMu k (Fin.tail t) (fun x' => F (Fin.cons x₀ x')))

private lemma applyMu_add :
    ∀ (k : ℕ) (t : Fin k → ℂ) (F₁ F₂ : (Fin k → Fin 4 → ℂ) → ℂ),
      applyMu k t (fun x => F₁ x + F₂ x) = applyMu k t F₁ + applyMu k t F₂
  | 0, _, _, _ => rfl
  | k + 1, t, F₁, F₂ => by
    dsimp only [applyMu]
    have h : (fun x₀ => applyMu k (Fin.tail t) (fun x' => F₁ (Fin.cons x₀ x') + F₂ (Fin.cons x₀ x'))) =
        fun x₀ => applyMu k (Fin.tail t) (fun x' => F₁ (Fin.cons x₀ x')) +
          applyMu k (Fin.tail t) (fun x' => F₂ (Fin.cons x₀ x')) :=
      funext fun x₀ => applyMu_add k (Fin.tail t) _ _
    rw [h, mu_add]

private lemma applyMu_smul :
    ∀ (k : ℕ) (t : Fin k → ℂ) (a : ℂ) (F : (Fin k → Fin 4 → ℂ) → ℂ),
      applyMu k t (fun x => a * F x) = a * applyMu k t F
  | 0, _, _, _ => rfl
  | k + 1, t, a, F => by
    dsimp only [applyMu]
    have h : (fun x₀ => applyMu k (Fin.tail t) (fun x' => a * F (Fin.cons x₀ x'))) =
        fun x₀ => a * applyMu k (Fin.tail t) (fun x' => F (Fin.cons x₀ x')) :=
      funext fun x₀ => applyMu_smul k (Fin.tail t) a _
    rw [h, mu_smul]

private lemma applyMu_zero : ∀ (k : ℕ) (t : Fin k → ℂ), applyMu k t (fun _ => 0) = 0
  | 0, _ => rfl
  | k + 1, t => by
    have h := applyMu_smul (k + 1) t 0 (fun _ => 0)
    simpa using h

private lemma applyMu_sum {α : Type*} (k : ℕ) (t : Fin k → ℂ) (s : Finset α)
    (F : α → (Fin k → Fin 4 → ℂ) → ℂ) :
    applyMu k t (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, applyMu k t (F a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [applyMu_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [applyMu_add, ih]

private lemma applyMu_prod :
    ∀ (k : ℕ) (t : Fin k → ℂ) (f : Fin k → (Fin 4 → ℂ) → ℂ),
      applyMu k t (fun x => ∏ j : Fin k, f j (x j)) = ∏ j : Fin k, mu (t j) (f j)
  | 0, _, _ => by simp [applyMu]
  | k + 1, t, f => by
    dsimp only [applyMu]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have htail : ∀ x₀ : Fin 4 → ℂ,
        applyMu k (Fin.tail t) (fun x' => f 0 x₀ * ∏ j : Fin k, f j.succ (x' j)) =
          f 0 x₀ * ∏ j : Fin k, mu (t j.succ) (f j.succ) := by
      intro x₀
      rw [applyMu_smul, applyMu_prod k (Fin.tail t) (fun j => f j.succ)]
      rfl
    simp_rw [htail]
    rw [mu_mul_const]

private lemma applyMu_eq_zero_of_zero_on_V :
    ∀ (k : ℕ) (t : Fin k → ℂ) (F : (Fin k → Fin 4 → ℂ) → ℂ),
      (∀ x, (∀ j, x j ∈ V₀) → F x = 0) → applyMu k t F = 0
  | 0, _, F, hF => hF finZeroElim (fun j => Fin.elim0 j)
  | k + 1, t, F, hF => by
    dsimp only [applyMu]
    refine mu_zero_of_zero_on_V₀ (t 0) _ fun x₀ hx₀ => ?_
    refine applyMu_eq_zero_of_zero_on_V k (Fin.tail t) _ fun x' hx' => ?_
    refine hF (Fin.cons x₀ x') fun j => ?_
    refine Fin.cases ?_ (fun r => ?_) j
    · simpa using hx₀
    · simpa using hx' r

private lemma applyMu_eq_eval_L_of_vanishes_lower :
    ∀ (k : ℕ) (t : Fin k → ℂ) (F : (Fin k → Fin 4 → ℂ) → ℂ),
      (∀ x, (∀ j, x j ∈ V₀) → (∃ j, x j ∈ P₀) → F x = 0) →
      applyMu k t F = F (fun j => linePt (t j))
  | 0, t, F, _ => by
    dsimp only [applyMu]
    congr 1
    ext j
    exact Fin.elim0 j
  | k + 1, t, F, hF => by
    dsimp only [applyMu]
    let G : (Fin 4 → ℂ) → ℂ := fun x₀ => applyMu k (Fin.tail t) (fun x' => F (Fin.cons x₀ x'))
    have hGP : ∀ x₀ ∈ P₀, G x₀ = 0 := by
      intro x₀ hx₀
      refine applyMu_eq_zero_of_zero_on_V k (Fin.tail t) _ fun x' hx' => ?_
      refine hF (Fin.cons x₀ x') (fun j => ?_) ⟨0, by simpa using hx₀⟩
      refine Fin.cases ?_ (fun r => ?_) j
      · simpa [V₀_eq_L₀_union_P₀] using Or.inr hx₀
      · simpa using hx' r
    rw [mu_eq_eval_linePt (t 0) G hGP]
    dsimp only [G]
    rw [applyMu_eq_eval_L_of_vanishes_lower k (Fin.tail t) _ ?_]
    · congr 1
      ext j
      refine Fin.cases rfl (fun r => rfl) j
    · intro x' hx' ⟨r, hr⟩
      refine hF (Fin.cons (linePt (t 0)) x') (fun j => ?_) ⟨r.succ, by simpa using hr⟩
      refine Fin.cases ?_ (fun s => ?_) j
      · simp [V₀_eq_L₀_union_P₀, L₀, linePt]
      · simpa using hx' s

/-! ### Part C: `V₀^k ⊂ ℂ^{4k}` and degree `< 3k` vanishing theorem -/

private def blockVar {k : ℕ} (j : Fin k) (r : Fin 4) : Fin (4 * k) :=
  ⟨4 * j.1 + r.1, by omega⟩

private def block {k : ℕ} (x : Fin (4 * k) → ℂ) (j : Fin k) : Fin 4 → ℂ :=
  fun r => x (blockVar j r)

private def pack {k : ℕ} (x : Fin k → Fin 4 → ℂ) : Fin (4 * k) → ℂ :=
  fun a => x ⟨a.1 / 4, by omega⟩ ⟨a.1 % 4, by omega⟩

private lemma block_pack {k : ℕ} (x : Fin k → Fin 4 → ℂ) (j : Fin k) :
    block (pack x) j = x j := by
  ext r
  simp only [block, pack, blockVar]
  have hj := j.2
  have hr := r.2
  have h1 : (⟨(4 * j.1 + r.1) / 4, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
  have h2 : (⟨(4 * j.1 + r.1) % 4, by omega⟩ : Fin 4) = r := Fin.ext (by dsimp only; omega)
  rw [h1, h2]

private lemma pack_block {k : ℕ} (x : Fin (4 * k) → ℂ) : pack (block x) = x := by
  ext a
  simp only [pack, block, blockVar]
  congr 1
  have ha := a.2
  exact Fin.ext (by dsimp only; omega)

private def blockEquiv (k : ℕ) : (Fin k × Fin 4) ≃ Fin (4 * k) where
  toFun p := blockVar p.1 p.2
  invFun a := (⟨a.1 / 4, by omega⟩, ⟨a.1 % 4, by omega⟩)
  left_inv p := Prod.ext
    (Fin.ext (by dsimp only [blockVar]; have hj := p.1.2; have hr := p.2.2; omega))
    (Fin.ext (by dsimp only [blockVar]; have hj := p.1.2; have hr := p.2.2; omega))
  right_inv a := Fin.ext (by dsimp only [blockVar]; have ha := a.2; omega)

private def blockDeg {k : ℕ} (d : Fin (4 * k) →₀ ℕ) (j : Fin k) : Fin 4 →₀ ℕ :=
  ∑ r : Fin 4, Finsupp.single r (d (blockVar j r))

private lemma blockDeg_apply {k : ℕ} (d : Fin (4 * k) →₀ ℕ) (j : Fin k) (r : Fin 4) :
    blockDeg d j r = d (blockVar j r) := by
  classical
  simp [blockDeg, Finsupp.single_apply]

private lemma sum_blockDeg_eq {k : ℕ} (d : Fin (4 * k) →₀ ℕ) :
    ∑ j : Fin k, (blockDeg d j).sum (fun _ e => e) = d.sum (fun _ e => e) := by
  have hL : ∀ j : Fin k, (blockDeg d j).sum (fun _ e => e) = ∑ r : Fin 4, d (blockVar j r) := by
    intro j
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun r _ => blockDeg_apply d j r
  simp_rw [hL, ← Fintype.sum_prod_type']
  rw [Fintype.sum_equiv (blockEquiv k) (fun p => d (blockVar p.1 p.2)) d (fun _ => rfl),
    Finsupp.sum_fintype _ _ (fun _ => rfl)]

private lemma eval_pack_monomial {k : ℕ} (x : Fin k → Fin 4 → ℂ)
    (d : Fin (4 * k) →₀ ℕ) (a : ℂ) :
    MvPolynomial.eval (pack x) (MvPolynomial.monomial d a) =
      a * ∏ j : Fin k, MvPolynomial.eval (x j) (MvPolynomial.monomial (blockDeg d j) (1 : ℂ)) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [← Fintype.prod_equiv (blockEquiv k)
    (fun p => (pack x (blockVar p.1 p.2)) ^ d (blockVar p.1 p.2))
    (fun i => (pack x i) ^ d i) (fun _ => rfl)]
  rw [Fintype.prod_prod_type]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hb : pack x (blockVar j r) = x j r := congrFun (block_pack x j) r
  rw [hb, blockDeg_apply]

private noncomputable def liftBlock {k : ℕ} (j : Fin k) :
    MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin (4 * k)) ℂ :=
  MvPolynomial.rename (blockVar j)

private noncomputable def S_k (k : ℕ) : Finset (MvPolynomial (Fin (4 * k)) ℂ) :=
  Finset.univ.biUnion fun j : Fin k => S₀.image (liftBlock j)

private lemma S_k_deg_le (k : ℕ) : ∀ f ∈ S_k k, f.totalDegree ≤ 2 := by
  intro f hf
  rcases Finset.mem_biUnion.mp hf with ⟨j, _, hj⟩
  rcases Finset.mem_image.mp hj with ⟨g, hg, rfl⟩
  exact (MvPolynomial.totalDegree_rename_le (blockVar j) g).trans (S₀_deg_le g hg)

private def V_k (k : ℕ) : Set (Fin (4 * k) → ℂ) :=
  zeroLocus (S_k k : Set (MvPolynomial (Fin (4 * k)) ℂ))

private def L_k (k : ℕ) : Set (Fin (4 * k) → ℂ) :=
  {x | ∀ j : Fin k, block x j ∈ L₀}

private lemma mem_V_k_iff {k : ℕ} (x : Fin (4 * k) → ℂ) :
    x ∈ V_k k ↔ ∀ j : Fin k, block x j ∈ V₀ := by
  constructor
  · intro hx j f hf
    have hfS : liftBlock j f ∈ S_k k :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hf⟩
    have h0 := hx (liftBlock j f) hfS
    rw [liftBlock, MvPolynomial.eval_rename] at h0
    exact h0
  · intro hx f hf
    rcases Finset.mem_biUnion.mp hf with ⟨j, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨g, hg, rfl⟩
    rw [liftBlock, MvPolynomial.eval_rename]
    exact hx j g hg

private lemma vanishes_on_lower_imp_vanishes_on_L_k {k : ℕ} (_hk : 1 ≤ k)
    (g : MvPolynomial (Fin (4 * k)) ℂ) (hg : g.totalDegree < 3 * k)
    (hlow : ∀ x ∈ V_k k \ L_k k, MvPolynomial.eval x g = 0) :
    ∀ x ∈ L_k k, MvPolynomial.eval x g = 0 := by
  have hmu_zero : ∀ t : Fin k → ℂ, applyMu k t (fun y => MvPolynomial.eval (pack y) g) = 0 := by
    intro t
    have hsum : (fun y : Fin k → Fin 4 → ℂ => MvPolynomial.eval (pack y) g) =
        fun y => ∑ d ∈ g.support, MvPolynomial.eval (pack y) (MvPolynomial.monomial d (g.coeff d)) := by
      ext y
      conv_lhs => rw [MvPolynomial.as_sum g]
      rw [map_sum]
    rw [hsum, applyMu_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdeg_sum : ∑ j : Fin k, (blockDeg d j).sum (fun _ e => e) < 3 * k := by
      rw [sum_blockDeg_eq]
      exact (MvPolynomial.le_totalDegree hd).trans_lt hg
    have hpig : ∃ j₀ : Fin k, (blockDeg d j₀).sum (fun _ e => e) ≤ 2 := by
      by_contra h
      push Not at h
      have hge : 3 * k ≤ ∑ j : Fin k, (blockDeg d j).sum (fun _ e => e) := by
        calc 3 * k = ∑ _j : Fin k, 3 := by simp [mul_comm]
          _ ≤ ∑ j : Fin k, (blockDeg d j).sum (fun _ e => e) := Finset.sum_le_sum fun j _ => h j
      omega
    rcases hpig with ⟨j₀, hj₀⟩
    have hmon_fun : (fun y : Fin k → Fin 4 → ℂ =>
        MvPolynomial.eval (pack y) (MvPolynomial.monomial d (g.coeff d))) =
        fun y => g.coeff d * ∏ j : Fin k, MvPolynomial.eval (y j) (MvPolynomial.monomial (blockDeg d j) (1 : ℂ)) :=
      funext fun y => eval_pack_monomial y d (g.coeff d)
    rw [hmon_fun, applyMu_smul,
      applyMu_prod k t (fun j z => MvPolynomial.eval z (MvPolynomial.monomial (blockDeg d j) (1 : ℂ)))]
    have hfac0 : mu (t j₀) (fun z => MvPolynomial.eval z (MvPolynomial.monomial (blockDeg d j₀) (1 : ℂ))) = 0 := by
      refine mu_eval_deg_le_two (t j₀) _ ?_
      unfold MvPolynomial.totalDegree
      refine Finset.sup_le fun b hb => ?_
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
      exact hj₀
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hfac0, mul_zero]
  have hev_t : ∀ t : Fin k → ℂ, MvPolynomial.eval (pack fun j => linePt (t j)) g = 0 := by
    intro t
    have h0 := hmu_zero t
    rw [applyMu_eq_eval_L_of_vanishes_lower k t _ ?_] at h0
    · exact h0
    · intro y hyV ⟨j₀, hj₀⟩
      refine hlow (pack y) ⟨(mem_V_k_iff _).mpr fun j => by simpa [block_pack] using hyV j, ?_⟩
      intro hyL
      exact P₀_disjoint_L₀ (y j₀) hj₀ (by simpa [block_pack] using hyL j₀)
  intro x hxL
  have hx_param : ∀ j : Fin k, ∃ t : ℂ, block x j = linePt t :=
    fun j => (mem_L₀_iff (block x j)).mp (hxL j)
  choose t ht using hx_param
  have hpx : pack (fun j => linePt (t j)) = x := by
    have hfun : (fun j => linePt (t j)) = block x := funext fun j => (ht j).symm
    rw [hfun, pack_block]
  rw [← hpx]
  exact hev_t t

/-! ### Part D: Subproducts, Zariski dimension of `V_k`, and `OMA.disproof` -/

private lemma mvPolynomial_exists_eval_ne_zero :
    ∀ (m : ℕ) (p : MvPolynomial (Fin m) ℂ), p ≠ 0 →
      ∃ t : Fin m → ℂ, MvPolynomial.eval t p ≠ 0
  | 0, p, hp => by
    refine ⟨finZeroElim, fun h => hp ?_⟩
    have hsum : p = MvPolynomial.C (p.coeff 0) := by
      apply MvPolynomial.ext
      intro d
      have hd : d = 0 := by ext i; exact Fin.elim0 i
      subst hd
      simp [MvPolynomial.coeff_C]
    have hc : p.coeff 0 = 0 := by rwa [hsum, MvPolynomial.eval_C] at h
    rw [hsum, hc, map_zero]
  | m + 1, p, hp => by
    let P : Polynomial (MvPolynomial (Fin m) ℂ) := MvPolynomial.finSuccEquiv ℂ m p
    have hP : P ≠ 0 := fun h0 => hp ((MvPolynomial.finSuccEquiv ℂ m).injective (by simpa [P] using h0))
    have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    rcases mvPolynomial_exists_eval_ne_zero m P.leadingCoeff hlc with ⟨t', ht'⟩
    let Q : Polynomial ℂ := P.map (MvPolynomial.eval t')
    have hQ : Q ≠ 0 := by
      intro hQ0
      have hc := congrArg (fun f : Polynomial ℂ => f.coeff P.natDegree) hQ0
      simp only [Q, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact ht' hc
    rcases (Set.infinite_univ.sdiff Q.roots.toFinset.finite_toSet).nonempty with ⟨c, _, hc⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot] at hc
    refine ⟨Fin.cons c t', ?_⟩
    have heval_eq :
        ((Polynomial.evalRingHom c).comp
          ((Polynomial.mapRingHom (MvPolynomial.eval t')).comp
            (MvPolynomial.finSuccEquiv ℂ m).toRingHom)) p = MvPolynomial.eval (Fin.cons c t') p := by
      have hhom :
          (Polynomial.evalRingHom c).comp
            ((Polynomial.mapRingHom (MvPolynomial.eval t')).comp
              (MvPolynomial.finSuccEquiv ℂ m).toRingHom) = MvPolynomial.eval (Fin.cons c t') := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [MvPolynomial.finSuccEquiv_apply]
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [MvPolynomial.finSuccEquiv_X_zero]
          · simp [MvPolynomial.finSuccEquiv_X_succ]
      exact congrFun (congrArg DFunLike.coe hhom) p
    rw [← heval_eq]
    exact hc

private def subProd (k : ℕ) (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ) :
    Set (Fin (4 * k) → ℂ) :=
  {x | (∀ j ∈ I, block x j ∈ L₀) ∧ (∀ j ∉ I, block x j = q j)}

private lemma subProd_univ_eq_L_k (k : ℕ) (q : Fin k → Fin 4 → ℂ) :
    subProd k Finset.univ q = L_k k := by
  ext x
  simp [subProd, L_k]

private noncomputable def subProdEqs (k : ℕ) (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ) :
    Set (MvPolynomial (Fin (4 * k)) ℂ) :=
  {f | (∃ j ∈ I, f = liftBlock j (MvPolynomial.X 0) ∨ f = liftBlock j (MvPolynomial.X 1) ∨
          f = liftBlock j (MvPolynomial.X 2)) ∨
        (∃ (j : Fin k) (r : Fin 4), j ∉ I ∧
          f = MvPolynomial.X (blockVar j r) - MvPolynomial.C (q j r))}

private lemma subProd_eq_zeroLocus (k : ℕ) (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ) :
    subProd k I q = zeroLocus (subProdEqs k I q) := by
  ext x
  constructor
  · rintro ⟨hL, hQ⟩ f (⟨j, hj, rfl | rfl | rfl⟩ | ⟨j, r, hj, rfl⟩)
    · simpa [liftBlock, MvPolynomial.eval_rename, block] using (hL j hj).1
    · simpa [liftBlock, MvPolynomial.eval_rename, block] using (hL j hj).2.1
    · simpa [liftBlock, MvPolynomial.eval_rename, block] using (hL j hj).2.2
    · have := congrFun (hQ j hj) r
      simpa [block, sub_eq_zero] using this
  · intro hx
    refine ⟨fun j hj => ⟨?_, ?_, ?_⟩, fun j hj => funext fun r => ?_⟩
    · simpa [liftBlock, MvPolynomial.eval_rename, block] using hx _ (Or.inl ⟨j, hj, Or.inl rfl⟩)
    · simpa [liftBlock, MvPolynomial.eval_rename, block] using hx _ (Or.inl ⟨j, hj, Or.inr (Or.inl rfl)⟩)
    · simpa [liftBlock, MvPolynomial.eval_rename, block] using hx _ (Or.inl ⟨j, hj, Or.inr (Or.inr rfl)⟩)
    · have h0 := hx _ (Or.inr ⟨j, r, hj, rfl⟩)
      simpa [block, sub_eq_zero] using h0

private lemma isClosed_subProd {k : ℕ} (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ) :
    @IsClosed _ (zariskiTopology (4 * k)) (subProd k I q) := by
  rw [subProd_eq_zeroLocus]
  exact isClosed_zeroLocus _

private noncomputable def embedPt {k : ℕ} (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ)
    (t : Fin I.card → ℂ) : Fin (4 * k) → ℂ :=
  pack fun j =>
    if hj : j ∈ I then linePt (t ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩)) else q j

private lemma embedPt_mem_subProd {k : ℕ} (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ)
    (t : Fin I.card → ℂ) : embedPt I q t ∈ subProd k I q := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · simp [embedPt, block_pack, hj, L₀, linePt]
  · simp [embedPt, block_pack, hj]

private noncomputable def unembedPt {k : ℕ} (I : Finset (Fin k)) (x : Fin (4 * k) → ℂ) :
    Fin I.card → ℂ :=
  fun idx => block x ((I.orderIsoOfFin rfl idx).1) 3

private lemma embedPt_unembedPt {k : ℕ} {I : Finset (Fin k)} {q : Fin k → Fin 4 → ℂ}
    {x : Fin (4 * k) → ℂ} (hx : x ∈ subProd k I q) :
    embedPt I q (unembedPt I x) = x := by
  have hb : ∀ j : Fin k,
      (if hj : j ∈ I then linePt (unembedPt I x ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩)) else q j) =
        block x j := by
    intro j
    by_cases hj : j ∈ I
    · rw [dif_pos hj]
      unfold unembedPt
      have hidx : (I.orderIsoOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩)).1 = j := by
        rw [OrderIso.apply_symm_apply]
      rw [hidx]
      rcases (mem_L₀_iff (block x j)).mp (hx.1 j hj) with ⟨t, ht⟩
      rw [ht]
      simp [linePt]
    · rw [dif_neg hj]
      exact (hx.2 j hj).symm
  unfold embedPt
  rw [funext hb, pack_block]

private noncomputable def restrictPoly {k : ℕ} (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ) :
    MvPolynomial (Fin (4 * k)) ℂ →ₐ[ℂ] MvPolynomial (Fin I.card) ℂ :=
  MvPolynomial.aeval fun a =>
    let j : Fin k := ⟨a.1 / 4, by omega⟩
    let r : Fin 4 := ⟨a.1 % 4, by omega⟩
    if hj : j ∈ I then
      if r = 3 then MvPolynomial.X ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩) else 0
    else
      MvPolynomial.C (q j r)

private lemma eval_embedPt {k : ℕ} (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ)
    (f : MvPolynomial (Fin (4 * k)) ℂ) (t : Fin I.card → ℂ) :
    MvPolynomial.eval (embedPt I q t) f = MvPolynomial.eval t (restrictPoly I q f) := by
  unfold restrictPoly
  have hhom :
      (MvPolynomial.eval t).comp (MvPolynomial.aeval fun a =>
        let j : Fin k := ⟨a.1 / 4, by omega⟩
        let r : Fin 4 := ⟨a.1 % 4, by omega⟩
        if hj : j ∈ I then
          if r = 3 then MvPolynomial.X ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩) else 0
        else
          MvPolynomial.C (q j r)).toRingHom = MvPolynomial.eval (embedPt I q t) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro a
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, MvPolynomial.eval_X]
      dsimp only [embedPt, pack]
      split_ifs with hj hr
      · simp [linePt, hr]
      · simp only [map_zero, linePt]
        have hne : a.1 % 4 ≠ 3 := fun h => hr (Fin.ext h)
        rcases (show a.1 % 4 = 0 ∨ a.1 % 4 = 1 ∨ a.1 % 4 = 2 by omega) with hm | hm | hm
        · have h0 : (⟨a.1 % 4, by omega⟩ : Fin 4) = 0 := Fin.ext hm
          rw [h0]; rfl
        · have h1 : (⟨a.1 % 4, by omega⟩ : Fin 4) = 1 := Fin.ext hm
          rw [h1]; rfl
        · have h2 : (⟨a.1 % 4, by omega⟩ : Fin 4) = 2 := Fin.ext hm
          rw [h2]; rfl
      · simp
  exact (congrFun (congrArg DFunLike.coe hhom) f).symm

private noncomputable def liftFromSub {k : ℕ} (I : Finset (Fin k)) :
    MvPolynomial (Fin I.card) ℂ →ₐ[ℂ] MvPolynomial (Fin (4 * k)) ℂ :=
  MvPolynomial.rename fun idx => blockVar (I.orderIsoOfFin rfl idx).1 3

private lemma eval_embedPt_liftFromSub {k : ℕ} (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ)
    (p : MvPolynomial (Fin I.card) ℂ) (t : Fin I.card → ℂ) :
    MvPolynomial.eval (embedPt I q t) (liftFromSub I p) = MvPolynomial.eval t p := by
  unfold liftFromSub
  rw [MvPolynomial.eval_rename]
  refine congrArg (fun f => MvPolynomial.eval f p) (funext fun idx => ?_)
  have hidx_lt : (I.orderIsoOfFin rfl idx).1.1 < k := (I.orderIsoOfFin rfl idx).1.2
  have h1 : (⟨(blockVar (I.orderIsoOfFin rfl idx).1 3).1 / 4, by omega⟩ : Fin k) =
      (I.orderIsoOfFin rfl idx).1 := Fin.ext (by dsimp only [blockVar]; omega)
  have h2 : (⟨(blockVar (I.orderIsoOfFin rfl idx).1 3).1 % 4, by omega⟩ : Fin 4) = 3 :=
    Fin.ext (by dsimp only [blockVar]; omega)
  dsimp only [Function.comp_def, embedPt, pack]
  rw [h1, h2, dif_pos (I.orderIsoOfFin rfl idx).2]
  have hsymm : (I.orderIsoOfFin rfl).symm ⟨(I.orderIsoOfFin rfl idx).1, (I.orderIsoOfFin rfl idx).2⟩ = idx :=
    (I.orderIsoOfFin rfl).symm_apply_apply idx
  rw [hsymm]
  simp [linePt]

private lemma isIrreducible_subProd {k : ℕ} (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ) :
    @IsIrreducible _ (zariskiTopology (4 * k)) (subProd k I q) := by
  let _ := zariskiTopology (4 * k)
  refine ⟨⟨embedPt I q 0, embedPt_mem_subProd I q 0⟩, ?_⟩
  intro U₁ U₂ hU₁ hU₂ ⟨x₁, hx₁S, hx₁U⟩ ⟨x₂, hx₂S, hx₂U⟩
  rcases hU₁ with ⟨S₁, hS₁⟩
  rcases hU₂ with ⟨S₂, hS₂⟩
  have h1 : x₁ ∉ zeroLocus S₁ := by rw [← hS₁]; exact Set.notMem_compl_iff.mpr hx₁U
  have h2 : x₂ ∉ zeroLocus S₂ := by rw [← hS₂]; exact Set.notMem_compl_iff.mpr hx₂U
  simp only [zeroLocus, Set.mem_ofPred_eq, not_forall] at h1 h2
  rcases h1 with ⟨f₁, hf₁S, hf₁nz⟩
  rcases h2 with ⟨f₂, hf₂S, hf₂nz⟩
  have hp1 : restrictPoly I q f₁ ≠ 0 := by
    intro h0
    apply hf₁nz
    rw [← embedPt_unembedPt hx₁S, eval_embedPt, h0, map_zero]
  have hp2 : restrictPoly I q f₂ ≠ 0 := by
    intro h0
    apply hf₂nz
    rw [← embedPt_unembedPt hx₂S, eval_embedPt, h0, map_zero]
  rcases mvPolynomial_exists_eval_ne_zero I.card (restrictPoly I q f₁ * restrictPoly I q f₂)
      (mul_ne_zero hp1 hp2) with ⟨t, ht⟩
  rw [map_mul, mul_ne_zero_iff] at ht
  refine ⟨embedPt I q t, embedPt_mem_subProd I q t, ?_, ?_⟩
  · by_contra hc
    have hzc : embedPt I q t ∈ zeroLocus S₁ := by rw [← hS₁]; exact hc
    exact ht.1 (by rw [← eval_embedPt]; exact hzc f₁ hf₁S)
  · by_contra hc
    have hzc : embedPt I q t ∈ zeroLocus S₂ := by rw [← hS₂]; exact hc
    exact ht.2 (by rw [← eval_embedPt]; exact hzc f₂ hf₂S)

private noncomputable def subIdeal {k : ℕ} (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ)
    (C : Set (Fin (4 * k) → ℂ)) : Ideal (MvPolynomial (Fin I.card) ℂ) where
  carrier := {p | ∀ t : Fin I.card → ℂ, embedPt I q t ∈ C → MvPolynomial.eval t p = 0}
  zero_mem' _ _ := map_zero _
  add_mem' ha hb t ht := by simp [ha t ht, hb t ht]
  smul_mem' r a ha t ht := by simp [smul_eq_mul, ha t ht]

private noncomputable def subPrime {k : ℕ} (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ)
    (C : IrredClosed (subProd k I q)) : PrimeSpectrum (MvPolynomial (Fin I.card) ℂ) :=
  ⟨subIdeal I q C.1, by
    refine ⟨?_, ?_⟩
    · rw [ne_eq, Ideal.eq_top_iff_one]
      intro h1
      rcases @IsIrreducible.nonempty _ (zariskiTopology (4 * k)) _ C.2.2.2 with ⟨z, hzC⟩
      have h1_eval := h1 (unembedPt I z) (by rw [embedPt_unembedPt (C.2.1 hzC)]; exact hzC)
      simp at h1_eval
    · intro p₁ p₂ hmul
      have hsub : C.1 ⊆ zeroLocus {liftFromSub I p₁} ∪ zeroLocus {liftFromSub I p₂} := by
        intro z hzC
        have hz_eq := embedPt_unembedPt (C.2.1 hzC)
        have h0 := hmul (unembedPt I z) (by rw [hz_eq]; exact hzC)
        rw [map_mul, mul_eq_zero] at h0
        rcases h0 with h1 | h2
        · left
          intro f hf
          rw [Set.mem_singleton_iff.mp hf, ← hz_eq, eval_embedPt_liftFromSub]
          exact h1
        · right
          intro f hf
          rw [Set.mem_singleton_iff.mp hf, ← hz_eq, eval_embedPt_liftFromSub]
          exact h2
      rcases irredClosed_closed_split C.2.2.2 (isClosed_zeroLocus _) (isClosed_zeroLocus _) hsub with
        hL | hR
      · left
        intro t ht
        have h0 := hL ht (liftFromSub I p₁) (Set.mem_singleton _)
        rwa [eval_embedPt_liftFromSub] at h0
      · right
        intro t ht
        have h0 := hR ht (liftFromSub I p₂) (Set.mem_singleton _)
        rwa [eval_embedPt_liftFromSub] at h0⟩

private lemma subPrime_strictAnti {k : ℕ} (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ)
    {C₁ C₂ : IrredClosed (subProd k I q)} (hlt : C₁ < C₂) :
    subPrime I q C₂ < subPrime I q C₁ := by
  refine lt_of_le_of_ne ?_ ?_
  · intro p hp t ht
    exact hp t (hlt.le ht)
  · intro heq
    have hid : subIdeal I q C₂.1 = subIdeal I q C₁.1 := congrArg PrimeSpectrum.asIdeal heq
    have hnot : ¬ C₂.1 ⊆ C₁.1 := fun hsub => ne_of_lt hlt (Subtype.ext (Set.Subset.antisymm hlt.le hsub))
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨z, hz2, hz1⟩
    rcases (isClosed_iff_zeroLocus C₁.1).mp C₁.2.2.1 with ⟨S, hS⟩
    have hnz : z ∉ zeroLocus S := by rw [← hS]; exact hz1
    simp only [zeroLocus, Set.mem_ofPred_eq, not_forall] at hnz
    rcases hnz with ⟨f, hfS, hfz⟩
    have hmem1 : restrictPoly I q f ∈ subIdeal I q C₁.1 := by
      intro t ht
      rw [← eval_embedPt, hS] at *
      exact ht f hfS
    rw [← hid] at hmem1
    exact hfz (by
      rw [← embedPt_unembedPt (C₂.2.1 hz2), eval_embedPt]
      exact hmem1 _ (by rw [embedPt_unembedPt (C₂.2.1 hz2)]; exact hz2))

private lemma closedDim_subProd_le {k : ℕ} (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ) :
    closedDim (subProd k I q) ≤ (I.card : WithBot ℕ∞) := by
  have hdimR : ringKrullDim (MvPolynomial (Fin I.card) ℂ) = (I.card : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    simp
  rw [← hdimR, ringKrullDim]
  have : Nonempty (IrredClosed (subProd k I q)) :=
    ⟨⟨subProd k I q, Set.Subset.rfl, isClosed_subProd I q, isIrreducible_subProd I q⟩⟩
  have : Nonempty (PrimeSpectrum (MvPolynomial (Fin I.card) ℂ)) :=
    ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  unfold closedDim
  rw [Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length, WithBot.coe_le_coe]
  refine iSup_le fun c => ?_
  let c' : LTSeries (PrimeSpectrum (MvPolynomial (Fin I.card) ℂ)) :=
    ⟨c.length, fun i => subPrime I q (c (Fin.rev i)), fun i => by
      have hrev : Fin.rev i.succ < Fin.rev i.castSucc := by
        simp only [Fin.lt_def, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
        omega
      exact subPrime_strictAnti I q (c.strictMono hrev)⟩
  have hlen : (c.length : ℕ∞) = (c'.length : ℕ∞) := rfl
  rw [hlen]
  exact le_iSup (fun d : LTSeries (PrimeSpectrum (MvPolynomial (Fin I.card) ℂ)) => (d.length : ℕ∞)) c'

private lemma closedDim_L_k_ge (k : ℕ) :
    (k : WithBot ℕ∞) ≤ closedDim (L_k k) := by
  let C_chain : Fin (k + 1) → IrredClosed (L_k k) := fun r =>
    ⟨subProd k (Finset.univ.filter fun j : Fin k => j.1 < r.1) (fun _ => linePt 0),
      fun x hx => by
        intro j
        by_cases hj : j.1 < r.1
        · exact hx.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        · rw [hx.2 j (by simp [hj])]; simp [L₀, linePt],
      isClosed_subProd _ _, isIrreducible_subProd _ _⟩
  have hstep : ∀ i : Fin k, C_chain i.castSucc < C_chain i.succ := by
    intro i
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      refine ⟨fun j hj => ?_, fun j hj => hx.2 j ?_⟩
      · rw [Finset.mem_filter] at hj
        by_cases hlt : j.1 < i.castSucc.1
        · exact hx.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        · rw [hx.2 j (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt)]
          simp [L₀, linePt]
      · intro hj'
        apply hj
        rw [Finset.mem_filter] at hj' ⊢
        exact ⟨Finset.mem_univ _, by simp only [Fin.val_castSucc, Fin.val_succ] at *; omega⟩
    · intro heq
      let w : Fin (4 * k) → ℂ := pack fun j => if j.1 = i.1 then linePt 1 else linePt 0
      have hw_succ : w ∈ (C_chain i.succ).1 := by
        refine ⟨fun j _ => ?_, fun j _ => ?_⟩
        · dsimp only [w]
          rw [block_pack]
          split_ifs <;> simp [L₀, linePt]
        · dsimp only [w]
          rw [block_pack]
          split_ifs with hji
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, not_lt] at *
            exfalso; omega
          · rfl
      have hw_cast : w ∈ (C_chain i.castSucc).1 := by rwa [heq]
      have hnot : ¬ i ∈ Finset.univ.filter (fun j : Fin k => j.1 < i.castSucc.1) := by
        simp [Fin.val_castSucc]
      have hbad := hw_cast.2 i hnot
      have hw_i : block w i = linePt 1 := by simp [w, block_pack]
      rw [hw_i] at hbad
      have h10 := congrFun hbad 3
      simp [linePt] at h10
  let series : LTSeries (IrredClosed (L_k k)) := ⟨k, C_chain, hstep⟩
  have : Nonempty (IrredClosed (L_k k)) := ⟨C_chain 0⟩
  unfold closedDim
  rw [Order.krullDim_eq_iSup_length]
  change ((k : ℕ∞) : WithBot ℕ∞) ≤ ((⨆ c : LTSeries (IrredClosed (L_k k)), (c.length : ℕ∞) : ℕ∞) : WithBot ℕ∞)
  rw [WithBot.coe_le_coe]
  have hlen : (series.length : ℕ∞) = (k : ℕ∞) := rfl
  rw [← hlen]
  exact le_iSup (fun c : LTSeries (IrredClosed (L_k k)) => (c.length : ℕ∞)) series

private lemma closedDim_mono {n : ℕ} {U V : Set (Fin n → ℂ)}
    (hU : Nonempty (IrredClosed U)) (hUV : U ⊆ V) :
    closedDim U ≤ closedDim V := by
  have hV : Nonempty (IrredClosed V) := ⟨⟨hU.some.1, hU.some.2.1.trans hUV, hU.some.2.2⟩⟩
  unfold closedDim
  rw [Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length, WithBot.coe_le_coe]
  refine iSup_le fun c => ?_
  let c' : LTSeries (IrredClosed V) :=
    ⟨c.length, fun i => ⟨(c i).1, (c i).2.1.trans hUV, (c i).2.2⟩, fun i => c.step i⟩
  have hlen : (c.length : ℕ∞) = (c'.length : ℕ∞) := rfl
  rw [hlen]
  exact le_iSup (fun d : LTSeries (IrredClosed V) => (d.length : ℕ∞)) c'

private lemma isClosed_biUnion_finset {n : ℕ} {α : Type*} (s : Finset α)
    (F : α → Set (Fin n → ℂ)) (hF : ∀ a ∈ s, @IsClosed _ (zariskiTopology n) (F a)) :
    @IsClosed _ (zariskiTopology n) (⋃ a ∈ s, F a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty]
    exact @isClosed_empty _ (zariskiTopology n)
  | insert a s _ hs =>
    have hsub : ∀ b ∈ s, @IsClosed _ (zariskiTopology n) (F b) := fun b hb =>
      hF b (Finset.mem_insert_of_mem hb)
    rw [Finset.set_biUnion_insert, ← @isOpen_compl_iff _ _ (zariskiTopology n), Set.compl_union]
    exact (zariskiTopology n).isOpen_inter _ _
      (hF a (Finset.mem_insert_self a s)).isOpen_compl
      (hs hsub).isOpen_compl

private lemma irredClosed_biUnion_finset_split {n : ℕ} {α : Type*} (s : Finset α)
    (C : Set (Fin n → ℂ)) (F : α → Set (Fin n → ℂ))
    (hCi : @IsIrreducible _ (zariskiTopology n) C)
    (hF : ∀ a ∈ s, @IsClosed _ (zariskiTopology n) (F a))
    (hsub : C ⊆ ⋃ a ∈ s, F a) : ∃ a ∈ s, C ⊆ F a := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty] at hsub
    rcases @IsIrreducible.nonempty _ (zariskiTopology n) _ hCi with ⟨x, hx⟩
    exact absurd (hsub hx) (Set.notMem_empty x)
  | insert a s _ hs =>
    rw [Finset.set_biUnion_insert] at hsub
    have haC : @IsClosed _ (zariskiTopology n) (F a) := hF a (Finset.mem_insert_self a s)
    have hsC : @IsClosed _ (zariskiTopology n) (⋃ b ∈ s, F b) :=
      isClosed_biUnion_finset s F fun b hb => hF b (Finset.mem_insert_of_mem hb)
    rcases irredClosed_closed_split hCi haC hsC hsub with hL | hR
    · exact ⟨a, Finset.mem_insert_self a s, hL⟩
    · rcases hs (fun b hb => hF b (Finset.mem_insert_of_mem hb)) hR with ⟨b, hbs, hbC⟩
      exact ⟨b, Finset.mem_insert_of_mem hbs, hbC⟩

private lemma isClosed_block_L₀ {k : ℕ} (j : Fin k) :
    @IsClosed _ (zariskiTopology (4 * k)) {x | block x j ∈ L₀} := by
  have heq : {x : Fin (4 * k) → ℂ | block x j ∈ L₀} =
      zeroLocus {liftBlock j (MvPolynomial.X 0), liftBlock j (MvPolynomial.X 1),
        liftBlock j (MvPolynomial.X 2)} := by
    ext x
    simp [L₀, zeroLocus, liftBlock, block]
  rw [heq]
  exact isClosed_zeroLocus _

private lemma isClosed_block_eq {k : ℕ} (j : Fin k) (p : Fin 4 → ℂ) :
    @IsClosed _ (zariskiTopology (4 * k)) {x | block x j = p} := by
  have heq : {x : Fin (4 * k) → ℂ | block x j = p} =
      zeroLocus (Set.range fun r : Fin 4 => MvPolynomial.X (blockVar j r) - MvPolynomial.C (p r)) := by
    ext x
    simp only [Set.mem_ofPred_eq, zeroLocus, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
    constructor
    · intro h r; exact congrFun h r
    · intro h; exact funext h
  rw [heq]
  exact isClosed_zeroLocus _

private lemma irredClosed_V_k_dichotomy {k : ℕ} {C : Set (Fin (4 * k) → ℂ)}
    (hCV : C ⊆ V_k k) (hCi : @IsIrreducible _ (zariskiTopology (4 * k)) C) :
    ∃ (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ),
      (∀ j ∉ I, q j ∈ P₀) ∧ C ⊆ subProd k I q := by
  classical
  have hcoord : ∀ j : Fin k, (C ⊆ {x | block x j ∈ L₀}) ∨ ∃ p ∈ P₀, C ⊆ {x | block x j = p} := by
    intro j
    have hsub : C ⊆ {x | block x j ∈ L₀} ∪ ⋃ p ∈ P₀_finite.toFinset, {x | block x j = p} := by
      intro x hx
      have hxV : block x j ∈ V₀ := (mem_V_k_iff x).mp (hCV hx) j
      rw [V₀_eq_L₀_union_P₀] at hxV
      rcases hxV with hxL | hxP
      · exact Or.inl hxL
      · right
        exact Set.mem_biUnion (P₀_finite.mem_toFinset.mpr hxP) rfl
    have hPcl : @IsClosed _ (zariskiTopology (4 * k))
        (⋃ p ∈ P₀_finite.toFinset, {x | block x j = p}) :=
      isClosed_biUnion_finset _ _ fun p _ => isClosed_block_eq j p
    rcases irredClosed_closed_split hCi (isClosed_block_L₀ j) hPcl hsub with hL | hR
    · exact Or.inl hL
    · rcases irredClosed_biUnion_finset_split P₀_finite.toFinset C (fun p => {x | block x j = p})
          hCi (fun p _ => isClosed_block_eq j p) hR with ⟨p, hp, hCp⟩
      exact Or.inr ⟨p, P₀_finite.mem_toFinset.mp hp, hCp⟩
  let I : Finset (Fin k) := Finset.univ.filter fun j => ∀ x ∈ C, block x j ∈ L₀
  have hq_ex : ∀ j : Fin k, ∃ p : Fin 4 → ℂ, (j ∉ I → p ∈ P₀ ∧ ∀ x ∈ C, block x j = p) := by
    intro j
    by_cases hj : j ∈ I
    · exact ⟨pA, fun hn => absurd hj hn⟩
    · have hnotL : ¬ C ⊆ {x | block x j ∈ L₀} := by
        intro hsub
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩)
      rcases (hcoord j).resolve_left hnotL with ⟨p, hpP, hCp⟩
      exact ⟨p, fun _ => ⟨hpP, hCp⟩⟩
  choose q hq using hq_ex
  refine ⟨I, q, fun j hj => (hq j hj).1, fun x hx => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · exact (Finset.mem_filter.mp hj).2 x hx
  · exact (hq j hj).2 x hx

private lemma isIrredComponent_V_k_subProd {k : ℕ} (I : Finset (Fin k)) (q : Fin k → Fin 4 → ℂ)
    (hq : ∀ j ∉ I, q j ∈ P₀) :
    IsIrredComponent (V_k k) (subProd k I q) := by
  have hsubV : subProd k I q ⊆ V_k k := by
    intro x hx
    rw [mem_V_k_iff]
    intro j
    rw [V₀_eq_L₀_union_P₀]
    by_cases hj : j ∈ I
    · exact Or.inl (hx.1 j hj)
    · rw [hx.2 j hj]; exact Or.inr (hq j hj)
  refine ⟨⟨hsubV, isClosed_subProd I q, isIrreducible_subProd I q⟩, ?_⟩
  intro D hCD
  rcases irredClosed_V_k_dichotomy D.2.1 D.2.2.2 with ⟨I', q', hq', hDI'⟩
  intro x hxD
  have hx' := hDI' hxD
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · by_cases hj' : j ∈ I'
    · exact hx'.1 j hj'
    · exfalso
      let w := embedPt I q 0
      have hwD : w ∈ D.1 := hCD (embedPt_mem_subProd I q 0)
      have hwL : block w j ∈ L₀ := (embedPt_mem_subProd I q 0).1 j hj
      have hwP : block w j = q' j := (hDI' hwD).2 j hj'
      exact P₀_disjoint_L₀ (q' j) (hq' j hj') (hwP ▸ hwL)
  · by_cases hj' : j ∈ I'
    · exfalso
      let w := embedPt I q 0
      have hwD : w ∈ D.1 := hCD (embedPt_mem_subProd I q 0)
      have hwL : block w j ∈ L₀ := (hDI' hwD).1 j hj'
      have hwP : block w j = q j := (embedPt_mem_subProd I q 0).2 j hj
      exact P₀_disjoint_L₀ (q j) (hq j hj) (hwP ▸ hwL)
    · have hwD : embedPt I q 0 ∈ D.1 := hCD (embedPt_mem_subProd I q 0)
      have h1 : block (embedPt I q 0) j = q j := (embedPt_mem_subProd I q 0).2 j hj
      have h2 : block (embedPt I q 0) j = q' j := (hDI' hwD).2 j hj'
      rw [hx'.2 j hj', ← h2, h1]

private lemma closedDim_V_k_eq {k : ℕ} (hk : 1 ≤ k) :
    closedDim (V_k k) = closedDim (L_k k) := by
  have hLV : L_k k ⊆ V_k k := by
    rw [← subProd_univ_eq_L_k k (fun _ => pA)]
    exact (isIrredComponent_V_k_subProd Finset.univ (fun _ => pA) (fun _ h => absurd (Finset.mem_univ _) h)).1.1
  have hLcl : @IsClosed _ (zariskiTopology (4 * k)) (L_k k) := by
    rw [← subProd_univ_eq_L_k k (fun _ => pA)]; exact isClosed_subProd _ _
  have hLir : @IsIrreducible _ (zariskiTopology (4 * k)) (L_k k) := by
    rw [← subProd_univ_eq_L_k k (fun _ => pA)]; exact isIrreducible_subProd _ _
  have hLne : Nonempty (IrredClosed (L_k k)) := ⟨⟨L_k k, Set.Subset.rfl, hLcl, hLir⟩⟩
  apply le_antisymm
  · have hVne : Nonempty (IrredClosed (V_k k)) := ⟨⟨L_k k, hLV, hLcl, hLir⟩⟩
    unfold closedDim
    rw [Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length, WithBot.coe_le_coe]
    refine iSup_le fun c => ?_
    let ctop := c ⟨c.length, Nat.lt_succ_self _⟩
    have hlen : (c.length : WithBot ℕ∞) ≤ closedDim ctop.1 := by
      have htop_ne : Nonempty (IrredClosed ctop.1) := ⟨⟨ctop.1, Set.Subset.rfl, ctop.2.2⟩⟩
      unfold closedDim
      rw [Order.krullDim_eq_iSup_length]
      change ((c.length : ℕ∞) : WithBot ℕ∞) ≤
        ((⨆ d : LTSeries (IrredClosed ctop.1), (d.length : ℕ∞) : ℕ∞) : WithBot ℕ∞)
      rw [WithBot.coe_le_coe]
      let c' : LTSeries (IrredClosed ctop.1) :=
        ⟨c.length, fun i => ⟨(c i).1, c.strictMono.monotone (Fin.le_last i), (c i).2.2⟩,
          fun i => c.step i⟩
      have heq_len : (c.length : ℕ∞) = (c'.length : ℕ∞) := rfl
      rw [heq_len]
      exact le_iSup (fun d : LTSeries (IrredClosed ctop.1) => (d.length : ℕ∞)) c'
    have htop_le : closedDim ctop.1 ≤ closedDim (L_k k) := by
      rcases irredClosed_V_k_dichotomy ctop.2.1 ctop.2.2.2 with ⟨I, q, _, hsub⟩
      have hctop_ne : Nonempty (IrredClosed ctop.1) := ⟨⟨ctop.1, Set.Subset.rfl, ctop.2.2⟩⟩
      by_cases hI : I = Finset.univ
      · subst hI
        rw [subProd_univ_eq_L_k] at hsub
        exact closedDim_mono hctop_ne hsub
      · have hcard : I.card ≤ k - 1 := by
          have hlt : I.card < (Finset.univ : Finset (Fin k)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hI⟩)
          rw [Finset.card_fin] at hlt
          omega
        refine (closedDim_mono hctop_ne hsub).trans ((closedDim_subProd_le I q).trans ?_)
        refine le_trans (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))) (closedDim_L_k_ge k)
    have htot := hlen.trans htop_le
    unfold closedDim at htot
    rw [Order.krullDim_eq_iSup_length] at htot
    change ((c.length : ℕ∞) : WithBot ℕ∞) ≤
      ((⨆ d : LTSeries (IrredClosed (L_k k)), (d.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) at htot
    rw [WithBot.coe_le_coe] at htot
    exact htot
  · exact closedDim_mono hLne hLV

private lemma not_isPureDimensional_V_k {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsPureDimensional (V_k k) := by
  intro hpure
  have hL : IsIrredComponent (V_k k) (L_k k) := by
    rw [← subProd_univ_eq_L_k k (fun _ => pA)]
    exact isIrredComponent_V_k_subProd Finset.univ (fun _ => pA) (fun _ h => absurd (Finset.mem_univ _) h)
  have hp : IsIrredComponent (V_k k) (subProd k ∅ (fun _ => pA)) :=
    isIrredComponent_V_k_subProd ∅ (fun _ => pA) (fun _ _ => Or.inl (Or.inl rfl))
  have heq := hpure _ _ hL hp
  have h0 : closedDim (subProd k ∅ (fun _ => pA)) ≤ (0 : WithBot ℕ∞) := by
    simpa using closedDim_subProd_le (k := k) ∅ (fun _ => pA)
  have hge : (k : WithBot ℕ∞) ≤ closedDim (L_k k) := closedDim_L_k_ge k
  rw [heq] at hge
  have hle : ((k : ℕ∞) : WithBot ℕ∞) ≤ ((0 : ℕ∞) : WithBot ℕ∞) := hge.trans h0
  rw [WithBot.coe_le_coe] at hle
  have hk0 : k ≤ 0 := by exact_mod_cast hle
  omega

private lemma lowerUnion_contains_V_k_diff_L_k {k : ℕ} (hk : 1 ≤ k) :
    V_k k \ L_k k ⊆ lowerUnion (V_k k) := by
  classical
  intro x ⟨hxV, hxL⟩
  let I : Finset (Fin k) := Finset.univ.filter fun j => block x j ∈ L₀
  have hIne : I ≠ Finset.univ := by
    intro hI
    apply hxL
    intro j
    have hj : j ∈ I := by rw [hI]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  have hIcard : I.card ≤ k - 1 := by
    have hlt : I.card < (Finset.univ : Finset (Fin k)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hIne⟩)
    rw [Finset.card_fin] at hlt
    omega
  have hqP : ∀ j ∉ I, block x j ∈ P₀ := by
    intro j hj
    have hxVj := (mem_V_k_iff x).mp hxV j
    rw [V₀_eq_L₀_union_P₀] at hxVj
    refine hxVj.resolve_left fun hxLj => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxLj⟩)
  refine ⟨subProd k I (block x), ⟨isIrredComponent_V_k_subProd I (block x) hqP, ?_⟩, ?_⟩
  · have h1 : closedDim (subProd k I (block x)) ≤ ((k - 1 : ℕ) : WithBot ℕ∞) :=
      (closedDim_subProd_le I (block x)).trans (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hIcard))
    have h2 : ((k - 1 : ℕ) : WithBot ℕ∞) < (k : WithBot ℕ∞) :=
      WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega))
    exact h1.trans_lt (h2.trans_le (by rw [closedDim_V_k_eq hk]; exact closedDim_L_k_ge k))
  · exact ⟨fun j hj => (Finset.mem_filter.mp hj).2, fun j _ => rfl⟩

private lemma lowerMaxDim_V_k_le {k : ℕ} (hk : 1 ≤ k) :
    lowerMaxDim (V_k k) ≤ (((k - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  unfold lowerMaxDim
  refine sSup_le ?_
  rintro d ⟨C, ⟨hcomp, hlt⟩, rfl⟩
  rcases irredClosed_V_k_dichotomy hcomp.1.1 hcomp.1.2.2 with ⟨I, q, hqP, hCI⟩
  have hIne : I ≠ Finset.univ := by
    intro hI
    subst hI
    rw [subProd_univ_eq_L_k] at hCI
    have hLcomp : IsIrredComponent (V_k k) (L_k k) := by
      rw [← subProd_univ_eq_L_k k (fun _ => pA)]
      exact isIrredComponent_V_k_subProd Finset.univ (fun _ => pA) (fun _ h => absurd (Finset.mem_univ _) h)
    have hEq : C = L_k k := by
      have hle : (⟨C, hcomp.1⟩ : IrredClosed (V_k k)) ≤ ⟨L_k k, hLcomp.1⟩ := hCI
      exact congrArg Subtype.val (le_antisymm hle (hcomp.2 hle))
    rw [hEq, closedDim_V_k_eq hk] at hlt
    exact lt_irrefl _ hlt
  have hIcard : I.card ≤ k - 1 := by
    have hlt' : I.card < (Finset.univ : Finset (Fin k)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hIne⟩)
    rw [Finset.card_fin] at hlt'
    omega
  have hCne : Nonempty (IrredClosed C) := ⟨⟨C, Set.Subset.rfl, hcomp.1.2⟩⟩
  exact (closedDim_mono hCne hCI).trans
    ((closedDim_subProd_le I q).trans (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hIcard)))

end HigherDimCounterexample

end

end OMA.P_mo_391194

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391194.main) := by
  rintro ⟨degBound, hmain⟩
  let k : ℕ := degBound 2 / 3 + 1
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hdeg : degBound 2 < 3 * k := by omega
  rcases hmain (4 * k) 2 (OMA.P_mo_391194.S_k k) (OMA.P_mo_391194.S_k_deg_le k)
    (OMA.P_mo_391194.not_isPureDimensional_V_k hk) with ⟨T, hTdeg, hsub, hdim⟩
  change OMA.S_mo_391194.lowerUnion (OMA.P_mo_391194.V_k k) ⊆
    OMA.S_mo_391194.zeroLocus T ∩ OMA.P_mo_391194.V_k k at hsub
  change OMA.S_mo_391194.closedDim (OMA.S_mo_391194.zeroLocus T ∩ OMA.P_mo_391194.V_k k) =
    OMA.S_mo_391194.lowerMaxDim (OMA.P_mo_391194.V_k k) at hdim
  have hLW : OMA.P_mo_391194.L_k k ⊆ OMA.S_mo_391194.zeroLocus T := by
    intro x hxL g hgT
    refine OMA.P_mo_391194.vanishes_on_lower_imp_vanishes_on_L_k hk g ((hTdeg g hgT).trans_lt hdeg)
      (fun y hy => ?_) x hxL
    exact (hsub (OMA.P_mo_391194.lowerUnion_contains_V_k_diff_L_k hk hy)).1 g hgT
  have hLV : OMA.P_mo_391194.L_k k ⊆ OMA.P_mo_391194.V_k k := by
    rw [← OMA.P_mo_391194.subProd_univ_eq_L_k k (fun _ => OMA.P_mo_391194.pA)]
    exact (OMA.P_mo_391194.isIrredComponent_V_k_subProd Finset.univ (fun _ => OMA.P_mo_391194.pA)
      (fun _ h => absurd (Finset.mem_univ _) h)).1.1
  have hLne : Nonempty (OMA.S_mo_391194.IrredClosed (OMA.P_mo_391194.L_k k)) := by
    rw [← OMA.P_mo_391194.subProd_univ_eq_L_k k (fun _ => OMA.P_mo_391194.pA)]
    exact ⟨⟨_, Set.Subset.rfl, OMA.P_mo_391194.isClosed_subProd _ _,
      OMA.P_mo_391194.isIrreducible_subProd _ _⟩⟩
  have hle_dim : (k : WithBot ℕ∞) ≤ OMA.S_mo_391194.closedDim (OMA.S_mo_391194.zeroLocus T ∩ OMA.P_mo_391194.V_k k) :=
    (OMA.P_mo_391194.closedDim_L_k_ge k).trans (OMA.P_mo_391194.closedDim_mono hLne (Set.subset_inter hLW hLV))
  rw [hdim] at hle_dim
  have hcontra : ((k : ℕ∞) : WithBot ℕ∞) ≤ (((k - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) :=
    hle_dim.trans (OMA.P_mo_391194.lowerMaxDim_V_k_le hk)
  rw [WithBot.coe_le_coe] at hcontra
  have hk_le : k ≤ k - 1 := by exact_mod_cast hcontra
  omega

