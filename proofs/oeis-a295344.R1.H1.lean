import OMAReductions.R_oeis_a295344_R1

-- Proof of oeis-a295344.R1.H1
-- Credit: @nanami233333

private lemma box_mem_bounds {n : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ (Finset.Icc (0 : ℤ) (2 * (n : ℤ))).product (Finset.Icc (0 : ℤ) (2 * (n : ℤ)))) :
    0 ≤ p.1 ∧ p.1 ≤ 2 * (n : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * (n : ℤ) := by
  simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc] at hp
  omega

private lemma pair_dist_le {n : ℕ} {w : ℝ × ℝ} {p1 p2 : ℤ × ℤ}
    (h1 : ((p1.1 : ℝ) - w.1) ^ 2 + ((p1.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2)
    (h2 : ((p2.1 : ℝ) - w.1) ^ 2 + ((p2.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2) :
    (p1.1 - p2.1) ^ 2 + (p1.2 - p2.2) ^ 2 ≤ ((n : ℤ) * 2) ^ 2 := by
  have hreal : ((p1.1 : ℝ) - (p2.1 : ℝ)) ^ 2 + ((p1.2 : ℝ) - (p2.2 : ℝ)) ^ 2 ≤
      ((n : ℝ) * 2) ^ 2 := by
    nlinarith [sq_nonneg ((p1.1 : ℝ) + (p2.1 : ℝ) - 2 * w.1),
      sq_nonneg ((p1.2 : ℝ) + (p2.2 : ℝ) - 2 * w.2)]
  exact_mod_cast hreal

private def dot3 (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)

private lemma midpoint_triple {n : ℕ} {w : ℝ × ℝ} {p1 p2 p3 : ℤ × ℤ}
    (hb1 : p1 ∈ (Finset.Icc (0 : ℤ) (2 * (n : ℤ))).product (Finset.Icc (0 : ℤ) (2 * (n : ℤ))))
    (hb2 : p2 ∈ (Finset.Icc (0 : ℤ) (2 * (n : ℤ))).product (Finset.Icc (0 : ℤ) (2 * (n : ℤ))))
    (hw1 : ((p1.1 : ℝ) - w.1) ^ 2 + ((p1.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2)
    (hw2 : ((p2.1 : ℝ) - w.1) ^ 2 + ((p2.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2)
    (hdot : dot3 p3 p1 p2 ≤ 0) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 16 * n ^ 2 + 2 ∧
      ∃ u v : ℕ, u ≤ 2 * n * d ∧ v ≤ 2 * n * d ∧
        ((d : ℤ) * p1.1 - u) ^ 2 + ((d : ℤ) * p1.2 - v) ^ 2 ≤ ((n : ℤ) * d) ^ 2 ∧
        ((d : ℤ) * p2.1 - u) ^ 2 + ((d : ℤ) * p2.2 - v) ^ 2 ≤ ((n : ℤ) * d) ^ 2 ∧
        ((d : ℤ) * p3.1 - u) ^ 2 + ((d : ℤ) * p3.2 - v) ^ 2 ≤ ((n : ℤ) * d) ^ 2 := by
  have hp1 := box_mem_bounds hb1
  have hp2 := box_mem_bounds hb2
  have hdiam := pair_dist_le hw1 hw2
  refine ⟨2, by omega, by omega, (p1.1 + p2.1).toNat, (p1.2 + p2.2).toNat, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · have hu : ((p1.1 + p2.1).toNat : ℤ) = p1.1 + p2.1 := Int.toNat_of_nonneg (by omega)
    have hv : ((p1.2 + p2.2).toNat : ℤ) = p1.2 + p2.2 := Int.toNat_of_nonneg (by omega)
    rw [hu, hv]
    push_cast
    nlinarith
  · have hu : ((p1.1 + p2.1).toNat : ℤ) = p1.1 + p2.1 := Int.toNat_of_nonneg (by omega)
    have hv : ((p1.2 + p2.2).toNat : ℤ) = p1.2 + p2.2 := Int.toNat_of_nonneg (by omega)
    rw [hu, hv]
    push_cast
    nlinarith
  · have hu : ((p1.1 + p2.1).toNat : ℤ) = p1.1 + p2.1 := Int.toNat_of_nonneg (by omega)
    have hv : ((p1.2 + p2.2).toNat : ℤ) = p1.2 + p2.2 := Int.toNat_of_nonneg (by omega)
    rw [hu, hv]
    push_cast
    have hid : ((2 : ℤ) * p3.1 - (p1.1 + p2.1)) ^ 2 + ((2 : ℤ) * p3.2 - (p1.2 + p2.2)) ^ 2 =
        (p1.1 - p2.1) ^ 2 + (p1.2 - p2.2) ^ 2 + 4 * dot3 p3 p1 p2 := by
      dsimp [dot3]
      ring
    linarith

private def cdet (p1 p2 p3 : ℤ × ℤ) : ℤ :=
  (p2.1 - p1.1) * (p3.2 - p1.2) - (p2.2 - p1.2) * (p3.1 - p1.1)

private def cU (p1 p2 p3 : ℤ × ℤ) : ℤ :=
  (p1.1 ^ 2 + p1.2 ^ 2) * (p2.2 - p3.2) +
  (p2.1 ^ 2 + p2.2 ^ 2) * (p3.2 - p1.2) +
  (p3.1 ^ 2 + p3.2 ^ 2) * (p1.2 - p2.2)

private def cV (p1 p2 p3 : ℤ × ℤ) : ℤ :=
  -((p1.1 ^ 2 + p1.2 ^ 2) * (p2.1 - p3.1) +
    (p2.1 ^ 2 + p2.2 ^ 2) * (p3.1 - p1.1) +
    (p3.1 ^ 2 + p3.2 ^ 2) * (p1.1 - p2.1))

private def cL1 (p1 p2 p3 : ℤ × ℤ) : ℤ :=
  ((p2.1 - p3.1) ^ 2 + (p2.2 - p3.2) ^ 2) * dot3 p1 p2 p3

private def cL2 (p1 p2 p3 : ℤ × ℤ) : ℤ :=
  ((p3.1 - p1.1) ^ 2 + (p3.2 - p1.2) ^ 2) * dot3 p2 p3 p1

private def cL3 (p1 p2 p3 : ℤ × ℤ) : ℤ :=
  ((p1.1 - p2.1) ^ 2 + (p1.2 - p2.2) ^ 2) * dot3 p3 p1 p2

private lemma cdet_sq (p1 p2 p3 : ℤ × ℤ) :
    cdet p1 p2 p3 ^ 2 =
      dot3 p1 p2 p3 * dot3 p2 p3 p1 +
      dot3 p2 p3 p1 * dot3 p3 p1 p2 +
      dot3 p3 p1 p2 * dot3 p1 p2 p3 := by
  dsimp [cdet, dot3]
  ring

private lemma cL_sum (p1 p2 p3 : ℤ × ℤ) :
    cL1 p1 p2 p3 + cL2 p1 p2 p3 + cL3 p1 p2 p3 = 2 * cdet p1 p2 p3 ^ 2 := by
  dsimp [cL1, cL2, cL3, cdet, dot3]
  ring

private lemma cL_x (p1 p2 p3 : ℤ × ℤ) :
    cL1 p1 p2 p3 * p1.1 + cL2 p1 p2 p3 * p2.1 + cL3 p1 p2 p3 * p3.1 =
      cdet p1 p2 p3 * cU p1 p2 p3 := by
  dsimp [cL1, cL2, cL3, cdet, cU, dot3]
  ring

private lemma cL_y (p1 p2 p3 : ℤ × ℤ) :
    cL1 p1 p2 p3 * p1.2 + cL2 p1 p2 p3 * p2.2 + cL3 p1 p2 p3 * p3.2 =
      cdet p1 p2 p3 * cV p1 p2 p3 := by
  dsimp [cL1, cL2, cL3, cdet, cV, dot3]
  ring

private lemma cR_eq12 (p1 p2 p3 : ℤ × ℤ) :
    (2 * cdet p1 p2 p3 * p1.1 - cU p1 p2 p3) ^ 2 +
      (2 * cdet p1 p2 p3 * p1.2 - cV p1 p2 p3) ^ 2 =
    (2 * cdet p1 p2 p3 * p2.1 - cU p1 p2 p3) ^ 2 +
      (2 * cdet p1 p2 p3 * p2.2 - cV p1 p2 p3) ^ 2 := by
  have hlin : cdet p1 p2 p3 * ((p1.1 ^ 2 + p1.2 ^ 2) - (p2.1 ^ 2 + p2.2 ^ 2)) -
      cU p1 p2 p3 * (p1.1 - p2.1) - cV p1 p2 p3 * (p1.2 - p2.2) = 0 := by
    dsimp [cdet, cU, cV]
    ring
  linear_combination 4 * cdet p1 p2 p3 * hlin

private lemma cR_eq13 (p1 p2 p3 : ℤ × ℤ) :
    (2 * cdet p1 p2 p3 * p1.1 - cU p1 p2 p3) ^ 2 +
      (2 * cdet p1 p2 p3 * p1.2 - cV p1 p2 p3) ^ 2 =
    (2 * cdet p1 p2 p3 * p3.1 - cU p1 p2 p3) ^ 2 +
      (2 * cdet p1 p2 p3 * p3.2 - cV p1 p2 p3) ^ 2 := by
  have hlin : cdet p1 p2 p3 * ((p1.1 ^ 2 + p1.2 ^ 2) - (p3.1 ^ 2 + p3.2 ^ 2)) -
      cU p1 p2 p3 * (p1.1 - p3.1) - cV p1 p2 p3 * (p1.2 - p3.2) = 0 := by
    dsimp [cdet, cU, cV]
    ring
  linear_combination 4 * cdet p1 p2 p3 * hlin

private lemma acute_circumcenter {n : ℕ} {w : ℝ × ℝ} {p1 p2 p3 : ℤ × ℤ}
    (hb1 : p1 ∈ (Finset.Icc (0 : ℤ) (2 * (n : ℤ))).product (Finset.Icc (0 : ℤ) (2 * (n : ℤ))))
    (hb2 : p2 ∈ (Finset.Icc (0 : ℤ) (2 * (n : ℤ))).product (Finset.Icc (0 : ℤ) (2 * (n : ℤ))))
    (hb3 : p3 ∈ (Finset.Icc (0 : ℤ) (2 * (n : ℤ))).product (Finset.Icc (0 : ℤ) (2 * (n : ℤ))))
    (hw1 : ((p1.1 : ℝ) - w.1) ^ 2 + ((p1.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2)
    (hw2 : ((p2.1 : ℝ) - w.1) ^ 2 + ((p2.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2)
    (hw3 : ((p3.1 : ℝ) - w.1) ^ 2 + ((p3.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2)
    (hd1 : 0 < dot3 p1 p2 p3) (hd2 : 0 < dot3 p2 p3 p1) (hd3 : 0 < dot3 p3 p1 p2) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 16 * n ^ 2 + 2 ∧
      ∃ u v : ℕ, u ≤ 2 * n * d ∧ v ≤ 2 * n * d ∧
        ((d : ℤ) * p1.1 - u) ^ 2 + ((d : ℤ) * p1.2 - v) ^ 2 ≤ ((n : ℤ) * d) ^ 2 ∧
        ((d : ℤ) * p2.1 - u) ^ 2 + ((d : ℤ) * p2.2 - v) ^ 2 ≤ ((n : ℤ) * d) ^ 2 ∧
        ((d : ℤ) * p3.1 - u) ^ 2 + ((d : ℤ) * p3.2 - v) ^ 2 ≤ ((n : ℤ) * d) ^ 2 := by
  have hp1 := box_mem_bounds hb1
  have hp2 := box_mem_bounds hb2
  have hp3 := box_mem_bounds hb3
  have hdet2 := cdet_sq p1 p2 p3
  have hLsum := cL_sum p1 p2 p3
  have hLx := cL_x p1 p2 p3
  have hLy := cL_y p1 p2 p3
  have hR12 := cR_eq12 p1 p2 p3
  have hR13 := cR_eq13 p1 p2 p3
  have hdet2_pos : 0 < cdet p1 p2 p3 ^ 2 := by
    rw [hdet2]
    exact add_pos (add_pos (mul_pos hd1 hd2) (mul_pos hd2 hd3)) (mul_pos hd3 hd1)
  have hdet_ne : cdet p1 p2 p3 ≠ 0 := fun h => by simp [h] at hdet2_pos
  have hL1_nn : 0 ≤ cL1 p1 p2 p3 := mul_nonneg (by positivity) hd1.le
  have hL2_nn : 0 ≤ cL2 p1 p2 p3 := mul_nonneg (by positivity) hd2.le
  have hL3_nn : 0 ≤ cL3 p1 p2 p3 := mul_nonneg (by positivity) hd3.le
  let sgn : ℤ := if 0 < cdet p1 p2 p3 then 1 else -1
  have hsgn2 : sgn ^ 2 = 1 := by
    dsimp only [sgn]
    split_ifs <;> norm_num
  let D : ℤ := 2 * cdet p1 p2 p3
  let U : ℤ := cU p1 p2 p3
  let V : ℤ := cV p1 p2 p3
  let D' : ℤ := sgn * D
  let U' : ℤ := sgn * U
  let V' : ℤ := sgn * V
  have hD'_eq : D' = 2 * |cdet p1 p2 p3| := by
    dsimp only [D', D, sgn]
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (le_of_not_gt h)]; ring
  have hD'_pos : 0 < D' := by
    rw [hD'_eq]
    have := abs_pos.mpr hdet_ne
    omega
  have hD'_le : D' ≤ 16 * (n : ℤ) ^ 2 := by
    rw [hD'_eq]
    have ha : |p2.1 - p1.1| ≤ 2 * (n : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hb : |p3.2 - p1.2| ≤ 2 * (n : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hc : |p2.2 - p1.2| ≤ 2 * (n : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hd : |p3.1 - p1.1| ≤ 2 * (n : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hdet_le : |cdet p1 p2 p3| ≤ 8 * (n : ℤ) ^ 2 := by
      calc |cdet p1 p2 p3|
          = |(p2.1 - p1.1) * (p3.2 - p1.2) - (p2.2 - p1.2) * (p3.1 - p1.1)| := rfl
        _ ≤ |(p2.1 - p1.1) * (p3.2 - p1.2)| + |(p2.2 - p1.2) * (p3.1 - p1.1)| := abs_sub _ _
        _ = |p2.1 - p1.1| * |p3.2 - p1.2| + |p2.2 - p1.2| * |p3.1 - p1.1| := by rw [abs_mul, abs_mul]
        _ ≤ (2 * (n : ℤ)) * (2 * (n : ℤ)) + (2 * (n : ℤ)) * (2 * (n : ℤ)) := by gcongr
        _ = 8 * (n : ℤ) ^ 2 := by ring
    omega
  have hD'2 : D' ^ 2 = 4 * cdet p1 p2 p3 ^ 2 := by
    change (sgn * (2 * cdet p1 p2 p3)) ^ 2 = 4 * cdet p1 p2 p3 ^ 2
    linear_combination 4 * cdet p1 p2 p3 ^ 2 * hsgn2
  have hDU' : D' * U' = 2 * (cL1 p1 p2 p3 * p1.1 + cL2 p1 p2 p3 * p2.1 + cL3 p1 p2 p3 * p3.1) := by
    rw [hLx]
    change (sgn * (2 * cdet p1 p2 p3)) * (sgn * cU p1 p2 p3) = 2 * (cdet p1 p2 p3 * cU p1 p2 p3)
    linear_combination 2 * cdet p1 p2 p3 * cU p1 p2 p3 * hsgn2
  have hDV' : D' * V' = 2 * (cL1 p1 p2 p3 * p1.2 + cL2 p1 p2 p3 * p2.2 + cL3 p1 p2 p3 * p3.2) := by
    rw [hLy]
    change (sgn * (2 * cdet p1 p2 p3)) * (sgn * cV p1 p2 p3) = 2 * (cdet p1 p2 p3 * cV p1 p2 p3)
    linear_combination 2 * cdet p1 p2 p3 * cV p1 p2 p3 * hsgn2
  have hU'_nn : 0 ≤ U' := by
    have hprod : 0 ≤ D' * U' := by
      rw [hDU']
      exact mul_nonneg (by norm_num)
        (add_nonneg (add_nonneg (mul_nonneg hL1_nn hp1.1) (mul_nonneg hL2_nn hp2.1))
          (mul_nonneg hL3_nn hp3.1))
    exact nonneg_of_mul_nonneg_right hprod hD'_pos
  have hV'_nn : 0 ≤ V' := by
    have hprod : 0 ≤ D' * V' := by
      rw [hDV']
      exact mul_nonneg (by norm_num)
        (add_nonneg (add_nonneg (mul_nonneg hL1_nn hp1.2.2.1) (mul_nonneg hL2_nn hp2.2.2.1))
          (mul_nonneg hL3_nn hp3.2.2.1))
    exact nonneg_of_mul_nonneg_right hprod hD'_pos
  have hU'_le : U' ≤ 2 * (n : ℤ) * D' := by
    have hmul : D' * U' ≤ D' * (2 * (n : ℤ) * D') := by
      calc D' * U' = 2 * (cL1 p1 p2 p3 * p1.1 + cL2 p1 p2 p3 * p2.1 + cL3 p1 p2 p3 * p3.1) := hDU'
        _ ≤ 2 * (cL1 p1 p2 p3 * (2 * (n : ℤ)) + cL2 p1 p2 p3 * (2 * (n : ℤ)) +
              cL3 p1 p2 p3 * (2 * (n : ℤ))) := by
            gcongr; exact hp1.2.1; exact hp2.2.1; exact hp3.2.1
        _ = 2 * (n : ℤ) * (2 * (cL1 p1 p2 p3 + cL2 p1 p2 p3 + cL3 p1 p2 p3)) := by ring
        _ = 2 * (n : ℤ) * (4 * cdet p1 p2 p3 ^ 2) := by rw [hLsum]; ring
        _ = D' * (2 * (n : ℤ) * D') := by rw [← hD'2]; ring
    exact le_of_mul_le_mul_left hmul hD'_pos
  have hV'_le : V' ≤ 2 * (n : ℤ) * D' := by
    have hmul : D' * V' ≤ D' * (2 * (n : ℤ) * D') := by
      calc D' * V' = 2 * (cL1 p1 p2 p3 * p1.2 + cL2 p1 p2 p3 * p2.2 + cL3 p1 p2 p3 * p3.2) := hDV'
        _ ≤ 2 * (cL1 p1 p2 p3 * (2 * (n : ℤ)) + cL2 p1 p2 p3 * (2 * (n : ℤ)) +
              cL3 p1 p2 p3 * (2 * (n : ℤ))) := by
            gcongr; exact hp1.2.2.2; exact hp2.2.2.2; exact hp3.2.2.2
        _ = 2 * (n : ℤ) * (2 * (cL1 p1 p2 p3 + cL2 p1 p2 p3 + cL3 p1 p2 p3)) := by ring
        _ = 2 * (n : ℤ) * (4 * cdet p1 p2 p3 ^ 2) := by rw [hLsum]; ring
        _ = D' * (2 * (n : ℤ) * D') := by rw [← hD'2]; ring
    exact le_of_mul_le_mul_left hmul hD'_pos
  have hrad : (D * p1.1 - U) ^ 2 + (D * p1.2 - V) ^ 2 ≤ ((n : ℤ) * D') ^ 2 := by
    have hD_neR : (D : ℝ) ≠ 0 := by
      have : D ≠ 0 := by dsimp only [D]; omega
      exact_mod_cast this
    let cx : ℝ := (U : ℝ) / (D : ℝ)
    let cy : ℝ := (V : ℝ) / (D : ℝ)
    let R2 : ℤ := (D * p1.1 - U) ^ 2 + (D * p1.2 - V) ^ 2
    let r2 : ℝ := (R2 : ℝ) / (D : ℝ) ^ 2
    have hr1 : ((p1.1 : ℝ) - cx) ^ 2 + ((p1.2 : ℝ) - cy) ^ 2 = r2 := by
      dsimp only [cx, cy, r2, R2]
      push_cast
      field_simp [hD_neR]
    have hr2 : ((p2.1 : ℝ) - cx) ^ 2 + ((p2.2 : ℝ) - cy) ^ 2 = r2 := by
      have hR12R : ((D * p1.1 - U) ^ 2 + (D * p1.2 - V) ^ 2 : ℝ) =
          ((D * p2.1 - U) ^ 2 + (D * p2.2 - V) ^ 2 : ℝ) := by exact_mod_cast hR12
      dsimp only [cx, cy, r2, R2]
      push_cast
      rw [hR12R]
      field_simp [hD_neR]
    have hr3 : ((p3.1 : ℝ) - cx) ^ 2 + ((p3.2 : ℝ) - cy) ^ 2 = r2 := by
      have hR13R : ((D * p1.1 - U) ^ 2 + (D * p1.2 - V) ^ 2 : ℝ) =
          ((D * p3.1 - U) ^ 2 + (D * p3.2 - V) ^ 2 : ℝ) := by exact_mod_cast hR13
      dsimp only [cx, cy, r2, R2]
      push_cast
      rw [hR13R]
      field_simp [hD_neR]
    have hLxR : (cL1 p1 p2 p3 : ℝ) * (p1.1 : ℝ) + (cL2 p1 p2 p3 : ℝ) * (p2.1 : ℝ) +
        (cL3 p1 p2 p3 : ℝ) * (p3.1 : ℝ) = (cdet p1 p2 p3 : ℝ) * (U : ℝ) := by exact_mod_cast hLx
    have hLyR : (cL1 p1 p2 p3 : ℝ) * (p1.2 : ℝ) + (cL2 p1 p2 p3 : ℝ) * (p2.2 : ℝ) +
        (cL3 p1 p2 p3 : ℝ) * (p3.2 : ℝ) = (cdet p1 p2 p3 : ℝ) * (V : ℝ) := by exact_mod_cast hLy
    have hLsumR : (cL1 p1 p2 p3 : ℝ) + (cL2 p1 p2 p3 : ℝ) + (cL3 p1 p2 p3 : ℝ) =
        2 * (cdet p1 p2 p3 : ℝ) ^ 2 := by exact_mod_cast hLsum
    have hbalx : (cL1 p1 p2 p3 : ℝ) * ((p1.1 : ℝ) - cx) +
        (cL2 p1 p2 p3 : ℝ) * ((p2.1 : ℝ) - cx) +
        (cL3 p1 p2 p3 : ℝ) * ((p3.1 : ℝ) - cx) = 0 := by
      dsimp only [cx, D]
      push_cast
      have hdet_neR : (cdet p1 p2 p3 : ℝ) ≠ 0 := by exact_mod_cast hdet_ne
      field_simp [hdet_neR]
      linear_combination (2 * (cdet p1 p2 p3 : ℝ)) * hLxR - (U : ℝ) * hLsumR
    have hbaly : (cL1 p1 p2 p3 : ℝ) * ((p1.2 : ℝ) - cy) +
        (cL2 p1 p2 p3 : ℝ) * ((p2.2 : ℝ) - cy) +
        (cL3 p1 p2 p3 : ℝ) * ((p3.2 : ℝ) - cy) = 0 := by
      dsimp only [cy, D]
      push_cast
      have hdet_neR : (cdet p1 p2 p3 : ℝ) ≠ 0 := by exact_mod_cast hdet_ne
      field_simp [hdet_neR]
      linear_combination (2 * (cdet p1 p2 p3 : ℝ)) * hLyR - (V : ℝ) * hLsumR
    have hident :
        (cL1 p1 p2 p3 : ℝ) * (((p1.1 : ℝ) - w.1) ^ 2 + ((p1.2 : ℝ) - w.2) ^ 2) +
        (cL2 p1 p2 p3 : ℝ) * (((p2.1 : ℝ) - w.1) ^ 2 + ((p2.2 : ℝ) - w.2) ^ 2) +
        (cL3 p1 p2 p3 : ℝ) * (((p3.1 : ℝ) - w.1) ^ 2 + ((p3.2 : ℝ) - w.2) ^ 2) =
        ((cL1 p1 p2 p3 : ℝ) + (cL2 p1 p2 p3 : ℝ) + (cL3 p1 p2 p3 : ℝ)) *
          (r2 + (cx - w.1) ^ 2 + (cy - w.2) ^ 2) := by
      linear_combination
        (cL1 p1 p2 p3 : ℝ) * hr1 + (cL2 p1 p2 p3 : ℝ) * hr2 + (cL3 p1 p2 p3 : ℝ) * hr3 +
        2 * (cx - w.1) * hbalx + 2 * (cy - w.2) * hbaly
    have hL1R : (0 : ℝ) ≤ cL1 p1 p2 p3 := by exact_mod_cast hL1_nn
    have hL2R : (0 : ℝ) ≤ cL2 p1 p2 p3 := by exact_mod_cast hL2_nn
    have hL3R : (0 : ℝ) ≤ cL3 p1 p2 p3 := by exact_mod_cast hL3_nn
    have hw_sum :
        (cL1 p1 p2 p3 : ℝ) * (((p1.1 : ℝ) - w.1) ^ 2 + ((p1.2 : ℝ) - w.2) ^ 2) +
        (cL2 p1 p2 p3 : ℝ) * (((p2.1 : ℝ) - w.1) ^ 2 + ((p2.2 : ℝ) - w.2) ^ 2) +
        (cL3 p1 p2 p3 : ℝ) * (((p3.1 : ℝ) - w.1) ^ 2 + ((p3.2 : ℝ) - w.2) ^ 2) ≤
        ((cL1 p1 p2 p3 : ℝ) + (cL2 p1 p2 p3 : ℝ) + (cL3 p1 p2 p3 : ℝ)) * (n : ℝ) ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hw1 hL1R
      have hm2 := mul_le_mul_of_nonneg_left hw2 hL2R
      have hm3 := mul_le_mul_of_nonneg_left hw3 hL3R
      linarith
    have hLposR : (0 : ℝ) < (cL1 p1 p2 p3 : ℝ) + (cL2 p1 p2 p3 : ℝ) + (cL3 p1 p2 p3 : ℝ) := by
      have : (0 : ℝ) < (cdet p1 p2 p3 : ℝ) ^ 2 := by exact_mod_cast hdet2_pos
      linarith
    have hr2_le : r2 ≤ (n : ℝ) ^ 2 := by
      have hsq : 0 ≤ (cx - w.1) ^ 2 + (cy - w.2) ^ 2 := by positivity
      have hprod : ((cL1 p1 p2 p3 : ℝ) + (cL2 p1 p2 p3 : ℝ) + (cL3 p1 p2 p3 : ℝ)) *
          (r2 + (cx - w.1) ^ 2 + (cy - w.2) ^ 2) ≤
          ((cL1 p1 p2 p3 : ℝ) + (cL2 p1 p2 p3 : ℝ) + (cL3 p1 p2 p3 : ℝ)) * (n : ℝ) ^ 2 := by
        linarith [hident, hw_sum]
      have hcancel := le_of_mul_le_mul_left hprod hLposR
      linarith
    have hD2R : (D : ℝ) ^ 2 = (D' : ℝ) ^ 2 := by
      have : D ^ 2 = D' ^ 2 := by
        change D ^ 2 = (sgn * D) ^ 2
        linear_combination -(D ^ 2 * hsgn2)
      exact_mod_cast this
    have hR2R : (R2 : ℝ) ≤ ((n : ℝ) * (D' : ℝ)) ^ 2 := by
      have hD2_pos : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
      have hmul : r2 * (D : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (D : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hr2_le hD2_pos.le
      dsimp only [r2] at hmul
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hD_neR), hD2R] at hmul
      linarith
    exact_mod_cast hR2R
  refine ⟨D'.toNat, ?_, ?_, U'.toNat, V'.toNat, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · have hdn : (D'.toNat : ℤ) ≤ 16 * (n : ℤ) ^ 2 := by
      rw [Int.toNat_of_nonneg hD'_pos.le]
      exact hD'_le
    have hdn' : D'.toNat ≤ 16 * n ^ 2 := by exact_mod_cast hdn
    omega
  · have hun : (U'.toNat : ℤ) ≤ (2 * n * D'.toNat : ℕ) := by
      rw [Int.toNat_of_nonneg hU'_nn]
      push_cast
      rw [Int.toNat_of_nonneg hD'_pos.le]
      exact hU'_le
    exact_mod_cast hun
  · have hvn : (V'.toNat : ℤ) ≤ (2 * n * D'.toNat : ℕ) := by
      rw [Int.toNat_of_nonneg hV'_nn]
      push_cast
      rw [Int.toNat_of_nonneg hD'_pos.le]
      exact hV'_le
    exact_mod_cast hvn
  · have hd : (D'.toNat : ℤ) = D' := Int.toNat_of_nonneg hD'_pos.le
    have hu : (U'.toNat : ℤ) = U' := Int.toNat_of_nonneg hU'_nn
    have hv : (V'.toNat : ℤ) = V' := Int.toNat_of_nonneg hV'_nn
    rw [hd, hu, hv]
    have heq : (D' * p1.1 - U') ^ 2 + (D' * p1.2 - V') ^ 2 =
        (D * p1.1 - U) ^ 2 + (D * p1.2 - V) ^ 2 := by
      change (sgn * D * p1.1 - sgn * U) ^ 2 + (sgn * D * p1.2 - sgn * V) ^ 2 = _
      linear_combination ((D * p1.1 - U) ^ 2 + (D * p1.2 - V) ^ 2) * hsgn2
    rw [heq]
    exact hrad
  · have hd : (D'.toNat : ℤ) = D' := Int.toNat_of_nonneg hD'_pos.le
    have hu : (U'.toNat : ℤ) = U' := Int.toNat_of_nonneg hU'_nn
    have hv : (V'.toNat : ℤ) = V' := Int.toNat_of_nonneg hV'_nn
    rw [hd, hu, hv]
    have heq : (D' * p2.1 - U') ^ 2 + (D' * p2.2 - V') ^ 2 =
        (D * p1.1 - U) ^ 2 + (D * p1.2 - V) ^ 2 := by
      rw [hR12]
      change (sgn * D * p2.1 - sgn * U) ^ 2 + (sgn * D * p2.2 - sgn * V) ^ 2 = _
      linear_combination ((D * p2.1 - U) ^ 2 + (D * p2.2 - V) ^ 2) * hsgn2
    rw [heq]
    exact hrad
  · have hd : (D'.toNat : ℤ) = D' := Int.toNat_of_nonneg hD'_pos.le
    have hu : (U'.toNat : ℤ) = U' := Int.toNat_of_nonneg hU'_nn
    have hv : (V'.toNat : ℤ) = V' := Int.toNat_of_nonneg hV'_nn
    rw [hd, hu, hv]
    have heq : (D' * p3.1 - U') ^ 2 + (D' * p3.2 - V') ^ 2 =
        (D * p1.1 - U) ^ 2 + (D * p1.2 - V) ^ 2 := by
      rw [hR13]
      change (sgn * D * p3.1 - sgn * U) ^ 2 + (sgn * D * p3.2 - sgn * V) ^ 2 = _
      linear_combination ((D * p3.1 - U) ^ 2 + (D * p3.2 - V) ^ 2) * hsgn2
    rw [heq]
    exact hrad

theorem OMA.solution : OMA.R_oeis_a295344_R1.H1 := by
  intro n t ht hcard ⟨w, hw⟩
  have hle : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hle with h | h | h | h
  · rw [Finset.card_eq_zero.mp h]
    refine ⟨1, by omega, by omega, 0, 0, by omega, by omega, fun p hp => ?_⟩
    exact absurd hp (Finset.notMem_empty p)
  · obtain ⟨p1, rfl⟩ := Finset.card_eq_one.mp h
    have hb1 := box_mem_bounds (ht (Finset.mem_singleton_self p1))
    refine ⟨1, by omega, by omega, p1.1.toNat, p1.2.toNat, ?_, ?_, fun p hp => ?_⟩
    · omega
    · omega
    · rw [Finset.mem_singleton.mp hp]
      have hu : (p1.1.toNat : ℤ) = p1.1 := Int.toNat_of_nonneg hb1.1
      have hv : (p1.2.toNat : ℤ) = p1.2 := Int.toNat_of_nonneg hb1.2.2.1
      rw [hu, hv]
      push_cast
      nlinarith
  · obtain ⟨p1, p2, _, rfl⟩ := Finset.card_eq_two.mp h
    have hp1m : p1 ∈ ({p1, p2} : Finset (ℤ × ℤ)) := Finset.mem_insert_self p1 {p2}
    have hp2m : p2 ∈ ({p1, p2} : Finset (ℤ × ℤ)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self p2)
    have hb1 := box_mem_bounds (ht hp1m)
    have hb2 := box_mem_bounds (ht hp2m)
    have hdiam := pair_dist_le (hw p1 hp1m) (hw p2 hp2m)
    refine ⟨2, by omega, by omega, (p1.1 + p2.1).toNat, (p1.2 + p2.2).toNat,
      ?_, ?_, fun p hp => ?_⟩
    · omega
    · omega
    · have hu : ((p1.1 + p2.1).toNat : ℤ) = p1.1 + p2.1 := Int.toNat_of_nonneg (by omega)
      have hv : ((p1.2 + p2.2).toNat : ℤ) = p1.2 + p2.2 := Int.toNat_of_nonneg (by omega)
      rw [hu, hv]
      push_cast
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> nlinarith
  · obtain ⟨p1, p2, p3, _, _, _, rfl⟩ := Finset.card_eq_three.mp h
    have hb1 : p1 ∈ _ := ht (by simp)
    have hb2 : p2 ∈ _ := ht (by simp)
    have hb3 : p3 ∈ _ := ht (by simp)
    have hw1 := hw p1 (by simp)
    have hw2 := hw p2 (by simp)
    have hw3 := hw p3 (by simp)
    by_cases h3 : dot3 p3 p1 p2 ≤ 0
    · obtain ⟨d, hd1, hd2, u, v, hu, hv, h1, h2, h3'⟩ :=
        midpoint_triple hb1 hb2 hw1 hw2 h3
      refine ⟨d, hd1, hd2, u, v, hu, hv, fun p hp => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    · by_cases h1 : dot3 p1 p2 p3 ≤ 0
      · obtain ⟨d, hd1, hd2, u, v, hu, hv, hp2, hp3, hp1⟩ :=
          midpoint_triple hb2 hb3 hw2 hw3 h1
        refine ⟨d, hd1, hd2, u, v, hu, hv, fun p hp => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      · by_cases h2 : dot3 p2 p3 p1 ≤ 0
        · obtain ⟨d, hd1, hd2, u, v, hu, hv, hp3, hp1, hp2⟩ :=
            midpoint_triple hb3 hb1 hw3 hw1 h2
          refine ⟨d, hd1, hd2, u, v, hu, hv, fun p hp => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> assumption
        · obtain ⟨d, hd1, hd2, u, v, hu, hv, hp1, hp2, hp3⟩ :=
            acute_circumcenter hb1 hb2 hb3 hw1 hw2 hw3 (by omega) (by omega) (by omega)
          refine ⟨d, hd1, hd2, u, v, hu, hv, fun p hp => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> assumption
