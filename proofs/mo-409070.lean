import OMAStatements.S_mo_409070

namespace OMA.P_mo_409070

private noncomputable def p (X : Matrix (Fin 2) (Fin 5) ℝ) (i j : Fin 5) : ℝ :=
  X 0 i * X 1 j - X 0 j * X 1 i

private lemma abs_sub_le_max_abs_of_mul_nonneg {A B : ℝ} (h : 0 ≤ A * B) :
    |A - B| ≤ max |A| |B| := by
  rcases mul_nonneg_iff.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · rw [abs_of_nonneg hA, abs_of_nonneg hB, abs_le]
    constructor
    · linarith [le_max_right A B]
    · linarith [le_max_left A B]
  · rw [abs_of_nonpos hA, abs_of_nonpos hB, abs_le]
    constructor
    · linarith [le_max_left (-A) (-B)]
    · linarith [le_max_right (-A) (-B)]

private lemma minor_contradiction (X : Matrix (Fin 2) (Fin 5) ℝ) (i j : Fin 5)
    (hsign : 0 ≤ (p X i 3 * p X i 4) * (p X j 3 * p X j 4))
    (hi3 : |p X i 3| < |p X i j|)
    (hi4 : |p X i 4| < |p X i j|)
    (hj3 : |p X j 3| < |p X 3 4|)
    (hj4 : |p X j 4| < |p X 3 4|) : False := by
  have hplucker : p X i j * p X 3 4 = p X i 3 * p X j 4 - p X i 4 * p X j 3 := by
    simp only [p]
    ring
  have hmul : 0 ≤ (p X i 3 * p X j 4) * (p X i 4 * p X j 3) := by
    linarith [show (p X i 3 * p X j 4) * (p X i 4 * p X j 3) =
      (p X i 3 * p X i 4) * (p X j 3 * p X j 4) by ring]
  have hle : |p X i j| * |p X 3 4| ≤
      max (|p X i 3| * |p X j 4|) (|p X i 4| * |p X j 3|) := by
    calc |p X i j| * |p X 3 4|
        = |p X i j * p X 3 4| := (abs_mul _ _).symm
      _ = |p X i 3 * p X j 4 - p X i 4 * p X j 3| := by rw [hplucker]
      _ ≤ max |p X i 3 * p X j 4| |p X i 4 * p X j 3| :=
          abs_sub_le_max_abs_of_mul_nonneg hmul
      _ = max (|p X i 3| * |p X j 4|) (|p X i 4| * |p X j 3|) := by
          rw [abs_mul, abs_mul]
  have h1 : |p X i 3| * |p X j 4| < |p X i j| * |p X 3 4| := by
    nlinarith [abs_nonneg (p X i 3), abs_nonneg (p X j 4),
      abs_nonneg (p X i j), abs_nonneg (p X 3 4)]
  have h2 : |p X i 4| * |p X j 3| < |p X i j| * |p X 3 4| := by
    nlinarith [abs_nonneg (p X i 4), abs_nonneg (p X j 3),
      abs_nonneg (p X i j), abs_nonneg (p X 3 4)]
  exact absurd hle (not_le_of_gt (max_lt h1 h2))

private def isLarge (u v : ℕ) : ℕ :=
  if (u < 3 ∧ v < 3) ∨ (u = 3 ∧ v = 4) then 1 else 0

private def testRank (a : OMA.S_mo_409070.MinorIndex 2 5 2) : ℕ :=
  isLarge (a.2.1 0).val (a.2.1 1).val * 25 + (a.2.1 0).val * 5 + (a.2.1 1).val

private lemma testRank_injective : Function.Injective testRank := by
  intro a b hab
  have ha0 : (a.2.1 0).val < 5 := (a.2.1 0).isLt
  have ha1 : (a.2.1 1).val < 5 := (a.2.1 1).isLt
  have hb0 : (b.2.1 0).val < 5 := (b.2.1 0).isLt
  have hb1 : (b.2.1 1).val < 5 := (b.2.1 1).isLt
  have hcol0 : a.2.1 0 = b.2.1 0 := Fin.ext (by
    dsimp [testRank, isLarge] at hab
    split_ifs at hab <;> omega)
  have hcol1 : a.2.1 1 = b.2.1 1 := Fin.ext (by
    dsimp [testRank, isLarge] at hab
    split_ifs at hab <;> omega)
  have hcol : a.2 = b.2 := by
    apply Subtype.ext
    funext k
    fin_cases k
    · exact hcol0
    · exact hcol1
  have ha_row_lt : (a.1.1 0).val < (a.1.1 1).val := a.1.2 (by decide : (0 : Fin 2) < 1)
  have hb_row_lt : (b.1.1 0).val < (b.1.1 1).val := b.1.2 (by decide : (0 : Fin 2) < 1)
  have ha_r1 : (a.1.1 1).val < 2 := (a.1.1 1).isLt
  have hb_r1 : (b.1.1 1).val < 2 := (b.1.1 1).isLt
  have hrow : a.1 = b.1 := by
    apply Subtype.ext
    funext k
    fin_cases k
    · exact Fin.ext (by dsimp; omega)
    · exact Fin.ext (by dsimp; omega)
  exact Prod.ext hrow hcol

private def rowId : {f : Fin 2 → Fin 2 // StrictMono f} :=
  ⟨id, fun _ _ h => h⟩

private def colPair (i j : Fin 5) (hij : i < j) :
    {f : Fin 2 → Fin 5 // StrictMono f} :=
  ⟨![i, j], fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one]⟩

private def mkIdx (i j : Fin 5) (hij : i < j) :
    OMA.S_mo_409070.MinorIndex 2 5 2 :=
  ⟨rowId, colPair i j hij⟩

private lemma minorAbs_mkIdx (X : Matrix (Fin 2) (Fin 5) ℝ)
    (i j : Fin 5) (hij : i < j) :
    OMA.S_mo_409070.minorAbs X (mkIdx i j hij) = |p X i j| := by
  simp only [OMA.S_mo_409070.minorAbs, mkIdx, rowId, colPair, Matrix.det_fin_two,
    Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, p]

end OMA.P_mo_409070

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409070.main) := by
  intro hmain
  obtain ⟨X, hX⟩ := hmain 2 5 2 (by omega) (by omega) (by omega)
    OMA.P_mo_409070.testRank OMA.P_mo_409070.testRank_injective
  have hlt : ∀ i j k l : Fin 5, (hij : i < j) → (hkl : k < l) →
      OMA.P_mo_409070.testRank (OMA.P_mo_409070.mkIdx i j hij) <
      OMA.P_mo_409070.testRank (OMA.P_mo_409070.mkIdx k l hkl) →
      |OMA.P_mo_409070.p X i j| < |OMA.P_mo_409070.p X k l| := by
    intro i j k l hij hkl hrank
    rw [← OMA.P_mo_409070.minorAbs_mkIdx X i j hij,
        ← OMA.P_mo_409070.minorAbs_mkIdx X k l hkl]
    exact (hX _ _).mp hrank
  have h03_01 : |OMA.P_mo_409070.p X 0 3| < |OMA.P_mo_409070.p X 0 1| :=
    hlt 0 3 0 1 (by decide) (by decide) (by decide)
  have h04_01 : |OMA.P_mo_409070.p X 0 4| < |OMA.P_mo_409070.p X 0 1| :=
    hlt 0 4 0 1 (by decide) (by decide) (by decide)
  have h03_02 : |OMA.P_mo_409070.p X 0 3| < |OMA.P_mo_409070.p X 0 2| :=
    hlt 0 3 0 2 (by decide) (by decide) (by decide)
  have h04_02 : |OMA.P_mo_409070.p X 0 4| < |OMA.P_mo_409070.p X 0 2| :=
    hlt 0 4 0 2 (by decide) (by decide) (by decide)
  have h13_12 : |OMA.P_mo_409070.p X 1 3| < |OMA.P_mo_409070.p X 1 2| :=
    hlt 1 3 1 2 (by decide) (by decide) (by decide)
  have h14_12 : |OMA.P_mo_409070.p X 1 4| < |OMA.P_mo_409070.p X 1 2| :=
    hlt 1 4 1 2 (by decide) (by decide) (by decide)
  have h13_34 : |OMA.P_mo_409070.p X 1 3| < |OMA.P_mo_409070.p X 3 4| :=
    hlt 1 3 3 4 (by decide) (by decide) (by decide)
  have h14_34 : |OMA.P_mo_409070.p X 1 4| < |OMA.P_mo_409070.p X 3 4| :=
    hlt 1 4 3 4 (by decide) (by decide) (by decide)
  have h23_34 : |OMA.P_mo_409070.p X 2 3| < |OMA.P_mo_409070.p X 3 4| :=
    hlt 2 3 3 4 (by decide) (by decide) (by decide)
  have h24_34 : |OMA.P_mo_409070.p X 2 4| < |OMA.P_mo_409070.p X 3 4| :=
    hlt 2 4 3 4 (by decide) (by decide) (by decide)
  set s0 := OMA.P_mo_409070.p X 0 3 * OMA.P_mo_409070.p X 0 4
  set s1 := OMA.P_mo_409070.p X 1 3 * OMA.P_mo_409070.p X 1 4
  set s2 := OMA.P_mo_409070.p X 2 3 * OMA.P_mo_409070.p X 2 4
  by_cases hs0 : 0 ≤ s0 <;> by_cases hs1 : 0 ≤ s1
  · exact OMA.P_mo_409070.minor_contradiction X 0 1 (mul_nonneg hs0 hs1)
      h03_01 h04_01 h13_34 h14_34
  · by_cases hs2 : 0 ≤ s2
    · exact OMA.P_mo_409070.minor_contradiction X 0 2 (mul_nonneg hs0 hs2)
        h03_02 h04_02 h23_34 h24_34
    · exact OMA.P_mo_409070.minor_contradiction X 1 2
        (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hs1) (le_of_not_ge hs2))
        h13_12 h14_12 h23_34 h24_34
  · by_cases hs2 : 0 ≤ s2
    · exact OMA.P_mo_409070.minor_contradiction X 1 2 (mul_nonneg hs1 hs2)
        h13_12 h14_12 h23_34 h24_34
    · exact OMA.P_mo_409070.minor_contradiction X 0 2
        (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hs0) (le_of_not_ge hs2))
        h03_02 h04_02 h23_34 h24_34
  · exact OMA.P_mo_409070.minor_contradiction X 0 1
      (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hs0) (le_of_not_ge hs1))
      h03_01 h04_01 h13_34 h14_34
