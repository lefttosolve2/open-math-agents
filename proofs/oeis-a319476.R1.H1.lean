import OMAReductions.R_oeis_a319476_R1

open OMA.S_oeis_a319476

private lemma b_zero : b 0 = 1 := by decide

private lemma b_one : b 1 = 3 := by decide

private lemma a_one : a 1 = 0 := by
  unfold a
  apply Nat.eq_zero_of_le_zero
  calc
    (Finset.univ.image fun σ : Equiv.Perm (Fin 1) => (dists 1 σ).card).min'
        (Finset.image_nonempty.mpr Finset.univ_nonempty)
      ≤ (dists 1 (1 : Equiv.Perm (Fin 1))).card :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    _ = 0 := by decide

private def rook4 : Equiv.Perm (Fin 4) where
  toFun
    | 0 => 1
    | 1 => 3
    | 2 => 0
    | 3 => 2
  invFun
    | 0 => 2
    | 1 => 0
    | 2 => 3
    | 3 => 1
  left_inv := by decide
  right_inv := by decide

private lemma dists_rook4_card : (dists 4 rook4).card = 2 := by decide

private lemma two_le_dists_four (σ : Equiv.Perm (Fin 4)) : 2 ≤ (dists 4 σ).card := by
  by_contra h
  have hle : (dists 4 σ).card ≤ 1 := by omega
  have h01 : ((0 : Fin 4) : ℤ) - ((1 : Fin 4) : ℤ) = -1 := rfl
  have h12 : ((1 : Fin 4) : ℤ) - ((2 : Fin 4) : ℤ) = -1 := rfl
  have h03 : ((0 : Fin 4) : ℤ) - ((3 : Fin 4) : ℤ) = -3 := rfl
  have mem_dists : ∀ i j : Fin 4, i ≠ j →
      ((i : ℤ) - (j : ℤ)) ^ 2 + (((σ i : Fin 4) : ℤ) - ((σ j : Fin 4) : ℤ)) ^ 2 ∈ dists 4 σ := by
    intro i j hij
    unfold dists
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
  have hm01 := mem_dists 0 1 (by decide)
  have hm12 := mem_dists 1 2 (by decide)
  have hm03 := mem_dists 0 3 (by decide)
  have heq01 : (((0 : Fin 4) : ℤ) - ((1 : Fin 4) : ℤ)) ^ 2 +
      (((σ 0 : Fin 4) : ℤ) - ((σ 1 : Fin 4) : ℤ)) ^ 2 =
      (((0 : Fin 4) : ℤ) - ((3 : Fin 4) : ℤ)) ^ 2 +
      (((σ 0 : Fin 4) : ℤ) - ((σ 3 : Fin 4) : ℤ)) ^ 2 :=
    Finset.card_le_one.mp hle _ hm01 _ hm03
  have heq12 : (((1 : Fin 4) : ℤ) - ((2 : Fin 4) : ℤ)) ^ 2 +
      (((σ 1 : Fin 4) : ℤ) - ((σ 2 : Fin 4) : ℤ)) ^ 2 =
      (((0 : Fin 4) : ℤ) - ((3 : Fin 4) : ℤ)) ^ 2 +
      (((σ 0 : Fin 4) : ℤ) - ((σ 3 : Fin 4) : ℤ)) ^ 2 :=
    Finset.card_le_one.mp hle _ hm12 _ hm03
  rw [h01, h03] at heq01
  rw [h12, h03] at heq12
  set y0 : ℤ := ((σ 0 : Fin 4) : ℤ)
  set y1 : ℤ := ((σ 1 : Fin 4) : ℤ)
  set y2 : ℤ := ((σ 2 : Fin 4) : ℤ)
  set y3 : ℤ := ((σ 3 : Fin 4) : ℤ)
  have hy0_lo : 0 ≤ y0 := Nat.cast_nonneg _
  have hy1_lo : 0 ≤ y1 := Nat.cast_nonneg _
  have hy2_lo : 0 ≤ y2 := Nat.cast_nonneg _
  have hy3_lo : 0 ≤ y3 := Nat.cast_nonneg _
  have hy0_hi : y0 ≤ 3 := Int.ofNat_le.mpr (Nat.le_of_lt_succ (σ 0).isLt)
  have hy1_hi : y1 ≤ 3 := Int.ofNat_le.mpr (Nat.le_of_lt_succ (σ 1).isLt)
  have hy2_hi : y2 ≤ 3 := Int.ofNat_le.mpr (Nat.le_of_lt_succ (σ 2).isLt)
  have hy3_hi : y3 ≤ 3 := Int.ofNat_le.mpr (Nat.le_of_lt_succ (σ 3).isLt)
  have hne03 : y0 ≠ y3 := by
    intro hEq
    have hfin : σ 0 = σ 3 := Fin.ext (Int.ofNat.inj hEq)
    exact (by decide : (0 : Fin 4) ≠ 3) (σ.injective hfin)
  have hne02 : y0 ≠ y2 := by
    intro hEq
    have hfin : σ 0 = σ 2 := Fin.ext (Int.ofNat.inj hEq)
    exact (by decide : (0 : Fin 4) ≠ 2) (σ.injective hfin)
  have hsq03 : 1 ≤ (y0 - y3) ^ 2 := by
    rcases lt_or_gt_of_ne hne03 with hlt | hgt <;> nlinarith
  have hfac01 : (y0 - y1 - 3) * (y0 - y1 + 3) = 0 := by nlinarith
  have hfac12 : (y1 - y2 - 3) * (y1 - y2 + 3) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac01 with h1 | h1 <;>
    rcases mul_eq_zero.mp hfac12 with h2 | h2 <;> omega

private lemma a_four : a 4 = 2 := by
  apply le_antisymm
  · unfold a
    calc
      (Finset.univ.image fun σ : Equiv.Perm (Fin 4) => (dists 4 σ).card).min'
          (Finset.image_nonempty.mpr Finset.univ_nonempty)
        ≤ (dists 4 rook4).card :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      _ = 2 := dists_rook4_card
  · unfold a
    apply Finset.le_min'
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨σ, _, rfl⟩
    exact two_le_dists_four σ

theorem OMA.solution : OMA.R_oeis_a319476_R1.H1 := by
  intro n h1 h2
  have hn : n = 1 ∨ n = 2 := by omega
  rcases hn with rfl | rfl
  · simp [a_one, b_zero]
  · simp [a_four, b_one]
