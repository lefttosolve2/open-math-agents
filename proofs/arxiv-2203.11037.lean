import OMAStatements.S_arxiv_2203_11037

open OMA.S_arxiv_2203_11037

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main := by
  intro w Z hw hZ11 hZ0 hrec
  have hpos : ∀ n m : ℕ, 1 ≤ m → m ≤ n → 0 < Z n m := by
    intro n
    induction n with
    | zero =>
      intro m hm hmn
      omega
    | succ n ih =>
      intro m hm hmn
      induction m with
      | zero => omega
      | succ m ihm =>
        rcases eq_or_lt_of_le (show 1 ≤ m + 1 from hm) with h1 | hm2
        · have hm0 : m = 0 := by omega
          subst hm0
          rcases eq_or_lt_of_le (show 1 ≤ n + 1 from hmn) with hn1 | hn2
          · have hn0 : n = 0 := by omega
            subst hn0
            exact hZ11
          · have hne : (n + 1, 1) ≠ (1, 1) := fun h => by
              have := congrArg Prod.fst h
              omega
            rw [hrec (n + 1) 1 le_rfl hmn hne, hZ0 (n + 1) 0 (by omega), add_zero]
            exact mul_pos (hw (n + 1) 1) (ih 1 le_rfl (by omega))
        · have hne : (n + 1, m + 1) ≠ (1, 1) := fun h => by
            have := congrArg Prod.snd h
            omega
          rw [hrec (n + 1) (m + 1) hm hmn hne]
          have hright : 0 < Z (n + 1) m := ihm (by omega) (by omega)
          have hleft : 0 ≤ Z n (m + 1) := by
            by_cases hle : m + 1 ≤ n
            · exact le_of_lt (ih (m + 1) hm hle)
            · rw [hZ0 n (m + 1) (by omega)]
          exact mul_pos (hw (n + 1) (m + 1)) (add_pos_of_nonneg_of_pos hleft hright)
  have hrec_uv : ∀ n m : ℕ, 2 ≤ m → m < n →
      U Z n m = w n m * (1 + U Z n (m - 1) / V Z (n - 1) m) ∧
      V Z n m = w n m * (1 + V Z (n - 1) m / U Z n (m - 1)) := by
    intro n m hm hmn
    have hne : (n, m) ≠ (1, 1) := fun h => by
      have := congrArg Prod.snd h
      omega
    have hZ_nm : Z n m = w n m * (Z (n - 1) m + Z n (m - 1)) :=
      hrec n m (by omega) (by omega) hne
    have hpos1 : Z (n - 1) m ≠ 0 := ne_of_gt (hpos (n - 1) m (by omega) (by omega))
    have hpos2 : Z n (m - 1) ≠ 0 := ne_of_gt (hpos n (m - 1) (by omega) (by omega))
    have hpos3 : Z (n - 1) (m - 1) ≠ 0 := ne_of_gt (hpos (n - 1) (m - 1) (by omega) (by omega))
    refine ⟨?_, ?_⟩
    · simp only [U, V, hZ_nm]
      field_simp
    · simp only [U, V, hZ_nm]
      field_simp
      ring
  have hrow1 : ∀ k : ℕ, Z (k + 2) 1 = (∏ i ∈ Finset.Icc 2 (k + 2), w i 1) * Z 1 1 := by
    intro k
    induction k with
    | zero =>
      have hne : (2, 1) ≠ (1, 1) := by decide
      rw [zero_add, hrec 2 1 (by omega) (by omega) hne, hZ0 2 0 (by omega), add_zero]
      simp
    | succ k ih =>
      have hne : (k + 3, 1) ≠ (1, 1) := fun h => by
        have := congrArg Prod.fst h
        omega
      rw [show k + 1 + 2 = k + 3 by omega, hrec (k + 3) 1 (by omega) (by omega) hne,
        hZ0 (k + 3) 0 (by omega), add_zero]
      have ih' : Z (k + 2) 1 = (∏ i ∈ Finset.Icc 2 (k + 2), w i 1) * Z 1 1 := ih
      rw [show k + 3 - 1 = k + 2 by omega, ih']
      rw [show k + 3 = (k + 2) + 1 by omega, Finset.prod_Icc_succ_top (by omega : 2 ≤ k + 2 + 1)]
      ring
  have hZ22 : Z 2 2 = w 2 2 * w 2 1 * Z 1 1 := by
    have hne : (2, 2) ≠ (1, 1) := by decide
    have h21 : Z 2 1 = w 2 1 * Z 1 1 := by simpa using hrow1 0
    rw [hrec 2 2 (by omega) (by omega) hne, hZ0 1 2 (by omega), zero_add, h21]
    ring
  have htwo : ∀ k : ℕ, Z (2 + k) 2 / Z 2 2 =
      1 / w 2 2 * ∑ l ∈ Finset.Icc 2 (k + 2),
        (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2 := by
    intro k
    have hZ22_ne : Z 2 2 ≠ 0 := ne_of_gt (hpos 2 2 (by omega) (by omega))
    have hw22_ne : w 2 2 ≠ 0 := ne_of_gt (hw 2 2)
    induction k with
    | zero =>
      simp [div_self hZ22_ne, hw22_ne]
    | succ k ih =>
      have hne : (2 + (k + 1), 2) ≠ (1, 1) := fun h => by
        have := congrArg Prod.fst h
        omega
      rw [hrec (2 + (k + 1)) 2 (by omega) (by omega) hne]
      have hrow1_ratio : Z (2 + (k + 1)) 1 / Z 2 2 =
          (∏ i ∈ Finset.Icc 3 (k + 3), w i 1) / w 2 2 := by
        have h1 : Z (2 + (k + 1)) 1 = Z ((k + 1) + 2) 1 := by ring_nf
        rw [h1, hrow1 (k + 1), hZ22]
        have hsplit : ∏ i ∈ Finset.Icc 2 (k + 1 + 2), w i 1 =
            w 2 1 * ∏ i ∈ Finset.Icc 3 (k + 3), w i 1 := by
          rw [show k + 1 + 2 = k + 3 by omega,
            show Finset.Icc 2 (k + 3) = insert 2 (Finset.Icc 3 (k + 3)) by
              ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.prod_insert (by simp)]
        rw [hsplit]
        have hZ11_ne : Z 1 1 ≠ 0 := ne_of_gt hZ11
        have hw21_ne : w 2 1 ≠ 0 := ne_of_gt (hw 2 1)
        field_simp
      rw [show 2 + (k + 1) - 1 = 2 + k by omega, show (2 : ℕ) - 1 = 1 by decide]
      calc
        w (2 + (k + 1)) 2 * (Z (2 + k) 2 + Z (2 + (k + 1)) 1) / Z 2 2 =
            w (2 + (k + 1)) 2 * (Z (2 + k) 2 / Z 2 2) +
              w (2 + (k + 1)) 2 * (Z (2 + (k + 1)) 1 / Z 2 2) := by ring
        _ = w (k + 3) 2 * (1 / w 2 2 * ∑ l ∈ Finset.Icc 2 (k + 2),
              (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2) +
              w (k + 3) 2 * ((∏ i ∈ Finset.Icc 3 (k + 3), w i 1) / w 2 2) := by
          rw [show 2 + (k + 1) = k + 3 by omega] at hrow1_ratio ⊢
          rw [ih, hrow1_ratio]
        _ = 1 / w 2 2 *
              ((∑ l ∈ Finset.Icc 2 (k + 2),
                (∏ i ∈ Finset.Icc 3 l, w i 1) *
                  ((∏ j ∈ Finset.Icc l (k + 2), w j 2) * w (k + 3) 2)) +
                (∏ i ∈ Finset.Icc 3 (k + 3), w i 1) * w (k + 3) 2) := by
          simp only [mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun l _ => ?_
            ring
          · ring
        _ = 1 / w 2 2 *
              ((∑ l ∈ Finset.Icc 2 (k + 2),
                (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 3), w j 2) +
                (∏ i ∈ Finset.Icc 3 (k + 3), w i 1) * ∏ j ∈ Finset.Icc (k + 3) (k + 3), w j 2) := by
          congr 1
          congr 1
          · refine Finset.sum_congr rfl fun l hl => ?_
            have hl_le : l ≤ k + 2 := (Finset.mem_Icc.mp hl).2
            rw [show k + 3 = (k + 2) + 1 by omega, Finset.prod_Icc_succ_top (by omega : l ≤ k + 2 + 1)]
          · simp
        _ = 1 / w 2 2 * ∑ l ∈ Finset.Icc 2 (k + 1 + 2),
              (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 1 + 2), w j 2 := by
          rw [show k + 1 + 2 = (k + 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 2 + 1)]
  exact ⟨hpos, hrec_uv, htwo⟩
