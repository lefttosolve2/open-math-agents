import OMAStatements.S_arxiv_2203_11037

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main := by
  intro w Z hw hZ11 hZ0 hZrec
  have hZpos : ∀ n m, 1 ≤ m → m ≤ n → 0 < Z n m := by
    intro n
    induction n with
    | zero => intro m hm1 hmn; omega
    | succ n ihn =>
      intro m hm1 hmn
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases h11 : (n + 1, m + 1) = (1, 1)
        · cases h11
          exact hZ11
        · rw [hZrec (n + 1) (m + 1) hm1 hmn h11]
          refine mul_pos (hw _ _) ?_
          simp only [Nat.add_sub_cancel]
          rcases eq_or_lt_of_le hm1 with hm_eq | hm_gt
          · have hm0 : m = 0 := by omega
            subst hm0
            have h0 : Z (n + 1) 0 = 0 := hZ0 _ _ (by simp)
            have hn : 1 ≤ n := by
              by_contra h
              apply h11
              ext <;> omega
            have hpos1 : 0 < Z n 1 := ihn 1 le_rfl hn
            linarith
          · have hpos2 : 0 < Z (n + 1) m := ihm (by omega) (by omega)
            have hnonneg1 : 0 ≤ Z n (m + 1) := by
              by_cases hle : m + 1 ≤ n
              · exact (ihn (m + 1) (by omega) hle).le
              · rw [hZ0 n (m + 1) (by intro h; omega)]
            linarith
  refine ⟨hZpos, ?_, ?_⟩
  · intro n m hm hmn
    have hZ_nm1 : 0 < Z n (m - 1) := hZpos n (m - 1) (by omega) (by omega)
    have hZ_n1m : 0 < Z (n - 1) m := hZpos (n - 1) m (by omega) (by omega)
    have hZ_n1m1 : 0 < Z (n - 1) (m - 1) := hZpos (n - 1) (m - 1) (by omega) (by omega)
    have hrec := hZrec n m (by omega) hmn.le (by intro h; simp_all)
    simp only [OMA.S_arxiv_2203_11037.U, OMA.S_arxiv_2203_11037.V, hrec]
    constructor
    · field_simp
    · field_simp; ring
  · have hZ22_pos : 0 < Z 2 2 := hZpos 2 2 (by omega) (by omega)
    have hZ22_rec : Z 2 2 = w 2 2 * Z 2 1 := by
      rw [hZrec 2 2 (by omega) (by omega) (by decide), hZ0 1 2 (by intro h; omega), zero_add]
    have hZ_row1 : ∀ k : ℕ, Z (2 + k) 1 / Z 2 2 =
        1 / w 2 2 * ∏ i ∈ Finset.Icc 3 (2 + k), w i 1 := by
      intro k
      induction k with
      | zero =>
        rw [add_zero, Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one, hZ22_rec]
        have hw22 : w 2 2 ≠ 0 := (hw 2 2).ne'
        have hZ21 : Z 2 1 ≠ 0 := (hZpos 2 1 (by omega) (by omega)).ne'
        field_simp
      | succ k ih =>
        have hrec1 : Z (2 + (k + 1)) 1 = w (2 + (k + 1)) 1 * Z (2 + k) 1 := by
          have h := hZrec (2 + (k + 1)) 1 (by omega) (by omega) (by simp; omega)
          rw [hZ0 (2 + (k + 1)) 0 (by intro h; omega), add_zero] at h
          simpa [Nat.add_sub_cancel] using h
        rw [hrec1, mul_div_assoc, ih, show 2 + (k + 1) = (2 + k) + 1 by omega,
          Finset.prod_Icc_succ_top (by omega)]
        ring
    intro k
    induction k with
    | zero =>
      simp only [add_zero, zero_add, Finset.Icc_self, Finset.sum_singleton,
        Finset.Icc_eq_empty (by omega : ¬ 3 ≤ 2), Finset.prod_empty, Finset.prod_singleton, one_mul]
      rw [div_self hZ22_pos.ne', one_div, inv_mul_cancel₀ (hw 2 2).ne']
    | succ k ih =>
      have hrec2 : Z (2 + (k + 1)) 2 = w (2 + (k + 1)) 2 * (Z (2 + k) 2 + Z (2 + (k + 1)) 1) := by
        have h := hZrec (2 + (k + 1)) 2 (by omega) (by omega) (by simp)
        simpa [Nat.add_sub_cancel] using h
      rw [hrec2, mul_div_assoc, add_div, ih, hZ_row1 (k + 1)]
      have h_eq1 : 2 + (k + 1) = k + 3 := by omega
      have h_eq2 : (k + 1) + 2 = k + 3 := by omega
      rw [h_eq1, h_eq2, Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 3)]
      rw [Finset.Icc_self, Finset.prod_singleton]
      have h_mul : w (k + 3) 2 * (1 / w 2 2 * ∑ l ∈ Finset.Icc 2 (k + 2),
          (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2) =
          1 / w 2 2 * ∑ l ∈ Finset.Icc 2 (k + 2),
            (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 3), w j 2 := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl_le : l ≤ k + 3 := by
          rw [Finset.mem_Icc] at hl
          omega
        rw [Finset.prod_Icc_succ_top hl_le]
        ring
      rw [mul_add, h_mul, show k + 2 + 1 = k + 3 by omega]
      ring
