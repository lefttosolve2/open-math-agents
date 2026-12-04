import OMAStatements.S_arxiv_2203_11037

open Finset

private lemma Z_pos_aux (w Z : ℕ → ℕ → ℝ) (hw : ∀ i j, 0 < w i j) (hZ11 : 0 < Z 1 1)
    (hZ0 : ∀ n m, ¬ (1 ≤ m ∧ m ≤ n) → Z n m = 0)
    (hrec : ∀ n m, 1 ≤ m → m ≤ n → (n, m) ≠ (1, 1) →
      Z n m = w n m * (Z (n - 1) m + Z n (m - 1))) :
    ∀ s n m, n + m = s → 1 ≤ m → m ≤ n → 0 < Z n m := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro n m hsum hm hmn
    by_cases h11 : (n, m) = (1, 1)
    · rcases Prod.mk.inj h11 with ⟨rfl, rfl⟩
      exact hZ11
    · rw [hrec n m hm hmn h11]
      apply mul_pos (hw n m)
      by_cases hm1 : m = 1
      · subst hm1
        have hn2 : 2 ≤ n := by
          have : n ≠ 1 := fun h => h11 (by simp [h])
          omega
        have hpos1 : 0 < Z (n - 1) 1 := ih (n - 1 + 1) (by omega) (n - 1) 1 rfl (by omega) (by omega)
        have h0 : Z n 0 = 0 := hZ0 n 0 (by omega)
        linarith
      · have hpos2 : 0 < Z n (m - 1) :=
          ih (n + (m - 1)) (by omega) n (m - 1) rfl (by omega) (by omega)
        by_cases heq : m = n
        · subst heq
          have h0 : Z (m - 1) m = 0 := hZ0 (m - 1) m (by omega)
          linarith
        · have hpos1 : 0 < Z (n - 1) m :=
            ih (n - 1 + m) (by omega) (n - 1) m rfl hm (by omega)
          linarith

private lemma Z_row1 (w Z : ℕ → ℕ → ℝ)
    (hZ0 : ∀ n m, ¬ (1 ≤ m ∧ m ≤ n) → Z n m = 0)
    (hrec : ∀ n m, 1 ≤ m → m ≤ n → (n, m) ≠ (1, 1) →
      Z n m = w n m * (Z (n - 1) m + Z n (m - 1))) :
    ∀ k : ℕ, Z (k + 2) 1 = Z 2 1 * ∏ i ∈ Icc 3 (k + 2), w i 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hr := hrec (k + 3) 1 (by omega) (by omega) (by simp)
    have h0 : Z (k + 3) 0 = 0 := hZ0 (k + 3) 0 (by omega)
    have hsub : k + 3 - 1 = k + 2 := by omega
    rw [hr, h0, add_zero, hsub, ih]
    have hprod : ∏ i ∈ Icc 3 (k + 3), w i 1 = (∏ i ∈ Icc 3 (k + 2), w i 1) * w (k + 3) 1 := by
      have : Icc 3 (k + 3) = insert (k + 3) (Icc 3 (k + 2)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [this, prod_insert (by simp), mul_comm]
    rw [hprod]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main := by
  intro w Z hw hZ11 hZ0 hrec
  have hpos : ∀ n m, 1 ≤ m → m ≤ n → 0 < Z n m :=
    fun n m hm hmn => Z_pos_aux w Z hw hZ11 hZ0 hrec (n + m) n m rfl hm hmn
  refine ⟨hpos, ?_, ?_⟩
  · intro n m hm hmn
    have hne : (n, m) ≠ (1, 1) := by intro h; cases h; omega
    have hr := hrec n m (by omega) (by omega) hne
    have hp1 : 0 < Z (n - 1) m := hpos (n - 1) m (by omega) (by omega)
    have hp2 : 0 < Z n (m - 1) := hpos n (m - 1) (by omega) (by omega)
    have hp3 : 0 < Z (n - 1) (m - 1) := hpos (n - 1) (m - 1) (by omega) (by omega)
    unfold OMA.S_arxiv_2203_11037.U OMA.S_arxiv_2203_11037.V
    constructor
    · rw [hr]; field_simp [ne_of_gt hp1, ne_of_gt hp2, ne_of_gt hp3]
    · rw [hr]; field_simp [ne_of_gt hp1, ne_of_gt hp2, ne_of_gt hp3]; ring
  · have hZ22 : Z 2 2 = w 2 2 * Z 2 1 := by
      have hr := hrec 2 2 (by omega) (by omega) (by simp)
      have h0 : Z 1 2 = 0 := hZ0 1 2 (by omega)
      rw [hr]; norm_num [h0]
    have hZ22_pos : 0 < Z 2 2 := hpos 2 2 (by omega) (by omega)
    have hw22_pos : 0 < w 2 2 := hw 2 2
    intro k
    induction k with
    | zero =>
      simp only [add_zero, zero_add, Icc_self, sum_singleton,
        show Icc 3 2 = ∅ by decide, prod_empty, one_mul, prod_singleton]
      field_simp [ne_of_gt hZ22_pos, ne_of_gt hw22_pos]
    | succ k ih =>
      have hr := hrec (2 + (k + 1)) 2 (by omega) (by omega) (by simp)
      have hsub1 : 2 + (k + 1) - 1 = 2 + k := by omega
      have hsub2 : (2 : ℕ) - 1 = 1 := rfl
      rw [hr, hsub1, hsub2, mul_add, add_div, mul_div_assoc, ih]
      have hrow1 : Z (2 + (k + 1)) 1 = Z 2 1 * ∏ i ∈ Icc 3 (k + 3), w i 1 := by
        simpa [add_comm, add_assoc] using Z_row1 w Z hZ0 hrec (k + 1)
      have hterm2 : w (2 + (k + 1)) 2 * Z (2 + (k + 1)) 1 / Z 2 2 =
          1 / w 2 2 * ((∏ i ∈ Icc 3 (k + 3), w i 1) * w (k + 3) 2) := by
        rw [hrow1, hZ22]
        have hZ21_pos : 0 < Z 2 1 := hpos 2 1 (by omega) (by omega)
        have hidx : 2 + (k + 1) = k + 3 := by omega
        rw [hidx]
        field_simp [ne_of_gt hw22_pos, ne_of_gt hZ21_pos]
      rw [hterm2]
      have hsum_split :
          ∑ l ∈ Icc 2 (k + 1 + 2),
            (∏ i ∈ Icc 3 l, w i 1) * ∏ j ∈ Icc l (k + 1 + 2), w j 2 =
          (∑ l ∈ Icc 2 (k + 2),
            (∏ i ∈ Icc 3 l, w i 1) * ∏ j ∈ Icc l (k + 3), w j 2) +
          (∏ i ∈ Icc 3 (k + 3), w i 1) * w (k + 3) 2 := by
        have hIcc : Icc 2 (k + 1 + 2) = insert (k + 3) (Icc 2 (k + 2)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp), add_comm]
        simp [show k + 1 + 2 = k + 3 by omega]
      rw [hsum_split, mul_add]
      congr 1
      have hpull :
          ∑ l ∈ Icc 2 (k + 2), (∏ i ∈ Icc 3 l, w i 1) * ∏ j ∈ Icc l (k + 3), w j 2 =
          w (k + 3) 2 * ∑ l ∈ Icc 2 (k + 2),
            (∏ i ∈ Icc 3 l, w i 1) * ∏ j ∈ Icc l (k + 2), w j 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun l hl => ?_
        have hle : l ≤ k + 2 := (mem_Icc.mp hl).2
        have hIcc : Icc l (k + 3) = insert (k + 3) (Icc l (k + 2)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, prod_insert (by simp)]
        ring
      rw [hpull, show 2 + (k + 1) = k + 3 by omega]
      ring
