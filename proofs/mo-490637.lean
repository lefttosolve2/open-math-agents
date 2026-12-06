import OMAStatements.S_mo_490637

private def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (fastChoose n k * (n - k)) / (k + 1)

private lemma fastChoose_eq (n k : ℕ) : fastChoose n k = Nat.choose n k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    simp only [fastChoose, ih]
    rw [← Nat.choose_succ_right_eq n k, Nat.mul_div_left _ (Nat.succ_pos k)]

private def sumNum1 (n : ℕ) : ℕ :=
  (List.range (n / 3)).foldl (fun acc j =>
    acc + fastChoose (2 * (j + 1) - 1) (j + 1) * fastChoose (n - 1 - 2 * (j + 1)) (j + 1)) 0

private def sumNum2 (n : ℕ) : ℕ :=
  (List.range (n / 3)).foldl (fun acc j =>
    acc + fastChoose (2 * (j + 1) - 1) (j + 1) * fastChoose (n - 2 * (j + 1)) (j + 1)) 0

private lemma foldl_eq_sum_Icc (m : ℕ) (g : ℕ → ℕ) :
    (List.range m).foldl (fun acc j => acc + g (j + 1)) 0 = ∑ k ∈ Finset.Icc 1 m, g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    omega

private lemma sumNum1_eq (n : ℕ) :
    sumNum1 n = ∑ k ∈ Finset.Icc 1 (n / 3),
      Nat.choose (2 * k - 1) k * Nat.choose (n - 1 - 2 * k) k := by
  unfold sumNum1
  rw [foldl_eq_sum_Icc (n / 3) (fun k => fastChoose (2 * k - 1) k * fastChoose (n - 1 - 2 * k) k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fastChoose_eq, fastChoose_eq]

private lemma sumNum2_eq (n : ℕ) :
    sumNum2 n = ∑ k ∈ Finset.Icc 1 (n / 3),
      Nat.choose (2 * k - 1) k * Nat.choose (n - 2 * k) k := by
  unfold sumNum2
  rw [foldl_eq_sum_Icc (n / 3) (fun k => fastChoose (2 * k - 1) k * fastChoose (n - 2 * k) k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fastChoose_eq, fastChoose_eq]

private def checkRange (lo hi : ℕ) : Bool :=
  (List.range (hi + 1 - lo)).all fun i =>
    let n := lo + i
    sumNum2 n ≤ 2 * sumNum1 n

private lemma checkRange_sound {lo hi : ℕ} (h : checkRange lo hi = true) :
    ∀ n, lo ≤ n → n ≤ hi → sumNum2 n ≤ 2 * sumNum1 n := by
  intro n hlo hhi
  unfold checkRange at h
  rw [List.all_eq_true] at h
  have hmem : n - lo ∈ List.range (hi + 1 - lo) := List.mem_range.mpr (by omega)
  have := h (n - lo) hmem
  simpa [show lo + (n - lo) = n by omega] using this

private theorem ok_7_30 : checkRange 7 30 = true := by decide
private theorem ok_31_54 : checkRange 31 54 = true := by decide
private theorem ok_55_78 : checkRange 55 78 = true := by decide
private theorem ok_79_102 : checkRange 79 102 = true := by decide
private theorem ok_103_126 : checkRange 103 126 = true := by decide
private theorem ok_127_150 : checkRange 127 150 = true := by decide

theorem OMA.solution : type_of% @OMA.S_mo_490637.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  have hineq_nat : sumNum2 n ≤ 2 * sumNum1 n := by
    by_cases h1 : n ≤ 30
    · exact checkRange_sound ok_7_30 n hn.1 h1
    · by_cases h2 : n ≤ 54
      · exact checkRange_sound ok_31_54 n (by omega) h2
      · by_cases h3 : n ≤ 78
        · exact checkRange_sound ok_55_78 n (by omega) h3
        · by_cases h4 : n ≤ 102
          · exact checkRange_sound ok_79_102 n (by omega) h4
          · by_cases h5 : n ≤ 126
            · exact checkRange_sound ok_103_126 n (by omega) h5
            · exact checkRange_sound ok_127_150 n (by omega) hn.2
  rw [sumNum1_eq, sumNum2_eq] at hineq_nat
  have hden_pos : (0 : ℚ) < ∑ k ∈ Finset.Icc 1 (n / 3), OMA.S_mo_490637.w k := by
    have h1mem : 1 ∈ Finset.Icc 1 (n / 3) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hw1 : (0 : ℚ) < OMA.S_mo_490637.w 1 := by norm_num [OMA.S_mo_490637.w]
    have hle : OMA.S_mo_490637.w 1 ≤ ∑ k ∈ Finset.Icc 1 (n / 3), OMA.S_mo_490637.w k :=
      Finset.single_le_sum (fun k _ => by dsimp [OMA.S_mo_490637.w]; positivity) h1mem
    linarith
  dsimp [OMA.S_mo_490637.E, OMA.S_mo_490637.w] at hden_pos ⊢
  rw [ge_iff_le, mul_div_assoc', div_le_div_iff_of_pos_right hden_pos]
  have hq : ((∑ k ∈ Finset.Icc 1 (n / 3),
      Nat.choose (2 * k - 1) k * Nat.choose (n - 2 * k) k : ℕ) : ℚ) ≤
      ((2 * ∑ k ∈ Finset.Icc 1 (n / 3),
      Nat.choose (2 * k - 1) k * Nat.choose (n - 1 - 2 * k) k : ℕ) : ℚ) := by
    exact_mod_cast hineq_nat
  simpa [Finset.mul_sum, mul_assoc] using hq
