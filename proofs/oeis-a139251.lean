import OMAStatements.S_oeis_a139251

open OMA.S_oeis_a139251 in
private lemma added_one : added 1 = 1 := by
  rw [added]
  simp

open OMA.S_oeis_a139251 in
private lemma added_two_pow (m : ℕ) : added (2 ^ m) = 2 ^ m := by
  rw [added]
  simp [Nat.log_pow (by norm_num : 1 < 2)]

open OMA.S_oeis_a139251 in
private lemma added_two_pow_add (m j : ℕ) (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hj2 : j < 2 ^ m) :
    added (2 ^ m + j) = 2 * added j + added (j + 1) := by
  rw [added]
  have hlog : Nat.log 2 (2 ^ m + j) = m := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by positivity) (by omega))
    · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hb1 : 1 < 2 ^ m := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hjpos : 0 < j := by omega
  simp [hlog, hb1, hjpos]

open OMA.S_oeis_a139251 in
private lemma sum_Icc_step (m : ℕ) (hm : 1 ≤ m) :
    (∑ t ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1), added t) + 1 =
      3 * (∑ t ∈ Finset.Icc 1 (2 ^ m - 1), added t) + 2 * 2 ^ m := by
  have hpow : 2 ≤ 2 ^ m := by
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm
    simpa using this
  have hsplit : Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1) =
      insert (2 ^ m) (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1) - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  rw [hsplit, Finset.sum_insert (by simp), added_two_pow]
  have hbij : ∑ t ∈ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1) - 1), added t =
      ∑ j ∈ Finset.Icc 1 (2 ^ m - 1), added (2 ^ m + j) := by
    refine Finset.sum_bij (fun t _ => t - 2 ^ m) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_Icc] at ht ⊢
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_Icc] at ha hb
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨2 ^ m + j, ?_, by omega⟩
      simp only [Finset.mem_Icc]
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      congr 1
      omega
  rw [hbij]
  have hcongr : ∑ j ∈ Finset.Icc 1 (2 ^ m - 1), added (2 ^ m + j) =
      ∑ j ∈ Finset.Icc 1 (2 ^ m - 1), (2 * added j + added (j + 1)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    exact added_two_pow_add m j hm hj.1 (by omega)
  rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift : (∑ j ∈ Finset.Icc 1 (2 ^ m - 1), added (j + 1)) + 1 =
      (∑ j ∈ Finset.Icc 1 (2 ^ m - 1), added j) + 2 ^ m := by
    have h1 : ∑ j ∈ Finset.Icc 1 (2 ^ m - 1), added (j + 1) =
        ∑ j ∈ Finset.Icc 2 (2 ^ m), added j := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a _ b _ hab; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro j _; rfl
    rw [h1]
    have hl : insert 1 (Finset.Icc 2 (2 ^ m)) = Finset.Icc 1 (2 ^ m) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hr : insert (2 ^ m) (Finset.Icc 1 (2 ^ m - 1)) = Finset.Icc 1 (2 ^ m) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hsum1 : added 1 + ∑ j ∈ Finset.Icc 2 (2 ^ m), added j =
        ∑ j ∈ Finset.Icc 1 (2 ^ m), added j := by
      rw [← hl, Finset.sum_insert (by simp)]
    have hsum2 : added (2 ^ m) + ∑ j ∈ Finset.Icc 1 (2 ^ m - 1), added j =
        ∑ j ∈ Finset.Icc 1 (2 ^ m), added j := by
      rw [← hr, Finset.sum_insert (by simp)]
    rw [added_one] at hsum1
    rw [added_two_pow] at hsum2
    omega
  omega

open OMA.S_oeis_a139251 in
private lemma sum_prefix_and_block (m : ℕ) :
    3 * (∑ t ∈ Finset.Icc 1 (2 ^ m - 1), added t) + 3 * 2 ^ m = 2 ^ (2 * m + 1) + 1 ∧
    (∑ t ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1), added t) + 2 ^ m = 2 ^ (2 * m + 1) := by
  induction m with
  | zero =>
    have h1 : Finset.Icc 1 (2 ^ 0 - 1) = ∅ := by simp
    have h2 : Finset.Icc (2 ^ 0) (2 ^ 1 - 1) = {1} := by decide
    rw [h1, h2]
    simp [added_one]
  | succ m ih =>
    obtain ⟨ihT, ihS⟩ := ih
    have hTsucc : ∑ t ∈ Finset.Icc 1 (2 ^ (m + 1) - 1), added t =
        (∑ t ∈ Finset.Icc 1 (2 ^ m - 1), added t) +
        (∑ t ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1), added t) := by
      have hunion : Finset.Icc 1 (2 ^ (m + 1) - 1) =
          Finset.Icc 1 (2 ^ m - 1) ∪ Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union]
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 (2 ^ m - 1)) (Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2
        omega
      rw [hunion, Finset.sum_union hdisj]
    have hTnew : 3 * (∑ t ∈ Finset.Icc 1 (2 ^ (m + 1) - 1), added t) + 3 * 2 ^ (m + 1) =
        2 ^ (2 * (m + 1) + 1) + 1 := by
      rw [hTsucc]
      have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have hpow2 : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by ring
      omega
    refine ⟨hTnew, ?_⟩
    have hstep := sum_Icc_step (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    omega

open OMA.S_oeis_a139251 in
theorem OMA.solution : type_of% @OMA.S_oeis_a139251.main := by
  intro k _ e hprime
  have he : 1 ≤ e := by
    by_contra h
    have he0 : e = 0 := by omega
    rw [he0] at hprime
    exact Nat.not_prime_zero hprime
  have hblock := (sum_prefix_and_block (e - 1)).2
  have heq : e - 1 + 1 = e := by omega
  rw [heq] at hblock
  have hmul : 2 ^ (e - 1) * (2 ^ e - 1) + 2 ^ (e - 1) = 2 ^ (2 * (e - 1) + 1) := by
    have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ (e - 1) * (2 ^ e - 1) + 2 ^ (e - 1) = 2 ^ (e - 1) * 2 ^ e := by
      zify [h1]
      ring
    rw [h2, ← pow_add]
    congr 1
    omega
  omega
