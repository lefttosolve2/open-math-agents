import OMAStatements.S_oeis_a091677

open OMA.S_oeis_a091677

private lemma rev4_eq_of_digits {n r : ℕ} (l : List ℕ)
    (hn : Nat.ofDigits 4 l = n)
    (hr : Nat.ofDigits 4 l.reverse = r)
    (hb : ∀ x ∈ l, x < 4)
    (hl : ∀ h : l ≠ [], l.getLast h ≠ 0) :
    reverseBaseFour n = r := by
  unfold reverseBaseFour
  rw [← hn, Nat.digits_ofDigits 4 (by decide) l hb hl, hr]

private lemma step_eq_of_digits {n m : ℕ} (r : ℕ) (l : List ℕ)
    (hn : Nat.ofDigits 4 l = n)
    (hr : Nat.ofDigits 4 l.reverse = r)
    (hsum : n + r = m)
    (hb : ∀ x ∈ l, x < 4)
    (hl : ∀ h : l ≠ [], l.getLast h ≠ 0) :
    step n = m := by
  unfold step
  rw [rev4_eq_of_digits l hn hr hb hl, hsum]

private lemma n_rev_0 : reverseBaseFour 268532863 = 1062162433 :=
  rev4_eq_of_digits [3, 3, 3, 1, 0, 3, 3, 1, 1, 0, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide) (by decide)
private lemma n_step_0 : step 268532863 = 1330695296 := by
  unfold step; rw [n_rev_0]
private lemma n_rev_1 : reverseBaseFour 1330695296 = 36898289 :=
  rev4_eq_of_digits [0, 0, 0, 2, 0, 3, 0, 3, 0, 0, 1, 1, 3, 3, 0, 1] (by decide) (by decide) (by decide) (by decide)
private lemma n_step_1 : step 1330695296 = 1367593585 := by
  unfold step; rw [n_rev_1]
private lemma n_rev_2 : reverseBaseFour 1367593585 = 1300742725 :=
  rev4_eq_of_digits [1, 0, 3, 1, 2, 0, 1, 3, 3, 0, 0, 2, 1, 0, 1, 1] (by decide) (by decide) (by decide) (by decide)
private lemma n_step_2 : step 1367593585 = 2668336310 := by
  unfold step; rw [n_rev_2]
private lemma n_rev_3 : reverseBaseFour 2668336310 = 2652299510 :=
  rev4_eq_of_digits [2, 1, 3, 2, 0, 1, 1, 2, 3, 2, 0, 0, 3, 3, 1, 2] (by decide) (by decide) (by decide) (by decide)
private lemma n_step_3 : step 2668336310 = 5320635820 := by
  unfold step; rw [n_rev_3]
private lemma n_rev_4 : reverseBaseFour 5320635820 = 3916833265 :=
  rev4_eq_of_digits [0, 3, 2, 2, 1, 1, 3, 1, 2, 0, 2, 0, 1, 3, 3, 0, 1] (by decide) (by decide) (by decide) (by decide)
private lemma n_step_4 : step 5320635820 = 9237469085 := by
  unfold step; rw [n_rev_4]
private lemma n_rev_5 : reverseBaseFour 9237469085 = 7974984290 :=
  rev4_eq_of_digits [1, 3, 1, 2, 3, 1, 1, 2, 0, 2, 1, 2, 2, 1, 2, 0, 2] (by decide) (by decide) (by decide) (by decide)
private lemma n_step_5 : step 9237469085 = 17212453375 := by
  unfold step; rw [n_rev_5]
private lemma n_rev_6 : reverseBaseFour 17212453375 = 68531057665 :=
  rev4_eq_of_digits [3, 3, 3, 3, 1, 0, 3, 0, 1, 0, 3, 3, 1, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide) (by decide)
private lemma n_step_6 : step 17212453375 = 85743511040 := by
  unfold step; rw [n_rev_6]
private lemma n_rev_7 : reverseBaseFour 85743511040 = 640133105 :=
  rev4_eq_of_digits [0, 0, 0, 0, 2, 1, 2, 0, 2, 1, 3, 2, 2, 1, 3, 3, 3, 0, 1] (by decide) (by decide) (by decide) (by decide)
private lemma n_step_7 : step 85743511040 = 86383644145 := by
  unfold step; rw [n_rev_7]
private lemma n_rev_8 : reverseBaseFour 86383644145 = 85309902085 :=
  rev4_eq_of_digits [1, 0, 3, 3, 1, 3, 0, 3, 1, 3, 1, 3, 0, 3, 1, 0, 0, 1, 1] (by decide) (by decide) (by decide) (by decide)
private lemma n_step_8 : step 86383644145 = 171693546230 := by
  unfold step; rw [n_rev_8]
private lemma n_rev_9 : reverseBaseFour 171693546230 = 171425111030 :=
  rev4_eq_of_digits [2, 1, 3, 3, 2, 2, 1, 2, 3, 2, 3, 2, 1, 2, 3, 3, 3, 1, 2] (by decide) (by decide) (by decide) (by decide)
private lemma n_step_9 : step 171693546230 = 343118657260 := by
  unfold step; rw [n_rev_9]
private lemma n_rev_10 : reverseBaseFour 343118657260 = 256034851825 :=
  rev4_eq_of_digits [0, 3, 2, 3, 2, 1, 3, 0, 3, 1, 3, 1, 3, 0, 2, 3, 3, 3, 0, 1] (by decide) (by decide) (by decide) (by decide)
private lemma n_step_10 : step 343118657260 = 599153509085 := by
  unfold step; rw [n_rev_10]
private lemma n_rev_11 : reverseBaseFour 599153509085 = 513254163170 :=
  rev4_eq_of_digits [1, 3, 1, 3, 2, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 2, 3, 2, 0, 2] (by decide) (by decide) (by decide) (by decide)
private lemma n_step_11 : step 599153509085 = 1112407672255 := by
  unfold step; rw [n_rev_11]
private lemma n_rev_12 : reverseBaseFour 1112407672255 = 4369100047105 :=
  rev4_eq_of_digits [3, 3, 3, 2, 1, 1, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 3, 0, 0, 0, 1] (by decide) (by decide) (by decide) (by decide)
private lemma n_step_12 : step 1112407672255 = 5481507719360 := by
  unfold step; rw [n_rev_12]
private lemma n_rev_13 : reverseBaseFour 5481507719360 = 214888616945 :=
  rev4_eq_of_digits [0, 0, 0, 3, 0, 2, 0, 0, 2, 0, 1, 1, 3, 0, 0, 1, 0, 3, 3, 3, 0, 1] (by decide) (by decide) (by decide) (by decide)
private lemma n_step_13 : step 5481507719360 = 5696396336305 := by
  unfold step; rw [n_rev_13]

private lemma e_step_0 : step 269237759 = 1340819968 :=
  step_eq_of_digits 1071582209 [3, 3, 3, 3, 1, 3, 3, 0, 0, 3, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_1 : step 1340819968 = 1351431665 :=
  step_eq_of_digits 10611697 [0, 0, 0, 0, 2, 2, 0, 1, 3, 2, 2, 3, 3, 3, 0, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_2 : step 1351431665 = 2682890230 :=
  step_eq_of_digits 1331458565 [1, 0, 3, 3, 1, 1, 3, 0, 1, 3, 0, 2, 0, 0, 1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_3 : step 2682890230 = 5364782060 :=
  step_eq_of_digits 2681891830 [2, 1, 3, 3, 3, 1, 2, 2, 1, 2, 2, 3, 3, 3, 1, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_4 : step 5364782060 = 9375605725 :=
  step_eq_of_digits 4010823665 [0, 3, 2, 3, 3, 0, 1, 0, 0, 1, 0, 3, 3, 3, 3, 0, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_5 : step 9375605725 = 17414275775 :=
  step_eq_of_digits 8038670050 [1, 3, 1, 3, 3, 0, 2, 1, 0, 1, 1, 3, 2, 3, 2, 0, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_6 : step 17414275775 = 85734439360 :=
  step_eq_of_digits 68320163585 [3, 3, 3, 2, 2, 0, 0, 3, 0, 2, 3, 3, 1, 3, 0, 0, 0, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_7 : step 85734439360 = 89420849585 :=
  step_eq_of_digits 3686410225 [0, 0, 0, 3, 1, 2, 3, 2, 3, 2, 2, 0, 2, 1, 3, 3, 3, 0, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_8 : step 89420849585 = 173488780150 :=
  step_eq_of_digits 84067930565 [1, 0, 3, 2, 1, 0, 2, 3, 1, 1, 2, 3, 1, 0, 1, 3, 0, 1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_9 : step 173488780150 = 342931290560 :=
  step_eq_of_digits 169442510410 [2, 1, 3, 1, 3, 0, 3, 2, 0, 3, 3, 2, 0, 1, 2, 1, 0, 2, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_10 : step 342931290560 = 357631353265 :=
  step_eq_of_digits 14700062705 [0, 0, 0, 3, 1, 2, 3, 0, 0, 3, 0, 1, 0, 2, 1, 3, 3, 3, 0, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_11 : step 357631353265 = 693871735670 :=
  step_eq_of_digits 336240382405 [1, 0, 3, 2, 1, 0, 2, 1, 1, 3, 3, 1, 0, 1, 0, 1, 3, 0, 1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_12 : step 693871735670 = 1371632428480 :=
  step_eq_of_digits 677760692810 [2, 1, 3, 1, 3, 0, 3, 1, 2, 2, 3, 3, 1, 3, 0, 2, 1, 0, 2, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_13 : step 1371632428480 = 1429306965425 :=
  step_eq_of_digits 57674536945 [0, 0, 0, 3, 1, 1, 2, 3, 1, 2, 2, 2, 3, 2, 1, 1, 3, 3, 3, 0, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_14 : step 1429306965425 = 2777747753590 :=
  step_eq_of_digits 1348440788165 [1, 0, 3, 2, 1, 3, 3, 1, 1, 1, 1, 1, 1, 2, 0, 3, 0, 3, 0, 1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_15 : step 2777747753590 = 5485786170560 :=
  step_eq_of_digits 2708038416970 [2, 1, 3, 1, 2, 2, 0, 0, 3, 2, 2, 2, 2, 3, 3, 2, 2, 1, 0, 2, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma e_step_16 : step 5485786170560 = 5696396336305 :=
  step_eq_of_digits 210610165745 [0, 0, 0, 3, 0, 1, 0, 0, 2, 1, 1, 1, 2, 0, 0, 1, 1, 3, 3, 3, 0, 1] (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma n_iter_0 : (step^[0]) 268532863 = 268532863 := rfl
private lemma n_iter_1 : (step^[1]) 268532863 = 1330695296 := by
  rw [Function.iterate_succ_apply', n_iter_0, n_step_0]
private lemma n_iter_2 : (step^[2]) 268532863 = 1367593585 := by
  rw [Function.iterate_succ_apply', n_iter_1, n_step_1]
private lemma n_iter_3 : (step^[3]) 268532863 = 2668336310 := by
  rw [Function.iterate_succ_apply', n_iter_2, n_step_2]
private lemma n_iter_4 : (step^[4]) 268532863 = 5320635820 := by
  rw [Function.iterate_succ_apply', n_iter_3, n_step_3]
private lemma n_iter_5 : (step^[5]) 268532863 = 9237469085 := by
  rw [Function.iterate_succ_apply', n_iter_4, n_step_4]
private lemma n_iter_6 : (step^[6]) 268532863 = 17212453375 := by
  rw [Function.iterate_succ_apply', n_iter_5, n_step_5]
private lemma n_iter_7 : (step^[7]) 268532863 = 85743511040 := by
  rw [Function.iterate_succ_apply', n_iter_6, n_step_6]
private lemma n_iter_8 : (step^[8]) 268532863 = 86383644145 := by
  rw [Function.iterate_succ_apply', n_iter_7, n_step_7]
private lemma n_iter_9 : (step^[9]) 268532863 = 171693546230 := by
  rw [Function.iterate_succ_apply', n_iter_8, n_step_8]
private lemma n_iter_10 : (step^[10]) 268532863 = 343118657260 := by
  rw [Function.iterate_succ_apply', n_iter_9, n_step_9]
private lemma n_iter_11 : (step^[11]) 268532863 = 599153509085 := by
  rw [Function.iterate_succ_apply', n_iter_10, n_step_10]
private lemma n_iter_12 : (step^[12]) 268532863 = 1112407672255 := by
  rw [Function.iterate_succ_apply', n_iter_11, n_step_11]
private lemma n_iter_13 : (step^[13]) 268532863 = 5481507719360 := by
  rw [Function.iterate_succ_apply', n_iter_12, n_step_12]
private lemma n_iter_14 : (step^[14]) 268532863 = 5696396336305 := by
  rw [Function.iterate_succ_apply', n_iter_13, n_step_13]

private lemma e_iter_0 : (step^[0]) 269237759 = 269237759 := rfl
private lemma e_iter_1 : (step^[1]) 269237759 = 1340819968 := by
  rw [Function.iterate_succ_apply', e_iter_0, e_step_0]
private lemma e_iter_2 : (step^[2]) 269237759 = 1351431665 := by
  rw [Function.iterate_succ_apply', e_iter_1, e_step_1]
private lemma e_iter_3 : (step^[3]) 269237759 = 2682890230 := by
  rw [Function.iterate_succ_apply', e_iter_2, e_step_2]
private lemma e_iter_4 : (step^[4]) 269237759 = 5364782060 := by
  rw [Function.iterate_succ_apply', e_iter_3, e_step_3]
private lemma e_iter_5 : (step^[5]) 269237759 = 9375605725 := by
  rw [Function.iterate_succ_apply', e_iter_4, e_step_4]
private lemma e_iter_6 : (step^[6]) 269237759 = 17414275775 := by
  rw [Function.iterate_succ_apply', e_iter_5, e_step_5]
private lemma e_iter_7 : (step^[7]) 269237759 = 85734439360 := by
  rw [Function.iterate_succ_apply', e_iter_6, e_step_6]
private lemma e_iter_8 : (step^[8]) 269237759 = 89420849585 := by
  rw [Function.iterate_succ_apply', e_iter_7, e_step_7]
private lemma e_iter_9 : (step^[9]) 269237759 = 173488780150 := by
  rw [Function.iterate_succ_apply', e_iter_8, e_step_8]
private lemma e_iter_10 : (step^[10]) 269237759 = 342931290560 := by
  rw [Function.iterate_succ_apply', e_iter_9, e_step_9]
private lemma e_iter_11 : (step^[11]) 269237759 = 357631353265 := by
  rw [Function.iterate_succ_apply', e_iter_10, e_step_10]
private lemma e_iter_12 : (step^[12]) 269237759 = 693871735670 := by
  rw [Function.iterate_succ_apply', e_iter_11, e_step_11]
private lemma e_iter_13 : (step^[13]) 269237759 = 1371632428480 := by
  rw [Function.iterate_succ_apply', e_iter_12, e_step_12]
private lemma e_iter_14 : (step^[14]) 269237759 = 1429306965425 := by
  rw [Function.iterate_succ_apply', e_iter_13, e_step_13]
private lemma e_iter_15 : (step^[15]) 269237759 = 2777747753590 := by
  rw [Function.iterate_succ_apply', e_iter_14, e_step_14]
private lemma e_iter_16 : (step^[16]) 269237759 = 5485786170560 := by
  rw [Function.iterate_succ_apply', e_iter_15, e_step_15]
private lemma e_iter_17 : (step^[17]) 269237759 = 5696396336305 := by
  rw [Function.iterate_succ_apply', e_iter_16, e_step_16]

private lemma join_eq : (step^[14]) 268532863 = (step^[17]) 269237759 := by
  rw [n_iter_14, e_iter_17]

private lemma n_nonpal_lt : ∀ i < 14, reverseBaseFour ((step^[i]) 268532863) ≠ (step^[i]) 268532863 := by
  intro i hi
  interval_cases i
  · rw [n_iter_0, n_rev_0]; omega
  · rw [n_iter_1, n_rev_1]; omega
  · rw [n_iter_2, n_rev_2]; omega
  · rw [n_iter_3, n_rev_3]; omega
  · rw [n_iter_4, n_rev_4]; omega
  · rw [n_iter_5, n_rev_5]; omega
  · rw [n_iter_6, n_rev_6]; omega
  · rw [n_iter_7, n_rev_7]; omega
  · rw [n_iter_8, n_rev_8]; omega
  · rw [n_iter_9, n_rev_9]; omega
  · rw [n_iter_10, n_rev_10]; omega
  · rw [n_iter_11, n_rev_11]; omega
  · rw [n_iter_12, n_rev_12]; omega
  · rw [n_iter_13, n_rev_13]; omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a091677.main) := by
  intro hmain
  have hest : IsLeast (Candidates 26) 269237759 :=
    hmain (26, 269237759) (by simp [estimates])
  have hpal_est : ∀ k : ℕ, reverseBaseFour ((step^[k]) 269237759) ≠ (step^[k]) 269237759 :=
    hest.1.2.1
  obtain ⟨i0, j0, hij0⟩ := hest.1.2.2
  have hmem : 268532863 ∈ Candidates 26 := by
    refine ⟨by omega, ?_, ?_⟩
    · intro i
      by_cases hi : i < 14
      · exact n_nonpal_lt i hi
      · have hk : i = (i - 14) + 14 := by omega
        rw [hk, Function.iterate_add_apply, join_eq, ← Function.iterate_add_apply]
        exact hpal_est (i - 14 + 17)
    · refine ⟨i0 + 14, 17 + j0, ?_⟩
      rw [Function.iterate_add_apply, join_eq, ← Function.iterate_add_apply,
        Nat.add_comm i0 17, Function.iterate_add_apply, hij0, ← Function.iterate_add_apply]
  have hle : 269237759 ≤ 268532863 := hest.2 hmem
  omega
