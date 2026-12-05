import OMAReductions.R_oeis_a018894_R1

-- Step oeis-a018894.R1.H1: hypothesis H1 of reduction oeis-a018894.R1
-- Credit: @walterreade

open OMA.S_oeis_a018894

namespace OeisA018894H1

private def sigmaFast (k : ℕ) : ℕ :=
  ((List.range (k + 1)).filter (fun d => d ≠ 0 && k % d == 0)).sum

private def totientFast (k : ℕ) : ℕ :=
  ((List.range k).filter (fun d => Nat.gcd k d == 1)).length

private lemma sigmaFast_eq (k : ℕ) (hk : 0 < k) :
    ArithmeticFunction.sigma 1 k = sigmaFast k := by
  unfold sigmaFast
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one, id_eq]
  have hnd : ((List.range (k + 1)).filter (fun d => d ≠ 0 && k % d == 0)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hsum := List.sum_toFinset id hnd
  simp only [List.map_id, id_eq] at hsum
  rw [← hsum]
  congr 1
  ext d
  simp only [Nat.mem_divisors, List.mem_toFinset, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ne_eq]
  constructor
  · rintro ⟨hdvd, _⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hk
    have hd_le : d ≤ k := Nat.le_of_dvd hk hdvd
    exact ⟨by omega, by omega, Nat.mod_eq_zero_of_dvd hdvd⟩
  · rintro ⟨_, hd0, hmod⟩
    exact ⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩

private lemma totientFast_eq (k : ℕ) :
    Nat.totient k = totientFast k := by
  unfold totientFast Nat.totient
  have hnd : ((List.range k).filter (fun d => Nat.gcd k d == 1)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
    List.mem_range, beq_iff_eq, Nat.Coprime]

private lemma ratio_lt_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ratio a < ratio b ↔ sigmaFast a * totientFast b < sigmaFast b * totientFast a := by
  unfold ratio
  rw [sigmaFast_eq a ha, sigmaFast_eq b hb, totientFast_eq a, totientFast_eq b]
  have hpa : (0 : ℚ) < (totientFast a : ℚ) := by
    rw [← totientFast_eq a]; exact Nat.cast_pos.mpr (Nat.totient_pos.mpr ha)
  have hpb : (0 : ℚ) < (totientFast b : ℚ) := by
    rw [← totientFast_eq b]; exact Nat.cast_pos.mpr (Nat.totient_pos.mpr hb)
  rw [div_lt_div_iff₀ hpa hpb]
  exact_mod_cast Iff.rfl

private def sigTbl : List ℕ :=
  [0, 1, 3, 4, 7, 6, 12, 8, 15, 13, 18, 12, 28, 14, 24, 24, 31, 18, 39, 20, 42, 32, 36, 24, 60, 31, 42, 40, 56, 30, 72, 32, 63, 48, 54, 48, 91, 38, 60, 56, 90, 42, 96, 44, 84, 78, 72, 48, 124, 57, 93, 72, 98, 54, 120, 72, 120, 80, 90, 60, 168, 62, 96, 104, 127, 84, 144, 68, 126, 96, 144, 72, 195, 74, 114, 124, 140, 96, 168, 80, 186, 121, 126, 84, 224, 108, 132, 120, 180, 90, 234, 112, 168, 128, 144, 120, 252, 98, 171, 156, 217, 102, 216, 104, 210, 192, 162, 108, 280, 110, 216, 152, 248, 114, 240, 144, 210, 182, 180, 144, 360, 133, 186, 168, 224, 156, 312, 128, 255, 176, 252, 132, 336, 160, 204, 240, 270, 138, 288, 140, 336, 192, 216, 168, 403, 180, 222, 228, 266, 150, 372, 152, 300, 234, 288, 192, 392, 158, 240, 216, 378, 192, 363, 164, 294, 288, 252, 168, 480, 183, 324, 260, 308, 174, 360, 248, 372, 240, 270, 180, 546, 182, 336, 248, 360, 228, 384, 216, 336, 320, 360, 192, 508, 194, 294, 336, 399, 198, 468, 200, 465, 272, 306, 240, 504, 252, 312, 312, 434, 240, 576, 212, 378, 288, 324, 264, 600, 256, 330, 296, 504, 252, 456, 224, 504, 403, 342, 228, 560, 230, 432, 384, 450, 234, 546, 288, 420, 320, 432, 240, 744, 242, 399, 364, 434, 342, 504, 280, 480, 336, 468, 252, 728, 288, 384, 432, 511, 258, 528, 304, 588, 390, 396, 264, 720, 324, 480, 360, 476, 270, 720, 272, 558, 448, 414, 372, 672, 278, 420, 416, 720, 282, 576, 284, 504, 480, 504, 336, 819, 307, 540, 392, 518, 294, 684, 360, 570, 480, 450, 336, 868]

private def phiTbl : List ℕ :=
  [0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16, 6, 18, 8, 12, 10, 22, 8, 20, 12, 18, 12, 28, 8, 30, 16, 20, 16, 24, 12, 36, 18, 24, 16, 40, 12, 42, 20, 24, 22, 46, 16, 42, 20, 32, 24, 52, 18, 40, 24, 36, 28, 58, 16, 60, 30, 36, 32, 48, 20, 66, 32, 44, 24, 70, 24, 72, 36, 40, 36, 60, 24, 78, 32, 54, 40, 82, 24, 64, 42, 56, 40, 88, 24, 72, 44, 60, 46, 72, 32, 96, 42, 60, 40, 100, 32, 102, 48, 48, 52, 106, 36, 108, 40, 72, 48, 112, 36, 88, 56, 72, 58, 96, 32, 110, 60, 80, 60, 100, 36, 126, 64, 84, 48, 130, 40, 108, 66, 72, 64, 136, 44, 138, 48, 92, 70, 120, 48, 112, 72, 84, 72, 148, 40, 150, 72, 96, 60, 120, 48, 156, 78, 104, 64, 132, 54, 162, 80, 80, 82, 166, 48, 156, 64, 108, 84, 172, 56, 120, 80, 116, 88, 178, 48, 180, 72, 120, 88, 144, 60, 160, 92, 108, 72, 190, 64, 192, 96, 96, 84, 196, 60, 198, 80, 132, 100, 168, 64, 160, 102, 132, 96, 180, 48, 210, 104, 140, 106, 168, 72, 180, 108, 144, 80, 192, 72, 222, 96, 120, 112, 226, 72, 228, 88, 120, 112, 232, 72, 184, 116, 156, 96, 238, 64, 240, 110, 162, 120, 168, 80, 216, 120, 164, 100, 250, 72, 220, 126, 128, 128, 256, 84, 216, 96, 168, 130, 262, 80, 208, 108, 176, 132, 268, 72, 270, 128, 144, 136, 200, 88, 276, 138, 180, 96, 280, 92, 282, 140, 144, 120, 240, 96, 272, 112, 192, 144, 292, 84, 232, 144, 180, 148, 264, 80]

private def witJ : List ℕ :=
  [0, 0, 0, 2, 0, 4, 0, 6, 6, 6, 6, 6, 0, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 0, 24, 24, 24, 24, 24, 0, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 0, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 0, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 0, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 0, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210]

private def witP : List ℕ :=
  [0, 0, 2, 0, 2, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private lemma tables_ok :
    (List.range 301).all (fun k =>
      (k == 0 || sigmaFast k == sigTbl.getD k 0) &&
      totientFast k == phiTbl.getD k 0) = true := by decide +kernel

private lemma sig_eq (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 300) :
    sigmaFast k = sigTbl.getD k 0 := by
  have h := List.all_eq_true.mp tables_ok k (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.1 with h0 | heq
  · omega
  · exact heq

private lemma phi_eq (k : ℕ) (hk2 : k ≤ 300) :
    totientFast k = phiTbl.getD k 0 := by
  have h := List.all_eq_true.mp tables_ok k (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

private def isRecFast (k : ℕ) : Bool :=
  1 ≤ k && (List.range (k - 1)).all (fun i =>
    let j := i + 1
    sigTbl.getD j 0 * phiTbl.getD k 0 < sigTbl.getD k 0 * phiTbl.getD j 0)

private lemma isRecFast_sound (k : ℕ) (hk : k ≤ 300) (h : isRecFast k = true) :
    IsRecord k := by
  unfold isRecFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hk1, hall⟩
  refine ⟨hk1, fun j hj1 hjk => ?_⟩
  rw [ratio_lt_iff (by omega) (by omega),
    sig_eq j hj1 (by omega), phi_eq k hk,
    sig_eq k hk1 hk, phi_eq j (by omega)]
  have hj := hall (j - 1) (List.mem_range.mpr (by omega))
  have hjeq : j - 1 + 1 = j := by omega
  rw [hjeq] at hj
  exact hj

private def checkAll : Bool :=
  (List.range 299).all (fun i =>
    let t := i + 2
    let p := witP.getD t 0
    if p != 0 then
      (p == 2 || p == 3 || p == 5 || p == 7) && t % p == 0 && isRecFast (t / p)
    else
      let j := witJ.getD t 0
      1 ≤ j && j < t && sigTbl.getD t 0 * phiTbl.getD j 0 ≤ sigTbl.getD j 0 * phiTbl.getD t 0)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA018894H1

theorem OMA.solution : OMA.R_oeis_a018894_R1.H1 := by
  intro t hle hrec hgt
  have hall := OeisA018894H1.checkAll_ok
  unfold OeisA018894H1.checkAll at hall
  rw [List.all_eq_true] at hall
  have h := hall (t - 2) (List.mem_range.mpr (by omega))
  have ht : t - 2 + 2 = t := by omega
  dsimp only at h
  rw [ht] at h
  set p := OeisA018894H1.witP.getD t 0
  by_cases hp0 : p = 0
  · have hbf : (p != 0) = false := by simp [hp0]
    rw [hbf] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hj1, hjt⟩, hle_r⟩
    set j := OeisA018894H1.witJ.getD t 0
    have hlt := hrec.2 j hj1 hjt
    rw [OeisA018894H1.ratio_lt_iff (by omega) (by omega),
      OeisA018894H1.sig_eq j hj1 (by omega), OeisA018894H1.phi_eq t hle,
      OeisA018894H1.sig_eq t (by omega) hle, OeisA018894H1.phi_eq j (by omega)] at hlt
    omega
  · have hbt : (p != 0) = true := by simp [hp0]
    rw [hbt] at h
    simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hp_prime_disj, hmod⟩, hrec_div⟩
    have hpp : p.Prime := by
      rcases hp_prime_disj with ((he | he) | he) | he <;> rw [he] <;> norm_num
    refine ⟨p, hpp, Nat.dvd_of_mod_eq_zero hmod, ?_⟩
    exact OeisA018894H1.isRecFast_sound (t / p) (Nat.le_trans (Nat.div_le_self t p) hle) hrec_div
