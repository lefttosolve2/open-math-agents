import OMAReductions.R_oeis_a103673_R1

-- Step oeis-a103673.R1.H1: hypothesis H1 of reduction oeis-a103673.R1
-- Credit: @walterreade

namespace OeisA103673R1H1

private def kTab : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 69, 19, 23, 25, 0, 98, 61, 165, 17, 0, 20, 43, 0, 106, 114, 296, 246, 263, 29, 0, 52, 13, 116, 87, 94, 62, 153, 156, 124, 122, 42, 106, 9, 60, 183, 26, 55, 29, 27, 138, 207, 0, 31, 209, 46, 50, 0, 0, 300, 6, 204, 255, 52, 25, 0, 21, 43, 135, 31, 57, 113, 264, 264, 8, 36, 176, 117, 124, 0, 68, 160, 8, 72, 133, 132, 258, 356, 139, 4, 198, 21, 299, 48, 163, 20, 236, 14, 461, 43, 160, 351, 324, 0, 215, 104, 280, 82, 0, 184, 261, 135, 0, 33, 184, 0, 58, 19, 17, 143, 50, 138, 25, 276, 252, 0, 116, 58, 0, 14, 36, 25, 0, 28, 9, 93, 34, 267, 162, 53, 184, 198, 251, 105, 471, 404, 315, 297, 86, 31, 597, 145, 210, 12, 99, 22, 80, 74, 140, 4, 503, 50, 332, 266, 125, 264, 47, 8, 119, 0, 0, 0, 173, 242, 145, 17, 727, 234, 6, 83, 51, 92, 126, 0, 86, 0, 0, 136, 21, 88, 18, 63, 41, 0, 231, 246, 290, 119, 79, 302, 70, 70, 7, 15, 37, 213, 208, 0, 163, 139, 59, 56, 140, 27, 142, 39, 77, 119, 705, 114, 36, 0, 356, 29, 0, 76, 30, 297, 130, 11, 56, 34, 38, 97, 60, 6, 79, 30, 7, 115, 42, 0, 8, 8, 72, 35, 0, 80, 171, 208, 14, 76, 10, 123, 40, 46, 132, 9, 37, 19, 172, 162, 22, 0, 192, 89, 184, 397, 0, 0, 97, 51, 232, 0, 191, 307, 231, 127, 139, 117, 0, 152, 27, 31, 111, 236, 290, 201, 32, 0, 25, 72, 88, 0, 103, 385, 39, 71, 389, 99, 11, 33, 224, 337, 6, 61, 0, 164, 39, 271, 178, 174, 0, 595, 41, 134, 10, 293, 194, 157, 31, 126, 4, 117, 0, 6, 9, 7, 135, 28, 32, 320, 261, 99, 62, 36, 46, 77, 133, 26, 46, 87, 132, 37, 23, 26, 43, 365, 139, 59, 0, 234, 5, 127, 242, 71, 0, 209, 245, 13, 469, 114, 4, 48, 27, 250, 105, 198, 139, 0, 59, 5, 28, 92, 0, 22, 10, 305, 13, 116, 0, 225, 0, 102, 14, 252, 42, 415, 5, 760, 107, 17, 56, 0, 0, 0, 189, 130, 69, 8, 107, 411, 7, 57, 297, 215, 39, 139, 358, 37, 329, 10, 205, 0, 144, 53, 0, 13, 8, 8, 335, 68, 23, 0, 4, 0, 0, 0, 202, 187, 53, 417, 100, 142, 17, 44, 136, 171, 33, 0, 436, 0, 0, 55, 186, 222, 451, 145, 61, 0, 42, 62, 792, 76, 352, 166, 38, 38, 11, 25, 33, 26, 436, 0, 131, 198, 14, 22, 236, 13, 4, 29, 121, 34, 121, 64, 42, 0, 190, 55, 0, 411, 83, 197, 33, 61, 142, 30, 24, 28, 38, 48, 263, 15, 0, 127, 153, 97, 0, 139, 437, 7, 134, 242, 0, 89, 75, 207, 0, 123, 0, 37, 107, 6, 33, 78, 478, 125, 190, 55, 42, 22, 50, 87, 213, 13, 0, 90, 260, 137, 90, 150, 184, 63, 62, 29, 475, 0, 0, 268, 19, 22, 57, 0, 50, 80, 11, 0, 26, 52, 75, 90, 38, 47, 58, 45, 0, 134, 106, 122, 0, 173, 169, 146, 83, 0, 82, 54, 165, 279, 17, 230, 0, 134, 0, 253, 37, 31, 79, 210, 52, 98, 6, 0, 265, 102, 31, 203, 0, 0, 22, 8, 168, 180, 0, 268, 240, 141, 0, 23, 126, 0, 0, 184, 10, 27, 141, 0, 40, 49, 173, 26, 49, 10, 0, 144, 0, 125, 371, 182, 69, 20, 478, 92, 77, 295, 117, 105, 61, 31, 443, 12, 120, 0, 0, 66, 67, 139, 131, 38, 322, 31, 0, 271, 9, 0, 22, 195, 14, 152, 35, 294, 5, 517, 0, 178, 104, 497, 42, 192, 31, 67, 46, 121, 97, 77, 222, 0, 30, 150, 59, 27, 67, 78, 255, 58, 30, 101, 0, 210, 0, 10, 10, 53, 17, 87, 0, 25, 154, 0, 70, 5, 169, 56, 0, 46, 45, 111, 138, 289, 177, 32, 91, 117, 53, 175, 69, 100, 0, 88, 101, 59, 188, 175, 46, 129, 42, 120, 94, 30, 216, 383, 11, 126, 127, 330, 423, 11, 28, 27, 183, 115, 0, 153, 33, 415, 424, 4, 146, 30, 72, 35, 282, 39, 174, 30, 46, 272, 0, 249, 49, 29, 0, 275, 101, 0, 398, 58, 7, 418, 11, 118, 30, 12, 195, 92, 16, 158, 21, 5, 36, 331, 172, 404, 128, 150, 302, 170, 66, 106, 218, 9, 0, 30, 204, 174, 9, 68, 527, 121, 15, 611, 158, 0, 0, 141, 72, 147, 218, 0, 442, 28, 96, 0, 66, 727, 54, 207, 55, 103, 128, 196, 331, 0, 93, 408, 6, 59, 260, 0, 6, 228, 189, 83, 28, 26, 43, 183, 150, 297, 132, 33, 12, 100, 201, 44, 152, 57, 51, 313, 27, 0, 0, 0, 49, 402, 16, 648, 47, 21, 27, 362, 141, 66, 91, 111, 318, 143, 166, 95, 0, 241, 83, 150, 102, 85, 212, 20, 35, 113, 63, 179, 27, 72, 169, 240, 57, 394, 0, 119, 247, 7, 0, 78, 149, 138, 390, 48, 0, 438, 234, 86, 102, 114, 173, 75, 149, 41, 49, 380, 105, 140, 20, 0, 21, 0, 0, 0, 40, 175, 97, 22, 8, 362, 97, 96, 41, 93, 317, 62, 280, 69, 170, 68, 169, 0, 110, 89, 0, 6, 108, 58, 109, 17, 4, 0, 270, 0, 0, 0, 70, 14, 132, 442, 15, 67]

private def M2 : ℕ := 2 ^ 800

private def strip2 : ℕ → ℕ → ℕ × ℕ
  | 0, x => (0, x)
  | fuel + 1, x =>
      if x % 2 == 0 then
        let res := strip2 fuel (x / 2)
        (res.1 + 1, res.2)
      else (0, x)

private lemma strip2_eq : ∀ fuel x, 2 ^ (strip2 fuel x).1 * (strip2 fuel x).2 = x
  | 0, x => by simp [strip2]
  | fuel + 1, x => by
    unfold strip2
    by_cases h : x % 2 = 0
    · simp only [h, beq_self_eq_true, ite_true]
      have ih := strip2_eq fuel (x / 2)
      calc 2 ^ ((strip2 fuel (x / 2)).1 + 1) * (strip2 fuel (x / 2)).2
          = 2 * (2 ^ (strip2 fuel (x / 2)).1 * (strip2 fuel (x / 2)).2) := by ring
        _ = 2 * (x / 2) := by rw [ih]
        _ = x := by omega
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ite_false, pow_zero, one_mul]

private def stepFact (n e o : ℕ) : ℕ × ℕ :=
  let sp := strip2 10 n
  (e + sp.1, (o * sp.2) % M2)

private def checkChain : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | n, e, o, k :: rest =>
      let ok := if n ≤ 65 then true
                else (3 ≤ e) && (k + 7 ≤ 803) && (((8 * o) / 2 ^ k) % 128 == 120)
      let nxt := stepFact (n + 1) e o
      ok && checkChain (n + 1) nxt.1 nxt.2 rest

private lemma checkChain_spec :
    ∀ (l : List ℕ) (n e o : ℕ),
      (∃ M, n.factorial = 2 ^ e * M ∧ M % M2 = o) →
      checkChain n e o l = true →
      ∀ i < l.length,
        let m := n + i
        m > 65 →
        ∃ e' o' M', m.factorial = 2 ^ e' * M' ∧ M' % M2 = o' ∧
          3 ≤ e' ∧ l.getD i 0 + 7 ≤ 803 ∧ ((8 * o') / 2 ^ (l.getD i 0)) % 128 = 120
  | [], _, _, _, _, _, _, hi, _ => by simp at hi
  | k :: rest, n, e, o, ⟨M, hfac, hmod⟩, hchk, 0, _, hm65 => by
    simp only [checkChain, Bool.and_eq_true] at hchk
    simp only [Nat.add_zero] at hm65
    have hnot : ¬ (n ≤ 65) := by omega
    have h1 := hchk.1
    simp only [hnot, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact ⟨e, o, M, hfac, hmod, h1.1.1, h1.1.2, h1.2⟩
  | k :: rest, n, e, o, ⟨M, hfac, hmod⟩, hchk, i + 1, hi, hm65 => by
    simp only [checkChain, Bool.and_eq_true] at hchk
    set sp := strip2 10 (n + 1)
    have hsp : 2 ^ sp.1 * sp.2 = n + 1 := strip2_eq 10 (n + 1)
    have hfac' : (n + 1).factorial = 2 ^ (e + sp.1) * (M * sp.2) := by
      rw [Nat.factorial_succ, hfac, ← hsp, pow_add]; ring
    have hmod' : (M * sp.2) % M2 = (o * sp.2) % M2 := by
      rw [← hmod, Nat.mod_mul_mod]
    have hrec := checkChain_spec rest (n + 1) (e + sp.1) ((o * sp.2) % M2)
      ⟨M * sp.2, hfac', hmod'⟩ hchk.2 i (by simp only [List.length_cons] at hi; omega)
      (by omega)
    rw [show n + 1 + i = n + (i + 1) by omega] at hrec
    simpa using hrec

private lemma kTab_len : kTab.length = 1001 := by decide +kernel
private lemma checkAll : checkChain 0 0 1 kTab = true := by decide +kernel

private lemma digits_two_drop :
    ∀ s M : ℕ, 0 < M / 2 ^ s → ∃ pre : List ℕ, Nat.digits 2 M = pre ++ Nat.digits 2 (M / 2 ^ s)
  | 0, M, _ => ⟨[], by simp⟩
  | s + 1, M, hpos => by
    have hdiv : M / 2 ^ (s + 1) = (M / 2) / 2 ^ s := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hdiv] at hpos ⊢
    obtain ⟨pre, hpre⟩ := digits_two_drop s (M / 2) hpos
    have hMpos : M ≠ 0 := by
      intro h0; subst h0; simp at hpos
    refine ⟨(M % 2) :: pre, ?_⟩
    rw [Nat.digits_def' (by omega) (by omega), hpre, List.cons_append]

private lemma digits_two_120_prefix (q : ℕ) (hq : q % 128 = 120) :
    ∃ suf : List ℕ, Nat.digits 2 q = Nat.digits 2 120 ++ suf := by
  have h120 : Nat.digits 2 120 = [0, 0, 0, 1, 1, 1, 1] := by decide
  rw [h120]
  have hq0 : 0 < q := by omega
  have hq1 : 0 < q / 2 := by omega
  have hq2 : 0 < q / 4 := by omega
  have hq3 : 0 < q / 8 := by omega
  have hq4 : 0 < q / 16 := by omega
  have hq5 : 0 < q / 32 := by omega
  have hq6 : 0 < q / 64 := by omega
  refine ⟨Nat.digits 2 (q / 128), ?_⟩
  rw [Nat.digits_def' (by omega) hq0, show q % 2 = 0 by omega]
  rw [Nat.digits_def' (by omega) hq1, show (q / 2) % 2 = 0 by omega]
  rw [Nat.div_div_eq_div_mul, show 2 * 2 = 4 by omega]
  rw [Nat.digits_def' (by omega) hq2, show (q / 4) % 2 = 0 by omega]
  rw [Nat.div_div_eq_div_mul, show 4 * 2 = 8 by omega]
  rw [Nat.digits_def' (by omega) hq3, show (q / 8) % 2 = 1 by omega]
  rw [Nat.div_div_eq_div_mul, show 8 * 2 = 16 by omega]
  rw [Nat.digits_def' (by omega) hq4, show (q / 16) % 2 = 1 by omega]
  rw [Nat.div_div_eq_div_mul, show 16 * 2 = 32 by omega]
  rw [Nat.digits_def' (by omega) hq5, show (q / 32) % 2 = 1 by omega]
  rw [Nat.div_div_eq_div_mul, show 32 * 2 = 64 by omega]
  rw [Nat.digits_def' (by omega) hq6, show (q / 64) % 2 = 1 by omega]
  rw [Nat.div_div_eq_div_mul, show 64 * 2 = 128 by omega]
  rfl

end OeisA103673R1H1

theorem OMA.solution : OMA.R_oeis_a103673_R1.H1 := by
  intro n hgt hle
  have hbase : ∃ M, (0 : ℕ).factorial = 2 ^ 0 * M ∧ M % OeisA103673R1H1.M2 = 1 :=
    ⟨1, by simp, by decide +kernel⟩
  obtain ⟨e, o, M, hfac, hmod, he3, hk, h120⟩ :=
    OeisA103673R1H1.checkChain_spec OeisA103673R1H1.kTab 0 0 1 hbase OeisA103673R1H1.checkAll
      n (by rw [OeisA103673R1H1.kTab_len]; omega) (by simpa using hgt)
  simp only [Nat.zero_add] at hfac
  set k := OeisA103673R1H1.kTab.getD n 0
  set s := e - 3 + k
  have hdiv : n.factorial / 2 ^ s = (8 * M) / 2 ^ k := by
    have heq : n.factorial = 2 ^ (e - 3) * (8 * M) := by
      rw [hfac, show (8 : ℕ) = 2 ^ 3 by rfl, ← mul_assoc, ← pow_add, show e - 3 + 3 = e by omega]
    rw [heq, show 2 ^ s = 2 ^ (e - 3) * 2 ^ k by rw [← pow_add]]
    exact Nat.mul_div_mul_left _ _ (by positivity)
  have hM_mod : ((8 * M) / 2 ^ k) % 128 = ((8 * o) / 2 ^ k) % 128 := by
    have hsplit : M = o + OeisA103673R1H1.M2 * (M / OeisA103673R1H1.M2) := by
      have := (Nat.div_add_mod M OeisA103673R1H1.M2).symm
      rw [hmod] at this; omega
    have hpow : ∃ r, 8 * OeisA103673R1H1.M2 = 2 ^ k * (128 * r) := by
      refine ⟨2 ^ (803 - (k + 7)), ?_⟩
      unfold OeisA103673R1H1.M2
      rw [show (8 : ℕ) = 2 ^ 3 by rfl, show (128 : ℕ) = 2 ^ 7 by rfl, ← pow_add, ← mul_assoc, ← pow_add, ← pow_add]
      congr 1; omega
    rcases hpow with ⟨r, hr⟩
    conv_lhs => rw [hsplit, mul_add, ← mul_assoc, hr, show 2 ^ k * (128 * r) * (M / OeisA103673R1H1.M2) =
      2 ^ k * (128 * (r * (M / OeisA103673R1H1.M2))) by ring]
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  have hq120 : (n.factorial / 2 ^ s) % 128 = 120 := by
    rw [hdiv, hM_mod, h120]
  have hqpos : 0 < n.factorial / 2 ^ s := by
    have := Nat.mod_le (n.factorial / 2 ^ s) 128; omega
  obtain ⟨pre, hpre⟩ := OeisA103673R1H1.digits_two_drop s n.factorial hqpos
  obtain ⟨suf, hsuf⟩ := OeisA103673R1H1.digits_two_120_prefix (n.factorial / 2 ^ s) hq120
  have hinf : (Nat.digits 2 120).IsInfix (Nat.digits 2 n.factorial) :=
    ⟨pre, suf, by rw [hpre, hsuf, List.append_assoc]⟩
  unfold OMA.S_oeis_a103673.a
  rw [if_pos hinf]
