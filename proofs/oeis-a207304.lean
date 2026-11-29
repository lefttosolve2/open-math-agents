import OMAStatements.S_oeis_a207304
import Mathlib

namespace OMA.P_oeis_a207304

private def validMask (i : Fin 28) : Fin 128 :=
  match i.1 with
  | 0 => ⟨18, by decide⟩
  | 1 => ⟨19, by decide⟩
  | 2 => ⟨25, by decide⟩
  | 3 => ⟨28, by decide⟩
  | 4 => ⟨30, by decide⟩
  | 5 => ⟨31, by decide⟩
  | 6 => ⟨36, by decide⟩
  | 7 => ⟨38, by decide⟩
  | 8 => ⟨39, by decide⟩
  | 9 => ⟨50, by decide⟩
  | 10 => ⟨51, by decide⟩
  | 11 => ⟨57, by decide⟩
  | 12 => ⟨60, by decide⟩
  | 13 => ⟨62, by decide⟩
  | 14 => ⟨63, by decide⟩
  | 15 => ⟨73, by decide⟩
  | 16 => ⟨76, by decide⟩
  | 17 => ⟨78, by decide⟩
  | 18 => ⟨79, by decide⟩
  | 19 => ⟨100, by decide⟩
  | 20 => ⟨102, by decide⟩
  | 21 => ⟨103, by decide⟩
  | 22 => ⟨114, by decide⟩
  | 23 => ⟨115, by decide⟩
  | 24 => ⟨121, by decide⟩
  | 25 => ⟨124, by decide⟩
  | 26 => ⟨126, by decide⟩
  | 27 => ⟨127, by decide⟩
  | _ => ⟨0, by decide⟩

private def validIdx (m : Fin 128) : Option (Fin 28) :=
  match m.1 with
  | 18 => some ⟨0, by decide⟩
  | 19 => some ⟨1, by decide⟩
  | 25 => some ⟨2, by decide⟩
  | 28 => some ⟨3, by decide⟩
  | 30 => some ⟨4, by decide⟩
  | 31 => some ⟨5, by decide⟩
  | 36 => some ⟨6, by decide⟩
  | 38 => some ⟨7, by decide⟩
  | 39 => some ⟨8, by decide⟩
  | 50 => some ⟨9, by decide⟩
  | 51 => some ⟨10, by decide⟩
  | 57 => some ⟨11, by decide⟩
  | 60 => some ⟨12, by decide⟩
  | 62 => some ⟨13, by decide⟩
  | 63 => some ⟨14, by decide⟩
  | 73 => some ⟨15, by decide⟩
  | 76 => some ⟨16, by decide⟩
  | 78 => some ⟨17, by decide⟩
  | 79 => some ⟨18, by decide⟩
  | 100 => some ⟨19, by decide⟩
  | 102 => some ⟨20, by decide⟩
  | 103 => some ⟨21, by decide⟩
  | 114 => some ⟨22, by decide⟩
  | 115 => some ⟨23, by decide⟩
  | 121 => some ⟨24, by decide⟩
  | 124 => some ⟨25, by decide⟩
  | 126 => some ⟨26, by decide⟩
  | 127 => some ⟨27, by decide⟩
  | _ => none

private def badH (a b c : Nat) : Bool :=
  (a == 0 && b == 0 && c == 0) || (a == 1 && b == 0 && c == 1)

private def maskOk (m : Nat) : Bool :=
  !(badH (m % 2) ((m / 2) % 2) ((m / 4) % 2) ||
    badH ((m / 2) % 2) ((m / 4) % 2) ((m / 8) % 2) ||
    badH ((m / 4) % 2) ((m / 8) % 2) ((m / 16) % 2) ||
    badH ((m / 8) % 2) ((m / 16) % 2) ((m / 32) % 2) ||
    badH ((m / 16) % 2) ((m / 32) % 2) ((m / 64) % 2))

private def colOk (a b c : Nat) : Bool :=
  !((a == 0 && b == 0 && c == 1) || (a == 1 && b == 1 && c == 0))

private def compat3 (m1 m2 m3 : Nat) : Bool :=
  colOk (m1 % 2) (m2 % 2) (m3 % 2) &&
  colOk ((m1 / 2) % 2) ((m2 / 2) % 2) ((m3 / 2) % 2) &&
  colOk ((m1 / 4) % 2) ((m2 / 4) % 2) ((m3 / 4) % 2) &&
  colOk ((m1 / 8) % 2) ((m2 / 8) % 2) ((m3 / 8) % 2) &&
  colOk ((m1 / 16) % 2) ((m2 / 16) % 2) ((m3 / 16) % 2) &&
  colOk ((m1 / 32) % 2) ((m2 / 32) % 2) ((m3 / 32) % 2) &&
  colOk ((m1 / 64) % 2) ((m2 / 64) % 2) ((m3 / 64) % 2)

private def compat (i j k : Fin 28) : Bool :=
  compat3 (validMask i).1 (validMask j).1 (validMask k).1

private def clsCoeff (c : Fin 25) (k : Fin 6) : Nat :=
  match c.1, k.1 with
  | 0, 0 => 1
  | 1, 0 => 1
  | 1, 1 => 1
  | 2, 0 => 1
  | 2, 1 => 2
  | 2, 2 => 1
  | 3, 0 => 1
  | 3, 1 => 3
  | 3, 2 => 2
  | 4, 0 => 1
  | 4, 1 => 3
  | 4, 2 => 3
  | 4, 3 => 1
  | 5, 0 => 1
  | 5, 1 => 5
  | 5, 2 => 7
  | 5, 3 => 3
  | 6, 0 => 1
  | 6, 1 => 7
  | 6, 2 => 12
  | 6, 3 => 6
  | 7, 0 => 1
  | 7, 1 => 4
  | 7, 2 => 5
  | 7, 3 => 2
  | 8, 0 => 1
  | 8, 1 => 6
  | 8, 2 => 12
  | 8, 3 => 10
  | 8, 4 => 3
  | 9, 0 => 1
  | 9, 1 => 9
  | 9, 2 => 23
  | 9, 3 => 23
  | 9, 4 => 8
  | 10, 0 => 1
  | 10, 1 => 8
  | 10, 2 => 19
  | 10, 3 => 18
  | 10, 4 => 6
  | 11, 0 => 1
  | 11, 1 => 11
  | 11, 2 => 31
  | 11, 3 => 33
  | 11, 4 => 12
  | 12, 0 => 1
  | 12, 1 => 5
  | 12, 2 => 6
  | 12, 3 => 2
  | 13, 0 => 1
  | 13, 1 => 11
  | 13, 2 => 28
  | 13, 3 => 26
  | 13, 4 => 8
  | 14, 0 => 1
  | 14, 1 => 9
  | 14, 2 => 20
  | 14, 3 => 17
  | 14, 4 => 5
  | 15, 0 => 1
  | 15, 1 => 11
  | 15, 2 => 38
  | 15, 3 => 58
  | 15, 4 => 41
  | 15, 5 => 11
  | 16, 0 => 1
  | 16, 1 => 17
  | 16, 2 => 67
  | 16, 3 => 107
  | 16, 4 => 76
  | 16, 5 => 20
  | 17, 0 => 1
  | 17, 1 => 14
  | 17, 2 => 40
  | 17, 3 => 42
  | 17, 4 => 15
  | 18, 0 => 1
  | 18, 1 => 6
  | 18, 2 => 9
  | 18, 3 => 4
  | 19, 0 => 1
  | 19, 1 => 27
  | 19, 2 => 125
  | 19, 3 => 221
  | 19, 4 => 170
  | 19, 5 => 48
  | 20, 0 => 1
  | 20, 1 => 12
  | 20, 2 => 31
  | 20, 3 => 30
  | 20, 4 => 10
  | 21, 0 => 1
  | 21, 1 => 8
  | 21, 2 => 13
  | 21, 3 => 6
  | 22, 0 => 1
  | 22, 1 => 9
  | 22, 2 => 21
  | 22, 3 => 19
  | 22, 4 => 6
  | 23, 0 => 1
  | 23, 1 => 17
  | 23, 2 => 55
  | 23, 3 => 63
  | 23, 4 => 24
  | 24, 0 => 1
  | 24, 1 => 15
  | 24, 2 => 50
  | 24, 3 => 60
  | 24, 4 => 24
  | _, _ => 0

private def clsRow (i : Nat) : List Nat :=
  match i with
  | 0 => [0, 1, 2, 2, 1, 3, 4, 2, 5, 1, 3, 5, 5, 3, 6, 4, 7, 2, 5, 8, 7, 9, 2, 5, 10, 10, 5, 11]
  | 1 => [1, 0, 1, 12, 3, 1, 8, 5, 2, 3, 1, 3, 13, 6, 3, 2, 14, 5, 2, 15, 9, 7, 5, 2, 5, 16, 11, 5]
  | 2 => [2, 1, 0, 1, 3, 1, 7, 17, 18, 5, 3, 1, 3, 6, 3, 1, 3, 6, 3, 14, 19, 20, 10, 5, 2, 5, 11, 5]
  | 3 => [2, 12, 1, 0, 1, 2, 2, 5, 10, 5, 13, 3, 1, 3, 5, 3, 1, 3, 5, 12, 13, 16, 10, 16, 5, 2, 5, 10]
  | 4 => [1, 3, 3, 1, 0, 1, 5, 2, 5, 3, 6, 6, 3, 1, 3, 6, 3, 1, 3, 13, 12, 13, 5, 11, 11, 5, 2, 5]
  | 5 => [3, 1, 1, 2, 1, 0, 10, 5, 2, 6, 3, 3, 5, 3, 1, 3, 5, 3, 1, 16, 13, 12, 11, 5, 5, 10, 5, 2]
  | 6 => [4, 8, 7, 2, 5, 10, 0, 1, 2, 2, 7, 2, 1, 3, 5, 4, 2, 5, 10, 1, 3, 5, 5, 9, 5, 3, 6, 11]
  | 7 => [2, 5, 17, 5, 2, 5, 1, 0, 1, 1, 3, 21, 3, 1, 3, 22, 5, 2, 5, 3, 1, 3, 3, 6, 23, 6, 3, 6]
  | 8 => [5, 2, 18, 10, 5, 2, 2, 1, 0, 3, 1, 3, 5, 3, 1, 4, 10, 5, 2, 5, 3, 1, 6, 3, 6, 11, 6, 3]
  | 9 => [1, 3, 5, 5, 3, 6, 2, 1, 3, 0, 1, 2, 2, 1, 3, 22, 17, 21, 23, 5, 3, 6, 1, 3, 5, 5, 3, 6]
  | 10 => [3, 1, 3, 13, 6, 3, 7, 3, 1, 1, 0, 1, 12, 3, 1, 18, 19, 23, 21, 9, 6, 3, 3, 1, 3, 13, 6, 3]
  | 11 => [5, 3, 1, 3, 6, 3, 2, 21, 3, 2, 1, 0, 1, 3, 1, 3, 6, 24, 6, 5, 23, 6, 5, 3, 1, 3, 6, 3]
  | 12 => [5, 13, 3, 1, 3, 5, 1, 3, 5, 2, 12, 1, 0, 1, 2, 6, 3, 6, 11, 3, 6, 11, 5, 13, 3, 1, 3, 5]
  | 13 => [3, 6, 6, 3, 1, 3, 3, 1, 3, 1, 3, 3, 1, 0, 1, 24, 6, 3, 6, 6, 3, 6, 3, 6, 6, 3, 1, 3]
  | 14 => [6, 3, 3, 5, 3, 1, 5, 3, 1, 3, 1, 1, 2, 1, 0, 6, 11, 6, 3, 11, 6, 3, 6, 3, 3, 5, 3, 1]
  | 15 => [4, 2, 1, 3, 6, 3, 4, 22, 4, 22, 18, 3, 6, 24, 6, 0, 1, 3, 1, 2, 18, 2, 4, 2, 1, 3, 6, 3]
  | 16 => [7, 14, 3, 1, 3, 5, 2, 5, 10, 17, 19, 6, 3, 6, 11, 1, 0, 1, 2, 1, 3, 5, 18, 20, 3, 1, 3, 5]
  | 17 => [2, 5, 6, 3, 1, 3, 5, 2, 5, 21, 23, 24, 6, 3, 6, 3, 1, 0, 1, 3, 1, 3, 3, 6, 6, 3, 1, 3]
  | 18 => [5, 2, 3, 5, 3, 1, 10, 5, 2, 23, 21, 6, 11, 6, 3, 1, 2, 1, 0, 5, 3, 1, 6, 3, 3, 5, 3, 1]
  | 19 => [8, 15, 14, 12, 13, 16, 1, 3, 5, 5, 9, 5, 3, 6, 11, 2, 1, 3, 5, 0, 1, 2, 2, 7, 2, 1, 3, 5]
  | 20 => [7, 9, 19, 13, 12, 13, 3, 1, 3, 3, 6, 23, 6, 3, 6, 18, 3, 1, 3, 1, 0, 1, 1, 3, 21, 3, 1, 3]
  | 21 => [9, 7, 20, 16, 13, 12, 5, 3, 1, 6, 3, 6, 11, 6, 3, 2, 5, 3, 1, 2, 1, 0, 3, 1, 3, 5, 3, 1]
  | 22 => [2, 5, 10, 10, 5, 11, 5, 3, 6, 1, 3, 5, 5, 3, 6, 4, 18, 3, 6, 2, 1, 3, 0, 1, 2, 2, 1, 3]
  | 23 => [5, 2, 5, 16, 11, 5, 9, 6, 3, 3, 1, 3, 13, 6, 3, 2, 20, 6, 3, 7, 3, 1, 1, 0, 1, 12, 3, 1]
  | 24 => [10, 5, 2, 5, 11, 5, 5, 23, 6, 5, 3, 1, 3, 6, 3, 1, 3, 6, 3, 2, 21, 3, 2, 1, 0, 1, 3, 1]
  | 25 => [10, 16, 5, 2, 5, 10, 3, 6, 11, 5, 13, 3, 1, 3, 5, 3, 1, 3, 5, 1, 3, 5, 2, 12, 1, 0, 1, 2]
  | 26 => [5, 11, 11, 5, 2, 5, 6, 3, 6, 3, 6, 6, 3, 1, 3, 6, 3, 1, 3, 3, 1, 3, 1, 3, 3, 1, 0, 1]
  | 27 => [11, 5, 5, 10, 5, 2, 11, 6, 3, 6, 3, 3, 5, 3, 1, 3, 5, 3, 1, 5, 3, 1, 3, 1, 1, 2, 1, 0]
  | _ => []

private def clsOfNat (i j : Nat) : Nat :=
  (clsRow i).getD j 0

private def cVal (i j : Fin 28) (k : Fin 6) : Nat :=
  clsCoeff ⟨clsOfNat i.1 j.1 % 25, Nat.mod_lt _ (by decide)⟩ k

private def totalC (k : Fin 6) : Nat :=
  match k.1 with
  | 0 => 784
  | 1 => 3560
  | 2 => 6542
  | 3 => 5778
  | 4 => 2414
  | 5 => 374
  | _ => 0

private def sum28 (f : Fin 28 → Nat) : Nat :=
  ((List.finRange 28).map f).sum

private lemma sum28_eq (f : Fin 28 → Nat) : sum28 f = ∑ i : Fin 28, f i := by
  unfold sum28
  rw [← Fin.sum_univ_def]

private lemma validIdx_isSome_iff : ∀ m : Fin 128, (validIdx m).isSome = maskOk m.1 := by
  decide

private lemma validMask_of_validIdx_check :
    ∀ m : Fin 128, (match validIdx m with | none => true | some i => validMask i == m) = true := by
  decide

private lemma validMask_of_validIdx (m : Fin 128) (i : Fin 28) (h : validIdx m = some i) :
    validMask i = m := by
  have hc := validMask_of_validIdx_check m
  rw [h] at hc
  exact beq_iff_eq.mp hc

private lemma validIdx_validMask : ∀ i : Fin 28, validIdx (validMask i) = some i := by
  decide

private def checkPair (i j : Fin 28) : Bool :=
  (cVal i j 0 == 1) &&
  (sum28 (fun l => if compat i j l then cVal j l 0 else 0) == cVal i j 0 + cVal i j 1) &&
  (sum28 (fun l => if compat i j l then cVal j l 1 else 0) == cVal i j 1 + cVal i j 2) &&
  (sum28 (fun l => if compat i j l then cVal j l 2 else 0) == cVal i j 2 + cVal i j 3) &&
  (sum28 (fun l => if compat i j l then cVal j l 3 else 0) == cVal i j 3 + cVal i j 4) &&
  (sum28 (fun l => if compat i j l then cVal j l 4 else 0) == cVal i j 4 + cVal i j 5) &&
  (sum28 (fun l => if compat i j l then cVal j l 5 else 0) == cVal i j 5)

private def checkRow (i : Fin 28) : Bool :=
  (List.finRange 28).all (fun j => checkPair i j)

private lemma checkRow_0 : checkRow ⟨0, by decide⟩ = true := by decide
private lemma checkRow_1 : checkRow ⟨1, by decide⟩ = true := by decide
private lemma checkRow_2 : checkRow ⟨2, by decide⟩ = true := by decide
private lemma checkRow_3 : checkRow ⟨3, by decide⟩ = true := by decide
private lemma checkRow_4 : checkRow ⟨4, by decide⟩ = true := by decide
private lemma checkRow_5 : checkRow ⟨5, by decide⟩ = true := by decide
private lemma checkRow_6 : checkRow ⟨6, by decide⟩ = true := by decide
private lemma checkRow_7 : checkRow ⟨7, by decide⟩ = true := by decide
private lemma checkRow_8 : checkRow ⟨8, by decide⟩ = true := by decide
private lemma checkRow_9 : checkRow ⟨9, by decide⟩ = true := by decide
private lemma checkRow_10 : checkRow ⟨10, by decide⟩ = true := by decide
private lemma checkRow_11 : checkRow ⟨11, by decide⟩ = true := by decide
private lemma checkRow_12 : checkRow ⟨12, by decide⟩ = true := by decide
private lemma checkRow_13 : checkRow ⟨13, by decide⟩ = true := by decide
private lemma checkRow_14 : checkRow ⟨14, by decide⟩ = true := by decide
private lemma checkRow_15 : checkRow ⟨15, by decide⟩ = true := by decide
private lemma checkRow_16 : checkRow ⟨16, by decide⟩ = true := by decide
private lemma checkRow_17 : checkRow ⟨17, by decide⟩ = true := by decide
private lemma checkRow_18 : checkRow ⟨18, by decide⟩ = true := by decide
private lemma checkRow_19 : checkRow ⟨19, by decide⟩ = true := by decide
private lemma checkRow_20 : checkRow ⟨20, by decide⟩ = true := by decide
private lemma checkRow_21 : checkRow ⟨21, by decide⟩ = true := by decide
private lemma checkRow_22 : checkRow ⟨22, by decide⟩ = true := by decide
private lemma checkRow_23 : checkRow ⟨23, by decide⟩ = true := by decide
private lemma checkRow_24 : checkRow ⟨24, by decide⟩ = true := by decide
private lemma checkRow_25 : checkRow ⟨25, by decide⟩ = true := by decide
private lemma checkRow_26 : checkRow ⟨26, by decide⟩ = true := by decide
private lemma checkRow_27 : checkRow ⟨27, by decide⟩ = true := by decide

private lemma checkRow_all (i : Fin 28) : checkRow i = true := by
  fin_cases i
  · exact checkRow_0
  · exact checkRow_1
  · exact checkRow_2
  · exact checkRow_3
  · exact checkRow_4
  · exact checkRow_5
  · exact checkRow_6
  · exact checkRow_7
  · exact checkRow_8
  · exact checkRow_9
  · exact checkRow_10
  · exact checkRow_11
  · exact checkRow_12
  · exact checkRow_13
  · exact checkRow_14
  · exact checkRow_15
  · exact checkRow_16
  · exact checkRow_17
  · exact checkRow_18
  · exact checkRow_19
  · exact checkRow_20
  · exact checkRow_21
  · exact checkRow_22
  · exact checkRow_23
  · exact checkRow_24
  · exact checkRow_25
  · exact checkRow_26
  · exact checkRow_27

private lemma checkPair_all (i j : Fin 28) : checkPair i j = true := by
  have h := checkRow_all i
  unfold checkRow at h
  rw [List.all_eq_true] at h
  exact h j (List.mem_finRange j)

private lemma cVal_zero (i j : Fin 28) : cVal i j 0 = 1 := by
  have h := checkPair_all i j
  simp only [checkPair, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1

private lemma cVal_step_lt (i j : Fin 28) (k : Fin 6) (hk : k.1 < 5) :
    (∑ l : Fin 28, if compat i j l then cVal j l k else 0) =
      cVal i j k + cVal i j ⟨k.1 + 1, by omega⟩ := by
  have h := checkPair_all i j
  simp only [checkPair, Bool.and_eq_true, beq_iff_eq, sum28_eq] at h
  fin_cases k
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · dsimp at hk; omega

private lemma cVal_step_five (i j : Fin 28) :
    (∑ l : Fin 28, if compat i j l then cVal j l 5 else 0) = cVal i j 5 := by
  have h := checkPair_all i j
  simp only [checkPair, Bool.and_eq_true, beq_iff_eq, sum28_eq] at h
  exact h.2

private lemma sum_cVal_eq (k : Fin 6) :
    sum28 (fun i => sum28 (fun j => cVal i j k)) = totalC k := by
  fin_cases k <;> decide

private lemma sum_cVal_finset (k : Fin 6) :
    (∑ i : Fin 28, ∑ j : Fin 28, cVal i j k) = totalC k := by
  have h := sum_cVal_eq k
  simpa only [sum28_eq] using h

-- Transfer count definition and binomial formula
private def cnt : ℕ → Fin 28 → Fin 28 → ℕ
  | 0, _, _ => 1
  | m + 1, i, j => ∑ l : Fin 28, if compat i j l then cnt m j l else 0

private lemma cnt_eq_binom (m : ℕ) (i j : Fin 28) :
    cnt m i j = ∑ k : Fin 6, cVal i j k * Nat.choose m k.1 := by
  induction m generalizing i j with
  | zero =>
    simp only [cnt, Fin.sum_univ_six]
    simp [cVal_zero]
  | succ m ih =>
    simp only [cnt]
    have h1 : (∑ l : Fin 28, if compat i j l then cnt m j l else 0) =
        ∑ l : Fin 28, ∑ k : Fin 6, (if compat i j l then cVal j l k else 0) * Nat.choose m k.1 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with h
      · exact ih j l
      · simp
    rw [h1, Finset.sum_comm]
    have h2 : ∀ k : Fin 6,
        (∑ l : Fin 28, (if compat i j l then cVal j l k else 0) * Nat.choose m k.1) =
        (∑ l : Fin 28, if compat i j l then cVal j l k else 0) * Nat.choose m k.1 := fun k => by
      rw [Finset.sum_mul]
    simp_rw [h2]
    rw [Fin.sum_univ_six, Fin.sum_univ_six]
    have s0 := cVal_step_lt i j 0 (by decide)
    have s1 := cVal_step_lt i j 1 (by decide)
    have s2 := cVal_step_lt i j 2 (by decide)
    have s3 := cVal_step_lt i j 3 (by decide)
    have s4 := cVal_step_lt i j 4 (by decide)
    have s5 := cVal_step_five i j
    change (∑ l : Fin 28, if compat i j l then cVal j l 0 else 0) = cVal i j 0 + cVal i j 1 at s0
    change (∑ l : Fin 28, if compat i j l then cVal j l 1 else 0) = cVal i j 1 + cVal i j 2 at s1
    change (∑ l : Fin 28, if compat i j l then cVal j l 2 else 0) = cVal i j 2 + cVal i j 3 at s2
    change (∑ l : Fin 28, if compat i j l then cVal j l 3 else 0) = cVal i j 3 + cVal i j 4 at s3
    change (∑ l : Fin 28, if compat i j l then cVal j l 4 else 0) = cVal i j 4 + cVal i j 5 at s4
    rw [s0, s1, s2, s3, s4, s5]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl,
      show (5 : Fin 6).1 = 5 from rfl, Nat.choose_zero_right, Nat.choose_succ_succ]
    ring

private lemma sum_cnt_eq (m : ℕ) :
    (∑ i : Fin 28, ∑ j : Fin 28, cnt m i j) =
      784 * Nat.choose m 0 + 3560 * Nat.choose m 1 + 6542 * Nat.choose m 2 +
      5778 * Nat.choose m 3 + 2414 * Nat.choose m 4 + 374 * Nat.choose m 5 := by
  simp_rw [cnt_eq_binom, Fin.sum_univ_six, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [sum_cVal_finset 0, sum_cVal_finset 1, sum_cVal_finset 2,
      sum_cVal_finset 3, sum_cVal_finset 4, sum_cVal_finset 5]
  rfl

-- Row encoding / decoding
private def encode7 (r : Fin 7 → Fin 2) : Fin 128 :=
  ⟨(r 0).1 + 2 * (r 1).1 + 4 * (r 2).1 + 8 * (r 3).1 +
    16 * (r 4).1 + 32 * (r 5).1 + 64 * (r 6).1, by
    have h0 := (r 0).2; have h1 := (r 1).2; have h2 := (r 2).2
    have h3 := (r 3).2; have h4 := (r 4).2; have h5 := (r 5).2; have h6 := (r 6).2
    omega⟩

private def decode7 (m : Fin 128) (j : Fin 7) : Fin 2 :=
  ⟨(m.1 / 2 ^ j.1) % 2, Nat.mod_lt _ (by decide)⟩

private lemma decode7_encode7 (r : Fin 7 → Fin 2) : decode7 (encode7 r) = r := by
  ext j
  have h0 := (r 0).2; have h1 := (r 1).2; have h2 := (r 2).2
  have h3 := (r 3).2; have h4 := (r 4).2; have h5 := (r 5).2; have h6 := (r 6).2
  fin_cases j <;> simp [decode7, encode7] <;> omega

private lemma encode7_decode7 (m : Fin 128) : encode7 (decode7 m) = m := by
  ext
  have hm := m.2
  simp [encode7, decode7]
  omega

private lemma badH_eq_false_iff (a b c : ℕ) :
    badH a b c = false ↔ ((a, b, c) ≠ (0, 0, 0) ∧ (a, b, c) ≠ (1, 0, 1)) := by
  unfold badH
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
    Prod.mk.injEq, not_and]
  tauto

private lemma colOk_eq_true_iff (a b c : ℕ) :
    colOk a b c = true ↔ ((a, b, c) ≠ (0, 0, 1) ∧ (a, b, c) ≠ (1, 1, 0)) := by
  unfold colOk
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
  tauto

private def rowOk (r : Fin 7 → Fin 2) : Prop :=
  ∀ j : ℕ, (hj : j < 5) →
    ((r ⟨j, by omega⟩ : ℕ), (r ⟨j + 1, by omega⟩ : ℕ), (r ⟨j + 2, by omega⟩ : ℕ)) ≠ (0, 0, 0) ∧
    ((r ⟨j, by omega⟩ : ℕ), (r ⟨j + 1, by omega⟩ : ℕ), (r ⟨j + 2, by omega⟩ : ℕ)) ≠ (1, 0, 1)

private lemma rowOk_iff_maskOk (r : Fin 7 → Fin 2) :
    rowOk r ↔ maskOk (encode7 r).1 = true := by
  have hbit : ∀ j : Fin 7, ((encode7 r).1 / 2 ^ j.1) % 2 = (r j).1 := fun j => by
    have := congrFun (decode7_encode7 r) j
    exact congrArg Fin.val this
  have b0 : (encode7 r).1 % 2 = (r 0).1 := by simpa using hbit 0
  have b1 : ((encode7 r).1 / 2) % 2 = (r 1).1 := by simpa using hbit 1
  have b2 : ((encode7 r).1 / 4) % 2 = (r 2).1 := by simpa using hbit 2
  have b3 : ((encode7 r).1 / 8) % 2 = (r 3).1 := by simpa using hbit 3
  have b4 : ((encode7 r).1 / 16) % 2 = (r 4).1 := by simpa using hbit 4
  have b5 : ((encode7 r).1 / 32) % 2 = (r 5).1 := by simpa using hbit 5
  have b6 : ((encode7 r).1 / 64) % 2 = (r 6).1 := by simpa using hbit 6
  unfold maskOk
  rw [b0, b1, b2, b3, b4, b5, b6]
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, badH_eq_false_iff]
  constructor
  · intro h
    exact ⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩, h 4 (by omega)⟩
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ j hj
    interval_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

private def validRow (i : Fin 28) : Fin 7 → Fin 2 := decode7 (validMask i)

private lemma validRow_ok (i : Fin 28) : rowOk (validRow i) := by
  rw [rowOk_iff_maskOk, validRow, encode7_decode7, ← validIdx_isSome_iff, validIdx_validMask]
  rfl

private lemma validRow_inj : Function.Injective validRow := by
  intro i j h
  have h1 : validMask i = validMask j := by
    have := congrArg encode7 h
    simpa only [validRow, encode7_decode7] using this
  have h2 : validIdx (validMask i) = validIdx (validMask j) := congrArg validIdx h1
  rw [validIdx_validMask, validIdx_validMask] at h2
  exact Option.some.inj h2

private lemma exists_validRow_of_rowOk {r : Fin 7 → Fin 2} (hr : rowOk r) :
    ∃ i : Fin 28, validRow i = r := by
  have hm : (validIdx (encode7 r)).isSome = true := by
    rw [validIdx_isSome_iff]
    exact (rowOk_iff_maskOk r).mp hr
  cases h : validIdx (encode7 r) with
  | none => simp [h] at hm
  | some i =>
    refine ⟨i, ?_⟩
    rw [validRow, validMask_of_validIdx _ _ h, decode7_encode7]

private def vertOk (r1 r2 r3 : Fin 7 → Fin 2) : Prop :=
  ∀ j : Fin 7,
    ((r1 j : ℕ), (r2 j : ℕ), (r3 j : ℕ)) ≠ (0, 0, 1) ∧
    ((r1 j : ℕ), (r2 j : ℕ), (r3 j : ℕ)) ≠ (1, 1, 0)

private lemma vertOk_iff_compat (i j k : Fin 28) :
    vertOk (validRow i) (validRow j) (validRow k) ↔ compat i j k = true := by
  unfold vertOk compat compat3 validRow decode7
  simp only [Bool.and_eq_true, colOk_eq_true_iff]
  constructor
  · intro h
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa using h 0
    · simpa using h 1
    · simpa using h 2
    · simpa using h 3
    · simpa using h 4
    · simpa using h 5
    · simpa using h 6
  · rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ c
    fin_cases c
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4
    · simpa using h5
    · simpa using h6

private def validSeq (n : ℕ) (s : Fin n → Fin 28) : Prop :=
  ∀ i : ℕ, (hi : i + 2 < n) →
    compat (s ⟨i, by omega⟩) (s ⟨i + 1, by omega⟩) (s ⟨i + 2, hi⟩) = true

private instance decValidSeq (n : ℕ) (s : Fin n → Fin 28) : Decidable (validSeq n s) :=
  decidable_of_iff
    (∀ i : Fin (n - 2),
      compat (s ⟨i.1, by omega⟩) (s ⟨i.1 + 1, by omega⟩) (s ⟨i.1 + 2, by omega⟩) = true)
    ⟨fun h i hi => h ⟨i, by omega⟩, fun h i => h i.1 (by omega)⟩

private lemma avoids_iff {n : ℕ} (x : Fin n → Fin 7 → Fin 2) :
    OMA.S_oeis_a207304.avoids x = true ↔
      (∀ i : Fin n, rowOk (x i)) ∧
      (∀ i : ℕ, (hi : i + 2 < n) → vertOk (x ⟨i, by omega⟩) (x ⟨i + 1, by omega⟩) (x ⟨i + 2, hi⟩)) := by
  unfold OMA.S_oeis_a207304.avoids
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hh, hv⟩
    constructor
    · intro i j hj
      have := hh i.1 i.2 j (by omega)
      simpa [OMA.S_oeis_a207304.get, i.2, show j < 7 by omega, show j + 1 < 7 by omega,
        show j + 2 < 7 by omega] using this
    · intro i hi j
      have := hv i (by omega) j.1 j.2
      simpa [OMA.S_oeis_a207304.get, j.2, show i < n by omega, show i + 1 < n by omega, hi] using this
  · rintro ⟨hh, hv⟩
    constructor
    · intro i hi j hj
      have := hh ⟨i, hi⟩ j (by omega)
      simpa [OMA.S_oeis_a207304.get, hi, show j < 7 by omega, show j + 1 < 7 by omega,
        show j + 2 < 7 by omega] using this
    · intro i hi j hj
      have := hv i (by omega) ⟨j, hj⟩
      simpa [OMA.S_oeis_a207304.get, hj, show i < n by omega, show i + 1 < n by omega,
        show i + 2 < n by omega] using this

private lemma card_avoids_eq_card_validSeq (n : ℕ) :
    ((Finset.univ : Finset (Fin n → Fin 7 → Fin 2)).filter
      (fun x => OMA.S_oeis_a207304.avoids x)).card =
    Fintype.card {s : Fin n → Fin 28 // validSeq n s} := by
  rw [← Fintype.card_subtype]
  symm
  refine Fintype.card_congr ?_
  refine Equiv.ofBijective
    (fun s : {s : Fin n → Fin 28 // validSeq n s} =>
      ⟨fun i => validRow (s.1 i), by
        rw [avoids_iff]
        exact ⟨fun i => validRow_ok (s.1 i),
          fun i hi => (vertOk_iff_compat _ _ _).mpr (s.2 i hi)⟩⟩)
    ⟨?_, ?_⟩
  · intro s1 s2 h
    ext i
    have hrow : validRow (s1.1 i) = validRow (s2.1 i) := congrFun (congrArg Subtype.val h) i
    exact congrArg Fin.val (validRow_inj hrow)
  · rintro ⟨x, hx⟩
    rw [avoids_iff] at hx
    rcases hx with ⟨hrow, hvert⟩
    choose f hf using fun i : Fin n => exists_validRow_of_rowOk (hrow i)
    refine ⟨⟨f, ?_⟩, ?_⟩
    · intro i hi
      rw [← vertOk_iff_compat, hf, hf, hf]
      exact hvert i hi
    · ext i j
      exact congrArg Fin.val (congrFun (hf i) j)

private abbrev Starting (m : ℕ) (i j : Fin 28) : Type :=
  {s : Fin (m + 2) → Fin 28 // validSeq (m + 2) s ∧ s 0 = i ∧ s 1 = j}

private lemma card_starting_eq_cnt (m : ℕ) (i j : Fin 28) :
    Fintype.card (Starting m i j) = cnt m i j := by
  induction m generalizing i j with
  | zero =>
    simp only [cnt]
    have huniq : Unique (Starting 0 i j) :=
      { default := ⟨Fin.cons i (Fin.cons j Fin.elim0),
          ⟨fun r hr => by omega, rfl, rfl⟩⟩
        uniq := by
          rintro ⟨s, _, hs0, hs1⟩
          apply Subtype.ext
          funext r
          fin_cases r
          · exact hs0
          · exact hs1 }
    exact Fintype.card_unique
  | succ m ih =>
    simp only [cnt]
    have heq : Starting (m + 1) i j ≃
        Σ k : {k : Fin 28 // compat i j k = true}, Starting m j k.1 :=
      { toFun := fun ⟨s, hval, hs0, hs1⟩ =>
          ⟨⟨s ⟨2, by omega⟩, by
              have h0 := hval 0 (by omega)
              have e0 : (⟨0, by omega⟩ : Fin (m + 3)) = 0 := rfl
              have e1 : (⟨1, by omega⟩ : Fin (m + 3)) = 1 := rfl
              rw [e0, e1, hs0, hs1] at h0
              exact h0⟩,
            ⟨fun r => s r.succ,
              ⟨fun r hr => by
                have h := hval (r + 1) (by omega)
                exact h,
               by simpa using hs1, rfl⟩⟩⟩
        invFun := fun ⟨⟨k, hk⟩, ⟨t, htval, ht0, ht1⟩⟩ =>
          ⟨Fin.cons i t,
            ⟨fun r hr => by
              cases r with
              | zero =>
                have e0 : (Fin.cons i t : Fin (m + 3) → Fin 28) ⟨0, by omega⟩ = i := rfl
                have e1 : (Fin.cons i t : Fin (m + 3) → Fin 28) ⟨1, by omega⟩ = j := by
                  change t 0 = j; exact ht0
                have e2 : (Fin.cons i t : Fin (m + 3) → Fin 28) ⟨2, hr⟩ = k := by
                  change t 1 = k; exact ht1
                rw [e0, e1, e2]
                exact hk
              | succ r' =>
                have e0 : (Fin.cons i t : Fin (m + 3) → Fin 28) ⟨r' + 1, by omega⟩ = t ⟨r', by omega⟩ := rfl
                have e1 : (Fin.cons i t : Fin (m + 3) → Fin 28) ⟨r' + 1 + 1, by omega⟩ = t ⟨r' + 1, by omega⟩ := rfl
                have e2 : (Fin.cons i t : Fin (m + 3) → Fin 28) ⟨r' + 1 + 2, hr⟩ = t ⟨r' + 2, by omega⟩ := rfl
                rw [e0, e1, e2]
                exact htval r' (by omega),
             rfl, by simpa using ht0⟩⟩
        left_inv := by
          rintro ⟨s, hval, hs0, hs1⟩
          apply Subtype.ext
          funext r
          refine Fin.cases ?_ ?_ r
          · simpa using hs0.symm
          · intro r'; rfl
        right_inv := by
          rintro ⟨⟨k, hk⟩, ⟨t, htval, ht0, ht1⟩⟩
          cases ht1
          rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
    have h1 : (∑ k : {k : Fin 28 // compat i j k = true}, Fintype.card (Starting m j k.1)) =
        ∑ k : {k : Fin 28 // compat i j k = true}, cnt m j k.1 :=
      Finset.sum_congr rfl fun k _ => ih j k.1
    rw [h1, ← Finset.sum_filter]
    symm
    exact Finset.sum_subtype (Finset.univ.filter fun k : Fin 28 => compat i j k = true)
      (fun k => by simp) (fun k => cnt m j k)

private lemma a_one : OMA.S_oeis_a207304.a 1 = 28 := by
  unfold OMA.S_oeis_a207304.a
  rw [card_avoids_eq_card_validSeq 1]
  have heq : {s : Fin 1 → Fin 28 // validSeq 1 s} ≃ Fin 28 :=
    { toFun := fun s => s.1 0
      invFun := fun i => ⟨fun _ => i, fun r hr => by omega⟩
      left_inv := fun ⟨s, _⟩ => by
        apply Subtype.ext
        funext r
        have : r = 0 := Subsingleton.elim r 0
        rw [this]
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_fin]
  rfl

private lemma a_add_two (m : ℕ) :
    OMA.S_oeis_a207304.a (m + 2) =
      784 * (Nat.choose m 0 : ℤ) + 3560 * (Nat.choose m 1 : ℤ) + 6542 * (Nat.choose m 2 : ℤ) +
      5778 * (Nat.choose m 3 : ℤ) + 2414 * (Nat.choose m 4 : ℤ) + 374 * (Nat.choose m 5 : ℤ) := by
  unfold OMA.S_oeis_a207304.a
  rw [card_avoids_eq_card_validSeq (m + 2)]
  have heq : {s : Fin (m + 2) → Fin 28 // validSeq (m + 2) s} ≃
      Σ p : Fin 28 × Fin 28, Starting m p.1 p.2 :=
    { toFun := fun ⟨s, hs⟩ => ⟨(s 0, s 1), ⟨s, hs, rfl, rfl⟩⟩
      invFun := fun ⟨_, ⟨s, hs, _, _⟩⟩ => ⟨s, hs⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨i, j⟩, ⟨s, hs, hs0, hs1⟩⟩ => by
        cases hs0; cases hs1; rfl }
  rw [Fintype.card_congr heq, Fintype.card_sigma, Fintype.sum_prod_type]
  simp_rw [card_starting_eq_cnt]
  rw [sum_cnt_eq]
  push_cast
  ring

private lemma choose_diff6 (m : ℕ) (k : ℕ) (hk : k ≤ 5) :
    (Nat.choose (m + 6) k : ℚ) - 6 * (Nat.choose (m + 5) k : ℚ) +
    15 * (Nat.choose (m + 4) k : ℚ) - 20 * (Nat.choose (m + 3) k : ℚ) +
    15 * (Nat.choose (m + 2) k : ℚ) - 6 * (Nat.choose (m + 1) k : ℚ) +
    (Nat.choose m k : ℚ) = 0 := by
  interval_cases k <;> simp [Nat.choose_succ_succ] <;> ring

private lemma a_recurrence (n : ℕ) (hn : 7 ≤ n) :
    (OMA.S_oeis_a207304.a n : ℚ) =
      6 * (OMA.S_oeis_a207304.a (n - 1) : ℚ) - 15 * (OMA.S_oeis_a207304.a (n - 2) : ℚ) +
      20 * (OMA.S_oeis_a207304.a (n - 3) : ℚ) - 15 * (OMA.S_oeis_a207304.a (n - 4) : ℚ) +
      6 * (OMA.S_oeis_a207304.a (n - 5) : ℚ) - (OMA.S_oeis_a207304.a (n - 6) : ℚ) := by
  by_cases h7 : n = 7
  · subst h7
    have h1 := a_one
    have h2 := a_add_two 0; have h3 := a_add_two 1; have h4 := a_add_two 2
    have h5 := a_add_two 3; have h6 := a_add_two 4; have h7' := a_add_two 5
    norm_num [Nat.choose] at h2 h3 h4 h5 h6 h7'
    norm_num [h1, h2, h3, h4, h5, h6, h7']
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have h0 := a_add_two m
    have h1 := a_add_two (m + 1)
    have h2 := a_add_two (m + 2)
    have h3 := a_add_two (m + 3)
    have h4 := a_add_two (m + 4)
    have h5 := a_add_two (m + 5)
    have h6 := a_add_two (m + 6)
    have e1 : m + 8 - 1 = m + 7 := by omega
    have e2 : m + 8 - 2 = m + 6 := by omega
    have e3 : m + 8 - 3 = m + 5 := by omega
    have e4 : m + 8 - 4 = m + 4 := by omega
    have e5 : m + 8 - 5 = m + 3 := by omega
    have e6 : m + 8 - 6 = m + 2 := by omega
    rw [e1, e2, e3, e4, e5, e6]
    have d0 := choose_diff6 m 0 (by decide)
    have d1 := choose_diff6 m 1 (by decide)
    have d2 := choose_diff6 m 2 (by decide)
    have d3 := choose_diff6 m 3 (by decide)
    have d4 := choose_diff6 m 4 (by decide)
    have d5 := choose_diff6 m 5 (by decide)
    have q0 : (OMA.S_oeis_a207304.a (m + 2) : ℚ) =
        784 * (Nat.choose m 0 : ℚ) + 3560 * (Nat.choose m 1 : ℚ) + 6542 * (Nat.choose m 2 : ℚ) +
        5778 * (Nat.choose m 3 : ℚ) + 2414 * (Nat.choose m 4 : ℚ) + 374 * (Nat.choose m 5 : ℚ) := by
      exact_mod_cast h0
    have q1 : (OMA.S_oeis_a207304.a (m + 3) : ℚ) =
        784 * (Nat.choose (m + 1) 0 : ℚ) + 3560 * (Nat.choose (m + 1) 1 : ℚ) +
        6542 * (Nat.choose (m + 1) 2 : ℚ) + 5778 * (Nat.choose (m + 1) 3 : ℚ) +
        2414 * (Nat.choose (m + 1) 4 : ℚ) + 374 * (Nat.choose (m + 1) 5 : ℚ) := by
      exact_mod_cast h1
    have q2 : (OMA.S_oeis_a207304.a (m + 4) : ℚ) =
        784 * (Nat.choose (m + 2) 0 : ℚ) + 3560 * (Nat.choose (m + 2) 1 : ℚ) +
        6542 * (Nat.choose (m + 2) 2 : ℚ) + 5778 * (Nat.choose (m + 2) 3 : ℚ) +
        2414 * (Nat.choose (m + 2) 4 : ℚ) + 374 * (Nat.choose (m + 2) 5 : ℚ) := by
      exact_mod_cast h2
    have q3 : (OMA.S_oeis_a207304.a (m + 5) : ℚ) =
        784 * (Nat.choose (m + 3) 0 : ℚ) + 3560 * (Nat.choose (m + 3) 1 : ℚ) +
        6542 * (Nat.choose (m + 3) 2 : ℚ) + 5778 * (Nat.choose (m + 3) 3 : ℚ) +
        2414 * (Nat.choose (m + 3) 4 : ℚ) + 374 * (Nat.choose (m + 3) 5 : ℚ) := by
      exact_mod_cast h3
    have q4 : (OMA.S_oeis_a207304.a (m + 6) : ℚ) =
        784 * (Nat.choose (m + 4) 0 : ℚ) + 3560 * (Nat.choose (m + 4) 1 : ℚ) +
        6542 * (Nat.choose (m + 4) 2 : ℚ) + 5778 * (Nat.choose (m + 4) 3 : ℚ) +
        2414 * (Nat.choose (m + 4) 4 : ℚ) + 374 * (Nat.choose (m + 4) 5 : ℚ) := by
      exact_mod_cast h4
    have q5 : (OMA.S_oeis_a207304.a (m + 7) : ℚ) =
        784 * (Nat.choose (m + 5) 0 : ℚ) + 3560 * (Nat.choose (m + 5) 1 : ℚ) +
        6542 * (Nat.choose (m + 5) 2 : ℚ) + 5778 * (Nat.choose (m + 5) 3 : ℚ) +
        2414 * (Nat.choose (m + 5) 4 : ℚ) + 374 * (Nat.choose (m + 5) 5 : ℚ) := by
      exact_mod_cast h5
    have q6 : (OMA.S_oeis_a207304.a (m + 8) : ℚ) =
        784 * (Nat.choose (m + 6) 0 : ℚ) + 3560 * (Nat.choose (m + 6) 1 : ℚ) +
        6542 * (Nat.choose (m + 6) 2 : ℚ) + 5778 * (Nat.choose (m + 6) 3 : ℚ) +
        2414 * (Nat.choose (m + 6) 4 : ℚ) + 374 * (Nat.choose (m + 6) 5 : ℚ) := by
      exact_mod_cast h6
    rw [q0, q1, q2, q3, q4, q5, q6]
    linear_combination 784 * d0 + 3560 * d1 + 6542 * d2 + 5778 * d3 + 2414 * d4 + 374 * d5

open PowerSeries in
private lemma gf_proved :
    PowerSeries.mk (fun n => if n < 1 then 0 else (OMA.S_oeis_a207304.a n : ℚ)) *
      ((1 - X) ^ 6 : PowerSeries ℚ) =
      2 * X * (14 + 308 * X + 30 * X ^ 2 - 209 * X ^ 3 + 46 * X ^ 4 - 2 * X ^ 5) := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n < 1 then 0 else (OMA.S_oeis_a207304.a n : ℚ))
  have hlhs : F * ((1 - X) ^ 6 : PowerSeries ℚ) =
      F - C 6 * (X ^ 1 * F) + C 15 * (X ^ 2 * F) - C 20 * (X ^ 3 * F) +
      C 15 * (X ^ 4 * F) - C 6 * (X ^ 5 * F) + X ^ 6 * F := by
    simp only [map_ofNat, pow_one]
    ring
  have hrhs : (2 * X * (14 + 308 * X + 30 * X ^ 2 - 209 * X ^ 3 + 46 * X ^ 4 - 2 * X ^ 5) : PowerSeries ℚ) =
      C 28 * X ^ 1 + C 616 * X ^ 2 + C 60 * X ^ 3 - C 418 * X ^ 4 + C 92 * X ^ 5 - C 4 * X ^ 6 := by
    simp only [map_ofNat, pow_one]
    ring
  rw [hlhs, hrhs]
  have h1 := a_one
  have h2 := a_add_two 0; have h3 := a_add_two 1; have h4 := a_add_two 2
  have h5 := a_add_two 3; have h6 := a_add_two 4
  norm_num [Nat.choose] at h2 h3 h4 h5 h6
  ext n
  have hF : ∀ m : ℕ, PowerSeries.coeff m F = if m < 1 then 0 else (OMA.S_oeis_a207304.a m : ℚ) :=
    fun m => PowerSeries.coeff_mk m _
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow, hF]
  by_cases hn7 : 7 ≤ n
  · have hrec := a_recurrence n hn7
    have c1 : 1 ≤ n := by omega
    have c2 : 2 ≤ n := by omega
    have c3 : 3 ≤ n := by omega
    have c4 : 4 ≤ n := by omega
    have c5 : 5 ≤ n := by omega
    have c6 : 6 ≤ n := by omega
    have n0 : ¬ n < 1 := by omega
    have n1 : ¬ n - 1 < 1 := by omega
    have n2 : ¬ n - 2 < 1 := by omega
    have n3 : ¬ n - 3 < 1 := by omega
    have n4 : ¬ n - 4 < 1 := by omega
    have n5 : ¬ n - 5 < 1 := by omega
    have n6 : ¬ n - 6 < 1 := by omega
    have e1 : n ≠ 1 := by omega
    have e2 : n ≠ 2 := by omega
    have e3 : n ≠ 3 := by omega
    have e4 : n ≠ 4 := by omega
    have e5 : n ≠ 5 := by omega
    have e6 : n ≠ 6 := by omega
    simp only [c1, c2, c3, c4, c5, c6, n0, n1, n2, n3, n4, n5, n6, e1, e2, e3, e4, e5, e6,
      ↓reduceIte, mul_zero, add_zero, sub_zero]
    linarith
  · interval_cases n <;> simp [h1, h2, h3, h4, h5, h6] <;> norm_num

private lemma main_proved :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (OMA.S_oeis_a207304.a n : ℚ)) *
        ((1 - PowerSeries.X) ^ 6 : PowerSeries ℚ) =
      2 * PowerSeries.X * (14 + 308 * PowerSeries.X + 30 * PowerSeries.X ^ 2 -
        209 * PowerSeries.X ^ 3 + 46 * PowerSeries.X ^ 4 - 2 * PowerSeries.X ^ 5)) ∧
    (∀ n : ℕ, 7 ≤ n → (OMA.S_oeis_a207304.a n : ℚ) =
      6 * OMA.S_oeis_a207304.a (n - 1) - 15 * OMA.S_oeis_a207304.a (n - 2) +
      20 * OMA.S_oeis_a207304.a (n - 3) - 15 * OMA.S_oeis_a207304.a (n - 4) +
      6 * OMA.S_oeis_a207304.a (n - 5) - OMA.S_oeis_a207304.a (n - 6)) :=
  ⟨gf_proved, a_recurrence⟩

end OMA.P_oeis_a207304

theorem OMA.solution : type_of% @OMA.S_oeis_a207304.main :=
  OMA.P_oeis_a207304.main_proved
