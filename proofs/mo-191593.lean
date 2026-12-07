import OMAStatements.S_mo_191593

open OMA.S_mo_191593

private def get2 (t : List (List ℕ)) (i j : ℕ) : ℕ :=
  (((t.drop i).headD []).drop j).headD 0

private def mkSq (t : List (List ℕ)) (i j : Fin 10) : Fin 10 :=
  ⟨get2 t i.1 j.1 % 10, Nat.mod_lt _ (by decide)⟩

private def sqL_tbl : List (List ℕ) :=
  [[0, 7, 8, 9, 1, 3, 2, 5, 6, 4], [3, 1, 7, 8, 9, 2, 4, 6, 0, 5],
   [5, 4, 2, 7, 8, 9, 3, 0, 1, 6], [4, 6, 5, 3, 7, 8, 9, 1, 2, 0],
   [9, 5, 0, 6, 4, 7, 8, 2, 3, 1], [8, 9, 6, 1, 0, 5, 7, 3, 4, 2],
   [7, 8, 9, 0, 2, 1, 6, 4, 5, 3], [2, 3, 4, 5, 6, 0, 1, 7, 8, 9],
   [6, 0, 1, 2, 3, 4, 5, 8, 9, 7], [1, 2, 3, 4, 5, 6, 0, 9, 7, 8]]

private def sqM_tbl : List (List ℕ) :=
  [[0, 2, 4, 6, 7, 8, 9, 1, 3, 5], [9, 1, 3, 5, 0, 7, 8, 2, 4, 6],
   [8, 9, 2, 4, 6, 1, 7, 3, 5, 0], [7, 8, 9, 3, 5, 0, 2, 4, 6, 1],
   [3, 7, 8, 9, 4, 6, 1, 5, 0, 2], [2, 4, 7, 8, 9, 5, 0, 6, 1, 3],
   [1, 3, 5, 7, 8, 9, 6, 0, 2, 4], [4, 5, 6, 0, 1, 2, 3, 7, 8, 9],
   [5, 6, 0, 1, 2, 3, 4, 9, 7, 8], [6, 0, 1, 2, 3, 4, 5, 8, 9, 7]]

private def rowInvL_tbl : List (List ℕ) :=
  [[0, 4, 6, 5, 9, 7, 8, 1, 2, 3], [8, 1, 5, 0, 6, 9, 7, 2, 3, 4],
   [7, 8, 2, 6, 1, 0, 9, 3, 4, 5], [9, 7, 8, 3, 0, 2, 1, 4, 5, 6],
   [2, 9, 7, 8, 4, 1, 3, 5, 6, 0], [4, 3, 9, 7, 8, 5, 2, 6, 0, 1],
   [3, 5, 4, 9, 7, 8, 6, 0, 1, 2], [5, 6, 0, 1, 2, 3, 4, 7, 8, 9],
   [1, 2, 3, 4, 5, 6, 0, 9, 7, 8], [6, 0, 1, 2, 3, 4, 5, 8, 9, 7]]

private def colInvL_tbl : List (List ℕ) :=
  [[0, 8, 4, 6, 5, 7, 9, 2, 1, 3], [9, 1, 8, 5, 0, 6, 7, 3, 2, 4],
   [7, 9, 2, 8, 6, 1, 0, 4, 3, 5], [1, 7, 9, 3, 8, 0, 2, 5, 4, 6],
   [3, 2, 7, 9, 4, 8, 1, 6, 5, 0], [2, 4, 3, 7, 9, 5, 8, 0, 6, 1],
   [8, 3, 5, 4, 7, 9, 6, 1, 0, 2], [6, 0, 1, 2, 3, 4, 5, 7, 9, 8],
   [5, 6, 0, 1, 2, 3, 4, 8, 7, 9], [4, 5, 6, 0, 1, 2, 3, 9, 8, 7]]

private def rowInvM_tbl : List (List ℕ) :=
  [[0, 7, 1, 8, 2, 9, 3, 4, 5, 6], [4, 1, 7, 2, 8, 3, 9, 5, 6, 0],
   [9, 5, 2, 7, 3, 8, 4, 6, 0, 1], [5, 9, 6, 3, 7, 4, 8, 0, 1, 2],
   [8, 6, 9, 0, 4, 7, 5, 1, 2, 3], [6, 8, 0, 9, 1, 5, 7, 2, 3, 4],
   [7, 0, 8, 1, 9, 2, 6, 3, 4, 5], [3, 4, 5, 6, 0, 1, 2, 7, 8, 9],
   [2, 3, 4, 5, 6, 0, 1, 8, 9, 7], [1, 2, 3, 4, 5, 6, 0, 9, 7, 8]]

private def colInvM_tbl : List (List ℕ) :=
  [[0, 9, 8, 7, 1, 3, 5, 6, 4, 2], [6, 1, 9, 8, 7, 2, 4, 0, 5, 3],
   [5, 0, 2, 9, 8, 7, 3, 1, 6, 4], [4, 6, 1, 3, 9, 8, 7, 2, 0, 5],
   [7, 5, 0, 2, 4, 9, 8, 3, 1, 6], [8, 7, 6, 1, 3, 5, 9, 4, 2, 0],
   [9, 8, 7, 0, 2, 4, 6, 5, 3, 1], [3, 4, 5, 6, 0, 1, 2, 7, 8, 9],
   [2, 3, 4, 5, 6, 0, 1, 9, 7, 8], [1, 2, 3, 4, 5, 6, 0, 8, 9, 7]]

private def pairInvR_tbl : List (List ℕ) :=
  [[0, 3, 7, 2, 1, 9, 8, 6, 4, 5], [8, 1, 4, 7, 3, 2, 9, 0, 5, 6],
   [9, 8, 2, 5, 7, 4, 3, 1, 6, 0], [4, 9, 8, 3, 6, 7, 5, 2, 0, 1],
   [6, 5, 9, 8, 4, 0, 7, 3, 1, 2], [7, 0, 6, 9, 8, 5, 1, 4, 2, 3],
   [2, 7, 1, 0, 9, 8, 6, 5, 3, 4], [5, 6, 0, 1, 2, 3, 4, 7, 8, 9],
   [3, 4, 5, 6, 0, 1, 2, 9, 7, 8], [1, 2, 3, 4, 5, 6, 0, 8, 9, 7]]

private def pairInvC_tbl : List (List ℕ) :=
  [[0, 9, 5, 7, 8, 6, 1, 3, 2, 4], [2, 1, 9, 6, 7, 8, 0, 4, 3, 5],
   [1, 3, 2, 9, 0, 7, 8, 5, 4, 6], [8, 2, 4, 3, 9, 1, 7, 6, 5, 0],
   [7, 8, 3, 5, 4, 9, 2, 0, 6, 1], [3, 7, 8, 4, 6, 5, 9, 1, 0, 2],
   [9, 4, 7, 8, 5, 0, 6, 2, 1, 3], [6, 0, 1, 2, 3, 4, 5, 7, 9, 8],
   [5, 6, 0, 1, 2, 3, 4, 9, 8, 7], [4, 5, 6, 0, 1, 2, 3, 8, 7, 9]]

private def checkRow (inv tbl : List (List ℕ)) : Bool :=
  (List.range 10).all fun i =>
    (List.range 10).all fun j =>
      get2 inv i (get2 tbl i j % 10) % 10 == j

private def checkCol (inv tbl : List (List ℕ)) : Bool :=
  (List.range 10).all fun i =>
    (List.range 10).all fun j =>
      get2 inv (get2 tbl i j % 10) j % 10 == i

private def checkPair : Bool :=
  (List.range 10).all fun i =>
    (List.range 10).all fun j =>
      let a := get2 sqL_tbl i j % 10
      let b := get2 sqM_tbl i j % 10
      (get2 pairInvR_tbl a b % 10 == i) && (get2 pairInvC_tbl a b % 10 == j)

private lemma h_rowL : checkRow rowInvL_tbl sqL_tbl = true := rfl
private lemma h_colL : checkCol colInvL_tbl sqL_tbl = true := rfl
private lemma h_rowM : checkRow rowInvM_tbl sqM_tbl = true := rfl
private lemma h_colM : checkCol colInvM_tbl sqM_tbl = true := rfl
private lemma h_pair : checkPair = true := rfl

private lemma row_left_inv {inv tbl : List (List ℕ)} (h : checkRow inv tbl = true)
    (i j : Fin 10) : mkSq inv i (mkSq tbl i j) = j := by
  have hi := List.all_eq_true.mp h i.1 (List.mem_range.mpr i.2)
  have hj := List.all_eq_true.mp hi j.1 (List.mem_range.mpr j.2)
  exact Fin.ext (beq_iff_eq.mp hj)

private lemma col_left_inv {inv tbl : List (List ℕ)} (h : checkCol inv tbl = true)
    (i j : Fin 10) : mkSq inv (mkSq tbl i j) j = i := by
  have hi := List.all_eq_true.mp h i.1 (List.mem_range.mpr i.2)
  have hj := List.all_eq_true.mp hi j.1 (List.mem_range.mpr j.2)
  exact Fin.ext (beq_iff_eq.mp hj)

theorem OMA.solution : type_of% @OMA.S_mo_191593.main := by
  refine ⟨mkSq sqL_tbl, mkSq sqM_tbl, ?_, ?_, ?_⟩
  · constructor
    · intro i j₁ j₂ h
      have h' := congrArg (mkSq rowInvL_tbl i) h
      rwa [row_left_inv h_rowL, row_left_inv h_rowL] at h'
    · intro j i₁ i₂ h
      have h' := congrArg (fun x => mkSq colInvL_tbl x j) h
      rwa [col_left_inv h_colL, col_left_inv h_colL] at h'
  · constructor
    · intro i j₁ j₂ h
      have h' := congrArg (mkSq rowInvM_tbl i) h
      rwa [row_left_inv h_rowM, row_left_inv h_rowM] at h'
    · intro j i₁ i₂ h
      have h' := congrArg (fun x => mkSq colInvM_tbl x j) h
      rwa [col_left_inv h_colM, col_left_inv h_colM] at h'
  · intro p q h
    have hinv : ∀ r : Fin 10 × Fin 10,
        (mkSq pairInvR_tbl (mkSq sqL_tbl r.1 r.2) (mkSq sqM_tbl r.1 r.2),
         mkSq pairInvC_tbl (mkSq sqL_tbl r.1 r.2) (mkSq sqM_tbl r.1 r.2)) = r := by
      intro r
      have hi := List.all_eq_true.mp h_pair r.1.1 (List.mem_range.mpr r.1.2)
      have hj := List.all_eq_true.mp hi r.2.1 (List.mem_range.mpr r.2.2)
      obtain ⟨hR, hC⟩ := Bool.and_eq_true_iff.mp hj
      ext
      · exact beq_iff_eq.mp hR
      · exact beq_iff_eq.mp hC
    have h' := congrArg (fun ab => (mkSq pairInvR_tbl ab.1 ab.2, mkSq pairInvC_tbl ab.1 ab.2)) h
    rwa [hinv, hinv] at h'
