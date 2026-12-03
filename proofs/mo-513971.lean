import OMAStatements.S_mo_513971

open OMA.S_mo_513971

namespace OMA.P_mo_513971


universe u

private theorem mapM_pop_ofFn {α : Type u} {n : Nat}
    (cols : Fin n → List α) (row : Fin n → α) :
    ((List.ofFn cols).mapM (m := StateM (List α)) List.transpose.pop) (List.ofFn row) =
      (List.ofFn (fun j => row j :: cols j), []) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.mapM_nil]
    rfl
  | succ n ih =>
    simp only [List.ofFn_succ, List.mapM_cons]
    change ((fun out : List (List α) × List α => ((row 0 :: cols 0) :: out.1, out.2))
      (((List.ofFn fun i : Fin n => cols i.succ).mapM (m := StateM (List α)) List.transpose.pop)
        (List.ofFn fun i : Fin n => row i.succ))) = _
    rw [ih]

private theorem go_empty {α : Type u} (row : List α) :
    List.transpose.go row #[] = (row.map fun a => [a]).toArray := by
  unfold List.transpose.go
  rw [Array.mapM_empty]
  change row.foldl (fun acc a => acc.push [a]) #[] = _
  rw [List.foldl_push_eq_append, Array.empty_append]

private theorem go_ofFn {α : Type u} {n : Nat}
    (row : Fin n → α) (cols : Fin n → List α) :
    List.transpose.go (List.ofFn row) (List.ofFn cols).toArray =
      (List.ofFn fun j => row j :: cols j).toArray := by
  unfold List.transpose.go
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray]
  change (let (ys, rest) := ((List.ofFn cols).mapM (m := StateM (List α)) List.transpose.pop) (List.ofFn row)
    rest.foldl (fun (acc : Array (List α)) a => acc.push [a]) ys.toArray) = _
  rw [mapM_pop_ofFn]
  rfl

private theorem fold_ofFn {α : Type u} {n : Nat} (m : Nat) (f : Fin (m + 1) → Fin n → α) :
    (List.ofFn fun i => List.ofFn (f i)).foldr List.transpose.go #[] =
      (List.ofFn fun j => List.ofFn fun i => f i j).toArray := by
  induction m with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, go_empty]
    simp [Function.comp_def]
  | succ m ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih (fun i => f i.succ), go_ofFn]
    simp only [List.ofFn_succ]

/-- The list transpose of a square matrix agrees with exchanging its finite indices. -/
private theorem transpose_ofFn_square {α : Type u} {n : Nat} (f : Fin n → Fin n → α) :
    (List.ofFn fun i => List.ofFn (f i)).transpose =
      List.ofFn (fun j => List.ofFn fun i => f i j) := by
  cases n with
  | zero => simp [List.transpose]
  | succ n =>
    unfold List.transpose
    rw [fold_ofFn, List.toList_toArray]


private abbrev Triple (α : Type) := α × α × α
private abbrev Word := Triple Bool
private abbrev Board := Triple Word

private def entries (w : Word) : List Bool := [w.1, w.2.1, w.2.2]

private def rows (M : Board) : List (List Bool) :=
  [entries M.1, entries M.2.1, entries M.2.2]

private def transpose (M : Board) : Board :=
  ((M.1.1, M.2.1.1, M.2.2.1),
   (M.1.2.1, M.2.1.2.1, M.2.2.2.1),
   (M.1.2.2, M.2.1.2.2, M.2.2.2.2))

private theorem transpose_rows (M : Board) : (rows M).transpose = rows (transpose M) := by
  let f : Fin 3 → Fin 3 → Bool :=
    ![![M.1.1, M.1.2.1, M.1.2.2], ![M.2.1.1, M.2.1.2.1, M.2.1.2.2],
      ![M.2.2.1, M.2.2.2.1, M.2.2.2.2]]
  change (List.ofFn fun i => List.ofFn (f i)).transpose =
    List.ofFn (fun j => List.ofFn fun i => f i j)
  exact transpose_ofFn_square f

private def leWord (a b : Word) : Bool := lexLe (entries a) (entries b)

private def insertWord (a b c : Word) : Board :=
  if leWord a b = true then (a, b, c)
  else if leWord a c = true then (b, a, c)
  else (b, c, a)

private def sortRows (M : Board) : Board :=
  if leWord M.2.1 M.2.2 = true then insertWord M.1 M.2.1 M.2.2
  else insertWord M.1 M.2.2 M.2.1

private theorem rowSort_rows (M : Board) : rowSort (rows M) = rows (sortRows M) := by
  rcases M with ⟨a, b, c⟩
  by_cases hab : lexLe (entries a) (entries b) = true <;>
    by_cases hac : lexLe (entries a) (entries c) = true <;>
    by_cases hbc : lexLe (entries b) (entries c) = true <;>
    simp [rowSort, rows, sortRows, insertWord, leWord, hab, hac, hbc]

private def sortCols (M : Board) : Board :=
  transpose (sortRows (transpose M))

private theorem colSort_rows (M : Board) : colSort (rows M) = rows (sortCols M) := by
  rw [colSort, transpose_rows, rowSort_rows, transpose_rows] <;> rfl

private theorem stable_rows (M : Board) :
    Stable (rows M) ↔ rows (sortRows M) = rows M ∧ rows (sortCols M) = rows M := by
  unfold Stable
  rw [rowSort_rows, colSort_rows]

private def three (M : Board) : Board :=
  sortRows (sortCols (sortRows M))

private theorem iterThree_rows (M : Board) : iter 3 (rows M) = rows (three M) := by
  change rowSort (colSort (rowSort (rows M))) = _
  rw [rowSort_rows, colSort_rows, rowSort_rows] <;> rfl

private def both (p : Bool → Bool) : Bool :=
  p false && p true

private theorem ofBoth {p : Bool → Bool} (h : both p = true) (b : Bool) : p b = true := by
  have hp : p false = true ∧ p true = true := by
    simpa only [both, Bool.and_eq_true] using h
  cases b
  · exact hp.1
  · exact hp.2

private def test (a b c d e f g h i : Bool) : Bool :=
  let M := three ((a, b, c), (d, e, f), (g, h, i))
  decide (rows (sortRows M) = rows M ∧ rows (sortCols M) = rows M)

-- The closed check visits the 512 possible inputs.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem allStable :
    both (fun a => both (fun b => both (fun c =>
      both (fun d => both (fun e => both (fun f =>
        both (fun g => both (fun h => both (fun i => test a b c d e f g h i))))))))) =
      true := by
  decide +kernel

private theorem stableThree (A : Fin 3 → Fin 3 → Bool) : Stable (iter 3 (toRows A)) := by
  have h0 := ofBoth allStable (A 0 0)
  have h1 := ofBoth h0 (A 0 1)
  have h2 := ofBoth h1 (A 0 2)
  have h3 := ofBoth h2 (A 1 0)
  have h4 := ofBoth h3 (A 1 1)
  have h5 := ofBoth h4 (A 1 2)
  have h6 := ofBoth h5 (A 2 0)
  have h7 := ofBoth h6 (A 2 1)
  have h8 := ofBoth h7 (A 2 2)
  let M : Board := ((A 0 0, A 0 1, A 0 2), (A 1 0, A 1 1, A 1 2), (A 2 0, A 2 1, A 2 2))
  change Stable (iter 3 (rows M))
  rw [iterThree_rows, stable_rows]
  exact of_decide_eq_true h8

private def witness : Fin 3 → Fin 3 → Bool :=
  ![![false, true, false], ![true, false, true], ![true, true, false]]

private def witnessBoard : Board :=
  ((false, true, false), (true, false, true), (true, true, false))

private theorem witnessOne : ¬ Stable (iter 1 (toRows witness)) := by
  change ¬ Stable (rowSort (rows witnessBoard))
  rw [rowSort_rows, stable_rows]
  decide +kernel

private theorem witnessTwo : ¬ Stable (iter 2 (toRows witness)) := by
  change ¬ Stable (colSort (rowSort (rows witnessBoard)))
  rw [rowSort_rows, colSort_rows, stable_rows]
  decide +kernel

end OMA.P_mo_513971

open OMA.P_mo_513971 in
theorem OMA.solution : type_of% @OMA.S_mo_513971.main := by
  refine ⟨stableThree, witness, ?_⟩
  intro t lo hi
  have ht : t = 1 ∨ t = 2 := by omega
  rcases ht with rfl | rfl
  · exact witnessOne
  · exact witnessTwo
