import OMAStatements.S_mo_513971
import Mathlib

open OMA.S_mo_513971

private def sort3 (x y z : List Bool) : List (List Bool) :=
  if lexLe y z = true then
    if lexLe x y = true then [x, y, z]
    else if lexLe x z = true then [y, x, z]
    else [y, z, x]
  else
    if lexLe x z = true then [x, z, y]
    else if lexLe x y = true then [z, x, y]
    else [z, y, x]

private lemma rowSort_three (x y z : List Bool) :
    rowSort [x, y, z] = sort3 x y z := by
  simp only [rowSort, sort3, List.insertionSort, List.foldr_cons, List.foldr_nil,
    List.orderedInsert]
  split_ifs <;> simp_all

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b62fa1759b562513d5cfb063300b20a8496a2be5/proofs/oeis-a374525.lean#L863-L915 (via LTS Wiki)
private theorem mapM_pop_ofFn {α : Type*} {n : Nat}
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

private theorem go_empty {α : Type*} (row : List α) :
    List.transpose.go row #[] = (row.map fun a => [a]).toArray := by
  unfold List.transpose.go
  rw [Array.mapM_empty]
  change row.foldl (fun acc a => acc.push [a]) #[] = _
  rw [List.foldl_push_eq_append, Array.empty_append]

private theorem go_ofFn {α : Type*} {n : Nat}
    (row : Fin n → α) (cols : Fin n → List α) :
    List.transpose.go (List.ofFn row) (List.ofFn cols).toArray =
      (List.ofFn fun j => row j :: cols j).toArray := by
  unfold List.transpose.go
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray]
  change (let (ys, rest) := ((List.ofFn cols).mapM (m := StateM (List α)) List.transpose.pop) (List.ofFn row)
    rest.foldl (fun (acc : Array (List α)) a => acc.push [a]) ys.toArray) = _
  rw [mapM_pop_ofFn]
  rfl

private theorem fold_ofFn {α : Type*} {n : Nat} (m : Nat) (f : Fin (m + 1) → Fin n → α) :
    (List.ofFn fun i => List.ofFn (f i)).foldr List.transpose.go #[] =
      (List.ofFn fun j => List.ofFn fun i => f i j).toArray := by
  induction m with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, go_empty]
    simp [Function.comp_def]
  | succ m ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih (fun i => f i.succ), go_ofFn]
    simp only [List.ofFn_succ]

private theorem transpose_ofFn_square {α : Type*} {n : Nat} (f : Fin n → Fin n → α) :
    (List.ofFn fun i => List.ofFn (f i)).transpose =
      List.ofFn (fun j => List.ofFn fun i => f i j) := by
  cases n with
  | zero => simp [List.transpose]
  | succ n =>
    unfold List.transpose
    rw [fold_ofFn, List.toList_toArray]

private lemma transpose_three (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool) :
    [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]].transpose =
      [[a00, a10, a20], [a01, a11, a21], [a02, a12, a22]] := by
  have h := transpose_ofFn_square ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]
  simpa [List.ofFn_succ] using h

private def rowSort3 : List (List Bool) → List (List Bool)
  | [x, y, z] => sort3 x y z
  | l => l

private def colSort3 : List (List Bool) → List (List Bool)
  | [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]] =>
    match sort3 [a00, a10, a20] [a01, a11, a21] [a02, a12, a22] with
    | [[b00, b01, b02], [b10, b11, b12], [b20, b21, b22]] =>
      [[b00, b10, b20], [b01, b11, b21], [b02, b12, b22]]
    | l => l
  | l => l

private lemma sort3_shape (x y z : List Bool) (hx : x.length = 3) (hy : y.length = 3)
    (hz : z.length = 3) :
    ∃ a00 a01 a02 a10 a11 a12 a20 a21 a22,
      sort3 x y z = [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]] := by
  rcases x with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hx
  rcases y with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩ <;> simp at hy
  rcases z with _ | ⟨z0, _ | ⟨z1, _ | ⟨z2, _ | _⟩⟩⟩ <;> simp at hz
  simp only [sort3]
  split_ifs <;> exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

private lemma colSort_three (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool) :
    colSort [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]] =
      colSort3 [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]] := by
  simp only [colSort, colSort3, transpose_three, rowSort_three]
  rcases sort3_shape [a00, a10, a20] [a01, a11, a21] [a02, a12, a22] rfl rfl rfl with
    ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22, hs⟩
  rw [hs, transpose_three]

private lemma rowSort3_shape (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool) :
    ∃ b00 b01 b02 b10 b11 b12 b20 b21 b22,
      rowSort3 [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]] =
        [[b00, b01, b02], [b10, b11, b12], [b20, b21, b22]] :=
  sort3_shape _ _ _ rfl rfl rfl

private lemma colSort3_shape (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool) :
    ∃ b00 b01 b02 b10 b11 b12 b20 b21 b22,
      colSort3 [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]] =
        [[b00, b01, b02], [b10, b11, b12], [b20, b21, b22]] := by
  simp only [colSort3]
  rcases sort3_shape [a00, a10, a20] [a01, a11, a21] [a02, a12, a22] rfl rfl rfl with
    ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22, hs⟩
  rw [hs]
  exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

private def stable3 (M : List (List Bool)) : Bool :=
  (rowSort3 M == M) && (colSort3 M == M)

private lemma stable_iff_stable3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool) :
    Stable [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]] ↔
      stable3 [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]] = true := by
  simp [Stable, stable3, rowSort_three, rowSort3, colSort_three]

private lemma iter3_eq (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool) :
    iter 3 [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]] =
      rowSort3 (colSort3 (rowSort3 [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]])) := by
  simp only [iter, show (2 : ℕ) % 2 = 0 by rfl, show (1 : ℕ) % 2 = 0 → False by decide,
    show (0 : ℕ) % 2 = 0 by rfl, ↓reduceIte]
  rw [rowSort_three]
  change rowSort (colSort (rowSort3 [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]])) = _
  rcases rowSort3_shape a00 a01 a02 a10 a11 a12 a20 a21 a22 with
    ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22, h1⟩
  rw [h1, colSort_three]
  rcases colSort3_shape b00 b01 b02 b10 b11 b12 b20 b21 b22 with
    ⟨c00, c01, c02, c10, c11, c12, c20, c21, c22, h2⟩
  rw [h2, rowSort_three]
  rfl

private lemma check_all (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool) :
    stable3 (rowSort3 (colSort3 (rowSort3
      [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]]))) = true := by
  revert a00 a01 a02 a10 a11 a12 a20 a21 a22
  decide

private lemma check_witness :
    stable3 (rowSort3 [[false, true, false], [true, false, true], [true, true, false]]) = false ∧
    stable3 (colSort3 (rowSort3 [[false, true, false], [true, false, true], [true, true, false]])) = false := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_513971.main := by
  constructor
  · intro A
    have hrows : toRows A =
        [[A 0 0, A 0 1, A 0 2], [A 1 0, A 1 1, A 1 2], [A 2 0, A 2 1, A 2 2]] := by
      simp [toRows, List.ofFn_succ]
    rw [show 2 * 3 - 3 = 3 by rfl, hrows, iter3_eq]
    rcases rowSort3_shape (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2)
      (A 2 0) (A 2 1) (A 2 2) with ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22, h1⟩
    rcases colSort3_shape b00 b01 b02 b10 b11 b12 b20 b21 b22 with
      ⟨c00, c01, c02, c10, c11, c12, c20, c21, c22, h2⟩
    rcases rowSort3_shape c00 c01 c02 c10 c11 c12 c20 c21 c22 with
      ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22, h3⟩
    have hchk := check_all (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2)
      (A 2 0) (A 2 1) (A 2 2)
    rw [h1, h2, h3] at hchk ⊢
    exact (stable_iff_stable3 d00 d01 d02 d10 d11 d12 d20 d21 d22).2 hchk
  · refine ⟨![![false, true, false], ![true, false, true], ![true, true, false]], ?_⟩
    intro t ht1 ht3
    have hrows : toRows ![![false, true, false], ![true, false, true], ![true, true, false]] =
        [[false, true, false], [true, false, true], [true, true, false]] := by
      simp [toRows, List.ofFn_succ]
    have ht : t = 1 ∨ t = 2 := by omega
    rcases ht with rfl | rfl
    · simp only [iter, show (0 : ℕ) % 2 = 0 by rfl, ↓reduceIte, hrows, rowSort_three]
      change ¬ Stable (rowSort3 [[false, true, false], [true, false, true], [true, true, false]])
      rcases rowSort3_shape false true false true false true true true false with
        ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22, h1⟩
      have hchk := check_witness.1
      rw [h1] at hchk ⊢
      rw [stable_iff_stable3, hchk]
      decide
    · simp only [iter, show (1 : ℕ) % 2 = 0 → False by decide,
        show (0 : ℕ) % 2 = 0 by rfl, ↓reduceIte, hrows, rowSort_three]
      change ¬ Stable (colSort (rowSort3 [[false, true, false], [true, false, true], [true, true, false]]))
      rcases rowSort3_shape false true false true false true true true false with
        ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22, h1⟩
      rw [h1, colSort_three]
      rcases colSort3_shape b00 b01 b02 b10 b11 b12 b20 b21 b22 with
        ⟨c00, c01, c02, c10, c11, c12, c20, c21, c22, h2⟩
      have hchk := check_witness.2
      rw [h1] at hchk
      rw [h2] at hchk ⊢
      rw [stable_iff_stable3, hchk]
      decide
