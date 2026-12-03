import OMAStatements.S_mo_379524

namespace OMA.S_mo_379524

private def entry (grid : Grid) (cell : ℕ × ℕ) : ℕ :=
  (grid.getD cell.1 []).getD cell.2 0

private def setEntry (grid : Grid) (cell : ℕ × ℕ) (value : ℕ) : Grid :=
  grid.modify cell.1 fun row => row.set cell.2 value

private def swapEntries (grid : Grid) (a b : ℕ × ℕ) : Grid :=
  setEntry (setEntry grid a (entry grid b)) b (entry grid a)

/-- Transpose a rectangular grid with the given number of columns. -/
private def transpose (columns : ℕ) (grid : Grid) : Grid :=
  (List.range columns).map fun j => grid.map fun row => row.getD j 0

/-- Sort rows and columns, then scan the adjacent squares in row order.
When the right column of a square repeats a label and the bottom left
label is smaller, exchange the top right and bottom left entries. -/
private def sortAndSwap (grid : Grid) : Grid :=
  let columns := (grid.getD 0 []).length
  let sortRows : Grid → Grid := List.map fun row =>
    row.foldr (fun value sorted =>
      sorted.insertIdx (sorted.findIdx fun x => value ≤ x) value) []
  let sorted := transpose grid.length (sortRows (transpose columns (sortRows grid)))
  let squares := (List.range grid.length.pred).flatMap fun i =>
    (List.range columns.pred).map fun j => (i, j)
  squares.foldl (fun current (i, j) =>
    let topRight := (i, j + 1)
    let bottomLeft := (i + 1, j)
    let bottomRight := (i + 1, j + 1)
    if entry current topRight = entry current bottomRight ∧
       entry current bottomLeft < entry current topRight then
      swapEntries current topRight bottomLeft
    else
      current) sorted

/-- Slide a hole northwest, favoring the northern neighbor when labels tie.
Zero represents a hole or a missing neighbor. Each move decreases the
sum of the coordinates, so the starting sum plus one suffices. -/
private def slideNorthwest : ℕ → ℕ × ℕ → Grid → Grid
  | 0, _, grid => grid
  | fuel + 1, (i, j), grid =>
    let north := (i.pred, j)
    let west := (i, j.pred)
    let above := if i = 0 then 0 else entry grid north
    let left := if j = 0 then 0 else entry grid west
    if above = 0 ∧ left = 0 then
      grid
    else
      let neighbor := if left ≤ above then north else west
      slideNorthwest fuel neighbor (swapEntries grid (i, j) neighbor)

/-- Promotion in the direction that increments the content labels.
Erase the nines, slide their holes from left to right, and increment
every entry, turning the remaining holes into ones. -/
private def incrementPromotion (grid : Grid) : Grid :=
  let holes := grid.zipIdx.flatMap fun (row, i) =>
    row.zipIdx.filterMap fun (value, j) => if value = 9 then some (i, j) else none
  let erased := holes.foldl (fun current cell => setEntry current cell 0) grid
  let slid := holes.foldl (fun current (i, j) =>
    slideNorthwest (i + j + 1) (i, j) current) erased
  slid.map fun row => row.map Nat.succ

/-- Cut the cyclic alphabet immediately after the top left label, sort
and exchange entries in that labeling, then restore the original content
by applying promotion once for each step of the forward shift. -/
def recoverTableau (grid : Grid) : Grid :=
  let steps := entry grid (0, 0) % 9
  let normalized := shiftEntries (9 - steps) grid
  (incrementPromotion^[steps]) (sortAndSwap normalized)

end OMA.S_mo_379524

open OMA.S_mo_379524

theorem OMA.solution : type_of% @OMA.S_mo_379524.main := by
  refine ⟨recoverTableau, ?_⟩
  have hRecover : ∀ i : Fin 9, recoverTableau (listedArray i) = listedTableau i := by
    decide +kernel
  have semistandard : ∀ i : Fin 9, IsSemistandard (listedTableau i) := by
    unfold IsSemistandard
    decide
  have content : ∀ i : Fin 9, (listedTableau i).flatten.Perm (listedArray i).flatten := by
    decide
  intro i
  rw [hRecover i]
  exact ⟨rfl, semistandard i, content i⟩
