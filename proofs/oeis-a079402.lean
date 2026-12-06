import OMAStatements.S_oeis_a079402
import Mathlib

/-! Sections from YoungDiagram.card_transpose through TauCeti.standardCount_mul_prod_hookLength are
copied from TauCetiProject/TauCeti (commit cf3aa02a, Apache-2.0), backported to Lean v4.33.1 /
Mathlib 0df444a. The bijection with pairs of square tableaux (namespace A079402) is new.
Copyright (c) 2026 The Tau Ceti contributors; Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license (https://www.apache.org/licenses/LICENSE-2.0).
Authors of the copied sections: The Tau Ceti contributors. Modified for the backport. -/

/-- Absent from the pinned Mathlib; added for the TauCeti backport. -/
@[simp] theorem YoungDiagram.card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  show ((Equiv.prodComm _ _).finsetCongr μ.cells).card = μ.cells.card
  simp

-- ===== TauCeti.Combinatorics.Young.Diagram =====
section


/-!
# Counting the cells of a Young diagram by rows

Mathlib's `YoungDiagram.rowLens` records the lengths of the rows of a Young diagram.  This file
counts the cells of a diagram row by row: the first `k` row lengths sum to the number of cells
lying in the first `k` rows, whether those lengths are summed as
`∑ i ∈ Finset.range k, μ.rowLen i` or as `(μ.rowLens.take k).sum`.  Read as a multiset, the row
lengths are the lengths of the rows `i < μ.colLen 0` (`YoungDiagram.coe_rowLens`), so sums and
counts over them are sums and counts over rows (`YoungDiagram.sum_map_coe_rowLens`,
`YoungDiagram.card_filter_coe_rowLens`).  Since
the rows exhaust the cells, the row lengths also determine the diagram
(`YoungDiagram.rowLen_injective`).  Cutting the same count column by column,
`YoungDiagram.card_filter_fst_lt_filter_snd_eq` counts the cells of the first `k` rows
lying in a fixed column; summing that count over the columns gives the counting core
`YoungDiagram.card_filter_le_sum_take_rowLens`, which bounds the elements of row less than `k` in
a finite type labelled by a row and injected into the cells, no two of them sharing both a row and
a column, by the cells of the first `k` rows.  The same row-by-row reading applies to any property
of the cells, not only to counting them all: `YoungDiagram.card_filter_cells` counts the cells
satisfying a predicate one row at a time, and `YoungDiagram.prod_cells_eq_prod_range` reads a
product over the cells the same way.

The partial sums are the shape of every dominance statement about partitions, since dominance
compares partial sums of decreasingly sorted parts, and the sorted parts of a partition are the
row lengths of its Young diagram.

Reading the rows also describes containment: one diagram is contained in another exactly when
each of its rows is shorter (`YoungDiagram.le_iff_forall_rowLen_le`), from which a diagram
has only finitely many sub-diagrams (`YoungDiagram.finite_Iic`).  Columns are monotone in
containment as well (`YoungDiagram.colLen_le_of_le`).  Every column of a diagram has
positive height (`YoungDiagram.card_filter_colLen_eq_zero`), and its columns of height `m + 1`
are the columns `j` with `μ.rowLen (m + 1) ≤ j < μ.rowLen m`
(`YoungDiagram.card_filter_colLen_eq_rowLen_sub`).

Rows also describe prepending full columns.  If `μ` and `ν` have at most `N` rows and
`ν.rowLen i = μ.rowLen i + d` for every `i < N`, then `ν` is `μ` with `d` columns of the full
height `N` prepended: its cells are those of `μ` shifted `d` columns to the right
(`YoungDiagram.add_mem_iff_of_rowLen_eq_add`) together with the first `d` columns
(`YoungDiagram.mem_of_rowLen_eq_add`), which have height `N`
(`YoungDiagram.colLen_eq_of_rowLen_eq_add`), followed by the columns of `μ`
(`YoungDiagram.colLen_add_of_rowLen_eq_add`).

The file closes with the two degenerate shapes, at the bottom and at the top of the dominance
order.  A diagram with at most one column has its cells described one row at a time by
`YoungDiagram.mem_iff_of_rowLen_le_one` and counted by
`YoungDiagram.card_eq_colLen_of_rowLen_le_one`; a diagram with at most one row is described
by `YoungDiagram.mem_iff_of_colLen_le_one` and counted by
`YoungDiagram.card_eq_rowLen_of_colLen_le_one`.

Finally, `YoungDiagram.cellContent` is the *content* `j - i` of the cell `(i, j)`, its column index
minus its row index; transposition negates it (`YoungDiagram.cellContent_swap`), and
`YoungDiagram.transposeCellsEquiv` identifies the cells of the transpose `μᵗ` with those of `μ` by
the same swap of coordinates.
-/


namespace YoungDiagram

/-- A row of a Young diagram is nonempty exactly when it is one of the rows of the diagram, that
is, when it lies above the end of the first column. -/
theorem rowLen_pos_iff {μ : YoungDiagram} {i : ℕ} : 0 < μ.rowLen i ↔ i < μ.colLen 0 :=
  -- both sides say that the cell `(i, 0)` lies in the diagram
  mem_iff_lt_rowLen.symm.trans mem_iff_lt_colLen

/-- A row of a Young diagram is empty exactly when it lies past the last row, that is, at or
below the end of the first column. -/
theorem rowLen_eq_zero_iff {μ : YoungDiagram} {i : ℕ} : μ.rowLen i = 0 ↔ μ.colLen 0 ≤ i := by
  rw [← Nat.not_lt, ← rowLen_pos_iff, Nat.not_lt, Nat.le_zero]

/-- The row of a cell is one of the rows of the diagram. -/
theorem lt_colLen_zero_of_mem {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ) :
    i < μ.colLen 0 :=
  mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) h)

/-- The empty Young diagram has no cells, so every row of it is empty. -/
@[simp]
theorem rowLen_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  Nat.eq_zero_of_not_pos fun h => notMem_bot _ (mem_iff_lt_rowLen.mpr h)

/-- The empty Young diagram has no cells, so every column of it is empty. -/
@[simp]
theorem colLen_bot (j : ℕ) : (⊥ : YoungDiagram).colLen j = 0 :=
  Nat.eq_zero_of_not_pos fun h => notMem_bot _ (mem_iff_lt_colLen.mpr h)

/-- A Young diagram is determined by its row lengths. -/
theorem rowLen_injective : Function.Injective rowLen := by
  intro μ ν h
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, congrFun h i]

/-- Reading the length of a row off `YoungDiagram.rowLens`, with `0` for the rows past the last
one. -/
theorem getD_rowLens (μ : YoungDiagram) (i : ℕ) : μ.rowLens.getD i 0 = μ.rowLen i := by
  by_cases hi : i < μ.rowLens.length
  · rw [List.getD_eq_getElem _ _ hi, get_rowLens]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi),
      rowLen_eq_zero_iff.mpr (le_of_eq_of_le length_rowLens.symm (Nat.le_of_not_lt hi))]

/-- Merge-sorting the row lengths of a Young diagram recovers them: they are already
decreasing. This is stated for `List.mergeSort` in the shape `simp` produces from
`Multiset.sort` on a coerced list (via `Multiset.coe_sort` and `ge_iff_le`), making it the
`simp` normal form for sorted row-length expressions; the public statement is
`YoungDiagram.sort_coe_rowLens`. -/
@[simp]
private theorem mergeSort_rowLens (μ : YoungDiagram) :
    μ.rowLens.mergeSort (fun a b => decide (b ≤ a)) = μ.rowLens :=
  List.mergeSort_eq_self _ μ.rowLens_sorted.pairwise

/-- Sorting the row lengths of a Young diagram, as a multiset, recovers the row lengths: they
are already decreasing. -/
theorem sort_coe_rowLens (μ : YoungDiagram) :
    (↑μ.rowLens : Multiset ℕ).sort (· ≥ ·) = μ.rowLens := by
  rw [Multiset.coe_sort]
  exact mergeSort_rowLens μ

/-- The row lengths of a Young diagram, as a multiset, are the lengths of the rows above the
end of its first column. -/
theorem coe_rowLens (μ : YoungDiagram) :
    (μ.rowLens : Multiset ℕ) = (Finset.range (μ.colLen 0)).val.map μ.rowLen := by
  rw [rowLens, ← Multiset.map_coe, Finset.range_val, Multiset.coe_range]

/-- A sum over the row lengths of a Young diagram, as a multiset, is a sum over its rows. -/
theorem sum_map_coe_rowLens {M : Type*} [AddCommMonoid M] (μ : YoungDiagram) (g : ℕ → M) :
    ((μ.rowLens : Multiset ℕ).map g).sum = ∑ i ∈ Finset.range (μ.colLen 0), g (μ.rowLen i) := by
  rw [coe_rowLens, Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_def]

/-- The row lengths of a Young diagram satisfying a predicate are counted by the rows whose
length satisfies it. -/
theorem card_filter_coe_rowLens (μ : YoungDiagram) (p : ℕ → Prop) [DecidablePred p] :
    ((μ.rowLens : Multiset ℕ).filter p).card =
      ((Finset.range (μ.colLen 0)).filter fun i => p (μ.rowLen i)).card := by
  rw [coe_rowLens, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
  simp only [Function.comp_def]

/-- The first `k` row lengths of a Young diagram count its cells in the first `k` rows. -/
theorem sum_range_rowLen_eq_card_filter_fst (μ : YoungDiagram) (k : ℕ) :
    ∑ i ∈ Finset.range k, μ.rowLen i = (μ.cells.filter fun c => c.1 < k).card := by
  -- fibre the cells of the first `k` rows over their row index
  rw [Finset.card_eq_sum_card_fiberwise fun c hc =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hc).2]
  refine Finset.sum_congr rfl fun i hi => ?_
  -- for `i < k`, the fibre of `i` is the row `YoungDiagram.row μ i`
  rw [μ.rowLen_eq_card, row, Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
  exact (and_iff_right_of_imp fun h => h ▸ Finset.mem_range.mp hi).symm

/-- The cells of a Young diagram, counted over any range of rows that contains all of them.  This
is `YoungDiagram.sum_rowLens_eq_card` with the range of summation chosen by hand instead of being
the exact number of rows `μ.colLen 0`. -/
theorem card_eq_sum_range_rowLen (μ : YoungDiagram) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    μ.card = ∑ i ∈ Finset.range N, μ.rowLen i := by
  rw [sum_range_rowLen_eq_card_filter_fst]
  refine (congrArg Finset.card (Finset.filter_true_of_mem fun c hc => ?_)).symm
  exact (lt_colLen_zero_of_mem hc).trans_le hN

/-- **The cells of a Young diagram carrying a given property, counted row by row.**  The range of
summation is any range of rows containing all of them, as in
`YoungDiagram.card_eq_sum_range_rowLen`; a row past the last one contributes nothing, being
empty. -/
theorem card_filter_cells (μ : YoungDiagram) (p : ℕ × ℕ → Prop) [DecidablePred p] {N : ℕ}
    (hN : μ.colLen 0 ≤ N) :
    (μ.cells.filter p).card
      = ∑ i ∈ Finset.range N, ((Finset.range (μ.rowLen i)).filter fun j => p (i, j)).card := by
  -- fibre the cells satisfying `p` over their row index
  rw [Finset.card_eq_sum_card_fiberwise fun c hc =>
    Finset.mem_range.mpr ((lt_colLen_zero_of_mem (Finset.mem_filter.mp hc).1).trans_le hN)]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- the fibre of `i` is the part of the row `YoungDiagram.row μ i` satisfying `p`
  rw [Finset.filter_comm, ← row, row_eq_prod, Finset.singleton_product, Finset.filter_map,
    Finset.card_map]
  rfl

/-- **A product over the cells of a Young diagram, read row by row.**  The cells are fibred over
their row index by `Prod.fst`, and the fibre of `i` is the row `YoungDiagram.row μ i`, which is
`{i} ×ˢ Finset.range (μ.rowLen i)`.  The range of rows is any range containing all of them, as in
`YoungDiagram.card_eq_sum_range_rowLen`; a row past the last one contributes an empty product. -/
theorem prod_cells_eq_prod_range {M : Type*} [CommMonoid M] (μ : YoungDiagram) {N : ℕ}
    (hN : μ.colLen 0 ≤ N) (f : ℕ × ℕ → M) :
    ∏ c ∈ μ.cells, f c = ∏ i ∈ Finset.range N, ∏ j ∈ Finset.range (μ.rowLen i), f (i, j) := by
  rw [← Finset.prod_fiberwise_of_maps_to
    (fun c hc => Finset.mem_range.mpr ((lt_colLen_zero_of_mem hc).trans_le hN)) f]
  refine Finset.prod_congr rfl fun i _ => ?_
  -- the fibre of `i` is `YoungDiagram.row`, defined as exactly this filter
  rw [← row, row_eq_prod, Finset.prod_product, Finset.prod_singleton]

/-- The first `k` entries of `YoungDiagram.rowLens` count the cells in the first `k` rows.  This
is `YoungDiagram.sum_range_rowLen_eq_card_filter_fst` with the truncation taken on the
list of row lengths, the form in which partial sums enter the dominance order on partitions. -/
theorem sum_take_rowLens_eq_card_filter_fst (μ : YoungDiagram) (k : ℕ) :
    (μ.rowLens.take k).sum = (μ.cells.filter fun c => c.1 < k).card := by
  rw [← sum_range_rowLen_eq_card_filter_fst, rowLens, ← List.map_take, List.take_range]
  -- the rows past the last one are empty, so summing up to `k` or to `min k (μ.colLen 0)` agrees
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (min_le_left k _)) fun i hi hi' =>
    rowLen_eq_zero_iff.mpr
      (by simpa [lt_min_iff, Finset.mem_range.mp hi] using Finset.mem_range.not.mp hi')]
  -- a sum over `List.range` is a sum over `Finset.range`, read through `Multiset.range`
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe,
    Multiset.sum_coe]

/-- The cells of a Young diagram lying in a fixed column and in one of the first `k` rows are the
top `min k (colLen j)` cells of that column. -/
theorem card_filter_fst_lt_filter_snd_eq (lam : YoungDiagram) (k j : ℕ) :
    (((lam.cells.filter fun c => c.1 < k)).filter fun c => c.2 = j).card
      = min k (lam.colLen j) := by
  have himg : (((lam.cells.filter fun c => c.1 < k)).filter fun c => c.2 = j)
      = (Finset.range (min k (lam.colLen j))).image fun i => (i, j) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, lt_min_iff, mem_cells]
    constructor
    · rintro ⟨⟨hc, hk⟩, hj⟩
      refine ⟨c.1, ⟨hk, ?_⟩, ?_⟩
      · exact mem_iff_lt_colLen.mp (hj ▸ hc)
      · rw [← hj]
    · rintro ⟨i, ⟨hik, hicol⟩, rfl⟩
      exact ⟨⟨mem_iff_lt_colLen.mpr hicol, hik⟩, rfl⟩
  rw [himg, Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h, Finset.card_range]

/-- **The counting core of the dominance lemma.** Let the elements of a finite type `α` be
labelled by a *row* `r a : ℕ` and placed in the cells of a Young diagram `lam` by an injection
`f`, in such a way that the row of an element together with the column of its cell determines
the element.  Then the elements of row less than `k` are no more numerous than the cells of `lam`
in its first `k` rows.

The hypothesis `hcol` is the condition that elements sharing a row occupy pairwise distinct
columns; it is what bounds by `k` the number of elements landing in any one column. -/
theorem card_filter_le_sum_take_rowLens {α : Type*} [Fintype α] (lam : YoungDiagram)
    (r : α → ℕ) (f : α → ℕ × ℕ) (hmem : ∀ a, f a ∈ lam.cells) (hinj : Function.Injective f)
    (hcol : ∀ a b, r a = r b → (f a).2 = (f b).2 → a = b) (k : ℕ) :
    (Finset.univ.filter fun a => r a < k).card ≤ (lam.rowLens.take k).sum := by
  classical
  rw [sum_take_rowLens_eq_card_filter_fst]
  -- Every column index in sight is smaller than the length of the top row.
  have hlt : ∀ c ∈ lam.cells, c.2 ∈ Finset.range (lam.rowLen 0) := by
    intro c hc
    refine Finset.mem_range.mpr (lt_of_lt_of_le ?_ (lam.rowLen_anti 0 c.1 c.1.zero_le))
    exact mem_iff_lt_rowLen.mp ((mem_cells c).mp hc)
  -- Split both sides into their columns.
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a => (f a).2)
      (t := Finset.range (lam.rowLen 0)) fun a _ => hlt _ (hmem a),
    Finset.card_eq_sum_card_fiberwise (f := fun c : ℕ × ℕ => c.2)
      (t := Finset.range (lam.rowLen 0)) fun c hc =>
      hlt c (Finset.mem_filter.mp hc).1]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [card_filter_fst_lt_filter_snd_eq lam k j]
  have hfib : ∀ a ∈ ((Finset.univ.filter fun a => r a < k).filter fun a => (f a).2 = j : Finset α),
      r a < k ∧ (f a).2 = j := by
    intro a ha
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ha
  -- In a fixed column, the elements are separated by their rows, and they fit in the column.
  refine le_min (le_of_le_of_eq ?_ (Finset.card_range k))
    (le_of_le_of_eq ?_ lam.colLen_eq_card.symm)
  · refine Finset.card_le_card_of_injOn r (fun a ha => ?_) fun a ha b hb hab => ?_
    · exact Finset.mem_range.mpr (hfib a ha).1
    · exact hcol a b hab (((hfib a ha).2).trans (hfib b hb).2.symm)
  · refine Finset.card_le_card_of_injOn f (fun a ha => ?_) hinj.injOn
    exact mem_col_iff.mpr ⟨(mem_cells _).mp (hmem a), (hfib a ha).2⟩

/-- A row of a sub-diagram is no longer than the corresponding row. -/
theorem rowLen_le_of_le {μ ν : YoungDiagram} (h : ν ≤ μ) (i : ℕ) : ν.rowLen i ≤ μ.rowLen i :=
  le_of_forall_lt fun _ hj => mem_iff_lt_rowLen.mp (h (mem_iff_lt_rowLen.mpr hj))

/-- A Young diagram is contained in another as soon as each of its rows is shorter. -/
theorem le_of_forall_rowLen_le {μ ν : YoungDiagram} (h : ∀ i, ν.rowLen i ≤ μ.rowLen i) : ν ≤ μ := by
  rintro ⟨i, j⟩ hc
  exact mem_iff_lt_rowLen.mpr ((mem_iff_lt_rowLen.mp hc).trans_le (h i))

/-- Containment of Young diagrams is containment of rows. -/
theorem le_iff_forall_rowLen_le {μ ν : YoungDiagram} : ν ≤ μ ↔ ∀ i, ν.rowLen i ≤ μ.rowLen i :=
  ⟨fun h => rowLen_le_of_le h, le_of_forall_rowLen_le⟩

/-- A column of a sub-diagram is no longer than the corresponding column. -/
theorem colLen_le_of_le {μ ν : YoungDiagram} (h : ν ≤ μ) (j : ℕ) : ν.colLen j ≤ μ.colLen j := by
  rw [← rowLen_transpose, ← rowLen_transpose]
  exact rowLen_le_of_le (YoungDiagram.transpose_mono h) j

/-- A row of a Young diagram is at least `k` long exactly when it contains its first `k` cells. -/
theorem le_rowLen_iff_forall_mem {ν : YoungDiagram} {i k : ℕ} :
    k ≤ ν.rowLen i ↔ ∀ j < k, ((i, j) : ℕ × ℕ) ∈ ν :=
  ⟨fun h _ hj => mem_iff_lt_rowLen.mpr (hj.trans_le h),
    fun h => le_of_forall_lt fun j hj => mem_iff_lt_rowLen.mp (h j hj)⟩

open Finset in
/-- Every column of a Young diagram has positive height. -/
@[simp]
theorem card_filter_colLen_eq_zero (μ : YoungDiagram) :
    #{j : Fin (μ.rowLen 0) | μ.colLen j = 0} = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j _ => ?_)
  have h0 : (0, (j : ℕ)) ∈ μ := mem_iff_lt_rowLen.mpr j.isLt
  rw [mem_iff_lt_colLen] at h0
  omega

open Finset in
/-- **The columns of a given height.** The columns of height `m + 1` of a Young diagram `μ` are
the columns `j` with `μ.rowLen (m + 1) ≤ j < μ.rowLen m`, so there are
`μ.rowLen m - μ.rowLen (m + 1)` of them. -/
@[simp]
theorem card_filter_colLen_eq_rowLen_sub (μ : YoungDiagram) (m : ℕ) :
    #{j : Fin (μ.rowLen 0) | μ.colLen j = m + 1} = μ.rowLen m - μ.rowLen (m + 1) := by
  -- the columns of height `m + 1` are the columns `j` with `μ.rowLen (m + 1) ≤ j < μ.rowLen m`
  rw [← card_map Fin.valEmbedding, ← Nat.card_Ico]
  congr 1
  ext c
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have h1 : (m, (j : ℕ)) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
    have h2 : (m + 1, (j : ℕ)) ∉ μ := fun h => by rw [mem_iff_lt_colLen] at h; omega
    rw [mem_iff_lt_rowLen] at h1 h2
    exact ⟨not_lt.mp h2, h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨c, h2.trans_le (μ.rowLen_anti 0 m (Nat.zero_le m))⟩, ?_, rfl⟩
    have h1' : (m + 1, c) ∉ μ := fun h => by rw [mem_iff_lt_rowLen] at h; omega
    have h2' : (m, c) ∈ μ := mem_iff_lt_rowLen.mpr h2
    rw [mem_iff_lt_colLen] at h1' h2'
    have hc : μ.colLen c = m + 1 := by omega
    simpa only [Fin.val_mk] using hc

/-- A Young diagram has finitely many sub-diagrams, each being determined by its set of cells. -/
theorem finite_Iic (μ : YoungDiagram) : (Set.Iic μ).Finite := by
  have hinj : Set.InjOn cells (Set.Iic μ) := fun _ _ _ _ h => YoungDiagram.ext h
  refine Set.Finite.of_finite_image ?_ hinj
  refine Set.Finite.subset (μ.cells.powerset : Finset (Finset (ℕ × ℕ))).finite_toSet ?_
  rintro s ⟨ξ, hξ, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun c hc => Set.mem_Iic.mp hξ hc)

section FullColumns

variable {N d : ℕ} {μ ν : YoungDiagram}

/-- Let `ν` be `μ` with `d` columns of the full height `N` prepended, both with at most `N` rows.
Shifting a cell of `μ` by the `d` prepended columns gives a cell of `ν`, and conversely. -/
theorem add_mem_iff_of_rowLen_eq_add (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) {i j : ℕ} : (i, j + d) ∈ ν ↔ (i, j) ∈ μ := by
  rcases lt_or_ge i N with hi | hi
  · rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, h i hi]
    omega
  · exact iff_of_false (fun hc => absurd ((lt_colLen_zero_of_mem hc).trans_le hν) (not_lt.mpr hi))
      fun hc => absurd ((lt_colLen_zero_of_mem hc).trans_le hμ) (not_lt.mpr hi)

/-- If the first `N` rows of `ν` are `d` cells longer than those of `μ`, the first `d` columns of
`ν` contain the full height `N`. -/
theorem mem_of_rowLen_eq_add (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) {i j : ℕ}
    (hi : i < N) (hj : j < d) : (i, j) ∈ ν := by
  rw [mem_iff_lt_rowLen, h i hi]
  omega

/-- If `ν` is `μ` with `d` columns of the full height `N` prepended, these columns have height
`N`. -/
theorem colLen_eq_of_rowLen_eq_add (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) {j : ℕ} (hj : j < d) : ν.colLen j = N :=
  eq_of_forall_lt_iff fun i => by
    rw [← mem_iff_lt_colLen]
    exact ⟨fun hc => (lt_colLen_zero_of_mem hc).trans_le hν, fun hi => mem_of_rowLen_eq_add h hi hj⟩

/-- If `ν` is `μ` with `d` columns of the full height `N` prepended (both with at most `N` rows),
the column `j + d` of `ν` is the column `j` of `μ`. -/
theorem colLen_add_of_rowLen_eq_add (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) (j : ℕ) : ν.colLen (j + d) = μ.colLen j :=
  eq_of_forall_lt_iff fun i => by
    rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen]
    exact add_mem_iff_of_rowLen_eq_add hμ hν h

end FullColumns

/-- **The cells of a Young diagram with at most one column.**  Every row is then either empty or
the single cell in column `0`, so a cell is a cell of the first column, and the diagram reaches
exactly as far down as that column does. -/
theorem mem_iff_of_rowLen_le_one {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1) {i j : ℕ} :
    (i, j) ∈ μ ↔ i < μ.colLen 0 ∧ j = 0 := by
  grind [mem_cells, mem_iff_lt_colLen, mem_iff_lt_rowLen, μ.rowLen_anti 0 i (Nat.zero_le _)]

/-- The cells of a Young diagram with at most one column are exactly the cells `(i, 0)` with
`i < μ.colLen 0`: the whole of its first column, and nothing else. -/
theorem cells_eq_of_rowLen_le_one {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1) :
    μ.cells = Finset.range (μ.colLen 0) ×ˢ {0} := by
  ext ⟨i, j⟩
  simp [mem_cells, mem_iff_of_rowLen_le_one h, eq_comm]

/-- A Young diagram with at most one column has one cell in each of its `μ.colLen 0` rows. -/
theorem card_eq_colLen_of_rowLen_le_one {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1) :
    μ.card = μ.colLen 0 := by
  simp [YoungDiagram.card, cells_eq_of_rowLen_le_one h]

/-- **The cells of a Young diagram with at most one row.**  Every column is then either empty or
the single cell in row `0`, so a cell is a cell of the first row, and the diagram reaches exactly
as far right as that row does. -/
theorem mem_iff_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) {i j : ℕ} :
    (i, j) ∈ μ ↔ i = 0 ∧ j < μ.rowLen 0 := by
  grind [mem_cells, mem_iff_lt_colLen, mem_iff_lt_rowLen, μ.colLen_anti 0 j (Nat.zero_le _)]

/-- The cells of a Young diagram with at most one row are exactly the cells `(0, j)` with
`j < μ.rowLen 0`: the whole of its first row, and nothing else. -/
theorem cells_eq_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    μ.cells = {0} ×ˢ Finset.range (μ.rowLen 0) := by
  ext ⟨i, j⟩
  simp [mem_cells, mem_iff_of_colLen_le_one h, eq_comm, and_comm]

/-- A Young diagram with at most one row has one cell in each of its `μ.rowLen 0` columns. -/
theorem card_eq_rowLen_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    μ.card = μ.rowLen 0 := by
  simp [YoungDiagram.card, cells_eq_of_colLen_le_one h]

/-- The **content** of the cell `(i, j)`: its column index minus its row index, `j - i`. -/
def cellContent (c : ℕ × ℕ) : ℤ := c.2 - c.1

theorem cellContent_def (c : ℕ × ℕ) : cellContent c = c.2 - c.1 := (rfl)

@[simp]
theorem cellContent_mk (i j : ℕ) : cellContent (i, j) = j - i := (rfl)

@[simp]
theorem cellContent_swap (c : ℕ × ℕ) : cellContent c.swap = -cellContent c := by
  simp [cellContent_def]

/-- Swapping the two coordinates identifies the cells of the transpose `μᵗ` with the cells
of `μ`. -/
def transposeCellsEquiv (μ : YoungDiagram) : ↥μ.transpose.cells ≃ ↥μ.cells :=
  (Equiv.prodComm ℕ ℕ).subtypeEquiv fun _ => mem_transpose

@[simp]
theorem transposeCellsEquiv_apply (μ : YoungDiagram) (c : ↥μ.transpose.cells) :
    μ.transposeCellsEquiv c = ⟨(c : ℕ × ℕ).swap, mem_transpose.mp c.property⟩ :=
  (rfl)

@[simp]
theorem transposeCellsEquiv_symm_apply (μ : YoungDiagram) (c : ↥μ.cells) :
    μ.transposeCellsEquiv.symm c = ⟨(c : ℕ × ℕ).swap, mem_transpose.mpr c.property⟩ :=
  (rfl)

end YoungDiagram

end

-- ===== TauCeti.Combinatorics.Young.OfRowLens =====
section


/-!
# Young diagrams from a bounded family of row lengths

Mathlib builds a Young diagram from a weakly decreasing `List ℕ` of row lengths
(`YoungDiagram.ofRowLens`) and reads that list back off a diagram (`YoungDiagram.rowLens`); the
two are inverse only after the *positive* entries are singled out, since `rowLens` never records
a row of length `0`.

Indexing the row lengths by `Fin n` rather than by a list removes that mismatch: a weakly
decreasing `f : Fin n → ℕ` is allowed to end in zeros, and `YoungDiagram.ofRowLensFin`
turns any such family into the diagram whose `i`-th row has length `f i` for `i < n` and which has
no row beyond. Reading the first `n` row lengths back off is then an honest inverse on the
diagrams with at most `n` rows — the form consumed when partitions with a bounded number of rows
are matched against weight data for `GL n`.

## Main definitions

* `YoungDiagram.ofRowLensFin`: the Young diagram with prescribed weakly decreasing row
  lengths `f : Fin n → ℕ` and no further rows.

## Main results

* `YoungDiagram.rowLen_ofRowLensFin` and
  `YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le`: the row lengths of `ofRowLensFin f hf`
  are `f` on `Fin n` and `0` beyond it.
* `YoungDiagram.colLen_zero_ofRowLensFin_le` and
  `YoungDiagram.ofRowLensFin_rowLen`: `ofRowLensFin` lands in the diagrams with at most
  `n` rows, and is there inverse to reading off the first `n` row lengths.
* `YoungDiagram.card_ofRowLensFin`: its number of cells is `∑ i, f i`.
-/


namespace YoungDiagram

variable {n : ℕ}

/-- The Young diagram whose first `n` rows have the prescribed weakly decreasing lengths
`f : Fin n → ℕ`, and which has no row beyond.  Unlike `YoungDiagram.ofRowLens`, the family `f`
may take the value `0`; such an entry simply contributes an empty row. -/
def ofRowLensFin (f : Fin n → ℕ) (hf : Antitone f) : _root_.YoungDiagram :=
  _root_.YoungDiagram.ofRowLens (List.ofFn f) hf.sortedGE_ofFn

/-- The rows of `ofRowLensFin f hf` indexed by `Fin n` have the prescribed lengths. -/
@[simp]
theorem rowLen_ofRowLensFin (f : Fin n → ℕ) (hf : Antitone f) (i : Fin n) :
    (ofRowLensFin f hf).rowLen i = f i := by
  have h : (i : ℕ) < (List.ofFn f).length := by simp
  simpa [ofRowLensFin] using
    _root_.YoungDiagram.rowLen_ofRowLens (w := List.ofFn f) (hw := hf.sortedGE_ofFn) ⟨i, h⟩

/-- The rows of `ofRowLensFin f hf` past the `n` prescribed ones are empty. -/
@[simp]
theorem rowLen_ofRowLensFin_eq_zero_of_le (f : Fin n → ℕ) (hf : Antitone f) {i : ℕ} (hi : n ≤ i) :
    (ofRowLensFin f hf).rowLen i = 0 := by
  by_contra h
  have hmem : ((i, 0) : ℕ × ℕ) ∈ ofRowLensFin f hf :=
    _root_.YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  grind [ofRowLensFin, _root_.YoungDiagram.mem_ofRowLens, List.length_ofFn]

/-- `ofRowLensFin f hf` has at most `n` rows. -/
theorem colLen_zero_ofRowLensFin_le (f : Fin n → ℕ) (hf : Antitone f) :
    (ofRowLensFin f hf).colLen 0 ≤ n :=
  rowLen_eq_zero_iff.mp (rowLen_ofRowLensFin_eq_zero_of_le f hf le_rfl)

/-- Reading the first `n` row lengths off a Young diagram with at most `n` rows recovers it. -/
theorem ofRowLensFin_rowLen (μ : _root_.YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    ofRowLensFin (fun i : Fin n => μ.rowLen i) (fun _ _ h => μ.rowLen_anti _ _ h) = μ := by
  refine rowLen_injective (funext fun i => ?_)
  by_cases hi : i < n
  · simpa using rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · grind [rowLen_ofRowLensFin_eq_zero_of_le, rowLen_eq_zero_iff]

/-- `ofRowLensFin f hf` has `∑ i, f i` cells. -/
@[simp]
theorem card_ofRowLensFin (f : Fin n → ℕ) (hf : Antitone f) :
    (ofRowLensFin f hf).card = ∑ i, f i := by
  rw [card_eq_sum_range_rowLen _ (colLen_zero_ofRowLensFin_le f hf),
    ← Fin.sum_univ_eq_sum_range (fun i => (ofRowLensFin f hf).rowLen i) n]
  exact Finset.sum_congr rfl fun i _ => rowLen_ofRowLensFin f hf i

end YoungDiagram

end

-- ===== TauCeti.Data.Fin.StrictAnti =====
section


/-!
# Strictly antitone sequences indexed by `Fin n`

A sequence `f : Fin n → α` is strictly antitone when it strictly decreases along the indices.  This
file records three facts about such sequences, used for beta-numbers of Young diagrams and the Pieri
rule for Schur polynomials.

Over `ℕ` a strictly antitone sequence drops by at least one at each step, so it drops by at least
the index gap: `StrictAnti.add_sub_le_nat`.  This is what makes a strictly decreasing sequence of
`n` natural numbers a sequence of beta-numbers of a Young diagram.  The increasing analogue indexed
by all of `ℕ` is `StrictMono.add_le_nat`.

Over any linear order, an *injective* sequence becomes strictly antitone after precomposition with
Mathlib's decreasing sort `Tuple.sortDesc` (`Function.Injective.strictAnti_sortDesc`), and over any
partial order a permutation with this property is unique (`StrictAnti.perm_eq`): sorting into
decreasing order is possible and unambiguous.

## Main results

* `StrictAnti.add_sub_le_nat`: a strictly antitone sequence of naturals drops by at least the index
  gap.
* `Function.Injective.strictAnti_sortDesc`: `Tuple.sortDesc` sorts an injective sequence into
  strictly decreasing order.
* `StrictAnti.perm_eq`: the sorting permutation is unique.
-/


open Equiv

variable {n : ℕ} {α : Type*}

/-- **A strictly antitone sequence of naturals drops by at least the index gap**: it loses at least
one unit at each step, hence at least `j - i` units between the indices `i ≤ j`. -/
theorem StrictAnti.add_sub_le_nat {η : Fin n → ℕ} (hη : StrictAnti η) {i j : Fin n}
    (hij : i ≤ j) : η j + ((j : ℕ) - (i : ℕ)) ≤ η i := by
  obtain ⟨j, hj⟩ := j
  simp only [Fin.le_def] at hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih => grind [hη (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hj⟩ by simp)]


/-- **The sorting permutation is unique.**  Two permutations of the indices that both make a
sequence strictly antitone are equal. -/
theorem StrictAnti.perm_eq [PartialOrder α] {f : Fin n → α} {τ₁ τ₂ : Perm (Fin n)}
    (h₁ : StrictAnti (f ∘ τ₁)) (h₂ : StrictAnti (f ∘ τ₂)) : τ₁ = τ₂ :=
  Equiv.ext <| congrFun <| ((τ₁.injective_comp f).mp h₁.injective).comp_left
    (Tuple.unique_antitone h₁.antitone h₂.antitone)
end

-- ===== TauCeti.Combinatorics.Young.BetaNumbers =====
section


/-!
# Beta-numbers of a Young diagram

Fix a Young diagram `μ` and a bound `r` on its number of rows. The `i`-th **beta-number**
`YoungDiagram.betaNumber μ r i = μ.rowLen i + (r - 1 - i)` is the length of row `i` plus the number
`r - 1 - i` of rows of the bounding `r`-row strip that lie below it. Adding that shift to the weakly
decreasing row lengths makes the beta-numbers strictly decrease across the indices `i < j < r`
inside the bound, so those `r` numbers are pairwise distinct; that is the whole point of the
construction.  This file also records that the natural-number product of their differences casts
to the corresponding integer product.

Beta-numbers are the bookkeeping device behind the Frobenius determinant formula and the
Frame-Robinson-Thrall route to the hook-length formula. Their relation to hook lengths --- for the
exact row count `r = μ.colLen 0` the beta-numbers of the nonempty rows `i < μ.colLen 0` are the
hook lengths of the first column, and in general they describe a row of hook lengths --- needs the
hook-length API and is developed in `TauCeti/Combinatorics/Young/HookLength/BetaNumbers.lean`.

## Main definitions

* `YoungDiagram.betaNumber`: the beta-numbers of `μ` relative to a bound `r` on its number of rows.

## Main results

* `YoungDiagram.betaNumber_lt_betaNumber`: the beta-numbers strictly decrease across the indices
  `i < j < r` inside the bound.
* `YoungDiagram.injOn_betaNumber`: the beta-numbers of the indices `i < r` are pairwise distinct.
* `YoungDiagram.strictAnti_betaNumber`: the beta-numbers relative to `r` are strictly antitone on
  `Fin r`, and `YoungDiagram.exists_eq_betaNumber_of_strictAnti`: conversely every strictly antitone
  `Fin r → ℕ` is the sequence of beta-numbers of a diagram with at most `r` rows.
* `YoungDiagram.eq_of_betaNumber_eq`: a Young diagram with at most `r` rows is determined by its
  beta-numbers of the indices `i < r`.
* `YoungDiagram.sum_betaNumber`: the beta-numbers of a diagram with at most `r` rows total its
  number of cells plus the staircase `∑_j (r - 1 - j)`.
* `YoungDiagram.cast_prod_betaNumber_sub`: casts the product of beta-number differences from
  `ℕ` to `ℤ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I, Section
  1, Example 1, for beta-numbers and the description of a row of hook lengths by them.
-/


namespace YoungDiagram

variable {μ : YoungDiagram} {r i j : ℕ}

/-- The `i`-th **beta-number** of a Young diagram `μ`, relative to a bound `r` on its number of
rows: the length of row `i` plus the number `r - 1 - i` of rows of the bounding `r`-row strip that
lie below it. For `r = μ.colLen 0` and a nonempty row `i < μ.colLen 0` this is the hook length of
the first cell of row `i`; see `YoungDiagram.betaNumber_eq_hookLength`. -/
def betaNumber (μ : YoungDiagram) (r i : ℕ) : ℕ := μ.rowLen i + (r - 1 - i)

theorem betaNumber_def (μ : YoungDiagram) (r i : ℕ) :
    μ.betaNumber r i = μ.rowLen i + (r - 1 - i) := (rfl)

/-- The beta-numbers strictly decrease along the rows, because the row lengths are weakly
decreasing while the shifts `r - 1 - i` strictly decrease. -/
theorem betaNumber_lt_betaNumber (μ : YoungDiagram) (hij : i < j) (hj : j < r) :
    μ.betaNumber r j < μ.betaNumber r i := by
  have := μ.rowLen_anti i j hij.le
  simp only [betaNumber_def]
  omega

-- The antecedents of `betaNumber_lt_betaNumber` mention no beta-number, so the `@[grind →]`
-- pattern does not exist; the useful trigger is a pair of beta-numbers sharing a bound, which is
-- what makes `grind` derive `βᵢ ≠ βⱼ` and `βᵢ - βⱼ ≠ 0` on its own.

/-- The beta-numbers of the rows inside the bound strictly decrease. -/
theorem strictAntiOn_betaNumber (μ : YoungDiagram) (r : ℕ) :
    StrictAntiOn (μ.betaNumber r) (Set.Iio r) :=
  fun _ _ _ hb hab => μ.betaNumber_lt_betaNumber hab (Set.mem_Iio.mp hb)

/-- The beta-numbers of the rows inside the bound are pairwise distinct. -/
theorem injOn_betaNumber (μ : YoungDiagram) (r : ℕ) :
    Set.InjOn (μ.betaNumber r) (Set.Iio r) :=
  (μ.strictAntiOn_betaNumber r).injOn

/-- **A Young diagram is determined by its beta-numbers**: two diagrams with at most `r` rows whose
beta-numbers relative to `r` agree at every index `i < r` are equal.  Inside the bound the row
lengths are recovered by subtracting the common shift `r - 1 - i`, and outside it both diagrams
have empty rows. -/
theorem eq_of_betaNumber_eq {ν : YoungDiagram} (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r)
    (h : ∀ i < r, μ.betaNumber r i = ν.betaNumber r i) : μ = ν := by
  refine rowLen_injective (funext fun i => ?_)
  by_cases hi : i < r
  · have := h i hi
    rw [betaNumber_def, betaNumber_def] at this
    omega
  · rw [rowLen_eq_zero_iff.mpr (hμ.trans (Nat.not_lt.mp hi)),
      rowLen_eq_zero_iff.mpr (hν.trans (Nat.not_lt.mp hi))]

/-- The beta-numbers relative to a bound `r` strictly decrease along the indices `Fin r`. -/
theorem strictAnti_betaNumber (μ : YoungDiagram) (r : ℕ) :
    StrictAnti fun j : Fin r => μ.betaNumber r j :=
  fun _ j hij => μ.betaNumber_lt_betaNumber (Fin.lt_def.mp hij) j.isLt

/-- **A strictly decreasing sequence of naturals is a sequence of beta-numbers.**  Every strictly
antitone `η : Fin r → ℕ` is the sequence of beta-numbers relative to `r` of a Young diagram with at
most `r` rows, unique by `YoungDiagram.eq_of_betaNumber_eq`.  Strict decrease is exactly what makes
the differences `η j - (r - 1 - j)` weakly decreasing and nonnegative, hence row lengths. -/
theorem exists_eq_betaNumber_of_strictAnti {r : ℕ} {η : Fin r → ℕ} (hη : StrictAnti η) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ r ∧ ∀ j : Fin r, μ.betaNumber r j = η j := by
  have hshift : ∀ j : Fin r, r - 1 - (j : ℕ) ≤ η j := by
    intro j
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    set L : Fin r := ⟨r - 1, by omega⟩ with _hLdef
    have hLval : (L : ℕ) = r - 1 := rfl
    have hle : j ≤ L := Fin.le_def.mpr (by rw [hLval]; omega)
    have hgap := hη.add_sub_le_nat hle
    rw [hLval] at hgap
    omega
  have hanti : Antitone fun j : Fin r => η j - (r - 1 - (j : ℕ)) := by
    intro i j hij
    dsimp only
    have hgap := hη.add_sub_le_nat hij
    have hi := hshift i
    have hj := hshift j
    have _ : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
    have _ : (j : ℕ) < r := j.isLt
    omega
  refine ⟨ofRowLensFin _ hanti, colLen_zero_ofRowLensFin_le _ hanti, fun j => ?_⟩
  rw [betaNumber_def, rowLen_ofRowLensFin]
  have := hshift j
  omega


open Finset

/-- **The beta-numbers of a diagram total its size plus the staircase.**  For a diagram with at most
`r` rows the row lengths add up to the number of cells, and the shifts add up separately. -/
theorem sum_betaNumber (μ : YoungDiagram) {r : ℕ} (hμ : μ.colLen 0 ≤ r) :
    ∑ j : Fin r, μ.betaNumber r j = μ.card + ∑ j : Fin r, (r - 1 - (j : ℕ)) := by
  simp only [betaNumber_def]
  rw [Finset.sum_add_distrib, card_eq_sum_range_rowLen μ hμ,
    Fin.sum_univ_eq_sum_range (fun i => μ.rowLen i) r]

/-- The Vandermonde-style product of the differences of the beta-numbers is computed by the same
formula over `ℤ`, the differences being nonnegative. -/
theorem cast_prod_betaNumber_sub (μ : YoungDiagram) (r : ℕ) :
    ((∏ k ∈ range r, ∏ l ∈ Ico (k + 1) r, (μ.betaNumber r k - μ.betaNumber r l) : ℕ) : ℤ)
      = ∏ k ∈ range r, ∏ l ∈ Ico (k + 1) r,
          ((μ.betaNumber r k : ℤ) - (μ.betaNumber r l : ℤ)) := by
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [mem_Ico] at hl
  exact Nat.cast_sub (μ.betaNumber_lt_betaNumber (by omega) hl.2).le

end YoungDiagram
end

-- ===== TauCeti.Combinatorics.Young.Corner =====
section


/-!
# Corners of a Young diagram

A *corner* of a Young diagram `μ` is a cell of `μ` with neither the cell to its right nor the cell
below it in `μ`.  Equivalently, the corners are the maximal cells of `μ`
(`YoungDiagram.IsCorner.eq_of_le`): they are exactly the cells `c` for which removing `c`
alone leaves a set of cells that is still a Young diagram.  So they index the ways of building `μ`
one cell at a time, and hence the recursions that count standard Young tableaux.  The corners are
also exactly the cells of hook length `1`, which is
`YoungDiagram.isCorner_iff_hookLength_eq_one` in
`TauCeti.Combinatorics.Young.HookLength.Basic`, downstream of this file.

Deletion is `YoungDiagram.erase`.  It is defined without any hypothesis on the cell — it
removes the whole principal upper set of `c`, that is `c` together with every cell weakly below and
to the right of it — so that it can be summed over the corners of `μ` with no dependent index.  At a
corner, and only at a cell of `μ` that is a corner, nothing but `c` itself is removed
(`YoungDiagram.IsCorner.cells_erase`), and at a cell outside `μ` nothing is removed at all.

## Main definitions

* `YoungDiagram.IsCorner`: the predicate cutting out the corners of a diagram.
* `YoungDiagram.corners`: the corners of a diagram, as a `Finset`.
* `YoungDiagram.erase`: the diagram with the principal upper set of a cell removed.

## Main results

* `YoungDiagram.IsCorner.cells_erase`: erasing a corner deletes exactly that cell, and
  `YoungDiagram.IsCorner.card_erase`: it drops the number of cells by one.
* `YoungDiagram.exists_isCorner`: a nonempty Young diagram has a corner, so the corner
  recursions are not vacuous.
* `YoungDiagram.IsCorner.eq_of_fst_eq`: the corners of a diagram sit in distinct rows, and
  `YoungDiagram.IsCorner.fst_lt_colLen_zero`: those rows are rows of the diagram.
* `YoungDiagram.corners_transpose` and `YoungDiagram.erase_transpose`: corners and
  deletion commute with transposition.

## References

* [W. Fulton, *Young Tableaux*][fulton1997], Section 1.1.
* [B. E. Sagan, *The Symmetric Group*][sagan2001], Section 3.10, where the corner recursion for
  standard Young tableaux is the starting point of the hook-length formula.
-/


namespace YoungDiagram

variable {μ : YoungDiagram} {c d : ℕ × ℕ} {i j : ℕ}

/-! ### Corners -/

/-- A **corner** of a Young diagram: a cell of `μ` with neither the cell to its right nor the cell
below it in `μ`.  These are exactly the maximal cells of `μ`
(`YoungDiagram.IsCorner.eq_of_le`), equivalently the cells whose removal on its own leaves a
set of cells that is still a Young diagram. -/
def IsCorner (μ : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  c ∈ μ ∧ (c.1, c.2 + 1) ∉ μ ∧ (c.1 + 1, c.2) ∉ μ

/-- The defining conjunction of `YoungDiagram.IsCorner`, for introducing and eliminating the
predicate. -/
theorem isCorner_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    IsCorner μ c ↔ c ∈ μ ∧ (c.1, c.2 + 1) ∉ μ ∧ (c.1 + 1, c.2) ∉ μ :=
  Iff.rfl

instance instDecidableIsCorner (μ : YoungDiagram) (c : ℕ × ℕ) : Decidable (IsCorner μ c) :=
  decidable_of_iff _ (isCorner_def μ c).symm

namespace IsCorner

theorem mem (h : IsCorner μ c) : c ∈ μ := h.1

theorem right_notMem (h : IsCorner μ c) : (c.1, c.2 + 1) ∉ μ := h.2.1

theorem below_notMem (h : IsCorner μ c) : (c.1 + 1, c.2) ∉ μ := h.2.2

/-- A corner is a maximal cell: the only cell of `μ` weakly below and to the right of a corner is
the corner itself. -/
theorem eq_of_le (h : IsCorner μ c) (hd : d ∈ μ) (hcd : c ≤ d) : d = c := by
  obtain ⟨hc1, hc2⟩ := hcd
  have h1 : c.1 = d.1 := by
    refine le_antisymm hc1 (le_of_not_gt fun hlt => h.below_notMem ?_)
    exact μ.up_left_mem hlt hc2 hd
  have h2 : c.2 = d.2 := by
    refine le_antisymm hc2 (le_of_not_gt fun hlt => h.right_notMem ?_)
    exact μ.up_left_mem hc1 hlt hd
  exact Prod.ext h1.symm h2.symm

theorem le_iff (h : IsCorner μ c) (hd : d ∈ μ) : c ≤ d ↔ d = c :=
  ⟨h.eq_of_le hd, fun hdc => hdc ▸ le_rfl⟩

end IsCorner

/-- The corners of a Young diagram, as a finite set of cells. -/
def corners (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  μ.cells.filter (IsCorner μ)

@[simp]
theorem mem_corners : c ∈ corners μ ↔ IsCorner μ c := by
  simp only [corners, Finset.mem_filter, _root_.YoungDiagram.mem_cells, and_iff_right_iff_imp]
  exact fun h => h.mem

theorem corners_subset_cells (μ : YoungDiagram) : corners μ ⊆ μ.cells :=
  Finset.filter_subset _ _

/-- **A nonempty Young diagram has a corner**: a cell maximizing `i + j` has neither the cell to its
right nor the cell below it in the diagram. -/
theorem exists_isCorner (hμ : 0 < μ.card) : ∃ c, IsCorner μ c := by
  obtain ⟨c, hc, hmax⟩ :=
    μ.cells.exists_max_image (fun d => d.1 + d.2) (Finset.card_pos.mp hμ)
  refine ⟨c, hc, fun hmem => ?_, fun hmem => ?_⟩
  · have h := hmax _ hmem
    omega
  · have h := hmax _ hmem
    omega

theorem corners_nonempty (hμ : 0 < μ.card) : (corners μ).Nonempty := by
  obtain ⟨c, hc⟩ := exists_isCorner hμ
  exact ⟨c, mem_corners.mpr hc⟩

/-! ### Deleting a corner -/

/-- The Young diagram obtained from `μ` by deleting the cell `c` together with every cell weakly
below and to the right of it.

The definition is total, so that it can be summed over the corners of `μ` without a dependent index.
It is `Finset.erase` on cells exactly at a corner (`YoungDiagram.IsCorner.cells_erase`), and
it leaves `μ` unchanged at a cell outside `μ`
(`YoungDiagram.erase_eq_self_of_notMem`); at a cell of `μ` that is not a corner it deletes
the entire principal upper set of `c` in `μ`, which is the price of totality. -/
def erase (μ : YoungDiagram) (c : ℕ × ℕ) : YoungDiagram where
  cells := μ.cells.filter fun d => ¬ c ≤ d
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
    exact ⟨μ.isLowerSet hba (Finset.mem_coe.mpr ha.1), fun hc => ha.2 (hc.trans hba)⟩

@[simp]
theorem mem_erase : d ∈ erase μ c ↔ d ∈ μ ∧ ¬ c ≤ d :=
  Finset.mem_filter

theorem mem_of_mem_erase (h : d ∈ erase μ c) : d ∈ μ :=
  (mem_erase.mp h).1

/-- A cell is never in the diagram obtained by erasing it. -/
theorem notMem_erase : c ∉ erase μ c := fun hc => (mem_erase.mp hc).2 le_rfl

theorem erase_le (μ : YoungDiagram) (c : ℕ × ℕ) : erase μ c ≤ μ :=
  Finset.filter_subset _ _

@[simp]
theorem erase_eq_self_of_notMem (h : c ∉ μ) : erase μ c = μ := by
  ext d
  refine ⟨fun hd => mem_of_mem_erase hd, fun hd => mem_erase.mpr ⟨hd, fun hcd => h ?_⟩⟩
  exact μ.isLowerSet hcd hd

/-- Erasing a cell `c` of `μ` gives a diagram that no other cell erases to. -/
theorem erase_inj (hc : c ∈ μ) : erase μ c = erase μ d ↔ c = d := by
  refine ⟨fun h => by_contra fun hne => ?_, fun h => h ▸ rfl⟩
  by_cases hd : d ∈ μ
  swap
  · rw [erase_eq_self_of_notMem hd] at h
    exact notMem_erase (μ := μ) (c := c) (h.symm ▸ hc)
  by_cases hdc : d ≤ c
  · have hcd : ¬ c ≤ d := fun hcd => hne (le_antisymm hcd hdc)
    exact notMem_erase (μ := μ) (c := d) (h ▸ mem_erase.mpr ⟨hd, hcd⟩)
  · exact notMem_erase (μ := μ) (c := c) (h ▸ mem_erase.mpr ⟨hc, hdc⟩)

namespace IsCorner

theorem mem_erase_iff (h : IsCorner μ c) : d ∈ erase μ c ↔ d ∈ μ ∧ d ≠ c := by
  rw [YoungDiagram.mem_erase]
  exact and_congr_right fun hd => not_congr (h.le_iff hd)

@[simp]
theorem cells_erase (h : IsCorner μ c) : (erase μ c).cells = μ.cells.erase c := by
  ext d
  simp only [Finset.mem_erase, _root_.YoungDiagram.mem_cells, h.mem_erase_iff]
  tauto

/-- Erasing a corner drops the number of cells by exactly one. -/
@[simp]
theorem card_erase (h : IsCorner μ c) : (erase μ c).card + 1 = μ.card := by
  rw [YoungDiagram.card, h.cells_erase, Finset.card_erase_of_mem h.mem]
  exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨c, h.mem⟩)

theorem card_pos (h : IsCorner μ c) : 0 < μ.card :=
  Finset.card_pos.mpr ⟨c, h.mem⟩

/-! ### Rows and columns after erasure -/

/-- Erasing a corner erases that cell from every row finset. Only its own row contains it. -/
@[simp]
theorem row_erase (h : IsCorner μ c) : (erase μ c).row i = (μ.row i).erase c := by
  ext d
  simp only [mem_row_iff, h.mem_erase_iff, Finset.mem_erase]
  tauto

/-- Erasing a corner erases that cell from every column finset. Only its own column contains it. -/
@[simp]
theorem col_erase (h : IsCorner μ c) : (erase μ c).col j = (μ.col j).erase c := by
  ext d
  simp only [mem_col_iff, h.mem_erase_iff, Finset.mem_erase]
  tauto

/-- Erasing a corner shortens its row by one and leaves every other row unchanged. -/
@[simp]
theorem rowLen_erase (h : IsCorner μ c) :
    (erase μ c).rowLen i = if c.1 = i then μ.rowLen i - 1 else μ.rowLen i := by
  rw [(erase μ c).rowLen_eq_card, h.row_erase, Finset.card_erase_eq_ite,
    μ.rowLen_eq_card]
  simp only [mem_row_iff, h.mem, true_and]

/-- Erasing a corner shortens its column by one and leaves every other column unchanged. -/
@[simp]
theorem colLen_erase (h : IsCorner μ c) :
    (erase μ c).colLen j = if c.2 = j then μ.colLen j - 1 else μ.colLen j := by
  rw [(erase μ c).colLen_eq_card, h.col_erase, Finset.card_erase_eq_ite,
    μ.colLen_eq_card]
  simp only [mem_col_iff, h.mem, true_and]

/-- A corner is the final cell of its row. -/
theorem rowLen_eq_snd_add_one (h : IsCorner μ c) : μ.rowLen c.1 = c.2 + 1 := by
  have hmem := _root_.YoungDiagram.mem_iff_lt_rowLen.mp h.mem
  have hright := h.right_notMem
  rw [_root_.YoungDiagram.mem_iff_lt_rowLen] at hright
  omega

/-- A corner is the final cell of its column. -/
theorem colLen_eq_fst_add_one (h : IsCorner μ c) : μ.colLen c.2 = c.1 + 1 := by
  have hmem := _root_.YoungDiagram.mem_iff_lt_colLen.mp h.mem
  have hbelow := h.below_notMem
  rw [_root_.YoungDiagram.mem_iff_lt_colLen] at hbelow
  omega

/-- A corner is the final cell of its row, so it is determined by the row it lies in: the corners
of a diagram sit in distinct rows. -/
theorem eq_of_fst_eq (hc : IsCorner μ c) (hd : IsCorner μ d) (h : c.1 = d.1) : c = d := by
  have hcr := hc.rowLen_eq_snd_add_one
  have hdr := hd.rowLen_eq_snd_add_one
  rw [h] at hcr
  exact Prod.ext h (by omega)

/-- The row of a corner is one of the rows of the diagram. -/
theorem fst_lt_colLen_zero (h : IsCorner μ c) : c.1 < μ.colLen 0 :=
  _root_.YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le c.2) h.mem)

end IsCorner

/-! ### Transposition -/

@[simp]
theorem isCorner_transpose : IsCorner μ.transpose c ↔ IsCorner μ c.swap := by
  simp only [isCorner_def, _root_.YoungDiagram.mem_transpose, Prod.swap_prod_mk, Prod.fst_swap,
    Prod.snd_swap]
  tauto

@[simp]
theorem corners_transpose (μ : YoungDiagram) :
    corners μ.transpose = (corners μ).image Prod.swap := by
  ext ⟨i, j⟩
  simp [corners, isCorner_transpose]

@[simp]
theorem erase_transpose (μ : YoungDiagram) (c : ℕ × ℕ) :
    erase μ.transpose c = (erase μ c.swap).transpose := by
  refine SetLike.ext fun d => ?_
  rw [mem_erase, _root_.YoungDiagram.mem_transpose, _root_.YoungDiagram.mem_transpose, mem_erase]
  exact and_congr_right fun _ =>
    not_congr ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

end YoungDiagram
end

-- ===== TauCeti.Combinatorics.Young.HookLength.Basic =====
section


/-!
# Hooks and hook lengths of a Young diagram

The *hook* of a cell `c` of a Young diagram `μ` consists of `c` itself, the cells of `μ` strictly to
the right of `c` in its row (its *arm*), and the cells of `μ` strictly below `c` in its column (its
*leg*).  Its cardinality is the *hook length* `hookLength μ c`, the quantity appearing in the
hook-length formula `f^μ · ∏_{c ∈ μ} hookLength μ c = μ.card !`.

This file defines `YoungDiagram.arm`, `YoungDiagram.leg` and `YoungDiagram.hook` as finite sets of
cells, together with the numerical `armLength`, `legLength` and `hookLength`, and proves that the
cardinalities agree.  The basic theory is then developed: transposition exchanges arms and legs,
hook lengths strictly decrease along a row and down a column, a cell has hook length `1` exactly
when it is a corner of the diagram, and the product of the hook lengths of a diagram with a single
row (or a single column) is `μ.card !`.

The arm, the leg and the hook of a cell `c` are cut out of `μ`, so all three are empty apart from
`c` itself when `c ∉ μ`; in that case `hookLength μ c = 1`.  The lemmas below that would be false
for such a junk value carry the hypothesis `c ∈ μ` explicitly.

## Main definitions

* `YoungDiagram.hook`: the hook of a cell, as a `Finset (ℕ × ℕ)`.
* `YoungDiagram.hookLength`: the hook length of a cell, `armLength + legLength + 1`.

## Main results

* `YoungDiagram.card_hook`: the hook of a cell has `hookLength` many elements.
* `YoungDiagram.hookLength_transpose`: transposition preserves hook lengths.
* `YoungDiagram.hookLength_eq_one_iff`: a cell has hook length `1` exactly when neither the
  cell to its right nor the cell below it lies in the diagram; for a cell of the diagram this says
  that it is a corner, which is `YoungDiagram.isCorner_iff_hookLength_eq_one`.
* `YoungDiagram.abs_cellContent_sub_lt_card`: two cells of a diagram have contents differing by
  less than the number of cells, a consequence of the hook of the cell `(0, 0)`.
* `YoungDiagram.prod_hookLength_eq_factorial_of_colLen_le_one`: the hook lengths of a
  one-row diagram multiply to `μ.card !`.
* `YoungDiagram.prod_factorial_rowLen_le_prod_hookLength`: for every diagram, the factorials of
  the row lengths multiply to at most the product of the hook lengths.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I, Section
  1, Example 1, where the arm, leg and hook lengths of a cell are introduced.
* [B. E. Sagan, *The Symmetric Group*][sagan2001], Section 3.10, for the hook-length formula.
-/


namespace YoungDiagram

variable (μ : YoungDiagram) (c : ℕ × ℕ)

/-! ### Arms, legs and hooks -/

/-- The arm of the cell `c` in the Young diagram `μ`: the cells of `μ` lying strictly to the right
of `c` in the same row. -/
def arm : Finset (ℕ × ℕ) :=
  (Finset.Ico (c.2 + 1) (μ.rowLen c.1)).map ⟨fun j => (c.1, j), fun _ _ h => by simpa using h⟩

/-- The leg of the cell `c` in the Young diagram `μ`: the cells of `μ` lying strictly below `c` in
the same column. -/
def leg : Finset (ℕ × ℕ) :=
  (Finset.Ico (c.1 + 1) (μ.colLen c.2)).map ⟨fun i => (i, c.2), fun _ _ h => by simpa using h⟩

/-- The hook of the cell `c` in the Young diagram `μ`: the cell itself together with its arm and its
leg. -/
def hook : Finset (ℕ × ℕ) :=
  insert c (arm μ c ∪ leg μ c)

variable {μ c}

@[simp]
theorem mem_arm {d : ℕ × ℕ} : d ∈ arm μ c ↔ d ∈ μ ∧ d.1 = c.1 ∧ c.2 < d.2 := by
  obtain ⟨a, b⟩ := d
  simp only [arm, Finset.mem_map, Finset.mem_Ico,
    _root_.YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨j, ⟨hj₁, hj₂⟩, rfl, rfl⟩
    exact ⟨hj₂, rfl, hj₁⟩
  · rintro ⟨hb, rfl, hc⟩
    exact ⟨b, ⟨hc, hb⟩, rfl⟩

@[simp]
theorem mem_leg {d : ℕ × ℕ} : d ∈ leg μ c ↔ d ∈ μ ∧ d.2 = c.2 ∧ c.1 < d.1 := by
  obtain ⟨a, b⟩ := d
  simp only [leg, Finset.mem_map, Finset.mem_Ico,
    _root_.YoungDiagram.mem_iff_lt_colLen]
  constructor
  · rintro ⟨i, ⟨hi₁, hi₂⟩, rfl, rfl⟩
    exact ⟨hi₂, rfl, hi₁⟩
  · rintro ⟨ha, rfl, hc⟩
    exact ⟨a, ⟨hc, ha⟩, rfl⟩

@[simp]
theorem mem_hook {d : ℕ × ℕ} :
    d ∈ hook μ c ↔ d = c ∨ (d ∈ μ ∧ d.1 = c.1 ∧ c.2 < d.2) ∨ (d ∈ μ ∧ d.2 = c.2 ∧ c.1 < d.1) := by
  simp [hook]

theorem mem_hook_self : c ∈ hook μ c := by simp [mem_hook]

theorem arm_subset_cells : arm μ c ⊆ μ.cells := fun _ hd => (mem_arm.mp hd).1

theorem leg_subset_cells : leg μ c ⊆ μ.cells := fun _ hd => (mem_leg.mp hd).1

theorem hook_subset_cells (h : c ∈ μ) : hook μ c ⊆ μ.cells := by
  rw [hook, Finset.insert_subset_iff, Finset.union_subset_iff]
  exact ⟨h, arm_subset_cells, leg_subset_cells⟩

theorem notMem_arm_self : c ∉ arm μ c := by simp

theorem notMem_leg_self : c ∉ leg μ c := by simp

theorem disjoint_arm_leg : Disjoint (arm μ c) (leg μ c) := by
  refine Finset.disjoint_left.mpr fun d hd hd' => ?_
  have h₁ := (mem_arm.mp hd).2.1
  have h₂ := (mem_leg.mp hd').2.2
  omega

/-! ### Arm, leg and hook lengths -/

variable (μ c)

/-- The arm length of the cell `c` in the Young diagram `μ`: the number of cells of `μ` strictly to
the right of `c` in the same row. -/
def armLength : ℕ := μ.rowLen c.1 - c.2 - 1

/-- The leg length of the cell `c` in the Young diagram `μ`: the number of cells of `μ` strictly
below `c` in the same column. -/
def legLength : ℕ := μ.colLen c.2 - c.1 - 1

/-- The hook length of the cell `c` in the Young diagram `μ`: the number of cells in its hook. -/
def hookLength : ℕ := armLength μ c + legLength μ c + 1

/-- The arm length of a cell counts the columns of its row beyond it. -/
theorem armLength_def : armLength μ c = μ.rowLen c.1 - c.2 - 1 := (rfl)

/-- The leg length of a cell counts the rows of its column beyond it. -/
theorem legLength_def : legLength μ c = μ.colLen c.2 - c.1 - 1 := (rfl)

/-- The hook length of a cell is its arm length plus its leg length plus one, the cell itself. -/
theorem hookLength_def : hookLength μ c = armLength μ c + legLength μ c + 1 := (rfl)

/-- The arm of a cell has `armLength` many elements. -/
@[simp]
theorem card_arm : (arm μ c).card = armLength μ c := by
  simp only [arm, Finset.card_map, Nat.card_Ico, armLength]
  omega

/-- The leg of a cell has `legLength` many elements. -/
@[simp]
theorem card_leg : (leg μ c).card = legLength μ c := by
  simp only [leg, Finset.card_map, Nat.card_Ico, legLength]
  omega

/-- The hook of a cell has `hookLength` many elements: the numerical definition of `hookLength`
really does count the cells of the hook. -/
@[simp]
theorem card_hook : (hook μ c).card = hookLength μ c := by
  have hc : c ∉ arm μ c ∪ leg μ c := Finset.notMem_union.mpr ⟨notMem_arm_self, notMem_leg_self⟩
  rw [hook, Finset.card_insert_of_notMem hc, Finset.card_union_of_disjoint disjoint_arm_leg,
    card_arm, card_leg, hookLength]

theorem hookLength_pos : 0 < hookLength μ c := Nat.succ_pos _

/-- Every hook length is positive, so the product of the hook lengths of a diagram is positive.
This is what makes the quotient form of the hook-length formula meaningful. -/
theorem prod_hookLength_pos : 0 < ∏ d ∈ μ.cells, hookLength μ d :=
  Finset.prod_pos fun d _ => hookLength_pos μ d

variable {μ c}

/-- A cell of the diagram has hook length at most the size of the diagram. -/
theorem hookLength_le_card (h : c ∈ μ) : hookLength μ c ≤ μ.card := by
  rw [← card_hook]
  exact Finset.card_le_card (hook_subset_cells h)

variable (μ) in
/-- The first row and the first column of a diagram together have at most one more cell than the
diagram: they overlap in the cell `(0, 0)`, whose hook they form. -/
theorem rowLen_zero_add_colLen_zero_le : μ.rowLen 0 + μ.colLen 0 ≤ μ.card + 1 := by
  by_cases h : (0, 0) ∈ μ
  · have hrow : 0 < μ.rowLen 0 := mem_iff_lt_rowLen.mp h
    have hcol : 0 < μ.colLen 0 := mem_iff_lt_colLen.mp h
    have := hookLength_le_card h
    simp only [hookLength_def, armLength_def, legLength_def] at this
    omega
  · rw [mem_iff_lt_rowLen, not_lt, Nat.le_zero] at h
    have hcol : μ.colLen 0 = 0 := by
      rw [← Nat.le_zero, ← not_lt, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, h]
      exact Nat.lt_irrefl 0
    omega

/-- Two cells of a Young diagram have contents differing by less than the number of cells: the
difference is at most the hook length of the cell `(0, 0)` minus one. -/
theorem abs_cellContent_sub_lt_card (hc : c ∈ μ) {d : ℕ × ℕ} (hd : d ∈ μ) :
    |cellContent c - cellContent d| < μ.card := by
  have hc₁ : c.2 < μ.rowLen 0 :=
    mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le c.1) le_rfl hc)
  have hc₂ : c.1 < μ.colLen 0 :=
    mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le c.2) hc)
  have hd₁ : d.2 < μ.rowLen 0 :=
    mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le d.1) le_rfl hd)
  have hd₂ : d.1 < μ.colLen 0 :=
    mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le d.2) hd)
  have := rowLen_zero_add_colLen_zero_le μ
  rw [abs_sub_lt_iff, cellContent_def, cellContent_def]
  omega

/-! ### Transposition -/

variable (μ c)

/-- Transposition exchanges arms with legs: the arm of `c` in `μ.transpose` is the reflection of
the leg of `c.swap` in `μ`. -/
@[simp]
theorem arm_transpose :
    arm μ.transpose c = (leg μ c.swap).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
  ext d
  rw [Finset.mem_map_equiv]
  simp [_root_.YoungDiagram.mem_transpose]

/-- Transposition exchanges legs with arms: the leg of `c` in `μ.transpose` is the reflection of
the arm of `c.swap` in `μ`. -/
@[simp]
theorem leg_transpose :
    leg μ.transpose c = (arm μ c.swap).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
  ext d
  rw [Finset.mem_map_equiv]
  simp [_root_.YoungDiagram.mem_transpose]

/-- Transposition reflects hooks: the hook of `c` in `μ.transpose` is the reflection of the hook of
`c.swap` in `μ`. -/
@[simp]
theorem hook_transpose :
    hook μ.transpose c = (hook μ c.swap).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
  simp only [hook, Finset.map_insert, Finset.map_union, arm_transpose, leg_transpose,
    Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap_swap]
  -- the arm and the leg have traded places
  rw [Finset.union_comm]

/-- Transposition exchanges arm lengths with leg lengths. -/
@[simp]
theorem armLength_transpose : armLength μ.transpose c = legLength μ c.swap := by
  simp [armLength, legLength]

/-- Transposition exchanges leg lengths with arm lengths. -/
@[simp]
theorem legLength_transpose : legLength μ.transpose c = armLength μ c.swap := by
  simp [armLength, legLength]

/-- Transposition preserves hook lengths: the hook length of `c` in `μ.transpose` is that of
`c.swap` in `μ`. -/
@[simp]
theorem hookLength_transpose : hookLength μ.transpose c = hookLength μ c.swap := by
  simp only [hookLength, armLength_transpose, legLength_transpose]
  omega

/-- Transposing a Young diagram permutes its cells, and hence its hook lengths; in particular the
product of all hook lengths is a transposition invariant. -/
theorem prod_hookLength_transpose :
    ∏ c ∈ μ.transpose.cells, hookLength μ.transpose c = ∏ c ∈ μ.cells, hookLength μ c := by
  exact Finset.prod_equiv (Equiv.prodComm ℕ ℕ) (by simp) (by simp)

/-! ### Monotonicity along rows and columns -/

variable {μ c}

@[simp]
theorem armLength_eq_zero_iff : armLength μ c = 0 ↔ (c.1, c.2 + 1) ∉ μ := by
  rw [_root_.YoungDiagram.mem_iff_lt_rowLen, armLength_def]
  omega

@[simp]
theorem legLength_eq_zero_iff : legLength μ c = 0 ↔ (c.1 + 1, c.2) ∉ μ := by
  rw [_root_.YoungDiagram.mem_iff_lt_colLen, legLength_def]
  omega

/-- A cell has hook length `1` exactly when the cell to its right and the cell below it are both
absent from the diagram; for a cell of `μ` this says that it is a corner. -/
@[simp]
theorem hookLength_eq_one_iff :
    hookLength μ c = 1 ↔ (c.1, c.2 + 1) ∉ μ ∧ (c.1 + 1, c.2) ∉ μ := by
  rw [← armLength_eq_zero_iff, ← legLength_eq_zero_iff, hookLength_def]
  omega

/-- The corners of `μ` are its cells of hook length `1`. -/
theorem isCorner_iff_hookLength_eq_one : IsCorner μ c ↔ c ∈ μ ∧ hookLength μ c = 1 := by
  rw [isCorner_def, hookLength_eq_one_iff]

/-- Hook lengths strictly decrease from left to right along a row. -/
theorem hookLength_lt_hookLength_of_col_lt (μ : YoungDiagram) {i j₁ j₂ : ℕ}
    (h : (i, j₂) ∈ μ) (hj : j₁ < j₂) :
    hookLength μ (i, j₂) < hookLength μ (i, j₁) := by
  have hrow : j₂ < μ.rowLen i := _root_.YoungDiagram.mem_iff_lt_rowLen.mp h
  have hcol : μ.colLen j₂ ≤ μ.colLen j₁ := μ.colLen_anti j₁ j₂ hj.le
  simp only [hookLength, armLength, legLength]
  omega

/-- Hook lengths strictly decrease from top to bottom down a column. -/
theorem hookLength_lt_hookLength_of_row_lt (μ : YoungDiagram) {i₁ i₂ j : ℕ}
    (h : (i₂, j) ∈ μ) (hi : i₁ < i₂) :
    hookLength μ (i₂, j) < hookLength μ (i₁, j) := by
  have hcol : i₂ < μ.colLen j := _root_.YoungDiagram.mem_iff_lt_colLen.mp h
  have hrow : μ.rowLen i₂ ≤ μ.rowLen i₁ := μ.rowLen_anti i₁ i₂ hi.le
  simp only [hookLength, armLength, legLength]
  omega

/-! ### Diagrams with a single row or a single column

A Young diagram `μ` has at most one row exactly when `μ.colLen 0 ≤ 1`.  Its hook lengths are then
`μ.card, μ.card - 1, …, 1`, so they multiply to `μ.card !`; the one-column case follows by
transposition.  These are the two instances of the multiplicative hook-length formula
`standardCount μ * ∏ c ∈ μ.cells, hookLength μ c = μ.card !` in which the number of standard Young
tableaux is `1`; that count is not computed here.  The shapes themselves are described in
`TauCeti/Combinatorics/Young/Diagram.lean`, by `YoungDiagram.cells_eq_of_colLen_le_one` and
`YoungDiagram.card_eq_rowLen_of_colLen_le_one`. -/

theorem hookLength_eq_rowLen_sub_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) {j : ℕ}
    (hj : j < μ.rowLen 0) :
    hookLength μ (0, j) = μ.rowLen 0 - j := by
  have hmem : (0, j) ∈ μ := _root_.YoungDiagram.mem_iff_lt_rowLen.mpr hj
  have hcol : 0 < μ.colLen j := _root_.YoungDiagram.mem_iff_lt_colLen.mp hmem
  have hcol' : μ.colLen j ≤ μ.colLen 0 := μ.colLen_anti 0 j (Nat.zero_le _)
  simp only [hookLength, armLength, legLength]
  omega

/-- The hook-length formula for a Young diagram with at most one row: the hook lengths multiply to
`μ.card !`. -/
theorem prod_hookLength_eq_factorial_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    ∏ c ∈ μ.cells, hookLength μ c = Nat.factorial μ.card := by
  set m := μ.rowLen 0 with hm
  have hreflect : ∀ j ∈ Finset.range m, m - (m - 1 - j) = j + 1 := by
    intro j hj
    have := Finset.mem_range.mp hj
    omega
  rw [cells_eq_of_colLen_le_one h, Finset.prod_product, Finset.prod_singleton,
    card_eq_rowLen_of_colLen_le_one h, ← hm]
  rw [Finset.prod_congr rfl fun j hj =>
    hookLength_eq_rowLen_sub_of_colLen_le_one h (Finset.mem_range.mp hj)]
  rw [← Finset.prod_range_reflect (fun j => m - j) m]
  rw [Finset.prod_congr rfl hreflect]
  exact Finset.prod_range_add_one_eq_factorial m

/-- The hook-length formula for a Young diagram with at most one column: the hook lengths multiply
to `μ.card !`. -/
theorem prod_hookLength_eq_factorial_of_rowLen_le_one {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1) :
    ∏ c ∈ μ.cells, hookLength μ c = Nat.factorial μ.card := by
  rw [← prod_hookLength_transpose μ,
    prod_hookLength_eq_factorial_of_colLen_le_one (by simpa using h), card_transpose]

/-! ### Row factorials against the hook product

The hook of the cell `(i, j)` contains the `μ.rowLen i - j` cells of row `i` from column `j` on,
so the hook lengths of row `i` are at least `μ.rowLen i, μ.rowLen i - 1, …, 1` and multiply to at
least `(μ.rowLen i)!`. Multiplying over the rows bounds the product of the factorials of the row
lengths by the product of all the hook lengths; for a diagram with a single row this is the
equality `prod_hookLength_eq_factorial_of_colLen_le_one`. -/

variable (μ)

/-- The hook length of the cell `(i, j)` is at least `μ.rowLen i - j`, the number of cells of row
`i` from column `j` on. For a cell outside the diagram the left side is `0`, so the bound holds
for every `(i, j)`. -/
theorem rowLen_sub_le_hookLength (i j : ℕ) : μ.rowLen i - j ≤ hookLength μ (i, j) := by
  simp only [hookLength_def, armLength_def]
  omega

/-- The hook lengths of row `i` multiply to at least `(μ.rowLen i)!`. -/
theorem factorial_rowLen_le_prod_hookLength (i : ℕ) :
    (μ.rowLen i).factorial ≤ ∏ j ∈ Finset.range (μ.rowLen i), hookLength μ (i, j) := by
  rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
  exact Finset.prod_le_prod' fun j _ => μ.rowLen_sub_le_hookLength i j

/-- The factorials of the row lengths of `μ` multiply to at most the product of all the hook
lengths of `μ`. The rows are those with index `i < N`, for any `N`; the rows from `μ.colLen 0` on
are empty, so `N = μ.colLen 0` gives the product over all rows. -/
theorem prod_factorial_rowLen_le_prod_hookLength (N : ℕ) :
    ∏ i ∈ Finset.range N, (μ.rowLen i).factorial ≤ ∏ c ∈ μ.cells, hookLength μ c := by
  calc ∏ i ∈ Finset.range N, (μ.rowLen i).factorial
      ≤ ∏ i ∈ Finset.range (max N (μ.colLen 0)), (μ.rowLen i).factorial :=
        Finset.prod_le_prod_of_subset_of_one_le'
          (Finset.range_subset_range.mpr (le_max_left _ _)) fun i _ _ => Nat.factorial_pos _
    _ ≤ ∏ i ∈ Finset.range (max N (μ.colLen 0)),
          ∏ j ∈ Finset.range (μ.rowLen i), hookLength μ (i, j) :=
        Finset.prod_le_prod' fun i _ => μ.factorial_rowLen_le_prod_hookLength i
    _ = ∏ c ∈ μ.cells, hookLength μ c :=
        (μ.prod_cells_eq_prod_range (le_max_right _ _) _).symm

end YoungDiagram

end

-- ===== TauCeti.Combinatorics.Young.HookLength.BetaNumbers =====
section


/-!
# Beta-numbers and the hook-length product

Fix a Young diagram `μ` and a bound `r` on its number of rows, and write `βᵢ` for the beta-number
`YoungDiagram.betaNumber μ r i = μ.rowLen i + (r - 1 - i)` of row `i`, defined in
`TauCeti/Combinatorics/Young/BetaNumbers.lean`. For the exact row count `r = μ.colLen 0`, and only
for it, the beta-numbers of the nonempty rows are the hook lengths of the first column: for
`i < μ.colLen 0` the number `βᵢ` is the hook length of the cell `(i, 0)` at the head of row `i`
(`YoungDiagram.betaNumber_eq_hookLength`). A larger bound `r` does not merely append entries to
that list; it raises every beta-number of a nonempty row by the excess `r - μ.colLen 0`, and
contributes the beta-numbers `r - 1 - i` of the empty rows `i`.

The theorem of this file is the identity

`(∏_{c ∈ μ} hookLength μ c) * ∏_{i < j < r} (βᵢ - βⱼ) = ∏_{i < r} βᵢ !`,

`YoungDiagram.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial`. It is the combinatorial
half of the Frame-Robinson-Thrall route to the hook-length formula: the other half is the Frobenius
determinant formula `f^μ · ∏_{i < r} βᵢ ! = μ.card ! · ∏_{i < j < r} (βᵢ - βⱼ)` for the number of
standard Young tableaux, and multiplying the two gives the multiplicative hook-length formula
`f^μ · ∏_{c ∈ μ} hookLength μ c = μ.card !`.

The file also records the one interaction between beta-numbers and corners, which the induction
proving the Frobenius formula runs on: erasing a corner lowers the beta-number of its row by one
and leaves the other beta-numbers alone.

## The row-by-row mechanism

Everything reduces to one statement about a single row `i`, proved in
`YoungDiagram.image_betaNumber_sub_hookLength_union_image_betaNumber`: inside `{0, …, βᵢ - 1}` the
numbers `βᵢ - hookLength μ (i, c)`, for the cells `(i, c)` of row `i`, are exactly the numbers that
are **not** a later beta-number `βⱼ`, `i < j < r`. Equivalently the hook lengths of row `i` are
`{1, …, βᵢ}` with the differences `βᵢ - βⱼ` removed, which is the classical description of a row of
hook lengths.

Two computations drive it. The first, `YoungDiagram.hookLength_add_eq_betaNumber`, is that

`hookLength μ (i, c) + (c + r - μ.colLen c) = βᵢ`,

so the complement `βᵢ - hookLength μ (i, c)` of a hook length in row `i` is `c + r - μ.colLen c`, a
quantity that does not depend on the row at all. The second is that this quantity is never a
beta-number `βⱼ` of an index `j` *within the bound*
(`YoungDiagram.betaNumber_sub_hookLength_ne_betaNumber`, for `j < r`; beyond the bound `βⱼ` is the
unshifted `μ.rowLen j` and the two can agree): the equation `c + r - μ.colLen c = βⱼ` says
`c + j + 1 = μ.colLen c + μ.rowLen j`, which is too large by one when `(j, c) ∈ μ` and too small
when `(j, c) ∉ μ`. Disjointness plus a count of both sides then forces the union to exhaust
`{0, …, βᵢ - 1}`, with no separate surjectivity argument.

## Main results

* `YoungDiagram.hookLength_add_eq_betaNumber`: the complement of a hook length of row `i` inside
  `βᵢ` is `c + r - μ.colLen c`.
* `YoungDiagram.betaNumber_sub_hookLength_ne_betaNumber`: that complement is not a beta-number `βⱼ`
  of an index `j < r`.
* `YoungDiagram.betaNumber_eq_hookLength`: for `r = μ.colLen 0` the beta-numbers of the nonempty
  rows `i < μ.colLen 0` are the hook lengths of the first column.
* `YoungDiagram.image_betaNumber_sub_hookLength_union_image_betaNumber`: the row description of the
  hook lengths.
* `YoungDiagram.prod_hookLength_row_mul_prod_betaNumber_sub_eq_factorial`: the identity for one row.
* `YoungDiagram.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial`: the hook-length
  product identity.
* `YoungDiagram.IsCorner.betaNumber_erase`: erasing a corner lowers exactly one beta-number, by
  one.

## References

* J. S. Frame, G. de B. Robinson, R. M. Thrall, *The hook graphs of the symmetric group*, Canad. J.
  Math. 6 (1954) 316-324, where the identity below is the step from the Frobenius determinant
  formula to the hook-length formula.
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I, Section
  1, Example 1, for the description of a row of hook lengths by beta-numbers.
-/


namespace YoungDiagram

open Finset Nat

variable {μ : YoungDiagram} {r i j c : ℕ}

/-! ### The complement of a hook length in its beta-number -/

/-- Every column of a Young diagram is at most as long as its first column, so the bound `r` on
the number of rows bounds every column length. -/
private theorem colLen_le_of_colLen_zero_le (hr : μ.colLen 0 ≤ r) (c : ℕ) : μ.colLen c ≤ r :=
  (μ.colLen_anti 0 c (Nat.zero_le c)).trans hr

/-- A row bound for the whole diagram bounds the index of any row that reaches column `c`. -/
private theorem lt_of_lt_rowLen (hr : μ.colLen 0 ≤ r) (hc : c < μ.rowLen i) : i < r :=
  (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hc)).trans_le (colLen_le_of_colLen_zero_le hr c)

/-- **The complement of a hook length inside its beta-number.** For a cell `(i, c)` of `μ` whose
column is no longer than `r`, the hook length of `(i, c)` and the quantity `c + r - μ.colLen c` add
up to the beta-number of row `i`. The second summand depends only on the column `c`, which is what
makes the beta-number description of a row of hook lengths uniform in the row. -/
theorem hookLength_add_eq_betaNumber (hr : μ.colLen c ≤ r) (hc : c < μ.rowLen i) :
    μ.hookLength (i, c) + (c + r - μ.colLen c) = μ.betaNumber r i := by
  have hcol : i < μ.colLen c := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hc)
  simp only [hookLength_def, armLength_def, legLength_def, betaNumber_def]
  omega

/-- A hook length of row `i` is at most the beta-number of row `i`. -/
theorem hookLength_le_betaNumber (hr : μ.colLen c ≤ r) (hc : c < μ.rowLen i) :
    μ.hookLength (i, c) ≤ μ.betaNumber r i :=
  Nat.le.intro (hookLength_add_eq_betaNumber hr hc)

/-- The complement of a hook length of row `i` inside its beta-number, in the closed form supplied
by `YoungDiagram.hookLength_add_eq_betaNumber`. -/
@[simp]
theorem betaNumber_sub_hookLength (hi : i < r) (hc : c < μ.rowLen i) :
    μ.betaNumber r i - μ.hookLength (i, c) = c + r - μ.colLen c := by
  have hcol : i < μ.colLen c := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hc)
  simp only [hookLength_def, armLength_def, legLength_def, betaNumber_def]
  omega

/-- **The complements of the hook lengths of a row avoid the beta-numbers inside the bound.** For
a row index `i < r`, by `YoungDiagram.betaNumber_sub_hookLength` the claim is that
`c + r - μ.colLen c` is never a beta-number `βⱼ` with `j < r`, that is, that
`c + j + 1 = μ.colLen c + μ.rowLen j` is impossible: the right-hand side is at least `c + j + 2`
when the cell `(j, c)` lies in `μ` and at most `c + j` when it does not. The statement itself
needs no bound on `i`. -/
theorem betaNumber_sub_hookLength_ne_betaNumber (hc : c < μ.rowLen i) (hj : j < r) :
    μ.betaNumber r i - μ.hookLength (i, c) ≠ μ.betaNumber r j := by
  have hcol : i < μ.colLen c := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hc)
  simp only [hookLength_def, armLength_def, legLength_def, betaNumber_def]
  by_cases hm : (j, c) ∈ μ
  · have h1 : j < μ.colLen c := mem_iff_lt_colLen.mp hm
    have h2 : c < μ.rowLen j := mem_iff_lt_rowLen.mp hm
    omega
  · have h1 : μ.colLen c ≤ j := Nat.not_lt.mp fun h => hm (mem_iff_lt_colLen.mpr h)
    have h2 : μ.rowLen j ≤ c := Nat.not_lt.mp fun h => hm (mem_iff_lt_rowLen.mpr h)
    omega

/-! ### Beta-numbers as hook lengths -/

/-- Relative to the exact number of rows, the beta-numbers of the nonempty rows of a Young diagram
are the hook lengths of its first column: the `c = 0`, `r = μ.colLen 0` case of
`YoungDiagram.hookLength_add_eq_betaNumber`, where the complement `c + r - μ.colLen c` vanishes. -/
@[simp]
theorem betaNumber_eq_hookLength (hi : i < μ.colLen 0) :
    μ.betaNumber (μ.colLen 0) i = μ.hookLength (i, 0) := by
  have hrow : 0 < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi)
  have := hookLength_add_eq_betaNumber (μ := μ) (c := 0) (r := μ.colLen 0) le_rfl hrow
  omega

/-! ### A row of hook lengths -/

/-- The complements of the hook lengths of a row increase strictly, because the hook lengths of a
row strictly decrease (`YoungDiagram.hookLength_lt_hookLength_of_col_lt`) and are bounded by the
beta-number of that row. -/
private theorem strictMonoOn_betaNumber_sub_hookLength (hr : μ.colLen 0 ≤ r) :
    StrictMonoOn (fun c => μ.betaNumber r i - μ.hookLength (i, c)) ↑(range (μ.rowLen i)) := by
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  have hla := hookLength_le_betaNumber (colLen_le_of_colLen_zero_le hr a) ha
  have hlb := hookLength_le_betaNumber (colLen_le_of_colLen_zero_le hr b) hb
  have := μ.hookLength_lt_hookLength_of_col_lt (mem_iff_lt_rowLen.mpr hb) hab
  simp only
  omega

/-- The beta-numbers of the rows strictly below `i` and inside the bound are distinct; the special
case of `YoungDiagram.injOn_betaNumber` used to count and to reindex products over them. -/
private theorem injOn_betaNumber_Ico (μ : YoungDiagram) (r i : ℕ) :
    Set.InjOn (μ.betaNumber r) ↑(Ico (i + 1) r) :=
  (μ.injOn_betaNumber r).mono fun j hj => by
    simp only [coe_Ico, Set.mem_Ico] at hj
    exact Set.mem_Iio.mpr hj.2

/-- The complements of the hook lengths of row `i` and the later beta-numbers are disjoint, by
`YoungDiagram.betaNumber_sub_hookLength_ne_betaNumber`. -/
private theorem disjoint_image_betaNumber_sub_hookLength :
    Disjoint ((range (μ.rowLen i)).image fun c => μ.betaNumber r i - μ.hookLength (i, c))
      ((Ico (i + 1) r).image (μ.betaNumber r)) := by
  simp only [disjoint_left, mem_image, mem_range, mem_Ico]
  rintro m ⟨c, hc, rfl⟩ ⟨j, ⟨-, hj⟩, hmj⟩
  exact betaNumber_sub_hookLength_ne_betaNumber hc hj hmj.symm

/-- **The hook lengths of a single row, through beta-numbers.** The complements
`βᵢ - hookLength μ (i, c)` of the hook lengths of row `i`, together with the later beta-numbers
`βⱼ` for `i < j < r`, partition `{0, …, βᵢ - 1}`.

Both families lie in `{0, …, βᵢ - 1}` and are disjoint, and they have `μ.rowLen i` and `r - 1 - i`
members respectively, which is exactly `βᵢ` in total; so the inclusion is an equality. -/
theorem image_betaNumber_sub_hookLength_union_image_betaNumber (hr : μ.colLen 0 ≤ r) :
    ((range (μ.rowLen i)).image fun c => μ.betaNumber r i - μ.hookLength (i, c)) ∪
        ((Ico (i + 1) r).image (μ.betaNumber r)) = range (μ.betaNumber r i) := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro m hm
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨c, hc, rfl⟩ := mem_image.mp hm
      have hc' : c < μ.rowLen i := mem_range.mp hc
      have := hookLength_add_eq_betaNumber (colLen_le_of_colLen_zero_le hr c) hc'
      have := μ.hookLength_pos (c := (i, c))
      exact mem_range.mpr (by omega)
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
      obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
      exact mem_range.mpr (μ.betaNumber_lt_betaNumber hj₁ hj₂)
  · rw [card_union_of_disjoint disjoint_image_betaNumber_sub_hookLength,
      Finset.card_image_of_injOn (strictMonoOn_betaNumber_sub_hookLength hr).injOn,
      Finset.card_image_of_injOn (μ.injOn_betaNumber_Ico r i),
      card_range, card_range, Nat.card_Ico, betaNumber_def]
    omega

/-- **The hook-length product identity for a single row.** The hook lengths of row `i`, multiplied
by the differences `βᵢ - βⱼ` between its beta-number and the later ones, give `βᵢ !`. -/
theorem prod_hookLength_row_mul_prod_betaNumber_sub_eq_factorial (hr : μ.colLen 0 ≤ r) :
    ((∏ c ∈ range (μ.rowLen i), μ.hookLength (i, c)) *
        ∏ j ∈ Ico (i + 1) r, (μ.betaNumber r i - μ.betaNumber r j))
      = (μ.betaNumber r i) ! := by
  -- the descending product `∏_{m < L} (L - m)` is `L !`
  have hfact : ∏ m ∈ range (μ.betaNumber r i), (μ.betaNumber r i - m) = (μ.betaNumber r i) ! := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  rw [← hfact, ← image_betaNumber_sub_hookLength_union_image_betaNumber hr,
    prod_union disjoint_image_betaNumber_sub_hookLength,
    prod_image (strictMonoOn_betaNumber_sub_hookLength hr).injOn,
    prod_image (μ.injOn_betaNumber_Ico r i)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun c hc => ?_) rfl
  have hc' : c < μ.rowLen i := mem_range.mp hc
  have := hookLength_add_eq_betaNumber (colLen_le_of_colLen_zero_le hr c) hc'
  omega

/-! ### The hook-length product -/

/-- **The hook-length product identity.** For a Young diagram `μ` with at most `r` rows, the
product of all its hook lengths, multiplied by the Vandermonde-style product of the differences of
its beta-numbers, is the product of the factorials of its beta-numbers.

Combined with the Frobenius determinant formula
`f^μ · ∏_{i < r} βᵢ ! = μ.card ! · ∏_{i < j < r} (βᵢ - βⱼ)` for the number of standard Young
tableaux, this gives the multiplicative hook-length formula. -/
theorem prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial (μ : YoungDiagram)
    (hr : μ.colLen 0 ≤ r) :
    ((∏ c ∈ μ.cells, μ.hookLength c) *
        ∏ i ∈ range r, ∏ j ∈ Ico (i + 1) r, (μ.betaNumber r i - μ.betaNumber r j))
      = ∏ i ∈ range r, (μ.betaNumber r i) ! := by
  rw [prod_cells_eq_prod_range μ hr, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => prod_hookLength_row_mul_prod_betaNumber_sub_eq_factorial hr

/-! ### Erasing a corner -/

/-- Erasing a corner lowers the beta-number of its row by one and leaves the other beta-numbers
unchanged. -/
@[simp]
theorem IsCorner.betaNumber_erase {c : ℕ × ℕ} (h : IsCorner μ c) (r i : ℕ) :
    (μ.erase c).betaNumber r i
      = if c.1 = i then μ.betaNumber r i - 1 else μ.betaNumber r i := by
  have hrow : 0 < μ.rowLen c.1 := by rw [h.rowLen_eq_snd_add_one]; omega
  rw [betaNumber_def, h.rowLen_erase, betaNumber_def]
  split_ifs with hi
  · subst hi; omega
  · rfl

end YoungDiagram
end

-- ===== TauCeti.Combinatorics.Young.Tableau =====
section

-- The pigeonhole principle for the labels of a column.

/-!
# Young tableaux

A `μ`-tableau is a bijective filling `t : ↥μ.cells ≃ Fin μ.card` of the cells of a Young diagram
`μ` by the labels `Fin μ.card`.  This file defines `YoungTableau`, the row, the column and the
content of a label, and identifies the labels lying in a given row, respectively column, with
the cells of that row, respectively column, of `μ`; counting those labels recovers the row
lengths of `μ` (`YoungTableau.card_filter_rowIndex_eq`) and their partial sums
(`YoungTableau.card_filter_rowIndex_lt`), and the column lengths
(`YoungTableau.card_filter_colIndex_eq`). The latter gives the pigeonhole lemma
`YoungTableau.exists_ne_and_apply_eq_of_lt_colLen`: a filling by fewer values than the length of a
column repeats a value on that column. On top of that it proves the counting lemma
`YoungTableau.colIndex_lt_rowLen_of_injective`: if the row of a label together with the column of
its image under a permutation `u` of the labels determine the label, then that pair of indices is
again a cell of `μ`.  A second counting lemma,
`YoungTableau.card_filter_lt_le_card_filter_rowIndex_lt`, bounds a filling of the labels that is
injective on columns: it takes small values no more often than the row index does, the row filling
`YoungTableau.rowFilling` being the extreme case.  It also defines `YoungTableau.relabel`, the
transitive action of the permutations of the labels on the tableaux of a fixed shape, which is how
two tableaux of the same shape are compared.  Finally it defines `YoungTableau.transpose`, the
`μᵗ`-tableau obtained by reflecting `t` in the diagonal: rows and columns are exchanged
(`YoungTableau.rowIndex_transpose`, `YoungTableau.colIndex_transpose`), and transposition commutes
with relabeling (`YoungTableau.transpose_relabel`).

Note that `YoungTableau μ` is an abbreviation, so that the whole `Equiv` API applies to a tableau
directly.  As a consequence dot notation on a tableau resolves in the `Equiv` namespace, and the
declarations below are to be spelled out, as in `YoungTableau.rowIndex t`.

A `μ`-tableau is not required to be row- or column-increasing.  The strictly row- and
column-increasing ones are `TauCeti.StandardYoungTableau`, whose `toTableau` field is a `μ`-tableau
in the present sense; Mathlib's `SemistandardYoungTableau` is a different notion again, a filling
of `μ` by natural numbers that is weakly increasing along each row and strictly increasing down
each column (represented as a function `ℕ → ℕ → ℕ` vanishing outside `μ`), with no bijectivity
requirement.  The three notions are kept distinct.

## References

* [W. Fulton, *Young Tableaux*][fulton1997], Section 7.1.
-/


namespace TauCeti

/-- A `μ`-tableau: a bijective filling of the cells of the Young diagram `μ` by the labels
`Fin μ.card`. -/
abbrev YoungTableau (μ : YoungDiagram) : Type := ↥μ.cells ≃ Fin μ.card

namespace YoungTableau

variable {μ : YoungDiagram}

/-- The row of the cell of `μ` carrying the label `k` in the tableau `t`. -/
def rowIndex (t : YoungTableau μ) (k : Fin μ.card) : ℕ := (t.symm k : ℕ × ℕ).1

/-- The column of the cell of `μ` carrying the label `k` in the tableau `t`. -/
def colIndex (t : YoungTableau μ) (k : Fin μ.card) : ℕ := (t.symm k : ℕ × ℕ).2

/-- The row of a label is the first coordinate of the cell carrying it.  This is not a `simp`
lemma: `rowIndex` is the normal form, and `rowIndex_apply` computes it on a label presented as
the value of `t`. -/
theorem rowIndex_def (t : YoungTableau μ) (k : Fin μ.card) :
    rowIndex t k = (t.symm k : ℕ × ℕ).1 := by
  rw [rowIndex]

/-- The column of a label is the second coordinate of the cell carrying it.  As for
`rowIndex_def`, this is not a `simp` lemma. -/
theorem colIndex_def (t : YoungTableau μ) (k : Fin μ.card) :
    colIndex t k = (t.symm k : ℕ × ℕ).2 := by
  rw [colIndex]

@[simp]
theorem rowIndex_apply (t : YoungTableau μ) (c : ↥μ.cells) :
    rowIndex t (t c) = (c : ℕ × ℕ).1 := by
  rw [rowIndex_def, Equiv.symm_apply_apply]

@[simp]
theorem colIndex_apply (t : YoungTableau μ) (c : ↥μ.cells) :
    colIndex t (t c) = (c : ℕ × ℕ).2 := by
  rw [colIndex_def, Equiv.symm_apply_apply]

/-- The content of the cell of `μ` carrying the label `k` in the tableau `t`: its column minus
its row, `YoungDiagram.cellContent`. -/
def labelContent (t : YoungTableau μ) (k : Fin μ.card) : ℤ :=
  YoungDiagram.cellContent (t.symm k)

/-- The content of a label is the content of the cell carrying it.  As for `rowIndex_def`, this
is not a `simp` lemma. -/
theorem labelContent_def (t : YoungTableau μ) (k : Fin μ.card) :
    labelContent t k = YoungDiagram.cellContent (t.symm k) := by
  rw [labelContent]

/-- The content of a label is its column minus its row. -/
theorem labelContent_eq_colIndex_sub_rowIndex (t : YoungTableau μ) (k : Fin μ.card) :
    labelContent t k = colIndex t k - rowIndex t k := by
  rw [labelContent_def, YoungDiagram.cellContent_def, colIndex_def, rowIndex_def]

@[simp]
theorem labelContent_apply (t : YoungTableau μ) (c : ↥μ.cells) :
    labelContent t (t c) = YoungDiagram.cellContent c := by
  rw [labelContent_def, Equiv.symm_apply_apply]

/-- A cell of a Young diagram is determined by its row together with its column, so a label of a
tableau is determined by its row and its column. -/
theorem rowIndex_colIndex_injective (t : YoungTableau μ) :
    Function.Injective fun k => (rowIndex t k, colIndex t k) := by
  intro k l h
  simp only [rowIndex_def, colIndex_def, Prod.mk.injEq] at h
  exact t.symm.injective (Subtype.ext (Prod.ext h.1 h.2))

/-- The labels lying in row `i` of a `μ`-tableau are the cells of the `i`-th row of `μ`. -/
def rowFiberEquiv (t : YoungTableau μ) (i : ℕ) :
    {k : Fin μ.card // rowIndex t k = i} ≃ ↥(μ.row i) :=
  -- the two predicates are given explicitly: inferring them from `Iff.rfl` would state the source
  -- subtype through the unfolding of `rowIndex` rather than through `rowIndex` itself
  (Equiv.subtypeEquiv (p := fun k => rowIndex t k = i) (q := fun c : ↥μ.cells => (↑c : ℕ × ℕ).1 = i)
      t.symm fun _ => Iff.rfl).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ μ.cells) fun c => c.1 = i).trans <|
      Equiv.subtypeEquivRight fun _ => by
        rw [YoungDiagram.mem_row_iff, YoungDiagram.mem_cells]

/-- The labels lying in column `j` of a `μ`-tableau are the cells of the `j`-th column of `μ`. -/
def colFiberEquiv (t : YoungTableau μ) (j : ℕ) :
    {k : Fin μ.card // colIndex t k = j} ≃ ↥(μ.col j) :=
  -- as for `rowFiberEquiv`, the two predicates are given explicitly
  (Equiv.subtypeEquiv (p := fun k => colIndex t k = j) (q := fun c : ↥μ.cells => (↑c : ℕ × ℕ).2 = j)
      t.symm fun _ => Iff.rfl).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ μ.cells) fun c => c.2 = j).trans <|
      Equiv.subtypeEquivRight fun _ => by
        rw [YoungDiagram.mem_col_iff, YoungDiagram.mem_cells]

-- This and `colFiberEquiv_apply_coe` are the defining equations of the two fiber equivalences: in
-- each chain only the leading `Equiv.subtypeEquiv` moves the underlying cell, by applying `t.symm`,
-- while `Equiv.subtypeSubtypeEquivSubtypeInter` and `Equiv.subtypeEquivRight` change only the
-- predicate, so the two sides differ by subtype coercions alone and hold by `rfl`.  The definitions
-- are deliberately not `@[expose]`d, so the pre-bump `simp [rowFiberEquiv]` has nothing to unfold;
-- the parentheses in `(rfl)` keep the definitional step inside this module, leaving these lemmas
-- and the `_symm_apply_coe` pair below as the whole interface for importers.
@[simp]
theorem rowFiberEquiv_apply_coe (t : YoungTableau μ) (i : ℕ)
    (k : {k : Fin μ.card // rowIndex t k = i}) :
    (rowFiberEquiv t i k : ℕ × ℕ) = (t.symm k.val : ℕ × ℕ) := (rfl)

@[simp]
theorem colFiberEquiv_apply_coe (t : YoungTableau μ) (j : ℕ)
    (k : {k : Fin μ.card // colIndex t k = j}) :
    (colFiberEquiv t j k : ℕ × ℕ) = (t.symm k.val : ℕ × ℕ) := (rfl)

/-- The label attached to a cell of row `i` is the label of that cell in the tableau. -/
@[simp]
theorem rowFiberEquiv_symm_apply_coe (t : YoungTableau μ) (i : ℕ) (c : ↥(μ.row i)) :
    ((rowFiberEquiv t i).symm c : Fin μ.card) =
      t ⟨(c : ℕ × ℕ), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_row_iff.mp c.property).1⟩
          := by
  apply t.symm.injective
  rw [Equiv.symm_apply_apply]
  refine Subtype.ext ?_
  rw [← rowFiberEquiv_apply_coe, Equiv.apply_symm_apply]

/-- The label attached to a cell of column `j` is the label of that cell in the tableau. -/
@[simp]
theorem colFiberEquiv_symm_apply_coe (t : YoungTableau μ) (j : ℕ) (c : ↥(μ.col j)) :
    ((colFiberEquiv t j).symm c : Fin μ.card) =
      t ⟨(c : ℕ × ℕ), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_col_iff.mp c.property).1⟩
          := by
  apply t.symm.injective
  rw [Equiv.symm_apply_apply]
  refine Subtype.ext ?_
  rw [← colFiberEquiv_apply_coe, Equiv.apply_symm_apply]

/-! ## Cells and labels -/

/-- The row and the column of a label are the coordinates of a cell of `μ`. -/
theorem rowIndex_colIndex_mem (t : YoungTableau μ) (x : Fin μ.card) :
    (rowIndex t x, colIndex t x) ∈ μ := by
  rw [rowIndex_def, colIndex_def]
  simp

/-- A label lies in a column strictly to the left of the end of its row. -/
theorem colIndex_lt_rowLen (t : YoungTableau μ) (x : Fin μ.card) :
    colIndex t x < μ.rowLen (rowIndex t x) :=
  YoungDiagram.mem_iff_lt_rowLen.mp (rowIndex_colIndex_mem t x)

/-- **The row of a label is below the number of rows.** The label lies in its own column, which is
no longer than the zeroth one. -/
theorem rowIndex_lt_colLen_zero (t : YoungTableau μ) (x : Fin μ.card) :
    rowIndex t x < μ.colLen 0 :=
  (YoungDiagram.mem_iff_lt_colLen.mp (rowIndex_colIndex_mem t x)).trans_le
    (μ.colLen_anti 0 _ (Nat.zero_le _))

/-- Every cell of `μ` carries a label. -/
theorem exists_rowIndex_colIndex (t : YoungTableau μ) {i j : ℕ} (h : (i, j) ∈ μ) :
    ∃ x, rowIndex t x = i ∧ colIndex t x = j :=
  ⟨t ⟨(i, j), (YoungDiagram.mem_cells _).mpr h⟩, by simp, by simp⟩

/-- Row `i` of a `μ`-tableau carries `μ.rowLen i` labels. -/
theorem card_filter_rowIndex_eq (t : YoungTableau μ) (i : ℕ) :
    (Finset.univ.filter fun y => rowIndex t y = i).card = μ.rowLen i := by
  rw [← Fintype.card_subtype, Fintype.card_congr (rowFiberEquiv t i), Fintype.card_coe]
  exact (YoungDiagram.rowLen_eq_card μ).symm

/-- Column `j` of a `μ`-tableau carries `μ.colLen j` labels. -/
theorem card_filter_colIndex_eq (t : YoungTableau μ) (j : ℕ) :
    (Finset.univ.filter fun y => colIndex t y = j).card = μ.colLen j := by
  rw [← Fintype.card_subtype, Fintype.card_congr (colFiberEquiv t j), Fintype.card_coe]
  exact (YoungDiagram.colLen_eq_card μ).symm

/-- A filling with fewer values than the length of column `j` repeats a value on that column:
two distinct labels of the column have the same image. -/
theorem exists_ne_and_apply_eq_of_lt_colLen (t : YoungTableau μ) {α : Type*} [Fintype α]
    {j : ℕ} (hn : Fintype.card α < μ.colLen j) (p : Fin μ.card → α) :
    ∃ a b : Fin μ.card, colIndex t a = j ∧ colIndex t b = j ∧ a ≠ b ∧ p a = p b := by
  classical
  have hcard : Fintype.card {ℓ : Fin μ.card // colIndex t ℓ = j} = μ.colLen j := by
    rw [Fintype.card_subtype]
    exact card_filter_colIndex_eq t j
  obtain ⟨a, b, hab, hpab⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun ℓ : {ℓ : Fin μ.card // colIndex t ℓ = j} => p ℓ)
      (by rw [hcard]; exact hn)
  exact ⟨a, b, a.property, b.property, fun h => hab (Subtype.ext h), hpab⟩

/-- The labels of a tableau lying in one of its first `k` rows are as many as the cells of the
shape in its first `k` rows. -/
theorem card_filter_rowIndex_lt (t : YoungTableau μ) (k : ℕ) :
    (Finset.univ.filter fun x => rowIndex t x < k).card = (μ.rowLens.take k).sum := by
  classical
  rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst]
  refine Finset.card_bij (fun x _ => ((t.symm x : ↥μ.cells) : ℕ × ℕ)) (fun x hx => ?_)
    (fun x _ y _ h => t.symm.injective (Subtype.ext h)) fun c hc => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowIndex_def] at hx
    exact Finset.mem_filter.mpr ⟨(t.symm x).property, hx⟩
  · rw [Finset.mem_filter] at hc
    refine ⟨t ⟨c, hc.1⟩, ?_, ?_⟩
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, rowIndex_apply] using hc.2
    · rw [Equiv.symm_apply_apply]

/-! ## The counting lemma -/

/-- **Row `i` meets the first `k` columns in exactly `min (μ.rowLen i) k` labels.** -/
theorem card_filter_colIndex_lt_and_rowIndex_eq (t : YoungTableau μ) (i k : ℕ) :
    (Finset.univ.filter fun y => colIndex t y < k ∧ rowIndex t y = i).card
      = min (μ.rowLen i) k := by
  have hinj : Set.InjOn (colIndex t)
      ↑(Finset.univ.filter fun y => colIndex t y < k ∧ rowIndex t y = i) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact rowIndex_colIndex_injective t (Prod.ext (ha.2.trans hb.2.symm) hab)
  have himg : (Finset.univ.filter fun y => colIndex t y < k ∧ rowIndex t y = i).image
      (colIndex t) = (Finset.range (μ.rowLen i)).filter fun j => j < k := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨hy2 ▸ colIndex_lt_rowLen t y, hy1⟩
    · rintro ⟨hj1, hj2⟩
      obtain ⟨y, hy1, hy2⟩ :=
        exists_rowIndex_colIndex t (YoungDiagram.mem_iff_lt_rowLen.mpr hj1)
      exact ⟨y, ⟨hy2 ▸ hj2, hy1⟩, hy2⟩
  have hrange : ((Finset.range (μ.rowLen i)).filter fun j => j < k)
      = Finset.range (min (μ.rowLen i) k) := by
    ext j
    simp
  rw [← Finset.card_image_of_injOn hinj, himg, hrange, Finset.card_range]

/-- **Row `i` meets the first `k` columns of the `u`-image in at most `min (μ.rowLen i) k`
labels**, when the row of a label together with the column of its `u`-image determines the label.
Only injectivity of that pairing is used, so `u` need not be a permutation. -/
private theorem card_filter_colIndex_comp_lt_and_rowIndex_eq_le (t : YoungTableau μ)
    {u : Fin μ.card → Fin μ.card}
    (hu : Function.Injective fun x => (rowIndex t x, colIndex t (u x))) (i k : ℕ) :
    (Finset.univ.filter fun y => colIndex t (u y) < k ∧ rowIndex t y = i).card
      ≤ min (μ.rowLen i) k := by
  refine le_min ?_ ?_
  · rw [← card_filter_rowIndex_eq t i]
    refine Finset.card_le_card fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.2
  · have hinj : Set.InjOn (fun y => colIndex t (u y))
        ↑(Finset.univ.filter fun y => colIndex t (u y) < k ∧ rowIndex t y = i) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hu (Prod.ext (ha.2.trans hb.2.symm) hab)
    calc (Finset.univ.filter fun y => colIndex t (u y) < k ∧ rowIndex t y = i).card
        = ((Finset.univ.filter fun y => colIndex t (u y) < k ∧ rowIndex t y = i).image
            fun y => colIndex t (u y)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range k).card := by
            refine Finset.card_le_card fun j hj => ?_
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            obtain ⟨y, ⟨hy1, _⟩, rfl⟩ := hj
            exact Finset.mem_range.mpr hy1
      _ = k := Finset.card_range k

/-- **Summed over the rows, the labels whose `u`-image lies in the first `k` columns number
`∑ᵢ min (μ.rowLen i) k`.** No injectivity hypothesis is needed. -/
private theorem sum_card_filter_colIndex_comp_lt_and_rowIndex_eq (t : YoungTableau μ)
    (u : Equiv.Perm (Fin μ.card)) (k : ℕ) :
    ∑ i ∈ Finset.image (rowIndex t) Finset.univ,
        (Finset.univ.filter fun y => colIndex t (u y) < k ∧ rowIndex t y = i).card
      = ∑ i ∈ Finset.image (rowIndex t) Finset.univ, min (μ.rowLen i) k := by
  have hmemS : ∀ y : Fin μ.card, rowIndex t y ∈ Finset.image (rowIndex t) Finset.univ :=
    fun y => Finset.mem_image_of_mem _ (Finset.mem_univ y)
  have h1 : (Finset.univ.filter fun y => colIndex t (u y) < k).card
      = ∑ i ∈ Finset.image (rowIndex t) Finset.univ,
          (Finset.univ.filter fun y => colIndex t (u y) < k ∧ rowIndex t y = i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := rowIndex t)
      (t := Finset.image (rowIndex t) Finset.univ) fun y _ => hmemS y]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.filter_filter]
  have h2 : (Finset.univ.filter fun y => colIndex t y < k).card
      = ∑ i ∈ Finset.image (rowIndex t) Finset.univ,
          (Finset.univ.filter fun y => colIndex t y < k ∧ rowIndex t y = i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := rowIndex t)
      (t := Finset.image (rowIndex t) Finset.univ) fun y _ => hmemS y]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.filter_filter]
  have h3 : (Finset.univ.filter fun y => colIndex t (u y) < k).card
      = (Finset.univ.filter fun y => colIndex t y < k).card :=
    Finset.card_equiv u fun i => by simp
  rw [← h1, h3, h2]
  exact Finset.sum_congr rfl fun i _ => card_filter_colIndex_lt_and_rowIndex_eq t i k

/-- **The counting lemma for rows and columns along a permutation.**  If the row of a label
together with the column of its `u`-image determine the label, then that pair is again a cell of
`μ`.

Both halves of the count are over the rows of `μ`: the labels whose `u`-image lies in one of the
first `k` columns number `∑ᵢ min (μ.rowLen i) k`, while row `i` can contribute at most
`min (μ.rowLen i) k` of them.  Upper bounds that add up to the total are equalities, and the case
`k = μ.rowLen i` of the resulting equality is the statement. -/
theorem colIndex_lt_rowLen_of_injective (t : YoungTableau μ) (u : Equiv.Perm (Fin μ.card))
    (hu : Function.Injective fun x => (rowIndex t x, colIndex t (u x))) (x : Fin μ.card) :
    colIndex t (u x) < μ.rowLen (rowIndex t x) := by
  have hmemS : ∀ y : Fin μ.card, rowIndex t y ∈ Finset.image (rowIndex t) Finset.univ :=
    fun y => Finset.mem_image_of_mem _ (Finset.mem_univ y)
  -- The row-wise upper bounds add up to the total, so each is an equality.
  have hi := (Finset.sum_eq_sum_iff_of_le fun i _ =>
      card_filter_colIndex_comp_lt_and_rowIndex_eq_le t hu i (μ.rowLen (rowIndex t x))).mp
    (sum_card_filter_colIndex_comp_lt_and_rowIndex_eq t u (μ.rowLen (rowIndex t x)))
    (rowIndex t x) (hmemS x)
  rw [min_self] at hi
  -- a subset of the row with the same cardinality is the whole row
  have hsub : (Finset.univ.filter fun y =>
        colIndex t (u y) < μ.rowLen (rowIndex t x) ∧ rowIndex t y = rowIndex t x)
      ⊆ Finset.univ.filter fun y => rowIndex t y = rowIndex t x := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.2
  have hEq := Finset.eq_of_subset_of_card_le hsub
    (le_of_eq (by rw [card_filter_rowIndex_eq t (rowIndex t x), hi]))
  have hx : x ∈ Finset.univ.filter fun y =>
      colIndex t (u y) < μ.rowLen (rowIndex t x) ∧ rowIndex t y = rowIndex t x := by
    rw [hEq]
    simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hx.1

/-! ## Fillings injective on columns

A filling `p : Fin μ.card → ℕ` of the labels of a `μ`-tableau is *injective on columns* when the
value `p x` together with the column of `x` determines `x`.  The counting lemma
`TauCeti.YoungTableau.card_filter_lt_le_card_filter_rowIndex_lt` is that such a filling takes
small values no more often than the row index does: for every `m`, at most as many labels satisfy
`p x < m` as satisfy `rowIndex t x < m`.  The row index is itself injective on columns
(`TauCeti.YoungTableau.rowIndex_colIndex_injective`), so the bound is sharp.

Reading the labels as the cells carrying them, the filling plays the role of a row function and
the tableau that of an injection into the cells, so the lemma is the counting core
`YoungDiagram.card_filter_le_sum_take_rowLens` with the right-hand side counted back by
`TauCeti.YoungTableau.card_filter_rowIndex_lt`.
-/

/-- **A filling injective on columns takes small values no more often than the row index does.**
For every `m`, at most as many labels of a `μ`-tableau satisfy `p x < m` as lie in one of the
first `m` rows.

As `m` varies, this gives the dominance bound on the content of such a filling: the content is
dominated by the sequence of row lengths of `μ`, which is the content of the row index itself. -/
theorem card_filter_lt_le_card_filter_rowIndex_lt (t : YoungTableau μ) {p : Fin μ.card → ℕ}
    (hp : Function.Injective fun x => (p x, colIndex t x)) (m : ℕ) :
    (Finset.univ.filter fun x => p x < m).card ≤
      (Finset.univ.filter fun x => rowIndex t x < m).card := by
  rw [card_filter_rowIndex_lt]
  refine YoungDiagram.card_filter_le_sum_take_rowLens μ p
    (fun x => ((t.symm x : ↥μ.cells) : ℕ × ℕ)) (fun x => (t.symm x).property)
    (fun x y hxy => t.symm.injective (Subtype.ext hxy)) (fun x y hv hc => ?_) m
  exact hp (Prod.ext hv (by simpa only [colIndex_def] using hc))

/-! ## The row filling -/

variable {n : ℕ}

/-- **The row filling** of a `μ`-tableau whose shape has at most `n` rows: the row index of a
label, read as an element of `Fin n`.  It is injective on the columns of `t`
(`TauCeti.YoungTableau.rowIndex_colIndex_injective`), and the extreme case of the counting lemma
above: its content is the sequence of row lengths of `μ`. -/
def rowFilling (t : YoungTableau μ) (hn : μ.colLen 0 ≤ n) (x : Fin μ.card) : Fin n :=
  ⟨rowIndex t x, (rowIndex_lt_colLen_zero t x).trans_le hn⟩

@[simp]
theorem val_rowFilling (t : YoungTableau μ) (hn : μ.colLen 0 ≤ n) (x : Fin μ.card) :
    (rowFilling t hn x : ℕ) = rowIndex t x :=
  (rfl)

@[simp]
theorem rowFilling_eq_iff (t : YoungTableau μ) (hn : μ.colLen 0 ≤ n) (x : Fin μ.card)
    (j : Fin n) : rowFilling t hn x = j ↔ rowIndex t x = (j : ℕ) := by
  rw [Fin.ext_iff, val_rowFilling]

/-! ## Relabeling -/

/-- The tableau `t` with its labels permuted by `σ`: the cell that `t` labels `k` is labelled
`σ k` by `relabel σ t`.

Relabeling is the left action of `Equiv.Perm (Fin μ.card)` on `YoungTableau μ` recorded by
`relabel_one` and `relabel_relabel`, and it is transitive by `exists_relabel_eq`.  It is not
registered as a `MulAction` instance because `YoungTableau μ` is an abbreviation for a type of
equivalences, so such an instance would fire on equivalences at large, far outside the tableaux
it is meant for. -/
def relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) : YoungTableau μ :=
  t.trans σ

@[simp]
theorem relabel_apply (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) (c : ↥μ.cells) :
    relabel σ t c = σ (t c) :=
  (rfl)

@[simp]
theorem relabel_symm_apply (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) (k : Fin μ.card) :
    (relabel σ t).symm k = t.symm (σ⁻¹ k) := by
  rw [relabel, Equiv.symm_trans_apply, Equiv.Perm.inv_def]

/-- Relabeling by `σ` moves the label `k` to the row that `t` gives to `σ⁻¹ k`. -/
@[simp]
theorem rowIndex_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) (k : Fin μ.card) :
    rowIndex (relabel σ t) k = rowIndex t (σ⁻¹ k) := by
  rw [rowIndex_def, rowIndex_def, relabel_symm_apply]

/-- Relabeling by `σ` moves the label `k` to the column that `t` gives to `σ⁻¹ k`. -/
@[simp]
theorem colIndex_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) (k : Fin μ.card) :
    colIndex (relabel σ t) k = colIndex t (σ⁻¹ k) := by
  rw [colIndex_def, colIndex_def, relabel_symm_apply]

/-- Relabeling by `σ` moves the content of the label `σ⁻¹ k` to the label `k`. -/
@[simp]
theorem labelContent_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ)
    (k : Fin μ.card) :
    labelContent (relabel σ t) k = labelContent t (σ⁻¹ k) := by
  rw [labelContent_def, labelContent_def, relabel_symm_apply]

@[simp]
theorem relabel_one (t : YoungTableau μ) : relabel 1 t = t := by
  rw [relabel, Equiv.Perm.one_def, Equiv.trans_refl]

@[simp]
theorem relabel_relabel (σ τ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    relabel σ (relabel τ t) = relabel (σ * τ) t := by
  rw [relabel, relabel, relabel, Equiv.trans_assoc, Equiv.Perm.mul_def]

/-- The permutation of the labels carrying the tableau `t` to the tableau `t'` of the same
shape. -/
def relabelPerm (t t' : YoungTableau μ) : Equiv.Perm (Fin μ.card) :=
  t.symm.trans t'

/-- The permutation carrying `t` to `t'` sends the label `k` to the label that `t'` gives to the
cell that `t` labels `k`. -/
@[simp]
theorem relabelPerm_apply (t t' : YoungTableau μ) (k : Fin μ.card) :
    relabelPerm t t' k = t' (t.symm k) := by
  rw [relabelPerm, Equiv.trans_apply]

@[simp]
theorem relabel_relabelPerm (t t' : YoungTableau μ) : relabel (relabelPerm t t') t = t' := by
  rw [relabel, relabelPerm, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

/-- Reversing the direction of a tableau relabeling inverts the relabeling permutation. -/
@[simp]
theorem relabelPerm_inv (t t' : YoungTableau μ) : (relabelPerm t t')⁻¹ = relabelPerm t' t := by
  symm
  apply eq_inv_of_mul_eq_one_left
  refine Equiv.ext fun k => ?_
  simp only [Equiv.Perm.mul_apply, relabelPerm_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply, Equiv.Perm.one_apply]

/-- Any two tableaux of the same shape differ by a relabeling. -/
theorem exists_relabel_eq (t t' : YoungTableau μ) : ∃ σ, relabel σ t = t' :=
  ⟨relabelPerm t t', relabel_relabelPerm t t'⟩

/-! ## Transposition -/

/-- The **transpose** of a `μ`-tableau: the `μᵗ`-tableau giving the cell `(j, i)` the label
that `t` gives to the cell `(i, j)`, read in `Fin μᵗ.card` through
`YoungDiagram.card_transpose`.  Rows and columns are exchanged: the label `k` lies in row `i` of
`transpose t` exactly when it lies in column `i` of `t` (`rowIndex_transpose`,
`colIndex_transpose`). -/
def transpose (t : YoungTableau μ) : YoungTableau μ.transpose :=
  μ.transposeCellsEquiv.trans (t.trans (finCongr (YoungDiagram.card_transpose μ).symm))

@[simp]
theorem transpose_apply (t : YoungTableau μ) (c : ↥μ.transpose.cells) :
    transpose t c = Fin.cast (YoungDiagram.card_transpose μ).symm (t (μ.transposeCellsEquiv c)) :=
  (rfl)

@[simp]
theorem transpose_symm_apply (t : YoungTableau μ) (k : Fin μ.transpose.card) :
    (transpose t).symm k =
      μ.transposeCellsEquiv.symm (t.symm (Fin.cast (YoungDiagram.card_transpose μ) k)) :=
  (rfl)

/-- The row of a label in the transposed tableau is its column in the original one. -/
@[simp]
theorem rowIndex_transpose (t : YoungTableau μ) (k : Fin μ.transpose.card) :
    rowIndex (transpose t) k = colIndex t (Fin.cast (YoungDiagram.card_transpose μ) k) := by
  rw [rowIndex_def, colIndex_def, transpose_symm_apply,
    YoungDiagram.transposeCellsEquiv_symm_apply, Prod.fst_swap]

/-- The column of a label in the transposed tableau is its row in the original one. -/
@[simp]
theorem colIndex_transpose (t : YoungTableau μ) (k : Fin μ.transpose.card) :
    colIndex (transpose t) k = rowIndex t (Fin.cast (YoungDiagram.card_transpose μ) k) := by
  rw [rowIndex_def, colIndex_def, transpose_symm_apply,
    YoungDiagram.transposeCellsEquiv_symm_apply, Prod.snd_swap]

/-- Transposing a tableau negates the content of each label. -/
@[simp]
theorem labelContent_transpose (t : YoungTableau μ) (k : Fin μ.transpose.card) :
    labelContent (transpose t) k =
      -labelContent t (Fin.cast (YoungDiagram.card_transpose μ) k) := by
  rw [labelContent_def, labelContent_def, transpose_symm_apply,
    YoungDiagram.transposeCellsEquiv_symm_apply, YoungDiagram.cellContent_swap]

/-- Transposing a tableau twice gives back its labels: the cell `c` of `μᵗᵗ = μ` carries the
label that `t` gives it. -/
theorem transpose_transpose_apply_val (t : YoungTableau μ) (c : ↥μ.transpose.transpose.cells) :
    (transpose (transpose t) c : ℕ) = t ⟨c, by simpa using c.property⟩ := by
  simp only [transpose_apply, YoungDiagram.transposeCellsEquiv_apply, Prod.swap_swap,
    Fin.val_cast]

/-- Distinct tableaux have distinct transposes. -/
theorem transpose_injective : Function.Injective (transpose (μ := μ)) := fun t t' h =>
  Equiv.ext fun c => by
    simpa using congr($h (μ.transposeCellsEquiv.symm c))

/-- Transposition commutes with relabeling, the permutation of the labels being read in
`Fin μᵗ.card`. -/
theorem transpose_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    transpose (relabel σ t) =
      relabel ((finCongr (YoungDiagram.card_transpose μ).symm).permCongr σ) (transpose t) :=
  Equiv.ext fun c => by simp

/-- Every Young diagram carries a tableau: enumerating its cells is one.

This is a theorem rather than a `Nonempty` instance because `YoungTableau μ` is an abbreviation
for a type of equivalences, so an instance would fire on equivalences at large. -/
theorem nonempty (μ : YoungDiagram) : Nonempty (YoungTableau μ) :=
  ⟨μ.cells.equivFin⟩

end YoungTableau

end TauCeti
end

-- ===== TauCeti.Combinatorics.Young.StandardTableau.Basic =====
section


/-!
# Standard Young tableaux

A standard Young tableau of shape `μ` is a bijective labeling of the cells of `μ` by
`Fin μ.card` that increases strictly from left to right and from top to bottom. This file
defines standard Young tableaux, their finite cardinality `standardCount`, and transposition. Its
underlying labeling is the existing `YoungTableau μ` type, so the general tableau API applies
without converting between parallel representations.

The labels are the elements of `Fin μ.card`, so they start at zero rather than at one as in the
classical convention.

## References

* [W. Fulton, *Young Tableaux*][fulton1997], Section 1.1.
* Mathlib's `Mathlib.Combinatorics.Young.YoungDiagram`, for Young diagrams and their
  transposition.
-/


namespace TauCeti

/-- A standard Young tableau of shape `μ` is a bijective labeling of its cells by
`Fin μ.card`, strictly increasing along rows and columns. -/
structure StandardYoungTableau (μ : YoungDiagram) where
  /-- The underlying Young tableau. -/
  toTableau : YoungTableau μ
  /-- Labels increase strictly from left to right. -/
  row_strict' : ∀ {i j₁ j₂ : ℕ} (h : j₁ < j₂) (hcell : (i, j₂) ∈ μ),
    toTableau ⟨(i, j₁), μ.up_left_mem (by rfl) h.le hcell⟩ < toTableau ⟨(i, j₂), hcell⟩
  /-- Labels increase strictly from top to bottom. -/
  col_strict' : ∀ {i₁ i₂ j : ℕ} (h : i₁ < i₂) (hcell : (i₂, j) ∈ μ),
    toTableau ⟨(i₁, j), μ.up_left_mem h.le (by rfl) hcell⟩ < toTableau ⟨(i₂, j), hcell⟩

namespace StandardYoungTableau

instance instFunLike {μ : YoungDiagram} :
    FunLike (StandardYoungTableau μ) ↥μ.cells (Fin μ.card) where
  coe T := T.toTableau
  coe_injective T U h := by
    cases T with
    | mk e _ _ =>
      cases U with
      | mk e' _ _ =>
        congr
        exact Equiv.ext fun c => congrFun h c

/-- The underlying function of a standard Young tableau is its underlying tableau. -/
@[simp]
theorem coe_toTableau {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    ⇑T.toTableau = T :=
  rfl

/-- Evaluating the underlying tableau agrees with evaluating the standard tableau. -/
@[simp]
theorem toTableau_apply {μ : YoungDiagram} (T : StandardYoungTableau μ) (c : ↥μ.cells) :
    T.toTableau c = T c :=
  rfl

/-- Two standard Young tableaux are equal when all of their entries agree. -/

theorem ext {μ : YoungDiagram} {T U : StandardYoungTableau μ} (h : ∀ c, T c = U c) : T = U :=
  DFunLike.ext T U h

/-- A standard Young tableau is determined by its underlying tableau. -/
theorem toTableau_injective {μ : YoungDiagram} :
    Function.Injective (toTableau : StandardYoungTableau μ → YoungTableau μ) :=
  fun T U h => ext fun c => by rw [← toTableau_apply, h, toTableau_apply]

/-- The entries of a standard Young tableau form a bijection. -/
theorem bijective {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    Function.Bijective T :=
  T.toTableau.bijective

/-- The entries of a standard Young tableau are injective. -/
theorem injective {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    Function.Injective T :=
  T.toTableau.injective

/-- Every label occurs in a standard Young tableau. -/
theorem surjective {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    Function.Surjective T :=
  T.toTableau.surjective

/-- Entries of a standard Young tableau increase strictly from left to right. -/
theorem row_strict {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {i j₁ j₂ : ℕ} (h : j₁ < j₂) (hcell : (i, j₂) ∈ μ) :
    T ⟨(i, j₁), μ.up_left_mem (by rfl) h.le hcell⟩ < T ⟨(i, j₂), hcell⟩ :=
  T.row_strict' h hcell

/-- Entries of a standard Young tableau increase strictly from top to bottom. -/
theorem col_strict {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {i₁ i₂ j : ℕ} (h : i₁ < i₂) (hcell : (i₂, j) ∈ μ) :
    T ⟨(i₁, j), μ.up_left_mem h.le (by rfl) hcell⟩ < T ⟨(i₂, j), hcell⟩ :=
  T.col_strict' h hcell

/-- Transpose a standard Young tableau by swapping its rows and columns while preserving its
labels: its underlying tableau is `YoungTableau.transpose`. -/
def transpose {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    StandardYoungTableau μ.transpose where
  toTableau := YoungTableau.transpose T.toTableau
  row_strict' h hcell := by
    simpa only [YoungTableau.transpose_apply, YoungDiagram.transposeCellsEquiv_apply, Prod.swap,
      Fin.cast_lt_cast, toTableau_apply] using
      T.col_strict h (YoungDiagram.mem_transpose.mp hcell)
  col_strict' h hcell := by
    simpa only [YoungTableau.transpose_apply, YoungDiagram.transposeCellsEquiv_apply, Prod.swap,
      Fin.cast_lt_cast, toTableau_apply] using
      T.row_strict h (YoungDiagram.mem_transpose.mp hcell)

/-- The underlying tableau of the transpose of a standard Young tableau is the transpose of its
underlying tableau. -/
@[simp]
theorem transpose_toTableau {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.transpose.toTableau = YoungTableau.transpose T.toTableau :=
  (rfl)

/-- Transposition preserves the numeric label of each cell. -/
@[simp]
theorem transpose_apply_val {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (c : ↥μ.transpose.cells) : (T.transpose c).val =
      (T ⟨c.val.swap, YoungDiagram.mem_transpose.mp c.property⟩).val :=
  calc
    (T.transpose c).val = (T.transpose.toTableau c).val :=
      congrArg Fin.val (toTableau_apply T.transpose c).symm
    _ = (T ⟨c.val.swap, YoungDiagram.mem_transpose.mp c.property⟩).val := by
      simp only [transpose, YoungTableau.transpose_apply, YoungDiagram.transposeCellsEquiv_apply,
        Fin.val_cast, toTableau_apply]

private def untranspose {μ : YoungDiagram} (T : StandardYoungTableau μ.transpose) :
    StandardYoungTableau μ where
  toTableau :=
    μ.transposeCellsEquiv.symm.trans
      (T.toTableau.trans (finCongr (YoungDiagram.card_transpose μ)))
  row_strict' h hcell := by
    simpa only [Equiv.trans_apply, YoungDiagram.transposeCellsEquiv_symm_apply, Prod.swap,
      finCongr_apply, Fin.cast_lt_cast, toTableau_apply] using
      T.col_strict h (YoungDiagram.mem_transpose.mpr hcell)
  col_strict' h hcell := by
    simpa only [Equiv.trans_apply, YoungDiagram.transposeCellsEquiv_symm_apply, Prod.swap,
      finCongr_apply, Fin.cast_lt_cast, toTableau_apply] using
      T.row_strict h (YoungDiagram.mem_transpose.mpr hcell)

private theorem untranspose_apply_val {μ : YoungDiagram}
    (T : StandardYoungTableau μ.transpose) (c : ↥μ.cells) : (untranspose T c).val =
      (T ⟨c.val.swap, YoungDiagram.mem_transpose.mpr c.property⟩).val :=
  calc
    (untranspose T c).val = ((untranspose T).toTableau c).val :=
      congrArg Fin.val (toTableau_apply (untranspose T) c).symm
    _ = (T ⟨c.val.swap, YoungDiagram.mem_transpose.mpr c.property⟩).val := by
      simp only [untranspose, Equiv.trans_apply, YoungDiagram.transposeCellsEquiv_symm_apply,
        finCongr_apply, Fin.val_cast, toTableau_apply]

/-- Transposition is an equivalence between standard Young tableaux of conjugate shapes. -/
def transposeEquiv (μ : YoungDiagram) :
    StandardYoungTableau μ ≃ StandardYoungTableau μ.transpose where
  toFun := transpose
  invFun := untranspose
  left_inv T := by
    apply DFunLike.ext
    intro c
    apply Fin.ext
    simp only [untranspose_apply_val, transpose_apply_val, Prod.swap_swap]
  right_inv T := by
    apply DFunLike.ext
    intro c
    apply Fin.ext
    simp only [transpose_apply_val, untranspose_apply_val, Prod.swap_swap]

/-- The forward map of `transposeEquiv` is tableau transposition. -/
@[simp]
theorem transposeEquiv_apply {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    transposeEquiv μ T = T.transpose :=
  by simp [transposeEquiv]

/-- The inverse transpose equivalence swaps cells while preserving their numeric labels. -/
@[simp]
theorem transposeEquiv_symm_apply_val {μ : YoungDiagram}
    (T : StandardYoungTableau μ.transpose) (c : ↥μ.cells) : (((transposeEquiv μ).symm T) c).val =
      (T ⟨c.val.swap, YoungDiagram.mem_transpose.mpr c.property⟩).val :=
  untranspose_apply_val T c

/-- Standard Young tableaux of a fixed shape form a finite type. -/
noncomputable instance instFintype (μ : YoungDiagram) :
    Fintype (StandardYoungTableau μ) :=
  FunLike.fintype (StandardYoungTableau μ)

end StandardYoungTableau

/-- The number of standard Young tableaux of shape `μ`. -/
noncomputable def standardCount (μ : YoungDiagram) : ℕ :=
  Fintype.card (StandardYoungTableau μ)

/-- The number of standard Young tableaux is the cardinality of their finite type. -/
theorem standardCount_def (μ : YoungDiagram) :
    standardCount μ = Fintype.card (StandardYoungTableau μ) :=
  by simp only [standardCount]

/-- Transposing a Young diagram does not change its number of standard Young tableaux. -/
@[simp]
theorem standardCount_transpose (μ : YoungDiagram) :
    standardCount μ.transpose = standardCount μ :=
  Fintype.card_congr (StandardYoungTableau.transposeEquiv μ).symm

end TauCeti
end

-- ===== TauCeti.Combinatorics.Young.StandardTableau.Corner.Basic =====
section


/-!
# The corner recursion for standard Young tableaux

The largest label of a standard Young tableau of shape `μ` sits at a corner of `μ`
(`TauCeti.StandardYoungTableau.isCorner_maxCell`), and deleting that cell leaves a standard Young
tableau of the smaller shape.  This is a bijection, and summing it over the corners gives the
**corner recursion**

`standardCount μ = ∑ c ∈ corners μ, standardCount (erase μ c)`

for a nonempty diagram `μ` (`TauCeti.standardCount_eq_sum_corners`).  It is the recursion the
hook-length formula is proved by, and the one that makes `standardCount` computable from the shape
alone.

The bijection is stated fibrewise, as an equivalence between the tableaux whose largest label sits
at a *given* corner `c` and the tableaux of shape `erase μ c`, so that no type in this file depends
on a tableau and no transport along an equality of shapes is needed; that is why
`TauCeti.StandardYoungTableau.restrict` takes the corner and the equation naming it as parameters
rather than reading them off its argument.

## Main definitions

* `TauCeti.StandardYoungTableau.maxCell`: the cell carrying the largest label.
* `TauCeti.StandardYoungTableau.restrict`: delete the corner carrying the largest label.
* `TauCeti.StandardYoungTableau.extend`: the inverse, labelling a corner with the largest label.
* `TauCeti.StandardYoungTableau.cornerFiberEquiv`: the two as an equivalence.
* `TauCeti.StandardYoungTableau.sigmaCornerEquiv`: the decomposition of all the standard Young
  tableaux of a nonempty shape over the corners carrying their largest label.

## Main results

* `TauCeti.StandardYoungTableau.isCorner_maxCell`: the largest label of a standard Young tableau
  sits at a corner.
* `TauCeti.standardCount_eq_sum_corners`: the corner recursion.

## References

* [W. Fulton, *Young Tableaux*][fulton1997], Section 1.1.
* [B. E. Sagan, *The Symmetric Group*][sagan2001], Section 3.10, where the corner recursion opens
  the proof of the hook-length formula.
-/


namespace TauCeti

namespace StandardYoungTableau

variable {μ : YoungDiagram} {c : ℕ × ℕ}

/-! ### The cell carrying the largest label -/

/-- The cell of a standard Young tableau of a nonempty shape that carries the largest label,
`μ.card - 1`. -/
def maxCell (hμ : 0 < μ.card) (T : StandardYoungTableau μ) : ℕ × ℕ :=
  (T.toTableau.symm ⟨μ.card - 1, Nat.sub_lt hμ Nat.one_pos⟩ : ↥μ.cells)

theorem maxCell_mem (hμ : 0 < μ.card) (T : StandardYoungTableau μ) : maxCell hμ T ∈ μ :=
  (T.toTableau.symm ⟨μ.card - 1, Nat.sub_lt hμ Nat.one_pos⟩).property

/-- The label at `TauCeti.StandardYoungTableau.maxCell` is the largest one. -/
theorem apply_maxCell (hμ : 0 < μ.card) (T : StandardYoungTableau μ) :
    (T ⟨maxCell hμ T, maxCell_mem hμ T⟩).val + 1 = μ.card := by
  have h : T ⟨maxCell hμ T, maxCell_mem hμ T⟩ = ⟨μ.card - 1, Nat.sub_lt hμ Nat.one_pos⟩ :=
    T.toTableau.apply_symm_apply _
  have hval : (⟨μ.card - 1, Nat.sub_lt hμ Nat.one_pos⟩ : Fin μ.card).val = μ.card - 1 := rfl
  rw [h]
  omega

/-- **The largest label of a standard Young tableau sits at a corner.**  Neither the cell to its
right nor the cell below it can be in the diagram, since either would carry a strictly larger
label. -/
theorem isCorner_maxCell (hμ : 0 < μ.card) (T : StandardYoungTableau μ) :
    YoungDiagram.IsCorner μ (maxCell hμ T) := by
  have hmax := apply_maxCell hμ T
  refine (YoungDiagram.isCorner_def μ _).mpr ⟨maxCell_mem hμ T, fun hmem => ?_, fun hmem => ?_⟩
  · have hlt : (T ⟨maxCell hμ T, maxCell_mem hμ T⟩).val
        < (T ⟨((maxCell hμ T).1, (maxCell hμ T).2 + 1), hmem⟩).val :=
      T.row_strict (Nat.lt_succ_self _) hmem
    have := (T ⟨((maxCell hμ T).1, (maxCell hμ T).2 + 1), hmem⟩).isLt
    omega
  · have hlt : (T ⟨maxCell hμ T, maxCell_mem hμ T⟩).val
        < (T ⟨((maxCell hμ T).1 + 1, (maxCell hμ T).2), hmem⟩).val :=
      T.col_strict (Nat.lt_succ_self _) hmem
    have := (T ⟨((maxCell hμ T).1 + 1, (maxCell hμ T).2), hmem⟩).isLt
    omega

/-- A cell carries the largest label exactly when it is the cell
`TauCeti.StandardYoungTableau.maxCell`. -/
theorem maxCell_eq_iff (hμ : 0 < μ.card) (T : StandardYoungTableau μ) (hc : c ∈ μ) :
    maxCell hμ T = c ↔ (T ⟨c, hc⟩).val + 1 = μ.card := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h
    exact apply_maxCell hμ T
  · have hval : T ⟨c, hc⟩ = T ⟨maxCell hμ T, maxCell_mem hμ T⟩ :=
      Fin.ext (by have := apply_maxCell hμ T; omega)
    have hcm : c = maxCell hμ T := congrArg Subtype.val (T.injective hval)
    exact hcm.symm

/-! ### Deleting the corner carrying the largest label -/

private theorem restrict_lt (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau μ)
    (hT : (T ⟨c, hc.mem⟩).val + 1 = μ.card) (d : ↥(YoungDiagram.erase μ c).cells) :
    (T ⟨d.val, YoungDiagram.mem_of_mem_erase d.property⟩).val < (YoungDiagram.erase μ c).card := by
  have hd : d.val ∈ μ := YoungDiagram.mem_of_mem_erase d.property
  have hcard := hc.card_erase
  have hlt := (T ⟨d.val, hd⟩).isLt
  rcases Nat.lt_or_ge (T ⟨d.val, hd⟩).val (YoungDiagram.erase μ c).card with h | h
  · exact h
  · have hval : T ⟨d.val, hd⟩ = T ⟨c, hc.mem⟩ := Fin.ext (by omega)
    have hdc : d.val = c := congrArg Subtype.val (T.injective hval)
    exact absurd hdc (hc.mem_erase_iff.mp d.property).2

private def restrictFun (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau μ)
    (hT : (T ⟨c, hc.mem⟩).val + 1 = μ.card) :
    ↥(YoungDiagram.erase μ c).cells → Fin (YoungDiagram.erase μ c).card :=
  fun d => ⟨(T ⟨d.val, YoungDiagram.mem_of_mem_erase d.property⟩).val, restrict_lt hc T hT d⟩

private theorem restrictFun_bijective (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau μ) (hT : (T ⟨c, hc.mem⟩).val + 1 = μ.card) :
    Function.Bijective (restrictFun hc T hT) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun d e h => ?_, by simp⟩
  have hv : (T ⟨d.val, YoungDiagram.mem_of_mem_erase d.property⟩).val
      = (T ⟨e.val, YoungDiagram.mem_of_mem_erase e.property⟩).val := by
    have hval := congrArg Fin.val h
    exact hval
  refine Subtype.ext ?_
  simpa using T.injective (Fin.ext hv)

/-- **Deleting the corner carrying the largest label** from a standard Young tableau.  The corner
`c` and the fact that it carries the largest label are parameters rather than being read off `T`,
so that the shape of the result does not depend on `T`. -/
noncomputable def restrict (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau μ)
    (hT : (T ⟨c, hc.mem⟩).val + 1 = μ.card) :
    StandardYoungTableau (YoungDiagram.erase μ c) where
  toTableau := Equiv.ofBijective _ (restrictFun_bijective hc T hT)
  row_strict' h hcell := T.row_strict h (YoungDiagram.mem_of_mem_erase hcell)
  col_strict' h hcell := T.col_strict h (YoungDiagram.mem_of_mem_erase hcell)

@[simp]
theorem restrict_apply_val (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau μ)
    (hT : (T ⟨c, hc.mem⟩).val + 1 = μ.card) (d : ↥(YoungDiagram.erase μ c).cells) :
    (restrict hc T hT d).val = (T ⟨d.val, YoungDiagram.mem_of_mem_erase d.property⟩).val :=
  (rfl)

/-! ### Labelling a corner with the largest label -/

private theorem extend_lt (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) (d : ↥(YoungDiagram.erase μ c).cells) :
    (T d).val < μ.card := by
  have := (T d).isLt
  have := hc.card_erase
  omega

private def extendFun (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) : ↥μ.cells → Fin μ.card :=
  fun d =>
    if h : d.val = c then ⟨μ.card - 1, Nat.sub_lt hc.card_pos Nat.one_pos⟩
    else ⟨(T ⟨d.val, hc.mem_erase_iff.mpr ⟨d.property, h⟩⟩).val, extend_lt hc T _⟩

private theorem extendFun_apply_of_eq (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) (d : ↥μ.cells) (h : d.val = c) :
    (extendFun hc T d).val = μ.card - 1 := by
  simp only [extendFun, dif_pos h]

private theorem extendFun_apply_of_ne (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) (d : ↥μ.cells) (h : d.val ≠ c) :
    (extendFun hc T d).val = (T ⟨d.val, hc.mem_erase_iff.mpr ⟨d.property, h⟩⟩).val := by
  simp only [extendFun, dif_neg h]

private theorem extendFun_bijective (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) :
    Function.Bijective (extendFun hc T) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun d e h => ?_, by simp⟩
  have hval := congrArg Fin.val h
  have hcard := hc.card_erase
  by_cases hd : d.val = c <;> by_cases he : e.val = c
  · exact Subtype.ext (hd.trans he.symm)
  · rw [extendFun_apply_of_eq hc T d hd, extendFun_apply_of_ne hc T e he] at hval
    have := (T ⟨e.val, hc.mem_erase_iff.mpr ⟨e.property, he⟩⟩).isLt
    omega
  · rw [extendFun_apply_of_ne hc T d hd, extendFun_apply_of_eq hc T e he] at hval
    have := (T ⟨d.val, hc.mem_erase_iff.mpr ⟨d.property, hd⟩⟩).isLt
    omega
  · rw [extendFun_apply_of_ne hc T d hd, extendFun_apply_of_ne hc T e he] at hval
    have h' : T ⟨d.val, hc.mem_erase_iff.mpr ⟨d.property, hd⟩⟩
        = T ⟨e.val, hc.mem_erase_iff.mpr ⟨e.property, he⟩⟩ := Fin.ext hval
    refine Subtype.ext ?_
    simpa using T.injective h'

private theorem extendFun_row (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) {i j₁ j₂ : ℕ} (h : j₁ < j₂)
    (hcell : (i, j₂) ∈ μ) :
    (extendFun hc T ⟨(i, j₁), μ.up_left_mem le_rfl h.le hcell⟩).val
      < (extendFun hc T ⟨(i, j₂), hcell⟩).val := by
  have hcard := hc.card_erase
  by_cases h2 : ((i, j₂) : ℕ × ℕ) = c
  · have h1 : ((i, j₁) : ℕ × ℕ) ≠ c := by
      rw [← h2]
      exact fun hh => absurd (congrArg Prod.snd hh) (by omega)
    rw [extendFun_apply_of_eq hc T ⟨(i, j₂), hcell⟩ h2,
      extendFun_apply_of_ne hc T ⟨(i, j₁), μ.up_left_mem le_rfl h.le hcell⟩ h1]
    have := (T ⟨(i, j₁), hc.mem_erase_iff.mpr ⟨μ.up_left_mem le_rfl h.le hcell, h1⟩⟩).isLt
    omega
  · have h1 : ((i, j₁) : ℕ × ℕ) ≠ c := fun hh => hc.right_notMem (by
      rw [← hh]
      exact μ.up_left_mem le_rfl h hcell)
    rw [extendFun_apply_of_ne hc T ⟨(i, j₁), μ.up_left_mem le_rfl h.le hcell⟩ h1,
      extendFun_apply_of_ne hc T ⟨(i, j₂), hcell⟩ h2]
    exact T.row_strict h (hc.mem_erase_iff.mpr ⟨hcell, h2⟩)

private theorem extendFun_col (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) {i₁ i₂ j : ℕ} (h : i₁ < i₂)
    (hcell : (i₂, j) ∈ μ) :
    (extendFun hc T ⟨(i₁, j), μ.up_left_mem h.le le_rfl hcell⟩).val
      < (extendFun hc T ⟨(i₂, j), hcell⟩).val := by
  have hcard := hc.card_erase
  by_cases h2 : ((i₂, j) : ℕ × ℕ) = c
  · have h1 : ((i₁, j) : ℕ × ℕ) ≠ c := by
      rw [← h2]
      exact fun hh => absurd (congrArg Prod.fst hh) (by omega)
    rw [extendFun_apply_of_eq hc T ⟨(i₂, j), hcell⟩ h2,
      extendFun_apply_of_ne hc T ⟨(i₁, j), μ.up_left_mem h.le le_rfl hcell⟩ h1]
    have := (T ⟨(i₁, j), hc.mem_erase_iff.mpr ⟨μ.up_left_mem h.le le_rfl hcell, h1⟩⟩).isLt
    omega
  · have h1 : ((i₁, j) : ℕ × ℕ) ≠ c := fun hh => hc.below_notMem (by
      rw [← hh]
      exact μ.up_left_mem h le_rfl hcell)
    rw [extendFun_apply_of_ne hc T ⟨(i₁, j), μ.up_left_mem h.le le_rfl hcell⟩ h1,
      extendFun_apply_of_ne hc T ⟨(i₂, j), hcell⟩ h2]
    exact T.col_strict h (hc.mem_erase_iff.mpr ⟨hcell, h2⟩)

/-- **Restoring a deleted corner**: extend a standard Young tableau of shape `erase μ c` to one of
shape `μ` by giving the corner `c` the largest label. -/
noncomputable def extend (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) : StandardYoungTableau μ where
  toTableau := Equiv.ofBijective _ (extendFun_bijective hc T)
  row_strict' h hcell := extendFun_row hc T h hcell
  col_strict' h hcell := extendFun_col hc T h hcell

@[simp]
theorem extend_apply_val_of_eq (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) (d : ↥μ.cells) (h : d.val = c) :
    (extend hc T d).val = μ.card - 1 :=
  extendFun_apply_of_eq hc T d h

@[simp]
theorem extend_apply_val_of_ne (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) (d : ↥μ.cells) (h : d.val ≠ c) :
    (extend hc T d).val = (T ⟨d.val, hc.mem_erase_iff.mpr ⟨d.property, h⟩⟩).val :=
  extendFun_apply_of_ne hc T d h

/-- The extended tableau does carry its largest label at the restored corner, so it lies in the
fibre that `TauCeti.StandardYoungTableau.restrict` is defined on.

This is deliberately not a `simp` lemma: `TauCeti.StandardYoungTableau.extend_apply_val_of_eq`
rewrites its left-hand side to `μ.card - 1 + 1`, so its statement is not in simp-normal form. -/
theorem extend_apply_self (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) :
    ((extend hc T) ⟨c, hc.mem⟩).val + 1 = μ.card := by
  rw [extend_apply_val_of_eq hc T ⟨c, hc.mem⟩ rfl]
  have := hc.card_pos
  omega

@[simp]
theorem restrict_extend (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) :
    restrict hc (extend hc T) (extend_apply_self hc T) = T := by
  refine DFunLike.ext _ _ fun d => Fin.ext ?_
  rw [restrict_apply_val, extend_apply_val_of_ne hc T _ (hc.mem_erase_iff.mp d.property).2]

@[simp]
theorem extend_restrict (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau μ)
    (hT : (T ⟨c, hc.mem⟩).val + 1 = μ.card) : extend hc (restrict hc T hT) = T := by
  refine DFunLike.ext _ _ fun d => Fin.ext ?_
  by_cases h : d.val = c
  · have hd : d = ⟨c, hc.mem⟩ := Subtype.ext h
    rw [extend_apply_val_of_eq hc _ d h, hd]
    omega
  · rw [extend_apply_val_of_ne hc _ d h, restrict_apply_val]

/-- **The corner bijection**: the standard Young tableaux of shape `μ` whose largest label sits at
the corner `c` are the standard Young tableaux of shape `erase μ c`. -/
noncomputable def cornerFiberEquiv (hc : YoungDiagram.IsCorner μ c) :
    {T : StandardYoungTableau μ // (T ⟨c, hc.mem⟩).val + 1 = μ.card} ≃
      StandardYoungTableau (YoungDiagram.erase μ c) where
  toFun T := restrict hc T.val T.property
  invFun T := ⟨extend hc T, extend_apply_self hc T⟩
  left_inv T := Subtype.ext (extend_restrict hc T.val T.property)
  right_inv T := restrict_extend hc T

/-- Restoring a deleted corner is injective. -/
theorem extend_injective (hc : YoungDiagram.IsCorner μ c) : Function.Injective (extend hc) :=
  fun _ _ h => (cornerFiberEquiv hc).symm.injective (Subtype.ext h)

/-- The tableaux obtained by restoring the corner `c` are those carrying their largest label
at `c`. -/
theorem mem_range_extend_iff (hc : YoungDiagram.IsCorner μ c) (T : StandardYoungTableau μ) :
    T ∈ Set.range (extend hc) ↔ (T ⟨c, hc.mem⟩).val + 1 = μ.card :=
  ⟨by rintro ⟨U, rfl⟩; exact extend_apply_self hc U,
    fun hT => ⟨restrict hc T hT, extend_restrict hc T hT⟩⟩

/-- Restoring the corner `c'` lands among the tableaux obtained by restoring the corner `c` only
when the two corners agree. -/
theorem extend_mem_range_extend_iff {c' : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c)
    (hc' : YoungDiagram.IsCorner μ c') (V : StandardYoungTableau (YoungDiagram.erase μ c')) :
    extend hc' V ∈ Set.range (extend hc) ↔ c' = c := by
  refine ⟨fun hV => by_contra fun hne => ?_, by rintro rfl; exact ⟨V, rfl⟩⟩
  have hT := (mem_range_extend_iff hc _).mp hV
  rw [extend_apply_val_of_ne hc' V ⟨c, hc.mem⟩ (Ne.symm hne)] at hT
  have := (V ⟨c, hc'.mem_erase_iff.mpr ⟨hc.mem, Ne.symm hne⟩⟩).isLt
  have := hc'.card_erase
  omega

private noncomputable def maxCorner (hμ : 0 < μ.card) (T : StandardYoungTableau μ) :
    {c : ℕ × ℕ // c ∈ YoungDiagram.corners μ} :=
  ⟨maxCell hμ T, YoungDiagram.mem_corners.mpr (isCorner_maxCell hμ T)⟩

/-- **The corner decomposition** of the standard Young tableaux of a nonempty shape `μ`. The
forward map sends a corner `c` and a tableau of shape `erase μ c` to the tableau of shape `μ`
obtained by restoring `c` with the largest label
(`TauCeti.StandardYoungTableau.sigmaCornerEquiv_apply`). Its inverse reads off the corner
carrying the largest label and deletes it
(`TauCeti.StandardYoungTableau.sigmaCornerEquiv_symm_apply`). -/
noncomputable def sigmaCornerEquiv (hμ : 0 < μ.card) :
    (Σ c : {c : ℕ × ℕ // c ∈ YoungDiagram.corners μ},
      StandardYoungTableau (YoungDiagram.erase μ c.val)) ≃ StandardYoungTableau μ :=
  (Equiv.sigmaCongrRight fun c =>
    ((Equiv.subtypeEquivRight fun T => by
      rw [Subtype.ext_iff]
      exact maxCell_eq_iff hμ T (YoungDiagram.mem_corners.mp c.property).mem).trans
      (cornerFiberEquiv (YoungDiagram.mem_corners.mp c.property))).symm).trans
    (Equiv.sigmaFiberEquiv (maxCorner hμ))

@[simp]
theorem sigmaCornerEquiv_apply (hμ : 0 < μ.card) (c : {c : ℕ × ℕ // c ∈ YoungDiagram.corners μ})
    (T : StandardYoungTableau (YoungDiagram.erase μ c.val)) :
    sigmaCornerEquiv hμ ⟨c, T⟩ = extend (YoungDiagram.mem_corners.mp c.property) T := by
  simp [sigmaCornerEquiv, cornerFiberEquiv]

/-- The inverse of the corner decomposition reads off the corner carrying the largest label and
deletes it. -/
@[simp]
theorem sigmaCornerEquiv_symm_apply (hμ : 0 < μ.card) (T : StandardYoungTableau μ) :
    (sigmaCornerEquiv hμ).symm T =
      ⟨⟨maxCell hμ T, YoungDiagram.mem_corners.mpr (isCorner_maxCell hμ T)⟩,
        restrict (isCorner_maxCell hμ T) T (apply_maxCell hμ T)⟩ := by
  rw [Equiv.symm_apply_eq, sigmaCornerEquiv_apply, extend_restrict]

end StandardYoungTableau

/-- **The corner recursion for standard Young tableaux**: the standard Young tableaux of a nonempty
shape `μ` are counted by their corners, a tableau being recorded by the corner carrying its largest
label together with what is left after deleting that corner. -/
theorem standardCount_eq_sum_corners {μ : YoungDiagram} (hμ : 0 < μ.card) :
    standardCount μ = ∑ c ∈ YoungDiagram.corners μ, standardCount (YoungDiagram.erase μ c) := by
  rw [standardCount_def, ← Fintype.card_congr (StandardYoungTableau.sigmaCornerEquiv hμ),
    Fintype.card_sigma, ← Finset.sum_coe_sort (YoungDiagram.corners μ)]
  simp only [standardCount_def]

end TauCeti
end

-- ===== TauCeti.Combinatorics.Young.StandardTableau.Reading =====
section


/-!
# Reading order, the superstandard tableaux, and the shapes with a unique standard tableau

Numbering the cells of a Young diagram `μ` in *reading order* -- left to right along the first
row, then left to right along the second, and so on -- labels the cell `(i, j)` by
`YoungDiagram.readingIndex μ (i, j) = μ.rowLen 0 + ⋯ + μ.rowLen (i - 1) + j`.  Reading
order increases along rows and down columns, so this labelling is a standard Young tableau, the
**row-superstandard tableau** `TauCeti.StandardYoungTableau.rowSuperstandard μ`; in particular
`TauCeti.standardCount μ`, the number `f^μ` of standard Young tableaux, is never zero.

Numbering the cells column by column instead gives a second standard Young tableau
`TauCeti.StandardYoungTableau.colSuperstandard μ`, the transpose of the row-superstandard tableau
of the transposed diagram.  The two disagree as soon as `μ` has a cell outside its first row *and*
a cell outside its first column, while a diagram with at most one row, or with at most one column
-- the empty diagram included -- has only one standard Young tableau at all.  So `f^μ = 1` holds
exactly for the diagrams with at most one row and those with at most one column.

## Main definitions

* `YoungDiagram.readingIndex`: the position of a cell in reading order.
* `TauCeti.StandardYoungTableau.rowSuperstandard`: the tableau numbering the cells row by row.
* `TauCeti.StandardYoungTableau.colSuperstandard`: the tableau numbering the cells column by
  column.

## Main results

* `TauCeti.standardCount_pos`: every Young diagram has a standard Young tableau.
* `TauCeti.standardCount_eq_one_iff`: a Young diagram has exactly one standard Young tableau
  precisely when it has at most one row or at most one column, the empty diagram included.

## References

* [W. Fulton, *Young Tableaux*][fulton1997], Section 1.1.
-/


open scoped Nat

namespace YoungDiagram

variable {μ : YoungDiagram}

/-- The position of the coordinate pair `c` in reading order: the number of cells of `μ` lying in
rows above `c.1`, plus the column index `c.2`.  This is defined for an arbitrary pair, but it
numbers `μ` in reading order only on the cells of `μ`. -/
def readingIndex (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (∑ i ∈ Finset.range c.1, μ.rowLen i) + c.2

/-- The reading index of a coordinate pair is the sum of the lengths of the rows of `μ` above it,
plus its column index. -/
theorem readingIndex_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    readingIndex μ c = (∑ i ∈ Finset.range c.1, μ.rowLen i) + c.2 := by
  rw [readingIndex]

/-- In row `0` the reading index is the column index; for a cell of the first row of `μ` this says
that it is numbered by its column index. -/
@[simp]
theorem readingIndex_zero (μ : YoungDiagram) (j : ℕ) : readingIndex μ (0, j) = j := by
  simp [readingIndex]

/-- The reading index of `(1, 0)` is the length of the first row of `μ`; when `μ` has a second row,
`(1, 0)` is its first cell. -/
@[simp]
theorem readingIndex_one_zero (μ : YoungDiagram) : readingIndex μ (1, 0) = μ.rowLen 0 := by
  simp [readingIndex]

/-- The first `k` row lengths count the cells in the first `k` rows, so the reading index of a
cell of `μ` is smaller than the number of cells of `μ`. -/
theorem readingIndex_lt_card {c : ℕ × ℕ} (hc : c ∈ μ) : readingIndex μ c < μ.card := by
  have hsucc : ∑ i ∈ Finset.range (c.1 + 1), μ.rowLen i ≤ μ.card := by
    rw [sum_range_rowLen_eq_card_filter_fst]
    exact Finset.card_filter_le _ _
  rw [Finset.sum_range_succ] at hsucc
  have hrow := _root_.YoungDiagram.mem_iff_lt_rowLen.mp hc
  rw [readingIndex]
  omega

/-- Reading order runs down the rows: a cell in an earlier row has the smaller reading index. -/
theorem readingIndex_lt_readingIndex_of_fst_lt {c d : ℕ × ℕ} (hc : c ∈ μ) (h : c.1 < d.1) :
    readingIndex μ c < readingIndex μ d := by
  have hsub : Finset.range (c.1 + 1) ⊆ Finset.range d.1 := by
    rw [Finset.range_subset_range]
    omega
  have hmono : ∑ i ∈ Finset.range (c.1 + 1), μ.rowLen i ≤ ∑ i ∈ Finset.range d.1, μ.rowLen i :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_range_succ] at hmono
  have hrow := _root_.YoungDiagram.mem_iff_lt_rowLen.mp hc
  rw [readingIndex, readingIndex]
  omega

/-- Reading order runs along each row: within a row, a cell in an earlier column has the smaller
reading index. -/
theorem readingIndex_lt_readingIndex_of_snd_lt {c d : ℕ × ℕ} (hrow : c.1 = d.1) (h : c.2 < d.2) :
    readingIndex μ c < readingIndex μ d := by
  rw [readingIndex, readingIndex, hrow]
  omega

/-- Distinct cells of `μ` have distinct reading indices. -/
theorem eq_of_readingIndex_eq {c d : ℕ × ℕ} (hc : c ∈ μ) (hd : d ∈ μ)
    (h : readingIndex μ c = readingIndex μ d) : c = d := by
  rcases lt_trichotomy c.1 d.1 with hfst | hfst | hfst
  · exact absurd h (readingIndex_lt_readingIndex_of_fst_lt hc hfst).ne
  · rcases lt_trichotomy c.2 d.2 with hsnd | hsnd | hsnd
    · exact absurd h (readingIndex_lt_readingIndex_of_snd_lt hfst hsnd).ne
    · exact Prod.ext hfst hsnd
    · exact absurd h (readingIndex_lt_readingIndex_of_snd_lt hfst.symm hsnd).ne'
  · exact absurd h (readingIndex_lt_readingIndex_of_fst_lt hd hfst).ne'

end YoungDiagram

namespace TauCeti

namespace StandardYoungTableau

variable {μ : YoungDiagram}

/-- The **row-superstandard tableau** of `μ`: the standard Young tableau numbering the cells of
`μ` in reading order, left to right along the first row, then left to right along the second, and
so on.  Its Young symmetrizer is the one used by `Nat.Partition.youngSymmetrizer` and
`TauCeti.weylModuleOfShape`. -/
noncomputable def rowSuperstandard (μ : YoungDiagram) : StandardYoungTableau μ where
  toTableau :=
    Equiv.ofBijective
      (fun c => ⟨YoungDiagram.readingIndex μ c.val, YoungDiagram.readingIndex_lt_card c.property⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun c d hcd =>
          Subtype.ext (YoungDiagram.eq_of_readingIndex_eq c.property d.property
              (congrArg Fin.val hcd)),
          by simp⟩)
  row_strict' := fun {i j₁ j₂} h _ =>
    Fin.lt_def.mpr (YoungDiagram.readingIndex_lt_readingIndex_of_snd_lt
      (μ := μ) (c := (i, j₁)) (d := (i, j₂)) rfl h)
  col_strict' := fun {i₁ i₂ j} h hcell =>
    Fin.lt_def.mpr (YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt
      (c := (i₁, j)) (d := (i₂, j)) (μ.up_left_mem h.le (le_refl j) hcell) h)

/-- The row-superstandard tableau labels a cell by its reading index. -/
@[simp]
theorem rowSuperstandard_apply_val (μ : YoungDiagram) (c : ↥μ.cells) :
    (rowSuperstandard μ c).val = YoungDiagram.readingIndex μ c.val := by
  -- `rowSuperstandard` is not `@[expose]`d, so its body is reached through its equation lemma
  -- rather than by definitional unfolding.
  rw [rowSuperstandard]
  rfl

/-- Row indices in the row-reading tableau are monotone in the labels. -/
theorem monotone_rowIndex_rowSuperstandard :
    Monotone (YoungTableau.rowIndex (rowSuperstandard μ).toTableau) := by
  intro a b hab
  obtain ⟨c, rfl⟩ := (rowSuperstandard μ).surjective a
  obtain ⟨e, rfl⟩ := (rowSuperstandard μ).surjective b
  simp only [← toTableau_apply, YoungTableau.rowIndex_apply]
  by_contra h
  have hlt := YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt e.property (not_le.mp h)
  have hval := Fin.le_def.mp hab
  simp only [rowSuperstandard_apply_val] at hval
  omega

/-- The **column-superstandard tableau** of `μ`: the standard Young tableau numbering the cells of
`μ` top to bottom down the first column, then top to bottom down the second, and so on.  It is the
transpose of the row-superstandard tableau of the transposed diagram. -/
noncomputable def colSuperstandard (μ : YoungDiagram) : StandardYoungTableau μ :=
  (transposeEquiv μ).symm (rowSuperstandard μ.transpose)

/-- The column-superstandard tableau labels a cell by the reading index of the transposed cell in
the transposed diagram. -/
@[simp]
theorem colSuperstandard_apply_val (μ : YoungDiagram) (c : ↥μ.cells) :
    (colSuperstandard μ c).val = YoungDiagram.readingIndex μ.transpose c.val.swap := by
  rw [colSuperstandard, transposeEquiv_symm_apply_val, rowSuperstandard_apply_val]

/-- Transposing the column-superstandard tableau of `μ` gives the row-superstandard tableau of the
transposed diagram: this is the defining property of `colSuperstandard`. -/
@[simp]
theorem transpose_colSuperstandard (μ : YoungDiagram) :
    (colSuperstandard μ).transpose = rowSuperstandard μ.transpose := by
  rw [colSuperstandard, ← transposeEquiv_apply, Equiv.apply_symm_apply]

/-- Column indices in the column-reading tableau are monotone in the labels. -/
theorem monotone_colIndex_colSuperstandard :
    Monotone (YoungTableau.colIndex (colSuperstandard μ).toTableau) := by
  intro a b hab
  have h := monotone_rowIndex_rowSuperstandard (μ := μ.transpose)
    ((Fin.cast_le_cast _).mpr hab :
      Fin.cast (YoungDiagram.card_transpose μ).symm a ≤
        Fin.cast (YoungDiagram.card_transpose μ).symm b)
  simpa only [← transpose_colSuperstandard μ, transpose_toTableau,
    YoungTableau.rowIndex_transpose, Fin.cast_cast, Fin.cast_eq_self] using h

/-- Every Young diagram carries a standard Young tableau. -/
instance instNonempty (μ : YoungDiagram) : Nonempty (StandardYoungTableau μ) :=
  ⟨rowSuperstandard μ⟩

/-! ### Diagrams with a unique standard Young tableau -/

/-- A diagram with at most one row has all of its cells in that row. -/
private theorem fst_eq_zero_of_colLen_le_one (h : μ.colLen 0 ≤ 1) {c : ℕ × ℕ} (hc : c ∈ μ) :
    c.1 = 0 := by
  have h₀ : (c.1, 0) ∈ μ := μ.up_left_mem (le_refl _) (Nat.zero_le _) hc
  have := _root_.YoungDiagram.mem_iff_lt_colLen.mp h₀
  omega

/-- A diagram with at most one row admits only the row-superstandard tableau: a standard Young
tableau on a single row labels the cells in increasing order of column index. -/
theorem eq_rowSuperstandard_of_colLen_le_one (h : μ.colLen 0 ≤ 1) (T : StandardYoungTableau μ) :
    T = rowSuperstandard μ := by
  have hcard : μ.card = μ.rowLen 0 := YoungDiagram.card_eq_rowLen_of_colLen_le_one h
  have hmem : ∀ k : Fin μ.card, ((0, (k : ℕ)) : ℕ × ℕ) ∈ μ := fun k =>
    _root_.YoungDiagram.mem_iff_lt_rowLen.mpr (hcard ▸ k.isLt)
  have hid : (fun k : Fin μ.card => T ⟨(0, (k : ℕ)), hmem k⟩) = id :=
    StrictMono.eq_id fun k l hkl => T.row_strict (Fin.lt_def.mp hkl) (hmem l)
  refine ext fun c => ?_
  obtain ⟨⟨i, j⟩, hij⟩ := c
  have hmemij : ((i, j) : ℕ × ℕ) ∈ μ := hij
  have hi : i = 0 := fst_eq_zero_of_colLen_le_one h hmemij
  subst hi
  have hlt : j < μ.card := hcard ▸ _root_.YoungDiagram.mem_iff_lt_rowLen.mp hmemij
  refine Fin.ext ?_
  rw [rowSuperstandard_apply_val, YoungDiagram.readingIndex_zero]
  exact congrArg Fin.val (congrFun hid ⟨j, hlt⟩)

/-- A diagram with at most one row has at most one standard Young tableau. -/
theorem subsingleton_of_colLen_le_one (h : μ.colLen 0 ≤ 1) :
    Subsingleton (StandardYoungTableau μ) :=
  ⟨fun T U =>
    (eq_rowSuperstandard_of_colLen_le_one h T).trans
      (eq_rowSuperstandard_of_colLen_le_one h U).symm⟩

/-- A diagram with at most one column has at most one standard Young tableau. -/
theorem subsingleton_of_rowLen_le_one (h : μ.rowLen 0 ≤ 1) :
    Subsingleton (StandardYoungTableau μ) :=
  (transposeEquiv μ).subsingleton_congr.mpr (subsingleton_of_colLen_le_one (by simpa using h))

/-- If `μ` has a cell outside its first row and a cell outside its first column, then the
row-superstandard and the column-superstandard tableaux differ: reading by rows labels the cell
`(0, 1)` by `1`, while reading by columns labels it by the length of the first column. -/
theorem rowSuperstandard_ne_colSuperstandard (hrow : 1 < μ.rowLen 0) (hcol : 1 < μ.colLen 0) :
    rowSuperstandard μ ≠ colSuperstandard μ := by
  have hmem : ((0, 1) : ℕ × ℕ) ∈ μ := _root_.YoungDiagram.mem_iff_lt_rowLen.mpr hrow
  intro heq
  have hval := congrArg Fin.val (DFunLike.congr_fun heq ⟨(0, 1), hmem⟩)
  rw [rowSuperstandard_apply_val, colSuperstandard_apply_val, YoungDiagram.readingIndex_zero,
    Prod.swap_prod_mk, YoungDiagram.readingIndex_one_zero,
    _root_.YoungDiagram.rowLen_transpose] at hval
  omega

end StandardYoungTableau

/-! ### Counting standard Young tableaux of extreme shapes -/

/-- **Every Young diagram has a standard Young tableau**, namely the row-superstandard one. -/
theorem standardCount_pos (μ : YoungDiagram) : 0 < standardCount μ := by
  rw [standardCount_def]
  exact Fintype.card_pos

/-- The number of standard Young tableaux of a given shape is never zero. -/
@[simp]
theorem standardCount_ne_zero (μ : YoungDiagram) : standardCount μ ≠ 0 :=
  (standardCount_pos μ).ne'

/-- A Young diagram with at most one row has exactly one standard Young tableau. -/
theorem standardCount_eq_one_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    standardCount μ = 1 := by
  have := StandardYoungTableau.subsingleton_of_colLen_le_one h
  rw [standardCount_def]
  exact Fintype.card_eq_one_iff.mpr
    ⟨StandardYoungTableau.rowSuperstandard μ, fun T => Subsingleton.elim _ _⟩

/-- A Young diagram with at most one column has exactly one standard Young tableau. -/
theorem standardCount_eq_one_of_rowLen_le_one {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1) :
    standardCount μ = 1 := by
  rw [← standardCount_transpose]
  exact standardCount_eq_one_of_colLen_le_one (by simpa using h)

/-- A Young diagram with a cell outside its first row and a cell outside its first column has at
least two standard Young tableaux. -/
theorem one_lt_standardCount {μ : YoungDiagram} (hrow : 1 < μ.rowLen 0) (hcol : 1 < μ.colLen 0) :
    1 < standardCount μ := by
  rw [standardCount_def]
  exact Fintype.one_lt_card_iff_nontrivial.mpr
    ⟨StandardYoungTableau.rowSuperstandard μ, StandardYoungTableau.colSuperstandard μ,
      StandardYoungTableau.rowSuperstandard_ne_colSuperstandard hrow hcol⟩

/-- **The shapes with a unique standard Young tableau** are exactly the diagrams with at most one
row and those with at most one column; the empty diagram, which satisfies both hypotheses, is one
of them. -/
@[simp]
theorem standardCount_eq_one_iff {μ : YoungDiagram} :
    standardCount μ = 1 ↔ μ.rowLen 0 ≤ 1 ∨ μ.colLen 0 ≤ 1 := by
  refine ⟨fun h => ?_, fun h =>
    h.elim standardCount_eq_one_of_rowLen_le_one standardCount_eq_one_of_colLen_le_one⟩
  by_contra hcon
  have hrow : 1 < μ.rowLen 0 := by
    by_contra hrow
    exact hcon (Or.inl (by omega))
  have hcol : 1 < μ.colLen 0 := by
    by_contra hcol
    exact hcon (Or.inr (by omega))
  exact absurd h (one_lt_standardCount hrow hcol).ne'

end TauCeti
end

-- ===== TauCeti.LinearAlgebra.Vandermonde =====
section


/-! Slice of TauCeti/LinearAlgebra/Vandermonde.lean (TauCetiProject/TauCeti, commit cf3aa02a,
Apache-2.0): only the lowering identity used by the hook-length formula. The lemma
`TauCeti.descPochhammer_succ_eval_add_one` is copied from TauCeti/RingTheory/Polynomial/Pochhammer.lean.
`Matrix.sum_det_updateRow_mul_row` is absent from the pinned Mathlib; its proof here is new. -/


open Matrix in
theorem Matrix.sum_det_updateRow_mul_row {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (c : n → R) :
    ∑ i, (A.updateRow i fun j => c j * A i j).det = (∑ j, c j) * A.det := by
  have h : ∀ i, (A.updateRow i fun j => c j * A i j).det
      = ∑ j, Aᵀ.adjugate i j * (c j * A i j) := by
    intro i
    rw [show (A.updateRow i fun j => c j * A i j) = (Aᵀ.updateCol i fun j => c j * A i j)ᵀ by
      rw [← Matrix.updateRow_transpose, Matrix.transpose_transpose], Matrix.det_transpose,
      ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
  simp_rw [h]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd := congrFun (congrFun (Matrix.mul_adjugate Aᵀ) j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Matrix.det_transpose] at hd
  rw [← hd, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace TauCeti

open Finset Matrix Polynomial

/-- Shifting the argument of a falling factorial by one strips off its leading linear factor:
the degree `m + 1` falling factorial at `x + 1` is `(x + 1)` times the degree `m` one at `x`. -/
theorem descPochhammer_succ_eval_add_one {R : Type*} [Ring R] (m : ℕ) (x : R) :
    (descPochhammer R (m + 1)).eval (x + 1) = (x + 1) * (descPochhammer R m).eval x := by
  rw [← descPochhammer_map (Int.castRingHom R), ← descPochhammer_map (Int.castRingHom R) m,
    eval_map, eval_map, ← algebraMap_int_eq, ← aeval_def, ← aeval_def, descPochhammer_succ_left,
    map_mul, aeval_X, aeval_comp, map_sub, aeval_X, map_one, add_sub_cancel_right]



/-- The Vandermonde determinant of a node vector, computed in the falling-factorial basis: the
falling factorials are monic of degree `j`, so they give the same determinant as the powers. -/
private theorem det_vandermonde_eq_det_descPochhammer {R : Type*} [CommRing R] [Nontrivial R]
    [NoZeroDivisors R]
    (m : ℕ) (y : Fin m → R) :
    (Matrix.vandermonde y).det
      = (Matrix.of fun i j : Fin m => (descPochhammer R (j : ℕ)).eval (y i)).det :=
  Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde y
    (fun j => descPochhammer R (j : ℕ)) (fun j => descPochhammer_natDegree R (j : ℕ))
    (fun j => monic_descPochhammer R (j : ℕ))


/-! ### The lowering identity -/

/-- Lowering one node of a Vandermonde matrix by one, read in the falling-factorial basis: only
the corresponding row of the matrix changes. -/
private theorem det_vandermonde_update_sub_one {R : Type*} [CommRing R] [Nontrivial R]
    [NoZeroDivisors R] {m : ℕ}
    (y : Fin m → R) (i : Fin m) :
    (Matrix.vandermonde (Function.update y i (y i - 1))).det
      = ((Matrix.of fun k j : Fin m => (descPochhammer R (j : ℕ)).eval (y k)).updateRow i
          fun j : Fin m => (descPochhammer R (j : ℕ)).eval (y i - 1)).det := by
  classical
  rw [det_vandermonde_eq_det_descPochhammer]
  congr 1
  ext k j
  rcases eq_or_ne k i with rfl | h
  · simp
  · simp [Matrix.updateRow_ne h, Function.update_of_ne h]

/-- **The lowering identity for Vandermonde determinants.**  Lowering a single node by one and
weighting by that node, then summing over the nodes, multiplies the Vandermonde determinant by the
total of the nodes less `0 + 1 + ⋯ + (m - 1)`. -/
theorem sum_mul_det_vandermonde_update_sub_one {R : Type*} [CommRing R] [NoZeroDivisors R] {m : ℕ} (y : Fin m → R) :
    (∑ i, y i * (Matrix.vandermonde (Function.update y i (y i - 1))).det)
      = ((∑ i, y i) - ∑ i : Fin m, ((i : ℕ) : R)) * (Matrix.vandermonde y).det := by
  classical
  -- over the trivial ring there is nothing to prove, and the falling factorials have no degree
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  set N : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun k j : Fin m => (descPochhammer R (j : ℕ)).eval (y k) with hNdef
  have hdet : (Matrix.vandermonde y).det = N.det := det_vandermonde_eq_det_descPochhammer m y
  have key : ∀ i : Fin m, y i * (Matrix.vandermonde (Function.update y i (y i - 1))).det
      = y i * N.det - (N.updateRow i fun j : Fin m => ((j : ℕ) : R) * N i j).det := by
    intro i
    have hrow : (y i • fun j : Fin m => (descPochhammer R (j : ℕ)).eval (y i - 1))
        = (y i • N i) - fun j : Fin m => ((j : ℕ) : R) * N i j := by
      funext j
      -- the left shift `x · (x - 1)^{underline j} = x^{underline (j+1)}` …
      have hleft : (descPochhammer R ((j : ℕ) + 1)).eval (y i)
          = y i * (descPochhammer R (j : ℕ)).eval (y i - 1) := by
        simpa using descPochhammer_succ_eval_add_one (j : ℕ) (y i - 1)
      -- … against the trailing factor `x^{underline (j+1)} = x^{underline j} · (x - j)`
      have hright := descPochhammer_succ_eval (S := R) (j : ℕ) (y i)
      simp only [hNdef, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      rw [← hleft, hright]
      ring
    -- the determinant is alternating in the rows, so the difference of rows splits it in two
    have hsplit : (N.updateRow i ((y i • N i) - fun j : Fin m => ((j : ℕ) : R) * N i j)).det
        = (N.updateRow i (y i • N i)).det
          - (N.updateRow i fun j : Fin m => ((j : ℕ) : R) * N i j).det :=
      Matrix.detRowAlternating.map_update_sub N i _ _
    rw [det_vandermonde_update_sub_one, ← Matrix.det_updateRow_smul, hrow, hsplit,
      Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Matrix.sum_det_updateRow_mul_row, hdet]
  ring

/-- The Vandermonde determinant of the first `m` values of a sequence, as a product of the
differences over the ordered pairs of `Finset.range m`.  The sign is left as an unevaluated power
of `-1`: the lowering identity multiplies it into both of its sides, where it cancels. -/
private theorem det_vandermonde_eq_prod_range {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) :
    (Matrix.vandermonde fun i : Fin m => b i).det
      = (-1) ^ (∑ i : Fin m, (Finset.Ioi i).card)
        * ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m, (b k - b l) := by
  classical
  have hIoi : ∀ i : Fin m, ∏ j ∈ Finset.Ioi i, (b j - b i)
      = (-1) ^ (Finset.Ioi i).card * ∏ l ∈ Finset.Ico ((i : ℕ) + 1) m, (b i - b l) := by
    intro i
    have hprod := Finset.prod_map (Finset.Ioi i) Fin.valEmbedding (fun l => b i - b l)
    rw [Fin.map_valEmbedding_Ioi, ← Finset.Ico_add_one_left_eq_Ioo] at hprod
    rw [hprod, ← Finset.prod_neg]
    exact Finset.prod_congr rfl fun j _ => by simp
  rw [Matrix.det_vandermonde, Finset.prod_congr rfl fun i _ => hIoi i, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,
    Fin.prod_univ_eq_prod_range (fun k : ℕ => ∏ l ∈ Finset.Ico (k + 1) m, (b k - b l)) m]

/-- **The lowering identity, unwound.**  For a sequence in a commutative ring, the product of the
differences over the ordered pairs below a bound, with one term of the sequence lowered by one and
the result weighted by that term, summed over the terms below the bound, is the total of the terms
below the bound less `0 + 1 + ⋯ + (m - 1)`, times the product of the differences of the original
sequence. -/
theorem sum_mul_prod_sub_update_sub_one {R : Type*} [CommRing R] [NoZeroDivisors R] (m : ℕ) (b : ℕ → R) :
    (∑ i ∈ Finset.range m, b i *
        ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m,
          (Function.update b i (b i - 1) k - Function.update b i (b i - 1) l))
      = ((∑ i ∈ Finset.range m, b i) - ∑ i ∈ Finset.range m, (i : R))
        * ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m, (b k - b l) := by
  classical
  have hupd : ∀ i : Fin m, Function.update (fun k : Fin m => b k) i (b (i : ℕ) - 1)
      = fun k : Fin m => Function.update b (i : ℕ) (b (i : ℕ) - 1) (k : ℕ) := by
    intro i
    funext k
    rcases eq_or_ne k i with rfl | h
    · simp
    · rw [Function.update_of_ne h, Function.update_of_ne fun hc => h (Fin.val_injective hc)]
  have hterm : ∀ i : Fin m,
      (Matrix.vandermonde (Function.update (fun k : Fin m => b k) i (b (i : ℕ) - 1))).det
        = (-1) ^ (∑ i : Fin m, (Finset.Ioi i).card)
          * ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m,
              (Function.update b (i : ℕ) (b (i : ℕ) - 1) k
                - Function.update b (i : ℕ) (b (i : ℕ) - 1) l) := by
    intro i
    rw [hupd i, det_vandermonde_eq_prod_range m (Function.update b (i : ℕ) (b (i : ℕ) - 1))]
  have key := sum_mul_det_vandermonde_update_sub_one fun i : Fin m => b i
  rw [Finset.sum_congr rfl fun i _ => by rw [hterm i], det_vandermonde_eq_prod_range m b] at key
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => b i * ∏ k ∈ Finset.range m,
      ∏ l ∈ Finset.Ico (k + 1) m,
        (Function.update b i (b i - 1) k - Function.update b i (b i - 1) l)) m,
    ← Fin.sum_univ_eq_sum_range b m,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : R)) m]
  -- A power of `-1` is a unit even when the coefficient ring has zero divisors.
  apply ((isUnit_neg_one (α := R)).pow (∑ i : Fin m, (Finset.Ioi i).card)).mul_right_inj.mp
  simpa only [Finset.mul_sum, mul_left_comm] using key

end TauCeti
end

-- ===== TauCeti.Combinatorics.Young.HookLength.Formula =====
section

-- Non-public: these appear only inside proofs, never in the type of an exported declaration.

/-!
# The Frobenius determinant formula and the hook-length formula

Let `μ` be a Young diagram with `n = μ.card` cells and let `f^μ = TauCeti.standardCount μ` be its
number of standard Young tableaux. This file proves the **multiplicative hook-length formula**

`f^μ * ∏ c ∈ μ.cells, hookLength μ c = n !`

(`TauCeti.standardCount_mul_prod_hookLength`). It carries no division obligation. The familiar
quotient form `f^μ = n ! / ∏ hooks` is
derived from it at the end of the file, over `ℕ` in
`TauCeti.standardCount_eq_factorial_div_prod_hookLength` and over a semifield of characteristic
zero in `TauCeti.cast_standardCount_eq_factorial_div_prod_hookLength`; the `ℕ`-division is exact
because the product of the hook lengths divides `n !`
(`YoungDiagram.prod_hookLength_dvd_factorial`), with `f^μ` as cofactor.

## The route

Fix a bound `r` on the number of rows and write `βᵢ = μ.rowLen i + (r - 1 - i)` for the
beta-numbers `YoungDiagram.betaNumber μ r i`, which strictly decrease across
`i < j < r`. The hook lengths are already related to them by
`YoungDiagram.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial`:

`(∏ c ∈ μ.cells, hookLength μ c) * ∏_{i < j < r} (βᵢ - βⱼ) = ∏_{i < r} βᵢ !`.

What remains, and is the substance of this file, is the **Frobenius determinant formula**

`f^μ * ∏_{i < r} βᵢ ! = n ! * ∏_{i < j < r} (βᵢ - βⱼ)`

(`TauCeti.standardCount_mul_prod_factorial_betaNumber`). Dividing one by the other cancels the
Vandermonde-style product, which is positive, and leaves the hook-length formula.

The Frobenius formula is proved by induction on `n` along the corner recursion
`TauCeti.standardCount_eq_sum_corners`, `f^μ = ∑_{c a corner} f^{μ ∖ c}`. Erasing a corner lowers
the beta-number of its row by one and leaves the others alone
(`YoungDiagram.IsCorner.betaNumber_erase`), and `βᵢ ! = βᵢ * (βᵢ - 1) !` converts the induction
hypothesis for `μ ∖ c` into a statement about `μ`. Summing it over the corners reduces the
induction step to an identity between Vandermonde-style products,

`∑_{i < r} βᵢ * ∏_{k < l < r} (β^{(i)}_k - β^{(i)}_l)`
` = (∑_{i < r} βᵢ - ∑_{i < r} i) * ∏_{k < l < r} (β_k - β_l)`

where `β^{(i)}` lowers `βᵢ` by one, which is `TauCeti.sum_mul_prod_sub_update_sub_one`. Two
bookkeeping facts fit the two sides together. First, the rows of the corners inject into
`{0, …, r - 1}`,
because a corner is the last cell of its row; and a row `i < r` carrying no corner contributes
nothing to the left-hand sum, since either `βᵢ = 0` or `βᵢ₊₁ = βᵢ - 1` with `i + 1 < r`, which
puts a zero factor in its product. Second, `∑_{i < r} βᵢ - ∑_{i < r} i = n`, because the row
lengths sum to `n` and the shifts `r - 1 - i` are a reflection of `0, 1, …, r - 1`.

## Main results

* `TauCeti.standardCount_mul_prod_factorial_betaNumber`: **the Frobenius determinant formula.**
* `TauCeti.standardCount_mul_prod_hookLength`: **the multiplicative hook-length formula.**
* `YoungDiagram.prod_hookLength_dvd_factorial`: the product of the hook lengths divides `n !`.
* `TauCeti.standardCount_eq_factorial_div_prod_hookLength` and
  `TauCeti.cast_standardCount_eq_factorial_div_prod_hookLength`: **the hook-length formula in
  quotient form**, over `ℕ` and over a semifield of characteristic zero.
* `TauCeti.cast_factorial_div_standardCount_eq_prod_hookLength`: the same formula solved for the
  hook product instead.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I, Section
  1, Example 1, and Section 7, Example 6, for the beta-number route to the hook-length formula.
* [B. E. Sagan, *The Symmetric Group*][sagan2001], Section 3.10.
-/


namespace YoungDiagram

variable {μ : YoungDiagram} {r i : ℕ}

/-! ### Corners and beta-numbers -/

/-- A row inside the bound that carries no corner and whose beta-number is nonzero is followed,
still inside the bound, by a row whose beta-number is one smaller: either the row is empty and
only the shift `r - 1 - i` contributes, or the row below it has the same length. -/
private theorem betaNumber_succ_add_one_of_forall_ne (hr : μ.colLen 0 ≤ r) (hi : i < r)
    (hβ : μ.betaNumber r i ≠ 0) (hno : ∀ c ∈ corners μ, c.1 ≠ i) :
    i + 1 < r ∧ μ.betaNumber r (i + 1) + 1 = μ.betaNumber r i := by
  have hanti : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (by omega)
  have hcase : μ.rowLen i = 0 ∨ μ.rowLen (i + 1) = μ.rowLen i := by
    by_contra hcon
    push Not at hcon
    refine hno (i, μ.rowLen i - 1) (mem_corners.mpr ((isCorner_def μ _).mpr ⟨?_, ?_, ?_⟩)) rfl
    · exact mem_iff_lt_rowLen.mpr (by omega)
    · simp only [mem_iff_lt_rowLen]; omega
    · simp only [mem_iff_lt_rowLen]; omega
  simp only [betaNumber_def] at hβ ⊢
  rcases hcase with h0 | h1
  · omega
  · rcases Nat.eq_zero_or_pos (μ.rowLen i) with h0 | h0
    · omega
    · have hmem : (i + 1, 0) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
      have := mem_iff_lt_colLen.mp hmem
      omega

end YoungDiagram

namespace TauCeti

open Finset Nat YoungDiagram

/-! ### The Frobenius determinant formula -/

/-- A row of the diagram carrying no corner contributes nothing to the lowering identity: either
its beta-number vanishes, or lowering that beta-number by one makes it agree with the next one,
which puts a zero factor in the product. -/
private theorem betaNumber_term_eq_zero {μ : YoungDiagram} {r i : ℕ} (hr : μ.colLen 0 ≤ r)
    (hi : i ∈ range r) (hno : ∀ c ∈ corners μ, c.1 ≠ i) :
    (μ.betaNumber r i : ℤ) *
        ∏ k ∈ range r, ∏ l ∈ Ico (k + 1) r,
          (Function.update (fun j => (μ.betaNumber r j : ℤ)) i ((μ.betaNumber r i : ℤ) - 1) k
            - Function.update (fun j => (μ.betaNumber r j : ℤ)) i
                ((μ.betaNumber r i : ℤ) - 1) l)
      = 0 := by
  by_cases hβ : μ.betaNumber r i = 0
  · rw [hβ]; simp
  obtain ⟨hlt, hsucc⟩ := betaNumber_succ_add_one_of_forall_ne hr (mem_range.mp hi) hβ hno
  have hinner : ∏ l ∈ Ico (i + 1) r,
      (Function.update (fun j => (μ.betaNumber r j : ℤ)) i ((μ.betaNumber r i : ℤ) - 1) i
        - Function.update (fun j => (μ.betaNumber r j : ℤ)) i
            ((μ.betaNumber r i : ℤ) - 1) l) = 0 := by
    refine Finset.prod_eq_zero (mem_Ico.mpr ⟨le_rfl, hlt⟩) ?_
    rw [Function.update_self, Function.update_of_ne (by omega)]
    omega
  rw [Finset.prod_eq_zero hi hinner, mul_zero]

/-- The rows of the corners inject into the rows inside the bound, and a row carrying no corner
contributes nothing, so a sum over the corners of a diagram is a sum over its rows. -/
private theorem sum_corners_eq_sum_range {μ : YoungDiagram} {r : ℕ} (hr : μ.colLen 0 ≤ r)
    (F : ℕ → ℤ) (hF : ∀ i ∈ range r, (∀ c ∈ corners μ, c.1 ≠ i) → F i = 0) :
    ∑ c ∈ corners μ, F c.1 = ∑ i ∈ range r, F i := by
  classical
  have hinj : ∀ c ∈ corners μ, ∀ d ∈ corners μ, c.1 = d.1 → c = d :=
    fun c hc d hd h => (mem_corners.mp hc).eq_of_fst_eq (mem_corners.mp hd) h
  rw [← Finset.sum_image hinj]
  refine Finset.sum_subset (fun i hi => ?_) fun i hi hni => ?_
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
    exact mem_range.mpr (((mem_corners.mp hc).fst_lt_colLen_zero).trans_le hr)
  · exact hF i hi fun c hc h => hni (Finset.mem_image.mpr ⟨c, hc, h⟩)

/-- The beta-numbers overshoot the number of cells by exactly `0 + 1 + ⋯ + (r - 1)`: the shifts
`r - 1 - i` of `YoungDiagram.sum_betaNumber` are a reflection of `0, 1, …, r - 1`. -/
private theorem sum_betaNumber_sub_sum_range (μ : YoungDiagram) {r : ℕ} (hr : μ.colLen 0 ≤ r) :
    (∑ i ∈ range r, (μ.betaNumber r i : ℤ)) - ∑ i ∈ range r, (i : ℤ) = (μ.card : ℤ) := by
  have hsum : ∑ i ∈ range r, μ.betaNumber r i = μ.card + ∑ i ∈ range r, i := by
    rw [← Finset.sum_range_reflect (fun j : ℕ => j) r,
      ← Fin.sum_univ_eq_sum_range (fun i => μ.betaNumber r i) r,
      ← Fin.sum_univ_eq_sum_range (fun i => r - 1 - i) r]
    exact μ.sum_betaNumber hr
  rw [← Nat.cast_sum, ← Nat.cast_sum, hsum]
  push_cast
  ring

/-- The induction hypothesis of `standardCount_mul_prod_factorial_betaNumber_aux` at a corner `c`
of `μ`, rescaled by the beta-number of the row of `c`. -/
private theorem standardCount_erase_mul_prod_factorial_betaNumber {n : ℕ}
    (ih : ∀ (μ : YoungDiagram) (r : ℕ), μ.card = n → μ.colLen 0 ≤ r →
      (standardCount μ : ℤ) * ∏ i ∈ range r, ((μ.betaNumber r i)! : ℤ)
        = (n ! : ℤ) * ∏ k ∈ range r, ∏ l ∈ Ico (k + 1) r,
            ((μ.betaNumber r k : ℤ) - (μ.betaNumber r l : ℤ)))
    {μ : YoungDiagram} {r : ℕ} (hcard : μ.card = n + 1) (hr : μ.colLen 0 ≤ r) {c : ℕ × ℕ}
    (hc : c ∈ corners μ) :
    (standardCount (μ.erase c) : ℤ) * ∏ i ∈ range r, ((μ.betaNumber r i) ! : ℤ)
      = (n ! : ℤ) * ((μ.betaNumber r c.1 : ℤ) *
          ∏ k ∈ range r, ∏ l ∈ Ico (k + 1) r,
            (Function.update (fun j => (μ.betaNumber r j : ℤ)) c.1
                ((μ.betaNumber r c.1 : ℤ) - 1) k
              - Function.update (fun j => (μ.betaNumber r j : ℤ)) c.1
                  ((μ.betaNumber r c.1 : ℤ) - 1) l)) := by
    have hcc : IsCorner μ c := mem_corners.mp hc
    have hb : 1 ≤ μ.betaNumber r c.1 := by
      rw [betaNumber_def, hcc.rowLen_eq_snd_add_one]; omega
    have hcard' : (μ.erase c).card = n := by have := hcc.card_erase; omega
    have hr' : (μ.erase c).colLen 0 ≤ r := by
      rw [hcc.colLen_erase]; split_ifs <;> omega
    -- the erased beta-numbers are the original ones with the corner's row lowered by one
    have hbeta : ∀ i, (((μ.erase c).betaNumber r i : ℕ) : ℤ)
        = Function.update (fun j => (μ.betaNumber r j : ℤ)) c.1
            ((μ.betaNumber r c.1 : ℤ) - 1) i := by
      intro i
      rcases eq_or_ne c.1 i with rfl | h
      · rw [hcc.betaNumber_erase r c.1, if_pos rfl, Function.update_self]
        omega
      · rw [hcc.betaNumber_erase r i, if_neg h, Function.update_of_ne (Ne.symm h)]
    -- `βᵢ ! = βᵢ * (βᵢ - 1) !` at the corner's row, and nothing changes elsewhere
    have hmem : c.1 ∈ range r := mem_range.mpr (hcc.fst_lt_colLen_zero.trans_le hr)
    have hfact : (μ.betaNumber r c.1 : ℤ) *
        ∏ i ∈ range r, (((μ.erase c).betaNumber r i) ! : ℤ)
          = ∏ i ∈ range r, ((μ.betaNumber r i) ! : ℤ) := by
      rw [← Finset.mul_prod_erase (range r) (fun i => (((μ.erase c).betaNumber r i) ! : ℤ)) hmem,
        ← Finset.mul_prod_erase (range r) (fun i => ((μ.betaNumber r i) ! : ℤ)) hmem,
        ← mul_assoc]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i hi => ?_)
      · rw [hcc.betaNumber_erase r c.1, if_pos rfl, ← Nat.cast_mul,
          Nat.mul_factorial_pred (by omega)]
      · rw [hcc.betaNumber_erase r i, if_neg (Ne.symm (Finset.ne_of_mem_erase hi))]
    rw [← hfact, ← mul_assoc, mul_comm ((standardCount (μ.erase c) : ℤ)), mul_assoc,
      ih (μ.erase c) r hcard' hr', ← mul_assoc, mul_comm ((μ.betaNumber r c.1 : ℤ)), mul_assoc]
    exact congrArg _ (congrArg _ (Finset.prod_congr rfl fun k _ =>
      Finset.prod_congr rfl fun l _ => by rw [hbeta k, hbeta l]))

/-- The inductive form of the Frobenius determinant formula, with the number of cells fixed so
that the corner recursion is an ordinary induction. -/
private theorem standardCount_mul_prod_factorial_betaNumber_aux (n : ℕ) :
    ∀ (μ : YoungDiagram) (r : ℕ), μ.card = n → μ.colLen 0 ≤ r →
      (standardCount μ : ℤ) * ∏ i ∈ range r, ((μ.betaNumber r i) ! : ℤ)
        = (n ! : ℤ) * ∏ k ∈ range r, ∏ l ∈ Ico (k + 1) r,
            ((μ.betaNumber r k : ℤ) - (μ.betaNumber r l : ℤ)) := by
  induction n with
  | zero =>
    intro μ r hcard hr
    have hcells : μ.cells = ∅ := Finset.card_eq_zero.mp hcard
    have hcol : μ.colLen 0 = 0 := by
      by_contra hc
      have hmem : (0, 0) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
      rw [← mem_cells, hcells] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    have hprod := YoungDiagram.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial μ hr
    rw [hcells, Finset.prod_empty, one_mul] at hprod
    rw [standardCount_eq_one_of_colLen_le_one (by omega), Nat.cast_one, one_mul,
      Nat.factorial_zero, Nat.cast_one, one_mul, ← cast_prod_betaNumber_sub, hprod, Nat.cast_prod]
  | succ n ih =>
    intro μ r hcard hr
    -- the induction hypothesis at each corner, rescaled by the beta-number of its row
    have hcorner := fun c hc ↦
      standardCount_erase_mul_prod_factorial_betaNumber ih hcard hr (c := c) hc
    have hzero : ∀ i ∈ range r, (∀ c ∈ corners μ, c.1 ≠ i) →
        (μ.betaNumber r i : ℤ) *
          ∏ k ∈ range r, ∏ l ∈ Ico (k + 1) r,
            (Function.update (fun j => (μ.betaNumber r j : ℤ)) i ((μ.betaNumber r i : ℤ) - 1) k
              - Function.update (fun j => (μ.betaNumber r j : ℤ)) i
                  ((μ.betaNumber r i : ℤ) - 1) l) = 0 :=
      fun i hi hno => betaNumber_term_eq_zero hr hi hno
    rw [standardCount_eq_sum_corners (by omega : 0 < μ.card), Nat.cast_sum, Finset.sum_mul,
      Finset.sum_congr rfl hcorner, ← Finset.mul_sum,
      sum_corners_eq_sum_range hr _ hzero,
      TauCeti.sum_mul_prod_sub_update_sub_one r fun j => (μ.betaNumber r j : ℤ),
      sum_betaNumber_sub_sum_range μ hr, hcard]
    rw [Nat.factorial_succ]
    push_cast
    ring

/-- **The Frobenius determinant formula** for the number `f^μ` of standard Young tableaux of shape
`μ`: for any bound `r` on the number of rows, `f^μ` times the product of the factorials of the
beta-numbers is `μ.card !` times the product of their differences over the ordered pairs of rows.

The differences are differences of natural numbers, and are truncated at no ordered pair: the
beta-numbers strictly decrease across `k < l < r`.

This is the multiplicative form of `f^μ = n ! * ∏_{k < l} (β_k - β_l) / ∏_k β_k !`, and carries no
division obligation. -/
theorem standardCount_mul_prod_factorial_betaNumber (μ : YoungDiagram) {r : ℕ}
    (hr : μ.colLen 0 ≤ r) :
    standardCount μ * ∏ i ∈ range r, (μ.betaNumber r i) !
      = μ.card ! * ∏ k ∈ range r, ∏ l ∈ Ico (k + 1) r,
          (μ.betaNumber r k - μ.betaNumber r l) := by
  have h := standardCount_mul_prod_factorial_betaNumber_aux μ.card μ r rfl hr
  rw [← cast_prod_betaNumber_sub] at h
  exact_mod_cast h

/-! ### The hook-length formula -/

/-- **The multiplicative hook-length formula.** The number of standard Young tableaux of shape `μ`,
times the product of the hook lengths of the cells of `μ`, is the factorial of the number of cells.

The quotient form `f^μ = μ.card ! / ∏ hooks` is derived from it below, in
`TauCeti.standardCount_eq_factorial_div_prod_hookLength`. -/
theorem standardCount_mul_prod_hookLength (μ : YoungDiagram) :
    standardCount μ * ∏ c ∈ μ.cells, YoungDiagram.hookLength μ c = μ.card ! := by
  obtain ⟨r, hr⟩ : ∃ r, μ.colLen 0 ≤ r := ⟨μ.colLen 0, le_rfl⟩
  have hV : 0 < ∏ k ∈ range r, ∏ l ∈ Ico (k + 1) r, (μ.betaNumber r k - μ.betaNumber r l) :=
    Finset.prod_pos fun k _ => Finset.prod_pos fun l hl => by
      rw [mem_Ico] at hl
      have := μ.betaNumber_lt_betaNumber (i := k) (j := l) (by omega) hl.2
      omega
  have hhook := YoungDiagram.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial μ hr
  refine Nat.eq_of_mul_eq_mul_right hV ?_
  rw [mul_assoc, hhook]
  exact standardCount_mul_prod_factorial_betaNumber μ hr

/-! ### The quotient form -/

/-- **The hook-length formula in quotient form**: the number of standard Young tableaux of shape
`μ` is `μ.card !` divided by the product of the hook lengths.

The division is exact: the product of the hook lengths divides `μ.card !`, by
`YoungDiagram.prod_hookLength_dvd_factorial`. -/
theorem standardCount_eq_factorial_div_prod_hookLength (μ : YoungDiagram) :
    standardCount μ = μ.card ! / ∏ c ∈ μ.cells, YoungDiagram.hookLength μ c :=
  (Nat.div_eq_of_eq_mul_left μ.prod_hookLength_pos
    (standardCount_mul_prod_hookLength μ).symm).symm

/-- **The hook-length formula over a semifield of characteristic zero**, in the familiar quotient
form `f^μ = n ! / ∏ hooks`.  The denominator is nonzero because every hook length is positive. -/
theorem cast_standardCount_eq_factorial_div_prod_hookLength {K : Type*} [Semifield K] [CharZero K]
    (μ : YoungDiagram) :
    (standardCount μ : K) = (μ.card ! : K) / ∏ c ∈ μ.cells, (YoungDiagram.hookLength μ c : K) := by
  have hp : (∏ c ∈ μ.cells, (YoungDiagram.hookLength μ c : K)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact_mod_cast μ.prod_hookLength_pos.ne'
  rw [eq_div_iff hp, ← Nat.cast_prod, ← Nat.cast_mul, standardCount_mul_prod_hookLength]

/-- **The hook-length formula solved for the hook product**: dividing `n !` by the number `f^μ` of
standard Young tableaux of shape `μ` returns the product of the hook lengths.  This is the
companion of `TauCeti.cast_standardCount_eq_factorial_div_prod_hookLength`, dividing the
multiplicative formula through by the other factor; the divisor `f^μ` is nonzero because every
shape has a standard Young tableau. -/
theorem cast_factorial_div_standardCount_eq_prod_hookLength {K : Type*} [Semifield K] [CharZero K]
    (μ : YoungDiagram) :
    (μ.card ! : K) / (standardCount μ : K)
      = ∏ c ∈ μ.cells, (YoungDiagram.hookLength μ c : K) := by
  have hne : (standardCount μ : K) ≠ 0 := Nat.cast_ne_zero.mpr (standardCount_ne_zero μ)
  rw [div_eq_iff hne, ← Nat.cast_prod, ← Nat.cast_mul, mul_comm,
    standardCount_mul_prod_hookLength]

end TauCeti

namespace YoungDiagram

open Finset Nat

/-- **The product of the hook lengths divides `n !`**, the cofactor being the number `f^μ` of
standard Young tableaux of the shape.  This is the divisibility that makes the quotient form
`TauCeti.standardCount_eq_factorial_div_prod_hookLength` of the hook-length formula an exact
identity rather than a truncated one. -/
theorem prod_hookLength_dvd_factorial (μ : YoungDiagram) :
    (∏ c ∈ μ.cells, hookLength μ c) ∣ μ.card ! :=
  ⟨TauCeti.standardCount μ, by rw [← TauCeti.standardCount_mul_prod_hookLength μ, mul_comm]⟩

end YoungDiagram
end

namespace A079402

open Finset OMA.S_oeis_a079402 OrderDual

section Chains

variable {N : ℕ} {β : Type*} [LinearOrder β]

/-- The increasing runs of `f` whose last index is `i`. -/
noncomputable def chains (f : Fin N → β) (i : Fin N) : Finset (Finset (Fin N)) := by
  classical
  exact univ.filter fun S => i ∈ S ∧ (∀ x ∈ S, x ≤ i) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y

theorem mem_chains {f : Fin N → β} {i : Fin N} {S : Finset (Fin N)} :
    S ∈ chains f i ↔ i ∈ S ∧ (∀ x ∈ S, x ≤ i) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y := by
  unfold chains
  simp

/-- The length of the longest increasing run of `f` that ends at `i`. -/
noncomputable def lis (f : Fin N → β) (i : Fin N) : ℕ := (chains f i).sup card

theorem card_le_lis {f : Fin N → β} {i : Fin N} {S : Finset (Fin N)} (h : S ∈ chains f i) :
    S.card ≤ lis f i :=
  le_sup (f := card) h

theorem singleton_mem_chains (f : Fin N → β) (i : Fin N) : {i} ∈ chains f i :=
  mem_chains.2 ⟨mem_singleton_self i, by simp, by simp⟩

theorem one_le_lis (f : Fin N → β) (i : Fin N) : 1 ≤ lis f i := by
  simpa using card_le_lis (singleton_mem_chains f i)

theorem exists_card_eq_lis (f : Fin N → β) (i : Fin N) :
    ∃ S ∈ chains f i, S.card = lis f i := by
  obtain ⟨S, hS, h⟩ := exists_mem_eq_sup _ ⟨_, singleton_mem_chains f i⟩ card
  exact ⟨S, hS, h.symm⟩

theorem lis_lt_lis {f : Fin N → β} {i j : Fin N} (hij : i < j) (hf : f i < f j) :
    lis f i < lis f j := by
  obtain ⟨S, hS, hc⟩ := exists_card_eq_lis f i
  obtain ⟨hiS, hle, hch⟩ := mem_chains.1 hS
  have hj : j ∉ S := fun h => absurd (hle j h) (not_le.2 hij)
  have key : ∀ x ∈ S, f x < f j := fun x hx => by
    rcases (hle x hx).lt_or_eq with h | rfl
    · exact (hch x hx i hiS h).trans hf
    · exact hf
  have hmem : insert j S ∈ chains f j := by
    refine mem_chains.2 ⟨mem_insert_self j S, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rcases mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · exact (hle x hx).trans hij.le
    · rcases mem_insert.1 hy with hyj | hy
      · subst hyj
        rcases mem_insert.1 hx with hxj | hx
        · exact absurd (hxj ▸ hxy) (lt_irrefl _)
        · exact key x hx
      · rcases mem_insert.1 hx with hxj | hx
        · exact absurd hxy (not_lt.2 (hxj ▸ ((hle y hy).trans hij.le)))
        · exact hch x hx y hy hxy
  have := card_le_lis hmem
  rw [card_insert_of_notMem hj, hc] at this
  omega

theorem exists_strictMono_of_chain {f : Fin N → β} {S : Finset (Fin N)}
    (hch : ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y) {m : ℕ} (hm : m ≤ S.card) :
    ∃ s : Fin m → Fin N, StrictMono s ∧ StrictMono (f ∘ s) := by
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq hm
  refine ⟨T.orderEmbOfFin hT, (T.orderEmbOfFin hT).strictMono, fun a b hab => ?_⟩
  exact hch _ (hTS (T.orderEmbOfFin_mem hT a)) _ (hTS (T.orderEmbOfFin_mem hT b))
    ((T.orderEmbOfFin hT).strictMono hab)

theorem lis_ge_of_strictMono {m : ℕ} {f : Fin N → β} {s : Fin (m + 1) → Fin N}
    (hs : StrictMono s) (hfs : StrictMono (f ∘ s)) : m + 1 ≤ lis f (s (Fin.last m)) := by
  classical
  have hmem : univ.image s ∈ chains f (s (Fin.last m)) := by
    refine mem_chains.2 ⟨mem_image_of_mem s (mem_univ _), fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      exact hs.monotone (Fin.le_last a)
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      obtain ⟨b, -, rfl⟩ := mem_image.1 hy
      exact hfs (hs.lt_iff_lt.1 hxy)
  have := card_le_lis hmem
  rwa [card_image_of_injective _ hs.injective, card_univ, Fintype.card_fin] at this

/-- In a monotone bijective filling `P` of the `n × n` grid whose `f`-values increase down
columns and decrease along rows, the longest increasing run ending at `P p` has length
`p.1 + 1`. -/
theorem lis_apply_eq {n : ℕ} (P : Fin n × Fin n ≃ Fin N) (hP : Monotone P) (f : Fin N → β)
    (hf : Function.Injective f)
    (H : ∀ p q : Fin n × Fin n, p.1 ≤ q.1 → q.2 ≤ p.2 → f (P p) ≤ f (P q))
    (p : Fin n × Fin n) : lis f (P p) = p.1 + 1 := by
  classical
  have K : ∀ x y : Fin N, x < y → f x < f y → (P.symm x).1 < (P.symm y).1 := by
    intro x y hxy hfxy
    by_contra h
    push Not at h
    rcases le_or_gt (P.symm y).2 (P.symm x).2 with h2 | h2
    · have := hP (Prod.le_def.2 ⟨h, h2⟩)
      simp only [Equiv.apply_symm_apply] at this
      exact absurd hxy (not_lt.2 this)
    · have := H (P.symm y) (P.symm x) h h2.le
      simp only [Equiv.apply_symm_apply] at this
      exact absurd hfxy (not_lt.2 this)
  apply le_antisymm
  · apply Finset.sup_le
    intro S hS
    obtain ⟨hiS, hle, hch⟩ := mem_chains.1 hS
    calc S.card ≤ (Iic p.1).card := by
          refine card_le_card_of_injOn (fun x => (P.symm x).1) (fun x hx => ?_) ?_
          · simp only [mem_coe, mem_Iic]
            rcases (hle x hx).lt_or_eq with h | rfl
            · have := K x (P p) h (hch x hx (P p) hiS h)
              rw [Equiv.symm_apply_apply] at this
              exact this.le
            · simp
          · intro x hx y hy hxy
            by_contra hne
            rcases lt_or_gt_of_ne hne with h | h
            · exact (K x y h (hch x hx y hy h)).ne hxy
            · exact (K y x h (hch y hy x hx h)).ne hxy.symm
      _ = p.1 + 1 := Fin.card_Iic p.1
  · have hinj : Function.Injective fun k : Fin n => P (k, p.2) := fun a b h => by
      simpa using P.injective h
    have hS : (Iic p.1).image (fun k => P (k, p.2)) ∈ chains f (P p) := by
      refine mem_chains.2 ⟨mem_image.2 ⟨p.1, mem_Iic.2 le_rfl, rfl⟩, fun x hx => ?_,
        fun x hx y hy hxy => ?_⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
        exact hP (Prod.le_def.2 ⟨mem_Iic.1 hk, le_rfl⟩)
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hx
        obtain ⟨b, -, rfl⟩ := mem_image.1 hy
        have hab : a < b := by
          by_contra h
          push Not at h
          exact absurd hxy (not_lt.2 (hP (Prod.le_def.2 ⟨h, le_rfl⟩)))
        exact lt_of_le_of_ne (H _ _ hab.le le_rfl) fun h => hab.ne (hinj (hf h))
    have := card_le_lis hS
    rwa [card_image_of_injective _ hinj, Fin.card_Iic] at this

end Chains

section Square

variable {n : ℕ}

/-- Monotone bijective fillings of the `n × n` grid by `0, …, n * n - 1`. -/
abbrev Tab (n : ℕ) : Type := {T : Fin n × Fin n ≃ Fin (n * n) // Monotone T}

variable (σ : Equiv.Perm (Fin (n * n))) (hσ : ¬HasLongMonotoneSubsequence n fun i => σ i)


theorem lis_le (hσ : ¬HasLongMonotoneSubsequence n fun i => σ i) (i : Fin (n * n)) :
    lis (fun k => σ k) i ≤ n := by
  by_contra h
  push Not at h
  obtain ⟨S, hS, hc⟩ := exists_card_eq_lis (fun k => σ k) i
  obtain ⟨s, hs, hfs⟩ := exists_strictMono_of_chain (mem_chains.1 hS).2.2 (m := n + 1) (by omega)
  exact hσ ⟨s, hs, Or.inl hfs⟩

theorem lisD_le (hσ : ¬HasLongMonotoneSubsequence n fun i => σ i) (i : Fin (n * n)) :
    lis (fun k => toDual (σ k)) i ≤ n := by
  by_contra h
  push Not at h
  obtain ⟨S, hS, hc⟩ := exists_card_eq_lis (fun k => toDual (σ k)) i
  obtain ⟨s, hs, hfs⟩ := exists_strictMono_of_chain (mem_chains.1 hS).2.2 (m := n + 1) (by omega)
  exact hσ ⟨s, hs, Or.inr fun a b hab => toDual_lt_toDual.1 (hfs hab)⟩

/-- The grid cell of a position: its longest increasing and decreasing runs, less one. -/
noncomputable def lab (i : Fin (n * n)) : Fin n × Fin n :=
  (⟨lis (fun k => σ k) i - 1, by
      have := lis_le σ hσ i
      have := one_le_lis (fun k => σ k) i
      omega⟩,
    ⟨lis (fun k => toDual (σ k)) i - 1, by
      have := lisD_le σ hσ i
      have := one_le_lis (fun k => toDual (σ k)) i
      omega⟩)

theorem lab_fst (i : Fin (n * n)) : ((lab σ hσ i).1 : ℕ) + 1 = lis (fun k => σ k) i := by
  have := one_le_lis (fun k => σ k) i
  simp only [lab]
  omega

theorem lab_snd (i : Fin (n * n)) :
    ((lab σ hσ i).2 : ℕ) + 1 = lis (fun k => toDual (σ k)) i := by
  have := one_le_lis (fun k => toDual (σ k)) i
  simp only [lab]
  omega

theorem lab_injective : Function.Injective (lab σ hσ) := by
  intro i j h
  have e1 : lis (fun k => σ k) i = lis (fun k => σ k) j := by
    rw [← lab_fst σ hσ, ← lab_fst σ hσ, h]
  have e2 : lis (fun k => toDual (σ k)) i = lis (fun k => toDual (σ k)) j := by
    rw [← lab_snd σ hσ, ← lab_snd σ hσ, h]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hij
  · rcases lt_or_gt_of_ne (σ.injective.ne hne) with hv | hv
    · exact (lis_lt_lis (f := fun k => σ k) hij hv).ne e1
    · exact (lis_lt_lis (f := fun k => toDual (σ k)) hij (toDual_lt_toDual.2 hv)).ne e2
  · rcases lt_or_gt_of_ne (σ.injective.ne hne) with hv | hv
    · exact (lis_lt_lis (f := fun k => toDual (σ k)) hij (toDual_lt_toDual.2 hv)).ne e2.symm
    · exact (lis_lt_lis (f := fun k => σ k) hij hv).ne e1.symm

noncomputable def labEquiv : Fin (n * n) ≃ Fin n × Fin n :=
  Equiv.ofBijective (lab σ hσ)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨lab_injective σ hσ, by simp⟩)

theorem labEquiv_apply (i : Fin (n * n)) : labEquiv σ hσ i = lab σ hσ i := rfl

theorem posTab_mono : Monotone (labEquiv σ hσ).symm := by
  intro p q hpq
  by_contra h
  push Not at h
  have hp : lab σ hσ ((labEquiv σ hσ).symm p) = p := (labEquiv σ hσ).apply_symm_apply p
  have hq : lab σ hσ ((labEquiv σ hσ).symm q) = q := (labEquiv σ hσ).apply_symm_apply q
  have h1 := (Prod.le_def.1 hpq).1
  have h2 := (Prod.le_def.1 hpq).2
  rw [Fin.le_iff_val_le_val] at h1 h2
  rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with hv | hv
  · have := lis_lt_lis (f := fun k => σ k) h hv
    rw [← lab_fst σ hσ, ← lab_fst σ hσ, hp, hq] at this
    omega
  · have := lis_lt_lis (f := fun k => toDual (σ k)) h (toDual_lt_toDual.2 hv)
    rw [← lab_snd σ hσ, ← lab_snd σ hσ, hp, hq] at this
    omega

/-- The values of `σ` read on the grid, with the columns in reverse order. -/
noncomputable def valEquiv : Fin n × Fin n ≃ Fin (n * n) :=
  (Equiv.prodCongr (Equiv.refl _) Fin.revPerm).trans (((labEquiv σ hσ).symm).trans σ)

theorem valEquiv_apply (p : Fin n × Fin n) :
    valEquiv σ hσ p = σ ((labEquiv σ hσ).symm (p.1, p.2.rev)) := by
  rfl

theorem valTab_mono : Monotone (valEquiv σ hσ) := by
  intro p q hpq
  rw [valEquiv_apply, valEquiv_apply]
  by_contra h
  push Not at h
  set i := (labEquiv σ hσ).symm (p.1, p.2.rev)
  set j := (labEquiv σ hσ).symm (q.1, q.2.rev)
  have hi : lab σ hσ i = (p.1, p.2.rev) := (labEquiv σ hσ).apply_symm_apply _
  have hj : lab σ hσ j = (q.1, q.2.rev) := (labEquiv σ hσ).apply_symm_apply _
  have h1 := (Prod.le_def.1 hpq).1
  have h2 := (Prod.le_def.1 hpq).2
  rw [Fin.le_iff_val_le_val] at h1 h2
  rcases lt_trichotomy i j with hij | hij | hij
  · have := lis_lt_lis (f := fun k => toDual (σ k)) hij (toDual_lt_toDual.2 h)
    rw [← lab_snd σ hσ, ← lab_snd σ hσ, hi, hj] at this
    simp only [Fin.val_rev] at this
    have := p.2.isLt
    have := q.2.isLt
    omega
  · rw [hij] at h
    exact lt_irrefl _ h
  · have := lis_lt_lis (f := fun k => σ k) hij h
    rw [← lab_fst σ hσ, ← lab_fst σ hσ, hi, hj] at this
    dsimp only at this
    omega

end Square

section Inverse

variable {n : ℕ} (P Q : Tab n)

/-- The permutation sending the grid position `P c` to the value `Q (c.1, rev c.2)`. -/
def perm : Equiv.Perm (Fin (n * n)) :=
  (P.1.symm.trans (Equiv.prodCongr (Equiv.refl _) Fin.revPerm)).trans Q.1

theorem perm_apply (p : Fin n × Fin n) : perm P Q (P.1 p) = Q.1 (p.1, p.2.rev) := by
  simp [perm, Prod.map]

theorem perm_le (p q : Fin n × Fin n) (h1 : p.1 ≤ q.1) (h2 : q.2 ≤ p.2) :
    perm P Q (P.1 p) ≤ perm P Q (P.1 q) := by
  rw [perm_apply, perm_apply]
  exact Q.2 (Prod.le_def.2 ⟨h1, Fin.rev_le_rev.2 h2⟩)

theorem lis_perm (p : Fin n × Fin n) : lis (fun k => perm P Q k) (P.1 p) = p.1 + 1 :=
  lis_apply_eq P.1 P.2 _ (perm P Q).injective (perm_le P Q) p

theorem lisD_perm (p : Fin n × Fin n) :
    lis (fun k => toDual (perm P Q k)) (P.1 p) = p.2 + 1 := by
  have hmono : Monotone ((Equiv.prodComm _ _).trans P.1) := fun a b h =>
    P.2 (Prod.swap_le_swap.2 h)
  have := lis_apply_eq ((Equiv.prodComm _ _).trans P.1) hmono (fun k => toDual (perm P Q k))
    (toDual.injective.comp (perm P Q).injective)
    (fun a b h1 h2 => toDual_le_toDual.2 (perm_le P Q (b.2, b.1) (a.2, a.1) h2 h1)) (p.2, p.1)
  simpa using this

theorem perm_avoids : ¬HasLongMonotoneSubsequence n fun i => perm P Q i := by
  rintro ⟨s, hs, h | h⟩
  · have h1 := lis_ge_of_strictMono hs h
    have h2 := lis_perm P Q (P.1.symm (s (Fin.last n)))
    rw [Equiv.apply_symm_apply] at h2
    have := (P.1.symm (s (Fin.last n))).1.isLt
    omega
  · have h1 := lis_ge_of_strictMono (f := fun k => toDual (perm P Q k)) hs
      fun a b hab => toDual_lt_toDual.2 (h hab)
    have h2 := lisD_perm P Q (P.1.symm (s (Fin.last n)))
    rw [Equiv.apply_symm_apply] at h2
    have := (P.1.symm (s (Fin.last n))).2.isLt
    omega

theorem lab_perm (p : Fin n × Fin n) : lab (perm P Q) (perm_avoids P Q) (P.1 p) = p := by
  have h1 := lab_fst (perm P Q) (perm_avoids P Q) (P.1 p)
  have h2 := lab_snd (perm P Q) (perm_avoids P Q) (P.1 p)
  rw [lis_perm] at h1
  rw [lisD_perm] at h2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem labEquiv_perm : labEquiv (perm P Q) (perm_avoids P Q) = P.1.symm := by
  ext x : 1
  rw [labEquiv_apply, ← P.1.apply_symm_apply x, lab_perm, Equiv.symm_apply_apply]

end Inverse

/-- Avoiding permutations correspond to pairs of monotone grid fillings. -/
noncomputable def equivTab (n : ℕ) :
    {σ : Equiv.Perm (Fin (n * n)) // ¬HasLongMonotoneSubsequence n fun i => σ i} ≃ Tab n × Tab n where
  toFun σ := (⟨(labEquiv σ.1 σ.2).symm, posTab_mono σ.1 σ.2⟩, ⟨valEquiv σ.1 σ.2, valTab_mono σ.1 σ.2⟩)
  invFun PQ := ⟨perm PQ.1 PQ.2, perm_avoids PQ.1 PQ.2⟩
  left_inv σ := by
    apply Subtype.ext
    ext i : 1
    simp [perm, valEquiv, Prod.map]
  right_inv PQ := by
    obtain ⟨P, Q⟩ := PQ
    have hP := labEquiv_perm P Q
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [hP, Equiv.symm_symm]
    · ext p : 1
      simp only [valEquiv_apply, hP, Equiv.symm_symm, perm_apply, Fin.rev_rev]

theorem card_avoiding (n : ℕ) : Nat.card (AvoidingPermutations n) = Nat.card (Tab n) ^ 2 := by
  rw [show AvoidingPermutations n =
      {σ : Equiv.Perm (Fin (n * n)) // ¬HasLongMonotoneSubsequence n fun i => σ i} from rfl,
    Nat.card_congr (equivTab n), Nat.card_prod, sq]

end A079402

namespace A079402

open Finset TauCeti

/-- The `n × n` square Young diagram. -/
def sq (n : ℕ) : YoungDiagram where
  cells := range n ×ˢ range n
  isLowerSet := by
    intro a b hba ha
    simp only [mem_coe, mem_product, mem_range] at ha ⊢
    exact ⟨lt_of_le_of_lt (Prod.le_def.1 hba).1 ha.1, lt_of_le_of_lt (Prod.le_def.1 hba).2 ha.2⟩

theorem mem_sq {n : ℕ} {c : ℕ × ℕ} : c ∈ sq n ↔ c.1 < n ∧ c.2 < n := by
  show c ∈ range n ×ˢ range n ↔ _
  simp

theorem card_sq (n : ℕ) : (sq n).card = n * n := by
  show (range n ×ˢ range n).card = n * n
  simp

/-- The cells of the square, as pairs of coordinates. -/
def cellEquiv (n : ℕ) : (sq n).cells ≃ Fin n × Fin n where
  toFun c := (⟨c.1.1, (mem_sq.1 c.2).1⟩, ⟨c.1.2, (mem_sq.1 c.2).2⟩)
  invFun p := ⟨(p.1, p.2), mem_sq.2 ⟨p.1.2, p.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem syt_mono {n : ℕ} (S : StandardYoungTableau (sq n)) {a b c d : ℕ} (h1 : a ≤ c)
    (h2 : b ≤ d) (ha : (a, b) ∈ (sq n).cells) (hc : (c, d) ∈ (sq n).cells) :
    S.toTableau ⟨(a, b), ha⟩ ≤ S.toTableau ⟨(c, d), hc⟩ := by
  have hm : (a, d) ∈ sq n := mem_sq.2 ⟨lt_of_le_of_lt h1 (mem_sq.1 hc).1, (mem_sq.1 hc).2⟩
  have s1 : S.toTableau ⟨(a, b), ha⟩ ≤ S.toTableau ⟨(a, d), hm⟩ := by
    rcases h2.lt_or_eq with h | rfl
    · exact (S.row_strict' h hm).le
    · exact le_rfl
  have s2 : S.toTableau ⟨(a, d), hm⟩ ≤ S.toTableau ⟨(c, d), hc⟩ := by
    rcases h1.lt_or_eq with h | rfl
    · exact (S.col_strict' h hc).le
    · exact le_rfl
  exact s1.trans s2

variable {n : ℕ}

/-- A monotone grid filling as a standard Young tableau of the square. -/
def toSYT (T : Tab n) : StandardYoungTableau (sq n) where
  toTableau := (cellEquiv n).trans (T.1.trans (finCongr (card_sq n).symm))
  row_strict' h hcell := by
    have hs : StrictMono T.1 := T.2.strictMono_of_injective T.1.injective
    simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_lt_cast]
    apply hs
    rw [Prod.lt_iff]
    exact Or.inr ⟨le_rfl, h⟩
  col_strict' h hcell := by
    have hs : StrictMono T.1 := T.2.strictMono_of_injective T.1.injective
    simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_lt_cast]
    apply hs
    rw [Prod.lt_iff]
    exact Or.inl ⟨h, le_rfl⟩

/-- A standard Young tableau of the square as a monotone grid filling. -/
def ofSYT (S : StandardYoungTableau (sq n)) : Tab n :=
  ⟨(cellEquiv n).symm.trans (S.toTableau.trans (finCongr (card_sq n))), by
    intro p q hpq
    simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_le_cast]
    exact syt_mono S (a := p.1) (b := p.2) (c := q.1) (d := q.2) (Prod.le_def.1 hpq).1
      (Prod.le_def.1 hpq).2 _ _⟩

def tabEquiv (n : ℕ) : Tab n ≃ StandardYoungTableau (sq n) where
  toFun := toSYT
  invFun := ofSYT
  left_inv T := by
    apply Subtype.ext
    ext p : 1
    simp [toSYT, ofSYT]
  right_inv S := by
    apply StandardYoungTableau.toTableau_injective
    ext c : 1
    simp [toSYT, ofSYT]

theorem card_tab (n : ℕ) : Nat.card (Tab n) = standardCount (sq n) := by
  rw [standardCount_def, Nat.card_congr (tabEquiv n), Nat.card_eq_fintype_card]

theorem rowLen_sq {i : ℕ} (hi : i < n) : (sq n).rowLen i = n := by
  have key : ∀ j, j < (sq n).rowLen i ↔ j < n := fun j => by
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_sq]
    simp [hi]
  exact le_antisymm (not_lt.1 fun h => lt_irrefl n ((key n).1 h))
    (not_lt.1 fun h => lt_irrefl _ ((key _).2 h))

theorem colLen_sq {j : ℕ} (hj : j < n) : (sq n).colLen j = n := by
  have key : ∀ i, i < (sq n).colLen j ↔ i < n := fun i => by
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_sq]
    simp [hj]
  exact le_antisymm (not_lt.1 fun h => lt_irrefl n ((key n).1 h))
    (not_lt.1 fun h => lt_irrefl _ ((key _).2 h))

theorem prod_hook_sq (n : ℕ) :
    ∏ c ∈ (sq n).cells, YoungDiagram.hookLength (sq n) c =
      ∏ i ∈ range n, ∏ j ∈ range n, (i + j + 1) := by
  rw [show (sq n).cells = range n ×ˢ range n from rfl, prod_product, ← prod_range_reflect]
  refine prod_congr rfl fun i hi => ?_
  rw [← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  simp only [YoungDiagram.hookLength_def, YoungDiagram.armLength_def,
    YoungDiagram.legLength_def]
  rw [rowLen_sq (i := n - 1 - i) (by omega), colLen_sq (j := n - 1 - j) (by omega)]
  omega

theorem fact_mul_prod (i : ℕ) : ∀ m, Nat.factorial i * ∏ j ∈ range m, (i + j + 1) = Nat.factorial (i + m)
  | 0 => by simp
  | m + 1 => by
    rw [prod_range_succ, ← mul_assoc, fact_mul_prod i m, show i + (m + 1) = i + m + 1 by omega,
      Nat.factorial_succ]
    ring

theorem hook_mul (n : ℕ) :
    (∏ i ∈ range n, ∏ j ∈ range n, (i + j + 1)) * ∏ k ∈ range n, Nat.factorial k =
      ∏ k ∈ range n, Nat.factorial (n + k) := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_comm, fact_mul_prod, add_comm]

end A079402

theorem OMA.solution : type_of% @OMA.S_oeis_a079402.main := by
  intro n
  have h1 := TauCeti.standardCount_mul_prod_hookLength (A079402.sq n)
  rw [A079402.prod_hook_sq, A079402.card_sq] at h1
  rw [A079402.card_avoiding, A079402.card_tab, ← A079402.hook_mul n, ← h1]
  ring
