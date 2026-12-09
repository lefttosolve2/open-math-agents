import OMAReductions.R_oeis_a116473_R1
import Mathlib

/-!
# Subpartitions of the shape (w,b,1^(t−1))

Credit: @follperson with OpenAI Codex for connecting the counting recurrences and proving the dimensions.
This proves the exact constructive leaf proposed by @minimumnz in
https://github.com/lefttosolve2/open-math-agents/blob/f42701579921381e359230a436d0bb805d48403e/reductions/oeis-a116473.R1.lean
The first-row Young-diagram decomposition is reused from @hhe48203-ctrl; the
list enumeration and two-row arithmetic formula are reused from @jh005479-sudo.
Their immutable source permalinks accompany the corresponding sections below.
The added bridge identifies the two count recurrences, derives the requested
identity, and verifies the width and height of the same explicit diagram.
-/


/-!
First-row decomposition and counting bridge reused from @hhe48203-ctrl:
https://github.com/hhe48203-ctrl/open-math-agents/blob/b1c0c3e9d154730cf32d44fa0c541c9acca10f0d/research/oeis-a116473.lean
-/

namespace A116473FirstRow

open BigOperators

private def shiftRows : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun p := (p.1 + 1, p.2)
  inj' := by
    rintro ⟨i, j⟩ ⟨k, l⟩ e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨Nat.add_right_cancel e.1, e.2⟩

@[simp] private theorem shiftRows_apply (p : ℕ × ℕ) : shiftRows p = (p.1 + 1, p.2) := rfl

noncomputable def dropFirstRow (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.preimage shiftRows shiftRows.injective.injOn
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨k, l⟩ e hp
    simp only [Finset.mem_coe, Finset.mem_preimage, shiftRows_apply,
      YoungDiagram.mem_cells] at hp ⊢
    exact μ.up_left_mem (Nat.add_le_add_right e.1 1) e.2 hp

@[simp] theorem mem_dropFirstRow {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ dropFirstRow μ ↔ (i + 1, j) ∈ μ := by
  change (i, j) ∈ μ.cells.preimage shiftRows shiftRows.injective.injOn ↔ _
  simp

theorem rowLen_mono {ν μ : YoungDiagram} (h : ν ≤ μ) (i : ℕ) :
    ν.rowLen i ≤ μ.rowLen i := by
  apply Nat.le_of_not_gt
  intro hl
  have hx : (i, μ.rowLen i) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr hl
  exact (lt_irrefl _ : ¬ μ.rowLen i < μ.rowLen i)
    (YoungDiagram.mem_iff_lt_rowLen.mp (h hx))

/-- Prepend a first row at least as wide as `μ`. -/
def prependRow (w : ℕ) (μ : YoungDiagram) (hw : μ.rowLen 0 ≤ w) : YoungDiagram where
  cells := ({0} : Finset ℕ).product (Finset.range w) ∪ μ.cells.map shiftRows
  isLowerSet := by
    rintro ⟨k, l⟩ ⟨i, j⟩ h hk
    change (k, l) ∈ ({0} : Finset ℕ).product (Finset.range w) ∪ μ.cells.map shiftRows at hk
    change (i, j) ∈ ({0} : Finset ℕ).product (Finset.range w) ∪ μ.cells.map shiftRows
    apply Finset.mem_union.mpr
    rcases Finset.mem_union.mp hk with htop | hbottom
    · obtain ⟨hr, hc⟩ := Finset.mem_product.mp htop
      have hk0 : k = 0 := Finset.mem_singleton.mp hr
      have hi : i = 0 := Nat.eq_zero_of_le_zero (hk0 ▸ h.1)
      exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hi,
        Finset.mem_range.mpr (lt_of_le_of_lt h.2 (Finset.mem_range.mp hc))⟩)
    · obtain ⟨⟨k', l'⟩, hkl, e⟩ := Finset.mem_map.mp hbottom
      simp only [shiftRows_apply, Prod.mk.injEq] at e
      have hrow : l' < μ.rowLen k' := YoungDiagram.mem_iff_lt_rowLen.mp hkl
      have hc : j ≤ l' := e.2 ▸ h.2
      cases i with
      | zero =>
        exact Or.inl (Finset.mem_product.mpr ⟨by simp, Finset.mem_range.mpr
          ((lt_of_le_of_lt hc hrow).trans_le ((μ.rowLen_anti 0 k' (Nat.zero_le _)).trans hw))⟩)
      | succ i =>
        have hr : i ≤ k' := by have hk' := h.1; simpa [← e.1] using hk'
        exact Or.inr (Finset.mem_map.mpr ⟨(i, j), μ.up_left_mem hr hc hkl, rfl⟩)

@[simp] theorem mem_prependRow_zero {μ : YoungDiagram} {w j : ℕ} {hw : μ.rowLen 0 ≤ w} :
    (0, j) ∈ prependRow w μ hw ↔ j < w := by
  change (0, j) ∈ (({0} : Finset ℕ).product (Finset.range w) ∪ μ.cells.map shiftRows) ↔ _
  simp [Finset.mem_map]

@[simp] theorem mem_prependRow_succ {μ : YoungDiagram} {w i j : ℕ} {hw : μ.rowLen 0 ≤ w} :
    (i + 1, j) ∈ prependRow w μ hw ↔ (i, j) ∈ μ := by
  change (i + 1, j) ∈ (({0} : Finset ℕ).product (Finset.range w) ∪ μ.cells.map shiftRows) ↔ _
  simp [Finset.mem_map, Prod.exists]

@[simp] theorem rowLen_prependRow (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    (prependRow w μ hw).rowLen 0 = w := by
  apply le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    have hm : (0, w) ∈ prependRow w μ hw := YoungDiagram.mem_iff_lt_rowLen.mpr h
    simp at hm
  · apply Nat.le_of_not_gt
    intro h
    have hm : (0, (prependRow w μ hw).rowLen 0) ∈ prependRow w μ hw := mem_prependRow_zero.mpr h
    simp [YoungDiagram.mem_iff_lt_rowLen] at hm

@[simp] theorem dropFirstRow_prependRow (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    dropFirstRow (prependRow w μ hw) = μ := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp

theorem le_prependRow_iff {ν μ : YoungDiagram} {w : ℕ} {hw : μ.rowLen 0 ≤ w} :
    ν ≤ prependRow w μ hw ↔ ν.rowLen 0 ≤ w ∧ dropFirstRow ν ≤ μ := by
  constructor
  · intro h
    refine ⟨by simpa using rowLen_mono h 0, ?_⟩
    rintro ⟨i, j⟩ hp
    exact mem_prependRow_succ.mp (h (mem_dropFirstRow.mp hp))
  · rintro ⟨hw', ht⟩ ⟨i, j⟩ hp
    cases i with
    | zero => exact mem_prependRow_zero.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp hp).trans_le hw')
    | succ i => exact mem_prependRow_succ.mpr (ht (mem_dropFirstRow.mpr hp))

theorem prepend_dropFirstRow {μ : YoungDiagram} {w : ℕ}
    (he : μ.rowLen 0 = w) (hw : (dropFirstRow μ).rowLen 0 ≤ w) :
    prependRow w (dropFirstRow μ) hw = μ := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  cases i with
  | zero => simp [YoungDiagram.mem_iff_lt_rowLen, he]
  | succ i => simp

theorem subdiagrams_finite (μ : YoungDiagram) : (Set.Iic μ).Finite := by
  exact (μ.cells.powerset.finite_toSet).of_injOn
    (fun ν hν => Finset.mem_powerset.mpr hν)
    (fun ν _ τ _ h => YoungDiagram.ext h)

noncomputable def subdiagramCount (μ : YoungDiagram) : ℕ := (Set.Iic μ).ncard

/-- Increasing the width of a new first row adds one subdiagram for each tail subdiagram. -/
theorem subdiagramCount_prependRow_succ (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    subdiagramCount (prependRow (w + 1) μ (hw.trans (Nat.le_succ w))) =
      subdiagramCount (prependRow w μ hw) + subdiagramCount μ := by
  let fresh : Set YoungDiagram := {ν | ν.rowLen 0 = w + 1 ∧ dropFirstRow ν ≤ μ}
  have hset : Set.Iic (prependRow (w + 1) μ (hw.trans (Nat.le_succ w))) =
      Set.Iic (prependRow w μ hw) ∪ fresh := by
    ext ν
    simp only [Set.mem_Iic, Set.mem_union, fresh, Set.mem_ofPred_eq, le_prependRow_iff]
    constructor
    · rintro ⟨hwidth, ht⟩
      rcases Nat.lt_or_ge w (ν.rowLen 0) with hwide | hsmall
      · exact Or.inr ⟨by omega, ht⟩
      · exact Or.inl ⟨hsmall, ht⟩
    · rintro (⟨hs, ht⟩ | ⟨he, ht⟩)
      · exact ⟨hs.trans (Nat.le_succ w), ht⟩
      · exact ⟨he.le, ht⟩
  have hf : fresh.Finite := (subdiagrams_finite _).subset (by rw [hset]; exact Set.subset_union_right)
  have hd : Disjoint (Set.Iic (prependRow w μ hw)) fresh := by
    refine Set.disjoint_left.mpr fun ν hν hn => ?_
    have hsmall := (le_prependRow_iff.mp hν).1
    have hlarge := hn.1
    omega
  have hc : (Set.Iic μ).ncard = fresh.ncard := by
    let widen (ν : Set.Iic μ) : {ν : YoungDiagram // ν.rowLen 0 ≤ w + 1} :=
      ⟨ν.1, (rowLen_mono ν.2 0).trans (hw.trans (Nat.le_succ w))⟩
    apply Set.ncard_congr'
    refine
      { toFun := fun ν => ⟨prependRow (w + 1) ν.1 (widen ν).2, by
          refine ⟨rowLen_prependRow _ _, ?_⟩
          rw [dropFirstRow_prependRow]
          exact ν.2⟩
        invFun := fun ν => ⟨dropFirstRow ν.1, ν.2.2⟩
        left_inv := fun ν => Subtype.ext (dropFirstRow_prependRow _ (widen ν).2)
        right_inv := fun ν => Subtype.ext (prepend_dropFirstRow ν.2.1
          (widen ⟨dropFirstRow ν.1, ν.2.2⟩).2) }
  unfold subdiagramCount
  rw [hset, Set.ncard_union_eq hd (subdiagrams_finite _) hf, ← hc]

/-- Widening the first row by `k` gives an affine family of subdiagram counts. -/
theorem subdiagramCount_prependRow_add (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) (k : ℕ) :
    subdiagramCount (prependRow (w + k) μ (hw.trans (Nat.le_add_right w k))) =
      subdiagramCount (prependRow w μ hw) + k * subdiagramCount μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    change subdiagramCount (prependRow ((w + k) + 1) μ
      ((hw.trans (Nat.le_add_right w k)).trans (Nat.le_succ (w + k)))) = _
    rw [subdiagramCount_prependRow_succ μ (hw.trans (Nat.le_add_right w k)),
      ih, Nat.succ_mul, ← Nat.add_assoc]

/-- Retain just the first `w` columns of a diagram. -/
def capWidth (w : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.filter fun p => p.2 < w
  isLowerSet := by
    intro y x h hy
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hy ⊢
    exact ⟨μ.up_left_mem h.1 h.2 hy.1, h.2.trans_lt hy.2⟩

@[simp] theorem mem_capWidth {μ : YoungDiagram} {w i j : ℕ} :
    (i, j) ∈ capWidth w μ ↔ (i, j) ∈ μ ∧ j < w := by
  change (i, j) ∈ μ.cells.filter _ ↔ _
  simp

private theorem eq_of_lt_iff_lt {a b : ℕ} (h : ∀ j, j < a ↔ j < b) : a = b := by
  apply le_antisymm
  · exact Nat.le_of_not_gt fun hb => (lt_irrefl _) ((h b).mp hb)
  · exact Nat.le_of_not_gt fun ha => (lt_irrefl _) ((h a).mpr ha)

@[simp] theorem rowLen_capWidth (μ : YoungDiagram) (w i : ℕ) :
    (capWidth w μ).rowLen i = min (μ.rowLen i) w := by
  apply eq_of_lt_iff_lt
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_capWidth, YoungDiagram.mem_iff_lt_rowLen, lt_min_iff]

theorem le_capWidth_iff {ν μ : YoungDiagram} {w : ℕ} :
    ν ≤ capWidth w μ ↔ ν ≤ μ ∧ ν.rowLen 0 ≤ w := by
  constructor
  · intro h
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases p with ⟨i, j⟩
      exact (mem_capWidth.mp (h hp)).1
    · have h0 := rowLen_mono h 0
      rw [rowLen_capWidth] at h0
      exact h0.trans (min_le_right _ _)
  · rintro ⟨hν, hw⟩ ⟨i, j⟩ hp
    have hj := YoungDiagram.mem_iff_lt_rowLen.mp hp
    exact mem_capWidth.mpr ⟨hν hp,
      hj.trans_le ((ν.rowLen_anti 0 i (Nat.zero_le _)).trans hw)⟩

theorem capWidth_eq_self {μ : YoungDiagram} {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    capWidth w μ = μ := by
  exact le_antisymm (fun p hp => by rcases p with ⟨i, j⟩; exact (mem_capWidth.mp hp).1)
    (le_capWidth_iff.mpr ⟨le_rfl, hw⟩)

theorem capWidth_prepend {μ : YoungDiagram} {w : ℕ} (hw : μ.rowLen 0 ≤ w) (k : ℕ) :
    capWidth k (prependRow w μ hw) = prependRow (min k w) (capWidth k μ)
      (by rw [rowLen_capWidth]; exact min_le_min_right _ hw |>.trans (le_of_eq (min_comm _ _))) := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  cases i with
  | zero => simp [and_comm]
  | succ i => simp

@[simp] theorem capWidth_capWidth (k w : ℕ) (μ : YoungDiagram) :
    capWidth k (capWidth w μ) = capWidth (min k w) μ := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp [and_assoc, and_comm]

/-- Count by the possible first-row widths, including the empty first row. -/
theorem subdiagramCount_prependRow_sum (μ : YoungDiagram) {w : ℕ} (hw : μ.rowLen 0 ≤ w) :
    subdiagramCount (prependRow w μ hw) =
      ∑ k ∈ Finset.range (w + 1), subdiagramCount (capWidth k μ) := by
  let capSub (k : Fin (w + 1)) := Set.Iic (capWidth k.val μ)
  let (k : Fin (w + 1)) : Finite (capSub k) := (subdiagrams_finite _).to_subtype
  have tail_under (ν : Set.Iic (prependRow w μ hw)) :
      dropFirstRow ν.1 ≤ capWidth (ν.1.rowLen 0) μ := by
    apply le_capWidth_iff.mpr
    refine ⟨(le_prependRow_iff.mp ν.2).2, ?_⟩
    apply Nat.le_of_not_gt
    intro h
    have cell : (0, ν.1.rowLen 0) ∈ dropFirstRow ν.1 :=
      YoungDiagram.mem_iff_lt_rowLen.mpr h
    have top := ν.1.up_left_mem (by decide : 0 ≤ 1) le_rfl (mem_dropFirstRow.mp cell)
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp top)
  have fit (p : Σ k, capSub k) : p.2.1.rowLen 0 ≤ p.1.val :=
    (le_capWidth_iff.mp p.2.2).2
  let equiv : Set.Iic (prependRow w μ hw) ≃ Σ k, capSub k :=
    { toFun := fun ν => ⟨⟨ν.1.rowLen 0, Nat.lt_succ_of_le (le_prependRow_iff.mp ν.2).1⟩,
        ⟨dropFirstRow ν.1, tail_under ν⟩⟩
      invFun := fun p => ⟨prependRow p.1.val p.2.1 (fit p), le_prependRow_iff.mpr
        ⟨by rw [rowLen_prependRow]; exact Nat.le_of_lt_succ p.1.isLt,
          by rw [dropFirstRow_prependRow]; exact (le_capWidth_iff.mp p.2.2).1⟩⟩
      left_inv := fun ν => Subtype.ext (prepend_dropFirstRow rfl
        (le_capWidth_iff.mp (tail_under ν)).2)
      right_inv := by
        rintro ⟨k, τ⟩
        have hwidth : (prependRow k.val τ.1 (fit ⟨k, τ⟩)).rowLen 0 = k.val :=
          rowLen_prependRow _ _
        refine Sigma.ext (Fin.ext hwidth) ?_
        refine (Subtype.heq_iff_coe_eq (fun x => ?_)).2 ?_
        · change x ≤ capWidth ((prependRow k.val τ.1 (fit ⟨k, τ⟩)).rowLen 0) μ ↔
            x ≤ capWidth k.val μ
          rw [hwidth]
        · exact dropFirstRow_prependRow _ (fit ⟨k, τ⟩) }
  change Nat.card (Set.Iic (prependRow w μ hw)) = _
  rw [Nat.card_congr equiv, Nat.card_sigma, ← Fin.sum_univ_eq_sum_range
    (fun k => subdiagramCount (capWidth k μ))]
  rfl

theorem capWidth_bot (w : ℕ) : capWidth w ⊥ = ⊥ := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp

@[simp] theorem subdiagramCount_bot : subdiagramCount ⊥ = 1 := by
  simp [subdiagramCount]

/-- Construct a diagram from row bounds. Any bound above the preceding row is clipped. -/
def fromRows : List ℕ → YoungDiagram
  | [] => ⊥
  | w :: rows => prependRow w (capWidth w (fromRows rows))
      (by rw [rowLen_capWidth]; exact min_le_right _ _)

theorem capWidth_fromRows_cons (cap w : ℕ) (rows : List ℕ) :
    capWidth cap (fromRows (w :: rows)) = prependRow (min cap w)
      (capWidth (min cap w) (fromRows rows))
      (by rw [rowLen_capWidth]; exact min_le_right _ _) := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  cases i with
  | zero => simp [fromRows, and_comm]
  | succ i => simp [fromRows, and_assoc, and_comm]

/-- Count bounded rows directly, without enumerating finite sets of boxes. -/
def countRows (cap : ℕ) : List ℕ → ℕ
  | [] => 1
  | w :: rows => ∑ j ∈ Finset.range (min cap w + 1), countRows j rows

theorem subdiagramCount_capWidth_fromRows (rows : List ℕ) (cap : ℕ) :
    subdiagramCount (capWidth cap (fromRows rows)) = countRows cap rows := by
  induction rows generalizing cap with
  | nil => simp [fromRows, countRows, capWidth_bot]
  | cons w rows ih =>
    rw [capWidth_fromRows_cons, subdiagramCount_prependRow_sum, countRows]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [capWidth_capWidth, min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), ih]

@[simp] theorem rowLen_fromRows_cons (w : ℕ) (rows : List ℕ) :
    (fromRows (w :: rows)).rowLen 0 = w := by
  unfold fromRows
  exact rowLen_prependRow _ _

theorem subdiagramCount_fromRows_cons (w : ℕ) (rows : List ℕ) :
    subdiagramCount (fromRows (w :: rows)) = countRows w (w :: rows) := by
  rw [← subdiagramCount_capWidth_fromRows, capWidth_eq_self (rowLen_fromRows_cons w rows).le]

@[simp] theorem rowLen_bot : (⊥ : YoungDiagram).rowLen 0 = 0 := by
  apply eq_of_lt_iff_lt
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen]
  simp

@[simp] theorem rowLen_fromRows (rows : List ℕ) : (fromRows rows).rowLen 0 = rows.headD 0 := by
  cases rows <;> simp [fromRows]

theorem subdiagramCount_fromRows (rows : List ℕ) :
    subdiagramCount (fromRows rows) = countRows (rows.headD 0) rows := by
  cases rows with
  | nil => simp [fromRows, countRows]
  | cons w rows => exact subdiagramCount_fromRows_cons w rows


end A116473FirstRow

/-! List subpartition enumeration and arithmetic formula reused from @jh005479-sudo:
https://github.com/jh005479-sudo/open-math-agents/blob/d9e662a52559238df8d5134a99425e8ef78ab4c2/research/A116473Rows.lean
-/
namespace A116473Rows
def subrows : List Nat → Nat → List (List Nat)
  | [], _ => [[]]
  | r :: rs, width =>
    [] :: (List.range (min r width)).flatMap fun i =>
      (subrows rs (i+1)).map ((i+1) :: ·)

private theorem strip (h w : Nat) (positive : 0 < w) :
    (subrows (List.replicate h 1) w).length = h+1 := by
  induction h generalizing w with
  | zero => rfl
  | succ h ih =>
    rw [List.replicate_succ, subrows, Nat.min_eq_left positive]
    simpa using ih 1 (by decide)

private def total (f : Nat → Nat) (n : Nat) := ((List.range n).map (fun i => f (i+1))).sum

private theorem total_zero (f : Nat → Nat) : total f 0 = 0 := rfl

private theorem total_next (f : Nat → Nat) (a : Nat) :
    total f (a+1) = total f a + f (a+1) := by simp [total, List.range_succ]

private theorem row_step (r width : Nat) (rs : List Nat) :
    (subrows (r::rs) width).length = 1 + total (fun i => (subrows rs i).length) (min r width) := by
  simp [subrows, List.length_flatMap, total, Nat.add_comm]

private theorem second_row (b h width : Nat) :
    (subrows (b :: List.replicate h 1) width).length = 1 + (min b width)*(h+1) := by
  rw [row_step]
  generalize min b width = n
  induction n with
  | zero => simp [total_zero]
  | succ n ih =>
    rw [total_next, strip h _ (by omega), Nat.succ_mul]; omega

private theorem total_congr {f g : Nat → Nat} (a : Nat)
    (eq : ∀ i, 0 < i → i ≤ a → f i = g i) : total f a = total g a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [total_next, total_next, ih (fun i pos hi => eq i pos (by omega)),
      eq (a+1) (by omega) (by omega)]

private theorem total_linear (f : Nat → Nat) (a k : Nat) :
    total (fun i => 1 + f i*k) a = a + total f a*k := by
  induction a with
  | zero => simp [total_zero]
  | succ a ih => rw [total_next, total_next, ih, Nat.add_mul]; omega

private theorem triangular (a : Nat) : 2 * total id a = a*(a+1) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [total_next, Nat.mul_add, ih]; simp only [id_eq]; grind

private theorem clipped (b a : Nat) (le : b ≤ a) :
    2 * total (min b) a + b*b = b*(2*a+1) := by
  have diag : 2 * total (min b) b + b*b = b*(2*b+1) := by
    rw [total_congr (f := min b) (g := id) b (fun i _ hi => Nat.min_eq_right hi), triangular]
    grind
  induction a with
  | zero =>
    obtain rfl : b = 0 := by omega
    exact diag
  | succ a ih =>
    by_cases eq : b = a+1
    · simpa only [eq] using diag
    · rw [total_next, Nat.min_eq_left (by omega), Nat.mul_add]
      have := ih (by omega)
      grind

/-- For the partition (a,b,1^h), its subpartition count N satisfies
    2N-b-1 = (1+b(h+1))(2a-b+1). Here the identity is subtraction-free. -/
theorem two_row_factorization (a b h : Nat) (le : b ≤ a) :
    let N := (subrows (a :: b :: List.replicate h 1) a).length
    2*N + (1 + b*(h+1))*b = (1 + b*(h+1))*(2*a+1) + b+1 := by
  dsimp only
  rw [row_step, Nat.min_self, total_congr (g := fun i => 1 + min b i*(h+1))
    a (fun i _ _ => second_row b h i), total_linear]
  have eq := congrArg (· * (h+1)) (clipped b a le)
  grind



end A116473Rows


namespace A116473Family
open A116473FirstRow

/-- Every positive row contributes one cell to the first column, even if a wider row
is clipped to the width of the preceding row in the construction from row bounds. -/
theorem height_of_positive_rows (rows : List ℕ) (h : ∀ w ∈ rows, 0 < w) :
    (fromRows rows).colLen 0 = rows.length := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen]
  induction rows generalizing i with
  | nil => simp [fromRows]
  | cons w rows ih =>
    have hw := h w List.mem_cons_self
    have hr : ∀ x ∈ rows, 0 < x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases i with
    | zero =>
      change (0,0) ∈ prependRow w (capWidth w (fromRows rows)) _ ↔ _
      simp [hw]
    | succ i =>
      change (i+1,0) ∈ prependRow w (capWidth w (fromRows rows)) _ ↔ _
      simpa only [mem_prependRow_succ, mem_capWidth, hw, and_true, List.length_cons,
        Nat.succ_lt_succ_iff] using ih hr i

theorem dimensions (w b t : ℕ) (hb : 0 < b) (hbw : b ≤ w) (ht : 0 < t) :
    (fromRows (w :: b :: List.replicate (t-1) 1)).rowLen 1 = b ∧
    (fromRows (w :: b :: List.replicate (t-1) 1)).colLen 0 = t + 1 := by
  constructor
  · apply eq_of_forall_lt_iff
    intro j
    rw [← YoungDiagram.mem_iff_lt_rowLen]
    change (0+1,j) ∈ prependRow w (capWidth w (fromRows (b :: List.replicate (t-1) 1))) _ ↔ j < b
    rw [mem_prependRow_succ, mem_capWidth, YoungDiagram.mem_iff_lt_rowLen, rowLen_fromRows_cons]
    omega
  · rw [height_of_positive_rows]
    · simp only [List.length_cons, List.length_replicate]
      omega
    · intro v hv
      simp only [List.mem_cons, List.mem_replicate] at hv
      omega

end A116473Family


/-! The list enumeration and standard Young-diagram count compute the same recurrence.
This bridge connects the credited list formula to the registered shape-count statement. -/
namespace A116473Family
open A116473FirstRow A116473Rows
open scoped BigOperators

private theorem sum_range_list (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem countRows_zero (shape : List ℕ) : countRows 0 shape = 1 := by
  induction shape with
  | nil => rfl
  | cons _ _ ih => simpa [countRows] using ih

 theorem countRows_eq_subrows (shape : List ℕ) (cap : ℕ) :
    countRows cap shape = (subrows shape cap).length := by
  induction shape generalizing cap with
  | nil => rfl
  | cons r rs ih =>
    rw [countRows, Finset.sum_range_succ']
    simp only [countRows_zero, subrows, List.length_cons, List.length_flatMap, List.length_map]
    simp_rw [ih]
    rw [Nat.min_comm cap r]
    rw [← sum_range_list]

 theorem count_family (w b t : ℕ) (hbw : b ≤ w) (ht : 0 < t) :
    2 * OMA.S_oeis_a116473.numSub (fromRows (w :: b :: List.replicate (t - 1) 1)) +
      t*b*(b+1) = 2*(w+1)*(1+t*b) := by
  have h := A116473Rows.two_row_factorization w b (t-1) hbw
  change 2 * subdiagramCount (fromRows (w :: b :: List.replicate (t - 1) 1)) +
    t*b*(b+1) = _
  rw [subdiagramCount_fromRows_cons, countRows_eq_subrows]
  have ht1 : t-1+1 = t := by omega
  rw [ht1] at h
  dsimp only at h
  nlinarith
end A116473Family


/-- The three-parameter shape from @minimumnz's reduction. -/
theorem OMA.solution : OMA.R_oeis_a116473_R1.H1 := by
  intro w b t hb hbw ht
  obtain ⟨hwidth,hheight⟩ := A116473Family.dimensions w b t hb hbw ht
  exact ⟨A116473FirstRow.fromRows (w :: b :: List.replicate (t-1) 1),
    hwidth,hheight,A116473Family.count_family w b t hbw ht⟩
