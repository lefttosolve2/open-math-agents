import OMAStatements.S_oeis_a262030
import Mathlib

/-!
# Proof of OEIS A262030 via the Robinson-Schensted-Knuth (RSK) Correspondence

For any `n ≥ 1`, we prove
`∑ p : Nat.Partition n, (ssyt n p) ^ 2 = Nat.choose (n ^ 2 + n - 1) n`.

We construct an explicit bijection (RSK row-insertion and reverse row-insertion)
between:
1. Weakly increasing biwords of length `n` over `Fin n ×ₗ Fin n` (in bijection
   with `Sym (Fin n ×ₗ Fin n) n`, whose cardinality is
   `Nat.multichoose (n ^ 2) n = Nat.choose (n ^ 2 + n - 1) n`), and
2. Pairs `(P, Q)` of semistandard Young tableaux of the same shape `p : Nat.Partition n`
   with entries in `{0, ..., n - 1}`.

Finally, we establish an equivalence between list-of-lists SSYTs of shape `p`
and the matrix encoding `ssyt n p` in `OMA.S_oeis_a262030`.
-/

namespace OMA.A262030Proof

open OMA.S_oeis_a262030

/-! ### Section 1: Row insertion and reverse row insertion -/

/-- Schensted row insertion: bumps the leftmost element strictly greater than `x`,
    or appends `x` at the end if all elements are `≤ x`. -/
def insertRow (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x], none)
  | a :: as =>
    if x < a then
      (x :: as, some a)
    else
      let res := insertRow x as
      (a :: res.1, res.2)

/-- Reverse row insertion: finds the rightmost element strictly less than `y`,
    replaces it with `y`, and returns the bumped element together with the new row. -/
def deleteRow (y : ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | a :: as =>
    match deleteRow y as with
    | some (x, as') => some (x, a :: as')
    | none => if a < y then some (a, y :: as) else none

/-- Pop the last element of a nonempty list. -/
def popLast : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | [x] => some (x, [])
  | a :: b :: bs =>
    match popLast (b :: bs) with
    | some (x, rest) => some (x, a :: rest)
    | none => none

lemma popLast_append_singleton (l : List ℕ) (x : ℕ) :
    popLast (l ++ [x]) = some (x, l) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => simp [popLast]
    | cons b bs =>
      simp only [List.cons_append, popLast]
      rw [show b :: (bs ++ [x]) = (b :: bs) ++ [x] from rfl, ih]

lemma popLast_eq_some_iff {l l' : List ℕ} {x : ℕ} :
    popLast l = some (x, l') ↔ l = l' ++ [x] := by
  constructor
  · intro h
    induction l generalizing l' with
    | nil => simp [popLast] at h
    | cons a as ih =>
      cases as with
      | nil =>
        simp [popLast] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      | cons b bs =>
        simp only [popLast] at h
        cases hp : popLast (b :: bs) with
        | none => simp [hp] at h
        | some p =>
          rw [hp] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [ih hp]
          rfl
  · rintro rfl
    exact popLast_append_singleton l' x

lemma popLast_ne_none_of_ne_nil {l : List ℕ} (hl : l ≠ []) :
    ∃ x l', popLast l = some (x, l') := by
  obtain ⟨l', x, h⟩ := (List.eq_nil_or_concat l).resolve_left hl
  rw [List.concat_eq_append] at h
  subst h
  exact ⟨x, l', popLast_append_singleton l' x⟩

lemma insertRow_none_iff {x : ℕ} {row : List ℕ} :
    (insertRow x row).2 = none ↔ ∀ a ∈ row, a ≤ x := by
  induction row with
  | nil => simp [insertRow]
  | cons a as ih =>
    simp only [insertRow]
    split_ifs with h
    · simp only [false_iff, not_forall, List.mem_cons]
      exact ⟨a, Or.inl rfl, by omega⟩
    · simp only [List.mem_cons, forall_eq_or_imp, ih]
      exact ⟨fun h2 => ⟨by omega, h2⟩, fun h2 => h2.2⟩

lemma insertRow_eq_none_fst {x : ℕ} {row : List ℕ} (h : (insertRow x row).2 = none) :
    (insertRow x row).1 = row ++ [x] := by
  induction row with
  | nil => rfl
  | cons a as ih =>
    simp only [insertRow] at h ⊢
    by_cases hlt : x < a
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte] at h ⊢
      exact congrArg (a :: ·) (ih h)

lemma insertRow_length_some {x y : ℕ} {row row' : List ℕ}
    (h : insertRow x row = (row', some y)) :
    row'.length = row.length := by
  induction row generalizing row' with
  | nil => simp [insertRow] at h
  | cons a as ih =>
    simp only [insertRow] at h
    split_ifs at h with hlt
    · rcases h with ⟨rfl, rfl⟩
      rfl
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, h2⟩
      simp [ih (Prod.ext rfl h2)]

lemma insertRow_lt_bumped {x y : ℕ} {row row' : List ℕ}
    (h : insertRow x row = (row', some y)) :
    x < y := by
  induction row generalizing row' with
  | nil => simp [insertRow] at h
  | cons a as ih =>
    simp only [insertRow] at h
    split_ifs at h with hlt
    · rcases h with ⟨rfl, rfl⟩
      exact hlt
    · simp only [Prod.mk.injEq] at h
      exact ih (Prod.ext rfl h.2)

lemma insertRow_bumped_mem {x y : ℕ} {row row' : List ℕ}
    (h : insertRow x row = (row', some y)) :
    y ∈ row := by
  induction row generalizing row' with
  | nil => simp [insertRow] at h
  | cons a as ih =>
    simp only [insertRow] at h
    split_ifs at h with hlt
    · rcases h with ⟨rfl, rfl⟩
      exact List.mem_cons_self
    · simp only [Prod.mk.injEq] at h
      exact List.mem_cons_of_mem a (ih (Prod.ext rfl h.2))

lemma insertRow_mem {x : ℕ} {row : List ℕ} {z : ℕ}
    (hz : z ∈ (insertRow x row).1) :
    z = x ∨ z ∈ row := by
  induction row with
  | nil =>
    simp [insertRow] at hz
    exact Or.inl hz
  | cons a as ih =>
    simp only [insertRow] at hz
    split_ifs at hz with hlt
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem a hmem)
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hmem
      · exact Or.inr List.mem_cons_self
      · rcases ih hmem with rfl | hmem'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a hmem')

lemma insertRow_pairwise {x : ℕ} {row : List ℕ}
    (hrow : row.Pairwise (· ≤ ·)) :
    (insertRow x row).1.Pairwise (· ≤ ·) := by
  induction row with
  | nil => simp [insertRow]
  | cons a as ih =>
    rw [List.pairwise_cons] at hrow
    simp only [insertRow]
    split_ifs with hlt
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => le_trans (le_of_lt hlt) (hrow.1 b hb), hrow.2⟩
    · rw [List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih hrow.2⟩
      rcases insertRow_mem hb with rfl | hmem
      · omega
      · exact hrow.1 b hmem

lemma insertRow_ne_nil (x : ℕ) (row : List ℕ) : (insertRow x row).1 ≠ [] := by
  cases row with
  | nil => simp [insertRow]
  | cons a as =>
    simp only [insertRow]
    split_ifs <;> simp

lemma deleteRow_none_iff {y : ℕ} {row : List ℕ} :
    deleteRow y row = none ↔ ∀ a ∈ row, y ≤ a := by
  induction row with
  | nil => simp [deleteRow]
  | cons a as ih =>
    simp only [deleteRow]
    cases hd : deleteRow y as with
    | some p =>
      simp only [reduceCtorEq, false_iff, not_forall, List.mem_cons]
      have hnot : ¬ (∀ b ∈ as, y ≤ b) := by
        rw [← ih, hd]
        simp
      push Not at hnot
      obtain ⟨b, hb, hlt⟩ := hnot
      exact ⟨b, Or.inr hb, by omega⟩
    | none =>
      have has : ∀ b ∈ as, y ≤ b := ih.mp hd
      split_ifs with hlt
      · simp only [false_iff, not_forall, List.mem_cons]
        exact ⟨a, Or.inl rfl, by omega⟩
      · simp only [true_iff, List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, has⟩

lemma deleteRow_mem_bumped {y x : ℕ} {row row' : List ℕ}
    (h : deleteRow y row = some (x, row')) :
    x ∈ row ∧ x < y := by
  induction row generalizing row' with
  | nil => simp [deleteRow] at h
  | cons a as ih =>
    simp only [deleteRow] at h
    cases hd : deleteRow y as with
    | some p =>
      rw [hd] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ⟨h1, h2⟩ := ih hd
      exact ⟨List.mem_cons_of_mem a h1, h2⟩
    | none =>
      rw [hd] at h
      split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨List.mem_cons_self, hlt⟩

lemma deleteRow_mem {y x : ℕ} {row row' : List ℕ}
    (h : deleteRow y row = some (x, row')) {z : ℕ} (hz : z ∈ row') :
    z = y ∨ z ∈ row := by
  induction row generalizing row' with
  | nil => simp [deleteRow] at h
  | cons a as ih =>
    simp only [deleteRow] at h
    cases hd : deleteRow y as with
    | some p =>
      rw [hd] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hmem
      · exact Or.inr List.mem_cons_self
      · rcases ih hd hmem with rfl | hmem'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a hmem')
    | none =>
      rw [hd] at h
      split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem a hmem)

lemma deleteRow_length {y x : ℕ} {row row' : List ℕ}
    (h : deleteRow y row = some (x, row')) :
    row'.length = row.length := by
  induction row generalizing row' with
  | nil => simp [deleteRow] at h
  | cons a as ih =>
    simp only [deleteRow] at h
    cases hd : deleteRow y as with
    | some p =>
      rw [hd] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [ih hd]
    | none =>
      rw [hd] at h
      split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl

lemma deleteRow_pairwise {y x : ℕ} {row row' : List ℕ}
    (hrow : row.Pairwise (· ≤ ·)) (h : deleteRow y row = some (x, row')) :
    row'.Pairwise (· ≤ ·) := by
  induction row generalizing row' with
  | nil => simp [deleteRow] at h
  | cons a as ih =>
    rw [List.pairwise_cons] at hrow
    simp only [deleteRow] at h
    cases hd : deleteRow y as with
    | some p =>
      rw [hd] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih hrow.2 hd⟩
      rcases deleteRow_mem hd hb with rfl | hmem
      · have ⟨hxm, hxlt⟩ := deleteRow_mem_bumped hd
        exact le_trans (hrow.1 p.1 hxm) (le_of_lt hxlt)
      · exact hrow.1 b hmem
    | none =>
      rw [hd] at h
      split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [List.pairwise_cons]
      exact ⟨deleteRow_none_iff.mp hd, hrow.2⟩

lemma deleteRow_insertRow {x y : ℕ} {row row' : List ℕ}
    (hrow : row.Pairwise (· ≤ ·)) (h : insertRow x row = (row', some y)) :
    deleteRow y row' = some (x, row) := by
  induction row generalizing row' with
  | nil => simp [insertRow] at h
  | cons a as ih =>
    rw [List.pairwise_cons] at hrow
    simp only [insertRow] at h
    split_ifs at h with hlt
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [deleteRow]
      have hnone : deleteRow a as = none := deleteRow_none_iff.mpr hrow.1
      rw [hnone, if_pos hlt]
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, h2⟩
      simp only [deleteRow]
      rw [ih hrow.2 (Prod.ext rfl h2)]

lemma insertRow_deleteRow {y x : ℕ} {row row' : List ℕ}
    (hrow : row.Pairwise (· ≤ ·)) (h : deleteRow y row = some (x, row')) :
    insertRow x row' = (row, some y) := by
  induction row generalizing row' with
  | nil => simp [deleteRow] at h
  | cons a as ih =>
    rw [List.pairwise_cons] at hrow
    simp only [deleteRow] at h
    cases hd : deleteRow y as with
    | some p =>
      rw [hd] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hle : a ≤ p.1 := hrow.1 p.1 (deleteRow_mem_bumped hd).1
      simp only [insertRow, show ¬ (p.1 < a) by omega, ↓reduceIte, ih hrow.2 hd]
    | none =>
      rw [hd] at h
      split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [insertRow, hlt, ↓reduceIte]

/-! ### Section 2: Row bumping comparisons -/

lemma insertRow_bump_le {x y x' y' : ℕ} {row row1 row2 : List ℕ}
    (hrow : row.Pairwise (· ≤ ·)) (hxy : x ≤ y)
    (h1 : insertRow x row = (row1, some x'))
    (h2 : insertRow y row1 = (row2, some y')) :
    x' ≤ y' := by
  induction row generalizing row1 row2 with
  | nil => simp [insertRow] at h1
  | cons a as ih =>
    rw [List.pairwise_cons] at hrow
    simp only [insertRow] at h1
    split_ifs at h1 with hlt
    · simp only [Prod.mk.injEq, Option.some.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      simp only [insertRow, show ¬ (y < x) by omega, ↓reduceIte, Prod.mk.injEq] at h2
      exact hrow.1 y' (insertRow_bumped_mem (Prod.ext rfl h2.2))
    · simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, h1b⟩
      simp only [insertRow, show ¬ (y < a) by omega, ↓reduceIte, Prod.mk.injEq] at h2
      exact ih hrow.2 (Prod.ext rfl h1b) (Prod.ext rfl h2.2)

lemma insertRow_none_le {x y : ℕ} {row row1 : List ℕ}
    (hxy : x ≤ y) (h1 : insertRow x row = (row1, none)) :
    (insertRow y row1).2 = none := by
  rw [insertRow_none_iff]
  intro a ha
  rcases insertRow_mem (by rw [h1]; exact ha) with rfl | hmem
  · exact hxy
  · exact le_trans (insertRow_none_iff.mp (by rw [h1]) a hmem) hxy

lemma insertRow_bump_lt_of_none {x y : ℕ} {row row1 : List ℕ}
    (hyx : y < x) (h1 : insertRow x row = (row1, none)) :
    ∃ y', (insertRow y row1).2 = some y' := by
  have hmem : x ∈ row1 := by
    have hf : row1 = row ++ [x] := by
      have := insertRow_eq_none_fst (x := x) (row := row) (by rw [h1])
      rw [h1] at this
      exact this
    rw [hf]
    simp
  cases hb : (insertRow y row1).2 with
  | some y' => exact ⟨y', rfl⟩
  | none =>
    have hle := insertRow_none_iff.mp hb x hmem
    omega

lemma insertRow_bump_lt {x y x' : ℕ} {row row1 : List ℕ}
    (hyx : y < x) (h1 : insertRow x row = (row1, some x')) :
    ∃ y', (insertRow y row1).2 = some y' ∧ y' < x' := by
  induction row generalizing row1 with
  | nil => simp [insertRow] at h1
  | cons a as ih =>
    simp only [insertRow] at h1
    split_ifs at h1 with hlt
    · simp only [Prod.mk.injEq, Option.some.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      simp only [insertRow, hyx, ↓reduceIte]
      exact ⟨x, rfl, hlt⟩
    · simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, h1b⟩
      simp only [insertRow]
      split_ifs with hya
      · exact ⟨a, rfl, lt_of_le_of_lt (by omega) (insertRow_lt_bumped (Prod.ext rfl h1b))⟩
      · exact ih (Prod.ext rfl h1b)

/-! ### Section 3: Column strictness (`ColStrict`) -/

/-- `ColStrict r1 r2` means `r2.length ≤ r1.length` and `r1[j] < r2[j]` for all `j < r2.length`. -/
inductive ColStrict : List ℕ → List ℕ → Prop
  | nil (r1 : List ℕ) : ColStrict r1 []
  | cons {a b : ℕ} {r1 r2 : List ℕ} : a < b → ColStrict r1 r2 → ColStrict (a :: r1) (b :: r2)

lemma ColStrict.length_le {r1 r2 : List ℕ} (h : ColStrict r1 r2) :
    r2.length ≤ r1.length := by
  induction h with
  | nil _ => simp
  | cons _ _ ih => simp [ih]

lemma ColStrict.getElem_lt {r1 r2 : List ℕ} (h : ColStrict r1 r2)
    (j : ℕ) (hj : j < r2.length) :
    r1[j]'(lt_of_lt_of_le hj h.length_le) < r2[j] := by
  induction h generalizing j with
  | nil _ => simp at hj
  | cons hab _ ih =>
    cases j with
    | zero => exact hab
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hj)

lemma colStrict_of_getElem {r1 r2 : List ℕ} (hlen : r2.length ≤ r1.length)
    (h : ∀ j (hj : j < r2.length), r1[j]'(lt_of_lt_of_le hj hlen) < r2[j]) :
    ColStrict r1 r2 := by
  induction r2 generalizing r1 with
  | nil => exact ColStrict.nil r1
  | cons b bs ih =>
    cases r1 with
    | nil => simp at hlen
    | cons a as =>
      refine ColStrict.cons (h 0 (by simp)) (ih (by simpa using hlen) fun j hj => ?_)
      exact h (j + 1) (Nat.succ_lt_succ hj)

lemma ColStrict.append_left {r1 r2 : List ℕ} (h : ColStrict r1 r2) (x : ℕ) :
    ColStrict (r1 ++ [x]) r2 := by
  induction h with
  | nil _ => exact ColStrict.nil _
  | cons hab _ ih => exact ColStrict.cons hab ih

lemma ColStrict.insertRow_left {r1 r2 : List ℕ} (h : ColStrict r1 r2) (x : ℕ) :
    ColStrict (insertRow x r1).1 r2 := by
  induction h with
  | nil _ => exact ColStrict.nil _
  | cons hab _ ih =>
    simp only [insertRow]
    split_ifs with hlt
    · exact ColStrict.cons (lt_trans hlt hab) ‹_›
    · exact ColStrict.cons hab ih

lemma ColStrict.insertRow_both {r1 r2 r1' : List ℕ} {x y : ℕ}
    (h : ColStrict r1 r2) (hins : insertRow x r1 = (r1', some y)) :
    ColStrict r1' (insertRow y r2).1 := by
  induction h generalizing r1' x y with
  | nil r1 =>
    cases r1 with
    | nil => simp [insertRow] at hins
    | cons a as =>
      simp only [insertRow] at hins ⊢
      split_ifs at hins with hlt
      · simp only [Prod.mk.injEq, Option.some.injEq] at hins
        rcases hins with ⟨rfl, rfl⟩
        exact ColStrict.cons hlt (ColStrict.nil as)
      · simp only [Prod.mk.injEq] at hins
        rcases hins with ⟨rfl, h2⟩
        exact ColStrict.cons
          (lt_of_le_of_lt (by omega) (insertRow_lt_bumped (Prod.ext rfl h2)))
          (ColStrict.nil _)
  | cons hab hcol ih =>
    simp only [insertRow] at hins
    split_ifs at hins with hlt
    · simp only [Prod.mk.injEq, Option.some.injEq] at hins
      rcases hins with ⟨rfl, rfl⟩
      simp only [insertRow, hab, ↓reduceIte]
      exact ColStrict.cons hlt hcol
    · simp only [Prod.mk.injEq] at hins
      rcases hins with ⟨rfl, h2⟩
      simp only [insertRow]
      split_ifs with hyb
      · exact ColStrict.cons
          (lt_of_le_of_lt (by omega) (insertRow_lt_bumped (Prod.ext rfl h2)))
          (hcol.insertRow_left x)
      · exact ColStrict.cons hab (ih (Prod.ext rfl h2))

lemma ColStrict.dropLast_left {r1 r2 : List ℕ} {x : ℕ}
    (h : ColStrict (r1 ++ [x]) r2) (hlen : r2.length ≤ r1.length) :
    ColStrict r1 r2 := by
  induction r2 generalizing r1 with
  | nil => exact ColStrict.nil r1
  | cons b bs ih =>
    cases r1 with
    | nil => simp at hlen
    | cons a as =>
      cases h with
      | cons hab hcol =>
        exact ColStrict.cons hab (ih hcol (by simpa using hlen))

lemma ColStrict.deleteRow_popLast {r1 r2 : List ℕ} {y : ℕ}
    (h : ColStrict r1 (r2 ++ [y])) :
    ∃ x r1', deleteRow y r1 = some (x, r1') ∧ ColStrict r1' r2 := by
  induction r2 generalizing r1 with
  | nil =>
    cases r1 with
    | nil => cases h
    | cons a as =>
      cases h with
      | cons hay _ =>
        simp only [deleteRow]
        cases hd : deleteRow y as with
        | some p => exact ⟨p.1, a :: p.2, rfl, ColStrict.nil _⟩
        | none => exact ⟨a, y :: as, by simp [hay], ColStrict.nil _⟩
  | cons b bs ih =>
    cases r1 with
    | nil => cases h
    | cons a as =>
      cases h with
      | cons hab hcol =>
        obtain ⟨x, as', hd, hcol'⟩ := ih hcol
        exact ⟨x, a :: as', by simp [deleteRow, hd], ColStrict.cons hab hcol'⟩

lemma ColStrict.deleteRow_left_of_lt {r1 r2 r1' : List ℕ} {x y : ℕ}
    (h : ColStrict r1 r2) (hd : deleteRow y r1 = some (x, r1'))
    (hylt : ∀ b ∈ r2, y < b) :
    ColStrict r1' r2 := by
  induction h generalizing r1' x with
  | nil _ => exact ColStrict.nil _
  | cons hab hcol ih =>
    simp only [deleteRow] at hd
    cases hd2 : deleteRow y _ with
    | some p =>
      rw [hd2] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl⟩
      exact ColStrict.cons hab (ih hd2 fun c hc => hylt c (List.mem_cons_of_mem _ hc))
    | none =>
      rw [hd2] at hd
      split_ifs at hd with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl⟩
      exact ColStrict.cons (hylt _ List.mem_cons_self) hcol

lemma ColStrict.deleteRow_both {r1 r2 r2' : List ℕ} {z y : ℕ}
    (h : ColStrict r1 r2) (hd2 : deleteRow z r2 = some (y, r2')) :
    ∃ x r1', deleteRow y r1 = some (x, r1') ∧ ColStrict r1' r2' := by
  induction h generalizing r2' y with
  | nil _ => simp [deleteRow] at hd2
  | cons hab hcol ih =>
    rename_i a b as bs
    simp only [deleteRow] at hd2
    cases hdb : deleteRow z bs with
    | some p =>
      rw [hdb] at hd2
      simp only [Option.some.injEq, Prod.mk.injEq] at hd2
      rcases hd2 with ⟨rfl, rfl⟩
      obtain ⟨x, as', hda, hcol'⟩ := ih hdb
      exact ⟨x, a :: as', by simp [deleteRow, hda], ColStrict.cons hab hcol'⟩
    | none =>
      rw [hdb] at hd2
      split_ifs at hd2 with hbz
      simp only [Option.some.injEq, Prod.mk.injEq] at hd2
      rcases hd2 with ⟨rfl, rfl⟩
      have hbs : ∀ c ∈ bs, b < c := fun c hc =>
        lt_of_lt_of_le hbz (deleteRow_none_iff.mp hdb c hc)
      simp only [deleteRow]
      cases hda : deleteRow b as with
      | some p =>
        exact ⟨p.1, a :: p.2, rfl,
          ColStrict.cons (lt_trans hab hbz) (hcol.deleteRow_left_of_lt hda hbs)⟩
      | none =>
        exact ⟨a, b :: as, by simp [hab], ColStrict.cons hbz hcol⟩

/-! ### Section 4: Semistandard Young Tableaux (`IsSSYT`), insertion, and deletion -/

/-- A list of rows `T : List (List ℕ)` is a semistandard Young tableau with entries `< n`. -/
def IsSSYT (n : ℕ) (T : List (List ℕ)) : Prop :=
  (∀ row ∈ T, row ≠ [] ∧ row.Pairwise (· ≤ ·) ∧ ∀ x ∈ row, x < n) ∧
  T.IsChain ColStrict

lemma IsSSYT.nil (n : ℕ) : IsSSYT n [] :=
  ⟨by simp, List.IsChain.nil⟩

lemma IsSSYT.tail {n : ℕ} {row : List ℕ} {rest : List (List ℕ)}
    (h : IsSSYT n (row :: rest)) : IsSSYT n rest :=
  ⟨fun r hr => h.1 r (List.mem_cons_of_mem row hr), List.IsChain.tail h.2⟩

lemma IsSSYT.head_nonempty {n : ℕ} {row : List ℕ} {rest : List (List ℕ)}
    (h : IsSSYT n (row :: rest)) : row ≠ [] :=
  (h.1 row List.mem_cons_self).1

lemma IsSSYT.head_pairwise {n : ℕ} {row : List ℕ} {rest : List (List ℕ)}
    (h : IsSSYT n (row :: rest)) : row.Pairwise (· ≤ ·) :=
  (h.1 row List.mem_cons_self).2.1

lemma IsSSYT.head_lt {n : ℕ} {row : List ℕ} {rest : List (List ℕ)}
    (h : IsSSYT n (row :: rest)) : ∀ x ∈ row, x < n :=
  (h.1 row List.mem_cons_self).2.2

lemma IsSSYT.colStrict_head {n : ℕ} {r1 r2 : List ℕ} {rest : List (List ℕ)}
    (h : IsSSYT n (r1 :: r2 :: rest)) : ColStrict r1 r2 :=
  (List.isChain_cons_cons.mp h.2).1

/-- Total number of cells in a tableau. -/
def tabSize (T : List (List ℕ)) : ℕ :=
  (T.map List.length).sum

/-- Row-insert `x` into a tableau `T`, returning the new tableau and the row index
    where the new cell was appended. -/
def insertTableau (x : ℕ) : List (List ℕ) → List (List ℕ) × ℕ
  | [] => ([[x]], 0)
  | row :: rest =>
    match insertRow x row with
    | (row', none) => (row' :: rest, 0)
    | (row', some y) =>
      let res := insertTableau y rest
      (row' :: res.1, res.2 + 1)

/-- Reverse-bump from the last cell of row `r` of `T`, returning the bumped element
    from row `0` and the resulting tableau. -/
def deleteTableau : ℕ → List (List ℕ) → Option (ℕ × List (List ℕ))
  | _, [] => none
  | 0, row :: rest =>
    match popLast row with
    | none => none
    | some (x, []) => some (x, rest)
    | some (x, a :: as) => some (x, (a :: as) :: rest)
  | r + 1, row :: rest =>
    match deleteTableau r rest with
    | none => none
    | some (y, rest') =>
      match deleteRow y row with
      | none => none
      | some (x, row') => some (x, row' :: rest')

/-- Append value `q` to the end of row `r` of `Q` (creating a new row `[q]` if `r = Q.length`). -/
def appendAtRow : ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | 0, q, [] => [[q]]
  | 0, q, row :: rest => (row ++ [q]) :: rest
  | _ + 1, q, [] => [[q]]
  | r + 1, q, row :: rest => row :: appendAtRow r q rest

/-- Remove the last element of row `r` of `Q` (dropping the row if it becomes empty). -/
def removeLastAtRow : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | 0, row :: rest =>
    match popLast row with
    | some (_, []) => rest
    | some (_, a :: as) => (a :: as) :: rest
    | none => rest
  | r + 1, row :: rest => row :: removeLastAtRow r rest

/-- Row `r` is a corner of `T` if `r < T.length` and row `r` is strictly longer than row `r + 1`
    (if row `r + 1` exists). -/
def IsCorner (T : List (List ℕ)) (r : ℕ) : Prop :=
  r < T.length ∧ (r + 1 < T.length → (T.getD (r + 1) []).length < (T.getD r []).length)

lemma insertTableau_head {x : ℕ} {T : List (List ℕ)} :
    ∃ row' rest', (insertTableau x T).1 = row' :: rest' ∧
      row' = (insertRow x (T.headD [])).1 := by
  cases T with
  | nil => exact ⟨[x], [], rfl, rfl⟩
  | cons row rest =>
    simp only [insertTableau, List.headD_cons]
    cases h : insertRow x row with
    | mk row' b =>
      cases b with
      | none => exact ⟨row', rest, rfl, rfl⟩
      | some y => exact ⟨row', (insertTableau y rest).1, rfl, rfl⟩

lemma insertTableau_isSSYT {n x : ℕ} {T : List (List ℕ)}
    (hT : IsSSYT n T) (hx : x < n) :
    IsSSYT n (insertTableau x T).1 := by
  induction T generalizing x with
  | nil =>
    refine ⟨?_, List.IsChain.singleton _⟩
    simp only [insertTableau, List.mem_singleton, forall_eq]
    exact ⟨by simp, List.pairwise_singleton _ _, by simpa using hx⟩
  | cons row rest ih =>
    simp only [insertTableau]
    cases hins : insertRow x row with
    | mk row' b =>
      have hrow'_ne : row' ≠ [] := by
        have := insertRow_ne_nil x row
        rw [hins] at this
        exact this
      have hrow'_pw : row'.Pairwise (· ≤ ·) := by
        have := insertRow_pairwise (x := x) hT.head_pairwise
        rw [hins] at this
        exact this
      have hrow'_lt : ∀ z ∈ row', z < n := by
        intro z hz
        have hz' : z ∈ (insertRow x row).1 := by rw [hins]; exact hz
        rcases insertRow_mem hz' with rfl | hmem
        · exact hx
        · exact hT.head_lt z hmem
      cases b with
      | none =>
        refine ⟨?_, ?_⟩
        · intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hmem
          · exact ⟨hrow'_ne, hrow'_pw, hrow'_lt⟩
          · exact hT.1 r (List.mem_cons_of_mem row hmem)
        · cases rest with
          | nil => exact List.IsChain.singleton _
          | cons r2 rest2 =>
            rw [List.isChain_cons_cons]
            refine ⟨?_, (List.isChain_cons_cons.mp hT.2).2⟩
            have := hT.colStrict_head.insertRow_left x
            rw [hins] at this
            exact this
      | some y =>
        have hy : y < n := hT.head_lt y (insertRow_bumped_mem hins)
        have hrest' := ih hT.tail hy
        refine ⟨?_, ?_⟩
        · intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hmem
          · exact ⟨hrow'_ne, hrow'_pw, hrow'_lt⟩
          · exact hrest'.1 r hmem
        · obtain ⟨r2', rest2', heq, hr2'⟩ := insertTableau_head (x := y) (T := rest)
          dsimp only
          rw [heq, List.isChain_cons_cons]
          refine ⟨?_, ?_⟩
          · rw [hr2']
            cases rest with
            | nil => exact (ColStrict.nil row).insertRow_both hins
            | cons r2 rest2 => exact hT.colStrict_head.insertRow_both hins
          · rw [← heq]
            exact hrest'.2

lemma insertTableau_shape {x : ℕ} {T Q : List (List ℕ)}
    (hshape : T.map List.length = Q.map List.length) (q : ℕ) :
    (insertTableau x T).1.map List.length =
      (appendAtRow (insertTableau x T).2 q Q).map List.length := by
  induction T generalizing x Q with
  | nil =>
    cases Q with
    | nil => rfl
    | cons _ _ => simp at hshape
  | cons row rest ih =>
    cases Q with
    | nil => simp at hshape
    | cons qrow qrest =>
      simp only [List.map_cons, List.cons.injEq] at hshape
      simp only [insertTableau]
      cases hins : insertRow x row with
      | mk row' b =>
        cases b with
        | none =>
          have hfst : row' = row ++ [x] := by
            have := insertRow_eq_none_fst (x := x) (row := row) (by rw [hins])
            rw [hins] at this
            exact this
          simp [appendAtRow, hfst, hshape.1, hshape.2]
        | some y =>
          have hlen : row'.length = row.length := insertRow_length_some hins
          simp only [appendAtRow, List.map_cons, hlen, hshape.1, List.cons.injEq, true_and]
          exact ih hshape.2

lemma insertTableau_row_le_length {x : ℕ} {T : List (List ℕ)} :
    (insertTableau x T).2 ≤ T.length := by
  induction T generalizing x with
  | nil => simp [insertTableau]
  | cons row rest ih =>
    simp only [insertTableau]
    cases hins : insertRow x row with
    | mk row' b =>
      cases b with
      | none => simp
      | some y =>
        simp only [List.length_cons]
        exact Nat.succ_le_succ ih

lemma insertTableau_tabSize {x : ℕ} {T : List (List ℕ)} :
    tabSize (insertTableau x T).1 = tabSize T + 1 := by
  induction T generalizing x with
  | nil => simp [insertTableau, tabSize]
  | cons row rest ih =>
    simp only [insertTableau, tabSize, List.map_cons, List.sum_cons]
    cases h : insertRow x row with
    | mk row' b =>
      cases b with
      | none =>
        have hfst : row' = row ++ [x] := by
          have := insertRow_eq_none_fst (x := x) (row := row) (by rw [h])
          rw [h] at this
          exact this
        simp [hfst]
        omega
      | some y =>
        have hlen := insertRow_length_some h
        simp only [List.map_cons, List.sum_cons, hlen]
        have := ih (x := y)
        simp only [tabSize] at this
        omega

lemma insertTableau_col_len {n x : ℕ} {T : List (List ℕ)} (hT : IsSSYT n T) (hx : x < n) :
    (insertTableau x T).2 > 0 →
      (T.getD (insertTableau x T).2 []).length < (T.getD ((insertTableau x T).2 - 1) []).length := by
  induction T generalizing x with
  | nil => simp [insertTableau]
  | cons row rest ih =>
    simp only [insertTableau]
    cases h : insertRow x row with
    | mk row' b =>
      cases b with
      | none => simp
      | some y =>
        intro _
        have hy : y < n := hT.head_lt y (insertRow_bumped_mem h)
        cases hr : (insertTableau y rest).2 with
        | zero =>
          dsimp only
          rw [hr]
          simp only [Nat.add_sub_cancel, List.getD_cons_succ, List.getD_cons_zero]
          have hlen_row : row'.length = row.length := insertRow_length_some h
          cases rest with
          | nil =>
            simp only [List.getD_nil, List.length_nil]
            exact List.length_pos_of_ne_nil hT.head_nonempty
          | cons r2 rest2 =>
            simp only [insertTableau] at hr
            cases h2 : insertRow y r2 with
            | mk r2' b2 =>
              rw [h2] at hr
              cases b2 with
              | none =>
                have hr2' : r2' = r2 ++ [y] := by
                  have := insertRow_eq_none_fst (x := y) (row := r2) (by rw [h2])
                  rw [h2] at this
                  exact this
                have hcol : ColStrict row' r2' := by
                  have := hT.colStrict_head.insertRow_both h
                  rw [h2] at this
                  exact this
                have hle := hcol.length_le
                rw [hr2', hlen_row, List.length_append, List.length_singleton] at hle
                simpa using Nat.lt_of_succ_le hle
              | some _ => simp at hr
        | succ r' =>
          dsimp only
          rw [hr]
          have hih := ih hT.tail hy
          rw [hr] at hih
          simpa using hih (Nat.succ_pos r')

lemma deleteTableau_insertTableau {n x : ℕ} {T : List (List ℕ)}
    (hT : IsSSYT n T) :
    deleteTableau (insertTableau x T).2 (insertTableau x T).1 = some (x, T) := by
  induction T generalizing x with
  | nil => simp [insertTableau, deleteTableau, popLast]
  | cons row rest ih =>
    simp only [insertTableau]
    cases hins : insertRow x row with
    | mk row' b =>
      cases b with
      | none =>
        have hfst : row' = row ++ [x] := by
          have := insertRow_eq_none_fst (x := x) (row := row) (by rw [hins])
          rw [hins] at this
          exact this
        simp only [deleteTableau, hfst, popLast_append_singleton]
        cases hrow : row with
        | nil => exact absurd hrow hT.head_nonempty
        | cons a as => rfl
      | some y =>
        simp only [deleteTableau]
        rw [ih hT.tail]
        dsimp only
        rw [deleteRow_insertRow hT.head_pairwise hins]

lemma deleteTableau_exists {n r : ℕ} {T : List (List ℕ)}
    (hT : IsSSYT n T) (hcor : IsCorner T r) :
    ∃ x T', deleteTableau r T = some (x, T') ∧ IsSSYT n T' ∧
      x < n ∧ insertTableau x T' = (T, r) := by
  induction T generalizing r with
  | nil => exact absurd hcor.1 (by simp)
  | cons row rest ih =>
    cases r with
    | zero =>
      obtain ⟨x, row', hpop⟩ := popLast_ne_none_of_ne_nil hT.head_nonempty
      have hrow_eq : row = row' ++ [x] := popLast_eq_some_iff.mp hpop
      have hx : x < n := hT.head_lt x (by rw [hrow_eq]; simp)
      have hpw_all : ∀ a ∈ row', a ≤ x := by
        have hpw := hT.head_pairwise
        rw [hrow_eq, List.pairwise_append] at hpw
        intro a ha
        exact hpw.2.2 a ha x List.mem_cons_self
      have hins_row' : insertRow x row' = (row, none) := by
        have hnone : (insertRow x row').2 = none := insertRow_none_iff.mpr hpw_all
        have hfst : (insertRow x row').1 = row' ++ [x] := insertRow_eq_none_fst hnone
        exact Prod.ext (by rw [hfst, hrow_eq]) hnone
      cases row' with
      | nil =>
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons r2 rest2 =>
            have hlt := hcor.2 (by simp)
            simp only [List.getD_cons_succ, List.getD_cons_zero, hrow_eq, List.nil_append,
              List.length_singleton] at hlt
            have : 0 < r2.length := List.length_pos_of_ne_nil hT.tail.head_nonempty
            omega
        subst hrest_nil
        refine ⟨x, [], ?_, IsSSYT.nil n, hx, ?_⟩
        · simp [deleteTableau, hpop]
        · simp [insertTableau, hrow_eq]
      | cons a as =>
        refine ⟨x, (a :: as) :: rest, ?_, ?_, hx, ?_⟩
        · simp [deleteTableau, hpop]
        · refine ⟨?_, ?_⟩
          · intro r hr
            simp only [List.mem_cons] at hr
            rcases hr with rfl | hmem
            · refine ⟨by simp, ?_, fun z hz => hT.head_lt z (by rw [hrow_eq]; exact List.mem_append_left _ hz)⟩
              have hpw := hT.head_pairwise
              rw [hrow_eq, List.pairwise_append] at hpw
              exact hpw.1
            · exact hT.1 r (List.mem_cons_of_mem row hmem)
          · cases rest with
            | nil => exact List.IsChain.singleton _
            | cons r2 rest2 =>
              rw [List.isChain_cons_cons]
              refine ⟨?_, (List.isChain_cons_cons.mp hT.2).2⟩
              have hlt := hcor.2 (by simp)
              simp only [List.getD_cons_succ, List.getD_cons_zero, hrow_eq,
                List.length_append, List.length_singleton] at hlt
              have hcol := hT.colStrict_head
              rw [hrow_eq] at hcol
              exact hcol.dropLast_left (by omega)
        · simp [insertTableau, hins_row']
    | succ r' =>
      have hcor_rest : IsCorner rest r' := by
        refine ⟨Nat.lt_of_succ_lt_succ hcor.1, fun hlt => ?_⟩
        exact hcor.2 (Nat.succ_lt_succ hlt)
      obtain ⟨y, rest', hdel_rest, hrest'_ssyt, hy, hins_rest⟩ := ih hT.tail hcor_rest
      have hdel_row_col : ∃ x row', deleteRow y row = some (x, row') ∧
          (∀ r2 rest2, rest' = r2 :: rest2 → ColStrict row' r2) := by
        cases rest with
        | nil => simp [deleteTableau] at hdel_rest
        | cons r2 rest2 =>
          have hcol_rr2 := hT.colStrict_head
          cases r' with
          | zero =>
            simp only [deleteTableau] at hdel_rest
            cases hpop2 : popLast r2 with
            | none => simp [hpop2] at hdel_rest
            | some p =>
              rcases p with ⟨p1, p2⟩
              rw [hpop2] at hdel_rest
              have hr2_eq : r2 = p2 ++ [p1] := popLast_eq_some_iff.mp hpop2
              cases p2 with
              | nil =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hdel_rest
                rcases hdel_rest with ⟨rfl, rfl⟩
                have hrest2_nil : rest2 = [] := by
                  cases rest2 with
                  | nil => rfl
                  | cons r3 rest3 =>
                    have hlt := hcor_rest.2 (by simp)
                    simp only [List.getD_cons_succ, List.getD_cons_zero, hr2_eq,
                      List.nil_append, List.length_singleton] at hlt
                    have : 0 < r3.length := List.length_pos_of_ne_nil hT.tail.tail.head_nonempty
                    omega
                subst hrest2_nil
                obtain ⟨x, row', hd, _⟩ := (hr2_eq ▸ hcol_rr2).deleteRow_popLast
                exact ⟨x, row', hd, by simp⟩
              | cons b bs =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hdel_rest
                rcases hdel_rest with ⟨rfl, rfl⟩
                obtain ⟨x, row', hd, hcol'⟩ := (hr2_eq ▸ hcol_rr2).deleteRow_popLast
                exact ⟨x, row', hd, fun r2' rest2' heq => by cases heq; exact hcol'⟩
          | succ r'' =>
            simp only [deleteTableau] at hdel_rest
            cases hdel2 : deleteTableau r'' rest2 with
            | none => simp [hdel2] at hdel_rest
            | some p =>
              rcases p with ⟨p1, p2⟩
              rw [hdel2] at hdel_rest
              dsimp only at hdel_rest
              cases hdr2 : deleteRow p1 r2 with
              | none => simp [hdr2] at hdel_rest
              | some q =>
                rcases q with ⟨q1, q2⟩
                rw [hdr2] at hdel_rest
                simp only [Option.some.injEq, Prod.mk.injEq] at hdel_rest
                rcases hdel_rest with ⟨rfl, rfl⟩
                obtain ⟨x, row', hd, hcol'⟩ := hcol_rr2.deleteRow_both hdr2
                exact ⟨x, row', hd, fun r2' rest2' heq => by cases heq; exact hcol'⟩
      obtain ⟨x, row', hdel_row, hcol_rest'⟩ := hdel_row_col
      have hx : x < n := hT.head_lt x (deleteRow_mem_bumped hdel_row).1
      have hrow'_ne : row' ≠ [] := by
        intro hnil
        have hlen := deleteRow_length hdel_row
        rw [hnil] at hlen
        exact hT.head_nonempty (List.eq_nil_of_length_eq_zero hlen.symm)
      refine ⟨x, row' :: rest', ?_, ?_, hx, ?_⟩
      · simp [deleteTableau, hdel_rest, hdel_row]
      · refine ⟨?_, ?_⟩
        · intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hmem
          · refine ⟨hrow'_ne, deleteRow_pairwise hT.head_pairwise hdel_row, fun z hz => ?_⟩
            rcases deleteRow_mem hdel_row hz with rfl | hmem'
            · exact hy
            · exact hT.head_lt z hmem'
          · exact hrest'_ssyt.1 r hmem
        · cases rest' with
          | nil => exact List.IsChain.singleton _
          | cons r2' rest2' =>
            rw [List.isChain_cons_cons]
            exact ⟨hcol_rest' r2' rest2' rfl, hrest'_ssyt.2⟩
      · simp [insertTableau, insertRow_deleteRow hT.head_pairwise hdel_row, hins_rest]

lemma deleteTableau_shape {r x : ℕ} {T T' Q : List (List ℕ)}
    (hdel : deleteTableau r T = some (x, T'))
    (hshape : T.map List.length = Q.map List.length) :
    T'.map List.length = (removeLastAtRow r Q).map List.length := by
  induction T generalizing r x T' Q with
  | nil => simp [deleteTableau] at hdel
  | cons row rest ih =>
    cases Q with
    | nil => simp at hshape
    | cons qrow qrest =>
      simp only [List.map_cons, List.cons.injEq] at hshape
      cases r with
      | zero =>
        simp only [deleteTableau] at hdel
        cases hpop : popLast row with
        | none => simp [hpop] at hdel
        | some p =>
          rcases p with ⟨p1, p2⟩
          rw [hpop] at hdel
          have hrow_eq : row = p2 ++ [p1] := popLast_eq_some_iff.mp hpop
          have hqrow_ne : qrow ≠ [] := by
            intro hnil
            rw [hnil, hrow_eq] at hshape
            simp at hshape
          obtain ⟨qy, qrow', hqpop⟩ := popLast_ne_none_of_ne_nil hqrow_ne
          have hqrow_eq : qrow = qrow' ++ [qy] := popLast_eq_some_iff.mp hqpop
          have hlen_eq : p2.length = qrow'.length := by
            have := hshape.1
            rw [hrow_eq, hqrow_eq] at this
            simpa using this
          cases p2 with
          | nil =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hdel
            rcases hdel with ⟨rfl, rfl⟩
            have hqrow'_nil : qrow' = [] := List.eq_nil_of_length_eq_zero hlen_eq.symm
            simp [removeLastAtRow, hqpop, hqrow'_nil, hshape.2]
          | cons a as =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hdel
            rcases hdel with ⟨rfl, rfl⟩
            cases hq2 : qrow' with
            | nil => simp [hq2] at hlen_eq
            | cons b bs =>
              rw [hq2] at hlen_eq
              simp [removeLastAtRow, hqpop, hq2, hlen_eq, hshape.2]
      | succ r' =>
        simp only [deleteTableau] at hdel
        cases hdel_rest : deleteTableau r' rest with
        | none => simp [hdel_rest] at hdel
        | some p =>
          rcases p with ⟨p1, p2⟩
          rw [hdel_rest] at hdel
          dsimp only at hdel
          cases hdel_row : deleteRow p1 row with
          | none => simp [hdel_row] at hdel
          | some q =>
            rcases q with ⟨q1, q2⟩
            rw [hdel_row] at hdel
            simp only [Option.some.injEq, Prod.mk.injEq] at hdel
            rcases hdel with ⟨rfl, rfl⟩
            simp only [removeLastAtRow, List.map_cons, deleteRow_length hdel_row,
              hshape.1, List.cons.injEq, true_and]
            exact ih hdel_rest hshape.2

/-! ### Section 5: Forward and Dual Bumping Lemmas for Tableaux -/

lemma insertTableau_row_le {n x y : ℕ} {T : List (List ℕ)}
    (hT : IsSSYT n T) (hxy : x ≤ y) :
    (insertTableau y (insertTableau x T).1).2 ≤ (insertTableau x T).2 := by
  induction T generalizing x y with
  | nil =>
    simp [insertTableau, insertRow, show ¬ (y < x) by omega]
  | cons row rest ih =>
    simp only [insertTableau]
    cases h1 : insertRow x row with
    | mk row1 b1 =>
      cases b1 with
      | none =>
        have h2 : (insertRow y row1).2 = none := insertRow_none_le hxy h1
        simp only [insertTableau]
        cases h2' : insertRow y row1 with
        | mk row2 b2 =>
          rw [h2'] at h2
          cases b2 with
          | none => simp
          | some _ => cases h2
      | some x' =>
        simp only [insertTableau]
        cases h2 : insertRow y row1 with
        | mk row2 b2 =>
          cases b2 with
          | none => exact Nat.zero_le _
          | some y' =>
            have hx'y' : x' ≤ y' := insertRow_bump_le hT.head_pairwise hxy h1 h2
            exact Nat.succ_le_succ (ih hT.tail hx'y')

lemma insertTableau_row_lt {x y : ℕ} {T : List (List ℕ)} (hyx : y < x) :
    (insertTableau x T).2 < (insertTableau y (insertTableau x T).1).2 := by
  induction T generalizing x y with
  | nil =>
    simp [insertTableau, insertRow, hyx]
  | cons row rest ih =>
    simp only [insertTableau]
    cases h1 : insertRow x row with
    | mk row1 b1 =>
      cases b1 with
      | none =>
        obtain ⟨y', hy'⟩ := insertRow_bump_lt_of_none hyx h1
        simp only [insertTableau]
        cases h2 : insertRow y row1 with
        | mk row2 b2 =>
          rw [h2] at hy'
          cases b2 with
          | none => cases hy'
          | some y'' => exact Nat.zero_lt_succ _
      | some x' =>
        obtain ⟨y', hy', hlt⟩ := insertRow_bump_lt hyx h1
        simp only [insertTableau]
        cases h2 : insertRow y row1 with
        | mk row2 b2 =>
          rw [h2] at hy'
          cases b2 with
          | none => cases hy'
          | some y'' =>
            simp only [Option.some.injEq] at hy'
            subst hy'
            exact Nat.succ_lt_succ (ih hlt)

/-! ### Section 6: Maximum entry and topmost row of `Q` -/

/-- Maximum entry in a list of lists (returns `0` if empty). -/
def maxEntry (Q : List (List ℕ)) : ℕ :=
  Q.foldl (fun acc row => row.foldl max acc) 0

lemma foldl_max_ge_init (row : List ℕ) (acc : ℕ) : acc ≤ row.foldl max acc := by
  induction row generalizing acc with
  | nil => exact le_refl acc
  | cons a as ih => exact le_trans (le_max_left acc a) (ih (max acc a))

lemma mem_le_foldl_max {row : List ℕ} {x : ℕ} (hx : x ∈ row) (acc : ℕ) :
    x ≤ row.foldl max acc := by
  induction row generalizing acc with
  | nil => cases hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right acc x) (foldl_max_ge_init as (max acc x))
    · exact ih hmem (max acc a)

lemma foldl_max_le {row : List ℕ} {acc m : ℕ} (hacc : acc ≤ m) (hrow : ∀ x ∈ row, x ≤ m) :
    row.foldl max acc ≤ m := by
  induction row generalizing acc with
  | nil => exact hacc
  | cons a as ih =>
    exact ih (max_le hacc (hrow a List.mem_cons_self))
      (fun x hx => hrow x (List.mem_cons_of_mem a hx))

lemma foldl_max_mem_or_eq (row : List ℕ) (acc : ℕ) :
    row.foldl max acc = acc ∨ row.foldl max acc ∈ row := by
  induction row generalizing acc with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases ih (max acc a) with h | h
    · rw [h]
      rcases max_choice acc a with h1 | h2
      · exact Or.inl h1
      · rw [h2]
        exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem a h)

lemma foldl_maxEntry_ge_init (Q : List (List ℕ)) (acc : ℕ) :
    acc ≤ Q.foldl (fun a row => row.foldl max a) acc := by
  induction Q generalizing acc with
  | nil => exact le_refl acc
  | cons row rest ih =>
    exact le_trans (foldl_max_ge_init row acc) (ih (row.foldl max acc))

lemma mem_le_maxEntry_aux {Q : List (List ℕ)} {row : List ℕ} {x : ℕ}
    (hrow : row ∈ Q) (hx : x ∈ row) (acc : ℕ) :
    x ≤ Q.foldl (fun a r => r.foldl max a) acc := by
  induction Q generalizing acc with
  | nil => cases hrow
  | cons r rest ih =>
    rcases List.mem_cons.mp hrow with rfl | hmem
    · exact le_trans (mem_le_foldl_max hx acc) (foldl_maxEntry_ge_init rest _)
    · exact ih hmem _

lemma mem_le_maxEntry {Q : List (List ℕ)} {row : List ℕ} {x : ℕ}
    (hrow : row ∈ Q) (hx : x ∈ row) : x ≤ maxEntry Q :=
  mem_le_maxEntry_aux hrow hx 0

lemma maxEntry_le_aux {Q : List (List ℕ)} {acc m : ℕ}
    (hacc : acc ≤ m) (hQ : ∀ row ∈ Q, ∀ x ∈ row, x ≤ m) :
    Q.foldl (fun a r => r.foldl max a) acc ≤ m := by
  induction Q generalizing acc with
  | nil => exact hacc
  | cons r rest ih =>
    exact ih (foldl_max_le hacc (hQ r List.mem_cons_self))
      (fun row hrow => hQ row (List.mem_cons_of_mem r hrow))

lemma maxEntry_le {Q : List (List ℕ)} {m : ℕ}
    (hQ : ∀ row ∈ Q, ∀ x ∈ row, x ≤ m) : maxEntry Q ≤ m :=
  maxEntry_le_aux (Nat.zero_le m) hQ

lemma maxEntry_exists_mem_aux (Q : List (List ℕ)) (acc : ℕ) :
    Q.foldl (fun a r => r.foldl max a) acc = acc ∨
    ∃ row ∈ Q, Q.foldl (fun a r => r.foldl max a) acc ∈ row := by
  induction Q generalizing acc with
  | nil => exact Or.inl rfl
  | cons r rest ih =>
    simp only [List.foldl_cons]
    rcases ih (r.foldl max acc) with h | ⟨row, hrow, hmem⟩
    · rw [h]
      rcases foldl_max_mem_or_eq r acc with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ⟨r, List.mem_cons_self, h2⟩
    · exact Or.inr ⟨row, List.mem_cons_of_mem r hrow, hmem⟩

lemma maxEntry_exists_mem {n : ℕ} {Q : List (List ℕ)} (hQ : IsSSYT n Q) (hne : Q ≠ []) :
    ∃ row ∈ Q, maxEntry Q ∈ row := by
  rcases maxEntry_exists_mem_aux Q 0 with h0 | hmem
  · cases Q with
    | nil => exact absurd rfl hne
    | cons r rest =>
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil r hQ.head_nonempty
      have hle : x ≤ maxEntry (r :: rest) := mem_le_maxEntry List.mem_cons_self hx
      have hx0 : x = 0 := by rw [maxEntry, h0] at hle; omega
      exact ⟨r, List.mem_cons_self, by rw [maxEntry, h0, ← hx0]; exact hx⟩
  · exact hmem

/-- The minimum (topmost) row index containing value `q`, or `Q.length` if absent. -/
def topmostRow (q : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | row :: rest => if q ∈ row then 0 else topmostRow q rest + 1

lemma topmostRow_lt {q : ℕ} {Q : List (List ℕ)} (h : ∃ row ∈ Q, q ∈ row) :
    topmostRow q Q < Q.length := by
  induction Q with
  | nil => simp at h
  | cons row rest ih =>
    simp only [topmostRow]
    split_ifs with hmem
    · simp
    · rcases h with ⟨r, hr, hqr⟩
      rcases List.mem_cons.mp hr with rfl | hmem'
      · exact absurd hqr hmem
      · exact Nat.succ_lt_succ (ih ⟨r, hmem', hqr⟩)

lemma topmostRow_mem {q : ℕ} {Q : List (List ℕ)} (h : ∃ row ∈ Q, q ∈ row) :
    q ∈ Q.getD (topmostRow q Q) [] := by
  induction Q with
  | nil => simp at h
  | cons row rest ih =>
    simp only [topmostRow]
    split_ifs with hmem
    · simpa using hmem
    · rcases h with ⟨r, hr, hqr⟩
      rcases List.mem_cons.mp hr with rfl | hmem'
      · exact absurd hqr hmem
      · simpa using ih ⟨r, hmem', hqr⟩

lemma not_mem_of_lt_topmostRow {q i : ℕ} {Q : List (List ℕ)} (hi : i < topmostRow q Q) :
    q ∉ Q.getD i [] := by
  induction Q generalizing i with
  | nil => simp [topmostRow] at hi
  | cons row rest ih =>
    simp only [topmostRow] at hi
    split_ifs at hi with hmem
    · omega
    · cases i with
      | zero => simpa using hmem
      | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

lemma topmostRow_eq_of_mem_and_above {q r : ℕ} {Q : List (List ℕ)}
    (hr : r < Q.length) (hmem : q ∈ Q.getD r [])
    (habove : ∀ i < r, q ∉ Q.getD i []) :
    topmostRow q Q = r := by
  induction Q generalizing r with
  | nil => simp at hr
  | cons row rest ih =>
    cases r with
    | zero =>
      simp only [List.getD_cons_zero] at hmem
      simp [topmostRow, hmem]
    | succ r' =>
      have h0 : q ∉ row := by simpa using habove 0 (Nat.zero_lt_succ r')
      simp only [topmostRow, h0, ↓reduceIte]
      congr 1
      exact ih (Nat.lt_of_succ_lt_succ hr) (by simpa using hmem)
        (fun i hi => by simpa using habove (i + 1) (Nat.succ_lt_succ hi))

lemma pairwise_getLast_eq_of_mem_max {row : List ℕ} {q x : ℕ} {row' : List ℕ}
    (hpw : row.Pairwise (· ≤ ·)) (hpop : popLast row = some (x, row'))
    (hmem : q ∈ row) (hmax : ∀ z ∈ row, z ≤ q) :
    x = q := by
  have heq : row = row' ++ [x] := popLast_eq_some_iff.mp hpop
  have hxle : x ≤ q := hmax x (by rw [heq]; simp)
  rw [heq] at hpw hmem
  rw [List.pairwise_append] at hpw
  rcases List.mem_append.mp hmem with h1 | h2
  · have hqle : q ≤ x := hpw.2.2 q h1 x List.mem_cons_self
    omega
  · simp only [List.mem_singleton] at h2
    exact h2.symm

lemma topmostRow_maxEntry_props {n : ℕ} {Q : List (List ℕ)}
    (hQ : IsSSYT n Q) (hne : Q ≠ []) :
    let q := maxEntry Q
    let r := topmostRow q Q
    IsCorner Q r ∧
    IsSSYT n (removeLastAtRow r Q) ∧
    (∀ row ∈ removeLastAtRow r Q, ∀ x ∈ row, x ≤ q) ∧
    appendAtRow r q (removeLastAtRow r Q) = Q ∧
    (∀ i < r, q ∉ (removeLastAtRow r Q).getD i []) := by
  intro q r
  have hex : ∃ row ∈ Q, q ∈ row := maxEntry_exists_mem hQ hne
  have hr_lt : r < Q.length := topmostRow_lt hex
  have hmem_r : q ∈ Q.getD r [] := topmostRow_mem hex
  have hmax_all : ∀ row ∈ Q, ∀ x ∈ row, x ≤ q := fun row hr x hx => mem_le_maxEntry hr hx
  have hcor : IsCorner Q r := by
    refine ⟨hr_lt, fun hr1 => ?_⟩
    by_contra hge
    push Not at hge
    have hget : ∀ k (hk : k < Q.length), Q.getD k [] = Q[k] := fun k hk => List.getD_eq_getElem Q [] hk
    rw [hget r hr_lt, hget (r + 1) hr1] at hge
    have hcol : ColStrict Q[r] Q[r + 1] := List.isChain_iff_getElem.mp hQ.2 r hr1
    have hlen_eq : Q[r + 1].length = Q[r].length := le_antisymm hcol.length_le hge
    have hrow_ne : Q[r] ≠ [] := (hQ.1 Q[r] (List.getElem_mem hr_lt)).1
    obtain ⟨x, row', hpop⟩ := popLast_ne_none_of_ne_nil hrow_ne
    have hx_eq : x = q := pairwise_getLast_eq_of_mem_max
      (hQ.1 Q[r] (List.getElem_mem hr_lt)).2.1 hpop
      (by rwa [← hget r hr_lt]) (hmax_all Q[r] (List.getElem_mem hr_lt))
    have hlast_idx : Q[r].length - 1 < Q[r + 1].length := by
      have : 0 < Q[r].length := List.length_pos_of_ne_nil hrow_ne
      omega
    have hlt_col := hcol.getElem_lt (Q[r].length - 1) hlast_idx
    have hval_r : Q[r][Q[r].length - 1]'(by have := List.length_pos_of_ne_nil hrow_ne; omega) = q := by
      have heq := popLast_eq_some_iff.mp hpop
      rw [hx_eq] at heq
      simp [heq]
    have hle_q : Q[r + 1][Q[r].length - 1]'hlast_idx ≤ q :=
      hmax_all Q[r + 1] (List.getElem_mem hr1) _ (List.getElem_mem hlast_idx)
    omega
  suffices ∀ (q : ℕ) (Q : List (List ℕ)) (r : ℕ),
      IsSSYT n Q → IsCorner Q r → q ∈ Q.getD r [] →
      (∀ row ∈ Q, ∀ x ∈ row, x ≤ q) →
      (∀ i < r, q ∉ Q.getD i []) →
      IsSSYT n (removeLastAtRow r Q) ∧
      (∀ row ∈ removeLastAtRow r Q, ∀ x ∈ row, x ≤ q) ∧
      appendAtRow r q (removeLastAtRow r Q) = Q ∧
      (∀ i < r, q ∉ (removeLastAtRow r Q).getD i []) by
    exact ⟨hcor, this q Q r hQ hcor hmem_r hmax_all (fun i hi => not_mem_of_lt_topmostRow hi)⟩
  clear hQ hne q r hex hr_lt hmem_r hmax_all hcor
  intro q Q r hQ hcor hmem hmax habove
  induction Q generalizing r with
  | nil => exact absurd hcor.1 (by simp)
  | cons row rest ih =>
    cases r with
    | zero =>
      simp only [List.getD_cons_zero] at hmem
      obtain ⟨x, row', hpop⟩ := popLast_ne_none_of_ne_nil hQ.head_nonempty
      have hx_eq : x = q := pairwise_getLast_eq_of_mem_max hQ.head_pairwise hpop hmem
        (hmax row List.mem_cons_self)
      have hrow_eq : row = row' ++ [q] := by
        rw [← hx_eq]
        exact popLast_eq_some_iff.mp hpop
      cases row' with
      | nil =>
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons r2 rest2 =>
            have hlt := hcor.2 (by simp)
            simp only [List.getD_cons_succ, List.getD_cons_zero, hrow_eq, List.nil_append,
              List.length_singleton] at hlt
            have : 0 < r2.length := List.length_pos_of_ne_nil hQ.tail.head_nonempty
            omega
        subst hrest_nil
        refine ⟨?_, ?_, ?_, by simp⟩
        · simp [removeLastAtRow, hpop, IsSSYT.nil]
        · simp [removeLastAtRow, hpop]
        · rw [removeLastAtRow, hpop]
          simp [appendAtRow, hrow_eq]
      | cons a as =>
        refine ⟨?_, ?_, ?_, by simp⟩
        · simp only [removeLastAtRow, hpop]
          refine ⟨?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hmem'
            · refine ⟨by simp, ?_, fun z hz => hQ.head_lt z (by rw [hrow_eq]; exact List.mem_append_left _ hz)⟩
              have hpw := hQ.head_pairwise
              rw [hrow_eq, List.pairwise_append] at hpw
              exact hpw.1
            · exact hQ.1 r (List.mem_cons_of_mem row hmem')
          · cases rest with
            | nil => exact List.IsChain.singleton _
            | cons r2 rest2 =>
              rw [List.isChain_cons_cons]
              refine ⟨?_, (List.isChain_cons_cons.mp hQ.2).2⟩
              have hlt := hcor.2 (by simp)
              simp only [List.getD_cons_succ, List.getD_cons_zero, hrow_eq,
                List.length_append, List.length_singleton] at hlt
              have hcol := hQ.colStrict_head
              rw [hrow_eq] at hcol
              exact hcol.dropLast_left (by omega)
        · simp only [removeLastAtRow, hpop]
          intro r hr z hz
          rcases List.mem_cons.mp hr with rfl | hmem'
          · exact hmax row List.mem_cons_self z (by rw [hrow_eq]; exact List.mem_append_left _ hz)
          · exact hmax r (List.mem_cons_of_mem row hmem') z hz
        · rw [removeLastAtRow, hpop]
          simp [appendAtRow, hrow_eq]
    | succ r' =>
      have hcor' : IsCorner rest r' :=
        ⟨Nat.lt_of_succ_lt_succ hcor.1, fun h => hcor.2 (Nat.succ_lt_succ h)⟩
      obtain ⟨hssyt', hmax', happ', habove'⟩ := ih r' hQ.tail hcor'
        (by simpa using hmem)
        (fun r hr => hmax r (List.mem_cons_of_mem row hr))
        (fun i hi => by simpa using habove (i + 1) (Nat.succ_lt_succ hi))
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [removeLastAtRow]
        refine ⟨?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hmem'
          · exact hQ.1 r List.mem_cons_self
          · exact hssyt'.1 r hmem'
        · cases hrem : removeLastAtRow r' rest with
          | nil => exact List.IsChain.singleton _
          | cons r2' rest2' =>
            rw [List.isChain_cons_cons]
            refine ⟨?_, ?_⟩
            · cases rest with
              | nil => simp [removeLastAtRow] at hrem
              | cons r2 rest2 =>
                have hcol_rr2 := hQ.colStrict_head
                cases r' with
                | zero =>
                  simp only [removeLastAtRow] at hrem
                  cases hpop2 : popLast r2 with
                  | none =>
                    obtain ⟨_, _, hp⟩ := popLast_ne_none_of_ne_nil hQ.tail.head_nonempty
                    rw [hp] at hpop2; cases hpop2
                  | some p =>
                    rcases p with ⟨p1, p2⟩
                    rw [hpop2] at hrem
                    have hr2_eq : r2 = p2 ++ [p1] := popLast_eq_some_iff.mp hpop2
                    cases p2 with
                    | nil =>
                      have hrest2_nil : rest2 = [] := by
                        cases rest2 with
                        | nil => rfl
                        | cons r3 rest3 =>
                          have hlt := hcor'.2 (by simp)
                          simp only [List.getD_cons_succ, List.getD_cons_zero, hr2_eq,
                            List.nil_append, List.length_singleton] at hlt
                          have : 0 < r3.length := List.length_pos_of_ne_nil hQ.tail.tail.head_nonempty
                          omega
                      rw [hrest2_nil] at hrem; cases hrem
                    | cons b bs =>
                      cases hrem
                      rw [hr2_eq] at hcol_rr2
                      exact colStrict_of_getElem
                        (le_trans (by simp) hcol_rr2.length_le)
                        (fun j hj => by
                          have h1 := hcol_rr2.getElem_lt j
                            (by simp only [List.length_append, List.length_singleton]; omega)
                          have h2 : ((b :: bs) ++ [p1])[j]'(by simp only [List.length_append, List.length_singleton]; omega) =
                              (b :: bs)[j] := List.getElem_append_left hj
                          exact h2 ▸ h1)
                | succ r'' =>
                  simp only [removeLastAtRow, List.cons.injEq] at hrem
                  rw [← hrem.1]
                  exact hcol_rr2
            · rw [← hrem]
              exact hssyt'.2
      · simp only [removeLastAtRow]
        intro r hr z hz
        rcases List.mem_cons.mp hr with rfl | hmem'
        · exact hmax r List.mem_cons_self z hz
        · exact hmax' r hmem' z hz
      · simp [removeLastAtRow, appendAtRow, happ']
      · intro i hi
        cases i with
        | zero => simpa [removeLastAtRow] using habove 0 (Nat.zero_lt_succ r')
        | succ i' => simpa [removeLastAtRow] using habove' i' (Nat.lt_of_succ_lt_succ hi)

lemma appendAtRow_isSSYT {n r q : ℕ} {Q : List (List ℕ)}
    (hQ : IsSSYT n Q) (hq : q < n) (hr_le : r ≤ Q.length)
    (hmax : ∀ row ∈ Q, ∀ x ∈ row, x ≤ q)
    (habove : ∀ i < r, q ∉ Q.getD i [])
    (hcol_len : r > 0 → (Q.getD r []).length < (Q.getD (r - 1) []).length) :
    IsSSYT n (appendAtRow r q Q) ∧
    (∀ row ∈ appendAtRow r q Q, ∀ x ∈ row, x ≤ q) ∧
    q ∈ (appendAtRow r q Q).getD r [] ∧
    (∀ i < r, q ∉ (appendAtRow r q Q).getD i []) ∧
    topmostRow q (appendAtRow r q Q) = r := by
  have hmain : IsSSYT n (appendAtRow r q Q) ∧
      (∀ row ∈ appendAtRow r q Q, ∀ x ∈ row, x ≤ q) ∧
      q ∈ (appendAtRow r q Q).getD r [] ∧
      (∀ i < r, q ∉ (appendAtRow r q Q).getD i []) ∧
      r < (appendAtRow r q Q).length := by
    induction Q generalizing r with
    | nil =>
      have hr0 : r = 0 := by simpa using hr_le
      subst hr0
      refine ⟨?_, ?_, ?_, by simp, by simp [appendAtRow]⟩
      · refine ⟨?_, List.IsChain.singleton _⟩
        simp only [appendAtRow, List.mem_singleton, forall_eq]
        exact ⟨by simp, List.pairwise_singleton _ _, by simpa using hq⟩
      · simp [appendAtRow]
      · simp [appendAtRow]
    | cons row rest ih =>
      cases r with
      | zero =>
        refine ⟨?_, ?_, ?_, by simp, by simp [appendAtRow]⟩
        · refine ⟨?_, ?_⟩
          · intro r hr
            simp only [appendAtRow, List.mem_cons] at hr
            rcases hr with rfl | hmem
            · refine ⟨by simp, ?_, fun z hz => ?_⟩
              · rw [List.pairwise_append]
                exact ⟨hQ.head_pairwise, List.pairwise_singleton _ _,
                  fun a ha b hb => by
                    rw [List.mem_singleton.mp hb]
                    exact hmax row List.mem_cons_self a ha⟩
              · rcases List.mem_append.mp hz with h1 | h2
                · exact hQ.head_lt z h1
                · rw [List.mem_singleton.mp h2]; exact hq
            · exact hQ.1 r (List.mem_cons_of_mem row hmem)
          · simp only [appendAtRow]
            cases rest with
            | nil => exact List.IsChain.singleton _
            | cons r2 rest2 =>
              rw [List.isChain_cons_cons]
              exact ⟨hQ.colStrict_head.append_left q, (List.isChain_cons_cons.mp hQ.2).2⟩
        · intro r hr z hz
          simp only [appendAtRow, List.mem_cons] at hr
          rcases hr with rfl | hmem
          · rcases List.mem_append.mp hz with h1 | h2
            · exact hmax row List.mem_cons_self z h1
            · rw [List.mem_singleton.mp h2]
          · exact hmax r (List.mem_cons_of_mem row hmem) z hz
        · simp [appendAtRow]
      | succ r' =>
        have hcol_len' : r' > 0 → (rest.getD r' []).length < (rest.getD (r' - 1) []).length := by
          intro hr'pos
          have h := hcol_len (Nat.succ_pos r')
          cases r' with
          | zero => omega
          | succ r'' => simpa using h
        obtain ⟨hssyt', hmax', hmem', habove', hr'_lt⟩ := ih (r := r') hQ.tail
          (Nat.le_of_succ_le_succ hr_le)
          (fun r hr => hmax r (List.mem_cons_of_mem row hr))
          (fun i hi => by simpa using habove (i + 1) (Nat.succ_lt_succ hi))
          hcol_len'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [appendAtRow]
          refine ⟨?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hmem
            · exact hQ.1 r List.mem_cons_self
            · exact hssyt'.1 r hmem
          · cases r' with
            | zero =>
              have hlen0 : (rest.getD 0 []).length < row.length := by
                simpa using hcol_len (Nat.succ_pos 0)
              have hq_not_row : q ∉ row := by simpa using habove 0 (Nat.zero_lt_succ 0)
              have hrow_lt_q : ∀ x ∈ row, x < q := fun x hx =>
                lt_of_le_of_ne (hmax row List.mem_cons_self x hx) (fun heq => hq_not_row (heq ▸ hx))
              cases rest with
              | nil =>
                simp only [appendAtRow]
                rw [List.isChain_cons_cons]
                refine ⟨?_, List.IsChain.singleton _⟩
                cases hrow_eq : row with
                | nil => exact absurd hrow_eq hQ.head_nonempty
                | cons a as =>
                  exact ColStrict.cons (hrow_lt_q a (by rw [hrow_eq]; exact List.mem_cons_self)) (ColStrict.nil as)
              | cons r2 rest2 =>
                simp only [appendAtRow]
                rw [List.isChain_cons_cons]
                refine ⟨?_, hssyt'.2⟩
                refine colStrict_of_getElem (by simpa using hlen0) (fun j hj => ?_)
                simp only [List.length_append, List.length_singleton] at hj
                by_cases hlt : j < r2.length
                · simp only [List.getElem_append_left hlt]
                  exact hQ.colStrict_head.getElem_lt j hlt
                · have hjeq : j = r2.length := by omega
                  subst hjeq
                  simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                    List.getElem_cons_zero]
                  exact hrow_lt_q _ (List.getElem_mem _)
            | succ r'' =>
              cases rest with
              | nil => simp at hr_le
              | cons r2 rest2 =>
                simp only [appendAtRow]
                rw [List.isChain_cons_cons]
                exact ⟨hQ.colStrict_head, hssyt'.2⟩
        · intro r hr z hz
          simp only [appendAtRow, List.mem_cons] at hr
          rcases hr with rfl | hmem
          · exact hmax r List.mem_cons_self z hz
          · exact hmax' r hmem z hz
        · simpa [appendAtRow] using hmem'
        · intro i hi
          cases i with
          | zero => simpa [appendAtRow] using habove 0 (Nat.zero_lt_succ r')
          | succ i' => simpa [appendAtRow] using habove' i' (Nat.lt_of_succ_lt_succ hi)
        · simp only [appendAtRow, List.length_cons]
          exact Nat.succ_lt_succ hr'_lt
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1,
    topmostRow_eq_of_mem_and_above hmain.2.2.2.2 hmain.2.2.1 hmain.2.2.2.1⟩

lemma removeLastAtRow_appendAtRow {n r q : ℕ} {Q : List (List ℕ)}
    (hQ : IsSSYT n Q) (hr : r ≤ Q.length) :
    removeLastAtRow r (appendAtRow r q Q) = Q := by
  induction Q generalizing r with
  | nil =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp [appendAtRow, removeLastAtRow, popLast]
  | cons row rest ih =>
    cases r with
    | zero =>
      simp only [appendAtRow, removeLastAtRow, popLast_append_singleton]
      cases hrow : row with
      | nil => exact absurd hrow hQ.head_nonempty
      | cons a as => rfl
    | succ r' =>
      simp [appendAtRow, removeLastAtRow, ih hQ.tail (Nat.le_of_succ_le_succ hr)]

/-! ### Section 7: RSK Forward and Backward Maps -/

/-- Lexicographic order on `Fin n × Fin n` via `Fin n ×ₗ Fin n`. -/
abbrev Biword (n k : ℕ) :=
  { l : List (Fin n ×ₗ Fin n) // l.length = k ∧ l.Pairwise (· ≤ ·) }

/-- Pairs `(P, Q)` of SSYTs of the same shape with total size `k` and entries `< n`. -/
abbrev SSYTPair (n k : ℕ) :=
  { pq : List (List ℕ) × List (List ℕ) //
    IsSSYT n pq.1 ∧ IsSSYT n pq.2 ∧
    pq.1.map List.length = pq.2.map List.length ∧
    tabSize pq.1 = k }

/-- Forward RSK insertion of a list of pairs `(q, p)` into `(∅, ∅)`. -/
def rskForwardRaw {n : ℕ} : List (Fin n ×ₗ Fin n) → List (List ℕ) × List (List ℕ) :=
  List.foldl (fun pq qp =>
    let res := insertTableau (ofLex qp).2.val pq.1
    (res.1, appendAtRow res.2 (ofLex qp).1.val pq.2)) ([], [])

lemma rskForwardRaw_nil {n : ℕ} : rskForwardRaw ([] : List (Fin n ×ₗ Fin n)) = ([], []) := rfl

lemma rskForwardRaw_concat {n : ℕ} (l : List (Fin n ×ₗ Fin n)) (qp : Fin n ×ₗ Fin n) :
    rskForwardRaw (l ++ [qp]) =
      let pq := rskForwardRaw l
      let res := insertTableau (ofLex qp).2.val pq.1
      (res.1, appendAtRow res.2 (ofLex qp).1.val pq.2) := by
  simp [rskForwardRaw]

lemma getD_length_eq_of_map_length {A B : List (List ℕ)}
    (h : A.map List.length = B.map List.length) (i : ℕ) :
    (A.getD i []).length = (B.getD i []).length := by
  induction A generalizing B i with
  | nil =>
    cases B with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a as ih =>
    cases B with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      cases i with
      | zero => simpa using h.1
      | succ i' => exact ih h.2 i'

lemma rskForwardRaw_isSSYT_fst {n : ℕ} (l : List (Fin n ×ₗ Fin n)) :
    IsSSYT n (rskForwardRaw l).1 := by
  induction l using List.reverseRecOn with
  | nil => exact IsSSYT.nil n
  | append_singleton l' qp ih =>
    rw [rskForwardRaw_concat]
    exact insertTableau_isSSYT ih (ofLex qp).2.isLt

lemma rskForwardRaw_props {n : ℕ} (l : List (Fin n ×ₗ Fin n)) (hl : l.Pairwise (· ≤ ·)) :
    let pq := rskForwardRaw l
    IsSSYT n pq.1 ∧ IsSSYT n pq.2 ∧
    pq.1.map List.length = pq.2.map List.length ∧
    tabSize pq.1 = l.length ∧
    (∀ l' qp, l = l' ++ [qp] →
      (∀ row ∈ pq.2, ∀ x ∈ row, x ≤ (ofLex qp).1.val) ∧
      maxEntry pq.2 = (ofLex qp).1.val ∧
      topmostRow (ofLex qp).1.val pq.2 = (insertTableau (ofLex qp).2.val (rskForwardRaw l').1).2) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨IsSSYT.nil n, IsSSYT.nil n, rfl, rfl, ?_⟩
    intro l' qp heq
    simp at heq
  | append_singleton l' qp ih =>
    rw [List.pairwise_append] at hl
    obtain ⟨hP', hQ', hsh', hsz', hlast'⟩ := ih hl.1
    rw [rskForwardRaw_concat]
    set pq' := rskForwardRaw l'
    set res := insertTableau (ofLex qp).2.val pq'.1
    set P := res.1
    set r := res.2
    set Q := appendAtRow r (ofLex qp).1.val pq'.2
    have hP : IsSSYT n P := insertTableau_isSSYT hP' (ofLex qp).2.isLt
    have hsh : P.map List.length = Q.map List.length := insertTableau_shape hsh' (ofLex qp).1.val
    have hsz : tabSize P = (l' ++ [qp]).length := by
      simp [P, res, insertTableau_tabSize, hsz']
    have hr_le : r ≤ pq'.2.length := by
      have hlen_eq : pq'.1.length = pq'.2.length := by
        simpa using congrArg List.length hsh'
      rw [← hlen_eq]
      exact insertTableau_row_le_length
    have hcol_len : r > 0 → (pq'.2.getD r []).length < (pq'.2.getD (r - 1) []).length := by
      intro hrpos
      rw [← getD_length_eq_of_map_length hsh' r, ← getD_length_eq_of_map_length hsh' (r - 1)]
      exact insertTableau_col_len hP' (ofLex qp).2.isLt hrpos
    have hmax_and_above :
        (∀ row ∈ pq'.2, ∀ x ∈ row, x ≤ (ofLex qp).1.val) ∧
        (∀ i < r, (ofLex qp).1.val ∉ pq'.2.getD i []) := by
      cases l' using List.reverseRecOn with
      | nil =>
        have hqnil : pq'.2 = [] := rfl
        simp [hqnil]
      | append_singleton l'' qp' =>
        have hle_lex : qp' ≤ qp := hl.2.2 qp' (by simp) qp List.mem_cons_self
        obtain ⟨hmax', _, htop'⟩ := hlast' l'' qp' rfl
        have hle_lex' : (ofLex qp').1 < (ofLex qp).1 ∨
            ((ofLex qp').1 = (ofLex qp).1 ∧ (ofLex qp').2 ≤ (ofLex qp).2) := by
          rw [Prod.Lex.le_iff] at hle_lex
          rcases hle_lex with hlt | ⟨heq, hle⟩
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, hle⟩
        rcases hle_lex' with hlt | ⟨heq1, hle2⟩
        · refine ⟨fun row hrow x hx => le_trans (hmax' row hrow x hx) (le_of_lt hlt), ?_⟩
          intro i _ hmem
          by_cases hi : i < pq'.2.length
          · rw [List.getD_eq_getElem pq'.2 [] hi] at hmem
            have hle := hmax' pq'.2[i] (List.getElem_mem hi) _ hmem
            have : (ofLex qp').1.val < (ofLex qp).1.val := hlt
            omega
          · rw [List.getD_eq_default pq'.2 [] (Nat.le_of_not_lt hi)] at hmem
            simp at hmem
        · have heq1_val : (ofLex qp').1.val = (ofLex qp).1.val := congrArg Fin.val heq1
          refine ⟨fun row hrow x hx => heq1_val ▸ hmax' row hrow x hx, ?_⟩
          intro i hi
          have hP'' : IsSSYT n (rskForwardRaw l'').1 := rskForwardRaw_isSSYT_fst l''
          have hr_le_r' : r ≤ (insertTableau (ofLex qp').2.val (rskForwardRaw l'').1).2 := by
            have hpq'1 : pq'.1 = (insertTableau (ofLex qp').2.val (rskForwardRaw l'').1).1 := by
              simp [pq', rskForwardRaw_concat]
            change (insertTableau (ofLex qp).2.val pq'.1).2 ≤ _
            rw [hpq'1]
            exact insertTableau_row_le hP'' hle2
          have hi_lt_top : i < topmostRow (ofLex qp).1.val pq'.2 := by
            rw [← heq1_val, htop']
            exact lt_of_lt_of_le hi hr_le_r'
          exact not_mem_of_lt_topmostRow hi_lt_top
    obtain ⟨hQ, hQmax, hQmem, _, hQtop⟩ := appendAtRow_isSSYT hQ' (ofLex qp).1.isLt hr_le
      hmax_and_above.1 hmax_and_above.2 hcol_len
    refine ⟨hP, hQ, hsh, hsz, ?_⟩
    intro l'' qp'' heq
    have hsplit : qp = qp'' := by simpa using List.append_inj_right' heq rfl
    have hqp_eq : qp'' = qp := hsplit.symm
    have hl_eq : l'' = l' := (List.append_inj_left' heq (by simp [hqp_eq])).symm
    subst hqp_eq hl_eq
    refine ⟨hQmax, ?_, hQtop⟩
    apply le_antisymm
    · exact maxEntry_le hQmax
    · have hr_lt_Q : r < Q.length := by
        rw [← hQtop]
        exact topmostRow_lt (by
          by_cases hlt : r < Q.length
          · exact ⟨Q[r], List.getElem_mem hlt, by rwa [List.getD_eq_getElem Q [] hlt] at hQmem⟩
          · rw [List.getD_eq_default Q [] (Nat.le_of_not_lt hlt)] at hQmem
            simp at hQmem)
      rw [List.getD_eq_getElem Q [] hr_lt_Q] at hQmem
      exact mem_le_maxEntry (List.getElem_mem hr_lt_Q) hQmem

/-- Backward RSK extraction of `k` pairs from `(P, Q)`. -/
def rskBackwardRaw (n : ℕ) (hn : 1 ≤ n) :
    ℕ → List (List ℕ) → List (List ℕ) → List (Fin n ×ₗ Fin n)
  | 0, _, _ => []
  | k + 1, P, Q =>
    let q := maxEntry Q
    let r := topmostRow q Q
    let Q' := removeLastAtRow r Q
    match deleteTableau r P with
    | some (p, P') =>
      let qFin : Fin n := ⟨q % n, Nat.mod_lt q (by omega)⟩
      let pFin : Fin n := ⟨p % n, Nat.mod_lt p (by omega)⟩
      rskBackwardRaw n hn k P' Q' ++ [toLex (qFin, pFin)]
    | none => []

lemma isCorner_of_map_length {A B : List (List ℕ)} {r : ℕ}
    (h : A.map List.length = B.map List.length) (hcor : IsCorner B r) :
    IsCorner A r := by
  have hlen : A.length = B.length := by simpa using congrArg List.length h
  refine ⟨hlen ▸ hcor.1, fun hlt => ?_⟩
  rw [getD_length_eq_of_map_length h (r + 1), getD_length_eq_of_map_length h r]
  exact hcor.2 (hlen ▸ hlt)

lemma tabSize_eq_zero_iff {n : ℕ} {T : List (List ℕ)} (hT : IsSSYT n T) :
    tabSize T = 0 ↔ T = [] := by
  cases T with
  | nil => simp [tabSize]
  | cons row rest =>
    simp only [tabSize, List.map_cons, List.sum_cons, reduceCtorEq, iff_false]
    have : 0 < row.length := List.length_pos_of_ne_nil hT.head_nonempty
    omega

lemma rskBackwardRaw_props {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∀ (P Q : List (List ℕ)),
      IsSSYT n P → IsSSYT n Q →
      P.map List.length = Q.map List.length →
      tabSize P = k →
      let l := rskBackwardRaw n hn k P Q
      l.length = k ∧
      l.Pairwise (· ≤ ·) ∧
      rskForwardRaw l = (P, Q) ∧
      (∀ l' qp, l = l' ++ [qp] → (ofLex qp).1.val = maxEntry Q) := by
  induction k with
  | zero =>
    intro P Q hP hQ hsh hsz
    have hPnil : P = [] := (tabSize_eq_zero_iff hP).mp hsz
    have hQnil : Q = [] := by
      rw [hPnil] at hsh
      exact List.eq_nil_of_map_eq_nil hsh.symm
    subst hPnil hQnil
    exact ⟨rfl, List.Pairwise.nil, rfl, by simp [rskBackwardRaw]⟩
  | succ k ih =>
    intro P Q hP hQ hsh hsz
    have hPne : P ≠ [] := by
      intro hnil
      rw [hnil] at hsz
      simp [tabSize] at hsz
    have hQne : Q ≠ [] := by
      intro hnil
      rw [hnil] at hsh
      exact hPne (List.eq_nil_of_map_eq_nil hsh)
    set q := maxEntry Q
    set r := topmostRow q Q
    set Q' := removeLastAtRow r Q
    obtain ⟨hcorQ, hQ'_ssyt, hQ'_max, hQ_app, hQ'_above⟩ := topmostRow_maxEntry_props hQ hQne
    have hq_lt : q < n := by
      obtain ⟨row, hrow, hmem⟩ := maxEntry_exists_mem hQ hQne
      exact (hQ.1 row hrow).2.2 q hmem
    have hcorP : IsCorner P r := isCorner_of_map_length hsh hcorQ
    obtain ⟨p, P', hdelP, hP'_ssyt, hp_lt, hinsP'⟩ := deleteTableau_exists hP hcorP
    have hsh' : P'.map List.length = Q'.map List.length := deleteTableau_shape hdelP hsh
    have hsz' : tabSize P' = k := by
      have h1 := insertTableau_tabSize (x := p) (T := P')
      rw [hinsP'] at h1
      dsimp only at h1
      omega
    obtain ⟨hlen', hpw', hfwd', hlast'⟩ := ih P' Q' hP'_ssyt hQ'_ssyt hsh' hsz'
    set qFin : Fin n := ⟨q % n, Nat.mod_lt q (by omega)⟩
    set pFin : Fin n := ⟨p % n, Nat.mod_lt p (by omega)⟩
    have hqFin : qFin.val = q := Nat.mod_eq_of_lt hq_lt
    have hpFin : pFin.val = p := Nat.mod_eq_of_lt hp_lt
    have hstep : rskBackwardRaw n hn (k + 1) P Q =
        rskBackwardRaw n hn k P' Q' ++ [toLex (qFin, pFin)] := by
      simp [rskBackwardRaw, q, r, Q', hdelP, qFin, pFin]
    rw [hstep]
    refine ⟨by simp [hlen'], ?_, ?_, ?_⟩
    · -- Pairwise (· ≤ ·)
      rw [List.pairwise_append]
      refine ⟨hpw', List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton.mp hb]
      -- a is in l' = rskBackwardRaw n hn k P' Q'; compare with last element of l'
      have hl'_ne : rskBackwardRaw n hn k P' Q' ≠ [] := by
        intro hnil
        rw [hnil] at ha
        simp at ha
      obtain ⟨l'', qp', hl'_eq⟩ := (List.eq_nil_or_concat (rskBackwardRaw n hn k P' Q')).resolve_left hl'_ne
      rw [List.concat_eq_append] at hl'_eq
      have ha_le_qp' : a ≤ qp' := by
        rw [hl'_eq] at ha hpw'
        rw [List.pairwise_append] at hpw'
        rcases List.mem_append.mp ha with ha'' | ha_eq
        · exact hpw'.2.2 a ha'' qp' List.mem_cons_self
        · rw [List.mem_singleton.mp ha_eq]
      refine le_trans ha_le_qp' ?_
      -- Now prove qp' ≤ toLex (qFin, pFin)
      have hqp'_q : (ofLex qp').1.val = maxEntry Q' := hlast' l'' qp' hl'_eq
      have hq'_le_q : (ofLex qp').1.val ≤ q := by
        rw [hqp'_q]
        exact maxEntry_le hQ'_max
      rw [Prod.Lex.le_iff]
      simp only [ofLex_toLex]
      by_cases hlt : (ofLex qp').1.val < q
      · exact Or.inl (by show (ofLex qp').1.val < qFin.val; omega)
      · have heq_q : (ofLex qp').1.val = q := by omega
        right
        refine ⟨Fin.ext (by rw [hqFin]; exact heq_q), ?_⟩
        -- Prove (ofLex qp').2 ≤ pFin by contradiction using insertTableau_row_lt!
        by_contra hgt
        push Not at hgt
        have hp_lt_p' : p < (ofLex qp').2.val := by
          have : pFin.val < (ofLex qp').2.val := hgt
          omega
        -- Get P'' and r' from rskForwardRaw l' = (P', Q')
        have hpw'_l' : (l'' ++ [qp']).Pairwise (· ≤ ·) := hl'_eq ▸ hpw'
        obtain ⟨_, _, _, _, hfwd_last⟩ := rskForwardRaw_props (l'' ++ [qp']) hpw'_l'
        have hfwd_eq : rskForwardRaw (l'' ++ [qp']) = (P', Q') := hl'_eq ▸ hfwd'
        have htop_r' : topmostRow (ofLex qp').1.val Q' =
            (insertTableau (ofLex qp').2.val (rskForwardRaw l'').1).2 := by
          have h := (hfwd_last l'' qp' rfl).2.2
          rw [hfwd_eq] at h
          exact h
        have hP'_eq : P' = (insertTableau (ofLex qp').2.val (rskForwardRaw l'').1).1 := by
          have h := congrArg Prod.fst hfwd_eq
          rw [rskForwardRaw_concat] at h
          exact h.symm
        -- By insertTableau_row_lt, r' < r
        have hr'_lt_r : (insertTableau (ofLex qp').2.val (rskForwardRaw l'').1).2 < r := by
          have hlt_row := insertTableau_row_lt (T := (rskForwardRaw l'').1) hp_lt_p'
          rw [← hP'_eq, hinsP'] at hlt_row
          exact hlt_row
        -- But r' = topmostRow q Q', and Q' has no q in rows < r, so r ≤ r'! Contradiction!
        have hr'_mem : q ∈ Q'.getD (topmostRow q Q') [] := by
          have hQ'_ne : Q' ≠ [] := by
            intro hnil
            have hP'_nil : P' = [] := by
              rw [hnil] at hsh'
              exact List.eq_nil_of_map_eq_nil hsh'
            have hsz0 : tabSize P' = 0 := by rw [hP'_nil]; rfl
            have hlen0 : (rskBackwardRaw n hn k P' Q').length = 0 := by omega
            exact hl'_ne (List.eq_nil_of_length_eq_zero hlen0)
          rw [← heq_q, hqp'_q]
          exact topmostRow_mem (maxEntry_exists_mem hQ'_ssyt hQ'_ne)
        rw [heq_q] at htop_r'
        have hr'_lt_r' : topmostRow q Q' < r := htop_r'.symm ▸ hr'_lt_r
        exact hQ'_above (topmostRow q Q') hr'_lt_r' hr'_mem
    · -- rskForwardRaw = (P, Q)
      rw [rskForwardRaw_concat, hfwd']
      simp only [ofLex_toLex, hqFin, hpFin, hinsP']
      exact Prod.ext rfl hQ_app
    · -- last element has first coordinate = maxEntry Q
      intro l' qp heq
      have hqp_eq : qp = toLex (qFin, pFin) := (by simpa using List.append_inj_right' heq rfl : toLex (qFin, pFin) = qp).symm
      rw [hqp_eq, ofLex_toLex, hqFin]

lemma rskBackwardRaw_rskForwardRaw {n : ℕ} (hn : 1 ≤ n) (l : List (Fin n ×ₗ Fin n))
    (hl : l.Pairwise (· ≤ ·)) :
    rskBackwardRaw n hn l.length (rskForwardRaw l).1 (rskForwardRaw l).2 = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l' qp ih =>
    have hpw_all := hl
    rw [List.pairwise_append] at hl
    obtain ⟨hP', hQ', hsh', hsz', _⟩ := rskForwardRaw_props l' hl.1
    obtain ⟨_, _, _, _, hlast⟩ := rskForwardRaw_props (l' ++ [qp]) hpw_all
    obtain ⟨_, hmax_eq, htop_eq⟩ := hlast l' qp rfl
    have hlen : (l' ++ [qp]).length = l'.length + 1 := by simp
    rw [hlen]
    simp only [rskBackwardRaw]
    have hfwd1 : (rskForwardRaw (l' ++ [qp])).1 =
        (insertTableau (ofLex qp).2.val (rskForwardRaw l').1).1 := by
      rw [rskForwardRaw_concat]
    have hfwd2 : (rskForwardRaw (l' ++ [qp])).2 =
        appendAtRow (insertTableau (ofLex qp).2.val (rskForwardRaw l').1).2
          (ofLex qp).1.val (rskForwardRaw l').2 := by
      rw [rskForwardRaw_concat]
    have hr_le : (insertTableau (ofLex qp).2.val (rskForwardRaw l').1).2 ≤ (rskForwardRaw l').2.length := by
      have hlen_eq : (rskForwardRaw l').1.length = (rskForwardRaw l').2.length := by
        simpa using congrArg List.length hsh'
      rw [← hlen_eq]
      exact insertTableau_row_le_length
    have hdel : deleteTableau (topmostRow (maxEntry (rskForwardRaw (l' ++ [qp])).2) (rskForwardRaw (l' ++ [qp])).2)
        (rskForwardRaw (l' ++ [qp])).1 = some ((ofLex qp).2.val, (rskForwardRaw l').1) := by
      rw [hmax_eq, htop_eq, hfwd1]
      exact deleteTableau_insertTableau hP'
    have hrem : removeLastAtRow (topmostRow (maxEntry (rskForwardRaw (l' ++ [qp])).2) (rskForwardRaw (l' ++ [qp])).2)
        (rskForwardRaw (l' ++ [qp])).2 = (rskForwardRaw l').2 := by
      rw [hmax_eq, htop_eq, hfwd2]
      exact removeLastAtRow_appendAtRow hQ' hr_le
    rw [hdel]
    dsimp only
    rw [hrem, ih hl.1]
    congr 1
    simp only [List.cons.injEq, and_true]
    apply ofLex.injective
    ext
    · simp only [ofLex_toLex]
      rw [hmax_eq]
      exact Nat.mod_eq_of_lt (ofLex qp).1.isLt
    · simp only [ofLex_toLex]
      exact Nat.mod_eq_of_lt (ofLex qp).2.isLt

/-- The RSK correspondence as an explicit equivalence `Biword n k ≃ SSYTPair n k`. -/
def rskEquiv (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : Biword n k ≃ SSYTPair n k where
  toFun l :=
    let h := rskForwardRaw_props l.1 l.2.2
    ⟨rskForwardRaw l.1, h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1, l.2.1]⟩
  invFun pq :=
    let h := rskBackwardRaw_props hn k pq.1.1 pq.1.2 pq.2.1 pq.2.2.1 pq.2.2.2.1 pq.2.2.2.2
    ⟨rskBackwardRaw n hn k pq.1.1 pq.1.2, h.1, h.2.1⟩
  left_inv l := by
    apply Subtype.ext
    simpa [l.2.1] using rskBackwardRaw_rskForwardRaw hn l.1 l.2.2
  right_inv pq := by
    apply Subtype.ext
    exact (rskBackwardRaw_props hn k pq.1.1 pq.1.2 pq.2.1 pq.2.2.1 pq.2.2.2.1 pq.2.2.2.2).2.2.1

/-! ### Section 8: Biwords and `Sym (Fin n ×ₗ Fin n) n` -/

/-- Sorted lists of length `k` over a `LinearOrder` are in bijection with `Sym α k`. -/
def symEquivSortedList (α : Type*) [LinearOrder α] (k : ℕ) :
    Sym α k ≃ { l : List α // l.length = k ∧ l.Pairwise (· ≤ ·) } where
  toFun s := ⟨s.1.sort (· ≤ ·), by simp, Multiset.pairwise_sort _ _⟩
  invFun l := ⟨Multiset.ofList l.1, by simp [l.2.1]⟩
  left_inv s := by
    apply Subtype.ext
    exact Multiset.sort_eq (r := (· ≤ ·)) s.1
  right_inv l := by
    apply Subtype.ext
    have hperm : List.Perm ((Multiset.ofList l.1).sort (· ≤ ·)) l.1 :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq (r := (· ≤ ·)) (Multiset.ofList l.1))
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Multiset.pairwise_sort (Multiset.ofList l.1) (· ≤ ·)) l.2.2 hperm

lemma card_biword (n : ℕ) :
    Nat.card (Biword n n) = Nat.choose (n ^ 2 + n - 1) n := by
  rw [Nat.card_congr (symEquivSortedList (Fin n ×ₗ Fin n) n).symm]
  rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_multichoose]
  have hcard : Fintype.card (Fin n ×ₗ Fin n) = n ^ 2 := by
    simp [Fintype.card_prod, sq]
  rw [hcard, Nat.multichoose_eq]

/-! ### Section 9: Connecting list-of-lists SSYTs to `OMA.S_oeis_a262030.ssyt` -/

/-- Canonical nonincreasing list of row lengths of a partition `p`. -/
noncomputable def rowLens {n : ℕ} (p : Nat.Partition n) : List ℕ :=
  p.parts.toList.mergeSort (fun a b => decide (b ≤ a))

lemma rowLens_perm {n : ℕ} (p : Nat.Partition n) :
    Multiset.ofList (rowLens p) = p.parts := by
  have hperm : List.Perm (rowLens p) p.parts.toList := List.mergeSort_perm _ _
  rw [Multiset.coe_eq_coe.mpr hperm, Multiset.coe_toList]

lemma rowLens_pairwise {n : ℕ} (p : Nat.Partition n) :
    (rowLens p).Pairwise (· ≥ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : ℕ => decide (b ≤ a))
    (by intro a b c h1 h2; simp at h1 h2 ⊢; omega)
    (by intro a b; simp; omega)
    p.parts.toList
  exact h.imp (by intro a b hab; simpa using hab)

lemma rowLens_pos {n : ℕ} (p : Nat.Partition n) :
    ∀ x ∈ rowLens p, 0 < x := by
  intro x hx
  have hmem : x ∈ p.parts := by
    rw [← rowLens_perm p]
    exact Multiset.mem_coe.mpr hx
  exact p.parts_pos hmem

lemma rowLens_sum {n : ℕ} (p : Nat.Partition n) :
    (rowLens p).sum = n := by
  rw [← Multiset.sum_coe, rowLens_perm p, p.parts_sum]

lemma list_length_le_sum_of_pos (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) :
    l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha : 0 < a := hpos a List.mem_cons_self
    have has : as.length ≤ as.sum := ih (fun x hx => hpos x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.sum_cons]
    omega

lemma mem_le_sum (l : List ℕ) {x : ℕ} (hx : x ∈ l) : x ≤ l.sum :=
  List.le_sum_of_mem hx

lemma rowLen_eq_getD {n : ℕ} (p : Nat.Partition n) (i : ℕ) :
    rowLen p i = (rowLens p).getD i 0 := rfl

lemma rowLen_le_n {n : ℕ} (p : Nat.Partition n) (i : ℕ) :
    rowLen p i ≤ n := by
  rw [rowLen_eq_getD]
  by_cases hi : i < (rowLens p).length
  · rw [List.getD_eq_getElem _ _ hi]
    exact le_trans (List.le_sum_of_mem (List.getElem_mem hi)) (le_of_eq (rowLens_sum p))
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact Nat.zero_le n

lemma isSSYT_map_length_pairwise {n : ℕ} {T : List (List ℕ)} (hT : IsSSYT n T) :
    (T.map List.length).Pairwise (· ≥ ·) := by
  have hch : (T.map List.length).IsChain (· ≥ ·) := by
    induction T with
    | nil => exact List.IsChain.nil
    | cons r rest ih =>
      cases rest with
      | nil => exact List.IsChain.singleton _
      | cons r2 rest2 =>
        rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
        exact ⟨hT.colStrict_head.length_le, ih hT.tail⟩
  exact List.IsChain.pairwise hch

/-- Extract the partition shape of an SSYT of total size `n`. -/
def shapeOf {n : ℕ} (T : List (List ℕ)) (hT : IsSSYT n T) (hsz : tabSize T = n) :
    Nat.Partition n where
  parts := Multiset.ofList (T.map List.length)
  parts_pos := by
    intro x hx
    rw [Multiset.mem_coe, List.mem_map] at hx
    rcases hx with ⟨row, hrow, rfl⟩
    exact List.length_pos_of_ne_nil (hT.1 row hrow).1
  parts_sum := by
    rw [Multiset.sum_coe]
    exact hsz

lemma rowLens_shapeOf {n : ℕ} (T : List (List ℕ)) (hT : IsSSYT n T) (hsz : tabSize T = n) :
    rowLens (shapeOf T hT hsz) = T.map List.length := by
  have hperm : List.Perm (rowLens (shapeOf T hT hsz)) (T.map List.length) :=
    Multiset.coe_eq_coe.mp (rowLens_perm (shapeOf T hT hsz))
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
    (rowLens_pairwise _) (isSSYT_map_length_pairwise hT) hperm

/-- List-of-lists SSYTs of fixed shape `p : Nat.Partition n`. -/
abbrev SSYTShape (n : ℕ) (p : Nat.Partition n) :=
  { T : List (List ℕ) // IsSSYT n T ∧ T.map List.length = rowLens p }

/-- Matrix-encoded SSYTs from `OMA.S_oeis_a262030.ssyt`. -/
abbrev SSYTMatrix (n : ℕ) (p : Nat.Partition n) :=
  { T : Fin n → Fin n → ℕ //
    (∀ i j, ¬ (j.val < rowLen p i.val) → T i j = 0) ∧
    (∀ i j, j.val < rowLen p i.val → 1 ≤ T i j ∧ T i j ≤ n) ∧
    (∀ i j j', j < j' → j'.val < rowLen p i.val → T i j ≤ T i j') ∧
    (∀ i i' j, i < i' → j.val < rowLen p i'.val → T i j < T i' j) }

lemma getD_length_eq_map_getD (T : List (List ℕ)) (i : ℕ) :
    (T.getD i []).length = (T.map List.length).getD i 0 := by
  induction T generalizing i with
  | nil => simp
  | cons r rest ih =>
    cases i with
    | zero => simp
    | succ i' => simpa using ih i'

lemma getD_length_eq_rowLen {n : ℕ} {p : Nat.Partition n} {T : List (List ℕ)}
    (hsh : T.map List.length = rowLens p) (i : ℕ) :
    (T.getD i []).length = rowLen p i := by
  rw [rowLen_eq_getD, ← hsh, getD_length_eq_map_getD]

instance : Trans ColStrict ColStrict ColStrict where
  trans h1 h2 :=
    colStrict_of_getElem (le_trans h2.length_le h1.length_le) (fun k hk =>
      lt_trans (h1.getElem_lt k (lt_of_lt_of_le hk h2.length_le)) (h2.getElem_lt k hk))

lemma getD_getElem_eq {T : List (List ℕ)} {i j : ℕ} (hi : i < T.length)
    (hj : j < (T.getD i []).length) :
    (T.getD i [])[j] = T[i][j]'(by rwa [List.getD_eq_getElem _ _ hi] at hj) := by
  have heq : T.getD i [] = T[i] := List.getD_eq_getElem _ _ hi
  congr 1

/-- Equivalence between list-of-lists SSYTs of shape `p` and matrix-encoded SSYTs of shape `p`. -/
noncomputable def ssytShapeEquivMatrix (n : ℕ) (p : Nat.Partition n) :
    SSYTShape n p ≃ SSYTMatrix n p where
  toFun T :=
    ⟨fun i j =>
      if h : j.val < (T.1.getD i.val []).length then
        (T.1.getD i.val [])[j.val] + 1
      else 0,
    by
      have hlen : ∀ i, (T.1.getD i []).length = rowLen p i := getD_length_eq_rowLen T.2.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j hj
        rw [← hlen i.val] at hj
        exact dif_neg hj
      · intro i j hj
        have hj' : j.val < (T.1.getD i.val []).length := by rwa [hlen i.val]
        simp only [hj', ↓reduceDIte]
        have hi : i.val < T.1.length := by
          by_contra hge
          rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hj'
          simp at hj'
        have hj'' : j.val < T.1[i.val].length := by
          rwa [List.getD_eq_getElem _ _ hi] at hj'
        have hlt : (T.1.getD i.val [])[j.val] < n := by
          rw [getD_getElem_eq hi hj']
          exact (T.2.1.1 T.1[i.val] (List.getElem_mem hi)).2.2 _ (List.getElem_mem hj'')
        omega
      · intro i j j' hjj' hj'
        have hj'len : j'.val < (T.1.getD i.val []).length := by rwa [hlen i.val]
        have hjlen : j.val < (T.1.getD i.val []).length := lt_trans hjj' hj'len
        simp only [hjlen, hj'len, ↓reduceDIte]
        have hi : i.val < T.1.length := by
          by_contra hge
          rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hj'len
          simp at hj'len
        have hpw : (T.1.getD i.val []).Pairwise (· ≤ ·) := by
          rw [List.getD_eq_getElem _ _ hi]
          exact (T.2.1.1 T.1[i.val] (List.getElem_mem hi)).2.1
        have hle := List.pairwise_iff_getElem.mp hpw j.val j'.val hjlen hj'len hjj'
        omega
      · intro i i' j hii' hj'
        have hj'len : j.val < (T.1.getD i'.val []).length := by rwa [hlen i'.val]
        have hi' : i'.val < T.1.length := by
          by_contra hge
          rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hj'len
          simp at hj'len
        have hi : i.val < T.1.length := lt_trans hii' hi'
        have hcol_pw : T.1.Pairwise ColStrict := T.2.1.2.pairwise
        have hcol : ColStrict T.1[i.val] T.1[i'.val] :=
          List.pairwise_iff_getElem.mp hcol_pw i.val i'.val hi hi' hii'
        have hjlen' : j.val < T.1[i'.val].length := by
          rwa [List.getD_eq_getElem _ _ hi'] at hj'len
        have hjlen : j.val < (T.1.getD i.val []).length := by
          rw [List.getD_eq_getElem _ _ hi]
          exact lt_of_lt_of_le hjlen' hcol.length_le
        simp only [hjlen, hj'len, ↓reduceDIte]
        rw [getD_getElem_eq hi hjlen, getD_getElem_eq hi' hj'len]
        have hlt := hcol.getElem_lt j.val hjlen'
        omega⟩
  invFun M :=
    let lens := rowLens p
    have hlen_le : lens.length ≤ n := by
      have := list_length_le_sum_of_pos lens (rowLens_pos p)
      rwa [rowLens_sum p] at this
    have hrowLen_eq : ∀ k (hk : k < lens.length), rowLen p k = lens[k] := fun k hk => by
      rw [rowLen_eq_getD, List.getD_eq_getElem _ _ hk]
    have hj_lt_n : ∀ (k : ℕ) (hk : k < lens.length) (j : ℕ), j < lens[k] → j < n := by
      intro k hk j hj
      have hle := rowLen_le_n p k
      rw [hrowLen_eq k hk] at hle
      exact lt_of_lt_of_le hj hle
    ⟨List.ofFn (fun i : Fin lens.length =>
      List.ofFn (fun j : Fin lens[i.val] =>
        M.1 ⟨i.val, lt_of_lt_of_le i.isLt hlen_le⟩
            ⟨j.val, hj_lt_n i.val i.isLt j.val j.isLt⟩ - 1)),
    by
      have hsh : (List.ofFn (fun i : Fin lens.length =>
          List.ofFn (fun j : Fin lens[i.val] =>
            M.1 ⟨i.val, lt_of_lt_of_le i.isLt hlen_le⟩
                ⟨j.val, hj_lt_n i.val i.isLt j.val j.isLt⟩ - 1))).map List.length =
          lens := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp
      refine ⟨⟨?_, ?_⟩, hsh⟩
      · intro row hrow
        rw [List.mem_ofFn] at hrow
        rcases hrow with ⟨i, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · intro hnil
          have hpos := rowLens_pos p lens[i.val] (List.getElem_mem i.isLt)
          have hlen0 : (List.ofFn (fun j : Fin lens[i.val] =>
            M.1 ⟨i.val, lt_of_lt_of_le i.isLt hlen_le⟩
                ⟨j.val, hj_lt_n i.val i.isLt j.val j.isLt⟩ - 1)).length = 0 := by
            rw [hnil]; rfl
          simp at hlen0
          omega
        · rw [List.pairwise_iff_getElem]
          intro j1 j2 hj1 hj2 hlt
          simp only [List.length_ofFn] at hj1 hj2
          simp only [List.getElem_ofFn]
          have hle := M.2.2.2.1 ⟨i.val, lt_of_lt_of_le i.isLt hlen_le⟩
            ⟨j1, hj_lt_n i.val i.isLt j1 hj1⟩
            ⟨j2, hj_lt_n i.val i.isLt j2 hj2⟩
            hlt (by dsimp only; rw [hrowLen_eq i.val i.isLt]; exact hj2)
          omega
        · intro x hx
          rw [List.mem_ofFn] at hx
          rcases hx with ⟨j, rfl⟩
          have hb := M.2.2.1 ⟨i.val, lt_of_lt_of_le i.isLt hlen_le⟩
            ⟨j.val, hj_lt_n i.val i.isLt j.val j.isLt⟩
            (by dsimp only; rw [hrowLen_eq i.val i.isLt]; exact j.isLt)
          omega
      · rw [List.isChain_iff_getElem]
        intro i hi
        simp only [List.length_ofFn] at hi
        simp only [List.getElem_ofFn]
        have hi0 : i < lens.length := Nat.lt_of_succ_lt hi
        have hlen_dec : lens[i + 1] ≤ lens[i] :=
          List.pairwise_iff_getElem.mp (rowLens_pairwise p) i (i + 1) hi0 hi (Nat.lt_succ_self i)
        refine colStrict_of_getElem (by simpa using hlen_dec) (fun j hj => ?_)
        simp only [List.length_ofFn] at hj
        simp only [List.getElem_ofFn]
        have hj_rowLen : j < rowLen p (i + 1) := by
          rw [hrowLen_eq (i + 1) hi]
          exact hj
        have hlt := M.2.2.2.2
          ⟨i, lt_of_lt_of_le hi0 hlen_le⟩
          ⟨i + 1, lt_of_lt_of_le hi hlen_le⟩
          ⟨j, hj_lt_n (i + 1) hi j hj⟩
          (Nat.lt_succ_self i) hj_rowLen
        have hb1 := M.2.2.1 ⟨i, lt_of_lt_of_le hi0 hlen_le⟩
          ⟨j, hj_lt_n (i + 1) hi j hj⟩
          (by dsimp only; rw [hrowLen_eq i hi0]; exact lt_of_lt_of_le hj hlen_dec)
        omega⟩
  left_inv T := by
    apply Subtype.ext
    have hlen_T : T.1.length = (rowLens p).length := by
      simpa using congrArg List.length T.2.2
    apply List.ext_getElem
    · simp [hlen_T]
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      have hi_lens : i < (rowLens p).length := by simpa using h1
      have hrow_len : T.1[i].length = (rowLens p)[i] := by
        have h := congrArg (fun l => l.getD i 0) T.2.2
        rw [← getD_length_eq_map_getD, List.getD_eq_getElem _ _ h2,
          List.getD_eq_getElem _ _ hi_lens] at h
        exact h
      apply List.ext_getElem
      · simp [hrow_len]
      · intro j hj1 hj2
        simp only [List.getElem_ofFn]
        have hj_getD : j < (T.1.getD i []).length := by
          rwa [List.getD_eq_getElem _ _ h2]
        simp only [hj_getD, ↓reduceDIte, Nat.add_sub_cancel]
        exact getD_getElem_eq h2 hj_getD
  right_inv M := by
    apply Subtype.ext
    funext i j
    dsimp only
    by_cases hj : j.val < rowLen p i.val
    · have hi : i.val < (rowLens p).length := by
        by_contra hge
        rw [rowLen_eq_getD, List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hj
        simp at hj
      have hj_lens : j.val < (rowLens p)[i.val] := by
        rwa [rowLen_eq_getD, List.getD_eq_getElem _ _ hi] at hj
      split_ifs with hcond
      · have hge1 : 1 ≤ M.1 i j := (M.2.2.1 i j hj).1
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
          Option.getD_some, List.getElem_ofFn, Fin.eta]
        omega
      · exfalso
        apply hcond
        simp [List.getD_eq_getElem?_getD, hi, hj_lens]
    · split_ifs with hcond
      · exfalso
        apply hj
        by_cases hi : i.val < (rowLens p).length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
            Option.getD_some, List.length_ofFn] at hcond
          rwa [rowLen_eq_getD, List.getD_eq_getElem _ _ hi]
        · simp [List.getD_eq_getElem?_getD, hi] at hcond
      · exact (M.2.1 i j hj).symm

lemma sigma_ssytShape_ext {n : ℕ} {p q : Nat.Partition n}
    {P1 Q1 : SSYTShape n p} {P2 Q2 : SSYTShape n q}
    (hp : p = q) (hP : P1.1 = P2.1) (hQ : Q1.1 = Q2.1) :
    (⟨p, P1, Q1⟩ : Σ r : Nat.Partition n, SSYTShape n r × SSYTShape n r) = ⟨q, P2, Q2⟩ := by
  subst hp
  congr 1
  exact Prod.ext (Subtype.ext hP) (Subtype.ext hQ)

/-- Equivalence between `SSYTPair n n` and `Σ p : Nat.Partition n, SSYTShape n p × SSYTShape n p`. -/
noncomputable def ssytPairEquivSigma (n : ℕ) :
    SSYTPair n n ≃ Σ p : Nat.Partition n, SSYTShape n p × SSYTShape n p where
  toFun pq :=
    let p := shapeOf pq.1.1 pq.2.1 pq.2.2.2.2
    have hsh1 : pq.1.1.map List.length = rowLens p := (rowLens_shapeOf pq.1.1 pq.2.1 pq.2.2.2.2).symm
    ⟨p, ⟨pq.1.1, pq.2.1, hsh1⟩, ⟨pq.1.2, pq.2.2.1, pq.2.2.2.1.symm.trans hsh1⟩⟩
  invFun s :=
    ⟨(s.2.1.1, s.2.2.1), s.2.1.2.1, s.2.2.2.1, s.2.1.2.2.trans s.2.2.2.2.symm,
      by rw [tabSize, s.2.1.2.2, rowLens_sum s.1]⟩
  left_inv pq := by
    apply Subtype.ext
    rfl
  right_inv s := by
    rcases s with ⟨p, P, Q⟩
    refine sigma_ssytShape_ext ?_ rfl rfl
    ext
    simp only [shapeOf, P.2.2, rowLens_perm p]

/-! ### Section 10: Main Theorem -/

theorem main_proof : ∀ n : ℕ, 1 ≤ n →
    ∑ p : Nat.Partition n, (ssyt n p) ^ 2 = Nat.choose (n ^ 2 + n - 1) n := by
  intro n hn
  have : Finite (Biword n n) :=
    Finite.of_equiv (Sym (Fin n ×ₗ Fin n) n) (symEquivSortedList (Fin n ×ₗ Fin n) n)
  have : Finite (SSYTPair n n) :=
    Finite.of_equiv (Biword n n) (rskEquiv n hn n)
  have : Finite (Σ p : Nat.Partition n, SSYTShape n p × SSYTShape n p) :=
    Finite.of_equiv (SSYTPair n n) (ssytPairEquivSigma n)
  have hfin_shape : ∀ p : Nat.Partition n, Finite (SSYTShape n p) := by
    intro p
    refine Finite.of_injective (f := fun T : SSYTShape n p =>
      (⟨p, T, T⟩ : Σ q : Nat.Partition n, SSYTShape n q × SSYTShape n q)) ?_
    intro T1 T2 h
    have h2 := eq_of_heq (Sigma.mk.inj h).2
    exact (Prod.mk.inj h2).1
  have hssyt_eq : ∀ p : Nat.Partition n, ssyt n p = Nat.card (SSYTShape n p) := by
    intro p
    exact Nat.card_congr (ssytShapeEquivMatrix n p).symm
  have hsum : ∑ p : Nat.Partition n, (ssyt n p) ^ 2 =
      Nat.card (Σ p : Nat.Partition n, SSYTShape n p × SSYTShape n p) := by
    have : ∀ p : Nat.Partition n, Finite (SSYTShape n p) := hfin_shape
    rw [Nat.card_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hssyt_eq p, Nat.card_prod, sq]
  rw [hsum, ← Nat.card_congr (ssytPairEquivSigma n), ← Nat.card_congr (rskEquiv n hn n),
    card_biword n]

end OMA.A262030Proof

open OMA.A262030Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a262030.main :=
  main_proof
