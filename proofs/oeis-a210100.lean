import OMAStatements.S_oeis_a210100
import Mathlib

/-!
# oeis-a210100: counting the arrays row by row

Values are introduced in row-major order exactly when every entry is at most the number of values
used before it (`nvo_iff`), and that number is carried from row to row. The other conditions
involve one row or two consecutive rows. So `F m N r`, the number of ways to complete a top row
`r` with `m` more rows when `N` values were used above, satisfies a linear recursion over the next
row. The defect of the recurrence vanishes for `m = 0` (computed for all states) and satisfies the
same recursion, so it vanishes identically. Summing over the top row gives the recurrence for `a`,
and the stated formulas follow.
-/

namespace OMA.P_oeis_a210100

open OMA.S_oeis_a210100

abbrev R := Fin 2 → Fin 3

/-- One more than the largest value of row `r`. -/
def rowsup (r : R) : ℕ := Finset.univ.sup fun j => (r j : ℕ) + 1

/-- One more than the largest value among the cells of row `r` before column `j`. -/
def rowpre (r : R) (j : Fin 2) : ℕ := (Finset.univ.filter (· < j)).sup fun j' => (r j' : ℕ) + 1

/-- One more than the largest value in the rows before row `i`. -/
def NR {n : ℕ} (x : Fin n → R) (i : Fin n) : ℕ :=
  (Finset.univ.filter (· < i)).sup fun i' => rowsup (x i')

lemma le_rowsup (r : R) (j : Fin 2) : (r j : ℕ) + 1 ≤ rowsup r :=
  Finset.le_sup (f := fun j => (r j : ℕ) + 1) (Finset.mem_univ j)

lemma nvo_iff {n : ℕ} (x : Fin n → R) :
    RowMajorNew x ↔ ∀ i j, (x i j : ℕ) ≤ max (NR x i) (rowpre (x i) j) := by
  constructor
  · intro h i j
    by_cases h0 : (x i j : ℕ) = 0
    · omega
    · obtain ⟨i', j', hlt, he⟩ := h i j ⟨(x i j : ℕ) - 1, by omega⟩
        (by rw [Fin.lt_def]; simp only; omega)
      have hv : (x i' j' : ℕ) = (x i j : ℕ) - 1 := by rw [he]
      rcases hlt with hlt | ⟨rfl, hlt⟩
      · have h1 : rowsup (x i') ≤ NR x i :=
          Finset.le_sup (f := fun i' => rowsup (x i')) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        have h2 := le_rowsup (x i') j'
        omega
      · have h2 : (x i' j' : ℕ) + 1 ≤ rowpre (x i') j :=
          Finset.le_sup (f := fun j'' => ((x i' j'' : ℕ) + 1)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        omega
  · intro h
    have key : ∀ p : ℕ, ∀ i : Fin n, ∀ j : Fin 2, (i : ℕ) * 2 + j = p → ∀ v : ℕ,
        v < max (NR x i) (rowpre (x i) j) →
        ∃ i' j', (i' < i ∨ (i' = i ∧ j' < j)) ∧ (x i' j' : ℕ) = v := by
      intro p
      induction p using Nat.strong_induction_on with
      | _ p ih =>
        intro i j hp v hv
        rcases lt_max_iff.mp hv with hv | hv
        · obtain ⟨i', hi', hv'⟩ := (Finset.lt_sup_iff).mp hv
          obtain ⟨j', -, hv''⟩ := (Finset.lt_sup_iff).mp hv'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
          rcases Nat.lt_or_ge v (x i' j') with hlt | hge
          · obtain ⟨i'', j'', hlt2, he⟩ := ih ((i' : ℕ) * 2 + j')
              (by rw [← hp]; have := j'.isLt; have := j.isLt; rw [Fin.lt_def] at hi'; omega)
              i' j' rfl v (lt_of_lt_of_le hlt (h i' j'))
            refine ⟨i'', j'', ?_, he⟩
            rcases hlt2 with h2 | ⟨rfl, _⟩
            · exact Or.inl (lt_trans h2 hi')
            · exact Or.inl hi'
          · exact ⟨i', j', Or.inl hi', by omega⟩
        · obtain ⟨j', hj', hv'⟩ := (Finset.lt_sup_iff).mp hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
          rcases Nat.lt_or_ge v (x i j') with hlt | hge
          · obtain ⟨i'', j'', hlt2, he⟩ := ih ((i : ℕ) * 2 + j')
              (by rw [← hp]; rw [Fin.lt_def] at hj'; omega)
              i j' rfl v (lt_of_lt_of_le hlt (h i j'))
            refine ⟨i'', j'', ?_, he⟩
            rcases hlt2 with h2 | ⟨rfl, h2⟩
            · exact Or.inl h2
            · exact Or.inr ⟨rfl, lt_trans h2 hj'⟩
          · exact ⟨i, j', Or.inr ⟨rfl, hj'⟩, by omega⟩
    intro i j v hv
    obtain ⟨i', j', h1, h2⟩ := key _ i j rfl v (lt_of_lt_of_le hv (h i j))
    exact ⟨i', j', h1, Fin.ext h2⟩

/-- Row `r` is admissible when `N` values were used before it. -/
def rowOK (N : ℕ) (r : R) : Prop := ∀ j, (r j : ℕ) ≤ max N (rowpre r j)

instance (N : ℕ) (r : R) : Decidable (rowOK N r) := by unfold rowOK; infer_instance

/-- The number of values used after row `r`. -/
def newN (N : ℕ) (r : R) : ℕ := max N (rowsup r)

/-- Restricted growth of the rows `y` when `N` values were used before them. -/
def RG {m : ℕ} (N : ℕ) (y : Fin m → R) : Prop :=
  ∀ i j, (y i j : ℕ) ≤ max (max N (NR y i)) (rowpre (y i) j)

lemma NR_zero {m : ℕ} (y : Fin (m + 1) → R) : NR y 0 = 0 := by
  unfold NR
  rw [show (Finset.univ.filter fun i : Fin (m + 1) => i < 0) = ∅ by ext i; simp]
  rfl

lemma NR_succ {m : ℕ} (y : Fin (m + 1) → R) (i : Fin m) :
    NR y i.succ = max (rowsup (y 0)) (NR (Fin.tail y) i) := by
  unfold NR
  apply le_antisymm
  · apply Finset.sup_le
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    cases b using Fin.cases with
    | zero => exact le_max_left _ _
    | succ b =>
      apply le_max_of_le_right
      exact Finset.le_sup (f := fun i' => rowsup (Fin.tail y i'))
        (by simpa [Fin.succ_lt_succ_iff] using hb)
  · apply max_le
    · exact Finset.le_sup (f := fun i' => rowsup (y i')) (by simp [Fin.succ_pos])
    · apply Finset.sup_le
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact Finset.le_sup (f := fun i' => rowsup (y i')) (by simpa [Fin.succ_lt_succ_iff] using hb)

lemma RG_succ {m : ℕ} (N : ℕ) (y : Fin (m + 1) → R) :
    RG N y ↔ rowOK N (y 0) ∧ RG (newN N (y 0)) (Fin.tail y) := by
  unfold RG rowOK newN
  rw [Fin.forall_fin_succ]
  apply and_congr
  · simp only [NR_zero, max_eq_left (Nat.zero_le N)]
  · refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [NR_succ]
    simp only [Fin.tail, max_assoc]

/-- Row `i` of `x`, if it exists. -/
def orow {n : ℕ} (x : Fin n → R) (i : ℕ) : Option R :=
  if h : i < n then some (x ⟨i, h⟩) else none

/-- The condition inside a row. -/
def hz (r : R) : Prop := True

instance (r : R) : Decidable (hz r) := by unfold hz; infer_instance

/-- The condition between a row `r` and the row `s` below it. -/
def adj (r s : R) : Prop := ∀ j j' : Fin 2, j'.val = j.val + 1 → (({r j, r j', s j, s j'} : Finset (Fin 3)).card = 1 ∨ ({r j, r j', s j, s j'} : Finset (Fin 3)).card = 3)

instance (r s : R) : Decidable (adj r s) := by unfold adj; infer_instance

/-- `adj` with the row below, if any. -/
def adjO (r : R) (o : Option R) : Prop :=
  match o with
  | none => True
  | some s => adj r s

lemma orow_self {n : ℕ} (x : Fin n → R) (i : Fin n) : orow x i = some (x i) := by
  unfold orow; rw [dif_pos i.isLt]

lemma cond_iff {n : ℕ} (x : Fin n → R) :
    BlocksOK x ↔ (∀ i, hz (x i)) ∧ ∀ i : Fin n, adjO (x i) (orow x ((i : ℕ) + 1)) := by
  unfold BlocksOK blockCount hz
  constructor
  · intro h
    refine ⟨fun _ => trivial, fun i => ?_⟩
    unfold orow
    split_ifs with hi
    · simp only [adjO, adj]
      exact fun j j' hj => h i ⟨i.val + 1, hi⟩ j j' rfl hj
    · trivial
  · rintro ⟨-, h⟩ i i' j j' hi hj
    have h1 := h i
    unfold orow at h1
    rw [dif_pos (by omega)] at h1
    have e : (⟨i.val + 1, by omega⟩ : Fin n) = i' := Fin.ext hi.symm
    rw [e] at h1
    simp only [adjO, adj] at h1
    exact h1 j j' hj

lemma orow_tail {m : ℕ} (y : Fin (m + 1) → R) (t : ℕ) :
    orow (Fin.tail y) t = orow y (t + 1) := by
  unfold orow
  by_cases h : t < m
  · rw [dif_pos h, dif_pos (by omega)]
    rfl
  · rw [dif_neg h, dif_neg (by omega)]

/-- The conditions on the rows `y`, given `N` values before them. -/
def T : (m : ℕ) → ℕ → (Fin m → R) → Prop
  | 0, _, _ => True
  | m + 1, N, y => rowOK N (y 0) ∧ hz (y 0) ∧ adjO (y 0) (orow (Fin.tail y) 0) ∧
      T m (newN N (y 0)) (Fin.tail y)

instance decAdjO (r : R) (o : Option R) : Decidable (adjO r o) := by
  unfold adjO; cases o <;> infer_instance

instance decT : ∀ (m N : ℕ) (y : Fin m → R), Decidable (T m N y)
  | 0, _, _ => by unfold T; infer_instance
  | m + 1, N, y => by
    unfold T
    haveI := decT m (newN N (y 0)) (Fin.tail y)
    infer_instance

lemma T_iff : ∀ (m N : ℕ) (y : Fin m → R),
    T m N y ↔ RG N y ∧ (∀ i, hz (y i)) ∧ ∀ i : Fin m, adjO (y i) (orow y ((i : ℕ) + 1)) := by
  intro m
  induction m with
  | zero => intro N y; simp [T, RG]
  | succ m ih =>
    intro N y
    rw [T, ih, RG_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [orow_tail, Fin.val_zero, Fin.val_succ, Fin.tail]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩⟩
    · rintro ⟨⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩

lemma valid_iff {n : ℕ} (x : Fin n → R) :
    (BlocksOK x ∧ RowMajorNew x) ↔ T n 0 x := by
  rw [T_iff, nvo_iff, cond_iff]
  unfold RG
  simp only [max_eq_right (Nat.zero_le _)]
  tauto

/-- Ways to complete a top row `r` by `m` more rows, after `N` values. -/
def F (m N : ℕ) (r : R) : ℕ :=
  (Finset.univ.filter fun y : Fin m → R => T (m + 1) N (Fin.cons r y)).card

lemma card_succ (m : ℕ) (P : (Fin (m + 1) → R) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ r : R, (Finset.univ.filter fun y : Fin m → R => P (Fin.cons r y)).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => R)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma a_eq (m : ℕ) : a (m) = ∑ r : R, F m 0 r := by
  unfold a F
  rw [card_succ]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg Finset.card (Finset.filter_congr fun y _ => valid_iff _)

lemma orow_nil (y : Fin 0 → R) (t : ℕ) : orow y t = none := by
  unfold orow; rw [dif_neg (by omega)]

lemma orow_cons0 {m : ℕ} (s : R) (y : Fin m → R) :
    orow (Fin.cons s y : Fin (m + 1) → R) 0 = some s := by
  unfold orow; rw [dif_pos (by omega)]; rfl

lemma F_zero (N : ℕ) (r : R) : F 0 N r = if rowOK N r ∧ hz r then 1 else 0 := by
  unfold F
  have e : ∀ y : Fin 0 → R, T 1 N (Fin.cons r y) ↔ rowOK N r ∧ hz r := by
    intro y
    simp only [T, Fin.cons_zero, Fin.tail_cons, orow_nil, adjO, and_true]
  simp only [e]
  split_ifs with h
  · rw [Finset.filter_true_of_mem (fun _ _ => h), Finset.card_univ, Fintype.card_unique]
  · rw [Finset.filter_false_of_mem (fun _ _ => h), Finset.card_empty]

lemma F_succ (m N : ℕ) (r : R) :
    F (m + 1) N r = if rowOK N r ∧ hz r then ∑ s : R,
      (if adj r s then F m (newN N r) s else 0) else 0 := by
  have e : ∀ s : R, ∀ y : Fin m → R, T (m + 1 + 1) N (Fin.cons r (Fin.cons s y)) ↔
      (rowOK N r ∧ hz r) ∧ adj r s ∧ T (m + 1) (newN N r) (Fin.cons s y) := by
    intro s y
    rw [T]
    simp only [Fin.cons_zero, Fin.tail_cons, orow_cons0, adjO]
    tauto
  split_ifs with h
  · unfold F
    rw [card_succ]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [e, h, true_and]
    split_ifs with h2
    · simp only [h2, true_and]
    · simp [h2]
  · unfold F
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hy
    apply h
    rw [T] at hy
    exact ⟨by simpa using hy.1, by simpa using hy.2.1⟩


lemma sumR {M : Type*} [AddCommMonoid M] (g : R → M) :
    ∑ s : R, g s = ∑ y0 : Fin 3, ∑ y1 : Fin 3, g ![y0, y1] := by
  let e : Fin 3 × Fin 3 ≃ R :=
    ⟨fun q => ![q.1, q.2], fun f => (f 0, f 1), fun q => by simp,
      fun f => by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

lemma sumL {M : Type*} [AddCommMonoid M] (g : R → M) : ∑ s : R, g s = g ![0, 0] + g ![0, 1] + g ![0, 2] + g ![1, 0] + g ![1, 1] + g ![1, 2] + g ![2, 0] + g ![2, 1] + g ![2, 2] := by
  rw [sumR]; simp only [Fin.sum_univ_three, add_assoc]

lemma ok_0_00 : rowOK 0 ![0, 0] ∧ hz ![0, 0] := by decide

lemma nN_0_00 : newN 0 ![0, 0] = 1 := by decide

lemma ok_0_01 : rowOK 0 ![0, 1] ∧ hz ![0, 1] := by decide

lemma nN_0_01 : newN 0 ![0, 1] = 2 := by decide

lemma ok_0_02 : ¬ (rowOK 0 ![0, 2] ∧ hz ![0, 2]) := by decide

lemma ok_0_10 : ¬ (rowOK 0 ![1, 0] ∧ hz ![1, 0]) := by decide

lemma ok_0_11 : ¬ (rowOK 0 ![1, 1] ∧ hz ![1, 1]) := by decide

lemma ok_0_12 : ¬ (rowOK 0 ![1, 2] ∧ hz ![1, 2]) := by decide

lemma ok_0_20 : ¬ (rowOK 0 ![2, 0] ∧ hz ![2, 0]) := by decide

lemma ok_0_21 : ¬ (rowOK 0 ![2, 1] ∧ hz ![2, 1]) := by decide

lemma ok_0_22 : ¬ (rowOK 0 ![2, 2] ∧ hz ![2, 2]) := by decide

lemma ok_1_00 : rowOK 1 ![0, 0] ∧ hz ![0, 0] := by decide

lemma nN_1_00 : newN 1 ![0, 0] = 1 := by decide

lemma ok_1_01 : rowOK 1 ![0, 1] ∧ hz ![0, 1] := by decide

lemma nN_1_01 : newN 1 ![0, 1] = 2 := by decide

lemma ok_1_02 : ¬ (rowOK 1 ![0, 2] ∧ hz ![0, 2]) := by decide

lemma ok_1_10 : rowOK 1 ![1, 0] ∧ hz ![1, 0] := by decide

lemma nN_1_10 : newN 1 ![1, 0] = 2 := by decide

lemma ok_1_11 : rowOK 1 ![1, 1] ∧ hz ![1, 1] := by decide

lemma nN_1_11 : newN 1 ![1, 1] = 2 := by decide

lemma ok_1_12 : rowOK 1 ![1, 2] ∧ hz ![1, 2] := by decide

lemma nN_1_12 : newN 1 ![1, 2] = 3 := by decide

lemma ok_1_20 : ¬ (rowOK 1 ![2, 0] ∧ hz ![2, 0]) := by decide

lemma ok_1_21 : ¬ (rowOK 1 ![2, 1] ∧ hz ![2, 1]) := by decide

lemma ok_1_22 : ¬ (rowOK 1 ![2, 2] ∧ hz ![2, 2]) := by decide

lemma ok_2_00 : rowOK 2 ![0, 0] ∧ hz ![0, 0] := by decide

lemma nN_2_00 : newN 2 ![0, 0] = 2 := by decide

lemma ok_2_01 : rowOK 2 ![0, 1] ∧ hz ![0, 1] := by decide

lemma nN_2_01 : newN 2 ![0, 1] = 2 := by decide

lemma ok_2_02 : rowOK 2 ![0, 2] ∧ hz ![0, 2] := by decide

lemma nN_2_02 : newN 2 ![0, 2] = 3 := by decide

lemma ok_2_10 : rowOK 2 ![1, 0] ∧ hz ![1, 0] := by decide

lemma nN_2_10 : newN 2 ![1, 0] = 2 := by decide

lemma ok_2_11 : rowOK 2 ![1, 1] ∧ hz ![1, 1] := by decide

lemma nN_2_11 : newN 2 ![1, 1] = 2 := by decide

lemma ok_2_12 : rowOK 2 ![1, 2] ∧ hz ![1, 2] := by decide

lemma nN_2_12 : newN 2 ![1, 2] = 3 := by decide

lemma ok_2_20 : rowOK 2 ![2, 0] ∧ hz ![2, 0] := by decide

lemma nN_2_20 : newN 2 ![2, 0] = 3 := by decide

lemma ok_2_21 : rowOK 2 ![2, 1] ∧ hz ![2, 1] := by decide

lemma nN_2_21 : newN 2 ![2, 1] = 3 := by decide

lemma ok_2_22 : rowOK 2 ![2, 2] ∧ hz ![2, 2] := by decide

lemma nN_2_22 : newN 2 ![2, 2] = 3 := by decide

lemma ok_3_00 : rowOK 3 ![0, 0] ∧ hz ![0, 0] := by decide

lemma nN_3_00 : newN 3 ![0, 0] = 3 := by decide

lemma ok_3_01 : rowOK 3 ![0, 1] ∧ hz ![0, 1] := by decide

lemma nN_3_01 : newN 3 ![0, 1] = 3 := by decide

lemma ok_3_02 : rowOK 3 ![0, 2] ∧ hz ![0, 2] := by decide

lemma nN_3_02 : newN 3 ![0, 2] = 3 := by decide

lemma ok_3_10 : rowOK 3 ![1, 0] ∧ hz ![1, 0] := by decide

lemma nN_3_10 : newN 3 ![1, 0] = 3 := by decide

lemma ok_3_11 : rowOK 3 ![1, 1] ∧ hz ![1, 1] := by decide

lemma nN_3_11 : newN 3 ![1, 1] = 3 := by decide

lemma ok_3_12 : rowOK 3 ![1, 2] ∧ hz ![1, 2] := by decide

lemma nN_3_12 : newN 3 ![1, 2] = 3 := by decide

lemma ok_3_20 : rowOK 3 ![2, 0] ∧ hz ![2, 0] := by decide

lemma nN_3_20 : newN 3 ![2, 0] = 3 := by decide

lemma ok_3_21 : rowOK 3 ![2, 1] ∧ hz ![2, 1] := by decide

lemma nN_3_21 : newN 3 ![2, 1] = 3 := by decide

lemma ok_3_22 : rowOK 3 ![2, 2] ∧ hz ![2, 2] := by decide

lemma nN_3_22 : newN 3 ![2, 2] = 3 := by decide

lemma aj_00_00 : adj ![0, 0] ![0, 0] := by decide

lemma aj_00_01 : ¬ adj ![0, 0] ![0, 1] := by decide

lemma aj_00_02 : ¬ adj ![0, 0] ![0, 2] := by decide

lemma aj_00_10 : ¬ adj ![0, 0] ![1, 0] := by decide

lemma aj_00_11 : ¬ adj ![0, 0] ![1, 1] := by decide

lemma aj_00_12 : adj ![0, 0] ![1, 2] := by decide

lemma aj_00_20 : ¬ adj ![0, 0] ![2, 0] := by decide

lemma aj_00_21 : adj ![0, 0] ![2, 1] := by decide

lemma aj_00_22 : ¬ adj ![0, 0] ![2, 2] := by decide

lemma aj_01_00 : ¬ adj ![0, 1] ![0, 0] := by decide

lemma aj_01_01 : ¬ adj ![0, 1] ![0, 1] := by decide

lemma aj_01_02 : adj ![0, 1] ![0, 2] := by decide

lemma aj_01_10 : ¬ adj ![0, 1] ![1, 0] := by decide

lemma aj_01_11 : ¬ adj ![0, 1] ![1, 1] := by decide

lemma aj_01_12 : adj ![0, 1] ![1, 2] := by decide

lemma aj_01_20 : adj ![0, 1] ![2, 0] := by decide

lemma aj_01_21 : adj ![0, 1] ![2, 1] := by decide

lemma aj_01_22 : adj ![0, 1] ![2, 2] := by decide

lemma aj_02_00 : ¬ adj ![0, 2] ![0, 0] := by decide

lemma aj_02_01 : adj ![0, 2] ![0, 1] := by decide

lemma aj_02_02 : ¬ adj ![0, 2] ![0, 2] := by decide

lemma aj_02_10 : adj ![0, 2] ![1, 0] := by decide

lemma aj_02_11 : adj ![0, 2] ![1, 1] := by decide

lemma aj_02_12 : adj ![0, 2] ![1, 2] := by decide

lemma aj_02_20 : ¬ adj ![0, 2] ![2, 0] := by decide

lemma aj_02_21 : adj ![0, 2] ![2, 1] := by decide

lemma aj_02_22 : ¬ adj ![0, 2] ![2, 2] := by decide

lemma aj_10_00 : ¬ adj ![1, 0] ![0, 0] := by decide

lemma aj_10_01 : ¬ adj ![1, 0] ![0, 1] := by decide

lemma aj_10_02 : adj ![1, 0] ![0, 2] := by decide

lemma aj_10_10 : ¬ adj ![1, 0] ![1, 0] := by decide

lemma aj_10_11 : ¬ adj ![1, 0] ![1, 1] := by decide

lemma aj_10_12 : adj ![1, 0] ![1, 2] := by decide

lemma aj_10_20 : adj ![1, 0] ![2, 0] := by decide

lemma aj_10_21 : adj ![1, 0] ![2, 1] := by decide

lemma aj_10_22 : adj ![1, 0] ![2, 2] := by decide

lemma aj_11_00 : ¬ adj ![1, 1] ![0, 0] := by decide

lemma aj_11_01 : ¬ adj ![1, 1] ![0, 1] := by decide

lemma aj_11_02 : adj ![1, 1] ![0, 2] := by decide

lemma aj_11_10 : ¬ adj ![1, 1] ![1, 0] := by decide

lemma aj_11_11 : adj ![1, 1] ![1, 1] := by decide

lemma aj_11_12 : ¬ adj ![1, 1] ![1, 2] := by decide

lemma aj_11_20 : adj ![1, 1] ![2, 0] := by decide

lemma aj_11_21 : ¬ adj ![1, 1] ![2, 1] := by decide

lemma aj_11_22 : ¬ adj ![1, 1] ![2, 2] := by decide

lemma aj_12_00 : adj ![1, 2] ![0, 0] := by decide

lemma aj_12_01 : adj ![1, 2] ![0, 1] := by decide

lemma aj_12_02 : adj ![1, 2] ![0, 2] := by decide

lemma aj_12_10 : adj ![1, 2] ![1, 0] := by decide

lemma aj_12_11 : ¬ adj ![1, 2] ![1, 1] := by decide

lemma aj_12_12 : ¬ adj ![1, 2] ![1, 2] := by decide

lemma aj_12_20 : adj ![1, 2] ![2, 0] := by decide

lemma aj_12_21 : ¬ adj ![1, 2] ![2, 1] := by decide

lemma aj_12_22 : ¬ adj ![1, 2] ![2, 2] := by decide

lemma aj_20_00 : ¬ adj ![2, 0] ![0, 0] := by decide

lemma aj_20_01 : adj ![2, 0] ![0, 1] := by decide

lemma aj_20_02 : ¬ adj ![2, 0] ![0, 2] := by decide

lemma aj_20_10 : adj ![2, 0] ![1, 0] := by decide

lemma aj_20_11 : adj ![2, 0] ![1, 1] := by decide

lemma aj_20_12 : adj ![2, 0] ![1, 2] := by decide

lemma aj_20_20 : ¬ adj ![2, 0] ![2, 0] := by decide

lemma aj_20_21 : adj ![2, 0] ![2, 1] := by decide

lemma aj_20_22 : ¬ adj ![2, 0] ![2, 2] := by decide

lemma aj_21_00 : adj ![2, 1] ![0, 0] := by decide

lemma aj_21_01 : adj ![2, 1] ![0, 1] := by decide

lemma aj_21_02 : adj ![2, 1] ![0, 2] := by decide

lemma aj_21_10 : adj ![2, 1] ![1, 0] := by decide

lemma aj_21_11 : ¬ adj ![2, 1] ![1, 1] := by decide

lemma aj_21_12 : ¬ adj ![2, 1] ![1, 2] := by decide

lemma aj_21_20 : adj ![2, 1] ![2, 0] := by decide

lemma aj_21_21 : ¬ adj ![2, 1] ![2, 1] := by decide

lemma aj_21_22 : ¬ adj ![2, 1] ![2, 2] := by decide

lemma aj_22_00 : ¬ adj ![2, 2] ![0, 0] := by decide

lemma aj_22_01 : adj ![2, 2] ![0, 1] := by decide

lemma aj_22_02 : ¬ adj ![2, 2] ![0, 2] := by decide

lemma aj_22_10 : adj ![2, 2] ![1, 0] := by decide

lemma aj_22_11 : ¬ adj ![2, 2] ![1, 1] := by decide

lemma aj_22_12 : ¬ adj ![2, 2] ![1, 2] := by decide

lemma aj_22_20 : ¬ adj ![2, 2] ![2, 0] := by decide

lemma aj_22_21 : ¬ adj ![2, 2] ![2, 1] := by decide

lemma aj_22_22 : adj ![2, 2] ![2, 2] := by decide

lemma st_0_00 (m : ℕ) : F (m + 1) 0 ![0, 0] = F m 1 ![0, 0] + F m 1 ![1, 2] + F m 1 ![2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_0_00, nN_0_00, aj_00_00, aj_00_01, aj_00_02, aj_00_10, aj_00_11, aj_00_12, aj_00_20, aj_00_21, aj_00_22, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_0_01 (m : ℕ) : F (m + 1) 0 ![0, 1] = F m 2 ![0, 2] + F m 2 ![1, 2] + F m 2 ![2, 0] + F m 2 ![2, 1] + F m 2 ![2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_0_01, nN_0_01, aj_01_00, aj_01_01, aj_01_02, aj_01_10, aj_01_11, aj_01_12, aj_01_20, aj_01_21, aj_01_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_0_02 (m : ℕ) : F (m + 1) 0 ![0, 2] = 0 := by
  rw [F_succ, if_neg ok_0_02]

lemma st_0_10 (m : ℕ) : F (m + 1) 0 ![1, 0] = 0 := by
  rw [F_succ, if_neg ok_0_10]

lemma st_0_11 (m : ℕ) : F (m + 1) 0 ![1, 1] = 0 := by
  rw [F_succ, if_neg ok_0_11]

lemma st_0_12 (m : ℕ) : F (m + 1) 0 ![1, 2] = 0 := by
  rw [F_succ, if_neg ok_0_12]

lemma st_0_20 (m : ℕ) : F (m + 1) 0 ![2, 0] = 0 := by
  rw [F_succ, if_neg ok_0_20]

lemma st_0_21 (m : ℕ) : F (m + 1) 0 ![2, 1] = 0 := by
  rw [F_succ, if_neg ok_0_21]

lemma st_0_22 (m : ℕ) : F (m + 1) 0 ![2, 2] = 0 := by
  rw [F_succ, if_neg ok_0_22]

lemma st_1_00 (m : ℕ) : F (m + 1) 1 ![0, 0] = F m 1 ![0, 0] + F m 1 ![1, 2] + F m 1 ![2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_1_00, nN_1_00, aj_00_00, aj_00_01, aj_00_02, aj_00_10, aj_00_11, aj_00_12, aj_00_20, aj_00_21, aj_00_22, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_01 (m : ℕ) : F (m + 1) 1 ![0, 1] = F m 2 ![0, 2] + F m 2 ![1, 2] + F m 2 ![2, 0] + F m 2 ![2, 1] + F m 2 ![2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_01, nN_1_01, aj_01_00, aj_01_01, aj_01_02, aj_01_10, aj_01_11, aj_01_12, aj_01_20, aj_01_21, aj_01_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_02 (m : ℕ) : F (m + 1) 1 ![0, 2] = 0 := by
  rw [F_succ, if_neg ok_1_02]

lemma st_1_10 (m : ℕ) : F (m + 1) 1 ![1, 0] = F m 2 ![0, 2] + F m 2 ![1, 2] + F m 2 ![2, 0] + F m 2 ![2, 1] + F m 2 ![2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_10, nN_1_10, aj_10_00, aj_10_01, aj_10_02, aj_10_10, aj_10_11, aj_10_12, aj_10_20, aj_10_21, aj_10_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_11 (m : ℕ) : F (m + 1) 1 ![1, 1] = F m 2 ![0, 2] + F m 2 ![1, 1] + F m 2 ![2, 0] := by
  rw [F_succ, sumL]
  simp only [ok_1_11, nN_1_11, aj_11_00, aj_11_01, aj_11_02, aj_11_10, aj_11_11, aj_11_12, aj_11_20, aj_11_21, aj_11_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_12 (m : ℕ) : F (m + 1) 1 ![1, 2] = F m 3 ![0, 0] + F m 3 ![0, 1] + F m 3 ![0, 2] + F m 3 ![1, 0] + F m 3 ![2, 0] := by
  rw [F_succ, sumL]
  simp only [ok_1_12, nN_1_12, aj_12_00, aj_12_01, aj_12_02, aj_12_10, aj_12_11, aj_12_12, aj_12_20, aj_12_21, aj_12_22, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_20 (m : ℕ) : F (m + 1) 1 ![2, 0] = 0 := by
  rw [F_succ, if_neg ok_1_20]

lemma st_1_21 (m : ℕ) : F (m + 1) 1 ![2, 1] = 0 := by
  rw [F_succ, if_neg ok_1_21]

lemma st_1_22 (m : ℕ) : F (m + 1) 1 ![2, 2] = 0 := by
  rw [F_succ, if_neg ok_1_22]

lemma st_2_00 (m : ℕ) : F (m + 1) 2 ![0, 0] = F m 2 ![0, 0] + F m 2 ![1, 2] + F m 2 ![2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_2_00, nN_2_00, aj_00_00, aj_00_01, aj_00_02, aj_00_10, aj_00_11, aj_00_12, aj_00_20, aj_00_21, aj_00_22, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_01 (m : ℕ) : F (m + 1) 2 ![0, 1] = F m 2 ![0, 2] + F m 2 ![1, 2] + F m 2 ![2, 0] + F m 2 ![2, 1] + F m 2 ![2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_01, nN_2_01, aj_01_00, aj_01_01, aj_01_02, aj_01_10, aj_01_11, aj_01_12, aj_01_20, aj_01_21, aj_01_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_02 (m : ℕ) : F (m + 1) 2 ![0, 2] = F m 3 ![0, 1] + F m 3 ![1, 0] + F m 3 ![1, 1] + F m 3 ![1, 2] + F m 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_2_02, nN_2_02, aj_02_00, aj_02_01, aj_02_02, aj_02_10, aj_02_11, aj_02_12, aj_02_20, aj_02_21, aj_02_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_10 (m : ℕ) : F (m + 1) 2 ![1, 0] = F m 2 ![0, 2] + F m 2 ![1, 2] + F m 2 ![2, 0] + F m 2 ![2, 1] + F m 2 ![2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_10, nN_2_10, aj_10_00, aj_10_01, aj_10_02, aj_10_10, aj_10_11, aj_10_12, aj_10_20, aj_10_21, aj_10_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_11 (m : ℕ) : F (m + 1) 2 ![1, 1] = F m 2 ![0, 2] + F m 2 ![1, 1] + F m 2 ![2, 0] := by
  rw [F_succ, sumL]
  simp only [ok_2_11, nN_2_11, aj_11_00, aj_11_01, aj_11_02, aj_11_10, aj_11_11, aj_11_12, aj_11_20, aj_11_21, aj_11_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_12 (m : ℕ) : F (m + 1) 2 ![1, 2] = F m 3 ![0, 0] + F m 3 ![0, 1] + F m 3 ![0, 2] + F m 3 ![1, 0] + F m 3 ![2, 0] := by
  rw [F_succ, sumL]
  simp only [ok_2_12, nN_2_12, aj_12_00, aj_12_01, aj_12_02, aj_12_10, aj_12_11, aj_12_12, aj_12_20, aj_12_21, aj_12_22, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_20 (m : ℕ) : F (m + 1) 2 ![2, 0] = F m 3 ![0, 1] + F m 3 ![1, 0] + F m 3 ![1, 1] + F m 3 ![1, 2] + F m 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_2_20, nN_2_20, aj_20_00, aj_20_01, aj_20_02, aj_20_10, aj_20_11, aj_20_12, aj_20_20, aj_20_21, aj_20_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_21 (m : ℕ) : F (m + 1) 2 ![2, 1] = F m 3 ![0, 0] + F m 3 ![0, 1] + F m 3 ![0, 2] + F m 3 ![1, 0] + F m 3 ![2, 0] := by
  rw [F_succ, sumL]
  simp only [ok_2_21, nN_2_21, aj_21_00, aj_21_01, aj_21_02, aj_21_10, aj_21_11, aj_21_12, aj_21_20, aj_21_21, aj_21_22, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_22 (m : ℕ) : F (m + 1) 2 ![2, 2] = F m 3 ![0, 1] + F m 3 ![1, 0] + F m 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_22, nN_2_22, aj_22_00, aj_22_01, aj_22_02, aj_22_10, aj_22_11, aj_22_12, aj_22_20, aj_22_21, aj_22_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_00 (m : ℕ) : F (m + 1) 3 ![0, 0] = F m 3 ![0, 0] + F m 3 ![1, 2] + F m 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_3_00, nN_3_00, aj_00_00, aj_00_01, aj_00_02, aj_00_10, aj_00_11, aj_00_12, aj_00_20, aj_00_21, aj_00_22, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_01 (m : ℕ) : F (m + 1) 3 ![0, 1] = F m 3 ![0, 2] + F m 3 ![1, 2] + F m 3 ![2, 0] + F m 3 ![2, 1] + F m 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_01, nN_3_01, aj_01_00, aj_01_01, aj_01_02, aj_01_10, aj_01_11, aj_01_12, aj_01_20, aj_01_21, aj_01_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_02 (m : ℕ) : F (m + 1) 3 ![0, 2] = F m 3 ![0, 1] + F m 3 ![1, 0] + F m 3 ![1, 1] + F m 3 ![1, 2] + F m 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_3_02, nN_3_02, aj_02_00, aj_02_01, aj_02_02, aj_02_10, aj_02_11, aj_02_12, aj_02_20, aj_02_21, aj_02_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_10 (m : ℕ) : F (m + 1) 3 ![1, 0] = F m 3 ![0, 2] + F m 3 ![1, 2] + F m 3 ![2, 0] + F m 3 ![2, 1] + F m 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_10, nN_3_10, aj_10_00, aj_10_01, aj_10_02, aj_10_10, aj_10_11, aj_10_12, aj_10_20, aj_10_21, aj_10_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_11 (m : ℕ) : F (m + 1) 3 ![1, 1] = F m 3 ![0, 2] + F m 3 ![1, 1] + F m 3 ![2, 0] := by
  rw [F_succ, sumL]
  simp only [ok_3_11, nN_3_11, aj_11_00, aj_11_01, aj_11_02, aj_11_10, aj_11_11, aj_11_12, aj_11_20, aj_11_21, aj_11_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_12 (m : ℕ) : F (m + 1) 3 ![1, 2] = F m 3 ![0, 0] + F m 3 ![0, 1] + F m 3 ![0, 2] + F m 3 ![1, 0] + F m 3 ![2, 0] := by
  rw [F_succ, sumL]
  simp only [ok_3_12, nN_3_12, aj_12_00, aj_12_01, aj_12_02, aj_12_10, aj_12_11, aj_12_12, aj_12_20, aj_12_21, aj_12_22, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_20 (m : ℕ) : F (m + 1) 3 ![2, 0] = F m 3 ![0, 1] + F m 3 ![1, 0] + F m 3 ![1, 1] + F m 3 ![1, 2] + F m 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_3_20, nN_3_20, aj_20_00, aj_20_01, aj_20_02, aj_20_10, aj_20_11, aj_20_12, aj_20_20, aj_20_21, aj_20_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_21 (m : ℕ) : F (m + 1) 3 ![2, 1] = F m 3 ![0, 0] + F m 3 ![0, 1] + F m 3 ![0, 2] + F m 3 ![1, 0] + F m 3 ![2, 0] := by
  rw [F_succ, sumL]
  simp only [ok_3_21, nN_3_21, aj_21_00, aj_21_01, aj_21_02, aj_21_10, aj_21_11, aj_21_12, aj_21_20, aj_21_21, aj_21_22, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_22 (m : ℕ) : F (m + 1) 3 ![2, 2] = F m 3 ![0, 1] + F m 3 ![1, 0] + F m 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_22, nN_3_22, aj_22_00, aj_22_01, aj_22_02, aj_22_10, aj_22_11, aj_22_12, aj_22_20, aj_22_21, aj_22_22, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma v0_0_00 : F 0 0 ![0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_0_01 : F 0 0 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_0_02 : F 0 0 ![0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_10 : F 0 0 ![1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_11 : F 0 0 ![1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_12 : F 0 0 ![1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_20 : F 0 0 ![2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_21 : F 0 0 ![2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_22 : F 0 0 ![2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_00 : F 0 1 ![0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_1_01 : F 0 1 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_1_02 : F 0 1 ![0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_10 : F 0 1 ![1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_1_11 : F 0 1 ![1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_1_12 : F 0 1 ![1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_1_20 : F 0 1 ![2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_21 : F 0 1 ![2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_22 : F 0 1 ![2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_2_00 : F 0 2 ![0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_01 : F 0 2 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_02 : F 0 2 ![0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_10 : F 0 2 ![1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_11 : F 0 2 ![1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_12 : F 0 2 ![1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_20 : F 0 2 ![2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_21 : F 0 2 ![2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_22 : F 0 2 ![2, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_00 : F 0 3 ![0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_01 : F 0 3 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_02 : F 0 3 ![0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_10 : F 0 3 ![1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_11 : F 0 3 ![1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_12 : F 0 3 ![1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_20 : F 0 3 ![2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_21 : F 0 3 ![2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_22 : F 0 3 ![2, 2] = 1 := by
  rw [F_zero]; decide

lemma v1_0_00 : F 1 0 ![0, 0] = 2 := by
  rw [st_0_00]; simp only [v0_1_00, v0_1_12, v0_1_21]

lemma v1_0_01 : F 1 0 ![0, 1] = 5 := by
  rw [st_0_01]; simp only [v0_2_02, v0_2_12, v0_2_20, v0_2_21, v0_2_22]

lemma v1_0_02 : F 1 0 ![0, 2] = 0 := by
  rw [st_0_02]

lemma v1_0_10 : F 1 0 ![1, 0] = 0 := by
  rw [st_0_10]

lemma v1_0_11 : F 1 0 ![1, 1] = 0 := by
  rw [st_0_11]

lemma v1_0_12 : F 1 0 ![1, 2] = 0 := by
  rw [st_0_12]

lemma v1_0_20 : F 1 0 ![2, 0] = 0 := by
  rw [st_0_20]

lemma v1_0_21 : F 1 0 ![2, 1] = 0 := by
  rw [st_0_21]

lemma v1_0_22 : F 1 0 ![2, 2] = 0 := by
  rw [st_0_22]

lemma v1_1_00 : F 1 1 ![0, 0] = 2 := by
  rw [st_1_00]; simp only [v0_1_00, v0_1_12, v0_1_21]

lemma v1_1_01 : F 1 1 ![0, 1] = 5 := by
  rw [st_1_01]; simp only [v0_2_02, v0_2_12, v0_2_20, v0_2_21, v0_2_22]

lemma v1_1_02 : F 1 1 ![0, 2] = 0 := by
  rw [st_1_02]

lemma v1_1_10 : F 1 1 ![1, 0] = 5 := by
  rw [st_1_10]; simp only [v0_2_02, v0_2_12, v0_2_20, v0_2_21, v0_2_22]

lemma v1_1_11 : F 1 1 ![1, 1] = 3 := by
  rw [st_1_11]; simp only [v0_2_02, v0_2_11, v0_2_20]

lemma v1_1_12 : F 1 1 ![1, 2] = 5 := by
  rw [st_1_12]; simp only [v0_3_00, v0_3_01, v0_3_02, v0_3_10, v0_3_20]

lemma v1_1_20 : F 1 1 ![2, 0] = 0 := by
  rw [st_1_20]

lemma v1_1_21 : F 1 1 ![2, 1] = 0 := by
  rw [st_1_21]

lemma v1_1_22 : F 1 1 ![2, 2] = 0 := by
  rw [st_1_22]

lemma v1_2_00 : F 1 2 ![0, 0] = 3 := by
  rw [st_2_00]; simp only [v0_2_00, v0_2_12, v0_2_21]

lemma v1_2_01 : F 1 2 ![0, 1] = 5 := by
  rw [st_2_01]; simp only [v0_2_02, v0_2_12, v0_2_20, v0_2_21, v0_2_22]

lemma v1_2_02 : F 1 2 ![0, 2] = 5 := by
  rw [st_2_02]; simp only [v0_3_01, v0_3_10, v0_3_11, v0_3_12, v0_3_21]

lemma v1_2_10 : F 1 2 ![1, 0] = 5 := by
  rw [st_2_10]; simp only [v0_2_02, v0_2_12, v0_2_20, v0_2_21, v0_2_22]

lemma v1_2_11 : F 1 2 ![1, 1] = 3 := by
  rw [st_2_11]; simp only [v0_2_02, v0_2_11, v0_2_20]

lemma v1_2_12 : F 1 2 ![1, 2] = 5 := by
  rw [st_2_12]; simp only [v0_3_00, v0_3_01, v0_3_02, v0_3_10, v0_3_20]

lemma v1_2_20 : F 1 2 ![2, 0] = 5 := by
  rw [st_2_20]; simp only [v0_3_01, v0_3_10, v0_3_11, v0_3_12, v0_3_21]

lemma v1_2_21 : F 1 2 ![2, 1] = 5 := by
  rw [st_2_21]; simp only [v0_3_00, v0_3_01, v0_3_02, v0_3_10, v0_3_20]

lemma v1_2_22 : F 1 2 ![2, 2] = 3 := by
  rw [st_2_22]; simp only [v0_3_01, v0_3_10, v0_3_22]

lemma v1_3_00 : F 1 3 ![0, 0] = 3 := by
  rw [st_3_00]; simp only [v0_3_00, v0_3_12, v0_3_21]

lemma v1_3_01 : F 1 3 ![0, 1] = 5 := by
  rw [st_3_01]; simp only [v0_3_02, v0_3_12, v0_3_20, v0_3_21, v0_3_22]

lemma v1_3_02 : F 1 3 ![0, 2] = 5 := by
  rw [st_3_02]; simp only [v0_3_01, v0_3_10, v0_3_11, v0_3_12, v0_3_21]

lemma v1_3_10 : F 1 3 ![1, 0] = 5 := by
  rw [st_3_10]; simp only [v0_3_02, v0_3_12, v0_3_20, v0_3_21, v0_3_22]

lemma v1_3_11 : F 1 3 ![1, 1] = 3 := by
  rw [st_3_11]; simp only [v0_3_02, v0_3_11, v0_3_20]

lemma v1_3_12 : F 1 3 ![1, 2] = 5 := by
  rw [st_3_12]; simp only [v0_3_00, v0_3_01, v0_3_02, v0_3_10, v0_3_20]

lemma v1_3_20 : F 1 3 ![2, 0] = 5 := by
  rw [st_3_20]; simp only [v0_3_01, v0_3_10, v0_3_11, v0_3_12, v0_3_21]

lemma v1_3_21 : F 1 3 ![2, 1] = 5 := by
  rw [st_3_21]; simp only [v0_3_00, v0_3_01, v0_3_02, v0_3_10, v0_3_20]

lemma v1_3_22 : F 1 3 ![2, 2] = 3 := by
  rw [st_3_22]; simp only [v0_3_01, v0_3_10, v0_3_22]

lemma v2_0_00 : F 2 0 ![0, 0] = 7 := by
  rw [st_0_00]; simp only [v1_1_00, v1_1_12, v1_1_21]

lemma v2_0_01 : F 2 0 ![0, 1] = 23 := by
  rw [st_0_01]; simp only [v1_2_02, v1_2_12, v1_2_20, v1_2_21, v1_2_22]

lemma v2_0_02 : F 2 0 ![0, 2] = 0 := by
  rw [st_0_02]

lemma v2_0_10 : F 2 0 ![1, 0] = 0 := by
  rw [st_0_10]

lemma v2_0_11 : F 2 0 ![1, 1] = 0 := by
  rw [st_0_11]

lemma v2_0_12 : F 2 0 ![1, 2] = 0 := by
  rw [st_0_12]

lemma v2_0_20 : F 2 0 ![2, 0] = 0 := by
  rw [st_0_20]

lemma v2_0_21 : F 2 0 ![2, 1] = 0 := by
  rw [st_0_21]

lemma v2_0_22 : F 2 0 ![2, 2] = 0 := by
  rw [st_0_22]

lemma v2_1_00 : F 2 1 ![0, 0] = 7 := by
  rw [st_1_00]; simp only [v1_1_00, v1_1_12, v1_1_21]

lemma v2_1_01 : F 2 1 ![0, 1] = 23 := by
  rw [st_1_01]; simp only [v1_2_02, v1_2_12, v1_2_20, v1_2_21, v1_2_22]

lemma v2_1_02 : F 2 1 ![0, 2] = 0 := by
  rw [st_1_02]

lemma v2_1_10 : F 2 1 ![1, 0] = 23 := by
  rw [st_1_10]; simp only [v1_2_02, v1_2_12, v1_2_20, v1_2_21, v1_2_22]

lemma v2_1_11 : F 2 1 ![1, 1] = 13 := by
  rw [st_1_11]; simp only [v1_2_02, v1_2_11, v1_2_20]

lemma v2_1_12 : F 2 1 ![1, 2] = 23 := by
  rw [st_1_12]; simp only [v1_3_00, v1_3_01, v1_3_02, v1_3_10, v1_3_20]

lemma v2_1_20 : F 2 1 ![2, 0] = 0 := by
  rw [st_1_20]

lemma v2_1_21 : F 2 1 ![2, 1] = 0 := by
  rw [st_1_21]

lemma v2_1_22 : F 2 1 ![2, 2] = 0 := by
  rw [st_1_22]

lemma v2_2_00 : F 2 2 ![0, 0] = 13 := by
  rw [st_2_00]; simp only [v1_2_00, v1_2_12, v1_2_21]

lemma v2_2_01 : F 2 2 ![0, 1] = 23 := by
  rw [st_2_01]; simp only [v1_2_02, v1_2_12, v1_2_20, v1_2_21, v1_2_22]

lemma v2_2_02 : F 2 2 ![0, 2] = 23 := by
  rw [st_2_02]; simp only [v1_3_01, v1_3_10, v1_3_11, v1_3_12, v1_3_21]

lemma v2_2_10 : F 2 2 ![1, 0] = 23 := by
  rw [st_2_10]; simp only [v1_2_02, v1_2_12, v1_2_20, v1_2_21, v1_2_22]

lemma v2_2_11 : F 2 2 ![1, 1] = 13 := by
  rw [st_2_11]; simp only [v1_2_02, v1_2_11, v1_2_20]

lemma v2_2_12 : F 2 2 ![1, 2] = 23 := by
  rw [st_2_12]; simp only [v1_3_00, v1_3_01, v1_3_02, v1_3_10, v1_3_20]

lemma v2_2_20 : F 2 2 ![2, 0] = 23 := by
  rw [st_2_20]; simp only [v1_3_01, v1_3_10, v1_3_11, v1_3_12, v1_3_21]

lemma v2_2_21 : F 2 2 ![2, 1] = 23 := by
  rw [st_2_21]; simp only [v1_3_00, v1_3_01, v1_3_02, v1_3_10, v1_3_20]

lemma v2_2_22 : F 2 2 ![2, 2] = 13 := by
  rw [st_2_22]; simp only [v1_3_01, v1_3_10, v1_3_22]

lemma v2_3_00 : F 2 3 ![0, 0] = 13 := by
  rw [st_3_00]; simp only [v1_3_00, v1_3_12, v1_3_21]

lemma v2_3_01 : F 2 3 ![0, 1] = 23 := by
  rw [st_3_01]; simp only [v1_3_02, v1_3_12, v1_3_20, v1_3_21, v1_3_22]

lemma v2_3_02 : F 2 3 ![0, 2] = 23 := by
  rw [st_3_02]; simp only [v1_3_01, v1_3_10, v1_3_11, v1_3_12, v1_3_21]

lemma v2_3_10 : F 2 3 ![1, 0] = 23 := by
  rw [st_3_10]; simp only [v1_3_02, v1_3_12, v1_3_20, v1_3_21, v1_3_22]

lemma v2_3_11 : F 2 3 ![1, 1] = 13 := by
  rw [st_3_11]; simp only [v1_3_02, v1_3_11, v1_3_20]

lemma v2_3_12 : F 2 3 ![1, 2] = 23 := by
  rw [st_3_12]; simp only [v1_3_00, v1_3_01, v1_3_02, v1_3_10, v1_3_20]

lemma v2_3_20 : F 2 3 ![2, 0] = 23 := by
  rw [st_3_20]; simp only [v1_3_01, v1_3_10, v1_3_11, v1_3_12, v1_3_21]

lemma v2_3_21 : F 2 3 ![2, 1] = 23 := by
  rw [st_3_21]; simp only [v1_3_00, v1_3_01, v1_3_02, v1_3_10, v1_3_20]

lemma v2_3_22 : F 2 3 ![2, 2] = 13 := by
  rw [st_3_22]; simp only [v1_3_01, v1_3_10, v1_3_22]

lemma v3_0_00 : F 3 0 ![0, 0] = 30 := by
  rw [st_0_00]; simp only [v2_1_00, v2_1_12, v2_1_21]

lemma v3_0_01 : F 3 0 ![0, 1] = 105 := by
  rw [st_0_01]; simp only [v2_2_02, v2_2_12, v2_2_20, v2_2_21, v2_2_22]

lemma v3_0_02 : F 3 0 ![0, 2] = 0 := by
  rw [st_0_02]

lemma v3_0_10 : F 3 0 ![1, 0] = 0 := by
  rw [st_0_10]

lemma v3_0_11 : F 3 0 ![1, 1] = 0 := by
  rw [st_0_11]

lemma v3_0_12 : F 3 0 ![1, 2] = 0 := by
  rw [st_0_12]

lemma v3_0_20 : F 3 0 ![2, 0] = 0 := by
  rw [st_0_20]

lemma v3_0_21 : F 3 0 ![2, 1] = 0 := by
  rw [st_0_21]

lemma v3_0_22 : F 3 0 ![2, 2] = 0 := by
  rw [st_0_22]

lemma v3_1_00 : F 3 1 ![0, 0] = 30 := by
  rw [st_1_00]; simp only [v2_1_00, v2_1_12, v2_1_21]

lemma v3_1_01 : F 3 1 ![0, 1] = 105 := by
  rw [st_1_01]; simp only [v2_2_02, v2_2_12, v2_2_20, v2_2_21, v2_2_22]

lemma v3_1_02 : F 3 1 ![0, 2] = 0 := by
  rw [st_1_02]

lemma v3_1_10 : F 3 1 ![1, 0] = 105 := by
  rw [st_1_10]; simp only [v2_2_02, v2_2_12, v2_2_20, v2_2_21, v2_2_22]

lemma v3_1_11 : F 3 1 ![1, 1] = 59 := by
  rw [st_1_11]; simp only [v2_2_02, v2_2_11, v2_2_20]

lemma v3_1_12 : F 3 1 ![1, 2] = 105 := by
  rw [st_1_12]; simp only [v2_3_00, v2_3_01, v2_3_02, v2_3_10, v2_3_20]

lemma v3_1_20 : F 3 1 ![2, 0] = 0 := by
  rw [st_1_20]

lemma v3_1_21 : F 3 1 ![2, 1] = 0 := by
  rw [st_1_21]

lemma v3_1_22 : F 3 1 ![2, 2] = 0 := by
  rw [st_1_22]

lemma v3_2_00 : F 3 2 ![0, 0] = 59 := by
  rw [st_2_00]; simp only [v2_2_00, v2_2_12, v2_2_21]

lemma v3_2_01 : F 3 2 ![0, 1] = 105 := by
  rw [st_2_01]; simp only [v2_2_02, v2_2_12, v2_2_20, v2_2_21, v2_2_22]

lemma v3_2_02 : F 3 2 ![0, 2] = 105 := by
  rw [st_2_02]; simp only [v2_3_01, v2_3_10, v2_3_11, v2_3_12, v2_3_21]

lemma v3_2_10 : F 3 2 ![1, 0] = 105 := by
  rw [st_2_10]; simp only [v2_2_02, v2_2_12, v2_2_20, v2_2_21, v2_2_22]

lemma v3_2_11 : F 3 2 ![1, 1] = 59 := by
  rw [st_2_11]; simp only [v2_2_02, v2_2_11, v2_2_20]

lemma v3_2_12 : F 3 2 ![1, 2] = 105 := by
  rw [st_2_12]; simp only [v2_3_00, v2_3_01, v2_3_02, v2_3_10, v2_3_20]

lemma v3_2_20 : F 3 2 ![2, 0] = 105 := by
  rw [st_2_20]; simp only [v2_3_01, v2_3_10, v2_3_11, v2_3_12, v2_3_21]

lemma v3_2_21 : F 3 2 ![2, 1] = 105 := by
  rw [st_2_21]; simp only [v2_3_00, v2_3_01, v2_3_02, v2_3_10, v2_3_20]

lemma v3_2_22 : F 3 2 ![2, 2] = 59 := by
  rw [st_2_22]; simp only [v2_3_01, v2_3_10, v2_3_22]

lemma v3_3_00 : F 3 3 ![0, 0] = 59 := by
  rw [st_3_00]; simp only [v2_3_00, v2_3_12, v2_3_21]

lemma v3_3_01 : F 3 3 ![0, 1] = 105 := by
  rw [st_3_01]; simp only [v2_3_02, v2_3_12, v2_3_20, v2_3_21, v2_3_22]

lemma v3_3_02 : F 3 3 ![0, 2] = 105 := by
  rw [st_3_02]; simp only [v2_3_01, v2_3_10, v2_3_11, v2_3_12, v2_3_21]

lemma v3_3_10 : F 3 3 ![1, 0] = 105 := by
  rw [st_3_10]; simp only [v2_3_02, v2_3_12, v2_3_20, v2_3_21, v2_3_22]

lemma v3_3_11 : F 3 3 ![1, 1] = 59 := by
  rw [st_3_11]; simp only [v2_3_02, v2_3_11, v2_3_20]

lemma v3_3_12 : F 3 3 ![1, 2] = 105 := by
  rw [st_3_12]; simp only [v2_3_00, v2_3_01, v2_3_02, v2_3_10, v2_3_20]

lemma v3_3_20 : F 3 3 ![2, 0] = 105 := by
  rw [st_3_20]; simp only [v2_3_01, v2_3_10, v2_3_11, v2_3_12, v2_3_21]

lemma v3_3_21 : F 3 3 ![2, 1] = 105 := by
  rw [st_3_21]; simp only [v2_3_00, v2_3_01, v2_3_02, v2_3_10, v2_3_20]

lemma v3_3_22 : F 3 3 ![2, 2] = 59 := by
  rw [st_3_22]; simp only [v2_3_01, v2_3_10, v2_3_22]

/-- The defect of the recurrence for the counts from a given state. -/
def D (m N : ℕ) (r : R) : ℤ := (F (m + 3) N r : ℤ) - ((6 : ℤ) * (F (m + 2) N r : ℤ) + (-7 : ℤ) * (F (m + 1) N r : ℤ) + (2 : ℤ) * (F (m + 0) N r : ℤ))

lemma D_succ (m N : ℕ) (r : R) : D (m + 1) N r = if rowOK N r ∧ hz r then ∑ s : R,
      (if adj r s then D m (newN N r) s else 0) else 0 := by
  unfold D
  rw [show m + 1 + 0 = (m + 0) + 1 by omega, show m + 1 + 1 = (m + 1) + 1 by omega, show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 3 = (m + 3) + 1 by omega]
  rw [F_succ (m + 0), F_succ (m + 1), F_succ (m + 2), F_succ (m + 3)]
  split_ifs with h
  · push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> push_cast <;> ring
  · simp

lemma d0_0_00 : D 0 0 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_0_00, v1_0_00, v2_0_00, v3_0_00]; norm_num

lemma d0_0_01 : D 0 0 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_0_01, v1_0_01, v2_0_01, v3_0_01]; norm_num

lemma d0_0_02 : D 0 0 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v0_0_02, v1_0_02, v2_0_02, v3_0_02]; norm_num

lemma d0_0_10 : D 0 0 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_0_10, v1_0_10, v2_0_10, v3_0_10]; norm_num

lemma d0_0_11 : D 0 0 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_0_11, v1_0_11, v2_0_11, v3_0_11]; norm_num

lemma d0_0_12 : D 0 0 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v0_0_12, v1_0_12, v2_0_12, v3_0_12]; norm_num

lemma d0_0_20 : D 0 0 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v0_0_20, v1_0_20, v2_0_20, v3_0_20]; norm_num

lemma d0_0_21 : D 0 0 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v0_0_21, v1_0_21, v2_0_21, v3_0_21]; norm_num

lemma d0_0_22 : D 0 0 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v0_0_22, v1_0_22, v2_0_22, v3_0_22]; norm_num

lemma d0_1_00 : D 0 1 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_1_00, v1_1_00, v2_1_00, v3_1_00]; norm_num

lemma d0_1_01 : D 0 1 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_1_01, v1_1_01, v2_1_01, v3_1_01]; norm_num

lemma d0_1_02 : D 0 1 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v0_1_02, v1_1_02, v2_1_02, v3_1_02]; norm_num

lemma d0_1_10 : D 0 1 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_1_10, v1_1_10, v2_1_10, v3_1_10]; norm_num

lemma d0_1_11 : D 0 1 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_1_11, v1_1_11, v2_1_11, v3_1_11]; norm_num

lemma d0_1_12 : D 0 1 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v0_1_12, v1_1_12, v2_1_12, v3_1_12]; norm_num

lemma d0_1_20 : D 0 1 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v0_1_20, v1_1_20, v2_1_20, v3_1_20]; norm_num

lemma d0_1_21 : D 0 1 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v0_1_21, v1_1_21, v2_1_21, v3_1_21]; norm_num

lemma d0_1_22 : D 0 1 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v0_1_22, v1_1_22, v2_1_22, v3_1_22]; norm_num

lemma d0_2_00 : D 0 2 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_2_00, v1_2_00, v2_2_00, v3_2_00]; norm_num

lemma d0_2_01 : D 0 2 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_2_01, v1_2_01, v2_2_01, v3_2_01]; norm_num

lemma d0_2_02 : D 0 2 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v0_2_02, v1_2_02, v2_2_02, v3_2_02]; norm_num

lemma d0_2_10 : D 0 2 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_2_10, v1_2_10, v2_2_10, v3_2_10]; norm_num

lemma d0_2_11 : D 0 2 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_2_11, v1_2_11, v2_2_11, v3_2_11]; norm_num

lemma d0_2_12 : D 0 2 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v0_2_12, v1_2_12, v2_2_12, v3_2_12]; norm_num

lemma d0_2_20 : D 0 2 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v0_2_20, v1_2_20, v2_2_20, v3_2_20]; norm_num

lemma d0_2_21 : D 0 2 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v0_2_21, v1_2_21, v2_2_21, v3_2_21]; norm_num

lemma d0_2_22 : D 0 2 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v0_2_22, v1_2_22, v2_2_22, v3_2_22]; norm_num

lemma d0_3_00 : D 0 3 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_3_00, v1_3_00, v2_3_00, v3_3_00]; norm_num

lemma d0_3_01 : D 0 3 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_3_01, v1_3_01, v2_3_01, v3_3_01]; norm_num

lemma d0_3_02 : D 0 3 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v0_3_02, v1_3_02, v2_3_02, v3_3_02]; norm_num

lemma d0_3_10 : D 0 3 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_3_10, v1_3_10, v2_3_10, v3_3_10]; norm_num

lemma d0_3_11 : D 0 3 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_3_11, v1_3_11, v2_3_11, v3_3_11]; norm_num

lemma d0_3_12 : D 0 3 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v0_3_12, v1_3_12, v2_3_12, v3_3_12]; norm_num

lemma d0_3_20 : D 0 3 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v0_3_20, v1_3_20, v2_3_20, v3_3_20]; norm_num

lemma d0_3_21 : D 0 3 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v0_3_21, v1_3_21, v2_3_21, v3_3_21]; norm_num

lemma d0_3_22 : D 0 3 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v0_3_22, v1_3_22, v2_3_22, v3_3_22]; norm_num

lemma eR (q : R) : q = ![q 0, q 1] := by ext j; fin_cases j <;> rfl

lemma Dz_0 (r : R) : D 0 0 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1
  fin_cases b0 <;> fin_cases b1
  exacts [d0_0_00, d0_0_01, d0_0_02, d0_0_10, d0_0_11, d0_0_12, d0_0_20, d0_0_21, d0_0_22]

lemma Dz_1 (r : R) : D 0 1 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1
  fin_cases b0 <;> fin_cases b1
  exacts [d0_1_00, d0_1_01, d0_1_02, d0_1_10, d0_1_11, d0_1_12, d0_1_20, d0_1_21, d0_1_22]

lemma Dz_2 (r : R) : D 0 2 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1
  fin_cases b0 <;> fin_cases b1
  exacts [d0_2_00, d0_2_01, d0_2_02, d0_2_10, d0_2_11, d0_2_12, d0_2_20, d0_2_21, d0_2_22]

lemma Dz_3 (r : R) : D 0 3 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1
  fin_cases b0 <;> fin_cases b1
  exacts [d0_3_00, d0_3_01, d0_3_02, d0_3_10, d0_3_11, d0_3_12, d0_3_20, d0_3_21, d0_3_22]

lemma D_zero (N : ℕ) (r : R) (hN : N ≤ 3) : D 0 N r = 0 := by
  interval_cases N
  exacts [Dz_0 r, Dz_1 r, Dz_2 r, Dz_3 r]

lemma rowsup_le (r : R) : rowsup r ≤ 3 := Finset.sup_le fun j _ => by have := (r j).isLt; omega

lemma newN_le (N : ℕ) (r : R) (hN : N ≤ 3) : newN N r ≤ 3 := max_le hN (rowsup_le r)

lemma D_all (m : ℕ) : ∀ N r, N ≤ 3 → D m N r = 0 := by
  induction m with
  | zero => exact fun N r hN => D_zero N r hN
  | succ m ih =>
    intro N r hN
    rw [D_succ]
    split_ifs
    · refine Finset.sum_eq_zero fun s _ => ?_
      split_ifs
      · exact ih _ _ (newN_le N r hN)
      · rfl
    · rfl

theorem a_rec (m : ℕ) : (a (m + 3) : ℤ) = (6 : ℤ) * (a (m + 2) : ℤ) + (-7 : ℤ) * (a (m + 1) : ℤ) + (2 : ℤ) * (a (m + 0) : ℤ) := by
  have h0 : (a (m + 0) : ℤ) = ∑ r : R, (F (m + 0) 0 r : ℤ) := by
    rw [show m + 0 = (m + 0) from rfl, a_eq]; push_cast; rfl
  have h1 : (a (m + 1) : ℤ) = ∑ r : R, (F (m + 1) 0 r : ℤ) := by
    rw [show m + 1 = (m + 1) from rfl, a_eq]; push_cast; rfl
  have h2 : (a (m + 2) : ℤ) = ∑ r : R, (F (m + 2) 0 r : ℤ) := by
    rw [show m + 2 = (m + 2) from rfl, a_eq]; push_cast; rfl
  have h3 : (a (m + 3) : ℤ) = ∑ r : R, (F (m + 3) 0 r : ℤ) := by
    rw [show m + 3 = (m + 3) from rfl, a_eq]; push_cast; rfl
  rw [h3, h2, h1, h0]
  have hf : ∀ r, (F (m + 3) 0 r : ℤ) = (6 : ℤ) * (F (m + 2) 0 r : ℤ) + (-7 : ℤ) * (F (m + 1) 0 r : ℤ) + (2 : ℤ) * (F (m + 0) 0 r : ℤ) := fun r => by
    have := D_all m 0 r (by norm_num); unfold D at this; linarith
  simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma a0 : a 0 = 2 := by
  rw [a_eq, sumL]; simp only [v0_0_00, v0_0_01, v0_0_02, v0_0_10, v0_0_11, v0_0_12, v0_0_20, v0_0_21, v0_0_22]

lemma a1 : a 1 = 7 := by
  rw [a_eq, sumL]; simp only [v1_0_00, v1_0_01, v1_0_02, v1_0_10, v1_0_11, v1_0_12, v1_0_20, v1_0_21, v1_0_22]

lemma a2 : a 2 = 30 := by
  rw [a_eq, sumL]; simp only [v2_0_00, v2_0_01, v2_0_02, v2_0_10, v2_0_11, v2_0_12, v2_0_20, v2_0_21, v2_0_22]

lemma a3 : a 3 = 135 := by
  rw [a_eq, sumL]; simp only [v3_0_00, v3_0_01, v3_0_02, v3_0_10, v3_0_11, v3_0_12, v3_0_20, v3_0_21, v3_0_22]

lemma hs : (√17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)

lemma zB (n : ℕ) : (2 : ℝ) ^ (-2 - (n : ℤ)) = (1 / 4) * (1 / 2) ^ n := by
  rw [show (-2 - (n : ℤ)) = -((n + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [one_div_pow, pow_add]; field_simp; norm_num

lemma dv (x : ℝ) : x / √17 = x * √17 / 17 := by
  have hp : 0 < √17 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_eq_div_iff (ne_of_gt hp) (by norm_num)]
  linear_combination (-x) * hs

noncomputable def S (n : ℕ) : ℝ := 1 / 2 +
  (2 ^ (-2 - (n : ℤ)) * ((5 - Real.sqrt 17) ^ n * (-11 + 3 * Real.sqrt 17) +
    (5 + Real.sqrt 17) ^ n * (11 + 3 * Real.sqrt 17))) / Real.sqrt 17

lemma S_rec (n : ℕ) : S (n + 3) = 6 * S (n + 2) + (-7) * S (n + 1) + 2 * S (n + 0) := by
  unfold S
  simp only [zB, dv]
  linear_combination (-3*((1 / 2 : ℝ) ^ n)*((5 - √17) ^ n)*(√17)^3/544 + 5*((1 / 2 : ℝ) ^ n)*((5 - √17) ^ n)*(√17)^2/136 - 33*((1 / 2 : ℝ) ^ n)*((5 - √17) ^ n)*(√17)/544 + 3*((1 / 2 : ℝ) ^ n)*((5 + √17) ^ n)*(√17)^3/544 + 5*((1 / 2 : ℝ) ^ n)*((5 + √17) ^ n)*(√17)^2/136 + 33*((1 / 2 : ℝ) ^ n)*((5 + √17) ^ n)*(√17)/544) * hs

lemma S1 : S 1 = 7 := by
  unfold S; simp only [zB, dv]; linear_combination (13/34) * hs

lemma S2 : S 2 = 30 := by
  unfold S; simp only [zB, dv]; linear_combination (3*(√17)^2/136 + 59/34) * hs

lemma S3 : S 3 = 135 := by
  unfold S; simp only [zB, dv]; linear_combination (7*(√17)^2/34 + 269/34) * hs

lemma binet (n : ℕ) (hn : 1 ≤ n) : (a n : ℝ) = S n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n
      · rw [S1]; exact_mod_cast a1
      · rw [S2]; exact_mod_cast a2
      · rw [S3]; exact_mod_cast a3
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have hr := congrArg (Int.cast : ℤ → ℝ) (a_rec (m + 1))
      push_cast at hr
      rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega,
        show m + 1 + 1 = m + 2 by omega, show m + 1 + 0 = m + 1 by omega] at hr
      have hS := S_rec (m + 1)
      rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega,
        show m + 1 + 1 = m + 2 by omega, show m + 1 + 0 = m + 1 by omega] at hS
      rw [hr, ih (m + 3) (by omega) (by omega), ih (m + 2) (by omega) (by omega),
        ih (m + 1) (by omega) (by omega), hS]

open PowerSeries in
theorem full :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      ((1 - X) * (1 - 5 * X + 2 * X ^ 2)) = X * (7 - 12 * X + 4 * X ^ 2) ∧
    ∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
      1 / 2 +
        (2 ^ (-2 - (n : ℤ)) * ((5 - Real.sqrt 17) ^ n * (-11 + 3 * Real.sqrt 17) +
          (5 + Real.sqrt 17) ^ n * (11 + 3 * Real.sqrt 17))) / Real.sqrt 17 := by
  refine ⟨?_, fun n hn => binet n hn⟩
  set b := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hb
  have hL : b * ((1 - X) * (1 - 5 * X + 2 * X ^ 2)) = b + C (-6 : ℚ) * (b * X ^ 1) +
      C (7 : ℚ) * (b * X ^ 2) + C (-2 : ℚ) * (b * X ^ 3) := by
    simp only [map_neg, map_ofNat]; ring
  have hR : (X * (7 - 12 * X + 4 * X ^ 2) : PowerSeries ℚ) =
      C (7 : ℚ) * X ^ 1 + C (-12 : ℚ) * X ^ 2 + C (4 : ℚ) * X ^ 3 := by
    simp only [map_neg, map_ofNat]; ring
  rw [hL, hR]
  ext c
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', hb, coeff_mk, coeff_C]
  rcases Nat.lt_or_ge c 4 with h | h
  · interval_cases c <;> simp [a1, a2, a3] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, c = m + 4 := ⟨c - 4, by omega⟩
    have hr := congrArg (Int.cast : ℤ → ℚ) (a_rec (m + 1))
    push_cast at hr
    rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega,
      show m + 1 + 1 = m + 2 by omega, show m + 1 + 0 = m + 1 by omega] at hr
    simp (disch := omega) only [if_pos, if_neg, show m + 4 - 1 = m + 3 by omega,
      show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
    linarith

end OMA.P_oeis_a210100

theorem OMA.solution : type_of% @OMA.S_oeis_a210100.main := OMA.P_oeis_a210100.full
