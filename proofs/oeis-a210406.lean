import OMAStatements.S_oeis_a210406
import Mathlib

/-!
# oeis-a210406: counting the arrays row by row

Values are introduced in row-major order exactly when every entry is at most the number of values
used before it (`nvo_iff`), and that number is carried from row to row. The other conditions
involve one row or two consecutive rows. So `F m N r`, the number of ways to complete a top row
`r` with `m` more rows when `N` values were used above, satisfies a linear recursion over the next
row. The defect of the recurrence vanishes for `m = 0` (computed for all states) and satisfies the
same recursion, so it vanishes identically. Summing over the top row gives the recurrence for `a`,
and the stated formulas follow.
-/

namespace OMA.P_oeis_a210406

open OMA.S_oeis_a210406

abbrev R := Fin 2 → Fin 4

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
def adj (r s : R) : Prop := ∀ j j' : Fin 2, j'.val = j.val + 1 → (({r j, r j', s j, s j'} : Finset (Fin 4)).card = 3 ∨ ({r j, r j', s j, s j'} : Finset (Fin 4)).card = 4)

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
    ∑ s : R, g s = ∑ y0 : Fin 4, ∑ y1 : Fin 4, g ![y0, y1] := by
  let e : Fin 4 × Fin 4 ≃ R :=
    ⟨fun q => ![q.1, q.2], fun f => (f 0, f 1), fun q => by simp,
      fun f => by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

lemma sumL {M : Type*} [AddCommMonoid M] (g : R → M) : ∑ s : R, g s = g ![0, 0] + g ![0, 1] + g ![0, 2] + g ![0, 3] + g ![1, 0] + g ![1, 1] + g ![1, 2] + g ![1, 3] + g ![2, 0] + g ![2, 1] + g ![2, 2] + g ![2, 3] + g ![3, 0] + g ![3, 1] + g ![3, 2] + g ![3, 3] := by
  rw [sumR]; simp only [Fin.sum_univ_four, add_assoc]

lemma ok_0_00 : rowOK 0 ![0, 0] ∧ hz ![0, 0] := by decide

lemma nN_0_00 : newN 0 ![0, 0] = 1 := by decide

lemma ok_0_01 : rowOK 0 ![0, 1] ∧ hz ![0, 1] := by decide

lemma nN_0_01 : newN 0 ![0, 1] = 2 := by decide

lemma ok_0_02 : ¬ (rowOK 0 ![0, 2] ∧ hz ![0, 2]) := by decide

lemma ok_0_03 : ¬ (rowOK 0 ![0, 3] ∧ hz ![0, 3]) := by decide

lemma ok_0_10 : ¬ (rowOK 0 ![1, 0] ∧ hz ![1, 0]) := by decide

lemma ok_0_11 : ¬ (rowOK 0 ![1, 1] ∧ hz ![1, 1]) := by decide

lemma ok_0_12 : ¬ (rowOK 0 ![1, 2] ∧ hz ![1, 2]) := by decide

lemma ok_0_13 : ¬ (rowOK 0 ![1, 3] ∧ hz ![1, 3]) := by decide

lemma ok_0_20 : ¬ (rowOK 0 ![2, 0] ∧ hz ![2, 0]) := by decide

lemma ok_0_21 : ¬ (rowOK 0 ![2, 1] ∧ hz ![2, 1]) := by decide

lemma ok_0_22 : ¬ (rowOK 0 ![2, 2] ∧ hz ![2, 2]) := by decide

lemma ok_0_23 : ¬ (rowOK 0 ![2, 3] ∧ hz ![2, 3]) := by decide

lemma ok_0_30 : ¬ (rowOK 0 ![3, 0] ∧ hz ![3, 0]) := by decide

lemma ok_0_31 : ¬ (rowOK 0 ![3, 1] ∧ hz ![3, 1]) := by decide

lemma ok_0_32 : ¬ (rowOK 0 ![3, 2] ∧ hz ![3, 2]) := by decide

lemma ok_0_33 : ¬ (rowOK 0 ![3, 3] ∧ hz ![3, 3]) := by decide

lemma ok_1_00 : rowOK 1 ![0, 0] ∧ hz ![0, 0] := by decide

lemma nN_1_00 : newN 1 ![0, 0] = 1 := by decide

lemma ok_1_01 : rowOK 1 ![0, 1] ∧ hz ![0, 1] := by decide

lemma nN_1_01 : newN 1 ![0, 1] = 2 := by decide

lemma ok_1_02 : ¬ (rowOK 1 ![0, 2] ∧ hz ![0, 2]) := by decide

lemma ok_1_03 : ¬ (rowOK 1 ![0, 3] ∧ hz ![0, 3]) := by decide

lemma ok_1_10 : rowOK 1 ![1, 0] ∧ hz ![1, 0] := by decide

lemma nN_1_10 : newN 1 ![1, 0] = 2 := by decide

lemma ok_1_11 : rowOK 1 ![1, 1] ∧ hz ![1, 1] := by decide

lemma nN_1_11 : newN 1 ![1, 1] = 2 := by decide

lemma ok_1_12 : rowOK 1 ![1, 2] ∧ hz ![1, 2] := by decide

lemma nN_1_12 : newN 1 ![1, 2] = 3 := by decide

lemma ok_1_13 : ¬ (rowOK 1 ![1, 3] ∧ hz ![1, 3]) := by decide

lemma ok_1_20 : ¬ (rowOK 1 ![2, 0] ∧ hz ![2, 0]) := by decide

lemma ok_1_21 : ¬ (rowOK 1 ![2, 1] ∧ hz ![2, 1]) := by decide

lemma ok_1_22 : ¬ (rowOK 1 ![2, 2] ∧ hz ![2, 2]) := by decide

lemma ok_1_23 : ¬ (rowOK 1 ![2, 3] ∧ hz ![2, 3]) := by decide

lemma ok_1_30 : ¬ (rowOK 1 ![3, 0] ∧ hz ![3, 0]) := by decide

lemma ok_1_31 : ¬ (rowOK 1 ![3, 1] ∧ hz ![3, 1]) := by decide

lemma ok_1_32 : ¬ (rowOK 1 ![3, 2] ∧ hz ![3, 2]) := by decide

lemma ok_1_33 : ¬ (rowOK 1 ![3, 3] ∧ hz ![3, 3]) := by decide

lemma ok_2_00 : rowOK 2 ![0, 0] ∧ hz ![0, 0] := by decide

lemma nN_2_00 : newN 2 ![0, 0] = 2 := by decide

lemma ok_2_01 : rowOK 2 ![0, 1] ∧ hz ![0, 1] := by decide

lemma nN_2_01 : newN 2 ![0, 1] = 2 := by decide

lemma ok_2_02 : rowOK 2 ![0, 2] ∧ hz ![0, 2] := by decide

lemma nN_2_02 : newN 2 ![0, 2] = 3 := by decide

lemma ok_2_03 : ¬ (rowOK 2 ![0, 3] ∧ hz ![0, 3]) := by decide

lemma ok_2_10 : rowOK 2 ![1, 0] ∧ hz ![1, 0] := by decide

lemma nN_2_10 : newN 2 ![1, 0] = 2 := by decide

lemma ok_2_11 : rowOK 2 ![1, 1] ∧ hz ![1, 1] := by decide

lemma nN_2_11 : newN 2 ![1, 1] = 2 := by decide

lemma ok_2_12 : rowOK 2 ![1, 2] ∧ hz ![1, 2] := by decide

lemma nN_2_12 : newN 2 ![1, 2] = 3 := by decide

lemma ok_2_13 : ¬ (rowOK 2 ![1, 3] ∧ hz ![1, 3]) := by decide

lemma ok_2_20 : rowOK 2 ![2, 0] ∧ hz ![2, 0] := by decide

lemma nN_2_20 : newN 2 ![2, 0] = 3 := by decide

lemma ok_2_21 : rowOK 2 ![2, 1] ∧ hz ![2, 1] := by decide

lemma nN_2_21 : newN 2 ![2, 1] = 3 := by decide

lemma ok_2_22 : rowOK 2 ![2, 2] ∧ hz ![2, 2] := by decide

lemma nN_2_22 : newN 2 ![2, 2] = 3 := by decide

lemma ok_2_23 : rowOK 2 ![2, 3] ∧ hz ![2, 3] := by decide

lemma nN_2_23 : newN 2 ![2, 3] = 4 := by decide

lemma ok_2_30 : ¬ (rowOK 2 ![3, 0] ∧ hz ![3, 0]) := by decide

lemma ok_2_31 : ¬ (rowOK 2 ![3, 1] ∧ hz ![3, 1]) := by decide

lemma ok_2_32 : ¬ (rowOK 2 ![3, 2] ∧ hz ![3, 2]) := by decide

lemma ok_2_33 : ¬ (rowOK 2 ![3, 3] ∧ hz ![3, 3]) := by decide

lemma ok_3_00 : rowOK 3 ![0, 0] ∧ hz ![0, 0] := by decide

lemma nN_3_00 : newN 3 ![0, 0] = 3 := by decide

lemma ok_3_01 : rowOK 3 ![0, 1] ∧ hz ![0, 1] := by decide

lemma nN_3_01 : newN 3 ![0, 1] = 3 := by decide

lemma ok_3_02 : rowOK 3 ![0, 2] ∧ hz ![0, 2] := by decide

lemma nN_3_02 : newN 3 ![0, 2] = 3 := by decide

lemma ok_3_03 : rowOK 3 ![0, 3] ∧ hz ![0, 3] := by decide

lemma nN_3_03 : newN 3 ![0, 3] = 4 := by decide

lemma ok_3_10 : rowOK 3 ![1, 0] ∧ hz ![1, 0] := by decide

lemma nN_3_10 : newN 3 ![1, 0] = 3 := by decide

lemma ok_3_11 : rowOK 3 ![1, 1] ∧ hz ![1, 1] := by decide

lemma nN_3_11 : newN 3 ![1, 1] = 3 := by decide

lemma ok_3_12 : rowOK 3 ![1, 2] ∧ hz ![1, 2] := by decide

lemma nN_3_12 : newN 3 ![1, 2] = 3 := by decide

lemma ok_3_13 : rowOK 3 ![1, 3] ∧ hz ![1, 3] := by decide

lemma nN_3_13 : newN 3 ![1, 3] = 4 := by decide

lemma ok_3_20 : rowOK 3 ![2, 0] ∧ hz ![2, 0] := by decide

lemma nN_3_20 : newN 3 ![2, 0] = 3 := by decide

lemma ok_3_21 : rowOK 3 ![2, 1] ∧ hz ![2, 1] := by decide

lemma nN_3_21 : newN 3 ![2, 1] = 3 := by decide

lemma ok_3_22 : rowOK 3 ![2, 2] ∧ hz ![2, 2] := by decide

lemma nN_3_22 : newN 3 ![2, 2] = 3 := by decide

lemma ok_3_23 : rowOK 3 ![2, 3] ∧ hz ![2, 3] := by decide

lemma nN_3_23 : newN 3 ![2, 3] = 4 := by decide

lemma ok_3_30 : rowOK 3 ![3, 0] ∧ hz ![3, 0] := by decide

lemma nN_3_30 : newN 3 ![3, 0] = 4 := by decide

lemma ok_3_31 : rowOK 3 ![3, 1] ∧ hz ![3, 1] := by decide

lemma nN_3_31 : newN 3 ![3, 1] = 4 := by decide

lemma ok_3_32 : rowOK 3 ![3, 2] ∧ hz ![3, 2] := by decide

lemma nN_3_32 : newN 3 ![3, 2] = 4 := by decide

lemma ok_3_33 : rowOK 3 ![3, 3] ∧ hz ![3, 3] := by decide

lemma nN_3_33 : newN 3 ![3, 3] = 4 := by decide

lemma ok_4_00 : rowOK 4 ![0, 0] ∧ hz ![0, 0] := by decide

lemma nN_4_00 : newN 4 ![0, 0] = 4 := by decide

lemma ok_4_01 : rowOK 4 ![0, 1] ∧ hz ![0, 1] := by decide

lemma nN_4_01 : newN 4 ![0, 1] = 4 := by decide

lemma ok_4_02 : rowOK 4 ![0, 2] ∧ hz ![0, 2] := by decide

lemma nN_4_02 : newN 4 ![0, 2] = 4 := by decide

lemma ok_4_03 : rowOK 4 ![0, 3] ∧ hz ![0, 3] := by decide

lemma nN_4_03 : newN 4 ![0, 3] = 4 := by decide

lemma ok_4_10 : rowOK 4 ![1, 0] ∧ hz ![1, 0] := by decide

lemma nN_4_10 : newN 4 ![1, 0] = 4 := by decide

lemma ok_4_11 : rowOK 4 ![1, 1] ∧ hz ![1, 1] := by decide

lemma nN_4_11 : newN 4 ![1, 1] = 4 := by decide

lemma ok_4_12 : rowOK 4 ![1, 2] ∧ hz ![1, 2] := by decide

lemma nN_4_12 : newN 4 ![1, 2] = 4 := by decide

lemma ok_4_13 : rowOK 4 ![1, 3] ∧ hz ![1, 3] := by decide

lemma nN_4_13 : newN 4 ![1, 3] = 4 := by decide

lemma ok_4_20 : rowOK 4 ![2, 0] ∧ hz ![2, 0] := by decide

lemma nN_4_20 : newN 4 ![2, 0] = 4 := by decide

lemma ok_4_21 : rowOK 4 ![2, 1] ∧ hz ![2, 1] := by decide

lemma nN_4_21 : newN 4 ![2, 1] = 4 := by decide

lemma ok_4_22 : rowOK 4 ![2, 2] ∧ hz ![2, 2] := by decide

lemma nN_4_22 : newN 4 ![2, 2] = 4 := by decide

lemma ok_4_23 : rowOK 4 ![2, 3] ∧ hz ![2, 3] := by decide

lemma nN_4_23 : newN 4 ![2, 3] = 4 := by decide

lemma ok_4_30 : rowOK 4 ![3, 0] ∧ hz ![3, 0] := by decide

lemma nN_4_30 : newN 4 ![3, 0] = 4 := by decide

lemma ok_4_31 : rowOK 4 ![3, 1] ∧ hz ![3, 1] := by decide

lemma nN_4_31 : newN 4 ![3, 1] = 4 := by decide

lemma ok_4_32 : rowOK 4 ![3, 2] ∧ hz ![3, 2] := by decide

lemma nN_4_32 : newN 4 ![3, 2] = 4 := by decide

lemma ok_4_33 : rowOK 4 ![3, 3] ∧ hz ![3, 3] := by decide

lemma nN_4_33 : newN 4 ![3, 3] = 4 := by decide

lemma aj_00_00 : ¬ adj ![0, 0] ![0, 0] := by decide

lemma aj_00_01 : ¬ adj ![0, 0] ![0, 1] := by decide

lemma aj_00_02 : ¬ adj ![0, 0] ![0, 2] := by decide

lemma aj_00_03 : ¬ adj ![0, 0] ![0, 3] := by decide

lemma aj_00_10 : ¬ adj ![0, 0] ![1, 0] := by decide

lemma aj_00_11 : ¬ adj ![0, 0] ![1, 1] := by decide

lemma aj_00_12 : adj ![0, 0] ![1, 2] := by decide

lemma aj_00_13 : adj ![0, 0] ![1, 3] := by decide

lemma aj_00_20 : ¬ adj ![0, 0] ![2, 0] := by decide

lemma aj_00_21 : adj ![0, 0] ![2, 1] := by decide

lemma aj_00_22 : ¬ adj ![0, 0] ![2, 2] := by decide

lemma aj_00_23 : adj ![0, 0] ![2, 3] := by decide

lemma aj_00_30 : ¬ adj ![0, 0] ![3, 0] := by decide

lemma aj_00_31 : adj ![0, 0] ![3, 1] := by decide

lemma aj_00_32 : adj ![0, 0] ![3, 2] := by decide

lemma aj_00_33 : ¬ adj ![0, 0] ![3, 3] := by decide

lemma aj_01_00 : ¬ adj ![0, 1] ![0, 0] := by decide

lemma aj_01_01 : ¬ adj ![0, 1] ![0, 1] := by decide

lemma aj_01_02 : adj ![0, 1] ![0, 2] := by decide

lemma aj_01_03 : adj ![0, 1] ![0, 3] := by decide

lemma aj_01_10 : ¬ adj ![0, 1] ![1, 0] := by decide

lemma aj_01_11 : ¬ adj ![0, 1] ![1, 1] := by decide

lemma aj_01_12 : adj ![0, 1] ![1, 2] := by decide

lemma aj_01_13 : adj ![0, 1] ![1, 3] := by decide

lemma aj_01_20 : adj ![0, 1] ![2, 0] := by decide

lemma aj_01_21 : adj ![0, 1] ![2, 1] := by decide

lemma aj_01_22 : adj ![0, 1] ![2, 2] := by decide

lemma aj_01_23 : adj ![0, 1] ![2, 3] := by decide

lemma aj_01_30 : adj ![0, 1] ![3, 0] := by decide

lemma aj_01_31 : adj ![0, 1] ![3, 1] := by decide

lemma aj_01_32 : adj ![0, 1] ![3, 2] := by decide

lemma aj_01_33 : adj ![0, 1] ![3, 3] := by decide

lemma aj_02_00 : ¬ adj ![0, 2] ![0, 0] := by decide

lemma aj_02_01 : adj ![0, 2] ![0, 1] := by decide

lemma aj_02_02 : ¬ adj ![0, 2] ![0, 2] := by decide

lemma aj_02_03 : adj ![0, 2] ![0, 3] := by decide

lemma aj_02_10 : adj ![0, 2] ![1, 0] := by decide

lemma aj_02_11 : adj ![0, 2] ![1, 1] := by decide

lemma aj_02_12 : adj ![0, 2] ![1, 2] := by decide

lemma aj_02_13 : adj ![0, 2] ![1, 3] := by decide

lemma aj_02_20 : ¬ adj ![0, 2] ![2, 0] := by decide

lemma aj_02_21 : adj ![0, 2] ![2, 1] := by decide

lemma aj_02_22 : ¬ adj ![0, 2] ![2, 2] := by decide

lemma aj_02_23 : adj ![0, 2] ![2, 3] := by decide

lemma aj_02_30 : adj ![0, 2] ![3, 0] := by decide

lemma aj_02_31 : adj ![0, 2] ![3, 1] := by decide

lemma aj_02_32 : adj ![0, 2] ![3, 2] := by decide

lemma aj_02_33 : adj ![0, 2] ![3, 3] := by decide

lemma aj_03_00 : ¬ adj ![0, 3] ![0, 0] := by decide

lemma aj_03_01 : adj ![0, 3] ![0, 1] := by decide

lemma aj_03_02 : adj ![0, 3] ![0, 2] := by decide

lemma aj_03_03 : ¬ adj ![0, 3] ![0, 3] := by decide

lemma aj_03_10 : adj ![0, 3] ![1, 0] := by decide

lemma aj_03_11 : adj ![0, 3] ![1, 1] := by decide

lemma aj_03_12 : adj ![0, 3] ![1, 2] := by decide

lemma aj_03_13 : adj ![0, 3] ![1, 3] := by decide

lemma aj_03_20 : adj ![0, 3] ![2, 0] := by decide

lemma aj_03_21 : adj ![0, 3] ![2, 1] := by decide

lemma aj_03_22 : adj ![0, 3] ![2, 2] := by decide

lemma aj_03_23 : adj ![0, 3] ![2, 3] := by decide

lemma aj_03_30 : ¬ adj ![0, 3] ![3, 0] := by decide

lemma aj_03_31 : adj ![0, 3] ![3, 1] := by decide

lemma aj_03_32 : adj ![0, 3] ![3, 2] := by decide

lemma aj_03_33 : ¬ adj ![0, 3] ![3, 3] := by decide

lemma aj_10_00 : ¬ adj ![1, 0] ![0, 0] := by decide

lemma aj_10_01 : ¬ adj ![1, 0] ![0, 1] := by decide

lemma aj_10_02 : adj ![1, 0] ![0, 2] := by decide

lemma aj_10_03 : adj ![1, 0] ![0, 3] := by decide

lemma aj_10_10 : ¬ adj ![1, 0] ![1, 0] := by decide

lemma aj_10_11 : ¬ adj ![1, 0] ![1, 1] := by decide

lemma aj_10_12 : adj ![1, 0] ![1, 2] := by decide

lemma aj_10_13 : adj ![1, 0] ![1, 3] := by decide

lemma aj_10_20 : adj ![1, 0] ![2, 0] := by decide

lemma aj_10_21 : adj ![1, 0] ![2, 1] := by decide

lemma aj_10_22 : adj ![1, 0] ![2, 2] := by decide

lemma aj_10_23 : adj ![1, 0] ![2, 3] := by decide

lemma aj_10_30 : adj ![1, 0] ![3, 0] := by decide

lemma aj_10_31 : adj ![1, 0] ![3, 1] := by decide

lemma aj_10_32 : adj ![1, 0] ![3, 2] := by decide

lemma aj_10_33 : adj ![1, 0] ![3, 3] := by decide

lemma aj_11_00 : ¬ adj ![1, 1] ![0, 0] := by decide

lemma aj_11_01 : ¬ adj ![1, 1] ![0, 1] := by decide

lemma aj_11_02 : adj ![1, 1] ![0, 2] := by decide

lemma aj_11_03 : adj ![1, 1] ![0, 3] := by decide

lemma aj_11_10 : ¬ adj ![1, 1] ![1, 0] := by decide

lemma aj_11_11 : ¬ adj ![1, 1] ![1, 1] := by decide

lemma aj_11_12 : ¬ adj ![1, 1] ![1, 2] := by decide

lemma aj_11_13 : ¬ adj ![1, 1] ![1, 3] := by decide

lemma aj_11_20 : adj ![1, 1] ![2, 0] := by decide

lemma aj_11_21 : ¬ adj ![1, 1] ![2, 1] := by decide

lemma aj_11_22 : ¬ adj ![1, 1] ![2, 2] := by decide

lemma aj_11_23 : adj ![1, 1] ![2, 3] := by decide

lemma aj_11_30 : adj ![1, 1] ![3, 0] := by decide

lemma aj_11_31 : ¬ adj ![1, 1] ![3, 1] := by decide

lemma aj_11_32 : adj ![1, 1] ![3, 2] := by decide

lemma aj_11_33 : ¬ adj ![1, 1] ![3, 3] := by decide

lemma aj_12_00 : adj ![1, 2] ![0, 0] := by decide

lemma aj_12_01 : adj ![1, 2] ![0, 1] := by decide

lemma aj_12_02 : adj ![1, 2] ![0, 2] := by decide

lemma aj_12_03 : adj ![1, 2] ![0, 3] := by decide

lemma aj_12_10 : adj ![1, 2] ![1, 0] := by decide

lemma aj_12_11 : ¬ adj ![1, 2] ![1, 1] := by decide

lemma aj_12_12 : ¬ adj ![1, 2] ![1, 2] := by decide

lemma aj_12_13 : adj ![1, 2] ![1, 3] := by decide

lemma aj_12_20 : adj ![1, 2] ![2, 0] := by decide

lemma aj_12_21 : ¬ adj ![1, 2] ![2, 1] := by decide

lemma aj_12_22 : ¬ adj ![1, 2] ![2, 2] := by decide

lemma aj_12_23 : adj ![1, 2] ![2, 3] := by decide

lemma aj_12_30 : adj ![1, 2] ![3, 0] := by decide

lemma aj_12_31 : adj ![1, 2] ![3, 1] := by decide

lemma aj_12_32 : adj ![1, 2] ![3, 2] := by decide

lemma aj_12_33 : adj ![1, 2] ![3, 3] := by decide

lemma aj_13_00 : adj ![1, 3] ![0, 0] := by decide

lemma aj_13_01 : adj ![1, 3] ![0, 1] := by decide

lemma aj_13_02 : adj ![1, 3] ![0, 2] := by decide

lemma aj_13_03 : adj ![1, 3] ![0, 3] := by decide

lemma aj_13_10 : adj ![1, 3] ![1, 0] := by decide

lemma aj_13_11 : ¬ adj ![1, 3] ![1, 1] := by decide

lemma aj_13_12 : adj ![1, 3] ![1, 2] := by decide

lemma aj_13_13 : ¬ adj ![1, 3] ![1, 3] := by decide

lemma aj_13_20 : adj ![1, 3] ![2, 0] := by decide

lemma aj_13_21 : adj ![1, 3] ![2, 1] := by decide

lemma aj_13_22 : adj ![1, 3] ![2, 2] := by decide

lemma aj_13_23 : adj ![1, 3] ![2, 3] := by decide

lemma aj_13_30 : adj ![1, 3] ![3, 0] := by decide

lemma aj_13_31 : ¬ adj ![1, 3] ![3, 1] := by decide

lemma aj_13_32 : adj ![1, 3] ![3, 2] := by decide

lemma aj_13_33 : ¬ adj ![1, 3] ![3, 3] := by decide

lemma aj_20_00 : ¬ adj ![2, 0] ![0, 0] := by decide

lemma aj_20_01 : adj ![2, 0] ![0, 1] := by decide

lemma aj_20_02 : ¬ adj ![2, 0] ![0, 2] := by decide

lemma aj_20_03 : adj ![2, 0] ![0, 3] := by decide

lemma aj_20_10 : adj ![2, 0] ![1, 0] := by decide

lemma aj_20_11 : adj ![2, 0] ![1, 1] := by decide

lemma aj_20_12 : adj ![2, 0] ![1, 2] := by decide

lemma aj_20_13 : adj ![2, 0] ![1, 3] := by decide

lemma aj_20_20 : ¬ adj ![2, 0] ![2, 0] := by decide

lemma aj_20_21 : adj ![2, 0] ![2, 1] := by decide

lemma aj_20_22 : ¬ adj ![2, 0] ![2, 2] := by decide

lemma aj_20_23 : adj ![2, 0] ![2, 3] := by decide

lemma aj_20_30 : adj ![2, 0] ![3, 0] := by decide

lemma aj_20_31 : adj ![2, 0] ![3, 1] := by decide

lemma aj_20_32 : adj ![2, 0] ![3, 2] := by decide

lemma aj_20_33 : adj ![2, 0] ![3, 3] := by decide

lemma aj_21_00 : adj ![2, 1] ![0, 0] := by decide

lemma aj_21_01 : adj ![2, 1] ![0, 1] := by decide

lemma aj_21_02 : adj ![2, 1] ![0, 2] := by decide

lemma aj_21_03 : adj ![2, 1] ![0, 3] := by decide

lemma aj_21_10 : adj ![2, 1] ![1, 0] := by decide

lemma aj_21_11 : ¬ adj ![2, 1] ![1, 1] := by decide

lemma aj_21_12 : ¬ adj ![2, 1] ![1, 2] := by decide

lemma aj_21_13 : adj ![2, 1] ![1, 3] := by decide

lemma aj_21_20 : adj ![2, 1] ![2, 0] := by decide

lemma aj_21_21 : ¬ adj ![2, 1] ![2, 1] := by decide

lemma aj_21_22 : ¬ adj ![2, 1] ![2, 2] := by decide

lemma aj_21_23 : adj ![2, 1] ![2, 3] := by decide

lemma aj_21_30 : adj ![2, 1] ![3, 0] := by decide

lemma aj_21_31 : adj ![2, 1] ![3, 1] := by decide

lemma aj_21_32 : adj ![2, 1] ![3, 2] := by decide

lemma aj_21_33 : adj ![2, 1] ![3, 3] := by decide

lemma aj_22_00 : ¬ adj ![2, 2] ![0, 0] := by decide

lemma aj_22_01 : adj ![2, 2] ![0, 1] := by decide

lemma aj_22_02 : ¬ adj ![2, 2] ![0, 2] := by decide

lemma aj_22_03 : adj ![2, 2] ![0, 3] := by decide

lemma aj_22_10 : adj ![2, 2] ![1, 0] := by decide

lemma aj_22_11 : ¬ adj ![2, 2] ![1, 1] := by decide

lemma aj_22_12 : ¬ adj ![2, 2] ![1, 2] := by decide

lemma aj_22_13 : adj ![2, 2] ![1, 3] := by decide

lemma aj_22_20 : ¬ adj ![2, 2] ![2, 0] := by decide

lemma aj_22_21 : ¬ adj ![2, 2] ![2, 1] := by decide

lemma aj_22_22 : ¬ adj ![2, 2] ![2, 2] := by decide

lemma aj_22_23 : ¬ adj ![2, 2] ![2, 3] := by decide

lemma aj_22_30 : adj ![2, 2] ![3, 0] := by decide

lemma aj_22_31 : adj ![2, 2] ![3, 1] := by decide

lemma aj_22_32 : ¬ adj ![2, 2] ![3, 2] := by decide

lemma aj_22_33 : ¬ adj ![2, 2] ![3, 3] := by decide

lemma aj_23_00 : adj ![2, 3] ![0, 0] := by decide

lemma aj_23_01 : adj ![2, 3] ![0, 1] := by decide

lemma aj_23_02 : adj ![2, 3] ![0, 2] := by decide

lemma aj_23_03 : adj ![2, 3] ![0, 3] := by decide

lemma aj_23_10 : adj ![2, 3] ![1, 0] := by decide

lemma aj_23_11 : adj ![2, 3] ![1, 1] := by decide

lemma aj_23_12 : adj ![2, 3] ![1, 2] := by decide

lemma aj_23_13 : adj ![2, 3] ![1, 3] := by decide

lemma aj_23_20 : adj ![2, 3] ![2, 0] := by decide

lemma aj_23_21 : adj ![2, 3] ![2, 1] := by decide

lemma aj_23_22 : ¬ adj ![2, 3] ![2, 2] := by decide

lemma aj_23_23 : ¬ adj ![2, 3] ![2, 3] := by decide

lemma aj_23_30 : adj ![2, 3] ![3, 0] := by decide

lemma aj_23_31 : adj ![2, 3] ![3, 1] := by decide

lemma aj_23_32 : ¬ adj ![2, 3] ![3, 2] := by decide

lemma aj_23_33 : ¬ adj ![2, 3] ![3, 3] := by decide

lemma aj_30_00 : ¬ adj ![3, 0] ![0, 0] := by decide

lemma aj_30_01 : adj ![3, 0] ![0, 1] := by decide

lemma aj_30_02 : adj ![3, 0] ![0, 2] := by decide

lemma aj_30_03 : ¬ adj ![3, 0] ![0, 3] := by decide

lemma aj_30_10 : adj ![3, 0] ![1, 0] := by decide

lemma aj_30_11 : adj ![3, 0] ![1, 1] := by decide

lemma aj_30_12 : adj ![3, 0] ![1, 2] := by decide

lemma aj_30_13 : adj ![3, 0] ![1, 3] := by decide

lemma aj_30_20 : adj ![3, 0] ![2, 0] := by decide

lemma aj_30_21 : adj ![3, 0] ![2, 1] := by decide

lemma aj_30_22 : adj ![3, 0] ![2, 2] := by decide

lemma aj_30_23 : adj ![3, 0] ![2, 3] := by decide

lemma aj_30_30 : ¬ adj ![3, 0] ![3, 0] := by decide

lemma aj_30_31 : adj ![3, 0] ![3, 1] := by decide

lemma aj_30_32 : adj ![3, 0] ![3, 2] := by decide

lemma aj_30_33 : ¬ adj ![3, 0] ![3, 3] := by decide

lemma aj_31_00 : adj ![3, 1] ![0, 0] := by decide

lemma aj_31_01 : adj ![3, 1] ![0, 1] := by decide

lemma aj_31_02 : adj ![3, 1] ![0, 2] := by decide

lemma aj_31_03 : adj ![3, 1] ![0, 3] := by decide

lemma aj_31_10 : adj ![3, 1] ![1, 0] := by decide

lemma aj_31_11 : ¬ adj ![3, 1] ![1, 1] := by decide

lemma aj_31_12 : adj ![3, 1] ![1, 2] := by decide

lemma aj_31_13 : ¬ adj ![3, 1] ![1, 3] := by decide

lemma aj_31_20 : adj ![3, 1] ![2, 0] := by decide

lemma aj_31_21 : adj ![3, 1] ![2, 1] := by decide

lemma aj_31_22 : adj ![3, 1] ![2, 2] := by decide

lemma aj_31_23 : adj ![3, 1] ![2, 3] := by decide

lemma aj_31_30 : adj ![3, 1] ![3, 0] := by decide

lemma aj_31_31 : ¬ adj ![3, 1] ![3, 1] := by decide

lemma aj_31_32 : adj ![3, 1] ![3, 2] := by decide

lemma aj_31_33 : ¬ adj ![3, 1] ![3, 3] := by decide

lemma aj_32_00 : adj ![3, 2] ![0, 0] := by decide

lemma aj_32_01 : adj ![3, 2] ![0, 1] := by decide

lemma aj_32_02 : adj ![3, 2] ![0, 2] := by decide

lemma aj_32_03 : adj ![3, 2] ![0, 3] := by decide

lemma aj_32_10 : adj ![3, 2] ![1, 0] := by decide

lemma aj_32_11 : adj ![3, 2] ![1, 1] := by decide

lemma aj_32_12 : adj ![3, 2] ![1, 2] := by decide

lemma aj_32_13 : adj ![3, 2] ![1, 3] := by decide

lemma aj_32_20 : adj ![3, 2] ![2, 0] := by decide

lemma aj_32_21 : adj ![3, 2] ![2, 1] := by decide

lemma aj_32_22 : ¬ adj ![3, 2] ![2, 2] := by decide

lemma aj_32_23 : ¬ adj ![3, 2] ![2, 3] := by decide

lemma aj_32_30 : adj ![3, 2] ![3, 0] := by decide

lemma aj_32_31 : adj ![3, 2] ![3, 1] := by decide

lemma aj_32_32 : ¬ adj ![3, 2] ![3, 2] := by decide

lemma aj_32_33 : ¬ adj ![3, 2] ![3, 3] := by decide

lemma aj_33_00 : ¬ adj ![3, 3] ![0, 0] := by decide

lemma aj_33_01 : adj ![3, 3] ![0, 1] := by decide

lemma aj_33_02 : adj ![3, 3] ![0, 2] := by decide

lemma aj_33_03 : ¬ adj ![3, 3] ![0, 3] := by decide

lemma aj_33_10 : adj ![3, 3] ![1, 0] := by decide

lemma aj_33_11 : ¬ adj ![3, 3] ![1, 1] := by decide

lemma aj_33_12 : adj ![3, 3] ![1, 2] := by decide

lemma aj_33_13 : ¬ adj ![3, 3] ![1, 3] := by decide

lemma aj_33_20 : adj ![3, 3] ![2, 0] := by decide

lemma aj_33_21 : adj ![3, 3] ![2, 1] := by decide

lemma aj_33_22 : ¬ adj ![3, 3] ![2, 2] := by decide

lemma aj_33_23 : ¬ adj ![3, 3] ![2, 3] := by decide

lemma aj_33_30 : ¬ adj ![3, 3] ![3, 0] := by decide

lemma aj_33_31 : ¬ adj ![3, 3] ![3, 1] := by decide

lemma aj_33_32 : ¬ adj ![3, 3] ![3, 2] := by decide

lemma aj_33_33 : ¬ adj ![3, 3] ![3, 3] := by decide

lemma st_0_00 (m : ℕ) : F (m + 1) 0 ![0, 0] = F m 1 ![1, 2] + F m 1 ![1, 3] + F m 1 ![2, 1] + F m 1 ![2, 3] + F m 1 ![3, 1] + F m 1 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_0_00, nN_0_00, aj_00_00, aj_00_01, aj_00_02, aj_00_03, aj_00_10, aj_00_11, aj_00_12, aj_00_13, aj_00_20, aj_00_21, aj_00_22, aj_00_23, aj_00_30, aj_00_31, aj_00_32, aj_00_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_0_01 (m : ℕ) : F (m + 1) 0 ![0, 1] = F m 2 ![0, 2] + F m 2 ![0, 3] + F m 2 ![1, 2] + F m 2 ![1, 3] + F m 2 ![2, 0] + F m 2 ![2, 1] + F m 2 ![2, 2] + F m 2 ![2, 3] + F m 2 ![3, 0] + F m 2 ![3, 1] + F m 2 ![3, 2] + F m 2 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_0_01, nN_0_01, aj_01_00, aj_01_01, aj_01_02, aj_01_03, aj_01_10, aj_01_11, aj_01_12, aj_01_13, aj_01_20, aj_01_21, aj_01_22, aj_01_23, aj_01_30, aj_01_31, aj_01_32, aj_01_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_0_02 (m : ℕ) : F (m + 1) 0 ![0, 2] = 0 := by
  rw [F_succ, if_neg ok_0_02]

lemma st_0_03 (m : ℕ) : F (m + 1) 0 ![0, 3] = 0 := by
  rw [F_succ, if_neg ok_0_03]

lemma st_0_10 (m : ℕ) : F (m + 1) 0 ![1, 0] = 0 := by
  rw [F_succ, if_neg ok_0_10]

lemma st_0_11 (m : ℕ) : F (m + 1) 0 ![1, 1] = 0 := by
  rw [F_succ, if_neg ok_0_11]

lemma st_0_12 (m : ℕ) : F (m + 1) 0 ![1, 2] = 0 := by
  rw [F_succ, if_neg ok_0_12]

lemma st_0_13 (m : ℕ) : F (m + 1) 0 ![1, 3] = 0 := by
  rw [F_succ, if_neg ok_0_13]

lemma st_0_20 (m : ℕ) : F (m + 1) 0 ![2, 0] = 0 := by
  rw [F_succ, if_neg ok_0_20]

lemma st_0_21 (m : ℕ) : F (m + 1) 0 ![2, 1] = 0 := by
  rw [F_succ, if_neg ok_0_21]

lemma st_0_22 (m : ℕ) : F (m + 1) 0 ![2, 2] = 0 := by
  rw [F_succ, if_neg ok_0_22]

lemma st_0_23 (m : ℕ) : F (m + 1) 0 ![2, 3] = 0 := by
  rw [F_succ, if_neg ok_0_23]

lemma st_0_30 (m : ℕ) : F (m + 1) 0 ![3, 0] = 0 := by
  rw [F_succ, if_neg ok_0_30]

lemma st_0_31 (m : ℕ) : F (m + 1) 0 ![3, 1] = 0 := by
  rw [F_succ, if_neg ok_0_31]

lemma st_0_32 (m : ℕ) : F (m + 1) 0 ![3, 2] = 0 := by
  rw [F_succ, if_neg ok_0_32]

lemma st_0_33 (m : ℕ) : F (m + 1) 0 ![3, 3] = 0 := by
  rw [F_succ, if_neg ok_0_33]

lemma st_1_00 (m : ℕ) : F (m + 1) 1 ![0, 0] = F m 1 ![1, 2] + F m 1 ![1, 3] + F m 1 ![2, 1] + F m 1 ![2, 3] + F m 1 ![3, 1] + F m 1 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_00, nN_1_00, aj_00_00, aj_00_01, aj_00_02, aj_00_03, aj_00_10, aj_00_11, aj_00_12, aj_00_13, aj_00_20, aj_00_21, aj_00_22, aj_00_23, aj_00_30, aj_00_31, aj_00_32, aj_00_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_01 (m : ℕ) : F (m + 1) 1 ![0, 1] = F m 2 ![0, 2] + F m 2 ![0, 3] + F m 2 ![1, 2] + F m 2 ![1, 3] + F m 2 ![2, 0] + F m 2 ![2, 1] + F m 2 ![2, 2] + F m 2 ![2, 3] + F m 2 ![3, 0] + F m 2 ![3, 1] + F m 2 ![3, 2] + F m 2 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_1_01, nN_1_01, aj_01_00, aj_01_01, aj_01_02, aj_01_03, aj_01_10, aj_01_11, aj_01_12, aj_01_13, aj_01_20, aj_01_21, aj_01_22, aj_01_23, aj_01_30, aj_01_31, aj_01_32, aj_01_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_02 (m : ℕ) : F (m + 1) 1 ![0, 2] = 0 := by
  rw [F_succ, if_neg ok_1_02]

lemma st_1_03 (m : ℕ) : F (m + 1) 1 ![0, 3] = 0 := by
  rw [F_succ, if_neg ok_1_03]

lemma st_1_10 (m : ℕ) : F (m + 1) 1 ![1, 0] = F m 2 ![0, 2] + F m 2 ![0, 3] + F m 2 ![1, 2] + F m 2 ![1, 3] + F m 2 ![2, 0] + F m 2 ![2, 1] + F m 2 ![2, 2] + F m 2 ![2, 3] + F m 2 ![3, 0] + F m 2 ![3, 1] + F m 2 ![3, 2] + F m 2 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_1_10, nN_1_10, aj_10_00, aj_10_01, aj_10_02, aj_10_03, aj_10_10, aj_10_11, aj_10_12, aj_10_13, aj_10_20, aj_10_21, aj_10_22, aj_10_23, aj_10_30, aj_10_31, aj_10_32, aj_10_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_11 (m : ℕ) : F (m + 1) 1 ![1, 1] = F m 2 ![0, 2] + F m 2 ![0, 3] + F m 2 ![2, 0] + F m 2 ![2, 3] + F m 2 ![3, 0] + F m 2 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_11, nN_1_11, aj_11_00, aj_11_01, aj_11_02, aj_11_03, aj_11_10, aj_11_11, aj_11_12, aj_11_13, aj_11_20, aj_11_21, aj_11_22, aj_11_23, aj_11_30, aj_11_31, aj_11_32, aj_11_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_12 (m : ℕ) : F (m + 1) 1 ![1, 2] = F m 3 ![0, 0] + F m 3 ![0, 1] + F m 3 ![0, 2] + F m 3 ![0, 3] + F m 3 ![1, 0] + F m 3 ![1, 3] + F m 3 ![2, 0] + F m 3 ![2, 3] + F m 3 ![3, 0] + F m 3 ![3, 1] + F m 3 ![3, 2] + F m 3 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_1_12, nN_1_12, aj_12_00, aj_12_01, aj_12_02, aj_12_03, aj_12_10, aj_12_11, aj_12_12, aj_12_13, aj_12_20, aj_12_21, aj_12_22, aj_12_23, aj_12_30, aj_12_31, aj_12_32, aj_12_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_13 (m : ℕ) : F (m + 1) 1 ![1, 3] = 0 := by
  rw [F_succ, if_neg ok_1_13]

lemma st_1_20 (m : ℕ) : F (m + 1) 1 ![2, 0] = 0 := by
  rw [F_succ, if_neg ok_1_20]

lemma st_1_21 (m : ℕ) : F (m + 1) 1 ![2, 1] = 0 := by
  rw [F_succ, if_neg ok_1_21]

lemma st_1_22 (m : ℕ) : F (m + 1) 1 ![2, 2] = 0 := by
  rw [F_succ, if_neg ok_1_22]

lemma st_1_23 (m : ℕ) : F (m + 1) 1 ![2, 3] = 0 := by
  rw [F_succ, if_neg ok_1_23]

lemma st_1_30 (m : ℕ) : F (m + 1) 1 ![3, 0] = 0 := by
  rw [F_succ, if_neg ok_1_30]

lemma st_1_31 (m : ℕ) : F (m + 1) 1 ![3, 1] = 0 := by
  rw [F_succ, if_neg ok_1_31]

lemma st_1_32 (m : ℕ) : F (m + 1) 1 ![3, 2] = 0 := by
  rw [F_succ, if_neg ok_1_32]

lemma st_1_33 (m : ℕ) : F (m + 1) 1 ![3, 3] = 0 := by
  rw [F_succ, if_neg ok_1_33]

lemma st_2_00 (m : ℕ) : F (m + 1) 2 ![0, 0] = F m 2 ![1, 2] + F m 2 ![1, 3] + F m 2 ![2, 1] + F m 2 ![2, 3] + F m 2 ![3, 1] + F m 2 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_00, nN_2_00, aj_00_00, aj_00_01, aj_00_02, aj_00_03, aj_00_10, aj_00_11, aj_00_12, aj_00_13, aj_00_20, aj_00_21, aj_00_22, aj_00_23, aj_00_30, aj_00_31, aj_00_32, aj_00_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_01 (m : ℕ) : F (m + 1) 2 ![0, 1] = F m 2 ![0, 2] + F m 2 ![0, 3] + F m 2 ![1, 2] + F m 2 ![1, 3] + F m 2 ![2, 0] + F m 2 ![2, 1] + F m 2 ![2, 2] + F m 2 ![2, 3] + F m 2 ![3, 0] + F m 2 ![3, 1] + F m 2 ![3, 2] + F m 2 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_01, nN_2_01, aj_01_00, aj_01_01, aj_01_02, aj_01_03, aj_01_10, aj_01_11, aj_01_12, aj_01_13, aj_01_20, aj_01_21, aj_01_22, aj_01_23, aj_01_30, aj_01_31, aj_01_32, aj_01_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_02 (m : ℕ) : F (m + 1) 2 ![0, 2] = F m 3 ![0, 1] + F m 3 ![0, 3] + F m 3 ![1, 0] + F m 3 ![1, 1] + F m 3 ![1, 2] + F m 3 ![1, 3] + F m 3 ![2, 1] + F m 3 ![2, 3] + F m 3 ![3, 0] + F m 3 ![3, 1] + F m 3 ![3, 2] + F m 3 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_02, nN_2_02, aj_02_00, aj_02_01, aj_02_02, aj_02_03, aj_02_10, aj_02_11, aj_02_12, aj_02_13, aj_02_20, aj_02_21, aj_02_22, aj_02_23, aj_02_30, aj_02_31, aj_02_32, aj_02_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_03 (m : ℕ) : F (m + 1) 2 ![0, 3] = 0 := by
  rw [F_succ, if_neg ok_2_03]

lemma st_2_10 (m : ℕ) : F (m + 1) 2 ![1, 0] = F m 2 ![0, 2] + F m 2 ![0, 3] + F m 2 ![1, 2] + F m 2 ![1, 3] + F m 2 ![2, 0] + F m 2 ![2, 1] + F m 2 ![2, 2] + F m 2 ![2, 3] + F m 2 ![3, 0] + F m 2 ![3, 1] + F m 2 ![3, 2] + F m 2 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_10, nN_2_10, aj_10_00, aj_10_01, aj_10_02, aj_10_03, aj_10_10, aj_10_11, aj_10_12, aj_10_13, aj_10_20, aj_10_21, aj_10_22, aj_10_23, aj_10_30, aj_10_31, aj_10_32, aj_10_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_11 (m : ℕ) : F (m + 1) 2 ![1, 1] = F m 2 ![0, 2] + F m 2 ![0, 3] + F m 2 ![2, 0] + F m 2 ![2, 3] + F m 2 ![3, 0] + F m 2 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_11, nN_2_11, aj_11_00, aj_11_01, aj_11_02, aj_11_03, aj_11_10, aj_11_11, aj_11_12, aj_11_13, aj_11_20, aj_11_21, aj_11_22, aj_11_23, aj_11_30, aj_11_31, aj_11_32, aj_11_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_12 (m : ℕ) : F (m + 1) 2 ![1, 2] = F m 3 ![0, 0] + F m 3 ![0, 1] + F m 3 ![0, 2] + F m 3 ![0, 3] + F m 3 ![1, 0] + F m 3 ![1, 3] + F m 3 ![2, 0] + F m 3 ![2, 3] + F m 3 ![3, 0] + F m 3 ![3, 1] + F m 3 ![3, 2] + F m 3 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_12, nN_2_12, aj_12_00, aj_12_01, aj_12_02, aj_12_03, aj_12_10, aj_12_11, aj_12_12, aj_12_13, aj_12_20, aj_12_21, aj_12_22, aj_12_23, aj_12_30, aj_12_31, aj_12_32, aj_12_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_13 (m : ℕ) : F (m + 1) 2 ![1, 3] = 0 := by
  rw [F_succ, if_neg ok_2_13]

lemma st_2_20 (m : ℕ) : F (m + 1) 2 ![2, 0] = F m 3 ![0, 1] + F m 3 ![0, 3] + F m 3 ![1, 0] + F m 3 ![1, 1] + F m 3 ![1, 2] + F m 3 ![1, 3] + F m 3 ![2, 1] + F m 3 ![2, 3] + F m 3 ![3, 0] + F m 3 ![3, 1] + F m 3 ![3, 2] + F m 3 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_20, nN_2_20, aj_20_00, aj_20_01, aj_20_02, aj_20_03, aj_20_10, aj_20_11, aj_20_12, aj_20_13, aj_20_20, aj_20_21, aj_20_22, aj_20_23, aj_20_30, aj_20_31, aj_20_32, aj_20_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_21 (m : ℕ) : F (m + 1) 2 ![2, 1] = F m 3 ![0, 0] + F m 3 ![0, 1] + F m 3 ![0, 2] + F m 3 ![0, 3] + F m 3 ![1, 0] + F m 3 ![1, 3] + F m 3 ![2, 0] + F m 3 ![2, 3] + F m 3 ![3, 0] + F m 3 ![3, 1] + F m 3 ![3, 2] + F m 3 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_21, nN_2_21, aj_21_00, aj_21_01, aj_21_02, aj_21_03, aj_21_10, aj_21_11, aj_21_12, aj_21_13, aj_21_20, aj_21_21, aj_21_22, aj_21_23, aj_21_30, aj_21_31, aj_21_32, aj_21_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_22 (m : ℕ) : F (m + 1) 2 ![2, 2] = F m 3 ![0, 1] + F m 3 ![0, 3] + F m 3 ![1, 0] + F m 3 ![1, 3] + F m 3 ![3, 0] + F m 3 ![3, 1] := by
  rw [F_succ, sumL]
  simp only [ok_2_22, nN_2_22, aj_22_00, aj_22_01, aj_22_02, aj_22_03, aj_22_10, aj_22_11, aj_22_12, aj_22_13, aj_22_20, aj_22_21, aj_22_22, aj_22_23, aj_22_30, aj_22_31, aj_22_32, aj_22_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_23 (m : ℕ) : F (m + 1) 2 ![2, 3] = F m 4 ![0, 0] + F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![0, 3] + F m 4 ![1, 0] + F m 4 ![1, 1] + F m 4 ![1, 2] + F m 4 ![1, 3] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![3, 0] + F m 4 ![3, 1] := by
  rw [F_succ, sumL]
  simp only [ok_2_23, nN_2_23, aj_23_00, aj_23_01, aj_23_02, aj_23_03, aj_23_10, aj_23_11, aj_23_12, aj_23_13, aj_23_20, aj_23_21, aj_23_22, aj_23_23, aj_23_30, aj_23_31, aj_23_32, aj_23_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_30 (m : ℕ) : F (m + 1) 2 ![3, 0] = 0 := by
  rw [F_succ, if_neg ok_2_30]

lemma st_2_31 (m : ℕ) : F (m + 1) 2 ![3, 1] = 0 := by
  rw [F_succ, if_neg ok_2_31]

lemma st_2_32 (m : ℕ) : F (m + 1) 2 ![3, 2] = 0 := by
  rw [F_succ, if_neg ok_2_32]

lemma st_2_33 (m : ℕ) : F (m + 1) 2 ![3, 3] = 0 := by
  rw [F_succ, if_neg ok_2_33]

lemma st_3_00 (m : ℕ) : F (m + 1) 3 ![0, 0] = F m 3 ![1, 2] + F m 3 ![1, 3] + F m 3 ![2, 1] + F m 3 ![2, 3] + F m 3 ![3, 1] + F m 3 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_00, nN_3_00, aj_00_00, aj_00_01, aj_00_02, aj_00_03, aj_00_10, aj_00_11, aj_00_12, aj_00_13, aj_00_20, aj_00_21, aj_00_22, aj_00_23, aj_00_30, aj_00_31, aj_00_32, aj_00_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_01 (m : ℕ) : F (m + 1) 3 ![0, 1] = F m 3 ![0, 2] + F m 3 ![0, 3] + F m 3 ![1, 2] + F m 3 ![1, 3] + F m 3 ![2, 0] + F m 3 ![2, 1] + F m 3 ![2, 2] + F m 3 ![2, 3] + F m 3 ![3, 0] + F m 3 ![3, 1] + F m 3 ![3, 2] + F m 3 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_01, nN_3_01, aj_01_00, aj_01_01, aj_01_02, aj_01_03, aj_01_10, aj_01_11, aj_01_12, aj_01_13, aj_01_20, aj_01_21, aj_01_22, aj_01_23, aj_01_30, aj_01_31, aj_01_32, aj_01_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_02 (m : ℕ) : F (m + 1) 3 ![0, 2] = F m 3 ![0, 1] + F m 3 ![0, 3] + F m 3 ![1, 0] + F m 3 ![1, 1] + F m 3 ![1, 2] + F m 3 ![1, 3] + F m 3 ![2, 1] + F m 3 ![2, 3] + F m 3 ![3, 0] + F m 3 ![3, 1] + F m 3 ![3, 2] + F m 3 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_02, nN_3_02, aj_02_00, aj_02_01, aj_02_02, aj_02_03, aj_02_10, aj_02_11, aj_02_12, aj_02_13, aj_02_20, aj_02_21, aj_02_22, aj_02_23, aj_02_30, aj_02_31, aj_02_32, aj_02_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_03 (m : ℕ) : F (m + 1) 3 ![0, 3] = F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![1, 0] + F m 4 ![1, 1] + F m 4 ![1, 2] + F m 4 ![1, 3] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![2, 2] + F m 4 ![2, 3] + F m 4 ![3, 1] + F m 4 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_03, nN_3_03, aj_03_00, aj_03_01, aj_03_02, aj_03_03, aj_03_10, aj_03_11, aj_03_12, aj_03_13, aj_03_20, aj_03_21, aj_03_22, aj_03_23, aj_03_30, aj_03_31, aj_03_32, aj_03_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_10 (m : ℕ) : F (m + 1) 3 ![1, 0] = F m 3 ![0, 2] + F m 3 ![0, 3] + F m 3 ![1, 2] + F m 3 ![1, 3] + F m 3 ![2, 0] + F m 3 ![2, 1] + F m 3 ![2, 2] + F m 3 ![2, 3] + F m 3 ![3, 0] + F m 3 ![3, 1] + F m 3 ![3, 2] + F m 3 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_10, nN_3_10, aj_10_00, aj_10_01, aj_10_02, aj_10_03, aj_10_10, aj_10_11, aj_10_12, aj_10_13, aj_10_20, aj_10_21, aj_10_22, aj_10_23, aj_10_30, aj_10_31, aj_10_32, aj_10_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_11 (m : ℕ) : F (m + 1) 3 ![1, 1] = F m 3 ![0, 2] + F m 3 ![0, 3] + F m 3 ![2, 0] + F m 3 ![2, 3] + F m 3 ![3, 0] + F m 3 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_11, nN_3_11, aj_11_00, aj_11_01, aj_11_02, aj_11_03, aj_11_10, aj_11_11, aj_11_12, aj_11_13, aj_11_20, aj_11_21, aj_11_22, aj_11_23, aj_11_30, aj_11_31, aj_11_32, aj_11_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_12 (m : ℕ) : F (m + 1) 3 ![1, 2] = F m 3 ![0, 0] + F m 3 ![0, 1] + F m 3 ![0, 2] + F m 3 ![0, 3] + F m 3 ![1, 0] + F m 3 ![1, 3] + F m 3 ![2, 0] + F m 3 ![2, 3] + F m 3 ![3, 0] + F m 3 ![3, 1] + F m 3 ![3, 2] + F m 3 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_12, nN_3_12, aj_12_00, aj_12_01, aj_12_02, aj_12_03, aj_12_10, aj_12_11, aj_12_12, aj_12_13, aj_12_20, aj_12_21, aj_12_22, aj_12_23, aj_12_30, aj_12_31, aj_12_32, aj_12_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_13 (m : ℕ) : F (m + 1) 3 ![1, 3] = F m 4 ![0, 0] + F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![0, 3] + F m 4 ![1, 0] + F m 4 ![1, 2] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![2, 2] + F m 4 ![2, 3] + F m 4 ![3, 0] + F m 4 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_13, nN_3_13, aj_13_00, aj_13_01, aj_13_02, aj_13_03, aj_13_10, aj_13_11, aj_13_12, aj_13_13, aj_13_20, aj_13_21, aj_13_22, aj_13_23, aj_13_30, aj_13_31, aj_13_32, aj_13_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_20 (m : ℕ) : F (m + 1) 3 ![2, 0] = F m 3 ![0, 1] + F m 3 ![0, 3] + F m 3 ![1, 0] + F m 3 ![1, 1] + F m 3 ![1, 2] + F m 3 ![1, 3] + F m 3 ![2, 1] + F m 3 ![2, 3] + F m 3 ![3, 0] + F m 3 ![3, 1] + F m 3 ![3, 2] + F m 3 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_20, nN_3_20, aj_20_00, aj_20_01, aj_20_02, aj_20_03, aj_20_10, aj_20_11, aj_20_12, aj_20_13, aj_20_20, aj_20_21, aj_20_22, aj_20_23, aj_20_30, aj_20_31, aj_20_32, aj_20_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_21 (m : ℕ) : F (m + 1) 3 ![2, 1] = F m 3 ![0, 0] + F m 3 ![0, 1] + F m 3 ![0, 2] + F m 3 ![0, 3] + F m 3 ![1, 0] + F m 3 ![1, 3] + F m 3 ![2, 0] + F m 3 ![2, 3] + F m 3 ![3, 0] + F m 3 ![3, 1] + F m 3 ![3, 2] + F m 3 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_21, nN_3_21, aj_21_00, aj_21_01, aj_21_02, aj_21_03, aj_21_10, aj_21_11, aj_21_12, aj_21_13, aj_21_20, aj_21_21, aj_21_22, aj_21_23, aj_21_30, aj_21_31, aj_21_32, aj_21_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_22 (m : ℕ) : F (m + 1) 3 ![2, 2] = F m 3 ![0, 1] + F m 3 ![0, 3] + F m 3 ![1, 0] + F m 3 ![1, 3] + F m 3 ![3, 0] + F m 3 ![3, 1] := by
  rw [F_succ, sumL]
  simp only [ok_3_22, nN_3_22, aj_22_00, aj_22_01, aj_22_02, aj_22_03, aj_22_10, aj_22_11, aj_22_12, aj_22_13, aj_22_20, aj_22_21, aj_22_22, aj_22_23, aj_22_30, aj_22_31, aj_22_32, aj_22_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_23 (m : ℕ) : F (m + 1) 3 ![2, 3] = F m 4 ![0, 0] + F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![0, 3] + F m 4 ![1, 0] + F m 4 ![1, 1] + F m 4 ![1, 2] + F m 4 ![1, 3] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![3, 0] + F m 4 ![3, 1] := by
  rw [F_succ, sumL]
  simp only [ok_3_23, nN_3_23, aj_23_00, aj_23_01, aj_23_02, aj_23_03, aj_23_10, aj_23_11, aj_23_12, aj_23_13, aj_23_20, aj_23_21, aj_23_22, aj_23_23, aj_23_30, aj_23_31, aj_23_32, aj_23_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_30 (m : ℕ) : F (m + 1) 3 ![3, 0] = F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![1, 0] + F m 4 ![1, 1] + F m 4 ![1, 2] + F m 4 ![1, 3] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![2, 2] + F m 4 ![2, 3] + F m 4 ![3, 1] + F m 4 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_30, nN_3_30, aj_30_00, aj_30_01, aj_30_02, aj_30_03, aj_30_10, aj_30_11, aj_30_12, aj_30_13, aj_30_20, aj_30_21, aj_30_22, aj_30_23, aj_30_30, aj_30_31, aj_30_32, aj_30_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_31 (m : ℕ) : F (m + 1) 3 ![3, 1] = F m 4 ![0, 0] + F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![0, 3] + F m 4 ![1, 0] + F m 4 ![1, 2] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![2, 2] + F m 4 ![2, 3] + F m 4 ![3, 0] + F m 4 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_31, nN_3_31, aj_31_00, aj_31_01, aj_31_02, aj_31_03, aj_31_10, aj_31_11, aj_31_12, aj_31_13, aj_31_20, aj_31_21, aj_31_22, aj_31_23, aj_31_30, aj_31_31, aj_31_32, aj_31_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_32 (m : ℕ) : F (m + 1) 3 ![3, 2] = F m 4 ![0, 0] + F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![0, 3] + F m 4 ![1, 0] + F m 4 ![1, 1] + F m 4 ![1, 2] + F m 4 ![1, 3] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![3, 0] + F m 4 ![3, 1] := by
  rw [F_succ, sumL]
  simp only [ok_3_32, nN_3_32, aj_32_00, aj_32_01, aj_32_02, aj_32_03, aj_32_10, aj_32_11, aj_32_12, aj_32_13, aj_32_20, aj_32_21, aj_32_22, aj_32_23, aj_32_30, aj_32_31, aj_32_32, aj_32_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_33 (m : ℕ) : F (m + 1) 3 ![3, 3] = F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![1, 0] + F m 4 ![1, 2] + F m 4 ![2, 0] + F m 4 ![2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_3_33, nN_3_33, aj_33_00, aj_33_01, aj_33_02, aj_33_03, aj_33_10, aj_33_11, aj_33_12, aj_33_13, aj_33_20, aj_33_21, aj_33_22, aj_33_23, aj_33_30, aj_33_31, aj_33_32, aj_33_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_00 (m : ℕ) : F (m + 1) 4 ![0, 0] = F m 4 ![1, 2] + F m 4 ![1, 3] + F m 4 ![2, 1] + F m 4 ![2, 3] + F m 4 ![3, 1] + F m 4 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_00, nN_4_00, aj_00_00, aj_00_01, aj_00_02, aj_00_03, aj_00_10, aj_00_11, aj_00_12, aj_00_13, aj_00_20, aj_00_21, aj_00_22, aj_00_23, aj_00_30, aj_00_31, aj_00_32, aj_00_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_01 (m : ℕ) : F (m + 1) 4 ![0, 1] = F m 4 ![0, 2] + F m 4 ![0, 3] + F m 4 ![1, 2] + F m 4 ![1, 3] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![2, 2] + F m 4 ![2, 3] + F m 4 ![3, 0] + F m 4 ![3, 1] + F m 4 ![3, 2] + F m 4 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_01, nN_4_01, aj_01_00, aj_01_01, aj_01_02, aj_01_03, aj_01_10, aj_01_11, aj_01_12, aj_01_13, aj_01_20, aj_01_21, aj_01_22, aj_01_23, aj_01_30, aj_01_31, aj_01_32, aj_01_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_02 (m : ℕ) : F (m + 1) 4 ![0, 2] = F m 4 ![0, 1] + F m 4 ![0, 3] + F m 4 ![1, 0] + F m 4 ![1, 1] + F m 4 ![1, 2] + F m 4 ![1, 3] + F m 4 ![2, 1] + F m 4 ![2, 3] + F m 4 ![3, 0] + F m 4 ![3, 1] + F m 4 ![3, 2] + F m 4 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_02, nN_4_02, aj_02_00, aj_02_01, aj_02_02, aj_02_03, aj_02_10, aj_02_11, aj_02_12, aj_02_13, aj_02_20, aj_02_21, aj_02_22, aj_02_23, aj_02_30, aj_02_31, aj_02_32, aj_02_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_03 (m : ℕ) : F (m + 1) 4 ![0, 3] = F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![1, 0] + F m 4 ![1, 1] + F m 4 ![1, 2] + F m 4 ![1, 3] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![2, 2] + F m 4 ![2, 3] + F m 4 ![3, 1] + F m 4 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_03, nN_4_03, aj_03_00, aj_03_01, aj_03_02, aj_03_03, aj_03_10, aj_03_11, aj_03_12, aj_03_13, aj_03_20, aj_03_21, aj_03_22, aj_03_23, aj_03_30, aj_03_31, aj_03_32, aj_03_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_10 (m : ℕ) : F (m + 1) 4 ![1, 0] = F m 4 ![0, 2] + F m 4 ![0, 3] + F m 4 ![1, 2] + F m 4 ![1, 3] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![2, 2] + F m 4 ![2, 3] + F m 4 ![3, 0] + F m 4 ![3, 1] + F m 4 ![3, 2] + F m 4 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_10, nN_4_10, aj_10_00, aj_10_01, aj_10_02, aj_10_03, aj_10_10, aj_10_11, aj_10_12, aj_10_13, aj_10_20, aj_10_21, aj_10_22, aj_10_23, aj_10_30, aj_10_31, aj_10_32, aj_10_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_11 (m : ℕ) : F (m + 1) 4 ![1, 1] = F m 4 ![0, 2] + F m 4 ![0, 3] + F m 4 ![2, 0] + F m 4 ![2, 3] + F m 4 ![3, 0] + F m 4 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_11, nN_4_11, aj_11_00, aj_11_01, aj_11_02, aj_11_03, aj_11_10, aj_11_11, aj_11_12, aj_11_13, aj_11_20, aj_11_21, aj_11_22, aj_11_23, aj_11_30, aj_11_31, aj_11_32, aj_11_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_12 (m : ℕ) : F (m + 1) 4 ![1, 2] = F m 4 ![0, 0] + F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![0, 3] + F m 4 ![1, 0] + F m 4 ![1, 3] + F m 4 ![2, 0] + F m 4 ![2, 3] + F m 4 ![3, 0] + F m 4 ![3, 1] + F m 4 ![3, 2] + F m 4 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_12, nN_4_12, aj_12_00, aj_12_01, aj_12_02, aj_12_03, aj_12_10, aj_12_11, aj_12_12, aj_12_13, aj_12_20, aj_12_21, aj_12_22, aj_12_23, aj_12_30, aj_12_31, aj_12_32, aj_12_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_13 (m : ℕ) : F (m + 1) 4 ![1, 3] = F m 4 ![0, 0] + F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![0, 3] + F m 4 ![1, 0] + F m 4 ![1, 2] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![2, 2] + F m 4 ![2, 3] + F m 4 ![3, 0] + F m 4 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_13, nN_4_13, aj_13_00, aj_13_01, aj_13_02, aj_13_03, aj_13_10, aj_13_11, aj_13_12, aj_13_13, aj_13_20, aj_13_21, aj_13_22, aj_13_23, aj_13_30, aj_13_31, aj_13_32, aj_13_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_20 (m : ℕ) : F (m + 1) 4 ![2, 0] = F m 4 ![0, 1] + F m 4 ![0, 3] + F m 4 ![1, 0] + F m 4 ![1, 1] + F m 4 ![1, 2] + F m 4 ![1, 3] + F m 4 ![2, 1] + F m 4 ![2, 3] + F m 4 ![3, 0] + F m 4 ![3, 1] + F m 4 ![3, 2] + F m 4 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_20, nN_4_20, aj_20_00, aj_20_01, aj_20_02, aj_20_03, aj_20_10, aj_20_11, aj_20_12, aj_20_13, aj_20_20, aj_20_21, aj_20_22, aj_20_23, aj_20_30, aj_20_31, aj_20_32, aj_20_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_21 (m : ℕ) : F (m + 1) 4 ![2, 1] = F m 4 ![0, 0] + F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![0, 3] + F m 4 ![1, 0] + F m 4 ![1, 3] + F m 4 ![2, 0] + F m 4 ![2, 3] + F m 4 ![3, 0] + F m 4 ![3, 1] + F m 4 ![3, 2] + F m 4 ![3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_21, nN_4_21, aj_21_00, aj_21_01, aj_21_02, aj_21_03, aj_21_10, aj_21_11, aj_21_12, aj_21_13, aj_21_20, aj_21_21, aj_21_22, aj_21_23, aj_21_30, aj_21_31, aj_21_32, aj_21_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_22 (m : ℕ) : F (m + 1) 4 ![2, 2] = F m 4 ![0, 1] + F m 4 ![0, 3] + F m 4 ![1, 0] + F m 4 ![1, 3] + F m 4 ![3, 0] + F m 4 ![3, 1] := by
  rw [F_succ, sumL]
  simp only [ok_4_22, nN_4_22, aj_22_00, aj_22_01, aj_22_02, aj_22_03, aj_22_10, aj_22_11, aj_22_12, aj_22_13, aj_22_20, aj_22_21, aj_22_22, aj_22_23, aj_22_30, aj_22_31, aj_22_32, aj_22_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_23 (m : ℕ) : F (m + 1) 4 ![2, 3] = F m 4 ![0, 0] + F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![0, 3] + F m 4 ![1, 0] + F m 4 ![1, 1] + F m 4 ![1, 2] + F m 4 ![1, 3] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![3, 0] + F m 4 ![3, 1] := by
  rw [F_succ, sumL]
  simp only [ok_4_23, nN_4_23, aj_23_00, aj_23_01, aj_23_02, aj_23_03, aj_23_10, aj_23_11, aj_23_12, aj_23_13, aj_23_20, aj_23_21, aj_23_22, aj_23_23, aj_23_30, aj_23_31, aj_23_32, aj_23_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_30 (m : ℕ) : F (m + 1) 4 ![3, 0] = F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![1, 0] + F m 4 ![1, 1] + F m 4 ![1, 2] + F m 4 ![1, 3] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![2, 2] + F m 4 ![2, 3] + F m 4 ![3, 1] + F m 4 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_30, nN_4_30, aj_30_00, aj_30_01, aj_30_02, aj_30_03, aj_30_10, aj_30_11, aj_30_12, aj_30_13, aj_30_20, aj_30_21, aj_30_22, aj_30_23, aj_30_30, aj_30_31, aj_30_32, aj_30_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_31 (m : ℕ) : F (m + 1) 4 ![3, 1] = F m 4 ![0, 0] + F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![0, 3] + F m 4 ![1, 0] + F m 4 ![1, 2] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![2, 2] + F m 4 ![2, 3] + F m 4 ![3, 0] + F m 4 ![3, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_31, nN_4_31, aj_31_00, aj_31_01, aj_31_02, aj_31_03, aj_31_10, aj_31_11, aj_31_12, aj_31_13, aj_31_20, aj_31_21, aj_31_22, aj_31_23, aj_31_30, aj_31_31, aj_31_32, aj_31_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_32 (m : ℕ) : F (m + 1) 4 ![3, 2] = F m 4 ![0, 0] + F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![0, 3] + F m 4 ![1, 0] + F m 4 ![1, 1] + F m 4 ![1, 2] + F m 4 ![1, 3] + F m 4 ![2, 0] + F m 4 ![2, 1] + F m 4 ![3, 0] + F m 4 ![3, 1] := by
  rw [F_succ, sumL]
  simp only [ok_4_32, nN_4_32, aj_32_00, aj_32_01, aj_32_02, aj_32_03, aj_32_10, aj_32_11, aj_32_12, aj_32_13, aj_32_20, aj_32_21, aj_32_22, aj_32_23, aj_32_30, aj_32_31, aj_32_32, aj_32_33, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_33 (m : ℕ) : F (m + 1) 4 ![3, 3] = F m 4 ![0, 1] + F m 4 ![0, 2] + F m 4 ![1, 0] + F m 4 ![1, 2] + F m 4 ![2, 0] + F m 4 ![2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_4_33, nN_4_33, aj_33_00, aj_33_01, aj_33_02, aj_33_03, aj_33_10, aj_33_11, aj_33_12, aj_33_13, aj_33_20, aj_33_21, aj_33_22, aj_33_23, aj_33_30, aj_33_31, aj_33_32, aj_33_33, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma v0_0_00 : F 0 0 ![0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_0_01 : F 0 0 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_0_02 : F 0 0 ![0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_03 : F 0 0 ![0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_10 : F 0 0 ![1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_11 : F 0 0 ![1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_12 : F 0 0 ![1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_13 : F 0 0 ![1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_20 : F 0 0 ![2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_21 : F 0 0 ![2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_22 : F 0 0 ![2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_23 : F 0 0 ![2, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_30 : F 0 0 ![3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_31 : F 0 0 ![3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_32 : F 0 0 ![3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_33 : F 0 0 ![3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_00 : F 0 1 ![0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_1_01 : F 0 1 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_1_02 : F 0 1 ![0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_03 : F 0 1 ![0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_10 : F 0 1 ![1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_1_11 : F 0 1 ![1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_1_12 : F 0 1 ![1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_1_13 : F 0 1 ![1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_20 : F 0 1 ![2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_21 : F 0 1 ![2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_22 : F 0 1 ![2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_23 : F 0 1 ![2, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_30 : F 0 1 ![3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_31 : F 0 1 ![3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_32 : F 0 1 ![3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_33 : F 0 1 ![3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_00 : F 0 2 ![0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_01 : F 0 2 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_02 : F 0 2 ![0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_03 : F 0 2 ![0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_10 : F 0 2 ![1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_11 : F 0 2 ![1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_12 : F 0 2 ![1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_13 : F 0 2 ![1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_20 : F 0 2 ![2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_21 : F 0 2 ![2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_22 : F 0 2 ![2, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_23 : F 0 2 ![2, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_2_30 : F 0 2 ![3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_2_31 : F 0 2 ![3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_2_32 : F 0 2 ![3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_2_33 : F 0 2 ![3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_3_00 : F 0 3 ![0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_01 : F 0 3 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_02 : F 0 3 ![0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_03 : F 0 3 ![0, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_3_10 : F 0 3 ![1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_11 : F 0 3 ![1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_12 : F 0 3 ![1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_13 : F 0 3 ![1, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_3_20 : F 0 3 ![2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_21 : F 0 3 ![2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_22 : F 0 3 ![2, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_23 : F 0 3 ![2, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_3_30 : F 0 3 ![3, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_31 : F 0 3 ![3, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_32 : F 0 3 ![3, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_33 : F 0 3 ![3, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_4_00 : F 0 4 ![0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_4_01 : F 0 4 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_4_02 : F 0 4 ![0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_4_03 : F 0 4 ![0, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_4_10 : F 0 4 ![1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_4_11 : F 0 4 ![1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_4_12 : F 0 4 ![1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_4_13 : F 0 4 ![1, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_4_20 : F 0 4 ![2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_4_21 : F 0 4 ![2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_4_22 : F 0 4 ![2, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_4_23 : F 0 4 ![2, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_4_30 : F 0 4 ![3, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_4_31 : F 0 4 ![3, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_4_32 : F 0 4 ![3, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_4_33 : F 0 4 ![3, 3] = 1 := by
  rw [F_zero]; decide

lemma v1_0_00 : F 1 0 ![0, 0] = 1 := by
  rw [st_0_00]; simp only [v0_1_12, v0_1_13, v0_1_21, v0_1_23, v0_1_31, v0_1_32]

lemma v1_0_01 : F 1 0 ![0, 1] = 6 := by
  rw [st_0_01]; simp only [v0_2_02, v0_2_03, v0_2_12, v0_2_13, v0_2_20, v0_2_21, v0_2_22, v0_2_23, v0_2_30, v0_2_31, v0_2_32, v0_2_33]

lemma v1_0_02 : F 1 0 ![0, 2] = 0 := by
  rw [st_0_02]

lemma v1_0_03 : F 1 0 ![0, 3] = 0 := by
  rw [st_0_03]

lemma v1_0_10 : F 1 0 ![1, 0] = 0 := by
  rw [st_0_10]

lemma v1_0_11 : F 1 0 ![1, 1] = 0 := by
  rw [st_0_11]

lemma v1_0_12 : F 1 0 ![1, 2] = 0 := by
  rw [st_0_12]

lemma v1_0_13 : F 1 0 ![1, 3] = 0 := by
  rw [st_0_13]

lemma v1_0_20 : F 1 0 ![2, 0] = 0 := by
  rw [st_0_20]

lemma v1_0_21 : F 1 0 ![2, 1] = 0 := by
  rw [st_0_21]

lemma v1_0_22 : F 1 0 ![2, 2] = 0 := by
  rw [st_0_22]

lemma v1_0_23 : F 1 0 ![2, 3] = 0 := by
  rw [st_0_23]

lemma v1_0_30 : F 1 0 ![3, 0] = 0 := by
  rw [st_0_30]

lemma v1_0_31 : F 1 0 ![3, 1] = 0 := by
  rw [st_0_31]

lemma v1_0_32 : F 1 0 ![3, 2] = 0 := by
  rw [st_0_32]

lemma v1_0_33 : F 1 0 ![3, 3] = 0 := by
  rw [st_0_33]

lemma v1_1_00 : F 1 1 ![0, 0] = 1 := by
  rw [st_1_00]; simp only [v0_1_12, v0_1_13, v0_1_21, v0_1_23, v0_1_31, v0_1_32]

lemma v1_1_01 : F 1 1 ![0, 1] = 6 := by
  rw [st_1_01]; simp only [v0_2_02, v0_2_03, v0_2_12, v0_2_13, v0_2_20, v0_2_21, v0_2_22, v0_2_23, v0_2_30, v0_2_31, v0_2_32, v0_2_33]

lemma v1_1_02 : F 1 1 ![0, 2] = 0 := by
  rw [st_1_02]

lemma v1_1_03 : F 1 1 ![0, 3] = 0 := by
  rw [st_1_03]

lemma v1_1_10 : F 1 1 ![1, 0] = 6 := by
  rw [st_1_10]; simp only [v0_2_02, v0_2_03, v0_2_12, v0_2_13, v0_2_20, v0_2_21, v0_2_22, v0_2_23, v0_2_30, v0_2_31, v0_2_32, v0_2_33]

lemma v1_1_11 : F 1 1 ![1, 1] = 3 := by
  rw [st_1_11]; simp only [v0_2_02, v0_2_03, v0_2_20, v0_2_23, v0_2_30, v0_2_32]

lemma v1_1_12 : F 1 1 ![1, 2] = 12 := by
  rw [st_1_12]; simp only [v0_3_00, v0_3_01, v0_3_02, v0_3_03, v0_3_10, v0_3_13, v0_3_20, v0_3_23, v0_3_30, v0_3_31, v0_3_32, v0_3_33]

lemma v1_1_13 : F 1 1 ![1, 3] = 0 := by
  rw [st_1_13]

lemma v1_1_20 : F 1 1 ![2, 0] = 0 := by
  rw [st_1_20]

lemma v1_1_21 : F 1 1 ![2, 1] = 0 := by
  rw [st_1_21]

lemma v1_1_22 : F 1 1 ![2, 2] = 0 := by
  rw [st_1_22]

lemma v1_1_23 : F 1 1 ![2, 3] = 0 := by
  rw [st_1_23]

lemma v1_1_30 : F 1 1 ![3, 0] = 0 := by
  rw [st_1_30]

lemma v1_1_31 : F 1 1 ![3, 1] = 0 := by
  rw [st_1_31]

lemma v1_1_32 : F 1 1 ![3, 2] = 0 := by
  rw [st_1_32]

lemma v1_1_33 : F 1 1 ![3, 3] = 0 := by
  rw [st_1_33]

lemma v1_2_00 : F 1 2 ![0, 0] = 3 := by
  rw [st_2_00]; simp only [v0_2_12, v0_2_13, v0_2_21, v0_2_23, v0_2_31, v0_2_32]

lemma v1_2_01 : F 1 2 ![0, 1] = 6 := by
  rw [st_2_01]; simp only [v0_2_02, v0_2_03, v0_2_12, v0_2_13, v0_2_20, v0_2_21, v0_2_22, v0_2_23, v0_2_30, v0_2_31, v0_2_32, v0_2_33]

lemma v1_2_02 : F 1 2 ![0, 2] = 12 := by
  rw [st_2_02]; simp only [v0_3_01, v0_3_03, v0_3_10, v0_3_11, v0_3_12, v0_3_13, v0_3_21, v0_3_23, v0_3_30, v0_3_31, v0_3_32, v0_3_33]

lemma v1_2_03 : F 1 2 ![0, 3] = 0 := by
  rw [st_2_03]

lemma v1_2_10 : F 1 2 ![1, 0] = 6 := by
  rw [st_2_10]; simp only [v0_2_02, v0_2_03, v0_2_12, v0_2_13, v0_2_20, v0_2_21, v0_2_22, v0_2_23, v0_2_30, v0_2_31, v0_2_32, v0_2_33]

lemma v1_2_11 : F 1 2 ![1, 1] = 3 := by
  rw [st_2_11]; simp only [v0_2_02, v0_2_03, v0_2_20, v0_2_23, v0_2_30, v0_2_32]

lemma v1_2_12 : F 1 2 ![1, 2] = 12 := by
  rw [st_2_12]; simp only [v0_3_00, v0_3_01, v0_3_02, v0_3_03, v0_3_10, v0_3_13, v0_3_20, v0_3_23, v0_3_30, v0_3_31, v0_3_32, v0_3_33]

lemma v1_2_13 : F 1 2 ![1, 3] = 0 := by
  rw [st_2_13]

lemma v1_2_20 : F 1 2 ![2, 0] = 12 := by
  rw [st_2_20]; simp only [v0_3_01, v0_3_03, v0_3_10, v0_3_11, v0_3_12, v0_3_13, v0_3_21, v0_3_23, v0_3_30, v0_3_31, v0_3_32, v0_3_33]

lemma v1_2_21 : F 1 2 ![2, 1] = 12 := by
  rw [st_2_21]; simp only [v0_3_00, v0_3_01, v0_3_02, v0_3_03, v0_3_10, v0_3_13, v0_3_20, v0_3_23, v0_3_30, v0_3_31, v0_3_32, v0_3_33]

lemma v1_2_22 : F 1 2 ![2, 2] = 6 := by
  rw [st_2_22]; simp only [v0_3_01, v0_3_03, v0_3_10, v0_3_13, v0_3_30, v0_3_31]

lemma v1_2_23 : F 1 2 ![2, 3] = 12 := by
  rw [st_2_23]; simp only [v0_4_00, v0_4_01, v0_4_02, v0_4_03, v0_4_10, v0_4_11, v0_4_12, v0_4_13, v0_4_20, v0_4_21, v0_4_30, v0_4_31]

lemma v1_2_30 : F 1 2 ![3, 0] = 0 := by
  rw [st_2_30]

lemma v1_2_31 : F 1 2 ![3, 1] = 0 := by
  rw [st_2_31]

lemma v1_2_32 : F 1 2 ![3, 2] = 0 := by
  rw [st_2_32]

lemma v1_2_33 : F 1 2 ![3, 3] = 0 := by
  rw [st_2_33]

lemma v1_3_00 : F 1 3 ![0, 0] = 6 := by
  rw [st_3_00]; simp only [v0_3_12, v0_3_13, v0_3_21, v0_3_23, v0_3_31, v0_3_32]

lemma v1_3_01 : F 1 3 ![0, 1] = 12 := by
  rw [st_3_01]; simp only [v0_3_02, v0_3_03, v0_3_12, v0_3_13, v0_3_20, v0_3_21, v0_3_22, v0_3_23, v0_3_30, v0_3_31, v0_3_32, v0_3_33]

lemma v1_3_02 : F 1 3 ![0, 2] = 12 := by
  rw [st_3_02]; simp only [v0_3_01, v0_3_03, v0_3_10, v0_3_11, v0_3_12, v0_3_13, v0_3_21, v0_3_23, v0_3_30, v0_3_31, v0_3_32, v0_3_33]

lemma v1_3_03 : F 1 3 ![0, 3] = 12 := by
  rw [st_3_03]; simp only [v0_4_01, v0_4_02, v0_4_10, v0_4_11, v0_4_12, v0_4_13, v0_4_20, v0_4_21, v0_4_22, v0_4_23, v0_4_31, v0_4_32]

lemma v1_3_10 : F 1 3 ![1, 0] = 12 := by
  rw [st_3_10]; simp only [v0_3_02, v0_3_03, v0_3_12, v0_3_13, v0_3_20, v0_3_21, v0_3_22, v0_3_23, v0_3_30, v0_3_31, v0_3_32, v0_3_33]

lemma v1_3_11 : F 1 3 ![1, 1] = 6 := by
  rw [st_3_11]; simp only [v0_3_02, v0_3_03, v0_3_20, v0_3_23, v0_3_30, v0_3_32]

lemma v1_3_12 : F 1 3 ![1, 2] = 12 := by
  rw [st_3_12]; simp only [v0_3_00, v0_3_01, v0_3_02, v0_3_03, v0_3_10, v0_3_13, v0_3_20, v0_3_23, v0_3_30, v0_3_31, v0_3_32, v0_3_33]

lemma v1_3_13 : F 1 3 ![1, 3] = 12 := by
  rw [st_3_13]; simp only [v0_4_00, v0_4_01, v0_4_02, v0_4_03, v0_4_10, v0_4_12, v0_4_20, v0_4_21, v0_4_22, v0_4_23, v0_4_30, v0_4_32]

lemma v1_3_20 : F 1 3 ![2, 0] = 12 := by
  rw [st_3_20]; simp only [v0_3_01, v0_3_03, v0_3_10, v0_3_11, v0_3_12, v0_3_13, v0_3_21, v0_3_23, v0_3_30, v0_3_31, v0_3_32, v0_3_33]

lemma v1_3_21 : F 1 3 ![2, 1] = 12 := by
  rw [st_3_21]; simp only [v0_3_00, v0_3_01, v0_3_02, v0_3_03, v0_3_10, v0_3_13, v0_3_20, v0_3_23, v0_3_30, v0_3_31, v0_3_32, v0_3_33]

lemma v1_3_22 : F 1 3 ![2, 2] = 6 := by
  rw [st_3_22]; simp only [v0_3_01, v0_3_03, v0_3_10, v0_3_13, v0_3_30, v0_3_31]

lemma v1_3_23 : F 1 3 ![2, 3] = 12 := by
  rw [st_3_23]; simp only [v0_4_00, v0_4_01, v0_4_02, v0_4_03, v0_4_10, v0_4_11, v0_4_12, v0_4_13, v0_4_20, v0_4_21, v0_4_30, v0_4_31]

lemma v1_3_30 : F 1 3 ![3, 0] = 12 := by
  rw [st_3_30]; simp only [v0_4_01, v0_4_02, v0_4_10, v0_4_11, v0_4_12, v0_4_13, v0_4_20, v0_4_21, v0_4_22, v0_4_23, v0_4_31, v0_4_32]

lemma v1_3_31 : F 1 3 ![3, 1] = 12 := by
  rw [st_3_31]; simp only [v0_4_00, v0_4_01, v0_4_02, v0_4_03, v0_4_10, v0_4_12, v0_4_20, v0_4_21, v0_4_22, v0_4_23, v0_4_30, v0_4_32]

lemma v1_3_32 : F 1 3 ![3, 2] = 12 := by
  rw [st_3_32]; simp only [v0_4_00, v0_4_01, v0_4_02, v0_4_03, v0_4_10, v0_4_11, v0_4_12, v0_4_13, v0_4_20, v0_4_21, v0_4_30, v0_4_31]

lemma v1_3_33 : F 1 3 ![3, 3] = 6 := by
  rw [st_3_33]; simp only [v0_4_01, v0_4_02, v0_4_10, v0_4_12, v0_4_20, v0_4_21]

lemma v1_4_00 : F 1 4 ![0, 0] = 6 := by
  rw [st_4_00]; simp only [v0_4_12, v0_4_13, v0_4_21, v0_4_23, v0_4_31, v0_4_32]

lemma v1_4_01 : F 1 4 ![0, 1] = 12 := by
  rw [st_4_01]; simp only [v0_4_02, v0_4_03, v0_4_12, v0_4_13, v0_4_20, v0_4_21, v0_4_22, v0_4_23, v0_4_30, v0_4_31, v0_4_32, v0_4_33]

lemma v1_4_02 : F 1 4 ![0, 2] = 12 := by
  rw [st_4_02]; simp only [v0_4_01, v0_4_03, v0_4_10, v0_4_11, v0_4_12, v0_4_13, v0_4_21, v0_4_23, v0_4_30, v0_4_31, v0_4_32, v0_4_33]

lemma v1_4_03 : F 1 4 ![0, 3] = 12 := by
  rw [st_4_03]; simp only [v0_4_01, v0_4_02, v0_4_10, v0_4_11, v0_4_12, v0_4_13, v0_4_20, v0_4_21, v0_4_22, v0_4_23, v0_4_31, v0_4_32]

lemma v1_4_10 : F 1 4 ![1, 0] = 12 := by
  rw [st_4_10]; simp only [v0_4_02, v0_4_03, v0_4_12, v0_4_13, v0_4_20, v0_4_21, v0_4_22, v0_4_23, v0_4_30, v0_4_31, v0_4_32, v0_4_33]

lemma v1_4_11 : F 1 4 ![1, 1] = 6 := by
  rw [st_4_11]; simp only [v0_4_02, v0_4_03, v0_4_20, v0_4_23, v0_4_30, v0_4_32]

lemma v1_4_12 : F 1 4 ![1, 2] = 12 := by
  rw [st_4_12]; simp only [v0_4_00, v0_4_01, v0_4_02, v0_4_03, v0_4_10, v0_4_13, v0_4_20, v0_4_23, v0_4_30, v0_4_31, v0_4_32, v0_4_33]

lemma v1_4_13 : F 1 4 ![1, 3] = 12 := by
  rw [st_4_13]; simp only [v0_4_00, v0_4_01, v0_4_02, v0_4_03, v0_4_10, v0_4_12, v0_4_20, v0_4_21, v0_4_22, v0_4_23, v0_4_30, v0_4_32]

lemma v1_4_20 : F 1 4 ![2, 0] = 12 := by
  rw [st_4_20]; simp only [v0_4_01, v0_4_03, v0_4_10, v0_4_11, v0_4_12, v0_4_13, v0_4_21, v0_4_23, v0_4_30, v0_4_31, v0_4_32, v0_4_33]

lemma v1_4_21 : F 1 4 ![2, 1] = 12 := by
  rw [st_4_21]; simp only [v0_4_00, v0_4_01, v0_4_02, v0_4_03, v0_4_10, v0_4_13, v0_4_20, v0_4_23, v0_4_30, v0_4_31, v0_4_32, v0_4_33]

lemma v1_4_22 : F 1 4 ![2, 2] = 6 := by
  rw [st_4_22]; simp only [v0_4_01, v0_4_03, v0_4_10, v0_4_13, v0_4_30, v0_4_31]

lemma v1_4_23 : F 1 4 ![2, 3] = 12 := by
  rw [st_4_23]; simp only [v0_4_00, v0_4_01, v0_4_02, v0_4_03, v0_4_10, v0_4_11, v0_4_12, v0_4_13, v0_4_20, v0_4_21, v0_4_30, v0_4_31]

lemma v1_4_30 : F 1 4 ![3, 0] = 12 := by
  rw [st_4_30]; simp only [v0_4_01, v0_4_02, v0_4_10, v0_4_11, v0_4_12, v0_4_13, v0_4_20, v0_4_21, v0_4_22, v0_4_23, v0_4_31, v0_4_32]

lemma v1_4_31 : F 1 4 ![3, 1] = 12 := by
  rw [st_4_31]; simp only [v0_4_00, v0_4_01, v0_4_02, v0_4_03, v0_4_10, v0_4_12, v0_4_20, v0_4_21, v0_4_22, v0_4_23, v0_4_30, v0_4_32]

lemma v1_4_32 : F 1 4 ![3, 2] = 12 := by
  rw [st_4_32]; simp only [v0_4_00, v0_4_01, v0_4_02, v0_4_03, v0_4_10, v0_4_11, v0_4_12, v0_4_13, v0_4_20, v0_4_21, v0_4_30, v0_4_31]

lemma v1_4_33 : F 1 4 ![3, 3] = 6 := by
  rw [st_4_33]; simp only [v0_4_01, v0_4_02, v0_4_10, v0_4_12, v0_4_20, v0_4_21]

lemma v2_0_00 : F 2 0 ![0, 0] = 12 := by
  rw [st_0_00]; simp only [v1_1_12, v1_1_13, v1_1_21, v1_1_23, v1_1_31, v1_1_32]

lemma v2_0_01 : F 2 0 ![0, 1] = 66 := by
  rw [st_0_01]; simp only [v1_2_02, v1_2_03, v1_2_12, v1_2_13, v1_2_20, v1_2_21, v1_2_22, v1_2_23, v1_2_30, v1_2_31, v1_2_32, v1_2_33]

lemma v2_0_02 : F 2 0 ![0, 2] = 0 := by
  rw [st_0_02]

lemma v2_0_03 : F 2 0 ![0, 3] = 0 := by
  rw [st_0_03]

lemma v2_0_10 : F 2 0 ![1, 0] = 0 := by
  rw [st_0_10]

lemma v2_0_11 : F 2 0 ![1, 1] = 0 := by
  rw [st_0_11]

lemma v2_0_12 : F 2 0 ![1, 2] = 0 := by
  rw [st_0_12]

lemma v2_0_13 : F 2 0 ![1, 3] = 0 := by
  rw [st_0_13]

lemma v2_0_20 : F 2 0 ![2, 0] = 0 := by
  rw [st_0_20]

lemma v2_0_21 : F 2 0 ![2, 1] = 0 := by
  rw [st_0_21]

lemma v2_0_22 : F 2 0 ![2, 2] = 0 := by
  rw [st_0_22]

lemma v2_0_23 : F 2 0 ![2, 3] = 0 := by
  rw [st_0_23]

lemma v2_0_30 : F 2 0 ![3, 0] = 0 := by
  rw [st_0_30]

lemma v2_0_31 : F 2 0 ![3, 1] = 0 := by
  rw [st_0_31]

lemma v2_0_32 : F 2 0 ![3, 2] = 0 := by
  rw [st_0_32]

lemma v2_0_33 : F 2 0 ![3, 3] = 0 := by
  rw [st_0_33]

lemma v2_1_00 : F 2 1 ![0, 0] = 12 := by
  rw [st_1_00]; simp only [v1_1_12, v1_1_13, v1_1_21, v1_1_23, v1_1_31, v1_1_32]

lemma v2_1_01 : F 2 1 ![0, 1] = 66 := by
  rw [st_1_01]; simp only [v1_2_02, v1_2_03, v1_2_12, v1_2_13, v1_2_20, v1_2_21, v1_2_22, v1_2_23, v1_2_30, v1_2_31, v1_2_32, v1_2_33]

lemma v2_1_02 : F 2 1 ![0, 2] = 0 := by
  rw [st_1_02]

lemma v2_1_03 : F 2 1 ![0, 3] = 0 := by
  rw [st_1_03]

lemma v2_1_10 : F 2 1 ![1, 0] = 66 := by
  rw [st_1_10]; simp only [v1_2_02, v1_2_03, v1_2_12, v1_2_13, v1_2_20, v1_2_21, v1_2_22, v1_2_23, v1_2_30, v1_2_31, v1_2_32, v1_2_33]

lemma v2_1_11 : F 2 1 ![1, 1] = 36 := by
  rw [st_1_11]; simp only [v1_2_02, v1_2_03, v1_2_20, v1_2_23, v1_2_30, v1_2_32]

lemma v2_1_12 : F 2 1 ![1, 2] = 132 := by
  rw [st_1_12]; simp only [v1_3_00, v1_3_01, v1_3_02, v1_3_03, v1_3_10, v1_3_13, v1_3_20, v1_3_23, v1_3_30, v1_3_31, v1_3_32, v1_3_33]

lemma v2_1_13 : F 2 1 ![1, 3] = 0 := by
  rw [st_1_13]

lemma v2_1_20 : F 2 1 ![2, 0] = 0 := by
  rw [st_1_20]

lemma v2_1_21 : F 2 1 ![2, 1] = 0 := by
  rw [st_1_21]

lemma v2_1_22 : F 2 1 ![2, 2] = 0 := by
  rw [st_1_22]

lemma v2_1_23 : F 2 1 ![2, 3] = 0 := by
  rw [st_1_23]

lemma v2_1_30 : F 2 1 ![3, 0] = 0 := by
  rw [st_1_30]

lemma v2_1_31 : F 2 1 ![3, 1] = 0 := by
  rw [st_1_31]

lemma v2_1_32 : F 2 1 ![3, 2] = 0 := by
  rw [st_1_32]

lemma v2_1_33 : F 2 1 ![3, 3] = 0 := by
  rw [st_1_33]

lemma v2_2_00 : F 2 2 ![0, 0] = 36 := by
  rw [st_2_00]; simp only [v1_2_12, v1_2_13, v1_2_21, v1_2_23, v1_2_31, v1_2_32]

lemma v2_2_01 : F 2 2 ![0, 1] = 66 := by
  rw [st_2_01]; simp only [v1_2_02, v1_2_03, v1_2_12, v1_2_13, v1_2_20, v1_2_21, v1_2_22, v1_2_23, v1_2_30, v1_2_31, v1_2_32, v1_2_33]

lemma v2_2_02 : F 2 2 ![0, 2] = 132 := by
  rw [st_2_02]; simp only [v1_3_01, v1_3_03, v1_3_10, v1_3_11, v1_3_12, v1_3_13, v1_3_21, v1_3_23, v1_3_30, v1_3_31, v1_3_32, v1_3_33]

lemma v2_2_03 : F 2 2 ![0, 3] = 0 := by
  rw [st_2_03]

lemma v2_2_10 : F 2 2 ![1, 0] = 66 := by
  rw [st_2_10]; simp only [v1_2_02, v1_2_03, v1_2_12, v1_2_13, v1_2_20, v1_2_21, v1_2_22, v1_2_23, v1_2_30, v1_2_31, v1_2_32, v1_2_33]

lemma v2_2_11 : F 2 2 ![1, 1] = 36 := by
  rw [st_2_11]; simp only [v1_2_02, v1_2_03, v1_2_20, v1_2_23, v1_2_30, v1_2_32]

lemma v2_2_12 : F 2 2 ![1, 2] = 132 := by
  rw [st_2_12]; simp only [v1_3_00, v1_3_01, v1_3_02, v1_3_03, v1_3_10, v1_3_13, v1_3_20, v1_3_23, v1_3_30, v1_3_31, v1_3_32, v1_3_33]

lemma v2_2_13 : F 2 2 ![1, 3] = 0 := by
  rw [st_2_13]

lemma v2_2_20 : F 2 2 ![2, 0] = 132 := by
  rw [st_2_20]; simp only [v1_3_01, v1_3_03, v1_3_10, v1_3_11, v1_3_12, v1_3_13, v1_3_21, v1_3_23, v1_3_30, v1_3_31, v1_3_32, v1_3_33]

lemma v2_2_21 : F 2 2 ![2, 1] = 132 := by
  rw [st_2_21]; simp only [v1_3_00, v1_3_01, v1_3_02, v1_3_03, v1_3_10, v1_3_13, v1_3_20, v1_3_23, v1_3_30, v1_3_31, v1_3_32, v1_3_33]

lemma v2_2_22 : F 2 2 ![2, 2] = 72 := by
  rw [st_2_22]; simp only [v1_3_01, v1_3_03, v1_3_10, v1_3_13, v1_3_30, v1_3_31]

lemma v2_2_23 : F 2 2 ![2, 3] = 132 := by
  rw [st_2_23]; simp only [v1_4_00, v1_4_01, v1_4_02, v1_4_03, v1_4_10, v1_4_11, v1_4_12, v1_4_13, v1_4_20, v1_4_21, v1_4_30, v1_4_31]

lemma v2_2_30 : F 2 2 ![3, 0] = 0 := by
  rw [st_2_30]

lemma v2_2_31 : F 2 2 ![3, 1] = 0 := by
  rw [st_2_31]

lemma v2_2_32 : F 2 2 ![3, 2] = 0 := by
  rw [st_2_32]

lemma v2_2_33 : F 2 2 ![3, 3] = 0 := by
  rw [st_2_33]

lemma v2_3_00 : F 2 3 ![0, 0] = 72 := by
  rw [st_3_00]; simp only [v1_3_12, v1_3_13, v1_3_21, v1_3_23, v1_3_31, v1_3_32]

lemma v2_3_01 : F 2 3 ![0, 1] = 132 := by
  rw [st_3_01]; simp only [v1_3_02, v1_3_03, v1_3_12, v1_3_13, v1_3_20, v1_3_21, v1_3_22, v1_3_23, v1_3_30, v1_3_31, v1_3_32, v1_3_33]

lemma v2_3_02 : F 2 3 ![0, 2] = 132 := by
  rw [st_3_02]; simp only [v1_3_01, v1_3_03, v1_3_10, v1_3_11, v1_3_12, v1_3_13, v1_3_21, v1_3_23, v1_3_30, v1_3_31, v1_3_32, v1_3_33]

lemma v2_3_03 : F 2 3 ![0, 3] = 132 := by
  rw [st_3_03]; simp only [v1_4_01, v1_4_02, v1_4_10, v1_4_11, v1_4_12, v1_4_13, v1_4_20, v1_4_21, v1_4_22, v1_4_23, v1_4_31, v1_4_32]

lemma v2_3_10 : F 2 3 ![1, 0] = 132 := by
  rw [st_3_10]; simp only [v1_3_02, v1_3_03, v1_3_12, v1_3_13, v1_3_20, v1_3_21, v1_3_22, v1_3_23, v1_3_30, v1_3_31, v1_3_32, v1_3_33]

lemma v2_3_11 : F 2 3 ![1, 1] = 72 := by
  rw [st_3_11]; simp only [v1_3_02, v1_3_03, v1_3_20, v1_3_23, v1_3_30, v1_3_32]

lemma v2_3_12 : F 2 3 ![1, 2] = 132 := by
  rw [st_3_12]; simp only [v1_3_00, v1_3_01, v1_3_02, v1_3_03, v1_3_10, v1_3_13, v1_3_20, v1_3_23, v1_3_30, v1_3_31, v1_3_32, v1_3_33]

lemma v2_3_13 : F 2 3 ![1, 3] = 132 := by
  rw [st_3_13]; simp only [v1_4_00, v1_4_01, v1_4_02, v1_4_03, v1_4_10, v1_4_12, v1_4_20, v1_4_21, v1_4_22, v1_4_23, v1_4_30, v1_4_32]

lemma v2_3_20 : F 2 3 ![2, 0] = 132 := by
  rw [st_3_20]; simp only [v1_3_01, v1_3_03, v1_3_10, v1_3_11, v1_3_12, v1_3_13, v1_3_21, v1_3_23, v1_3_30, v1_3_31, v1_3_32, v1_3_33]

lemma v2_3_21 : F 2 3 ![2, 1] = 132 := by
  rw [st_3_21]; simp only [v1_3_00, v1_3_01, v1_3_02, v1_3_03, v1_3_10, v1_3_13, v1_3_20, v1_3_23, v1_3_30, v1_3_31, v1_3_32, v1_3_33]

lemma v2_3_22 : F 2 3 ![2, 2] = 72 := by
  rw [st_3_22]; simp only [v1_3_01, v1_3_03, v1_3_10, v1_3_13, v1_3_30, v1_3_31]

lemma v2_3_23 : F 2 3 ![2, 3] = 132 := by
  rw [st_3_23]; simp only [v1_4_00, v1_4_01, v1_4_02, v1_4_03, v1_4_10, v1_4_11, v1_4_12, v1_4_13, v1_4_20, v1_4_21, v1_4_30, v1_4_31]

lemma v2_3_30 : F 2 3 ![3, 0] = 132 := by
  rw [st_3_30]; simp only [v1_4_01, v1_4_02, v1_4_10, v1_4_11, v1_4_12, v1_4_13, v1_4_20, v1_4_21, v1_4_22, v1_4_23, v1_4_31, v1_4_32]

lemma v2_3_31 : F 2 3 ![3, 1] = 132 := by
  rw [st_3_31]; simp only [v1_4_00, v1_4_01, v1_4_02, v1_4_03, v1_4_10, v1_4_12, v1_4_20, v1_4_21, v1_4_22, v1_4_23, v1_4_30, v1_4_32]

lemma v2_3_32 : F 2 3 ![3, 2] = 132 := by
  rw [st_3_32]; simp only [v1_4_00, v1_4_01, v1_4_02, v1_4_03, v1_4_10, v1_4_11, v1_4_12, v1_4_13, v1_4_20, v1_4_21, v1_4_30, v1_4_31]

lemma v2_3_33 : F 2 3 ![3, 3] = 72 := by
  rw [st_3_33]; simp only [v1_4_01, v1_4_02, v1_4_10, v1_4_12, v1_4_20, v1_4_21]

lemma v2_4_00 : F 2 4 ![0, 0] = 72 := by
  rw [st_4_00]; simp only [v1_4_12, v1_4_13, v1_4_21, v1_4_23, v1_4_31, v1_4_32]

lemma v2_4_01 : F 2 4 ![0, 1] = 132 := by
  rw [st_4_01]; simp only [v1_4_02, v1_4_03, v1_4_12, v1_4_13, v1_4_20, v1_4_21, v1_4_22, v1_4_23, v1_4_30, v1_4_31, v1_4_32, v1_4_33]

lemma v2_4_02 : F 2 4 ![0, 2] = 132 := by
  rw [st_4_02]; simp only [v1_4_01, v1_4_03, v1_4_10, v1_4_11, v1_4_12, v1_4_13, v1_4_21, v1_4_23, v1_4_30, v1_4_31, v1_4_32, v1_4_33]

lemma v2_4_03 : F 2 4 ![0, 3] = 132 := by
  rw [st_4_03]; simp only [v1_4_01, v1_4_02, v1_4_10, v1_4_11, v1_4_12, v1_4_13, v1_4_20, v1_4_21, v1_4_22, v1_4_23, v1_4_31, v1_4_32]

lemma v2_4_10 : F 2 4 ![1, 0] = 132 := by
  rw [st_4_10]; simp only [v1_4_02, v1_4_03, v1_4_12, v1_4_13, v1_4_20, v1_4_21, v1_4_22, v1_4_23, v1_4_30, v1_4_31, v1_4_32, v1_4_33]

lemma v2_4_11 : F 2 4 ![1, 1] = 72 := by
  rw [st_4_11]; simp only [v1_4_02, v1_4_03, v1_4_20, v1_4_23, v1_4_30, v1_4_32]

lemma v2_4_12 : F 2 4 ![1, 2] = 132 := by
  rw [st_4_12]; simp only [v1_4_00, v1_4_01, v1_4_02, v1_4_03, v1_4_10, v1_4_13, v1_4_20, v1_4_23, v1_4_30, v1_4_31, v1_4_32, v1_4_33]

lemma v2_4_13 : F 2 4 ![1, 3] = 132 := by
  rw [st_4_13]; simp only [v1_4_00, v1_4_01, v1_4_02, v1_4_03, v1_4_10, v1_4_12, v1_4_20, v1_4_21, v1_4_22, v1_4_23, v1_4_30, v1_4_32]

lemma v2_4_20 : F 2 4 ![2, 0] = 132 := by
  rw [st_4_20]; simp only [v1_4_01, v1_4_03, v1_4_10, v1_4_11, v1_4_12, v1_4_13, v1_4_21, v1_4_23, v1_4_30, v1_4_31, v1_4_32, v1_4_33]

lemma v2_4_21 : F 2 4 ![2, 1] = 132 := by
  rw [st_4_21]; simp only [v1_4_00, v1_4_01, v1_4_02, v1_4_03, v1_4_10, v1_4_13, v1_4_20, v1_4_23, v1_4_30, v1_4_31, v1_4_32, v1_4_33]

lemma v2_4_22 : F 2 4 ![2, 2] = 72 := by
  rw [st_4_22]; simp only [v1_4_01, v1_4_03, v1_4_10, v1_4_13, v1_4_30, v1_4_31]

lemma v2_4_23 : F 2 4 ![2, 3] = 132 := by
  rw [st_4_23]; simp only [v1_4_00, v1_4_01, v1_4_02, v1_4_03, v1_4_10, v1_4_11, v1_4_12, v1_4_13, v1_4_20, v1_4_21, v1_4_30, v1_4_31]

lemma v2_4_30 : F 2 4 ![3, 0] = 132 := by
  rw [st_4_30]; simp only [v1_4_01, v1_4_02, v1_4_10, v1_4_11, v1_4_12, v1_4_13, v1_4_20, v1_4_21, v1_4_22, v1_4_23, v1_4_31, v1_4_32]

lemma v2_4_31 : F 2 4 ![3, 1] = 132 := by
  rw [st_4_31]; simp only [v1_4_00, v1_4_01, v1_4_02, v1_4_03, v1_4_10, v1_4_12, v1_4_20, v1_4_21, v1_4_22, v1_4_23, v1_4_30, v1_4_32]

lemma v2_4_32 : F 2 4 ![3, 2] = 132 := by
  rw [st_4_32]; simp only [v1_4_00, v1_4_01, v1_4_02, v1_4_03, v1_4_10, v1_4_11, v1_4_12, v1_4_13, v1_4_20, v1_4_21, v1_4_30, v1_4_31]

lemma v2_4_33 : F 2 4 ![3, 3] = 72 := by
  rw [st_4_33]; simp only [v1_4_01, v1_4_02, v1_4_10, v1_4_12, v1_4_20, v1_4_21]

lemma v3_0_00 : F 3 0 ![0, 0] = 132 := by
  rw [st_0_00]; simp only [v2_1_12, v2_1_13, v2_1_21, v2_1_23, v2_1_31, v2_1_32]

lemma v3_0_01 : F 3 0 ![0, 1] = 732 := by
  rw [st_0_01]; simp only [v2_2_02, v2_2_03, v2_2_12, v2_2_13, v2_2_20, v2_2_21, v2_2_22, v2_2_23, v2_2_30, v2_2_31, v2_2_32, v2_2_33]

lemma v3_0_02 : F 3 0 ![0, 2] = 0 := by
  rw [st_0_02]

lemma v3_0_03 : F 3 0 ![0, 3] = 0 := by
  rw [st_0_03]

lemma v3_0_10 : F 3 0 ![1, 0] = 0 := by
  rw [st_0_10]

lemma v3_0_11 : F 3 0 ![1, 1] = 0 := by
  rw [st_0_11]

lemma v3_0_12 : F 3 0 ![1, 2] = 0 := by
  rw [st_0_12]

lemma v3_0_13 : F 3 0 ![1, 3] = 0 := by
  rw [st_0_13]

lemma v3_0_20 : F 3 0 ![2, 0] = 0 := by
  rw [st_0_20]

lemma v3_0_21 : F 3 0 ![2, 1] = 0 := by
  rw [st_0_21]

lemma v3_0_22 : F 3 0 ![2, 2] = 0 := by
  rw [st_0_22]

lemma v3_0_23 : F 3 0 ![2, 3] = 0 := by
  rw [st_0_23]

lemma v3_0_30 : F 3 0 ![3, 0] = 0 := by
  rw [st_0_30]

lemma v3_0_31 : F 3 0 ![3, 1] = 0 := by
  rw [st_0_31]

lemma v3_0_32 : F 3 0 ![3, 2] = 0 := by
  rw [st_0_32]

lemma v3_0_33 : F 3 0 ![3, 3] = 0 := by
  rw [st_0_33]

lemma v3_1_00 : F 3 1 ![0, 0] = 132 := by
  rw [st_1_00]; simp only [v2_1_12, v2_1_13, v2_1_21, v2_1_23, v2_1_31, v2_1_32]

lemma v3_1_01 : F 3 1 ![0, 1] = 732 := by
  rw [st_1_01]; simp only [v2_2_02, v2_2_03, v2_2_12, v2_2_13, v2_2_20, v2_2_21, v2_2_22, v2_2_23, v2_2_30, v2_2_31, v2_2_32, v2_2_33]

lemma v3_1_02 : F 3 1 ![0, 2] = 0 := by
  rw [st_1_02]

lemma v3_1_03 : F 3 1 ![0, 3] = 0 := by
  rw [st_1_03]

lemma v3_1_10 : F 3 1 ![1, 0] = 732 := by
  rw [st_1_10]; simp only [v2_2_02, v2_2_03, v2_2_12, v2_2_13, v2_2_20, v2_2_21, v2_2_22, v2_2_23, v2_2_30, v2_2_31, v2_2_32, v2_2_33]

lemma v3_1_11 : F 3 1 ![1, 1] = 396 := by
  rw [st_1_11]; simp only [v2_2_02, v2_2_03, v2_2_20, v2_2_23, v2_2_30, v2_2_32]

lemma v3_1_12 : F 3 1 ![1, 2] = 1464 := by
  rw [st_1_12]; simp only [v2_3_00, v2_3_01, v2_3_02, v2_3_03, v2_3_10, v2_3_13, v2_3_20, v2_3_23, v2_3_30, v2_3_31, v2_3_32, v2_3_33]

lemma v3_1_13 : F 3 1 ![1, 3] = 0 := by
  rw [st_1_13]

lemma v3_1_20 : F 3 1 ![2, 0] = 0 := by
  rw [st_1_20]

lemma v3_1_21 : F 3 1 ![2, 1] = 0 := by
  rw [st_1_21]

lemma v3_1_22 : F 3 1 ![2, 2] = 0 := by
  rw [st_1_22]

lemma v3_1_23 : F 3 1 ![2, 3] = 0 := by
  rw [st_1_23]

lemma v3_1_30 : F 3 1 ![3, 0] = 0 := by
  rw [st_1_30]

lemma v3_1_31 : F 3 1 ![3, 1] = 0 := by
  rw [st_1_31]

lemma v3_1_32 : F 3 1 ![3, 2] = 0 := by
  rw [st_1_32]

lemma v3_1_33 : F 3 1 ![3, 3] = 0 := by
  rw [st_1_33]

lemma v3_2_00 : F 3 2 ![0, 0] = 396 := by
  rw [st_2_00]; simp only [v2_2_12, v2_2_13, v2_2_21, v2_2_23, v2_2_31, v2_2_32]

lemma v3_2_01 : F 3 2 ![0, 1] = 732 := by
  rw [st_2_01]; simp only [v2_2_02, v2_2_03, v2_2_12, v2_2_13, v2_2_20, v2_2_21, v2_2_22, v2_2_23, v2_2_30, v2_2_31, v2_2_32, v2_2_33]

lemma v3_2_02 : F 3 2 ![0, 2] = 1464 := by
  rw [st_2_02]; simp only [v2_3_01, v2_3_03, v2_3_10, v2_3_11, v2_3_12, v2_3_13, v2_3_21, v2_3_23, v2_3_30, v2_3_31, v2_3_32, v2_3_33]

lemma v3_2_03 : F 3 2 ![0, 3] = 0 := by
  rw [st_2_03]

lemma v3_2_10 : F 3 2 ![1, 0] = 732 := by
  rw [st_2_10]; simp only [v2_2_02, v2_2_03, v2_2_12, v2_2_13, v2_2_20, v2_2_21, v2_2_22, v2_2_23, v2_2_30, v2_2_31, v2_2_32, v2_2_33]

lemma v3_2_11 : F 3 2 ![1, 1] = 396 := by
  rw [st_2_11]; simp only [v2_2_02, v2_2_03, v2_2_20, v2_2_23, v2_2_30, v2_2_32]

lemma v3_2_12 : F 3 2 ![1, 2] = 1464 := by
  rw [st_2_12]; simp only [v2_3_00, v2_3_01, v2_3_02, v2_3_03, v2_3_10, v2_3_13, v2_3_20, v2_3_23, v2_3_30, v2_3_31, v2_3_32, v2_3_33]

lemma v3_2_13 : F 3 2 ![1, 3] = 0 := by
  rw [st_2_13]

lemma v3_2_20 : F 3 2 ![2, 0] = 1464 := by
  rw [st_2_20]; simp only [v2_3_01, v2_3_03, v2_3_10, v2_3_11, v2_3_12, v2_3_13, v2_3_21, v2_3_23, v2_3_30, v2_3_31, v2_3_32, v2_3_33]

lemma v3_2_21 : F 3 2 ![2, 1] = 1464 := by
  rw [st_2_21]; simp only [v2_3_00, v2_3_01, v2_3_02, v2_3_03, v2_3_10, v2_3_13, v2_3_20, v2_3_23, v2_3_30, v2_3_31, v2_3_32, v2_3_33]

lemma v3_2_22 : F 3 2 ![2, 2] = 792 := by
  rw [st_2_22]; simp only [v2_3_01, v2_3_03, v2_3_10, v2_3_13, v2_3_30, v2_3_31]

lemma v3_2_23 : F 3 2 ![2, 3] = 1464 := by
  rw [st_2_23]; simp only [v2_4_00, v2_4_01, v2_4_02, v2_4_03, v2_4_10, v2_4_11, v2_4_12, v2_4_13, v2_4_20, v2_4_21, v2_4_30, v2_4_31]

lemma v3_2_30 : F 3 2 ![3, 0] = 0 := by
  rw [st_2_30]

lemma v3_2_31 : F 3 2 ![3, 1] = 0 := by
  rw [st_2_31]

lemma v3_2_32 : F 3 2 ![3, 2] = 0 := by
  rw [st_2_32]

lemma v3_2_33 : F 3 2 ![3, 3] = 0 := by
  rw [st_2_33]

lemma v3_3_00 : F 3 3 ![0, 0] = 792 := by
  rw [st_3_00]; simp only [v2_3_12, v2_3_13, v2_3_21, v2_3_23, v2_3_31, v2_3_32]

lemma v3_3_01 : F 3 3 ![0, 1] = 1464 := by
  rw [st_3_01]; simp only [v2_3_02, v2_3_03, v2_3_12, v2_3_13, v2_3_20, v2_3_21, v2_3_22, v2_3_23, v2_3_30, v2_3_31, v2_3_32, v2_3_33]

lemma v3_3_02 : F 3 3 ![0, 2] = 1464 := by
  rw [st_3_02]; simp only [v2_3_01, v2_3_03, v2_3_10, v2_3_11, v2_3_12, v2_3_13, v2_3_21, v2_3_23, v2_3_30, v2_3_31, v2_3_32, v2_3_33]

lemma v3_3_03 : F 3 3 ![0, 3] = 1464 := by
  rw [st_3_03]; simp only [v2_4_01, v2_4_02, v2_4_10, v2_4_11, v2_4_12, v2_4_13, v2_4_20, v2_4_21, v2_4_22, v2_4_23, v2_4_31, v2_4_32]

lemma v3_3_10 : F 3 3 ![1, 0] = 1464 := by
  rw [st_3_10]; simp only [v2_3_02, v2_3_03, v2_3_12, v2_3_13, v2_3_20, v2_3_21, v2_3_22, v2_3_23, v2_3_30, v2_3_31, v2_3_32, v2_3_33]

lemma v3_3_11 : F 3 3 ![1, 1] = 792 := by
  rw [st_3_11]; simp only [v2_3_02, v2_3_03, v2_3_20, v2_3_23, v2_3_30, v2_3_32]

lemma v3_3_12 : F 3 3 ![1, 2] = 1464 := by
  rw [st_3_12]; simp only [v2_3_00, v2_3_01, v2_3_02, v2_3_03, v2_3_10, v2_3_13, v2_3_20, v2_3_23, v2_3_30, v2_3_31, v2_3_32, v2_3_33]

lemma v3_3_13 : F 3 3 ![1, 3] = 1464 := by
  rw [st_3_13]; simp only [v2_4_00, v2_4_01, v2_4_02, v2_4_03, v2_4_10, v2_4_12, v2_4_20, v2_4_21, v2_4_22, v2_4_23, v2_4_30, v2_4_32]

lemma v3_3_20 : F 3 3 ![2, 0] = 1464 := by
  rw [st_3_20]; simp only [v2_3_01, v2_3_03, v2_3_10, v2_3_11, v2_3_12, v2_3_13, v2_3_21, v2_3_23, v2_3_30, v2_3_31, v2_3_32, v2_3_33]

lemma v3_3_21 : F 3 3 ![2, 1] = 1464 := by
  rw [st_3_21]; simp only [v2_3_00, v2_3_01, v2_3_02, v2_3_03, v2_3_10, v2_3_13, v2_3_20, v2_3_23, v2_3_30, v2_3_31, v2_3_32, v2_3_33]

lemma v3_3_22 : F 3 3 ![2, 2] = 792 := by
  rw [st_3_22]; simp only [v2_3_01, v2_3_03, v2_3_10, v2_3_13, v2_3_30, v2_3_31]

lemma v3_3_23 : F 3 3 ![2, 3] = 1464 := by
  rw [st_3_23]; simp only [v2_4_00, v2_4_01, v2_4_02, v2_4_03, v2_4_10, v2_4_11, v2_4_12, v2_4_13, v2_4_20, v2_4_21, v2_4_30, v2_4_31]

lemma v3_3_30 : F 3 3 ![3, 0] = 1464 := by
  rw [st_3_30]; simp only [v2_4_01, v2_4_02, v2_4_10, v2_4_11, v2_4_12, v2_4_13, v2_4_20, v2_4_21, v2_4_22, v2_4_23, v2_4_31, v2_4_32]

lemma v3_3_31 : F 3 3 ![3, 1] = 1464 := by
  rw [st_3_31]; simp only [v2_4_00, v2_4_01, v2_4_02, v2_4_03, v2_4_10, v2_4_12, v2_4_20, v2_4_21, v2_4_22, v2_4_23, v2_4_30, v2_4_32]

lemma v3_3_32 : F 3 3 ![3, 2] = 1464 := by
  rw [st_3_32]; simp only [v2_4_00, v2_4_01, v2_4_02, v2_4_03, v2_4_10, v2_4_11, v2_4_12, v2_4_13, v2_4_20, v2_4_21, v2_4_30, v2_4_31]

lemma v3_3_33 : F 3 3 ![3, 3] = 792 := by
  rw [st_3_33]; simp only [v2_4_01, v2_4_02, v2_4_10, v2_4_12, v2_4_20, v2_4_21]

lemma v3_4_00 : F 3 4 ![0, 0] = 792 := by
  rw [st_4_00]; simp only [v2_4_12, v2_4_13, v2_4_21, v2_4_23, v2_4_31, v2_4_32]

lemma v3_4_01 : F 3 4 ![0, 1] = 1464 := by
  rw [st_4_01]; simp only [v2_4_02, v2_4_03, v2_4_12, v2_4_13, v2_4_20, v2_4_21, v2_4_22, v2_4_23, v2_4_30, v2_4_31, v2_4_32, v2_4_33]

lemma v3_4_02 : F 3 4 ![0, 2] = 1464 := by
  rw [st_4_02]; simp only [v2_4_01, v2_4_03, v2_4_10, v2_4_11, v2_4_12, v2_4_13, v2_4_21, v2_4_23, v2_4_30, v2_4_31, v2_4_32, v2_4_33]

lemma v3_4_03 : F 3 4 ![0, 3] = 1464 := by
  rw [st_4_03]; simp only [v2_4_01, v2_4_02, v2_4_10, v2_4_11, v2_4_12, v2_4_13, v2_4_20, v2_4_21, v2_4_22, v2_4_23, v2_4_31, v2_4_32]

lemma v3_4_10 : F 3 4 ![1, 0] = 1464 := by
  rw [st_4_10]; simp only [v2_4_02, v2_4_03, v2_4_12, v2_4_13, v2_4_20, v2_4_21, v2_4_22, v2_4_23, v2_4_30, v2_4_31, v2_4_32, v2_4_33]

lemma v3_4_11 : F 3 4 ![1, 1] = 792 := by
  rw [st_4_11]; simp only [v2_4_02, v2_4_03, v2_4_20, v2_4_23, v2_4_30, v2_4_32]

lemma v3_4_12 : F 3 4 ![1, 2] = 1464 := by
  rw [st_4_12]; simp only [v2_4_00, v2_4_01, v2_4_02, v2_4_03, v2_4_10, v2_4_13, v2_4_20, v2_4_23, v2_4_30, v2_4_31, v2_4_32, v2_4_33]

lemma v3_4_13 : F 3 4 ![1, 3] = 1464 := by
  rw [st_4_13]; simp only [v2_4_00, v2_4_01, v2_4_02, v2_4_03, v2_4_10, v2_4_12, v2_4_20, v2_4_21, v2_4_22, v2_4_23, v2_4_30, v2_4_32]

lemma v3_4_20 : F 3 4 ![2, 0] = 1464 := by
  rw [st_4_20]; simp only [v2_4_01, v2_4_03, v2_4_10, v2_4_11, v2_4_12, v2_4_13, v2_4_21, v2_4_23, v2_4_30, v2_4_31, v2_4_32, v2_4_33]

lemma v3_4_21 : F 3 4 ![2, 1] = 1464 := by
  rw [st_4_21]; simp only [v2_4_00, v2_4_01, v2_4_02, v2_4_03, v2_4_10, v2_4_13, v2_4_20, v2_4_23, v2_4_30, v2_4_31, v2_4_32, v2_4_33]

lemma v3_4_22 : F 3 4 ![2, 2] = 792 := by
  rw [st_4_22]; simp only [v2_4_01, v2_4_03, v2_4_10, v2_4_13, v2_4_30, v2_4_31]

lemma v3_4_23 : F 3 4 ![2, 3] = 1464 := by
  rw [st_4_23]; simp only [v2_4_00, v2_4_01, v2_4_02, v2_4_03, v2_4_10, v2_4_11, v2_4_12, v2_4_13, v2_4_20, v2_4_21, v2_4_30, v2_4_31]

lemma v3_4_30 : F 3 4 ![3, 0] = 1464 := by
  rw [st_4_30]; simp only [v2_4_01, v2_4_02, v2_4_10, v2_4_11, v2_4_12, v2_4_13, v2_4_20, v2_4_21, v2_4_22, v2_4_23, v2_4_31, v2_4_32]

lemma v3_4_31 : F 3 4 ![3, 1] = 1464 := by
  rw [st_4_31]; simp only [v2_4_00, v2_4_01, v2_4_02, v2_4_03, v2_4_10, v2_4_12, v2_4_20, v2_4_21, v2_4_22, v2_4_23, v2_4_30, v2_4_32]

lemma v3_4_32 : F 3 4 ![3, 2] = 1464 := by
  rw [st_4_32]; simp only [v2_4_00, v2_4_01, v2_4_02, v2_4_03, v2_4_10, v2_4_11, v2_4_12, v2_4_13, v2_4_20, v2_4_21, v2_4_30, v2_4_31]

lemma v3_4_33 : F 3 4 ![3, 3] = 792 := by
  rw [st_4_33]; simp only [v2_4_01, v2_4_02, v2_4_10, v2_4_12, v2_4_20, v2_4_21]

/-- The defect of the recurrence for the counts from a given state. -/
def D (m N : ℕ) (r : R) : ℤ := (F (m + 3) N r : ℤ) - ((10 : ℤ) * (F (m + 2) N r : ℤ) + (12 : ℤ) * (F (m + 1) N r : ℤ))

lemma D_succ (m N : ℕ) (r : R) : D (m + 1) N r = if rowOK N r ∧ hz r then ∑ s : R,
      (if adj r s then D m (newN N r) s else 0) else 0 := by
  unfold D
  rw [show m + 1 + 1 = (m + 1) + 1 by omega, show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 3 = (m + 3) + 1 by omega]
  rw [F_succ (m + 1), F_succ (m + 2), F_succ (m + 3)]
  split_ifs with h
  · push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> push_cast <;> ring
  · simp

lemma d0_0_00 : D 0 0 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_00, v2_0_00, v3_0_00]; norm_num

lemma d0_0_01 : D 0 0 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_01, v2_0_01, v3_0_01]; norm_num

lemma d0_0_02 : D 0 0 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_02, v2_0_02, v3_0_02]; norm_num

lemma d0_0_03 : D 0 0 ![0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_03, v2_0_03, v3_0_03]; norm_num

lemma d0_0_10 : D 0 0 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_10, v2_0_10, v3_0_10]; norm_num

lemma d0_0_11 : D 0 0 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_11, v2_0_11, v3_0_11]; norm_num

lemma d0_0_12 : D 0 0 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_12, v2_0_12, v3_0_12]; norm_num

lemma d0_0_13 : D 0 0 ![1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_13, v2_0_13, v3_0_13]; norm_num

lemma d0_0_20 : D 0 0 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_20, v2_0_20, v3_0_20]; norm_num

lemma d0_0_21 : D 0 0 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_21, v2_0_21, v3_0_21]; norm_num

lemma d0_0_22 : D 0 0 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_22, v2_0_22, v3_0_22]; norm_num

lemma d0_0_23 : D 0 0 ![2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_23, v2_0_23, v3_0_23]; norm_num

lemma d0_0_30 : D 0 0 ![3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_30, v2_0_30, v3_0_30]; norm_num

lemma d0_0_31 : D 0 0 ![3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_31, v2_0_31, v3_0_31]; norm_num

lemma d0_0_32 : D 0 0 ![3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_32, v2_0_32, v3_0_32]; norm_num

lemma d0_0_33 : D 0 0 ![3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_33, v2_0_33, v3_0_33]; norm_num

lemma d0_1_00 : D 0 1 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_00, v2_1_00, v3_1_00]; norm_num

lemma d0_1_01 : D 0 1 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_01, v2_1_01, v3_1_01]; norm_num

lemma d0_1_02 : D 0 1 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_02, v2_1_02, v3_1_02]; norm_num

lemma d0_1_03 : D 0 1 ![0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_03, v2_1_03, v3_1_03]; norm_num

lemma d0_1_10 : D 0 1 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_10, v2_1_10, v3_1_10]; norm_num

lemma d0_1_11 : D 0 1 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_11, v2_1_11, v3_1_11]; norm_num

lemma d0_1_12 : D 0 1 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_12, v2_1_12, v3_1_12]; norm_num

lemma d0_1_13 : D 0 1 ![1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_13, v2_1_13, v3_1_13]; norm_num

lemma d0_1_20 : D 0 1 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_20, v2_1_20, v3_1_20]; norm_num

lemma d0_1_21 : D 0 1 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_21, v2_1_21, v3_1_21]; norm_num

lemma d0_1_22 : D 0 1 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_22, v2_1_22, v3_1_22]; norm_num

lemma d0_1_23 : D 0 1 ![2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_23, v2_1_23, v3_1_23]; norm_num

lemma d0_1_30 : D 0 1 ![3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_30, v2_1_30, v3_1_30]; norm_num

lemma d0_1_31 : D 0 1 ![3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_31, v2_1_31, v3_1_31]; norm_num

lemma d0_1_32 : D 0 1 ![3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_32, v2_1_32, v3_1_32]; norm_num

lemma d0_1_33 : D 0 1 ![3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_33, v2_1_33, v3_1_33]; norm_num

lemma d0_2_00 : D 0 2 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_00, v2_2_00, v3_2_00]; norm_num

lemma d0_2_01 : D 0 2 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_01, v2_2_01, v3_2_01]; norm_num

lemma d0_2_02 : D 0 2 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_02, v2_2_02, v3_2_02]; norm_num

lemma d0_2_03 : D 0 2 ![0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_03, v2_2_03, v3_2_03]; norm_num

lemma d0_2_10 : D 0 2 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_10, v2_2_10, v3_2_10]; norm_num

lemma d0_2_11 : D 0 2 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_11, v2_2_11, v3_2_11]; norm_num

lemma d0_2_12 : D 0 2 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_12, v2_2_12, v3_2_12]; norm_num

lemma d0_2_13 : D 0 2 ![1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_13, v2_2_13, v3_2_13]; norm_num

lemma d0_2_20 : D 0 2 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_20, v2_2_20, v3_2_20]; norm_num

lemma d0_2_21 : D 0 2 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_21, v2_2_21, v3_2_21]; norm_num

lemma d0_2_22 : D 0 2 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_22, v2_2_22, v3_2_22]; norm_num

lemma d0_2_23 : D 0 2 ![2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_23, v2_2_23, v3_2_23]; norm_num

lemma d0_2_30 : D 0 2 ![3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_30, v2_2_30, v3_2_30]; norm_num

lemma d0_2_31 : D 0 2 ![3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_31, v2_2_31, v3_2_31]; norm_num

lemma d0_2_32 : D 0 2 ![3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_32, v2_2_32, v3_2_32]; norm_num

lemma d0_2_33 : D 0 2 ![3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_33, v2_2_33, v3_2_33]; norm_num

lemma d0_3_00 : D 0 3 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_00, v2_3_00, v3_3_00]; norm_num

lemma d0_3_01 : D 0 3 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_01, v2_3_01, v3_3_01]; norm_num

lemma d0_3_02 : D 0 3 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_02, v2_3_02, v3_3_02]; norm_num

lemma d0_3_03 : D 0 3 ![0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_03, v2_3_03, v3_3_03]; norm_num

lemma d0_3_10 : D 0 3 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_10, v2_3_10, v3_3_10]; norm_num

lemma d0_3_11 : D 0 3 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_11, v2_3_11, v3_3_11]; norm_num

lemma d0_3_12 : D 0 3 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_12, v2_3_12, v3_3_12]; norm_num

lemma d0_3_13 : D 0 3 ![1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_13, v2_3_13, v3_3_13]; norm_num

lemma d0_3_20 : D 0 3 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_20, v2_3_20, v3_3_20]; norm_num

lemma d0_3_21 : D 0 3 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_21, v2_3_21, v3_3_21]; norm_num

lemma d0_3_22 : D 0 3 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_22, v2_3_22, v3_3_22]; norm_num

lemma d0_3_23 : D 0 3 ![2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_23, v2_3_23, v3_3_23]; norm_num

lemma d0_3_30 : D 0 3 ![3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_30, v2_3_30, v3_3_30]; norm_num

lemma d0_3_31 : D 0 3 ![3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_31, v2_3_31, v3_3_31]; norm_num

lemma d0_3_32 : D 0 3 ![3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_32, v2_3_32, v3_3_32]; norm_num

lemma d0_3_33 : D 0 3 ![3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_33, v2_3_33, v3_3_33]; norm_num

lemma d0_4_00 : D 0 4 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_00, v2_4_00, v3_4_00]; norm_num

lemma d0_4_01 : D 0 4 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_01, v2_4_01, v3_4_01]; norm_num

lemma d0_4_02 : D 0 4 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_02, v2_4_02, v3_4_02]; norm_num

lemma d0_4_03 : D 0 4 ![0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_03, v2_4_03, v3_4_03]; norm_num

lemma d0_4_10 : D 0 4 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_10, v2_4_10, v3_4_10]; norm_num

lemma d0_4_11 : D 0 4 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_11, v2_4_11, v3_4_11]; norm_num

lemma d0_4_12 : D 0 4 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_12, v2_4_12, v3_4_12]; norm_num

lemma d0_4_13 : D 0 4 ![1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_13, v2_4_13, v3_4_13]; norm_num

lemma d0_4_20 : D 0 4 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_20, v2_4_20, v3_4_20]; norm_num

lemma d0_4_21 : D 0 4 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_21, v2_4_21, v3_4_21]; norm_num

lemma d0_4_22 : D 0 4 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_22, v2_4_22, v3_4_22]; norm_num

lemma d0_4_23 : D 0 4 ![2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_23, v2_4_23, v3_4_23]; norm_num

lemma d0_4_30 : D 0 4 ![3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_30, v2_4_30, v3_4_30]; norm_num

lemma d0_4_31 : D 0 4 ![3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_31, v2_4_31, v3_4_31]; norm_num

lemma d0_4_32 : D 0 4 ![3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_32, v2_4_32, v3_4_32]; norm_num

lemma d0_4_33 : D 0 4 ![3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_33, v2_4_33, v3_4_33]; norm_num

lemma eR (q : R) : q = ![q 0, q 1] := by ext j; fin_cases j <;> rfl

lemma Dz_0 (r : R) : D 0 0 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1
  fin_cases b0 <;> fin_cases b1
  exacts [d0_0_00, d0_0_01, d0_0_02, d0_0_03, d0_0_10, d0_0_11, d0_0_12, d0_0_13, d0_0_20, d0_0_21, d0_0_22, d0_0_23, d0_0_30, d0_0_31, d0_0_32, d0_0_33]

lemma Dz_1 (r : R) : D 0 1 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1
  fin_cases b0 <;> fin_cases b1
  exacts [d0_1_00, d0_1_01, d0_1_02, d0_1_03, d0_1_10, d0_1_11, d0_1_12, d0_1_13, d0_1_20, d0_1_21, d0_1_22, d0_1_23, d0_1_30, d0_1_31, d0_1_32, d0_1_33]

lemma Dz_2 (r : R) : D 0 2 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1
  fin_cases b0 <;> fin_cases b1
  exacts [d0_2_00, d0_2_01, d0_2_02, d0_2_03, d0_2_10, d0_2_11, d0_2_12, d0_2_13, d0_2_20, d0_2_21, d0_2_22, d0_2_23, d0_2_30, d0_2_31, d0_2_32, d0_2_33]

lemma Dz_3 (r : R) : D 0 3 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1
  fin_cases b0 <;> fin_cases b1
  exacts [d0_3_00, d0_3_01, d0_3_02, d0_3_03, d0_3_10, d0_3_11, d0_3_12, d0_3_13, d0_3_20, d0_3_21, d0_3_22, d0_3_23, d0_3_30, d0_3_31, d0_3_32, d0_3_33]

lemma Dz_4 (r : R) : D 0 4 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1
  fin_cases b0 <;> fin_cases b1
  exacts [d0_4_00, d0_4_01, d0_4_02, d0_4_03, d0_4_10, d0_4_11, d0_4_12, d0_4_13, d0_4_20, d0_4_21, d0_4_22, d0_4_23, d0_4_30, d0_4_31, d0_4_32, d0_4_33]

lemma D_zero (N : ℕ) (r : R) (hN : N ≤ 4) : D 0 N r = 0 := by
  interval_cases N
  exacts [Dz_0 r, Dz_1 r, Dz_2 r, Dz_3 r, Dz_4 r]

lemma rowsup_le (r : R) : rowsup r ≤ 4 := Finset.sup_le fun j _ => by have := (r j).isLt; omega

lemma newN_le (N : ℕ) (r : R) (hN : N ≤ 4) : newN N r ≤ 4 := max_le hN (rowsup_le r)

lemma D_all (m : ℕ) : ∀ N r, N ≤ 4 → D m N r = 0 := by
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

theorem a_rec (m : ℕ) : (a (m + 3) : ℤ) = (10 : ℤ) * (a (m + 2) : ℤ) + (12 : ℤ) * (a (m + 1) : ℤ) := by
  have h1 : (a (m + 1) : ℤ) = ∑ r : R, (F (m + 1) 0 r : ℤ) := by
    rw [show m + 1 = (m + 1) from rfl, a_eq]; push_cast; rfl
  have h2 : (a (m + 2) : ℤ) = ∑ r : R, (F (m + 2) 0 r : ℤ) := by
    rw [show m + 2 = (m + 2) from rfl, a_eq]; push_cast; rfl
  have h3 : (a (m + 3) : ℤ) = ∑ r : R, (F (m + 3) 0 r : ℤ) := by
    rw [show m + 3 = (m + 3) from rfl, a_eq]; push_cast; rfl
  rw [h3, h2, h1]
  have hf : ∀ r, (F (m + 3) 0 r : ℤ) = (10 : ℤ) * (F (m + 2) 0 r : ℤ) + (12 : ℤ) * (F (m + 1) 0 r : ℤ) := fun r => by
    have := D_all m 0 r (by norm_num); unfold D at this; linarith
  simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma a0 : a 0 = 2 := by
  rw [a_eq, sumL]; simp only [v0_0_00, v0_0_01, v0_0_02, v0_0_03, v0_0_10, v0_0_11, v0_0_12, v0_0_13, v0_0_20, v0_0_21, v0_0_22, v0_0_23, v0_0_30, v0_0_31, v0_0_32, v0_0_33]

lemma a1 : a 1 = 7 := by
  rw [a_eq, sumL]; simp only [v1_0_00, v1_0_01, v1_0_02, v1_0_03, v1_0_10, v1_0_11, v1_0_12, v1_0_13, v1_0_20, v1_0_21, v1_0_22, v1_0_23, v1_0_30, v1_0_31, v1_0_32, v1_0_33]

lemma a2 : a 2 = 78 := by
  rw [a_eq, sumL]; simp only [v2_0_00, v2_0_01, v2_0_02, v2_0_03, v2_0_10, v2_0_11, v2_0_12, v2_0_13, v2_0_20, v2_0_21, v2_0_22, v2_0_23, v2_0_30, v2_0_31, v2_0_32, v2_0_33]

lemma a3 : a 3 = 864 := by
  rw [a_eq, sumL]; simp only [v3_0_00, v3_0_01, v3_0_02, v3_0_03, v3_0_10, v3_0_11, v3_0_12, v3_0_13, v3_0_20, v3_0_21, v3_0_22, v3_0_23, v3_0_30, v3_0_31, v3_0_32, v3_0_33]

lemma a_rec_at (m : ℕ) : (a (m + 3) : ℤ) = (10 : ℤ) * (a (m + 2) : ℤ) + (12 : ℤ) * (a (m + 1) : ℤ) := by
  have h := a_rec (m + 0)
  simp only [show m + 0 + 3 = m + 3 by omega, show m + 0 + 2 = m + 2 by omega, show m + 0 + 1 = m + 1 by omega] at h
  exact h
lemma hs : (√37) ^ 2 = 37 := Real.sq_sqrt (by norm_num)

lemma dv (x : ℝ) : x / (6 * √37) = x * √37 / 222 := by
  have hp : 0 < √37 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (-6 * x) * hs

noncomputable def S (n : ℕ) : ℝ := ((5 - Real.sqrt 37) ^ n * (-11 + 2 * Real.sqrt 37) +
    (5 + Real.sqrt 37) ^ n * (11 + 2 * Real.sqrt 37)) / (6 * Real.sqrt 37)

lemma S_rec (n : ℕ) : S (n + 2) = (10 : ℝ) * S (n + 1) + (12 : ℝ) * S (n + 0) := by
  unfold S
  simp only [dv]
  linear_combination (((5 - √37) ^ n)*(√37)^2/111 - 11*((5 - √37) ^ n)*(√37)/222 + ((5 + √37) ^ n)*(√37)^2/111 + 11*((5 + √37) ^ n)*(√37)/222) * hs

lemma S1 : S 1 = 7 := by
  unfold S; simp only [dv]; linear_combination (7/37) * hs

lemma S2 : S 2 = 78 := by
  unfold S; simp only [dv]; linear_combination (2*(√37)^2/111 + 78/37) * hs

lemma binet (n : ℕ) (hn : 1 ≤ n) : (a n : ℝ) = S n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · rw [S1]; exact_mod_cast a1
      · rw [S2]; exact_mod_cast a2
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hr := congrArg (Int.cast : ℤ → ℝ) (a_rec_at m)
      push_cast at hr
      have hS := S_rec (m + 1)
      simp only [show m + 1 + 0 = m + 1 by omega, show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega] at hS
      rw [hr, ih (m + 2) (by omega) (by omega), ih (m + 1) (by omega) (by omega), hS]

open PowerSeries in
theorem full :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - 10 * X - 12 * X ^ 2) = X * (7 + 8 * X) ∧
    ∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
      ((5 - Real.sqrt 37) ^ n * (-11 + 2 * Real.sqrt 37) +
        (5 + Real.sqrt 37) ^ n * (11 + 2 * Real.sqrt 37)) / (6 * Real.sqrt 37) := by
  refine ⟨?_, fun n hn => binet n hn⟩
  set b := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hb
  have hL : b * (1 - 10 * X - 12 * X ^ 2) = b + C (-10 : ℚ) * (b * X ^ 1) + C (-12 : ℚ) * (b * X ^ 2) := by
    simp only [map_neg, map_ofNat]; ring
  have hR : (X * (7 + 8 * X) : PowerSeries ℚ) = C (7 : ℚ) * X ^ 1 + C (8 : ℚ) * X ^ 2 := by
    simp only [map_ofNat]; ring
  rw [hL, hR]
  ext c
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', hb, coeff_mk, coeff_C]
  rcases Nat.lt_or_ge c 3 with h | h
  · interval_cases c <;> simp [a1, a2] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, c = m + 3 := ⟨c - 3, by omega⟩
    have hr := congrArg (Int.cast : ℤ → ℚ) (a_rec_at (m + 0))
    push_cast at hr
    simp only [show m + 0 + 3 = m + 3 by omega, show m + 0 + 2 = m + 2 by omega, show m + 0 + 1 = m + 1 by omega] at hr
    simp (disch := omega) only [if_pos, if_neg, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
    linarith

end OMA.P_oeis_a210406

theorem OMA.solution : type_of% @OMA.S_oeis_a210406.main := OMA.P_oeis_a210406.full
