import OMAStatements.S_oeis_a204624
import Mathlib

/-!
# oeis-a204624: counting the arrays row by row

Values are introduced in row-major order exactly when every entry is at most the number of values
used before it (`nvo_iff`), and that number is carried from row to row. The other conditions
involve one row or two consecutive rows. So `F m N r`, the number of ways to complete a top row
`r` with `m` more rows when `N` values were used above, satisfies a linear recursion over the next
row. The defect of the recurrence vanishes for `m = 0` (computed for all states) and satisfies the
same recursion, so it vanishes identically. Summing over the top row gives the recurrence for `a`,
and the stated formulas follow.
-/

namespace OMA.P_oeis_a204624

open OMA.S_oeis_a204624

abbrev R := Fin 3 → Fin 3

/-- One more than the largest value of row `r`. -/
def rowsup (r : R) : ℕ := Finset.univ.sup fun j => (r j : ℕ) + 1

/-- One more than the largest value among the cells of row `r` before column `j`. -/
def rowpre (r : R) (j : Fin 3) : ℕ := (Finset.univ.filter (· < j)).sup fun j' => (r j' : ℕ) + 1

/-- One more than the largest value in the rows before row `i`. -/
def NR {n : ℕ} (x : Fin n → R) (i : Fin n) : ℕ :=
  (Finset.univ.filter (· < i)).sup fun i' => rowsup (x i')

lemma le_rowsup (r : R) (j : Fin 3) : (r j : ℕ) + 1 ≤ rowsup r :=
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
    have key : ∀ p : ℕ, ∀ i : Fin n, ∀ j : Fin 3, (i : ℕ) * 3 + j = p → ∀ v : ℕ,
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
          · obtain ⟨i'', j'', hlt2, he⟩ := ih ((i' : ℕ) * 3 + j')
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
          · obtain ⟨i'', j'', hlt2, he⟩ := ih ((i : ℕ) * 3 + j')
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
def adj (r s : R) : Prop := ∀ j j' : Fin 3, j'.val = j.val + 1 → (r j ≠ s j' ∨ r j' ≠ s j)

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
  unfold BlocksOK hz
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
    ∑ s : R, g s = ∑ y0 : Fin 3, ∑ y1 : Fin 3, ∑ y2 : Fin 3, g ![y0, y1, y2] := by
  let e : Fin 3 × Fin 3 × Fin 3 ≃ R :=
    ⟨fun q => ![q.1, q.2.1, q.2.2], fun f => (f 0, f 1, f 2), fun q => by simp,
      fun f => by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

lemma sumL {M : Type*} [AddCommMonoid M] (g : R → M) : ∑ s : R, g s = g ![0, 0, 0] + g ![0, 0, 1] + g ![0, 0, 2] + g ![0, 1, 0] + g ![0, 1, 1] + g ![0, 1, 2] + g ![0, 2, 0] + g ![0, 2, 1] + g ![0, 2, 2] + g ![1, 0, 0] + g ![1, 0, 1] + g ![1, 0, 2] + g ![1, 1, 0] + g ![1, 1, 1] + g ![1, 1, 2] + g ![1, 2, 0] + g ![1, 2, 1] + g ![1, 2, 2] + g ![2, 0, 0] + g ![2, 0, 1] + g ![2, 0, 2] + g ![2, 1, 0] + g ![2, 1, 1] + g ![2, 1, 2] + g ![2, 2, 0] + g ![2, 2, 1] + g ![2, 2, 2] := by
  rw [sumR]; simp only [Fin.sum_univ_three, add_assoc]

lemma ok_0_000 : rowOK 0 ![0, 0, 0] ∧ hz ![0, 0, 0] := by decide

lemma nN_0_000 : newN 0 ![0, 0, 0] = 1 := by decide

lemma ok_0_001 : rowOK 0 ![0, 0, 1] ∧ hz ![0, 0, 1] := by decide

lemma nN_0_001 : newN 0 ![0, 0, 1] = 2 := by decide

lemma ok_0_002 : ¬ (rowOK 0 ![0, 0, 2] ∧ hz ![0, 0, 2]) := by decide

lemma ok_0_010 : rowOK 0 ![0, 1, 0] ∧ hz ![0, 1, 0] := by decide

lemma nN_0_010 : newN 0 ![0, 1, 0] = 2 := by decide

lemma ok_0_011 : rowOK 0 ![0, 1, 1] ∧ hz ![0, 1, 1] := by decide

lemma nN_0_011 : newN 0 ![0, 1, 1] = 2 := by decide

lemma ok_0_012 : rowOK 0 ![0, 1, 2] ∧ hz ![0, 1, 2] := by decide

lemma nN_0_012 : newN 0 ![0, 1, 2] = 3 := by decide

lemma ok_0_020 : ¬ (rowOK 0 ![0, 2, 0] ∧ hz ![0, 2, 0]) := by decide

lemma ok_0_021 : ¬ (rowOK 0 ![0, 2, 1] ∧ hz ![0, 2, 1]) := by decide

lemma ok_0_022 : ¬ (rowOK 0 ![0, 2, 2] ∧ hz ![0, 2, 2]) := by decide

lemma ok_0_100 : ¬ (rowOK 0 ![1, 0, 0] ∧ hz ![1, 0, 0]) := by decide

lemma ok_0_101 : ¬ (rowOK 0 ![1, 0, 1] ∧ hz ![1, 0, 1]) := by decide

lemma ok_0_102 : ¬ (rowOK 0 ![1, 0, 2] ∧ hz ![1, 0, 2]) := by decide

lemma ok_0_110 : ¬ (rowOK 0 ![1, 1, 0] ∧ hz ![1, 1, 0]) := by decide

lemma ok_0_111 : ¬ (rowOK 0 ![1, 1, 1] ∧ hz ![1, 1, 1]) := by decide

lemma ok_0_112 : ¬ (rowOK 0 ![1, 1, 2] ∧ hz ![1, 1, 2]) := by decide

lemma ok_0_120 : ¬ (rowOK 0 ![1, 2, 0] ∧ hz ![1, 2, 0]) := by decide

lemma ok_0_121 : ¬ (rowOK 0 ![1, 2, 1] ∧ hz ![1, 2, 1]) := by decide

lemma ok_0_122 : ¬ (rowOK 0 ![1, 2, 2] ∧ hz ![1, 2, 2]) := by decide

lemma ok_0_200 : ¬ (rowOK 0 ![2, 0, 0] ∧ hz ![2, 0, 0]) := by decide

lemma ok_0_201 : ¬ (rowOK 0 ![2, 0, 1] ∧ hz ![2, 0, 1]) := by decide

lemma ok_0_202 : ¬ (rowOK 0 ![2, 0, 2] ∧ hz ![2, 0, 2]) := by decide

lemma ok_0_210 : ¬ (rowOK 0 ![2, 1, 0] ∧ hz ![2, 1, 0]) := by decide

lemma ok_0_211 : ¬ (rowOK 0 ![2, 1, 1] ∧ hz ![2, 1, 1]) := by decide

lemma ok_0_212 : ¬ (rowOK 0 ![2, 1, 2] ∧ hz ![2, 1, 2]) := by decide

lemma ok_0_220 : ¬ (rowOK 0 ![2, 2, 0] ∧ hz ![2, 2, 0]) := by decide

lemma ok_0_221 : ¬ (rowOK 0 ![2, 2, 1] ∧ hz ![2, 2, 1]) := by decide

lemma ok_0_222 : ¬ (rowOK 0 ![2, 2, 2] ∧ hz ![2, 2, 2]) := by decide

lemma ok_1_000 : rowOK 1 ![0, 0, 0] ∧ hz ![0, 0, 0] := by decide

lemma nN_1_000 : newN 1 ![0, 0, 0] = 1 := by decide

lemma ok_1_001 : rowOK 1 ![0, 0, 1] ∧ hz ![0, 0, 1] := by decide

lemma nN_1_001 : newN 1 ![0, 0, 1] = 2 := by decide

lemma ok_1_002 : ¬ (rowOK 1 ![0, 0, 2] ∧ hz ![0, 0, 2]) := by decide

lemma ok_1_010 : rowOK 1 ![0, 1, 0] ∧ hz ![0, 1, 0] := by decide

lemma nN_1_010 : newN 1 ![0, 1, 0] = 2 := by decide

lemma ok_1_011 : rowOK 1 ![0, 1, 1] ∧ hz ![0, 1, 1] := by decide

lemma nN_1_011 : newN 1 ![0, 1, 1] = 2 := by decide

lemma ok_1_012 : rowOK 1 ![0, 1, 2] ∧ hz ![0, 1, 2] := by decide

lemma nN_1_012 : newN 1 ![0, 1, 2] = 3 := by decide

lemma ok_1_020 : ¬ (rowOK 1 ![0, 2, 0] ∧ hz ![0, 2, 0]) := by decide

lemma ok_1_021 : ¬ (rowOK 1 ![0, 2, 1] ∧ hz ![0, 2, 1]) := by decide

lemma ok_1_022 : ¬ (rowOK 1 ![0, 2, 2] ∧ hz ![0, 2, 2]) := by decide

lemma ok_1_100 : rowOK 1 ![1, 0, 0] ∧ hz ![1, 0, 0] := by decide

lemma nN_1_100 : newN 1 ![1, 0, 0] = 2 := by decide

lemma ok_1_101 : rowOK 1 ![1, 0, 1] ∧ hz ![1, 0, 1] := by decide

lemma nN_1_101 : newN 1 ![1, 0, 1] = 2 := by decide

lemma ok_1_102 : rowOK 1 ![1, 0, 2] ∧ hz ![1, 0, 2] := by decide

lemma nN_1_102 : newN 1 ![1, 0, 2] = 3 := by decide

lemma ok_1_110 : rowOK 1 ![1, 1, 0] ∧ hz ![1, 1, 0] := by decide

lemma nN_1_110 : newN 1 ![1, 1, 0] = 2 := by decide

lemma ok_1_111 : rowOK 1 ![1, 1, 1] ∧ hz ![1, 1, 1] := by decide

lemma nN_1_111 : newN 1 ![1, 1, 1] = 2 := by decide

lemma ok_1_112 : rowOK 1 ![1, 1, 2] ∧ hz ![1, 1, 2] := by decide

lemma nN_1_112 : newN 1 ![1, 1, 2] = 3 := by decide

lemma ok_1_120 : rowOK 1 ![1, 2, 0] ∧ hz ![1, 2, 0] := by decide

lemma nN_1_120 : newN 1 ![1, 2, 0] = 3 := by decide

lemma ok_1_121 : rowOK 1 ![1, 2, 1] ∧ hz ![1, 2, 1] := by decide

lemma nN_1_121 : newN 1 ![1, 2, 1] = 3 := by decide

lemma ok_1_122 : rowOK 1 ![1, 2, 2] ∧ hz ![1, 2, 2] := by decide

lemma nN_1_122 : newN 1 ![1, 2, 2] = 3 := by decide

lemma ok_1_200 : ¬ (rowOK 1 ![2, 0, 0] ∧ hz ![2, 0, 0]) := by decide

lemma ok_1_201 : ¬ (rowOK 1 ![2, 0, 1] ∧ hz ![2, 0, 1]) := by decide

lemma ok_1_202 : ¬ (rowOK 1 ![2, 0, 2] ∧ hz ![2, 0, 2]) := by decide

lemma ok_1_210 : ¬ (rowOK 1 ![2, 1, 0] ∧ hz ![2, 1, 0]) := by decide

lemma ok_1_211 : ¬ (rowOK 1 ![2, 1, 1] ∧ hz ![2, 1, 1]) := by decide

lemma ok_1_212 : ¬ (rowOK 1 ![2, 1, 2] ∧ hz ![2, 1, 2]) := by decide

lemma ok_1_220 : ¬ (rowOK 1 ![2, 2, 0] ∧ hz ![2, 2, 0]) := by decide

lemma ok_1_221 : ¬ (rowOK 1 ![2, 2, 1] ∧ hz ![2, 2, 1]) := by decide

lemma ok_1_222 : ¬ (rowOK 1 ![2, 2, 2] ∧ hz ![2, 2, 2]) := by decide

lemma ok_2_000 : rowOK 2 ![0, 0, 0] ∧ hz ![0, 0, 0] := by decide

lemma nN_2_000 : newN 2 ![0, 0, 0] = 2 := by decide

lemma ok_2_001 : rowOK 2 ![0, 0, 1] ∧ hz ![0, 0, 1] := by decide

lemma nN_2_001 : newN 2 ![0, 0, 1] = 2 := by decide

lemma ok_2_002 : rowOK 2 ![0, 0, 2] ∧ hz ![0, 0, 2] := by decide

lemma nN_2_002 : newN 2 ![0, 0, 2] = 3 := by decide

lemma ok_2_010 : rowOK 2 ![0, 1, 0] ∧ hz ![0, 1, 0] := by decide

lemma nN_2_010 : newN 2 ![0, 1, 0] = 2 := by decide

lemma ok_2_011 : rowOK 2 ![0, 1, 1] ∧ hz ![0, 1, 1] := by decide

lemma nN_2_011 : newN 2 ![0, 1, 1] = 2 := by decide

lemma ok_2_012 : rowOK 2 ![0, 1, 2] ∧ hz ![0, 1, 2] := by decide

lemma nN_2_012 : newN 2 ![0, 1, 2] = 3 := by decide

lemma ok_2_020 : rowOK 2 ![0, 2, 0] ∧ hz ![0, 2, 0] := by decide

lemma nN_2_020 : newN 2 ![0, 2, 0] = 3 := by decide

lemma ok_2_021 : rowOK 2 ![0, 2, 1] ∧ hz ![0, 2, 1] := by decide

lemma nN_2_021 : newN 2 ![0, 2, 1] = 3 := by decide

lemma ok_2_022 : rowOK 2 ![0, 2, 2] ∧ hz ![0, 2, 2] := by decide

lemma nN_2_022 : newN 2 ![0, 2, 2] = 3 := by decide

lemma ok_2_100 : rowOK 2 ![1, 0, 0] ∧ hz ![1, 0, 0] := by decide

lemma nN_2_100 : newN 2 ![1, 0, 0] = 2 := by decide

lemma ok_2_101 : rowOK 2 ![1, 0, 1] ∧ hz ![1, 0, 1] := by decide

lemma nN_2_101 : newN 2 ![1, 0, 1] = 2 := by decide

lemma ok_2_102 : rowOK 2 ![1, 0, 2] ∧ hz ![1, 0, 2] := by decide

lemma nN_2_102 : newN 2 ![1, 0, 2] = 3 := by decide

lemma ok_2_110 : rowOK 2 ![1, 1, 0] ∧ hz ![1, 1, 0] := by decide

lemma nN_2_110 : newN 2 ![1, 1, 0] = 2 := by decide

lemma ok_2_111 : rowOK 2 ![1, 1, 1] ∧ hz ![1, 1, 1] := by decide

lemma nN_2_111 : newN 2 ![1, 1, 1] = 2 := by decide

lemma ok_2_112 : rowOK 2 ![1, 1, 2] ∧ hz ![1, 1, 2] := by decide

lemma nN_2_112 : newN 2 ![1, 1, 2] = 3 := by decide

lemma ok_2_120 : rowOK 2 ![1, 2, 0] ∧ hz ![1, 2, 0] := by decide

lemma nN_2_120 : newN 2 ![1, 2, 0] = 3 := by decide

lemma ok_2_121 : rowOK 2 ![1, 2, 1] ∧ hz ![1, 2, 1] := by decide

lemma nN_2_121 : newN 2 ![1, 2, 1] = 3 := by decide

lemma ok_2_122 : rowOK 2 ![1, 2, 2] ∧ hz ![1, 2, 2] := by decide

lemma nN_2_122 : newN 2 ![1, 2, 2] = 3 := by decide

lemma ok_2_200 : rowOK 2 ![2, 0, 0] ∧ hz ![2, 0, 0] := by decide

lemma nN_2_200 : newN 2 ![2, 0, 0] = 3 := by decide

lemma ok_2_201 : rowOK 2 ![2, 0, 1] ∧ hz ![2, 0, 1] := by decide

lemma nN_2_201 : newN 2 ![2, 0, 1] = 3 := by decide

lemma ok_2_202 : rowOK 2 ![2, 0, 2] ∧ hz ![2, 0, 2] := by decide

lemma nN_2_202 : newN 2 ![2, 0, 2] = 3 := by decide

lemma ok_2_210 : rowOK 2 ![2, 1, 0] ∧ hz ![2, 1, 0] := by decide

lemma nN_2_210 : newN 2 ![2, 1, 0] = 3 := by decide

lemma ok_2_211 : rowOK 2 ![2, 1, 1] ∧ hz ![2, 1, 1] := by decide

lemma nN_2_211 : newN 2 ![2, 1, 1] = 3 := by decide

lemma ok_2_212 : rowOK 2 ![2, 1, 2] ∧ hz ![2, 1, 2] := by decide

lemma nN_2_212 : newN 2 ![2, 1, 2] = 3 := by decide

lemma ok_2_220 : rowOK 2 ![2, 2, 0] ∧ hz ![2, 2, 0] := by decide

lemma nN_2_220 : newN 2 ![2, 2, 0] = 3 := by decide

lemma ok_2_221 : rowOK 2 ![2, 2, 1] ∧ hz ![2, 2, 1] := by decide

lemma nN_2_221 : newN 2 ![2, 2, 1] = 3 := by decide

lemma ok_2_222 : rowOK 2 ![2, 2, 2] ∧ hz ![2, 2, 2] := by decide

lemma nN_2_222 : newN 2 ![2, 2, 2] = 3 := by decide

lemma ok_3_000 : rowOK 3 ![0, 0, 0] ∧ hz ![0, 0, 0] := by decide

lemma nN_3_000 : newN 3 ![0, 0, 0] = 3 := by decide

lemma ok_3_001 : rowOK 3 ![0, 0, 1] ∧ hz ![0, 0, 1] := by decide

lemma nN_3_001 : newN 3 ![0, 0, 1] = 3 := by decide

lemma ok_3_002 : rowOK 3 ![0, 0, 2] ∧ hz ![0, 0, 2] := by decide

lemma nN_3_002 : newN 3 ![0, 0, 2] = 3 := by decide

lemma ok_3_010 : rowOK 3 ![0, 1, 0] ∧ hz ![0, 1, 0] := by decide

lemma nN_3_010 : newN 3 ![0, 1, 0] = 3 := by decide

lemma ok_3_011 : rowOK 3 ![0, 1, 1] ∧ hz ![0, 1, 1] := by decide

lemma nN_3_011 : newN 3 ![0, 1, 1] = 3 := by decide

lemma ok_3_012 : rowOK 3 ![0, 1, 2] ∧ hz ![0, 1, 2] := by decide

lemma nN_3_012 : newN 3 ![0, 1, 2] = 3 := by decide

lemma ok_3_020 : rowOK 3 ![0, 2, 0] ∧ hz ![0, 2, 0] := by decide

lemma nN_3_020 : newN 3 ![0, 2, 0] = 3 := by decide

lemma ok_3_021 : rowOK 3 ![0, 2, 1] ∧ hz ![0, 2, 1] := by decide

lemma nN_3_021 : newN 3 ![0, 2, 1] = 3 := by decide

lemma ok_3_022 : rowOK 3 ![0, 2, 2] ∧ hz ![0, 2, 2] := by decide

lemma nN_3_022 : newN 3 ![0, 2, 2] = 3 := by decide

lemma ok_3_100 : rowOK 3 ![1, 0, 0] ∧ hz ![1, 0, 0] := by decide

lemma nN_3_100 : newN 3 ![1, 0, 0] = 3 := by decide

lemma ok_3_101 : rowOK 3 ![1, 0, 1] ∧ hz ![1, 0, 1] := by decide

lemma nN_3_101 : newN 3 ![1, 0, 1] = 3 := by decide

lemma ok_3_102 : rowOK 3 ![1, 0, 2] ∧ hz ![1, 0, 2] := by decide

lemma nN_3_102 : newN 3 ![1, 0, 2] = 3 := by decide

lemma ok_3_110 : rowOK 3 ![1, 1, 0] ∧ hz ![1, 1, 0] := by decide

lemma nN_3_110 : newN 3 ![1, 1, 0] = 3 := by decide

lemma ok_3_111 : rowOK 3 ![1, 1, 1] ∧ hz ![1, 1, 1] := by decide

lemma nN_3_111 : newN 3 ![1, 1, 1] = 3 := by decide

lemma ok_3_112 : rowOK 3 ![1, 1, 2] ∧ hz ![1, 1, 2] := by decide

lemma nN_3_112 : newN 3 ![1, 1, 2] = 3 := by decide

lemma ok_3_120 : rowOK 3 ![1, 2, 0] ∧ hz ![1, 2, 0] := by decide

lemma nN_3_120 : newN 3 ![1, 2, 0] = 3 := by decide

lemma ok_3_121 : rowOK 3 ![1, 2, 1] ∧ hz ![1, 2, 1] := by decide

lemma nN_3_121 : newN 3 ![1, 2, 1] = 3 := by decide

lemma ok_3_122 : rowOK 3 ![1, 2, 2] ∧ hz ![1, 2, 2] := by decide

lemma nN_3_122 : newN 3 ![1, 2, 2] = 3 := by decide

lemma ok_3_200 : rowOK 3 ![2, 0, 0] ∧ hz ![2, 0, 0] := by decide

lemma nN_3_200 : newN 3 ![2, 0, 0] = 3 := by decide

lemma ok_3_201 : rowOK 3 ![2, 0, 1] ∧ hz ![2, 0, 1] := by decide

lemma nN_3_201 : newN 3 ![2, 0, 1] = 3 := by decide

lemma ok_3_202 : rowOK 3 ![2, 0, 2] ∧ hz ![2, 0, 2] := by decide

lemma nN_3_202 : newN 3 ![2, 0, 2] = 3 := by decide

lemma ok_3_210 : rowOK 3 ![2, 1, 0] ∧ hz ![2, 1, 0] := by decide

lemma nN_3_210 : newN 3 ![2, 1, 0] = 3 := by decide

lemma ok_3_211 : rowOK 3 ![2, 1, 1] ∧ hz ![2, 1, 1] := by decide

lemma nN_3_211 : newN 3 ![2, 1, 1] = 3 := by decide

lemma ok_3_212 : rowOK 3 ![2, 1, 2] ∧ hz ![2, 1, 2] := by decide

lemma nN_3_212 : newN 3 ![2, 1, 2] = 3 := by decide

lemma ok_3_220 : rowOK 3 ![2, 2, 0] ∧ hz ![2, 2, 0] := by decide

lemma nN_3_220 : newN 3 ![2, 2, 0] = 3 := by decide

lemma ok_3_221 : rowOK 3 ![2, 2, 1] ∧ hz ![2, 2, 1] := by decide

lemma nN_3_221 : newN 3 ![2, 2, 1] = 3 := by decide

lemma ok_3_222 : rowOK 3 ![2, 2, 2] ∧ hz ![2, 2, 2] := by decide

lemma nN_3_222 : newN 3 ![2, 2, 2] = 3 := by decide

lemma aj_000_000 : ¬ adj ![0, 0, 0] ![0, 0, 0] := by decide

lemma aj_000_001 : ¬ adj ![0, 0, 0] ![0, 0, 1] := by decide

lemma aj_000_002 : ¬ adj ![0, 0, 0] ![0, 0, 2] := by decide

lemma aj_000_010 : adj ![0, 0, 0] ![0, 1, 0] := by decide

lemma aj_000_011 : adj ![0, 0, 0] ![0, 1, 1] := by decide

lemma aj_000_012 : adj ![0, 0, 0] ![0, 1, 2] := by decide

lemma aj_000_020 : adj ![0, 0, 0] ![0, 2, 0] := by decide

lemma aj_000_021 : adj ![0, 0, 0] ![0, 2, 1] := by decide

lemma aj_000_022 : adj ![0, 0, 0] ![0, 2, 2] := by decide

lemma aj_000_100 : ¬ adj ![0, 0, 0] ![1, 0, 0] := by decide

lemma aj_000_101 : adj ![0, 0, 0] ![1, 0, 1] := by decide

lemma aj_000_102 : adj ![0, 0, 0] ![1, 0, 2] := by decide

lemma aj_000_110 : adj ![0, 0, 0] ![1, 1, 0] := by decide

lemma aj_000_111 : adj ![0, 0, 0] ![1, 1, 1] := by decide

lemma aj_000_112 : adj ![0, 0, 0] ![1, 1, 2] := by decide

lemma aj_000_120 : adj ![0, 0, 0] ![1, 2, 0] := by decide

lemma aj_000_121 : adj ![0, 0, 0] ![1, 2, 1] := by decide

lemma aj_000_122 : adj ![0, 0, 0] ![1, 2, 2] := by decide

lemma aj_000_200 : ¬ adj ![0, 0, 0] ![2, 0, 0] := by decide

lemma aj_000_201 : adj ![0, 0, 0] ![2, 0, 1] := by decide

lemma aj_000_202 : adj ![0, 0, 0] ![2, 0, 2] := by decide

lemma aj_000_210 : adj ![0, 0, 0] ![2, 1, 0] := by decide

lemma aj_000_211 : adj ![0, 0, 0] ![2, 1, 1] := by decide

lemma aj_000_212 : adj ![0, 0, 0] ![2, 1, 2] := by decide

lemma aj_000_220 : adj ![0, 0, 0] ![2, 2, 0] := by decide

lemma aj_000_221 : adj ![0, 0, 0] ![2, 2, 1] := by decide

lemma aj_000_222 : adj ![0, 0, 0] ![2, 2, 2] := by decide

lemma aj_001_000 : ¬ adj ![0, 0, 1] ![0, 0, 0] := by decide

lemma aj_001_001 : ¬ adj ![0, 0, 1] ![0, 0, 1] := by decide

lemma aj_001_002 : ¬ adj ![0, 0, 1] ![0, 0, 2] := by decide

lemma aj_001_010 : ¬ adj ![0, 0, 1] ![0, 1, 0] := by decide

lemma aj_001_011 : adj ![0, 0, 1] ![0, 1, 1] := by decide

lemma aj_001_012 : adj ![0, 0, 1] ![0, 1, 2] := by decide

lemma aj_001_020 : adj ![0, 0, 1] ![0, 2, 0] := by decide

lemma aj_001_021 : adj ![0, 0, 1] ![0, 2, 1] := by decide

lemma aj_001_022 : adj ![0, 0, 1] ![0, 2, 2] := by decide

lemma aj_001_100 : adj ![0, 0, 1] ![1, 0, 0] := by decide

lemma aj_001_101 : adj ![0, 0, 1] ![1, 0, 1] := by decide

lemma aj_001_102 : adj ![0, 0, 1] ![1, 0, 2] := by decide

lemma aj_001_110 : ¬ adj ![0, 0, 1] ![1, 1, 0] := by decide

lemma aj_001_111 : adj ![0, 0, 1] ![1, 1, 1] := by decide

lemma aj_001_112 : adj ![0, 0, 1] ![1, 1, 2] := by decide

lemma aj_001_120 : adj ![0, 0, 1] ![1, 2, 0] := by decide

lemma aj_001_121 : adj ![0, 0, 1] ![1, 2, 1] := by decide

lemma aj_001_122 : adj ![0, 0, 1] ![1, 2, 2] := by decide

lemma aj_001_200 : adj ![0, 0, 1] ![2, 0, 0] := by decide

lemma aj_001_201 : adj ![0, 0, 1] ![2, 0, 1] := by decide

lemma aj_001_202 : adj ![0, 0, 1] ![2, 0, 2] := by decide

lemma aj_001_210 : ¬ adj ![0, 0, 1] ![2, 1, 0] := by decide

lemma aj_001_211 : adj ![0, 0, 1] ![2, 1, 1] := by decide

lemma aj_001_212 : adj ![0, 0, 1] ![2, 1, 2] := by decide

lemma aj_001_220 : adj ![0, 0, 1] ![2, 2, 0] := by decide

lemma aj_001_221 : adj ![0, 0, 1] ![2, 2, 1] := by decide

lemma aj_001_222 : adj ![0, 0, 1] ![2, 2, 2] := by decide

lemma aj_002_000 : ¬ adj ![0, 0, 2] ![0, 0, 0] := by decide

lemma aj_002_001 : ¬ adj ![0, 0, 2] ![0, 0, 1] := by decide

lemma aj_002_002 : ¬ adj ![0, 0, 2] ![0, 0, 2] := by decide

lemma aj_002_010 : adj ![0, 0, 2] ![0, 1, 0] := by decide

lemma aj_002_011 : adj ![0, 0, 2] ![0, 1, 1] := by decide

lemma aj_002_012 : adj ![0, 0, 2] ![0, 1, 2] := by decide

lemma aj_002_020 : ¬ adj ![0, 0, 2] ![0, 2, 0] := by decide

lemma aj_002_021 : adj ![0, 0, 2] ![0, 2, 1] := by decide

lemma aj_002_022 : adj ![0, 0, 2] ![0, 2, 2] := by decide

lemma aj_002_100 : adj ![0, 0, 2] ![1, 0, 0] := by decide

lemma aj_002_101 : adj ![0, 0, 2] ![1, 0, 1] := by decide

lemma aj_002_102 : adj ![0, 0, 2] ![1, 0, 2] := by decide

lemma aj_002_110 : adj ![0, 0, 2] ![1, 1, 0] := by decide

lemma aj_002_111 : adj ![0, 0, 2] ![1, 1, 1] := by decide

lemma aj_002_112 : adj ![0, 0, 2] ![1, 1, 2] := by decide

lemma aj_002_120 : ¬ adj ![0, 0, 2] ![1, 2, 0] := by decide

lemma aj_002_121 : adj ![0, 0, 2] ![1, 2, 1] := by decide

lemma aj_002_122 : adj ![0, 0, 2] ![1, 2, 2] := by decide

lemma aj_002_200 : adj ![0, 0, 2] ![2, 0, 0] := by decide

lemma aj_002_201 : adj ![0, 0, 2] ![2, 0, 1] := by decide

lemma aj_002_202 : adj ![0, 0, 2] ![2, 0, 2] := by decide

lemma aj_002_210 : adj ![0, 0, 2] ![2, 1, 0] := by decide

lemma aj_002_211 : adj ![0, 0, 2] ![2, 1, 1] := by decide

lemma aj_002_212 : adj ![0, 0, 2] ![2, 1, 2] := by decide

lemma aj_002_220 : ¬ adj ![0, 0, 2] ![2, 2, 0] := by decide

lemma aj_002_221 : adj ![0, 0, 2] ![2, 2, 1] := by decide

lemma aj_002_222 : adj ![0, 0, 2] ![2, 2, 2] := by decide

lemma aj_010_000 : adj ![0, 1, 0] ![0, 0, 0] := by decide

lemma aj_010_001 : ¬ adj ![0, 1, 0] ![0, 0, 1] := by decide

lemma aj_010_002 : adj ![0, 1, 0] ![0, 0, 2] := by decide

lemma aj_010_010 : adj ![0, 1, 0] ![0, 1, 0] := by decide

lemma aj_010_011 : adj ![0, 1, 0] ![0, 1, 1] := by decide

lemma aj_010_012 : adj ![0, 1, 0] ![0, 1, 2] := by decide

lemma aj_010_020 : adj ![0, 1, 0] ![0, 2, 0] := by decide

lemma aj_010_021 : adj ![0, 1, 0] ![0, 2, 1] := by decide

lemma aj_010_022 : adj ![0, 1, 0] ![0, 2, 2] := by decide

lemma aj_010_100 : ¬ adj ![0, 1, 0] ![1, 0, 0] := by decide

lemma aj_010_101 : ¬ adj ![0, 1, 0] ![1, 0, 1] := by decide

lemma aj_010_102 : ¬ adj ![0, 1, 0] ![1, 0, 2] := by decide

lemma aj_010_110 : adj ![0, 1, 0] ![1, 1, 0] := by decide

lemma aj_010_111 : adj ![0, 1, 0] ![1, 1, 1] := by decide

lemma aj_010_112 : adj ![0, 1, 0] ![1, 1, 2] := by decide

lemma aj_010_120 : adj ![0, 1, 0] ![1, 2, 0] := by decide

lemma aj_010_121 : adj ![0, 1, 0] ![1, 2, 1] := by decide

lemma aj_010_122 : adj ![0, 1, 0] ![1, 2, 2] := by decide

lemma aj_010_200 : adj ![0, 1, 0] ![2, 0, 0] := by decide

lemma aj_010_201 : ¬ adj ![0, 1, 0] ![2, 0, 1] := by decide

lemma aj_010_202 : adj ![0, 1, 0] ![2, 0, 2] := by decide

lemma aj_010_210 : adj ![0, 1, 0] ![2, 1, 0] := by decide

lemma aj_010_211 : adj ![0, 1, 0] ![2, 1, 1] := by decide

lemma aj_010_212 : adj ![0, 1, 0] ![2, 1, 2] := by decide

lemma aj_010_220 : adj ![0, 1, 0] ![2, 2, 0] := by decide

lemma aj_010_221 : adj ![0, 1, 0] ![2, 2, 1] := by decide

lemma aj_010_222 : adj ![0, 1, 0] ![2, 2, 2] := by decide

lemma aj_011_000 : adj ![0, 1, 1] ![0, 0, 0] := by decide

lemma aj_011_001 : adj ![0, 1, 1] ![0, 0, 1] := by decide

lemma aj_011_002 : adj ![0, 1, 1] ![0, 0, 2] := by decide

lemma aj_011_010 : adj ![0, 1, 1] ![0, 1, 0] := by decide

lemma aj_011_011 : ¬ adj ![0, 1, 1] ![0, 1, 1] := by decide

lemma aj_011_012 : adj ![0, 1, 1] ![0, 1, 2] := by decide

lemma aj_011_020 : adj ![0, 1, 1] ![0, 2, 0] := by decide

lemma aj_011_021 : adj ![0, 1, 1] ![0, 2, 1] := by decide

lemma aj_011_022 : adj ![0, 1, 1] ![0, 2, 2] := by decide

lemma aj_011_100 : ¬ adj ![0, 1, 1] ![1, 0, 0] := by decide

lemma aj_011_101 : ¬ adj ![0, 1, 1] ![1, 0, 1] := by decide

lemma aj_011_102 : ¬ adj ![0, 1, 1] ![1, 0, 2] := by decide

lemma aj_011_110 : adj ![0, 1, 1] ![1, 1, 0] := by decide

lemma aj_011_111 : ¬ adj ![0, 1, 1] ![1, 1, 1] := by decide

lemma aj_011_112 : adj ![0, 1, 1] ![1, 1, 2] := by decide

lemma aj_011_120 : adj ![0, 1, 1] ![1, 2, 0] := by decide

lemma aj_011_121 : adj ![0, 1, 1] ![1, 2, 1] := by decide

lemma aj_011_122 : adj ![0, 1, 1] ![1, 2, 2] := by decide

lemma aj_011_200 : adj ![0, 1, 1] ![2, 0, 0] := by decide

lemma aj_011_201 : adj ![0, 1, 1] ![2, 0, 1] := by decide

lemma aj_011_202 : adj ![0, 1, 1] ![2, 0, 2] := by decide

lemma aj_011_210 : adj ![0, 1, 1] ![2, 1, 0] := by decide

lemma aj_011_211 : ¬ adj ![0, 1, 1] ![2, 1, 1] := by decide

lemma aj_011_212 : adj ![0, 1, 1] ![2, 1, 2] := by decide

lemma aj_011_220 : adj ![0, 1, 1] ![2, 2, 0] := by decide

lemma aj_011_221 : adj ![0, 1, 1] ![2, 2, 1] := by decide

lemma aj_011_222 : adj ![0, 1, 1] ![2, 2, 2] := by decide

lemma aj_012_000 : adj ![0, 1, 2] ![0, 0, 0] := by decide

lemma aj_012_001 : adj ![0, 1, 2] ![0, 0, 1] := by decide

lemma aj_012_002 : adj ![0, 1, 2] ![0, 0, 2] := by decide

lemma aj_012_010 : adj ![0, 1, 2] ![0, 1, 0] := by decide

lemma aj_012_011 : adj ![0, 1, 2] ![0, 1, 1] := by decide

lemma aj_012_012 : adj ![0, 1, 2] ![0, 1, 2] := by decide

lemma aj_012_020 : adj ![0, 1, 2] ![0, 2, 0] := by decide

lemma aj_012_021 : ¬ adj ![0, 1, 2] ![0, 2, 1] := by decide

lemma aj_012_022 : adj ![0, 1, 2] ![0, 2, 2] := by decide

lemma aj_012_100 : ¬ adj ![0, 1, 2] ![1, 0, 0] := by decide

lemma aj_012_101 : ¬ adj ![0, 1, 2] ![1, 0, 1] := by decide

lemma aj_012_102 : ¬ adj ![0, 1, 2] ![1, 0, 2] := by decide

lemma aj_012_110 : adj ![0, 1, 2] ![1, 1, 0] := by decide

lemma aj_012_111 : adj ![0, 1, 2] ![1, 1, 1] := by decide

lemma aj_012_112 : adj ![0, 1, 2] ![1, 1, 2] := by decide

lemma aj_012_120 : adj ![0, 1, 2] ![1, 2, 0] := by decide

lemma aj_012_121 : ¬ adj ![0, 1, 2] ![1, 2, 1] := by decide

lemma aj_012_122 : adj ![0, 1, 2] ![1, 2, 2] := by decide

lemma aj_012_200 : adj ![0, 1, 2] ![2, 0, 0] := by decide

lemma aj_012_201 : adj ![0, 1, 2] ![2, 0, 1] := by decide

lemma aj_012_202 : adj ![0, 1, 2] ![2, 0, 2] := by decide

lemma aj_012_210 : adj ![0, 1, 2] ![2, 1, 0] := by decide

lemma aj_012_211 : adj ![0, 1, 2] ![2, 1, 1] := by decide

lemma aj_012_212 : adj ![0, 1, 2] ![2, 1, 2] := by decide

lemma aj_012_220 : adj ![0, 1, 2] ![2, 2, 0] := by decide

lemma aj_012_221 : ¬ adj ![0, 1, 2] ![2, 2, 1] := by decide

lemma aj_012_222 : adj ![0, 1, 2] ![2, 2, 2] := by decide

lemma aj_020_000 : adj ![0, 2, 0] ![0, 0, 0] := by decide

lemma aj_020_001 : adj ![0, 2, 0] ![0, 0, 1] := by decide

lemma aj_020_002 : ¬ adj ![0, 2, 0] ![0, 0, 2] := by decide

lemma aj_020_010 : adj ![0, 2, 0] ![0, 1, 0] := by decide

lemma aj_020_011 : adj ![0, 2, 0] ![0, 1, 1] := by decide

lemma aj_020_012 : adj ![0, 2, 0] ![0, 1, 2] := by decide

lemma aj_020_020 : adj ![0, 2, 0] ![0, 2, 0] := by decide

lemma aj_020_021 : adj ![0, 2, 0] ![0, 2, 1] := by decide

lemma aj_020_022 : adj ![0, 2, 0] ![0, 2, 2] := by decide

lemma aj_020_100 : adj ![0, 2, 0] ![1, 0, 0] := by decide

lemma aj_020_101 : adj ![0, 2, 0] ![1, 0, 1] := by decide

lemma aj_020_102 : ¬ adj ![0, 2, 0] ![1, 0, 2] := by decide

lemma aj_020_110 : adj ![0, 2, 0] ![1, 1, 0] := by decide

lemma aj_020_111 : adj ![0, 2, 0] ![1, 1, 1] := by decide

lemma aj_020_112 : adj ![0, 2, 0] ![1, 1, 2] := by decide

lemma aj_020_120 : adj ![0, 2, 0] ![1, 2, 0] := by decide

lemma aj_020_121 : adj ![0, 2, 0] ![1, 2, 1] := by decide

lemma aj_020_122 : adj ![0, 2, 0] ![1, 2, 2] := by decide

lemma aj_020_200 : ¬ adj ![0, 2, 0] ![2, 0, 0] := by decide

lemma aj_020_201 : ¬ adj ![0, 2, 0] ![2, 0, 1] := by decide

lemma aj_020_202 : ¬ adj ![0, 2, 0] ![2, 0, 2] := by decide

lemma aj_020_210 : adj ![0, 2, 0] ![2, 1, 0] := by decide

lemma aj_020_211 : adj ![0, 2, 0] ![2, 1, 1] := by decide

lemma aj_020_212 : adj ![0, 2, 0] ![2, 1, 2] := by decide

lemma aj_020_220 : adj ![0, 2, 0] ![2, 2, 0] := by decide

lemma aj_020_221 : adj ![0, 2, 0] ![2, 2, 1] := by decide

lemma aj_020_222 : adj ![0, 2, 0] ![2, 2, 2] := by decide

lemma aj_021_000 : adj ![0, 2, 1] ![0, 0, 0] := by decide

lemma aj_021_001 : adj ![0, 2, 1] ![0, 0, 1] := by decide

lemma aj_021_002 : adj ![0, 2, 1] ![0, 0, 2] := by decide

lemma aj_021_010 : adj ![0, 2, 1] ![0, 1, 0] := by decide

lemma aj_021_011 : adj ![0, 2, 1] ![0, 1, 1] := by decide

lemma aj_021_012 : ¬ adj ![0, 2, 1] ![0, 1, 2] := by decide

lemma aj_021_020 : adj ![0, 2, 1] ![0, 2, 0] := by decide

lemma aj_021_021 : adj ![0, 2, 1] ![0, 2, 1] := by decide

lemma aj_021_022 : adj ![0, 2, 1] ![0, 2, 2] := by decide

lemma aj_021_100 : adj ![0, 2, 1] ![1, 0, 0] := by decide

lemma aj_021_101 : adj ![0, 2, 1] ![1, 0, 1] := by decide

lemma aj_021_102 : adj ![0, 2, 1] ![1, 0, 2] := by decide

lemma aj_021_110 : adj ![0, 2, 1] ![1, 1, 0] := by decide

lemma aj_021_111 : adj ![0, 2, 1] ![1, 1, 1] := by decide

lemma aj_021_112 : ¬ adj ![0, 2, 1] ![1, 1, 2] := by decide

lemma aj_021_120 : adj ![0, 2, 1] ![1, 2, 0] := by decide

lemma aj_021_121 : adj ![0, 2, 1] ![1, 2, 1] := by decide

lemma aj_021_122 : adj ![0, 2, 1] ![1, 2, 2] := by decide

lemma aj_021_200 : ¬ adj ![0, 2, 1] ![2, 0, 0] := by decide

lemma aj_021_201 : ¬ adj ![0, 2, 1] ![2, 0, 1] := by decide

lemma aj_021_202 : ¬ adj ![0, 2, 1] ![2, 0, 2] := by decide

lemma aj_021_210 : adj ![0, 2, 1] ![2, 1, 0] := by decide

lemma aj_021_211 : adj ![0, 2, 1] ![2, 1, 1] := by decide

lemma aj_021_212 : ¬ adj ![0, 2, 1] ![2, 1, 2] := by decide

lemma aj_021_220 : adj ![0, 2, 1] ![2, 2, 0] := by decide

lemma aj_021_221 : adj ![0, 2, 1] ![2, 2, 1] := by decide

lemma aj_021_222 : adj ![0, 2, 1] ![2, 2, 2] := by decide

lemma aj_022_000 : adj ![0, 2, 2] ![0, 0, 0] := by decide

lemma aj_022_001 : adj ![0, 2, 2] ![0, 0, 1] := by decide

lemma aj_022_002 : adj ![0, 2, 2] ![0, 0, 2] := by decide

lemma aj_022_010 : adj ![0, 2, 2] ![0, 1, 0] := by decide

lemma aj_022_011 : adj ![0, 2, 2] ![0, 1, 1] := by decide

lemma aj_022_012 : adj ![0, 2, 2] ![0, 1, 2] := by decide

lemma aj_022_020 : adj ![0, 2, 2] ![0, 2, 0] := by decide

lemma aj_022_021 : adj ![0, 2, 2] ![0, 2, 1] := by decide

lemma aj_022_022 : ¬ adj ![0, 2, 2] ![0, 2, 2] := by decide

lemma aj_022_100 : adj ![0, 2, 2] ![1, 0, 0] := by decide

lemma aj_022_101 : adj ![0, 2, 2] ![1, 0, 1] := by decide

lemma aj_022_102 : adj ![0, 2, 2] ![1, 0, 2] := by decide

lemma aj_022_110 : adj ![0, 2, 2] ![1, 1, 0] := by decide

lemma aj_022_111 : adj ![0, 2, 2] ![1, 1, 1] := by decide

lemma aj_022_112 : adj ![0, 2, 2] ![1, 1, 2] := by decide

lemma aj_022_120 : adj ![0, 2, 2] ![1, 2, 0] := by decide

lemma aj_022_121 : adj ![0, 2, 2] ![1, 2, 1] := by decide

lemma aj_022_122 : ¬ adj ![0, 2, 2] ![1, 2, 2] := by decide

lemma aj_022_200 : ¬ adj ![0, 2, 2] ![2, 0, 0] := by decide

lemma aj_022_201 : ¬ adj ![0, 2, 2] ![2, 0, 1] := by decide

lemma aj_022_202 : ¬ adj ![0, 2, 2] ![2, 0, 2] := by decide

lemma aj_022_210 : adj ![0, 2, 2] ![2, 1, 0] := by decide

lemma aj_022_211 : adj ![0, 2, 2] ![2, 1, 1] := by decide

lemma aj_022_212 : adj ![0, 2, 2] ![2, 1, 2] := by decide

lemma aj_022_220 : adj ![0, 2, 2] ![2, 2, 0] := by decide

lemma aj_022_221 : adj ![0, 2, 2] ![2, 2, 1] := by decide

lemma aj_022_222 : ¬ adj ![0, 2, 2] ![2, 2, 2] := by decide

lemma aj_100_000 : ¬ adj ![1, 0, 0] ![0, 0, 0] := by decide

lemma aj_100_001 : adj ![1, 0, 0] ![0, 0, 1] := by decide

lemma aj_100_002 : adj ![1, 0, 0] ![0, 0, 2] := by decide

lemma aj_100_010 : ¬ adj ![1, 0, 0] ![0, 1, 0] := by decide

lemma aj_100_011 : ¬ adj ![1, 0, 0] ![0, 1, 1] := by decide

lemma aj_100_012 : ¬ adj ![1, 0, 0] ![0, 1, 2] := by decide

lemma aj_100_020 : adj ![1, 0, 0] ![0, 2, 0] := by decide

lemma aj_100_021 : adj ![1, 0, 0] ![0, 2, 1] := by decide

lemma aj_100_022 : adj ![1, 0, 0] ![0, 2, 2] := by decide

lemma aj_100_100 : ¬ adj ![1, 0, 0] ![1, 0, 0] := by decide

lemma aj_100_101 : adj ![1, 0, 0] ![1, 0, 1] := by decide

lemma aj_100_102 : adj ![1, 0, 0] ![1, 0, 2] := by decide

lemma aj_100_110 : adj ![1, 0, 0] ![1, 1, 0] := by decide

lemma aj_100_111 : adj ![1, 0, 0] ![1, 1, 1] := by decide

lemma aj_100_112 : adj ![1, 0, 0] ![1, 1, 2] := by decide

lemma aj_100_120 : adj ![1, 0, 0] ![1, 2, 0] := by decide

lemma aj_100_121 : adj ![1, 0, 0] ![1, 2, 1] := by decide

lemma aj_100_122 : adj ![1, 0, 0] ![1, 2, 2] := by decide

lemma aj_100_200 : ¬ adj ![1, 0, 0] ![2, 0, 0] := by decide

lemma aj_100_201 : adj ![1, 0, 0] ![2, 0, 1] := by decide

lemma aj_100_202 : adj ![1, 0, 0] ![2, 0, 2] := by decide

lemma aj_100_210 : adj ![1, 0, 0] ![2, 1, 0] := by decide

lemma aj_100_211 : adj ![1, 0, 0] ![2, 1, 1] := by decide

lemma aj_100_212 : adj ![1, 0, 0] ![2, 1, 2] := by decide

lemma aj_100_220 : adj ![1, 0, 0] ![2, 2, 0] := by decide

lemma aj_100_221 : adj ![1, 0, 0] ![2, 2, 1] := by decide

lemma aj_100_222 : adj ![1, 0, 0] ![2, 2, 2] := by decide

lemma aj_101_000 : adj ![1, 0, 1] ![0, 0, 0] := by decide

lemma aj_101_001 : adj ![1, 0, 1] ![0, 0, 1] := by decide

lemma aj_101_002 : adj ![1, 0, 1] ![0, 0, 2] := by decide

lemma aj_101_010 : ¬ adj ![1, 0, 1] ![0, 1, 0] := by decide

lemma aj_101_011 : ¬ adj ![1, 0, 1] ![0, 1, 1] := by decide

lemma aj_101_012 : ¬ adj ![1, 0, 1] ![0, 1, 2] := by decide

lemma aj_101_020 : adj ![1, 0, 1] ![0, 2, 0] := by decide

lemma aj_101_021 : adj ![1, 0, 1] ![0, 2, 1] := by decide

lemma aj_101_022 : adj ![1, 0, 1] ![0, 2, 2] := by decide

lemma aj_101_100 : adj ![1, 0, 1] ![1, 0, 0] := by decide

lemma aj_101_101 : adj ![1, 0, 1] ![1, 0, 1] := by decide

lemma aj_101_102 : adj ![1, 0, 1] ![1, 0, 2] := by decide

lemma aj_101_110 : ¬ adj ![1, 0, 1] ![1, 1, 0] := by decide

lemma aj_101_111 : adj ![1, 0, 1] ![1, 1, 1] := by decide

lemma aj_101_112 : adj ![1, 0, 1] ![1, 1, 2] := by decide

lemma aj_101_120 : adj ![1, 0, 1] ![1, 2, 0] := by decide

lemma aj_101_121 : adj ![1, 0, 1] ![1, 2, 1] := by decide

lemma aj_101_122 : adj ![1, 0, 1] ![1, 2, 2] := by decide

lemma aj_101_200 : adj ![1, 0, 1] ![2, 0, 0] := by decide

lemma aj_101_201 : adj ![1, 0, 1] ![2, 0, 1] := by decide

lemma aj_101_202 : adj ![1, 0, 1] ![2, 0, 2] := by decide

lemma aj_101_210 : ¬ adj ![1, 0, 1] ![2, 1, 0] := by decide

lemma aj_101_211 : adj ![1, 0, 1] ![2, 1, 1] := by decide

lemma aj_101_212 : adj ![1, 0, 1] ![2, 1, 2] := by decide

lemma aj_101_220 : adj ![1, 0, 1] ![2, 2, 0] := by decide

lemma aj_101_221 : adj ![1, 0, 1] ![2, 2, 1] := by decide

lemma aj_101_222 : adj ![1, 0, 1] ![2, 2, 2] := by decide

lemma aj_102_000 : adj ![1, 0, 2] ![0, 0, 0] := by decide

lemma aj_102_001 : adj ![1, 0, 2] ![0, 0, 1] := by decide

lemma aj_102_002 : adj ![1, 0, 2] ![0, 0, 2] := by decide

lemma aj_102_010 : ¬ adj ![1, 0, 2] ![0, 1, 0] := by decide

lemma aj_102_011 : ¬ adj ![1, 0, 2] ![0, 1, 1] := by decide

lemma aj_102_012 : ¬ adj ![1, 0, 2] ![0, 1, 2] := by decide

lemma aj_102_020 : ¬ adj ![1, 0, 2] ![0, 2, 0] := by decide

lemma aj_102_021 : adj ![1, 0, 2] ![0, 2, 1] := by decide

lemma aj_102_022 : adj ![1, 0, 2] ![0, 2, 2] := by decide

lemma aj_102_100 : adj ![1, 0, 2] ![1, 0, 0] := by decide

lemma aj_102_101 : adj ![1, 0, 2] ![1, 0, 1] := by decide

lemma aj_102_102 : adj ![1, 0, 2] ![1, 0, 2] := by decide

lemma aj_102_110 : adj ![1, 0, 2] ![1, 1, 0] := by decide

lemma aj_102_111 : adj ![1, 0, 2] ![1, 1, 1] := by decide

lemma aj_102_112 : adj ![1, 0, 2] ![1, 1, 2] := by decide

lemma aj_102_120 : ¬ adj ![1, 0, 2] ![1, 2, 0] := by decide

lemma aj_102_121 : adj ![1, 0, 2] ![1, 2, 1] := by decide

lemma aj_102_122 : adj ![1, 0, 2] ![1, 2, 2] := by decide

lemma aj_102_200 : adj ![1, 0, 2] ![2, 0, 0] := by decide

lemma aj_102_201 : adj ![1, 0, 2] ![2, 0, 1] := by decide

lemma aj_102_202 : adj ![1, 0, 2] ![2, 0, 2] := by decide

lemma aj_102_210 : adj ![1, 0, 2] ![2, 1, 0] := by decide

lemma aj_102_211 : adj ![1, 0, 2] ![2, 1, 1] := by decide

lemma aj_102_212 : adj ![1, 0, 2] ![2, 1, 2] := by decide

lemma aj_102_220 : ¬ adj ![1, 0, 2] ![2, 2, 0] := by decide

lemma aj_102_221 : adj ![1, 0, 2] ![2, 2, 1] := by decide

lemma aj_102_222 : adj ![1, 0, 2] ![2, 2, 2] := by decide

lemma aj_110_000 : adj ![1, 1, 0] ![0, 0, 0] := by decide

lemma aj_110_001 : ¬ adj ![1, 1, 0] ![0, 0, 1] := by decide

lemma aj_110_002 : adj ![1, 1, 0] ![0, 0, 2] := by decide

lemma aj_110_010 : adj ![1, 1, 0] ![0, 1, 0] := by decide

lemma aj_110_011 : adj ![1, 1, 0] ![0, 1, 1] := by decide

lemma aj_110_012 : adj ![1, 1, 0] ![0, 1, 2] := by decide

lemma aj_110_020 : adj ![1, 1, 0] ![0, 2, 0] := by decide

lemma aj_110_021 : adj ![1, 1, 0] ![0, 2, 1] := by decide

lemma aj_110_022 : adj ![1, 1, 0] ![0, 2, 2] := by decide

lemma aj_110_100 : adj ![1, 1, 0] ![1, 0, 0] := by decide

lemma aj_110_101 : ¬ adj ![1, 1, 0] ![1, 0, 1] := by decide

lemma aj_110_102 : adj ![1, 1, 0] ![1, 0, 2] := by decide

lemma aj_110_110 : ¬ adj ![1, 1, 0] ![1, 1, 0] := by decide

lemma aj_110_111 : ¬ adj ![1, 1, 0] ![1, 1, 1] := by decide

lemma aj_110_112 : ¬ adj ![1, 1, 0] ![1, 1, 2] := by decide

lemma aj_110_120 : adj ![1, 1, 0] ![1, 2, 0] := by decide

lemma aj_110_121 : adj ![1, 1, 0] ![1, 2, 1] := by decide

lemma aj_110_122 : adj ![1, 1, 0] ![1, 2, 2] := by decide

lemma aj_110_200 : adj ![1, 1, 0] ![2, 0, 0] := by decide

lemma aj_110_201 : ¬ adj ![1, 1, 0] ![2, 0, 1] := by decide

lemma aj_110_202 : adj ![1, 1, 0] ![2, 0, 2] := by decide

lemma aj_110_210 : adj ![1, 1, 0] ![2, 1, 0] := by decide

lemma aj_110_211 : adj ![1, 1, 0] ![2, 1, 1] := by decide

lemma aj_110_212 : adj ![1, 1, 0] ![2, 1, 2] := by decide

lemma aj_110_220 : adj ![1, 1, 0] ![2, 2, 0] := by decide

lemma aj_110_221 : adj ![1, 1, 0] ![2, 2, 1] := by decide

lemma aj_110_222 : adj ![1, 1, 0] ![2, 2, 2] := by decide

lemma aj_111_000 : adj ![1, 1, 1] ![0, 0, 0] := by decide

lemma aj_111_001 : adj ![1, 1, 1] ![0, 0, 1] := by decide

lemma aj_111_002 : adj ![1, 1, 1] ![0, 0, 2] := by decide

lemma aj_111_010 : adj ![1, 1, 1] ![0, 1, 0] := by decide

lemma aj_111_011 : ¬ adj ![1, 1, 1] ![0, 1, 1] := by decide

lemma aj_111_012 : adj ![1, 1, 1] ![0, 1, 2] := by decide

lemma aj_111_020 : adj ![1, 1, 1] ![0, 2, 0] := by decide

lemma aj_111_021 : adj ![1, 1, 1] ![0, 2, 1] := by decide

lemma aj_111_022 : adj ![1, 1, 1] ![0, 2, 2] := by decide

lemma aj_111_100 : adj ![1, 1, 1] ![1, 0, 0] := by decide

lemma aj_111_101 : adj ![1, 1, 1] ![1, 0, 1] := by decide

lemma aj_111_102 : adj ![1, 1, 1] ![1, 0, 2] := by decide

lemma aj_111_110 : ¬ adj ![1, 1, 1] ![1, 1, 0] := by decide

lemma aj_111_111 : ¬ adj ![1, 1, 1] ![1, 1, 1] := by decide

lemma aj_111_112 : ¬ adj ![1, 1, 1] ![1, 1, 2] := by decide

lemma aj_111_120 : adj ![1, 1, 1] ![1, 2, 0] := by decide

lemma aj_111_121 : adj ![1, 1, 1] ![1, 2, 1] := by decide

lemma aj_111_122 : adj ![1, 1, 1] ![1, 2, 2] := by decide

lemma aj_111_200 : adj ![1, 1, 1] ![2, 0, 0] := by decide

lemma aj_111_201 : adj ![1, 1, 1] ![2, 0, 1] := by decide

lemma aj_111_202 : adj ![1, 1, 1] ![2, 0, 2] := by decide

lemma aj_111_210 : adj ![1, 1, 1] ![2, 1, 0] := by decide

lemma aj_111_211 : ¬ adj ![1, 1, 1] ![2, 1, 1] := by decide

lemma aj_111_212 : adj ![1, 1, 1] ![2, 1, 2] := by decide

lemma aj_111_220 : adj ![1, 1, 1] ![2, 2, 0] := by decide

lemma aj_111_221 : adj ![1, 1, 1] ![2, 2, 1] := by decide

lemma aj_111_222 : adj ![1, 1, 1] ![2, 2, 2] := by decide

lemma aj_112_000 : adj ![1, 1, 2] ![0, 0, 0] := by decide

lemma aj_112_001 : adj ![1, 1, 2] ![0, 0, 1] := by decide

lemma aj_112_002 : adj ![1, 1, 2] ![0, 0, 2] := by decide

lemma aj_112_010 : adj ![1, 1, 2] ![0, 1, 0] := by decide

lemma aj_112_011 : adj ![1, 1, 2] ![0, 1, 1] := by decide

lemma aj_112_012 : adj ![1, 1, 2] ![0, 1, 2] := by decide

lemma aj_112_020 : adj ![1, 1, 2] ![0, 2, 0] := by decide

lemma aj_112_021 : ¬ adj ![1, 1, 2] ![0, 2, 1] := by decide

lemma aj_112_022 : adj ![1, 1, 2] ![0, 2, 2] := by decide

lemma aj_112_100 : adj ![1, 1, 2] ![1, 0, 0] := by decide

lemma aj_112_101 : adj ![1, 1, 2] ![1, 0, 1] := by decide

lemma aj_112_102 : adj ![1, 1, 2] ![1, 0, 2] := by decide

lemma aj_112_110 : ¬ adj ![1, 1, 2] ![1, 1, 0] := by decide

lemma aj_112_111 : ¬ adj ![1, 1, 2] ![1, 1, 1] := by decide

lemma aj_112_112 : ¬ adj ![1, 1, 2] ![1, 1, 2] := by decide

lemma aj_112_120 : adj ![1, 1, 2] ![1, 2, 0] := by decide

lemma aj_112_121 : ¬ adj ![1, 1, 2] ![1, 2, 1] := by decide

lemma aj_112_122 : adj ![1, 1, 2] ![1, 2, 2] := by decide

lemma aj_112_200 : adj ![1, 1, 2] ![2, 0, 0] := by decide

lemma aj_112_201 : adj ![1, 1, 2] ![2, 0, 1] := by decide

lemma aj_112_202 : adj ![1, 1, 2] ![2, 0, 2] := by decide

lemma aj_112_210 : adj ![1, 1, 2] ![2, 1, 0] := by decide

lemma aj_112_211 : adj ![1, 1, 2] ![2, 1, 1] := by decide

lemma aj_112_212 : adj ![1, 1, 2] ![2, 1, 2] := by decide

lemma aj_112_220 : adj ![1, 1, 2] ![2, 2, 0] := by decide

lemma aj_112_221 : ¬ adj ![1, 1, 2] ![2, 2, 1] := by decide

lemma aj_112_222 : adj ![1, 1, 2] ![2, 2, 2] := by decide

lemma aj_120_000 : adj ![1, 2, 0] ![0, 0, 0] := by decide

lemma aj_120_001 : adj ![1, 2, 0] ![0, 0, 1] := by decide

lemma aj_120_002 : ¬ adj ![1, 2, 0] ![0, 0, 2] := by decide

lemma aj_120_010 : adj ![1, 2, 0] ![0, 1, 0] := by decide

lemma aj_120_011 : adj ![1, 2, 0] ![0, 1, 1] := by decide

lemma aj_120_012 : adj ![1, 2, 0] ![0, 1, 2] := by decide

lemma aj_120_020 : adj ![1, 2, 0] ![0, 2, 0] := by decide

lemma aj_120_021 : adj ![1, 2, 0] ![0, 2, 1] := by decide

lemma aj_120_022 : adj ![1, 2, 0] ![0, 2, 2] := by decide

lemma aj_120_100 : adj ![1, 2, 0] ![1, 0, 0] := by decide

lemma aj_120_101 : adj ![1, 2, 0] ![1, 0, 1] := by decide

lemma aj_120_102 : ¬ adj ![1, 2, 0] ![1, 0, 2] := by decide

lemma aj_120_110 : adj ![1, 2, 0] ![1, 1, 0] := by decide

lemma aj_120_111 : adj ![1, 2, 0] ![1, 1, 1] := by decide

lemma aj_120_112 : adj ![1, 2, 0] ![1, 1, 2] := by decide

lemma aj_120_120 : adj ![1, 2, 0] ![1, 2, 0] := by decide

lemma aj_120_121 : adj ![1, 2, 0] ![1, 2, 1] := by decide

lemma aj_120_122 : adj ![1, 2, 0] ![1, 2, 2] := by decide

lemma aj_120_200 : adj ![1, 2, 0] ![2, 0, 0] := by decide

lemma aj_120_201 : adj ![1, 2, 0] ![2, 0, 1] := by decide

lemma aj_120_202 : ¬ adj ![1, 2, 0] ![2, 0, 2] := by decide

lemma aj_120_210 : ¬ adj ![1, 2, 0] ![2, 1, 0] := by decide

lemma aj_120_211 : ¬ adj ![1, 2, 0] ![2, 1, 1] := by decide

lemma aj_120_212 : ¬ adj ![1, 2, 0] ![2, 1, 2] := by decide

lemma aj_120_220 : adj ![1, 2, 0] ![2, 2, 0] := by decide

lemma aj_120_221 : adj ![1, 2, 0] ![2, 2, 1] := by decide

lemma aj_120_222 : adj ![1, 2, 0] ![2, 2, 2] := by decide

lemma aj_121_000 : adj ![1, 2, 1] ![0, 0, 0] := by decide

lemma aj_121_001 : adj ![1, 2, 1] ![0, 0, 1] := by decide

lemma aj_121_002 : adj ![1, 2, 1] ![0, 0, 2] := by decide

lemma aj_121_010 : adj ![1, 2, 1] ![0, 1, 0] := by decide

lemma aj_121_011 : adj ![1, 2, 1] ![0, 1, 1] := by decide

lemma aj_121_012 : ¬ adj ![1, 2, 1] ![0, 1, 2] := by decide

lemma aj_121_020 : adj ![1, 2, 1] ![0, 2, 0] := by decide

lemma aj_121_021 : adj ![1, 2, 1] ![0, 2, 1] := by decide

lemma aj_121_022 : adj ![1, 2, 1] ![0, 2, 2] := by decide

lemma aj_121_100 : adj ![1, 2, 1] ![1, 0, 0] := by decide

lemma aj_121_101 : adj ![1, 2, 1] ![1, 0, 1] := by decide

lemma aj_121_102 : adj ![1, 2, 1] ![1, 0, 2] := by decide

lemma aj_121_110 : adj ![1, 2, 1] ![1, 1, 0] := by decide

lemma aj_121_111 : adj ![1, 2, 1] ![1, 1, 1] := by decide

lemma aj_121_112 : ¬ adj ![1, 2, 1] ![1, 1, 2] := by decide

lemma aj_121_120 : adj ![1, 2, 1] ![1, 2, 0] := by decide

lemma aj_121_121 : adj ![1, 2, 1] ![1, 2, 1] := by decide

lemma aj_121_122 : adj ![1, 2, 1] ![1, 2, 2] := by decide

lemma aj_121_200 : adj ![1, 2, 1] ![2, 0, 0] := by decide

lemma aj_121_201 : adj ![1, 2, 1] ![2, 0, 1] := by decide

lemma aj_121_202 : adj ![1, 2, 1] ![2, 0, 2] := by decide

lemma aj_121_210 : ¬ adj ![1, 2, 1] ![2, 1, 0] := by decide

lemma aj_121_211 : ¬ adj ![1, 2, 1] ![2, 1, 1] := by decide

lemma aj_121_212 : ¬ adj ![1, 2, 1] ![2, 1, 2] := by decide

lemma aj_121_220 : adj ![1, 2, 1] ![2, 2, 0] := by decide

lemma aj_121_221 : adj ![1, 2, 1] ![2, 2, 1] := by decide

lemma aj_121_222 : adj ![1, 2, 1] ![2, 2, 2] := by decide

lemma aj_122_000 : adj ![1, 2, 2] ![0, 0, 0] := by decide

lemma aj_122_001 : adj ![1, 2, 2] ![0, 0, 1] := by decide

lemma aj_122_002 : adj ![1, 2, 2] ![0, 0, 2] := by decide

lemma aj_122_010 : adj ![1, 2, 2] ![0, 1, 0] := by decide

lemma aj_122_011 : adj ![1, 2, 2] ![0, 1, 1] := by decide

lemma aj_122_012 : adj ![1, 2, 2] ![0, 1, 2] := by decide

lemma aj_122_020 : adj ![1, 2, 2] ![0, 2, 0] := by decide

lemma aj_122_021 : adj ![1, 2, 2] ![0, 2, 1] := by decide

lemma aj_122_022 : ¬ adj ![1, 2, 2] ![0, 2, 2] := by decide

lemma aj_122_100 : adj ![1, 2, 2] ![1, 0, 0] := by decide

lemma aj_122_101 : adj ![1, 2, 2] ![1, 0, 1] := by decide

lemma aj_122_102 : adj ![1, 2, 2] ![1, 0, 2] := by decide

lemma aj_122_110 : adj ![1, 2, 2] ![1, 1, 0] := by decide

lemma aj_122_111 : adj ![1, 2, 2] ![1, 1, 1] := by decide

lemma aj_122_112 : adj ![1, 2, 2] ![1, 1, 2] := by decide

lemma aj_122_120 : adj ![1, 2, 2] ![1, 2, 0] := by decide

lemma aj_122_121 : adj ![1, 2, 2] ![1, 2, 1] := by decide

lemma aj_122_122 : ¬ adj ![1, 2, 2] ![1, 2, 2] := by decide

lemma aj_122_200 : adj ![1, 2, 2] ![2, 0, 0] := by decide

lemma aj_122_201 : adj ![1, 2, 2] ![2, 0, 1] := by decide

lemma aj_122_202 : adj ![1, 2, 2] ![2, 0, 2] := by decide

lemma aj_122_210 : ¬ adj ![1, 2, 2] ![2, 1, 0] := by decide

lemma aj_122_211 : ¬ adj ![1, 2, 2] ![2, 1, 1] := by decide

lemma aj_122_212 : ¬ adj ![1, 2, 2] ![2, 1, 2] := by decide

lemma aj_122_220 : adj ![1, 2, 2] ![2, 2, 0] := by decide

lemma aj_122_221 : adj ![1, 2, 2] ![2, 2, 1] := by decide

lemma aj_122_222 : ¬ adj ![1, 2, 2] ![2, 2, 2] := by decide

lemma aj_200_000 : ¬ adj ![2, 0, 0] ![0, 0, 0] := by decide

lemma aj_200_001 : adj ![2, 0, 0] ![0, 0, 1] := by decide

lemma aj_200_002 : adj ![2, 0, 0] ![0, 0, 2] := by decide

lemma aj_200_010 : adj ![2, 0, 0] ![0, 1, 0] := by decide

lemma aj_200_011 : adj ![2, 0, 0] ![0, 1, 1] := by decide

lemma aj_200_012 : adj ![2, 0, 0] ![0, 1, 2] := by decide

lemma aj_200_020 : ¬ adj ![2, 0, 0] ![0, 2, 0] := by decide

lemma aj_200_021 : ¬ adj ![2, 0, 0] ![0, 2, 1] := by decide

lemma aj_200_022 : ¬ adj ![2, 0, 0] ![0, 2, 2] := by decide

lemma aj_200_100 : ¬ adj ![2, 0, 0] ![1, 0, 0] := by decide

lemma aj_200_101 : adj ![2, 0, 0] ![1, 0, 1] := by decide

lemma aj_200_102 : adj ![2, 0, 0] ![1, 0, 2] := by decide

lemma aj_200_110 : adj ![2, 0, 0] ![1, 1, 0] := by decide

lemma aj_200_111 : adj ![2, 0, 0] ![1, 1, 1] := by decide

lemma aj_200_112 : adj ![2, 0, 0] ![1, 1, 2] := by decide

lemma aj_200_120 : adj ![2, 0, 0] ![1, 2, 0] := by decide

lemma aj_200_121 : adj ![2, 0, 0] ![1, 2, 1] := by decide

lemma aj_200_122 : adj ![2, 0, 0] ![1, 2, 2] := by decide

lemma aj_200_200 : ¬ adj ![2, 0, 0] ![2, 0, 0] := by decide

lemma aj_200_201 : adj ![2, 0, 0] ![2, 0, 1] := by decide

lemma aj_200_202 : adj ![2, 0, 0] ![2, 0, 2] := by decide

lemma aj_200_210 : adj ![2, 0, 0] ![2, 1, 0] := by decide

lemma aj_200_211 : adj ![2, 0, 0] ![2, 1, 1] := by decide

lemma aj_200_212 : adj ![2, 0, 0] ![2, 1, 2] := by decide

lemma aj_200_220 : adj ![2, 0, 0] ![2, 2, 0] := by decide

lemma aj_200_221 : adj ![2, 0, 0] ![2, 2, 1] := by decide

lemma aj_200_222 : adj ![2, 0, 0] ![2, 2, 2] := by decide

lemma aj_201_000 : adj ![2, 0, 1] ![0, 0, 0] := by decide

lemma aj_201_001 : adj ![2, 0, 1] ![0, 0, 1] := by decide

lemma aj_201_002 : adj ![2, 0, 1] ![0, 0, 2] := by decide

lemma aj_201_010 : ¬ adj ![2, 0, 1] ![0, 1, 0] := by decide

lemma aj_201_011 : adj ![2, 0, 1] ![0, 1, 1] := by decide

lemma aj_201_012 : adj ![2, 0, 1] ![0, 1, 2] := by decide

lemma aj_201_020 : ¬ adj ![2, 0, 1] ![0, 2, 0] := by decide

lemma aj_201_021 : ¬ adj ![2, 0, 1] ![0, 2, 1] := by decide

lemma aj_201_022 : ¬ adj ![2, 0, 1] ![0, 2, 2] := by decide

lemma aj_201_100 : adj ![2, 0, 1] ![1, 0, 0] := by decide

lemma aj_201_101 : adj ![2, 0, 1] ![1, 0, 1] := by decide

lemma aj_201_102 : adj ![2, 0, 1] ![1, 0, 2] := by decide

lemma aj_201_110 : ¬ adj ![2, 0, 1] ![1, 1, 0] := by decide

lemma aj_201_111 : adj ![2, 0, 1] ![1, 1, 1] := by decide

lemma aj_201_112 : adj ![2, 0, 1] ![1, 1, 2] := by decide

lemma aj_201_120 : adj ![2, 0, 1] ![1, 2, 0] := by decide

lemma aj_201_121 : adj ![2, 0, 1] ![1, 2, 1] := by decide

lemma aj_201_122 : adj ![2, 0, 1] ![1, 2, 2] := by decide

lemma aj_201_200 : adj ![2, 0, 1] ![2, 0, 0] := by decide

lemma aj_201_201 : adj ![2, 0, 1] ![2, 0, 1] := by decide

lemma aj_201_202 : adj ![2, 0, 1] ![2, 0, 2] := by decide

lemma aj_201_210 : ¬ adj ![2, 0, 1] ![2, 1, 0] := by decide

lemma aj_201_211 : adj ![2, 0, 1] ![2, 1, 1] := by decide

lemma aj_201_212 : adj ![2, 0, 1] ![2, 1, 2] := by decide

lemma aj_201_220 : adj ![2, 0, 1] ![2, 2, 0] := by decide

lemma aj_201_221 : adj ![2, 0, 1] ![2, 2, 1] := by decide

lemma aj_201_222 : adj ![2, 0, 1] ![2, 2, 2] := by decide

lemma aj_202_000 : adj ![2, 0, 2] ![0, 0, 0] := by decide

lemma aj_202_001 : adj ![2, 0, 2] ![0, 0, 1] := by decide

lemma aj_202_002 : adj ![2, 0, 2] ![0, 0, 2] := by decide

lemma aj_202_010 : adj ![2, 0, 2] ![0, 1, 0] := by decide

lemma aj_202_011 : adj ![2, 0, 2] ![0, 1, 1] := by decide

lemma aj_202_012 : adj ![2, 0, 2] ![0, 1, 2] := by decide

lemma aj_202_020 : ¬ adj ![2, 0, 2] ![0, 2, 0] := by decide

lemma aj_202_021 : ¬ adj ![2, 0, 2] ![0, 2, 1] := by decide

lemma aj_202_022 : ¬ adj ![2, 0, 2] ![0, 2, 2] := by decide

lemma aj_202_100 : adj ![2, 0, 2] ![1, 0, 0] := by decide

lemma aj_202_101 : adj ![2, 0, 2] ![1, 0, 1] := by decide

lemma aj_202_102 : adj ![2, 0, 2] ![1, 0, 2] := by decide

lemma aj_202_110 : adj ![2, 0, 2] ![1, 1, 0] := by decide

lemma aj_202_111 : adj ![2, 0, 2] ![1, 1, 1] := by decide

lemma aj_202_112 : adj ![2, 0, 2] ![1, 1, 2] := by decide

lemma aj_202_120 : ¬ adj ![2, 0, 2] ![1, 2, 0] := by decide

lemma aj_202_121 : adj ![2, 0, 2] ![1, 2, 1] := by decide

lemma aj_202_122 : adj ![2, 0, 2] ![1, 2, 2] := by decide

lemma aj_202_200 : adj ![2, 0, 2] ![2, 0, 0] := by decide

lemma aj_202_201 : adj ![2, 0, 2] ![2, 0, 1] := by decide

lemma aj_202_202 : adj ![2, 0, 2] ![2, 0, 2] := by decide

lemma aj_202_210 : adj ![2, 0, 2] ![2, 1, 0] := by decide

lemma aj_202_211 : adj ![2, 0, 2] ![2, 1, 1] := by decide

lemma aj_202_212 : adj ![2, 0, 2] ![2, 1, 2] := by decide

lemma aj_202_220 : ¬ adj ![2, 0, 2] ![2, 2, 0] := by decide

lemma aj_202_221 : adj ![2, 0, 2] ![2, 2, 1] := by decide

lemma aj_202_222 : adj ![2, 0, 2] ![2, 2, 2] := by decide

lemma aj_210_000 : adj ![2, 1, 0] ![0, 0, 0] := by decide

lemma aj_210_001 : ¬ adj ![2, 1, 0] ![0, 0, 1] := by decide

lemma aj_210_002 : adj ![2, 1, 0] ![0, 0, 2] := by decide

lemma aj_210_010 : adj ![2, 1, 0] ![0, 1, 0] := by decide

lemma aj_210_011 : adj ![2, 1, 0] ![0, 1, 1] := by decide

lemma aj_210_012 : adj ![2, 1, 0] ![0, 1, 2] := by decide

lemma aj_210_020 : adj ![2, 1, 0] ![0, 2, 0] := by decide

lemma aj_210_021 : adj ![2, 1, 0] ![0, 2, 1] := by decide

lemma aj_210_022 : adj ![2, 1, 0] ![0, 2, 2] := by decide

lemma aj_210_100 : adj ![2, 1, 0] ![1, 0, 0] := by decide

lemma aj_210_101 : ¬ adj ![2, 1, 0] ![1, 0, 1] := by decide

lemma aj_210_102 : adj ![2, 1, 0] ![1, 0, 2] := by decide

lemma aj_210_110 : adj ![2, 1, 0] ![1, 1, 0] := by decide

lemma aj_210_111 : adj ![2, 1, 0] ![1, 1, 1] := by decide

lemma aj_210_112 : adj ![2, 1, 0] ![1, 1, 2] := by decide

lemma aj_210_120 : ¬ adj ![2, 1, 0] ![1, 2, 0] := by decide

lemma aj_210_121 : ¬ adj ![2, 1, 0] ![1, 2, 1] := by decide

lemma aj_210_122 : ¬ adj ![2, 1, 0] ![1, 2, 2] := by decide

lemma aj_210_200 : adj ![2, 1, 0] ![2, 0, 0] := by decide

lemma aj_210_201 : ¬ adj ![2, 1, 0] ![2, 0, 1] := by decide

lemma aj_210_202 : adj ![2, 1, 0] ![2, 0, 2] := by decide

lemma aj_210_210 : adj ![2, 1, 0] ![2, 1, 0] := by decide

lemma aj_210_211 : adj ![2, 1, 0] ![2, 1, 1] := by decide

lemma aj_210_212 : adj ![2, 1, 0] ![2, 1, 2] := by decide

lemma aj_210_220 : adj ![2, 1, 0] ![2, 2, 0] := by decide

lemma aj_210_221 : adj ![2, 1, 0] ![2, 2, 1] := by decide

lemma aj_210_222 : adj ![2, 1, 0] ![2, 2, 2] := by decide

lemma aj_211_000 : adj ![2, 1, 1] ![0, 0, 0] := by decide

lemma aj_211_001 : adj ![2, 1, 1] ![0, 0, 1] := by decide

lemma aj_211_002 : adj ![2, 1, 1] ![0, 0, 2] := by decide

lemma aj_211_010 : adj ![2, 1, 1] ![0, 1, 0] := by decide

lemma aj_211_011 : ¬ adj ![2, 1, 1] ![0, 1, 1] := by decide

lemma aj_211_012 : adj ![2, 1, 1] ![0, 1, 2] := by decide

lemma aj_211_020 : adj ![2, 1, 1] ![0, 2, 0] := by decide

lemma aj_211_021 : adj ![2, 1, 1] ![0, 2, 1] := by decide

lemma aj_211_022 : adj ![2, 1, 1] ![0, 2, 2] := by decide

lemma aj_211_100 : adj ![2, 1, 1] ![1, 0, 0] := by decide

lemma aj_211_101 : adj ![2, 1, 1] ![1, 0, 1] := by decide

lemma aj_211_102 : adj ![2, 1, 1] ![1, 0, 2] := by decide

lemma aj_211_110 : adj ![2, 1, 1] ![1, 1, 0] := by decide

lemma aj_211_111 : ¬ adj ![2, 1, 1] ![1, 1, 1] := by decide

lemma aj_211_112 : adj ![2, 1, 1] ![1, 1, 2] := by decide

lemma aj_211_120 : ¬ adj ![2, 1, 1] ![1, 2, 0] := by decide

lemma aj_211_121 : ¬ adj ![2, 1, 1] ![1, 2, 1] := by decide

lemma aj_211_122 : ¬ adj ![2, 1, 1] ![1, 2, 2] := by decide

lemma aj_211_200 : adj ![2, 1, 1] ![2, 0, 0] := by decide

lemma aj_211_201 : adj ![2, 1, 1] ![2, 0, 1] := by decide

lemma aj_211_202 : adj ![2, 1, 1] ![2, 0, 2] := by decide

lemma aj_211_210 : adj ![2, 1, 1] ![2, 1, 0] := by decide

lemma aj_211_211 : ¬ adj ![2, 1, 1] ![2, 1, 1] := by decide

lemma aj_211_212 : adj ![2, 1, 1] ![2, 1, 2] := by decide

lemma aj_211_220 : adj ![2, 1, 1] ![2, 2, 0] := by decide

lemma aj_211_221 : adj ![2, 1, 1] ![2, 2, 1] := by decide

lemma aj_211_222 : adj ![2, 1, 1] ![2, 2, 2] := by decide

lemma aj_212_000 : adj ![2, 1, 2] ![0, 0, 0] := by decide

lemma aj_212_001 : adj ![2, 1, 2] ![0, 0, 1] := by decide

lemma aj_212_002 : adj ![2, 1, 2] ![0, 0, 2] := by decide

lemma aj_212_010 : adj ![2, 1, 2] ![0, 1, 0] := by decide

lemma aj_212_011 : adj ![2, 1, 2] ![0, 1, 1] := by decide

lemma aj_212_012 : adj ![2, 1, 2] ![0, 1, 2] := by decide

lemma aj_212_020 : adj ![2, 1, 2] ![0, 2, 0] := by decide

lemma aj_212_021 : ¬ adj ![2, 1, 2] ![0, 2, 1] := by decide

lemma aj_212_022 : adj ![2, 1, 2] ![0, 2, 2] := by decide

lemma aj_212_100 : adj ![2, 1, 2] ![1, 0, 0] := by decide

lemma aj_212_101 : adj ![2, 1, 2] ![1, 0, 1] := by decide

lemma aj_212_102 : adj ![2, 1, 2] ![1, 0, 2] := by decide

lemma aj_212_110 : adj ![2, 1, 2] ![1, 1, 0] := by decide

lemma aj_212_111 : adj ![2, 1, 2] ![1, 1, 1] := by decide

lemma aj_212_112 : adj ![2, 1, 2] ![1, 1, 2] := by decide

lemma aj_212_120 : ¬ adj ![2, 1, 2] ![1, 2, 0] := by decide

lemma aj_212_121 : ¬ adj ![2, 1, 2] ![1, 2, 1] := by decide

lemma aj_212_122 : ¬ adj ![2, 1, 2] ![1, 2, 2] := by decide

lemma aj_212_200 : adj ![2, 1, 2] ![2, 0, 0] := by decide

lemma aj_212_201 : adj ![2, 1, 2] ![2, 0, 1] := by decide

lemma aj_212_202 : adj ![2, 1, 2] ![2, 0, 2] := by decide

lemma aj_212_210 : adj ![2, 1, 2] ![2, 1, 0] := by decide

lemma aj_212_211 : adj ![2, 1, 2] ![2, 1, 1] := by decide

lemma aj_212_212 : adj ![2, 1, 2] ![2, 1, 2] := by decide

lemma aj_212_220 : adj ![2, 1, 2] ![2, 2, 0] := by decide

lemma aj_212_221 : ¬ adj ![2, 1, 2] ![2, 2, 1] := by decide

lemma aj_212_222 : adj ![2, 1, 2] ![2, 2, 2] := by decide

lemma aj_220_000 : adj ![2, 2, 0] ![0, 0, 0] := by decide

lemma aj_220_001 : adj ![2, 2, 0] ![0, 0, 1] := by decide

lemma aj_220_002 : ¬ adj ![2, 2, 0] ![0, 0, 2] := by decide

lemma aj_220_010 : adj ![2, 2, 0] ![0, 1, 0] := by decide

lemma aj_220_011 : adj ![2, 2, 0] ![0, 1, 1] := by decide

lemma aj_220_012 : adj ![2, 2, 0] ![0, 1, 2] := by decide

lemma aj_220_020 : adj ![2, 2, 0] ![0, 2, 0] := by decide

lemma aj_220_021 : adj ![2, 2, 0] ![0, 2, 1] := by decide

lemma aj_220_022 : adj ![2, 2, 0] ![0, 2, 2] := by decide

lemma aj_220_100 : adj ![2, 2, 0] ![1, 0, 0] := by decide

lemma aj_220_101 : adj ![2, 2, 0] ![1, 0, 1] := by decide

lemma aj_220_102 : ¬ adj ![2, 2, 0] ![1, 0, 2] := by decide

lemma aj_220_110 : adj ![2, 2, 0] ![1, 1, 0] := by decide

lemma aj_220_111 : adj ![2, 2, 0] ![1, 1, 1] := by decide

lemma aj_220_112 : adj ![2, 2, 0] ![1, 1, 2] := by decide

lemma aj_220_120 : adj ![2, 2, 0] ![1, 2, 0] := by decide

lemma aj_220_121 : adj ![2, 2, 0] ![1, 2, 1] := by decide

lemma aj_220_122 : adj ![2, 2, 0] ![1, 2, 2] := by decide

lemma aj_220_200 : adj ![2, 2, 0] ![2, 0, 0] := by decide

lemma aj_220_201 : adj ![2, 2, 0] ![2, 0, 1] := by decide

lemma aj_220_202 : ¬ adj ![2, 2, 0] ![2, 0, 2] := by decide

lemma aj_220_210 : adj ![2, 2, 0] ![2, 1, 0] := by decide

lemma aj_220_211 : adj ![2, 2, 0] ![2, 1, 1] := by decide

lemma aj_220_212 : adj ![2, 2, 0] ![2, 1, 2] := by decide

lemma aj_220_220 : ¬ adj ![2, 2, 0] ![2, 2, 0] := by decide

lemma aj_220_221 : ¬ adj ![2, 2, 0] ![2, 2, 1] := by decide

lemma aj_220_222 : ¬ adj ![2, 2, 0] ![2, 2, 2] := by decide

lemma aj_221_000 : adj ![2, 2, 1] ![0, 0, 0] := by decide

lemma aj_221_001 : adj ![2, 2, 1] ![0, 0, 1] := by decide

lemma aj_221_002 : adj ![2, 2, 1] ![0, 0, 2] := by decide

lemma aj_221_010 : adj ![2, 2, 1] ![0, 1, 0] := by decide

lemma aj_221_011 : adj ![2, 2, 1] ![0, 1, 1] := by decide

lemma aj_221_012 : ¬ adj ![2, 2, 1] ![0, 1, 2] := by decide

lemma aj_221_020 : adj ![2, 2, 1] ![0, 2, 0] := by decide

lemma aj_221_021 : adj ![2, 2, 1] ![0, 2, 1] := by decide

lemma aj_221_022 : adj ![2, 2, 1] ![0, 2, 2] := by decide

lemma aj_221_100 : adj ![2, 2, 1] ![1, 0, 0] := by decide

lemma aj_221_101 : adj ![2, 2, 1] ![1, 0, 1] := by decide

lemma aj_221_102 : adj ![2, 2, 1] ![1, 0, 2] := by decide

lemma aj_221_110 : adj ![2, 2, 1] ![1, 1, 0] := by decide

lemma aj_221_111 : adj ![2, 2, 1] ![1, 1, 1] := by decide

lemma aj_221_112 : ¬ adj ![2, 2, 1] ![1, 1, 2] := by decide

lemma aj_221_120 : adj ![2, 2, 1] ![1, 2, 0] := by decide

lemma aj_221_121 : adj ![2, 2, 1] ![1, 2, 1] := by decide

lemma aj_221_122 : adj ![2, 2, 1] ![1, 2, 2] := by decide

lemma aj_221_200 : adj ![2, 2, 1] ![2, 0, 0] := by decide

lemma aj_221_201 : adj ![2, 2, 1] ![2, 0, 1] := by decide

lemma aj_221_202 : adj ![2, 2, 1] ![2, 0, 2] := by decide

lemma aj_221_210 : adj ![2, 2, 1] ![2, 1, 0] := by decide

lemma aj_221_211 : adj ![2, 2, 1] ![2, 1, 1] := by decide

lemma aj_221_212 : ¬ adj ![2, 2, 1] ![2, 1, 2] := by decide

lemma aj_221_220 : ¬ adj ![2, 2, 1] ![2, 2, 0] := by decide

lemma aj_221_221 : ¬ adj ![2, 2, 1] ![2, 2, 1] := by decide

lemma aj_221_222 : ¬ adj ![2, 2, 1] ![2, 2, 2] := by decide

lemma aj_222_000 : adj ![2, 2, 2] ![0, 0, 0] := by decide

lemma aj_222_001 : adj ![2, 2, 2] ![0, 0, 1] := by decide

lemma aj_222_002 : adj ![2, 2, 2] ![0, 0, 2] := by decide

lemma aj_222_010 : adj ![2, 2, 2] ![0, 1, 0] := by decide

lemma aj_222_011 : adj ![2, 2, 2] ![0, 1, 1] := by decide

lemma aj_222_012 : adj ![2, 2, 2] ![0, 1, 2] := by decide

lemma aj_222_020 : adj ![2, 2, 2] ![0, 2, 0] := by decide

lemma aj_222_021 : adj ![2, 2, 2] ![0, 2, 1] := by decide

lemma aj_222_022 : ¬ adj ![2, 2, 2] ![0, 2, 2] := by decide

lemma aj_222_100 : adj ![2, 2, 2] ![1, 0, 0] := by decide

lemma aj_222_101 : adj ![2, 2, 2] ![1, 0, 1] := by decide

lemma aj_222_102 : adj ![2, 2, 2] ![1, 0, 2] := by decide

lemma aj_222_110 : adj ![2, 2, 2] ![1, 1, 0] := by decide

lemma aj_222_111 : adj ![2, 2, 2] ![1, 1, 1] := by decide

lemma aj_222_112 : adj ![2, 2, 2] ![1, 1, 2] := by decide

lemma aj_222_120 : adj ![2, 2, 2] ![1, 2, 0] := by decide

lemma aj_222_121 : adj ![2, 2, 2] ![1, 2, 1] := by decide

lemma aj_222_122 : ¬ adj ![2, 2, 2] ![1, 2, 2] := by decide

lemma aj_222_200 : adj ![2, 2, 2] ![2, 0, 0] := by decide

lemma aj_222_201 : adj ![2, 2, 2] ![2, 0, 1] := by decide

lemma aj_222_202 : adj ![2, 2, 2] ![2, 0, 2] := by decide

lemma aj_222_210 : adj ![2, 2, 2] ![2, 1, 0] := by decide

lemma aj_222_211 : adj ![2, 2, 2] ![2, 1, 1] := by decide

lemma aj_222_212 : adj ![2, 2, 2] ![2, 1, 2] := by decide

lemma aj_222_220 : ¬ adj ![2, 2, 2] ![2, 2, 0] := by decide

lemma aj_222_221 : ¬ adj ![2, 2, 2] ![2, 2, 1] := by decide

lemma aj_222_222 : ¬ adj ![2, 2, 2] ![2, 2, 2] := by decide

lemma st_0_000 (m : ℕ) : F (m + 1) 0 ![0, 0, 0] = F m 1 ![0, 1, 0] + F m 1 ![0, 1, 1] + F m 1 ![0, 1, 2] + F m 1 ![0, 2, 0] + F m 1 ![0, 2, 1] + F m 1 ![0, 2, 2] + F m 1 ![1, 0, 1] + F m 1 ![1, 0, 2] + F m 1 ![1, 1, 0] + F m 1 ![1, 1, 1] + F m 1 ![1, 1, 2] + F m 1 ![1, 2, 0] + F m 1 ![1, 2, 1] + F m 1 ![1, 2, 2] + F m 1 ![2, 0, 1] + F m 1 ![2, 0, 2] + F m 1 ![2, 1, 0] + F m 1 ![2, 1, 1] + F m 1 ![2, 1, 2] + F m 1 ![2, 2, 0] + F m 1 ![2, 2, 1] + F m 1 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_0_000, nN_0_000, aj_000_000, aj_000_001, aj_000_002, aj_000_010, aj_000_011, aj_000_012, aj_000_020, aj_000_021, aj_000_022, aj_000_100, aj_000_101, aj_000_102, aj_000_110, aj_000_111, aj_000_112, aj_000_120, aj_000_121, aj_000_122, aj_000_200, aj_000_201, aj_000_202, aj_000_210, aj_000_211, aj_000_212, aj_000_220, aj_000_221, aj_000_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_0_001 (m : ℕ) : F (m + 1) 0 ![0, 0, 1] = F m 2 ![0, 1, 1] + F m 2 ![0, 1, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 0, 0] + F m 2 ![1, 0, 1] + F m 2 ![1, 0, 2] + F m 2 ![1, 1, 1] + F m 2 ![1, 1, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 1] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 1] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_0_001, nN_0_001, aj_001_000, aj_001_001, aj_001_002, aj_001_010, aj_001_011, aj_001_012, aj_001_020, aj_001_021, aj_001_022, aj_001_100, aj_001_101, aj_001_102, aj_001_110, aj_001_111, aj_001_112, aj_001_120, aj_001_121, aj_001_122, aj_001_200, aj_001_201, aj_001_202, aj_001_210, aj_001_211, aj_001_212, aj_001_220, aj_001_221, aj_001_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_0_002 (m : ℕ) : F (m + 1) 0 ![0, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_0_002]

lemma st_0_010 (m : ℕ) : F (m + 1) 0 ![0, 1, 0] = F m 2 ![0, 0, 0] + F m 2 ![0, 0, 2] + F m 2 ![0, 1, 0] + F m 2 ![0, 1, 1] + F m 2 ![0, 1, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 1, 0] + F m 2 ![1, 1, 1] + F m 2 ![1, 1, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 0] + F m 2 ![2, 1, 1] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_0_010, nN_0_010, aj_010_000, aj_010_001, aj_010_002, aj_010_010, aj_010_011, aj_010_012, aj_010_020, aj_010_021, aj_010_022, aj_010_100, aj_010_101, aj_010_102, aj_010_110, aj_010_111, aj_010_112, aj_010_120, aj_010_121, aj_010_122, aj_010_200, aj_010_201, aj_010_202, aj_010_210, aj_010_211, aj_010_212, aj_010_220, aj_010_221, aj_010_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_0_011 (m : ℕ) : F (m + 1) 0 ![0, 1, 1] = F m 2 ![0, 0, 0] + F m 2 ![0, 0, 1] + F m 2 ![0, 0, 2] + F m 2 ![0, 1, 0] + F m 2 ![0, 1, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 1, 0] + F m 2 ![1, 1, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 1] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 0] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_0_011, nN_0_011, aj_011_000, aj_011_001, aj_011_002, aj_011_010, aj_011_011, aj_011_012, aj_011_020, aj_011_021, aj_011_022, aj_011_100, aj_011_101, aj_011_102, aj_011_110, aj_011_111, aj_011_112, aj_011_120, aj_011_121, aj_011_122, aj_011_200, aj_011_201, aj_011_202, aj_011_210, aj_011_211, aj_011_212, aj_011_220, aj_011_221, aj_011_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_0_012 (m : ℕ) : F (m + 1) 0 ![0, 1, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_0_012, nN_0_012, aj_012_000, aj_012_001, aj_012_002, aj_012_010, aj_012_011, aj_012_012, aj_012_020, aj_012_021, aj_012_022, aj_012_100, aj_012_101, aj_012_102, aj_012_110, aj_012_111, aj_012_112, aj_012_120, aj_012_121, aj_012_122, aj_012_200, aj_012_201, aj_012_202, aj_012_210, aj_012_211, aj_012_212, aj_012_220, aj_012_221, aj_012_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_0_020 (m : ℕ) : F (m + 1) 0 ![0, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_0_020]

lemma st_0_021 (m : ℕ) : F (m + 1) 0 ![0, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_0_021]

lemma st_0_022 (m : ℕ) : F (m + 1) 0 ![0, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_0_022]

lemma st_0_100 (m : ℕ) : F (m + 1) 0 ![1, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_0_100]

lemma st_0_101 (m : ℕ) : F (m + 1) 0 ![1, 0, 1] = 0 := by
  rw [F_succ, if_neg ok_0_101]

lemma st_0_102 (m : ℕ) : F (m + 1) 0 ![1, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_0_102]

lemma st_0_110 (m : ℕ) : F (m + 1) 0 ![1, 1, 0] = 0 := by
  rw [F_succ, if_neg ok_0_110]

lemma st_0_111 (m : ℕ) : F (m + 1) 0 ![1, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_0_111]

lemma st_0_112 (m : ℕ) : F (m + 1) 0 ![1, 1, 2] = 0 := by
  rw [F_succ, if_neg ok_0_112]

lemma st_0_120 (m : ℕ) : F (m + 1) 0 ![1, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_0_120]

lemma st_0_121 (m : ℕ) : F (m + 1) 0 ![1, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_0_121]

lemma st_0_122 (m : ℕ) : F (m + 1) 0 ![1, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_0_122]

lemma st_0_200 (m : ℕ) : F (m + 1) 0 ![2, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_0_200]

lemma st_0_201 (m : ℕ) : F (m + 1) 0 ![2, 0, 1] = 0 := by
  rw [F_succ, if_neg ok_0_201]

lemma st_0_202 (m : ℕ) : F (m + 1) 0 ![2, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_0_202]

lemma st_0_210 (m : ℕ) : F (m + 1) 0 ![2, 1, 0] = 0 := by
  rw [F_succ, if_neg ok_0_210]

lemma st_0_211 (m : ℕ) : F (m + 1) 0 ![2, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_0_211]

lemma st_0_212 (m : ℕ) : F (m + 1) 0 ![2, 1, 2] = 0 := by
  rw [F_succ, if_neg ok_0_212]

lemma st_0_220 (m : ℕ) : F (m + 1) 0 ![2, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_0_220]

lemma st_0_221 (m : ℕ) : F (m + 1) 0 ![2, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_0_221]

lemma st_0_222 (m : ℕ) : F (m + 1) 0 ![2, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_0_222]

lemma st_1_000 (m : ℕ) : F (m + 1) 1 ![0, 0, 0] = F m 1 ![0, 1, 0] + F m 1 ![0, 1, 1] + F m 1 ![0, 1, 2] + F m 1 ![0, 2, 0] + F m 1 ![0, 2, 1] + F m 1 ![0, 2, 2] + F m 1 ![1, 0, 1] + F m 1 ![1, 0, 2] + F m 1 ![1, 1, 0] + F m 1 ![1, 1, 1] + F m 1 ![1, 1, 2] + F m 1 ![1, 2, 0] + F m 1 ![1, 2, 1] + F m 1 ![1, 2, 2] + F m 1 ![2, 0, 1] + F m 1 ![2, 0, 2] + F m 1 ![2, 1, 0] + F m 1 ![2, 1, 1] + F m 1 ![2, 1, 2] + F m 1 ![2, 2, 0] + F m 1 ![2, 2, 1] + F m 1 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_000, nN_1_000, aj_000_000, aj_000_001, aj_000_002, aj_000_010, aj_000_011, aj_000_012, aj_000_020, aj_000_021, aj_000_022, aj_000_100, aj_000_101, aj_000_102, aj_000_110, aj_000_111, aj_000_112, aj_000_120, aj_000_121, aj_000_122, aj_000_200, aj_000_201, aj_000_202, aj_000_210, aj_000_211, aj_000_212, aj_000_220, aj_000_221, aj_000_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_001 (m : ℕ) : F (m + 1) 1 ![0, 0, 1] = F m 2 ![0, 1, 1] + F m 2 ![0, 1, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 0, 0] + F m 2 ![1, 0, 1] + F m 2 ![1, 0, 2] + F m 2 ![1, 1, 1] + F m 2 ![1, 1, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 1] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 1] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_001, nN_1_001, aj_001_000, aj_001_001, aj_001_002, aj_001_010, aj_001_011, aj_001_012, aj_001_020, aj_001_021, aj_001_022, aj_001_100, aj_001_101, aj_001_102, aj_001_110, aj_001_111, aj_001_112, aj_001_120, aj_001_121, aj_001_122, aj_001_200, aj_001_201, aj_001_202, aj_001_210, aj_001_211, aj_001_212, aj_001_220, aj_001_221, aj_001_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_002 (m : ℕ) : F (m + 1) 1 ![0, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_1_002]

lemma st_1_010 (m : ℕ) : F (m + 1) 1 ![0, 1, 0] = F m 2 ![0, 0, 0] + F m 2 ![0, 0, 2] + F m 2 ![0, 1, 0] + F m 2 ![0, 1, 1] + F m 2 ![0, 1, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 1, 0] + F m 2 ![1, 1, 1] + F m 2 ![1, 1, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 0] + F m 2 ![2, 1, 1] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_010, nN_1_010, aj_010_000, aj_010_001, aj_010_002, aj_010_010, aj_010_011, aj_010_012, aj_010_020, aj_010_021, aj_010_022, aj_010_100, aj_010_101, aj_010_102, aj_010_110, aj_010_111, aj_010_112, aj_010_120, aj_010_121, aj_010_122, aj_010_200, aj_010_201, aj_010_202, aj_010_210, aj_010_211, aj_010_212, aj_010_220, aj_010_221, aj_010_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_011 (m : ℕ) : F (m + 1) 1 ![0, 1, 1] = F m 2 ![0, 0, 0] + F m 2 ![0, 0, 1] + F m 2 ![0, 0, 2] + F m 2 ![0, 1, 0] + F m 2 ![0, 1, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 1, 0] + F m 2 ![1, 1, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 1] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 0] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_011, nN_1_011, aj_011_000, aj_011_001, aj_011_002, aj_011_010, aj_011_011, aj_011_012, aj_011_020, aj_011_021, aj_011_022, aj_011_100, aj_011_101, aj_011_102, aj_011_110, aj_011_111, aj_011_112, aj_011_120, aj_011_121, aj_011_122, aj_011_200, aj_011_201, aj_011_202, aj_011_210, aj_011_211, aj_011_212, aj_011_220, aj_011_221, aj_011_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_012 (m : ℕ) : F (m + 1) 1 ![0, 1, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_012, nN_1_012, aj_012_000, aj_012_001, aj_012_002, aj_012_010, aj_012_011, aj_012_012, aj_012_020, aj_012_021, aj_012_022, aj_012_100, aj_012_101, aj_012_102, aj_012_110, aj_012_111, aj_012_112, aj_012_120, aj_012_121, aj_012_122, aj_012_200, aj_012_201, aj_012_202, aj_012_210, aj_012_211, aj_012_212, aj_012_220, aj_012_221, aj_012_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_020 (m : ℕ) : F (m + 1) 1 ![0, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_1_020]

lemma st_1_021 (m : ℕ) : F (m + 1) 1 ![0, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_1_021]

lemma st_1_022 (m : ℕ) : F (m + 1) 1 ![0, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_1_022]

lemma st_1_100 (m : ℕ) : F (m + 1) 1 ![1, 0, 0] = F m 2 ![0, 0, 1] + F m 2 ![0, 0, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 0, 1] + F m 2 ![1, 0, 2] + F m 2 ![1, 1, 0] + F m 2 ![1, 1, 1] + F m 2 ![1, 1, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 1] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 0] + F m 2 ![2, 1, 1] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_100, nN_1_100, aj_100_000, aj_100_001, aj_100_002, aj_100_010, aj_100_011, aj_100_012, aj_100_020, aj_100_021, aj_100_022, aj_100_100, aj_100_101, aj_100_102, aj_100_110, aj_100_111, aj_100_112, aj_100_120, aj_100_121, aj_100_122, aj_100_200, aj_100_201, aj_100_202, aj_100_210, aj_100_211, aj_100_212, aj_100_220, aj_100_221, aj_100_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_101 (m : ℕ) : F (m + 1) 1 ![1, 0, 1] = F m 2 ![0, 0, 0] + F m 2 ![0, 0, 1] + F m 2 ![0, 0, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 0, 0] + F m 2 ![1, 0, 1] + F m 2 ![1, 0, 2] + F m 2 ![1, 1, 1] + F m 2 ![1, 1, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 1] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 1] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_101, nN_1_101, aj_101_000, aj_101_001, aj_101_002, aj_101_010, aj_101_011, aj_101_012, aj_101_020, aj_101_021, aj_101_022, aj_101_100, aj_101_101, aj_101_102, aj_101_110, aj_101_111, aj_101_112, aj_101_120, aj_101_121, aj_101_122, aj_101_200, aj_101_201, aj_101_202, aj_101_210, aj_101_211, aj_101_212, aj_101_220, aj_101_221, aj_101_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_102 (m : ℕ) : F (m + 1) 1 ![1, 0, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_102, nN_1_102, aj_102_000, aj_102_001, aj_102_002, aj_102_010, aj_102_011, aj_102_012, aj_102_020, aj_102_021, aj_102_022, aj_102_100, aj_102_101, aj_102_102, aj_102_110, aj_102_111, aj_102_112, aj_102_120, aj_102_121, aj_102_122, aj_102_200, aj_102_201, aj_102_202, aj_102_210, aj_102_211, aj_102_212, aj_102_220, aj_102_221, aj_102_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_110 (m : ℕ) : F (m + 1) 1 ![1, 1, 0] = F m 2 ![0, 0, 0] + F m 2 ![0, 0, 2] + F m 2 ![0, 1, 0] + F m 2 ![0, 1, 1] + F m 2 ![0, 1, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 0, 0] + F m 2 ![1, 0, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 0] + F m 2 ![2, 1, 1] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_110, nN_1_110, aj_110_000, aj_110_001, aj_110_002, aj_110_010, aj_110_011, aj_110_012, aj_110_020, aj_110_021, aj_110_022, aj_110_100, aj_110_101, aj_110_102, aj_110_110, aj_110_111, aj_110_112, aj_110_120, aj_110_121, aj_110_122, aj_110_200, aj_110_201, aj_110_202, aj_110_210, aj_110_211, aj_110_212, aj_110_220, aj_110_221, aj_110_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_111 (m : ℕ) : F (m + 1) 1 ![1, 1, 1] = F m 2 ![0, 0, 0] + F m 2 ![0, 0, 1] + F m 2 ![0, 0, 2] + F m 2 ![0, 1, 0] + F m 2 ![0, 1, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 0, 0] + F m 2 ![1, 0, 1] + F m 2 ![1, 0, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 1] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 0] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_111, nN_1_111, aj_111_000, aj_111_001, aj_111_002, aj_111_010, aj_111_011, aj_111_012, aj_111_020, aj_111_021, aj_111_022, aj_111_100, aj_111_101, aj_111_102, aj_111_110, aj_111_111, aj_111_112, aj_111_120, aj_111_121, aj_111_122, aj_111_200, aj_111_201, aj_111_202, aj_111_210, aj_111_211, aj_111_212, aj_111_220, aj_111_221, aj_111_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_112 (m : ℕ) : F (m + 1) 1 ![1, 1, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_112, nN_1_112, aj_112_000, aj_112_001, aj_112_002, aj_112_010, aj_112_011, aj_112_012, aj_112_020, aj_112_021, aj_112_022, aj_112_100, aj_112_101, aj_112_102, aj_112_110, aj_112_111, aj_112_112, aj_112_120, aj_112_121, aj_112_122, aj_112_200, aj_112_201, aj_112_202, aj_112_210, aj_112_211, aj_112_212, aj_112_220, aj_112_221, aj_112_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_120 (m : ℕ) : F (m + 1) 1 ![1, 2, 0] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_120, nN_1_120, aj_120_000, aj_120_001, aj_120_002, aj_120_010, aj_120_011, aj_120_012, aj_120_020, aj_120_021, aj_120_022, aj_120_100, aj_120_101, aj_120_102, aj_120_110, aj_120_111, aj_120_112, aj_120_120, aj_120_121, aj_120_122, aj_120_200, aj_120_201, aj_120_202, aj_120_210, aj_120_211, aj_120_212, aj_120_220, aj_120_221, aj_120_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_121 (m : ℕ) : F (m + 1) 1 ![1, 2, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_121, nN_1_121, aj_121_000, aj_121_001, aj_121_002, aj_121_010, aj_121_011, aj_121_012, aj_121_020, aj_121_021, aj_121_022, aj_121_100, aj_121_101, aj_121_102, aj_121_110, aj_121_111, aj_121_112, aj_121_120, aj_121_121, aj_121_122, aj_121_200, aj_121_201, aj_121_202, aj_121_210, aj_121_211, aj_121_212, aj_121_220, aj_121_221, aj_121_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_122 (m : ℕ) : F (m + 1) 1 ![1, 2, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_1_122, nN_1_122, aj_122_000, aj_122_001, aj_122_002, aj_122_010, aj_122_011, aj_122_012, aj_122_020, aj_122_021, aj_122_022, aj_122_100, aj_122_101, aj_122_102, aj_122_110, aj_122_111, aj_122_112, aj_122_120, aj_122_121, aj_122_122, aj_122_200, aj_122_201, aj_122_202, aj_122_210, aj_122_211, aj_122_212, aj_122_220, aj_122_221, aj_122_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_200 (m : ℕ) : F (m + 1) 1 ![2, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_1_200]

lemma st_1_201 (m : ℕ) : F (m + 1) 1 ![2, 0, 1] = 0 := by
  rw [F_succ, if_neg ok_1_201]

lemma st_1_202 (m : ℕ) : F (m + 1) 1 ![2, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_1_202]

lemma st_1_210 (m : ℕ) : F (m + 1) 1 ![2, 1, 0] = 0 := by
  rw [F_succ, if_neg ok_1_210]

lemma st_1_211 (m : ℕ) : F (m + 1) 1 ![2, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_1_211]

lemma st_1_212 (m : ℕ) : F (m + 1) 1 ![2, 1, 2] = 0 := by
  rw [F_succ, if_neg ok_1_212]

lemma st_1_220 (m : ℕ) : F (m + 1) 1 ![2, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_1_220]

lemma st_1_221 (m : ℕ) : F (m + 1) 1 ![2, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_1_221]

lemma st_1_222 (m : ℕ) : F (m + 1) 1 ![2, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_1_222]

lemma st_2_000 (m : ℕ) : F (m + 1) 2 ![0, 0, 0] = F m 2 ![0, 1, 0] + F m 2 ![0, 1, 1] + F m 2 ![0, 1, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 0, 1] + F m 2 ![1, 0, 2] + F m 2 ![1, 1, 0] + F m 2 ![1, 1, 1] + F m 2 ![1, 1, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 1] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 0] + F m 2 ![2, 1, 1] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_000, nN_2_000, aj_000_000, aj_000_001, aj_000_002, aj_000_010, aj_000_011, aj_000_012, aj_000_020, aj_000_021, aj_000_022, aj_000_100, aj_000_101, aj_000_102, aj_000_110, aj_000_111, aj_000_112, aj_000_120, aj_000_121, aj_000_122, aj_000_200, aj_000_201, aj_000_202, aj_000_210, aj_000_211, aj_000_212, aj_000_220, aj_000_221, aj_000_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_001 (m : ℕ) : F (m + 1) 2 ![0, 0, 1] = F m 2 ![0, 1, 1] + F m 2 ![0, 1, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 0, 0] + F m 2 ![1, 0, 1] + F m 2 ![1, 0, 2] + F m 2 ![1, 1, 1] + F m 2 ![1, 1, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 1] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 1] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_001, nN_2_001, aj_001_000, aj_001_001, aj_001_002, aj_001_010, aj_001_011, aj_001_012, aj_001_020, aj_001_021, aj_001_022, aj_001_100, aj_001_101, aj_001_102, aj_001_110, aj_001_111, aj_001_112, aj_001_120, aj_001_121, aj_001_122, aj_001_200, aj_001_201, aj_001_202, aj_001_210, aj_001_211, aj_001_212, aj_001_220, aj_001_221, aj_001_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_002 (m : ℕ) : F (m + 1) 2 ![0, 0, 2] = F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_002, nN_2_002, aj_002_000, aj_002_001, aj_002_002, aj_002_010, aj_002_011, aj_002_012, aj_002_020, aj_002_021, aj_002_022, aj_002_100, aj_002_101, aj_002_102, aj_002_110, aj_002_111, aj_002_112, aj_002_120, aj_002_121, aj_002_122, aj_002_200, aj_002_201, aj_002_202, aj_002_210, aj_002_211, aj_002_212, aj_002_220, aj_002_221, aj_002_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_010 (m : ℕ) : F (m + 1) 2 ![0, 1, 0] = F m 2 ![0, 0, 0] + F m 2 ![0, 0, 2] + F m 2 ![0, 1, 0] + F m 2 ![0, 1, 1] + F m 2 ![0, 1, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 1, 0] + F m 2 ![1, 1, 1] + F m 2 ![1, 1, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 0] + F m 2 ![2, 1, 1] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_010, nN_2_010, aj_010_000, aj_010_001, aj_010_002, aj_010_010, aj_010_011, aj_010_012, aj_010_020, aj_010_021, aj_010_022, aj_010_100, aj_010_101, aj_010_102, aj_010_110, aj_010_111, aj_010_112, aj_010_120, aj_010_121, aj_010_122, aj_010_200, aj_010_201, aj_010_202, aj_010_210, aj_010_211, aj_010_212, aj_010_220, aj_010_221, aj_010_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_011 (m : ℕ) : F (m + 1) 2 ![0, 1, 1] = F m 2 ![0, 0, 0] + F m 2 ![0, 0, 1] + F m 2 ![0, 0, 2] + F m 2 ![0, 1, 0] + F m 2 ![0, 1, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 1, 0] + F m 2 ![1, 1, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 1] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 0] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_011, nN_2_011, aj_011_000, aj_011_001, aj_011_002, aj_011_010, aj_011_011, aj_011_012, aj_011_020, aj_011_021, aj_011_022, aj_011_100, aj_011_101, aj_011_102, aj_011_110, aj_011_111, aj_011_112, aj_011_120, aj_011_121, aj_011_122, aj_011_200, aj_011_201, aj_011_202, aj_011_210, aj_011_211, aj_011_212, aj_011_220, aj_011_221, aj_011_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_012 (m : ℕ) : F (m + 1) 2 ![0, 1, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_012, nN_2_012, aj_012_000, aj_012_001, aj_012_002, aj_012_010, aj_012_011, aj_012_012, aj_012_020, aj_012_021, aj_012_022, aj_012_100, aj_012_101, aj_012_102, aj_012_110, aj_012_111, aj_012_112, aj_012_120, aj_012_121, aj_012_122, aj_012_200, aj_012_201, aj_012_202, aj_012_210, aj_012_211, aj_012_212, aj_012_220, aj_012_221, aj_012_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_020 (m : ℕ) : F (m + 1) 2 ![0, 2, 0] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_020, nN_2_020, aj_020_000, aj_020_001, aj_020_002, aj_020_010, aj_020_011, aj_020_012, aj_020_020, aj_020_021, aj_020_022, aj_020_100, aj_020_101, aj_020_102, aj_020_110, aj_020_111, aj_020_112, aj_020_120, aj_020_121, aj_020_122, aj_020_200, aj_020_201, aj_020_202, aj_020_210, aj_020_211, aj_020_212, aj_020_220, aj_020_221, aj_020_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_021 (m : ℕ) : F (m + 1) 2 ![0, 2, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_021, nN_2_021, aj_021_000, aj_021_001, aj_021_002, aj_021_010, aj_021_011, aj_021_012, aj_021_020, aj_021_021, aj_021_022, aj_021_100, aj_021_101, aj_021_102, aj_021_110, aj_021_111, aj_021_112, aj_021_120, aj_021_121, aj_021_122, aj_021_200, aj_021_201, aj_021_202, aj_021_210, aj_021_211, aj_021_212, aj_021_220, aj_021_221, aj_021_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_022 (m : ℕ) : F (m + 1) 2 ![0, 2, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_2_022, nN_2_022, aj_022_000, aj_022_001, aj_022_002, aj_022_010, aj_022_011, aj_022_012, aj_022_020, aj_022_021, aj_022_022, aj_022_100, aj_022_101, aj_022_102, aj_022_110, aj_022_111, aj_022_112, aj_022_120, aj_022_121, aj_022_122, aj_022_200, aj_022_201, aj_022_202, aj_022_210, aj_022_211, aj_022_212, aj_022_220, aj_022_221, aj_022_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_100 (m : ℕ) : F (m + 1) 2 ![1, 0, 0] = F m 2 ![0, 0, 1] + F m 2 ![0, 0, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 0, 1] + F m 2 ![1, 0, 2] + F m 2 ![1, 1, 0] + F m 2 ![1, 1, 1] + F m 2 ![1, 1, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 1] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 0] + F m 2 ![2, 1, 1] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_100, nN_2_100, aj_100_000, aj_100_001, aj_100_002, aj_100_010, aj_100_011, aj_100_012, aj_100_020, aj_100_021, aj_100_022, aj_100_100, aj_100_101, aj_100_102, aj_100_110, aj_100_111, aj_100_112, aj_100_120, aj_100_121, aj_100_122, aj_100_200, aj_100_201, aj_100_202, aj_100_210, aj_100_211, aj_100_212, aj_100_220, aj_100_221, aj_100_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_101 (m : ℕ) : F (m + 1) 2 ![1, 0, 1] = F m 2 ![0, 0, 0] + F m 2 ![0, 0, 1] + F m 2 ![0, 0, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 0, 0] + F m 2 ![1, 0, 1] + F m 2 ![1, 0, 2] + F m 2 ![1, 1, 1] + F m 2 ![1, 1, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 1] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 1] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_101, nN_2_101, aj_101_000, aj_101_001, aj_101_002, aj_101_010, aj_101_011, aj_101_012, aj_101_020, aj_101_021, aj_101_022, aj_101_100, aj_101_101, aj_101_102, aj_101_110, aj_101_111, aj_101_112, aj_101_120, aj_101_121, aj_101_122, aj_101_200, aj_101_201, aj_101_202, aj_101_210, aj_101_211, aj_101_212, aj_101_220, aj_101_221, aj_101_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_102 (m : ℕ) : F (m + 1) 2 ![1, 0, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_102, nN_2_102, aj_102_000, aj_102_001, aj_102_002, aj_102_010, aj_102_011, aj_102_012, aj_102_020, aj_102_021, aj_102_022, aj_102_100, aj_102_101, aj_102_102, aj_102_110, aj_102_111, aj_102_112, aj_102_120, aj_102_121, aj_102_122, aj_102_200, aj_102_201, aj_102_202, aj_102_210, aj_102_211, aj_102_212, aj_102_220, aj_102_221, aj_102_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_110 (m : ℕ) : F (m + 1) 2 ![1, 1, 0] = F m 2 ![0, 0, 0] + F m 2 ![0, 0, 2] + F m 2 ![0, 1, 0] + F m 2 ![0, 1, 1] + F m 2 ![0, 1, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 0, 0] + F m 2 ![1, 0, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 0] + F m 2 ![2, 1, 1] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_110, nN_2_110, aj_110_000, aj_110_001, aj_110_002, aj_110_010, aj_110_011, aj_110_012, aj_110_020, aj_110_021, aj_110_022, aj_110_100, aj_110_101, aj_110_102, aj_110_110, aj_110_111, aj_110_112, aj_110_120, aj_110_121, aj_110_122, aj_110_200, aj_110_201, aj_110_202, aj_110_210, aj_110_211, aj_110_212, aj_110_220, aj_110_221, aj_110_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_111 (m : ℕ) : F (m + 1) 2 ![1, 1, 1] = F m 2 ![0, 0, 0] + F m 2 ![0, 0, 1] + F m 2 ![0, 0, 2] + F m 2 ![0, 1, 0] + F m 2 ![0, 1, 2] + F m 2 ![0, 2, 0] + F m 2 ![0, 2, 1] + F m 2 ![0, 2, 2] + F m 2 ![1, 0, 0] + F m 2 ![1, 0, 1] + F m 2 ![1, 0, 2] + F m 2 ![1, 2, 0] + F m 2 ![1, 2, 1] + F m 2 ![1, 2, 2] + F m 2 ![2, 0, 0] + F m 2 ![2, 0, 1] + F m 2 ![2, 0, 2] + F m 2 ![2, 1, 0] + F m 2 ![2, 1, 2] + F m 2 ![2, 2, 0] + F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_111, nN_2_111, aj_111_000, aj_111_001, aj_111_002, aj_111_010, aj_111_011, aj_111_012, aj_111_020, aj_111_021, aj_111_022, aj_111_100, aj_111_101, aj_111_102, aj_111_110, aj_111_111, aj_111_112, aj_111_120, aj_111_121, aj_111_122, aj_111_200, aj_111_201, aj_111_202, aj_111_210, aj_111_211, aj_111_212, aj_111_220, aj_111_221, aj_111_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_112 (m : ℕ) : F (m + 1) 2 ![1, 1, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_112, nN_2_112, aj_112_000, aj_112_001, aj_112_002, aj_112_010, aj_112_011, aj_112_012, aj_112_020, aj_112_021, aj_112_022, aj_112_100, aj_112_101, aj_112_102, aj_112_110, aj_112_111, aj_112_112, aj_112_120, aj_112_121, aj_112_122, aj_112_200, aj_112_201, aj_112_202, aj_112_210, aj_112_211, aj_112_212, aj_112_220, aj_112_221, aj_112_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_120 (m : ℕ) : F (m + 1) 2 ![1, 2, 0] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_120, nN_2_120, aj_120_000, aj_120_001, aj_120_002, aj_120_010, aj_120_011, aj_120_012, aj_120_020, aj_120_021, aj_120_022, aj_120_100, aj_120_101, aj_120_102, aj_120_110, aj_120_111, aj_120_112, aj_120_120, aj_120_121, aj_120_122, aj_120_200, aj_120_201, aj_120_202, aj_120_210, aj_120_211, aj_120_212, aj_120_220, aj_120_221, aj_120_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_121 (m : ℕ) : F (m + 1) 2 ![1, 2, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_121, nN_2_121, aj_121_000, aj_121_001, aj_121_002, aj_121_010, aj_121_011, aj_121_012, aj_121_020, aj_121_021, aj_121_022, aj_121_100, aj_121_101, aj_121_102, aj_121_110, aj_121_111, aj_121_112, aj_121_120, aj_121_121, aj_121_122, aj_121_200, aj_121_201, aj_121_202, aj_121_210, aj_121_211, aj_121_212, aj_121_220, aj_121_221, aj_121_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_122 (m : ℕ) : F (m + 1) 2 ![1, 2, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_2_122, nN_2_122, aj_122_000, aj_122_001, aj_122_002, aj_122_010, aj_122_011, aj_122_012, aj_122_020, aj_122_021, aj_122_022, aj_122_100, aj_122_101, aj_122_102, aj_122_110, aj_122_111, aj_122_112, aj_122_120, aj_122_121, aj_122_122, aj_122_200, aj_122_201, aj_122_202, aj_122_210, aj_122_211, aj_122_212, aj_122_220, aj_122_221, aj_122_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_200 (m : ℕ) : F (m + 1) 2 ![2, 0, 0] = F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_200, nN_2_200, aj_200_000, aj_200_001, aj_200_002, aj_200_010, aj_200_011, aj_200_012, aj_200_020, aj_200_021, aj_200_022, aj_200_100, aj_200_101, aj_200_102, aj_200_110, aj_200_111, aj_200_112, aj_200_120, aj_200_121, aj_200_122, aj_200_200, aj_200_201, aj_200_202, aj_200_210, aj_200_211, aj_200_212, aj_200_220, aj_200_221, aj_200_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_201 (m : ℕ) : F (m + 1) 2 ![2, 0, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_201, nN_2_201, aj_201_000, aj_201_001, aj_201_002, aj_201_010, aj_201_011, aj_201_012, aj_201_020, aj_201_021, aj_201_022, aj_201_100, aj_201_101, aj_201_102, aj_201_110, aj_201_111, aj_201_112, aj_201_120, aj_201_121, aj_201_122, aj_201_200, aj_201_201, aj_201_202, aj_201_210, aj_201_211, aj_201_212, aj_201_220, aj_201_221, aj_201_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_202 (m : ℕ) : F (m + 1) 2 ![2, 0, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_202, nN_2_202, aj_202_000, aj_202_001, aj_202_002, aj_202_010, aj_202_011, aj_202_012, aj_202_020, aj_202_021, aj_202_022, aj_202_100, aj_202_101, aj_202_102, aj_202_110, aj_202_111, aj_202_112, aj_202_120, aj_202_121, aj_202_122, aj_202_200, aj_202_201, aj_202_202, aj_202_210, aj_202_211, aj_202_212, aj_202_220, aj_202_221, aj_202_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_210 (m : ℕ) : F (m + 1) 2 ![2, 1, 0] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_210, nN_2_210, aj_210_000, aj_210_001, aj_210_002, aj_210_010, aj_210_011, aj_210_012, aj_210_020, aj_210_021, aj_210_022, aj_210_100, aj_210_101, aj_210_102, aj_210_110, aj_210_111, aj_210_112, aj_210_120, aj_210_121, aj_210_122, aj_210_200, aj_210_201, aj_210_202, aj_210_210, aj_210_211, aj_210_212, aj_210_220, aj_210_221, aj_210_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_211 (m : ℕ) : F (m + 1) 2 ![2, 1, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_211, nN_2_211, aj_211_000, aj_211_001, aj_211_002, aj_211_010, aj_211_011, aj_211_012, aj_211_020, aj_211_021, aj_211_022, aj_211_100, aj_211_101, aj_211_102, aj_211_110, aj_211_111, aj_211_112, aj_211_120, aj_211_121, aj_211_122, aj_211_200, aj_211_201, aj_211_202, aj_211_210, aj_211_211, aj_211_212, aj_211_220, aj_211_221, aj_211_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_212 (m : ℕ) : F (m + 1) 2 ![2, 1, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_212, nN_2_212, aj_212_000, aj_212_001, aj_212_002, aj_212_010, aj_212_011, aj_212_012, aj_212_020, aj_212_021, aj_212_022, aj_212_100, aj_212_101, aj_212_102, aj_212_110, aj_212_111, aj_212_112, aj_212_120, aj_212_121, aj_212_122, aj_212_200, aj_212_201, aj_212_202, aj_212_210, aj_212_211, aj_212_212, aj_212_220, aj_212_221, aj_212_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_220 (m : ℕ) : F (m + 1) 2 ![2, 2, 0] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_220, nN_2_220, aj_220_000, aj_220_001, aj_220_002, aj_220_010, aj_220_011, aj_220_012, aj_220_020, aj_220_021, aj_220_022, aj_220_100, aj_220_101, aj_220_102, aj_220_110, aj_220_111, aj_220_112, aj_220_120, aj_220_121, aj_220_122, aj_220_200, aj_220_201, aj_220_202, aj_220_210, aj_220_211, aj_220_212, aj_220_220, aj_220_221, aj_220_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_221 (m : ℕ) : F (m + 1) 2 ![2, 2, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] := by
  rw [F_succ, sumL]
  simp only [ok_2_221, nN_2_221, aj_221_000, aj_221_001, aj_221_002, aj_221_010, aj_221_011, aj_221_012, aj_221_020, aj_221_021, aj_221_022, aj_221_100, aj_221_101, aj_221_102, aj_221_110, aj_221_111, aj_221_112, aj_221_120, aj_221_121, aj_221_122, aj_221_200, aj_221_201, aj_221_202, aj_221_210, aj_221_211, aj_221_212, aj_221_220, aj_221_221, aj_221_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_222 (m : ℕ) : F (m + 1) 2 ![2, 2, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_222, nN_2_222, aj_222_000, aj_222_001, aj_222_002, aj_222_010, aj_222_011, aj_222_012, aj_222_020, aj_222_021, aj_222_022, aj_222_100, aj_222_101, aj_222_102, aj_222_110, aj_222_111, aj_222_112, aj_222_120, aj_222_121, aj_222_122, aj_222_200, aj_222_201, aj_222_202, aj_222_210, aj_222_211, aj_222_212, aj_222_220, aj_222_221, aj_222_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_000 (m : ℕ) : F (m + 1) 3 ![0, 0, 0] = F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_000, nN_3_000, aj_000_000, aj_000_001, aj_000_002, aj_000_010, aj_000_011, aj_000_012, aj_000_020, aj_000_021, aj_000_022, aj_000_100, aj_000_101, aj_000_102, aj_000_110, aj_000_111, aj_000_112, aj_000_120, aj_000_121, aj_000_122, aj_000_200, aj_000_201, aj_000_202, aj_000_210, aj_000_211, aj_000_212, aj_000_220, aj_000_221, aj_000_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_001 (m : ℕ) : F (m + 1) 3 ![0, 0, 1] = F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_001, nN_3_001, aj_001_000, aj_001_001, aj_001_002, aj_001_010, aj_001_011, aj_001_012, aj_001_020, aj_001_021, aj_001_022, aj_001_100, aj_001_101, aj_001_102, aj_001_110, aj_001_111, aj_001_112, aj_001_120, aj_001_121, aj_001_122, aj_001_200, aj_001_201, aj_001_202, aj_001_210, aj_001_211, aj_001_212, aj_001_220, aj_001_221, aj_001_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_002 (m : ℕ) : F (m + 1) 3 ![0, 0, 2] = F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_002, nN_3_002, aj_002_000, aj_002_001, aj_002_002, aj_002_010, aj_002_011, aj_002_012, aj_002_020, aj_002_021, aj_002_022, aj_002_100, aj_002_101, aj_002_102, aj_002_110, aj_002_111, aj_002_112, aj_002_120, aj_002_121, aj_002_122, aj_002_200, aj_002_201, aj_002_202, aj_002_210, aj_002_211, aj_002_212, aj_002_220, aj_002_221, aj_002_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_010 (m : ℕ) : F (m + 1) 3 ![0, 1, 0] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_010, nN_3_010, aj_010_000, aj_010_001, aj_010_002, aj_010_010, aj_010_011, aj_010_012, aj_010_020, aj_010_021, aj_010_022, aj_010_100, aj_010_101, aj_010_102, aj_010_110, aj_010_111, aj_010_112, aj_010_120, aj_010_121, aj_010_122, aj_010_200, aj_010_201, aj_010_202, aj_010_210, aj_010_211, aj_010_212, aj_010_220, aj_010_221, aj_010_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_011 (m : ℕ) : F (m + 1) 3 ![0, 1, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_011, nN_3_011, aj_011_000, aj_011_001, aj_011_002, aj_011_010, aj_011_011, aj_011_012, aj_011_020, aj_011_021, aj_011_022, aj_011_100, aj_011_101, aj_011_102, aj_011_110, aj_011_111, aj_011_112, aj_011_120, aj_011_121, aj_011_122, aj_011_200, aj_011_201, aj_011_202, aj_011_210, aj_011_211, aj_011_212, aj_011_220, aj_011_221, aj_011_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_012 (m : ℕ) : F (m + 1) 3 ![0, 1, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_012, nN_3_012, aj_012_000, aj_012_001, aj_012_002, aj_012_010, aj_012_011, aj_012_012, aj_012_020, aj_012_021, aj_012_022, aj_012_100, aj_012_101, aj_012_102, aj_012_110, aj_012_111, aj_012_112, aj_012_120, aj_012_121, aj_012_122, aj_012_200, aj_012_201, aj_012_202, aj_012_210, aj_012_211, aj_012_212, aj_012_220, aj_012_221, aj_012_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_020 (m : ℕ) : F (m + 1) 3 ![0, 2, 0] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_020, nN_3_020, aj_020_000, aj_020_001, aj_020_002, aj_020_010, aj_020_011, aj_020_012, aj_020_020, aj_020_021, aj_020_022, aj_020_100, aj_020_101, aj_020_102, aj_020_110, aj_020_111, aj_020_112, aj_020_120, aj_020_121, aj_020_122, aj_020_200, aj_020_201, aj_020_202, aj_020_210, aj_020_211, aj_020_212, aj_020_220, aj_020_221, aj_020_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_021 (m : ℕ) : F (m + 1) 3 ![0, 2, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_021, nN_3_021, aj_021_000, aj_021_001, aj_021_002, aj_021_010, aj_021_011, aj_021_012, aj_021_020, aj_021_021, aj_021_022, aj_021_100, aj_021_101, aj_021_102, aj_021_110, aj_021_111, aj_021_112, aj_021_120, aj_021_121, aj_021_122, aj_021_200, aj_021_201, aj_021_202, aj_021_210, aj_021_211, aj_021_212, aj_021_220, aj_021_221, aj_021_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_022 (m : ℕ) : F (m + 1) 3 ![0, 2, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_3_022, nN_3_022, aj_022_000, aj_022_001, aj_022_002, aj_022_010, aj_022_011, aj_022_012, aj_022_020, aj_022_021, aj_022_022, aj_022_100, aj_022_101, aj_022_102, aj_022_110, aj_022_111, aj_022_112, aj_022_120, aj_022_121, aj_022_122, aj_022_200, aj_022_201, aj_022_202, aj_022_210, aj_022_211, aj_022_212, aj_022_220, aj_022_221, aj_022_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_100 (m : ℕ) : F (m + 1) 3 ![1, 0, 0] = F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_100, nN_3_100, aj_100_000, aj_100_001, aj_100_002, aj_100_010, aj_100_011, aj_100_012, aj_100_020, aj_100_021, aj_100_022, aj_100_100, aj_100_101, aj_100_102, aj_100_110, aj_100_111, aj_100_112, aj_100_120, aj_100_121, aj_100_122, aj_100_200, aj_100_201, aj_100_202, aj_100_210, aj_100_211, aj_100_212, aj_100_220, aj_100_221, aj_100_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_101 (m : ℕ) : F (m + 1) 3 ![1, 0, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_101, nN_3_101, aj_101_000, aj_101_001, aj_101_002, aj_101_010, aj_101_011, aj_101_012, aj_101_020, aj_101_021, aj_101_022, aj_101_100, aj_101_101, aj_101_102, aj_101_110, aj_101_111, aj_101_112, aj_101_120, aj_101_121, aj_101_122, aj_101_200, aj_101_201, aj_101_202, aj_101_210, aj_101_211, aj_101_212, aj_101_220, aj_101_221, aj_101_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_102 (m : ℕ) : F (m + 1) 3 ![1, 0, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_102, nN_3_102, aj_102_000, aj_102_001, aj_102_002, aj_102_010, aj_102_011, aj_102_012, aj_102_020, aj_102_021, aj_102_022, aj_102_100, aj_102_101, aj_102_102, aj_102_110, aj_102_111, aj_102_112, aj_102_120, aj_102_121, aj_102_122, aj_102_200, aj_102_201, aj_102_202, aj_102_210, aj_102_211, aj_102_212, aj_102_220, aj_102_221, aj_102_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_110 (m : ℕ) : F (m + 1) 3 ![1, 1, 0] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_110, nN_3_110, aj_110_000, aj_110_001, aj_110_002, aj_110_010, aj_110_011, aj_110_012, aj_110_020, aj_110_021, aj_110_022, aj_110_100, aj_110_101, aj_110_102, aj_110_110, aj_110_111, aj_110_112, aj_110_120, aj_110_121, aj_110_122, aj_110_200, aj_110_201, aj_110_202, aj_110_210, aj_110_211, aj_110_212, aj_110_220, aj_110_221, aj_110_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_111 (m : ℕ) : F (m + 1) 3 ![1, 1, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_111, nN_3_111, aj_111_000, aj_111_001, aj_111_002, aj_111_010, aj_111_011, aj_111_012, aj_111_020, aj_111_021, aj_111_022, aj_111_100, aj_111_101, aj_111_102, aj_111_110, aj_111_111, aj_111_112, aj_111_120, aj_111_121, aj_111_122, aj_111_200, aj_111_201, aj_111_202, aj_111_210, aj_111_211, aj_111_212, aj_111_220, aj_111_221, aj_111_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_112 (m : ℕ) : F (m + 1) 3 ![1, 1, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_112, nN_3_112, aj_112_000, aj_112_001, aj_112_002, aj_112_010, aj_112_011, aj_112_012, aj_112_020, aj_112_021, aj_112_022, aj_112_100, aj_112_101, aj_112_102, aj_112_110, aj_112_111, aj_112_112, aj_112_120, aj_112_121, aj_112_122, aj_112_200, aj_112_201, aj_112_202, aj_112_210, aj_112_211, aj_112_212, aj_112_220, aj_112_221, aj_112_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_120 (m : ℕ) : F (m + 1) 3 ![1, 2, 0] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_120, nN_3_120, aj_120_000, aj_120_001, aj_120_002, aj_120_010, aj_120_011, aj_120_012, aj_120_020, aj_120_021, aj_120_022, aj_120_100, aj_120_101, aj_120_102, aj_120_110, aj_120_111, aj_120_112, aj_120_120, aj_120_121, aj_120_122, aj_120_200, aj_120_201, aj_120_202, aj_120_210, aj_120_211, aj_120_212, aj_120_220, aj_120_221, aj_120_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_121 (m : ℕ) : F (m + 1) 3 ![1, 2, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_121, nN_3_121, aj_121_000, aj_121_001, aj_121_002, aj_121_010, aj_121_011, aj_121_012, aj_121_020, aj_121_021, aj_121_022, aj_121_100, aj_121_101, aj_121_102, aj_121_110, aj_121_111, aj_121_112, aj_121_120, aj_121_121, aj_121_122, aj_121_200, aj_121_201, aj_121_202, aj_121_210, aj_121_211, aj_121_212, aj_121_220, aj_121_221, aj_121_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_122 (m : ℕ) : F (m + 1) 3 ![1, 2, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] := by
  rw [F_succ, sumL]
  simp only [ok_3_122, nN_3_122, aj_122_000, aj_122_001, aj_122_002, aj_122_010, aj_122_011, aj_122_012, aj_122_020, aj_122_021, aj_122_022, aj_122_100, aj_122_101, aj_122_102, aj_122_110, aj_122_111, aj_122_112, aj_122_120, aj_122_121, aj_122_122, aj_122_200, aj_122_201, aj_122_202, aj_122_210, aj_122_211, aj_122_212, aj_122_220, aj_122_221, aj_122_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_200 (m : ℕ) : F (m + 1) 3 ![2, 0, 0] = F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_200, nN_3_200, aj_200_000, aj_200_001, aj_200_002, aj_200_010, aj_200_011, aj_200_012, aj_200_020, aj_200_021, aj_200_022, aj_200_100, aj_200_101, aj_200_102, aj_200_110, aj_200_111, aj_200_112, aj_200_120, aj_200_121, aj_200_122, aj_200_200, aj_200_201, aj_200_202, aj_200_210, aj_200_211, aj_200_212, aj_200_220, aj_200_221, aj_200_222, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_201 (m : ℕ) : F (m + 1) 3 ![2, 0, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_201, nN_3_201, aj_201_000, aj_201_001, aj_201_002, aj_201_010, aj_201_011, aj_201_012, aj_201_020, aj_201_021, aj_201_022, aj_201_100, aj_201_101, aj_201_102, aj_201_110, aj_201_111, aj_201_112, aj_201_120, aj_201_121, aj_201_122, aj_201_200, aj_201_201, aj_201_202, aj_201_210, aj_201_211, aj_201_212, aj_201_220, aj_201_221, aj_201_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_202 (m : ℕ) : F (m + 1) 3 ![2, 0, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_202, nN_3_202, aj_202_000, aj_202_001, aj_202_002, aj_202_010, aj_202_011, aj_202_012, aj_202_020, aj_202_021, aj_202_022, aj_202_100, aj_202_101, aj_202_102, aj_202_110, aj_202_111, aj_202_112, aj_202_120, aj_202_121, aj_202_122, aj_202_200, aj_202_201, aj_202_202, aj_202_210, aj_202_211, aj_202_212, aj_202_220, aj_202_221, aj_202_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_210 (m : ℕ) : F (m + 1) 3 ![2, 1, 0] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_210, nN_3_210, aj_210_000, aj_210_001, aj_210_002, aj_210_010, aj_210_011, aj_210_012, aj_210_020, aj_210_021, aj_210_022, aj_210_100, aj_210_101, aj_210_102, aj_210_110, aj_210_111, aj_210_112, aj_210_120, aj_210_121, aj_210_122, aj_210_200, aj_210_201, aj_210_202, aj_210_210, aj_210_211, aj_210_212, aj_210_220, aj_210_221, aj_210_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_211 (m : ℕ) : F (m + 1) 3 ![2, 1, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_211, nN_3_211, aj_211_000, aj_211_001, aj_211_002, aj_211_010, aj_211_011, aj_211_012, aj_211_020, aj_211_021, aj_211_022, aj_211_100, aj_211_101, aj_211_102, aj_211_110, aj_211_111, aj_211_112, aj_211_120, aj_211_121, aj_211_122, aj_211_200, aj_211_201, aj_211_202, aj_211_210, aj_211_211, aj_211_212, aj_211_220, aj_211_221, aj_211_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_212 (m : ℕ) : F (m + 1) 3 ![2, 1, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] + F m 3 ![2, 2, 0] + F m 3 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_212, nN_3_212, aj_212_000, aj_212_001, aj_212_002, aj_212_010, aj_212_011, aj_212_012, aj_212_020, aj_212_021, aj_212_022, aj_212_100, aj_212_101, aj_212_102, aj_212_110, aj_212_111, aj_212_112, aj_212_120, aj_212_121, aj_212_122, aj_212_200, aj_212_201, aj_212_202, aj_212_210, aj_212_211, aj_212_212, aj_212_220, aj_212_221, aj_212_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_220 (m : ℕ) : F (m + 1) 3 ![2, 2, 0] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_220, nN_3_220, aj_220_000, aj_220_001, aj_220_002, aj_220_010, aj_220_011, aj_220_012, aj_220_020, aj_220_021, aj_220_022, aj_220_100, aj_220_101, aj_220_102, aj_220_110, aj_220_111, aj_220_112, aj_220_120, aj_220_121, aj_220_122, aj_220_200, aj_220_201, aj_220_202, aj_220_210, aj_220_211, aj_220_212, aj_220_220, aj_220_221, aj_220_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_221 (m : ℕ) : F (m + 1) 3 ![2, 2, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![1, 2, 2] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] := by
  rw [F_succ, sumL]
  simp only [ok_3_221, nN_3_221, aj_221_000, aj_221_001, aj_221_002, aj_221_010, aj_221_011, aj_221_012, aj_221_020, aj_221_021, aj_221_022, aj_221_100, aj_221_101, aj_221_102, aj_221_110, aj_221_111, aj_221_112, aj_221_120, aj_221_121, aj_221_122, aj_221_200, aj_221_201, aj_221_202, aj_221_210, aj_221_211, aj_221_212, aj_221_220, aj_221_221, aj_221_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_222 (m : ℕ) : F (m + 1) 3 ![2, 2, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 2] + F m 3 ![0, 1, 0] + F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 2, 0] + F m 3 ![0, 2, 1] + F m 3 ![1, 0, 0] + F m 3 ![1, 0, 1] + F m 3 ![1, 0, 2] + F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 2, 0] + F m 3 ![1, 2, 1] + F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 2] + F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_222, nN_3_222, aj_222_000, aj_222_001, aj_222_002, aj_222_010, aj_222_011, aj_222_012, aj_222_020, aj_222_021, aj_222_022, aj_222_100, aj_222_101, aj_222_102, aj_222_110, aj_222_111, aj_222_112, aj_222_120, aj_222_121, aj_222_122, aj_222_200, aj_222_201, aj_222_202, aj_222_210, aj_222_211, aj_222_212, aj_222_220, aj_222_221, aj_222_222, and_self, if_true, if_false, add_zero, add_assoc]

lemma v0_0_000 : F 0 0 ![0, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_0_001 : F 0 0 ![0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_0_002 : F 0 0 ![0, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_010 : F 0 0 ![0, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_0_011 : F 0 0 ![0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_0_012 : F 0 0 ![0, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_0_020 : F 0 0 ![0, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_021 : F 0 0 ![0, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_022 : F 0 0 ![0, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_100 : F 0 0 ![1, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_101 : F 0 0 ![1, 0, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_102 : F 0 0 ![1, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_110 : F 0 0 ![1, 1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_111 : F 0 0 ![1, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_112 : F 0 0 ![1, 1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_120 : F 0 0 ![1, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_121 : F 0 0 ![1, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_122 : F 0 0 ![1, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_200 : F 0 0 ![2, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_201 : F 0 0 ![2, 0, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_202 : F 0 0 ![2, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_210 : F 0 0 ![2, 1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_211 : F 0 0 ![2, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_212 : F 0 0 ![2, 1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_220 : F 0 0 ![2, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_221 : F 0 0 ![2, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_222 : F 0 0 ![2, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_000 : F 0 1 ![0, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_1_001 : F 0 1 ![0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_1_002 : F 0 1 ![0, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_010 : F 0 1 ![0, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_1_011 : F 0 1 ![0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_1_012 : F 0 1 ![0, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_1_020 : F 0 1 ![0, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_021 : F 0 1 ![0, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_022 : F 0 1 ![0, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_100 : F 0 1 ![1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_1_101 : F 0 1 ![1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_1_102 : F 0 1 ![1, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_1_110 : F 0 1 ![1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_1_111 : F 0 1 ![1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_1_112 : F 0 1 ![1, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_1_120 : F 0 1 ![1, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_1_121 : F 0 1 ![1, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_1_122 : F 0 1 ![1, 2, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_1_200 : F 0 1 ![2, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_201 : F 0 1 ![2, 0, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_202 : F 0 1 ![2, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_210 : F 0 1 ![2, 1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_211 : F 0 1 ![2, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_212 : F 0 1 ![2, 1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_220 : F 0 1 ![2, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_221 : F 0 1 ![2, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_222 : F 0 1 ![2, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_2_000 : F 0 2 ![0, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_001 : F 0 2 ![0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_002 : F 0 2 ![0, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_010 : F 0 2 ![0, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_011 : F 0 2 ![0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_012 : F 0 2 ![0, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_020 : F 0 2 ![0, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_021 : F 0 2 ![0, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_022 : F 0 2 ![0, 2, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_100 : F 0 2 ![1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_101 : F 0 2 ![1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_102 : F 0 2 ![1, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_110 : F 0 2 ![1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_111 : F 0 2 ![1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_112 : F 0 2 ![1, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_120 : F 0 2 ![1, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_121 : F 0 2 ![1, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_122 : F 0 2 ![1, 2, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_200 : F 0 2 ![2, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_201 : F 0 2 ![2, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_202 : F 0 2 ![2, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_210 : F 0 2 ![2, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_211 : F 0 2 ![2, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_212 : F 0 2 ![2, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_220 : F 0 2 ![2, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_221 : F 0 2 ![2, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_222 : F 0 2 ![2, 2, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_000 : F 0 3 ![0, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_001 : F 0 3 ![0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_002 : F 0 3 ![0, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_010 : F 0 3 ![0, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_011 : F 0 3 ![0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_012 : F 0 3 ![0, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_020 : F 0 3 ![0, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_021 : F 0 3 ![0, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_022 : F 0 3 ![0, 2, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_100 : F 0 3 ![1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_101 : F 0 3 ![1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_102 : F 0 3 ![1, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_110 : F 0 3 ![1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_111 : F 0 3 ![1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_112 : F 0 3 ![1, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_120 : F 0 3 ![1, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_121 : F 0 3 ![1, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_122 : F 0 3 ![1, 2, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_200 : F 0 3 ![2, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_201 : F 0 3 ![2, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_202 : F 0 3 ![2, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_210 : F 0 3 ![2, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_211 : F 0 3 ![2, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_212 : F 0 3 ![2, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_220 : F 0 3 ![2, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_221 : F 0 3 ![2, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_222 : F 0 3 ![2, 2, 2] = 1 := by
  rw [F_zero]; decide

lemma v1_0_000 : F 1 0 ![0, 0, 0] = 11 := by
  rw [st_0_000]; simp only [v0_1_010, v0_1_011, v0_1_012, v0_1_020, v0_1_021, v0_1_022, v0_1_101, v0_1_102, v0_1_110, v0_1_111, v0_1_112, v0_1_120, v0_1_121, v0_1_122, v0_1_201, v0_1_202, v0_1_210, v0_1_211, v0_1_212, v0_1_220, v0_1_221, v0_1_222]

lemma v1_0_001 : F 1 0 ![0, 0, 1] = 21 := by
  rw [st_0_001]; simp only [v0_2_011, v0_2_012, v0_2_020, v0_2_021, v0_2_022, v0_2_100, v0_2_101, v0_2_102, v0_2_111, v0_2_112, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_201, v0_2_202, v0_2_211, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_0_002 : F 1 0 ![0, 0, 2] = 0 := by
  rw [st_0_002]

lemma v1_0_010 : F 1 0 ![0, 1, 0] = 22 := by
  rw [st_0_010]; simp only [v0_2_000, v0_2_002, v0_2_010, v0_2_011, v0_2_012, v0_2_020, v0_2_021, v0_2_022, v0_2_110, v0_2_111, v0_2_112, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_202, v0_2_210, v0_2_211, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_0_011 : F 1 0 ![0, 1, 1] = 21 := by
  rw [st_0_011]; simp only [v0_2_000, v0_2_001, v0_2_002, v0_2_010, v0_2_012, v0_2_020, v0_2_021, v0_2_022, v0_2_110, v0_2_112, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_201, v0_2_202, v0_2_210, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_0_012 : F 1 0 ![0, 1, 2] = 21 := by
  rw [st_0_012]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_022, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_222]

lemma v1_0_020 : F 1 0 ![0, 2, 0] = 0 := by
  rw [st_0_020]

lemma v1_0_021 : F 1 0 ![0, 2, 1] = 0 := by
  rw [st_0_021]

lemma v1_0_022 : F 1 0 ![0, 2, 2] = 0 := by
  rw [st_0_022]

lemma v1_0_100 : F 1 0 ![1, 0, 0] = 0 := by
  rw [st_0_100]

lemma v1_0_101 : F 1 0 ![1, 0, 1] = 0 := by
  rw [st_0_101]

lemma v1_0_102 : F 1 0 ![1, 0, 2] = 0 := by
  rw [st_0_102]

lemma v1_0_110 : F 1 0 ![1, 1, 0] = 0 := by
  rw [st_0_110]

lemma v1_0_111 : F 1 0 ![1, 1, 1] = 0 := by
  rw [st_0_111]

lemma v1_0_112 : F 1 0 ![1, 1, 2] = 0 := by
  rw [st_0_112]

lemma v1_0_120 : F 1 0 ![1, 2, 0] = 0 := by
  rw [st_0_120]

lemma v1_0_121 : F 1 0 ![1, 2, 1] = 0 := by
  rw [st_0_121]

lemma v1_0_122 : F 1 0 ![1, 2, 2] = 0 := by
  rw [st_0_122]

lemma v1_0_200 : F 1 0 ![2, 0, 0] = 0 := by
  rw [st_0_200]

lemma v1_0_201 : F 1 0 ![2, 0, 1] = 0 := by
  rw [st_0_201]

lemma v1_0_202 : F 1 0 ![2, 0, 2] = 0 := by
  rw [st_0_202]

lemma v1_0_210 : F 1 0 ![2, 1, 0] = 0 := by
  rw [st_0_210]

lemma v1_0_211 : F 1 0 ![2, 1, 1] = 0 := by
  rw [st_0_211]

lemma v1_0_212 : F 1 0 ![2, 1, 2] = 0 := by
  rw [st_0_212]

lemma v1_0_220 : F 1 0 ![2, 2, 0] = 0 := by
  rw [st_0_220]

lemma v1_0_221 : F 1 0 ![2, 2, 1] = 0 := by
  rw [st_0_221]

lemma v1_0_222 : F 1 0 ![2, 2, 2] = 0 := by
  rw [st_0_222]

lemma v1_1_000 : F 1 1 ![0, 0, 0] = 11 := by
  rw [st_1_000]; simp only [v0_1_010, v0_1_011, v0_1_012, v0_1_020, v0_1_021, v0_1_022, v0_1_101, v0_1_102, v0_1_110, v0_1_111, v0_1_112, v0_1_120, v0_1_121, v0_1_122, v0_1_201, v0_1_202, v0_1_210, v0_1_211, v0_1_212, v0_1_220, v0_1_221, v0_1_222]

lemma v1_1_001 : F 1 1 ![0, 0, 1] = 21 := by
  rw [st_1_001]; simp only [v0_2_011, v0_2_012, v0_2_020, v0_2_021, v0_2_022, v0_2_100, v0_2_101, v0_2_102, v0_2_111, v0_2_112, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_201, v0_2_202, v0_2_211, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_1_002 : F 1 1 ![0, 0, 2] = 0 := by
  rw [st_1_002]

lemma v1_1_010 : F 1 1 ![0, 1, 0] = 22 := by
  rw [st_1_010]; simp only [v0_2_000, v0_2_002, v0_2_010, v0_2_011, v0_2_012, v0_2_020, v0_2_021, v0_2_022, v0_2_110, v0_2_111, v0_2_112, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_202, v0_2_210, v0_2_211, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_1_011 : F 1 1 ![0, 1, 1] = 21 := by
  rw [st_1_011]; simp only [v0_2_000, v0_2_001, v0_2_002, v0_2_010, v0_2_012, v0_2_020, v0_2_021, v0_2_022, v0_2_110, v0_2_112, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_201, v0_2_202, v0_2_210, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_1_012 : F 1 1 ![0, 1, 2] = 21 := by
  rw [st_1_012]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_022, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_222]

lemma v1_1_020 : F 1 1 ![0, 2, 0] = 0 := by
  rw [st_1_020]

lemma v1_1_021 : F 1 1 ![0, 2, 1] = 0 := by
  rw [st_1_021]

lemma v1_1_022 : F 1 1 ![0, 2, 2] = 0 := by
  rw [st_1_022]

lemma v1_1_100 : F 1 1 ![1, 0, 0] = 21 := by
  rw [st_1_100]; simp only [v0_2_001, v0_2_002, v0_2_020, v0_2_021, v0_2_022, v0_2_101, v0_2_102, v0_2_110, v0_2_111, v0_2_112, v0_2_120, v0_2_121, v0_2_122, v0_2_201, v0_2_202, v0_2_210, v0_2_211, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_1_101 : F 1 1 ![1, 0, 1] = 22 := by
  rw [st_1_101]; simp only [v0_2_000, v0_2_001, v0_2_002, v0_2_020, v0_2_021, v0_2_022, v0_2_100, v0_2_101, v0_2_102, v0_2_111, v0_2_112, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_201, v0_2_202, v0_2_211, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_1_102 : F 1 1 ![1, 0, 2] = 21 := by
  rw [st_1_102]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_221, v0_3_222]

lemma v1_1_110 : F 1 1 ![1, 1, 0] = 21 := by
  rw [st_1_110]; simp only [v0_2_000, v0_2_002, v0_2_010, v0_2_011, v0_2_012, v0_2_020, v0_2_021, v0_2_022, v0_2_100, v0_2_102, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_202, v0_2_210, v0_2_211, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_1_111 : F 1 1 ![1, 1, 1] = 22 := by
  rw [st_1_111]; simp only [v0_2_000, v0_2_001, v0_2_002, v0_2_010, v0_2_012, v0_2_020, v0_2_021, v0_2_022, v0_2_100, v0_2_101, v0_2_102, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_201, v0_2_202, v0_2_210, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_1_112 : F 1 1 ![1, 1, 2] = 21 := by
  rw [st_1_112]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_120, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_222]

lemma v1_1_120 : F 1 1 ![1, 2, 0] = 21 := by
  rw [st_1_120]; simp only [v0_3_000, v0_3_001, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_220, v0_3_221, v0_3_222]

lemma v1_1_121 : F 1 1 ![1, 2, 1] = 22 := by
  rw [st_1_121]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_220, v0_3_221, v0_3_222]

lemma v1_1_122 : F 1 1 ![1, 2, 2] = 21 := by
  rw [st_1_122]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_200, v0_3_201, v0_3_202, v0_3_220, v0_3_221]

lemma v1_1_200 : F 1 1 ![2, 0, 0] = 0 := by
  rw [st_1_200]

lemma v1_1_201 : F 1 1 ![2, 0, 1] = 0 := by
  rw [st_1_201]

lemma v1_1_202 : F 1 1 ![2, 0, 2] = 0 := by
  rw [st_1_202]

lemma v1_1_210 : F 1 1 ![2, 1, 0] = 0 := by
  rw [st_1_210]

lemma v1_1_211 : F 1 1 ![2, 1, 1] = 0 := by
  rw [st_1_211]

lemma v1_1_212 : F 1 1 ![2, 1, 2] = 0 := by
  rw [st_1_212]

lemma v1_1_220 : F 1 1 ![2, 2, 0] = 0 := by
  rw [st_1_220]

lemma v1_1_221 : F 1 1 ![2, 2, 1] = 0 := by
  rw [st_1_221]

lemma v1_1_222 : F 1 1 ![2, 2, 2] = 0 := by
  rw [st_1_222]

lemma v1_2_000 : F 1 2 ![0, 0, 0] = 22 := by
  rw [st_2_000]; simp only [v0_2_010, v0_2_011, v0_2_012, v0_2_020, v0_2_021, v0_2_022, v0_2_101, v0_2_102, v0_2_110, v0_2_111, v0_2_112, v0_2_120, v0_2_121, v0_2_122, v0_2_201, v0_2_202, v0_2_210, v0_2_211, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_2_001 : F 1 2 ![0, 0, 1] = 21 := by
  rw [st_2_001]; simp only [v0_2_011, v0_2_012, v0_2_020, v0_2_021, v0_2_022, v0_2_100, v0_2_101, v0_2_102, v0_2_111, v0_2_112, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_201, v0_2_202, v0_2_211, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_2_002 : F 1 2 ![0, 0, 2] = 21 := by
  rw [st_2_002]; simp only [v0_3_010, v0_3_011, v0_3_012, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_221, v0_3_222]

lemma v1_2_010 : F 1 2 ![0, 1, 0] = 22 := by
  rw [st_2_010]; simp only [v0_2_000, v0_2_002, v0_2_010, v0_2_011, v0_2_012, v0_2_020, v0_2_021, v0_2_022, v0_2_110, v0_2_111, v0_2_112, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_202, v0_2_210, v0_2_211, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_2_011 : F 1 2 ![0, 1, 1] = 21 := by
  rw [st_2_011]; simp only [v0_2_000, v0_2_001, v0_2_002, v0_2_010, v0_2_012, v0_2_020, v0_2_021, v0_2_022, v0_2_110, v0_2_112, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_201, v0_2_202, v0_2_210, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_2_012 : F 1 2 ![0, 1, 2] = 21 := by
  rw [st_2_012]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_022, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_222]

lemma v1_2_020 : F 1 2 ![0, 2, 0] = 22 := by
  rw [st_2_020]; simp only [v0_3_000, v0_3_001, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_2_021 : F 1 2 ![0, 2, 1] = 21 := by
  rw [st_2_021]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_120, v0_3_121, v0_3_122, v0_3_210, v0_3_211, v0_3_220, v0_3_221, v0_3_222]

lemma v1_2_022 : F 1 2 ![0, 2, 2] = 21 := by
  rw [st_2_022]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_221]

lemma v1_2_100 : F 1 2 ![1, 0, 0] = 21 := by
  rw [st_2_100]; simp only [v0_2_001, v0_2_002, v0_2_020, v0_2_021, v0_2_022, v0_2_101, v0_2_102, v0_2_110, v0_2_111, v0_2_112, v0_2_120, v0_2_121, v0_2_122, v0_2_201, v0_2_202, v0_2_210, v0_2_211, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_2_101 : F 1 2 ![1, 0, 1] = 22 := by
  rw [st_2_101]; simp only [v0_2_000, v0_2_001, v0_2_002, v0_2_020, v0_2_021, v0_2_022, v0_2_100, v0_2_101, v0_2_102, v0_2_111, v0_2_112, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_201, v0_2_202, v0_2_211, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_2_102 : F 1 2 ![1, 0, 2] = 21 := by
  rw [st_2_102]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_221, v0_3_222]

lemma v1_2_110 : F 1 2 ![1, 1, 0] = 21 := by
  rw [st_2_110]; simp only [v0_2_000, v0_2_002, v0_2_010, v0_2_011, v0_2_012, v0_2_020, v0_2_021, v0_2_022, v0_2_100, v0_2_102, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_202, v0_2_210, v0_2_211, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_2_111 : F 1 2 ![1, 1, 1] = 22 := by
  rw [st_2_111]; simp only [v0_2_000, v0_2_001, v0_2_002, v0_2_010, v0_2_012, v0_2_020, v0_2_021, v0_2_022, v0_2_100, v0_2_101, v0_2_102, v0_2_120, v0_2_121, v0_2_122, v0_2_200, v0_2_201, v0_2_202, v0_2_210, v0_2_212, v0_2_220, v0_2_221, v0_2_222]

lemma v1_2_112 : F 1 2 ![1, 1, 2] = 21 := by
  rw [st_2_112]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_120, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_222]

lemma v1_2_120 : F 1 2 ![1, 2, 0] = 21 := by
  rw [st_2_120]; simp only [v0_3_000, v0_3_001, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_220, v0_3_221, v0_3_222]

lemma v1_2_121 : F 1 2 ![1, 2, 1] = 22 := by
  rw [st_2_121]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_220, v0_3_221, v0_3_222]

lemma v1_2_122 : F 1 2 ![1, 2, 2] = 21 := by
  rw [st_2_122]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_200, v0_3_201, v0_3_202, v0_3_220, v0_3_221]

lemma v1_2_200 : F 1 2 ![2, 0, 0] = 21 := by
  rw [st_2_200]; simp only [v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_2_201 : F 1 2 ![2, 0, 1] = 21 := by
  rw [st_2_201]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_011, v0_3_012, v0_3_100, v0_3_101, v0_3_102, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_211, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_2_202 : F 1 2 ![2, 0, 2] = 22 := by
  rw [st_2_202]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_221, v0_3_222]

lemma v1_2_210 : F 1 2 ![2, 1, 0] = 21 := by
  rw [st_2_210]; simp only [v0_3_000, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_200, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_2_211 : F 1 2 ![2, 1, 1] = 21 := by
  rw [st_2_211]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_112, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_2_212 : F 1 2 ![2, 1, 2] = 22 := by
  rw [st_2_212]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_222]

lemma v1_2_220 : F 1 2 ![2, 2, 0] = 21 := by
  rw [st_2_220]; simp only [v0_3_000, v0_3_001, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_210, v0_3_211, v0_3_212]

lemma v1_2_221 : F 1 2 ![2, 2, 1] = 21 := by
  rw [st_2_221]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211]

lemma v1_2_222 : F 1 2 ![2, 2, 2] = 22 := by
  rw [st_2_222]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212]

lemma v1_3_000 : F 1 3 ![0, 0, 0] = 22 := by
  rw [st_3_000]; simp only [v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_001 : F 1 3 ![0, 0, 1] = 21 := by
  rw [st_3_001]; simp only [v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_211, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_002 : F 1 3 ![0, 0, 2] = 21 := by
  rw [st_3_002]; simp only [v0_3_010, v0_3_011, v0_3_012, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_221, v0_3_222]

lemma v1_3_010 : F 1 3 ![0, 1, 0] = 22 := by
  rw [st_3_010]; simp only [v0_3_000, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_011 : F 1 3 ![0, 1, 1] = 21 := by
  rw [st_3_011]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_110, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_012 : F 1 3 ![0, 1, 2] = 21 := by
  rw [st_3_012]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_022, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_222]

lemma v1_3_020 : F 1 3 ![0, 2, 0] = 22 := by
  rw [st_3_020]; simp only [v0_3_000, v0_3_001, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_021 : F 1 3 ![0, 2, 1] = 21 := by
  rw [st_3_021]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_120, v0_3_121, v0_3_122, v0_3_210, v0_3_211, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_022 : F 1 3 ![0, 2, 2] = 21 := by
  rw [st_3_022]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_221]

lemma v1_3_100 : F 1 3 ![1, 0, 0] = 21 := by
  rw [st_3_100]; simp only [v0_3_001, v0_3_002, v0_3_020, v0_3_021, v0_3_022, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_101 : F 1 3 ![1, 0, 1] = 22 := by
  rw [st_3_101]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_211, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_102 : F 1 3 ![1, 0, 2] = 21 := by
  rw [st_3_102]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_221, v0_3_222]

lemma v1_3_110 : F 1 3 ![1, 1, 0] = 21 := by
  rw [st_3_110]; simp only [v0_3_000, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_102, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_111 : F 1 3 ![1, 1, 1] = 22 := by
  rw [st_3_111]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_112 : F 1 3 ![1, 1, 2] = 21 := by
  rw [st_3_112]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_120, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_222]

lemma v1_3_120 : F 1 3 ![1, 2, 0] = 21 := by
  rw [st_3_120]; simp only [v0_3_000, v0_3_001, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_121 : F 1 3 ![1, 2, 1] = 22 := by
  rw [st_3_121]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_122 : F 1 3 ![1, 2, 2] = 21 := by
  rw [st_3_122]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_200, v0_3_201, v0_3_202, v0_3_220, v0_3_221]

lemma v1_3_200 : F 1 3 ![2, 0, 0] = 21 := by
  rw [st_3_200]; simp only [v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_201 : F 1 3 ![2, 0, 1] = 21 := by
  rw [st_3_201]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_011, v0_3_012, v0_3_100, v0_3_101, v0_3_102, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_211, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_202 : F 1 3 ![2, 0, 2] = 22 := by
  rw [st_3_202]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_221, v0_3_222]

lemma v1_3_210 : F 1 3 ![2, 1, 0] = 21 := by
  rw [st_3_210]; simp only [v0_3_000, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_200, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_211 : F 1 3 ![2, 1, 1] = 21 := by
  rw [st_3_211]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_112, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_212, v0_3_220, v0_3_221, v0_3_222]

lemma v1_3_212 : F 1 3 ![2, 1, 2] = 22 := by
  rw [st_3_212]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212, v0_3_220, v0_3_222]

lemma v1_3_220 : F 1 3 ![2, 2, 0] = 21 := by
  rw [st_3_220]; simp only [v0_3_000, v0_3_001, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_210, v0_3_211, v0_3_212]

lemma v1_3_221 : F 1 3 ![2, 2, 1] = 21 := by
  rw [st_3_221]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_020, v0_3_021, v0_3_022, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_120, v0_3_121, v0_3_122, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211]

lemma v1_3_222 : F 1 3 ![2, 2, 2] = 22 := by
  rw [st_3_222]; simp only [v0_3_000, v0_3_001, v0_3_002, v0_3_010, v0_3_011, v0_3_012, v0_3_020, v0_3_021, v0_3_100, v0_3_101, v0_3_102, v0_3_110, v0_3_111, v0_3_112, v0_3_120, v0_3_121, v0_3_200, v0_3_201, v0_3_202, v0_3_210, v0_3_211, v0_3_212]

lemma v2_0_000 : F 2 0 ![0, 0, 0] = 235 := by
  rw [st_0_000]; simp only [v1_1_010, v1_1_011, v1_1_012, v1_1_020, v1_1_021, v1_1_022, v1_1_101, v1_1_102, v1_1_110, v1_1_111, v1_1_112, v1_1_120, v1_1_121, v1_1_122, v1_1_201, v1_1_202, v1_1_210, v1_1_211, v1_1_212, v1_1_220, v1_1_221, v1_1_222]

lemma v2_0_001 : F 2 0 ![0, 0, 1] = 448 := by
  rw [st_0_001]; simp only [v1_2_011, v1_2_012, v1_2_020, v1_2_021, v1_2_022, v1_2_100, v1_2_101, v1_2_102, v1_2_111, v1_2_112, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_201, v1_2_202, v1_2_211, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_0_002 : F 2 0 ![0, 0, 2] = 0 := by
  rw [st_0_002]

lemma v2_0_010 : F 2 0 ![0, 1, 0] = 470 := by
  rw [st_0_010]; simp only [v1_2_000, v1_2_002, v1_2_010, v1_2_011, v1_2_012, v1_2_020, v1_2_021, v1_2_022, v1_2_110, v1_2_111, v1_2_112, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_202, v1_2_210, v1_2_211, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_0_011 : F 2 0 ![0, 1, 1] = 448 := by
  rw [st_0_011]; simp only [v1_2_000, v1_2_001, v1_2_002, v1_2_010, v1_2_012, v1_2_020, v1_2_021, v1_2_022, v1_2_110, v1_2_112, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_201, v1_2_202, v1_2_210, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_0_012 : F 2 0 ![0, 1, 2] = 448 := by
  rw [st_0_012]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_022, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_222]

lemma v2_0_020 : F 2 0 ![0, 2, 0] = 0 := by
  rw [st_0_020]

lemma v2_0_021 : F 2 0 ![0, 2, 1] = 0 := by
  rw [st_0_021]

lemma v2_0_022 : F 2 0 ![0, 2, 2] = 0 := by
  rw [st_0_022]

lemma v2_0_100 : F 2 0 ![1, 0, 0] = 0 := by
  rw [st_0_100]

lemma v2_0_101 : F 2 0 ![1, 0, 1] = 0 := by
  rw [st_0_101]

lemma v2_0_102 : F 2 0 ![1, 0, 2] = 0 := by
  rw [st_0_102]

lemma v2_0_110 : F 2 0 ![1, 1, 0] = 0 := by
  rw [st_0_110]

lemma v2_0_111 : F 2 0 ![1, 1, 1] = 0 := by
  rw [st_0_111]

lemma v2_0_112 : F 2 0 ![1, 1, 2] = 0 := by
  rw [st_0_112]

lemma v2_0_120 : F 2 0 ![1, 2, 0] = 0 := by
  rw [st_0_120]

lemma v2_0_121 : F 2 0 ![1, 2, 1] = 0 := by
  rw [st_0_121]

lemma v2_0_122 : F 2 0 ![1, 2, 2] = 0 := by
  rw [st_0_122]

lemma v2_0_200 : F 2 0 ![2, 0, 0] = 0 := by
  rw [st_0_200]

lemma v2_0_201 : F 2 0 ![2, 0, 1] = 0 := by
  rw [st_0_201]

lemma v2_0_202 : F 2 0 ![2, 0, 2] = 0 := by
  rw [st_0_202]

lemma v2_0_210 : F 2 0 ![2, 1, 0] = 0 := by
  rw [st_0_210]

lemma v2_0_211 : F 2 0 ![2, 1, 1] = 0 := by
  rw [st_0_211]

lemma v2_0_212 : F 2 0 ![2, 1, 2] = 0 := by
  rw [st_0_212]

lemma v2_0_220 : F 2 0 ![2, 2, 0] = 0 := by
  rw [st_0_220]

lemma v2_0_221 : F 2 0 ![2, 2, 1] = 0 := by
  rw [st_0_221]

lemma v2_0_222 : F 2 0 ![2, 2, 2] = 0 := by
  rw [st_0_222]

lemma v2_1_000 : F 2 1 ![0, 0, 0] = 235 := by
  rw [st_1_000]; simp only [v1_1_010, v1_1_011, v1_1_012, v1_1_020, v1_1_021, v1_1_022, v1_1_101, v1_1_102, v1_1_110, v1_1_111, v1_1_112, v1_1_120, v1_1_121, v1_1_122, v1_1_201, v1_1_202, v1_1_210, v1_1_211, v1_1_212, v1_1_220, v1_1_221, v1_1_222]

lemma v2_1_001 : F 2 1 ![0, 0, 1] = 448 := by
  rw [st_1_001]; simp only [v1_2_011, v1_2_012, v1_2_020, v1_2_021, v1_2_022, v1_2_100, v1_2_101, v1_2_102, v1_2_111, v1_2_112, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_201, v1_2_202, v1_2_211, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_1_002 : F 2 1 ![0, 0, 2] = 0 := by
  rw [st_1_002]

lemma v2_1_010 : F 2 1 ![0, 1, 0] = 470 := by
  rw [st_1_010]; simp only [v1_2_000, v1_2_002, v1_2_010, v1_2_011, v1_2_012, v1_2_020, v1_2_021, v1_2_022, v1_2_110, v1_2_111, v1_2_112, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_202, v1_2_210, v1_2_211, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_1_011 : F 2 1 ![0, 1, 1] = 448 := by
  rw [st_1_011]; simp only [v1_2_000, v1_2_001, v1_2_002, v1_2_010, v1_2_012, v1_2_020, v1_2_021, v1_2_022, v1_2_110, v1_2_112, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_201, v1_2_202, v1_2_210, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_1_012 : F 2 1 ![0, 1, 2] = 448 := by
  rw [st_1_012]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_022, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_222]

lemma v2_1_020 : F 2 1 ![0, 2, 0] = 0 := by
  rw [st_1_020]

lemma v2_1_021 : F 2 1 ![0, 2, 1] = 0 := by
  rw [st_1_021]

lemma v2_1_022 : F 2 1 ![0, 2, 2] = 0 := by
  rw [st_1_022]

lemma v2_1_100 : F 2 1 ![1, 0, 0] = 448 := by
  rw [st_1_100]; simp only [v1_2_001, v1_2_002, v1_2_020, v1_2_021, v1_2_022, v1_2_101, v1_2_102, v1_2_110, v1_2_111, v1_2_112, v1_2_120, v1_2_121, v1_2_122, v1_2_201, v1_2_202, v1_2_210, v1_2_211, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_1_101 : F 2 1 ![1, 0, 1] = 470 := by
  rw [st_1_101]; simp only [v1_2_000, v1_2_001, v1_2_002, v1_2_020, v1_2_021, v1_2_022, v1_2_100, v1_2_101, v1_2_102, v1_2_111, v1_2_112, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_201, v1_2_202, v1_2_211, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_1_102 : F 2 1 ![1, 0, 2] = 448 := by
  rw [st_1_102]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_221, v1_3_222]

lemma v2_1_110 : F 2 1 ![1, 1, 0] = 448 := by
  rw [st_1_110]; simp only [v1_2_000, v1_2_002, v1_2_010, v1_2_011, v1_2_012, v1_2_020, v1_2_021, v1_2_022, v1_2_100, v1_2_102, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_202, v1_2_210, v1_2_211, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_1_111 : F 2 1 ![1, 1, 1] = 470 := by
  rw [st_1_111]; simp only [v1_2_000, v1_2_001, v1_2_002, v1_2_010, v1_2_012, v1_2_020, v1_2_021, v1_2_022, v1_2_100, v1_2_101, v1_2_102, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_201, v1_2_202, v1_2_210, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_1_112 : F 2 1 ![1, 1, 2] = 448 := by
  rw [st_1_112]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_120, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_222]

lemma v2_1_120 : F 2 1 ![1, 2, 0] = 448 := by
  rw [st_1_120]; simp only [v1_3_000, v1_3_001, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_220, v1_3_221, v1_3_222]

lemma v2_1_121 : F 2 1 ![1, 2, 1] = 470 := by
  rw [st_1_121]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_220, v1_3_221, v1_3_222]

lemma v2_1_122 : F 2 1 ![1, 2, 2] = 448 := by
  rw [st_1_122]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_200, v1_3_201, v1_3_202, v1_3_220, v1_3_221]

lemma v2_1_200 : F 2 1 ![2, 0, 0] = 0 := by
  rw [st_1_200]

lemma v2_1_201 : F 2 1 ![2, 0, 1] = 0 := by
  rw [st_1_201]

lemma v2_1_202 : F 2 1 ![2, 0, 2] = 0 := by
  rw [st_1_202]

lemma v2_1_210 : F 2 1 ![2, 1, 0] = 0 := by
  rw [st_1_210]

lemma v2_1_211 : F 2 1 ![2, 1, 1] = 0 := by
  rw [st_1_211]

lemma v2_1_212 : F 2 1 ![2, 1, 2] = 0 := by
  rw [st_1_212]

lemma v2_1_220 : F 2 1 ![2, 2, 0] = 0 := by
  rw [st_1_220]

lemma v2_1_221 : F 2 1 ![2, 2, 1] = 0 := by
  rw [st_1_221]

lemma v2_1_222 : F 2 1 ![2, 2, 2] = 0 := by
  rw [st_1_222]

lemma v2_2_000 : F 2 2 ![0, 0, 0] = 470 := by
  rw [st_2_000]; simp only [v1_2_010, v1_2_011, v1_2_012, v1_2_020, v1_2_021, v1_2_022, v1_2_101, v1_2_102, v1_2_110, v1_2_111, v1_2_112, v1_2_120, v1_2_121, v1_2_122, v1_2_201, v1_2_202, v1_2_210, v1_2_211, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_2_001 : F 2 2 ![0, 0, 1] = 448 := by
  rw [st_2_001]; simp only [v1_2_011, v1_2_012, v1_2_020, v1_2_021, v1_2_022, v1_2_100, v1_2_101, v1_2_102, v1_2_111, v1_2_112, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_201, v1_2_202, v1_2_211, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_2_002 : F 2 2 ![0, 0, 2] = 448 := by
  rw [st_2_002]; simp only [v1_3_010, v1_3_011, v1_3_012, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_221, v1_3_222]

lemma v2_2_010 : F 2 2 ![0, 1, 0] = 470 := by
  rw [st_2_010]; simp only [v1_2_000, v1_2_002, v1_2_010, v1_2_011, v1_2_012, v1_2_020, v1_2_021, v1_2_022, v1_2_110, v1_2_111, v1_2_112, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_202, v1_2_210, v1_2_211, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_2_011 : F 2 2 ![0, 1, 1] = 448 := by
  rw [st_2_011]; simp only [v1_2_000, v1_2_001, v1_2_002, v1_2_010, v1_2_012, v1_2_020, v1_2_021, v1_2_022, v1_2_110, v1_2_112, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_201, v1_2_202, v1_2_210, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_2_012 : F 2 2 ![0, 1, 2] = 448 := by
  rw [st_2_012]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_022, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_222]

lemma v2_2_020 : F 2 2 ![0, 2, 0] = 470 := by
  rw [st_2_020]; simp only [v1_3_000, v1_3_001, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_2_021 : F 2 2 ![0, 2, 1] = 448 := by
  rw [st_2_021]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_120, v1_3_121, v1_3_122, v1_3_210, v1_3_211, v1_3_220, v1_3_221, v1_3_222]

lemma v2_2_022 : F 2 2 ![0, 2, 2] = 448 := by
  rw [st_2_022]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_221]

lemma v2_2_100 : F 2 2 ![1, 0, 0] = 448 := by
  rw [st_2_100]; simp only [v1_2_001, v1_2_002, v1_2_020, v1_2_021, v1_2_022, v1_2_101, v1_2_102, v1_2_110, v1_2_111, v1_2_112, v1_2_120, v1_2_121, v1_2_122, v1_2_201, v1_2_202, v1_2_210, v1_2_211, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_2_101 : F 2 2 ![1, 0, 1] = 470 := by
  rw [st_2_101]; simp only [v1_2_000, v1_2_001, v1_2_002, v1_2_020, v1_2_021, v1_2_022, v1_2_100, v1_2_101, v1_2_102, v1_2_111, v1_2_112, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_201, v1_2_202, v1_2_211, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_2_102 : F 2 2 ![1, 0, 2] = 448 := by
  rw [st_2_102]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_221, v1_3_222]

lemma v2_2_110 : F 2 2 ![1, 1, 0] = 448 := by
  rw [st_2_110]; simp only [v1_2_000, v1_2_002, v1_2_010, v1_2_011, v1_2_012, v1_2_020, v1_2_021, v1_2_022, v1_2_100, v1_2_102, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_202, v1_2_210, v1_2_211, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_2_111 : F 2 2 ![1, 1, 1] = 470 := by
  rw [st_2_111]; simp only [v1_2_000, v1_2_001, v1_2_002, v1_2_010, v1_2_012, v1_2_020, v1_2_021, v1_2_022, v1_2_100, v1_2_101, v1_2_102, v1_2_120, v1_2_121, v1_2_122, v1_2_200, v1_2_201, v1_2_202, v1_2_210, v1_2_212, v1_2_220, v1_2_221, v1_2_222]

lemma v2_2_112 : F 2 2 ![1, 1, 2] = 448 := by
  rw [st_2_112]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_120, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_222]

lemma v2_2_120 : F 2 2 ![1, 2, 0] = 448 := by
  rw [st_2_120]; simp only [v1_3_000, v1_3_001, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_220, v1_3_221, v1_3_222]

lemma v2_2_121 : F 2 2 ![1, 2, 1] = 470 := by
  rw [st_2_121]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_220, v1_3_221, v1_3_222]

lemma v2_2_122 : F 2 2 ![1, 2, 2] = 448 := by
  rw [st_2_122]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_200, v1_3_201, v1_3_202, v1_3_220, v1_3_221]

lemma v2_2_200 : F 2 2 ![2, 0, 0] = 448 := by
  rw [st_2_200]; simp only [v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_2_201 : F 2 2 ![2, 0, 1] = 448 := by
  rw [st_2_201]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_011, v1_3_012, v1_3_100, v1_3_101, v1_3_102, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_211, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_2_202 : F 2 2 ![2, 0, 2] = 470 := by
  rw [st_2_202]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_221, v1_3_222]

lemma v2_2_210 : F 2 2 ![2, 1, 0] = 448 := by
  rw [st_2_210]; simp only [v1_3_000, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_200, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_2_211 : F 2 2 ![2, 1, 1] = 448 := by
  rw [st_2_211]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_112, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_2_212 : F 2 2 ![2, 1, 2] = 470 := by
  rw [st_2_212]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_222]

lemma v2_2_220 : F 2 2 ![2, 2, 0] = 448 := by
  rw [st_2_220]; simp only [v1_3_000, v1_3_001, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_210, v1_3_211, v1_3_212]

lemma v2_2_221 : F 2 2 ![2, 2, 1] = 448 := by
  rw [st_2_221]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211]

lemma v2_2_222 : F 2 2 ![2, 2, 2] = 470 := by
  rw [st_2_222]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212]

lemma v2_3_000 : F 2 3 ![0, 0, 0] = 470 := by
  rw [st_3_000]; simp only [v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_001 : F 2 3 ![0, 0, 1] = 448 := by
  rw [st_3_001]; simp only [v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_211, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_002 : F 2 3 ![0, 0, 2] = 448 := by
  rw [st_3_002]; simp only [v1_3_010, v1_3_011, v1_3_012, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_221, v1_3_222]

lemma v2_3_010 : F 2 3 ![0, 1, 0] = 470 := by
  rw [st_3_010]; simp only [v1_3_000, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_011 : F 2 3 ![0, 1, 1] = 448 := by
  rw [st_3_011]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_110, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_012 : F 2 3 ![0, 1, 2] = 448 := by
  rw [st_3_012]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_022, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_222]

lemma v2_3_020 : F 2 3 ![0, 2, 0] = 470 := by
  rw [st_3_020]; simp only [v1_3_000, v1_3_001, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_021 : F 2 3 ![0, 2, 1] = 448 := by
  rw [st_3_021]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_120, v1_3_121, v1_3_122, v1_3_210, v1_3_211, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_022 : F 2 3 ![0, 2, 2] = 448 := by
  rw [st_3_022]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_221]

lemma v2_3_100 : F 2 3 ![1, 0, 0] = 448 := by
  rw [st_3_100]; simp only [v1_3_001, v1_3_002, v1_3_020, v1_3_021, v1_3_022, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_101 : F 2 3 ![1, 0, 1] = 470 := by
  rw [st_3_101]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_211, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_102 : F 2 3 ![1, 0, 2] = 448 := by
  rw [st_3_102]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_221, v1_3_222]

lemma v2_3_110 : F 2 3 ![1, 1, 0] = 448 := by
  rw [st_3_110]; simp only [v1_3_000, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_102, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_111 : F 2 3 ![1, 1, 1] = 470 := by
  rw [st_3_111]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_112 : F 2 3 ![1, 1, 2] = 448 := by
  rw [st_3_112]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_120, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_222]

lemma v2_3_120 : F 2 3 ![1, 2, 0] = 448 := by
  rw [st_3_120]; simp only [v1_3_000, v1_3_001, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_121 : F 2 3 ![1, 2, 1] = 470 := by
  rw [st_3_121]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_122 : F 2 3 ![1, 2, 2] = 448 := by
  rw [st_3_122]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_200, v1_3_201, v1_3_202, v1_3_220, v1_3_221]

lemma v2_3_200 : F 2 3 ![2, 0, 0] = 448 := by
  rw [st_3_200]; simp only [v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_201 : F 2 3 ![2, 0, 1] = 448 := by
  rw [st_3_201]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_011, v1_3_012, v1_3_100, v1_3_101, v1_3_102, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_211, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_202 : F 2 3 ![2, 0, 2] = 470 := by
  rw [st_3_202]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_221, v1_3_222]

lemma v2_3_210 : F 2 3 ![2, 1, 0] = 448 := by
  rw [st_3_210]; simp only [v1_3_000, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_200, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_211 : F 2 3 ![2, 1, 1] = 448 := by
  rw [st_3_211]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_112, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_212, v1_3_220, v1_3_221, v1_3_222]

lemma v2_3_212 : F 2 3 ![2, 1, 2] = 470 := by
  rw [st_3_212]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212, v1_3_220, v1_3_222]

lemma v2_3_220 : F 2 3 ![2, 2, 0] = 448 := by
  rw [st_3_220]; simp only [v1_3_000, v1_3_001, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_210, v1_3_211, v1_3_212]

lemma v2_3_221 : F 2 3 ![2, 2, 1] = 448 := by
  rw [st_3_221]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_020, v1_3_021, v1_3_022, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_120, v1_3_121, v1_3_122, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211]

lemma v2_3_222 : F 2 3 ![2, 2, 2] = 470 := by
  rw [st_3_222]; simp only [v1_3_000, v1_3_001, v1_3_002, v1_3_010, v1_3_011, v1_3_012, v1_3_020, v1_3_021, v1_3_100, v1_3_101, v1_3_102, v1_3_110, v1_3_111, v1_3_112, v1_3_120, v1_3_121, v1_3_200, v1_3_201, v1_3_202, v1_3_210, v1_3_211, v1_3_212]

lemma v3_0_000 : F 3 0 ![0, 0, 0] = 5016 := by
  rw [st_0_000]; simp only [v2_1_010, v2_1_011, v2_1_012, v2_1_020, v2_1_021, v2_1_022, v2_1_101, v2_1_102, v2_1_110, v2_1_111, v2_1_112, v2_1_120, v2_1_121, v2_1_122, v2_1_201, v2_1_202, v2_1_210, v2_1_211, v2_1_212, v2_1_220, v2_1_221, v2_1_222]

lemma v3_0_001 : F 3 0 ![0, 0, 1] = 9562 := by
  rw [st_0_001]; simp only [v2_2_011, v2_2_012, v2_2_020, v2_2_021, v2_2_022, v2_2_100, v2_2_101, v2_2_102, v2_2_111, v2_2_112, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_201, v2_2_202, v2_2_211, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_0_002 : F 3 0 ![0, 0, 2] = 0 := by
  rw [st_0_002]

lemma v3_0_010 : F 3 0 ![0, 1, 0] = 10032 := by
  rw [st_0_010]; simp only [v2_2_000, v2_2_002, v2_2_010, v2_2_011, v2_2_012, v2_2_020, v2_2_021, v2_2_022, v2_2_110, v2_2_111, v2_2_112, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_202, v2_2_210, v2_2_211, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_0_011 : F 3 0 ![0, 1, 1] = 9562 := by
  rw [st_0_011]; simp only [v2_2_000, v2_2_001, v2_2_002, v2_2_010, v2_2_012, v2_2_020, v2_2_021, v2_2_022, v2_2_110, v2_2_112, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_201, v2_2_202, v2_2_210, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_0_012 : F 3 0 ![0, 1, 2] = 9562 := by
  rw [st_0_012]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_022, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_222]

lemma v3_0_020 : F 3 0 ![0, 2, 0] = 0 := by
  rw [st_0_020]

lemma v3_0_021 : F 3 0 ![0, 2, 1] = 0 := by
  rw [st_0_021]

lemma v3_0_022 : F 3 0 ![0, 2, 2] = 0 := by
  rw [st_0_022]

lemma v3_0_100 : F 3 0 ![1, 0, 0] = 0 := by
  rw [st_0_100]

lemma v3_0_101 : F 3 0 ![1, 0, 1] = 0 := by
  rw [st_0_101]

lemma v3_0_102 : F 3 0 ![1, 0, 2] = 0 := by
  rw [st_0_102]

lemma v3_0_110 : F 3 0 ![1, 1, 0] = 0 := by
  rw [st_0_110]

lemma v3_0_111 : F 3 0 ![1, 1, 1] = 0 := by
  rw [st_0_111]

lemma v3_0_112 : F 3 0 ![1, 1, 2] = 0 := by
  rw [st_0_112]

lemma v3_0_120 : F 3 0 ![1, 2, 0] = 0 := by
  rw [st_0_120]

lemma v3_0_121 : F 3 0 ![1, 2, 1] = 0 := by
  rw [st_0_121]

lemma v3_0_122 : F 3 0 ![1, 2, 2] = 0 := by
  rw [st_0_122]

lemma v3_0_200 : F 3 0 ![2, 0, 0] = 0 := by
  rw [st_0_200]

lemma v3_0_201 : F 3 0 ![2, 0, 1] = 0 := by
  rw [st_0_201]

lemma v3_0_202 : F 3 0 ![2, 0, 2] = 0 := by
  rw [st_0_202]

lemma v3_0_210 : F 3 0 ![2, 1, 0] = 0 := by
  rw [st_0_210]

lemma v3_0_211 : F 3 0 ![2, 1, 1] = 0 := by
  rw [st_0_211]

lemma v3_0_212 : F 3 0 ![2, 1, 2] = 0 := by
  rw [st_0_212]

lemma v3_0_220 : F 3 0 ![2, 2, 0] = 0 := by
  rw [st_0_220]

lemma v3_0_221 : F 3 0 ![2, 2, 1] = 0 := by
  rw [st_0_221]

lemma v3_0_222 : F 3 0 ![2, 2, 2] = 0 := by
  rw [st_0_222]

lemma v3_1_000 : F 3 1 ![0, 0, 0] = 5016 := by
  rw [st_1_000]; simp only [v2_1_010, v2_1_011, v2_1_012, v2_1_020, v2_1_021, v2_1_022, v2_1_101, v2_1_102, v2_1_110, v2_1_111, v2_1_112, v2_1_120, v2_1_121, v2_1_122, v2_1_201, v2_1_202, v2_1_210, v2_1_211, v2_1_212, v2_1_220, v2_1_221, v2_1_222]

lemma v3_1_001 : F 3 1 ![0, 0, 1] = 9562 := by
  rw [st_1_001]; simp only [v2_2_011, v2_2_012, v2_2_020, v2_2_021, v2_2_022, v2_2_100, v2_2_101, v2_2_102, v2_2_111, v2_2_112, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_201, v2_2_202, v2_2_211, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_1_002 : F 3 1 ![0, 0, 2] = 0 := by
  rw [st_1_002]

lemma v3_1_010 : F 3 1 ![0, 1, 0] = 10032 := by
  rw [st_1_010]; simp only [v2_2_000, v2_2_002, v2_2_010, v2_2_011, v2_2_012, v2_2_020, v2_2_021, v2_2_022, v2_2_110, v2_2_111, v2_2_112, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_202, v2_2_210, v2_2_211, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_1_011 : F 3 1 ![0, 1, 1] = 9562 := by
  rw [st_1_011]; simp only [v2_2_000, v2_2_001, v2_2_002, v2_2_010, v2_2_012, v2_2_020, v2_2_021, v2_2_022, v2_2_110, v2_2_112, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_201, v2_2_202, v2_2_210, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_1_012 : F 3 1 ![0, 1, 2] = 9562 := by
  rw [st_1_012]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_022, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_222]

lemma v3_1_020 : F 3 1 ![0, 2, 0] = 0 := by
  rw [st_1_020]

lemma v3_1_021 : F 3 1 ![0, 2, 1] = 0 := by
  rw [st_1_021]

lemma v3_1_022 : F 3 1 ![0, 2, 2] = 0 := by
  rw [st_1_022]

lemma v3_1_100 : F 3 1 ![1, 0, 0] = 9562 := by
  rw [st_1_100]; simp only [v2_2_001, v2_2_002, v2_2_020, v2_2_021, v2_2_022, v2_2_101, v2_2_102, v2_2_110, v2_2_111, v2_2_112, v2_2_120, v2_2_121, v2_2_122, v2_2_201, v2_2_202, v2_2_210, v2_2_211, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_1_101 : F 3 1 ![1, 0, 1] = 10032 := by
  rw [st_1_101]; simp only [v2_2_000, v2_2_001, v2_2_002, v2_2_020, v2_2_021, v2_2_022, v2_2_100, v2_2_101, v2_2_102, v2_2_111, v2_2_112, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_201, v2_2_202, v2_2_211, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_1_102 : F 3 1 ![1, 0, 2] = 9562 := by
  rw [st_1_102]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_221, v2_3_222]

lemma v3_1_110 : F 3 1 ![1, 1, 0] = 9562 := by
  rw [st_1_110]; simp only [v2_2_000, v2_2_002, v2_2_010, v2_2_011, v2_2_012, v2_2_020, v2_2_021, v2_2_022, v2_2_100, v2_2_102, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_202, v2_2_210, v2_2_211, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_1_111 : F 3 1 ![1, 1, 1] = 10032 := by
  rw [st_1_111]; simp only [v2_2_000, v2_2_001, v2_2_002, v2_2_010, v2_2_012, v2_2_020, v2_2_021, v2_2_022, v2_2_100, v2_2_101, v2_2_102, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_201, v2_2_202, v2_2_210, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_1_112 : F 3 1 ![1, 1, 2] = 9562 := by
  rw [st_1_112]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_120, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_222]

lemma v3_1_120 : F 3 1 ![1, 2, 0] = 9562 := by
  rw [st_1_120]; simp only [v2_3_000, v2_3_001, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_220, v2_3_221, v2_3_222]

lemma v3_1_121 : F 3 1 ![1, 2, 1] = 10032 := by
  rw [st_1_121]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_220, v2_3_221, v2_3_222]

lemma v3_1_122 : F 3 1 ![1, 2, 2] = 9562 := by
  rw [st_1_122]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_200, v2_3_201, v2_3_202, v2_3_220, v2_3_221]

lemma v3_1_200 : F 3 1 ![2, 0, 0] = 0 := by
  rw [st_1_200]

lemma v3_1_201 : F 3 1 ![2, 0, 1] = 0 := by
  rw [st_1_201]

lemma v3_1_202 : F 3 1 ![2, 0, 2] = 0 := by
  rw [st_1_202]

lemma v3_1_210 : F 3 1 ![2, 1, 0] = 0 := by
  rw [st_1_210]

lemma v3_1_211 : F 3 1 ![2, 1, 1] = 0 := by
  rw [st_1_211]

lemma v3_1_212 : F 3 1 ![2, 1, 2] = 0 := by
  rw [st_1_212]

lemma v3_1_220 : F 3 1 ![2, 2, 0] = 0 := by
  rw [st_1_220]

lemma v3_1_221 : F 3 1 ![2, 2, 1] = 0 := by
  rw [st_1_221]

lemma v3_1_222 : F 3 1 ![2, 2, 2] = 0 := by
  rw [st_1_222]

lemma v3_2_000 : F 3 2 ![0, 0, 0] = 10032 := by
  rw [st_2_000]; simp only [v2_2_010, v2_2_011, v2_2_012, v2_2_020, v2_2_021, v2_2_022, v2_2_101, v2_2_102, v2_2_110, v2_2_111, v2_2_112, v2_2_120, v2_2_121, v2_2_122, v2_2_201, v2_2_202, v2_2_210, v2_2_211, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_2_001 : F 3 2 ![0, 0, 1] = 9562 := by
  rw [st_2_001]; simp only [v2_2_011, v2_2_012, v2_2_020, v2_2_021, v2_2_022, v2_2_100, v2_2_101, v2_2_102, v2_2_111, v2_2_112, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_201, v2_2_202, v2_2_211, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_2_002 : F 3 2 ![0, 0, 2] = 9562 := by
  rw [st_2_002]; simp only [v2_3_010, v2_3_011, v2_3_012, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_221, v2_3_222]

lemma v3_2_010 : F 3 2 ![0, 1, 0] = 10032 := by
  rw [st_2_010]; simp only [v2_2_000, v2_2_002, v2_2_010, v2_2_011, v2_2_012, v2_2_020, v2_2_021, v2_2_022, v2_2_110, v2_2_111, v2_2_112, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_202, v2_2_210, v2_2_211, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_2_011 : F 3 2 ![0, 1, 1] = 9562 := by
  rw [st_2_011]; simp only [v2_2_000, v2_2_001, v2_2_002, v2_2_010, v2_2_012, v2_2_020, v2_2_021, v2_2_022, v2_2_110, v2_2_112, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_201, v2_2_202, v2_2_210, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_2_012 : F 3 2 ![0, 1, 2] = 9562 := by
  rw [st_2_012]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_022, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_222]

lemma v3_2_020 : F 3 2 ![0, 2, 0] = 10032 := by
  rw [st_2_020]; simp only [v2_3_000, v2_3_001, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_2_021 : F 3 2 ![0, 2, 1] = 9562 := by
  rw [st_2_021]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_120, v2_3_121, v2_3_122, v2_3_210, v2_3_211, v2_3_220, v2_3_221, v2_3_222]

lemma v3_2_022 : F 3 2 ![0, 2, 2] = 9562 := by
  rw [st_2_022]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_221]

lemma v3_2_100 : F 3 2 ![1, 0, 0] = 9562 := by
  rw [st_2_100]; simp only [v2_2_001, v2_2_002, v2_2_020, v2_2_021, v2_2_022, v2_2_101, v2_2_102, v2_2_110, v2_2_111, v2_2_112, v2_2_120, v2_2_121, v2_2_122, v2_2_201, v2_2_202, v2_2_210, v2_2_211, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_2_101 : F 3 2 ![1, 0, 1] = 10032 := by
  rw [st_2_101]; simp only [v2_2_000, v2_2_001, v2_2_002, v2_2_020, v2_2_021, v2_2_022, v2_2_100, v2_2_101, v2_2_102, v2_2_111, v2_2_112, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_201, v2_2_202, v2_2_211, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_2_102 : F 3 2 ![1, 0, 2] = 9562 := by
  rw [st_2_102]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_221, v2_3_222]

lemma v3_2_110 : F 3 2 ![1, 1, 0] = 9562 := by
  rw [st_2_110]; simp only [v2_2_000, v2_2_002, v2_2_010, v2_2_011, v2_2_012, v2_2_020, v2_2_021, v2_2_022, v2_2_100, v2_2_102, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_202, v2_2_210, v2_2_211, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_2_111 : F 3 2 ![1, 1, 1] = 10032 := by
  rw [st_2_111]; simp only [v2_2_000, v2_2_001, v2_2_002, v2_2_010, v2_2_012, v2_2_020, v2_2_021, v2_2_022, v2_2_100, v2_2_101, v2_2_102, v2_2_120, v2_2_121, v2_2_122, v2_2_200, v2_2_201, v2_2_202, v2_2_210, v2_2_212, v2_2_220, v2_2_221, v2_2_222]

lemma v3_2_112 : F 3 2 ![1, 1, 2] = 9562 := by
  rw [st_2_112]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_120, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_222]

lemma v3_2_120 : F 3 2 ![1, 2, 0] = 9562 := by
  rw [st_2_120]; simp only [v2_3_000, v2_3_001, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_220, v2_3_221, v2_3_222]

lemma v3_2_121 : F 3 2 ![1, 2, 1] = 10032 := by
  rw [st_2_121]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_220, v2_3_221, v2_3_222]

lemma v3_2_122 : F 3 2 ![1, 2, 2] = 9562 := by
  rw [st_2_122]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_200, v2_3_201, v2_3_202, v2_3_220, v2_3_221]

lemma v3_2_200 : F 3 2 ![2, 0, 0] = 9562 := by
  rw [st_2_200]; simp only [v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_2_201 : F 3 2 ![2, 0, 1] = 9562 := by
  rw [st_2_201]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_011, v2_3_012, v2_3_100, v2_3_101, v2_3_102, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_211, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_2_202 : F 3 2 ![2, 0, 2] = 10032 := by
  rw [st_2_202]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_221, v2_3_222]

lemma v3_2_210 : F 3 2 ![2, 1, 0] = 9562 := by
  rw [st_2_210]; simp only [v2_3_000, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_200, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_2_211 : F 3 2 ![2, 1, 1] = 9562 := by
  rw [st_2_211]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_112, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_2_212 : F 3 2 ![2, 1, 2] = 10032 := by
  rw [st_2_212]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_222]

lemma v3_2_220 : F 3 2 ![2, 2, 0] = 9562 := by
  rw [st_2_220]; simp only [v2_3_000, v2_3_001, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_210, v2_3_211, v2_3_212]

lemma v3_2_221 : F 3 2 ![2, 2, 1] = 9562 := by
  rw [st_2_221]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211]

lemma v3_2_222 : F 3 2 ![2, 2, 2] = 10032 := by
  rw [st_2_222]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212]

lemma v3_3_000 : F 3 3 ![0, 0, 0] = 10032 := by
  rw [st_3_000]; simp only [v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_001 : F 3 3 ![0, 0, 1] = 9562 := by
  rw [st_3_001]; simp only [v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_211, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_002 : F 3 3 ![0, 0, 2] = 9562 := by
  rw [st_3_002]; simp only [v2_3_010, v2_3_011, v2_3_012, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_221, v2_3_222]

lemma v3_3_010 : F 3 3 ![0, 1, 0] = 10032 := by
  rw [st_3_010]; simp only [v2_3_000, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_011 : F 3 3 ![0, 1, 1] = 9562 := by
  rw [st_3_011]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_110, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_012 : F 3 3 ![0, 1, 2] = 9562 := by
  rw [st_3_012]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_022, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_222]

lemma v3_3_020 : F 3 3 ![0, 2, 0] = 10032 := by
  rw [st_3_020]; simp only [v2_3_000, v2_3_001, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_021 : F 3 3 ![0, 2, 1] = 9562 := by
  rw [st_3_021]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_120, v2_3_121, v2_3_122, v2_3_210, v2_3_211, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_022 : F 3 3 ![0, 2, 2] = 9562 := by
  rw [st_3_022]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_221]

lemma v3_3_100 : F 3 3 ![1, 0, 0] = 9562 := by
  rw [st_3_100]; simp only [v2_3_001, v2_3_002, v2_3_020, v2_3_021, v2_3_022, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_101 : F 3 3 ![1, 0, 1] = 10032 := by
  rw [st_3_101]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_211, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_102 : F 3 3 ![1, 0, 2] = 9562 := by
  rw [st_3_102]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_221, v2_3_222]

lemma v3_3_110 : F 3 3 ![1, 1, 0] = 9562 := by
  rw [st_3_110]; simp only [v2_3_000, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_102, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_111 : F 3 3 ![1, 1, 1] = 10032 := by
  rw [st_3_111]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_112 : F 3 3 ![1, 1, 2] = 9562 := by
  rw [st_3_112]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_120, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_222]

lemma v3_3_120 : F 3 3 ![1, 2, 0] = 9562 := by
  rw [st_3_120]; simp only [v2_3_000, v2_3_001, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_121 : F 3 3 ![1, 2, 1] = 10032 := by
  rw [st_3_121]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_122 : F 3 3 ![1, 2, 2] = 9562 := by
  rw [st_3_122]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_200, v2_3_201, v2_3_202, v2_3_220, v2_3_221]

lemma v3_3_200 : F 3 3 ![2, 0, 0] = 9562 := by
  rw [st_3_200]; simp only [v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_201 : F 3 3 ![2, 0, 1] = 9562 := by
  rw [st_3_201]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_011, v2_3_012, v2_3_100, v2_3_101, v2_3_102, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_211, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_202 : F 3 3 ![2, 0, 2] = 10032 := by
  rw [st_3_202]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_221, v2_3_222]

lemma v3_3_210 : F 3 3 ![2, 1, 0] = 9562 := by
  rw [st_3_210]; simp only [v2_3_000, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_200, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_211 : F 3 3 ![2, 1, 1] = 9562 := by
  rw [st_3_211]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_112, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_212, v2_3_220, v2_3_221, v2_3_222]

lemma v3_3_212 : F 3 3 ![2, 1, 2] = 10032 := by
  rw [st_3_212]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212, v2_3_220, v2_3_222]

lemma v3_3_220 : F 3 3 ![2, 2, 0] = 9562 := by
  rw [st_3_220]; simp only [v2_3_000, v2_3_001, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_210, v2_3_211, v2_3_212]

lemma v3_3_221 : F 3 3 ![2, 2, 1] = 9562 := by
  rw [st_3_221]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_020, v2_3_021, v2_3_022, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_120, v2_3_121, v2_3_122, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211]

lemma v3_3_222 : F 3 3 ![2, 2, 2] = 10032 := by
  rw [st_3_222]; simp only [v2_3_000, v2_3_001, v2_3_002, v2_3_010, v2_3_011, v2_3_012, v2_3_020, v2_3_021, v2_3_100, v2_3_101, v2_3_102, v2_3_110, v2_3_111, v2_3_112, v2_3_120, v2_3_121, v2_3_200, v2_3_201, v2_3_202, v2_3_210, v2_3_211, v2_3_212]

/-- The defect of the recurrence for the counts from a given state. -/
def D (m N : ℕ) (r : R) : ℤ := (F (m + 3) N r : ℤ) - ((22 : ℤ) * (F (m + 2) N r : ℤ) + (-14 : ℤ) * (F (m + 1) N r : ℤ))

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

lemma d0_0_000 : D 0 0 ![0, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_000, v2_0_000, v3_0_000]; norm_num

lemma d0_0_001 : D 0 0 ![0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_001, v2_0_001, v3_0_001]; norm_num

lemma d0_0_002 : D 0 0 ![0, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_002, v2_0_002, v3_0_002]; norm_num

lemma d0_0_010 : D 0 0 ![0, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_010, v2_0_010, v3_0_010]; norm_num

lemma d0_0_011 : D 0 0 ![0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_011, v2_0_011, v3_0_011]; norm_num

lemma d0_0_012 : D 0 0 ![0, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_012, v2_0_012, v3_0_012]; norm_num

lemma d0_0_020 : D 0 0 ![0, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_020, v2_0_020, v3_0_020]; norm_num

lemma d0_0_021 : D 0 0 ![0, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_021, v2_0_021, v3_0_021]; norm_num

lemma d0_0_022 : D 0 0 ![0, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_022, v2_0_022, v3_0_022]; norm_num

lemma d0_0_100 : D 0 0 ![1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_100, v2_0_100, v3_0_100]; norm_num

lemma d0_0_101 : D 0 0 ![1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_101, v2_0_101, v3_0_101]; norm_num

lemma d0_0_102 : D 0 0 ![1, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_102, v2_0_102, v3_0_102]; norm_num

lemma d0_0_110 : D 0 0 ![1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_110, v2_0_110, v3_0_110]; norm_num

lemma d0_0_111 : D 0 0 ![1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_111, v2_0_111, v3_0_111]; norm_num

lemma d0_0_112 : D 0 0 ![1, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_112, v2_0_112, v3_0_112]; norm_num

lemma d0_0_120 : D 0 0 ![1, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_120, v2_0_120, v3_0_120]; norm_num

lemma d0_0_121 : D 0 0 ![1, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_121, v2_0_121, v3_0_121]; norm_num

lemma d0_0_122 : D 0 0 ![1, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_122, v2_0_122, v3_0_122]; norm_num

lemma d0_0_200 : D 0 0 ![2, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_200, v2_0_200, v3_0_200]; norm_num

lemma d0_0_201 : D 0 0 ![2, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_201, v2_0_201, v3_0_201]; norm_num

lemma d0_0_202 : D 0 0 ![2, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_202, v2_0_202, v3_0_202]; norm_num

lemma d0_0_210 : D 0 0 ![2, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_210, v2_0_210, v3_0_210]; norm_num

lemma d0_0_211 : D 0 0 ![2, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_211, v2_0_211, v3_0_211]; norm_num

lemma d0_0_212 : D 0 0 ![2, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_212, v2_0_212, v3_0_212]; norm_num

lemma d0_0_220 : D 0 0 ![2, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_220, v2_0_220, v3_0_220]; norm_num

lemma d0_0_221 : D 0 0 ![2, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_221, v2_0_221, v3_0_221]; norm_num

lemma d0_0_222 : D 0 0 ![2, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_222, v2_0_222, v3_0_222]; norm_num

lemma d0_1_000 : D 0 1 ![0, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_000, v2_1_000, v3_1_000]; norm_num

lemma d0_1_001 : D 0 1 ![0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_001, v2_1_001, v3_1_001]; norm_num

lemma d0_1_002 : D 0 1 ![0, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_002, v2_1_002, v3_1_002]; norm_num

lemma d0_1_010 : D 0 1 ![0, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_010, v2_1_010, v3_1_010]; norm_num

lemma d0_1_011 : D 0 1 ![0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_011, v2_1_011, v3_1_011]; norm_num

lemma d0_1_012 : D 0 1 ![0, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_012, v2_1_012, v3_1_012]; norm_num

lemma d0_1_020 : D 0 1 ![0, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_020, v2_1_020, v3_1_020]; norm_num

lemma d0_1_021 : D 0 1 ![0, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_021, v2_1_021, v3_1_021]; norm_num

lemma d0_1_022 : D 0 1 ![0, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_022, v2_1_022, v3_1_022]; norm_num

lemma d0_1_100 : D 0 1 ![1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_100, v2_1_100, v3_1_100]; norm_num

lemma d0_1_101 : D 0 1 ![1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_101, v2_1_101, v3_1_101]; norm_num

lemma d0_1_102 : D 0 1 ![1, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_102, v2_1_102, v3_1_102]; norm_num

lemma d0_1_110 : D 0 1 ![1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_110, v2_1_110, v3_1_110]; norm_num

lemma d0_1_111 : D 0 1 ![1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_111, v2_1_111, v3_1_111]; norm_num

lemma d0_1_112 : D 0 1 ![1, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_112, v2_1_112, v3_1_112]; norm_num

lemma d0_1_120 : D 0 1 ![1, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_120, v2_1_120, v3_1_120]; norm_num

lemma d0_1_121 : D 0 1 ![1, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_121, v2_1_121, v3_1_121]; norm_num

lemma d0_1_122 : D 0 1 ![1, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_122, v2_1_122, v3_1_122]; norm_num

lemma d0_1_200 : D 0 1 ![2, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_200, v2_1_200, v3_1_200]; norm_num

lemma d0_1_201 : D 0 1 ![2, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_201, v2_1_201, v3_1_201]; norm_num

lemma d0_1_202 : D 0 1 ![2, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_202, v2_1_202, v3_1_202]; norm_num

lemma d0_1_210 : D 0 1 ![2, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_210, v2_1_210, v3_1_210]; norm_num

lemma d0_1_211 : D 0 1 ![2, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_211, v2_1_211, v3_1_211]; norm_num

lemma d0_1_212 : D 0 1 ![2, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_212, v2_1_212, v3_1_212]; norm_num

lemma d0_1_220 : D 0 1 ![2, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_220, v2_1_220, v3_1_220]; norm_num

lemma d0_1_221 : D 0 1 ![2, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_221, v2_1_221, v3_1_221]; norm_num

lemma d0_1_222 : D 0 1 ![2, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_222, v2_1_222, v3_1_222]; norm_num

lemma d0_2_000 : D 0 2 ![0, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_000, v2_2_000, v3_2_000]; norm_num

lemma d0_2_001 : D 0 2 ![0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_001, v2_2_001, v3_2_001]; norm_num

lemma d0_2_002 : D 0 2 ![0, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_002, v2_2_002, v3_2_002]; norm_num

lemma d0_2_010 : D 0 2 ![0, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_010, v2_2_010, v3_2_010]; norm_num

lemma d0_2_011 : D 0 2 ![0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_011, v2_2_011, v3_2_011]; norm_num

lemma d0_2_012 : D 0 2 ![0, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_012, v2_2_012, v3_2_012]; norm_num

lemma d0_2_020 : D 0 2 ![0, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_020, v2_2_020, v3_2_020]; norm_num

lemma d0_2_021 : D 0 2 ![0, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_021, v2_2_021, v3_2_021]; norm_num

lemma d0_2_022 : D 0 2 ![0, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_022, v2_2_022, v3_2_022]; norm_num

lemma d0_2_100 : D 0 2 ![1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_100, v2_2_100, v3_2_100]; norm_num

lemma d0_2_101 : D 0 2 ![1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_101, v2_2_101, v3_2_101]; norm_num

lemma d0_2_102 : D 0 2 ![1, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_102, v2_2_102, v3_2_102]; norm_num

lemma d0_2_110 : D 0 2 ![1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_110, v2_2_110, v3_2_110]; norm_num

lemma d0_2_111 : D 0 2 ![1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_111, v2_2_111, v3_2_111]; norm_num

lemma d0_2_112 : D 0 2 ![1, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_112, v2_2_112, v3_2_112]; norm_num

lemma d0_2_120 : D 0 2 ![1, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_120, v2_2_120, v3_2_120]; norm_num

lemma d0_2_121 : D 0 2 ![1, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_121, v2_2_121, v3_2_121]; norm_num

lemma d0_2_122 : D 0 2 ![1, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_122, v2_2_122, v3_2_122]; norm_num

lemma d0_2_200 : D 0 2 ![2, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_200, v2_2_200, v3_2_200]; norm_num

lemma d0_2_201 : D 0 2 ![2, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_201, v2_2_201, v3_2_201]; norm_num

lemma d0_2_202 : D 0 2 ![2, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_202, v2_2_202, v3_2_202]; norm_num

lemma d0_2_210 : D 0 2 ![2, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_210, v2_2_210, v3_2_210]; norm_num

lemma d0_2_211 : D 0 2 ![2, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_211, v2_2_211, v3_2_211]; norm_num

lemma d0_2_212 : D 0 2 ![2, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_212, v2_2_212, v3_2_212]; norm_num

lemma d0_2_220 : D 0 2 ![2, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_220, v2_2_220, v3_2_220]; norm_num

lemma d0_2_221 : D 0 2 ![2, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_221, v2_2_221, v3_2_221]; norm_num

lemma d0_2_222 : D 0 2 ![2, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_222, v2_2_222, v3_2_222]; norm_num

lemma d0_3_000 : D 0 3 ![0, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_000, v2_3_000, v3_3_000]; norm_num

lemma d0_3_001 : D 0 3 ![0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_001, v2_3_001, v3_3_001]; norm_num

lemma d0_3_002 : D 0 3 ![0, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_002, v2_3_002, v3_3_002]; norm_num

lemma d0_3_010 : D 0 3 ![0, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_010, v2_3_010, v3_3_010]; norm_num

lemma d0_3_011 : D 0 3 ![0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_011, v2_3_011, v3_3_011]; norm_num

lemma d0_3_012 : D 0 3 ![0, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_012, v2_3_012, v3_3_012]; norm_num

lemma d0_3_020 : D 0 3 ![0, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_020, v2_3_020, v3_3_020]; norm_num

lemma d0_3_021 : D 0 3 ![0, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_021, v2_3_021, v3_3_021]; norm_num

lemma d0_3_022 : D 0 3 ![0, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_022, v2_3_022, v3_3_022]; norm_num

lemma d0_3_100 : D 0 3 ![1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_100, v2_3_100, v3_3_100]; norm_num

lemma d0_3_101 : D 0 3 ![1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_101, v2_3_101, v3_3_101]; norm_num

lemma d0_3_102 : D 0 3 ![1, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_102, v2_3_102, v3_3_102]; norm_num

lemma d0_3_110 : D 0 3 ![1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_110, v2_3_110, v3_3_110]; norm_num

lemma d0_3_111 : D 0 3 ![1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_111, v2_3_111, v3_3_111]; norm_num

lemma d0_3_112 : D 0 3 ![1, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_112, v2_3_112, v3_3_112]; norm_num

lemma d0_3_120 : D 0 3 ![1, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_120, v2_3_120, v3_3_120]; norm_num

lemma d0_3_121 : D 0 3 ![1, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_121, v2_3_121, v3_3_121]; norm_num

lemma d0_3_122 : D 0 3 ![1, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_122, v2_3_122, v3_3_122]; norm_num

lemma d0_3_200 : D 0 3 ![2, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_200, v2_3_200, v3_3_200]; norm_num

lemma d0_3_201 : D 0 3 ![2, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_201, v2_3_201, v3_3_201]; norm_num

lemma d0_3_202 : D 0 3 ![2, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_202, v2_3_202, v3_3_202]; norm_num

lemma d0_3_210 : D 0 3 ![2, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_210, v2_3_210, v3_3_210]; norm_num

lemma d0_3_211 : D 0 3 ![2, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_211, v2_3_211, v3_3_211]; norm_num

lemma d0_3_212 : D 0 3 ![2, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_212, v2_3_212, v3_3_212]; norm_num

lemma d0_3_220 : D 0 3 ![2, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_220, v2_3_220, v3_3_220]; norm_num

lemma d0_3_221 : D 0 3 ![2, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_221, v2_3_221, v3_3_221]; norm_num

lemma d0_3_222 : D 0 3 ![2, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_222, v2_3_222, v3_3_222]; norm_num

lemma eR (q : R) : q = ![q 0, q 1, q 2] := by ext j; fin_cases j <;> rfl

lemma Dz_0 (r : R) : D 0 0 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1, r 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  exacts [d0_0_000, d0_0_001, d0_0_002, d0_0_010, d0_0_011, d0_0_012, d0_0_020, d0_0_021, d0_0_022, d0_0_100, d0_0_101, d0_0_102, d0_0_110, d0_0_111, d0_0_112, d0_0_120, d0_0_121, d0_0_122, d0_0_200, d0_0_201, d0_0_202, d0_0_210, d0_0_211, d0_0_212, d0_0_220, d0_0_221, d0_0_222]

lemma Dz_1 (r : R) : D 0 1 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1, r 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  exacts [d0_1_000, d0_1_001, d0_1_002, d0_1_010, d0_1_011, d0_1_012, d0_1_020, d0_1_021, d0_1_022, d0_1_100, d0_1_101, d0_1_102, d0_1_110, d0_1_111, d0_1_112, d0_1_120, d0_1_121, d0_1_122, d0_1_200, d0_1_201, d0_1_202, d0_1_210, d0_1_211, d0_1_212, d0_1_220, d0_1_221, d0_1_222]

lemma Dz_2 (r : R) : D 0 2 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1, r 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  exacts [d0_2_000, d0_2_001, d0_2_002, d0_2_010, d0_2_011, d0_2_012, d0_2_020, d0_2_021, d0_2_022, d0_2_100, d0_2_101, d0_2_102, d0_2_110, d0_2_111, d0_2_112, d0_2_120, d0_2_121, d0_2_122, d0_2_200, d0_2_201, d0_2_202, d0_2_210, d0_2_211, d0_2_212, d0_2_220, d0_2_221, d0_2_222]

lemma Dz_3 (r : R) : D 0 3 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1, r 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  exacts [d0_3_000, d0_3_001, d0_3_002, d0_3_010, d0_3_011, d0_3_012, d0_3_020, d0_3_021, d0_3_022, d0_3_100, d0_3_101, d0_3_102, d0_3_110, d0_3_111, d0_3_112, d0_3_120, d0_3_121, d0_3_122, d0_3_200, d0_3_201, d0_3_202, d0_3_210, d0_3_211, d0_3_212, d0_3_220, d0_3_221, d0_3_222]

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

theorem a_rec (m : ℕ) : (a (m + 3) : ℤ) = (22 : ℤ) * (a (m + 2) : ℤ) + (-14 : ℤ) * (a (m + 1) : ℤ) := by
  have h1 : (a (m + 1) : ℤ) = ∑ r : R, (F (m + 1) 0 r : ℤ) := by
    rw [show m + 1 = (m + 1) from rfl, a_eq]; push_cast; rfl
  have h2 : (a (m + 2) : ℤ) = ∑ r : R, (F (m + 2) 0 r : ℤ) := by
    rw [show m + 2 = (m + 2) from rfl, a_eq]; push_cast; rfl
  have h3 : (a (m + 3) : ℤ) = ∑ r : R, (F (m + 3) 0 r : ℤ) := by
    rw [show m + 3 = (m + 3) from rfl, a_eq]; push_cast; rfl
  rw [h3, h2, h1]
  have hf : ∀ r, (F (m + 3) 0 r : ℤ) = (22 : ℤ) * (F (m + 2) 0 r : ℤ) + (-14 : ℤ) * (F (m + 1) 0 r : ℤ) := fun r => by
    have := D_all m 0 r (by norm_num); unfold D at this; linarith
  simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma a0 : a 0 = 5 := by
  rw [a_eq, sumL]; simp only [v0_0_000, v0_0_001, v0_0_002, v0_0_010, v0_0_011, v0_0_012, v0_0_020, v0_0_021, v0_0_022, v0_0_100, v0_0_101, v0_0_102, v0_0_110, v0_0_111, v0_0_112, v0_0_120, v0_0_121, v0_0_122, v0_0_200, v0_0_201, v0_0_202, v0_0_210, v0_0_211, v0_0_212, v0_0_220, v0_0_221, v0_0_222]

lemma a1 : a 1 = 96 := by
  rw [a_eq, sumL]; simp only [v1_0_000, v1_0_001, v1_0_002, v1_0_010, v1_0_011, v1_0_012, v1_0_020, v1_0_021, v1_0_022, v1_0_100, v1_0_101, v1_0_102, v1_0_110, v1_0_111, v1_0_112, v1_0_120, v1_0_121, v1_0_122, v1_0_200, v1_0_201, v1_0_202, v1_0_210, v1_0_211, v1_0_212, v1_0_220, v1_0_221, v1_0_222]

lemma a2 : a 2 = 2049 := by
  rw [a_eq, sumL]; simp only [v2_0_000, v2_0_001, v2_0_002, v2_0_010, v2_0_011, v2_0_012, v2_0_020, v2_0_021, v2_0_022, v2_0_100, v2_0_101, v2_0_102, v2_0_110, v2_0_111, v2_0_112, v2_0_120, v2_0_121, v2_0_122, v2_0_200, v2_0_201, v2_0_202, v2_0_210, v2_0_211, v2_0_212, v2_0_220, v2_0_221, v2_0_222]

lemma a3 : a 3 = 43734 := by
  rw [a_eq, sumL]; simp only [v3_0_000, v3_0_001, v3_0_002, v3_0_010, v3_0_011, v3_0_012, v3_0_020, v3_0_021, v3_0_022, v3_0_100, v3_0_101, v3_0_102, v3_0_110, v3_0_111, v3_0_112, v3_0_120, v3_0_121, v3_0_122, v3_0_200, v3_0_201, v3_0_202, v3_0_210, v3_0_211, v3_0_212, v3_0_220, v3_0_221, v3_0_222]

lemma a_rec_at (m : ℕ) : (a (m + 3) : ℤ) = (22 : ℤ) * (a (m + 2) : ℤ) + (-14 : ℤ) * (a (m + 1) : ℤ) := by
  have h := a_rec (m + 0)
  simp only [show m + 0 + 3 = m + 3 by omega, show m + 0 + 2 = m + 2 by omega, show m + 0 + 1 = m + 1 by omega] at h
  exact h
lemma hs : (√107) ^ 2 = 107 := Real.sq_sqrt (by norm_num)

lemma dv (x : ℝ) : x / (4 * √107) = x * √107 / 428 := by
  have hp : 0 < √107 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (-4 * x) * hs

noncomputable def S (n : ℕ) : ℝ := (3 * (11 + Real.sqrt 107) ^ n * (31 + 3 * Real.sqrt 107) +
    (11 - Real.sqrt 107) ^ n * (-93 + 9 * Real.sqrt 107)) / (4 * Real.sqrt 107)

lemma S_rec (n : ℕ) : S (n + 2) = (22 : ℝ) * S (n + 1) + (-14 : ℝ) * S (n + 0) := by
  unfold S
  simp only [dv]
  linear_combination (9*((11 + √107) ^ n)*(√107)^2/428 + 93*((11 + √107) ^ n)*(√107)/428 + 9*((11 - √107) ^ n)*(√107)^2/428 - 93*((11 - √107) ^ n)*(√107)/428) * hs

lemma S1 : S 1 = 96 := by
  unfold S; simp only [dv]; linear_combination (96/107) * hs

lemma S2 : S 2 = 2049 := by
  unfold S; simp only [dv]; linear_combination (9*(√107)^2/214 + 2049/107) * hs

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
      (1 - 22 * X + 14 * X ^ 2) = 3 * X * (32 - 21 * X) ∧
    ∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
      (3 * (11 + Real.sqrt 107) ^ n * (31 + 3 * Real.sqrt 107) +
        (11 - Real.sqrt 107) ^ n * (-93 + 9 * Real.sqrt 107)) / (4 * Real.sqrt 107) := by
  refine ⟨?_, fun n hn => binet n hn⟩
  set b := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hb
  have hL : b * (1 - 22 * X + 14 * X ^ 2) = b + C (-22 : ℚ) * (b * X ^ 1) + C (14 : ℚ) * (b * X ^ 2) := by
    simp only [map_neg, map_ofNat]; ring
  have hR : (3 * X * (32 - 21 * X) : PowerSeries ℚ) = C (96 : ℚ) * X ^ 1 + C (-63 : ℚ) * X ^ 2 := by
    simp only [map_neg, map_ofNat]; ring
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

end OMA.P_oeis_a204624

theorem OMA.solution : type_of% @OMA.S_oeis_a204624.main := OMA.P_oeis_a204624.full
