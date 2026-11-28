import OMAStatements.S_oeis_a208044
import Mathlib

/-!
# oeis-a208044: counting the arrays row by row

Values are introduced in row-major order exactly when every entry is at most the number of values
used before it (`nvo_iff`), and that number is carried from row to row. The other conditions
involve one row or two consecutive rows. So `F m N r`, the number of ways to complete a top row
`r` with `m` more rows when `N` values were used above, satisfies a linear recursion over the next
row. The defect of the recurrence vanishes for `m = 0` (computed for all states) and satisfies the
same recursion, so it vanishes identically. Summing over the top row gives the recurrence for `a`,
and the stated formulas follow.
-/

namespace OMA.P_oeis_a208044

open OMA.S_oeis_a208044

abbrev R := Fin 3 → Fin 4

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
def hz (r : R) : Prop := ∀ j j' : Fin 3, j'.val = j.val + 1 → r j ≠ r j'

instance (r : R) : Decidable (hz r) := by unfold hz; infer_instance

/-- The condition between a row `r` and the row `s` below it. -/
def adj (r s : R) : Prop := (∀ j, r j ≠ s j) ∧ ∀ j j' : Fin 3, j'.val = j.val + 1 → r j' ≠ s j

instance (r s : R) : Decidable (adj r s) := by unfold adj; infer_instance

/-- `adj` with the row below, if any. -/
def adjO (r : R) (o : Option R) : Prop :=
  match o with
  | none => True
  | some s => adj r s

lemma orow_self {n : ℕ} (x : Fin n → R) (i : Fin n) : orow x i = some (x i) := by
  unfold orow; rw [dif_pos i.isLt]

lemma cond_iff {n : ℕ} (x : Fin n → R) :
    NoEqualNeighbor x ↔ (∀ i, hz (x i)) ∧ ∀ i : Fin n, adjO (x i) (orow x ((i : ℕ) + 1)) := by
  unfold NoEqualNeighbor hz
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => h1 i, fun i => ?_⟩
    unfold orow
    split_ifs with hi
    · simp only [adjO, adj]
      exact ⟨fun j => h2 i ⟨i.val + 1, hi⟩ rfl j, fun j j' hj => h3 i ⟨i.val + 1, hi⟩ rfl j j' hj⟩
    · trivial
  · rintro ⟨h1, h⟩
    refine ⟨h1, fun i i' hi j => ?_, fun i i' hi j j' hj => ?_⟩
    · have h' := h i
      unfold orow at h'
      rw [dif_pos (by omega)] at h'
      have e : (⟨i.val + 1, by omega⟩ : Fin n) = i' := Fin.ext hi.symm
      rw [e] at h'
      simp only [adjO, adj] at h'
      exact h'.1 j
    · have h' := h i
      unfold orow at h'
      rw [dif_pos (by omega)] at h'
      have e : (⟨i.val + 1, by omega⟩ : Fin n) = i' := Fin.ext hi.symm
      rw [e] at h'
      simp only [adjO, adj] at h'
      exact h'.2 j j' hj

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
    (NoEqualNeighbor x ∧ RowMajorNew x) ↔ T n 0 x := by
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

lemma a_eq (m : ℕ) : a (m + 1) = ∑ r : R, F m 0 r := by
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
    ∑ s : R, g s = ∑ y0 : Fin 4, ∑ y1 : Fin 4, ∑ y2 : Fin 4, g ![y0, y1, y2] := by
  let e : Fin 4 × Fin 4 × Fin 4 ≃ R :=
    ⟨fun q => ![q.1, q.2.1, q.2.2], fun f => (f 0, f 1, f 2), fun q => by simp,
      fun f => by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

lemma sumL {M : Type*} [AddCommMonoid M] (g : R → M) : ∑ s : R, g s = g ![0, 0, 0] + g ![0, 0, 1] + g ![0, 0, 2] + g ![0, 0, 3] + g ![0, 1, 0] + g ![0, 1, 1] + g ![0, 1, 2] + g ![0, 1, 3] + g ![0, 2, 0] + g ![0, 2, 1] + g ![0, 2, 2] + g ![0, 2, 3] + g ![0, 3, 0] + g ![0, 3, 1] + g ![0, 3, 2] + g ![0, 3, 3] + g ![1, 0, 0] + g ![1, 0, 1] + g ![1, 0, 2] + g ![1, 0, 3] + g ![1, 1, 0] + g ![1, 1, 1] + g ![1, 1, 2] + g ![1, 1, 3] + g ![1, 2, 0] + g ![1, 2, 1] + g ![1, 2, 2] + g ![1, 2, 3] + g ![1, 3, 0] + g ![1, 3, 1] + g ![1, 3, 2] + g ![1, 3, 3] + g ![2, 0, 0] + g ![2, 0, 1] + g ![2, 0, 2] + g ![2, 0, 3] + g ![2, 1, 0] + g ![2, 1, 1] + g ![2, 1, 2] + g ![2, 1, 3] + g ![2, 2, 0] + g ![2, 2, 1] + g ![2, 2, 2] + g ![2, 2, 3] + g ![2, 3, 0] + g ![2, 3, 1] + g ![2, 3, 2] + g ![2, 3, 3] + g ![3, 0, 0] + g ![3, 0, 1] + g ![3, 0, 2] + g ![3, 0, 3] + g ![3, 1, 0] + g ![3, 1, 1] + g ![3, 1, 2] + g ![3, 1, 3] + g ![3, 2, 0] + g ![3, 2, 1] + g ![3, 2, 2] + g ![3, 2, 3] + g ![3, 3, 0] + g ![3, 3, 1] + g ![3, 3, 2] + g ![3, 3, 3] := by
  rw [sumR]; simp only [Fin.sum_univ_four, add_assoc]

lemma ok_0_000 : ¬ (rowOK 0 ![0, 0, 0] ∧ hz ![0, 0, 0]) := by decide

lemma ok_0_001 : ¬ (rowOK 0 ![0, 0, 1] ∧ hz ![0, 0, 1]) := by decide

lemma ok_0_002 : ¬ (rowOK 0 ![0, 0, 2] ∧ hz ![0, 0, 2]) := by decide

lemma ok_0_003 : ¬ (rowOK 0 ![0, 0, 3] ∧ hz ![0, 0, 3]) := by decide

lemma ok_0_010 : rowOK 0 ![0, 1, 0] ∧ hz ![0, 1, 0] := by decide

lemma nN_0_010 : newN 0 ![0, 1, 0] = 2 := by decide

lemma ok_0_011 : ¬ (rowOK 0 ![0, 1, 1] ∧ hz ![0, 1, 1]) := by decide

lemma ok_0_012 : rowOK 0 ![0, 1, 2] ∧ hz ![0, 1, 2] := by decide

lemma nN_0_012 : newN 0 ![0, 1, 2] = 3 := by decide

lemma ok_0_013 : ¬ (rowOK 0 ![0, 1, 3] ∧ hz ![0, 1, 3]) := by decide

lemma ok_0_020 : ¬ (rowOK 0 ![0, 2, 0] ∧ hz ![0, 2, 0]) := by decide

lemma ok_0_021 : ¬ (rowOK 0 ![0, 2, 1] ∧ hz ![0, 2, 1]) := by decide

lemma ok_0_022 : ¬ (rowOK 0 ![0, 2, 2] ∧ hz ![0, 2, 2]) := by decide

lemma ok_0_023 : ¬ (rowOK 0 ![0, 2, 3] ∧ hz ![0, 2, 3]) := by decide

lemma ok_0_030 : ¬ (rowOK 0 ![0, 3, 0] ∧ hz ![0, 3, 0]) := by decide

lemma ok_0_031 : ¬ (rowOK 0 ![0, 3, 1] ∧ hz ![0, 3, 1]) := by decide

lemma ok_0_032 : ¬ (rowOK 0 ![0, 3, 2] ∧ hz ![0, 3, 2]) := by decide

lemma ok_0_033 : ¬ (rowOK 0 ![0, 3, 3] ∧ hz ![0, 3, 3]) := by decide

lemma ok_0_100 : ¬ (rowOK 0 ![1, 0, 0] ∧ hz ![1, 0, 0]) := by decide

lemma ok_0_101 : ¬ (rowOK 0 ![1, 0, 1] ∧ hz ![1, 0, 1]) := by decide

lemma ok_0_102 : ¬ (rowOK 0 ![1, 0, 2] ∧ hz ![1, 0, 2]) := by decide

lemma ok_0_103 : ¬ (rowOK 0 ![1, 0, 3] ∧ hz ![1, 0, 3]) := by decide

lemma ok_0_110 : ¬ (rowOK 0 ![1, 1, 0] ∧ hz ![1, 1, 0]) := by decide

lemma ok_0_111 : ¬ (rowOK 0 ![1, 1, 1] ∧ hz ![1, 1, 1]) := by decide

lemma ok_0_112 : ¬ (rowOK 0 ![1, 1, 2] ∧ hz ![1, 1, 2]) := by decide

lemma ok_0_113 : ¬ (rowOK 0 ![1, 1, 3] ∧ hz ![1, 1, 3]) := by decide

lemma ok_0_120 : ¬ (rowOK 0 ![1, 2, 0] ∧ hz ![1, 2, 0]) := by decide

lemma ok_0_121 : ¬ (rowOK 0 ![1, 2, 1] ∧ hz ![1, 2, 1]) := by decide

lemma ok_0_122 : ¬ (rowOK 0 ![1, 2, 2] ∧ hz ![1, 2, 2]) := by decide

lemma ok_0_123 : ¬ (rowOK 0 ![1, 2, 3] ∧ hz ![1, 2, 3]) := by decide

lemma ok_0_130 : ¬ (rowOK 0 ![1, 3, 0] ∧ hz ![1, 3, 0]) := by decide

lemma ok_0_131 : ¬ (rowOK 0 ![1, 3, 1] ∧ hz ![1, 3, 1]) := by decide

lemma ok_0_132 : ¬ (rowOK 0 ![1, 3, 2] ∧ hz ![1, 3, 2]) := by decide

lemma ok_0_133 : ¬ (rowOK 0 ![1, 3, 3] ∧ hz ![1, 3, 3]) := by decide

lemma ok_0_200 : ¬ (rowOK 0 ![2, 0, 0] ∧ hz ![2, 0, 0]) := by decide

lemma ok_0_201 : ¬ (rowOK 0 ![2, 0, 1] ∧ hz ![2, 0, 1]) := by decide

lemma ok_0_202 : ¬ (rowOK 0 ![2, 0, 2] ∧ hz ![2, 0, 2]) := by decide

lemma ok_0_203 : ¬ (rowOK 0 ![2, 0, 3] ∧ hz ![2, 0, 3]) := by decide

lemma ok_0_210 : ¬ (rowOK 0 ![2, 1, 0] ∧ hz ![2, 1, 0]) := by decide

lemma ok_0_211 : ¬ (rowOK 0 ![2, 1, 1] ∧ hz ![2, 1, 1]) := by decide

lemma ok_0_212 : ¬ (rowOK 0 ![2, 1, 2] ∧ hz ![2, 1, 2]) := by decide

lemma ok_0_213 : ¬ (rowOK 0 ![2, 1, 3] ∧ hz ![2, 1, 3]) := by decide

lemma ok_0_220 : ¬ (rowOK 0 ![2, 2, 0] ∧ hz ![2, 2, 0]) := by decide

lemma ok_0_221 : ¬ (rowOK 0 ![2, 2, 1] ∧ hz ![2, 2, 1]) := by decide

lemma ok_0_222 : ¬ (rowOK 0 ![2, 2, 2] ∧ hz ![2, 2, 2]) := by decide

lemma ok_0_223 : ¬ (rowOK 0 ![2, 2, 3] ∧ hz ![2, 2, 3]) := by decide

lemma ok_0_230 : ¬ (rowOK 0 ![2, 3, 0] ∧ hz ![2, 3, 0]) := by decide

lemma ok_0_231 : ¬ (rowOK 0 ![2, 3, 1] ∧ hz ![2, 3, 1]) := by decide

lemma ok_0_232 : ¬ (rowOK 0 ![2, 3, 2] ∧ hz ![2, 3, 2]) := by decide

lemma ok_0_233 : ¬ (rowOK 0 ![2, 3, 3] ∧ hz ![2, 3, 3]) := by decide

lemma ok_0_300 : ¬ (rowOK 0 ![3, 0, 0] ∧ hz ![3, 0, 0]) := by decide

lemma ok_0_301 : ¬ (rowOK 0 ![3, 0, 1] ∧ hz ![3, 0, 1]) := by decide

lemma ok_0_302 : ¬ (rowOK 0 ![3, 0, 2] ∧ hz ![3, 0, 2]) := by decide

lemma ok_0_303 : ¬ (rowOK 0 ![3, 0, 3] ∧ hz ![3, 0, 3]) := by decide

lemma ok_0_310 : ¬ (rowOK 0 ![3, 1, 0] ∧ hz ![3, 1, 0]) := by decide

lemma ok_0_311 : ¬ (rowOK 0 ![3, 1, 1] ∧ hz ![3, 1, 1]) := by decide

lemma ok_0_312 : ¬ (rowOK 0 ![3, 1, 2] ∧ hz ![3, 1, 2]) := by decide

lemma ok_0_313 : ¬ (rowOK 0 ![3, 1, 3] ∧ hz ![3, 1, 3]) := by decide

lemma ok_0_320 : ¬ (rowOK 0 ![3, 2, 0] ∧ hz ![3, 2, 0]) := by decide

lemma ok_0_321 : ¬ (rowOK 0 ![3, 2, 1] ∧ hz ![3, 2, 1]) := by decide

lemma ok_0_322 : ¬ (rowOK 0 ![3, 2, 2] ∧ hz ![3, 2, 2]) := by decide

lemma ok_0_323 : ¬ (rowOK 0 ![3, 2, 3] ∧ hz ![3, 2, 3]) := by decide

lemma ok_0_330 : ¬ (rowOK 0 ![3, 3, 0] ∧ hz ![3, 3, 0]) := by decide

lemma ok_0_331 : ¬ (rowOK 0 ![3, 3, 1] ∧ hz ![3, 3, 1]) := by decide

lemma ok_0_332 : ¬ (rowOK 0 ![3, 3, 2] ∧ hz ![3, 3, 2]) := by decide

lemma ok_0_333 : ¬ (rowOK 0 ![3, 3, 3] ∧ hz ![3, 3, 3]) := by decide

lemma ok_1_000 : ¬ (rowOK 1 ![0, 0, 0] ∧ hz ![0, 0, 0]) := by decide

lemma ok_1_001 : ¬ (rowOK 1 ![0, 0, 1] ∧ hz ![0, 0, 1]) := by decide

lemma ok_1_002 : ¬ (rowOK 1 ![0, 0, 2] ∧ hz ![0, 0, 2]) := by decide

lemma ok_1_003 : ¬ (rowOK 1 ![0, 0, 3] ∧ hz ![0, 0, 3]) := by decide

lemma ok_1_010 : rowOK 1 ![0, 1, 0] ∧ hz ![0, 1, 0] := by decide

lemma nN_1_010 : newN 1 ![0, 1, 0] = 2 := by decide

lemma ok_1_011 : ¬ (rowOK 1 ![0, 1, 1] ∧ hz ![0, 1, 1]) := by decide

lemma ok_1_012 : rowOK 1 ![0, 1, 2] ∧ hz ![0, 1, 2] := by decide

lemma nN_1_012 : newN 1 ![0, 1, 2] = 3 := by decide

lemma ok_1_013 : ¬ (rowOK 1 ![0, 1, 3] ∧ hz ![0, 1, 3]) := by decide

lemma ok_1_020 : ¬ (rowOK 1 ![0, 2, 0] ∧ hz ![0, 2, 0]) := by decide

lemma ok_1_021 : ¬ (rowOK 1 ![0, 2, 1] ∧ hz ![0, 2, 1]) := by decide

lemma ok_1_022 : ¬ (rowOK 1 ![0, 2, 2] ∧ hz ![0, 2, 2]) := by decide

lemma ok_1_023 : ¬ (rowOK 1 ![0, 2, 3] ∧ hz ![0, 2, 3]) := by decide

lemma ok_1_030 : ¬ (rowOK 1 ![0, 3, 0] ∧ hz ![0, 3, 0]) := by decide

lemma ok_1_031 : ¬ (rowOK 1 ![0, 3, 1] ∧ hz ![0, 3, 1]) := by decide

lemma ok_1_032 : ¬ (rowOK 1 ![0, 3, 2] ∧ hz ![0, 3, 2]) := by decide

lemma ok_1_033 : ¬ (rowOK 1 ![0, 3, 3] ∧ hz ![0, 3, 3]) := by decide

lemma ok_1_100 : ¬ (rowOK 1 ![1, 0, 0] ∧ hz ![1, 0, 0]) := by decide

lemma ok_1_101 : rowOK 1 ![1, 0, 1] ∧ hz ![1, 0, 1] := by decide

lemma nN_1_101 : newN 1 ![1, 0, 1] = 2 := by decide

lemma ok_1_102 : rowOK 1 ![1, 0, 2] ∧ hz ![1, 0, 2] := by decide

lemma nN_1_102 : newN 1 ![1, 0, 2] = 3 := by decide

lemma ok_1_103 : ¬ (rowOK 1 ![1, 0, 3] ∧ hz ![1, 0, 3]) := by decide

lemma ok_1_110 : ¬ (rowOK 1 ![1, 1, 0] ∧ hz ![1, 1, 0]) := by decide

lemma ok_1_111 : ¬ (rowOK 1 ![1, 1, 1] ∧ hz ![1, 1, 1]) := by decide

lemma ok_1_112 : ¬ (rowOK 1 ![1, 1, 2] ∧ hz ![1, 1, 2]) := by decide

lemma ok_1_113 : ¬ (rowOK 1 ![1, 1, 3] ∧ hz ![1, 1, 3]) := by decide

lemma ok_1_120 : rowOK 1 ![1, 2, 0] ∧ hz ![1, 2, 0] := by decide

lemma nN_1_120 : newN 1 ![1, 2, 0] = 3 := by decide

lemma ok_1_121 : rowOK 1 ![1, 2, 1] ∧ hz ![1, 2, 1] := by decide

lemma nN_1_121 : newN 1 ![1, 2, 1] = 3 := by decide

lemma ok_1_122 : ¬ (rowOK 1 ![1, 2, 2] ∧ hz ![1, 2, 2]) := by decide

lemma ok_1_123 : rowOK 1 ![1, 2, 3] ∧ hz ![1, 2, 3] := by decide

lemma nN_1_123 : newN 1 ![1, 2, 3] = 4 := by decide

lemma ok_1_130 : ¬ (rowOK 1 ![1, 3, 0] ∧ hz ![1, 3, 0]) := by decide

lemma ok_1_131 : ¬ (rowOK 1 ![1, 3, 1] ∧ hz ![1, 3, 1]) := by decide

lemma ok_1_132 : ¬ (rowOK 1 ![1, 3, 2] ∧ hz ![1, 3, 2]) := by decide

lemma ok_1_133 : ¬ (rowOK 1 ![1, 3, 3] ∧ hz ![1, 3, 3]) := by decide

lemma ok_1_200 : ¬ (rowOK 1 ![2, 0, 0] ∧ hz ![2, 0, 0]) := by decide

lemma ok_1_201 : ¬ (rowOK 1 ![2, 0, 1] ∧ hz ![2, 0, 1]) := by decide

lemma ok_1_202 : ¬ (rowOK 1 ![2, 0, 2] ∧ hz ![2, 0, 2]) := by decide

lemma ok_1_203 : ¬ (rowOK 1 ![2, 0, 3] ∧ hz ![2, 0, 3]) := by decide

lemma ok_1_210 : ¬ (rowOK 1 ![2, 1, 0] ∧ hz ![2, 1, 0]) := by decide

lemma ok_1_211 : ¬ (rowOK 1 ![2, 1, 1] ∧ hz ![2, 1, 1]) := by decide

lemma ok_1_212 : ¬ (rowOK 1 ![2, 1, 2] ∧ hz ![2, 1, 2]) := by decide

lemma ok_1_213 : ¬ (rowOK 1 ![2, 1, 3] ∧ hz ![2, 1, 3]) := by decide

lemma ok_1_220 : ¬ (rowOK 1 ![2, 2, 0] ∧ hz ![2, 2, 0]) := by decide

lemma ok_1_221 : ¬ (rowOK 1 ![2, 2, 1] ∧ hz ![2, 2, 1]) := by decide

lemma ok_1_222 : ¬ (rowOK 1 ![2, 2, 2] ∧ hz ![2, 2, 2]) := by decide

lemma ok_1_223 : ¬ (rowOK 1 ![2, 2, 3] ∧ hz ![2, 2, 3]) := by decide

lemma ok_1_230 : ¬ (rowOK 1 ![2, 3, 0] ∧ hz ![2, 3, 0]) := by decide

lemma ok_1_231 : ¬ (rowOK 1 ![2, 3, 1] ∧ hz ![2, 3, 1]) := by decide

lemma ok_1_232 : ¬ (rowOK 1 ![2, 3, 2] ∧ hz ![2, 3, 2]) := by decide

lemma ok_1_233 : ¬ (rowOK 1 ![2, 3, 3] ∧ hz ![2, 3, 3]) := by decide

lemma ok_1_300 : ¬ (rowOK 1 ![3, 0, 0] ∧ hz ![3, 0, 0]) := by decide

lemma ok_1_301 : ¬ (rowOK 1 ![3, 0, 1] ∧ hz ![3, 0, 1]) := by decide

lemma ok_1_302 : ¬ (rowOK 1 ![3, 0, 2] ∧ hz ![3, 0, 2]) := by decide

lemma ok_1_303 : ¬ (rowOK 1 ![3, 0, 3] ∧ hz ![3, 0, 3]) := by decide

lemma ok_1_310 : ¬ (rowOK 1 ![3, 1, 0] ∧ hz ![3, 1, 0]) := by decide

lemma ok_1_311 : ¬ (rowOK 1 ![3, 1, 1] ∧ hz ![3, 1, 1]) := by decide

lemma ok_1_312 : ¬ (rowOK 1 ![3, 1, 2] ∧ hz ![3, 1, 2]) := by decide

lemma ok_1_313 : ¬ (rowOK 1 ![3, 1, 3] ∧ hz ![3, 1, 3]) := by decide

lemma ok_1_320 : ¬ (rowOK 1 ![3, 2, 0] ∧ hz ![3, 2, 0]) := by decide

lemma ok_1_321 : ¬ (rowOK 1 ![3, 2, 1] ∧ hz ![3, 2, 1]) := by decide

lemma ok_1_322 : ¬ (rowOK 1 ![3, 2, 2] ∧ hz ![3, 2, 2]) := by decide

lemma ok_1_323 : ¬ (rowOK 1 ![3, 2, 3] ∧ hz ![3, 2, 3]) := by decide

lemma ok_1_330 : ¬ (rowOK 1 ![3, 3, 0] ∧ hz ![3, 3, 0]) := by decide

lemma ok_1_331 : ¬ (rowOK 1 ![3, 3, 1] ∧ hz ![3, 3, 1]) := by decide

lemma ok_1_332 : ¬ (rowOK 1 ![3, 3, 2] ∧ hz ![3, 3, 2]) := by decide

lemma ok_1_333 : ¬ (rowOK 1 ![3, 3, 3] ∧ hz ![3, 3, 3]) := by decide

lemma ok_2_000 : ¬ (rowOK 2 ![0, 0, 0] ∧ hz ![0, 0, 0]) := by decide

lemma ok_2_001 : ¬ (rowOK 2 ![0, 0, 1] ∧ hz ![0, 0, 1]) := by decide

lemma ok_2_002 : ¬ (rowOK 2 ![0, 0, 2] ∧ hz ![0, 0, 2]) := by decide

lemma ok_2_003 : ¬ (rowOK 2 ![0, 0, 3] ∧ hz ![0, 0, 3]) := by decide

lemma ok_2_010 : rowOK 2 ![0, 1, 0] ∧ hz ![0, 1, 0] := by decide

lemma nN_2_010 : newN 2 ![0, 1, 0] = 2 := by decide

lemma ok_2_011 : ¬ (rowOK 2 ![0, 1, 1] ∧ hz ![0, 1, 1]) := by decide

lemma ok_2_012 : rowOK 2 ![0, 1, 2] ∧ hz ![0, 1, 2] := by decide

lemma nN_2_012 : newN 2 ![0, 1, 2] = 3 := by decide

lemma ok_2_013 : ¬ (rowOK 2 ![0, 1, 3] ∧ hz ![0, 1, 3]) := by decide

lemma ok_2_020 : rowOK 2 ![0, 2, 0] ∧ hz ![0, 2, 0] := by decide

lemma nN_2_020 : newN 2 ![0, 2, 0] = 3 := by decide

lemma ok_2_021 : rowOK 2 ![0, 2, 1] ∧ hz ![0, 2, 1] := by decide

lemma nN_2_021 : newN 2 ![0, 2, 1] = 3 := by decide

lemma ok_2_022 : ¬ (rowOK 2 ![0, 2, 2] ∧ hz ![0, 2, 2]) := by decide

lemma ok_2_023 : rowOK 2 ![0, 2, 3] ∧ hz ![0, 2, 3] := by decide

lemma nN_2_023 : newN 2 ![0, 2, 3] = 4 := by decide

lemma ok_2_030 : ¬ (rowOK 2 ![0, 3, 0] ∧ hz ![0, 3, 0]) := by decide

lemma ok_2_031 : ¬ (rowOK 2 ![0, 3, 1] ∧ hz ![0, 3, 1]) := by decide

lemma ok_2_032 : ¬ (rowOK 2 ![0, 3, 2] ∧ hz ![0, 3, 2]) := by decide

lemma ok_2_033 : ¬ (rowOK 2 ![0, 3, 3] ∧ hz ![0, 3, 3]) := by decide

lemma ok_2_100 : ¬ (rowOK 2 ![1, 0, 0] ∧ hz ![1, 0, 0]) := by decide

lemma ok_2_101 : rowOK 2 ![1, 0, 1] ∧ hz ![1, 0, 1] := by decide

lemma nN_2_101 : newN 2 ![1, 0, 1] = 2 := by decide

lemma ok_2_102 : rowOK 2 ![1, 0, 2] ∧ hz ![1, 0, 2] := by decide

lemma nN_2_102 : newN 2 ![1, 0, 2] = 3 := by decide

lemma ok_2_103 : ¬ (rowOK 2 ![1, 0, 3] ∧ hz ![1, 0, 3]) := by decide

lemma ok_2_110 : ¬ (rowOK 2 ![1, 1, 0] ∧ hz ![1, 1, 0]) := by decide

lemma ok_2_111 : ¬ (rowOK 2 ![1, 1, 1] ∧ hz ![1, 1, 1]) := by decide

lemma ok_2_112 : ¬ (rowOK 2 ![1, 1, 2] ∧ hz ![1, 1, 2]) := by decide

lemma ok_2_113 : ¬ (rowOK 2 ![1, 1, 3] ∧ hz ![1, 1, 3]) := by decide

lemma ok_2_120 : rowOK 2 ![1, 2, 0] ∧ hz ![1, 2, 0] := by decide

lemma nN_2_120 : newN 2 ![1, 2, 0] = 3 := by decide

lemma ok_2_121 : rowOK 2 ![1, 2, 1] ∧ hz ![1, 2, 1] := by decide

lemma nN_2_121 : newN 2 ![1, 2, 1] = 3 := by decide

lemma ok_2_122 : ¬ (rowOK 2 ![1, 2, 2] ∧ hz ![1, 2, 2]) := by decide

lemma ok_2_123 : rowOK 2 ![1, 2, 3] ∧ hz ![1, 2, 3] := by decide

lemma nN_2_123 : newN 2 ![1, 2, 3] = 4 := by decide

lemma ok_2_130 : ¬ (rowOK 2 ![1, 3, 0] ∧ hz ![1, 3, 0]) := by decide

lemma ok_2_131 : ¬ (rowOK 2 ![1, 3, 1] ∧ hz ![1, 3, 1]) := by decide

lemma ok_2_132 : ¬ (rowOK 2 ![1, 3, 2] ∧ hz ![1, 3, 2]) := by decide

lemma ok_2_133 : ¬ (rowOK 2 ![1, 3, 3] ∧ hz ![1, 3, 3]) := by decide

lemma ok_2_200 : ¬ (rowOK 2 ![2, 0, 0] ∧ hz ![2, 0, 0]) := by decide

lemma ok_2_201 : rowOK 2 ![2, 0, 1] ∧ hz ![2, 0, 1] := by decide

lemma nN_2_201 : newN 2 ![2, 0, 1] = 3 := by decide

lemma ok_2_202 : rowOK 2 ![2, 0, 2] ∧ hz ![2, 0, 2] := by decide

lemma nN_2_202 : newN 2 ![2, 0, 2] = 3 := by decide

lemma ok_2_203 : rowOK 2 ![2, 0, 3] ∧ hz ![2, 0, 3] := by decide

lemma nN_2_203 : newN 2 ![2, 0, 3] = 4 := by decide

lemma ok_2_210 : rowOK 2 ![2, 1, 0] ∧ hz ![2, 1, 0] := by decide

lemma nN_2_210 : newN 2 ![2, 1, 0] = 3 := by decide

lemma ok_2_211 : ¬ (rowOK 2 ![2, 1, 1] ∧ hz ![2, 1, 1]) := by decide

lemma ok_2_212 : rowOK 2 ![2, 1, 2] ∧ hz ![2, 1, 2] := by decide

lemma nN_2_212 : newN 2 ![2, 1, 2] = 3 := by decide

lemma ok_2_213 : rowOK 2 ![2, 1, 3] ∧ hz ![2, 1, 3] := by decide

lemma nN_2_213 : newN 2 ![2, 1, 3] = 4 := by decide

lemma ok_2_220 : ¬ (rowOK 2 ![2, 2, 0] ∧ hz ![2, 2, 0]) := by decide

lemma ok_2_221 : ¬ (rowOK 2 ![2, 2, 1] ∧ hz ![2, 2, 1]) := by decide

lemma ok_2_222 : ¬ (rowOK 2 ![2, 2, 2] ∧ hz ![2, 2, 2]) := by decide

lemma ok_2_223 : ¬ (rowOK 2 ![2, 2, 3] ∧ hz ![2, 2, 3]) := by decide

lemma ok_2_230 : rowOK 2 ![2, 3, 0] ∧ hz ![2, 3, 0] := by decide

lemma nN_2_230 : newN 2 ![2, 3, 0] = 4 := by decide

lemma ok_2_231 : rowOK 2 ![2, 3, 1] ∧ hz ![2, 3, 1] := by decide

lemma nN_2_231 : newN 2 ![2, 3, 1] = 4 := by decide

lemma ok_2_232 : rowOK 2 ![2, 3, 2] ∧ hz ![2, 3, 2] := by decide

lemma nN_2_232 : newN 2 ![2, 3, 2] = 4 := by decide

lemma ok_2_233 : ¬ (rowOK 2 ![2, 3, 3] ∧ hz ![2, 3, 3]) := by decide

lemma ok_2_300 : ¬ (rowOK 2 ![3, 0, 0] ∧ hz ![3, 0, 0]) := by decide

lemma ok_2_301 : ¬ (rowOK 2 ![3, 0, 1] ∧ hz ![3, 0, 1]) := by decide

lemma ok_2_302 : ¬ (rowOK 2 ![3, 0, 2] ∧ hz ![3, 0, 2]) := by decide

lemma ok_2_303 : ¬ (rowOK 2 ![3, 0, 3] ∧ hz ![3, 0, 3]) := by decide

lemma ok_2_310 : ¬ (rowOK 2 ![3, 1, 0] ∧ hz ![3, 1, 0]) := by decide

lemma ok_2_311 : ¬ (rowOK 2 ![3, 1, 1] ∧ hz ![3, 1, 1]) := by decide

lemma ok_2_312 : ¬ (rowOK 2 ![3, 1, 2] ∧ hz ![3, 1, 2]) := by decide

lemma ok_2_313 : ¬ (rowOK 2 ![3, 1, 3] ∧ hz ![3, 1, 3]) := by decide

lemma ok_2_320 : ¬ (rowOK 2 ![3, 2, 0] ∧ hz ![3, 2, 0]) := by decide

lemma ok_2_321 : ¬ (rowOK 2 ![3, 2, 1] ∧ hz ![3, 2, 1]) := by decide

lemma ok_2_322 : ¬ (rowOK 2 ![3, 2, 2] ∧ hz ![3, 2, 2]) := by decide

lemma ok_2_323 : ¬ (rowOK 2 ![3, 2, 3] ∧ hz ![3, 2, 3]) := by decide

lemma ok_2_330 : ¬ (rowOK 2 ![3, 3, 0] ∧ hz ![3, 3, 0]) := by decide

lemma ok_2_331 : ¬ (rowOK 2 ![3, 3, 1] ∧ hz ![3, 3, 1]) := by decide

lemma ok_2_332 : ¬ (rowOK 2 ![3, 3, 2] ∧ hz ![3, 3, 2]) := by decide

lemma ok_2_333 : ¬ (rowOK 2 ![3, 3, 3] ∧ hz ![3, 3, 3]) := by decide

lemma ok_3_000 : ¬ (rowOK 3 ![0, 0, 0] ∧ hz ![0, 0, 0]) := by decide

lemma ok_3_001 : ¬ (rowOK 3 ![0, 0, 1] ∧ hz ![0, 0, 1]) := by decide

lemma ok_3_002 : ¬ (rowOK 3 ![0, 0, 2] ∧ hz ![0, 0, 2]) := by decide

lemma ok_3_003 : ¬ (rowOK 3 ![0, 0, 3] ∧ hz ![0, 0, 3]) := by decide

lemma ok_3_010 : rowOK 3 ![0, 1, 0] ∧ hz ![0, 1, 0] := by decide

lemma nN_3_010 : newN 3 ![0, 1, 0] = 3 := by decide

lemma ok_3_011 : ¬ (rowOK 3 ![0, 1, 1] ∧ hz ![0, 1, 1]) := by decide

lemma ok_3_012 : rowOK 3 ![0, 1, 2] ∧ hz ![0, 1, 2] := by decide

lemma nN_3_012 : newN 3 ![0, 1, 2] = 3 := by decide

lemma ok_3_013 : rowOK 3 ![0, 1, 3] ∧ hz ![0, 1, 3] := by decide

lemma nN_3_013 : newN 3 ![0, 1, 3] = 4 := by decide

lemma ok_3_020 : rowOK 3 ![0, 2, 0] ∧ hz ![0, 2, 0] := by decide

lemma nN_3_020 : newN 3 ![0, 2, 0] = 3 := by decide

lemma ok_3_021 : rowOK 3 ![0, 2, 1] ∧ hz ![0, 2, 1] := by decide

lemma nN_3_021 : newN 3 ![0, 2, 1] = 3 := by decide

lemma ok_3_022 : ¬ (rowOK 3 ![0, 2, 2] ∧ hz ![0, 2, 2]) := by decide

lemma ok_3_023 : rowOK 3 ![0, 2, 3] ∧ hz ![0, 2, 3] := by decide

lemma nN_3_023 : newN 3 ![0, 2, 3] = 4 := by decide

lemma ok_3_030 : rowOK 3 ![0, 3, 0] ∧ hz ![0, 3, 0] := by decide

lemma nN_3_030 : newN 3 ![0, 3, 0] = 4 := by decide

lemma ok_3_031 : rowOK 3 ![0, 3, 1] ∧ hz ![0, 3, 1] := by decide

lemma nN_3_031 : newN 3 ![0, 3, 1] = 4 := by decide

lemma ok_3_032 : rowOK 3 ![0, 3, 2] ∧ hz ![0, 3, 2] := by decide

lemma nN_3_032 : newN 3 ![0, 3, 2] = 4 := by decide

lemma ok_3_033 : ¬ (rowOK 3 ![0, 3, 3] ∧ hz ![0, 3, 3]) := by decide

lemma ok_3_100 : ¬ (rowOK 3 ![1, 0, 0] ∧ hz ![1, 0, 0]) := by decide

lemma ok_3_101 : rowOK 3 ![1, 0, 1] ∧ hz ![1, 0, 1] := by decide

lemma nN_3_101 : newN 3 ![1, 0, 1] = 3 := by decide

lemma ok_3_102 : rowOK 3 ![1, 0, 2] ∧ hz ![1, 0, 2] := by decide

lemma nN_3_102 : newN 3 ![1, 0, 2] = 3 := by decide

lemma ok_3_103 : rowOK 3 ![1, 0, 3] ∧ hz ![1, 0, 3] := by decide

lemma nN_3_103 : newN 3 ![1, 0, 3] = 4 := by decide

lemma ok_3_110 : ¬ (rowOK 3 ![1, 1, 0] ∧ hz ![1, 1, 0]) := by decide

lemma ok_3_111 : ¬ (rowOK 3 ![1, 1, 1] ∧ hz ![1, 1, 1]) := by decide

lemma ok_3_112 : ¬ (rowOK 3 ![1, 1, 2] ∧ hz ![1, 1, 2]) := by decide

lemma ok_3_113 : ¬ (rowOK 3 ![1, 1, 3] ∧ hz ![1, 1, 3]) := by decide

lemma ok_3_120 : rowOK 3 ![1, 2, 0] ∧ hz ![1, 2, 0] := by decide

lemma nN_3_120 : newN 3 ![1, 2, 0] = 3 := by decide

lemma ok_3_121 : rowOK 3 ![1, 2, 1] ∧ hz ![1, 2, 1] := by decide

lemma nN_3_121 : newN 3 ![1, 2, 1] = 3 := by decide

lemma ok_3_122 : ¬ (rowOK 3 ![1, 2, 2] ∧ hz ![1, 2, 2]) := by decide

lemma ok_3_123 : rowOK 3 ![1, 2, 3] ∧ hz ![1, 2, 3] := by decide

lemma nN_3_123 : newN 3 ![1, 2, 3] = 4 := by decide

lemma ok_3_130 : rowOK 3 ![1, 3, 0] ∧ hz ![1, 3, 0] := by decide

lemma nN_3_130 : newN 3 ![1, 3, 0] = 4 := by decide

lemma ok_3_131 : rowOK 3 ![1, 3, 1] ∧ hz ![1, 3, 1] := by decide

lemma nN_3_131 : newN 3 ![1, 3, 1] = 4 := by decide

lemma ok_3_132 : rowOK 3 ![1, 3, 2] ∧ hz ![1, 3, 2] := by decide

lemma nN_3_132 : newN 3 ![1, 3, 2] = 4 := by decide

lemma ok_3_133 : ¬ (rowOK 3 ![1, 3, 3] ∧ hz ![1, 3, 3]) := by decide

lemma ok_3_200 : ¬ (rowOK 3 ![2, 0, 0] ∧ hz ![2, 0, 0]) := by decide

lemma ok_3_201 : rowOK 3 ![2, 0, 1] ∧ hz ![2, 0, 1] := by decide

lemma nN_3_201 : newN 3 ![2, 0, 1] = 3 := by decide

lemma ok_3_202 : rowOK 3 ![2, 0, 2] ∧ hz ![2, 0, 2] := by decide

lemma nN_3_202 : newN 3 ![2, 0, 2] = 3 := by decide

lemma ok_3_203 : rowOK 3 ![2, 0, 3] ∧ hz ![2, 0, 3] := by decide

lemma nN_3_203 : newN 3 ![2, 0, 3] = 4 := by decide

lemma ok_3_210 : rowOK 3 ![2, 1, 0] ∧ hz ![2, 1, 0] := by decide

lemma nN_3_210 : newN 3 ![2, 1, 0] = 3 := by decide

lemma ok_3_211 : ¬ (rowOK 3 ![2, 1, 1] ∧ hz ![2, 1, 1]) := by decide

lemma ok_3_212 : rowOK 3 ![2, 1, 2] ∧ hz ![2, 1, 2] := by decide

lemma nN_3_212 : newN 3 ![2, 1, 2] = 3 := by decide

lemma ok_3_213 : rowOK 3 ![2, 1, 3] ∧ hz ![2, 1, 3] := by decide

lemma nN_3_213 : newN 3 ![2, 1, 3] = 4 := by decide

lemma ok_3_220 : ¬ (rowOK 3 ![2, 2, 0] ∧ hz ![2, 2, 0]) := by decide

lemma ok_3_221 : ¬ (rowOK 3 ![2, 2, 1] ∧ hz ![2, 2, 1]) := by decide

lemma ok_3_222 : ¬ (rowOK 3 ![2, 2, 2] ∧ hz ![2, 2, 2]) := by decide

lemma ok_3_223 : ¬ (rowOK 3 ![2, 2, 3] ∧ hz ![2, 2, 3]) := by decide

lemma ok_3_230 : rowOK 3 ![2, 3, 0] ∧ hz ![2, 3, 0] := by decide

lemma nN_3_230 : newN 3 ![2, 3, 0] = 4 := by decide

lemma ok_3_231 : rowOK 3 ![2, 3, 1] ∧ hz ![2, 3, 1] := by decide

lemma nN_3_231 : newN 3 ![2, 3, 1] = 4 := by decide

lemma ok_3_232 : rowOK 3 ![2, 3, 2] ∧ hz ![2, 3, 2] := by decide

lemma nN_3_232 : newN 3 ![2, 3, 2] = 4 := by decide

lemma ok_3_233 : ¬ (rowOK 3 ![2, 3, 3] ∧ hz ![2, 3, 3]) := by decide

lemma ok_3_300 : ¬ (rowOK 3 ![3, 0, 0] ∧ hz ![3, 0, 0]) := by decide

lemma ok_3_301 : rowOK 3 ![3, 0, 1] ∧ hz ![3, 0, 1] := by decide

lemma nN_3_301 : newN 3 ![3, 0, 1] = 4 := by decide

lemma ok_3_302 : rowOK 3 ![3, 0, 2] ∧ hz ![3, 0, 2] := by decide

lemma nN_3_302 : newN 3 ![3, 0, 2] = 4 := by decide

lemma ok_3_303 : rowOK 3 ![3, 0, 3] ∧ hz ![3, 0, 3] := by decide

lemma nN_3_303 : newN 3 ![3, 0, 3] = 4 := by decide

lemma ok_3_310 : rowOK 3 ![3, 1, 0] ∧ hz ![3, 1, 0] := by decide

lemma nN_3_310 : newN 3 ![3, 1, 0] = 4 := by decide

lemma ok_3_311 : ¬ (rowOK 3 ![3, 1, 1] ∧ hz ![3, 1, 1]) := by decide

lemma ok_3_312 : rowOK 3 ![3, 1, 2] ∧ hz ![3, 1, 2] := by decide

lemma nN_3_312 : newN 3 ![3, 1, 2] = 4 := by decide

lemma ok_3_313 : rowOK 3 ![3, 1, 3] ∧ hz ![3, 1, 3] := by decide

lemma nN_3_313 : newN 3 ![3, 1, 3] = 4 := by decide

lemma ok_3_320 : rowOK 3 ![3, 2, 0] ∧ hz ![3, 2, 0] := by decide

lemma nN_3_320 : newN 3 ![3, 2, 0] = 4 := by decide

lemma ok_3_321 : rowOK 3 ![3, 2, 1] ∧ hz ![3, 2, 1] := by decide

lemma nN_3_321 : newN 3 ![3, 2, 1] = 4 := by decide

lemma ok_3_322 : ¬ (rowOK 3 ![3, 2, 2] ∧ hz ![3, 2, 2]) := by decide

lemma ok_3_323 : rowOK 3 ![3, 2, 3] ∧ hz ![3, 2, 3] := by decide

lemma nN_3_323 : newN 3 ![3, 2, 3] = 4 := by decide

lemma ok_3_330 : ¬ (rowOK 3 ![3, 3, 0] ∧ hz ![3, 3, 0]) := by decide

lemma ok_3_331 : ¬ (rowOK 3 ![3, 3, 1] ∧ hz ![3, 3, 1]) := by decide

lemma ok_3_332 : ¬ (rowOK 3 ![3, 3, 2] ∧ hz ![3, 3, 2]) := by decide

lemma ok_3_333 : ¬ (rowOK 3 ![3, 3, 3] ∧ hz ![3, 3, 3]) := by decide

lemma ok_4_000 : ¬ (rowOK 4 ![0, 0, 0] ∧ hz ![0, 0, 0]) := by decide

lemma ok_4_001 : ¬ (rowOK 4 ![0, 0, 1] ∧ hz ![0, 0, 1]) := by decide

lemma ok_4_002 : ¬ (rowOK 4 ![0, 0, 2] ∧ hz ![0, 0, 2]) := by decide

lemma ok_4_003 : ¬ (rowOK 4 ![0, 0, 3] ∧ hz ![0, 0, 3]) := by decide

lemma ok_4_010 : rowOK 4 ![0, 1, 0] ∧ hz ![0, 1, 0] := by decide

lemma nN_4_010 : newN 4 ![0, 1, 0] = 4 := by decide

lemma ok_4_011 : ¬ (rowOK 4 ![0, 1, 1] ∧ hz ![0, 1, 1]) := by decide

lemma ok_4_012 : rowOK 4 ![0, 1, 2] ∧ hz ![0, 1, 2] := by decide

lemma nN_4_012 : newN 4 ![0, 1, 2] = 4 := by decide

lemma ok_4_013 : rowOK 4 ![0, 1, 3] ∧ hz ![0, 1, 3] := by decide

lemma nN_4_013 : newN 4 ![0, 1, 3] = 4 := by decide

lemma ok_4_020 : rowOK 4 ![0, 2, 0] ∧ hz ![0, 2, 0] := by decide

lemma nN_4_020 : newN 4 ![0, 2, 0] = 4 := by decide

lemma ok_4_021 : rowOK 4 ![0, 2, 1] ∧ hz ![0, 2, 1] := by decide

lemma nN_4_021 : newN 4 ![0, 2, 1] = 4 := by decide

lemma ok_4_022 : ¬ (rowOK 4 ![0, 2, 2] ∧ hz ![0, 2, 2]) := by decide

lemma ok_4_023 : rowOK 4 ![0, 2, 3] ∧ hz ![0, 2, 3] := by decide

lemma nN_4_023 : newN 4 ![0, 2, 3] = 4 := by decide

lemma ok_4_030 : rowOK 4 ![0, 3, 0] ∧ hz ![0, 3, 0] := by decide

lemma nN_4_030 : newN 4 ![0, 3, 0] = 4 := by decide

lemma ok_4_031 : rowOK 4 ![0, 3, 1] ∧ hz ![0, 3, 1] := by decide

lemma nN_4_031 : newN 4 ![0, 3, 1] = 4 := by decide

lemma ok_4_032 : rowOK 4 ![0, 3, 2] ∧ hz ![0, 3, 2] := by decide

lemma nN_4_032 : newN 4 ![0, 3, 2] = 4 := by decide

lemma ok_4_033 : ¬ (rowOK 4 ![0, 3, 3] ∧ hz ![0, 3, 3]) := by decide

lemma ok_4_100 : ¬ (rowOK 4 ![1, 0, 0] ∧ hz ![1, 0, 0]) := by decide

lemma ok_4_101 : rowOK 4 ![1, 0, 1] ∧ hz ![1, 0, 1] := by decide

lemma nN_4_101 : newN 4 ![1, 0, 1] = 4 := by decide

lemma ok_4_102 : rowOK 4 ![1, 0, 2] ∧ hz ![1, 0, 2] := by decide

lemma nN_4_102 : newN 4 ![1, 0, 2] = 4 := by decide

lemma ok_4_103 : rowOK 4 ![1, 0, 3] ∧ hz ![1, 0, 3] := by decide

lemma nN_4_103 : newN 4 ![1, 0, 3] = 4 := by decide

lemma ok_4_110 : ¬ (rowOK 4 ![1, 1, 0] ∧ hz ![1, 1, 0]) := by decide

lemma ok_4_111 : ¬ (rowOK 4 ![1, 1, 1] ∧ hz ![1, 1, 1]) := by decide

lemma ok_4_112 : ¬ (rowOK 4 ![1, 1, 2] ∧ hz ![1, 1, 2]) := by decide

lemma ok_4_113 : ¬ (rowOK 4 ![1, 1, 3] ∧ hz ![1, 1, 3]) := by decide

lemma ok_4_120 : rowOK 4 ![1, 2, 0] ∧ hz ![1, 2, 0] := by decide

lemma nN_4_120 : newN 4 ![1, 2, 0] = 4 := by decide

lemma ok_4_121 : rowOK 4 ![1, 2, 1] ∧ hz ![1, 2, 1] := by decide

lemma nN_4_121 : newN 4 ![1, 2, 1] = 4 := by decide

lemma ok_4_122 : ¬ (rowOK 4 ![1, 2, 2] ∧ hz ![1, 2, 2]) := by decide

lemma ok_4_123 : rowOK 4 ![1, 2, 3] ∧ hz ![1, 2, 3] := by decide

lemma nN_4_123 : newN 4 ![1, 2, 3] = 4 := by decide

lemma ok_4_130 : rowOK 4 ![1, 3, 0] ∧ hz ![1, 3, 0] := by decide

lemma nN_4_130 : newN 4 ![1, 3, 0] = 4 := by decide

lemma ok_4_131 : rowOK 4 ![1, 3, 1] ∧ hz ![1, 3, 1] := by decide

lemma nN_4_131 : newN 4 ![1, 3, 1] = 4 := by decide

lemma ok_4_132 : rowOK 4 ![1, 3, 2] ∧ hz ![1, 3, 2] := by decide

lemma nN_4_132 : newN 4 ![1, 3, 2] = 4 := by decide

lemma ok_4_133 : ¬ (rowOK 4 ![1, 3, 3] ∧ hz ![1, 3, 3]) := by decide

lemma ok_4_200 : ¬ (rowOK 4 ![2, 0, 0] ∧ hz ![2, 0, 0]) := by decide

lemma ok_4_201 : rowOK 4 ![2, 0, 1] ∧ hz ![2, 0, 1] := by decide

lemma nN_4_201 : newN 4 ![2, 0, 1] = 4 := by decide

lemma ok_4_202 : rowOK 4 ![2, 0, 2] ∧ hz ![2, 0, 2] := by decide

lemma nN_4_202 : newN 4 ![2, 0, 2] = 4 := by decide

lemma ok_4_203 : rowOK 4 ![2, 0, 3] ∧ hz ![2, 0, 3] := by decide

lemma nN_4_203 : newN 4 ![2, 0, 3] = 4 := by decide

lemma ok_4_210 : rowOK 4 ![2, 1, 0] ∧ hz ![2, 1, 0] := by decide

lemma nN_4_210 : newN 4 ![2, 1, 0] = 4 := by decide

lemma ok_4_211 : ¬ (rowOK 4 ![2, 1, 1] ∧ hz ![2, 1, 1]) := by decide

lemma ok_4_212 : rowOK 4 ![2, 1, 2] ∧ hz ![2, 1, 2] := by decide

lemma nN_4_212 : newN 4 ![2, 1, 2] = 4 := by decide

lemma ok_4_213 : rowOK 4 ![2, 1, 3] ∧ hz ![2, 1, 3] := by decide

lemma nN_4_213 : newN 4 ![2, 1, 3] = 4 := by decide

lemma ok_4_220 : ¬ (rowOK 4 ![2, 2, 0] ∧ hz ![2, 2, 0]) := by decide

lemma ok_4_221 : ¬ (rowOK 4 ![2, 2, 1] ∧ hz ![2, 2, 1]) := by decide

lemma ok_4_222 : ¬ (rowOK 4 ![2, 2, 2] ∧ hz ![2, 2, 2]) := by decide

lemma ok_4_223 : ¬ (rowOK 4 ![2, 2, 3] ∧ hz ![2, 2, 3]) := by decide

lemma ok_4_230 : rowOK 4 ![2, 3, 0] ∧ hz ![2, 3, 0] := by decide

lemma nN_4_230 : newN 4 ![2, 3, 0] = 4 := by decide

lemma ok_4_231 : rowOK 4 ![2, 3, 1] ∧ hz ![2, 3, 1] := by decide

lemma nN_4_231 : newN 4 ![2, 3, 1] = 4 := by decide

lemma ok_4_232 : rowOK 4 ![2, 3, 2] ∧ hz ![2, 3, 2] := by decide

lemma nN_4_232 : newN 4 ![2, 3, 2] = 4 := by decide

lemma ok_4_233 : ¬ (rowOK 4 ![2, 3, 3] ∧ hz ![2, 3, 3]) := by decide

lemma ok_4_300 : ¬ (rowOK 4 ![3, 0, 0] ∧ hz ![3, 0, 0]) := by decide

lemma ok_4_301 : rowOK 4 ![3, 0, 1] ∧ hz ![3, 0, 1] := by decide

lemma nN_4_301 : newN 4 ![3, 0, 1] = 4 := by decide

lemma ok_4_302 : rowOK 4 ![3, 0, 2] ∧ hz ![3, 0, 2] := by decide

lemma nN_4_302 : newN 4 ![3, 0, 2] = 4 := by decide

lemma ok_4_303 : rowOK 4 ![3, 0, 3] ∧ hz ![3, 0, 3] := by decide

lemma nN_4_303 : newN 4 ![3, 0, 3] = 4 := by decide

lemma ok_4_310 : rowOK 4 ![3, 1, 0] ∧ hz ![3, 1, 0] := by decide

lemma nN_4_310 : newN 4 ![3, 1, 0] = 4 := by decide

lemma ok_4_311 : ¬ (rowOK 4 ![3, 1, 1] ∧ hz ![3, 1, 1]) := by decide

lemma ok_4_312 : rowOK 4 ![3, 1, 2] ∧ hz ![3, 1, 2] := by decide

lemma nN_4_312 : newN 4 ![3, 1, 2] = 4 := by decide

lemma ok_4_313 : rowOK 4 ![3, 1, 3] ∧ hz ![3, 1, 3] := by decide

lemma nN_4_313 : newN 4 ![3, 1, 3] = 4 := by decide

lemma ok_4_320 : rowOK 4 ![3, 2, 0] ∧ hz ![3, 2, 0] := by decide

lemma nN_4_320 : newN 4 ![3, 2, 0] = 4 := by decide

lemma ok_4_321 : rowOK 4 ![3, 2, 1] ∧ hz ![3, 2, 1] := by decide

lemma nN_4_321 : newN 4 ![3, 2, 1] = 4 := by decide

lemma ok_4_322 : ¬ (rowOK 4 ![3, 2, 2] ∧ hz ![3, 2, 2]) := by decide

lemma ok_4_323 : rowOK 4 ![3, 2, 3] ∧ hz ![3, 2, 3] := by decide

lemma nN_4_323 : newN 4 ![3, 2, 3] = 4 := by decide

lemma ok_4_330 : ¬ (rowOK 4 ![3, 3, 0] ∧ hz ![3, 3, 0]) := by decide

lemma ok_4_331 : ¬ (rowOK 4 ![3, 3, 1] ∧ hz ![3, 3, 1]) := by decide

lemma ok_4_332 : ¬ (rowOK 4 ![3, 3, 2] ∧ hz ![3, 3, 2]) := by decide

lemma ok_4_333 : ¬ (rowOK 4 ![3, 3, 3] ∧ hz ![3, 3, 3]) := by decide

lemma aj_010_000 : ¬ adj ![0, 1, 0] ![0, 0, 0] := by decide

lemma aj_010_001 : ¬ adj ![0, 1, 0] ![0, 0, 1] := by decide

lemma aj_010_002 : ¬ adj ![0, 1, 0] ![0, 0, 2] := by decide

lemma aj_010_003 : ¬ adj ![0, 1, 0] ![0, 0, 3] := by decide

lemma aj_010_010 : ¬ adj ![0, 1, 0] ![0, 1, 0] := by decide

lemma aj_010_011 : ¬ adj ![0, 1, 0] ![0, 1, 1] := by decide

lemma aj_010_012 : ¬ adj ![0, 1, 0] ![0, 1, 2] := by decide

lemma aj_010_013 : ¬ adj ![0, 1, 0] ![0, 1, 3] := by decide

lemma aj_010_020 : ¬ adj ![0, 1, 0] ![0, 2, 0] := by decide

lemma aj_010_021 : ¬ adj ![0, 1, 0] ![0, 2, 1] := by decide

lemma aj_010_022 : ¬ adj ![0, 1, 0] ![0, 2, 2] := by decide

lemma aj_010_023 : ¬ adj ![0, 1, 0] ![0, 2, 3] := by decide

lemma aj_010_030 : ¬ adj ![0, 1, 0] ![0, 3, 0] := by decide

lemma aj_010_031 : ¬ adj ![0, 1, 0] ![0, 3, 1] := by decide

lemma aj_010_032 : ¬ adj ![0, 1, 0] ![0, 3, 2] := by decide

lemma aj_010_033 : ¬ adj ![0, 1, 0] ![0, 3, 3] := by decide

lemma aj_010_100 : ¬ adj ![0, 1, 0] ![1, 0, 0] := by decide

lemma aj_010_101 : ¬ adj ![0, 1, 0] ![1, 0, 1] := by decide

lemma aj_010_102 : ¬ adj ![0, 1, 0] ![1, 0, 2] := by decide

lemma aj_010_103 : ¬ adj ![0, 1, 0] ![1, 0, 3] := by decide

lemma aj_010_110 : ¬ adj ![0, 1, 0] ![1, 1, 0] := by decide

lemma aj_010_111 : ¬ adj ![0, 1, 0] ![1, 1, 1] := by decide

lemma aj_010_112 : ¬ adj ![0, 1, 0] ![1, 1, 2] := by decide

lemma aj_010_113 : ¬ adj ![0, 1, 0] ![1, 1, 3] := by decide

lemma aj_010_120 : ¬ adj ![0, 1, 0] ![1, 2, 0] := by decide

lemma aj_010_121 : ¬ adj ![0, 1, 0] ![1, 2, 1] := by decide

lemma aj_010_122 : ¬ adj ![0, 1, 0] ![1, 2, 2] := by decide

lemma aj_010_123 : ¬ adj ![0, 1, 0] ![1, 2, 3] := by decide

lemma aj_010_130 : ¬ adj ![0, 1, 0] ![1, 3, 0] := by decide

lemma aj_010_131 : ¬ adj ![0, 1, 0] ![1, 3, 1] := by decide

lemma aj_010_132 : ¬ adj ![0, 1, 0] ![1, 3, 2] := by decide

lemma aj_010_133 : ¬ adj ![0, 1, 0] ![1, 3, 3] := by decide

lemma aj_010_200 : ¬ adj ![0, 1, 0] ![2, 0, 0] := by decide

lemma aj_010_201 : ¬ adj ![0, 1, 0] ![2, 0, 1] := by decide

lemma aj_010_202 : ¬ adj ![0, 1, 0] ![2, 0, 2] := by decide

lemma aj_010_203 : ¬ adj ![0, 1, 0] ![2, 0, 3] := by decide

lemma aj_010_210 : ¬ adj ![0, 1, 0] ![2, 1, 0] := by decide

lemma aj_010_211 : ¬ adj ![0, 1, 0] ![2, 1, 1] := by decide

lemma aj_010_212 : ¬ adj ![0, 1, 0] ![2, 1, 2] := by decide

lemma aj_010_213 : ¬ adj ![0, 1, 0] ![2, 1, 3] := by decide

lemma aj_010_220 : ¬ adj ![0, 1, 0] ![2, 2, 0] := by decide

lemma aj_010_221 : adj ![0, 1, 0] ![2, 2, 1] := by decide

lemma aj_010_222 : adj ![0, 1, 0] ![2, 2, 2] := by decide

lemma aj_010_223 : adj ![0, 1, 0] ![2, 2, 3] := by decide

lemma aj_010_230 : ¬ adj ![0, 1, 0] ![2, 3, 0] := by decide

lemma aj_010_231 : adj ![0, 1, 0] ![2, 3, 1] := by decide

lemma aj_010_232 : adj ![0, 1, 0] ![2, 3, 2] := by decide

lemma aj_010_233 : adj ![0, 1, 0] ![2, 3, 3] := by decide

lemma aj_010_300 : ¬ adj ![0, 1, 0] ![3, 0, 0] := by decide

lemma aj_010_301 : ¬ adj ![0, 1, 0] ![3, 0, 1] := by decide

lemma aj_010_302 : ¬ adj ![0, 1, 0] ![3, 0, 2] := by decide

lemma aj_010_303 : ¬ adj ![0, 1, 0] ![3, 0, 3] := by decide

lemma aj_010_310 : ¬ adj ![0, 1, 0] ![3, 1, 0] := by decide

lemma aj_010_311 : ¬ adj ![0, 1, 0] ![3, 1, 1] := by decide

lemma aj_010_312 : ¬ adj ![0, 1, 0] ![3, 1, 2] := by decide

lemma aj_010_313 : ¬ adj ![0, 1, 0] ![3, 1, 3] := by decide

lemma aj_010_320 : ¬ adj ![0, 1, 0] ![3, 2, 0] := by decide

lemma aj_010_321 : adj ![0, 1, 0] ![3, 2, 1] := by decide

lemma aj_010_322 : adj ![0, 1, 0] ![3, 2, 2] := by decide

lemma aj_010_323 : adj ![0, 1, 0] ![3, 2, 3] := by decide

lemma aj_010_330 : ¬ adj ![0, 1, 0] ![3, 3, 0] := by decide

lemma aj_010_331 : adj ![0, 1, 0] ![3, 3, 1] := by decide

lemma aj_010_332 : adj ![0, 1, 0] ![3, 3, 2] := by decide

lemma aj_010_333 : adj ![0, 1, 0] ![3, 3, 3] := by decide

lemma aj_012_000 : ¬ adj ![0, 1, 2] ![0, 0, 0] := by decide

lemma aj_012_001 : ¬ adj ![0, 1, 2] ![0, 0, 1] := by decide

lemma aj_012_002 : ¬ adj ![0, 1, 2] ![0, 0, 2] := by decide

lemma aj_012_003 : ¬ adj ![0, 1, 2] ![0, 0, 3] := by decide

lemma aj_012_010 : ¬ adj ![0, 1, 2] ![0, 1, 0] := by decide

lemma aj_012_011 : ¬ adj ![0, 1, 2] ![0, 1, 1] := by decide

lemma aj_012_012 : ¬ adj ![0, 1, 2] ![0, 1, 2] := by decide

lemma aj_012_013 : ¬ adj ![0, 1, 2] ![0, 1, 3] := by decide

lemma aj_012_020 : ¬ adj ![0, 1, 2] ![0, 2, 0] := by decide

lemma aj_012_021 : ¬ adj ![0, 1, 2] ![0, 2, 1] := by decide

lemma aj_012_022 : ¬ adj ![0, 1, 2] ![0, 2, 2] := by decide

lemma aj_012_023 : ¬ adj ![0, 1, 2] ![0, 2, 3] := by decide

lemma aj_012_030 : ¬ adj ![0, 1, 2] ![0, 3, 0] := by decide

lemma aj_012_031 : ¬ adj ![0, 1, 2] ![0, 3, 1] := by decide

lemma aj_012_032 : ¬ adj ![0, 1, 2] ![0, 3, 2] := by decide

lemma aj_012_033 : ¬ adj ![0, 1, 2] ![0, 3, 3] := by decide

lemma aj_012_100 : ¬ adj ![0, 1, 2] ![1, 0, 0] := by decide

lemma aj_012_101 : ¬ adj ![0, 1, 2] ![1, 0, 1] := by decide

lemma aj_012_102 : ¬ adj ![0, 1, 2] ![1, 0, 2] := by decide

lemma aj_012_103 : ¬ adj ![0, 1, 2] ![1, 0, 3] := by decide

lemma aj_012_110 : ¬ adj ![0, 1, 2] ![1, 1, 0] := by decide

lemma aj_012_111 : ¬ adj ![0, 1, 2] ![1, 1, 1] := by decide

lemma aj_012_112 : ¬ adj ![0, 1, 2] ![1, 1, 2] := by decide

lemma aj_012_113 : ¬ adj ![0, 1, 2] ![1, 1, 3] := by decide

lemma aj_012_120 : ¬ adj ![0, 1, 2] ![1, 2, 0] := by decide

lemma aj_012_121 : ¬ adj ![0, 1, 2] ![1, 2, 1] := by decide

lemma aj_012_122 : ¬ adj ![0, 1, 2] ![1, 2, 2] := by decide

lemma aj_012_123 : ¬ adj ![0, 1, 2] ![1, 2, 3] := by decide

lemma aj_012_130 : ¬ adj ![0, 1, 2] ![1, 3, 0] := by decide

lemma aj_012_131 : ¬ adj ![0, 1, 2] ![1, 3, 1] := by decide

lemma aj_012_132 : ¬ adj ![0, 1, 2] ![1, 3, 2] := by decide

lemma aj_012_133 : ¬ adj ![0, 1, 2] ![1, 3, 3] := by decide

lemma aj_012_200 : adj ![0, 1, 2] ![2, 0, 0] := by decide

lemma aj_012_201 : adj ![0, 1, 2] ![2, 0, 1] := by decide

lemma aj_012_202 : ¬ adj ![0, 1, 2] ![2, 0, 2] := by decide

lemma aj_012_203 : adj ![0, 1, 2] ![2, 0, 3] := by decide

lemma aj_012_210 : ¬ adj ![0, 1, 2] ![2, 1, 0] := by decide

lemma aj_012_211 : ¬ adj ![0, 1, 2] ![2, 1, 1] := by decide

lemma aj_012_212 : ¬ adj ![0, 1, 2] ![2, 1, 2] := by decide

lemma aj_012_213 : ¬ adj ![0, 1, 2] ![2, 1, 3] := by decide

lemma aj_012_220 : ¬ adj ![0, 1, 2] ![2, 2, 0] := by decide

lemma aj_012_221 : ¬ adj ![0, 1, 2] ![2, 2, 1] := by decide

lemma aj_012_222 : ¬ adj ![0, 1, 2] ![2, 2, 2] := by decide

lemma aj_012_223 : ¬ adj ![0, 1, 2] ![2, 2, 3] := by decide

lemma aj_012_230 : adj ![0, 1, 2] ![2, 3, 0] := by decide

lemma aj_012_231 : adj ![0, 1, 2] ![2, 3, 1] := by decide

lemma aj_012_232 : ¬ adj ![0, 1, 2] ![2, 3, 2] := by decide

lemma aj_012_233 : adj ![0, 1, 2] ![2, 3, 3] := by decide

lemma aj_012_300 : adj ![0, 1, 2] ![3, 0, 0] := by decide

lemma aj_012_301 : adj ![0, 1, 2] ![3, 0, 1] := by decide

lemma aj_012_302 : ¬ adj ![0, 1, 2] ![3, 0, 2] := by decide

lemma aj_012_303 : adj ![0, 1, 2] ![3, 0, 3] := by decide

lemma aj_012_310 : ¬ adj ![0, 1, 2] ![3, 1, 0] := by decide

lemma aj_012_311 : ¬ adj ![0, 1, 2] ![3, 1, 1] := by decide

lemma aj_012_312 : ¬ adj ![0, 1, 2] ![3, 1, 2] := by decide

lemma aj_012_313 : ¬ adj ![0, 1, 2] ![3, 1, 3] := by decide

lemma aj_012_320 : ¬ adj ![0, 1, 2] ![3, 2, 0] := by decide

lemma aj_012_321 : ¬ adj ![0, 1, 2] ![3, 2, 1] := by decide

lemma aj_012_322 : ¬ adj ![0, 1, 2] ![3, 2, 2] := by decide

lemma aj_012_323 : ¬ adj ![0, 1, 2] ![3, 2, 3] := by decide

lemma aj_012_330 : adj ![0, 1, 2] ![3, 3, 0] := by decide

lemma aj_012_331 : adj ![0, 1, 2] ![3, 3, 1] := by decide

lemma aj_012_332 : ¬ adj ![0, 1, 2] ![3, 3, 2] := by decide

lemma aj_012_333 : adj ![0, 1, 2] ![3, 3, 3] := by decide

lemma aj_013_000 : ¬ adj ![0, 1, 3] ![0, 0, 0] := by decide

lemma aj_013_001 : ¬ adj ![0, 1, 3] ![0, 0, 1] := by decide

lemma aj_013_002 : ¬ adj ![0, 1, 3] ![0, 0, 2] := by decide

lemma aj_013_003 : ¬ adj ![0, 1, 3] ![0, 0, 3] := by decide

lemma aj_013_010 : ¬ adj ![0, 1, 3] ![0, 1, 0] := by decide

lemma aj_013_011 : ¬ adj ![0, 1, 3] ![0, 1, 1] := by decide

lemma aj_013_012 : ¬ adj ![0, 1, 3] ![0, 1, 2] := by decide

lemma aj_013_013 : ¬ adj ![0, 1, 3] ![0, 1, 3] := by decide

lemma aj_013_020 : ¬ adj ![0, 1, 3] ![0, 2, 0] := by decide

lemma aj_013_021 : ¬ adj ![0, 1, 3] ![0, 2, 1] := by decide

lemma aj_013_022 : ¬ adj ![0, 1, 3] ![0, 2, 2] := by decide

lemma aj_013_023 : ¬ adj ![0, 1, 3] ![0, 2, 3] := by decide

lemma aj_013_030 : ¬ adj ![0, 1, 3] ![0, 3, 0] := by decide

lemma aj_013_031 : ¬ adj ![0, 1, 3] ![0, 3, 1] := by decide

lemma aj_013_032 : ¬ adj ![0, 1, 3] ![0, 3, 2] := by decide

lemma aj_013_033 : ¬ adj ![0, 1, 3] ![0, 3, 3] := by decide

lemma aj_013_100 : ¬ adj ![0, 1, 3] ![1, 0, 0] := by decide

lemma aj_013_101 : ¬ adj ![0, 1, 3] ![1, 0, 1] := by decide

lemma aj_013_102 : ¬ adj ![0, 1, 3] ![1, 0, 2] := by decide

lemma aj_013_103 : ¬ adj ![0, 1, 3] ![1, 0, 3] := by decide

lemma aj_013_110 : ¬ adj ![0, 1, 3] ![1, 1, 0] := by decide

lemma aj_013_111 : ¬ adj ![0, 1, 3] ![1, 1, 1] := by decide

lemma aj_013_112 : ¬ adj ![0, 1, 3] ![1, 1, 2] := by decide

lemma aj_013_113 : ¬ adj ![0, 1, 3] ![1, 1, 3] := by decide

lemma aj_013_120 : ¬ adj ![0, 1, 3] ![1, 2, 0] := by decide

lemma aj_013_121 : ¬ adj ![0, 1, 3] ![1, 2, 1] := by decide

lemma aj_013_122 : ¬ adj ![0, 1, 3] ![1, 2, 2] := by decide

lemma aj_013_123 : ¬ adj ![0, 1, 3] ![1, 2, 3] := by decide

lemma aj_013_130 : ¬ adj ![0, 1, 3] ![1, 3, 0] := by decide

lemma aj_013_131 : ¬ adj ![0, 1, 3] ![1, 3, 1] := by decide

lemma aj_013_132 : ¬ adj ![0, 1, 3] ![1, 3, 2] := by decide

lemma aj_013_133 : ¬ adj ![0, 1, 3] ![1, 3, 3] := by decide

lemma aj_013_200 : adj ![0, 1, 3] ![2, 0, 0] := by decide

lemma aj_013_201 : adj ![0, 1, 3] ![2, 0, 1] := by decide

lemma aj_013_202 : adj ![0, 1, 3] ![2, 0, 2] := by decide

lemma aj_013_203 : ¬ adj ![0, 1, 3] ![2, 0, 3] := by decide

lemma aj_013_210 : ¬ adj ![0, 1, 3] ![2, 1, 0] := by decide

lemma aj_013_211 : ¬ adj ![0, 1, 3] ![2, 1, 1] := by decide

lemma aj_013_212 : ¬ adj ![0, 1, 3] ![2, 1, 2] := by decide

lemma aj_013_213 : ¬ adj ![0, 1, 3] ![2, 1, 3] := by decide

lemma aj_013_220 : adj ![0, 1, 3] ![2, 2, 0] := by decide

lemma aj_013_221 : adj ![0, 1, 3] ![2, 2, 1] := by decide

lemma aj_013_222 : adj ![0, 1, 3] ![2, 2, 2] := by decide

lemma aj_013_223 : ¬ adj ![0, 1, 3] ![2, 2, 3] := by decide

lemma aj_013_230 : ¬ adj ![0, 1, 3] ![2, 3, 0] := by decide

lemma aj_013_231 : ¬ adj ![0, 1, 3] ![2, 3, 1] := by decide

lemma aj_013_232 : ¬ adj ![0, 1, 3] ![2, 3, 2] := by decide

lemma aj_013_233 : ¬ adj ![0, 1, 3] ![2, 3, 3] := by decide

lemma aj_013_300 : adj ![0, 1, 3] ![3, 0, 0] := by decide

lemma aj_013_301 : adj ![0, 1, 3] ![3, 0, 1] := by decide

lemma aj_013_302 : adj ![0, 1, 3] ![3, 0, 2] := by decide

lemma aj_013_303 : ¬ adj ![0, 1, 3] ![3, 0, 3] := by decide

lemma aj_013_310 : ¬ adj ![0, 1, 3] ![3, 1, 0] := by decide

lemma aj_013_311 : ¬ adj ![0, 1, 3] ![3, 1, 1] := by decide

lemma aj_013_312 : ¬ adj ![0, 1, 3] ![3, 1, 2] := by decide

lemma aj_013_313 : ¬ adj ![0, 1, 3] ![3, 1, 3] := by decide

lemma aj_013_320 : adj ![0, 1, 3] ![3, 2, 0] := by decide

lemma aj_013_321 : adj ![0, 1, 3] ![3, 2, 1] := by decide

lemma aj_013_322 : adj ![0, 1, 3] ![3, 2, 2] := by decide

lemma aj_013_323 : ¬ adj ![0, 1, 3] ![3, 2, 3] := by decide

lemma aj_013_330 : ¬ adj ![0, 1, 3] ![3, 3, 0] := by decide

lemma aj_013_331 : ¬ adj ![0, 1, 3] ![3, 3, 1] := by decide

lemma aj_013_332 : ¬ adj ![0, 1, 3] ![3, 3, 2] := by decide

lemma aj_013_333 : ¬ adj ![0, 1, 3] ![3, 3, 3] := by decide

lemma aj_020_000 : ¬ adj ![0, 2, 0] ![0, 0, 0] := by decide

lemma aj_020_001 : ¬ adj ![0, 2, 0] ![0, 0, 1] := by decide

lemma aj_020_002 : ¬ adj ![0, 2, 0] ![0, 0, 2] := by decide

lemma aj_020_003 : ¬ adj ![0, 2, 0] ![0, 0, 3] := by decide

lemma aj_020_010 : ¬ adj ![0, 2, 0] ![0, 1, 0] := by decide

lemma aj_020_011 : ¬ adj ![0, 2, 0] ![0, 1, 1] := by decide

lemma aj_020_012 : ¬ adj ![0, 2, 0] ![0, 1, 2] := by decide

lemma aj_020_013 : ¬ adj ![0, 2, 0] ![0, 1, 3] := by decide

lemma aj_020_020 : ¬ adj ![0, 2, 0] ![0, 2, 0] := by decide

lemma aj_020_021 : ¬ adj ![0, 2, 0] ![0, 2, 1] := by decide

lemma aj_020_022 : ¬ adj ![0, 2, 0] ![0, 2, 2] := by decide

lemma aj_020_023 : ¬ adj ![0, 2, 0] ![0, 2, 3] := by decide

lemma aj_020_030 : ¬ adj ![0, 2, 0] ![0, 3, 0] := by decide

lemma aj_020_031 : ¬ adj ![0, 2, 0] ![0, 3, 1] := by decide

lemma aj_020_032 : ¬ adj ![0, 2, 0] ![0, 3, 2] := by decide

lemma aj_020_033 : ¬ adj ![0, 2, 0] ![0, 3, 3] := by decide

lemma aj_020_100 : ¬ adj ![0, 2, 0] ![1, 0, 0] := by decide

lemma aj_020_101 : ¬ adj ![0, 2, 0] ![1, 0, 1] := by decide

lemma aj_020_102 : ¬ adj ![0, 2, 0] ![1, 0, 2] := by decide

lemma aj_020_103 : ¬ adj ![0, 2, 0] ![1, 0, 3] := by decide

lemma aj_020_110 : ¬ adj ![0, 2, 0] ![1, 1, 0] := by decide

lemma aj_020_111 : adj ![0, 2, 0] ![1, 1, 1] := by decide

lemma aj_020_112 : adj ![0, 2, 0] ![1, 1, 2] := by decide

lemma aj_020_113 : adj ![0, 2, 0] ![1, 1, 3] := by decide

lemma aj_020_120 : ¬ adj ![0, 2, 0] ![1, 2, 0] := by decide

lemma aj_020_121 : ¬ adj ![0, 2, 0] ![1, 2, 1] := by decide

lemma aj_020_122 : ¬ adj ![0, 2, 0] ![1, 2, 2] := by decide

lemma aj_020_123 : ¬ adj ![0, 2, 0] ![1, 2, 3] := by decide

lemma aj_020_130 : ¬ adj ![0, 2, 0] ![1, 3, 0] := by decide

lemma aj_020_131 : adj ![0, 2, 0] ![1, 3, 1] := by decide

lemma aj_020_132 : adj ![0, 2, 0] ![1, 3, 2] := by decide

lemma aj_020_133 : adj ![0, 2, 0] ![1, 3, 3] := by decide

lemma aj_020_200 : ¬ adj ![0, 2, 0] ![2, 0, 0] := by decide

lemma aj_020_201 : ¬ adj ![0, 2, 0] ![2, 0, 1] := by decide

lemma aj_020_202 : ¬ adj ![0, 2, 0] ![2, 0, 2] := by decide

lemma aj_020_203 : ¬ adj ![0, 2, 0] ![2, 0, 3] := by decide

lemma aj_020_210 : ¬ adj ![0, 2, 0] ![2, 1, 0] := by decide

lemma aj_020_211 : ¬ adj ![0, 2, 0] ![2, 1, 1] := by decide

lemma aj_020_212 : ¬ adj ![0, 2, 0] ![2, 1, 2] := by decide

lemma aj_020_213 : ¬ adj ![0, 2, 0] ![2, 1, 3] := by decide

lemma aj_020_220 : ¬ adj ![0, 2, 0] ![2, 2, 0] := by decide

lemma aj_020_221 : ¬ adj ![0, 2, 0] ![2, 2, 1] := by decide

lemma aj_020_222 : ¬ adj ![0, 2, 0] ![2, 2, 2] := by decide

lemma aj_020_223 : ¬ adj ![0, 2, 0] ![2, 2, 3] := by decide

lemma aj_020_230 : ¬ adj ![0, 2, 0] ![2, 3, 0] := by decide

lemma aj_020_231 : ¬ adj ![0, 2, 0] ![2, 3, 1] := by decide

lemma aj_020_232 : ¬ adj ![0, 2, 0] ![2, 3, 2] := by decide

lemma aj_020_233 : ¬ adj ![0, 2, 0] ![2, 3, 3] := by decide

lemma aj_020_300 : ¬ adj ![0, 2, 0] ![3, 0, 0] := by decide

lemma aj_020_301 : ¬ adj ![0, 2, 0] ![3, 0, 1] := by decide

lemma aj_020_302 : ¬ adj ![0, 2, 0] ![3, 0, 2] := by decide

lemma aj_020_303 : ¬ adj ![0, 2, 0] ![3, 0, 3] := by decide

lemma aj_020_310 : ¬ adj ![0, 2, 0] ![3, 1, 0] := by decide

lemma aj_020_311 : adj ![0, 2, 0] ![3, 1, 1] := by decide

lemma aj_020_312 : adj ![0, 2, 0] ![3, 1, 2] := by decide

lemma aj_020_313 : adj ![0, 2, 0] ![3, 1, 3] := by decide

lemma aj_020_320 : ¬ adj ![0, 2, 0] ![3, 2, 0] := by decide

lemma aj_020_321 : ¬ adj ![0, 2, 0] ![3, 2, 1] := by decide

lemma aj_020_322 : ¬ adj ![0, 2, 0] ![3, 2, 2] := by decide

lemma aj_020_323 : ¬ adj ![0, 2, 0] ![3, 2, 3] := by decide

lemma aj_020_330 : ¬ adj ![0, 2, 0] ![3, 3, 0] := by decide

lemma aj_020_331 : adj ![0, 2, 0] ![3, 3, 1] := by decide

lemma aj_020_332 : adj ![0, 2, 0] ![3, 3, 2] := by decide

lemma aj_020_333 : adj ![0, 2, 0] ![3, 3, 3] := by decide

lemma aj_021_000 : ¬ adj ![0, 2, 1] ![0, 0, 0] := by decide

lemma aj_021_001 : ¬ adj ![0, 2, 1] ![0, 0, 1] := by decide

lemma aj_021_002 : ¬ adj ![0, 2, 1] ![0, 0, 2] := by decide

lemma aj_021_003 : ¬ adj ![0, 2, 1] ![0, 0, 3] := by decide

lemma aj_021_010 : ¬ adj ![0, 2, 1] ![0, 1, 0] := by decide

lemma aj_021_011 : ¬ adj ![0, 2, 1] ![0, 1, 1] := by decide

lemma aj_021_012 : ¬ adj ![0, 2, 1] ![0, 1, 2] := by decide

lemma aj_021_013 : ¬ adj ![0, 2, 1] ![0, 1, 3] := by decide

lemma aj_021_020 : ¬ adj ![0, 2, 1] ![0, 2, 0] := by decide

lemma aj_021_021 : ¬ adj ![0, 2, 1] ![0, 2, 1] := by decide

lemma aj_021_022 : ¬ adj ![0, 2, 1] ![0, 2, 2] := by decide

lemma aj_021_023 : ¬ adj ![0, 2, 1] ![0, 2, 3] := by decide

lemma aj_021_030 : ¬ adj ![0, 2, 1] ![0, 3, 0] := by decide

lemma aj_021_031 : ¬ adj ![0, 2, 1] ![0, 3, 1] := by decide

lemma aj_021_032 : ¬ adj ![0, 2, 1] ![0, 3, 2] := by decide

lemma aj_021_033 : ¬ adj ![0, 2, 1] ![0, 3, 3] := by decide

lemma aj_021_100 : adj ![0, 2, 1] ![1, 0, 0] := by decide

lemma aj_021_101 : ¬ adj ![0, 2, 1] ![1, 0, 1] := by decide

lemma aj_021_102 : adj ![0, 2, 1] ![1, 0, 2] := by decide

lemma aj_021_103 : adj ![0, 2, 1] ![1, 0, 3] := by decide

lemma aj_021_110 : ¬ adj ![0, 2, 1] ![1, 1, 0] := by decide

lemma aj_021_111 : ¬ adj ![0, 2, 1] ![1, 1, 1] := by decide

lemma aj_021_112 : ¬ adj ![0, 2, 1] ![1, 1, 2] := by decide

lemma aj_021_113 : ¬ adj ![0, 2, 1] ![1, 1, 3] := by decide

lemma aj_021_120 : ¬ adj ![0, 2, 1] ![1, 2, 0] := by decide

lemma aj_021_121 : ¬ adj ![0, 2, 1] ![1, 2, 1] := by decide

lemma aj_021_122 : ¬ adj ![0, 2, 1] ![1, 2, 2] := by decide

lemma aj_021_123 : ¬ adj ![0, 2, 1] ![1, 2, 3] := by decide

lemma aj_021_130 : adj ![0, 2, 1] ![1, 3, 0] := by decide

lemma aj_021_131 : ¬ adj ![0, 2, 1] ![1, 3, 1] := by decide

lemma aj_021_132 : adj ![0, 2, 1] ![1, 3, 2] := by decide

lemma aj_021_133 : adj ![0, 2, 1] ![1, 3, 3] := by decide

lemma aj_021_200 : ¬ adj ![0, 2, 1] ![2, 0, 0] := by decide

lemma aj_021_201 : ¬ adj ![0, 2, 1] ![2, 0, 1] := by decide

lemma aj_021_202 : ¬ adj ![0, 2, 1] ![2, 0, 2] := by decide

lemma aj_021_203 : ¬ adj ![0, 2, 1] ![2, 0, 3] := by decide

lemma aj_021_210 : ¬ adj ![0, 2, 1] ![2, 1, 0] := by decide

lemma aj_021_211 : ¬ adj ![0, 2, 1] ![2, 1, 1] := by decide

lemma aj_021_212 : ¬ adj ![0, 2, 1] ![2, 1, 2] := by decide

lemma aj_021_213 : ¬ adj ![0, 2, 1] ![2, 1, 3] := by decide

lemma aj_021_220 : ¬ adj ![0, 2, 1] ![2, 2, 0] := by decide

lemma aj_021_221 : ¬ adj ![0, 2, 1] ![2, 2, 1] := by decide

lemma aj_021_222 : ¬ adj ![0, 2, 1] ![2, 2, 2] := by decide

lemma aj_021_223 : ¬ adj ![0, 2, 1] ![2, 2, 3] := by decide

lemma aj_021_230 : ¬ adj ![0, 2, 1] ![2, 3, 0] := by decide

lemma aj_021_231 : ¬ adj ![0, 2, 1] ![2, 3, 1] := by decide

lemma aj_021_232 : ¬ adj ![0, 2, 1] ![2, 3, 2] := by decide

lemma aj_021_233 : ¬ adj ![0, 2, 1] ![2, 3, 3] := by decide

lemma aj_021_300 : adj ![0, 2, 1] ![3, 0, 0] := by decide

lemma aj_021_301 : ¬ adj ![0, 2, 1] ![3, 0, 1] := by decide

lemma aj_021_302 : adj ![0, 2, 1] ![3, 0, 2] := by decide

lemma aj_021_303 : adj ![0, 2, 1] ![3, 0, 3] := by decide

lemma aj_021_310 : ¬ adj ![0, 2, 1] ![3, 1, 0] := by decide

lemma aj_021_311 : ¬ adj ![0, 2, 1] ![3, 1, 1] := by decide

lemma aj_021_312 : ¬ adj ![0, 2, 1] ![3, 1, 2] := by decide

lemma aj_021_313 : ¬ adj ![0, 2, 1] ![3, 1, 3] := by decide

lemma aj_021_320 : ¬ adj ![0, 2, 1] ![3, 2, 0] := by decide

lemma aj_021_321 : ¬ adj ![0, 2, 1] ![3, 2, 1] := by decide

lemma aj_021_322 : ¬ adj ![0, 2, 1] ![3, 2, 2] := by decide

lemma aj_021_323 : ¬ adj ![0, 2, 1] ![3, 2, 3] := by decide

lemma aj_021_330 : adj ![0, 2, 1] ![3, 3, 0] := by decide

lemma aj_021_331 : ¬ adj ![0, 2, 1] ![3, 3, 1] := by decide

lemma aj_021_332 : adj ![0, 2, 1] ![3, 3, 2] := by decide

lemma aj_021_333 : adj ![0, 2, 1] ![3, 3, 3] := by decide

lemma aj_023_000 : ¬ adj ![0, 2, 3] ![0, 0, 0] := by decide

lemma aj_023_001 : ¬ adj ![0, 2, 3] ![0, 0, 1] := by decide

lemma aj_023_002 : ¬ adj ![0, 2, 3] ![0, 0, 2] := by decide

lemma aj_023_003 : ¬ adj ![0, 2, 3] ![0, 0, 3] := by decide

lemma aj_023_010 : ¬ adj ![0, 2, 3] ![0, 1, 0] := by decide

lemma aj_023_011 : ¬ adj ![0, 2, 3] ![0, 1, 1] := by decide

lemma aj_023_012 : ¬ adj ![0, 2, 3] ![0, 1, 2] := by decide

lemma aj_023_013 : ¬ adj ![0, 2, 3] ![0, 1, 3] := by decide

lemma aj_023_020 : ¬ adj ![0, 2, 3] ![0, 2, 0] := by decide

lemma aj_023_021 : ¬ adj ![0, 2, 3] ![0, 2, 1] := by decide

lemma aj_023_022 : ¬ adj ![0, 2, 3] ![0, 2, 2] := by decide

lemma aj_023_023 : ¬ adj ![0, 2, 3] ![0, 2, 3] := by decide

lemma aj_023_030 : ¬ adj ![0, 2, 3] ![0, 3, 0] := by decide

lemma aj_023_031 : ¬ adj ![0, 2, 3] ![0, 3, 1] := by decide

lemma aj_023_032 : ¬ adj ![0, 2, 3] ![0, 3, 2] := by decide

lemma aj_023_033 : ¬ adj ![0, 2, 3] ![0, 3, 3] := by decide

lemma aj_023_100 : adj ![0, 2, 3] ![1, 0, 0] := by decide

lemma aj_023_101 : adj ![0, 2, 3] ![1, 0, 1] := by decide

lemma aj_023_102 : adj ![0, 2, 3] ![1, 0, 2] := by decide

lemma aj_023_103 : ¬ adj ![0, 2, 3] ![1, 0, 3] := by decide

lemma aj_023_110 : adj ![0, 2, 3] ![1, 1, 0] := by decide

lemma aj_023_111 : adj ![0, 2, 3] ![1, 1, 1] := by decide

lemma aj_023_112 : adj ![0, 2, 3] ![1, 1, 2] := by decide

lemma aj_023_113 : ¬ adj ![0, 2, 3] ![1, 1, 3] := by decide

lemma aj_023_120 : ¬ adj ![0, 2, 3] ![1, 2, 0] := by decide

lemma aj_023_121 : ¬ adj ![0, 2, 3] ![1, 2, 1] := by decide

lemma aj_023_122 : ¬ adj ![0, 2, 3] ![1, 2, 2] := by decide

lemma aj_023_123 : ¬ adj ![0, 2, 3] ![1, 2, 3] := by decide

lemma aj_023_130 : ¬ adj ![0, 2, 3] ![1, 3, 0] := by decide

lemma aj_023_131 : ¬ adj ![0, 2, 3] ![1, 3, 1] := by decide

lemma aj_023_132 : ¬ adj ![0, 2, 3] ![1, 3, 2] := by decide

lemma aj_023_133 : ¬ adj ![0, 2, 3] ![1, 3, 3] := by decide

lemma aj_023_200 : ¬ adj ![0, 2, 3] ![2, 0, 0] := by decide

lemma aj_023_201 : ¬ adj ![0, 2, 3] ![2, 0, 1] := by decide

lemma aj_023_202 : ¬ adj ![0, 2, 3] ![2, 0, 2] := by decide

lemma aj_023_203 : ¬ adj ![0, 2, 3] ![2, 0, 3] := by decide

lemma aj_023_210 : ¬ adj ![0, 2, 3] ![2, 1, 0] := by decide

lemma aj_023_211 : ¬ adj ![0, 2, 3] ![2, 1, 1] := by decide

lemma aj_023_212 : ¬ adj ![0, 2, 3] ![2, 1, 2] := by decide

lemma aj_023_213 : ¬ adj ![0, 2, 3] ![2, 1, 3] := by decide

lemma aj_023_220 : ¬ adj ![0, 2, 3] ![2, 2, 0] := by decide

lemma aj_023_221 : ¬ adj ![0, 2, 3] ![2, 2, 1] := by decide

lemma aj_023_222 : ¬ adj ![0, 2, 3] ![2, 2, 2] := by decide

lemma aj_023_223 : ¬ adj ![0, 2, 3] ![2, 2, 3] := by decide

lemma aj_023_230 : ¬ adj ![0, 2, 3] ![2, 3, 0] := by decide

lemma aj_023_231 : ¬ adj ![0, 2, 3] ![2, 3, 1] := by decide

lemma aj_023_232 : ¬ adj ![0, 2, 3] ![2, 3, 2] := by decide

lemma aj_023_233 : ¬ adj ![0, 2, 3] ![2, 3, 3] := by decide

lemma aj_023_300 : adj ![0, 2, 3] ![3, 0, 0] := by decide

lemma aj_023_301 : adj ![0, 2, 3] ![3, 0, 1] := by decide

lemma aj_023_302 : adj ![0, 2, 3] ![3, 0, 2] := by decide

lemma aj_023_303 : ¬ adj ![0, 2, 3] ![3, 0, 3] := by decide

lemma aj_023_310 : adj ![0, 2, 3] ![3, 1, 0] := by decide

lemma aj_023_311 : adj ![0, 2, 3] ![3, 1, 1] := by decide

lemma aj_023_312 : adj ![0, 2, 3] ![3, 1, 2] := by decide

lemma aj_023_313 : ¬ adj ![0, 2, 3] ![3, 1, 3] := by decide

lemma aj_023_320 : ¬ adj ![0, 2, 3] ![3, 2, 0] := by decide

lemma aj_023_321 : ¬ adj ![0, 2, 3] ![3, 2, 1] := by decide

lemma aj_023_322 : ¬ adj ![0, 2, 3] ![3, 2, 2] := by decide

lemma aj_023_323 : ¬ adj ![0, 2, 3] ![3, 2, 3] := by decide

lemma aj_023_330 : ¬ adj ![0, 2, 3] ![3, 3, 0] := by decide

lemma aj_023_331 : ¬ adj ![0, 2, 3] ![3, 3, 1] := by decide

lemma aj_023_332 : ¬ adj ![0, 2, 3] ![3, 3, 2] := by decide

lemma aj_023_333 : ¬ adj ![0, 2, 3] ![3, 3, 3] := by decide

lemma aj_030_000 : ¬ adj ![0, 3, 0] ![0, 0, 0] := by decide

lemma aj_030_001 : ¬ adj ![0, 3, 0] ![0, 0, 1] := by decide

lemma aj_030_002 : ¬ adj ![0, 3, 0] ![0, 0, 2] := by decide

lemma aj_030_003 : ¬ adj ![0, 3, 0] ![0, 0, 3] := by decide

lemma aj_030_010 : ¬ adj ![0, 3, 0] ![0, 1, 0] := by decide

lemma aj_030_011 : ¬ adj ![0, 3, 0] ![0, 1, 1] := by decide

lemma aj_030_012 : ¬ adj ![0, 3, 0] ![0, 1, 2] := by decide

lemma aj_030_013 : ¬ adj ![0, 3, 0] ![0, 1, 3] := by decide

lemma aj_030_020 : ¬ adj ![0, 3, 0] ![0, 2, 0] := by decide

lemma aj_030_021 : ¬ adj ![0, 3, 0] ![0, 2, 1] := by decide

lemma aj_030_022 : ¬ adj ![0, 3, 0] ![0, 2, 2] := by decide

lemma aj_030_023 : ¬ adj ![0, 3, 0] ![0, 2, 3] := by decide

lemma aj_030_030 : ¬ adj ![0, 3, 0] ![0, 3, 0] := by decide

lemma aj_030_031 : ¬ adj ![0, 3, 0] ![0, 3, 1] := by decide

lemma aj_030_032 : ¬ adj ![0, 3, 0] ![0, 3, 2] := by decide

lemma aj_030_033 : ¬ adj ![0, 3, 0] ![0, 3, 3] := by decide

lemma aj_030_100 : ¬ adj ![0, 3, 0] ![1, 0, 0] := by decide

lemma aj_030_101 : ¬ adj ![0, 3, 0] ![1, 0, 1] := by decide

lemma aj_030_102 : ¬ adj ![0, 3, 0] ![1, 0, 2] := by decide

lemma aj_030_103 : ¬ adj ![0, 3, 0] ![1, 0, 3] := by decide

lemma aj_030_110 : ¬ adj ![0, 3, 0] ![1, 1, 0] := by decide

lemma aj_030_111 : adj ![0, 3, 0] ![1, 1, 1] := by decide

lemma aj_030_112 : adj ![0, 3, 0] ![1, 1, 2] := by decide

lemma aj_030_113 : adj ![0, 3, 0] ![1, 1, 3] := by decide

lemma aj_030_120 : ¬ adj ![0, 3, 0] ![1, 2, 0] := by decide

lemma aj_030_121 : adj ![0, 3, 0] ![1, 2, 1] := by decide

lemma aj_030_122 : adj ![0, 3, 0] ![1, 2, 2] := by decide

lemma aj_030_123 : adj ![0, 3, 0] ![1, 2, 3] := by decide

lemma aj_030_130 : ¬ adj ![0, 3, 0] ![1, 3, 0] := by decide

lemma aj_030_131 : ¬ adj ![0, 3, 0] ![1, 3, 1] := by decide

lemma aj_030_132 : ¬ adj ![0, 3, 0] ![1, 3, 2] := by decide

lemma aj_030_133 : ¬ adj ![0, 3, 0] ![1, 3, 3] := by decide

lemma aj_030_200 : ¬ adj ![0, 3, 0] ![2, 0, 0] := by decide

lemma aj_030_201 : ¬ adj ![0, 3, 0] ![2, 0, 1] := by decide

lemma aj_030_202 : ¬ adj ![0, 3, 0] ![2, 0, 2] := by decide

lemma aj_030_203 : ¬ adj ![0, 3, 0] ![2, 0, 3] := by decide

lemma aj_030_210 : ¬ adj ![0, 3, 0] ![2, 1, 0] := by decide

lemma aj_030_211 : adj ![0, 3, 0] ![2, 1, 1] := by decide

lemma aj_030_212 : adj ![0, 3, 0] ![2, 1, 2] := by decide

lemma aj_030_213 : adj ![0, 3, 0] ![2, 1, 3] := by decide

lemma aj_030_220 : ¬ adj ![0, 3, 0] ![2, 2, 0] := by decide

lemma aj_030_221 : adj ![0, 3, 0] ![2, 2, 1] := by decide

lemma aj_030_222 : adj ![0, 3, 0] ![2, 2, 2] := by decide

lemma aj_030_223 : adj ![0, 3, 0] ![2, 2, 3] := by decide

lemma aj_030_230 : ¬ adj ![0, 3, 0] ![2, 3, 0] := by decide

lemma aj_030_231 : ¬ adj ![0, 3, 0] ![2, 3, 1] := by decide

lemma aj_030_232 : ¬ adj ![0, 3, 0] ![2, 3, 2] := by decide

lemma aj_030_233 : ¬ adj ![0, 3, 0] ![2, 3, 3] := by decide

lemma aj_030_300 : ¬ adj ![0, 3, 0] ![3, 0, 0] := by decide

lemma aj_030_301 : ¬ adj ![0, 3, 0] ![3, 0, 1] := by decide

lemma aj_030_302 : ¬ adj ![0, 3, 0] ![3, 0, 2] := by decide

lemma aj_030_303 : ¬ adj ![0, 3, 0] ![3, 0, 3] := by decide

lemma aj_030_310 : ¬ adj ![0, 3, 0] ![3, 1, 0] := by decide

lemma aj_030_311 : ¬ adj ![0, 3, 0] ![3, 1, 1] := by decide

lemma aj_030_312 : ¬ adj ![0, 3, 0] ![3, 1, 2] := by decide

lemma aj_030_313 : ¬ adj ![0, 3, 0] ![3, 1, 3] := by decide

lemma aj_030_320 : ¬ adj ![0, 3, 0] ![3, 2, 0] := by decide

lemma aj_030_321 : ¬ adj ![0, 3, 0] ![3, 2, 1] := by decide

lemma aj_030_322 : ¬ adj ![0, 3, 0] ![3, 2, 2] := by decide

lemma aj_030_323 : ¬ adj ![0, 3, 0] ![3, 2, 3] := by decide

lemma aj_030_330 : ¬ adj ![0, 3, 0] ![3, 3, 0] := by decide

lemma aj_030_331 : ¬ adj ![0, 3, 0] ![3, 3, 1] := by decide

lemma aj_030_332 : ¬ adj ![0, 3, 0] ![3, 3, 2] := by decide

lemma aj_030_333 : ¬ adj ![0, 3, 0] ![3, 3, 3] := by decide

lemma aj_031_000 : ¬ adj ![0, 3, 1] ![0, 0, 0] := by decide

lemma aj_031_001 : ¬ adj ![0, 3, 1] ![0, 0, 1] := by decide

lemma aj_031_002 : ¬ adj ![0, 3, 1] ![0, 0, 2] := by decide

lemma aj_031_003 : ¬ adj ![0, 3, 1] ![0, 0, 3] := by decide

lemma aj_031_010 : ¬ adj ![0, 3, 1] ![0, 1, 0] := by decide

lemma aj_031_011 : ¬ adj ![0, 3, 1] ![0, 1, 1] := by decide

lemma aj_031_012 : ¬ adj ![0, 3, 1] ![0, 1, 2] := by decide

lemma aj_031_013 : ¬ adj ![0, 3, 1] ![0, 1, 3] := by decide

lemma aj_031_020 : ¬ adj ![0, 3, 1] ![0, 2, 0] := by decide

lemma aj_031_021 : ¬ adj ![0, 3, 1] ![0, 2, 1] := by decide

lemma aj_031_022 : ¬ adj ![0, 3, 1] ![0, 2, 2] := by decide

lemma aj_031_023 : ¬ adj ![0, 3, 1] ![0, 2, 3] := by decide

lemma aj_031_030 : ¬ adj ![0, 3, 1] ![0, 3, 0] := by decide

lemma aj_031_031 : ¬ adj ![0, 3, 1] ![0, 3, 1] := by decide

lemma aj_031_032 : ¬ adj ![0, 3, 1] ![0, 3, 2] := by decide

lemma aj_031_033 : ¬ adj ![0, 3, 1] ![0, 3, 3] := by decide

lemma aj_031_100 : adj ![0, 3, 1] ![1, 0, 0] := by decide

lemma aj_031_101 : ¬ adj ![0, 3, 1] ![1, 0, 1] := by decide

lemma aj_031_102 : adj ![0, 3, 1] ![1, 0, 2] := by decide

lemma aj_031_103 : adj ![0, 3, 1] ![1, 0, 3] := by decide

lemma aj_031_110 : ¬ adj ![0, 3, 1] ![1, 1, 0] := by decide

lemma aj_031_111 : ¬ adj ![0, 3, 1] ![1, 1, 1] := by decide

lemma aj_031_112 : ¬ adj ![0, 3, 1] ![1, 1, 2] := by decide

lemma aj_031_113 : ¬ adj ![0, 3, 1] ![1, 1, 3] := by decide

lemma aj_031_120 : adj ![0, 3, 1] ![1, 2, 0] := by decide

lemma aj_031_121 : ¬ adj ![0, 3, 1] ![1, 2, 1] := by decide

lemma aj_031_122 : adj ![0, 3, 1] ![1, 2, 2] := by decide

lemma aj_031_123 : adj ![0, 3, 1] ![1, 2, 3] := by decide

lemma aj_031_130 : ¬ adj ![0, 3, 1] ![1, 3, 0] := by decide

lemma aj_031_131 : ¬ adj ![0, 3, 1] ![1, 3, 1] := by decide

lemma aj_031_132 : ¬ adj ![0, 3, 1] ![1, 3, 2] := by decide

lemma aj_031_133 : ¬ adj ![0, 3, 1] ![1, 3, 3] := by decide

lemma aj_031_200 : adj ![0, 3, 1] ![2, 0, 0] := by decide

lemma aj_031_201 : ¬ adj ![0, 3, 1] ![2, 0, 1] := by decide

lemma aj_031_202 : adj ![0, 3, 1] ![2, 0, 2] := by decide

lemma aj_031_203 : adj ![0, 3, 1] ![2, 0, 3] := by decide

lemma aj_031_210 : ¬ adj ![0, 3, 1] ![2, 1, 0] := by decide

lemma aj_031_211 : ¬ adj ![0, 3, 1] ![2, 1, 1] := by decide

lemma aj_031_212 : ¬ adj ![0, 3, 1] ![2, 1, 2] := by decide

lemma aj_031_213 : ¬ adj ![0, 3, 1] ![2, 1, 3] := by decide

lemma aj_031_220 : adj ![0, 3, 1] ![2, 2, 0] := by decide

lemma aj_031_221 : ¬ adj ![0, 3, 1] ![2, 2, 1] := by decide

lemma aj_031_222 : adj ![0, 3, 1] ![2, 2, 2] := by decide

lemma aj_031_223 : adj ![0, 3, 1] ![2, 2, 3] := by decide

lemma aj_031_230 : ¬ adj ![0, 3, 1] ![2, 3, 0] := by decide

lemma aj_031_231 : ¬ adj ![0, 3, 1] ![2, 3, 1] := by decide

lemma aj_031_232 : ¬ adj ![0, 3, 1] ![2, 3, 2] := by decide

lemma aj_031_233 : ¬ adj ![0, 3, 1] ![2, 3, 3] := by decide

lemma aj_031_300 : ¬ adj ![0, 3, 1] ![3, 0, 0] := by decide

lemma aj_031_301 : ¬ adj ![0, 3, 1] ![3, 0, 1] := by decide

lemma aj_031_302 : ¬ adj ![0, 3, 1] ![3, 0, 2] := by decide

lemma aj_031_303 : ¬ adj ![0, 3, 1] ![3, 0, 3] := by decide

lemma aj_031_310 : ¬ adj ![0, 3, 1] ![3, 1, 0] := by decide

lemma aj_031_311 : ¬ adj ![0, 3, 1] ![3, 1, 1] := by decide

lemma aj_031_312 : ¬ adj ![0, 3, 1] ![3, 1, 2] := by decide

lemma aj_031_313 : ¬ adj ![0, 3, 1] ![3, 1, 3] := by decide

lemma aj_031_320 : ¬ adj ![0, 3, 1] ![3, 2, 0] := by decide

lemma aj_031_321 : ¬ adj ![0, 3, 1] ![3, 2, 1] := by decide

lemma aj_031_322 : ¬ adj ![0, 3, 1] ![3, 2, 2] := by decide

lemma aj_031_323 : ¬ adj ![0, 3, 1] ![3, 2, 3] := by decide

lemma aj_031_330 : ¬ adj ![0, 3, 1] ![3, 3, 0] := by decide

lemma aj_031_331 : ¬ adj ![0, 3, 1] ![3, 3, 1] := by decide

lemma aj_031_332 : ¬ adj ![0, 3, 1] ![3, 3, 2] := by decide

lemma aj_031_333 : ¬ adj ![0, 3, 1] ![3, 3, 3] := by decide

lemma aj_032_000 : ¬ adj ![0, 3, 2] ![0, 0, 0] := by decide

lemma aj_032_001 : ¬ adj ![0, 3, 2] ![0, 0, 1] := by decide

lemma aj_032_002 : ¬ adj ![0, 3, 2] ![0, 0, 2] := by decide

lemma aj_032_003 : ¬ adj ![0, 3, 2] ![0, 0, 3] := by decide

lemma aj_032_010 : ¬ adj ![0, 3, 2] ![0, 1, 0] := by decide

lemma aj_032_011 : ¬ adj ![0, 3, 2] ![0, 1, 1] := by decide

lemma aj_032_012 : ¬ adj ![0, 3, 2] ![0, 1, 2] := by decide

lemma aj_032_013 : ¬ adj ![0, 3, 2] ![0, 1, 3] := by decide

lemma aj_032_020 : ¬ adj ![0, 3, 2] ![0, 2, 0] := by decide

lemma aj_032_021 : ¬ adj ![0, 3, 2] ![0, 2, 1] := by decide

lemma aj_032_022 : ¬ adj ![0, 3, 2] ![0, 2, 2] := by decide

lemma aj_032_023 : ¬ adj ![0, 3, 2] ![0, 2, 3] := by decide

lemma aj_032_030 : ¬ adj ![0, 3, 2] ![0, 3, 0] := by decide

lemma aj_032_031 : ¬ adj ![0, 3, 2] ![0, 3, 1] := by decide

lemma aj_032_032 : ¬ adj ![0, 3, 2] ![0, 3, 2] := by decide

lemma aj_032_033 : ¬ adj ![0, 3, 2] ![0, 3, 3] := by decide

lemma aj_032_100 : adj ![0, 3, 2] ![1, 0, 0] := by decide

lemma aj_032_101 : adj ![0, 3, 2] ![1, 0, 1] := by decide

lemma aj_032_102 : ¬ adj ![0, 3, 2] ![1, 0, 2] := by decide

lemma aj_032_103 : adj ![0, 3, 2] ![1, 0, 3] := by decide

lemma aj_032_110 : adj ![0, 3, 2] ![1, 1, 0] := by decide

lemma aj_032_111 : adj ![0, 3, 2] ![1, 1, 1] := by decide

lemma aj_032_112 : ¬ adj ![0, 3, 2] ![1, 1, 2] := by decide

lemma aj_032_113 : adj ![0, 3, 2] ![1, 1, 3] := by decide

lemma aj_032_120 : ¬ adj ![0, 3, 2] ![1, 2, 0] := by decide

lemma aj_032_121 : ¬ adj ![0, 3, 2] ![1, 2, 1] := by decide

lemma aj_032_122 : ¬ adj ![0, 3, 2] ![1, 2, 2] := by decide

lemma aj_032_123 : ¬ adj ![0, 3, 2] ![1, 2, 3] := by decide

lemma aj_032_130 : ¬ adj ![0, 3, 2] ![1, 3, 0] := by decide

lemma aj_032_131 : ¬ adj ![0, 3, 2] ![1, 3, 1] := by decide

lemma aj_032_132 : ¬ adj ![0, 3, 2] ![1, 3, 2] := by decide

lemma aj_032_133 : ¬ adj ![0, 3, 2] ![1, 3, 3] := by decide

lemma aj_032_200 : adj ![0, 3, 2] ![2, 0, 0] := by decide

lemma aj_032_201 : adj ![0, 3, 2] ![2, 0, 1] := by decide

lemma aj_032_202 : ¬ adj ![0, 3, 2] ![2, 0, 2] := by decide

lemma aj_032_203 : adj ![0, 3, 2] ![2, 0, 3] := by decide

lemma aj_032_210 : adj ![0, 3, 2] ![2, 1, 0] := by decide

lemma aj_032_211 : adj ![0, 3, 2] ![2, 1, 1] := by decide

lemma aj_032_212 : ¬ adj ![0, 3, 2] ![2, 1, 2] := by decide

lemma aj_032_213 : adj ![0, 3, 2] ![2, 1, 3] := by decide

lemma aj_032_220 : ¬ adj ![0, 3, 2] ![2, 2, 0] := by decide

lemma aj_032_221 : ¬ adj ![0, 3, 2] ![2, 2, 1] := by decide

lemma aj_032_222 : ¬ adj ![0, 3, 2] ![2, 2, 2] := by decide

lemma aj_032_223 : ¬ adj ![0, 3, 2] ![2, 2, 3] := by decide

lemma aj_032_230 : ¬ adj ![0, 3, 2] ![2, 3, 0] := by decide

lemma aj_032_231 : ¬ adj ![0, 3, 2] ![2, 3, 1] := by decide

lemma aj_032_232 : ¬ adj ![0, 3, 2] ![2, 3, 2] := by decide

lemma aj_032_233 : ¬ adj ![0, 3, 2] ![2, 3, 3] := by decide

lemma aj_032_300 : ¬ adj ![0, 3, 2] ![3, 0, 0] := by decide

lemma aj_032_301 : ¬ adj ![0, 3, 2] ![3, 0, 1] := by decide

lemma aj_032_302 : ¬ adj ![0, 3, 2] ![3, 0, 2] := by decide

lemma aj_032_303 : ¬ adj ![0, 3, 2] ![3, 0, 3] := by decide

lemma aj_032_310 : ¬ adj ![0, 3, 2] ![3, 1, 0] := by decide

lemma aj_032_311 : ¬ adj ![0, 3, 2] ![3, 1, 1] := by decide

lemma aj_032_312 : ¬ adj ![0, 3, 2] ![3, 1, 2] := by decide

lemma aj_032_313 : ¬ adj ![0, 3, 2] ![3, 1, 3] := by decide

lemma aj_032_320 : ¬ adj ![0, 3, 2] ![3, 2, 0] := by decide

lemma aj_032_321 : ¬ adj ![0, 3, 2] ![3, 2, 1] := by decide

lemma aj_032_322 : ¬ adj ![0, 3, 2] ![3, 2, 2] := by decide

lemma aj_032_323 : ¬ adj ![0, 3, 2] ![3, 2, 3] := by decide

lemma aj_032_330 : ¬ adj ![0, 3, 2] ![3, 3, 0] := by decide

lemma aj_032_331 : ¬ adj ![0, 3, 2] ![3, 3, 1] := by decide

lemma aj_032_332 : ¬ adj ![0, 3, 2] ![3, 3, 2] := by decide

lemma aj_032_333 : ¬ adj ![0, 3, 2] ![3, 3, 3] := by decide

lemma aj_101_000 : ¬ adj ![1, 0, 1] ![0, 0, 0] := by decide

lemma aj_101_001 : ¬ adj ![1, 0, 1] ![0, 0, 1] := by decide

lemma aj_101_002 : ¬ adj ![1, 0, 1] ![0, 0, 2] := by decide

lemma aj_101_003 : ¬ adj ![1, 0, 1] ![0, 0, 3] := by decide

lemma aj_101_010 : ¬ adj ![1, 0, 1] ![0, 1, 0] := by decide

lemma aj_101_011 : ¬ adj ![1, 0, 1] ![0, 1, 1] := by decide

lemma aj_101_012 : ¬ adj ![1, 0, 1] ![0, 1, 2] := by decide

lemma aj_101_013 : ¬ adj ![1, 0, 1] ![0, 1, 3] := by decide

lemma aj_101_020 : ¬ adj ![1, 0, 1] ![0, 2, 0] := by decide

lemma aj_101_021 : ¬ adj ![1, 0, 1] ![0, 2, 1] := by decide

lemma aj_101_022 : ¬ adj ![1, 0, 1] ![0, 2, 2] := by decide

lemma aj_101_023 : ¬ adj ![1, 0, 1] ![0, 2, 3] := by decide

lemma aj_101_030 : ¬ adj ![1, 0, 1] ![0, 3, 0] := by decide

lemma aj_101_031 : ¬ adj ![1, 0, 1] ![0, 3, 1] := by decide

lemma aj_101_032 : ¬ adj ![1, 0, 1] ![0, 3, 2] := by decide

lemma aj_101_033 : ¬ adj ![1, 0, 1] ![0, 3, 3] := by decide

lemma aj_101_100 : ¬ adj ![1, 0, 1] ![1, 0, 0] := by decide

lemma aj_101_101 : ¬ adj ![1, 0, 1] ![1, 0, 1] := by decide

lemma aj_101_102 : ¬ adj ![1, 0, 1] ![1, 0, 2] := by decide

lemma aj_101_103 : ¬ adj ![1, 0, 1] ![1, 0, 3] := by decide

lemma aj_101_110 : ¬ adj ![1, 0, 1] ![1, 1, 0] := by decide

lemma aj_101_111 : ¬ adj ![1, 0, 1] ![1, 1, 1] := by decide

lemma aj_101_112 : ¬ adj ![1, 0, 1] ![1, 1, 2] := by decide

lemma aj_101_113 : ¬ adj ![1, 0, 1] ![1, 1, 3] := by decide

lemma aj_101_120 : ¬ adj ![1, 0, 1] ![1, 2, 0] := by decide

lemma aj_101_121 : ¬ adj ![1, 0, 1] ![1, 2, 1] := by decide

lemma aj_101_122 : ¬ adj ![1, 0, 1] ![1, 2, 2] := by decide

lemma aj_101_123 : ¬ adj ![1, 0, 1] ![1, 2, 3] := by decide

lemma aj_101_130 : ¬ adj ![1, 0, 1] ![1, 3, 0] := by decide

lemma aj_101_131 : ¬ adj ![1, 0, 1] ![1, 3, 1] := by decide

lemma aj_101_132 : ¬ adj ![1, 0, 1] ![1, 3, 2] := by decide

lemma aj_101_133 : ¬ adj ![1, 0, 1] ![1, 3, 3] := by decide

lemma aj_101_200 : ¬ adj ![1, 0, 1] ![2, 0, 0] := by decide

lemma aj_101_201 : ¬ adj ![1, 0, 1] ![2, 0, 1] := by decide

lemma aj_101_202 : ¬ adj ![1, 0, 1] ![2, 0, 2] := by decide

lemma aj_101_203 : ¬ adj ![1, 0, 1] ![2, 0, 3] := by decide

lemma aj_101_210 : ¬ adj ![1, 0, 1] ![2, 1, 0] := by decide

lemma aj_101_211 : ¬ adj ![1, 0, 1] ![2, 1, 1] := by decide

lemma aj_101_212 : ¬ adj ![1, 0, 1] ![2, 1, 2] := by decide

lemma aj_101_213 : ¬ adj ![1, 0, 1] ![2, 1, 3] := by decide

lemma aj_101_220 : adj ![1, 0, 1] ![2, 2, 0] := by decide

lemma aj_101_221 : ¬ adj ![1, 0, 1] ![2, 2, 1] := by decide

lemma aj_101_222 : adj ![1, 0, 1] ![2, 2, 2] := by decide

lemma aj_101_223 : adj ![1, 0, 1] ![2, 2, 3] := by decide

lemma aj_101_230 : adj ![1, 0, 1] ![2, 3, 0] := by decide

lemma aj_101_231 : ¬ adj ![1, 0, 1] ![2, 3, 1] := by decide

lemma aj_101_232 : adj ![1, 0, 1] ![2, 3, 2] := by decide

lemma aj_101_233 : adj ![1, 0, 1] ![2, 3, 3] := by decide

lemma aj_101_300 : ¬ adj ![1, 0, 1] ![3, 0, 0] := by decide

lemma aj_101_301 : ¬ adj ![1, 0, 1] ![3, 0, 1] := by decide

lemma aj_101_302 : ¬ adj ![1, 0, 1] ![3, 0, 2] := by decide

lemma aj_101_303 : ¬ adj ![1, 0, 1] ![3, 0, 3] := by decide

lemma aj_101_310 : ¬ adj ![1, 0, 1] ![3, 1, 0] := by decide

lemma aj_101_311 : ¬ adj ![1, 0, 1] ![3, 1, 1] := by decide

lemma aj_101_312 : ¬ adj ![1, 0, 1] ![3, 1, 2] := by decide

lemma aj_101_313 : ¬ adj ![1, 0, 1] ![3, 1, 3] := by decide

lemma aj_101_320 : adj ![1, 0, 1] ![3, 2, 0] := by decide

lemma aj_101_321 : ¬ adj ![1, 0, 1] ![3, 2, 1] := by decide

lemma aj_101_322 : adj ![1, 0, 1] ![3, 2, 2] := by decide

lemma aj_101_323 : adj ![1, 0, 1] ![3, 2, 3] := by decide

lemma aj_101_330 : adj ![1, 0, 1] ![3, 3, 0] := by decide

lemma aj_101_331 : ¬ adj ![1, 0, 1] ![3, 3, 1] := by decide

lemma aj_101_332 : adj ![1, 0, 1] ![3, 3, 2] := by decide

lemma aj_101_333 : adj ![1, 0, 1] ![3, 3, 3] := by decide

lemma aj_102_000 : ¬ adj ![1, 0, 2] ![0, 0, 0] := by decide

lemma aj_102_001 : ¬ adj ![1, 0, 2] ![0, 0, 1] := by decide

lemma aj_102_002 : ¬ adj ![1, 0, 2] ![0, 0, 2] := by decide

lemma aj_102_003 : ¬ adj ![1, 0, 2] ![0, 0, 3] := by decide

lemma aj_102_010 : ¬ adj ![1, 0, 2] ![0, 1, 0] := by decide

lemma aj_102_011 : ¬ adj ![1, 0, 2] ![0, 1, 1] := by decide

lemma aj_102_012 : ¬ adj ![1, 0, 2] ![0, 1, 2] := by decide

lemma aj_102_013 : ¬ adj ![1, 0, 2] ![0, 1, 3] := by decide

lemma aj_102_020 : ¬ adj ![1, 0, 2] ![0, 2, 0] := by decide

lemma aj_102_021 : ¬ adj ![1, 0, 2] ![0, 2, 1] := by decide

lemma aj_102_022 : ¬ adj ![1, 0, 2] ![0, 2, 2] := by decide

lemma aj_102_023 : ¬ adj ![1, 0, 2] ![0, 2, 3] := by decide

lemma aj_102_030 : ¬ adj ![1, 0, 2] ![0, 3, 0] := by decide

lemma aj_102_031 : ¬ adj ![1, 0, 2] ![0, 3, 1] := by decide

lemma aj_102_032 : ¬ adj ![1, 0, 2] ![0, 3, 2] := by decide

lemma aj_102_033 : ¬ adj ![1, 0, 2] ![0, 3, 3] := by decide

lemma aj_102_100 : ¬ adj ![1, 0, 2] ![1, 0, 0] := by decide

lemma aj_102_101 : ¬ adj ![1, 0, 2] ![1, 0, 1] := by decide

lemma aj_102_102 : ¬ adj ![1, 0, 2] ![1, 0, 2] := by decide

lemma aj_102_103 : ¬ adj ![1, 0, 2] ![1, 0, 3] := by decide

lemma aj_102_110 : ¬ adj ![1, 0, 2] ![1, 1, 0] := by decide

lemma aj_102_111 : ¬ adj ![1, 0, 2] ![1, 1, 1] := by decide

lemma aj_102_112 : ¬ adj ![1, 0, 2] ![1, 1, 2] := by decide

lemma aj_102_113 : ¬ adj ![1, 0, 2] ![1, 1, 3] := by decide

lemma aj_102_120 : ¬ adj ![1, 0, 2] ![1, 2, 0] := by decide

lemma aj_102_121 : ¬ adj ![1, 0, 2] ![1, 2, 1] := by decide

lemma aj_102_122 : ¬ adj ![1, 0, 2] ![1, 2, 2] := by decide

lemma aj_102_123 : ¬ adj ![1, 0, 2] ![1, 2, 3] := by decide

lemma aj_102_130 : ¬ adj ![1, 0, 2] ![1, 3, 0] := by decide

lemma aj_102_131 : ¬ adj ![1, 0, 2] ![1, 3, 1] := by decide

lemma aj_102_132 : ¬ adj ![1, 0, 2] ![1, 3, 2] := by decide

lemma aj_102_133 : ¬ adj ![1, 0, 2] ![1, 3, 3] := by decide

lemma aj_102_200 : ¬ adj ![1, 0, 2] ![2, 0, 0] := by decide

lemma aj_102_201 : ¬ adj ![1, 0, 2] ![2, 0, 1] := by decide

lemma aj_102_202 : ¬ adj ![1, 0, 2] ![2, 0, 2] := by decide

lemma aj_102_203 : ¬ adj ![1, 0, 2] ![2, 0, 3] := by decide

lemma aj_102_210 : adj ![1, 0, 2] ![2, 1, 0] := by decide

lemma aj_102_211 : adj ![1, 0, 2] ![2, 1, 1] := by decide

lemma aj_102_212 : ¬ adj ![1, 0, 2] ![2, 1, 2] := by decide

lemma aj_102_213 : adj ![1, 0, 2] ![2, 1, 3] := by decide

lemma aj_102_220 : ¬ adj ![1, 0, 2] ![2, 2, 0] := by decide

lemma aj_102_221 : ¬ adj ![1, 0, 2] ![2, 2, 1] := by decide

lemma aj_102_222 : ¬ adj ![1, 0, 2] ![2, 2, 2] := by decide

lemma aj_102_223 : ¬ adj ![1, 0, 2] ![2, 2, 3] := by decide

lemma aj_102_230 : adj ![1, 0, 2] ![2, 3, 0] := by decide

lemma aj_102_231 : adj ![1, 0, 2] ![2, 3, 1] := by decide

lemma aj_102_232 : ¬ adj ![1, 0, 2] ![2, 3, 2] := by decide

lemma aj_102_233 : adj ![1, 0, 2] ![2, 3, 3] := by decide

lemma aj_102_300 : ¬ adj ![1, 0, 2] ![3, 0, 0] := by decide

lemma aj_102_301 : ¬ adj ![1, 0, 2] ![3, 0, 1] := by decide

lemma aj_102_302 : ¬ adj ![1, 0, 2] ![3, 0, 2] := by decide

lemma aj_102_303 : ¬ adj ![1, 0, 2] ![3, 0, 3] := by decide

lemma aj_102_310 : adj ![1, 0, 2] ![3, 1, 0] := by decide

lemma aj_102_311 : adj ![1, 0, 2] ![3, 1, 1] := by decide

lemma aj_102_312 : ¬ adj ![1, 0, 2] ![3, 1, 2] := by decide

lemma aj_102_313 : adj ![1, 0, 2] ![3, 1, 3] := by decide

lemma aj_102_320 : ¬ adj ![1, 0, 2] ![3, 2, 0] := by decide

lemma aj_102_321 : ¬ adj ![1, 0, 2] ![3, 2, 1] := by decide

lemma aj_102_322 : ¬ adj ![1, 0, 2] ![3, 2, 2] := by decide

lemma aj_102_323 : ¬ adj ![1, 0, 2] ![3, 2, 3] := by decide

lemma aj_102_330 : adj ![1, 0, 2] ![3, 3, 0] := by decide

lemma aj_102_331 : adj ![1, 0, 2] ![3, 3, 1] := by decide

lemma aj_102_332 : ¬ adj ![1, 0, 2] ![3, 3, 2] := by decide

lemma aj_102_333 : adj ![1, 0, 2] ![3, 3, 3] := by decide

lemma aj_103_000 : ¬ adj ![1, 0, 3] ![0, 0, 0] := by decide

lemma aj_103_001 : ¬ adj ![1, 0, 3] ![0, 0, 1] := by decide

lemma aj_103_002 : ¬ adj ![1, 0, 3] ![0, 0, 2] := by decide

lemma aj_103_003 : ¬ adj ![1, 0, 3] ![0, 0, 3] := by decide

lemma aj_103_010 : ¬ adj ![1, 0, 3] ![0, 1, 0] := by decide

lemma aj_103_011 : ¬ adj ![1, 0, 3] ![0, 1, 1] := by decide

lemma aj_103_012 : ¬ adj ![1, 0, 3] ![0, 1, 2] := by decide

lemma aj_103_013 : ¬ adj ![1, 0, 3] ![0, 1, 3] := by decide

lemma aj_103_020 : ¬ adj ![1, 0, 3] ![0, 2, 0] := by decide

lemma aj_103_021 : ¬ adj ![1, 0, 3] ![0, 2, 1] := by decide

lemma aj_103_022 : ¬ adj ![1, 0, 3] ![0, 2, 2] := by decide

lemma aj_103_023 : ¬ adj ![1, 0, 3] ![0, 2, 3] := by decide

lemma aj_103_030 : ¬ adj ![1, 0, 3] ![0, 3, 0] := by decide

lemma aj_103_031 : ¬ adj ![1, 0, 3] ![0, 3, 1] := by decide

lemma aj_103_032 : ¬ adj ![1, 0, 3] ![0, 3, 2] := by decide

lemma aj_103_033 : ¬ adj ![1, 0, 3] ![0, 3, 3] := by decide

lemma aj_103_100 : ¬ adj ![1, 0, 3] ![1, 0, 0] := by decide

lemma aj_103_101 : ¬ adj ![1, 0, 3] ![1, 0, 1] := by decide

lemma aj_103_102 : ¬ adj ![1, 0, 3] ![1, 0, 2] := by decide

lemma aj_103_103 : ¬ adj ![1, 0, 3] ![1, 0, 3] := by decide

lemma aj_103_110 : ¬ adj ![1, 0, 3] ![1, 1, 0] := by decide

lemma aj_103_111 : ¬ adj ![1, 0, 3] ![1, 1, 1] := by decide

lemma aj_103_112 : ¬ adj ![1, 0, 3] ![1, 1, 2] := by decide

lemma aj_103_113 : ¬ adj ![1, 0, 3] ![1, 1, 3] := by decide

lemma aj_103_120 : ¬ adj ![1, 0, 3] ![1, 2, 0] := by decide

lemma aj_103_121 : ¬ adj ![1, 0, 3] ![1, 2, 1] := by decide

lemma aj_103_122 : ¬ adj ![1, 0, 3] ![1, 2, 2] := by decide

lemma aj_103_123 : ¬ adj ![1, 0, 3] ![1, 2, 3] := by decide

lemma aj_103_130 : ¬ adj ![1, 0, 3] ![1, 3, 0] := by decide

lemma aj_103_131 : ¬ adj ![1, 0, 3] ![1, 3, 1] := by decide

lemma aj_103_132 : ¬ adj ![1, 0, 3] ![1, 3, 2] := by decide

lemma aj_103_133 : ¬ adj ![1, 0, 3] ![1, 3, 3] := by decide

lemma aj_103_200 : ¬ adj ![1, 0, 3] ![2, 0, 0] := by decide

lemma aj_103_201 : ¬ adj ![1, 0, 3] ![2, 0, 1] := by decide

lemma aj_103_202 : ¬ adj ![1, 0, 3] ![2, 0, 2] := by decide

lemma aj_103_203 : ¬ adj ![1, 0, 3] ![2, 0, 3] := by decide

lemma aj_103_210 : adj ![1, 0, 3] ![2, 1, 0] := by decide

lemma aj_103_211 : adj ![1, 0, 3] ![2, 1, 1] := by decide

lemma aj_103_212 : adj ![1, 0, 3] ![2, 1, 2] := by decide

lemma aj_103_213 : ¬ adj ![1, 0, 3] ![2, 1, 3] := by decide

lemma aj_103_220 : adj ![1, 0, 3] ![2, 2, 0] := by decide

lemma aj_103_221 : adj ![1, 0, 3] ![2, 2, 1] := by decide

lemma aj_103_222 : adj ![1, 0, 3] ![2, 2, 2] := by decide

lemma aj_103_223 : ¬ adj ![1, 0, 3] ![2, 2, 3] := by decide

lemma aj_103_230 : ¬ adj ![1, 0, 3] ![2, 3, 0] := by decide

lemma aj_103_231 : ¬ adj ![1, 0, 3] ![2, 3, 1] := by decide

lemma aj_103_232 : ¬ adj ![1, 0, 3] ![2, 3, 2] := by decide

lemma aj_103_233 : ¬ adj ![1, 0, 3] ![2, 3, 3] := by decide

lemma aj_103_300 : ¬ adj ![1, 0, 3] ![3, 0, 0] := by decide

lemma aj_103_301 : ¬ adj ![1, 0, 3] ![3, 0, 1] := by decide

lemma aj_103_302 : ¬ adj ![1, 0, 3] ![3, 0, 2] := by decide

lemma aj_103_303 : ¬ adj ![1, 0, 3] ![3, 0, 3] := by decide

lemma aj_103_310 : adj ![1, 0, 3] ![3, 1, 0] := by decide

lemma aj_103_311 : adj ![1, 0, 3] ![3, 1, 1] := by decide

lemma aj_103_312 : adj ![1, 0, 3] ![3, 1, 2] := by decide

lemma aj_103_313 : ¬ adj ![1, 0, 3] ![3, 1, 3] := by decide

lemma aj_103_320 : adj ![1, 0, 3] ![3, 2, 0] := by decide

lemma aj_103_321 : adj ![1, 0, 3] ![3, 2, 1] := by decide

lemma aj_103_322 : adj ![1, 0, 3] ![3, 2, 2] := by decide

lemma aj_103_323 : ¬ adj ![1, 0, 3] ![3, 2, 3] := by decide

lemma aj_103_330 : ¬ adj ![1, 0, 3] ![3, 3, 0] := by decide

lemma aj_103_331 : ¬ adj ![1, 0, 3] ![3, 3, 1] := by decide

lemma aj_103_332 : ¬ adj ![1, 0, 3] ![3, 3, 2] := by decide

lemma aj_103_333 : ¬ adj ![1, 0, 3] ![3, 3, 3] := by decide

lemma aj_120_000 : ¬ adj ![1, 2, 0] ![0, 0, 0] := by decide

lemma aj_120_001 : ¬ adj ![1, 2, 0] ![0, 0, 1] := by decide

lemma aj_120_002 : ¬ adj ![1, 2, 0] ![0, 0, 2] := by decide

lemma aj_120_003 : ¬ adj ![1, 2, 0] ![0, 0, 3] := by decide

lemma aj_120_010 : ¬ adj ![1, 2, 0] ![0, 1, 0] := by decide

lemma aj_120_011 : adj ![1, 2, 0] ![0, 1, 1] := by decide

lemma aj_120_012 : adj ![1, 2, 0] ![0, 1, 2] := by decide

lemma aj_120_013 : adj ![1, 2, 0] ![0, 1, 3] := by decide

lemma aj_120_020 : ¬ adj ![1, 2, 0] ![0, 2, 0] := by decide

lemma aj_120_021 : ¬ adj ![1, 2, 0] ![0, 2, 1] := by decide

lemma aj_120_022 : ¬ adj ![1, 2, 0] ![0, 2, 2] := by decide

lemma aj_120_023 : ¬ adj ![1, 2, 0] ![0, 2, 3] := by decide

lemma aj_120_030 : ¬ adj ![1, 2, 0] ![0, 3, 0] := by decide

lemma aj_120_031 : adj ![1, 2, 0] ![0, 3, 1] := by decide

lemma aj_120_032 : adj ![1, 2, 0] ![0, 3, 2] := by decide

lemma aj_120_033 : adj ![1, 2, 0] ![0, 3, 3] := by decide

lemma aj_120_100 : ¬ adj ![1, 2, 0] ![1, 0, 0] := by decide

lemma aj_120_101 : ¬ adj ![1, 2, 0] ![1, 0, 1] := by decide

lemma aj_120_102 : ¬ adj ![1, 2, 0] ![1, 0, 2] := by decide

lemma aj_120_103 : ¬ adj ![1, 2, 0] ![1, 0, 3] := by decide

lemma aj_120_110 : ¬ adj ![1, 2, 0] ![1, 1, 0] := by decide

lemma aj_120_111 : ¬ adj ![1, 2, 0] ![1, 1, 1] := by decide

lemma aj_120_112 : ¬ adj ![1, 2, 0] ![1, 1, 2] := by decide

lemma aj_120_113 : ¬ adj ![1, 2, 0] ![1, 1, 3] := by decide

lemma aj_120_120 : ¬ adj ![1, 2, 0] ![1, 2, 0] := by decide

lemma aj_120_121 : ¬ adj ![1, 2, 0] ![1, 2, 1] := by decide

lemma aj_120_122 : ¬ adj ![1, 2, 0] ![1, 2, 2] := by decide

lemma aj_120_123 : ¬ adj ![1, 2, 0] ![1, 2, 3] := by decide

lemma aj_120_130 : ¬ adj ![1, 2, 0] ![1, 3, 0] := by decide

lemma aj_120_131 : ¬ adj ![1, 2, 0] ![1, 3, 1] := by decide

lemma aj_120_132 : ¬ adj ![1, 2, 0] ![1, 3, 2] := by decide

lemma aj_120_133 : ¬ adj ![1, 2, 0] ![1, 3, 3] := by decide

lemma aj_120_200 : ¬ adj ![1, 2, 0] ![2, 0, 0] := by decide

lemma aj_120_201 : ¬ adj ![1, 2, 0] ![2, 0, 1] := by decide

lemma aj_120_202 : ¬ adj ![1, 2, 0] ![2, 0, 2] := by decide

lemma aj_120_203 : ¬ adj ![1, 2, 0] ![2, 0, 3] := by decide

lemma aj_120_210 : ¬ adj ![1, 2, 0] ![2, 1, 0] := by decide

lemma aj_120_211 : ¬ adj ![1, 2, 0] ![2, 1, 1] := by decide

lemma aj_120_212 : ¬ adj ![1, 2, 0] ![2, 1, 2] := by decide

lemma aj_120_213 : ¬ adj ![1, 2, 0] ![2, 1, 3] := by decide

lemma aj_120_220 : ¬ adj ![1, 2, 0] ![2, 2, 0] := by decide

lemma aj_120_221 : ¬ adj ![1, 2, 0] ![2, 2, 1] := by decide

lemma aj_120_222 : ¬ adj ![1, 2, 0] ![2, 2, 2] := by decide

lemma aj_120_223 : ¬ adj ![1, 2, 0] ![2, 2, 3] := by decide

lemma aj_120_230 : ¬ adj ![1, 2, 0] ![2, 3, 0] := by decide

lemma aj_120_231 : ¬ adj ![1, 2, 0] ![2, 3, 1] := by decide

lemma aj_120_232 : ¬ adj ![1, 2, 0] ![2, 3, 2] := by decide

lemma aj_120_233 : ¬ adj ![1, 2, 0] ![2, 3, 3] := by decide

lemma aj_120_300 : ¬ adj ![1, 2, 0] ![3, 0, 0] := by decide

lemma aj_120_301 : ¬ adj ![1, 2, 0] ![3, 0, 1] := by decide

lemma aj_120_302 : ¬ adj ![1, 2, 0] ![3, 0, 2] := by decide

lemma aj_120_303 : ¬ adj ![1, 2, 0] ![3, 0, 3] := by decide

lemma aj_120_310 : ¬ adj ![1, 2, 0] ![3, 1, 0] := by decide

lemma aj_120_311 : adj ![1, 2, 0] ![3, 1, 1] := by decide

lemma aj_120_312 : adj ![1, 2, 0] ![3, 1, 2] := by decide

lemma aj_120_313 : adj ![1, 2, 0] ![3, 1, 3] := by decide

lemma aj_120_320 : ¬ adj ![1, 2, 0] ![3, 2, 0] := by decide

lemma aj_120_321 : ¬ adj ![1, 2, 0] ![3, 2, 1] := by decide

lemma aj_120_322 : ¬ adj ![1, 2, 0] ![3, 2, 2] := by decide

lemma aj_120_323 : ¬ adj ![1, 2, 0] ![3, 2, 3] := by decide

lemma aj_120_330 : ¬ adj ![1, 2, 0] ![3, 3, 0] := by decide

lemma aj_120_331 : adj ![1, 2, 0] ![3, 3, 1] := by decide

lemma aj_120_332 : adj ![1, 2, 0] ![3, 3, 2] := by decide

lemma aj_120_333 : adj ![1, 2, 0] ![3, 3, 3] := by decide

lemma aj_121_000 : adj ![1, 2, 1] ![0, 0, 0] := by decide

lemma aj_121_001 : ¬ adj ![1, 2, 1] ![0, 0, 1] := by decide

lemma aj_121_002 : adj ![1, 2, 1] ![0, 0, 2] := by decide

lemma aj_121_003 : adj ![1, 2, 1] ![0, 0, 3] := by decide

lemma aj_121_010 : ¬ adj ![1, 2, 1] ![0, 1, 0] := by decide

lemma aj_121_011 : ¬ adj ![1, 2, 1] ![0, 1, 1] := by decide

lemma aj_121_012 : ¬ adj ![1, 2, 1] ![0, 1, 2] := by decide

lemma aj_121_013 : ¬ adj ![1, 2, 1] ![0, 1, 3] := by decide

lemma aj_121_020 : ¬ adj ![1, 2, 1] ![0, 2, 0] := by decide

lemma aj_121_021 : ¬ adj ![1, 2, 1] ![0, 2, 1] := by decide

lemma aj_121_022 : ¬ adj ![1, 2, 1] ![0, 2, 2] := by decide

lemma aj_121_023 : ¬ adj ![1, 2, 1] ![0, 2, 3] := by decide

lemma aj_121_030 : adj ![1, 2, 1] ![0, 3, 0] := by decide

lemma aj_121_031 : ¬ adj ![1, 2, 1] ![0, 3, 1] := by decide

lemma aj_121_032 : adj ![1, 2, 1] ![0, 3, 2] := by decide

lemma aj_121_033 : adj ![1, 2, 1] ![0, 3, 3] := by decide

lemma aj_121_100 : ¬ adj ![1, 2, 1] ![1, 0, 0] := by decide

lemma aj_121_101 : ¬ adj ![1, 2, 1] ![1, 0, 1] := by decide

lemma aj_121_102 : ¬ adj ![1, 2, 1] ![1, 0, 2] := by decide

lemma aj_121_103 : ¬ adj ![1, 2, 1] ![1, 0, 3] := by decide

lemma aj_121_110 : ¬ adj ![1, 2, 1] ![1, 1, 0] := by decide

lemma aj_121_111 : ¬ adj ![1, 2, 1] ![1, 1, 1] := by decide

lemma aj_121_112 : ¬ adj ![1, 2, 1] ![1, 1, 2] := by decide

lemma aj_121_113 : ¬ adj ![1, 2, 1] ![1, 1, 3] := by decide

lemma aj_121_120 : ¬ adj ![1, 2, 1] ![1, 2, 0] := by decide

lemma aj_121_121 : ¬ adj ![1, 2, 1] ![1, 2, 1] := by decide

lemma aj_121_122 : ¬ adj ![1, 2, 1] ![1, 2, 2] := by decide

lemma aj_121_123 : ¬ adj ![1, 2, 1] ![1, 2, 3] := by decide

lemma aj_121_130 : ¬ adj ![1, 2, 1] ![1, 3, 0] := by decide

lemma aj_121_131 : ¬ adj ![1, 2, 1] ![1, 3, 1] := by decide

lemma aj_121_132 : ¬ adj ![1, 2, 1] ![1, 3, 2] := by decide

lemma aj_121_133 : ¬ adj ![1, 2, 1] ![1, 3, 3] := by decide

lemma aj_121_200 : ¬ adj ![1, 2, 1] ![2, 0, 0] := by decide

lemma aj_121_201 : ¬ adj ![1, 2, 1] ![2, 0, 1] := by decide

lemma aj_121_202 : ¬ adj ![1, 2, 1] ![2, 0, 2] := by decide

lemma aj_121_203 : ¬ adj ![1, 2, 1] ![2, 0, 3] := by decide

lemma aj_121_210 : ¬ adj ![1, 2, 1] ![2, 1, 0] := by decide

lemma aj_121_211 : ¬ adj ![1, 2, 1] ![2, 1, 1] := by decide

lemma aj_121_212 : ¬ adj ![1, 2, 1] ![2, 1, 2] := by decide

lemma aj_121_213 : ¬ adj ![1, 2, 1] ![2, 1, 3] := by decide

lemma aj_121_220 : ¬ adj ![1, 2, 1] ![2, 2, 0] := by decide

lemma aj_121_221 : ¬ adj ![1, 2, 1] ![2, 2, 1] := by decide

lemma aj_121_222 : ¬ adj ![1, 2, 1] ![2, 2, 2] := by decide

lemma aj_121_223 : ¬ adj ![1, 2, 1] ![2, 2, 3] := by decide

lemma aj_121_230 : ¬ adj ![1, 2, 1] ![2, 3, 0] := by decide

lemma aj_121_231 : ¬ adj ![1, 2, 1] ![2, 3, 1] := by decide

lemma aj_121_232 : ¬ adj ![1, 2, 1] ![2, 3, 2] := by decide

lemma aj_121_233 : ¬ adj ![1, 2, 1] ![2, 3, 3] := by decide

lemma aj_121_300 : adj ![1, 2, 1] ![3, 0, 0] := by decide

lemma aj_121_301 : ¬ adj ![1, 2, 1] ![3, 0, 1] := by decide

lemma aj_121_302 : adj ![1, 2, 1] ![3, 0, 2] := by decide

lemma aj_121_303 : adj ![1, 2, 1] ![3, 0, 3] := by decide

lemma aj_121_310 : ¬ adj ![1, 2, 1] ![3, 1, 0] := by decide

lemma aj_121_311 : ¬ adj ![1, 2, 1] ![3, 1, 1] := by decide

lemma aj_121_312 : ¬ adj ![1, 2, 1] ![3, 1, 2] := by decide

lemma aj_121_313 : ¬ adj ![1, 2, 1] ![3, 1, 3] := by decide

lemma aj_121_320 : ¬ adj ![1, 2, 1] ![3, 2, 0] := by decide

lemma aj_121_321 : ¬ adj ![1, 2, 1] ![3, 2, 1] := by decide

lemma aj_121_322 : ¬ adj ![1, 2, 1] ![3, 2, 2] := by decide

lemma aj_121_323 : ¬ adj ![1, 2, 1] ![3, 2, 3] := by decide

lemma aj_121_330 : adj ![1, 2, 1] ![3, 3, 0] := by decide

lemma aj_121_331 : ¬ adj ![1, 2, 1] ![3, 3, 1] := by decide

lemma aj_121_332 : adj ![1, 2, 1] ![3, 3, 2] := by decide

lemma aj_121_333 : adj ![1, 2, 1] ![3, 3, 3] := by decide

lemma aj_123_000 : adj ![1, 2, 3] ![0, 0, 0] := by decide

lemma aj_123_001 : adj ![1, 2, 3] ![0, 0, 1] := by decide

lemma aj_123_002 : adj ![1, 2, 3] ![0, 0, 2] := by decide

lemma aj_123_003 : ¬ adj ![1, 2, 3] ![0, 0, 3] := by decide

lemma aj_123_010 : adj ![1, 2, 3] ![0, 1, 0] := by decide

lemma aj_123_011 : adj ![1, 2, 3] ![0, 1, 1] := by decide

lemma aj_123_012 : adj ![1, 2, 3] ![0, 1, 2] := by decide

lemma aj_123_013 : ¬ adj ![1, 2, 3] ![0, 1, 3] := by decide

lemma aj_123_020 : ¬ adj ![1, 2, 3] ![0, 2, 0] := by decide

lemma aj_123_021 : ¬ adj ![1, 2, 3] ![0, 2, 1] := by decide

lemma aj_123_022 : ¬ adj ![1, 2, 3] ![0, 2, 2] := by decide

lemma aj_123_023 : ¬ adj ![1, 2, 3] ![0, 2, 3] := by decide

lemma aj_123_030 : ¬ adj ![1, 2, 3] ![0, 3, 0] := by decide

lemma aj_123_031 : ¬ adj ![1, 2, 3] ![0, 3, 1] := by decide

lemma aj_123_032 : ¬ adj ![1, 2, 3] ![0, 3, 2] := by decide

lemma aj_123_033 : ¬ adj ![1, 2, 3] ![0, 3, 3] := by decide

lemma aj_123_100 : ¬ adj ![1, 2, 3] ![1, 0, 0] := by decide

lemma aj_123_101 : ¬ adj ![1, 2, 3] ![1, 0, 1] := by decide

lemma aj_123_102 : ¬ adj ![1, 2, 3] ![1, 0, 2] := by decide

lemma aj_123_103 : ¬ adj ![1, 2, 3] ![1, 0, 3] := by decide

lemma aj_123_110 : ¬ adj ![1, 2, 3] ![1, 1, 0] := by decide

lemma aj_123_111 : ¬ adj ![1, 2, 3] ![1, 1, 1] := by decide

lemma aj_123_112 : ¬ adj ![1, 2, 3] ![1, 1, 2] := by decide

lemma aj_123_113 : ¬ adj ![1, 2, 3] ![1, 1, 3] := by decide

lemma aj_123_120 : ¬ adj ![1, 2, 3] ![1, 2, 0] := by decide

lemma aj_123_121 : ¬ adj ![1, 2, 3] ![1, 2, 1] := by decide

lemma aj_123_122 : ¬ adj ![1, 2, 3] ![1, 2, 2] := by decide

lemma aj_123_123 : ¬ adj ![1, 2, 3] ![1, 2, 3] := by decide

lemma aj_123_130 : ¬ adj ![1, 2, 3] ![1, 3, 0] := by decide

lemma aj_123_131 : ¬ adj ![1, 2, 3] ![1, 3, 1] := by decide

lemma aj_123_132 : ¬ adj ![1, 2, 3] ![1, 3, 2] := by decide

lemma aj_123_133 : ¬ adj ![1, 2, 3] ![1, 3, 3] := by decide

lemma aj_123_200 : ¬ adj ![1, 2, 3] ![2, 0, 0] := by decide

lemma aj_123_201 : ¬ adj ![1, 2, 3] ![2, 0, 1] := by decide

lemma aj_123_202 : ¬ adj ![1, 2, 3] ![2, 0, 2] := by decide

lemma aj_123_203 : ¬ adj ![1, 2, 3] ![2, 0, 3] := by decide

lemma aj_123_210 : ¬ adj ![1, 2, 3] ![2, 1, 0] := by decide

lemma aj_123_211 : ¬ adj ![1, 2, 3] ![2, 1, 1] := by decide

lemma aj_123_212 : ¬ adj ![1, 2, 3] ![2, 1, 2] := by decide

lemma aj_123_213 : ¬ adj ![1, 2, 3] ![2, 1, 3] := by decide

lemma aj_123_220 : ¬ adj ![1, 2, 3] ![2, 2, 0] := by decide

lemma aj_123_221 : ¬ adj ![1, 2, 3] ![2, 2, 1] := by decide

lemma aj_123_222 : ¬ adj ![1, 2, 3] ![2, 2, 2] := by decide

lemma aj_123_223 : ¬ adj ![1, 2, 3] ![2, 2, 3] := by decide

lemma aj_123_230 : ¬ adj ![1, 2, 3] ![2, 3, 0] := by decide

lemma aj_123_231 : ¬ adj ![1, 2, 3] ![2, 3, 1] := by decide

lemma aj_123_232 : ¬ adj ![1, 2, 3] ![2, 3, 2] := by decide

lemma aj_123_233 : ¬ adj ![1, 2, 3] ![2, 3, 3] := by decide

lemma aj_123_300 : adj ![1, 2, 3] ![3, 0, 0] := by decide

lemma aj_123_301 : adj ![1, 2, 3] ![3, 0, 1] := by decide

lemma aj_123_302 : adj ![1, 2, 3] ![3, 0, 2] := by decide

lemma aj_123_303 : ¬ adj ![1, 2, 3] ![3, 0, 3] := by decide

lemma aj_123_310 : adj ![1, 2, 3] ![3, 1, 0] := by decide

lemma aj_123_311 : adj ![1, 2, 3] ![3, 1, 1] := by decide

lemma aj_123_312 : adj ![1, 2, 3] ![3, 1, 2] := by decide

lemma aj_123_313 : ¬ adj ![1, 2, 3] ![3, 1, 3] := by decide

lemma aj_123_320 : ¬ adj ![1, 2, 3] ![3, 2, 0] := by decide

lemma aj_123_321 : ¬ adj ![1, 2, 3] ![3, 2, 1] := by decide

lemma aj_123_322 : ¬ adj ![1, 2, 3] ![3, 2, 2] := by decide

lemma aj_123_323 : ¬ adj ![1, 2, 3] ![3, 2, 3] := by decide

lemma aj_123_330 : ¬ adj ![1, 2, 3] ![3, 3, 0] := by decide

lemma aj_123_331 : ¬ adj ![1, 2, 3] ![3, 3, 1] := by decide

lemma aj_123_332 : ¬ adj ![1, 2, 3] ![3, 3, 2] := by decide

lemma aj_123_333 : ¬ adj ![1, 2, 3] ![3, 3, 3] := by decide

lemma aj_130_000 : ¬ adj ![1, 3, 0] ![0, 0, 0] := by decide

lemma aj_130_001 : ¬ adj ![1, 3, 0] ![0, 0, 1] := by decide

lemma aj_130_002 : ¬ adj ![1, 3, 0] ![0, 0, 2] := by decide

lemma aj_130_003 : ¬ adj ![1, 3, 0] ![0, 0, 3] := by decide

lemma aj_130_010 : ¬ adj ![1, 3, 0] ![0, 1, 0] := by decide

lemma aj_130_011 : adj ![1, 3, 0] ![0, 1, 1] := by decide

lemma aj_130_012 : adj ![1, 3, 0] ![0, 1, 2] := by decide

lemma aj_130_013 : adj ![1, 3, 0] ![0, 1, 3] := by decide

lemma aj_130_020 : ¬ adj ![1, 3, 0] ![0, 2, 0] := by decide

lemma aj_130_021 : adj ![1, 3, 0] ![0, 2, 1] := by decide

lemma aj_130_022 : adj ![1, 3, 0] ![0, 2, 2] := by decide

lemma aj_130_023 : adj ![1, 3, 0] ![0, 2, 3] := by decide

lemma aj_130_030 : ¬ adj ![1, 3, 0] ![0, 3, 0] := by decide

lemma aj_130_031 : ¬ adj ![1, 3, 0] ![0, 3, 1] := by decide

lemma aj_130_032 : ¬ adj ![1, 3, 0] ![0, 3, 2] := by decide

lemma aj_130_033 : ¬ adj ![1, 3, 0] ![0, 3, 3] := by decide

lemma aj_130_100 : ¬ adj ![1, 3, 0] ![1, 0, 0] := by decide

lemma aj_130_101 : ¬ adj ![1, 3, 0] ![1, 0, 1] := by decide

lemma aj_130_102 : ¬ adj ![1, 3, 0] ![1, 0, 2] := by decide

lemma aj_130_103 : ¬ adj ![1, 3, 0] ![1, 0, 3] := by decide

lemma aj_130_110 : ¬ adj ![1, 3, 0] ![1, 1, 0] := by decide

lemma aj_130_111 : ¬ adj ![1, 3, 0] ![1, 1, 1] := by decide

lemma aj_130_112 : ¬ adj ![1, 3, 0] ![1, 1, 2] := by decide

lemma aj_130_113 : ¬ adj ![1, 3, 0] ![1, 1, 3] := by decide

lemma aj_130_120 : ¬ adj ![1, 3, 0] ![1, 2, 0] := by decide

lemma aj_130_121 : ¬ adj ![1, 3, 0] ![1, 2, 1] := by decide

lemma aj_130_122 : ¬ adj ![1, 3, 0] ![1, 2, 2] := by decide

lemma aj_130_123 : ¬ adj ![1, 3, 0] ![1, 2, 3] := by decide

lemma aj_130_130 : ¬ adj ![1, 3, 0] ![1, 3, 0] := by decide

lemma aj_130_131 : ¬ adj ![1, 3, 0] ![1, 3, 1] := by decide

lemma aj_130_132 : ¬ adj ![1, 3, 0] ![1, 3, 2] := by decide

lemma aj_130_133 : ¬ adj ![1, 3, 0] ![1, 3, 3] := by decide

lemma aj_130_200 : ¬ adj ![1, 3, 0] ![2, 0, 0] := by decide

lemma aj_130_201 : ¬ adj ![1, 3, 0] ![2, 0, 1] := by decide

lemma aj_130_202 : ¬ adj ![1, 3, 0] ![2, 0, 2] := by decide

lemma aj_130_203 : ¬ adj ![1, 3, 0] ![2, 0, 3] := by decide

lemma aj_130_210 : ¬ adj ![1, 3, 0] ![2, 1, 0] := by decide

lemma aj_130_211 : adj ![1, 3, 0] ![2, 1, 1] := by decide

lemma aj_130_212 : adj ![1, 3, 0] ![2, 1, 2] := by decide

lemma aj_130_213 : adj ![1, 3, 0] ![2, 1, 3] := by decide

lemma aj_130_220 : ¬ adj ![1, 3, 0] ![2, 2, 0] := by decide

lemma aj_130_221 : adj ![1, 3, 0] ![2, 2, 1] := by decide

lemma aj_130_222 : adj ![1, 3, 0] ![2, 2, 2] := by decide

lemma aj_130_223 : adj ![1, 3, 0] ![2, 2, 3] := by decide

lemma aj_130_230 : ¬ adj ![1, 3, 0] ![2, 3, 0] := by decide

lemma aj_130_231 : ¬ adj ![1, 3, 0] ![2, 3, 1] := by decide

lemma aj_130_232 : ¬ adj ![1, 3, 0] ![2, 3, 2] := by decide

lemma aj_130_233 : ¬ adj ![1, 3, 0] ![2, 3, 3] := by decide

lemma aj_130_300 : ¬ adj ![1, 3, 0] ![3, 0, 0] := by decide

lemma aj_130_301 : ¬ adj ![1, 3, 0] ![3, 0, 1] := by decide

lemma aj_130_302 : ¬ adj ![1, 3, 0] ![3, 0, 2] := by decide

lemma aj_130_303 : ¬ adj ![1, 3, 0] ![3, 0, 3] := by decide

lemma aj_130_310 : ¬ adj ![1, 3, 0] ![3, 1, 0] := by decide

lemma aj_130_311 : ¬ adj ![1, 3, 0] ![3, 1, 1] := by decide

lemma aj_130_312 : ¬ adj ![1, 3, 0] ![3, 1, 2] := by decide

lemma aj_130_313 : ¬ adj ![1, 3, 0] ![3, 1, 3] := by decide

lemma aj_130_320 : ¬ adj ![1, 3, 0] ![3, 2, 0] := by decide

lemma aj_130_321 : ¬ adj ![1, 3, 0] ![3, 2, 1] := by decide

lemma aj_130_322 : ¬ adj ![1, 3, 0] ![3, 2, 2] := by decide

lemma aj_130_323 : ¬ adj ![1, 3, 0] ![3, 2, 3] := by decide

lemma aj_130_330 : ¬ adj ![1, 3, 0] ![3, 3, 0] := by decide

lemma aj_130_331 : ¬ adj ![1, 3, 0] ![3, 3, 1] := by decide

lemma aj_130_332 : ¬ adj ![1, 3, 0] ![3, 3, 2] := by decide

lemma aj_130_333 : ¬ adj ![1, 3, 0] ![3, 3, 3] := by decide

lemma aj_131_000 : adj ![1, 3, 1] ![0, 0, 0] := by decide

lemma aj_131_001 : ¬ adj ![1, 3, 1] ![0, 0, 1] := by decide

lemma aj_131_002 : adj ![1, 3, 1] ![0, 0, 2] := by decide

lemma aj_131_003 : adj ![1, 3, 1] ![0, 0, 3] := by decide

lemma aj_131_010 : ¬ adj ![1, 3, 1] ![0, 1, 0] := by decide

lemma aj_131_011 : ¬ adj ![1, 3, 1] ![0, 1, 1] := by decide

lemma aj_131_012 : ¬ adj ![1, 3, 1] ![0, 1, 2] := by decide

lemma aj_131_013 : ¬ adj ![1, 3, 1] ![0, 1, 3] := by decide

lemma aj_131_020 : adj ![1, 3, 1] ![0, 2, 0] := by decide

lemma aj_131_021 : ¬ adj ![1, 3, 1] ![0, 2, 1] := by decide

lemma aj_131_022 : adj ![1, 3, 1] ![0, 2, 2] := by decide

lemma aj_131_023 : adj ![1, 3, 1] ![0, 2, 3] := by decide

lemma aj_131_030 : ¬ adj ![1, 3, 1] ![0, 3, 0] := by decide

lemma aj_131_031 : ¬ adj ![1, 3, 1] ![0, 3, 1] := by decide

lemma aj_131_032 : ¬ adj ![1, 3, 1] ![0, 3, 2] := by decide

lemma aj_131_033 : ¬ adj ![1, 3, 1] ![0, 3, 3] := by decide

lemma aj_131_100 : ¬ adj ![1, 3, 1] ![1, 0, 0] := by decide

lemma aj_131_101 : ¬ adj ![1, 3, 1] ![1, 0, 1] := by decide

lemma aj_131_102 : ¬ adj ![1, 3, 1] ![1, 0, 2] := by decide

lemma aj_131_103 : ¬ adj ![1, 3, 1] ![1, 0, 3] := by decide

lemma aj_131_110 : ¬ adj ![1, 3, 1] ![1, 1, 0] := by decide

lemma aj_131_111 : ¬ adj ![1, 3, 1] ![1, 1, 1] := by decide

lemma aj_131_112 : ¬ adj ![1, 3, 1] ![1, 1, 2] := by decide

lemma aj_131_113 : ¬ adj ![1, 3, 1] ![1, 1, 3] := by decide

lemma aj_131_120 : ¬ adj ![1, 3, 1] ![1, 2, 0] := by decide

lemma aj_131_121 : ¬ adj ![1, 3, 1] ![1, 2, 1] := by decide

lemma aj_131_122 : ¬ adj ![1, 3, 1] ![1, 2, 2] := by decide

lemma aj_131_123 : ¬ adj ![1, 3, 1] ![1, 2, 3] := by decide

lemma aj_131_130 : ¬ adj ![1, 3, 1] ![1, 3, 0] := by decide

lemma aj_131_131 : ¬ adj ![1, 3, 1] ![1, 3, 1] := by decide

lemma aj_131_132 : ¬ adj ![1, 3, 1] ![1, 3, 2] := by decide

lemma aj_131_133 : ¬ adj ![1, 3, 1] ![1, 3, 3] := by decide

lemma aj_131_200 : adj ![1, 3, 1] ![2, 0, 0] := by decide

lemma aj_131_201 : ¬ adj ![1, 3, 1] ![2, 0, 1] := by decide

lemma aj_131_202 : adj ![1, 3, 1] ![2, 0, 2] := by decide

lemma aj_131_203 : adj ![1, 3, 1] ![2, 0, 3] := by decide

lemma aj_131_210 : ¬ adj ![1, 3, 1] ![2, 1, 0] := by decide

lemma aj_131_211 : ¬ adj ![1, 3, 1] ![2, 1, 1] := by decide

lemma aj_131_212 : ¬ adj ![1, 3, 1] ![2, 1, 2] := by decide

lemma aj_131_213 : ¬ adj ![1, 3, 1] ![2, 1, 3] := by decide

lemma aj_131_220 : adj ![1, 3, 1] ![2, 2, 0] := by decide

lemma aj_131_221 : ¬ adj ![1, 3, 1] ![2, 2, 1] := by decide

lemma aj_131_222 : adj ![1, 3, 1] ![2, 2, 2] := by decide

lemma aj_131_223 : adj ![1, 3, 1] ![2, 2, 3] := by decide

lemma aj_131_230 : ¬ adj ![1, 3, 1] ![2, 3, 0] := by decide

lemma aj_131_231 : ¬ adj ![1, 3, 1] ![2, 3, 1] := by decide

lemma aj_131_232 : ¬ adj ![1, 3, 1] ![2, 3, 2] := by decide

lemma aj_131_233 : ¬ adj ![1, 3, 1] ![2, 3, 3] := by decide

lemma aj_131_300 : ¬ adj ![1, 3, 1] ![3, 0, 0] := by decide

lemma aj_131_301 : ¬ adj ![1, 3, 1] ![3, 0, 1] := by decide

lemma aj_131_302 : ¬ adj ![1, 3, 1] ![3, 0, 2] := by decide

lemma aj_131_303 : ¬ adj ![1, 3, 1] ![3, 0, 3] := by decide

lemma aj_131_310 : ¬ adj ![1, 3, 1] ![3, 1, 0] := by decide

lemma aj_131_311 : ¬ adj ![1, 3, 1] ![3, 1, 1] := by decide

lemma aj_131_312 : ¬ adj ![1, 3, 1] ![3, 1, 2] := by decide

lemma aj_131_313 : ¬ adj ![1, 3, 1] ![3, 1, 3] := by decide

lemma aj_131_320 : ¬ adj ![1, 3, 1] ![3, 2, 0] := by decide

lemma aj_131_321 : ¬ adj ![1, 3, 1] ![3, 2, 1] := by decide

lemma aj_131_322 : ¬ adj ![1, 3, 1] ![3, 2, 2] := by decide

lemma aj_131_323 : ¬ adj ![1, 3, 1] ![3, 2, 3] := by decide

lemma aj_131_330 : ¬ adj ![1, 3, 1] ![3, 3, 0] := by decide

lemma aj_131_331 : ¬ adj ![1, 3, 1] ![3, 3, 1] := by decide

lemma aj_131_332 : ¬ adj ![1, 3, 1] ![3, 3, 2] := by decide

lemma aj_131_333 : ¬ adj ![1, 3, 1] ![3, 3, 3] := by decide

lemma aj_132_000 : adj ![1, 3, 2] ![0, 0, 0] := by decide

lemma aj_132_001 : adj ![1, 3, 2] ![0, 0, 1] := by decide

lemma aj_132_002 : ¬ adj ![1, 3, 2] ![0, 0, 2] := by decide

lemma aj_132_003 : adj ![1, 3, 2] ![0, 0, 3] := by decide

lemma aj_132_010 : adj ![1, 3, 2] ![0, 1, 0] := by decide

lemma aj_132_011 : adj ![1, 3, 2] ![0, 1, 1] := by decide

lemma aj_132_012 : ¬ adj ![1, 3, 2] ![0, 1, 2] := by decide

lemma aj_132_013 : adj ![1, 3, 2] ![0, 1, 3] := by decide

lemma aj_132_020 : ¬ adj ![1, 3, 2] ![0, 2, 0] := by decide

lemma aj_132_021 : ¬ adj ![1, 3, 2] ![0, 2, 1] := by decide

lemma aj_132_022 : ¬ adj ![1, 3, 2] ![0, 2, 2] := by decide

lemma aj_132_023 : ¬ adj ![1, 3, 2] ![0, 2, 3] := by decide

lemma aj_132_030 : ¬ adj ![1, 3, 2] ![0, 3, 0] := by decide

lemma aj_132_031 : ¬ adj ![1, 3, 2] ![0, 3, 1] := by decide

lemma aj_132_032 : ¬ adj ![1, 3, 2] ![0, 3, 2] := by decide

lemma aj_132_033 : ¬ adj ![1, 3, 2] ![0, 3, 3] := by decide

lemma aj_132_100 : ¬ adj ![1, 3, 2] ![1, 0, 0] := by decide

lemma aj_132_101 : ¬ adj ![1, 3, 2] ![1, 0, 1] := by decide

lemma aj_132_102 : ¬ adj ![1, 3, 2] ![1, 0, 2] := by decide

lemma aj_132_103 : ¬ adj ![1, 3, 2] ![1, 0, 3] := by decide

lemma aj_132_110 : ¬ adj ![1, 3, 2] ![1, 1, 0] := by decide

lemma aj_132_111 : ¬ adj ![1, 3, 2] ![1, 1, 1] := by decide

lemma aj_132_112 : ¬ adj ![1, 3, 2] ![1, 1, 2] := by decide

lemma aj_132_113 : ¬ adj ![1, 3, 2] ![1, 1, 3] := by decide

lemma aj_132_120 : ¬ adj ![1, 3, 2] ![1, 2, 0] := by decide

lemma aj_132_121 : ¬ adj ![1, 3, 2] ![1, 2, 1] := by decide

lemma aj_132_122 : ¬ adj ![1, 3, 2] ![1, 2, 2] := by decide

lemma aj_132_123 : ¬ adj ![1, 3, 2] ![1, 2, 3] := by decide

lemma aj_132_130 : ¬ adj ![1, 3, 2] ![1, 3, 0] := by decide

lemma aj_132_131 : ¬ adj ![1, 3, 2] ![1, 3, 1] := by decide

lemma aj_132_132 : ¬ adj ![1, 3, 2] ![1, 3, 2] := by decide

lemma aj_132_133 : ¬ adj ![1, 3, 2] ![1, 3, 3] := by decide

lemma aj_132_200 : adj ![1, 3, 2] ![2, 0, 0] := by decide

lemma aj_132_201 : adj ![1, 3, 2] ![2, 0, 1] := by decide

lemma aj_132_202 : ¬ adj ![1, 3, 2] ![2, 0, 2] := by decide

lemma aj_132_203 : adj ![1, 3, 2] ![2, 0, 3] := by decide

lemma aj_132_210 : adj ![1, 3, 2] ![2, 1, 0] := by decide

lemma aj_132_211 : adj ![1, 3, 2] ![2, 1, 1] := by decide

lemma aj_132_212 : ¬ adj ![1, 3, 2] ![2, 1, 2] := by decide

lemma aj_132_213 : adj ![1, 3, 2] ![2, 1, 3] := by decide

lemma aj_132_220 : ¬ adj ![1, 3, 2] ![2, 2, 0] := by decide

lemma aj_132_221 : ¬ adj ![1, 3, 2] ![2, 2, 1] := by decide

lemma aj_132_222 : ¬ adj ![1, 3, 2] ![2, 2, 2] := by decide

lemma aj_132_223 : ¬ adj ![1, 3, 2] ![2, 2, 3] := by decide

lemma aj_132_230 : ¬ adj ![1, 3, 2] ![2, 3, 0] := by decide

lemma aj_132_231 : ¬ adj ![1, 3, 2] ![2, 3, 1] := by decide

lemma aj_132_232 : ¬ adj ![1, 3, 2] ![2, 3, 2] := by decide

lemma aj_132_233 : ¬ adj ![1, 3, 2] ![2, 3, 3] := by decide

lemma aj_132_300 : ¬ adj ![1, 3, 2] ![3, 0, 0] := by decide

lemma aj_132_301 : ¬ adj ![1, 3, 2] ![3, 0, 1] := by decide

lemma aj_132_302 : ¬ adj ![1, 3, 2] ![3, 0, 2] := by decide

lemma aj_132_303 : ¬ adj ![1, 3, 2] ![3, 0, 3] := by decide

lemma aj_132_310 : ¬ adj ![1, 3, 2] ![3, 1, 0] := by decide

lemma aj_132_311 : ¬ adj ![1, 3, 2] ![3, 1, 1] := by decide

lemma aj_132_312 : ¬ adj ![1, 3, 2] ![3, 1, 2] := by decide

lemma aj_132_313 : ¬ adj ![1, 3, 2] ![3, 1, 3] := by decide

lemma aj_132_320 : ¬ adj ![1, 3, 2] ![3, 2, 0] := by decide

lemma aj_132_321 : ¬ adj ![1, 3, 2] ![3, 2, 1] := by decide

lemma aj_132_322 : ¬ adj ![1, 3, 2] ![3, 2, 2] := by decide

lemma aj_132_323 : ¬ adj ![1, 3, 2] ![3, 2, 3] := by decide

lemma aj_132_330 : ¬ adj ![1, 3, 2] ![3, 3, 0] := by decide

lemma aj_132_331 : ¬ adj ![1, 3, 2] ![3, 3, 1] := by decide

lemma aj_132_332 : ¬ adj ![1, 3, 2] ![3, 3, 2] := by decide

lemma aj_132_333 : ¬ adj ![1, 3, 2] ![3, 3, 3] := by decide

lemma aj_201_000 : ¬ adj ![2, 0, 1] ![0, 0, 0] := by decide

lemma aj_201_001 : ¬ adj ![2, 0, 1] ![0, 0, 1] := by decide

lemma aj_201_002 : ¬ adj ![2, 0, 1] ![0, 0, 2] := by decide

lemma aj_201_003 : ¬ adj ![2, 0, 1] ![0, 0, 3] := by decide

lemma aj_201_010 : ¬ adj ![2, 0, 1] ![0, 1, 0] := by decide

lemma aj_201_011 : ¬ adj ![2, 0, 1] ![0, 1, 1] := by decide

lemma aj_201_012 : ¬ adj ![2, 0, 1] ![0, 1, 2] := by decide

lemma aj_201_013 : ¬ adj ![2, 0, 1] ![0, 1, 3] := by decide

lemma aj_201_020 : ¬ adj ![2, 0, 1] ![0, 2, 0] := by decide

lemma aj_201_021 : ¬ adj ![2, 0, 1] ![0, 2, 1] := by decide

lemma aj_201_022 : ¬ adj ![2, 0, 1] ![0, 2, 2] := by decide

lemma aj_201_023 : ¬ adj ![2, 0, 1] ![0, 2, 3] := by decide

lemma aj_201_030 : ¬ adj ![2, 0, 1] ![0, 3, 0] := by decide

lemma aj_201_031 : ¬ adj ![2, 0, 1] ![0, 3, 1] := by decide

lemma aj_201_032 : ¬ adj ![2, 0, 1] ![0, 3, 2] := by decide

lemma aj_201_033 : ¬ adj ![2, 0, 1] ![0, 3, 3] := by decide

lemma aj_201_100 : ¬ adj ![2, 0, 1] ![1, 0, 0] := by decide

lemma aj_201_101 : ¬ adj ![2, 0, 1] ![1, 0, 1] := by decide

lemma aj_201_102 : ¬ adj ![2, 0, 1] ![1, 0, 2] := by decide

lemma aj_201_103 : ¬ adj ![2, 0, 1] ![1, 0, 3] := by decide

lemma aj_201_110 : ¬ adj ![2, 0, 1] ![1, 1, 0] := by decide

lemma aj_201_111 : ¬ adj ![2, 0, 1] ![1, 1, 1] := by decide

lemma aj_201_112 : ¬ adj ![2, 0, 1] ![1, 1, 2] := by decide

lemma aj_201_113 : ¬ adj ![2, 0, 1] ![1, 1, 3] := by decide

lemma aj_201_120 : adj ![2, 0, 1] ![1, 2, 0] := by decide

lemma aj_201_121 : ¬ adj ![2, 0, 1] ![1, 2, 1] := by decide

lemma aj_201_122 : adj ![2, 0, 1] ![1, 2, 2] := by decide

lemma aj_201_123 : adj ![2, 0, 1] ![1, 2, 3] := by decide

lemma aj_201_130 : adj ![2, 0, 1] ![1, 3, 0] := by decide

lemma aj_201_131 : ¬ adj ![2, 0, 1] ![1, 3, 1] := by decide

lemma aj_201_132 : adj ![2, 0, 1] ![1, 3, 2] := by decide

lemma aj_201_133 : adj ![2, 0, 1] ![1, 3, 3] := by decide

lemma aj_201_200 : ¬ adj ![2, 0, 1] ![2, 0, 0] := by decide

lemma aj_201_201 : ¬ adj ![2, 0, 1] ![2, 0, 1] := by decide

lemma aj_201_202 : ¬ adj ![2, 0, 1] ![2, 0, 2] := by decide

lemma aj_201_203 : ¬ adj ![2, 0, 1] ![2, 0, 3] := by decide

lemma aj_201_210 : ¬ adj ![2, 0, 1] ![2, 1, 0] := by decide

lemma aj_201_211 : ¬ adj ![2, 0, 1] ![2, 1, 1] := by decide

lemma aj_201_212 : ¬ adj ![2, 0, 1] ![2, 1, 2] := by decide

lemma aj_201_213 : ¬ adj ![2, 0, 1] ![2, 1, 3] := by decide

lemma aj_201_220 : ¬ adj ![2, 0, 1] ![2, 2, 0] := by decide

lemma aj_201_221 : ¬ adj ![2, 0, 1] ![2, 2, 1] := by decide

lemma aj_201_222 : ¬ adj ![2, 0, 1] ![2, 2, 2] := by decide

lemma aj_201_223 : ¬ adj ![2, 0, 1] ![2, 2, 3] := by decide

lemma aj_201_230 : ¬ adj ![2, 0, 1] ![2, 3, 0] := by decide

lemma aj_201_231 : ¬ adj ![2, 0, 1] ![2, 3, 1] := by decide

lemma aj_201_232 : ¬ adj ![2, 0, 1] ![2, 3, 2] := by decide

lemma aj_201_233 : ¬ adj ![2, 0, 1] ![2, 3, 3] := by decide

lemma aj_201_300 : ¬ adj ![2, 0, 1] ![3, 0, 0] := by decide

lemma aj_201_301 : ¬ adj ![2, 0, 1] ![3, 0, 1] := by decide

lemma aj_201_302 : ¬ adj ![2, 0, 1] ![3, 0, 2] := by decide

lemma aj_201_303 : ¬ adj ![2, 0, 1] ![3, 0, 3] := by decide

lemma aj_201_310 : ¬ adj ![2, 0, 1] ![3, 1, 0] := by decide

lemma aj_201_311 : ¬ adj ![2, 0, 1] ![3, 1, 1] := by decide

lemma aj_201_312 : ¬ adj ![2, 0, 1] ![3, 1, 2] := by decide

lemma aj_201_313 : ¬ adj ![2, 0, 1] ![3, 1, 3] := by decide

lemma aj_201_320 : adj ![2, 0, 1] ![3, 2, 0] := by decide

lemma aj_201_321 : ¬ adj ![2, 0, 1] ![3, 2, 1] := by decide

lemma aj_201_322 : adj ![2, 0, 1] ![3, 2, 2] := by decide

lemma aj_201_323 : adj ![2, 0, 1] ![3, 2, 3] := by decide

lemma aj_201_330 : adj ![2, 0, 1] ![3, 3, 0] := by decide

lemma aj_201_331 : ¬ adj ![2, 0, 1] ![3, 3, 1] := by decide

lemma aj_201_332 : adj ![2, 0, 1] ![3, 3, 2] := by decide

lemma aj_201_333 : adj ![2, 0, 1] ![3, 3, 3] := by decide

lemma aj_202_000 : ¬ adj ![2, 0, 2] ![0, 0, 0] := by decide

lemma aj_202_001 : ¬ adj ![2, 0, 2] ![0, 0, 1] := by decide

lemma aj_202_002 : ¬ adj ![2, 0, 2] ![0, 0, 2] := by decide

lemma aj_202_003 : ¬ adj ![2, 0, 2] ![0, 0, 3] := by decide

lemma aj_202_010 : ¬ adj ![2, 0, 2] ![0, 1, 0] := by decide

lemma aj_202_011 : ¬ adj ![2, 0, 2] ![0, 1, 1] := by decide

lemma aj_202_012 : ¬ adj ![2, 0, 2] ![0, 1, 2] := by decide

lemma aj_202_013 : ¬ adj ![2, 0, 2] ![0, 1, 3] := by decide

lemma aj_202_020 : ¬ adj ![2, 0, 2] ![0, 2, 0] := by decide

lemma aj_202_021 : ¬ adj ![2, 0, 2] ![0, 2, 1] := by decide

lemma aj_202_022 : ¬ adj ![2, 0, 2] ![0, 2, 2] := by decide

lemma aj_202_023 : ¬ adj ![2, 0, 2] ![0, 2, 3] := by decide

lemma aj_202_030 : ¬ adj ![2, 0, 2] ![0, 3, 0] := by decide

lemma aj_202_031 : ¬ adj ![2, 0, 2] ![0, 3, 1] := by decide

lemma aj_202_032 : ¬ adj ![2, 0, 2] ![0, 3, 2] := by decide

lemma aj_202_033 : ¬ adj ![2, 0, 2] ![0, 3, 3] := by decide

lemma aj_202_100 : ¬ adj ![2, 0, 2] ![1, 0, 0] := by decide

lemma aj_202_101 : ¬ adj ![2, 0, 2] ![1, 0, 1] := by decide

lemma aj_202_102 : ¬ adj ![2, 0, 2] ![1, 0, 2] := by decide

lemma aj_202_103 : ¬ adj ![2, 0, 2] ![1, 0, 3] := by decide

lemma aj_202_110 : adj ![2, 0, 2] ![1, 1, 0] := by decide

lemma aj_202_111 : adj ![2, 0, 2] ![1, 1, 1] := by decide

lemma aj_202_112 : ¬ adj ![2, 0, 2] ![1, 1, 2] := by decide

lemma aj_202_113 : adj ![2, 0, 2] ![1, 1, 3] := by decide

lemma aj_202_120 : ¬ adj ![2, 0, 2] ![1, 2, 0] := by decide

lemma aj_202_121 : ¬ adj ![2, 0, 2] ![1, 2, 1] := by decide

lemma aj_202_122 : ¬ adj ![2, 0, 2] ![1, 2, 2] := by decide

lemma aj_202_123 : ¬ adj ![2, 0, 2] ![1, 2, 3] := by decide

lemma aj_202_130 : adj ![2, 0, 2] ![1, 3, 0] := by decide

lemma aj_202_131 : adj ![2, 0, 2] ![1, 3, 1] := by decide

lemma aj_202_132 : ¬ adj ![2, 0, 2] ![1, 3, 2] := by decide

lemma aj_202_133 : adj ![2, 0, 2] ![1, 3, 3] := by decide

lemma aj_202_200 : ¬ adj ![2, 0, 2] ![2, 0, 0] := by decide

lemma aj_202_201 : ¬ adj ![2, 0, 2] ![2, 0, 1] := by decide

lemma aj_202_202 : ¬ adj ![2, 0, 2] ![2, 0, 2] := by decide

lemma aj_202_203 : ¬ adj ![2, 0, 2] ![2, 0, 3] := by decide

lemma aj_202_210 : ¬ adj ![2, 0, 2] ![2, 1, 0] := by decide

lemma aj_202_211 : ¬ adj ![2, 0, 2] ![2, 1, 1] := by decide

lemma aj_202_212 : ¬ adj ![2, 0, 2] ![2, 1, 2] := by decide

lemma aj_202_213 : ¬ adj ![2, 0, 2] ![2, 1, 3] := by decide

lemma aj_202_220 : ¬ adj ![2, 0, 2] ![2, 2, 0] := by decide

lemma aj_202_221 : ¬ adj ![2, 0, 2] ![2, 2, 1] := by decide

lemma aj_202_222 : ¬ adj ![2, 0, 2] ![2, 2, 2] := by decide

lemma aj_202_223 : ¬ adj ![2, 0, 2] ![2, 2, 3] := by decide

lemma aj_202_230 : ¬ adj ![2, 0, 2] ![2, 3, 0] := by decide

lemma aj_202_231 : ¬ adj ![2, 0, 2] ![2, 3, 1] := by decide

lemma aj_202_232 : ¬ adj ![2, 0, 2] ![2, 3, 2] := by decide

lemma aj_202_233 : ¬ adj ![2, 0, 2] ![2, 3, 3] := by decide

lemma aj_202_300 : ¬ adj ![2, 0, 2] ![3, 0, 0] := by decide

lemma aj_202_301 : ¬ adj ![2, 0, 2] ![3, 0, 1] := by decide

lemma aj_202_302 : ¬ adj ![2, 0, 2] ![3, 0, 2] := by decide

lemma aj_202_303 : ¬ adj ![2, 0, 2] ![3, 0, 3] := by decide

lemma aj_202_310 : adj ![2, 0, 2] ![3, 1, 0] := by decide

lemma aj_202_311 : adj ![2, 0, 2] ![3, 1, 1] := by decide

lemma aj_202_312 : ¬ adj ![2, 0, 2] ![3, 1, 2] := by decide

lemma aj_202_313 : adj ![2, 0, 2] ![3, 1, 3] := by decide

lemma aj_202_320 : ¬ adj ![2, 0, 2] ![3, 2, 0] := by decide

lemma aj_202_321 : ¬ adj ![2, 0, 2] ![3, 2, 1] := by decide

lemma aj_202_322 : ¬ adj ![2, 0, 2] ![3, 2, 2] := by decide

lemma aj_202_323 : ¬ adj ![2, 0, 2] ![3, 2, 3] := by decide

lemma aj_202_330 : adj ![2, 0, 2] ![3, 3, 0] := by decide

lemma aj_202_331 : adj ![2, 0, 2] ![3, 3, 1] := by decide

lemma aj_202_332 : ¬ adj ![2, 0, 2] ![3, 3, 2] := by decide

lemma aj_202_333 : adj ![2, 0, 2] ![3, 3, 3] := by decide

lemma aj_203_000 : ¬ adj ![2, 0, 3] ![0, 0, 0] := by decide

lemma aj_203_001 : ¬ adj ![2, 0, 3] ![0, 0, 1] := by decide

lemma aj_203_002 : ¬ adj ![2, 0, 3] ![0, 0, 2] := by decide

lemma aj_203_003 : ¬ adj ![2, 0, 3] ![0, 0, 3] := by decide

lemma aj_203_010 : ¬ adj ![2, 0, 3] ![0, 1, 0] := by decide

lemma aj_203_011 : ¬ adj ![2, 0, 3] ![0, 1, 1] := by decide

lemma aj_203_012 : ¬ adj ![2, 0, 3] ![0, 1, 2] := by decide

lemma aj_203_013 : ¬ adj ![2, 0, 3] ![0, 1, 3] := by decide

lemma aj_203_020 : ¬ adj ![2, 0, 3] ![0, 2, 0] := by decide

lemma aj_203_021 : ¬ adj ![2, 0, 3] ![0, 2, 1] := by decide

lemma aj_203_022 : ¬ adj ![2, 0, 3] ![0, 2, 2] := by decide

lemma aj_203_023 : ¬ adj ![2, 0, 3] ![0, 2, 3] := by decide

lemma aj_203_030 : ¬ adj ![2, 0, 3] ![0, 3, 0] := by decide

lemma aj_203_031 : ¬ adj ![2, 0, 3] ![0, 3, 1] := by decide

lemma aj_203_032 : ¬ adj ![2, 0, 3] ![0, 3, 2] := by decide

lemma aj_203_033 : ¬ adj ![2, 0, 3] ![0, 3, 3] := by decide

lemma aj_203_100 : ¬ adj ![2, 0, 3] ![1, 0, 0] := by decide

lemma aj_203_101 : ¬ adj ![2, 0, 3] ![1, 0, 1] := by decide

lemma aj_203_102 : ¬ adj ![2, 0, 3] ![1, 0, 2] := by decide

lemma aj_203_103 : ¬ adj ![2, 0, 3] ![1, 0, 3] := by decide

lemma aj_203_110 : adj ![2, 0, 3] ![1, 1, 0] := by decide

lemma aj_203_111 : adj ![2, 0, 3] ![1, 1, 1] := by decide

lemma aj_203_112 : adj ![2, 0, 3] ![1, 1, 2] := by decide

lemma aj_203_113 : ¬ adj ![2, 0, 3] ![1, 1, 3] := by decide

lemma aj_203_120 : adj ![2, 0, 3] ![1, 2, 0] := by decide

lemma aj_203_121 : adj ![2, 0, 3] ![1, 2, 1] := by decide

lemma aj_203_122 : adj ![2, 0, 3] ![1, 2, 2] := by decide

lemma aj_203_123 : ¬ adj ![2, 0, 3] ![1, 2, 3] := by decide

lemma aj_203_130 : ¬ adj ![2, 0, 3] ![1, 3, 0] := by decide

lemma aj_203_131 : ¬ adj ![2, 0, 3] ![1, 3, 1] := by decide

lemma aj_203_132 : ¬ adj ![2, 0, 3] ![1, 3, 2] := by decide

lemma aj_203_133 : ¬ adj ![2, 0, 3] ![1, 3, 3] := by decide

lemma aj_203_200 : ¬ adj ![2, 0, 3] ![2, 0, 0] := by decide

lemma aj_203_201 : ¬ adj ![2, 0, 3] ![2, 0, 1] := by decide

lemma aj_203_202 : ¬ adj ![2, 0, 3] ![2, 0, 2] := by decide

lemma aj_203_203 : ¬ adj ![2, 0, 3] ![2, 0, 3] := by decide

lemma aj_203_210 : ¬ adj ![2, 0, 3] ![2, 1, 0] := by decide

lemma aj_203_211 : ¬ adj ![2, 0, 3] ![2, 1, 1] := by decide

lemma aj_203_212 : ¬ adj ![2, 0, 3] ![2, 1, 2] := by decide

lemma aj_203_213 : ¬ adj ![2, 0, 3] ![2, 1, 3] := by decide

lemma aj_203_220 : ¬ adj ![2, 0, 3] ![2, 2, 0] := by decide

lemma aj_203_221 : ¬ adj ![2, 0, 3] ![2, 2, 1] := by decide

lemma aj_203_222 : ¬ adj ![2, 0, 3] ![2, 2, 2] := by decide

lemma aj_203_223 : ¬ adj ![2, 0, 3] ![2, 2, 3] := by decide

lemma aj_203_230 : ¬ adj ![2, 0, 3] ![2, 3, 0] := by decide

lemma aj_203_231 : ¬ adj ![2, 0, 3] ![2, 3, 1] := by decide

lemma aj_203_232 : ¬ adj ![2, 0, 3] ![2, 3, 2] := by decide

lemma aj_203_233 : ¬ adj ![2, 0, 3] ![2, 3, 3] := by decide

lemma aj_203_300 : ¬ adj ![2, 0, 3] ![3, 0, 0] := by decide

lemma aj_203_301 : ¬ adj ![2, 0, 3] ![3, 0, 1] := by decide

lemma aj_203_302 : ¬ adj ![2, 0, 3] ![3, 0, 2] := by decide

lemma aj_203_303 : ¬ adj ![2, 0, 3] ![3, 0, 3] := by decide

lemma aj_203_310 : adj ![2, 0, 3] ![3, 1, 0] := by decide

lemma aj_203_311 : adj ![2, 0, 3] ![3, 1, 1] := by decide

lemma aj_203_312 : adj ![2, 0, 3] ![3, 1, 2] := by decide

lemma aj_203_313 : ¬ adj ![2, 0, 3] ![3, 1, 3] := by decide

lemma aj_203_320 : adj ![2, 0, 3] ![3, 2, 0] := by decide

lemma aj_203_321 : adj ![2, 0, 3] ![3, 2, 1] := by decide

lemma aj_203_322 : adj ![2, 0, 3] ![3, 2, 2] := by decide

lemma aj_203_323 : ¬ adj ![2, 0, 3] ![3, 2, 3] := by decide

lemma aj_203_330 : ¬ adj ![2, 0, 3] ![3, 3, 0] := by decide

lemma aj_203_331 : ¬ adj ![2, 0, 3] ![3, 3, 1] := by decide

lemma aj_203_332 : ¬ adj ![2, 0, 3] ![3, 3, 2] := by decide

lemma aj_203_333 : ¬ adj ![2, 0, 3] ![3, 3, 3] := by decide

lemma aj_210_000 : ¬ adj ![2, 1, 0] ![0, 0, 0] := by decide

lemma aj_210_001 : ¬ adj ![2, 1, 0] ![0, 0, 1] := by decide

lemma aj_210_002 : ¬ adj ![2, 1, 0] ![0, 0, 2] := by decide

lemma aj_210_003 : ¬ adj ![2, 1, 0] ![0, 0, 3] := by decide

lemma aj_210_010 : ¬ adj ![2, 1, 0] ![0, 1, 0] := by decide

lemma aj_210_011 : ¬ adj ![2, 1, 0] ![0, 1, 1] := by decide

lemma aj_210_012 : ¬ adj ![2, 1, 0] ![0, 1, 2] := by decide

lemma aj_210_013 : ¬ adj ![2, 1, 0] ![0, 1, 3] := by decide

lemma aj_210_020 : ¬ adj ![2, 1, 0] ![0, 2, 0] := by decide

lemma aj_210_021 : adj ![2, 1, 0] ![0, 2, 1] := by decide

lemma aj_210_022 : adj ![2, 1, 0] ![0, 2, 2] := by decide

lemma aj_210_023 : adj ![2, 1, 0] ![0, 2, 3] := by decide

lemma aj_210_030 : ¬ adj ![2, 1, 0] ![0, 3, 0] := by decide

lemma aj_210_031 : adj ![2, 1, 0] ![0, 3, 1] := by decide

lemma aj_210_032 : adj ![2, 1, 0] ![0, 3, 2] := by decide

lemma aj_210_033 : adj ![2, 1, 0] ![0, 3, 3] := by decide

lemma aj_210_100 : ¬ adj ![2, 1, 0] ![1, 0, 0] := by decide

lemma aj_210_101 : ¬ adj ![2, 1, 0] ![1, 0, 1] := by decide

lemma aj_210_102 : ¬ adj ![2, 1, 0] ![1, 0, 2] := by decide

lemma aj_210_103 : ¬ adj ![2, 1, 0] ![1, 0, 3] := by decide

lemma aj_210_110 : ¬ adj ![2, 1, 0] ![1, 1, 0] := by decide

lemma aj_210_111 : ¬ adj ![2, 1, 0] ![1, 1, 1] := by decide

lemma aj_210_112 : ¬ adj ![2, 1, 0] ![1, 1, 2] := by decide

lemma aj_210_113 : ¬ adj ![2, 1, 0] ![1, 1, 3] := by decide

lemma aj_210_120 : ¬ adj ![2, 1, 0] ![1, 2, 0] := by decide

lemma aj_210_121 : ¬ adj ![2, 1, 0] ![1, 2, 1] := by decide

lemma aj_210_122 : ¬ adj ![2, 1, 0] ![1, 2, 2] := by decide

lemma aj_210_123 : ¬ adj ![2, 1, 0] ![1, 2, 3] := by decide

lemma aj_210_130 : ¬ adj ![2, 1, 0] ![1, 3, 0] := by decide

lemma aj_210_131 : ¬ adj ![2, 1, 0] ![1, 3, 1] := by decide

lemma aj_210_132 : ¬ adj ![2, 1, 0] ![1, 3, 2] := by decide

lemma aj_210_133 : ¬ adj ![2, 1, 0] ![1, 3, 3] := by decide

lemma aj_210_200 : ¬ adj ![2, 1, 0] ![2, 0, 0] := by decide

lemma aj_210_201 : ¬ adj ![2, 1, 0] ![2, 0, 1] := by decide

lemma aj_210_202 : ¬ adj ![2, 1, 0] ![2, 0, 2] := by decide

lemma aj_210_203 : ¬ adj ![2, 1, 0] ![2, 0, 3] := by decide

lemma aj_210_210 : ¬ adj ![2, 1, 0] ![2, 1, 0] := by decide

lemma aj_210_211 : ¬ adj ![2, 1, 0] ![2, 1, 1] := by decide

lemma aj_210_212 : ¬ adj ![2, 1, 0] ![2, 1, 2] := by decide

lemma aj_210_213 : ¬ adj ![2, 1, 0] ![2, 1, 3] := by decide

lemma aj_210_220 : ¬ adj ![2, 1, 0] ![2, 2, 0] := by decide

lemma aj_210_221 : ¬ adj ![2, 1, 0] ![2, 2, 1] := by decide

lemma aj_210_222 : ¬ adj ![2, 1, 0] ![2, 2, 2] := by decide

lemma aj_210_223 : ¬ adj ![2, 1, 0] ![2, 2, 3] := by decide

lemma aj_210_230 : ¬ adj ![2, 1, 0] ![2, 3, 0] := by decide

lemma aj_210_231 : ¬ adj ![2, 1, 0] ![2, 3, 1] := by decide

lemma aj_210_232 : ¬ adj ![2, 1, 0] ![2, 3, 2] := by decide

lemma aj_210_233 : ¬ adj ![2, 1, 0] ![2, 3, 3] := by decide

lemma aj_210_300 : ¬ adj ![2, 1, 0] ![3, 0, 0] := by decide

lemma aj_210_301 : ¬ adj ![2, 1, 0] ![3, 0, 1] := by decide

lemma aj_210_302 : ¬ adj ![2, 1, 0] ![3, 0, 2] := by decide

lemma aj_210_303 : ¬ adj ![2, 1, 0] ![3, 0, 3] := by decide

lemma aj_210_310 : ¬ adj ![2, 1, 0] ![3, 1, 0] := by decide

lemma aj_210_311 : ¬ adj ![2, 1, 0] ![3, 1, 1] := by decide

lemma aj_210_312 : ¬ adj ![2, 1, 0] ![3, 1, 2] := by decide

lemma aj_210_313 : ¬ adj ![2, 1, 0] ![3, 1, 3] := by decide

lemma aj_210_320 : ¬ adj ![2, 1, 0] ![3, 2, 0] := by decide

lemma aj_210_321 : adj ![2, 1, 0] ![3, 2, 1] := by decide

lemma aj_210_322 : adj ![2, 1, 0] ![3, 2, 2] := by decide

lemma aj_210_323 : adj ![2, 1, 0] ![3, 2, 3] := by decide

lemma aj_210_330 : ¬ adj ![2, 1, 0] ![3, 3, 0] := by decide

lemma aj_210_331 : adj ![2, 1, 0] ![3, 3, 1] := by decide

lemma aj_210_332 : adj ![2, 1, 0] ![3, 3, 2] := by decide

lemma aj_210_333 : adj ![2, 1, 0] ![3, 3, 3] := by decide

lemma aj_212_000 : adj ![2, 1, 2] ![0, 0, 0] := by decide

lemma aj_212_001 : adj ![2, 1, 2] ![0, 0, 1] := by decide

lemma aj_212_002 : ¬ adj ![2, 1, 2] ![0, 0, 2] := by decide

lemma aj_212_003 : adj ![2, 1, 2] ![0, 0, 3] := by decide

lemma aj_212_010 : ¬ adj ![2, 1, 2] ![0, 1, 0] := by decide

lemma aj_212_011 : ¬ adj ![2, 1, 2] ![0, 1, 1] := by decide

lemma aj_212_012 : ¬ adj ![2, 1, 2] ![0, 1, 2] := by decide

lemma aj_212_013 : ¬ adj ![2, 1, 2] ![0, 1, 3] := by decide

lemma aj_212_020 : ¬ adj ![2, 1, 2] ![0, 2, 0] := by decide

lemma aj_212_021 : ¬ adj ![2, 1, 2] ![0, 2, 1] := by decide

lemma aj_212_022 : ¬ adj ![2, 1, 2] ![0, 2, 2] := by decide

lemma aj_212_023 : ¬ adj ![2, 1, 2] ![0, 2, 3] := by decide

lemma aj_212_030 : adj ![2, 1, 2] ![0, 3, 0] := by decide

lemma aj_212_031 : adj ![2, 1, 2] ![0, 3, 1] := by decide

lemma aj_212_032 : ¬ adj ![2, 1, 2] ![0, 3, 2] := by decide

lemma aj_212_033 : adj ![2, 1, 2] ![0, 3, 3] := by decide

lemma aj_212_100 : ¬ adj ![2, 1, 2] ![1, 0, 0] := by decide

lemma aj_212_101 : ¬ adj ![2, 1, 2] ![1, 0, 1] := by decide

lemma aj_212_102 : ¬ adj ![2, 1, 2] ![1, 0, 2] := by decide

lemma aj_212_103 : ¬ adj ![2, 1, 2] ![1, 0, 3] := by decide

lemma aj_212_110 : ¬ adj ![2, 1, 2] ![1, 1, 0] := by decide

lemma aj_212_111 : ¬ adj ![2, 1, 2] ![1, 1, 1] := by decide

lemma aj_212_112 : ¬ adj ![2, 1, 2] ![1, 1, 2] := by decide

lemma aj_212_113 : ¬ adj ![2, 1, 2] ![1, 1, 3] := by decide

lemma aj_212_120 : ¬ adj ![2, 1, 2] ![1, 2, 0] := by decide

lemma aj_212_121 : ¬ adj ![2, 1, 2] ![1, 2, 1] := by decide

lemma aj_212_122 : ¬ adj ![2, 1, 2] ![1, 2, 2] := by decide

lemma aj_212_123 : ¬ adj ![2, 1, 2] ![1, 2, 3] := by decide

lemma aj_212_130 : ¬ adj ![2, 1, 2] ![1, 3, 0] := by decide

lemma aj_212_131 : ¬ adj ![2, 1, 2] ![1, 3, 1] := by decide

lemma aj_212_132 : ¬ adj ![2, 1, 2] ![1, 3, 2] := by decide

lemma aj_212_133 : ¬ adj ![2, 1, 2] ![1, 3, 3] := by decide

lemma aj_212_200 : ¬ adj ![2, 1, 2] ![2, 0, 0] := by decide

lemma aj_212_201 : ¬ adj ![2, 1, 2] ![2, 0, 1] := by decide

lemma aj_212_202 : ¬ adj ![2, 1, 2] ![2, 0, 2] := by decide

lemma aj_212_203 : ¬ adj ![2, 1, 2] ![2, 0, 3] := by decide

lemma aj_212_210 : ¬ adj ![2, 1, 2] ![2, 1, 0] := by decide

lemma aj_212_211 : ¬ adj ![2, 1, 2] ![2, 1, 1] := by decide

lemma aj_212_212 : ¬ adj ![2, 1, 2] ![2, 1, 2] := by decide

lemma aj_212_213 : ¬ adj ![2, 1, 2] ![2, 1, 3] := by decide

lemma aj_212_220 : ¬ adj ![2, 1, 2] ![2, 2, 0] := by decide

lemma aj_212_221 : ¬ adj ![2, 1, 2] ![2, 2, 1] := by decide

lemma aj_212_222 : ¬ adj ![2, 1, 2] ![2, 2, 2] := by decide

lemma aj_212_223 : ¬ adj ![2, 1, 2] ![2, 2, 3] := by decide

lemma aj_212_230 : ¬ adj ![2, 1, 2] ![2, 3, 0] := by decide

lemma aj_212_231 : ¬ adj ![2, 1, 2] ![2, 3, 1] := by decide

lemma aj_212_232 : ¬ adj ![2, 1, 2] ![2, 3, 2] := by decide

lemma aj_212_233 : ¬ adj ![2, 1, 2] ![2, 3, 3] := by decide

lemma aj_212_300 : adj ![2, 1, 2] ![3, 0, 0] := by decide

lemma aj_212_301 : adj ![2, 1, 2] ![3, 0, 1] := by decide

lemma aj_212_302 : ¬ adj ![2, 1, 2] ![3, 0, 2] := by decide

lemma aj_212_303 : adj ![2, 1, 2] ![3, 0, 3] := by decide

lemma aj_212_310 : ¬ adj ![2, 1, 2] ![3, 1, 0] := by decide

lemma aj_212_311 : ¬ adj ![2, 1, 2] ![3, 1, 1] := by decide

lemma aj_212_312 : ¬ adj ![2, 1, 2] ![3, 1, 2] := by decide

lemma aj_212_313 : ¬ adj ![2, 1, 2] ![3, 1, 3] := by decide

lemma aj_212_320 : ¬ adj ![2, 1, 2] ![3, 2, 0] := by decide

lemma aj_212_321 : ¬ adj ![2, 1, 2] ![3, 2, 1] := by decide

lemma aj_212_322 : ¬ adj ![2, 1, 2] ![3, 2, 2] := by decide

lemma aj_212_323 : ¬ adj ![2, 1, 2] ![3, 2, 3] := by decide

lemma aj_212_330 : adj ![2, 1, 2] ![3, 3, 0] := by decide

lemma aj_212_331 : adj ![2, 1, 2] ![3, 3, 1] := by decide

lemma aj_212_332 : ¬ adj ![2, 1, 2] ![3, 3, 2] := by decide

lemma aj_212_333 : adj ![2, 1, 2] ![3, 3, 3] := by decide

lemma aj_213_000 : adj ![2, 1, 3] ![0, 0, 0] := by decide

lemma aj_213_001 : adj ![2, 1, 3] ![0, 0, 1] := by decide

lemma aj_213_002 : adj ![2, 1, 3] ![0, 0, 2] := by decide

lemma aj_213_003 : ¬ adj ![2, 1, 3] ![0, 0, 3] := by decide

lemma aj_213_010 : ¬ adj ![2, 1, 3] ![0, 1, 0] := by decide

lemma aj_213_011 : ¬ adj ![2, 1, 3] ![0, 1, 1] := by decide

lemma aj_213_012 : ¬ adj ![2, 1, 3] ![0, 1, 2] := by decide

lemma aj_213_013 : ¬ adj ![2, 1, 3] ![0, 1, 3] := by decide

lemma aj_213_020 : adj ![2, 1, 3] ![0, 2, 0] := by decide

lemma aj_213_021 : adj ![2, 1, 3] ![0, 2, 1] := by decide

lemma aj_213_022 : adj ![2, 1, 3] ![0, 2, 2] := by decide

lemma aj_213_023 : ¬ adj ![2, 1, 3] ![0, 2, 3] := by decide

lemma aj_213_030 : ¬ adj ![2, 1, 3] ![0, 3, 0] := by decide

lemma aj_213_031 : ¬ adj ![2, 1, 3] ![0, 3, 1] := by decide

lemma aj_213_032 : ¬ adj ![2, 1, 3] ![0, 3, 2] := by decide

lemma aj_213_033 : ¬ adj ![2, 1, 3] ![0, 3, 3] := by decide

lemma aj_213_100 : ¬ adj ![2, 1, 3] ![1, 0, 0] := by decide

lemma aj_213_101 : ¬ adj ![2, 1, 3] ![1, 0, 1] := by decide

lemma aj_213_102 : ¬ adj ![2, 1, 3] ![1, 0, 2] := by decide

lemma aj_213_103 : ¬ adj ![2, 1, 3] ![1, 0, 3] := by decide

lemma aj_213_110 : ¬ adj ![2, 1, 3] ![1, 1, 0] := by decide

lemma aj_213_111 : ¬ adj ![2, 1, 3] ![1, 1, 1] := by decide

lemma aj_213_112 : ¬ adj ![2, 1, 3] ![1, 1, 2] := by decide

lemma aj_213_113 : ¬ adj ![2, 1, 3] ![1, 1, 3] := by decide

lemma aj_213_120 : ¬ adj ![2, 1, 3] ![1, 2, 0] := by decide

lemma aj_213_121 : ¬ adj ![2, 1, 3] ![1, 2, 1] := by decide

lemma aj_213_122 : ¬ adj ![2, 1, 3] ![1, 2, 2] := by decide

lemma aj_213_123 : ¬ adj ![2, 1, 3] ![1, 2, 3] := by decide

lemma aj_213_130 : ¬ adj ![2, 1, 3] ![1, 3, 0] := by decide

lemma aj_213_131 : ¬ adj ![2, 1, 3] ![1, 3, 1] := by decide

lemma aj_213_132 : ¬ adj ![2, 1, 3] ![1, 3, 2] := by decide

lemma aj_213_133 : ¬ adj ![2, 1, 3] ![1, 3, 3] := by decide

lemma aj_213_200 : ¬ adj ![2, 1, 3] ![2, 0, 0] := by decide

lemma aj_213_201 : ¬ adj ![2, 1, 3] ![2, 0, 1] := by decide

lemma aj_213_202 : ¬ adj ![2, 1, 3] ![2, 0, 2] := by decide

lemma aj_213_203 : ¬ adj ![2, 1, 3] ![2, 0, 3] := by decide

lemma aj_213_210 : ¬ adj ![2, 1, 3] ![2, 1, 0] := by decide

lemma aj_213_211 : ¬ adj ![2, 1, 3] ![2, 1, 1] := by decide

lemma aj_213_212 : ¬ adj ![2, 1, 3] ![2, 1, 2] := by decide

lemma aj_213_213 : ¬ adj ![2, 1, 3] ![2, 1, 3] := by decide

lemma aj_213_220 : ¬ adj ![2, 1, 3] ![2, 2, 0] := by decide

lemma aj_213_221 : ¬ adj ![2, 1, 3] ![2, 2, 1] := by decide

lemma aj_213_222 : ¬ adj ![2, 1, 3] ![2, 2, 2] := by decide

lemma aj_213_223 : ¬ adj ![2, 1, 3] ![2, 2, 3] := by decide

lemma aj_213_230 : ¬ adj ![2, 1, 3] ![2, 3, 0] := by decide

lemma aj_213_231 : ¬ adj ![2, 1, 3] ![2, 3, 1] := by decide

lemma aj_213_232 : ¬ adj ![2, 1, 3] ![2, 3, 2] := by decide

lemma aj_213_233 : ¬ adj ![2, 1, 3] ![2, 3, 3] := by decide

lemma aj_213_300 : adj ![2, 1, 3] ![3, 0, 0] := by decide

lemma aj_213_301 : adj ![2, 1, 3] ![3, 0, 1] := by decide

lemma aj_213_302 : adj ![2, 1, 3] ![3, 0, 2] := by decide

lemma aj_213_303 : ¬ adj ![2, 1, 3] ![3, 0, 3] := by decide

lemma aj_213_310 : ¬ adj ![2, 1, 3] ![3, 1, 0] := by decide

lemma aj_213_311 : ¬ adj ![2, 1, 3] ![3, 1, 1] := by decide

lemma aj_213_312 : ¬ adj ![2, 1, 3] ![3, 1, 2] := by decide

lemma aj_213_313 : ¬ adj ![2, 1, 3] ![3, 1, 3] := by decide

lemma aj_213_320 : adj ![2, 1, 3] ![3, 2, 0] := by decide

lemma aj_213_321 : adj ![2, 1, 3] ![3, 2, 1] := by decide

lemma aj_213_322 : adj ![2, 1, 3] ![3, 2, 2] := by decide

lemma aj_213_323 : ¬ adj ![2, 1, 3] ![3, 2, 3] := by decide

lemma aj_213_330 : ¬ adj ![2, 1, 3] ![3, 3, 0] := by decide

lemma aj_213_331 : ¬ adj ![2, 1, 3] ![3, 3, 1] := by decide

lemma aj_213_332 : ¬ adj ![2, 1, 3] ![3, 3, 2] := by decide

lemma aj_213_333 : ¬ adj ![2, 1, 3] ![3, 3, 3] := by decide

lemma aj_230_000 : ¬ adj ![2, 3, 0] ![0, 0, 0] := by decide

lemma aj_230_001 : ¬ adj ![2, 3, 0] ![0, 0, 1] := by decide

lemma aj_230_002 : ¬ adj ![2, 3, 0] ![0, 0, 2] := by decide

lemma aj_230_003 : ¬ adj ![2, 3, 0] ![0, 0, 3] := by decide

lemma aj_230_010 : ¬ adj ![2, 3, 0] ![0, 1, 0] := by decide

lemma aj_230_011 : adj ![2, 3, 0] ![0, 1, 1] := by decide

lemma aj_230_012 : adj ![2, 3, 0] ![0, 1, 2] := by decide

lemma aj_230_013 : adj ![2, 3, 0] ![0, 1, 3] := by decide

lemma aj_230_020 : ¬ adj ![2, 3, 0] ![0, 2, 0] := by decide

lemma aj_230_021 : adj ![2, 3, 0] ![0, 2, 1] := by decide

lemma aj_230_022 : adj ![2, 3, 0] ![0, 2, 2] := by decide

lemma aj_230_023 : adj ![2, 3, 0] ![0, 2, 3] := by decide

lemma aj_230_030 : ¬ adj ![2, 3, 0] ![0, 3, 0] := by decide

lemma aj_230_031 : ¬ adj ![2, 3, 0] ![0, 3, 1] := by decide

lemma aj_230_032 : ¬ adj ![2, 3, 0] ![0, 3, 2] := by decide

lemma aj_230_033 : ¬ adj ![2, 3, 0] ![0, 3, 3] := by decide

lemma aj_230_100 : ¬ adj ![2, 3, 0] ![1, 0, 0] := by decide

lemma aj_230_101 : ¬ adj ![2, 3, 0] ![1, 0, 1] := by decide

lemma aj_230_102 : ¬ adj ![2, 3, 0] ![1, 0, 2] := by decide

lemma aj_230_103 : ¬ adj ![2, 3, 0] ![1, 0, 3] := by decide

lemma aj_230_110 : ¬ adj ![2, 3, 0] ![1, 1, 0] := by decide

lemma aj_230_111 : adj ![2, 3, 0] ![1, 1, 1] := by decide

lemma aj_230_112 : adj ![2, 3, 0] ![1, 1, 2] := by decide

lemma aj_230_113 : adj ![2, 3, 0] ![1, 1, 3] := by decide

lemma aj_230_120 : ¬ adj ![2, 3, 0] ![1, 2, 0] := by decide

lemma aj_230_121 : adj ![2, 3, 0] ![1, 2, 1] := by decide

lemma aj_230_122 : adj ![2, 3, 0] ![1, 2, 2] := by decide

lemma aj_230_123 : adj ![2, 3, 0] ![1, 2, 3] := by decide

lemma aj_230_130 : ¬ adj ![2, 3, 0] ![1, 3, 0] := by decide

lemma aj_230_131 : ¬ adj ![2, 3, 0] ![1, 3, 1] := by decide

lemma aj_230_132 : ¬ adj ![2, 3, 0] ![1, 3, 2] := by decide

lemma aj_230_133 : ¬ adj ![2, 3, 0] ![1, 3, 3] := by decide

lemma aj_230_200 : ¬ adj ![2, 3, 0] ![2, 0, 0] := by decide

lemma aj_230_201 : ¬ adj ![2, 3, 0] ![2, 0, 1] := by decide

lemma aj_230_202 : ¬ adj ![2, 3, 0] ![2, 0, 2] := by decide

lemma aj_230_203 : ¬ adj ![2, 3, 0] ![2, 0, 3] := by decide

lemma aj_230_210 : ¬ adj ![2, 3, 0] ![2, 1, 0] := by decide

lemma aj_230_211 : ¬ adj ![2, 3, 0] ![2, 1, 1] := by decide

lemma aj_230_212 : ¬ adj ![2, 3, 0] ![2, 1, 2] := by decide

lemma aj_230_213 : ¬ adj ![2, 3, 0] ![2, 1, 3] := by decide

lemma aj_230_220 : ¬ adj ![2, 3, 0] ![2, 2, 0] := by decide

lemma aj_230_221 : ¬ adj ![2, 3, 0] ![2, 2, 1] := by decide

lemma aj_230_222 : ¬ adj ![2, 3, 0] ![2, 2, 2] := by decide

lemma aj_230_223 : ¬ adj ![2, 3, 0] ![2, 2, 3] := by decide

lemma aj_230_230 : ¬ adj ![2, 3, 0] ![2, 3, 0] := by decide

lemma aj_230_231 : ¬ adj ![2, 3, 0] ![2, 3, 1] := by decide

lemma aj_230_232 : ¬ adj ![2, 3, 0] ![2, 3, 2] := by decide

lemma aj_230_233 : ¬ adj ![2, 3, 0] ![2, 3, 3] := by decide

lemma aj_230_300 : ¬ adj ![2, 3, 0] ![3, 0, 0] := by decide

lemma aj_230_301 : ¬ adj ![2, 3, 0] ![3, 0, 1] := by decide

lemma aj_230_302 : ¬ adj ![2, 3, 0] ![3, 0, 2] := by decide

lemma aj_230_303 : ¬ adj ![2, 3, 0] ![3, 0, 3] := by decide

lemma aj_230_310 : ¬ adj ![2, 3, 0] ![3, 1, 0] := by decide

lemma aj_230_311 : ¬ adj ![2, 3, 0] ![3, 1, 1] := by decide

lemma aj_230_312 : ¬ adj ![2, 3, 0] ![3, 1, 2] := by decide

lemma aj_230_313 : ¬ adj ![2, 3, 0] ![3, 1, 3] := by decide

lemma aj_230_320 : ¬ adj ![2, 3, 0] ![3, 2, 0] := by decide

lemma aj_230_321 : ¬ adj ![2, 3, 0] ![3, 2, 1] := by decide

lemma aj_230_322 : ¬ adj ![2, 3, 0] ![3, 2, 2] := by decide

lemma aj_230_323 : ¬ adj ![2, 3, 0] ![3, 2, 3] := by decide

lemma aj_230_330 : ¬ adj ![2, 3, 0] ![3, 3, 0] := by decide

lemma aj_230_331 : ¬ adj ![2, 3, 0] ![3, 3, 1] := by decide

lemma aj_230_332 : ¬ adj ![2, 3, 0] ![3, 3, 2] := by decide

lemma aj_230_333 : ¬ adj ![2, 3, 0] ![3, 3, 3] := by decide

lemma aj_231_000 : adj ![2, 3, 1] ![0, 0, 0] := by decide

lemma aj_231_001 : ¬ adj ![2, 3, 1] ![0, 0, 1] := by decide

lemma aj_231_002 : adj ![2, 3, 1] ![0, 0, 2] := by decide

lemma aj_231_003 : adj ![2, 3, 1] ![0, 0, 3] := by decide

lemma aj_231_010 : ¬ adj ![2, 3, 1] ![0, 1, 0] := by decide

lemma aj_231_011 : ¬ adj ![2, 3, 1] ![0, 1, 1] := by decide

lemma aj_231_012 : ¬ adj ![2, 3, 1] ![0, 1, 2] := by decide

lemma aj_231_013 : ¬ adj ![2, 3, 1] ![0, 1, 3] := by decide

lemma aj_231_020 : adj ![2, 3, 1] ![0, 2, 0] := by decide

lemma aj_231_021 : ¬ adj ![2, 3, 1] ![0, 2, 1] := by decide

lemma aj_231_022 : adj ![2, 3, 1] ![0, 2, 2] := by decide

lemma aj_231_023 : adj ![2, 3, 1] ![0, 2, 3] := by decide

lemma aj_231_030 : ¬ adj ![2, 3, 1] ![0, 3, 0] := by decide

lemma aj_231_031 : ¬ adj ![2, 3, 1] ![0, 3, 1] := by decide

lemma aj_231_032 : ¬ adj ![2, 3, 1] ![0, 3, 2] := by decide

lemma aj_231_033 : ¬ adj ![2, 3, 1] ![0, 3, 3] := by decide

lemma aj_231_100 : adj ![2, 3, 1] ![1, 0, 0] := by decide

lemma aj_231_101 : ¬ adj ![2, 3, 1] ![1, 0, 1] := by decide

lemma aj_231_102 : adj ![2, 3, 1] ![1, 0, 2] := by decide

lemma aj_231_103 : adj ![2, 3, 1] ![1, 0, 3] := by decide

lemma aj_231_110 : ¬ adj ![2, 3, 1] ![1, 1, 0] := by decide

lemma aj_231_111 : ¬ adj ![2, 3, 1] ![1, 1, 1] := by decide

lemma aj_231_112 : ¬ adj ![2, 3, 1] ![1, 1, 2] := by decide

lemma aj_231_113 : ¬ adj ![2, 3, 1] ![1, 1, 3] := by decide

lemma aj_231_120 : adj ![2, 3, 1] ![1, 2, 0] := by decide

lemma aj_231_121 : ¬ adj ![2, 3, 1] ![1, 2, 1] := by decide

lemma aj_231_122 : adj ![2, 3, 1] ![1, 2, 2] := by decide

lemma aj_231_123 : adj ![2, 3, 1] ![1, 2, 3] := by decide

lemma aj_231_130 : ¬ adj ![2, 3, 1] ![1, 3, 0] := by decide

lemma aj_231_131 : ¬ adj ![2, 3, 1] ![1, 3, 1] := by decide

lemma aj_231_132 : ¬ adj ![2, 3, 1] ![1, 3, 2] := by decide

lemma aj_231_133 : ¬ adj ![2, 3, 1] ![1, 3, 3] := by decide

lemma aj_231_200 : ¬ adj ![2, 3, 1] ![2, 0, 0] := by decide

lemma aj_231_201 : ¬ adj ![2, 3, 1] ![2, 0, 1] := by decide

lemma aj_231_202 : ¬ adj ![2, 3, 1] ![2, 0, 2] := by decide

lemma aj_231_203 : ¬ adj ![2, 3, 1] ![2, 0, 3] := by decide

lemma aj_231_210 : ¬ adj ![2, 3, 1] ![2, 1, 0] := by decide

lemma aj_231_211 : ¬ adj ![2, 3, 1] ![2, 1, 1] := by decide

lemma aj_231_212 : ¬ adj ![2, 3, 1] ![2, 1, 2] := by decide

lemma aj_231_213 : ¬ adj ![2, 3, 1] ![2, 1, 3] := by decide

lemma aj_231_220 : ¬ adj ![2, 3, 1] ![2, 2, 0] := by decide

lemma aj_231_221 : ¬ adj ![2, 3, 1] ![2, 2, 1] := by decide

lemma aj_231_222 : ¬ adj ![2, 3, 1] ![2, 2, 2] := by decide

lemma aj_231_223 : ¬ adj ![2, 3, 1] ![2, 2, 3] := by decide

lemma aj_231_230 : ¬ adj ![2, 3, 1] ![2, 3, 0] := by decide

lemma aj_231_231 : ¬ adj ![2, 3, 1] ![2, 3, 1] := by decide

lemma aj_231_232 : ¬ adj ![2, 3, 1] ![2, 3, 2] := by decide

lemma aj_231_233 : ¬ adj ![2, 3, 1] ![2, 3, 3] := by decide

lemma aj_231_300 : ¬ adj ![2, 3, 1] ![3, 0, 0] := by decide

lemma aj_231_301 : ¬ adj ![2, 3, 1] ![3, 0, 1] := by decide

lemma aj_231_302 : ¬ adj ![2, 3, 1] ![3, 0, 2] := by decide

lemma aj_231_303 : ¬ adj ![2, 3, 1] ![3, 0, 3] := by decide

lemma aj_231_310 : ¬ adj ![2, 3, 1] ![3, 1, 0] := by decide

lemma aj_231_311 : ¬ adj ![2, 3, 1] ![3, 1, 1] := by decide

lemma aj_231_312 : ¬ adj ![2, 3, 1] ![3, 1, 2] := by decide

lemma aj_231_313 : ¬ adj ![2, 3, 1] ![3, 1, 3] := by decide

lemma aj_231_320 : ¬ adj ![2, 3, 1] ![3, 2, 0] := by decide

lemma aj_231_321 : ¬ adj ![2, 3, 1] ![3, 2, 1] := by decide

lemma aj_231_322 : ¬ adj ![2, 3, 1] ![3, 2, 2] := by decide

lemma aj_231_323 : ¬ adj ![2, 3, 1] ![3, 2, 3] := by decide

lemma aj_231_330 : ¬ adj ![2, 3, 1] ![3, 3, 0] := by decide

lemma aj_231_331 : ¬ adj ![2, 3, 1] ![3, 3, 1] := by decide

lemma aj_231_332 : ¬ adj ![2, 3, 1] ![3, 3, 2] := by decide

lemma aj_231_333 : ¬ adj ![2, 3, 1] ![3, 3, 3] := by decide

lemma aj_232_000 : adj ![2, 3, 2] ![0, 0, 0] := by decide

lemma aj_232_001 : adj ![2, 3, 2] ![0, 0, 1] := by decide

lemma aj_232_002 : ¬ adj ![2, 3, 2] ![0, 0, 2] := by decide

lemma aj_232_003 : adj ![2, 3, 2] ![0, 0, 3] := by decide

lemma aj_232_010 : adj ![2, 3, 2] ![0, 1, 0] := by decide

lemma aj_232_011 : adj ![2, 3, 2] ![0, 1, 1] := by decide

lemma aj_232_012 : ¬ adj ![2, 3, 2] ![0, 1, 2] := by decide

lemma aj_232_013 : adj ![2, 3, 2] ![0, 1, 3] := by decide

lemma aj_232_020 : ¬ adj ![2, 3, 2] ![0, 2, 0] := by decide

lemma aj_232_021 : ¬ adj ![2, 3, 2] ![0, 2, 1] := by decide

lemma aj_232_022 : ¬ adj ![2, 3, 2] ![0, 2, 2] := by decide

lemma aj_232_023 : ¬ adj ![2, 3, 2] ![0, 2, 3] := by decide

lemma aj_232_030 : ¬ adj ![2, 3, 2] ![0, 3, 0] := by decide

lemma aj_232_031 : ¬ adj ![2, 3, 2] ![0, 3, 1] := by decide

lemma aj_232_032 : ¬ adj ![2, 3, 2] ![0, 3, 2] := by decide

lemma aj_232_033 : ¬ adj ![2, 3, 2] ![0, 3, 3] := by decide

lemma aj_232_100 : adj ![2, 3, 2] ![1, 0, 0] := by decide

lemma aj_232_101 : adj ![2, 3, 2] ![1, 0, 1] := by decide

lemma aj_232_102 : ¬ adj ![2, 3, 2] ![1, 0, 2] := by decide

lemma aj_232_103 : adj ![2, 3, 2] ![1, 0, 3] := by decide

lemma aj_232_110 : adj ![2, 3, 2] ![1, 1, 0] := by decide

lemma aj_232_111 : adj ![2, 3, 2] ![1, 1, 1] := by decide

lemma aj_232_112 : ¬ adj ![2, 3, 2] ![1, 1, 2] := by decide

lemma aj_232_113 : adj ![2, 3, 2] ![1, 1, 3] := by decide

lemma aj_232_120 : ¬ adj ![2, 3, 2] ![1, 2, 0] := by decide

lemma aj_232_121 : ¬ adj ![2, 3, 2] ![1, 2, 1] := by decide

lemma aj_232_122 : ¬ adj ![2, 3, 2] ![1, 2, 2] := by decide

lemma aj_232_123 : ¬ adj ![2, 3, 2] ![1, 2, 3] := by decide

lemma aj_232_130 : ¬ adj ![2, 3, 2] ![1, 3, 0] := by decide

lemma aj_232_131 : ¬ adj ![2, 3, 2] ![1, 3, 1] := by decide

lemma aj_232_132 : ¬ adj ![2, 3, 2] ![1, 3, 2] := by decide

lemma aj_232_133 : ¬ adj ![2, 3, 2] ![1, 3, 3] := by decide

lemma aj_232_200 : ¬ adj ![2, 3, 2] ![2, 0, 0] := by decide

lemma aj_232_201 : ¬ adj ![2, 3, 2] ![2, 0, 1] := by decide

lemma aj_232_202 : ¬ adj ![2, 3, 2] ![2, 0, 2] := by decide

lemma aj_232_203 : ¬ adj ![2, 3, 2] ![2, 0, 3] := by decide

lemma aj_232_210 : ¬ adj ![2, 3, 2] ![2, 1, 0] := by decide

lemma aj_232_211 : ¬ adj ![2, 3, 2] ![2, 1, 1] := by decide

lemma aj_232_212 : ¬ adj ![2, 3, 2] ![2, 1, 2] := by decide

lemma aj_232_213 : ¬ adj ![2, 3, 2] ![2, 1, 3] := by decide

lemma aj_232_220 : ¬ adj ![2, 3, 2] ![2, 2, 0] := by decide

lemma aj_232_221 : ¬ adj ![2, 3, 2] ![2, 2, 1] := by decide

lemma aj_232_222 : ¬ adj ![2, 3, 2] ![2, 2, 2] := by decide

lemma aj_232_223 : ¬ adj ![2, 3, 2] ![2, 2, 3] := by decide

lemma aj_232_230 : ¬ adj ![2, 3, 2] ![2, 3, 0] := by decide

lemma aj_232_231 : ¬ adj ![2, 3, 2] ![2, 3, 1] := by decide

lemma aj_232_232 : ¬ adj ![2, 3, 2] ![2, 3, 2] := by decide

lemma aj_232_233 : ¬ adj ![2, 3, 2] ![2, 3, 3] := by decide

lemma aj_232_300 : ¬ adj ![2, 3, 2] ![3, 0, 0] := by decide

lemma aj_232_301 : ¬ adj ![2, 3, 2] ![3, 0, 1] := by decide

lemma aj_232_302 : ¬ adj ![2, 3, 2] ![3, 0, 2] := by decide

lemma aj_232_303 : ¬ adj ![2, 3, 2] ![3, 0, 3] := by decide

lemma aj_232_310 : ¬ adj ![2, 3, 2] ![3, 1, 0] := by decide

lemma aj_232_311 : ¬ adj ![2, 3, 2] ![3, 1, 1] := by decide

lemma aj_232_312 : ¬ adj ![2, 3, 2] ![3, 1, 2] := by decide

lemma aj_232_313 : ¬ adj ![2, 3, 2] ![3, 1, 3] := by decide

lemma aj_232_320 : ¬ adj ![2, 3, 2] ![3, 2, 0] := by decide

lemma aj_232_321 : ¬ adj ![2, 3, 2] ![3, 2, 1] := by decide

lemma aj_232_322 : ¬ adj ![2, 3, 2] ![3, 2, 2] := by decide

lemma aj_232_323 : ¬ adj ![2, 3, 2] ![3, 2, 3] := by decide

lemma aj_232_330 : ¬ adj ![2, 3, 2] ![3, 3, 0] := by decide

lemma aj_232_331 : ¬ adj ![2, 3, 2] ![3, 3, 1] := by decide

lemma aj_232_332 : ¬ adj ![2, 3, 2] ![3, 3, 2] := by decide

lemma aj_232_333 : ¬ adj ![2, 3, 2] ![3, 3, 3] := by decide

lemma aj_301_000 : ¬ adj ![3, 0, 1] ![0, 0, 0] := by decide

lemma aj_301_001 : ¬ adj ![3, 0, 1] ![0, 0, 1] := by decide

lemma aj_301_002 : ¬ adj ![3, 0, 1] ![0, 0, 2] := by decide

lemma aj_301_003 : ¬ adj ![3, 0, 1] ![0, 0, 3] := by decide

lemma aj_301_010 : ¬ adj ![3, 0, 1] ![0, 1, 0] := by decide

lemma aj_301_011 : ¬ adj ![3, 0, 1] ![0, 1, 1] := by decide

lemma aj_301_012 : ¬ adj ![3, 0, 1] ![0, 1, 2] := by decide

lemma aj_301_013 : ¬ adj ![3, 0, 1] ![0, 1, 3] := by decide

lemma aj_301_020 : ¬ adj ![3, 0, 1] ![0, 2, 0] := by decide

lemma aj_301_021 : ¬ adj ![3, 0, 1] ![0, 2, 1] := by decide

lemma aj_301_022 : ¬ adj ![3, 0, 1] ![0, 2, 2] := by decide

lemma aj_301_023 : ¬ adj ![3, 0, 1] ![0, 2, 3] := by decide

lemma aj_301_030 : ¬ adj ![3, 0, 1] ![0, 3, 0] := by decide

lemma aj_301_031 : ¬ adj ![3, 0, 1] ![0, 3, 1] := by decide

lemma aj_301_032 : ¬ adj ![3, 0, 1] ![0, 3, 2] := by decide

lemma aj_301_033 : ¬ adj ![3, 0, 1] ![0, 3, 3] := by decide

lemma aj_301_100 : ¬ adj ![3, 0, 1] ![1, 0, 0] := by decide

lemma aj_301_101 : ¬ adj ![3, 0, 1] ![1, 0, 1] := by decide

lemma aj_301_102 : ¬ adj ![3, 0, 1] ![1, 0, 2] := by decide

lemma aj_301_103 : ¬ adj ![3, 0, 1] ![1, 0, 3] := by decide

lemma aj_301_110 : ¬ adj ![3, 0, 1] ![1, 1, 0] := by decide

lemma aj_301_111 : ¬ adj ![3, 0, 1] ![1, 1, 1] := by decide

lemma aj_301_112 : ¬ adj ![3, 0, 1] ![1, 1, 2] := by decide

lemma aj_301_113 : ¬ adj ![3, 0, 1] ![1, 1, 3] := by decide

lemma aj_301_120 : adj ![3, 0, 1] ![1, 2, 0] := by decide

lemma aj_301_121 : ¬ adj ![3, 0, 1] ![1, 2, 1] := by decide

lemma aj_301_122 : adj ![3, 0, 1] ![1, 2, 2] := by decide

lemma aj_301_123 : adj ![3, 0, 1] ![1, 2, 3] := by decide

lemma aj_301_130 : adj ![3, 0, 1] ![1, 3, 0] := by decide

lemma aj_301_131 : ¬ adj ![3, 0, 1] ![1, 3, 1] := by decide

lemma aj_301_132 : adj ![3, 0, 1] ![1, 3, 2] := by decide

lemma aj_301_133 : adj ![3, 0, 1] ![1, 3, 3] := by decide

lemma aj_301_200 : ¬ adj ![3, 0, 1] ![2, 0, 0] := by decide

lemma aj_301_201 : ¬ adj ![3, 0, 1] ![2, 0, 1] := by decide

lemma aj_301_202 : ¬ adj ![3, 0, 1] ![2, 0, 2] := by decide

lemma aj_301_203 : ¬ adj ![3, 0, 1] ![2, 0, 3] := by decide

lemma aj_301_210 : ¬ adj ![3, 0, 1] ![2, 1, 0] := by decide

lemma aj_301_211 : ¬ adj ![3, 0, 1] ![2, 1, 1] := by decide

lemma aj_301_212 : ¬ adj ![3, 0, 1] ![2, 1, 2] := by decide

lemma aj_301_213 : ¬ adj ![3, 0, 1] ![2, 1, 3] := by decide

lemma aj_301_220 : adj ![3, 0, 1] ![2, 2, 0] := by decide

lemma aj_301_221 : ¬ adj ![3, 0, 1] ![2, 2, 1] := by decide

lemma aj_301_222 : adj ![3, 0, 1] ![2, 2, 2] := by decide

lemma aj_301_223 : adj ![3, 0, 1] ![2, 2, 3] := by decide

lemma aj_301_230 : adj ![3, 0, 1] ![2, 3, 0] := by decide

lemma aj_301_231 : ¬ adj ![3, 0, 1] ![2, 3, 1] := by decide

lemma aj_301_232 : adj ![3, 0, 1] ![2, 3, 2] := by decide

lemma aj_301_233 : adj ![3, 0, 1] ![2, 3, 3] := by decide

lemma aj_301_300 : ¬ adj ![3, 0, 1] ![3, 0, 0] := by decide

lemma aj_301_301 : ¬ adj ![3, 0, 1] ![3, 0, 1] := by decide

lemma aj_301_302 : ¬ adj ![3, 0, 1] ![3, 0, 2] := by decide

lemma aj_301_303 : ¬ adj ![3, 0, 1] ![3, 0, 3] := by decide

lemma aj_301_310 : ¬ adj ![3, 0, 1] ![3, 1, 0] := by decide

lemma aj_301_311 : ¬ adj ![3, 0, 1] ![3, 1, 1] := by decide

lemma aj_301_312 : ¬ adj ![3, 0, 1] ![3, 1, 2] := by decide

lemma aj_301_313 : ¬ adj ![3, 0, 1] ![3, 1, 3] := by decide

lemma aj_301_320 : ¬ adj ![3, 0, 1] ![3, 2, 0] := by decide

lemma aj_301_321 : ¬ adj ![3, 0, 1] ![3, 2, 1] := by decide

lemma aj_301_322 : ¬ adj ![3, 0, 1] ![3, 2, 2] := by decide

lemma aj_301_323 : ¬ adj ![3, 0, 1] ![3, 2, 3] := by decide

lemma aj_301_330 : ¬ adj ![3, 0, 1] ![3, 3, 0] := by decide

lemma aj_301_331 : ¬ adj ![3, 0, 1] ![3, 3, 1] := by decide

lemma aj_301_332 : ¬ adj ![3, 0, 1] ![3, 3, 2] := by decide

lemma aj_301_333 : ¬ adj ![3, 0, 1] ![3, 3, 3] := by decide

lemma aj_302_000 : ¬ adj ![3, 0, 2] ![0, 0, 0] := by decide

lemma aj_302_001 : ¬ adj ![3, 0, 2] ![0, 0, 1] := by decide

lemma aj_302_002 : ¬ adj ![3, 0, 2] ![0, 0, 2] := by decide

lemma aj_302_003 : ¬ adj ![3, 0, 2] ![0, 0, 3] := by decide

lemma aj_302_010 : ¬ adj ![3, 0, 2] ![0, 1, 0] := by decide

lemma aj_302_011 : ¬ adj ![3, 0, 2] ![0, 1, 1] := by decide

lemma aj_302_012 : ¬ adj ![3, 0, 2] ![0, 1, 2] := by decide

lemma aj_302_013 : ¬ adj ![3, 0, 2] ![0, 1, 3] := by decide

lemma aj_302_020 : ¬ adj ![3, 0, 2] ![0, 2, 0] := by decide

lemma aj_302_021 : ¬ adj ![3, 0, 2] ![0, 2, 1] := by decide

lemma aj_302_022 : ¬ adj ![3, 0, 2] ![0, 2, 2] := by decide

lemma aj_302_023 : ¬ adj ![3, 0, 2] ![0, 2, 3] := by decide

lemma aj_302_030 : ¬ adj ![3, 0, 2] ![0, 3, 0] := by decide

lemma aj_302_031 : ¬ adj ![3, 0, 2] ![0, 3, 1] := by decide

lemma aj_302_032 : ¬ adj ![3, 0, 2] ![0, 3, 2] := by decide

lemma aj_302_033 : ¬ adj ![3, 0, 2] ![0, 3, 3] := by decide

lemma aj_302_100 : ¬ adj ![3, 0, 2] ![1, 0, 0] := by decide

lemma aj_302_101 : ¬ adj ![3, 0, 2] ![1, 0, 1] := by decide

lemma aj_302_102 : ¬ adj ![3, 0, 2] ![1, 0, 2] := by decide

lemma aj_302_103 : ¬ adj ![3, 0, 2] ![1, 0, 3] := by decide

lemma aj_302_110 : adj ![3, 0, 2] ![1, 1, 0] := by decide

lemma aj_302_111 : adj ![3, 0, 2] ![1, 1, 1] := by decide

lemma aj_302_112 : ¬ adj ![3, 0, 2] ![1, 1, 2] := by decide

lemma aj_302_113 : adj ![3, 0, 2] ![1, 1, 3] := by decide

lemma aj_302_120 : ¬ adj ![3, 0, 2] ![1, 2, 0] := by decide

lemma aj_302_121 : ¬ adj ![3, 0, 2] ![1, 2, 1] := by decide

lemma aj_302_122 : ¬ adj ![3, 0, 2] ![1, 2, 2] := by decide

lemma aj_302_123 : ¬ adj ![3, 0, 2] ![1, 2, 3] := by decide

lemma aj_302_130 : adj ![3, 0, 2] ![1, 3, 0] := by decide

lemma aj_302_131 : adj ![3, 0, 2] ![1, 3, 1] := by decide

lemma aj_302_132 : ¬ adj ![3, 0, 2] ![1, 3, 2] := by decide

lemma aj_302_133 : adj ![3, 0, 2] ![1, 3, 3] := by decide

lemma aj_302_200 : ¬ adj ![3, 0, 2] ![2, 0, 0] := by decide

lemma aj_302_201 : ¬ adj ![3, 0, 2] ![2, 0, 1] := by decide

lemma aj_302_202 : ¬ adj ![3, 0, 2] ![2, 0, 2] := by decide

lemma aj_302_203 : ¬ adj ![3, 0, 2] ![2, 0, 3] := by decide

lemma aj_302_210 : adj ![3, 0, 2] ![2, 1, 0] := by decide

lemma aj_302_211 : adj ![3, 0, 2] ![2, 1, 1] := by decide

lemma aj_302_212 : ¬ adj ![3, 0, 2] ![2, 1, 2] := by decide

lemma aj_302_213 : adj ![3, 0, 2] ![2, 1, 3] := by decide

lemma aj_302_220 : ¬ adj ![3, 0, 2] ![2, 2, 0] := by decide

lemma aj_302_221 : ¬ adj ![3, 0, 2] ![2, 2, 1] := by decide

lemma aj_302_222 : ¬ adj ![3, 0, 2] ![2, 2, 2] := by decide

lemma aj_302_223 : ¬ adj ![3, 0, 2] ![2, 2, 3] := by decide

lemma aj_302_230 : adj ![3, 0, 2] ![2, 3, 0] := by decide

lemma aj_302_231 : adj ![3, 0, 2] ![2, 3, 1] := by decide

lemma aj_302_232 : ¬ adj ![3, 0, 2] ![2, 3, 2] := by decide

lemma aj_302_233 : adj ![3, 0, 2] ![2, 3, 3] := by decide

lemma aj_302_300 : ¬ adj ![3, 0, 2] ![3, 0, 0] := by decide

lemma aj_302_301 : ¬ adj ![3, 0, 2] ![3, 0, 1] := by decide

lemma aj_302_302 : ¬ adj ![3, 0, 2] ![3, 0, 2] := by decide

lemma aj_302_303 : ¬ adj ![3, 0, 2] ![3, 0, 3] := by decide

lemma aj_302_310 : ¬ adj ![3, 0, 2] ![3, 1, 0] := by decide

lemma aj_302_311 : ¬ adj ![3, 0, 2] ![3, 1, 1] := by decide

lemma aj_302_312 : ¬ adj ![3, 0, 2] ![3, 1, 2] := by decide

lemma aj_302_313 : ¬ adj ![3, 0, 2] ![3, 1, 3] := by decide

lemma aj_302_320 : ¬ adj ![3, 0, 2] ![3, 2, 0] := by decide

lemma aj_302_321 : ¬ adj ![3, 0, 2] ![3, 2, 1] := by decide

lemma aj_302_322 : ¬ adj ![3, 0, 2] ![3, 2, 2] := by decide

lemma aj_302_323 : ¬ adj ![3, 0, 2] ![3, 2, 3] := by decide

lemma aj_302_330 : ¬ adj ![3, 0, 2] ![3, 3, 0] := by decide

lemma aj_302_331 : ¬ adj ![3, 0, 2] ![3, 3, 1] := by decide

lemma aj_302_332 : ¬ adj ![3, 0, 2] ![3, 3, 2] := by decide

lemma aj_302_333 : ¬ adj ![3, 0, 2] ![3, 3, 3] := by decide

lemma aj_303_000 : ¬ adj ![3, 0, 3] ![0, 0, 0] := by decide

lemma aj_303_001 : ¬ adj ![3, 0, 3] ![0, 0, 1] := by decide

lemma aj_303_002 : ¬ adj ![3, 0, 3] ![0, 0, 2] := by decide

lemma aj_303_003 : ¬ adj ![3, 0, 3] ![0, 0, 3] := by decide

lemma aj_303_010 : ¬ adj ![3, 0, 3] ![0, 1, 0] := by decide

lemma aj_303_011 : ¬ adj ![3, 0, 3] ![0, 1, 1] := by decide

lemma aj_303_012 : ¬ adj ![3, 0, 3] ![0, 1, 2] := by decide

lemma aj_303_013 : ¬ adj ![3, 0, 3] ![0, 1, 3] := by decide

lemma aj_303_020 : ¬ adj ![3, 0, 3] ![0, 2, 0] := by decide

lemma aj_303_021 : ¬ adj ![3, 0, 3] ![0, 2, 1] := by decide

lemma aj_303_022 : ¬ adj ![3, 0, 3] ![0, 2, 2] := by decide

lemma aj_303_023 : ¬ adj ![3, 0, 3] ![0, 2, 3] := by decide

lemma aj_303_030 : ¬ adj ![3, 0, 3] ![0, 3, 0] := by decide

lemma aj_303_031 : ¬ adj ![3, 0, 3] ![0, 3, 1] := by decide

lemma aj_303_032 : ¬ adj ![3, 0, 3] ![0, 3, 2] := by decide

lemma aj_303_033 : ¬ adj ![3, 0, 3] ![0, 3, 3] := by decide

lemma aj_303_100 : ¬ adj ![3, 0, 3] ![1, 0, 0] := by decide

lemma aj_303_101 : ¬ adj ![3, 0, 3] ![1, 0, 1] := by decide

lemma aj_303_102 : ¬ adj ![3, 0, 3] ![1, 0, 2] := by decide

lemma aj_303_103 : ¬ adj ![3, 0, 3] ![1, 0, 3] := by decide

lemma aj_303_110 : adj ![3, 0, 3] ![1, 1, 0] := by decide

lemma aj_303_111 : adj ![3, 0, 3] ![1, 1, 1] := by decide

lemma aj_303_112 : adj ![3, 0, 3] ![1, 1, 2] := by decide

lemma aj_303_113 : ¬ adj ![3, 0, 3] ![1, 1, 3] := by decide

lemma aj_303_120 : adj ![3, 0, 3] ![1, 2, 0] := by decide

lemma aj_303_121 : adj ![3, 0, 3] ![1, 2, 1] := by decide

lemma aj_303_122 : adj ![3, 0, 3] ![1, 2, 2] := by decide

lemma aj_303_123 : ¬ adj ![3, 0, 3] ![1, 2, 3] := by decide

lemma aj_303_130 : ¬ adj ![3, 0, 3] ![1, 3, 0] := by decide

lemma aj_303_131 : ¬ adj ![3, 0, 3] ![1, 3, 1] := by decide

lemma aj_303_132 : ¬ adj ![3, 0, 3] ![1, 3, 2] := by decide

lemma aj_303_133 : ¬ adj ![3, 0, 3] ![1, 3, 3] := by decide

lemma aj_303_200 : ¬ adj ![3, 0, 3] ![2, 0, 0] := by decide

lemma aj_303_201 : ¬ adj ![3, 0, 3] ![2, 0, 1] := by decide

lemma aj_303_202 : ¬ adj ![3, 0, 3] ![2, 0, 2] := by decide

lemma aj_303_203 : ¬ adj ![3, 0, 3] ![2, 0, 3] := by decide

lemma aj_303_210 : adj ![3, 0, 3] ![2, 1, 0] := by decide

lemma aj_303_211 : adj ![3, 0, 3] ![2, 1, 1] := by decide

lemma aj_303_212 : adj ![3, 0, 3] ![2, 1, 2] := by decide

lemma aj_303_213 : ¬ adj ![3, 0, 3] ![2, 1, 3] := by decide

lemma aj_303_220 : adj ![3, 0, 3] ![2, 2, 0] := by decide

lemma aj_303_221 : adj ![3, 0, 3] ![2, 2, 1] := by decide

lemma aj_303_222 : adj ![3, 0, 3] ![2, 2, 2] := by decide

lemma aj_303_223 : ¬ adj ![3, 0, 3] ![2, 2, 3] := by decide

lemma aj_303_230 : ¬ adj ![3, 0, 3] ![2, 3, 0] := by decide

lemma aj_303_231 : ¬ adj ![3, 0, 3] ![2, 3, 1] := by decide

lemma aj_303_232 : ¬ adj ![3, 0, 3] ![2, 3, 2] := by decide

lemma aj_303_233 : ¬ adj ![3, 0, 3] ![2, 3, 3] := by decide

lemma aj_303_300 : ¬ adj ![3, 0, 3] ![3, 0, 0] := by decide

lemma aj_303_301 : ¬ adj ![3, 0, 3] ![3, 0, 1] := by decide

lemma aj_303_302 : ¬ adj ![3, 0, 3] ![3, 0, 2] := by decide

lemma aj_303_303 : ¬ adj ![3, 0, 3] ![3, 0, 3] := by decide

lemma aj_303_310 : ¬ adj ![3, 0, 3] ![3, 1, 0] := by decide

lemma aj_303_311 : ¬ adj ![3, 0, 3] ![3, 1, 1] := by decide

lemma aj_303_312 : ¬ adj ![3, 0, 3] ![3, 1, 2] := by decide

lemma aj_303_313 : ¬ adj ![3, 0, 3] ![3, 1, 3] := by decide

lemma aj_303_320 : ¬ adj ![3, 0, 3] ![3, 2, 0] := by decide

lemma aj_303_321 : ¬ adj ![3, 0, 3] ![3, 2, 1] := by decide

lemma aj_303_322 : ¬ adj ![3, 0, 3] ![3, 2, 2] := by decide

lemma aj_303_323 : ¬ adj ![3, 0, 3] ![3, 2, 3] := by decide

lemma aj_303_330 : ¬ adj ![3, 0, 3] ![3, 3, 0] := by decide

lemma aj_303_331 : ¬ adj ![3, 0, 3] ![3, 3, 1] := by decide

lemma aj_303_332 : ¬ adj ![3, 0, 3] ![3, 3, 2] := by decide

lemma aj_303_333 : ¬ adj ![3, 0, 3] ![3, 3, 3] := by decide

lemma aj_310_000 : ¬ adj ![3, 1, 0] ![0, 0, 0] := by decide

lemma aj_310_001 : ¬ adj ![3, 1, 0] ![0, 0, 1] := by decide

lemma aj_310_002 : ¬ adj ![3, 1, 0] ![0, 0, 2] := by decide

lemma aj_310_003 : ¬ adj ![3, 1, 0] ![0, 0, 3] := by decide

lemma aj_310_010 : ¬ adj ![3, 1, 0] ![0, 1, 0] := by decide

lemma aj_310_011 : ¬ adj ![3, 1, 0] ![0, 1, 1] := by decide

lemma aj_310_012 : ¬ adj ![3, 1, 0] ![0, 1, 2] := by decide

lemma aj_310_013 : ¬ adj ![3, 1, 0] ![0, 1, 3] := by decide

lemma aj_310_020 : ¬ adj ![3, 1, 0] ![0, 2, 0] := by decide

lemma aj_310_021 : adj ![3, 1, 0] ![0, 2, 1] := by decide

lemma aj_310_022 : adj ![3, 1, 0] ![0, 2, 2] := by decide

lemma aj_310_023 : adj ![3, 1, 0] ![0, 2, 3] := by decide

lemma aj_310_030 : ¬ adj ![3, 1, 0] ![0, 3, 0] := by decide

lemma aj_310_031 : adj ![3, 1, 0] ![0, 3, 1] := by decide

lemma aj_310_032 : adj ![3, 1, 0] ![0, 3, 2] := by decide

lemma aj_310_033 : adj ![3, 1, 0] ![0, 3, 3] := by decide

lemma aj_310_100 : ¬ adj ![3, 1, 0] ![1, 0, 0] := by decide

lemma aj_310_101 : ¬ adj ![3, 1, 0] ![1, 0, 1] := by decide

lemma aj_310_102 : ¬ adj ![3, 1, 0] ![1, 0, 2] := by decide

lemma aj_310_103 : ¬ adj ![3, 1, 0] ![1, 0, 3] := by decide

lemma aj_310_110 : ¬ adj ![3, 1, 0] ![1, 1, 0] := by decide

lemma aj_310_111 : ¬ adj ![3, 1, 0] ![1, 1, 1] := by decide

lemma aj_310_112 : ¬ adj ![3, 1, 0] ![1, 1, 2] := by decide

lemma aj_310_113 : ¬ adj ![3, 1, 0] ![1, 1, 3] := by decide

lemma aj_310_120 : ¬ adj ![3, 1, 0] ![1, 2, 0] := by decide

lemma aj_310_121 : ¬ adj ![3, 1, 0] ![1, 2, 1] := by decide

lemma aj_310_122 : ¬ adj ![3, 1, 0] ![1, 2, 2] := by decide

lemma aj_310_123 : ¬ adj ![3, 1, 0] ![1, 2, 3] := by decide

lemma aj_310_130 : ¬ adj ![3, 1, 0] ![1, 3, 0] := by decide

lemma aj_310_131 : ¬ adj ![3, 1, 0] ![1, 3, 1] := by decide

lemma aj_310_132 : ¬ adj ![3, 1, 0] ![1, 3, 2] := by decide

lemma aj_310_133 : ¬ adj ![3, 1, 0] ![1, 3, 3] := by decide

lemma aj_310_200 : ¬ adj ![3, 1, 0] ![2, 0, 0] := by decide

lemma aj_310_201 : ¬ adj ![3, 1, 0] ![2, 0, 1] := by decide

lemma aj_310_202 : ¬ adj ![3, 1, 0] ![2, 0, 2] := by decide

lemma aj_310_203 : ¬ adj ![3, 1, 0] ![2, 0, 3] := by decide

lemma aj_310_210 : ¬ adj ![3, 1, 0] ![2, 1, 0] := by decide

lemma aj_310_211 : ¬ adj ![3, 1, 0] ![2, 1, 1] := by decide

lemma aj_310_212 : ¬ adj ![3, 1, 0] ![2, 1, 2] := by decide

lemma aj_310_213 : ¬ adj ![3, 1, 0] ![2, 1, 3] := by decide

lemma aj_310_220 : ¬ adj ![3, 1, 0] ![2, 2, 0] := by decide

lemma aj_310_221 : adj ![3, 1, 0] ![2, 2, 1] := by decide

lemma aj_310_222 : adj ![3, 1, 0] ![2, 2, 2] := by decide

lemma aj_310_223 : adj ![3, 1, 0] ![2, 2, 3] := by decide

lemma aj_310_230 : ¬ adj ![3, 1, 0] ![2, 3, 0] := by decide

lemma aj_310_231 : adj ![3, 1, 0] ![2, 3, 1] := by decide

lemma aj_310_232 : adj ![3, 1, 0] ![2, 3, 2] := by decide

lemma aj_310_233 : adj ![3, 1, 0] ![2, 3, 3] := by decide

lemma aj_310_300 : ¬ adj ![3, 1, 0] ![3, 0, 0] := by decide

lemma aj_310_301 : ¬ adj ![3, 1, 0] ![3, 0, 1] := by decide

lemma aj_310_302 : ¬ adj ![3, 1, 0] ![3, 0, 2] := by decide

lemma aj_310_303 : ¬ adj ![3, 1, 0] ![3, 0, 3] := by decide

lemma aj_310_310 : ¬ adj ![3, 1, 0] ![3, 1, 0] := by decide

lemma aj_310_311 : ¬ adj ![3, 1, 0] ![3, 1, 1] := by decide

lemma aj_310_312 : ¬ adj ![3, 1, 0] ![3, 1, 2] := by decide

lemma aj_310_313 : ¬ adj ![3, 1, 0] ![3, 1, 3] := by decide

lemma aj_310_320 : ¬ adj ![3, 1, 0] ![3, 2, 0] := by decide

lemma aj_310_321 : ¬ adj ![3, 1, 0] ![3, 2, 1] := by decide

lemma aj_310_322 : ¬ adj ![3, 1, 0] ![3, 2, 2] := by decide

lemma aj_310_323 : ¬ adj ![3, 1, 0] ![3, 2, 3] := by decide

lemma aj_310_330 : ¬ adj ![3, 1, 0] ![3, 3, 0] := by decide

lemma aj_310_331 : ¬ adj ![3, 1, 0] ![3, 3, 1] := by decide

lemma aj_310_332 : ¬ adj ![3, 1, 0] ![3, 3, 2] := by decide

lemma aj_310_333 : ¬ adj ![3, 1, 0] ![3, 3, 3] := by decide

lemma aj_312_000 : adj ![3, 1, 2] ![0, 0, 0] := by decide

lemma aj_312_001 : adj ![3, 1, 2] ![0, 0, 1] := by decide

lemma aj_312_002 : ¬ adj ![3, 1, 2] ![0, 0, 2] := by decide

lemma aj_312_003 : adj ![3, 1, 2] ![0, 0, 3] := by decide

lemma aj_312_010 : ¬ adj ![3, 1, 2] ![0, 1, 0] := by decide

lemma aj_312_011 : ¬ adj ![3, 1, 2] ![0, 1, 1] := by decide

lemma aj_312_012 : ¬ adj ![3, 1, 2] ![0, 1, 2] := by decide

lemma aj_312_013 : ¬ adj ![3, 1, 2] ![0, 1, 3] := by decide

lemma aj_312_020 : ¬ adj ![3, 1, 2] ![0, 2, 0] := by decide

lemma aj_312_021 : ¬ adj ![3, 1, 2] ![0, 2, 1] := by decide

lemma aj_312_022 : ¬ adj ![3, 1, 2] ![0, 2, 2] := by decide

lemma aj_312_023 : ¬ adj ![3, 1, 2] ![0, 2, 3] := by decide

lemma aj_312_030 : adj ![3, 1, 2] ![0, 3, 0] := by decide

lemma aj_312_031 : adj ![3, 1, 2] ![0, 3, 1] := by decide

lemma aj_312_032 : ¬ adj ![3, 1, 2] ![0, 3, 2] := by decide

lemma aj_312_033 : adj ![3, 1, 2] ![0, 3, 3] := by decide

lemma aj_312_100 : ¬ adj ![3, 1, 2] ![1, 0, 0] := by decide

lemma aj_312_101 : ¬ adj ![3, 1, 2] ![1, 0, 1] := by decide

lemma aj_312_102 : ¬ adj ![3, 1, 2] ![1, 0, 2] := by decide

lemma aj_312_103 : ¬ adj ![3, 1, 2] ![1, 0, 3] := by decide

lemma aj_312_110 : ¬ adj ![3, 1, 2] ![1, 1, 0] := by decide

lemma aj_312_111 : ¬ adj ![3, 1, 2] ![1, 1, 1] := by decide

lemma aj_312_112 : ¬ adj ![3, 1, 2] ![1, 1, 2] := by decide

lemma aj_312_113 : ¬ adj ![3, 1, 2] ![1, 1, 3] := by decide

lemma aj_312_120 : ¬ adj ![3, 1, 2] ![1, 2, 0] := by decide

lemma aj_312_121 : ¬ adj ![3, 1, 2] ![1, 2, 1] := by decide

lemma aj_312_122 : ¬ adj ![3, 1, 2] ![1, 2, 2] := by decide

lemma aj_312_123 : ¬ adj ![3, 1, 2] ![1, 2, 3] := by decide

lemma aj_312_130 : ¬ adj ![3, 1, 2] ![1, 3, 0] := by decide

lemma aj_312_131 : ¬ adj ![3, 1, 2] ![1, 3, 1] := by decide

lemma aj_312_132 : ¬ adj ![3, 1, 2] ![1, 3, 2] := by decide

lemma aj_312_133 : ¬ adj ![3, 1, 2] ![1, 3, 3] := by decide

lemma aj_312_200 : adj ![3, 1, 2] ![2, 0, 0] := by decide

lemma aj_312_201 : adj ![3, 1, 2] ![2, 0, 1] := by decide

lemma aj_312_202 : ¬ adj ![3, 1, 2] ![2, 0, 2] := by decide

lemma aj_312_203 : adj ![3, 1, 2] ![2, 0, 3] := by decide

lemma aj_312_210 : ¬ adj ![3, 1, 2] ![2, 1, 0] := by decide

lemma aj_312_211 : ¬ adj ![3, 1, 2] ![2, 1, 1] := by decide

lemma aj_312_212 : ¬ adj ![3, 1, 2] ![2, 1, 2] := by decide

lemma aj_312_213 : ¬ adj ![3, 1, 2] ![2, 1, 3] := by decide

lemma aj_312_220 : ¬ adj ![3, 1, 2] ![2, 2, 0] := by decide

lemma aj_312_221 : ¬ adj ![3, 1, 2] ![2, 2, 1] := by decide

lemma aj_312_222 : ¬ adj ![3, 1, 2] ![2, 2, 2] := by decide

lemma aj_312_223 : ¬ adj ![3, 1, 2] ![2, 2, 3] := by decide

lemma aj_312_230 : adj ![3, 1, 2] ![2, 3, 0] := by decide

lemma aj_312_231 : adj ![3, 1, 2] ![2, 3, 1] := by decide

lemma aj_312_232 : ¬ adj ![3, 1, 2] ![2, 3, 2] := by decide

lemma aj_312_233 : adj ![3, 1, 2] ![2, 3, 3] := by decide

lemma aj_312_300 : ¬ adj ![3, 1, 2] ![3, 0, 0] := by decide

lemma aj_312_301 : ¬ adj ![3, 1, 2] ![3, 0, 1] := by decide

lemma aj_312_302 : ¬ adj ![3, 1, 2] ![3, 0, 2] := by decide

lemma aj_312_303 : ¬ adj ![3, 1, 2] ![3, 0, 3] := by decide

lemma aj_312_310 : ¬ adj ![3, 1, 2] ![3, 1, 0] := by decide

lemma aj_312_311 : ¬ adj ![3, 1, 2] ![3, 1, 1] := by decide

lemma aj_312_312 : ¬ adj ![3, 1, 2] ![3, 1, 2] := by decide

lemma aj_312_313 : ¬ adj ![3, 1, 2] ![3, 1, 3] := by decide

lemma aj_312_320 : ¬ adj ![3, 1, 2] ![3, 2, 0] := by decide

lemma aj_312_321 : ¬ adj ![3, 1, 2] ![3, 2, 1] := by decide

lemma aj_312_322 : ¬ adj ![3, 1, 2] ![3, 2, 2] := by decide

lemma aj_312_323 : ¬ adj ![3, 1, 2] ![3, 2, 3] := by decide

lemma aj_312_330 : ¬ adj ![3, 1, 2] ![3, 3, 0] := by decide

lemma aj_312_331 : ¬ adj ![3, 1, 2] ![3, 3, 1] := by decide

lemma aj_312_332 : ¬ adj ![3, 1, 2] ![3, 3, 2] := by decide

lemma aj_312_333 : ¬ adj ![3, 1, 2] ![3, 3, 3] := by decide

lemma aj_313_000 : adj ![3, 1, 3] ![0, 0, 0] := by decide

lemma aj_313_001 : adj ![3, 1, 3] ![0, 0, 1] := by decide

lemma aj_313_002 : adj ![3, 1, 3] ![0, 0, 2] := by decide

lemma aj_313_003 : ¬ adj ![3, 1, 3] ![0, 0, 3] := by decide

lemma aj_313_010 : ¬ adj ![3, 1, 3] ![0, 1, 0] := by decide

lemma aj_313_011 : ¬ adj ![3, 1, 3] ![0, 1, 1] := by decide

lemma aj_313_012 : ¬ adj ![3, 1, 3] ![0, 1, 2] := by decide

lemma aj_313_013 : ¬ adj ![3, 1, 3] ![0, 1, 3] := by decide

lemma aj_313_020 : adj ![3, 1, 3] ![0, 2, 0] := by decide

lemma aj_313_021 : adj ![3, 1, 3] ![0, 2, 1] := by decide

lemma aj_313_022 : adj ![3, 1, 3] ![0, 2, 2] := by decide

lemma aj_313_023 : ¬ adj ![3, 1, 3] ![0, 2, 3] := by decide

lemma aj_313_030 : ¬ adj ![3, 1, 3] ![0, 3, 0] := by decide

lemma aj_313_031 : ¬ adj ![3, 1, 3] ![0, 3, 1] := by decide

lemma aj_313_032 : ¬ adj ![3, 1, 3] ![0, 3, 2] := by decide

lemma aj_313_033 : ¬ adj ![3, 1, 3] ![0, 3, 3] := by decide

lemma aj_313_100 : ¬ adj ![3, 1, 3] ![1, 0, 0] := by decide

lemma aj_313_101 : ¬ adj ![3, 1, 3] ![1, 0, 1] := by decide

lemma aj_313_102 : ¬ adj ![3, 1, 3] ![1, 0, 2] := by decide

lemma aj_313_103 : ¬ adj ![3, 1, 3] ![1, 0, 3] := by decide

lemma aj_313_110 : ¬ adj ![3, 1, 3] ![1, 1, 0] := by decide

lemma aj_313_111 : ¬ adj ![3, 1, 3] ![1, 1, 1] := by decide

lemma aj_313_112 : ¬ adj ![3, 1, 3] ![1, 1, 2] := by decide

lemma aj_313_113 : ¬ adj ![3, 1, 3] ![1, 1, 3] := by decide

lemma aj_313_120 : ¬ adj ![3, 1, 3] ![1, 2, 0] := by decide

lemma aj_313_121 : ¬ adj ![3, 1, 3] ![1, 2, 1] := by decide

lemma aj_313_122 : ¬ adj ![3, 1, 3] ![1, 2, 2] := by decide

lemma aj_313_123 : ¬ adj ![3, 1, 3] ![1, 2, 3] := by decide

lemma aj_313_130 : ¬ adj ![3, 1, 3] ![1, 3, 0] := by decide

lemma aj_313_131 : ¬ adj ![3, 1, 3] ![1, 3, 1] := by decide

lemma aj_313_132 : ¬ adj ![3, 1, 3] ![1, 3, 2] := by decide

lemma aj_313_133 : ¬ adj ![3, 1, 3] ![1, 3, 3] := by decide

lemma aj_313_200 : adj ![3, 1, 3] ![2, 0, 0] := by decide

lemma aj_313_201 : adj ![3, 1, 3] ![2, 0, 1] := by decide

lemma aj_313_202 : adj ![3, 1, 3] ![2, 0, 2] := by decide

lemma aj_313_203 : ¬ adj ![3, 1, 3] ![2, 0, 3] := by decide

lemma aj_313_210 : ¬ adj ![3, 1, 3] ![2, 1, 0] := by decide

lemma aj_313_211 : ¬ adj ![3, 1, 3] ![2, 1, 1] := by decide

lemma aj_313_212 : ¬ adj ![3, 1, 3] ![2, 1, 2] := by decide

lemma aj_313_213 : ¬ adj ![3, 1, 3] ![2, 1, 3] := by decide

lemma aj_313_220 : adj ![3, 1, 3] ![2, 2, 0] := by decide

lemma aj_313_221 : adj ![3, 1, 3] ![2, 2, 1] := by decide

lemma aj_313_222 : adj ![3, 1, 3] ![2, 2, 2] := by decide

lemma aj_313_223 : ¬ adj ![3, 1, 3] ![2, 2, 3] := by decide

lemma aj_313_230 : ¬ adj ![3, 1, 3] ![2, 3, 0] := by decide

lemma aj_313_231 : ¬ adj ![3, 1, 3] ![2, 3, 1] := by decide

lemma aj_313_232 : ¬ adj ![3, 1, 3] ![2, 3, 2] := by decide

lemma aj_313_233 : ¬ adj ![3, 1, 3] ![2, 3, 3] := by decide

lemma aj_313_300 : ¬ adj ![3, 1, 3] ![3, 0, 0] := by decide

lemma aj_313_301 : ¬ adj ![3, 1, 3] ![3, 0, 1] := by decide

lemma aj_313_302 : ¬ adj ![3, 1, 3] ![3, 0, 2] := by decide

lemma aj_313_303 : ¬ adj ![3, 1, 3] ![3, 0, 3] := by decide

lemma aj_313_310 : ¬ adj ![3, 1, 3] ![3, 1, 0] := by decide

lemma aj_313_311 : ¬ adj ![3, 1, 3] ![3, 1, 1] := by decide

lemma aj_313_312 : ¬ adj ![3, 1, 3] ![3, 1, 2] := by decide

lemma aj_313_313 : ¬ adj ![3, 1, 3] ![3, 1, 3] := by decide

lemma aj_313_320 : ¬ adj ![3, 1, 3] ![3, 2, 0] := by decide

lemma aj_313_321 : ¬ adj ![3, 1, 3] ![3, 2, 1] := by decide

lemma aj_313_322 : ¬ adj ![3, 1, 3] ![3, 2, 2] := by decide

lemma aj_313_323 : ¬ adj ![3, 1, 3] ![3, 2, 3] := by decide

lemma aj_313_330 : ¬ adj ![3, 1, 3] ![3, 3, 0] := by decide

lemma aj_313_331 : ¬ adj ![3, 1, 3] ![3, 3, 1] := by decide

lemma aj_313_332 : ¬ adj ![3, 1, 3] ![3, 3, 2] := by decide

lemma aj_313_333 : ¬ adj ![3, 1, 3] ![3, 3, 3] := by decide

lemma aj_320_000 : ¬ adj ![3, 2, 0] ![0, 0, 0] := by decide

lemma aj_320_001 : ¬ adj ![3, 2, 0] ![0, 0, 1] := by decide

lemma aj_320_002 : ¬ adj ![3, 2, 0] ![0, 0, 2] := by decide

lemma aj_320_003 : ¬ adj ![3, 2, 0] ![0, 0, 3] := by decide

lemma aj_320_010 : ¬ adj ![3, 2, 0] ![0, 1, 0] := by decide

lemma aj_320_011 : adj ![3, 2, 0] ![0, 1, 1] := by decide

lemma aj_320_012 : adj ![3, 2, 0] ![0, 1, 2] := by decide

lemma aj_320_013 : adj ![3, 2, 0] ![0, 1, 3] := by decide

lemma aj_320_020 : ¬ adj ![3, 2, 0] ![0, 2, 0] := by decide

lemma aj_320_021 : ¬ adj ![3, 2, 0] ![0, 2, 1] := by decide

lemma aj_320_022 : ¬ adj ![3, 2, 0] ![0, 2, 2] := by decide

lemma aj_320_023 : ¬ adj ![3, 2, 0] ![0, 2, 3] := by decide

lemma aj_320_030 : ¬ adj ![3, 2, 0] ![0, 3, 0] := by decide

lemma aj_320_031 : adj ![3, 2, 0] ![0, 3, 1] := by decide

lemma aj_320_032 : adj ![3, 2, 0] ![0, 3, 2] := by decide

lemma aj_320_033 : adj ![3, 2, 0] ![0, 3, 3] := by decide

lemma aj_320_100 : ¬ adj ![3, 2, 0] ![1, 0, 0] := by decide

lemma aj_320_101 : ¬ adj ![3, 2, 0] ![1, 0, 1] := by decide

lemma aj_320_102 : ¬ adj ![3, 2, 0] ![1, 0, 2] := by decide

lemma aj_320_103 : ¬ adj ![3, 2, 0] ![1, 0, 3] := by decide

lemma aj_320_110 : ¬ adj ![3, 2, 0] ![1, 1, 0] := by decide

lemma aj_320_111 : adj ![3, 2, 0] ![1, 1, 1] := by decide

lemma aj_320_112 : adj ![3, 2, 0] ![1, 1, 2] := by decide

lemma aj_320_113 : adj ![3, 2, 0] ![1, 1, 3] := by decide

lemma aj_320_120 : ¬ adj ![3, 2, 0] ![1, 2, 0] := by decide

lemma aj_320_121 : ¬ adj ![3, 2, 0] ![1, 2, 1] := by decide

lemma aj_320_122 : ¬ adj ![3, 2, 0] ![1, 2, 2] := by decide

lemma aj_320_123 : ¬ adj ![3, 2, 0] ![1, 2, 3] := by decide

lemma aj_320_130 : ¬ adj ![3, 2, 0] ![1, 3, 0] := by decide

lemma aj_320_131 : adj ![3, 2, 0] ![1, 3, 1] := by decide

lemma aj_320_132 : adj ![3, 2, 0] ![1, 3, 2] := by decide

lemma aj_320_133 : adj ![3, 2, 0] ![1, 3, 3] := by decide

lemma aj_320_200 : ¬ adj ![3, 2, 0] ![2, 0, 0] := by decide

lemma aj_320_201 : ¬ adj ![3, 2, 0] ![2, 0, 1] := by decide

lemma aj_320_202 : ¬ adj ![3, 2, 0] ![2, 0, 2] := by decide

lemma aj_320_203 : ¬ adj ![3, 2, 0] ![2, 0, 3] := by decide

lemma aj_320_210 : ¬ adj ![3, 2, 0] ![2, 1, 0] := by decide

lemma aj_320_211 : ¬ adj ![3, 2, 0] ![2, 1, 1] := by decide

lemma aj_320_212 : ¬ adj ![3, 2, 0] ![2, 1, 2] := by decide

lemma aj_320_213 : ¬ adj ![3, 2, 0] ![2, 1, 3] := by decide

lemma aj_320_220 : ¬ adj ![3, 2, 0] ![2, 2, 0] := by decide

lemma aj_320_221 : ¬ adj ![3, 2, 0] ![2, 2, 1] := by decide

lemma aj_320_222 : ¬ adj ![3, 2, 0] ![2, 2, 2] := by decide

lemma aj_320_223 : ¬ adj ![3, 2, 0] ![2, 2, 3] := by decide

lemma aj_320_230 : ¬ adj ![3, 2, 0] ![2, 3, 0] := by decide

lemma aj_320_231 : ¬ adj ![3, 2, 0] ![2, 3, 1] := by decide

lemma aj_320_232 : ¬ adj ![3, 2, 0] ![2, 3, 2] := by decide

lemma aj_320_233 : ¬ adj ![3, 2, 0] ![2, 3, 3] := by decide

lemma aj_320_300 : ¬ adj ![3, 2, 0] ![3, 0, 0] := by decide

lemma aj_320_301 : ¬ adj ![3, 2, 0] ![3, 0, 1] := by decide

lemma aj_320_302 : ¬ adj ![3, 2, 0] ![3, 0, 2] := by decide

lemma aj_320_303 : ¬ adj ![3, 2, 0] ![3, 0, 3] := by decide

lemma aj_320_310 : ¬ adj ![3, 2, 0] ![3, 1, 0] := by decide

lemma aj_320_311 : ¬ adj ![3, 2, 0] ![3, 1, 1] := by decide

lemma aj_320_312 : ¬ adj ![3, 2, 0] ![3, 1, 2] := by decide

lemma aj_320_313 : ¬ adj ![3, 2, 0] ![3, 1, 3] := by decide

lemma aj_320_320 : ¬ adj ![3, 2, 0] ![3, 2, 0] := by decide

lemma aj_320_321 : ¬ adj ![3, 2, 0] ![3, 2, 1] := by decide

lemma aj_320_322 : ¬ adj ![3, 2, 0] ![3, 2, 2] := by decide

lemma aj_320_323 : ¬ adj ![3, 2, 0] ![3, 2, 3] := by decide

lemma aj_320_330 : ¬ adj ![3, 2, 0] ![3, 3, 0] := by decide

lemma aj_320_331 : ¬ adj ![3, 2, 0] ![3, 3, 1] := by decide

lemma aj_320_332 : ¬ adj ![3, 2, 0] ![3, 3, 2] := by decide

lemma aj_320_333 : ¬ adj ![3, 2, 0] ![3, 3, 3] := by decide

lemma aj_321_000 : adj ![3, 2, 1] ![0, 0, 0] := by decide

lemma aj_321_001 : ¬ adj ![3, 2, 1] ![0, 0, 1] := by decide

lemma aj_321_002 : adj ![3, 2, 1] ![0, 0, 2] := by decide

lemma aj_321_003 : adj ![3, 2, 1] ![0, 0, 3] := by decide

lemma aj_321_010 : ¬ adj ![3, 2, 1] ![0, 1, 0] := by decide

lemma aj_321_011 : ¬ adj ![3, 2, 1] ![0, 1, 1] := by decide

lemma aj_321_012 : ¬ adj ![3, 2, 1] ![0, 1, 2] := by decide

lemma aj_321_013 : ¬ adj ![3, 2, 1] ![0, 1, 3] := by decide

lemma aj_321_020 : ¬ adj ![3, 2, 1] ![0, 2, 0] := by decide

lemma aj_321_021 : ¬ adj ![3, 2, 1] ![0, 2, 1] := by decide

lemma aj_321_022 : ¬ adj ![3, 2, 1] ![0, 2, 2] := by decide

lemma aj_321_023 : ¬ adj ![3, 2, 1] ![0, 2, 3] := by decide

lemma aj_321_030 : adj ![3, 2, 1] ![0, 3, 0] := by decide

lemma aj_321_031 : ¬ adj ![3, 2, 1] ![0, 3, 1] := by decide

lemma aj_321_032 : adj ![3, 2, 1] ![0, 3, 2] := by decide

lemma aj_321_033 : adj ![3, 2, 1] ![0, 3, 3] := by decide

lemma aj_321_100 : adj ![3, 2, 1] ![1, 0, 0] := by decide

lemma aj_321_101 : ¬ adj ![3, 2, 1] ![1, 0, 1] := by decide

lemma aj_321_102 : adj ![3, 2, 1] ![1, 0, 2] := by decide

lemma aj_321_103 : adj ![3, 2, 1] ![1, 0, 3] := by decide

lemma aj_321_110 : ¬ adj ![3, 2, 1] ![1, 1, 0] := by decide

lemma aj_321_111 : ¬ adj ![3, 2, 1] ![1, 1, 1] := by decide

lemma aj_321_112 : ¬ adj ![3, 2, 1] ![1, 1, 2] := by decide

lemma aj_321_113 : ¬ adj ![3, 2, 1] ![1, 1, 3] := by decide

lemma aj_321_120 : ¬ adj ![3, 2, 1] ![1, 2, 0] := by decide

lemma aj_321_121 : ¬ adj ![3, 2, 1] ![1, 2, 1] := by decide

lemma aj_321_122 : ¬ adj ![3, 2, 1] ![1, 2, 2] := by decide

lemma aj_321_123 : ¬ adj ![3, 2, 1] ![1, 2, 3] := by decide

lemma aj_321_130 : adj ![3, 2, 1] ![1, 3, 0] := by decide

lemma aj_321_131 : ¬ adj ![3, 2, 1] ![1, 3, 1] := by decide

lemma aj_321_132 : adj ![3, 2, 1] ![1, 3, 2] := by decide

lemma aj_321_133 : adj ![3, 2, 1] ![1, 3, 3] := by decide

lemma aj_321_200 : ¬ adj ![3, 2, 1] ![2, 0, 0] := by decide

lemma aj_321_201 : ¬ adj ![3, 2, 1] ![2, 0, 1] := by decide

lemma aj_321_202 : ¬ adj ![3, 2, 1] ![2, 0, 2] := by decide

lemma aj_321_203 : ¬ adj ![3, 2, 1] ![2, 0, 3] := by decide

lemma aj_321_210 : ¬ adj ![3, 2, 1] ![2, 1, 0] := by decide

lemma aj_321_211 : ¬ adj ![3, 2, 1] ![2, 1, 1] := by decide

lemma aj_321_212 : ¬ adj ![3, 2, 1] ![2, 1, 2] := by decide

lemma aj_321_213 : ¬ adj ![3, 2, 1] ![2, 1, 3] := by decide

lemma aj_321_220 : ¬ adj ![3, 2, 1] ![2, 2, 0] := by decide

lemma aj_321_221 : ¬ adj ![3, 2, 1] ![2, 2, 1] := by decide

lemma aj_321_222 : ¬ adj ![3, 2, 1] ![2, 2, 2] := by decide

lemma aj_321_223 : ¬ adj ![3, 2, 1] ![2, 2, 3] := by decide

lemma aj_321_230 : ¬ adj ![3, 2, 1] ![2, 3, 0] := by decide

lemma aj_321_231 : ¬ adj ![3, 2, 1] ![2, 3, 1] := by decide

lemma aj_321_232 : ¬ adj ![3, 2, 1] ![2, 3, 2] := by decide

lemma aj_321_233 : ¬ adj ![3, 2, 1] ![2, 3, 3] := by decide

lemma aj_321_300 : ¬ adj ![3, 2, 1] ![3, 0, 0] := by decide

lemma aj_321_301 : ¬ adj ![3, 2, 1] ![3, 0, 1] := by decide

lemma aj_321_302 : ¬ adj ![3, 2, 1] ![3, 0, 2] := by decide

lemma aj_321_303 : ¬ adj ![3, 2, 1] ![3, 0, 3] := by decide

lemma aj_321_310 : ¬ adj ![3, 2, 1] ![3, 1, 0] := by decide

lemma aj_321_311 : ¬ adj ![3, 2, 1] ![3, 1, 1] := by decide

lemma aj_321_312 : ¬ adj ![3, 2, 1] ![3, 1, 2] := by decide

lemma aj_321_313 : ¬ adj ![3, 2, 1] ![3, 1, 3] := by decide

lemma aj_321_320 : ¬ adj ![3, 2, 1] ![3, 2, 0] := by decide

lemma aj_321_321 : ¬ adj ![3, 2, 1] ![3, 2, 1] := by decide

lemma aj_321_322 : ¬ adj ![3, 2, 1] ![3, 2, 2] := by decide

lemma aj_321_323 : ¬ adj ![3, 2, 1] ![3, 2, 3] := by decide

lemma aj_321_330 : ¬ adj ![3, 2, 1] ![3, 3, 0] := by decide

lemma aj_321_331 : ¬ adj ![3, 2, 1] ![3, 3, 1] := by decide

lemma aj_321_332 : ¬ adj ![3, 2, 1] ![3, 3, 2] := by decide

lemma aj_321_333 : ¬ adj ![3, 2, 1] ![3, 3, 3] := by decide

lemma aj_323_000 : adj ![3, 2, 3] ![0, 0, 0] := by decide

lemma aj_323_001 : adj ![3, 2, 3] ![0, 0, 1] := by decide

lemma aj_323_002 : adj ![3, 2, 3] ![0, 0, 2] := by decide

lemma aj_323_003 : ¬ adj ![3, 2, 3] ![0, 0, 3] := by decide

lemma aj_323_010 : adj ![3, 2, 3] ![0, 1, 0] := by decide

lemma aj_323_011 : adj ![3, 2, 3] ![0, 1, 1] := by decide

lemma aj_323_012 : adj ![3, 2, 3] ![0, 1, 2] := by decide

lemma aj_323_013 : ¬ adj ![3, 2, 3] ![0, 1, 3] := by decide

lemma aj_323_020 : ¬ adj ![3, 2, 3] ![0, 2, 0] := by decide

lemma aj_323_021 : ¬ adj ![3, 2, 3] ![0, 2, 1] := by decide

lemma aj_323_022 : ¬ adj ![3, 2, 3] ![0, 2, 2] := by decide

lemma aj_323_023 : ¬ adj ![3, 2, 3] ![0, 2, 3] := by decide

lemma aj_323_030 : ¬ adj ![3, 2, 3] ![0, 3, 0] := by decide

lemma aj_323_031 : ¬ adj ![3, 2, 3] ![0, 3, 1] := by decide

lemma aj_323_032 : ¬ adj ![3, 2, 3] ![0, 3, 2] := by decide

lemma aj_323_033 : ¬ adj ![3, 2, 3] ![0, 3, 3] := by decide

lemma aj_323_100 : adj ![3, 2, 3] ![1, 0, 0] := by decide

lemma aj_323_101 : adj ![3, 2, 3] ![1, 0, 1] := by decide

lemma aj_323_102 : adj ![3, 2, 3] ![1, 0, 2] := by decide

lemma aj_323_103 : ¬ adj ![3, 2, 3] ![1, 0, 3] := by decide

lemma aj_323_110 : adj ![3, 2, 3] ![1, 1, 0] := by decide

lemma aj_323_111 : adj ![3, 2, 3] ![1, 1, 1] := by decide

lemma aj_323_112 : adj ![3, 2, 3] ![1, 1, 2] := by decide

lemma aj_323_113 : ¬ adj ![3, 2, 3] ![1, 1, 3] := by decide

lemma aj_323_120 : ¬ adj ![3, 2, 3] ![1, 2, 0] := by decide

lemma aj_323_121 : ¬ adj ![3, 2, 3] ![1, 2, 1] := by decide

lemma aj_323_122 : ¬ adj ![3, 2, 3] ![1, 2, 2] := by decide

lemma aj_323_123 : ¬ adj ![3, 2, 3] ![1, 2, 3] := by decide

lemma aj_323_130 : ¬ adj ![3, 2, 3] ![1, 3, 0] := by decide

lemma aj_323_131 : ¬ adj ![3, 2, 3] ![1, 3, 1] := by decide

lemma aj_323_132 : ¬ adj ![3, 2, 3] ![1, 3, 2] := by decide

lemma aj_323_133 : ¬ adj ![3, 2, 3] ![1, 3, 3] := by decide

lemma aj_323_200 : ¬ adj ![3, 2, 3] ![2, 0, 0] := by decide

lemma aj_323_201 : ¬ adj ![3, 2, 3] ![2, 0, 1] := by decide

lemma aj_323_202 : ¬ adj ![3, 2, 3] ![2, 0, 2] := by decide

lemma aj_323_203 : ¬ adj ![3, 2, 3] ![2, 0, 3] := by decide

lemma aj_323_210 : ¬ adj ![3, 2, 3] ![2, 1, 0] := by decide

lemma aj_323_211 : ¬ adj ![3, 2, 3] ![2, 1, 1] := by decide

lemma aj_323_212 : ¬ adj ![3, 2, 3] ![2, 1, 2] := by decide

lemma aj_323_213 : ¬ adj ![3, 2, 3] ![2, 1, 3] := by decide

lemma aj_323_220 : ¬ adj ![3, 2, 3] ![2, 2, 0] := by decide

lemma aj_323_221 : ¬ adj ![3, 2, 3] ![2, 2, 1] := by decide

lemma aj_323_222 : ¬ adj ![3, 2, 3] ![2, 2, 2] := by decide

lemma aj_323_223 : ¬ adj ![3, 2, 3] ![2, 2, 3] := by decide

lemma aj_323_230 : ¬ adj ![3, 2, 3] ![2, 3, 0] := by decide

lemma aj_323_231 : ¬ adj ![3, 2, 3] ![2, 3, 1] := by decide

lemma aj_323_232 : ¬ adj ![3, 2, 3] ![2, 3, 2] := by decide

lemma aj_323_233 : ¬ adj ![3, 2, 3] ![2, 3, 3] := by decide

lemma aj_323_300 : ¬ adj ![3, 2, 3] ![3, 0, 0] := by decide

lemma aj_323_301 : ¬ adj ![3, 2, 3] ![3, 0, 1] := by decide

lemma aj_323_302 : ¬ adj ![3, 2, 3] ![3, 0, 2] := by decide

lemma aj_323_303 : ¬ adj ![3, 2, 3] ![3, 0, 3] := by decide

lemma aj_323_310 : ¬ adj ![3, 2, 3] ![3, 1, 0] := by decide

lemma aj_323_311 : ¬ adj ![3, 2, 3] ![3, 1, 1] := by decide

lemma aj_323_312 : ¬ adj ![3, 2, 3] ![3, 1, 2] := by decide

lemma aj_323_313 : ¬ adj ![3, 2, 3] ![3, 1, 3] := by decide

lemma aj_323_320 : ¬ adj ![3, 2, 3] ![3, 2, 0] := by decide

lemma aj_323_321 : ¬ adj ![3, 2, 3] ![3, 2, 1] := by decide

lemma aj_323_322 : ¬ adj ![3, 2, 3] ![3, 2, 2] := by decide

lemma aj_323_323 : ¬ adj ![3, 2, 3] ![3, 2, 3] := by decide

lemma aj_323_330 : ¬ adj ![3, 2, 3] ![3, 3, 0] := by decide

lemma aj_323_331 : ¬ adj ![3, 2, 3] ![3, 3, 1] := by decide

lemma aj_323_332 : ¬ adj ![3, 2, 3] ![3, 3, 2] := by decide

lemma aj_323_333 : ¬ adj ![3, 2, 3] ![3, 3, 3] := by decide

lemma st_0_000 (m : ℕ) : F (m + 1) 0 ![0, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_0_000]

lemma st_0_001 (m : ℕ) : F (m + 1) 0 ![0, 0, 1] = 0 := by
  rw [F_succ, if_neg ok_0_001]

lemma st_0_002 (m : ℕ) : F (m + 1) 0 ![0, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_0_002]

lemma st_0_003 (m : ℕ) : F (m + 1) 0 ![0, 0, 3] = 0 := by
  rw [F_succ, if_neg ok_0_003]

lemma st_0_010 (m : ℕ) : F (m + 1) 0 ![0, 1, 0] = F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] + F m 2 ![2, 2, 3] + F m 2 ![2, 3, 1] + F m 2 ![2, 3, 2] + F m 2 ![2, 3, 3] + F m 2 ![3, 2, 1] + F m 2 ![3, 2, 2] + F m 2 ![3, 2, 3] + F m 2 ![3, 3, 1] + F m 2 ![3, 3, 2] + F m 2 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_0_010, nN_0_010, aj_010_000, aj_010_001, aj_010_002, aj_010_003, aj_010_010, aj_010_011, aj_010_012, aj_010_013, aj_010_020, aj_010_021, aj_010_022, aj_010_023, aj_010_030, aj_010_031, aj_010_032, aj_010_033, aj_010_100, aj_010_101, aj_010_102, aj_010_103, aj_010_110, aj_010_111, aj_010_112, aj_010_113, aj_010_120, aj_010_121, aj_010_122, aj_010_123, aj_010_130, aj_010_131, aj_010_132, aj_010_133, aj_010_200, aj_010_201, aj_010_202, aj_010_203, aj_010_210, aj_010_211, aj_010_212, aj_010_213, aj_010_220, aj_010_221, aj_010_222, aj_010_223, aj_010_230, aj_010_231, aj_010_232, aj_010_233, aj_010_300, aj_010_301, aj_010_302, aj_010_303, aj_010_310, aj_010_311, aj_010_312, aj_010_313, aj_010_320, aj_010_321, aj_010_322, aj_010_323, aj_010_330, aj_010_331, aj_010_332, aj_010_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_0_011 (m : ℕ) : F (m + 1) 0 ![0, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_0_011]

lemma st_0_012 (m : ℕ) : F (m + 1) 0 ![0, 1, 2] = F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 3] + F m 3 ![2, 3, 0] + F m 3 ![2, 3, 1] + F m 3 ![2, 3, 3] + F m 3 ![3, 0, 0] + F m 3 ![3, 0, 1] + F m 3 ![3, 0, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_0_012, nN_0_012, aj_012_000, aj_012_001, aj_012_002, aj_012_003, aj_012_010, aj_012_011, aj_012_012, aj_012_013, aj_012_020, aj_012_021, aj_012_022, aj_012_023, aj_012_030, aj_012_031, aj_012_032, aj_012_033, aj_012_100, aj_012_101, aj_012_102, aj_012_103, aj_012_110, aj_012_111, aj_012_112, aj_012_113, aj_012_120, aj_012_121, aj_012_122, aj_012_123, aj_012_130, aj_012_131, aj_012_132, aj_012_133, aj_012_200, aj_012_201, aj_012_202, aj_012_203, aj_012_210, aj_012_211, aj_012_212, aj_012_213, aj_012_220, aj_012_221, aj_012_222, aj_012_223, aj_012_230, aj_012_231, aj_012_232, aj_012_233, aj_012_300, aj_012_301, aj_012_302, aj_012_303, aj_012_310, aj_012_311, aj_012_312, aj_012_313, aj_012_320, aj_012_321, aj_012_322, aj_012_323, aj_012_330, aj_012_331, aj_012_332, aj_012_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_0_013 (m : ℕ) : F (m + 1) 0 ![0, 1, 3] = 0 := by
  rw [F_succ, if_neg ok_0_013]

lemma st_0_020 (m : ℕ) : F (m + 1) 0 ![0, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_0_020]

lemma st_0_021 (m : ℕ) : F (m + 1) 0 ![0, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_0_021]

lemma st_0_022 (m : ℕ) : F (m + 1) 0 ![0, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_0_022]

lemma st_0_023 (m : ℕ) : F (m + 1) 0 ![0, 2, 3] = 0 := by
  rw [F_succ, if_neg ok_0_023]

lemma st_0_030 (m : ℕ) : F (m + 1) 0 ![0, 3, 0] = 0 := by
  rw [F_succ, if_neg ok_0_030]

lemma st_0_031 (m : ℕ) : F (m + 1) 0 ![0, 3, 1] = 0 := by
  rw [F_succ, if_neg ok_0_031]

lemma st_0_032 (m : ℕ) : F (m + 1) 0 ![0, 3, 2] = 0 := by
  rw [F_succ, if_neg ok_0_032]

lemma st_0_033 (m : ℕ) : F (m + 1) 0 ![0, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_0_033]

lemma st_0_100 (m : ℕ) : F (m + 1) 0 ![1, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_0_100]

lemma st_0_101 (m : ℕ) : F (m + 1) 0 ![1, 0, 1] = 0 := by
  rw [F_succ, if_neg ok_0_101]

lemma st_0_102 (m : ℕ) : F (m + 1) 0 ![1, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_0_102]

lemma st_0_103 (m : ℕ) : F (m + 1) 0 ![1, 0, 3] = 0 := by
  rw [F_succ, if_neg ok_0_103]

lemma st_0_110 (m : ℕ) : F (m + 1) 0 ![1, 1, 0] = 0 := by
  rw [F_succ, if_neg ok_0_110]

lemma st_0_111 (m : ℕ) : F (m + 1) 0 ![1, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_0_111]

lemma st_0_112 (m : ℕ) : F (m + 1) 0 ![1, 1, 2] = 0 := by
  rw [F_succ, if_neg ok_0_112]

lemma st_0_113 (m : ℕ) : F (m + 1) 0 ![1, 1, 3] = 0 := by
  rw [F_succ, if_neg ok_0_113]

lemma st_0_120 (m : ℕ) : F (m + 1) 0 ![1, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_0_120]

lemma st_0_121 (m : ℕ) : F (m + 1) 0 ![1, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_0_121]

lemma st_0_122 (m : ℕ) : F (m + 1) 0 ![1, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_0_122]

lemma st_0_123 (m : ℕ) : F (m + 1) 0 ![1, 2, 3] = 0 := by
  rw [F_succ, if_neg ok_0_123]

lemma st_0_130 (m : ℕ) : F (m + 1) 0 ![1, 3, 0] = 0 := by
  rw [F_succ, if_neg ok_0_130]

lemma st_0_131 (m : ℕ) : F (m + 1) 0 ![1, 3, 1] = 0 := by
  rw [F_succ, if_neg ok_0_131]

lemma st_0_132 (m : ℕ) : F (m + 1) 0 ![1, 3, 2] = 0 := by
  rw [F_succ, if_neg ok_0_132]

lemma st_0_133 (m : ℕ) : F (m + 1) 0 ![1, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_0_133]

lemma st_0_200 (m : ℕ) : F (m + 1) 0 ![2, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_0_200]

lemma st_0_201 (m : ℕ) : F (m + 1) 0 ![2, 0, 1] = 0 := by
  rw [F_succ, if_neg ok_0_201]

lemma st_0_202 (m : ℕ) : F (m + 1) 0 ![2, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_0_202]

lemma st_0_203 (m : ℕ) : F (m + 1) 0 ![2, 0, 3] = 0 := by
  rw [F_succ, if_neg ok_0_203]

lemma st_0_210 (m : ℕ) : F (m + 1) 0 ![2, 1, 0] = 0 := by
  rw [F_succ, if_neg ok_0_210]

lemma st_0_211 (m : ℕ) : F (m + 1) 0 ![2, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_0_211]

lemma st_0_212 (m : ℕ) : F (m + 1) 0 ![2, 1, 2] = 0 := by
  rw [F_succ, if_neg ok_0_212]

lemma st_0_213 (m : ℕ) : F (m + 1) 0 ![2, 1, 3] = 0 := by
  rw [F_succ, if_neg ok_0_213]

lemma st_0_220 (m : ℕ) : F (m + 1) 0 ![2, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_0_220]

lemma st_0_221 (m : ℕ) : F (m + 1) 0 ![2, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_0_221]

lemma st_0_222 (m : ℕ) : F (m + 1) 0 ![2, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_0_222]

lemma st_0_223 (m : ℕ) : F (m + 1) 0 ![2, 2, 3] = 0 := by
  rw [F_succ, if_neg ok_0_223]

lemma st_0_230 (m : ℕ) : F (m + 1) 0 ![2, 3, 0] = 0 := by
  rw [F_succ, if_neg ok_0_230]

lemma st_0_231 (m : ℕ) : F (m + 1) 0 ![2, 3, 1] = 0 := by
  rw [F_succ, if_neg ok_0_231]

lemma st_0_232 (m : ℕ) : F (m + 1) 0 ![2, 3, 2] = 0 := by
  rw [F_succ, if_neg ok_0_232]

lemma st_0_233 (m : ℕ) : F (m + 1) 0 ![2, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_0_233]

lemma st_0_300 (m : ℕ) : F (m + 1) 0 ![3, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_0_300]

lemma st_0_301 (m : ℕ) : F (m + 1) 0 ![3, 0, 1] = 0 := by
  rw [F_succ, if_neg ok_0_301]

lemma st_0_302 (m : ℕ) : F (m + 1) 0 ![3, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_0_302]

lemma st_0_303 (m : ℕ) : F (m + 1) 0 ![3, 0, 3] = 0 := by
  rw [F_succ, if_neg ok_0_303]

lemma st_0_310 (m : ℕ) : F (m + 1) 0 ![3, 1, 0] = 0 := by
  rw [F_succ, if_neg ok_0_310]

lemma st_0_311 (m : ℕ) : F (m + 1) 0 ![3, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_0_311]

lemma st_0_312 (m : ℕ) : F (m + 1) 0 ![3, 1, 2] = 0 := by
  rw [F_succ, if_neg ok_0_312]

lemma st_0_313 (m : ℕ) : F (m + 1) 0 ![3, 1, 3] = 0 := by
  rw [F_succ, if_neg ok_0_313]

lemma st_0_320 (m : ℕ) : F (m + 1) 0 ![3, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_0_320]

lemma st_0_321 (m : ℕ) : F (m + 1) 0 ![3, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_0_321]

lemma st_0_322 (m : ℕ) : F (m + 1) 0 ![3, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_0_322]

lemma st_0_323 (m : ℕ) : F (m + 1) 0 ![3, 2, 3] = 0 := by
  rw [F_succ, if_neg ok_0_323]

lemma st_0_330 (m : ℕ) : F (m + 1) 0 ![3, 3, 0] = 0 := by
  rw [F_succ, if_neg ok_0_330]

lemma st_0_331 (m : ℕ) : F (m + 1) 0 ![3, 3, 1] = 0 := by
  rw [F_succ, if_neg ok_0_331]

lemma st_0_332 (m : ℕ) : F (m + 1) 0 ![3, 3, 2] = 0 := by
  rw [F_succ, if_neg ok_0_332]

lemma st_0_333 (m : ℕ) : F (m + 1) 0 ![3, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_0_333]

lemma st_1_000 (m : ℕ) : F (m + 1) 1 ![0, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_1_000]

lemma st_1_001 (m : ℕ) : F (m + 1) 1 ![0, 0, 1] = 0 := by
  rw [F_succ, if_neg ok_1_001]

lemma st_1_002 (m : ℕ) : F (m + 1) 1 ![0, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_1_002]

lemma st_1_003 (m : ℕ) : F (m + 1) 1 ![0, 0, 3] = 0 := by
  rw [F_succ, if_neg ok_1_003]

lemma st_1_010 (m : ℕ) : F (m + 1) 1 ![0, 1, 0] = F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] + F m 2 ![2, 2, 3] + F m 2 ![2, 3, 1] + F m 2 ![2, 3, 2] + F m 2 ![2, 3, 3] + F m 2 ![3, 2, 1] + F m 2 ![3, 2, 2] + F m 2 ![3, 2, 3] + F m 2 ![3, 3, 1] + F m 2 ![3, 3, 2] + F m 2 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_1_010, nN_1_010, aj_010_000, aj_010_001, aj_010_002, aj_010_003, aj_010_010, aj_010_011, aj_010_012, aj_010_013, aj_010_020, aj_010_021, aj_010_022, aj_010_023, aj_010_030, aj_010_031, aj_010_032, aj_010_033, aj_010_100, aj_010_101, aj_010_102, aj_010_103, aj_010_110, aj_010_111, aj_010_112, aj_010_113, aj_010_120, aj_010_121, aj_010_122, aj_010_123, aj_010_130, aj_010_131, aj_010_132, aj_010_133, aj_010_200, aj_010_201, aj_010_202, aj_010_203, aj_010_210, aj_010_211, aj_010_212, aj_010_213, aj_010_220, aj_010_221, aj_010_222, aj_010_223, aj_010_230, aj_010_231, aj_010_232, aj_010_233, aj_010_300, aj_010_301, aj_010_302, aj_010_303, aj_010_310, aj_010_311, aj_010_312, aj_010_313, aj_010_320, aj_010_321, aj_010_322, aj_010_323, aj_010_330, aj_010_331, aj_010_332, aj_010_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_011 (m : ℕ) : F (m + 1) 1 ![0, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_1_011]

lemma st_1_012 (m : ℕ) : F (m + 1) 1 ![0, 1, 2] = F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 3] + F m 3 ![2, 3, 0] + F m 3 ![2, 3, 1] + F m 3 ![2, 3, 3] + F m 3 ![3, 0, 0] + F m 3 ![3, 0, 1] + F m 3 ![3, 0, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_1_012, nN_1_012, aj_012_000, aj_012_001, aj_012_002, aj_012_003, aj_012_010, aj_012_011, aj_012_012, aj_012_013, aj_012_020, aj_012_021, aj_012_022, aj_012_023, aj_012_030, aj_012_031, aj_012_032, aj_012_033, aj_012_100, aj_012_101, aj_012_102, aj_012_103, aj_012_110, aj_012_111, aj_012_112, aj_012_113, aj_012_120, aj_012_121, aj_012_122, aj_012_123, aj_012_130, aj_012_131, aj_012_132, aj_012_133, aj_012_200, aj_012_201, aj_012_202, aj_012_203, aj_012_210, aj_012_211, aj_012_212, aj_012_213, aj_012_220, aj_012_221, aj_012_222, aj_012_223, aj_012_230, aj_012_231, aj_012_232, aj_012_233, aj_012_300, aj_012_301, aj_012_302, aj_012_303, aj_012_310, aj_012_311, aj_012_312, aj_012_313, aj_012_320, aj_012_321, aj_012_322, aj_012_323, aj_012_330, aj_012_331, aj_012_332, aj_012_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_013 (m : ℕ) : F (m + 1) 1 ![0, 1, 3] = 0 := by
  rw [F_succ, if_neg ok_1_013]

lemma st_1_020 (m : ℕ) : F (m + 1) 1 ![0, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_1_020]

lemma st_1_021 (m : ℕ) : F (m + 1) 1 ![0, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_1_021]

lemma st_1_022 (m : ℕ) : F (m + 1) 1 ![0, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_1_022]

lemma st_1_023 (m : ℕ) : F (m + 1) 1 ![0, 2, 3] = 0 := by
  rw [F_succ, if_neg ok_1_023]

lemma st_1_030 (m : ℕ) : F (m + 1) 1 ![0, 3, 0] = 0 := by
  rw [F_succ, if_neg ok_1_030]

lemma st_1_031 (m : ℕ) : F (m + 1) 1 ![0, 3, 1] = 0 := by
  rw [F_succ, if_neg ok_1_031]

lemma st_1_032 (m : ℕ) : F (m + 1) 1 ![0, 3, 2] = 0 := by
  rw [F_succ, if_neg ok_1_032]

lemma st_1_033 (m : ℕ) : F (m + 1) 1 ![0, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_1_033]

lemma st_1_100 (m : ℕ) : F (m + 1) 1 ![1, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_1_100]

lemma st_1_101 (m : ℕ) : F (m + 1) 1 ![1, 0, 1] = F m 2 ![2, 2, 0] + F m 2 ![2, 2, 2] + F m 2 ![2, 2, 3] + F m 2 ![2, 3, 0] + F m 2 ![2, 3, 2] + F m 2 ![2, 3, 3] + F m 2 ![3, 2, 0] + F m 2 ![3, 2, 2] + F m 2 ![3, 2, 3] + F m 2 ![3, 3, 0] + F m 2 ![3, 3, 2] + F m 2 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_1_101, nN_1_101, aj_101_000, aj_101_001, aj_101_002, aj_101_003, aj_101_010, aj_101_011, aj_101_012, aj_101_013, aj_101_020, aj_101_021, aj_101_022, aj_101_023, aj_101_030, aj_101_031, aj_101_032, aj_101_033, aj_101_100, aj_101_101, aj_101_102, aj_101_103, aj_101_110, aj_101_111, aj_101_112, aj_101_113, aj_101_120, aj_101_121, aj_101_122, aj_101_123, aj_101_130, aj_101_131, aj_101_132, aj_101_133, aj_101_200, aj_101_201, aj_101_202, aj_101_203, aj_101_210, aj_101_211, aj_101_212, aj_101_213, aj_101_220, aj_101_221, aj_101_222, aj_101_223, aj_101_230, aj_101_231, aj_101_232, aj_101_233, aj_101_300, aj_101_301, aj_101_302, aj_101_303, aj_101_310, aj_101_311, aj_101_312, aj_101_313, aj_101_320, aj_101_321, aj_101_322, aj_101_323, aj_101_330, aj_101_331, aj_101_332, aj_101_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_102 (m : ℕ) : F (m + 1) 1 ![1, 0, 2] = F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 3] + F m 3 ![2, 3, 0] + F m 3 ![2, 3, 1] + F m 3 ![2, 3, 3] + F m 3 ![3, 1, 0] + F m 3 ![3, 1, 1] + F m 3 ![3, 1, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_1_102, nN_1_102, aj_102_000, aj_102_001, aj_102_002, aj_102_003, aj_102_010, aj_102_011, aj_102_012, aj_102_013, aj_102_020, aj_102_021, aj_102_022, aj_102_023, aj_102_030, aj_102_031, aj_102_032, aj_102_033, aj_102_100, aj_102_101, aj_102_102, aj_102_103, aj_102_110, aj_102_111, aj_102_112, aj_102_113, aj_102_120, aj_102_121, aj_102_122, aj_102_123, aj_102_130, aj_102_131, aj_102_132, aj_102_133, aj_102_200, aj_102_201, aj_102_202, aj_102_203, aj_102_210, aj_102_211, aj_102_212, aj_102_213, aj_102_220, aj_102_221, aj_102_222, aj_102_223, aj_102_230, aj_102_231, aj_102_232, aj_102_233, aj_102_300, aj_102_301, aj_102_302, aj_102_303, aj_102_310, aj_102_311, aj_102_312, aj_102_313, aj_102_320, aj_102_321, aj_102_322, aj_102_323, aj_102_330, aj_102_331, aj_102_332, aj_102_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_103 (m : ℕ) : F (m + 1) 1 ![1, 0, 3] = 0 := by
  rw [F_succ, if_neg ok_1_103]

lemma st_1_110 (m : ℕ) : F (m + 1) 1 ![1, 1, 0] = 0 := by
  rw [F_succ, if_neg ok_1_110]

lemma st_1_111 (m : ℕ) : F (m + 1) 1 ![1, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_1_111]

lemma st_1_112 (m : ℕ) : F (m + 1) 1 ![1, 1, 2] = 0 := by
  rw [F_succ, if_neg ok_1_112]

lemma st_1_113 (m : ℕ) : F (m + 1) 1 ![1, 1, 3] = 0 := by
  rw [F_succ, if_neg ok_1_113]

lemma st_1_120 (m : ℕ) : F (m + 1) 1 ![1, 2, 0] = F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 1, 3] + F m 3 ![0, 3, 1] + F m 3 ![0, 3, 2] + F m 3 ![0, 3, 3] + F m 3 ![3, 1, 1] + F m 3 ![3, 1, 2] + F m 3 ![3, 1, 3] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_1_120, nN_1_120, aj_120_000, aj_120_001, aj_120_002, aj_120_003, aj_120_010, aj_120_011, aj_120_012, aj_120_013, aj_120_020, aj_120_021, aj_120_022, aj_120_023, aj_120_030, aj_120_031, aj_120_032, aj_120_033, aj_120_100, aj_120_101, aj_120_102, aj_120_103, aj_120_110, aj_120_111, aj_120_112, aj_120_113, aj_120_120, aj_120_121, aj_120_122, aj_120_123, aj_120_130, aj_120_131, aj_120_132, aj_120_133, aj_120_200, aj_120_201, aj_120_202, aj_120_203, aj_120_210, aj_120_211, aj_120_212, aj_120_213, aj_120_220, aj_120_221, aj_120_222, aj_120_223, aj_120_230, aj_120_231, aj_120_232, aj_120_233, aj_120_300, aj_120_301, aj_120_302, aj_120_303, aj_120_310, aj_120_311, aj_120_312, aj_120_313, aj_120_320, aj_120_321, aj_120_322, aj_120_323, aj_120_330, aj_120_331, aj_120_332, aj_120_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_1_121 (m : ℕ) : F (m + 1) 1 ![1, 2, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 2] + F m 3 ![0, 0, 3] + F m 3 ![0, 3, 0] + F m 3 ![0, 3, 2] + F m 3 ![0, 3, 3] + F m 3 ![3, 0, 0] + F m 3 ![3, 0, 2] + F m 3 ![3, 0, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_1_121, nN_1_121, aj_121_000, aj_121_001, aj_121_002, aj_121_003, aj_121_010, aj_121_011, aj_121_012, aj_121_013, aj_121_020, aj_121_021, aj_121_022, aj_121_023, aj_121_030, aj_121_031, aj_121_032, aj_121_033, aj_121_100, aj_121_101, aj_121_102, aj_121_103, aj_121_110, aj_121_111, aj_121_112, aj_121_113, aj_121_120, aj_121_121, aj_121_122, aj_121_123, aj_121_130, aj_121_131, aj_121_132, aj_121_133, aj_121_200, aj_121_201, aj_121_202, aj_121_203, aj_121_210, aj_121_211, aj_121_212, aj_121_213, aj_121_220, aj_121_221, aj_121_222, aj_121_223, aj_121_230, aj_121_231, aj_121_232, aj_121_233, aj_121_300, aj_121_301, aj_121_302, aj_121_303, aj_121_310, aj_121_311, aj_121_312, aj_121_313, aj_121_320, aj_121_321, aj_121_322, aj_121_323, aj_121_330, aj_121_331, aj_121_332, aj_121_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_122 (m : ℕ) : F (m + 1) 1 ![1, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_1_122]

lemma st_1_123 (m : ℕ) : F (m + 1) 1 ![1, 2, 3] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 2] + F m 4 ![0, 1, 0] + F m 4 ![0, 1, 1] + F m 4 ![0, 1, 2] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 1] + F m 4 ![3, 0, 2] + F m 4 ![3, 1, 0] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 2] := by
  rw [F_succ, sumL]
  simp only [ok_1_123, nN_1_123, aj_123_000, aj_123_001, aj_123_002, aj_123_003, aj_123_010, aj_123_011, aj_123_012, aj_123_013, aj_123_020, aj_123_021, aj_123_022, aj_123_023, aj_123_030, aj_123_031, aj_123_032, aj_123_033, aj_123_100, aj_123_101, aj_123_102, aj_123_103, aj_123_110, aj_123_111, aj_123_112, aj_123_113, aj_123_120, aj_123_121, aj_123_122, aj_123_123, aj_123_130, aj_123_131, aj_123_132, aj_123_133, aj_123_200, aj_123_201, aj_123_202, aj_123_203, aj_123_210, aj_123_211, aj_123_212, aj_123_213, aj_123_220, aj_123_221, aj_123_222, aj_123_223, aj_123_230, aj_123_231, aj_123_232, aj_123_233, aj_123_300, aj_123_301, aj_123_302, aj_123_303, aj_123_310, aj_123_311, aj_123_312, aj_123_313, aj_123_320, aj_123_321, aj_123_322, aj_123_323, aj_123_330, aj_123_331, aj_123_332, aj_123_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_1_130 (m : ℕ) : F (m + 1) 1 ![1, 3, 0] = 0 := by
  rw [F_succ, if_neg ok_1_130]

lemma st_1_131 (m : ℕ) : F (m + 1) 1 ![1, 3, 1] = 0 := by
  rw [F_succ, if_neg ok_1_131]

lemma st_1_132 (m : ℕ) : F (m + 1) 1 ![1, 3, 2] = 0 := by
  rw [F_succ, if_neg ok_1_132]

lemma st_1_133 (m : ℕ) : F (m + 1) 1 ![1, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_1_133]

lemma st_1_200 (m : ℕ) : F (m + 1) 1 ![2, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_1_200]

lemma st_1_201 (m : ℕ) : F (m + 1) 1 ![2, 0, 1] = 0 := by
  rw [F_succ, if_neg ok_1_201]

lemma st_1_202 (m : ℕ) : F (m + 1) 1 ![2, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_1_202]

lemma st_1_203 (m : ℕ) : F (m + 1) 1 ![2, 0, 3] = 0 := by
  rw [F_succ, if_neg ok_1_203]

lemma st_1_210 (m : ℕ) : F (m + 1) 1 ![2, 1, 0] = 0 := by
  rw [F_succ, if_neg ok_1_210]

lemma st_1_211 (m : ℕ) : F (m + 1) 1 ![2, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_1_211]

lemma st_1_212 (m : ℕ) : F (m + 1) 1 ![2, 1, 2] = 0 := by
  rw [F_succ, if_neg ok_1_212]

lemma st_1_213 (m : ℕ) : F (m + 1) 1 ![2, 1, 3] = 0 := by
  rw [F_succ, if_neg ok_1_213]

lemma st_1_220 (m : ℕ) : F (m + 1) 1 ![2, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_1_220]

lemma st_1_221 (m : ℕ) : F (m + 1) 1 ![2, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_1_221]

lemma st_1_222 (m : ℕ) : F (m + 1) 1 ![2, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_1_222]

lemma st_1_223 (m : ℕ) : F (m + 1) 1 ![2, 2, 3] = 0 := by
  rw [F_succ, if_neg ok_1_223]

lemma st_1_230 (m : ℕ) : F (m + 1) 1 ![2, 3, 0] = 0 := by
  rw [F_succ, if_neg ok_1_230]

lemma st_1_231 (m : ℕ) : F (m + 1) 1 ![2, 3, 1] = 0 := by
  rw [F_succ, if_neg ok_1_231]

lemma st_1_232 (m : ℕ) : F (m + 1) 1 ![2, 3, 2] = 0 := by
  rw [F_succ, if_neg ok_1_232]

lemma st_1_233 (m : ℕ) : F (m + 1) 1 ![2, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_1_233]

lemma st_1_300 (m : ℕ) : F (m + 1) 1 ![3, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_1_300]

lemma st_1_301 (m : ℕ) : F (m + 1) 1 ![3, 0, 1] = 0 := by
  rw [F_succ, if_neg ok_1_301]

lemma st_1_302 (m : ℕ) : F (m + 1) 1 ![3, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_1_302]

lemma st_1_303 (m : ℕ) : F (m + 1) 1 ![3, 0, 3] = 0 := by
  rw [F_succ, if_neg ok_1_303]

lemma st_1_310 (m : ℕ) : F (m + 1) 1 ![3, 1, 0] = 0 := by
  rw [F_succ, if_neg ok_1_310]

lemma st_1_311 (m : ℕ) : F (m + 1) 1 ![3, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_1_311]

lemma st_1_312 (m : ℕ) : F (m + 1) 1 ![3, 1, 2] = 0 := by
  rw [F_succ, if_neg ok_1_312]

lemma st_1_313 (m : ℕ) : F (m + 1) 1 ![3, 1, 3] = 0 := by
  rw [F_succ, if_neg ok_1_313]

lemma st_1_320 (m : ℕ) : F (m + 1) 1 ![3, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_1_320]

lemma st_1_321 (m : ℕ) : F (m + 1) 1 ![3, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_1_321]

lemma st_1_322 (m : ℕ) : F (m + 1) 1 ![3, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_1_322]

lemma st_1_323 (m : ℕ) : F (m + 1) 1 ![3, 2, 3] = 0 := by
  rw [F_succ, if_neg ok_1_323]

lemma st_1_330 (m : ℕ) : F (m + 1) 1 ![3, 3, 0] = 0 := by
  rw [F_succ, if_neg ok_1_330]

lemma st_1_331 (m : ℕ) : F (m + 1) 1 ![3, 3, 1] = 0 := by
  rw [F_succ, if_neg ok_1_331]

lemma st_1_332 (m : ℕ) : F (m + 1) 1 ![3, 3, 2] = 0 := by
  rw [F_succ, if_neg ok_1_332]

lemma st_1_333 (m : ℕ) : F (m + 1) 1 ![3, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_1_333]

lemma st_2_000 (m : ℕ) : F (m + 1) 2 ![0, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_2_000]

lemma st_2_001 (m : ℕ) : F (m + 1) 2 ![0, 0, 1] = 0 := by
  rw [F_succ, if_neg ok_2_001]

lemma st_2_002 (m : ℕ) : F (m + 1) 2 ![0, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_2_002]

lemma st_2_003 (m : ℕ) : F (m + 1) 2 ![0, 0, 3] = 0 := by
  rw [F_succ, if_neg ok_2_003]

lemma st_2_010 (m : ℕ) : F (m + 1) 2 ![0, 1, 0] = F m 2 ![2, 2, 1] + F m 2 ![2, 2, 2] + F m 2 ![2, 2, 3] + F m 2 ![2, 3, 1] + F m 2 ![2, 3, 2] + F m 2 ![2, 3, 3] + F m 2 ![3, 2, 1] + F m 2 ![3, 2, 2] + F m 2 ![3, 2, 3] + F m 2 ![3, 3, 1] + F m 2 ![3, 3, 2] + F m 2 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_010, nN_2_010, aj_010_000, aj_010_001, aj_010_002, aj_010_003, aj_010_010, aj_010_011, aj_010_012, aj_010_013, aj_010_020, aj_010_021, aj_010_022, aj_010_023, aj_010_030, aj_010_031, aj_010_032, aj_010_033, aj_010_100, aj_010_101, aj_010_102, aj_010_103, aj_010_110, aj_010_111, aj_010_112, aj_010_113, aj_010_120, aj_010_121, aj_010_122, aj_010_123, aj_010_130, aj_010_131, aj_010_132, aj_010_133, aj_010_200, aj_010_201, aj_010_202, aj_010_203, aj_010_210, aj_010_211, aj_010_212, aj_010_213, aj_010_220, aj_010_221, aj_010_222, aj_010_223, aj_010_230, aj_010_231, aj_010_232, aj_010_233, aj_010_300, aj_010_301, aj_010_302, aj_010_303, aj_010_310, aj_010_311, aj_010_312, aj_010_313, aj_010_320, aj_010_321, aj_010_322, aj_010_323, aj_010_330, aj_010_331, aj_010_332, aj_010_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_011 (m : ℕ) : F (m + 1) 2 ![0, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_2_011]

lemma st_2_012 (m : ℕ) : F (m + 1) 2 ![0, 1, 2] = F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 3] + F m 3 ![2, 3, 0] + F m 3 ![2, 3, 1] + F m 3 ![2, 3, 3] + F m 3 ![3, 0, 0] + F m 3 ![3, 0, 1] + F m 3 ![3, 0, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_012, nN_2_012, aj_012_000, aj_012_001, aj_012_002, aj_012_003, aj_012_010, aj_012_011, aj_012_012, aj_012_013, aj_012_020, aj_012_021, aj_012_022, aj_012_023, aj_012_030, aj_012_031, aj_012_032, aj_012_033, aj_012_100, aj_012_101, aj_012_102, aj_012_103, aj_012_110, aj_012_111, aj_012_112, aj_012_113, aj_012_120, aj_012_121, aj_012_122, aj_012_123, aj_012_130, aj_012_131, aj_012_132, aj_012_133, aj_012_200, aj_012_201, aj_012_202, aj_012_203, aj_012_210, aj_012_211, aj_012_212, aj_012_213, aj_012_220, aj_012_221, aj_012_222, aj_012_223, aj_012_230, aj_012_231, aj_012_232, aj_012_233, aj_012_300, aj_012_301, aj_012_302, aj_012_303, aj_012_310, aj_012_311, aj_012_312, aj_012_313, aj_012_320, aj_012_321, aj_012_322, aj_012_323, aj_012_330, aj_012_331, aj_012_332, aj_012_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_013 (m : ℕ) : F (m + 1) 2 ![0, 1, 3] = 0 := by
  rw [F_succ, if_neg ok_2_013]

lemma st_2_020 (m : ℕ) : F (m + 1) 2 ![0, 2, 0] = F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 1, 3] + F m 3 ![1, 3, 1] + F m 3 ![1, 3, 2] + F m 3 ![1, 3, 3] + F m 3 ![3, 1, 1] + F m 3 ![3, 1, 2] + F m 3 ![3, 1, 3] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_020, nN_2_020, aj_020_000, aj_020_001, aj_020_002, aj_020_003, aj_020_010, aj_020_011, aj_020_012, aj_020_013, aj_020_020, aj_020_021, aj_020_022, aj_020_023, aj_020_030, aj_020_031, aj_020_032, aj_020_033, aj_020_100, aj_020_101, aj_020_102, aj_020_103, aj_020_110, aj_020_111, aj_020_112, aj_020_113, aj_020_120, aj_020_121, aj_020_122, aj_020_123, aj_020_130, aj_020_131, aj_020_132, aj_020_133, aj_020_200, aj_020_201, aj_020_202, aj_020_203, aj_020_210, aj_020_211, aj_020_212, aj_020_213, aj_020_220, aj_020_221, aj_020_222, aj_020_223, aj_020_230, aj_020_231, aj_020_232, aj_020_233, aj_020_300, aj_020_301, aj_020_302, aj_020_303, aj_020_310, aj_020_311, aj_020_312, aj_020_313, aj_020_320, aj_020_321, aj_020_322, aj_020_323, aj_020_330, aj_020_331, aj_020_332, aj_020_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_021 (m : ℕ) : F (m + 1) 2 ![0, 2, 1] = F m 3 ![1, 0, 0] + F m 3 ![1, 0, 2] + F m 3 ![1, 0, 3] + F m 3 ![1, 3, 0] + F m 3 ![1, 3, 2] + F m 3 ![1, 3, 3] + F m 3 ![3, 0, 0] + F m 3 ![3, 0, 2] + F m 3 ![3, 0, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_021, nN_2_021, aj_021_000, aj_021_001, aj_021_002, aj_021_003, aj_021_010, aj_021_011, aj_021_012, aj_021_013, aj_021_020, aj_021_021, aj_021_022, aj_021_023, aj_021_030, aj_021_031, aj_021_032, aj_021_033, aj_021_100, aj_021_101, aj_021_102, aj_021_103, aj_021_110, aj_021_111, aj_021_112, aj_021_113, aj_021_120, aj_021_121, aj_021_122, aj_021_123, aj_021_130, aj_021_131, aj_021_132, aj_021_133, aj_021_200, aj_021_201, aj_021_202, aj_021_203, aj_021_210, aj_021_211, aj_021_212, aj_021_213, aj_021_220, aj_021_221, aj_021_222, aj_021_223, aj_021_230, aj_021_231, aj_021_232, aj_021_233, aj_021_300, aj_021_301, aj_021_302, aj_021_303, aj_021_310, aj_021_311, aj_021_312, aj_021_313, aj_021_320, aj_021_321, aj_021_322, aj_021_323, aj_021_330, aj_021_331, aj_021_332, aj_021_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_022 (m : ℕ) : F (m + 1) 2 ![0, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_2_022]

lemma st_2_023 (m : ℕ) : F (m + 1) 2 ![0, 2, 3] = F m 4 ![1, 0, 0] + F m 4 ![1, 0, 1] + F m 4 ![1, 0, 2] + F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 1] + F m 4 ![3, 0, 2] + F m 4 ![3, 1, 0] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_023, nN_2_023, aj_023_000, aj_023_001, aj_023_002, aj_023_003, aj_023_010, aj_023_011, aj_023_012, aj_023_013, aj_023_020, aj_023_021, aj_023_022, aj_023_023, aj_023_030, aj_023_031, aj_023_032, aj_023_033, aj_023_100, aj_023_101, aj_023_102, aj_023_103, aj_023_110, aj_023_111, aj_023_112, aj_023_113, aj_023_120, aj_023_121, aj_023_122, aj_023_123, aj_023_130, aj_023_131, aj_023_132, aj_023_133, aj_023_200, aj_023_201, aj_023_202, aj_023_203, aj_023_210, aj_023_211, aj_023_212, aj_023_213, aj_023_220, aj_023_221, aj_023_222, aj_023_223, aj_023_230, aj_023_231, aj_023_232, aj_023_233, aj_023_300, aj_023_301, aj_023_302, aj_023_303, aj_023_310, aj_023_311, aj_023_312, aj_023_313, aj_023_320, aj_023_321, aj_023_322, aj_023_323, aj_023_330, aj_023_331, aj_023_332, aj_023_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_030 (m : ℕ) : F (m + 1) 2 ![0, 3, 0] = 0 := by
  rw [F_succ, if_neg ok_2_030]

lemma st_2_031 (m : ℕ) : F (m + 1) 2 ![0, 3, 1] = 0 := by
  rw [F_succ, if_neg ok_2_031]

lemma st_2_032 (m : ℕ) : F (m + 1) 2 ![0, 3, 2] = 0 := by
  rw [F_succ, if_neg ok_2_032]

lemma st_2_033 (m : ℕ) : F (m + 1) 2 ![0, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_2_033]

lemma st_2_100 (m : ℕ) : F (m + 1) 2 ![1, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_2_100]

lemma st_2_101 (m : ℕ) : F (m + 1) 2 ![1, 0, 1] = F m 2 ![2, 2, 0] + F m 2 ![2, 2, 2] + F m 2 ![2, 2, 3] + F m 2 ![2, 3, 0] + F m 2 ![2, 3, 2] + F m 2 ![2, 3, 3] + F m 2 ![3, 2, 0] + F m 2 ![3, 2, 2] + F m 2 ![3, 2, 3] + F m 2 ![3, 3, 0] + F m 2 ![3, 3, 2] + F m 2 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_101, nN_2_101, aj_101_000, aj_101_001, aj_101_002, aj_101_003, aj_101_010, aj_101_011, aj_101_012, aj_101_013, aj_101_020, aj_101_021, aj_101_022, aj_101_023, aj_101_030, aj_101_031, aj_101_032, aj_101_033, aj_101_100, aj_101_101, aj_101_102, aj_101_103, aj_101_110, aj_101_111, aj_101_112, aj_101_113, aj_101_120, aj_101_121, aj_101_122, aj_101_123, aj_101_130, aj_101_131, aj_101_132, aj_101_133, aj_101_200, aj_101_201, aj_101_202, aj_101_203, aj_101_210, aj_101_211, aj_101_212, aj_101_213, aj_101_220, aj_101_221, aj_101_222, aj_101_223, aj_101_230, aj_101_231, aj_101_232, aj_101_233, aj_101_300, aj_101_301, aj_101_302, aj_101_303, aj_101_310, aj_101_311, aj_101_312, aj_101_313, aj_101_320, aj_101_321, aj_101_322, aj_101_323, aj_101_330, aj_101_331, aj_101_332, aj_101_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_102 (m : ℕ) : F (m + 1) 2 ![1, 0, 2] = F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 3] + F m 3 ![2, 3, 0] + F m 3 ![2, 3, 1] + F m 3 ![2, 3, 3] + F m 3 ![3, 1, 0] + F m 3 ![3, 1, 1] + F m 3 ![3, 1, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_102, nN_2_102, aj_102_000, aj_102_001, aj_102_002, aj_102_003, aj_102_010, aj_102_011, aj_102_012, aj_102_013, aj_102_020, aj_102_021, aj_102_022, aj_102_023, aj_102_030, aj_102_031, aj_102_032, aj_102_033, aj_102_100, aj_102_101, aj_102_102, aj_102_103, aj_102_110, aj_102_111, aj_102_112, aj_102_113, aj_102_120, aj_102_121, aj_102_122, aj_102_123, aj_102_130, aj_102_131, aj_102_132, aj_102_133, aj_102_200, aj_102_201, aj_102_202, aj_102_203, aj_102_210, aj_102_211, aj_102_212, aj_102_213, aj_102_220, aj_102_221, aj_102_222, aj_102_223, aj_102_230, aj_102_231, aj_102_232, aj_102_233, aj_102_300, aj_102_301, aj_102_302, aj_102_303, aj_102_310, aj_102_311, aj_102_312, aj_102_313, aj_102_320, aj_102_321, aj_102_322, aj_102_323, aj_102_330, aj_102_331, aj_102_332, aj_102_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_103 (m : ℕ) : F (m + 1) 2 ![1, 0, 3] = 0 := by
  rw [F_succ, if_neg ok_2_103]

lemma st_2_110 (m : ℕ) : F (m + 1) 2 ![1, 1, 0] = 0 := by
  rw [F_succ, if_neg ok_2_110]

lemma st_2_111 (m : ℕ) : F (m + 1) 2 ![1, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_2_111]

lemma st_2_112 (m : ℕ) : F (m + 1) 2 ![1, 1, 2] = 0 := by
  rw [F_succ, if_neg ok_2_112]

lemma st_2_113 (m : ℕ) : F (m + 1) 2 ![1, 1, 3] = 0 := by
  rw [F_succ, if_neg ok_2_113]

lemma st_2_120 (m : ℕ) : F (m + 1) 2 ![1, 2, 0] = F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 1, 3] + F m 3 ![0, 3, 1] + F m 3 ![0, 3, 2] + F m 3 ![0, 3, 3] + F m 3 ![3, 1, 1] + F m 3 ![3, 1, 2] + F m 3 ![3, 1, 3] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_120, nN_2_120, aj_120_000, aj_120_001, aj_120_002, aj_120_003, aj_120_010, aj_120_011, aj_120_012, aj_120_013, aj_120_020, aj_120_021, aj_120_022, aj_120_023, aj_120_030, aj_120_031, aj_120_032, aj_120_033, aj_120_100, aj_120_101, aj_120_102, aj_120_103, aj_120_110, aj_120_111, aj_120_112, aj_120_113, aj_120_120, aj_120_121, aj_120_122, aj_120_123, aj_120_130, aj_120_131, aj_120_132, aj_120_133, aj_120_200, aj_120_201, aj_120_202, aj_120_203, aj_120_210, aj_120_211, aj_120_212, aj_120_213, aj_120_220, aj_120_221, aj_120_222, aj_120_223, aj_120_230, aj_120_231, aj_120_232, aj_120_233, aj_120_300, aj_120_301, aj_120_302, aj_120_303, aj_120_310, aj_120_311, aj_120_312, aj_120_313, aj_120_320, aj_120_321, aj_120_322, aj_120_323, aj_120_330, aj_120_331, aj_120_332, aj_120_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_121 (m : ℕ) : F (m + 1) 2 ![1, 2, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 2] + F m 3 ![0, 0, 3] + F m 3 ![0, 3, 0] + F m 3 ![0, 3, 2] + F m 3 ![0, 3, 3] + F m 3 ![3, 0, 0] + F m 3 ![3, 0, 2] + F m 3 ![3, 0, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_121, nN_2_121, aj_121_000, aj_121_001, aj_121_002, aj_121_003, aj_121_010, aj_121_011, aj_121_012, aj_121_013, aj_121_020, aj_121_021, aj_121_022, aj_121_023, aj_121_030, aj_121_031, aj_121_032, aj_121_033, aj_121_100, aj_121_101, aj_121_102, aj_121_103, aj_121_110, aj_121_111, aj_121_112, aj_121_113, aj_121_120, aj_121_121, aj_121_122, aj_121_123, aj_121_130, aj_121_131, aj_121_132, aj_121_133, aj_121_200, aj_121_201, aj_121_202, aj_121_203, aj_121_210, aj_121_211, aj_121_212, aj_121_213, aj_121_220, aj_121_221, aj_121_222, aj_121_223, aj_121_230, aj_121_231, aj_121_232, aj_121_233, aj_121_300, aj_121_301, aj_121_302, aj_121_303, aj_121_310, aj_121_311, aj_121_312, aj_121_313, aj_121_320, aj_121_321, aj_121_322, aj_121_323, aj_121_330, aj_121_331, aj_121_332, aj_121_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_122 (m : ℕ) : F (m + 1) 2 ![1, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_2_122]

lemma st_2_123 (m : ℕ) : F (m + 1) 2 ![1, 2, 3] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 2] + F m 4 ![0, 1, 0] + F m 4 ![0, 1, 1] + F m 4 ![0, 1, 2] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 1] + F m 4 ![3, 0, 2] + F m 4 ![3, 1, 0] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_123, nN_2_123, aj_123_000, aj_123_001, aj_123_002, aj_123_003, aj_123_010, aj_123_011, aj_123_012, aj_123_013, aj_123_020, aj_123_021, aj_123_022, aj_123_023, aj_123_030, aj_123_031, aj_123_032, aj_123_033, aj_123_100, aj_123_101, aj_123_102, aj_123_103, aj_123_110, aj_123_111, aj_123_112, aj_123_113, aj_123_120, aj_123_121, aj_123_122, aj_123_123, aj_123_130, aj_123_131, aj_123_132, aj_123_133, aj_123_200, aj_123_201, aj_123_202, aj_123_203, aj_123_210, aj_123_211, aj_123_212, aj_123_213, aj_123_220, aj_123_221, aj_123_222, aj_123_223, aj_123_230, aj_123_231, aj_123_232, aj_123_233, aj_123_300, aj_123_301, aj_123_302, aj_123_303, aj_123_310, aj_123_311, aj_123_312, aj_123_313, aj_123_320, aj_123_321, aj_123_322, aj_123_323, aj_123_330, aj_123_331, aj_123_332, aj_123_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_130 (m : ℕ) : F (m + 1) 2 ![1, 3, 0] = 0 := by
  rw [F_succ, if_neg ok_2_130]

lemma st_2_131 (m : ℕ) : F (m + 1) 2 ![1, 3, 1] = 0 := by
  rw [F_succ, if_neg ok_2_131]

lemma st_2_132 (m : ℕ) : F (m + 1) 2 ![1, 3, 2] = 0 := by
  rw [F_succ, if_neg ok_2_132]

lemma st_2_133 (m : ℕ) : F (m + 1) 2 ![1, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_2_133]

lemma st_2_200 (m : ℕ) : F (m + 1) 2 ![2, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_2_200]

lemma st_2_201 (m : ℕ) : F (m + 1) 2 ![2, 0, 1] = F m 3 ![1, 2, 0] + F m 3 ![1, 2, 2] + F m 3 ![1, 2, 3] + F m 3 ![1, 3, 0] + F m 3 ![1, 3, 2] + F m 3 ![1, 3, 3] + F m 3 ![3, 2, 0] + F m 3 ![3, 2, 2] + F m 3 ![3, 2, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_201, nN_2_201, aj_201_000, aj_201_001, aj_201_002, aj_201_003, aj_201_010, aj_201_011, aj_201_012, aj_201_013, aj_201_020, aj_201_021, aj_201_022, aj_201_023, aj_201_030, aj_201_031, aj_201_032, aj_201_033, aj_201_100, aj_201_101, aj_201_102, aj_201_103, aj_201_110, aj_201_111, aj_201_112, aj_201_113, aj_201_120, aj_201_121, aj_201_122, aj_201_123, aj_201_130, aj_201_131, aj_201_132, aj_201_133, aj_201_200, aj_201_201, aj_201_202, aj_201_203, aj_201_210, aj_201_211, aj_201_212, aj_201_213, aj_201_220, aj_201_221, aj_201_222, aj_201_223, aj_201_230, aj_201_231, aj_201_232, aj_201_233, aj_201_300, aj_201_301, aj_201_302, aj_201_303, aj_201_310, aj_201_311, aj_201_312, aj_201_313, aj_201_320, aj_201_321, aj_201_322, aj_201_323, aj_201_330, aj_201_331, aj_201_332, aj_201_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_202 (m : ℕ) : F (m + 1) 2 ![2, 0, 2] = F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 3] + F m 3 ![1, 3, 0] + F m 3 ![1, 3, 1] + F m 3 ![1, 3, 3] + F m 3 ![3, 1, 0] + F m 3 ![3, 1, 1] + F m 3 ![3, 1, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_202, nN_2_202, aj_202_000, aj_202_001, aj_202_002, aj_202_003, aj_202_010, aj_202_011, aj_202_012, aj_202_013, aj_202_020, aj_202_021, aj_202_022, aj_202_023, aj_202_030, aj_202_031, aj_202_032, aj_202_033, aj_202_100, aj_202_101, aj_202_102, aj_202_103, aj_202_110, aj_202_111, aj_202_112, aj_202_113, aj_202_120, aj_202_121, aj_202_122, aj_202_123, aj_202_130, aj_202_131, aj_202_132, aj_202_133, aj_202_200, aj_202_201, aj_202_202, aj_202_203, aj_202_210, aj_202_211, aj_202_212, aj_202_213, aj_202_220, aj_202_221, aj_202_222, aj_202_223, aj_202_230, aj_202_231, aj_202_232, aj_202_233, aj_202_300, aj_202_301, aj_202_302, aj_202_303, aj_202_310, aj_202_311, aj_202_312, aj_202_313, aj_202_320, aj_202_321, aj_202_322, aj_202_323, aj_202_330, aj_202_331, aj_202_332, aj_202_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_203 (m : ℕ) : F (m + 1) 2 ![2, 0, 3] = F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![1, 2, 0] + F m 4 ![1, 2, 1] + F m 4 ![1, 2, 2] + F m 4 ![3, 1, 0] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 2] + F m 4 ![3, 2, 0] + F m 4 ![3, 2, 1] + F m 4 ![3, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_203, nN_2_203, aj_203_000, aj_203_001, aj_203_002, aj_203_003, aj_203_010, aj_203_011, aj_203_012, aj_203_013, aj_203_020, aj_203_021, aj_203_022, aj_203_023, aj_203_030, aj_203_031, aj_203_032, aj_203_033, aj_203_100, aj_203_101, aj_203_102, aj_203_103, aj_203_110, aj_203_111, aj_203_112, aj_203_113, aj_203_120, aj_203_121, aj_203_122, aj_203_123, aj_203_130, aj_203_131, aj_203_132, aj_203_133, aj_203_200, aj_203_201, aj_203_202, aj_203_203, aj_203_210, aj_203_211, aj_203_212, aj_203_213, aj_203_220, aj_203_221, aj_203_222, aj_203_223, aj_203_230, aj_203_231, aj_203_232, aj_203_233, aj_203_300, aj_203_301, aj_203_302, aj_203_303, aj_203_310, aj_203_311, aj_203_312, aj_203_313, aj_203_320, aj_203_321, aj_203_322, aj_203_323, aj_203_330, aj_203_331, aj_203_332, aj_203_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_210 (m : ℕ) : F (m + 1) 2 ![2, 1, 0] = F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![0, 2, 3] + F m 3 ![0, 3, 1] + F m 3 ![0, 3, 2] + F m 3 ![0, 3, 3] + F m 3 ![3, 2, 1] + F m 3 ![3, 2, 2] + F m 3 ![3, 2, 3] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_210, nN_2_210, aj_210_000, aj_210_001, aj_210_002, aj_210_003, aj_210_010, aj_210_011, aj_210_012, aj_210_013, aj_210_020, aj_210_021, aj_210_022, aj_210_023, aj_210_030, aj_210_031, aj_210_032, aj_210_033, aj_210_100, aj_210_101, aj_210_102, aj_210_103, aj_210_110, aj_210_111, aj_210_112, aj_210_113, aj_210_120, aj_210_121, aj_210_122, aj_210_123, aj_210_130, aj_210_131, aj_210_132, aj_210_133, aj_210_200, aj_210_201, aj_210_202, aj_210_203, aj_210_210, aj_210_211, aj_210_212, aj_210_213, aj_210_220, aj_210_221, aj_210_222, aj_210_223, aj_210_230, aj_210_231, aj_210_232, aj_210_233, aj_210_300, aj_210_301, aj_210_302, aj_210_303, aj_210_310, aj_210_311, aj_210_312, aj_210_313, aj_210_320, aj_210_321, aj_210_322, aj_210_323, aj_210_330, aj_210_331, aj_210_332, aj_210_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_211 (m : ℕ) : F (m + 1) 2 ![2, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_2_211]

lemma st_2_212 (m : ℕ) : F (m + 1) 2 ![2, 1, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 3] + F m 3 ![0, 3, 0] + F m 3 ![0, 3, 1] + F m 3 ![0, 3, 3] + F m 3 ![3, 0, 0] + F m 3 ![3, 0, 1] + F m 3 ![3, 0, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_212, nN_2_212, aj_212_000, aj_212_001, aj_212_002, aj_212_003, aj_212_010, aj_212_011, aj_212_012, aj_212_013, aj_212_020, aj_212_021, aj_212_022, aj_212_023, aj_212_030, aj_212_031, aj_212_032, aj_212_033, aj_212_100, aj_212_101, aj_212_102, aj_212_103, aj_212_110, aj_212_111, aj_212_112, aj_212_113, aj_212_120, aj_212_121, aj_212_122, aj_212_123, aj_212_130, aj_212_131, aj_212_132, aj_212_133, aj_212_200, aj_212_201, aj_212_202, aj_212_203, aj_212_210, aj_212_211, aj_212_212, aj_212_213, aj_212_220, aj_212_221, aj_212_222, aj_212_223, aj_212_230, aj_212_231, aj_212_232, aj_212_233, aj_212_300, aj_212_301, aj_212_302, aj_212_303, aj_212_310, aj_212_311, aj_212_312, aj_212_313, aj_212_320, aj_212_321, aj_212_322, aj_212_323, aj_212_330, aj_212_331, aj_212_332, aj_212_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_213 (m : ℕ) : F (m + 1) 2 ![2, 1, 3] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 2] + F m 4 ![0, 2, 0] + F m 4 ![0, 2, 1] + F m 4 ![0, 2, 2] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 1] + F m 4 ![3, 0, 2] + F m 4 ![3, 2, 0] + F m 4 ![3, 2, 1] + F m 4 ![3, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_2_213, nN_2_213, aj_213_000, aj_213_001, aj_213_002, aj_213_003, aj_213_010, aj_213_011, aj_213_012, aj_213_013, aj_213_020, aj_213_021, aj_213_022, aj_213_023, aj_213_030, aj_213_031, aj_213_032, aj_213_033, aj_213_100, aj_213_101, aj_213_102, aj_213_103, aj_213_110, aj_213_111, aj_213_112, aj_213_113, aj_213_120, aj_213_121, aj_213_122, aj_213_123, aj_213_130, aj_213_131, aj_213_132, aj_213_133, aj_213_200, aj_213_201, aj_213_202, aj_213_203, aj_213_210, aj_213_211, aj_213_212, aj_213_213, aj_213_220, aj_213_221, aj_213_222, aj_213_223, aj_213_230, aj_213_231, aj_213_232, aj_213_233, aj_213_300, aj_213_301, aj_213_302, aj_213_303, aj_213_310, aj_213_311, aj_213_312, aj_213_313, aj_213_320, aj_213_321, aj_213_322, aj_213_323, aj_213_330, aj_213_331, aj_213_332, aj_213_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_220 (m : ℕ) : F (m + 1) 2 ![2, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_2_220]

lemma st_2_221 (m : ℕ) : F (m + 1) 2 ![2, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_2_221]

lemma st_2_222 (m : ℕ) : F (m + 1) 2 ![2, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_2_222]

lemma st_2_223 (m : ℕ) : F (m + 1) 2 ![2, 2, 3] = 0 := by
  rw [F_succ, if_neg ok_2_223]

lemma st_2_230 (m : ℕ) : F (m + 1) 2 ![2, 3, 0] = F m 4 ![0, 1, 1] + F m 4 ![0, 1, 2] + F m 4 ![0, 1, 3] + F m 4 ![0, 2, 1] + F m 4 ![0, 2, 2] + F m 4 ![0, 2, 3] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![1, 1, 3] + F m 4 ![1, 2, 1] + F m 4 ![1, 2, 2] + F m 4 ![1, 2, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_230, nN_2_230, aj_230_000, aj_230_001, aj_230_002, aj_230_003, aj_230_010, aj_230_011, aj_230_012, aj_230_013, aj_230_020, aj_230_021, aj_230_022, aj_230_023, aj_230_030, aj_230_031, aj_230_032, aj_230_033, aj_230_100, aj_230_101, aj_230_102, aj_230_103, aj_230_110, aj_230_111, aj_230_112, aj_230_113, aj_230_120, aj_230_121, aj_230_122, aj_230_123, aj_230_130, aj_230_131, aj_230_132, aj_230_133, aj_230_200, aj_230_201, aj_230_202, aj_230_203, aj_230_210, aj_230_211, aj_230_212, aj_230_213, aj_230_220, aj_230_221, aj_230_222, aj_230_223, aj_230_230, aj_230_231, aj_230_232, aj_230_233, aj_230_300, aj_230_301, aj_230_302, aj_230_303, aj_230_310, aj_230_311, aj_230_312, aj_230_313, aj_230_320, aj_230_321, aj_230_322, aj_230_323, aj_230_330, aj_230_331, aj_230_332, aj_230_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_2_231 (m : ℕ) : F (m + 1) 2 ![2, 3, 1] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 2] + F m 4 ![0, 0, 3] + F m 4 ![0, 2, 0] + F m 4 ![0, 2, 2] + F m 4 ![0, 2, 3] + F m 4 ![1, 0, 0] + F m 4 ![1, 0, 2] + F m 4 ![1, 0, 3] + F m 4 ![1, 2, 0] + F m 4 ![1, 2, 2] + F m 4 ![1, 2, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_231, nN_2_231, aj_231_000, aj_231_001, aj_231_002, aj_231_003, aj_231_010, aj_231_011, aj_231_012, aj_231_013, aj_231_020, aj_231_021, aj_231_022, aj_231_023, aj_231_030, aj_231_031, aj_231_032, aj_231_033, aj_231_100, aj_231_101, aj_231_102, aj_231_103, aj_231_110, aj_231_111, aj_231_112, aj_231_113, aj_231_120, aj_231_121, aj_231_122, aj_231_123, aj_231_130, aj_231_131, aj_231_132, aj_231_133, aj_231_200, aj_231_201, aj_231_202, aj_231_203, aj_231_210, aj_231_211, aj_231_212, aj_231_213, aj_231_220, aj_231_221, aj_231_222, aj_231_223, aj_231_230, aj_231_231, aj_231_232, aj_231_233, aj_231_300, aj_231_301, aj_231_302, aj_231_303, aj_231_310, aj_231_311, aj_231_312, aj_231_313, aj_231_320, aj_231_321, aj_231_322, aj_231_323, aj_231_330, aj_231_331, aj_231_332, aj_231_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_232 (m : ℕ) : F (m + 1) 2 ![2, 3, 2] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 3] + F m 4 ![0, 1, 0] + F m 4 ![0, 1, 1] + F m 4 ![0, 1, 3] + F m 4 ![1, 0, 0] + F m 4 ![1, 0, 1] + F m 4 ![1, 0, 3] + F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 3] := by
  rw [F_succ, sumL]
  simp only [ok_2_232, nN_2_232, aj_232_000, aj_232_001, aj_232_002, aj_232_003, aj_232_010, aj_232_011, aj_232_012, aj_232_013, aj_232_020, aj_232_021, aj_232_022, aj_232_023, aj_232_030, aj_232_031, aj_232_032, aj_232_033, aj_232_100, aj_232_101, aj_232_102, aj_232_103, aj_232_110, aj_232_111, aj_232_112, aj_232_113, aj_232_120, aj_232_121, aj_232_122, aj_232_123, aj_232_130, aj_232_131, aj_232_132, aj_232_133, aj_232_200, aj_232_201, aj_232_202, aj_232_203, aj_232_210, aj_232_211, aj_232_212, aj_232_213, aj_232_220, aj_232_221, aj_232_222, aj_232_223, aj_232_230, aj_232_231, aj_232_232, aj_232_233, aj_232_300, aj_232_301, aj_232_302, aj_232_303, aj_232_310, aj_232_311, aj_232_312, aj_232_313, aj_232_320, aj_232_321, aj_232_322, aj_232_323, aj_232_330, aj_232_331, aj_232_332, aj_232_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_2_233 (m : ℕ) : F (m + 1) 2 ![2, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_2_233]

lemma st_2_300 (m : ℕ) : F (m + 1) 2 ![3, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_2_300]

lemma st_2_301 (m : ℕ) : F (m + 1) 2 ![3, 0, 1] = 0 := by
  rw [F_succ, if_neg ok_2_301]

lemma st_2_302 (m : ℕ) : F (m + 1) 2 ![3, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_2_302]

lemma st_2_303 (m : ℕ) : F (m + 1) 2 ![3, 0, 3] = 0 := by
  rw [F_succ, if_neg ok_2_303]

lemma st_2_310 (m : ℕ) : F (m + 1) 2 ![3, 1, 0] = 0 := by
  rw [F_succ, if_neg ok_2_310]

lemma st_2_311 (m : ℕ) : F (m + 1) 2 ![3, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_2_311]

lemma st_2_312 (m : ℕ) : F (m + 1) 2 ![3, 1, 2] = 0 := by
  rw [F_succ, if_neg ok_2_312]

lemma st_2_313 (m : ℕ) : F (m + 1) 2 ![3, 1, 3] = 0 := by
  rw [F_succ, if_neg ok_2_313]

lemma st_2_320 (m : ℕ) : F (m + 1) 2 ![3, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_2_320]

lemma st_2_321 (m : ℕ) : F (m + 1) 2 ![3, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_2_321]

lemma st_2_322 (m : ℕ) : F (m + 1) 2 ![3, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_2_322]

lemma st_2_323 (m : ℕ) : F (m + 1) 2 ![3, 2, 3] = 0 := by
  rw [F_succ, if_neg ok_2_323]

lemma st_2_330 (m : ℕ) : F (m + 1) 2 ![3, 3, 0] = 0 := by
  rw [F_succ, if_neg ok_2_330]

lemma st_2_331 (m : ℕ) : F (m + 1) 2 ![3, 3, 1] = 0 := by
  rw [F_succ, if_neg ok_2_331]

lemma st_2_332 (m : ℕ) : F (m + 1) 2 ![3, 3, 2] = 0 := by
  rw [F_succ, if_neg ok_2_332]

lemma st_2_333 (m : ℕ) : F (m + 1) 2 ![3, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_2_333]

lemma st_3_000 (m : ℕ) : F (m + 1) 3 ![0, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_3_000]

lemma st_3_001 (m : ℕ) : F (m + 1) 3 ![0, 0, 1] = 0 := by
  rw [F_succ, if_neg ok_3_001]

lemma st_3_002 (m : ℕ) : F (m + 1) 3 ![0, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_3_002]

lemma st_3_003 (m : ℕ) : F (m + 1) 3 ![0, 0, 3] = 0 := by
  rw [F_succ, if_neg ok_3_003]

lemma st_3_010 (m : ℕ) : F (m + 1) 3 ![0, 1, 0] = F m 3 ![2, 2, 1] + F m 3 ![2, 2, 2] + F m 3 ![2, 2, 3] + F m 3 ![2, 3, 1] + F m 3 ![2, 3, 2] + F m 3 ![2, 3, 3] + F m 3 ![3, 2, 1] + F m 3 ![3, 2, 2] + F m 3 ![3, 2, 3] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_010, nN_3_010, aj_010_000, aj_010_001, aj_010_002, aj_010_003, aj_010_010, aj_010_011, aj_010_012, aj_010_013, aj_010_020, aj_010_021, aj_010_022, aj_010_023, aj_010_030, aj_010_031, aj_010_032, aj_010_033, aj_010_100, aj_010_101, aj_010_102, aj_010_103, aj_010_110, aj_010_111, aj_010_112, aj_010_113, aj_010_120, aj_010_121, aj_010_122, aj_010_123, aj_010_130, aj_010_131, aj_010_132, aj_010_133, aj_010_200, aj_010_201, aj_010_202, aj_010_203, aj_010_210, aj_010_211, aj_010_212, aj_010_213, aj_010_220, aj_010_221, aj_010_222, aj_010_223, aj_010_230, aj_010_231, aj_010_232, aj_010_233, aj_010_300, aj_010_301, aj_010_302, aj_010_303, aj_010_310, aj_010_311, aj_010_312, aj_010_313, aj_010_320, aj_010_321, aj_010_322, aj_010_323, aj_010_330, aj_010_331, aj_010_332, aj_010_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_011 (m : ℕ) : F (m + 1) 3 ![0, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_3_011]

lemma st_3_012 (m : ℕ) : F (m + 1) 3 ![0, 1, 2] = F m 3 ![2, 0, 0] + F m 3 ![2, 0, 1] + F m 3 ![2, 0, 3] + F m 3 ![2, 3, 0] + F m 3 ![2, 3, 1] + F m 3 ![2, 3, 3] + F m 3 ![3, 0, 0] + F m 3 ![3, 0, 1] + F m 3 ![3, 0, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_012, nN_3_012, aj_012_000, aj_012_001, aj_012_002, aj_012_003, aj_012_010, aj_012_011, aj_012_012, aj_012_013, aj_012_020, aj_012_021, aj_012_022, aj_012_023, aj_012_030, aj_012_031, aj_012_032, aj_012_033, aj_012_100, aj_012_101, aj_012_102, aj_012_103, aj_012_110, aj_012_111, aj_012_112, aj_012_113, aj_012_120, aj_012_121, aj_012_122, aj_012_123, aj_012_130, aj_012_131, aj_012_132, aj_012_133, aj_012_200, aj_012_201, aj_012_202, aj_012_203, aj_012_210, aj_012_211, aj_012_212, aj_012_213, aj_012_220, aj_012_221, aj_012_222, aj_012_223, aj_012_230, aj_012_231, aj_012_232, aj_012_233, aj_012_300, aj_012_301, aj_012_302, aj_012_303, aj_012_310, aj_012_311, aj_012_312, aj_012_313, aj_012_320, aj_012_321, aj_012_322, aj_012_323, aj_012_330, aj_012_331, aj_012_332, aj_012_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_013 (m : ℕ) : F (m + 1) 3 ![0, 1, 3] = F m 4 ![2, 0, 0] + F m 4 ![2, 0, 1] + F m 4 ![2, 0, 2] + F m 4 ![2, 2, 0] + F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 1] + F m 4 ![3, 0, 2] + F m 4 ![3, 2, 0] + F m 4 ![3, 2, 1] + F m 4 ![3, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_013, nN_3_013, aj_013_000, aj_013_001, aj_013_002, aj_013_003, aj_013_010, aj_013_011, aj_013_012, aj_013_013, aj_013_020, aj_013_021, aj_013_022, aj_013_023, aj_013_030, aj_013_031, aj_013_032, aj_013_033, aj_013_100, aj_013_101, aj_013_102, aj_013_103, aj_013_110, aj_013_111, aj_013_112, aj_013_113, aj_013_120, aj_013_121, aj_013_122, aj_013_123, aj_013_130, aj_013_131, aj_013_132, aj_013_133, aj_013_200, aj_013_201, aj_013_202, aj_013_203, aj_013_210, aj_013_211, aj_013_212, aj_013_213, aj_013_220, aj_013_221, aj_013_222, aj_013_223, aj_013_230, aj_013_231, aj_013_232, aj_013_233, aj_013_300, aj_013_301, aj_013_302, aj_013_303, aj_013_310, aj_013_311, aj_013_312, aj_013_313, aj_013_320, aj_013_321, aj_013_322, aj_013_323, aj_013_330, aj_013_331, aj_013_332, aj_013_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_020 (m : ℕ) : F (m + 1) 3 ![0, 2, 0] = F m 3 ![1, 1, 1] + F m 3 ![1, 1, 2] + F m 3 ![1, 1, 3] + F m 3 ![1, 3, 1] + F m 3 ![1, 3, 2] + F m 3 ![1, 3, 3] + F m 3 ![3, 1, 1] + F m 3 ![3, 1, 2] + F m 3 ![3, 1, 3] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_020, nN_3_020, aj_020_000, aj_020_001, aj_020_002, aj_020_003, aj_020_010, aj_020_011, aj_020_012, aj_020_013, aj_020_020, aj_020_021, aj_020_022, aj_020_023, aj_020_030, aj_020_031, aj_020_032, aj_020_033, aj_020_100, aj_020_101, aj_020_102, aj_020_103, aj_020_110, aj_020_111, aj_020_112, aj_020_113, aj_020_120, aj_020_121, aj_020_122, aj_020_123, aj_020_130, aj_020_131, aj_020_132, aj_020_133, aj_020_200, aj_020_201, aj_020_202, aj_020_203, aj_020_210, aj_020_211, aj_020_212, aj_020_213, aj_020_220, aj_020_221, aj_020_222, aj_020_223, aj_020_230, aj_020_231, aj_020_232, aj_020_233, aj_020_300, aj_020_301, aj_020_302, aj_020_303, aj_020_310, aj_020_311, aj_020_312, aj_020_313, aj_020_320, aj_020_321, aj_020_322, aj_020_323, aj_020_330, aj_020_331, aj_020_332, aj_020_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_021 (m : ℕ) : F (m + 1) 3 ![0, 2, 1] = F m 3 ![1, 0, 0] + F m 3 ![1, 0, 2] + F m 3 ![1, 0, 3] + F m 3 ![1, 3, 0] + F m 3 ![1, 3, 2] + F m 3 ![1, 3, 3] + F m 3 ![3, 0, 0] + F m 3 ![3, 0, 2] + F m 3 ![3, 0, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_021, nN_3_021, aj_021_000, aj_021_001, aj_021_002, aj_021_003, aj_021_010, aj_021_011, aj_021_012, aj_021_013, aj_021_020, aj_021_021, aj_021_022, aj_021_023, aj_021_030, aj_021_031, aj_021_032, aj_021_033, aj_021_100, aj_021_101, aj_021_102, aj_021_103, aj_021_110, aj_021_111, aj_021_112, aj_021_113, aj_021_120, aj_021_121, aj_021_122, aj_021_123, aj_021_130, aj_021_131, aj_021_132, aj_021_133, aj_021_200, aj_021_201, aj_021_202, aj_021_203, aj_021_210, aj_021_211, aj_021_212, aj_021_213, aj_021_220, aj_021_221, aj_021_222, aj_021_223, aj_021_230, aj_021_231, aj_021_232, aj_021_233, aj_021_300, aj_021_301, aj_021_302, aj_021_303, aj_021_310, aj_021_311, aj_021_312, aj_021_313, aj_021_320, aj_021_321, aj_021_322, aj_021_323, aj_021_330, aj_021_331, aj_021_332, aj_021_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_022 (m : ℕ) : F (m + 1) 3 ![0, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_3_022]

lemma st_3_023 (m : ℕ) : F (m + 1) 3 ![0, 2, 3] = F m 4 ![1, 0, 0] + F m 4 ![1, 0, 1] + F m 4 ![1, 0, 2] + F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 1] + F m 4 ![3, 0, 2] + F m 4 ![3, 1, 0] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_023, nN_3_023, aj_023_000, aj_023_001, aj_023_002, aj_023_003, aj_023_010, aj_023_011, aj_023_012, aj_023_013, aj_023_020, aj_023_021, aj_023_022, aj_023_023, aj_023_030, aj_023_031, aj_023_032, aj_023_033, aj_023_100, aj_023_101, aj_023_102, aj_023_103, aj_023_110, aj_023_111, aj_023_112, aj_023_113, aj_023_120, aj_023_121, aj_023_122, aj_023_123, aj_023_130, aj_023_131, aj_023_132, aj_023_133, aj_023_200, aj_023_201, aj_023_202, aj_023_203, aj_023_210, aj_023_211, aj_023_212, aj_023_213, aj_023_220, aj_023_221, aj_023_222, aj_023_223, aj_023_230, aj_023_231, aj_023_232, aj_023_233, aj_023_300, aj_023_301, aj_023_302, aj_023_303, aj_023_310, aj_023_311, aj_023_312, aj_023_313, aj_023_320, aj_023_321, aj_023_322, aj_023_323, aj_023_330, aj_023_331, aj_023_332, aj_023_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_030 (m : ℕ) : F (m + 1) 3 ![0, 3, 0] = F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![1, 1, 3] + F m 4 ![1, 2, 1] + F m 4 ![1, 2, 2] + F m 4 ![1, 2, 3] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 2] + F m 4 ![2, 1, 3] + F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] + F m 4 ![2, 2, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_030, nN_3_030, aj_030_000, aj_030_001, aj_030_002, aj_030_003, aj_030_010, aj_030_011, aj_030_012, aj_030_013, aj_030_020, aj_030_021, aj_030_022, aj_030_023, aj_030_030, aj_030_031, aj_030_032, aj_030_033, aj_030_100, aj_030_101, aj_030_102, aj_030_103, aj_030_110, aj_030_111, aj_030_112, aj_030_113, aj_030_120, aj_030_121, aj_030_122, aj_030_123, aj_030_130, aj_030_131, aj_030_132, aj_030_133, aj_030_200, aj_030_201, aj_030_202, aj_030_203, aj_030_210, aj_030_211, aj_030_212, aj_030_213, aj_030_220, aj_030_221, aj_030_222, aj_030_223, aj_030_230, aj_030_231, aj_030_232, aj_030_233, aj_030_300, aj_030_301, aj_030_302, aj_030_303, aj_030_310, aj_030_311, aj_030_312, aj_030_313, aj_030_320, aj_030_321, aj_030_322, aj_030_323, aj_030_330, aj_030_331, aj_030_332, aj_030_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_031 (m : ℕ) : F (m + 1) 3 ![0, 3, 1] = F m 4 ![1, 0, 0] + F m 4 ![1, 0, 2] + F m 4 ![1, 0, 3] + F m 4 ![1, 2, 0] + F m 4 ![1, 2, 2] + F m 4 ![1, 2, 3] + F m 4 ![2, 0, 0] + F m 4 ![2, 0, 2] + F m 4 ![2, 0, 3] + F m 4 ![2, 2, 0] + F m 4 ![2, 2, 2] + F m 4 ![2, 2, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_031, nN_3_031, aj_031_000, aj_031_001, aj_031_002, aj_031_003, aj_031_010, aj_031_011, aj_031_012, aj_031_013, aj_031_020, aj_031_021, aj_031_022, aj_031_023, aj_031_030, aj_031_031, aj_031_032, aj_031_033, aj_031_100, aj_031_101, aj_031_102, aj_031_103, aj_031_110, aj_031_111, aj_031_112, aj_031_113, aj_031_120, aj_031_121, aj_031_122, aj_031_123, aj_031_130, aj_031_131, aj_031_132, aj_031_133, aj_031_200, aj_031_201, aj_031_202, aj_031_203, aj_031_210, aj_031_211, aj_031_212, aj_031_213, aj_031_220, aj_031_221, aj_031_222, aj_031_223, aj_031_230, aj_031_231, aj_031_232, aj_031_233, aj_031_300, aj_031_301, aj_031_302, aj_031_303, aj_031_310, aj_031_311, aj_031_312, aj_031_313, aj_031_320, aj_031_321, aj_031_322, aj_031_323, aj_031_330, aj_031_331, aj_031_332, aj_031_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_032 (m : ℕ) : F (m + 1) 3 ![0, 3, 2] = F m 4 ![1, 0, 0] + F m 4 ![1, 0, 1] + F m 4 ![1, 0, 3] + F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 3] + F m 4 ![2, 0, 0] + F m 4 ![2, 0, 1] + F m 4 ![2, 0, 3] + F m 4 ![2, 1, 0] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_032, nN_3_032, aj_032_000, aj_032_001, aj_032_002, aj_032_003, aj_032_010, aj_032_011, aj_032_012, aj_032_013, aj_032_020, aj_032_021, aj_032_022, aj_032_023, aj_032_030, aj_032_031, aj_032_032, aj_032_033, aj_032_100, aj_032_101, aj_032_102, aj_032_103, aj_032_110, aj_032_111, aj_032_112, aj_032_113, aj_032_120, aj_032_121, aj_032_122, aj_032_123, aj_032_130, aj_032_131, aj_032_132, aj_032_133, aj_032_200, aj_032_201, aj_032_202, aj_032_203, aj_032_210, aj_032_211, aj_032_212, aj_032_213, aj_032_220, aj_032_221, aj_032_222, aj_032_223, aj_032_230, aj_032_231, aj_032_232, aj_032_233, aj_032_300, aj_032_301, aj_032_302, aj_032_303, aj_032_310, aj_032_311, aj_032_312, aj_032_313, aj_032_320, aj_032_321, aj_032_322, aj_032_323, aj_032_330, aj_032_331, aj_032_332, aj_032_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_033 (m : ℕ) : F (m + 1) 3 ![0, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_3_033]

lemma st_3_100 (m : ℕ) : F (m + 1) 3 ![1, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_3_100]

lemma st_3_101 (m : ℕ) : F (m + 1) 3 ![1, 0, 1] = F m 3 ![2, 2, 0] + F m 3 ![2, 2, 2] + F m 3 ![2, 2, 3] + F m 3 ![2, 3, 0] + F m 3 ![2, 3, 2] + F m 3 ![2, 3, 3] + F m 3 ![3, 2, 0] + F m 3 ![3, 2, 2] + F m 3 ![3, 2, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_101, nN_3_101, aj_101_000, aj_101_001, aj_101_002, aj_101_003, aj_101_010, aj_101_011, aj_101_012, aj_101_013, aj_101_020, aj_101_021, aj_101_022, aj_101_023, aj_101_030, aj_101_031, aj_101_032, aj_101_033, aj_101_100, aj_101_101, aj_101_102, aj_101_103, aj_101_110, aj_101_111, aj_101_112, aj_101_113, aj_101_120, aj_101_121, aj_101_122, aj_101_123, aj_101_130, aj_101_131, aj_101_132, aj_101_133, aj_101_200, aj_101_201, aj_101_202, aj_101_203, aj_101_210, aj_101_211, aj_101_212, aj_101_213, aj_101_220, aj_101_221, aj_101_222, aj_101_223, aj_101_230, aj_101_231, aj_101_232, aj_101_233, aj_101_300, aj_101_301, aj_101_302, aj_101_303, aj_101_310, aj_101_311, aj_101_312, aj_101_313, aj_101_320, aj_101_321, aj_101_322, aj_101_323, aj_101_330, aj_101_331, aj_101_332, aj_101_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_102 (m : ℕ) : F (m + 1) 3 ![1, 0, 2] = F m 3 ![2, 1, 0] + F m 3 ![2, 1, 1] + F m 3 ![2, 1, 3] + F m 3 ![2, 3, 0] + F m 3 ![2, 3, 1] + F m 3 ![2, 3, 3] + F m 3 ![3, 1, 0] + F m 3 ![3, 1, 1] + F m 3 ![3, 1, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_102, nN_3_102, aj_102_000, aj_102_001, aj_102_002, aj_102_003, aj_102_010, aj_102_011, aj_102_012, aj_102_013, aj_102_020, aj_102_021, aj_102_022, aj_102_023, aj_102_030, aj_102_031, aj_102_032, aj_102_033, aj_102_100, aj_102_101, aj_102_102, aj_102_103, aj_102_110, aj_102_111, aj_102_112, aj_102_113, aj_102_120, aj_102_121, aj_102_122, aj_102_123, aj_102_130, aj_102_131, aj_102_132, aj_102_133, aj_102_200, aj_102_201, aj_102_202, aj_102_203, aj_102_210, aj_102_211, aj_102_212, aj_102_213, aj_102_220, aj_102_221, aj_102_222, aj_102_223, aj_102_230, aj_102_231, aj_102_232, aj_102_233, aj_102_300, aj_102_301, aj_102_302, aj_102_303, aj_102_310, aj_102_311, aj_102_312, aj_102_313, aj_102_320, aj_102_321, aj_102_322, aj_102_323, aj_102_330, aj_102_331, aj_102_332, aj_102_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_103 (m : ℕ) : F (m + 1) 3 ![1, 0, 3] = F m 4 ![2, 1, 0] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 2] + F m 4 ![2, 2, 0] + F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] + F m 4 ![3, 1, 0] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 2] + F m 4 ![3, 2, 0] + F m 4 ![3, 2, 1] + F m 4 ![3, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_103, nN_3_103, aj_103_000, aj_103_001, aj_103_002, aj_103_003, aj_103_010, aj_103_011, aj_103_012, aj_103_013, aj_103_020, aj_103_021, aj_103_022, aj_103_023, aj_103_030, aj_103_031, aj_103_032, aj_103_033, aj_103_100, aj_103_101, aj_103_102, aj_103_103, aj_103_110, aj_103_111, aj_103_112, aj_103_113, aj_103_120, aj_103_121, aj_103_122, aj_103_123, aj_103_130, aj_103_131, aj_103_132, aj_103_133, aj_103_200, aj_103_201, aj_103_202, aj_103_203, aj_103_210, aj_103_211, aj_103_212, aj_103_213, aj_103_220, aj_103_221, aj_103_222, aj_103_223, aj_103_230, aj_103_231, aj_103_232, aj_103_233, aj_103_300, aj_103_301, aj_103_302, aj_103_303, aj_103_310, aj_103_311, aj_103_312, aj_103_313, aj_103_320, aj_103_321, aj_103_322, aj_103_323, aj_103_330, aj_103_331, aj_103_332, aj_103_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_110 (m : ℕ) : F (m + 1) 3 ![1, 1, 0] = 0 := by
  rw [F_succ, if_neg ok_3_110]

lemma st_3_111 (m : ℕ) : F (m + 1) 3 ![1, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_3_111]

lemma st_3_112 (m : ℕ) : F (m + 1) 3 ![1, 1, 2] = 0 := by
  rw [F_succ, if_neg ok_3_112]

lemma st_3_113 (m : ℕ) : F (m + 1) 3 ![1, 1, 3] = 0 := by
  rw [F_succ, if_neg ok_3_113]

lemma st_3_120 (m : ℕ) : F (m + 1) 3 ![1, 2, 0] = F m 3 ![0, 1, 1] + F m 3 ![0, 1, 2] + F m 3 ![0, 1, 3] + F m 3 ![0, 3, 1] + F m 3 ![0, 3, 2] + F m 3 ![0, 3, 3] + F m 3 ![3, 1, 1] + F m 3 ![3, 1, 2] + F m 3 ![3, 1, 3] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_120, nN_3_120, aj_120_000, aj_120_001, aj_120_002, aj_120_003, aj_120_010, aj_120_011, aj_120_012, aj_120_013, aj_120_020, aj_120_021, aj_120_022, aj_120_023, aj_120_030, aj_120_031, aj_120_032, aj_120_033, aj_120_100, aj_120_101, aj_120_102, aj_120_103, aj_120_110, aj_120_111, aj_120_112, aj_120_113, aj_120_120, aj_120_121, aj_120_122, aj_120_123, aj_120_130, aj_120_131, aj_120_132, aj_120_133, aj_120_200, aj_120_201, aj_120_202, aj_120_203, aj_120_210, aj_120_211, aj_120_212, aj_120_213, aj_120_220, aj_120_221, aj_120_222, aj_120_223, aj_120_230, aj_120_231, aj_120_232, aj_120_233, aj_120_300, aj_120_301, aj_120_302, aj_120_303, aj_120_310, aj_120_311, aj_120_312, aj_120_313, aj_120_320, aj_120_321, aj_120_322, aj_120_323, aj_120_330, aj_120_331, aj_120_332, aj_120_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_121 (m : ℕ) : F (m + 1) 3 ![1, 2, 1] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 2] + F m 3 ![0, 0, 3] + F m 3 ![0, 3, 0] + F m 3 ![0, 3, 2] + F m 3 ![0, 3, 3] + F m 3 ![3, 0, 0] + F m 3 ![3, 0, 2] + F m 3 ![3, 0, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_121, nN_3_121, aj_121_000, aj_121_001, aj_121_002, aj_121_003, aj_121_010, aj_121_011, aj_121_012, aj_121_013, aj_121_020, aj_121_021, aj_121_022, aj_121_023, aj_121_030, aj_121_031, aj_121_032, aj_121_033, aj_121_100, aj_121_101, aj_121_102, aj_121_103, aj_121_110, aj_121_111, aj_121_112, aj_121_113, aj_121_120, aj_121_121, aj_121_122, aj_121_123, aj_121_130, aj_121_131, aj_121_132, aj_121_133, aj_121_200, aj_121_201, aj_121_202, aj_121_203, aj_121_210, aj_121_211, aj_121_212, aj_121_213, aj_121_220, aj_121_221, aj_121_222, aj_121_223, aj_121_230, aj_121_231, aj_121_232, aj_121_233, aj_121_300, aj_121_301, aj_121_302, aj_121_303, aj_121_310, aj_121_311, aj_121_312, aj_121_313, aj_121_320, aj_121_321, aj_121_322, aj_121_323, aj_121_330, aj_121_331, aj_121_332, aj_121_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_122 (m : ℕ) : F (m + 1) 3 ![1, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_3_122]

lemma st_3_123 (m : ℕ) : F (m + 1) 3 ![1, 2, 3] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 2] + F m 4 ![0, 1, 0] + F m 4 ![0, 1, 1] + F m 4 ![0, 1, 2] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 1] + F m 4 ![3, 0, 2] + F m 4 ![3, 1, 0] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_123, nN_3_123, aj_123_000, aj_123_001, aj_123_002, aj_123_003, aj_123_010, aj_123_011, aj_123_012, aj_123_013, aj_123_020, aj_123_021, aj_123_022, aj_123_023, aj_123_030, aj_123_031, aj_123_032, aj_123_033, aj_123_100, aj_123_101, aj_123_102, aj_123_103, aj_123_110, aj_123_111, aj_123_112, aj_123_113, aj_123_120, aj_123_121, aj_123_122, aj_123_123, aj_123_130, aj_123_131, aj_123_132, aj_123_133, aj_123_200, aj_123_201, aj_123_202, aj_123_203, aj_123_210, aj_123_211, aj_123_212, aj_123_213, aj_123_220, aj_123_221, aj_123_222, aj_123_223, aj_123_230, aj_123_231, aj_123_232, aj_123_233, aj_123_300, aj_123_301, aj_123_302, aj_123_303, aj_123_310, aj_123_311, aj_123_312, aj_123_313, aj_123_320, aj_123_321, aj_123_322, aj_123_323, aj_123_330, aj_123_331, aj_123_332, aj_123_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_130 (m : ℕ) : F (m + 1) 3 ![1, 3, 0] = F m 4 ![0, 1, 1] + F m 4 ![0, 1, 2] + F m 4 ![0, 1, 3] + F m 4 ![0, 2, 1] + F m 4 ![0, 2, 2] + F m 4 ![0, 2, 3] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 2] + F m 4 ![2, 1, 3] + F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] + F m 4 ![2, 2, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_130, nN_3_130, aj_130_000, aj_130_001, aj_130_002, aj_130_003, aj_130_010, aj_130_011, aj_130_012, aj_130_013, aj_130_020, aj_130_021, aj_130_022, aj_130_023, aj_130_030, aj_130_031, aj_130_032, aj_130_033, aj_130_100, aj_130_101, aj_130_102, aj_130_103, aj_130_110, aj_130_111, aj_130_112, aj_130_113, aj_130_120, aj_130_121, aj_130_122, aj_130_123, aj_130_130, aj_130_131, aj_130_132, aj_130_133, aj_130_200, aj_130_201, aj_130_202, aj_130_203, aj_130_210, aj_130_211, aj_130_212, aj_130_213, aj_130_220, aj_130_221, aj_130_222, aj_130_223, aj_130_230, aj_130_231, aj_130_232, aj_130_233, aj_130_300, aj_130_301, aj_130_302, aj_130_303, aj_130_310, aj_130_311, aj_130_312, aj_130_313, aj_130_320, aj_130_321, aj_130_322, aj_130_323, aj_130_330, aj_130_331, aj_130_332, aj_130_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_131 (m : ℕ) : F (m + 1) 3 ![1, 3, 1] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 2] + F m 4 ![0, 0, 3] + F m 4 ![0, 2, 0] + F m 4 ![0, 2, 2] + F m 4 ![0, 2, 3] + F m 4 ![2, 0, 0] + F m 4 ![2, 0, 2] + F m 4 ![2, 0, 3] + F m 4 ![2, 2, 0] + F m 4 ![2, 2, 2] + F m 4 ![2, 2, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_131, nN_3_131, aj_131_000, aj_131_001, aj_131_002, aj_131_003, aj_131_010, aj_131_011, aj_131_012, aj_131_013, aj_131_020, aj_131_021, aj_131_022, aj_131_023, aj_131_030, aj_131_031, aj_131_032, aj_131_033, aj_131_100, aj_131_101, aj_131_102, aj_131_103, aj_131_110, aj_131_111, aj_131_112, aj_131_113, aj_131_120, aj_131_121, aj_131_122, aj_131_123, aj_131_130, aj_131_131, aj_131_132, aj_131_133, aj_131_200, aj_131_201, aj_131_202, aj_131_203, aj_131_210, aj_131_211, aj_131_212, aj_131_213, aj_131_220, aj_131_221, aj_131_222, aj_131_223, aj_131_230, aj_131_231, aj_131_232, aj_131_233, aj_131_300, aj_131_301, aj_131_302, aj_131_303, aj_131_310, aj_131_311, aj_131_312, aj_131_313, aj_131_320, aj_131_321, aj_131_322, aj_131_323, aj_131_330, aj_131_331, aj_131_332, aj_131_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_132 (m : ℕ) : F (m + 1) 3 ![1, 3, 2] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 3] + F m 4 ![0, 1, 0] + F m 4 ![0, 1, 1] + F m 4 ![0, 1, 3] + F m 4 ![2, 0, 0] + F m 4 ![2, 0, 1] + F m 4 ![2, 0, 3] + F m 4 ![2, 1, 0] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_132, nN_3_132, aj_132_000, aj_132_001, aj_132_002, aj_132_003, aj_132_010, aj_132_011, aj_132_012, aj_132_013, aj_132_020, aj_132_021, aj_132_022, aj_132_023, aj_132_030, aj_132_031, aj_132_032, aj_132_033, aj_132_100, aj_132_101, aj_132_102, aj_132_103, aj_132_110, aj_132_111, aj_132_112, aj_132_113, aj_132_120, aj_132_121, aj_132_122, aj_132_123, aj_132_130, aj_132_131, aj_132_132, aj_132_133, aj_132_200, aj_132_201, aj_132_202, aj_132_203, aj_132_210, aj_132_211, aj_132_212, aj_132_213, aj_132_220, aj_132_221, aj_132_222, aj_132_223, aj_132_230, aj_132_231, aj_132_232, aj_132_233, aj_132_300, aj_132_301, aj_132_302, aj_132_303, aj_132_310, aj_132_311, aj_132_312, aj_132_313, aj_132_320, aj_132_321, aj_132_322, aj_132_323, aj_132_330, aj_132_331, aj_132_332, aj_132_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_133 (m : ℕ) : F (m + 1) 3 ![1, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_3_133]

lemma st_3_200 (m : ℕ) : F (m + 1) 3 ![2, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_3_200]

lemma st_3_201 (m : ℕ) : F (m + 1) 3 ![2, 0, 1] = F m 3 ![1, 2, 0] + F m 3 ![1, 2, 2] + F m 3 ![1, 2, 3] + F m 3 ![1, 3, 0] + F m 3 ![1, 3, 2] + F m 3 ![1, 3, 3] + F m 3 ![3, 2, 0] + F m 3 ![3, 2, 2] + F m 3 ![3, 2, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_201, nN_3_201, aj_201_000, aj_201_001, aj_201_002, aj_201_003, aj_201_010, aj_201_011, aj_201_012, aj_201_013, aj_201_020, aj_201_021, aj_201_022, aj_201_023, aj_201_030, aj_201_031, aj_201_032, aj_201_033, aj_201_100, aj_201_101, aj_201_102, aj_201_103, aj_201_110, aj_201_111, aj_201_112, aj_201_113, aj_201_120, aj_201_121, aj_201_122, aj_201_123, aj_201_130, aj_201_131, aj_201_132, aj_201_133, aj_201_200, aj_201_201, aj_201_202, aj_201_203, aj_201_210, aj_201_211, aj_201_212, aj_201_213, aj_201_220, aj_201_221, aj_201_222, aj_201_223, aj_201_230, aj_201_231, aj_201_232, aj_201_233, aj_201_300, aj_201_301, aj_201_302, aj_201_303, aj_201_310, aj_201_311, aj_201_312, aj_201_313, aj_201_320, aj_201_321, aj_201_322, aj_201_323, aj_201_330, aj_201_331, aj_201_332, aj_201_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_202 (m : ℕ) : F (m + 1) 3 ![2, 0, 2] = F m 3 ![1, 1, 0] + F m 3 ![1, 1, 1] + F m 3 ![1, 1, 3] + F m 3 ![1, 3, 0] + F m 3 ![1, 3, 1] + F m 3 ![1, 3, 3] + F m 3 ![3, 1, 0] + F m 3 ![3, 1, 1] + F m 3 ![3, 1, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_202, nN_3_202, aj_202_000, aj_202_001, aj_202_002, aj_202_003, aj_202_010, aj_202_011, aj_202_012, aj_202_013, aj_202_020, aj_202_021, aj_202_022, aj_202_023, aj_202_030, aj_202_031, aj_202_032, aj_202_033, aj_202_100, aj_202_101, aj_202_102, aj_202_103, aj_202_110, aj_202_111, aj_202_112, aj_202_113, aj_202_120, aj_202_121, aj_202_122, aj_202_123, aj_202_130, aj_202_131, aj_202_132, aj_202_133, aj_202_200, aj_202_201, aj_202_202, aj_202_203, aj_202_210, aj_202_211, aj_202_212, aj_202_213, aj_202_220, aj_202_221, aj_202_222, aj_202_223, aj_202_230, aj_202_231, aj_202_232, aj_202_233, aj_202_300, aj_202_301, aj_202_302, aj_202_303, aj_202_310, aj_202_311, aj_202_312, aj_202_313, aj_202_320, aj_202_321, aj_202_322, aj_202_323, aj_202_330, aj_202_331, aj_202_332, aj_202_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_203 (m : ℕ) : F (m + 1) 3 ![2, 0, 3] = F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![1, 2, 0] + F m 4 ![1, 2, 1] + F m 4 ![1, 2, 2] + F m 4 ![3, 1, 0] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 2] + F m 4 ![3, 2, 0] + F m 4 ![3, 2, 1] + F m 4 ![3, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_203, nN_3_203, aj_203_000, aj_203_001, aj_203_002, aj_203_003, aj_203_010, aj_203_011, aj_203_012, aj_203_013, aj_203_020, aj_203_021, aj_203_022, aj_203_023, aj_203_030, aj_203_031, aj_203_032, aj_203_033, aj_203_100, aj_203_101, aj_203_102, aj_203_103, aj_203_110, aj_203_111, aj_203_112, aj_203_113, aj_203_120, aj_203_121, aj_203_122, aj_203_123, aj_203_130, aj_203_131, aj_203_132, aj_203_133, aj_203_200, aj_203_201, aj_203_202, aj_203_203, aj_203_210, aj_203_211, aj_203_212, aj_203_213, aj_203_220, aj_203_221, aj_203_222, aj_203_223, aj_203_230, aj_203_231, aj_203_232, aj_203_233, aj_203_300, aj_203_301, aj_203_302, aj_203_303, aj_203_310, aj_203_311, aj_203_312, aj_203_313, aj_203_320, aj_203_321, aj_203_322, aj_203_323, aj_203_330, aj_203_331, aj_203_332, aj_203_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_210 (m : ℕ) : F (m + 1) 3 ![2, 1, 0] = F m 3 ![0, 2, 1] + F m 3 ![0, 2, 2] + F m 3 ![0, 2, 3] + F m 3 ![0, 3, 1] + F m 3 ![0, 3, 2] + F m 3 ![0, 3, 3] + F m 3 ![3, 2, 1] + F m 3 ![3, 2, 2] + F m 3 ![3, 2, 3] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 2] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_210, nN_3_210, aj_210_000, aj_210_001, aj_210_002, aj_210_003, aj_210_010, aj_210_011, aj_210_012, aj_210_013, aj_210_020, aj_210_021, aj_210_022, aj_210_023, aj_210_030, aj_210_031, aj_210_032, aj_210_033, aj_210_100, aj_210_101, aj_210_102, aj_210_103, aj_210_110, aj_210_111, aj_210_112, aj_210_113, aj_210_120, aj_210_121, aj_210_122, aj_210_123, aj_210_130, aj_210_131, aj_210_132, aj_210_133, aj_210_200, aj_210_201, aj_210_202, aj_210_203, aj_210_210, aj_210_211, aj_210_212, aj_210_213, aj_210_220, aj_210_221, aj_210_222, aj_210_223, aj_210_230, aj_210_231, aj_210_232, aj_210_233, aj_210_300, aj_210_301, aj_210_302, aj_210_303, aj_210_310, aj_210_311, aj_210_312, aj_210_313, aj_210_320, aj_210_321, aj_210_322, aj_210_323, aj_210_330, aj_210_331, aj_210_332, aj_210_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_211 (m : ℕ) : F (m + 1) 3 ![2, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_3_211]

lemma st_3_212 (m : ℕ) : F (m + 1) 3 ![2, 1, 2] = F m 3 ![0, 0, 0] + F m 3 ![0, 0, 1] + F m 3 ![0, 0, 3] + F m 3 ![0, 3, 0] + F m 3 ![0, 3, 1] + F m 3 ![0, 3, 3] + F m 3 ![3, 0, 0] + F m 3 ![3, 0, 1] + F m 3 ![3, 0, 3] + F m 3 ![3, 3, 0] + F m 3 ![3, 3, 1] + F m 3 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_212, nN_3_212, aj_212_000, aj_212_001, aj_212_002, aj_212_003, aj_212_010, aj_212_011, aj_212_012, aj_212_013, aj_212_020, aj_212_021, aj_212_022, aj_212_023, aj_212_030, aj_212_031, aj_212_032, aj_212_033, aj_212_100, aj_212_101, aj_212_102, aj_212_103, aj_212_110, aj_212_111, aj_212_112, aj_212_113, aj_212_120, aj_212_121, aj_212_122, aj_212_123, aj_212_130, aj_212_131, aj_212_132, aj_212_133, aj_212_200, aj_212_201, aj_212_202, aj_212_203, aj_212_210, aj_212_211, aj_212_212, aj_212_213, aj_212_220, aj_212_221, aj_212_222, aj_212_223, aj_212_230, aj_212_231, aj_212_232, aj_212_233, aj_212_300, aj_212_301, aj_212_302, aj_212_303, aj_212_310, aj_212_311, aj_212_312, aj_212_313, aj_212_320, aj_212_321, aj_212_322, aj_212_323, aj_212_330, aj_212_331, aj_212_332, aj_212_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_213 (m : ℕ) : F (m + 1) 3 ![2, 1, 3] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 2] + F m 4 ![0, 2, 0] + F m 4 ![0, 2, 1] + F m 4 ![0, 2, 2] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 1] + F m 4 ![3, 0, 2] + F m 4 ![3, 2, 0] + F m 4 ![3, 2, 1] + F m 4 ![3, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_213, nN_3_213, aj_213_000, aj_213_001, aj_213_002, aj_213_003, aj_213_010, aj_213_011, aj_213_012, aj_213_013, aj_213_020, aj_213_021, aj_213_022, aj_213_023, aj_213_030, aj_213_031, aj_213_032, aj_213_033, aj_213_100, aj_213_101, aj_213_102, aj_213_103, aj_213_110, aj_213_111, aj_213_112, aj_213_113, aj_213_120, aj_213_121, aj_213_122, aj_213_123, aj_213_130, aj_213_131, aj_213_132, aj_213_133, aj_213_200, aj_213_201, aj_213_202, aj_213_203, aj_213_210, aj_213_211, aj_213_212, aj_213_213, aj_213_220, aj_213_221, aj_213_222, aj_213_223, aj_213_230, aj_213_231, aj_213_232, aj_213_233, aj_213_300, aj_213_301, aj_213_302, aj_213_303, aj_213_310, aj_213_311, aj_213_312, aj_213_313, aj_213_320, aj_213_321, aj_213_322, aj_213_323, aj_213_330, aj_213_331, aj_213_332, aj_213_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_220 (m : ℕ) : F (m + 1) 3 ![2, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_3_220]

lemma st_3_221 (m : ℕ) : F (m + 1) 3 ![2, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_3_221]

lemma st_3_222 (m : ℕ) : F (m + 1) 3 ![2, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_3_222]

lemma st_3_223 (m : ℕ) : F (m + 1) 3 ![2, 2, 3] = 0 := by
  rw [F_succ, if_neg ok_3_223]

lemma st_3_230 (m : ℕ) : F (m + 1) 3 ![2, 3, 0] = F m 4 ![0, 1, 1] + F m 4 ![0, 1, 2] + F m 4 ![0, 1, 3] + F m 4 ![0, 2, 1] + F m 4 ![0, 2, 2] + F m 4 ![0, 2, 3] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![1, 1, 3] + F m 4 ![1, 2, 1] + F m 4 ![1, 2, 2] + F m 4 ![1, 2, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_230, nN_3_230, aj_230_000, aj_230_001, aj_230_002, aj_230_003, aj_230_010, aj_230_011, aj_230_012, aj_230_013, aj_230_020, aj_230_021, aj_230_022, aj_230_023, aj_230_030, aj_230_031, aj_230_032, aj_230_033, aj_230_100, aj_230_101, aj_230_102, aj_230_103, aj_230_110, aj_230_111, aj_230_112, aj_230_113, aj_230_120, aj_230_121, aj_230_122, aj_230_123, aj_230_130, aj_230_131, aj_230_132, aj_230_133, aj_230_200, aj_230_201, aj_230_202, aj_230_203, aj_230_210, aj_230_211, aj_230_212, aj_230_213, aj_230_220, aj_230_221, aj_230_222, aj_230_223, aj_230_230, aj_230_231, aj_230_232, aj_230_233, aj_230_300, aj_230_301, aj_230_302, aj_230_303, aj_230_310, aj_230_311, aj_230_312, aj_230_313, aj_230_320, aj_230_321, aj_230_322, aj_230_323, aj_230_330, aj_230_331, aj_230_332, aj_230_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_231 (m : ℕ) : F (m + 1) 3 ![2, 3, 1] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 2] + F m 4 ![0, 0, 3] + F m 4 ![0, 2, 0] + F m 4 ![0, 2, 2] + F m 4 ![0, 2, 3] + F m 4 ![1, 0, 0] + F m 4 ![1, 0, 2] + F m 4 ![1, 0, 3] + F m 4 ![1, 2, 0] + F m 4 ![1, 2, 2] + F m 4 ![1, 2, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_231, nN_3_231, aj_231_000, aj_231_001, aj_231_002, aj_231_003, aj_231_010, aj_231_011, aj_231_012, aj_231_013, aj_231_020, aj_231_021, aj_231_022, aj_231_023, aj_231_030, aj_231_031, aj_231_032, aj_231_033, aj_231_100, aj_231_101, aj_231_102, aj_231_103, aj_231_110, aj_231_111, aj_231_112, aj_231_113, aj_231_120, aj_231_121, aj_231_122, aj_231_123, aj_231_130, aj_231_131, aj_231_132, aj_231_133, aj_231_200, aj_231_201, aj_231_202, aj_231_203, aj_231_210, aj_231_211, aj_231_212, aj_231_213, aj_231_220, aj_231_221, aj_231_222, aj_231_223, aj_231_230, aj_231_231, aj_231_232, aj_231_233, aj_231_300, aj_231_301, aj_231_302, aj_231_303, aj_231_310, aj_231_311, aj_231_312, aj_231_313, aj_231_320, aj_231_321, aj_231_322, aj_231_323, aj_231_330, aj_231_331, aj_231_332, aj_231_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_232 (m : ℕ) : F (m + 1) 3 ![2, 3, 2] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 3] + F m 4 ![0, 1, 0] + F m 4 ![0, 1, 1] + F m 4 ![0, 1, 3] + F m 4 ![1, 0, 0] + F m 4 ![1, 0, 1] + F m 4 ![1, 0, 3] + F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_232, nN_3_232, aj_232_000, aj_232_001, aj_232_002, aj_232_003, aj_232_010, aj_232_011, aj_232_012, aj_232_013, aj_232_020, aj_232_021, aj_232_022, aj_232_023, aj_232_030, aj_232_031, aj_232_032, aj_232_033, aj_232_100, aj_232_101, aj_232_102, aj_232_103, aj_232_110, aj_232_111, aj_232_112, aj_232_113, aj_232_120, aj_232_121, aj_232_122, aj_232_123, aj_232_130, aj_232_131, aj_232_132, aj_232_133, aj_232_200, aj_232_201, aj_232_202, aj_232_203, aj_232_210, aj_232_211, aj_232_212, aj_232_213, aj_232_220, aj_232_221, aj_232_222, aj_232_223, aj_232_230, aj_232_231, aj_232_232, aj_232_233, aj_232_300, aj_232_301, aj_232_302, aj_232_303, aj_232_310, aj_232_311, aj_232_312, aj_232_313, aj_232_320, aj_232_321, aj_232_322, aj_232_323, aj_232_330, aj_232_331, aj_232_332, aj_232_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_233 (m : ℕ) : F (m + 1) 3 ![2, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_3_233]

lemma st_3_300 (m : ℕ) : F (m + 1) 3 ![3, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_3_300]

lemma st_3_301 (m : ℕ) : F (m + 1) 3 ![3, 0, 1] = F m 4 ![1, 2, 0] + F m 4 ![1, 2, 2] + F m 4 ![1, 2, 3] + F m 4 ![1, 3, 0] + F m 4 ![1, 3, 2] + F m 4 ![1, 3, 3] + F m 4 ![2, 2, 0] + F m 4 ![2, 2, 2] + F m 4 ![2, 2, 3] + F m 4 ![2, 3, 0] + F m 4 ![2, 3, 2] + F m 4 ![2, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_301, nN_3_301, aj_301_000, aj_301_001, aj_301_002, aj_301_003, aj_301_010, aj_301_011, aj_301_012, aj_301_013, aj_301_020, aj_301_021, aj_301_022, aj_301_023, aj_301_030, aj_301_031, aj_301_032, aj_301_033, aj_301_100, aj_301_101, aj_301_102, aj_301_103, aj_301_110, aj_301_111, aj_301_112, aj_301_113, aj_301_120, aj_301_121, aj_301_122, aj_301_123, aj_301_130, aj_301_131, aj_301_132, aj_301_133, aj_301_200, aj_301_201, aj_301_202, aj_301_203, aj_301_210, aj_301_211, aj_301_212, aj_301_213, aj_301_220, aj_301_221, aj_301_222, aj_301_223, aj_301_230, aj_301_231, aj_301_232, aj_301_233, aj_301_300, aj_301_301, aj_301_302, aj_301_303, aj_301_310, aj_301_311, aj_301_312, aj_301_313, aj_301_320, aj_301_321, aj_301_322, aj_301_323, aj_301_330, aj_301_331, aj_301_332, aj_301_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_302 (m : ℕ) : F (m + 1) 3 ![3, 0, 2] = F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 3] + F m 4 ![1, 3, 0] + F m 4 ![1, 3, 1] + F m 4 ![1, 3, 3] + F m 4 ![2, 1, 0] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 3] + F m 4 ![2, 3, 0] + F m 4 ![2, 3, 1] + F m 4 ![2, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_302, nN_3_302, aj_302_000, aj_302_001, aj_302_002, aj_302_003, aj_302_010, aj_302_011, aj_302_012, aj_302_013, aj_302_020, aj_302_021, aj_302_022, aj_302_023, aj_302_030, aj_302_031, aj_302_032, aj_302_033, aj_302_100, aj_302_101, aj_302_102, aj_302_103, aj_302_110, aj_302_111, aj_302_112, aj_302_113, aj_302_120, aj_302_121, aj_302_122, aj_302_123, aj_302_130, aj_302_131, aj_302_132, aj_302_133, aj_302_200, aj_302_201, aj_302_202, aj_302_203, aj_302_210, aj_302_211, aj_302_212, aj_302_213, aj_302_220, aj_302_221, aj_302_222, aj_302_223, aj_302_230, aj_302_231, aj_302_232, aj_302_233, aj_302_300, aj_302_301, aj_302_302, aj_302_303, aj_302_310, aj_302_311, aj_302_312, aj_302_313, aj_302_320, aj_302_321, aj_302_322, aj_302_323, aj_302_330, aj_302_331, aj_302_332, aj_302_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_303 (m : ℕ) : F (m + 1) 3 ![3, 0, 3] = F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![1, 2, 0] + F m 4 ![1, 2, 1] + F m 4 ![1, 2, 2] + F m 4 ![2, 1, 0] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 2] + F m 4 ![2, 2, 0] + F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_303, nN_3_303, aj_303_000, aj_303_001, aj_303_002, aj_303_003, aj_303_010, aj_303_011, aj_303_012, aj_303_013, aj_303_020, aj_303_021, aj_303_022, aj_303_023, aj_303_030, aj_303_031, aj_303_032, aj_303_033, aj_303_100, aj_303_101, aj_303_102, aj_303_103, aj_303_110, aj_303_111, aj_303_112, aj_303_113, aj_303_120, aj_303_121, aj_303_122, aj_303_123, aj_303_130, aj_303_131, aj_303_132, aj_303_133, aj_303_200, aj_303_201, aj_303_202, aj_303_203, aj_303_210, aj_303_211, aj_303_212, aj_303_213, aj_303_220, aj_303_221, aj_303_222, aj_303_223, aj_303_230, aj_303_231, aj_303_232, aj_303_233, aj_303_300, aj_303_301, aj_303_302, aj_303_303, aj_303_310, aj_303_311, aj_303_312, aj_303_313, aj_303_320, aj_303_321, aj_303_322, aj_303_323, aj_303_330, aj_303_331, aj_303_332, aj_303_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_310 (m : ℕ) : F (m + 1) 3 ![3, 1, 0] = F m 4 ![0, 2, 1] + F m 4 ![0, 2, 2] + F m 4 ![0, 2, 3] + F m 4 ![0, 3, 1] + F m 4 ![0, 3, 2] + F m 4 ![0, 3, 3] + F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] + F m 4 ![2, 2, 3] + F m 4 ![2, 3, 1] + F m 4 ![2, 3, 2] + F m 4 ![2, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_310, nN_3_310, aj_310_000, aj_310_001, aj_310_002, aj_310_003, aj_310_010, aj_310_011, aj_310_012, aj_310_013, aj_310_020, aj_310_021, aj_310_022, aj_310_023, aj_310_030, aj_310_031, aj_310_032, aj_310_033, aj_310_100, aj_310_101, aj_310_102, aj_310_103, aj_310_110, aj_310_111, aj_310_112, aj_310_113, aj_310_120, aj_310_121, aj_310_122, aj_310_123, aj_310_130, aj_310_131, aj_310_132, aj_310_133, aj_310_200, aj_310_201, aj_310_202, aj_310_203, aj_310_210, aj_310_211, aj_310_212, aj_310_213, aj_310_220, aj_310_221, aj_310_222, aj_310_223, aj_310_230, aj_310_231, aj_310_232, aj_310_233, aj_310_300, aj_310_301, aj_310_302, aj_310_303, aj_310_310, aj_310_311, aj_310_312, aj_310_313, aj_310_320, aj_310_321, aj_310_322, aj_310_323, aj_310_330, aj_310_331, aj_310_332, aj_310_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_311 (m : ℕ) : F (m + 1) 3 ![3, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_3_311]

lemma st_3_312 (m : ℕ) : F (m + 1) 3 ![3, 1, 2] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 3] + F m 4 ![0, 3, 0] + F m 4 ![0, 3, 1] + F m 4 ![0, 3, 3] + F m 4 ![2, 0, 0] + F m 4 ![2, 0, 1] + F m 4 ![2, 0, 3] + F m 4 ![2, 3, 0] + F m 4 ![2, 3, 1] + F m 4 ![2, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_312, nN_3_312, aj_312_000, aj_312_001, aj_312_002, aj_312_003, aj_312_010, aj_312_011, aj_312_012, aj_312_013, aj_312_020, aj_312_021, aj_312_022, aj_312_023, aj_312_030, aj_312_031, aj_312_032, aj_312_033, aj_312_100, aj_312_101, aj_312_102, aj_312_103, aj_312_110, aj_312_111, aj_312_112, aj_312_113, aj_312_120, aj_312_121, aj_312_122, aj_312_123, aj_312_130, aj_312_131, aj_312_132, aj_312_133, aj_312_200, aj_312_201, aj_312_202, aj_312_203, aj_312_210, aj_312_211, aj_312_212, aj_312_213, aj_312_220, aj_312_221, aj_312_222, aj_312_223, aj_312_230, aj_312_231, aj_312_232, aj_312_233, aj_312_300, aj_312_301, aj_312_302, aj_312_303, aj_312_310, aj_312_311, aj_312_312, aj_312_313, aj_312_320, aj_312_321, aj_312_322, aj_312_323, aj_312_330, aj_312_331, aj_312_332, aj_312_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_313 (m : ℕ) : F (m + 1) 3 ![3, 1, 3] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 2] + F m 4 ![0, 2, 0] + F m 4 ![0, 2, 1] + F m 4 ![0, 2, 2] + F m 4 ![2, 0, 0] + F m 4 ![2, 0, 1] + F m 4 ![2, 0, 2] + F m 4 ![2, 2, 0] + F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_313, nN_3_313, aj_313_000, aj_313_001, aj_313_002, aj_313_003, aj_313_010, aj_313_011, aj_313_012, aj_313_013, aj_313_020, aj_313_021, aj_313_022, aj_313_023, aj_313_030, aj_313_031, aj_313_032, aj_313_033, aj_313_100, aj_313_101, aj_313_102, aj_313_103, aj_313_110, aj_313_111, aj_313_112, aj_313_113, aj_313_120, aj_313_121, aj_313_122, aj_313_123, aj_313_130, aj_313_131, aj_313_132, aj_313_133, aj_313_200, aj_313_201, aj_313_202, aj_313_203, aj_313_210, aj_313_211, aj_313_212, aj_313_213, aj_313_220, aj_313_221, aj_313_222, aj_313_223, aj_313_230, aj_313_231, aj_313_232, aj_313_233, aj_313_300, aj_313_301, aj_313_302, aj_313_303, aj_313_310, aj_313_311, aj_313_312, aj_313_313, aj_313_320, aj_313_321, aj_313_322, aj_313_323, aj_313_330, aj_313_331, aj_313_332, aj_313_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_320 (m : ℕ) : F (m + 1) 3 ![3, 2, 0] = F m 4 ![0, 1, 1] + F m 4 ![0, 1, 2] + F m 4 ![0, 1, 3] + F m 4 ![0, 3, 1] + F m 4 ![0, 3, 2] + F m 4 ![0, 3, 3] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![1, 1, 3] + F m 4 ![1, 3, 1] + F m 4 ![1, 3, 2] + F m 4 ![1, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_320, nN_3_320, aj_320_000, aj_320_001, aj_320_002, aj_320_003, aj_320_010, aj_320_011, aj_320_012, aj_320_013, aj_320_020, aj_320_021, aj_320_022, aj_320_023, aj_320_030, aj_320_031, aj_320_032, aj_320_033, aj_320_100, aj_320_101, aj_320_102, aj_320_103, aj_320_110, aj_320_111, aj_320_112, aj_320_113, aj_320_120, aj_320_121, aj_320_122, aj_320_123, aj_320_130, aj_320_131, aj_320_132, aj_320_133, aj_320_200, aj_320_201, aj_320_202, aj_320_203, aj_320_210, aj_320_211, aj_320_212, aj_320_213, aj_320_220, aj_320_221, aj_320_222, aj_320_223, aj_320_230, aj_320_231, aj_320_232, aj_320_233, aj_320_300, aj_320_301, aj_320_302, aj_320_303, aj_320_310, aj_320_311, aj_320_312, aj_320_313, aj_320_320, aj_320_321, aj_320_322, aj_320_323, aj_320_330, aj_320_331, aj_320_332, aj_320_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_3_321 (m : ℕ) : F (m + 1) 3 ![3, 2, 1] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 2] + F m 4 ![0, 0, 3] + F m 4 ![0, 3, 0] + F m 4 ![0, 3, 2] + F m 4 ![0, 3, 3] + F m 4 ![1, 0, 0] + F m 4 ![1, 0, 2] + F m 4 ![1, 0, 3] + F m 4 ![1, 3, 0] + F m 4 ![1, 3, 2] + F m 4 ![1, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_3_321, nN_3_321, aj_321_000, aj_321_001, aj_321_002, aj_321_003, aj_321_010, aj_321_011, aj_321_012, aj_321_013, aj_321_020, aj_321_021, aj_321_022, aj_321_023, aj_321_030, aj_321_031, aj_321_032, aj_321_033, aj_321_100, aj_321_101, aj_321_102, aj_321_103, aj_321_110, aj_321_111, aj_321_112, aj_321_113, aj_321_120, aj_321_121, aj_321_122, aj_321_123, aj_321_130, aj_321_131, aj_321_132, aj_321_133, aj_321_200, aj_321_201, aj_321_202, aj_321_203, aj_321_210, aj_321_211, aj_321_212, aj_321_213, aj_321_220, aj_321_221, aj_321_222, aj_321_223, aj_321_230, aj_321_231, aj_321_232, aj_321_233, aj_321_300, aj_321_301, aj_321_302, aj_321_303, aj_321_310, aj_321_311, aj_321_312, aj_321_313, aj_321_320, aj_321_321, aj_321_322, aj_321_323, aj_321_330, aj_321_331, aj_321_332, aj_321_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_322 (m : ℕ) : F (m + 1) 3 ![3, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_3_322]

lemma st_3_323 (m : ℕ) : F (m + 1) 3 ![3, 2, 3] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 2] + F m 4 ![0, 1, 0] + F m 4 ![0, 1, 1] + F m 4 ![0, 1, 2] + F m 4 ![1, 0, 0] + F m 4 ![1, 0, 1] + F m 4 ![1, 0, 2] + F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] := by
  rw [F_succ, sumL]
  simp only [ok_3_323, nN_3_323, aj_323_000, aj_323_001, aj_323_002, aj_323_003, aj_323_010, aj_323_011, aj_323_012, aj_323_013, aj_323_020, aj_323_021, aj_323_022, aj_323_023, aj_323_030, aj_323_031, aj_323_032, aj_323_033, aj_323_100, aj_323_101, aj_323_102, aj_323_103, aj_323_110, aj_323_111, aj_323_112, aj_323_113, aj_323_120, aj_323_121, aj_323_122, aj_323_123, aj_323_130, aj_323_131, aj_323_132, aj_323_133, aj_323_200, aj_323_201, aj_323_202, aj_323_203, aj_323_210, aj_323_211, aj_323_212, aj_323_213, aj_323_220, aj_323_221, aj_323_222, aj_323_223, aj_323_230, aj_323_231, aj_323_232, aj_323_233, aj_323_300, aj_323_301, aj_323_302, aj_323_303, aj_323_310, aj_323_311, aj_323_312, aj_323_313, aj_323_320, aj_323_321, aj_323_322, aj_323_323, aj_323_330, aj_323_331, aj_323_332, aj_323_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_3_330 (m : ℕ) : F (m + 1) 3 ![3, 3, 0] = 0 := by
  rw [F_succ, if_neg ok_3_330]

lemma st_3_331 (m : ℕ) : F (m + 1) 3 ![3, 3, 1] = 0 := by
  rw [F_succ, if_neg ok_3_331]

lemma st_3_332 (m : ℕ) : F (m + 1) 3 ![3, 3, 2] = 0 := by
  rw [F_succ, if_neg ok_3_332]

lemma st_3_333 (m : ℕ) : F (m + 1) 3 ![3, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_3_333]

lemma st_4_000 (m : ℕ) : F (m + 1) 4 ![0, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_4_000]

lemma st_4_001 (m : ℕ) : F (m + 1) 4 ![0, 0, 1] = 0 := by
  rw [F_succ, if_neg ok_4_001]

lemma st_4_002 (m : ℕ) : F (m + 1) 4 ![0, 0, 2] = 0 := by
  rw [F_succ, if_neg ok_4_002]

lemma st_4_003 (m : ℕ) : F (m + 1) 4 ![0, 0, 3] = 0 := by
  rw [F_succ, if_neg ok_4_003]

lemma st_4_010 (m : ℕ) : F (m + 1) 4 ![0, 1, 0] = F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] + F m 4 ![2, 2, 3] + F m 4 ![2, 3, 1] + F m 4 ![2, 3, 2] + F m 4 ![2, 3, 3] + F m 4 ![3, 2, 1] + F m 4 ![3, 2, 2] + F m 4 ![3, 2, 3] + F m 4 ![3, 3, 1] + F m 4 ![3, 3, 2] + F m 4 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_010, nN_4_010, aj_010_000, aj_010_001, aj_010_002, aj_010_003, aj_010_010, aj_010_011, aj_010_012, aj_010_013, aj_010_020, aj_010_021, aj_010_022, aj_010_023, aj_010_030, aj_010_031, aj_010_032, aj_010_033, aj_010_100, aj_010_101, aj_010_102, aj_010_103, aj_010_110, aj_010_111, aj_010_112, aj_010_113, aj_010_120, aj_010_121, aj_010_122, aj_010_123, aj_010_130, aj_010_131, aj_010_132, aj_010_133, aj_010_200, aj_010_201, aj_010_202, aj_010_203, aj_010_210, aj_010_211, aj_010_212, aj_010_213, aj_010_220, aj_010_221, aj_010_222, aj_010_223, aj_010_230, aj_010_231, aj_010_232, aj_010_233, aj_010_300, aj_010_301, aj_010_302, aj_010_303, aj_010_310, aj_010_311, aj_010_312, aj_010_313, aj_010_320, aj_010_321, aj_010_322, aj_010_323, aj_010_330, aj_010_331, aj_010_332, aj_010_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_011 (m : ℕ) : F (m + 1) 4 ![0, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_4_011]

lemma st_4_012 (m : ℕ) : F (m + 1) 4 ![0, 1, 2] = F m 4 ![2, 0, 0] + F m 4 ![2, 0, 1] + F m 4 ![2, 0, 3] + F m 4 ![2, 3, 0] + F m 4 ![2, 3, 1] + F m 4 ![2, 3, 3] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 1] + F m 4 ![3, 0, 3] + F m 4 ![3, 3, 0] + F m 4 ![3, 3, 1] + F m 4 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_012, nN_4_012, aj_012_000, aj_012_001, aj_012_002, aj_012_003, aj_012_010, aj_012_011, aj_012_012, aj_012_013, aj_012_020, aj_012_021, aj_012_022, aj_012_023, aj_012_030, aj_012_031, aj_012_032, aj_012_033, aj_012_100, aj_012_101, aj_012_102, aj_012_103, aj_012_110, aj_012_111, aj_012_112, aj_012_113, aj_012_120, aj_012_121, aj_012_122, aj_012_123, aj_012_130, aj_012_131, aj_012_132, aj_012_133, aj_012_200, aj_012_201, aj_012_202, aj_012_203, aj_012_210, aj_012_211, aj_012_212, aj_012_213, aj_012_220, aj_012_221, aj_012_222, aj_012_223, aj_012_230, aj_012_231, aj_012_232, aj_012_233, aj_012_300, aj_012_301, aj_012_302, aj_012_303, aj_012_310, aj_012_311, aj_012_312, aj_012_313, aj_012_320, aj_012_321, aj_012_322, aj_012_323, aj_012_330, aj_012_331, aj_012_332, aj_012_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_013 (m : ℕ) : F (m + 1) 4 ![0, 1, 3] = F m 4 ![2, 0, 0] + F m 4 ![2, 0, 1] + F m 4 ![2, 0, 2] + F m 4 ![2, 2, 0] + F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 1] + F m 4 ![3, 0, 2] + F m 4 ![3, 2, 0] + F m 4 ![3, 2, 1] + F m 4 ![3, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_013, nN_4_013, aj_013_000, aj_013_001, aj_013_002, aj_013_003, aj_013_010, aj_013_011, aj_013_012, aj_013_013, aj_013_020, aj_013_021, aj_013_022, aj_013_023, aj_013_030, aj_013_031, aj_013_032, aj_013_033, aj_013_100, aj_013_101, aj_013_102, aj_013_103, aj_013_110, aj_013_111, aj_013_112, aj_013_113, aj_013_120, aj_013_121, aj_013_122, aj_013_123, aj_013_130, aj_013_131, aj_013_132, aj_013_133, aj_013_200, aj_013_201, aj_013_202, aj_013_203, aj_013_210, aj_013_211, aj_013_212, aj_013_213, aj_013_220, aj_013_221, aj_013_222, aj_013_223, aj_013_230, aj_013_231, aj_013_232, aj_013_233, aj_013_300, aj_013_301, aj_013_302, aj_013_303, aj_013_310, aj_013_311, aj_013_312, aj_013_313, aj_013_320, aj_013_321, aj_013_322, aj_013_323, aj_013_330, aj_013_331, aj_013_332, aj_013_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_020 (m : ℕ) : F (m + 1) 4 ![0, 2, 0] = F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![1, 1, 3] + F m 4 ![1, 3, 1] + F m 4 ![1, 3, 2] + F m 4 ![1, 3, 3] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 2] + F m 4 ![3, 1, 3] + F m 4 ![3, 3, 1] + F m 4 ![3, 3, 2] + F m 4 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_020, nN_4_020, aj_020_000, aj_020_001, aj_020_002, aj_020_003, aj_020_010, aj_020_011, aj_020_012, aj_020_013, aj_020_020, aj_020_021, aj_020_022, aj_020_023, aj_020_030, aj_020_031, aj_020_032, aj_020_033, aj_020_100, aj_020_101, aj_020_102, aj_020_103, aj_020_110, aj_020_111, aj_020_112, aj_020_113, aj_020_120, aj_020_121, aj_020_122, aj_020_123, aj_020_130, aj_020_131, aj_020_132, aj_020_133, aj_020_200, aj_020_201, aj_020_202, aj_020_203, aj_020_210, aj_020_211, aj_020_212, aj_020_213, aj_020_220, aj_020_221, aj_020_222, aj_020_223, aj_020_230, aj_020_231, aj_020_232, aj_020_233, aj_020_300, aj_020_301, aj_020_302, aj_020_303, aj_020_310, aj_020_311, aj_020_312, aj_020_313, aj_020_320, aj_020_321, aj_020_322, aj_020_323, aj_020_330, aj_020_331, aj_020_332, aj_020_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_021 (m : ℕ) : F (m + 1) 4 ![0, 2, 1] = F m 4 ![1, 0, 0] + F m 4 ![1, 0, 2] + F m 4 ![1, 0, 3] + F m 4 ![1, 3, 0] + F m 4 ![1, 3, 2] + F m 4 ![1, 3, 3] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 2] + F m 4 ![3, 0, 3] + F m 4 ![3, 3, 0] + F m 4 ![3, 3, 2] + F m 4 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_021, nN_4_021, aj_021_000, aj_021_001, aj_021_002, aj_021_003, aj_021_010, aj_021_011, aj_021_012, aj_021_013, aj_021_020, aj_021_021, aj_021_022, aj_021_023, aj_021_030, aj_021_031, aj_021_032, aj_021_033, aj_021_100, aj_021_101, aj_021_102, aj_021_103, aj_021_110, aj_021_111, aj_021_112, aj_021_113, aj_021_120, aj_021_121, aj_021_122, aj_021_123, aj_021_130, aj_021_131, aj_021_132, aj_021_133, aj_021_200, aj_021_201, aj_021_202, aj_021_203, aj_021_210, aj_021_211, aj_021_212, aj_021_213, aj_021_220, aj_021_221, aj_021_222, aj_021_223, aj_021_230, aj_021_231, aj_021_232, aj_021_233, aj_021_300, aj_021_301, aj_021_302, aj_021_303, aj_021_310, aj_021_311, aj_021_312, aj_021_313, aj_021_320, aj_021_321, aj_021_322, aj_021_323, aj_021_330, aj_021_331, aj_021_332, aj_021_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_022 (m : ℕ) : F (m + 1) 4 ![0, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_4_022]

lemma st_4_023 (m : ℕ) : F (m + 1) 4 ![0, 2, 3] = F m 4 ![1, 0, 0] + F m 4 ![1, 0, 1] + F m 4 ![1, 0, 2] + F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 1] + F m 4 ![3, 0, 2] + F m 4 ![3, 1, 0] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_023, nN_4_023, aj_023_000, aj_023_001, aj_023_002, aj_023_003, aj_023_010, aj_023_011, aj_023_012, aj_023_013, aj_023_020, aj_023_021, aj_023_022, aj_023_023, aj_023_030, aj_023_031, aj_023_032, aj_023_033, aj_023_100, aj_023_101, aj_023_102, aj_023_103, aj_023_110, aj_023_111, aj_023_112, aj_023_113, aj_023_120, aj_023_121, aj_023_122, aj_023_123, aj_023_130, aj_023_131, aj_023_132, aj_023_133, aj_023_200, aj_023_201, aj_023_202, aj_023_203, aj_023_210, aj_023_211, aj_023_212, aj_023_213, aj_023_220, aj_023_221, aj_023_222, aj_023_223, aj_023_230, aj_023_231, aj_023_232, aj_023_233, aj_023_300, aj_023_301, aj_023_302, aj_023_303, aj_023_310, aj_023_311, aj_023_312, aj_023_313, aj_023_320, aj_023_321, aj_023_322, aj_023_323, aj_023_330, aj_023_331, aj_023_332, aj_023_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_030 (m : ℕ) : F (m + 1) 4 ![0, 3, 0] = F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![1, 1, 3] + F m 4 ![1, 2, 1] + F m 4 ![1, 2, 2] + F m 4 ![1, 2, 3] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 2] + F m 4 ![2, 1, 3] + F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] + F m 4 ![2, 2, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_030, nN_4_030, aj_030_000, aj_030_001, aj_030_002, aj_030_003, aj_030_010, aj_030_011, aj_030_012, aj_030_013, aj_030_020, aj_030_021, aj_030_022, aj_030_023, aj_030_030, aj_030_031, aj_030_032, aj_030_033, aj_030_100, aj_030_101, aj_030_102, aj_030_103, aj_030_110, aj_030_111, aj_030_112, aj_030_113, aj_030_120, aj_030_121, aj_030_122, aj_030_123, aj_030_130, aj_030_131, aj_030_132, aj_030_133, aj_030_200, aj_030_201, aj_030_202, aj_030_203, aj_030_210, aj_030_211, aj_030_212, aj_030_213, aj_030_220, aj_030_221, aj_030_222, aj_030_223, aj_030_230, aj_030_231, aj_030_232, aj_030_233, aj_030_300, aj_030_301, aj_030_302, aj_030_303, aj_030_310, aj_030_311, aj_030_312, aj_030_313, aj_030_320, aj_030_321, aj_030_322, aj_030_323, aj_030_330, aj_030_331, aj_030_332, aj_030_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_031 (m : ℕ) : F (m + 1) 4 ![0, 3, 1] = F m 4 ![1, 0, 0] + F m 4 ![1, 0, 2] + F m 4 ![1, 0, 3] + F m 4 ![1, 2, 0] + F m 4 ![1, 2, 2] + F m 4 ![1, 2, 3] + F m 4 ![2, 0, 0] + F m 4 ![2, 0, 2] + F m 4 ![2, 0, 3] + F m 4 ![2, 2, 0] + F m 4 ![2, 2, 2] + F m 4 ![2, 2, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_031, nN_4_031, aj_031_000, aj_031_001, aj_031_002, aj_031_003, aj_031_010, aj_031_011, aj_031_012, aj_031_013, aj_031_020, aj_031_021, aj_031_022, aj_031_023, aj_031_030, aj_031_031, aj_031_032, aj_031_033, aj_031_100, aj_031_101, aj_031_102, aj_031_103, aj_031_110, aj_031_111, aj_031_112, aj_031_113, aj_031_120, aj_031_121, aj_031_122, aj_031_123, aj_031_130, aj_031_131, aj_031_132, aj_031_133, aj_031_200, aj_031_201, aj_031_202, aj_031_203, aj_031_210, aj_031_211, aj_031_212, aj_031_213, aj_031_220, aj_031_221, aj_031_222, aj_031_223, aj_031_230, aj_031_231, aj_031_232, aj_031_233, aj_031_300, aj_031_301, aj_031_302, aj_031_303, aj_031_310, aj_031_311, aj_031_312, aj_031_313, aj_031_320, aj_031_321, aj_031_322, aj_031_323, aj_031_330, aj_031_331, aj_031_332, aj_031_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_032 (m : ℕ) : F (m + 1) 4 ![0, 3, 2] = F m 4 ![1, 0, 0] + F m 4 ![1, 0, 1] + F m 4 ![1, 0, 3] + F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 3] + F m 4 ![2, 0, 0] + F m 4 ![2, 0, 1] + F m 4 ![2, 0, 3] + F m 4 ![2, 1, 0] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_032, nN_4_032, aj_032_000, aj_032_001, aj_032_002, aj_032_003, aj_032_010, aj_032_011, aj_032_012, aj_032_013, aj_032_020, aj_032_021, aj_032_022, aj_032_023, aj_032_030, aj_032_031, aj_032_032, aj_032_033, aj_032_100, aj_032_101, aj_032_102, aj_032_103, aj_032_110, aj_032_111, aj_032_112, aj_032_113, aj_032_120, aj_032_121, aj_032_122, aj_032_123, aj_032_130, aj_032_131, aj_032_132, aj_032_133, aj_032_200, aj_032_201, aj_032_202, aj_032_203, aj_032_210, aj_032_211, aj_032_212, aj_032_213, aj_032_220, aj_032_221, aj_032_222, aj_032_223, aj_032_230, aj_032_231, aj_032_232, aj_032_233, aj_032_300, aj_032_301, aj_032_302, aj_032_303, aj_032_310, aj_032_311, aj_032_312, aj_032_313, aj_032_320, aj_032_321, aj_032_322, aj_032_323, aj_032_330, aj_032_331, aj_032_332, aj_032_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_033 (m : ℕ) : F (m + 1) 4 ![0, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_4_033]

lemma st_4_100 (m : ℕ) : F (m + 1) 4 ![1, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_4_100]

lemma st_4_101 (m : ℕ) : F (m + 1) 4 ![1, 0, 1] = F m 4 ![2, 2, 0] + F m 4 ![2, 2, 2] + F m 4 ![2, 2, 3] + F m 4 ![2, 3, 0] + F m 4 ![2, 3, 2] + F m 4 ![2, 3, 3] + F m 4 ![3, 2, 0] + F m 4 ![3, 2, 2] + F m 4 ![3, 2, 3] + F m 4 ![3, 3, 0] + F m 4 ![3, 3, 2] + F m 4 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_101, nN_4_101, aj_101_000, aj_101_001, aj_101_002, aj_101_003, aj_101_010, aj_101_011, aj_101_012, aj_101_013, aj_101_020, aj_101_021, aj_101_022, aj_101_023, aj_101_030, aj_101_031, aj_101_032, aj_101_033, aj_101_100, aj_101_101, aj_101_102, aj_101_103, aj_101_110, aj_101_111, aj_101_112, aj_101_113, aj_101_120, aj_101_121, aj_101_122, aj_101_123, aj_101_130, aj_101_131, aj_101_132, aj_101_133, aj_101_200, aj_101_201, aj_101_202, aj_101_203, aj_101_210, aj_101_211, aj_101_212, aj_101_213, aj_101_220, aj_101_221, aj_101_222, aj_101_223, aj_101_230, aj_101_231, aj_101_232, aj_101_233, aj_101_300, aj_101_301, aj_101_302, aj_101_303, aj_101_310, aj_101_311, aj_101_312, aj_101_313, aj_101_320, aj_101_321, aj_101_322, aj_101_323, aj_101_330, aj_101_331, aj_101_332, aj_101_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_102 (m : ℕ) : F (m + 1) 4 ![1, 0, 2] = F m 4 ![2, 1, 0] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 3] + F m 4 ![2, 3, 0] + F m 4 ![2, 3, 1] + F m 4 ![2, 3, 3] + F m 4 ![3, 1, 0] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 3] + F m 4 ![3, 3, 0] + F m 4 ![3, 3, 1] + F m 4 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_102, nN_4_102, aj_102_000, aj_102_001, aj_102_002, aj_102_003, aj_102_010, aj_102_011, aj_102_012, aj_102_013, aj_102_020, aj_102_021, aj_102_022, aj_102_023, aj_102_030, aj_102_031, aj_102_032, aj_102_033, aj_102_100, aj_102_101, aj_102_102, aj_102_103, aj_102_110, aj_102_111, aj_102_112, aj_102_113, aj_102_120, aj_102_121, aj_102_122, aj_102_123, aj_102_130, aj_102_131, aj_102_132, aj_102_133, aj_102_200, aj_102_201, aj_102_202, aj_102_203, aj_102_210, aj_102_211, aj_102_212, aj_102_213, aj_102_220, aj_102_221, aj_102_222, aj_102_223, aj_102_230, aj_102_231, aj_102_232, aj_102_233, aj_102_300, aj_102_301, aj_102_302, aj_102_303, aj_102_310, aj_102_311, aj_102_312, aj_102_313, aj_102_320, aj_102_321, aj_102_322, aj_102_323, aj_102_330, aj_102_331, aj_102_332, aj_102_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_103 (m : ℕ) : F (m + 1) 4 ![1, 0, 3] = F m 4 ![2, 1, 0] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 2] + F m 4 ![2, 2, 0] + F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] + F m 4 ![3, 1, 0] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 2] + F m 4 ![3, 2, 0] + F m 4 ![3, 2, 1] + F m 4 ![3, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_103, nN_4_103, aj_103_000, aj_103_001, aj_103_002, aj_103_003, aj_103_010, aj_103_011, aj_103_012, aj_103_013, aj_103_020, aj_103_021, aj_103_022, aj_103_023, aj_103_030, aj_103_031, aj_103_032, aj_103_033, aj_103_100, aj_103_101, aj_103_102, aj_103_103, aj_103_110, aj_103_111, aj_103_112, aj_103_113, aj_103_120, aj_103_121, aj_103_122, aj_103_123, aj_103_130, aj_103_131, aj_103_132, aj_103_133, aj_103_200, aj_103_201, aj_103_202, aj_103_203, aj_103_210, aj_103_211, aj_103_212, aj_103_213, aj_103_220, aj_103_221, aj_103_222, aj_103_223, aj_103_230, aj_103_231, aj_103_232, aj_103_233, aj_103_300, aj_103_301, aj_103_302, aj_103_303, aj_103_310, aj_103_311, aj_103_312, aj_103_313, aj_103_320, aj_103_321, aj_103_322, aj_103_323, aj_103_330, aj_103_331, aj_103_332, aj_103_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_110 (m : ℕ) : F (m + 1) 4 ![1, 1, 0] = 0 := by
  rw [F_succ, if_neg ok_4_110]

lemma st_4_111 (m : ℕ) : F (m + 1) 4 ![1, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_4_111]

lemma st_4_112 (m : ℕ) : F (m + 1) 4 ![1, 1, 2] = 0 := by
  rw [F_succ, if_neg ok_4_112]

lemma st_4_113 (m : ℕ) : F (m + 1) 4 ![1, 1, 3] = 0 := by
  rw [F_succ, if_neg ok_4_113]

lemma st_4_120 (m : ℕ) : F (m + 1) 4 ![1, 2, 0] = F m 4 ![0, 1, 1] + F m 4 ![0, 1, 2] + F m 4 ![0, 1, 3] + F m 4 ![0, 3, 1] + F m 4 ![0, 3, 2] + F m 4 ![0, 3, 3] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 2] + F m 4 ![3, 1, 3] + F m 4 ![3, 3, 1] + F m 4 ![3, 3, 2] + F m 4 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_120, nN_4_120, aj_120_000, aj_120_001, aj_120_002, aj_120_003, aj_120_010, aj_120_011, aj_120_012, aj_120_013, aj_120_020, aj_120_021, aj_120_022, aj_120_023, aj_120_030, aj_120_031, aj_120_032, aj_120_033, aj_120_100, aj_120_101, aj_120_102, aj_120_103, aj_120_110, aj_120_111, aj_120_112, aj_120_113, aj_120_120, aj_120_121, aj_120_122, aj_120_123, aj_120_130, aj_120_131, aj_120_132, aj_120_133, aj_120_200, aj_120_201, aj_120_202, aj_120_203, aj_120_210, aj_120_211, aj_120_212, aj_120_213, aj_120_220, aj_120_221, aj_120_222, aj_120_223, aj_120_230, aj_120_231, aj_120_232, aj_120_233, aj_120_300, aj_120_301, aj_120_302, aj_120_303, aj_120_310, aj_120_311, aj_120_312, aj_120_313, aj_120_320, aj_120_321, aj_120_322, aj_120_323, aj_120_330, aj_120_331, aj_120_332, aj_120_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_121 (m : ℕ) : F (m + 1) 4 ![1, 2, 1] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 2] + F m 4 ![0, 0, 3] + F m 4 ![0, 3, 0] + F m 4 ![0, 3, 2] + F m 4 ![0, 3, 3] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 2] + F m 4 ![3, 0, 3] + F m 4 ![3, 3, 0] + F m 4 ![3, 3, 2] + F m 4 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_121, nN_4_121, aj_121_000, aj_121_001, aj_121_002, aj_121_003, aj_121_010, aj_121_011, aj_121_012, aj_121_013, aj_121_020, aj_121_021, aj_121_022, aj_121_023, aj_121_030, aj_121_031, aj_121_032, aj_121_033, aj_121_100, aj_121_101, aj_121_102, aj_121_103, aj_121_110, aj_121_111, aj_121_112, aj_121_113, aj_121_120, aj_121_121, aj_121_122, aj_121_123, aj_121_130, aj_121_131, aj_121_132, aj_121_133, aj_121_200, aj_121_201, aj_121_202, aj_121_203, aj_121_210, aj_121_211, aj_121_212, aj_121_213, aj_121_220, aj_121_221, aj_121_222, aj_121_223, aj_121_230, aj_121_231, aj_121_232, aj_121_233, aj_121_300, aj_121_301, aj_121_302, aj_121_303, aj_121_310, aj_121_311, aj_121_312, aj_121_313, aj_121_320, aj_121_321, aj_121_322, aj_121_323, aj_121_330, aj_121_331, aj_121_332, aj_121_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_122 (m : ℕ) : F (m + 1) 4 ![1, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_4_122]

lemma st_4_123 (m : ℕ) : F (m + 1) 4 ![1, 2, 3] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 2] + F m 4 ![0, 1, 0] + F m 4 ![0, 1, 1] + F m 4 ![0, 1, 2] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 1] + F m 4 ![3, 0, 2] + F m 4 ![3, 1, 0] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_123, nN_4_123, aj_123_000, aj_123_001, aj_123_002, aj_123_003, aj_123_010, aj_123_011, aj_123_012, aj_123_013, aj_123_020, aj_123_021, aj_123_022, aj_123_023, aj_123_030, aj_123_031, aj_123_032, aj_123_033, aj_123_100, aj_123_101, aj_123_102, aj_123_103, aj_123_110, aj_123_111, aj_123_112, aj_123_113, aj_123_120, aj_123_121, aj_123_122, aj_123_123, aj_123_130, aj_123_131, aj_123_132, aj_123_133, aj_123_200, aj_123_201, aj_123_202, aj_123_203, aj_123_210, aj_123_211, aj_123_212, aj_123_213, aj_123_220, aj_123_221, aj_123_222, aj_123_223, aj_123_230, aj_123_231, aj_123_232, aj_123_233, aj_123_300, aj_123_301, aj_123_302, aj_123_303, aj_123_310, aj_123_311, aj_123_312, aj_123_313, aj_123_320, aj_123_321, aj_123_322, aj_123_323, aj_123_330, aj_123_331, aj_123_332, aj_123_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_130 (m : ℕ) : F (m + 1) 4 ![1, 3, 0] = F m 4 ![0, 1, 1] + F m 4 ![0, 1, 2] + F m 4 ![0, 1, 3] + F m 4 ![0, 2, 1] + F m 4 ![0, 2, 2] + F m 4 ![0, 2, 3] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 2] + F m 4 ![2, 1, 3] + F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] + F m 4 ![2, 2, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_130, nN_4_130, aj_130_000, aj_130_001, aj_130_002, aj_130_003, aj_130_010, aj_130_011, aj_130_012, aj_130_013, aj_130_020, aj_130_021, aj_130_022, aj_130_023, aj_130_030, aj_130_031, aj_130_032, aj_130_033, aj_130_100, aj_130_101, aj_130_102, aj_130_103, aj_130_110, aj_130_111, aj_130_112, aj_130_113, aj_130_120, aj_130_121, aj_130_122, aj_130_123, aj_130_130, aj_130_131, aj_130_132, aj_130_133, aj_130_200, aj_130_201, aj_130_202, aj_130_203, aj_130_210, aj_130_211, aj_130_212, aj_130_213, aj_130_220, aj_130_221, aj_130_222, aj_130_223, aj_130_230, aj_130_231, aj_130_232, aj_130_233, aj_130_300, aj_130_301, aj_130_302, aj_130_303, aj_130_310, aj_130_311, aj_130_312, aj_130_313, aj_130_320, aj_130_321, aj_130_322, aj_130_323, aj_130_330, aj_130_331, aj_130_332, aj_130_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_131 (m : ℕ) : F (m + 1) 4 ![1, 3, 1] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 2] + F m 4 ![0, 0, 3] + F m 4 ![0, 2, 0] + F m 4 ![0, 2, 2] + F m 4 ![0, 2, 3] + F m 4 ![2, 0, 0] + F m 4 ![2, 0, 2] + F m 4 ![2, 0, 3] + F m 4 ![2, 2, 0] + F m 4 ![2, 2, 2] + F m 4 ![2, 2, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_131, nN_4_131, aj_131_000, aj_131_001, aj_131_002, aj_131_003, aj_131_010, aj_131_011, aj_131_012, aj_131_013, aj_131_020, aj_131_021, aj_131_022, aj_131_023, aj_131_030, aj_131_031, aj_131_032, aj_131_033, aj_131_100, aj_131_101, aj_131_102, aj_131_103, aj_131_110, aj_131_111, aj_131_112, aj_131_113, aj_131_120, aj_131_121, aj_131_122, aj_131_123, aj_131_130, aj_131_131, aj_131_132, aj_131_133, aj_131_200, aj_131_201, aj_131_202, aj_131_203, aj_131_210, aj_131_211, aj_131_212, aj_131_213, aj_131_220, aj_131_221, aj_131_222, aj_131_223, aj_131_230, aj_131_231, aj_131_232, aj_131_233, aj_131_300, aj_131_301, aj_131_302, aj_131_303, aj_131_310, aj_131_311, aj_131_312, aj_131_313, aj_131_320, aj_131_321, aj_131_322, aj_131_323, aj_131_330, aj_131_331, aj_131_332, aj_131_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_132 (m : ℕ) : F (m + 1) 4 ![1, 3, 2] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 3] + F m 4 ![0, 1, 0] + F m 4 ![0, 1, 1] + F m 4 ![0, 1, 3] + F m 4 ![2, 0, 0] + F m 4 ![2, 0, 1] + F m 4 ![2, 0, 3] + F m 4 ![2, 1, 0] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_132, nN_4_132, aj_132_000, aj_132_001, aj_132_002, aj_132_003, aj_132_010, aj_132_011, aj_132_012, aj_132_013, aj_132_020, aj_132_021, aj_132_022, aj_132_023, aj_132_030, aj_132_031, aj_132_032, aj_132_033, aj_132_100, aj_132_101, aj_132_102, aj_132_103, aj_132_110, aj_132_111, aj_132_112, aj_132_113, aj_132_120, aj_132_121, aj_132_122, aj_132_123, aj_132_130, aj_132_131, aj_132_132, aj_132_133, aj_132_200, aj_132_201, aj_132_202, aj_132_203, aj_132_210, aj_132_211, aj_132_212, aj_132_213, aj_132_220, aj_132_221, aj_132_222, aj_132_223, aj_132_230, aj_132_231, aj_132_232, aj_132_233, aj_132_300, aj_132_301, aj_132_302, aj_132_303, aj_132_310, aj_132_311, aj_132_312, aj_132_313, aj_132_320, aj_132_321, aj_132_322, aj_132_323, aj_132_330, aj_132_331, aj_132_332, aj_132_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_133 (m : ℕ) : F (m + 1) 4 ![1, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_4_133]

lemma st_4_200 (m : ℕ) : F (m + 1) 4 ![2, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_4_200]

lemma st_4_201 (m : ℕ) : F (m + 1) 4 ![2, 0, 1] = F m 4 ![1, 2, 0] + F m 4 ![1, 2, 2] + F m 4 ![1, 2, 3] + F m 4 ![1, 3, 0] + F m 4 ![1, 3, 2] + F m 4 ![1, 3, 3] + F m 4 ![3, 2, 0] + F m 4 ![3, 2, 2] + F m 4 ![3, 2, 3] + F m 4 ![3, 3, 0] + F m 4 ![3, 3, 2] + F m 4 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_201, nN_4_201, aj_201_000, aj_201_001, aj_201_002, aj_201_003, aj_201_010, aj_201_011, aj_201_012, aj_201_013, aj_201_020, aj_201_021, aj_201_022, aj_201_023, aj_201_030, aj_201_031, aj_201_032, aj_201_033, aj_201_100, aj_201_101, aj_201_102, aj_201_103, aj_201_110, aj_201_111, aj_201_112, aj_201_113, aj_201_120, aj_201_121, aj_201_122, aj_201_123, aj_201_130, aj_201_131, aj_201_132, aj_201_133, aj_201_200, aj_201_201, aj_201_202, aj_201_203, aj_201_210, aj_201_211, aj_201_212, aj_201_213, aj_201_220, aj_201_221, aj_201_222, aj_201_223, aj_201_230, aj_201_231, aj_201_232, aj_201_233, aj_201_300, aj_201_301, aj_201_302, aj_201_303, aj_201_310, aj_201_311, aj_201_312, aj_201_313, aj_201_320, aj_201_321, aj_201_322, aj_201_323, aj_201_330, aj_201_331, aj_201_332, aj_201_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_202 (m : ℕ) : F (m + 1) 4 ![2, 0, 2] = F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 3] + F m 4 ![1, 3, 0] + F m 4 ![1, 3, 1] + F m 4 ![1, 3, 3] + F m 4 ![3, 1, 0] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 3] + F m 4 ![3, 3, 0] + F m 4 ![3, 3, 1] + F m 4 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_202, nN_4_202, aj_202_000, aj_202_001, aj_202_002, aj_202_003, aj_202_010, aj_202_011, aj_202_012, aj_202_013, aj_202_020, aj_202_021, aj_202_022, aj_202_023, aj_202_030, aj_202_031, aj_202_032, aj_202_033, aj_202_100, aj_202_101, aj_202_102, aj_202_103, aj_202_110, aj_202_111, aj_202_112, aj_202_113, aj_202_120, aj_202_121, aj_202_122, aj_202_123, aj_202_130, aj_202_131, aj_202_132, aj_202_133, aj_202_200, aj_202_201, aj_202_202, aj_202_203, aj_202_210, aj_202_211, aj_202_212, aj_202_213, aj_202_220, aj_202_221, aj_202_222, aj_202_223, aj_202_230, aj_202_231, aj_202_232, aj_202_233, aj_202_300, aj_202_301, aj_202_302, aj_202_303, aj_202_310, aj_202_311, aj_202_312, aj_202_313, aj_202_320, aj_202_321, aj_202_322, aj_202_323, aj_202_330, aj_202_331, aj_202_332, aj_202_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_203 (m : ℕ) : F (m + 1) 4 ![2, 0, 3] = F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![1, 2, 0] + F m 4 ![1, 2, 1] + F m 4 ![1, 2, 2] + F m 4 ![3, 1, 0] + F m 4 ![3, 1, 1] + F m 4 ![3, 1, 2] + F m 4 ![3, 2, 0] + F m 4 ![3, 2, 1] + F m 4 ![3, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_203, nN_4_203, aj_203_000, aj_203_001, aj_203_002, aj_203_003, aj_203_010, aj_203_011, aj_203_012, aj_203_013, aj_203_020, aj_203_021, aj_203_022, aj_203_023, aj_203_030, aj_203_031, aj_203_032, aj_203_033, aj_203_100, aj_203_101, aj_203_102, aj_203_103, aj_203_110, aj_203_111, aj_203_112, aj_203_113, aj_203_120, aj_203_121, aj_203_122, aj_203_123, aj_203_130, aj_203_131, aj_203_132, aj_203_133, aj_203_200, aj_203_201, aj_203_202, aj_203_203, aj_203_210, aj_203_211, aj_203_212, aj_203_213, aj_203_220, aj_203_221, aj_203_222, aj_203_223, aj_203_230, aj_203_231, aj_203_232, aj_203_233, aj_203_300, aj_203_301, aj_203_302, aj_203_303, aj_203_310, aj_203_311, aj_203_312, aj_203_313, aj_203_320, aj_203_321, aj_203_322, aj_203_323, aj_203_330, aj_203_331, aj_203_332, aj_203_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_210 (m : ℕ) : F (m + 1) 4 ![2, 1, 0] = F m 4 ![0, 2, 1] + F m 4 ![0, 2, 2] + F m 4 ![0, 2, 3] + F m 4 ![0, 3, 1] + F m 4 ![0, 3, 2] + F m 4 ![0, 3, 3] + F m 4 ![3, 2, 1] + F m 4 ![3, 2, 2] + F m 4 ![3, 2, 3] + F m 4 ![3, 3, 1] + F m 4 ![3, 3, 2] + F m 4 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_210, nN_4_210, aj_210_000, aj_210_001, aj_210_002, aj_210_003, aj_210_010, aj_210_011, aj_210_012, aj_210_013, aj_210_020, aj_210_021, aj_210_022, aj_210_023, aj_210_030, aj_210_031, aj_210_032, aj_210_033, aj_210_100, aj_210_101, aj_210_102, aj_210_103, aj_210_110, aj_210_111, aj_210_112, aj_210_113, aj_210_120, aj_210_121, aj_210_122, aj_210_123, aj_210_130, aj_210_131, aj_210_132, aj_210_133, aj_210_200, aj_210_201, aj_210_202, aj_210_203, aj_210_210, aj_210_211, aj_210_212, aj_210_213, aj_210_220, aj_210_221, aj_210_222, aj_210_223, aj_210_230, aj_210_231, aj_210_232, aj_210_233, aj_210_300, aj_210_301, aj_210_302, aj_210_303, aj_210_310, aj_210_311, aj_210_312, aj_210_313, aj_210_320, aj_210_321, aj_210_322, aj_210_323, aj_210_330, aj_210_331, aj_210_332, aj_210_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_211 (m : ℕ) : F (m + 1) 4 ![2, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_4_211]

lemma st_4_212 (m : ℕ) : F (m + 1) 4 ![2, 1, 2] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 3] + F m 4 ![0, 3, 0] + F m 4 ![0, 3, 1] + F m 4 ![0, 3, 3] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 1] + F m 4 ![3, 0, 3] + F m 4 ![3, 3, 0] + F m 4 ![3, 3, 1] + F m 4 ![3, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_212, nN_4_212, aj_212_000, aj_212_001, aj_212_002, aj_212_003, aj_212_010, aj_212_011, aj_212_012, aj_212_013, aj_212_020, aj_212_021, aj_212_022, aj_212_023, aj_212_030, aj_212_031, aj_212_032, aj_212_033, aj_212_100, aj_212_101, aj_212_102, aj_212_103, aj_212_110, aj_212_111, aj_212_112, aj_212_113, aj_212_120, aj_212_121, aj_212_122, aj_212_123, aj_212_130, aj_212_131, aj_212_132, aj_212_133, aj_212_200, aj_212_201, aj_212_202, aj_212_203, aj_212_210, aj_212_211, aj_212_212, aj_212_213, aj_212_220, aj_212_221, aj_212_222, aj_212_223, aj_212_230, aj_212_231, aj_212_232, aj_212_233, aj_212_300, aj_212_301, aj_212_302, aj_212_303, aj_212_310, aj_212_311, aj_212_312, aj_212_313, aj_212_320, aj_212_321, aj_212_322, aj_212_323, aj_212_330, aj_212_331, aj_212_332, aj_212_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_213 (m : ℕ) : F (m + 1) 4 ![2, 1, 3] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 2] + F m 4 ![0, 2, 0] + F m 4 ![0, 2, 1] + F m 4 ![0, 2, 2] + F m 4 ![3, 0, 0] + F m 4 ![3, 0, 1] + F m 4 ![3, 0, 2] + F m 4 ![3, 2, 0] + F m 4 ![3, 2, 1] + F m 4 ![3, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_213, nN_4_213, aj_213_000, aj_213_001, aj_213_002, aj_213_003, aj_213_010, aj_213_011, aj_213_012, aj_213_013, aj_213_020, aj_213_021, aj_213_022, aj_213_023, aj_213_030, aj_213_031, aj_213_032, aj_213_033, aj_213_100, aj_213_101, aj_213_102, aj_213_103, aj_213_110, aj_213_111, aj_213_112, aj_213_113, aj_213_120, aj_213_121, aj_213_122, aj_213_123, aj_213_130, aj_213_131, aj_213_132, aj_213_133, aj_213_200, aj_213_201, aj_213_202, aj_213_203, aj_213_210, aj_213_211, aj_213_212, aj_213_213, aj_213_220, aj_213_221, aj_213_222, aj_213_223, aj_213_230, aj_213_231, aj_213_232, aj_213_233, aj_213_300, aj_213_301, aj_213_302, aj_213_303, aj_213_310, aj_213_311, aj_213_312, aj_213_313, aj_213_320, aj_213_321, aj_213_322, aj_213_323, aj_213_330, aj_213_331, aj_213_332, aj_213_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_220 (m : ℕ) : F (m + 1) 4 ![2, 2, 0] = 0 := by
  rw [F_succ, if_neg ok_4_220]

lemma st_4_221 (m : ℕ) : F (m + 1) 4 ![2, 2, 1] = 0 := by
  rw [F_succ, if_neg ok_4_221]

lemma st_4_222 (m : ℕ) : F (m + 1) 4 ![2, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_4_222]

lemma st_4_223 (m : ℕ) : F (m + 1) 4 ![2, 2, 3] = 0 := by
  rw [F_succ, if_neg ok_4_223]

lemma st_4_230 (m : ℕ) : F (m + 1) 4 ![2, 3, 0] = F m 4 ![0, 1, 1] + F m 4 ![0, 1, 2] + F m 4 ![0, 1, 3] + F m 4 ![0, 2, 1] + F m 4 ![0, 2, 2] + F m 4 ![0, 2, 3] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![1, 1, 3] + F m 4 ![1, 2, 1] + F m 4 ![1, 2, 2] + F m 4 ![1, 2, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_230, nN_4_230, aj_230_000, aj_230_001, aj_230_002, aj_230_003, aj_230_010, aj_230_011, aj_230_012, aj_230_013, aj_230_020, aj_230_021, aj_230_022, aj_230_023, aj_230_030, aj_230_031, aj_230_032, aj_230_033, aj_230_100, aj_230_101, aj_230_102, aj_230_103, aj_230_110, aj_230_111, aj_230_112, aj_230_113, aj_230_120, aj_230_121, aj_230_122, aj_230_123, aj_230_130, aj_230_131, aj_230_132, aj_230_133, aj_230_200, aj_230_201, aj_230_202, aj_230_203, aj_230_210, aj_230_211, aj_230_212, aj_230_213, aj_230_220, aj_230_221, aj_230_222, aj_230_223, aj_230_230, aj_230_231, aj_230_232, aj_230_233, aj_230_300, aj_230_301, aj_230_302, aj_230_303, aj_230_310, aj_230_311, aj_230_312, aj_230_313, aj_230_320, aj_230_321, aj_230_322, aj_230_323, aj_230_330, aj_230_331, aj_230_332, aj_230_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_231 (m : ℕ) : F (m + 1) 4 ![2, 3, 1] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 2] + F m 4 ![0, 0, 3] + F m 4 ![0, 2, 0] + F m 4 ![0, 2, 2] + F m 4 ![0, 2, 3] + F m 4 ![1, 0, 0] + F m 4 ![1, 0, 2] + F m 4 ![1, 0, 3] + F m 4 ![1, 2, 0] + F m 4 ![1, 2, 2] + F m 4 ![1, 2, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_231, nN_4_231, aj_231_000, aj_231_001, aj_231_002, aj_231_003, aj_231_010, aj_231_011, aj_231_012, aj_231_013, aj_231_020, aj_231_021, aj_231_022, aj_231_023, aj_231_030, aj_231_031, aj_231_032, aj_231_033, aj_231_100, aj_231_101, aj_231_102, aj_231_103, aj_231_110, aj_231_111, aj_231_112, aj_231_113, aj_231_120, aj_231_121, aj_231_122, aj_231_123, aj_231_130, aj_231_131, aj_231_132, aj_231_133, aj_231_200, aj_231_201, aj_231_202, aj_231_203, aj_231_210, aj_231_211, aj_231_212, aj_231_213, aj_231_220, aj_231_221, aj_231_222, aj_231_223, aj_231_230, aj_231_231, aj_231_232, aj_231_233, aj_231_300, aj_231_301, aj_231_302, aj_231_303, aj_231_310, aj_231_311, aj_231_312, aj_231_313, aj_231_320, aj_231_321, aj_231_322, aj_231_323, aj_231_330, aj_231_331, aj_231_332, aj_231_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_232 (m : ℕ) : F (m + 1) 4 ![2, 3, 2] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 3] + F m 4 ![0, 1, 0] + F m 4 ![0, 1, 1] + F m 4 ![0, 1, 3] + F m 4 ![1, 0, 0] + F m 4 ![1, 0, 1] + F m 4 ![1, 0, 3] + F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_232, nN_4_232, aj_232_000, aj_232_001, aj_232_002, aj_232_003, aj_232_010, aj_232_011, aj_232_012, aj_232_013, aj_232_020, aj_232_021, aj_232_022, aj_232_023, aj_232_030, aj_232_031, aj_232_032, aj_232_033, aj_232_100, aj_232_101, aj_232_102, aj_232_103, aj_232_110, aj_232_111, aj_232_112, aj_232_113, aj_232_120, aj_232_121, aj_232_122, aj_232_123, aj_232_130, aj_232_131, aj_232_132, aj_232_133, aj_232_200, aj_232_201, aj_232_202, aj_232_203, aj_232_210, aj_232_211, aj_232_212, aj_232_213, aj_232_220, aj_232_221, aj_232_222, aj_232_223, aj_232_230, aj_232_231, aj_232_232, aj_232_233, aj_232_300, aj_232_301, aj_232_302, aj_232_303, aj_232_310, aj_232_311, aj_232_312, aj_232_313, aj_232_320, aj_232_321, aj_232_322, aj_232_323, aj_232_330, aj_232_331, aj_232_332, aj_232_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_233 (m : ℕ) : F (m + 1) 4 ![2, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_4_233]

lemma st_4_300 (m : ℕ) : F (m + 1) 4 ![3, 0, 0] = 0 := by
  rw [F_succ, if_neg ok_4_300]

lemma st_4_301 (m : ℕ) : F (m + 1) 4 ![3, 0, 1] = F m 4 ![1, 2, 0] + F m 4 ![1, 2, 2] + F m 4 ![1, 2, 3] + F m 4 ![1, 3, 0] + F m 4 ![1, 3, 2] + F m 4 ![1, 3, 3] + F m 4 ![2, 2, 0] + F m 4 ![2, 2, 2] + F m 4 ![2, 2, 3] + F m 4 ![2, 3, 0] + F m 4 ![2, 3, 2] + F m 4 ![2, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_301, nN_4_301, aj_301_000, aj_301_001, aj_301_002, aj_301_003, aj_301_010, aj_301_011, aj_301_012, aj_301_013, aj_301_020, aj_301_021, aj_301_022, aj_301_023, aj_301_030, aj_301_031, aj_301_032, aj_301_033, aj_301_100, aj_301_101, aj_301_102, aj_301_103, aj_301_110, aj_301_111, aj_301_112, aj_301_113, aj_301_120, aj_301_121, aj_301_122, aj_301_123, aj_301_130, aj_301_131, aj_301_132, aj_301_133, aj_301_200, aj_301_201, aj_301_202, aj_301_203, aj_301_210, aj_301_211, aj_301_212, aj_301_213, aj_301_220, aj_301_221, aj_301_222, aj_301_223, aj_301_230, aj_301_231, aj_301_232, aj_301_233, aj_301_300, aj_301_301, aj_301_302, aj_301_303, aj_301_310, aj_301_311, aj_301_312, aj_301_313, aj_301_320, aj_301_321, aj_301_322, aj_301_323, aj_301_330, aj_301_331, aj_301_332, aj_301_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_302 (m : ℕ) : F (m + 1) 4 ![3, 0, 2] = F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 3] + F m 4 ![1, 3, 0] + F m 4 ![1, 3, 1] + F m 4 ![1, 3, 3] + F m 4 ![2, 1, 0] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 3] + F m 4 ![2, 3, 0] + F m 4 ![2, 3, 1] + F m 4 ![2, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_302, nN_4_302, aj_302_000, aj_302_001, aj_302_002, aj_302_003, aj_302_010, aj_302_011, aj_302_012, aj_302_013, aj_302_020, aj_302_021, aj_302_022, aj_302_023, aj_302_030, aj_302_031, aj_302_032, aj_302_033, aj_302_100, aj_302_101, aj_302_102, aj_302_103, aj_302_110, aj_302_111, aj_302_112, aj_302_113, aj_302_120, aj_302_121, aj_302_122, aj_302_123, aj_302_130, aj_302_131, aj_302_132, aj_302_133, aj_302_200, aj_302_201, aj_302_202, aj_302_203, aj_302_210, aj_302_211, aj_302_212, aj_302_213, aj_302_220, aj_302_221, aj_302_222, aj_302_223, aj_302_230, aj_302_231, aj_302_232, aj_302_233, aj_302_300, aj_302_301, aj_302_302, aj_302_303, aj_302_310, aj_302_311, aj_302_312, aj_302_313, aj_302_320, aj_302_321, aj_302_322, aj_302_323, aj_302_330, aj_302_331, aj_302_332, aj_302_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_303 (m : ℕ) : F (m + 1) 4 ![3, 0, 3] = F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![1, 2, 0] + F m 4 ![1, 2, 1] + F m 4 ![1, 2, 2] + F m 4 ![2, 1, 0] + F m 4 ![2, 1, 1] + F m 4 ![2, 1, 2] + F m 4 ![2, 2, 0] + F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_303, nN_4_303, aj_303_000, aj_303_001, aj_303_002, aj_303_003, aj_303_010, aj_303_011, aj_303_012, aj_303_013, aj_303_020, aj_303_021, aj_303_022, aj_303_023, aj_303_030, aj_303_031, aj_303_032, aj_303_033, aj_303_100, aj_303_101, aj_303_102, aj_303_103, aj_303_110, aj_303_111, aj_303_112, aj_303_113, aj_303_120, aj_303_121, aj_303_122, aj_303_123, aj_303_130, aj_303_131, aj_303_132, aj_303_133, aj_303_200, aj_303_201, aj_303_202, aj_303_203, aj_303_210, aj_303_211, aj_303_212, aj_303_213, aj_303_220, aj_303_221, aj_303_222, aj_303_223, aj_303_230, aj_303_231, aj_303_232, aj_303_233, aj_303_300, aj_303_301, aj_303_302, aj_303_303, aj_303_310, aj_303_311, aj_303_312, aj_303_313, aj_303_320, aj_303_321, aj_303_322, aj_303_323, aj_303_330, aj_303_331, aj_303_332, aj_303_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_310 (m : ℕ) : F (m + 1) 4 ![3, 1, 0] = F m 4 ![0, 2, 1] + F m 4 ![0, 2, 2] + F m 4 ![0, 2, 3] + F m 4 ![0, 3, 1] + F m 4 ![0, 3, 2] + F m 4 ![0, 3, 3] + F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] + F m 4 ![2, 2, 3] + F m 4 ![2, 3, 1] + F m 4 ![2, 3, 2] + F m 4 ![2, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_310, nN_4_310, aj_310_000, aj_310_001, aj_310_002, aj_310_003, aj_310_010, aj_310_011, aj_310_012, aj_310_013, aj_310_020, aj_310_021, aj_310_022, aj_310_023, aj_310_030, aj_310_031, aj_310_032, aj_310_033, aj_310_100, aj_310_101, aj_310_102, aj_310_103, aj_310_110, aj_310_111, aj_310_112, aj_310_113, aj_310_120, aj_310_121, aj_310_122, aj_310_123, aj_310_130, aj_310_131, aj_310_132, aj_310_133, aj_310_200, aj_310_201, aj_310_202, aj_310_203, aj_310_210, aj_310_211, aj_310_212, aj_310_213, aj_310_220, aj_310_221, aj_310_222, aj_310_223, aj_310_230, aj_310_231, aj_310_232, aj_310_233, aj_310_300, aj_310_301, aj_310_302, aj_310_303, aj_310_310, aj_310_311, aj_310_312, aj_310_313, aj_310_320, aj_310_321, aj_310_322, aj_310_323, aj_310_330, aj_310_331, aj_310_332, aj_310_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_311 (m : ℕ) : F (m + 1) 4 ![3, 1, 1] = 0 := by
  rw [F_succ, if_neg ok_4_311]

lemma st_4_312 (m : ℕ) : F (m + 1) 4 ![3, 1, 2] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 3] + F m 4 ![0, 3, 0] + F m 4 ![0, 3, 1] + F m 4 ![0, 3, 3] + F m 4 ![2, 0, 0] + F m 4 ![2, 0, 1] + F m 4 ![2, 0, 3] + F m 4 ![2, 3, 0] + F m 4 ![2, 3, 1] + F m 4 ![2, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_312, nN_4_312, aj_312_000, aj_312_001, aj_312_002, aj_312_003, aj_312_010, aj_312_011, aj_312_012, aj_312_013, aj_312_020, aj_312_021, aj_312_022, aj_312_023, aj_312_030, aj_312_031, aj_312_032, aj_312_033, aj_312_100, aj_312_101, aj_312_102, aj_312_103, aj_312_110, aj_312_111, aj_312_112, aj_312_113, aj_312_120, aj_312_121, aj_312_122, aj_312_123, aj_312_130, aj_312_131, aj_312_132, aj_312_133, aj_312_200, aj_312_201, aj_312_202, aj_312_203, aj_312_210, aj_312_211, aj_312_212, aj_312_213, aj_312_220, aj_312_221, aj_312_222, aj_312_223, aj_312_230, aj_312_231, aj_312_232, aj_312_233, aj_312_300, aj_312_301, aj_312_302, aj_312_303, aj_312_310, aj_312_311, aj_312_312, aj_312_313, aj_312_320, aj_312_321, aj_312_322, aj_312_323, aj_312_330, aj_312_331, aj_312_332, aj_312_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_313 (m : ℕ) : F (m + 1) 4 ![3, 1, 3] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 2] + F m 4 ![0, 2, 0] + F m 4 ![0, 2, 1] + F m 4 ![0, 2, 2] + F m 4 ![2, 0, 0] + F m 4 ![2, 0, 1] + F m 4 ![2, 0, 2] + F m 4 ![2, 2, 0] + F m 4 ![2, 2, 1] + F m 4 ![2, 2, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_313, nN_4_313, aj_313_000, aj_313_001, aj_313_002, aj_313_003, aj_313_010, aj_313_011, aj_313_012, aj_313_013, aj_313_020, aj_313_021, aj_313_022, aj_313_023, aj_313_030, aj_313_031, aj_313_032, aj_313_033, aj_313_100, aj_313_101, aj_313_102, aj_313_103, aj_313_110, aj_313_111, aj_313_112, aj_313_113, aj_313_120, aj_313_121, aj_313_122, aj_313_123, aj_313_130, aj_313_131, aj_313_132, aj_313_133, aj_313_200, aj_313_201, aj_313_202, aj_313_203, aj_313_210, aj_313_211, aj_313_212, aj_313_213, aj_313_220, aj_313_221, aj_313_222, aj_313_223, aj_313_230, aj_313_231, aj_313_232, aj_313_233, aj_313_300, aj_313_301, aj_313_302, aj_313_303, aj_313_310, aj_313_311, aj_313_312, aj_313_313, aj_313_320, aj_313_321, aj_313_322, aj_313_323, aj_313_330, aj_313_331, aj_313_332, aj_313_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_320 (m : ℕ) : F (m + 1) 4 ![3, 2, 0] = F m 4 ![0, 1, 1] + F m 4 ![0, 1, 2] + F m 4 ![0, 1, 3] + F m 4 ![0, 3, 1] + F m 4 ![0, 3, 2] + F m 4 ![0, 3, 3] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] + F m 4 ![1, 1, 3] + F m 4 ![1, 3, 1] + F m 4 ![1, 3, 2] + F m 4 ![1, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_320, nN_4_320, aj_320_000, aj_320_001, aj_320_002, aj_320_003, aj_320_010, aj_320_011, aj_320_012, aj_320_013, aj_320_020, aj_320_021, aj_320_022, aj_320_023, aj_320_030, aj_320_031, aj_320_032, aj_320_033, aj_320_100, aj_320_101, aj_320_102, aj_320_103, aj_320_110, aj_320_111, aj_320_112, aj_320_113, aj_320_120, aj_320_121, aj_320_122, aj_320_123, aj_320_130, aj_320_131, aj_320_132, aj_320_133, aj_320_200, aj_320_201, aj_320_202, aj_320_203, aj_320_210, aj_320_211, aj_320_212, aj_320_213, aj_320_220, aj_320_221, aj_320_222, aj_320_223, aj_320_230, aj_320_231, aj_320_232, aj_320_233, aj_320_300, aj_320_301, aj_320_302, aj_320_303, aj_320_310, aj_320_311, aj_320_312, aj_320_313, aj_320_320, aj_320_321, aj_320_322, aj_320_323, aj_320_330, aj_320_331, aj_320_332, aj_320_333, and_self, if_true, if_false, add_zero, zero_add, add_assoc]

lemma st_4_321 (m : ℕ) : F (m + 1) 4 ![3, 2, 1] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 2] + F m 4 ![0, 0, 3] + F m 4 ![0, 3, 0] + F m 4 ![0, 3, 2] + F m 4 ![0, 3, 3] + F m 4 ![1, 0, 0] + F m 4 ![1, 0, 2] + F m 4 ![1, 0, 3] + F m 4 ![1, 3, 0] + F m 4 ![1, 3, 2] + F m 4 ![1, 3, 3] := by
  rw [F_succ, sumL]
  simp only [ok_4_321, nN_4_321, aj_321_000, aj_321_001, aj_321_002, aj_321_003, aj_321_010, aj_321_011, aj_321_012, aj_321_013, aj_321_020, aj_321_021, aj_321_022, aj_321_023, aj_321_030, aj_321_031, aj_321_032, aj_321_033, aj_321_100, aj_321_101, aj_321_102, aj_321_103, aj_321_110, aj_321_111, aj_321_112, aj_321_113, aj_321_120, aj_321_121, aj_321_122, aj_321_123, aj_321_130, aj_321_131, aj_321_132, aj_321_133, aj_321_200, aj_321_201, aj_321_202, aj_321_203, aj_321_210, aj_321_211, aj_321_212, aj_321_213, aj_321_220, aj_321_221, aj_321_222, aj_321_223, aj_321_230, aj_321_231, aj_321_232, aj_321_233, aj_321_300, aj_321_301, aj_321_302, aj_321_303, aj_321_310, aj_321_311, aj_321_312, aj_321_313, aj_321_320, aj_321_321, aj_321_322, aj_321_323, aj_321_330, aj_321_331, aj_321_332, aj_321_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_322 (m : ℕ) : F (m + 1) 4 ![3, 2, 2] = 0 := by
  rw [F_succ, if_neg ok_4_322]

lemma st_4_323 (m : ℕ) : F (m + 1) 4 ![3, 2, 3] = F m 4 ![0, 0, 0] + F m 4 ![0, 0, 1] + F m 4 ![0, 0, 2] + F m 4 ![0, 1, 0] + F m 4 ![0, 1, 1] + F m 4 ![0, 1, 2] + F m 4 ![1, 0, 0] + F m 4 ![1, 0, 1] + F m 4 ![1, 0, 2] + F m 4 ![1, 1, 0] + F m 4 ![1, 1, 1] + F m 4 ![1, 1, 2] := by
  rw [F_succ, sumL]
  simp only [ok_4_323, nN_4_323, aj_323_000, aj_323_001, aj_323_002, aj_323_003, aj_323_010, aj_323_011, aj_323_012, aj_323_013, aj_323_020, aj_323_021, aj_323_022, aj_323_023, aj_323_030, aj_323_031, aj_323_032, aj_323_033, aj_323_100, aj_323_101, aj_323_102, aj_323_103, aj_323_110, aj_323_111, aj_323_112, aj_323_113, aj_323_120, aj_323_121, aj_323_122, aj_323_123, aj_323_130, aj_323_131, aj_323_132, aj_323_133, aj_323_200, aj_323_201, aj_323_202, aj_323_203, aj_323_210, aj_323_211, aj_323_212, aj_323_213, aj_323_220, aj_323_221, aj_323_222, aj_323_223, aj_323_230, aj_323_231, aj_323_232, aj_323_233, aj_323_300, aj_323_301, aj_323_302, aj_323_303, aj_323_310, aj_323_311, aj_323_312, aj_323_313, aj_323_320, aj_323_321, aj_323_322, aj_323_323, aj_323_330, aj_323_331, aj_323_332, aj_323_333, and_self, if_true, if_false, add_zero, add_assoc]

lemma st_4_330 (m : ℕ) : F (m + 1) 4 ![3, 3, 0] = 0 := by
  rw [F_succ, if_neg ok_4_330]

lemma st_4_331 (m : ℕ) : F (m + 1) 4 ![3, 3, 1] = 0 := by
  rw [F_succ, if_neg ok_4_331]

lemma st_4_332 (m : ℕ) : F (m + 1) 4 ![3, 3, 2] = 0 := by
  rw [F_succ, if_neg ok_4_332]

lemma st_4_333 (m : ℕ) : F (m + 1) 4 ![3, 3, 3] = 0 := by
  rw [F_succ, if_neg ok_4_333]

lemma v0_0_000 : F 0 0 ![0, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_001 : F 0 0 ![0, 0, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_002 : F 0 0 ![0, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_003 : F 0 0 ![0, 0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_010 : F 0 0 ![0, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_0_011 : F 0 0 ![0, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_012 : F 0 0 ![0, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_0_013 : F 0 0 ![0, 1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_020 : F 0 0 ![0, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_021 : F 0 0 ![0, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_022 : F 0 0 ![0, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_023 : F 0 0 ![0, 2, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_030 : F 0 0 ![0, 3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_031 : F 0 0 ![0, 3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_032 : F 0 0 ![0, 3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_033 : F 0 0 ![0, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_100 : F 0 0 ![1, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_101 : F 0 0 ![1, 0, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_102 : F 0 0 ![1, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_103 : F 0 0 ![1, 0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_110 : F 0 0 ![1, 1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_111 : F 0 0 ![1, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_112 : F 0 0 ![1, 1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_113 : F 0 0 ![1, 1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_120 : F 0 0 ![1, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_121 : F 0 0 ![1, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_122 : F 0 0 ![1, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_123 : F 0 0 ![1, 2, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_130 : F 0 0 ![1, 3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_131 : F 0 0 ![1, 3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_132 : F 0 0 ![1, 3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_133 : F 0 0 ![1, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_200 : F 0 0 ![2, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_201 : F 0 0 ![2, 0, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_202 : F 0 0 ![2, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_203 : F 0 0 ![2, 0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_210 : F 0 0 ![2, 1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_211 : F 0 0 ![2, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_212 : F 0 0 ![2, 1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_213 : F 0 0 ![2, 1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_220 : F 0 0 ![2, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_221 : F 0 0 ![2, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_222 : F 0 0 ![2, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_223 : F 0 0 ![2, 2, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_230 : F 0 0 ![2, 3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_231 : F 0 0 ![2, 3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_232 : F 0 0 ![2, 3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_233 : F 0 0 ![2, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_300 : F 0 0 ![3, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_301 : F 0 0 ![3, 0, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_302 : F 0 0 ![3, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_303 : F 0 0 ![3, 0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_310 : F 0 0 ![3, 1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_311 : F 0 0 ![3, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_312 : F 0 0 ![3, 1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_313 : F 0 0 ![3, 1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_320 : F 0 0 ![3, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_321 : F 0 0 ![3, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_322 : F 0 0 ![3, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_323 : F 0 0 ![3, 2, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_0_330 : F 0 0 ![3, 3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_0_331 : F 0 0 ![3, 3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_0_332 : F 0 0 ![3, 3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_0_333 : F 0 0 ![3, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_000 : F 0 1 ![0, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_001 : F 0 1 ![0, 0, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_002 : F 0 1 ![0, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_003 : F 0 1 ![0, 0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_010 : F 0 1 ![0, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_1_011 : F 0 1 ![0, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_012 : F 0 1 ![0, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_1_013 : F 0 1 ![0, 1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_020 : F 0 1 ![0, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_021 : F 0 1 ![0, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_022 : F 0 1 ![0, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_023 : F 0 1 ![0, 2, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_030 : F 0 1 ![0, 3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_031 : F 0 1 ![0, 3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_032 : F 0 1 ![0, 3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_033 : F 0 1 ![0, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_100 : F 0 1 ![1, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_101 : F 0 1 ![1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_1_102 : F 0 1 ![1, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_1_103 : F 0 1 ![1, 0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_110 : F 0 1 ![1, 1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_111 : F 0 1 ![1, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_112 : F 0 1 ![1, 1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_113 : F 0 1 ![1, 1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_120 : F 0 1 ![1, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_1_121 : F 0 1 ![1, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_1_122 : F 0 1 ![1, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_123 : F 0 1 ![1, 2, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_1_130 : F 0 1 ![1, 3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_131 : F 0 1 ![1, 3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_132 : F 0 1 ![1, 3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_133 : F 0 1 ![1, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_200 : F 0 1 ![2, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_201 : F 0 1 ![2, 0, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_202 : F 0 1 ![2, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_203 : F 0 1 ![2, 0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_210 : F 0 1 ![2, 1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_211 : F 0 1 ![2, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_212 : F 0 1 ![2, 1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_213 : F 0 1 ![2, 1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_220 : F 0 1 ![2, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_221 : F 0 1 ![2, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_222 : F 0 1 ![2, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_223 : F 0 1 ![2, 2, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_230 : F 0 1 ![2, 3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_231 : F 0 1 ![2, 3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_232 : F 0 1 ![2, 3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_233 : F 0 1 ![2, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_300 : F 0 1 ![3, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_301 : F 0 1 ![3, 0, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_302 : F 0 1 ![3, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_303 : F 0 1 ![3, 0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_310 : F 0 1 ![3, 1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_311 : F 0 1 ![3, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_312 : F 0 1 ![3, 1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_313 : F 0 1 ![3, 1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_320 : F 0 1 ![3, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_321 : F 0 1 ![3, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_322 : F 0 1 ![3, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_323 : F 0 1 ![3, 2, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_1_330 : F 0 1 ![3, 3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1_331 : F 0 1 ![3, 3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_1_332 : F 0 1 ![3, 3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_1_333 : F 0 1 ![3, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_000 : F 0 2 ![0, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_2_001 : F 0 2 ![0, 0, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_2_002 : F 0 2 ![0, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_2_003 : F 0 2 ![0, 0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_010 : F 0 2 ![0, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_011 : F 0 2 ![0, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_2_012 : F 0 2 ![0, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_013 : F 0 2 ![0, 1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_020 : F 0 2 ![0, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_021 : F 0 2 ![0, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_022 : F 0 2 ![0, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_2_023 : F 0 2 ![0, 2, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_2_030 : F 0 2 ![0, 3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_2_031 : F 0 2 ![0, 3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_2_032 : F 0 2 ![0, 3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_2_033 : F 0 2 ![0, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_100 : F 0 2 ![1, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_2_101 : F 0 2 ![1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_102 : F 0 2 ![1, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_103 : F 0 2 ![1, 0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_110 : F 0 2 ![1, 1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_2_111 : F 0 2 ![1, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_2_112 : F 0 2 ![1, 1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_2_113 : F 0 2 ![1, 1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_120 : F 0 2 ![1, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_121 : F 0 2 ![1, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_122 : F 0 2 ![1, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_2_123 : F 0 2 ![1, 2, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_2_130 : F 0 2 ![1, 3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_2_131 : F 0 2 ![1, 3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_2_132 : F 0 2 ![1, 3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_2_133 : F 0 2 ![1, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_200 : F 0 2 ![2, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_2_201 : F 0 2 ![2, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_202 : F 0 2 ![2, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_203 : F 0 2 ![2, 0, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_2_210 : F 0 2 ![2, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_211 : F 0 2 ![2, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_2_212 : F 0 2 ![2, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_213 : F 0 2 ![2, 1, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_2_220 : F 0 2 ![2, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_2_221 : F 0 2 ![2, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_2_222 : F 0 2 ![2, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_2_223 : F 0 2 ![2, 2, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_230 : F 0 2 ![2, 3, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_2_231 : F 0 2 ![2, 3, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2_232 : F 0 2 ![2, 3, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_2_233 : F 0 2 ![2, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_300 : F 0 2 ![3, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_2_301 : F 0 2 ![3, 0, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_2_302 : F 0 2 ![3, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_2_303 : F 0 2 ![3, 0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_310 : F 0 2 ![3, 1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_2_311 : F 0 2 ![3, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_2_312 : F 0 2 ![3, 1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_2_313 : F 0 2 ![3, 1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_320 : F 0 2 ![3, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_2_321 : F 0 2 ![3, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_2_322 : F 0 2 ![3, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_2_323 : F 0 2 ![3, 2, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_2_330 : F 0 2 ![3, 3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_2_331 : F 0 2 ![3, 3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_2_332 : F 0 2 ![3, 3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_2_333 : F 0 2 ![3, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_3_000 : F 0 3 ![0, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_3_001 : F 0 3 ![0, 0, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_3_002 : F 0 3 ![0, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_3_003 : F 0 3 ![0, 0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_3_010 : F 0 3 ![0, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_011 : F 0 3 ![0, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_3_012 : F 0 3 ![0, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_013 : F 0 3 ![0, 1, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_3_020 : F 0 3 ![0, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_021 : F 0 3 ![0, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_022 : F 0 3 ![0, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_3_023 : F 0 3 ![0, 2, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_3_030 : F 0 3 ![0, 3, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_031 : F 0 3 ![0, 3, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_032 : F 0 3 ![0, 3, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_033 : F 0 3 ![0, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_3_100 : F 0 3 ![1, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_3_101 : F 0 3 ![1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_102 : F 0 3 ![1, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_103 : F 0 3 ![1, 0, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_3_110 : F 0 3 ![1, 1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_3_111 : F 0 3 ![1, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_3_112 : F 0 3 ![1, 1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_3_113 : F 0 3 ![1, 1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_3_120 : F 0 3 ![1, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_121 : F 0 3 ![1, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_122 : F 0 3 ![1, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_3_123 : F 0 3 ![1, 2, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_3_130 : F 0 3 ![1, 3, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_131 : F 0 3 ![1, 3, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_132 : F 0 3 ![1, 3, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_133 : F 0 3 ![1, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_3_200 : F 0 3 ![2, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_3_201 : F 0 3 ![2, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_202 : F 0 3 ![2, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_203 : F 0 3 ![2, 0, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_3_210 : F 0 3 ![2, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_211 : F 0 3 ![2, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_3_212 : F 0 3 ![2, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_213 : F 0 3 ![2, 1, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_3_220 : F 0 3 ![2, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_3_221 : F 0 3 ![2, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_3_222 : F 0 3 ![2, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_3_223 : F 0 3 ![2, 2, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_3_230 : F 0 3 ![2, 3, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_231 : F 0 3 ![2, 3, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_232 : F 0 3 ![2, 3, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_233 : F 0 3 ![2, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_3_300 : F 0 3 ![3, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_3_301 : F 0 3 ![3, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_302 : F 0 3 ![3, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_303 : F 0 3 ![3, 0, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_3_310 : F 0 3 ![3, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_311 : F 0 3 ![3, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_3_312 : F 0 3 ![3, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_3_313 : F 0 3 ![3, 1, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_3_320 : F 0 3 ![3, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_3_321 : F 0 3 ![3, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_3_322 : F 0 3 ![3, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_3_323 : F 0 3 ![3, 2, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_3_330 : F 0 3 ![3, 3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_3_331 : F 0 3 ![3, 3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_3_332 : F 0 3 ![3, 3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_3_333 : F 0 3 ![3, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_4_000 : F 0 4 ![0, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_4_001 : F 0 4 ![0, 0, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_4_002 : F 0 4 ![0, 0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_4_003 : F 0 4 ![0, 0, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_4_010 : F 0 4 ![0, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_4_011 : F 0 4 ![0, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_4_012 : F 0 4 ![0, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_4_013 : F 0 4 ![0, 1, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_4_020 : F 0 4 ![0, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_4_021 : F 0 4 ![0, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_4_022 : F 0 4 ![0, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_4_023 : F 0 4 ![0, 2, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_4_030 : F 0 4 ![0, 3, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_4_031 : F 0 4 ![0, 3, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_4_032 : F 0 4 ![0, 3, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_4_033 : F 0 4 ![0, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_4_100 : F 0 4 ![1, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_4_101 : F 0 4 ![1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_4_102 : F 0 4 ![1, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_4_103 : F 0 4 ![1, 0, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_4_110 : F 0 4 ![1, 1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_4_111 : F 0 4 ![1, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_4_112 : F 0 4 ![1, 1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_4_113 : F 0 4 ![1, 1, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_4_120 : F 0 4 ![1, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_4_121 : F 0 4 ![1, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_4_122 : F 0 4 ![1, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_4_123 : F 0 4 ![1, 2, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_4_130 : F 0 4 ![1, 3, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_4_131 : F 0 4 ![1, 3, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_4_132 : F 0 4 ![1, 3, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_4_133 : F 0 4 ![1, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_4_200 : F 0 4 ![2, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_4_201 : F 0 4 ![2, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_4_202 : F 0 4 ![2, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_4_203 : F 0 4 ![2, 0, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_4_210 : F 0 4 ![2, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_4_211 : F 0 4 ![2, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_4_212 : F 0 4 ![2, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_4_213 : F 0 4 ![2, 1, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_4_220 : F 0 4 ![2, 2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_4_221 : F 0 4 ![2, 2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_4_222 : F 0 4 ![2, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_4_223 : F 0 4 ![2, 2, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_4_230 : F 0 4 ![2, 3, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_4_231 : F 0 4 ![2, 3, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_4_232 : F 0 4 ![2, 3, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_4_233 : F 0 4 ![2, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v0_4_300 : F 0 4 ![3, 0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_4_301 : F 0 4 ![3, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_4_302 : F 0 4 ![3, 0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_4_303 : F 0 4 ![3, 0, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_4_310 : F 0 4 ![3, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_4_311 : F 0 4 ![3, 1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_4_312 : F 0 4 ![3, 1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_4_313 : F 0 4 ![3, 1, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_4_320 : F 0 4 ![3, 2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_4_321 : F 0 4 ![3, 2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_4_322 : F 0 4 ![3, 2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_4_323 : F 0 4 ![3, 2, 3] = 1 := by
  rw [F_zero]; decide

lemma v0_4_330 : F 0 4 ![3, 3, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_4_331 : F 0 4 ![3, 3, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_4_332 : F 0 4 ![3, 3, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_4_333 : F 0 4 ![3, 3, 3] = 0 := by
  rw [F_zero]; decide

lemma v1_0_000 : F 1 0 ![0, 0, 0] = 0 := by
  rw [st_0_000]

lemma v1_0_001 : F 1 0 ![0, 0, 1] = 0 := by
  rw [st_0_001]

lemma v1_0_002 : F 1 0 ![0, 0, 2] = 0 := by
  rw [st_0_002]

lemma v1_0_003 : F 1 0 ![0, 0, 3] = 0 := by
  rw [st_0_003]

lemma v1_0_010 : F 1 0 ![0, 1, 0] = 2 := by
  rw [st_0_010]; simp only [v0_2_221, v0_2_222, v0_2_223, v0_2_231, v0_2_232, v0_2_233, v0_2_321, v0_2_322, v0_2_323, v0_2_331, v0_2_332, v0_2_333]

lemma v1_0_011 : F 1 0 ![0, 1, 1] = 0 := by
  rw [st_0_011]

lemma v1_0_012 : F 1 0 ![0, 1, 2] = 6 := by
  rw [st_0_012]; simp only [v0_3_200, v0_3_201, v0_3_203, v0_3_230, v0_3_231, v0_3_233, v0_3_300, v0_3_301, v0_3_303, v0_3_330, v0_3_331, v0_3_333]

lemma v1_0_013 : F 1 0 ![0, 1, 3] = 0 := by
  rw [st_0_013]

lemma v1_0_020 : F 1 0 ![0, 2, 0] = 0 := by
  rw [st_0_020]

lemma v1_0_021 : F 1 0 ![0, 2, 1] = 0 := by
  rw [st_0_021]

lemma v1_0_022 : F 1 0 ![0, 2, 2] = 0 := by
  rw [st_0_022]

lemma v1_0_023 : F 1 0 ![0, 2, 3] = 0 := by
  rw [st_0_023]

lemma v1_0_030 : F 1 0 ![0, 3, 0] = 0 := by
  rw [st_0_030]

lemma v1_0_031 : F 1 0 ![0, 3, 1] = 0 := by
  rw [st_0_031]

lemma v1_0_032 : F 1 0 ![0, 3, 2] = 0 := by
  rw [st_0_032]

lemma v1_0_033 : F 1 0 ![0, 3, 3] = 0 := by
  rw [st_0_033]

lemma v1_0_100 : F 1 0 ![1, 0, 0] = 0 := by
  rw [st_0_100]

lemma v1_0_101 : F 1 0 ![1, 0, 1] = 0 := by
  rw [st_0_101]

lemma v1_0_102 : F 1 0 ![1, 0, 2] = 0 := by
  rw [st_0_102]

lemma v1_0_103 : F 1 0 ![1, 0, 3] = 0 := by
  rw [st_0_103]

lemma v1_0_110 : F 1 0 ![1, 1, 0] = 0 := by
  rw [st_0_110]

lemma v1_0_111 : F 1 0 ![1, 1, 1] = 0 := by
  rw [st_0_111]

lemma v1_0_112 : F 1 0 ![1, 1, 2] = 0 := by
  rw [st_0_112]

lemma v1_0_113 : F 1 0 ![1, 1, 3] = 0 := by
  rw [st_0_113]

lemma v1_0_120 : F 1 0 ![1, 2, 0] = 0 := by
  rw [st_0_120]

lemma v1_0_121 : F 1 0 ![1, 2, 1] = 0 := by
  rw [st_0_121]

lemma v1_0_122 : F 1 0 ![1, 2, 2] = 0 := by
  rw [st_0_122]

lemma v1_0_123 : F 1 0 ![1, 2, 3] = 0 := by
  rw [st_0_123]

lemma v1_0_130 : F 1 0 ![1, 3, 0] = 0 := by
  rw [st_0_130]

lemma v1_0_131 : F 1 0 ![1, 3, 1] = 0 := by
  rw [st_0_131]

lemma v1_0_132 : F 1 0 ![1, 3, 2] = 0 := by
  rw [st_0_132]

lemma v1_0_133 : F 1 0 ![1, 3, 3] = 0 := by
  rw [st_0_133]

lemma v1_0_200 : F 1 0 ![2, 0, 0] = 0 := by
  rw [st_0_200]

lemma v1_0_201 : F 1 0 ![2, 0, 1] = 0 := by
  rw [st_0_201]

lemma v1_0_202 : F 1 0 ![2, 0, 2] = 0 := by
  rw [st_0_202]

lemma v1_0_203 : F 1 0 ![2, 0, 3] = 0 := by
  rw [st_0_203]

lemma v1_0_210 : F 1 0 ![2, 1, 0] = 0 := by
  rw [st_0_210]

lemma v1_0_211 : F 1 0 ![2, 1, 1] = 0 := by
  rw [st_0_211]

lemma v1_0_212 : F 1 0 ![2, 1, 2] = 0 := by
  rw [st_0_212]

lemma v1_0_213 : F 1 0 ![2, 1, 3] = 0 := by
  rw [st_0_213]

lemma v1_0_220 : F 1 0 ![2, 2, 0] = 0 := by
  rw [st_0_220]

lemma v1_0_221 : F 1 0 ![2, 2, 1] = 0 := by
  rw [st_0_221]

lemma v1_0_222 : F 1 0 ![2, 2, 2] = 0 := by
  rw [st_0_222]

lemma v1_0_223 : F 1 0 ![2, 2, 3] = 0 := by
  rw [st_0_223]

lemma v1_0_230 : F 1 0 ![2, 3, 0] = 0 := by
  rw [st_0_230]

lemma v1_0_231 : F 1 0 ![2, 3, 1] = 0 := by
  rw [st_0_231]

lemma v1_0_232 : F 1 0 ![2, 3, 2] = 0 := by
  rw [st_0_232]

lemma v1_0_233 : F 1 0 ![2, 3, 3] = 0 := by
  rw [st_0_233]

lemma v1_0_300 : F 1 0 ![3, 0, 0] = 0 := by
  rw [st_0_300]

lemma v1_0_301 : F 1 0 ![3, 0, 1] = 0 := by
  rw [st_0_301]

lemma v1_0_302 : F 1 0 ![3, 0, 2] = 0 := by
  rw [st_0_302]

lemma v1_0_303 : F 1 0 ![3, 0, 3] = 0 := by
  rw [st_0_303]

lemma v1_0_310 : F 1 0 ![3, 1, 0] = 0 := by
  rw [st_0_310]

lemma v1_0_311 : F 1 0 ![3, 1, 1] = 0 := by
  rw [st_0_311]

lemma v1_0_312 : F 1 0 ![3, 1, 2] = 0 := by
  rw [st_0_312]

lemma v1_0_313 : F 1 0 ![3, 1, 3] = 0 := by
  rw [st_0_313]

lemma v1_0_320 : F 1 0 ![3, 2, 0] = 0 := by
  rw [st_0_320]

lemma v1_0_321 : F 1 0 ![3, 2, 1] = 0 := by
  rw [st_0_321]

lemma v1_0_322 : F 1 0 ![3, 2, 2] = 0 := by
  rw [st_0_322]

lemma v1_0_323 : F 1 0 ![3, 2, 3] = 0 := by
  rw [st_0_323]

lemma v1_0_330 : F 1 0 ![3, 3, 0] = 0 := by
  rw [st_0_330]

lemma v1_0_331 : F 1 0 ![3, 3, 1] = 0 := by
  rw [st_0_331]

lemma v1_0_332 : F 1 0 ![3, 3, 2] = 0 := by
  rw [st_0_332]

lemma v1_0_333 : F 1 0 ![3, 3, 3] = 0 := by
  rw [st_0_333]

lemma v1_1_000 : F 1 1 ![0, 0, 0] = 0 := by
  rw [st_1_000]

lemma v1_1_001 : F 1 1 ![0, 0, 1] = 0 := by
  rw [st_1_001]

lemma v1_1_002 : F 1 1 ![0, 0, 2] = 0 := by
  rw [st_1_002]

lemma v1_1_003 : F 1 1 ![0, 0, 3] = 0 := by
  rw [st_1_003]

lemma v1_1_010 : F 1 1 ![0, 1, 0] = 2 := by
  rw [st_1_010]; simp only [v0_2_221, v0_2_222, v0_2_223, v0_2_231, v0_2_232, v0_2_233, v0_2_321, v0_2_322, v0_2_323, v0_2_331, v0_2_332, v0_2_333]

lemma v1_1_011 : F 1 1 ![0, 1, 1] = 0 := by
  rw [st_1_011]

lemma v1_1_012 : F 1 1 ![0, 1, 2] = 6 := by
  rw [st_1_012]; simp only [v0_3_200, v0_3_201, v0_3_203, v0_3_230, v0_3_231, v0_3_233, v0_3_300, v0_3_301, v0_3_303, v0_3_330, v0_3_331, v0_3_333]

lemma v1_1_013 : F 1 1 ![0, 1, 3] = 0 := by
  rw [st_1_013]

lemma v1_1_020 : F 1 1 ![0, 2, 0] = 0 := by
  rw [st_1_020]

lemma v1_1_021 : F 1 1 ![0, 2, 1] = 0 := by
  rw [st_1_021]

lemma v1_1_022 : F 1 1 ![0, 2, 2] = 0 := by
  rw [st_1_022]

lemma v1_1_023 : F 1 1 ![0, 2, 3] = 0 := by
  rw [st_1_023]

lemma v1_1_030 : F 1 1 ![0, 3, 0] = 0 := by
  rw [st_1_030]

lemma v1_1_031 : F 1 1 ![0, 3, 1] = 0 := by
  rw [st_1_031]

lemma v1_1_032 : F 1 1 ![0, 3, 2] = 0 := by
  rw [st_1_032]

lemma v1_1_033 : F 1 1 ![0, 3, 3] = 0 := by
  rw [st_1_033]

lemma v1_1_100 : F 1 1 ![1, 0, 0] = 0 := by
  rw [st_1_100]

lemma v1_1_101 : F 1 1 ![1, 0, 1] = 2 := by
  rw [st_1_101]; simp only [v0_2_220, v0_2_222, v0_2_223, v0_2_230, v0_2_232, v0_2_233, v0_2_320, v0_2_322, v0_2_323, v0_2_330, v0_2_332, v0_2_333]

lemma v1_1_102 : F 1 1 ![1, 0, 2] = 6 := by
  rw [st_1_102]; simp only [v0_3_210, v0_3_211, v0_3_213, v0_3_230, v0_3_231, v0_3_233, v0_3_310, v0_3_311, v0_3_313, v0_3_330, v0_3_331, v0_3_333]

lemma v1_1_103 : F 1 1 ![1, 0, 3] = 0 := by
  rw [st_1_103]

lemma v1_1_110 : F 1 1 ![1, 1, 0] = 0 := by
  rw [st_1_110]

lemma v1_1_111 : F 1 1 ![1, 1, 1] = 0 := by
  rw [st_1_111]

lemma v1_1_112 : F 1 1 ![1, 1, 2] = 0 := by
  rw [st_1_112]

lemma v1_1_113 : F 1 1 ![1, 1, 3] = 0 := by
  rw [st_1_113]

lemma v1_1_120 : F 1 1 ![1, 2, 0] = 6 := by
  rw [st_1_120]; simp only [v0_3_011, v0_3_012, v0_3_013, v0_3_031, v0_3_032, v0_3_033, v0_3_311, v0_3_312, v0_3_313, v0_3_331, v0_3_332, v0_3_333]

lemma v1_1_121 : F 1 1 ![1, 2, 1] = 4 := by
  rw [st_1_121]; simp only [v0_3_000, v0_3_002, v0_3_003, v0_3_030, v0_3_032, v0_3_033, v0_3_300, v0_3_302, v0_3_303, v0_3_330, v0_3_332, v0_3_333]

lemma v1_1_122 : F 1 1 ![1, 2, 2] = 0 := by
  rw [st_1_122]

lemma v1_1_123 : F 1 1 ![1, 2, 3] = 6 := by
  rw [st_1_123]; simp only [v0_4_000, v0_4_001, v0_4_002, v0_4_010, v0_4_011, v0_4_012, v0_4_300, v0_4_301, v0_4_302, v0_4_310, v0_4_311, v0_4_312]

lemma v1_1_130 : F 1 1 ![1, 3, 0] = 0 := by
  rw [st_1_130]

lemma v1_1_131 : F 1 1 ![1, 3, 1] = 0 := by
  rw [st_1_131]

lemma v1_1_132 : F 1 1 ![1, 3, 2] = 0 := by
  rw [st_1_132]

lemma v1_1_133 : F 1 1 ![1, 3, 3] = 0 := by
  rw [st_1_133]

lemma v1_1_200 : F 1 1 ![2, 0, 0] = 0 := by
  rw [st_1_200]

lemma v1_1_201 : F 1 1 ![2, 0, 1] = 0 := by
  rw [st_1_201]

lemma v1_1_202 : F 1 1 ![2, 0, 2] = 0 := by
  rw [st_1_202]

lemma v1_1_203 : F 1 1 ![2, 0, 3] = 0 := by
  rw [st_1_203]

lemma v1_1_210 : F 1 1 ![2, 1, 0] = 0 := by
  rw [st_1_210]

lemma v1_1_211 : F 1 1 ![2, 1, 1] = 0 := by
  rw [st_1_211]

lemma v1_1_212 : F 1 1 ![2, 1, 2] = 0 := by
  rw [st_1_212]

lemma v1_1_213 : F 1 1 ![2, 1, 3] = 0 := by
  rw [st_1_213]

lemma v1_1_220 : F 1 1 ![2, 2, 0] = 0 := by
  rw [st_1_220]

lemma v1_1_221 : F 1 1 ![2, 2, 1] = 0 := by
  rw [st_1_221]

lemma v1_1_222 : F 1 1 ![2, 2, 2] = 0 := by
  rw [st_1_222]

lemma v1_1_223 : F 1 1 ![2, 2, 3] = 0 := by
  rw [st_1_223]

lemma v1_1_230 : F 1 1 ![2, 3, 0] = 0 := by
  rw [st_1_230]

lemma v1_1_231 : F 1 1 ![2, 3, 1] = 0 := by
  rw [st_1_231]

lemma v1_1_232 : F 1 1 ![2, 3, 2] = 0 := by
  rw [st_1_232]

lemma v1_1_233 : F 1 1 ![2, 3, 3] = 0 := by
  rw [st_1_233]

lemma v1_1_300 : F 1 1 ![3, 0, 0] = 0 := by
  rw [st_1_300]

lemma v1_1_301 : F 1 1 ![3, 0, 1] = 0 := by
  rw [st_1_301]

lemma v1_1_302 : F 1 1 ![3, 0, 2] = 0 := by
  rw [st_1_302]

lemma v1_1_303 : F 1 1 ![3, 0, 3] = 0 := by
  rw [st_1_303]

lemma v1_1_310 : F 1 1 ![3, 1, 0] = 0 := by
  rw [st_1_310]

lemma v1_1_311 : F 1 1 ![3, 1, 1] = 0 := by
  rw [st_1_311]

lemma v1_1_312 : F 1 1 ![3, 1, 2] = 0 := by
  rw [st_1_312]

lemma v1_1_313 : F 1 1 ![3, 1, 3] = 0 := by
  rw [st_1_313]

lemma v1_1_320 : F 1 1 ![3, 2, 0] = 0 := by
  rw [st_1_320]

lemma v1_1_321 : F 1 1 ![3, 2, 1] = 0 := by
  rw [st_1_321]

lemma v1_1_322 : F 1 1 ![3, 2, 2] = 0 := by
  rw [st_1_322]

lemma v1_1_323 : F 1 1 ![3, 2, 3] = 0 := by
  rw [st_1_323]

lemma v1_1_330 : F 1 1 ![3, 3, 0] = 0 := by
  rw [st_1_330]

lemma v1_1_331 : F 1 1 ![3, 3, 1] = 0 := by
  rw [st_1_331]

lemma v1_1_332 : F 1 1 ![3, 3, 2] = 0 := by
  rw [st_1_332]

lemma v1_1_333 : F 1 1 ![3, 3, 3] = 0 := by
  rw [st_1_333]

lemma v1_2_000 : F 1 2 ![0, 0, 0] = 0 := by
  rw [st_2_000]

lemma v1_2_001 : F 1 2 ![0, 0, 1] = 0 := by
  rw [st_2_001]

lemma v1_2_002 : F 1 2 ![0, 0, 2] = 0 := by
  rw [st_2_002]

lemma v1_2_003 : F 1 2 ![0, 0, 3] = 0 := by
  rw [st_2_003]

lemma v1_2_010 : F 1 2 ![0, 1, 0] = 2 := by
  rw [st_2_010]; simp only [v0_2_221, v0_2_222, v0_2_223, v0_2_231, v0_2_232, v0_2_233, v0_2_321, v0_2_322, v0_2_323, v0_2_331, v0_2_332, v0_2_333]

lemma v1_2_011 : F 1 2 ![0, 1, 1] = 0 := by
  rw [st_2_011]

lemma v1_2_012 : F 1 2 ![0, 1, 2] = 6 := by
  rw [st_2_012]; simp only [v0_3_200, v0_3_201, v0_3_203, v0_3_230, v0_3_231, v0_3_233, v0_3_300, v0_3_301, v0_3_303, v0_3_330, v0_3_331, v0_3_333]

lemma v1_2_013 : F 1 2 ![0, 1, 3] = 0 := by
  rw [st_2_013]

lemma v1_2_020 : F 1 2 ![0, 2, 0] = 4 := by
  rw [st_2_020]; simp only [v0_3_111, v0_3_112, v0_3_113, v0_3_131, v0_3_132, v0_3_133, v0_3_311, v0_3_312, v0_3_313, v0_3_331, v0_3_332, v0_3_333]

lemma v1_2_021 : F 1 2 ![0, 2, 1] = 6 := by
  rw [st_2_021]; simp only [v0_3_100, v0_3_102, v0_3_103, v0_3_130, v0_3_132, v0_3_133, v0_3_300, v0_3_302, v0_3_303, v0_3_330, v0_3_332, v0_3_333]

lemma v1_2_022 : F 1 2 ![0, 2, 2] = 0 := by
  rw [st_2_022]

lemma v1_2_023 : F 1 2 ![0, 2, 3] = 6 := by
  rw [st_2_023]; simp only [v0_4_100, v0_4_101, v0_4_102, v0_4_110, v0_4_111, v0_4_112, v0_4_300, v0_4_301, v0_4_302, v0_4_310, v0_4_311, v0_4_312]

lemma v1_2_030 : F 1 2 ![0, 3, 0] = 0 := by
  rw [st_2_030]

lemma v1_2_031 : F 1 2 ![0, 3, 1] = 0 := by
  rw [st_2_031]

lemma v1_2_032 : F 1 2 ![0, 3, 2] = 0 := by
  rw [st_2_032]

lemma v1_2_033 : F 1 2 ![0, 3, 3] = 0 := by
  rw [st_2_033]

lemma v1_2_100 : F 1 2 ![1, 0, 0] = 0 := by
  rw [st_2_100]

lemma v1_2_101 : F 1 2 ![1, 0, 1] = 2 := by
  rw [st_2_101]; simp only [v0_2_220, v0_2_222, v0_2_223, v0_2_230, v0_2_232, v0_2_233, v0_2_320, v0_2_322, v0_2_323, v0_2_330, v0_2_332, v0_2_333]

lemma v1_2_102 : F 1 2 ![1, 0, 2] = 6 := by
  rw [st_2_102]; simp only [v0_3_210, v0_3_211, v0_3_213, v0_3_230, v0_3_231, v0_3_233, v0_3_310, v0_3_311, v0_3_313, v0_3_330, v0_3_331, v0_3_333]

lemma v1_2_103 : F 1 2 ![1, 0, 3] = 0 := by
  rw [st_2_103]

lemma v1_2_110 : F 1 2 ![1, 1, 0] = 0 := by
  rw [st_2_110]

lemma v1_2_111 : F 1 2 ![1, 1, 1] = 0 := by
  rw [st_2_111]

lemma v1_2_112 : F 1 2 ![1, 1, 2] = 0 := by
  rw [st_2_112]

lemma v1_2_113 : F 1 2 ![1, 1, 3] = 0 := by
  rw [st_2_113]

lemma v1_2_120 : F 1 2 ![1, 2, 0] = 6 := by
  rw [st_2_120]; simp only [v0_3_011, v0_3_012, v0_3_013, v0_3_031, v0_3_032, v0_3_033, v0_3_311, v0_3_312, v0_3_313, v0_3_331, v0_3_332, v0_3_333]

lemma v1_2_121 : F 1 2 ![1, 2, 1] = 4 := by
  rw [st_2_121]; simp only [v0_3_000, v0_3_002, v0_3_003, v0_3_030, v0_3_032, v0_3_033, v0_3_300, v0_3_302, v0_3_303, v0_3_330, v0_3_332, v0_3_333]

lemma v1_2_122 : F 1 2 ![1, 2, 2] = 0 := by
  rw [st_2_122]

lemma v1_2_123 : F 1 2 ![1, 2, 3] = 6 := by
  rw [st_2_123]; simp only [v0_4_000, v0_4_001, v0_4_002, v0_4_010, v0_4_011, v0_4_012, v0_4_300, v0_4_301, v0_4_302, v0_4_310, v0_4_311, v0_4_312]

lemma v1_2_130 : F 1 2 ![1, 3, 0] = 0 := by
  rw [st_2_130]

lemma v1_2_131 : F 1 2 ![1, 3, 1] = 0 := by
  rw [st_2_131]

lemma v1_2_132 : F 1 2 ![1, 3, 2] = 0 := by
  rw [st_2_132]

lemma v1_2_133 : F 1 2 ![1, 3, 3] = 0 := by
  rw [st_2_133]

lemma v1_2_200 : F 1 2 ![2, 0, 0] = 0 := by
  rw [st_2_200]

lemma v1_2_201 : F 1 2 ![2, 0, 1] = 6 := by
  rw [st_2_201]; simp only [v0_3_120, v0_3_122, v0_3_123, v0_3_130, v0_3_132, v0_3_133, v0_3_320, v0_3_322, v0_3_323, v0_3_330, v0_3_332, v0_3_333]

lemma v1_2_202 : F 1 2 ![2, 0, 2] = 4 := by
  rw [st_2_202]; simp only [v0_3_110, v0_3_111, v0_3_113, v0_3_130, v0_3_131, v0_3_133, v0_3_310, v0_3_311, v0_3_313, v0_3_330, v0_3_331, v0_3_333]

lemma v1_2_203 : F 1 2 ![2, 0, 3] = 6 := by
  rw [st_2_203]; simp only [v0_4_110, v0_4_111, v0_4_112, v0_4_120, v0_4_121, v0_4_122, v0_4_310, v0_4_311, v0_4_312, v0_4_320, v0_4_321, v0_4_322]

lemma v1_2_210 : F 1 2 ![2, 1, 0] = 6 := by
  rw [st_2_210]; simp only [v0_3_021, v0_3_022, v0_3_023, v0_3_031, v0_3_032, v0_3_033, v0_3_321, v0_3_322, v0_3_323, v0_3_331, v0_3_332, v0_3_333]

lemma v1_2_211 : F 1 2 ![2, 1, 1] = 0 := by
  rw [st_2_211]

lemma v1_2_212 : F 1 2 ![2, 1, 2] = 4 := by
  rw [st_2_212]; simp only [v0_3_000, v0_3_001, v0_3_003, v0_3_030, v0_3_031, v0_3_033, v0_3_300, v0_3_301, v0_3_303, v0_3_330, v0_3_331, v0_3_333]

lemma v1_2_213 : F 1 2 ![2, 1, 3] = 6 := by
  rw [st_2_213]; simp only [v0_4_000, v0_4_001, v0_4_002, v0_4_020, v0_4_021, v0_4_022, v0_4_300, v0_4_301, v0_4_302, v0_4_320, v0_4_321, v0_4_322]

lemma v1_2_220 : F 1 2 ![2, 2, 0] = 0 := by
  rw [st_2_220]

lemma v1_2_221 : F 1 2 ![2, 2, 1] = 0 := by
  rw [st_2_221]

lemma v1_2_222 : F 1 2 ![2, 2, 2] = 0 := by
  rw [st_2_222]

lemma v1_2_223 : F 1 2 ![2, 2, 3] = 0 := by
  rw [st_2_223]

lemma v1_2_230 : F 1 2 ![2, 3, 0] = 6 := by
  rw [st_2_230]; simp only [v0_4_011, v0_4_012, v0_4_013, v0_4_021, v0_4_022, v0_4_023, v0_4_111, v0_4_112, v0_4_113, v0_4_121, v0_4_122, v0_4_123]

lemma v1_2_231 : F 1 2 ![2, 3, 1] = 6 := by
  rw [st_2_231]; simp only [v0_4_000, v0_4_002, v0_4_003, v0_4_020, v0_4_022, v0_4_023, v0_4_100, v0_4_102, v0_4_103, v0_4_120, v0_4_122, v0_4_123]

lemma v1_2_232 : F 1 2 ![2, 3, 2] = 4 := by
  rw [st_2_232]; simp only [v0_4_000, v0_4_001, v0_4_003, v0_4_010, v0_4_011, v0_4_013, v0_4_100, v0_4_101, v0_4_103, v0_4_110, v0_4_111, v0_4_113]

lemma v1_2_233 : F 1 2 ![2, 3, 3] = 0 := by
  rw [st_2_233]

lemma v1_2_300 : F 1 2 ![3, 0, 0] = 0 := by
  rw [st_2_300]

lemma v1_2_301 : F 1 2 ![3, 0, 1] = 0 := by
  rw [st_2_301]

lemma v1_2_302 : F 1 2 ![3, 0, 2] = 0 := by
  rw [st_2_302]

lemma v1_2_303 : F 1 2 ![3, 0, 3] = 0 := by
  rw [st_2_303]

lemma v1_2_310 : F 1 2 ![3, 1, 0] = 0 := by
  rw [st_2_310]

lemma v1_2_311 : F 1 2 ![3, 1, 1] = 0 := by
  rw [st_2_311]

lemma v1_2_312 : F 1 2 ![3, 1, 2] = 0 := by
  rw [st_2_312]

lemma v1_2_313 : F 1 2 ![3, 1, 3] = 0 := by
  rw [st_2_313]

lemma v1_2_320 : F 1 2 ![3, 2, 0] = 0 := by
  rw [st_2_320]

lemma v1_2_321 : F 1 2 ![3, 2, 1] = 0 := by
  rw [st_2_321]

lemma v1_2_322 : F 1 2 ![3, 2, 2] = 0 := by
  rw [st_2_322]

lemma v1_2_323 : F 1 2 ![3, 2, 3] = 0 := by
  rw [st_2_323]

lemma v1_2_330 : F 1 2 ![3, 3, 0] = 0 := by
  rw [st_2_330]

lemma v1_2_331 : F 1 2 ![3, 3, 1] = 0 := by
  rw [st_2_331]

lemma v1_2_332 : F 1 2 ![3, 3, 2] = 0 := by
  rw [st_2_332]

lemma v1_2_333 : F 1 2 ![3, 3, 3] = 0 := by
  rw [st_2_333]

lemma v1_3_000 : F 1 3 ![0, 0, 0] = 0 := by
  rw [st_3_000]

lemma v1_3_001 : F 1 3 ![0, 0, 1] = 0 := by
  rw [st_3_001]

lemma v1_3_002 : F 1 3 ![0, 0, 2] = 0 := by
  rw [st_3_002]

lemma v1_3_003 : F 1 3 ![0, 0, 3] = 0 := by
  rw [st_3_003]

lemma v1_3_010 : F 1 3 ![0, 1, 0] = 4 := by
  rw [st_3_010]; simp only [v0_3_221, v0_3_222, v0_3_223, v0_3_231, v0_3_232, v0_3_233, v0_3_321, v0_3_322, v0_3_323, v0_3_331, v0_3_332, v0_3_333]

lemma v1_3_011 : F 1 3 ![0, 1, 1] = 0 := by
  rw [st_3_011]

lemma v1_3_012 : F 1 3 ![0, 1, 2] = 6 := by
  rw [st_3_012]; simp only [v0_3_200, v0_3_201, v0_3_203, v0_3_230, v0_3_231, v0_3_233, v0_3_300, v0_3_301, v0_3_303, v0_3_330, v0_3_331, v0_3_333]

lemma v1_3_013 : F 1 3 ![0, 1, 3] = 6 := by
  rw [st_3_013]; simp only [v0_4_200, v0_4_201, v0_4_202, v0_4_220, v0_4_221, v0_4_222, v0_4_300, v0_4_301, v0_4_302, v0_4_320, v0_4_321, v0_4_322]

lemma v1_3_020 : F 1 3 ![0, 2, 0] = 4 := by
  rw [st_3_020]; simp only [v0_3_111, v0_3_112, v0_3_113, v0_3_131, v0_3_132, v0_3_133, v0_3_311, v0_3_312, v0_3_313, v0_3_331, v0_3_332, v0_3_333]

lemma v1_3_021 : F 1 3 ![0, 2, 1] = 6 := by
  rw [st_3_021]; simp only [v0_3_100, v0_3_102, v0_3_103, v0_3_130, v0_3_132, v0_3_133, v0_3_300, v0_3_302, v0_3_303, v0_3_330, v0_3_332, v0_3_333]

lemma v1_3_022 : F 1 3 ![0, 2, 2] = 0 := by
  rw [st_3_022]

lemma v1_3_023 : F 1 3 ![0, 2, 3] = 6 := by
  rw [st_3_023]; simp only [v0_4_100, v0_4_101, v0_4_102, v0_4_110, v0_4_111, v0_4_112, v0_4_300, v0_4_301, v0_4_302, v0_4_310, v0_4_311, v0_4_312]

lemma v1_3_030 : F 1 3 ![0, 3, 0] = 4 := by
  rw [st_3_030]; simp only [v0_4_111, v0_4_112, v0_4_113, v0_4_121, v0_4_122, v0_4_123, v0_4_211, v0_4_212, v0_4_213, v0_4_221, v0_4_222, v0_4_223]

lemma v1_3_031 : F 1 3 ![0, 3, 1] = 6 := by
  rw [st_3_031]; simp only [v0_4_100, v0_4_102, v0_4_103, v0_4_120, v0_4_122, v0_4_123, v0_4_200, v0_4_202, v0_4_203, v0_4_220, v0_4_222, v0_4_223]

lemma v1_3_032 : F 1 3 ![0, 3, 2] = 6 := by
  rw [st_3_032]; simp only [v0_4_100, v0_4_101, v0_4_103, v0_4_110, v0_4_111, v0_4_113, v0_4_200, v0_4_201, v0_4_203, v0_4_210, v0_4_211, v0_4_213]

lemma v1_3_033 : F 1 3 ![0, 3, 3] = 0 := by
  rw [st_3_033]

lemma v1_3_100 : F 1 3 ![1, 0, 0] = 0 := by
  rw [st_3_100]

lemma v1_3_101 : F 1 3 ![1, 0, 1] = 4 := by
  rw [st_3_101]; simp only [v0_3_220, v0_3_222, v0_3_223, v0_3_230, v0_3_232, v0_3_233, v0_3_320, v0_3_322, v0_3_323, v0_3_330, v0_3_332, v0_3_333]

lemma v1_3_102 : F 1 3 ![1, 0, 2] = 6 := by
  rw [st_3_102]; simp only [v0_3_210, v0_3_211, v0_3_213, v0_3_230, v0_3_231, v0_3_233, v0_3_310, v0_3_311, v0_3_313, v0_3_330, v0_3_331, v0_3_333]

lemma v1_3_103 : F 1 3 ![1, 0, 3] = 6 := by
  rw [st_3_103]; simp only [v0_4_210, v0_4_211, v0_4_212, v0_4_220, v0_4_221, v0_4_222, v0_4_310, v0_4_311, v0_4_312, v0_4_320, v0_4_321, v0_4_322]

lemma v1_3_110 : F 1 3 ![1, 1, 0] = 0 := by
  rw [st_3_110]

lemma v1_3_111 : F 1 3 ![1, 1, 1] = 0 := by
  rw [st_3_111]

lemma v1_3_112 : F 1 3 ![1, 1, 2] = 0 := by
  rw [st_3_112]

lemma v1_3_113 : F 1 3 ![1, 1, 3] = 0 := by
  rw [st_3_113]

lemma v1_3_120 : F 1 3 ![1, 2, 0] = 6 := by
  rw [st_3_120]; simp only [v0_3_011, v0_3_012, v0_3_013, v0_3_031, v0_3_032, v0_3_033, v0_3_311, v0_3_312, v0_3_313, v0_3_331, v0_3_332, v0_3_333]

lemma v1_3_121 : F 1 3 ![1, 2, 1] = 4 := by
  rw [st_3_121]; simp only [v0_3_000, v0_3_002, v0_3_003, v0_3_030, v0_3_032, v0_3_033, v0_3_300, v0_3_302, v0_3_303, v0_3_330, v0_3_332, v0_3_333]

lemma v1_3_122 : F 1 3 ![1, 2, 2] = 0 := by
  rw [st_3_122]

lemma v1_3_123 : F 1 3 ![1, 2, 3] = 6 := by
  rw [st_3_123]; simp only [v0_4_000, v0_4_001, v0_4_002, v0_4_010, v0_4_011, v0_4_012, v0_4_300, v0_4_301, v0_4_302, v0_4_310, v0_4_311, v0_4_312]

lemma v1_3_130 : F 1 3 ![1, 3, 0] = 6 := by
  rw [st_3_130]; simp only [v0_4_011, v0_4_012, v0_4_013, v0_4_021, v0_4_022, v0_4_023, v0_4_211, v0_4_212, v0_4_213, v0_4_221, v0_4_222, v0_4_223]

lemma v1_3_131 : F 1 3 ![1, 3, 1] = 4 := by
  rw [st_3_131]; simp only [v0_4_000, v0_4_002, v0_4_003, v0_4_020, v0_4_022, v0_4_023, v0_4_200, v0_4_202, v0_4_203, v0_4_220, v0_4_222, v0_4_223]

lemma v1_3_132 : F 1 3 ![1, 3, 2] = 6 := by
  rw [st_3_132]; simp only [v0_4_000, v0_4_001, v0_4_003, v0_4_010, v0_4_011, v0_4_013, v0_4_200, v0_4_201, v0_4_203, v0_4_210, v0_4_211, v0_4_213]

lemma v1_3_133 : F 1 3 ![1, 3, 3] = 0 := by
  rw [st_3_133]

lemma v1_3_200 : F 1 3 ![2, 0, 0] = 0 := by
  rw [st_3_200]

lemma v1_3_201 : F 1 3 ![2, 0, 1] = 6 := by
  rw [st_3_201]; simp only [v0_3_120, v0_3_122, v0_3_123, v0_3_130, v0_3_132, v0_3_133, v0_3_320, v0_3_322, v0_3_323, v0_3_330, v0_3_332, v0_3_333]

lemma v1_3_202 : F 1 3 ![2, 0, 2] = 4 := by
  rw [st_3_202]; simp only [v0_3_110, v0_3_111, v0_3_113, v0_3_130, v0_3_131, v0_3_133, v0_3_310, v0_3_311, v0_3_313, v0_3_330, v0_3_331, v0_3_333]

lemma v1_3_203 : F 1 3 ![2, 0, 3] = 6 := by
  rw [st_3_203]; simp only [v0_4_110, v0_4_111, v0_4_112, v0_4_120, v0_4_121, v0_4_122, v0_4_310, v0_4_311, v0_4_312, v0_4_320, v0_4_321, v0_4_322]

lemma v1_3_210 : F 1 3 ![2, 1, 0] = 6 := by
  rw [st_3_210]; simp only [v0_3_021, v0_3_022, v0_3_023, v0_3_031, v0_3_032, v0_3_033, v0_3_321, v0_3_322, v0_3_323, v0_3_331, v0_3_332, v0_3_333]

lemma v1_3_211 : F 1 3 ![2, 1, 1] = 0 := by
  rw [st_3_211]

lemma v1_3_212 : F 1 3 ![2, 1, 2] = 4 := by
  rw [st_3_212]; simp only [v0_3_000, v0_3_001, v0_3_003, v0_3_030, v0_3_031, v0_3_033, v0_3_300, v0_3_301, v0_3_303, v0_3_330, v0_3_331, v0_3_333]

lemma v1_3_213 : F 1 3 ![2, 1, 3] = 6 := by
  rw [st_3_213]; simp only [v0_4_000, v0_4_001, v0_4_002, v0_4_020, v0_4_021, v0_4_022, v0_4_300, v0_4_301, v0_4_302, v0_4_320, v0_4_321, v0_4_322]

lemma v1_3_220 : F 1 3 ![2, 2, 0] = 0 := by
  rw [st_3_220]

lemma v1_3_221 : F 1 3 ![2, 2, 1] = 0 := by
  rw [st_3_221]

lemma v1_3_222 : F 1 3 ![2, 2, 2] = 0 := by
  rw [st_3_222]

lemma v1_3_223 : F 1 3 ![2, 2, 3] = 0 := by
  rw [st_3_223]

lemma v1_3_230 : F 1 3 ![2, 3, 0] = 6 := by
  rw [st_3_230]; simp only [v0_4_011, v0_4_012, v0_4_013, v0_4_021, v0_4_022, v0_4_023, v0_4_111, v0_4_112, v0_4_113, v0_4_121, v0_4_122, v0_4_123]

lemma v1_3_231 : F 1 3 ![2, 3, 1] = 6 := by
  rw [st_3_231]; simp only [v0_4_000, v0_4_002, v0_4_003, v0_4_020, v0_4_022, v0_4_023, v0_4_100, v0_4_102, v0_4_103, v0_4_120, v0_4_122, v0_4_123]

lemma v1_3_232 : F 1 3 ![2, 3, 2] = 4 := by
  rw [st_3_232]; simp only [v0_4_000, v0_4_001, v0_4_003, v0_4_010, v0_4_011, v0_4_013, v0_4_100, v0_4_101, v0_4_103, v0_4_110, v0_4_111, v0_4_113]

lemma v1_3_233 : F 1 3 ![2, 3, 3] = 0 := by
  rw [st_3_233]

lemma v1_3_300 : F 1 3 ![3, 0, 0] = 0 := by
  rw [st_3_300]

lemma v1_3_301 : F 1 3 ![3, 0, 1] = 6 := by
  rw [st_3_301]; simp only [v0_4_120, v0_4_122, v0_4_123, v0_4_130, v0_4_132, v0_4_133, v0_4_220, v0_4_222, v0_4_223, v0_4_230, v0_4_232, v0_4_233]

lemma v1_3_302 : F 1 3 ![3, 0, 2] = 6 := by
  rw [st_3_302]; simp only [v0_4_110, v0_4_111, v0_4_113, v0_4_130, v0_4_131, v0_4_133, v0_4_210, v0_4_211, v0_4_213, v0_4_230, v0_4_231, v0_4_233]

lemma v1_3_303 : F 1 3 ![3, 0, 3] = 4 := by
  rw [st_3_303]; simp only [v0_4_110, v0_4_111, v0_4_112, v0_4_120, v0_4_121, v0_4_122, v0_4_210, v0_4_211, v0_4_212, v0_4_220, v0_4_221, v0_4_222]

lemma v1_3_310 : F 1 3 ![3, 1, 0] = 6 := by
  rw [st_3_310]; simp only [v0_4_021, v0_4_022, v0_4_023, v0_4_031, v0_4_032, v0_4_033, v0_4_221, v0_4_222, v0_4_223, v0_4_231, v0_4_232, v0_4_233]

lemma v1_3_311 : F 1 3 ![3, 1, 1] = 0 := by
  rw [st_3_311]

lemma v1_3_312 : F 1 3 ![3, 1, 2] = 6 := by
  rw [st_3_312]; simp only [v0_4_000, v0_4_001, v0_4_003, v0_4_030, v0_4_031, v0_4_033, v0_4_200, v0_4_201, v0_4_203, v0_4_230, v0_4_231, v0_4_233]

lemma v1_3_313 : F 1 3 ![3, 1, 3] = 4 := by
  rw [st_3_313]; simp only [v0_4_000, v0_4_001, v0_4_002, v0_4_020, v0_4_021, v0_4_022, v0_4_200, v0_4_201, v0_4_202, v0_4_220, v0_4_221, v0_4_222]

lemma v1_3_320 : F 1 3 ![3, 2, 0] = 6 := by
  rw [st_3_320]; simp only [v0_4_011, v0_4_012, v0_4_013, v0_4_031, v0_4_032, v0_4_033, v0_4_111, v0_4_112, v0_4_113, v0_4_131, v0_4_132, v0_4_133]

lemma v1_3_321 : F 1 3 ![3, 2, 1] = 6 := by
  rw [st_3_321]; simp only [v0_4_000, v0_4_002, v0_4_003, v0_4_030, v0_4_032, v0_4_033, v0_4_100, v0_4_102, v0_4_103, v0_4_130, v0_4_132, v0_4_133]

lemma v1_3_322 : F 1 3 ![3, 2, 2] = 0 := by
  rw [st_3_322]

lemma v1_3_323 : F 1 3 ![3, 2, 3] = 4 := by
  rw [st_3_323]; simp only [v0_4_000, v0_4_001, v0_4_002, v0_4_010, v0_4_011, v0_4_012, v0_4_100, v0_4_101, v0_4_102, v0_4_110, v0_4_111, v0_4_112]

lemma v1_3_330 : F 1 3 ![3, 3, 0] = 0 := by
  rw [st_3_330]

lemma v1_3_331 : F 1 3 ![3, 3, 1] = 0 := by
  rw [st_3_331]

lemma v1_3_332 : F 1 3 ![3, 3, 2] = 0 := by
  rw [st_3_332]

lemma v1_3_333 : F 1 3 ![3, 3, 3] = 0 := by
  rw [st_3_333]

lemma v1_4_000 : F 1 4 ![0, 0, 0] = 0 := by
  rw [st_4_000]

lemma v1_4_001 : F 1 4 ![0, 0, 1] = 0 := by
  rw [st_4_001]

lemma v1_4_002 : F 1 4 ![0, 0, 2] = 0 := by
  rw [st_4_002]

lemma v1_4_003 : F 1 4 ![0, 0, 3] = 0 := by
  rw [st_4_003]

lemma v1_4_010 : F 1 4 ![0, 1, 0] = 4 := by
  rw [st_4_010]; simp only [v0_4_221, v0_4_222, v0_4_223, v0_4_231, v0_4_232, v0_4_233, v0_4_321, v0_4_322, v0_4_323, v0_4_331, v0_4_332, v0_4_333]

lemma v1_4_011 : F 1 4 ![0, 1, 1] = 0 := by
  rw [st_4_011]

lemma v1_4_012 : F 1 4 ![0, 1, 2] = 6 := by
  rw [st_4_012]; simp only [v0_4_200, v0_4_201, v0_4_203, v0_4_230, v0_4_231, v0_4_233, v0_4_300, v0_4_301, v0_4_303, v0_4_330, v0_4_331, v0_4_333]

lemma v1_4_013 : F 1 4 ![0, 1, 3] = 6 := by
  rw [st_4_013]; simp only [v0_4_200, v0_4_201, v0_4_202, v0_4_220, v0_4_221, v0_4_222, v0_4_300, v0_4_301, v0_4_302, v0_4_320, v0_4_321, v0_4_322]

lemma v1_4_020 : F 1 4 ![0, 2, 0] = 4 := by
  rw [st_4_020]; simp only [v0_4_111, v0_4_112, v0_4_113, v0_4_131, v0_4_132, v0_4_133, v0_4_311, v0_4_312, v0_4_313, v0_4_331, v0_4_332, v0_4_333]

lemma v1_4_021 : F 1 4 ![0, 2, 1] = 6 := by
  rw [st_4_021]; simp only [v0_4_100, v0_4_102, v0_4_103, v0_4_130, v0_4_132, v0_4_133, v0_4_300, v0_4_302, v0_4_303, v0_4_330, v0_4_332, v0_4_333]

lemma v1_4_022 : F 1 4 ![0, 2, 2] = 0 := by
  rw [st_4_022]

lemma v1_4_023 : F 1 4 ![0, 2, 3] = 6 := by
  rw [st_4_023]; simp only [v0_4_100, v0_4_101, v0_4_102, v0_4_110, v0_4_111, v0_4_112, v0_4_300, v0_4_301, v0_4_302, v0_4_310, v0_4_311, v0_4_312]

lemma v1_4_030 : F 1 4 ![0, 3, 0] = 4 := by
  rw [st_4_030]; simp only [v0_4_111, v0_4_112, v0_4_113, v0_4_121, v0_4_122, v0_4_123, v0_4_211, v0_4_212, v0_4_213, v0_4_221, v0_4_222, v0_4_223]

lemma v1_4_031 : F 1 4 ![0, 3, 1] = 6 := by
  rw [st_4_031]; simp only [v0_4_100, v0_4_102, v0_4_103, v0_4_120, v0_4_122, v0_4_123, v0_4_200, v0_4_202, v0_4_203, v0_4_220, v0_4_222, v0_4_223]

lemma v1_4_032 : F 1 4 ![0, 3, 2] = 6 := by
  rw [st_4_032]; simp only [v0_4_100, v0_4_101, v0_4_103, v0_4_110, v0_4_111, v0_4_113, v0_4_200, v0_4_201, v0_4_203, v0_4_210, v0_4_211, v0_4_213]

lemma v1_4_033 : F 1 4 ![0, 3, 3] = 0 := by
  rw [st_4_033]

lemma v1_4_100 : F 1 4 ![1, 0, 0] = 0 := by
  rw [st_4_100]

lemma v1_4_101 : F 1 4 ![1, 0, 1] = 4 := by
  rw [st_4_101]; simp only [v0_4_220, v0_4_222, v0_4_223, v0_4_230, v0_4_232, v0_4_233, v0_4_320, v0_4_322, v0_4_323, v0_4_330, v0_4_332, v0_4_333]

lemma v1_4_102 : F 1 4 ![1, 0, 2] = 6 := by
  rw [st_4_102]; simp only [v0_4_210, v0_4_211, v0_4_213, v0_4_230, v0_4_231, v0_4_233, v0_4_310, v0_4_311, v0_4_313, v0_4_330, v0_4_331, v0_4_333]

lemma v1_4_103 : F 1 4 ![1, 0, 3] = 6 := by
  rw [st_4_103]; simp only [v0_4_210, v0_4_211, v0_4_212, v0_4_220, v0_4_221, v0_4_222, v0_4_310, v0_4_311, v0_4_312, v0_4_320, v0_4_321, v0_4_322]

lemma v1_4_110 : F 1 4 ![1, 1, 0] = 0 := by
  rw [st_4_110]

lemma v1_4_111 : F 1 4 ![1, 1, 1] = 0 := by
  rw [st_4_111]

lemma v1_4_112 : F 1 4 ![1, 1, 2] = 0 := by
  rw [st_4_112]

lemma v1_4_113 : F 1 4 ![1, 1, 3] = 0 := by
  rw [st_4_113]

lemma v1_4_120 : F 1 4 ![1, 2, 0] = 6 := by
  rw [st_4_120]; simp only [v0_4_011, v0_4_012, v0_4_013, v0_4_031, v0_4_032, v0_4_033, v0_4_311, v0_4_312, v0_4_313, v0_4_331, v0_4_332, v0_4_333]

lemma v1_4_121 : F 1 4 ![1, 2, 1] = 4 := by
  rw [st_4_121]; simp only [v0_4_000, v0_4_002, v0_4_003, v0_4_030, v0_4_032, v0_4_033, v0_4_300, v0_4_302, v0_4_303, v0_4_330, v0_4_332, v0_4_333]

lemma v1_4_122 : F 1 4 ![1, 2, 2] = 0 := by
  rw [st_4_122]

lemma v1_4_123 : F 1 4 ![1, 2, 3] = 6 := by
  rw [st_4_123]; simp only [v0_4_000, v0_4_001, v0_4_002, v0_4_010, v0_4_011, v0_4_012, v0_4_300, v0_4_301, v0_4_302, v0_4_310, v0_4_311, v0_4_312]

lemma v1_4_130 : F 1 4 ![1, 3, 0] = 6 := by
  rw [st_4_130]; simp only [v0_4_011, v0_4_012, v0_4_013, v0_4_021, v0_4_022, v0_4_023, v0_4_211, v0_4_212, v0_4_213, v0_4_221, v0_4_222, v0_4_223]

lemma v1_4_131 : F 1 4 ![1, 3, 1] = 4 := by
  rw [st_4_131]; simp only [v0_4_000, v0_4_002, v0_4_003, v0_4_020, v0_4_022, v0_4_023, v0_4_200, v0_4_202, v0_4_203, v0_4_220, v0_4_222, v0_4_223]

lemma v1_4_132 : F 1 4 ![1, 3, 2] = 6 := by
  rw [st_4_132]; simp only [v0_4_000, v0_4_001, v0_4_003, v0_4_010, v0_4_011, v0_4_013, v0_4_200, v0_4_201, v0_4_203, v0_4_210, v0_4_211, v0_4_213]

lemma v1_4_133 : F 1 4 ![1, 3, 3] = 0 := by
  rw [st_4_133]

lemma v1_4_200 : F 1 4 ![2, 0, 0] = 0 := by
  rw [st_4_200]

lemma v1_4_201 : F 1 4 ![2, 0, 1] = 6 := by
  rw [st_4_201]; simp only [v0_4_120, v0_4_122, v0_4_123, v0_4_130, v0_4_132, v0_4_133, v0_4_320, v0_4_322, v0_4_323, v0_4_330, v0_4_332, v0_4_333]

lemma v1_4_202 : F 1 4 ![2, 0, 2] = 4 := by
  rw [st_4_202]; simp only [v0_4_110, v0_4_111, v0_4_113, v0_4_130, v0_4_131, v0_4_133, v0_4_310, v0_4_311, v0_4_313, v0_4_330, v0_4_331, v0_4_333]

lemma v1_4_203 : F 1 4 ![2, 0, 3] = 6 := by
  rw [st_4_203]; simp only [v0_4_110, v0_4_111, v0_4_112, v0_4_120, v0_4_121, v0_4_122, v0_4_310, v0_4_311, v0_4_312, v0_4_320, v0_4_321, v0_4_322]

lemma v1_4_210 : F 1 4 ![2, 1, 0] = 6 := by
  rw [st_4_210]; simp only [v0_4_021, v0_4_022, v0_4_023, v0_4_031, v0_4_032, v0_4_033, v0_4_321, v0_4_322, v0_4_323, v0_4_331, v0_4_332, v0_4_333]

lemma v1_4_211 : F 1 4 ![2, 1, 1] = 0 := by
  rw [st_4_211]

lemma v1_4_212 : F 1 4 ![2, 1, 2] = 4 := by
  rw [st_4_212]; simp only [v0_4_000, v0_4_001, v0_4_003, v0_4_030, v0_4_031, v0_4_033, v0_4_300, v0_4_301, v0_4_303, v0_4_330, v0_4_331, v0_4_333]

lemma v1_4_213 : F 1 4 ![2, 1, 3] = 6 := by
  rw [st_4_213]; simp only [v0_4_000, v0_4_001, v0_4_002, v0_4_020, v0_4_021, v0_4_022, v0_4_300, v0_4_301, v0_4_302, v0_4_320, v0_4_321, v0_4_322]

lemma v1_4_220 : F 1 4 ![2, 2, 0] = 0 := by
  rw [st_4_220]

lemma v1_4_221 : F 1 4 ![2, 2, 1] = 0 := by
  rw [st_4_221]

lemma v1_4_222 : F 1 4 ![2, 2, 2] = 0 := by
  rw [st_4_222]

lemma v1_4_223 : F 1 4 ![2, 2, 3] = 0 := by
  rw [st_4_223]

lemma v1_4_230 : F 1 4 ![2, 3, 0] = 6 := by
  rw [st_4_230]; simp only [v0_4_011, v0_4_012, v0_4_013, v0_4_021, v0_4_022, v0_4_023, v0_4_111, v0_4_112, v0_4_113, v0_4_121, v0_4_122, v0_4_123]

lemma v1_4_231 : F 1 4 ![2, 3, 1] = 6 := by
  rw [st_4_231]; simp only [v0_4_000, v0_4_002, v0_4_003, v0_4_020, v0_4_022, v0_4_023, v0_4_100, v0_4_102, v0_4_103, v0_4_120, v0_4_122, v0_4_123]

lemma v1_4_232 : F 1 4 ![2, 3, 2] = 4 := by
  rw [st_4_232]; simp only [v0_4_000, v0_4_001, v0_4_003, v0_4_010, v0_4_011, v0_4_013, v0_4_100, v0_4_101, v0_4_103, v0_4_110, v0_4_111, v0_4_113]

lemma v1_4_233 : F 1 4 ![2, 3, 3] = 0 := by
  rw [st_4_233]

lemma v1_4_300 : F 1 4 ![3, 0, 0] = 0 := by
  rw [st_4_300]

lemma v1_4_301 : F 1 4 ![3, 0, 1] = 6 := by
  rw [st_4_301]; simp only [v0_4_120, v0_4_122, v0_4_123, v0_4_130, v0_4_132, v0_4_133, v0_4_220, v0_4_222, v0_4_223, v0_4_230, v0_4_232, v0_4_233]

lemma v1_4_302 : F 1 4 ![3, 0, 2] = 6 := by
  rw [st_4_302]; simp only [v0_4_110, v0_4_111, v0_4_113, v0_4_130, v0_4_131, v0_4_133, v0_4_210, v0_4_211, v0_4_213, v0_4_230, v0_4_231, v0_4_233]

lemma v1_4_303 : F 1 4 ![3, 0, 3] = 4 := by
  rw [st_4_303]; simp only [v0_4_110, v0_4_111, v0_4_112, v0_4_120, v0_4_121, v0_4_122, v0_4_210, v0_4_211, v0_4_212, v0_4_220, v0_4_221, v0_4_222]

lemma v1_4_310 : F 1 4 ![3, 1, 0] = 6 := by
  rw [st_4_310]; simp only [v0_4_021, v0_4_022, v0_4_023, v0_4_031, v0_4_032, v0_4_033, v0_4_221, v0_4_222, v0_4_223, v0_4_231, v0_4_232, v0_4_233]

lemma v1_4_311 : F 1 4 ![3, 1, 1] = 0 := by
  rw [st_4_311]

lemma v1_4_312 : F 1 4 ![3, 1, 2] = 6 := by
  rw [st_4_312]; simp only [v0_4_000, v0_4_001, v0_4_003, v0_4_030, v0_4_031, v0_4_033, v0_4_200, v0_4_201, v0_4_203, v0_4_230, v0_4_231, v0_4_233]

lemma v1_4_313 : F 1 4 ![3, 1, 3] = 4 := by
  rw [st_4_313]; simp only [v0_4_000, v0_4_001, v0_4_002, v0_4_020, v0_4_021, v0_4_022, v0_4_200, v0_4_201, v0_4_202, v0_4_220, v0_4_221, v0_4_222]

lemma v1_4_320 : F 1 4 ![3, 2, 0] = 6 := by
  rw [st_4_320]; simp only [v0_4_011, v0_4_012, v0_4_013, v0_4_031, v0_4_032, v0_4_033, v0_4_111, v0_4_112, v0_4_113, v0_4_131, v0_4_132, v0_4_133]

lemma v1_4_321 : F 1 4 ![3, 2, 1] = 6 := by
  rw [st_4_321]; simp only [v0_4_000, v0_4_002, v0_4_003, v0_4_030, v0_4_032, v0_4_033, v0_4_100, v0_4_102, v0_4_103, v0_4_130, v0_4_132, v0_4_133]

lemma v1_4_322 : F 1 4 ![3, 2, 2] = 0 := by
  rw [st_4_322]

lemma v1_4_323 : F 1 4 ![3, 2, 3] = 4 := by
  rw [st_4_323]; simp only [v0_4_000, v0_4_001, v0_4_002, v0_4_010, v0_4_011, v0_4_012, v0_4_100, v0_4_101, v0_4_102, v0_4_110, v0_4_111, v0_4_112]

lemma v1_4_330 : F 1 4 ![3, 3, 0] = 0 := by
  rw [st_4_330]

lemma v1_4_331 : F 1 4 ![3, 3, 1] = 0 := by
  rw [st_4_331]

lemma v1_4_332 : F 1 4 ![3, 3, 2] = 0 := by
  rw [st_4_332]

lemma v1_4_333 : F 1 4 ![3, 3, 3] = 0 := by
  rw [st_4_333]

lemma v2_0_000 : F 2 0 ![0, 0, 0] = 0 := by
  rw [st_0_000]

lemma v2_0_001 : F 2 0 ![0, 0, 1] = 0 := by
  rw [st_0_001]

lemma v2_0_002 : F 2 0 ![0, 0, 2] = 0 := by
  rw [st_0_002]

lemma v2_0_003 : F 2 0 ![0, 0, 3] = 0 := by
  rw [st_0_003]

lemma v2_0_010 : F 2 0 ![0, 1, 0] = 10 := by
  rw [st_0_010]; simp only [v1_2_221, v1_2_222, v1_2_223, v1_2_231, v1_2_232, v1_2_233, v1_2_321, v1_2_322, v1_2_323, v1_2_331, v1_2_332, v1_2_333]

lemma v2_0_011 : F 2 0 ![0, 1, 1] = 0 := by
  rw [st_0_011]

lemma v2_0_012 : F 2 0 ![0, 1, 2] = 34 := by
  rw [st_0_012]; simp only [v1_3_200, v1_3_201, v1_3_203, v1_3_230, v1_3_231, v1_3_233, v1_3_300, v1_3_301, v1_3_303, v1_3_330, v1_3_331, v1_3_333]

lemma v2_0_013 : F 2 0 ![0, 1, 3] = 0 := by
  rw [st_0_013]

lemma v2_0_020 : F 2 0 ![0, 2, 0] = 0 := by
  rw [st_0_020]

lemma v2_0_021 : F 2 0 ![0, 2, 1] = 0 := by
  rw [st_0_021]

lemma v2_0_022 : F 2 0 ![0, 2, 2] = 0 := by
  rw [st_0_022]

lemma v2_0_023 : F 2 0 ![0, 2, 3] = 0 := by
  rw [st_0_023]

lemma v2_0_030 : F 2 0 ![0, 3, 0] = 0 := by
  rw [st_0_030]

lemma v2_0_031 : F 2 0 ![0, 3, 1] = 0 := by
  rw [st_0_031]

lemma v2_0_032 : F 2 0 ![0, 3, 2] = 0 := by
  rw [st_0_032]

lemma v2_0_033 : F 2 0 ![0, 3, 3] = 0 := by
  rw [st_0_033]

lemma v2_0_100 : F 2 0 ![1, 0, 0] = 0 := by
  rw [st_0_100]

lemma v2_0_101 : F 2 0 ![1, 0, 1] = 0 := by
  rw [st_0_101]

lemma v2_0_102 : F 2 0 ![1, 0, 2] = 0 := by
  rw [st_0_102]

lemma v2_0_103 : F 2 0 ![1, 0, 3] = 0 := by
  rw [st_0_103]

lemma v2_0_110 : F 2 0 ![1, 1, 0] = 0 := by
  rw [st_0_110]

lemma v2_0_111 : F 2 0 ![1, 1, 1] = 0 := by
  rw [st_0_111]

lemma v2_0_112 : F 2 0 ![1, 1, 2] = 0 := by
  rw [st_0_112]

lemma v2_0_113 : F 2 0 ![1, 1, 3] = 0 := by
  rw [st_0_113]

lemma v2_0_120 : F 2 0 ![1, 2, 0] = 0 := by
  rw [st_0_120]

lemma v2_0_121 : F 2 0 ![1, 2, 1] = 0 := by
  rw [st_0_121]

lemma v2_0_122 : F 2 0 ![1, 2, 2] = 0 := by
  rw [st_0_122]

lemma v2_0_123 : F 2 0 ![1, 2, 3] = 0 := by
  rw [st_0_123]

lemma v2_0_130 : F 2 0 ![1, 3, 0] = 0 := by
  rw [st_0_130]

lemma v2_0_131 : F 2 0 ![1, 3, 1] = 0 := by
  rw [st_0_131]

lemma v2_0_132 : F 2 0 ![1, 3, 2] = 0 := by
  rw [st_0_132]

lemma v2_0_133 : F 2 0 ![1, 3, 3] = 0 := by
  rw [st_0_133]

lemma v2_0_200 : F 2 0 ![2, 0, 0] = 0 := by
  rw [st_0_200]

lemma v2_0_201 : F 2 0 ![2, 0, 1] = 0 := by
  rw [st_0_201]

lemma v2_0_202 : F 2 0 ![2, 0, 2] = 0 := by
  rw [st_0_202]

lemma v2_0_203 : F 2 0 ![2, 0, 3] = 0 := by
  rw [st_0_203]

lemma v2_0_210 : F 2 0 ![2, 1, 0] = 0 := by
  rw [st_0_210]

lemma v2_0_211 : F 2 0 ![2, 1, 1] = 0 := by
  rw [st_0_211]

lemma v2_0_212 : F 2 0 ![2, 1, 2] = 0 := by
  rw [st_0_212]

lemma v2_0_213 : F 2 0 ![2, 1, 3] = 0 := by
  rw [st_0_213]

lemma v2_0_220 : F 2 0 ![2, 2, 0] = 0 := by
  rw [st_0_220]

lemma v2_0_221 : F 2 0 ![2, 2, 1] = 0 := by
  rw [st_0_221]

lemma v2_0_222 : F 2 0 ![2, 2, 2] = 0 := by
  rw [st_0_222]

lemma v2_0_223 : F 2 0 ![2, 2, 3] = 0 := by
  rw [st_0_223]

lemma v2_0_230 : F 2 0 ![2, 3, 0] = 0 := by
  rw [st_0_230]

lemma v2_0_231 : F 2 0 ![2, 3, 1] = 0 := by
  rw [st_0_231]

lemma v2_0_232 : F 2 0 ![2, 3, 2] = 0 := by
  rw [st_0_232]

lemma v2_0_233 : F 2 0 ![2, 3, 3] = 0 := by
  rw [st_0_233]

lemma v2_0_300 : F 2 0 ![3, 0, 0] = 0 := by
  rw [st_0_300]

lemma v2_0_301 : F 2 0 ![3, 0, 1] = 0 := by
  rw [st_0_301]

lemma v2_0_302 : F 2 0 ![3, 0, 2] = 0 := by
  rw [st_0_302]

lemma v2_0_303 : F 2 0 ![3, 0, 3] = 0 := by
  rw [st_0_303]

lemma v2_0_310 : F 2 0 ![3, 1, 0] = 0 := by
  rw [st_0_310]

lemma v2_0_311 : F 2 0 ![3, 1, 1] = 0 := by
  rw [st_0_311]

lemma v2_0_312 : F 2 0 ![3, 1, 2] = 0 := by
  rw [st_0_312]

lemma v2_0_313 : F 2 0 ![3, 1, 3] = 0 := by
  rw [st_0_313]

lemma v2_0_320 : F 2 0 ![3, 2, 0] = 0 := by
  rw [st_0_320]

lemma v2_0_321 : F 2 0 ![3, 2, 1] = 0 := by
  rw [st_0_321]

lemma v2_0_322 : F 2 0 ![3, 2, 2] = 0 := by
  rw [st_0_322]

lemma v2_0_323 : F 2 0 ![3, 2, 3] = 0 := by
  rw [st_0_323]

lemma v2_0_330 : F 2 0 ![3, 3, 0] = 0 := by
  rw [st_0_330]

lemma v2_0_331 : F 2 0 ![3, 3, 1] = 0 := by
  rw [st_0_331]

lemma v2_0_332 : F 2 0 ![3, 3, 2] = 0 := by
  rw [st_0_332]

lemma v2_0_333 : F 2 0 ![3, 3, 3] = 0 := by
  rw [st_0_333]

lemma v2_1_000 : F 2 1 ![0, 0, 0] = 0 := by
  rw [st_1_000]

lemma v2_1_001 : F 2 1 ![0, 0, 1] = 0 := by
  rw [st_1_001]

lemma v2_1_002 : F 2 1 ![0, 0, 2] = 0 := by
  rw [st_1_002]

lemma v2_1_003 : F 2 1 ![0, 0, 3] = 0 := by
  rw [st_1_003]

lemma v2_1_010 : F 2 1 ![0, 1, 0] = 10 := by
  rw [st_1_010]; simp only [v1_2_221, v1_2_222, v1_2_223, v1_2_231, v1_2_232, v1_2_233, v1_2_321, v1_2_322, v1_2_323, v1_2_331, v1_2_332, v1_2_333]

lemma v2_1_011 : F 2 1 ![0, 1, 1] = 0 := by
  rw [st_1_011]

lemma v2_1_012 : F 2 1 ![0, 1, 2] = 34 := by
  rw [st_1_012]; simp only [v1_3_200, v1_3_201, v1_3_203, v1_3_230, v1_3_231, v1_3_233, v1_3_300, v1_3_301, v1_3_303, v1_3_330, v1_3_331, v1_3_333]

lemma v2_1_013 : F 2 1 ![0, 1, 3] = 0 := by
  rw [st_1_013]

lemma v2_1_020 : F 2 1 ![0, 2, 0] = 0 := by
  rw [st_1_020]

lemma v2_1_021 : F 2 1 ![0, 2, 1] = 0 := by
  rw [st_1_021]

lemma v2_1_022 : F 2 1 ![0, 2, 2] = 0 := by
  rw [st_1_022]

lemma v2_1_023 : F 2 1 ![0, 2, 3] = 0 := by
  rw [st_1_023]

lemma v2_1_030 : F 2 1 ![0, 3, 0] = 0 := by
  rw [st_1_030]

lemma v2_1_031 : F 2 1 ![0, 3, 1] = 0 := by
  rw [st_1_031]

lemma v2_1_032 : F 2 1 ![0, 3, 2] = 0 := by
  rw [st_1_032]

lemma v2_1_033 : F 2 1 ![0, 3, 3] = 0 := by
  rw [st_1_033]

lemma v2_1_100 : F 2 1 ![1, 0, 0] = 0 := by
  rw [st_1_100]

lemma v2_1_101 : F 2 1 ![1, 0, 1] = 10 := by
  rw [st_1_101]; simp only [v1_2_220, v1_2_222, v1_2_223, v1_2_230, v1_2_232, v1_2_233, v1_2_320, v1_2_322, v1_2_323, v1_2_330, v1_2_332, v1_2_333]

lemma v2_1_102 : F 2 1 ![1, 0, 2] = 34 := by
  rw [st_1_102]; simp only [v1_3_210, v1_3_211, v1_3_213, v1_3_230, v1_3_231, v1_3_233, v1_3_310, v1_3_311, v1_3_313, v1_3_330, v1_3_331, v1_3_333]

lemma v2_1_103 : F 2 1 ![1, 0, 3] = 0 := by
  rw [st_1_103]

lemma v2_1_110 : F 2 1 ![1, 1, 0] = 0 := by
  rw [st_1_110]

lemma v2_1_111 : F 2 1 ![1, 1, 1] = 0 := by
  rw [st_1_111]

lemma v2_1_112 : F 2 1 ![1, 1, 2] = 0 := by
  rw [st_1_112]

lemma v2_1_113 : F 2 1 ![1, 1, 3] = 0 := by
  rw [st_1_113]

lemma v2_1_120 : F 2 1 ![1, 2, 0] = 34 := by
  rw [st_1_120]; simp only [v1_3_011, v1_3_012, v1_3_013, v1_3_031, v1_3_032, v1_3_033, v1_3_311, v1_3_312, v1_3_313, v1_3_331, v1_3_332, v1_3_333]

lemma v2_1_121 : F 2 1 ![1, 2, 1] = 20 := by
  rw [st_1_121]; simp only [v1_3_000, v1_3_002, v1_3_003, v1_3_030, v1_3_032, v1_3_033, v1_3_300, v1_3_302, v1_3_303, v1_3_330, v1_3_332, v1_3_333]

lemma v2_1_122 : F 2 1 ![1, 2, 2] = 0 := by
  rw [st_1_122]

lemma v2_1_123 : F 2 1 ![1, 2, 3] = 34 := by
  rw [st_1_123]; simp only [v1_4_000, v1_4_001, v1_4_002, v1_4_010, v1_4_011, v1_4_012, v1_4_300, v1_4_301, v1_4_302, v1_4_310, v1_4_311, v1_4_312]

lemma v2_1_130 : F 2 1 ![1, 3, 0] = 0 := by
  rw [st_1_130]

lemma v2_1_131 : F 2 1 ![1, 3, 1] = 0 := by
  rw [st_1_131]

lemma v2_1_132 : F 2 1 ![1, 3, 2] = 0 := by
  rw [st_1_132]

lemma v2_1_133 : F 2 1 ![1, 3, 3] = 0 := by
  rw [st_1_133]

lemma v2_1_200 : F 2 1 ![2, 0, 0] = 0 := by
  rw [st_1_200]

lemma v2_1_201 : F 2 1 ![2, 0, 1] = 0 := by
  rw [st_1_201]

lemma v2_1_202 : F 2 1 ![2, 0, 2] = 0 := by
  rw [st_1_202]

lemma v2_1_203 : F 2 1 ![2, 0, 3] = 0 := by
  rw [st_1_203]

lemma v2_1_210 : F 2 1 ![2, 1, 0] = 0 := by
  rw [st_1_210]

lemma v2_1_211 : F 2 1 ![2, 1, 1] = 0 := by
  rw [st_1_211]

lemma v2_1_212 : F 2 1 ![2, 1, 2] = 0 := by
  rw [st_1_212]

lemma v2_1_213 : F 2 1 ![2, 1, 3] = 0 := by
  rw [st_1_213]

lemma v2_1_220 : F 2 1 ![2, 2, 0] = 0 := by
  rw [st_1_220]

lemma v2_1_221 : F 2 1 ![2, 2, 1] = 0 := by
  rw [st_1_221]

lemma v2_1_222 : F 2 1 ![2, 2, 2] = 0 := by
  rw [st_1_222]

lemma v2_1_223 : F 2 1 ![2, 2, 3] = 0 := by
  rw [st_1_223]

lemma v2_1_230 : F 2 1 ![2, 3, 0] = 0 := by
  rw [st_1_230]

lemma v2_1_231 : F 2 1 ![2, 3, 1] = 0 := by
  rw [st_1_231]

lemma v2_1_232 : F 2 1 ![2, 3, 2] = 0 := by
  rw [st_1_232]

lemma v2_1_233 : F 2 1 ![2, 3, 3] = 0 := by
  rw [st_1_233]

lemma v2_1_300 : F 2 1 ![3, 0, 0] = 0 := by
  rw [st_1_300]

lemma v2_1_301 : F 2 1 ![3, 0, 1] = 0 := by
  rw [st_1_301]

lemma v2_1_302 : F 2 1 ![3, 0, 2] = 0 := by
  rw [st_1_302]

lemma v2_1_303 : F 2 1 ![3, 0, 3] = 0 := by
  rw [st_1_303]

lemma v2_1_310 : F 2 1 ![3, 1, 0] = 0 := by
  rw [st_1_310]

lemma v2_1_311 : F 2 1 ![3, 1, 1] = 0 := by
  rw [st_1_311]

lemma v2_1_312 : F 2 1 ![3, 1, 2] = 0 := by
  rw [st_1_312]

lemma v2_1_313 : F 2 1 ![3, 1, 3] = 0 := by
  rw [st_1_313]

lemma v2_1_320 : F 2 1 ![3, 2, 0] = 0 := by
  rw [st_1_320]

lemma v2_1_321 : F 2 1 ![3, 2, 1] = 0 := by
  rw [st_1_321]

lemma v2_1_322 : F 2 1 ![3, 2, 2] = 0 := by
  rw [st_1_322]

lemma v2_1_323 : F 2 1 ![3, 2, 3] = 0 := by
  rw [st_1_323]

lemma v2_1_330 : F 2 1 ![3, 3, 0] = 0 := by
  rw [st_1_330]

lemma v2_1_331 : F 2 1 ![3, 3, 1] = 0 := by
  rw [st_1_331]

lemma v2_1_332 : F 2 1 ![3, 3, 2] = 0 := by
  rw [st_1_332]

lemma v2_1_333 : F 2 1 ![3, 3, 3] = 0 := by
  rw [st_1_333]

lemma v2_2_000 : F 2 2 ![0, 0, 0] = 0 := by
  rw [st_2_000]

lemma v2_2_001 : F 2 2 ![0, 0, 1] = 0 := by
  rw [st_2_001]

lemma v2_2_002 : F 2 2 ![0, 0, 2] = 0 := by
  rw [st_2_002]

lemma v2_2_003 : F 2 2 ![0, 0, 3] = 0 := by
  rw [st_2_003]

lemma v2_2_010 : F 2 2 ![0, 1, 0] = 10 := by
  rw [st_2_010]; simp only [v1_2_221, v1_2_222, v1_2_223, v1_2_231, v1_2_232, v1_2_233, v1_2_321, v1_2_322, v1_2_323, v1_2_331, v1_2_332, v1_2_333]

lemma v2_2_011 : F 2 2 ![0, 1, 1] = 0 := by
  rw [st_2_011]

lemma v2_2_012 : F 2 2 ![0, 1, 2] = 34 := by
  rw [st_2_012]; simp only [v1_3_200, v1_3_201, v1_3_203, v1_3_230, v1_3_231, v1_3_233, v1_3_300, v1_3_301, v1_3_303, v1_3_330, v1_3_331, v1_3_333]

lemma v2_2_013 : F 2 2 ![0, 1, 3] = 0 := by
  rw [st_2_013]

lemma v2_2_020 : F 2 2 ![0, 2, 0] = 20 := by
  rw [st_2_020]; simp only [v1_3_111, v1_3_112, v1_3_113, v1_3_131, v1_3_132, v1_3_133, v1_3_311, v1_3_312, v1_3_313, v1_3_331, v1_3_332, v1_3_333]

lemma v2_2_021 : F 2 2 ![0, 2, 1] = 34 := by
  rw [st_2_021]; simp only [v1_3_100, v1_3_102, v1_3_103, v1_3_130, v1_3_132, v1_3_133, v1_3_300, v1_3_302, v1_3_303, v1_3_330, v1_3_332, v1_3_333]

lemma v2_2_022 : F 2 2 ![0, 2, 2] = 0 := by
  rw [st_2_022]

lemma v2_2_023 : F 2 2 ![0, 2, 3] = 34 := by
  rw [st_2_023]; simp only [v1_4_100, v1_4_101, v1_4_102, v1_4_110, v1_4_111, v1_4_112, v1_4_300, v1_4_301, v1_4_302, v1_4_310, v1_4_311, v1_4_312]

lemma v2_2_030 : F 2 2 ![0, 3, 0] = 0 := by
  rw [st_2_030]

lemma v2_2_031 : F 2 2 ![0, 3, 1] = 0 := by
  rw [st_2_031]

lemma v2_2_032 : F 2 2 ![0, 3, 2] = 0 := by
  rw [st_2_032]

lemma v2_2_033 : F 2 2 ![0, 3, 3] = 0 := by
  rw [st_2_033]

lemma v2_2_100 : F 2 2 ![1, 0, 0] = 0 := by
  rw [st_2_100]

lemma v2_2_101 : F 2 2 ![1, 0, 1] = 10 := by
  rw [st_2_101]; simp only [v1_2_220, v1_2_222, v1_2_223, v1_2_230, v1_2_232, v1_2_233, v1_2_320, v1_2_322, v1_2_323, v1_2_330, v1_2_332, v1_2_333]

lemma v2_2_102 : F 2 2 ![1, 0, 2] = 34 := by
  rw [st_2_102]; simp only [v1_3_210, v1_3_211, v1_3_213, v1_3_230, v1_3_231, v1_3_233, v1_3_310, v1_3_311, v1_3_313, v1_3_330, v1_3_331, v1_3_333]

lemma v2_2_103 : F 2 2 ![1, 0, 3] = 0 := by
  rw [st_2_103]

lemma v2_2_110 : F 2 2 ![1, 1, 0] = 0 := by
  rw [st_2_110]

lemma v2_2_111 : F 2 2 ![1, 1, 1] = 0 := by
  rw [st_2_111]

lemma v2_2_112 : F 2 2 ![1, 1, 2] = 0 := by
  rw [st_2_112]

lemma v2_2_113 : F 2 2 ![1, 1, 3] = 0 := by
  rw [st_2_113]

lemma v2_2_120 : F 2 2 ![1, 2, 0] = 34 := by
  rw [st_2_120]; simp only [v1_3_011, v1_3_012, v1_3_013, v1_3_031, v1_3_032, v1_3_033, v1_3_311, v1_3_312, v1_3_313, v1_3_331, v1_3_332, v1_3_333]

lemma v2_2_121 : F 2 2 ![1, 2, 1] = 20 := by
  rw [st_2_121]; simp only [v1_3_000, v1_3_002, v1_3_003, v1_3_030, v1_3_032, v1_3_033, v1_3_300, v1_3_302, v1_3_303, v1_3_330, v1_3_332, v1_3_333]

lemma v2_2_122 : F 2 2 ![1, 2, 2] = 0 := by
  rw [st_2_122]

lemma v2_2_123 : F 2 2 ![1, 2, 3] = 34 := by
  rw [st_2_123]; simp only [v1_4_000, v1_4_001, v1_4_002, v1_4_010, v1_4_011, v1_4_012, v1_4_300, v1_4_301, v1_4_302, v1_4_310, v1_4_311, v1_4_312]

lemma v2_2_130 : F 2 2 ![1, 3, 0] = 0 := by
  rw [st_2_130]

lemma v2_2_131 : F 2 2 ![1, 3, 1] = 0 := by
  rw [st_2_131]

lemma v2_2_132 : F 2 2 ![1, 3, 2] = 0 := by
  rw [st_2_132]

lemma v2_2_133 : F 2 2 ![1, 3, 3] = 0 := by
  rw [st_2_133]

lemma v2_2_200 : F 2 2 ![2, 0, 0] = 0 := by
  rw [st_2_200]

lemma v2_2_201 : F 2 2 ![2, 0, 1] = 34 := by
  rw [st_2_201]; simp only [v1_3_120, v1_3_122, v1_3_123, v1_3_130, v1_3_132, v1_3_133, v1_3_320, v1_3_322, v1_3_323, v1_3_330, v1_3_332, v1_3_333]

lemma v2_2_202 : F 2 2 ![2, 0, 2] = 20 := by
  rw [st_2_202]; simp only [v1_3_110, v1_3_111, v1_3_113, v1_3_130, v1_3_131, v1_3_133, v1_3_310, v1_3_311, v1_3_313, v1_3_330, v1_3_331, v1_3_333]

lemma v2_2_203 : F 2 2 ![2, 0, 3] = 34 := by
  rw [st_2_203]; simp only [v1_4_110, v1_4_111, v1_4_112, v1_4_120, v1_4_121, v1_4_122, v1_4_310, v1_4_311, v1_4_312, v1_4_320, v1_4_321, v1_4_322]

lemma v2_2_210 : F 2 2 ![2, 1, 0] = 34 := by
  rw [st_2_210]; simp only [v1_3_021, v1_3_022, v1_3_023, v1_3_031, v1_3_032, v1_3_033, v1_3_321, v1_3_322, v1_3_323, v1_3_331, v1_3_332, v1_3_333]

lemma v2_2_211 : F 2 2 ![2, 1, 1] = 0 := by
  rw [st_2_211]

lemma v2_2_212 : F 2 2 ![2, 1, 2] = 20 := by
  rw [st_2_212]; simp only [v1_3_000, v1_3_001, v1_3_003, v1_3_030, v1_3_031, v1_3_033, v1_3_300, v1_3_301, v1_3_303, v1_3_330, v1_3_331, v1_3_333]

lemma v2_2_213 : F 2 2 ![2, 1, 3] = 34 := by
  rw [st_2_213]; simp only [v1_4_000, v1_4_001, v1_4_002, v1_4_020, v1_4_021, v1_4_022, v1_4_300, v1_4_301, v1_4_302, v1_4_320, v1_4_321, v1_4_322]

lemma v2_2_220 : F 2 2 ![2, 2, 0] = 0 := by
  rw [st_2_220]

lemma v2_2_221 : F 2 2 ![2, 2, 1] = 0 := by
  rw [st_2_221]

lemma v2_2_222 : F 2 2 ![2, 2, 2] = 0 := by
  rw [st_2_222]

lemma v2_2_223 : F 2 2 ![2, 2, 3] = 0 := by
  rw [st_2_223]

lemma v2_2_230 : F 2 2 ![2, 3, 0] = 34 := by
  rw [st_2_230]; simp only [v1_4_011, v1_4_012, v1_4_013, v1_4_021, v1_4_022, v1_4_023, v1_4_111, v1_4_112, v1_4_113, v1_4_121, v1_4_122, v1_4_123]

lemma v2_2_231 : F 2 2 ![2, 3, 1] = 34 := by
  rw [st_2_231]; simp only [v1_4_000, v1_4_002, v1_4_003, v1_4_020, v1_4_022, v1_4_023, v1_4_100, v1_4_102, v1_4_103, v1_4_120, v1_4_122, v1_4_123]

lemma v2_2_232 : F 2 2 ![2, 3, 2] = 20 := by
  rw [st_2_232]; simp only [v1_4_000, v1_4_001, v1_4_003, v1_4_010, v1_4_011, v1_4_013, v1_4_100, v1_4_101, v1_4_103, v1_4_110, v1_4_111, v1_4_113]

lemma v2_2_233 : F 2 2 ![2, 3, 3] = 0 := by
  rw [st_2_233]

lemma v2_2_300 : F 2 2 ![3, 0, 0] = 0 := by
  rw [st_2_300]

lemma v2_2_301 : F 2 2 ![3, 0, 1] = 0 := by
  rw [st_2_301]

lemma v2_2_302 : F 2 2 ![3, 0, 2] = 0 := by
  rw [st_2_302]

lemma v2_2_303 : F 2 2 ![3, 0, 3] = 0 := by
  rw [st_2_303]

lemma v2_2_310 : F 2 2 ![3, 1, 0] = 0 := by
  rw [st_2_310]

lemma v2_2_311 : F 2 2 ![3, 1, 1] = 0 := by
  rw [st_2_311]

lemma v2_2_312 : F 2 2 ![3, 1, 2] = 0 := by
  rw [st_2_312]

lemma v2_2_313 : F 2 2 ![3, 1, 3] = 0 := by
  rw [st_2_313]

lemma v2_2_320 : F 2 2 ![3, 2, 0] = 0 := by
  rw [st_2_320]

lemma v2_2_321 : F 2 2 ![3, 2, 1] = 0 := by
  rw [st_2_321]

lemma v2_2_322 : F 2 2 ![3, 2, 2] = 0 := by
  rw [st_2_322]

lemma v2_2_323 : F 2 2 ![3, 2, 3] = 0 := by
  rw [st_2_323]

lemma v2_2_330 : F 2 2 ![3, 3, 0] = 0 := by
  rw [st_2_330]

lemma v2_2_331 : F 2 2 ![3, 3, 1] = 0 := by
  rw [st_2_331]

lemma v2_2_332 : F 2 2 ![3, 3, 2] = 0 := by
  rw [st_2_332]

lemma v2_2_333 : F 2 2 ![3, 3, 3] = 0 := by
  rw [st_2_333]

lemma v2_3_000 : F 2 3 ![0, 0, 0] = 0 := by
  rw [st_3_000]

lemma v2_3_001 : F 2 3 ![0, 0, 1] = 0 := by
  rw [st_3_001]

lemma v2_3_002 : F 2 3 ![0, 0, 2] = 0 := by
  rw [st_3_002]

lemma v2_3_003 : F 2 3 ![0, 0, 3] = 0 := by
  rw [st_3_003]

lemma v2_3_010 : F 2 3 ![0, 1, 0] = 20 := by
  rw [st_3_010]; simp only [v1_3_221, v1_3_222, v1_3_223, v1_3_231, v1_3_232, v1_3_233, v1_3_321, v1_3_322, v1_3_323, v1_3_331, v1_3_332, v1_3_333]

lemma v2_3_011 : F 2 3 ![0, 1, 1] = 0 := by
  rw [st_3_011]

lemma v2_3_012 : F 2 3 ![0, 1, 2] = 34 := by
  rw [st_3_012]; simp only [v1_3_200, v1_3_201, v1_3_203, v1_3_230, v1_3_231, v1_3_233, v1_3_300, v1_3_301, v1_3_303, v1_3_330, v1_3_331, v1_3_333]

lemma v2_3_013 : F 2 3 ![0, 1, 3] = 34 := by
  rw [st_3_013]; simp only [v1_4_200, v1_4_201, v1_4_202, v1_4_220, v1_4_221, v1_4_222, v1_4_300, v1_4_301, v1_4_302, v1_4_320, v1_4_321, v1_4_322]

lemma v2_3_020 : F 2 3 ![0, 2, 0] = 20 := by
  rw [st_3_020]; simp only [v1_3_111, v1_3_112, v1_3_113, v1_3_131, v1_3_132, v1_3_133, v1_3_311, v1_3_312, v1_3_313, v1_3_331, v1_3_332, v1_3_333]

lemma v2_3_021 : F 2 3 ![0, 2, 1] = 34 := by
  rw [st_3_021]; simp only [v1_3_100, v1_3_102, v1_3_103, v1_3_130, v1_3_132, v1_3_133, v1_3_300, v1_3_302, v1_3_303, v1_3_330, v1_3_332, v1_3_333]

lemma v2_3_022 : F 2 3 ![0, 2, 2] = 0 := by
  rw [st_3_022]

lemma v2_3_023 : F 2 3 ![0, 2, 3] = 34 := by
  rw [st_3_023]; simp only [v1_4_100, v1_4_101, v1_4_102, v1_4_110, v1_4_111, v1_4_112, v1_4_300, v1_4_301, v1_4_302, v1_4_310, v1_4_311, v1_4_312]

lemma v2_3_030 : F 2 3 ![0, 3, 0] = 20 := by
  rw [st_3_030]; simp only [v1_4_111, v1_4_112, v1_4_113, v1_4_121, v1_4_122, v1_4_123, v1_4_211, v1_4_212, v1_4_213, v1_4_221, v1_4_222, v1_4_223]

lemma v2_3_031 : F 2 3 ![0, 3, 1] = 34 := by
  rw [st_3_031]; simp only [v1_4_100, v1_4_102, v1_4_103, v1_4_120, v1_4_122, v1_4_123, v1_4_200, v1_4_202, v1_4_203, v1_4_220, v1_4_222, v1_4_223]

lemma v2_3_032 : F 2 3 ![0, 3, 2] = 34 := by
  rw [st_3_032]; simp only [v1_4_100, v1_4_101, v1_4_103, v1_4_110, v1_4_111, v1_4_113, v1_4_200, v1_4_201, v1_4_203, v1_4_210, v1_4_211, v1_4_213]

lemma v2_3_033 : F 2 3 ![0, 3, 3] = 0 := by
  rw [st_3_033]

lemma v2_3_100 : F 2 3 ![1, 0, 0] = 0 := by
  rw [st_3_100]

lemma v2_3_101 : F 2 3 ![1, 0, 1] = 20 := by
  rw [st_3_101]; simp only [v1_3_220, v1_3_222, v1_3_223, v1_3_230, v1_3_232, v1_3_233, v1_3_320, v1_3_322, v1_3_323, v1_3_330, v1_3_332, v1_3_333]

lemma v2_3_102 : F 2 3 ![1, 0, 2] = 34 := by
  rw [st_3_102]; simp only [v1_3_210, v1_3_211, v1_3_213, v1_3_230, v1_3_231, v1_3_233, v1_3_310, v1_3_311, v1_3_313, v1_3_330, v1_3_331, v1_3_333]

lemma v2_3_103 : F 2 3 ![1, 0, 3] = 34 := by
  rw [st_3_103]; simp only [v1_4_210, v1_4_211, v1_4_212, v1_4_220, v1_4_221, v1_4_222, v1_4_310, v1_4_311, v1_4_312, v1_4_320, v1_4_321, v1_4_322]

lemma v2_3_110 : F 2 3 ![1, 1, 0] = 0 := by
  rw [st_3_110]

lemma v2_3_111 : F 2 3 ![1, 1, 1] = 0 := by
  rw [st_3_111]

lemma v2_3_112 : F 2 3 ![1, 1, 2] = 0 := by
  rw [st_3_112]

lemma v2_3_113 : F 2 3 ![1, 1, 3] = 0 := by
  rw [st_3_113]

lemma v2_3_120 : F 2 3 ![1, 2, 0] = 34 := by
  rw [st_3_120]; simp only [v1_3_011, v1_3_012, v1_3_013, v1_3_031, v1_3_032, v1_3_033, v1_3_311, v1_3_312, v1_3_313, v1_3_331, v1_3_332, v1_3_333]

lemma v2_3_121 : F 2 3 ![1, 2, 1] = 20 := by
  rw [st_3_121]; simp only [v1_3_000, v1_3_002, v1_3_003, v1_3_030, v1_3_032, v1_3_033, v1_3_300, v1_3_302, v1_3_303, v1_3_330, v1_3_332, v1_3_333]

lemma v2_3_122 : F 2 3 ![1, 2, 2] = 0 := by
  rw [st_3_122]

lemma v2_3_123 : F 2 3 ![1, 2, 3] = 34 := by
  rw [st_3_123]; simp only [v1_4_000, v1_4_001, v1_4_002, v1_4_010, v1_4_011, v1_4_012, v1_4_300, v1_4_301, v1_4_302, v1_4_310, v1_4_311, v1_4_312]

lemma v2_3_130 : F 2 3 ![1, 3, 0] = 34 := by
  rw [st_3_130]; simp only [v1_4_011, v1_4_012, v1_4_013, v1_4_021, v1_4_022, v1_4_023, v1_4_211, v1_4_212, v1_4_213, v1_4_221, v1_4_222, v1_4_223]

lemma v2_3_131 : F 2 3 ![1, 3, 1] = 20 := by
  rw [st_3_131]; simp only [v1_4_000, v1_4_002, v1_4_003, v1_4_020, v1_4_022, v1_4_023, v1_4_200, v1_4_202, v1_4_203, v1_4_220, v1_4_222, v1_4_223]

lemma v2_3_132 : F 2 3 ![1, 3, 2] = 34 := by
  rw [st_3_132]; simp only [v1_4_000, v1_4_001, v1_4_003, v1_4_010, v1_4_011, v1_4_013, v1_4_200, v1_4_201, v1_4_203, v1_4_210, v1_4_211, v1_4_213]

lemma v2_3_133 : F 2 3 ![1, 3, 3] = 0 := by
  rw [st_3_133]

lemma v2_3_200 : F 2 3 ![2, 0, 0] = 0 := by
  rw [st_3_200]

lemma v2_3_201 : F 2 3 ![2, 0, 1] = 34 := by
  rw [st_3_201]; simp only [v1_3_120, v1_3_122, v1_3_123, v1_3_130, v1_3_132, v1_3_133, v1_3_320, v1_3_322, v1_3_323, v1_3_330, v1_3_332, v1_3_333]

lemma v2_3_202 : F 2 3 ![2, 0, 2] = 20 := by
  rw [st_3_202]; simp only [v1_3_110, v1_3_111, v1_3_113, v1_3_130, v1_3_131, v1_3_133, v1_3_310, v1_3_311, v1_3_313, v1_3_330, v1_3_331, v1_3_333]

lemma v2_3_203 : F 2 3 ![2, 0, 3] = 34 := by
  rw [st_3_203]; simp only [v1_4_110, v1_4_111, v1_4_112, v1_4_120, v1_4_121, v1_4_122, v1_4_310, v1_4_311, v1_4_312, v1_4_320, v1_4_321, v1_4_322]

lemma v2_3_210 : F 2 3 ![2, 1, 0] = 34 := by
  rw [st_3_210]; simp only [v1_3_021, v1_3_022, v1_3_023, v1_3_031, v1_3_032, v1_3_033, v1_3_321, v1_3_322, v1_3_323, v1_3_331, v1_3_332, v1_3_333]

lemma v2_3_211 : F 2 3 ![2, 1, 1] = 0 := by
  rw [st_3_211]

lemma v2_3_212 : F 2 3 ![2, 1, 2] = 20 := by
  rw [st_3_212]; simp only [v1_3_000, v1_3_001, v1_3_003, v1_3_030, v1_3_031, v1_3_033, v1_3_300, v1_3_301, v1_3_303, v1_3_330, v1_3_331, v1_3_333]

lemma v2_3_213 : F 2 3 ![2, 1, 3] = 34 := by
  rw [st_3_213]; simp only [v1_4_000, v1_4_001, v1_4_002, v1_4_020, v1_4_021, v1_4_022, v1_4_300, v1_4_301, v1_4_302, v1_4_320, v1_4_321, v1_4_322]

lemma v2_3_220 : F 2 3 ![2, 2, 0] = 0 := by
  rw [st_3_220]

lemma v2_3_221 : F 2 3 ![2, 2, 1] = 0 := by
  rw [st_3_221]

lemma v2_3_222 : F 2 3 ![2, 2, 2] = 0 := by
  rw [st_3_222]

lemma v2_3_223 : F 2 3 ![2, 2, 3] = 0 := by
  rw [st_3_223]

lemma v2_3_230 : F 2 3 ![2, 3, 0] = 34 := by
  rw [st_3_230]; simp only [v1_4_011, v1_4_012, v1_4_013, v1_4_021, v1_4_022, v1_4_023, v1_4_111, v1_4_112, v1_4_113, v1_4_121, v1_4_122, v1_4_123]

lemma v2_3_231 : F 2 3 ![2, 3, 1] = 34 := by
  rw [st_3_231]; simp only [v1_4_000, v1_4_002, v1_4_003, v1_4_020, v1_4_022, v1_4_023, v1_4_100, v1_4_102, v1_4_103, v1_4_120, v1_4_122, v1_4_123]

lemma v2_3_232 : F 2 3 ![2, 3, 2] = 20 := by
  rw [st_3_232]; simp only [v1_4_000, v1_4_001, v1_4_003, v1_4_010, v1_4_011, v1_4_013, v1_4_100, v1_4_101, v1_4_103, v1_4_110, v1_4_111, v1_4_113]

lemma v2_3_233 : F 2 3 ![2, 3, 3] = 0 := by
  rw [st_3_233]

lemma v2_3_300 : F 2 3 ![3, 0, 0] = 0 := by
  rw [st_3_300]

lemma v2_3_301 : F 2 3 ![3, 0, 1] = 34 := by
  rw [st_3_301]; simp only [v1_4_120, v1_4_122, v1_4_123, v1_4_130, v1_4_132, v1_4_133, v1_4_220, v1_4_222, v1_4_223, v1_4_230, v1_4_232, v1_4_233]

lemma v2_3_302 : F 2 3 ![3, 0, 2] = 34 := by
  rw [st_3_302]; simp only [v1_4_110, v1_4_111, v1_4_113, v1_4_130, v1_4_131, v1_4_133, v1_4_210, v1_4_211, v1_4_213, v1_4_230, v1_4_231, v1_4_233]

lemma v2_3_303 : F 2 3 ![3, 0, 3] = 20 := by
  rw [st_3_303]; simp only [v1_4_110, v1_4_111, v1_4_112, v1_4_120, v1_4_121, v1_4_122, v1_4_210, v1_4_211, v1_4_212, v1_4_220, v1_4_221, v1_4_222]

lemma v2_3_310 : F 2 3 ![3, 1, 0] = 34 := by
  rw [st_3_310]; simp only [v1_4_021, v1_4_022, v1_4_023, v1_4_031, v1_4_032, v1_4_033, v1_4_221, v1_4_222, v1_4_223, v1_4_231, v1_4_232, v1_4_233]

lemma v2_3_311 : F 2 3 ![3, 1, 1] = 0 := by
  rw [st_3_311]

lemma v2_3_312 : F 2 3 ![3, 1, 2] = 34 := by
  rw [st_3_312]; simp only [v1_4_000, v1_4_001, v1_4_003, v1_4_030, v1_4_031, v1_4_033, v1_4_200, v1_4_201, v1_4_203, v1_4_230, v1_4_231, v1_4_233]

lemma v2_3_313 : F 2 3 ![3, 1, 3] = 20 := by
  rw [st_3_313]; simp only [v1_4_000, v1_4_001, v1_4_002, v1_4_020, v1_4_021, v1_4_022, v1_4_200, v1_4_201, v1_4_202, v1_4_220, v1_4_221, v1_4_222]

lemma v2_3_320 : F 2 3 ![3, 2, 0] = 34 := by
  rw [st_3_320]; simp only [v1_4_011, v1_4_012, v1_4_013, v1_4_031, v1_4_032, v1_4_033, v1_4_111, v1_4_112, v1_4_113, v1_4_131, v1_4_132, v1_4_133]

lemma v2_3_321 : F 2 3 ![3, 2, 1] = 34 := by
  rw [st_3_321]; simp only [v1_4_000, v1_4_002, v1_4_003, v1_4_030, v1_4_032, v1_4_033, v1_4_100, v1_4_102, v1_4_103, v1_4_130, v1_4_132, v1_4_133]

lemma v2_3_322 : F 2 3 ![3, 2, 2] = 0 := by
  rw [st_3_322]

lemma v2_3_323 : F 2 3 ![3, 2, 3] = 20 := by
  rw [st_3_323]; simp only [v1_4_000, v1_4_001, v1_4_002, v1_4_010, v1_4_011, v1_4_012, v1_4_100, v1_4_101, v1_4_102, v1_4_110, v1_4_111, v1_4_112]

lemma v2_3_330 : F 2 3 ![3, 3, 0] = 0 := by
  rw [st_3_330]

lemma v2_3_331 : F 2 3 ![3, 3, 1] = 0 := by
  rw [st_3_331]

lemma v2_3_332 : F 2 3 ![3, 3, 2] = 0 := by
  rw [st_3_332]

lemma v2_3_333 : F 2 3 ![3, 3, 3] = 0 := by
  rw [st_3_333]

lemma v2_4_000 : F 2 4 ![0, 0, 0] = 0 := by
  rw [st_4_000]

lemma v2_4_001 : F 2 4 ![0, 0, 1] = 0 := by
  rw [st_4_001]

lemma v2_4_002 : F 2 4 ![0, 0, 2] = 0 := by
  rw [st_4_002]

lemma v2_4_003 : F 2 4 ![0, 0, 3] = 0 := by
  rw [st_4_003]

lemma v2_4_010 : F 2 4 ![0, 1, 0] = 20 := by
  rw [st_4_010]; simp only [v1_4_221, v1_4_222, v1_4_223, v1_4_231, v1_4_232, v1_4_233, v1_4_321, v1_4_322, v1_4_323, v1_4_331, v1_4_332, v1_4_333]

lemma v2_4_011 : F 2 4 ![0, 1, 1] = 0 := by
  rw [st_4_011]

lemma v2_4_012 : F 2 4 ![0, 1, 2] = 34 := by
  rw [st_4_012]; simp only [v1_4_200, v1_4_201, v1_4_203, v1_4_230, v1_4_231, v1_4_233, v1_4_300, v1_4_301, v1_4_303, v1_4_330, v1_4_331, v1_4_333]

lemma v2_4_013 : F 2 4 ![0, 1, 3] = 34 := by
  rw [st_4_013]; simp only [v1_4_200, v1_4_201, v1_4_202, v1_4_220, v1_4_221, v1_4_222, v1_4_300, v1_4_301, v1_4_302, v1_4_320, v1_4_321, v1_4_322]

lemma v2_4_020 : F 2 4 ![0, 2, 0] = 20 := by
  rw [st_4_020]; simp only [v1_4_111, v1_4_112, v1_4_113, v1_4_131, v1_4_132, v1_4_133, v1_4_311, v1_4_312, v1_4_313, v1_4_331, v1_4_332, v1_4_333]

lemma v2_4_021 : F 2 4 ![0, 2, 1] = 34 := by
  rw [st_4_021]; simp only [v1_4_100, v1_4_102, v1_4_103, v1_4_130, v1_4_132, v1_4_133, v1_4_300, v1_4_302, v1_4_303, v1_4_330, v1_4_332, v1_4_333]

lemma v2_4_022 : F 2 4 ![0, 2, 2] = 0 := by
  rw [st_4_022]

lemma v2_4_023 : F 2 4 ![0, 2, 3] = 34 := by
  rw [st_4_023]; simp only [v1_4_100, v1_4_101, v1_4_102, v1_4_110, v1_4_111, v1_4_112, v1_4_300, v1_4_301, v1_4_302, v1_4_310, v1_4_311, v1_4_312]

lemma v2_4_030 : F 2 4 ![0, 3, 0] = 20 := by
  rw [st_4_030]; simp only [v1_4_111, v1_4_112, v1_4_113, v1_4_121, v1_4_122, v1_4_123, v1_4_211, v1_4_212, v1_4_213, v1_4_221, v1_4_222, v1_4_223]

lemma v2_4_031 : F 2 4 ![0, 3, 1] = 34 := by
  rw [st_4_031]; simp only [v1_4_100, v1_4_102, v1_4_103, v1_4_120, v1_4_122, v1_4_123, v1_4_200, v1_4_202, v1_4_203, v1_4_220, v1_4_222, v1_4_223]

lemma v2_4_032 : F 2 4 ![0, 3, 2] = 34 := by
  rw [st_4_032]; simp only [v1_4_100, v1_4_101, v1_4_103, v1_4_110, v1_4_111, v1_4_113, v1_4_200, v1_4_201, v1_4_203, v1_4_210, v1_4_211, v1_4_213]

lemma v2_4_033 : F 2 4 ![0, 3, 3] = 0 := by
  rw [st_4_033]

lemma v2_4_100 : F 2 4 ![1, 0, 0] = 0 := by
  rw [st_4_100]

lemma v2_4_101 : F 2 4 ![1, 0, 1] = 20 := by
  rw [st_4_101]; simp only [v1_4_220, v1_4_222, v1_4_223, v1_4_230, v1_4_232, v1_4_233, v1_4_320, v1_4_322, v1_4_323, v1_4_330, v1_4_332, v1_4_333]

lemma v2_4_102 : F 2 4 ![1, 0, 2] = 34 := by
  rw [st_4_102]; simp only [v1_4_210, v1_4_211, v1_4_213, v1_4_230, v1_4_231, v1_4_233, v1_4_310, v1_4_311, v1_4_313, v1_4_330, v1_4_331, v1_4_333]

lemma v2_4_103 : F 2 4 ![1, 0, 3] = 34 := by
  rw [st_4_103]; simp only [v1_4_210, v1_4_211, v1_4_212, v1_4_220, v1_4_221, v1_4_222, v1_4_310, v1_4_311, v1_4_312, v1_4_320, v1_4_321, v1_4_322]

lemma v2_4_110 : F 2 4 ![1, 1, 0] = 0 := by
  rw [st_4_110]

lemma v2_4_111 : F 2 4 ![1, 1, 1] = 0 := by
  rw [st_4_111]

lemma v2_4_112 : F 2 4 ![1, 1, 2] = 0 := by
  rw [st_4_112]

lemma v2_4_113 : F 2 4 ![1, 1, 3] = 0 := by
  rw [st_4_113]

lemma v2_4_120 : F 2 4 ![1, 2, 0] = 34 := by
  rw [st_4_120]; simp only [v1_4_011, v1_4_012, v1_4_013, v1_4_031, v1_4_032, v1_4_033, v1_4_311, v1_4_312, v1_4_313, v1_4_331, v1_4_332, v1_4_333]

lemma v2_4_121 : F 2 4 ![1, 2, 1] = 20 := by
  rw [st_4_121]; simp only [v1_4_000, v1_4_002, v1_4_003, v1_4_030, v1_4_032, v1_4_033, v1_4_300, v1_4_302, v1_4_303, v1_4_330, v1_4_332, v1_4_333]

lemma v2_4_122 : F 2 4 ![1, 2, 2] = 0 := by
  rw [st_4_122]

lemma v2_4_123 : F 2 4 ![1, 2, 3] = 34 := by
  rw [st_4_123]; simp only [v1_4_000, v1_4_001, v1_4_002, v1_4_010, v1_4_011, v1_4_012, v1_4_300, v1_4_301, v1_4_302, v1_4_310, v1_4_311, v1_4_312]

lemma v2_4_130 : F 2 4 ![1, 3, 0] = 34 := by
  rw [st_4_130]; simp only [v1_4_011, v1_4_012, v1_4_013, v1_4_021, v1_4_022, v1_4_023, v1_4_211, v1_4_212, v1_4_213, v1_4_221, v1_4_222, v1_4_223]

lemma v2_4_131 : F 2 4 ![1, 3, 1] = 20 := by
  rw [st_4_131]; simp only [v1_4_000, v1_4_002, v1_4_003, v1_4_020, v1_4_022, v1_4_023, v1_4_200, v1_4_202, v1_4_203, v1_4_220, v1_4_222, v1_4_223]

lemma v2_4_132 : F 2 4 ![1, 3, 2] = 34 := by
  rw [st_4_132]; simp only [v1_4_000, v1_4_001, v1_4_003, v1_4_010, v1_4_011, v1_4_013, v1_4_200, v1_4_201, v1_4_203, v1_4_210, v1_4_211, v1_4_213]

lemma v2_4_133 : F 2 4 ![1, 3, 3] = 0 := by
  rw [st_4_133]

lemma v2_4_200 : F 2 4 ![2, 0, 0] = 0 := by
  rw [st_4_200]

lemma v2_4_201 : F 2 4 ![2, 0, 1] = 34 := by
  rw [st_4_201]; simp only [v1_4_120, v1_4_122, v1_4_123, v1_4_130, v1_4_132, v1_4_133, v1_4_320, v1_4_322, v1_4_323, v1_4_330, v1_4_332, v1_4_333]

lemma v2_4_202 : F 2 4 ![2, 0, 2] = 20 := by
  rw [st_4_202]; simp only [v1_4_110, v1_4_111, v1_4_113, v1_4_130, v1_4_131, v1_4_133, v1_4_310, v1_4_311, v1_4_313, v1_4_330, v1_4_331, v1_4_333]

lemma v2_4_203 : F 2 4 ![2, 0, 3] = 34 := by
  rw [st_4_203]; simp only [v1_4_110, v1_4_111, v1_4_112, v1_4_120, v1_4_121, v1_4_122, v1_4_310, v1_4_311, v1_4_312, v1_4_320, v1_4_321, v1_4_322]

lemma v2_4_210 : F 2 4 ![2, 1, 0] = 34 := by
  rw [st_4_210]; simp only [v1_4_021, v1_4_022, v1_4_023, v1_4_031, v1_4_032, v1_4_033, v1_4_321, v1_4_322, v1_4_323, v1_4_331, v1_4_332, v1_4_333]

lemma v2_4_211 : F 2 4 ![2, 1, 1] = 0 := by
  rw [st_4_211]

lemma v2_4_212 : F 2 4 ![2, 1, 2] = 20 := by
  rw [st_4_212]; simp only [v1_4_000, v1_4_001, v1_4_003, v1_4_030, v1_4_031, v1_4_033, v1_4_300, v1_4_301, v1_4_303, v1_4_330, v1_4_331, v1_4_333]

lemma v2_4_213 : F 2 4 ![2, 1, 3] = 34 := by
  rw [st_4_213]; simp only [v1_4_000, v1_4_001, v1_4_002, v1_4_020, v1_4_021, v1_4_022, v1_4_300, v1_4_301, v1_4_302, v1_4_320, v1_4_321, v1_4_322]

lemma v2_4_220 : F 2 4 ![2, 2, 0] = 0 := by
  rw [st_4_220]

lemma v2_4_221 : F 2 4 ![2, 2, 1] = 0 := by
  rw [st_4_221]

lemma v2_4_222 : F 2 4 ![2, 2, 2] = 0 := by
  rw [st_4_222]

lemma v2_4_223 : F 2 4 ![2, 2, 3] = 0 := by
  rw [st_4_223]

lemma v2_4_230 : F 2 4 ![2, 3, 0] = 34 := by
  rw [st_4_230]; simp only [v1_4_011, v1_4_012, v1_4_013, v1_4_021, v1_4_022, v1_4_023, v1_4_111, v1_4_112, v1_4_113, v1_4_121, v1_4_122, v1_4_123]

lemma v2_4_231 : F 2 4 ![2, 3, 1] = 34 := by
  rw [st_4_231]; simp only [v1_4_000, v1_4_002, v1_4_003, v1_4_020, v1_4_022, v1_4_023, v1_4_100, v1_4_102, v1_4_103, v1_4_120, v1_4_122, v1_4_123]

lemma v2_4_232 : F 2 4 ![2, 3, 2] = 20 := by
  rw [st_4_232]; simp only [v1_4_000, v1_4_001, v1_4_003, v1_4_010, v1_4_011, v1_4_013, v1_4_100, v1_4_101, v1_4_103, v1_4_110, v1_4_111, v1_4_113]

lemma v2_4_233 : F 2 4 ![2, 3, 3] = 0 := by
  rw [st_4_233]

lemma v2_4_300 : F 2 4 ![3, 0, 0] = 0 := by
  rw [st_4_300]

lemma v2_4_301 : F 2 4 ![3, 0, 1] = 34 := by
  rw [st_4_301]; simp only [v1_4_120, v1_4_122, v1_4_123, v1_4_130, v1_4_132, v1_4_133, v1_4_220, v1_4_222, v1_4_223, v1_4_230, v1_4_232, v1_4_233]

lemma v2_4_302 : F 2 4 ![3, 0, 2] = 34 := by
  rw [st_4_302]; simp only [v1_4_110, v1_4_111, v1_4_113, v1_4_130, v1_4_131, v1_4_133, v1_4_210, v1_4_211, v1_4_213, v1_4_230, v1_4_231, v1_4_233]

lemma v2_4_303 : F 2 4 ![3, 0, 3] = 20 := by
  rw [st_4_303]; simp only [v1_4_110, v1_4_111, v1_4_112, v1_4_120, v1_4_121, v1_4_122, v1_4_210, v1_4_211, v1_4_212, v1_4_220, v1_4_221, v1_4_222]

lemma v2_4_310 : F 2 4 ![3, 1, 0] = 34 := by
  rw [st_4_310]; simp only [v1_4_021, v1_4_022, v1_4_023, v1_4_031, v1_4_032, v1_4_033, v1_4_221, v1_4_222, v1_4_223, v1_4_231, v1_4_232, v1_4_233]

lemma v2_4_311 : F 2 4 ![3, 1, 1] = 0 := by
  rw [st_4_311]

lemma v2_4_312 : F 2 4 ![3, 1, 2] = 34 := by
  rw [st_4_312]; simp only [v1_4_000, v1_4_001, v1_4_003, v1_4_030, v1_4_031, v1_4_033, v1_4_200, v1_4_201, v1_4_203, v1_4_230, v1_4_231, v1_4_233]

lemma v2_4_313 : F 2 4 ![3, 1, 3] = 20 := by
  rw [st_4_313]; simp only [v1_4_000, v1_4_001, v1_4_002, v1_4_020, v1_4_021, v1_4_022, v1_4_200, v1_4_201, v1_4_202, v1_4_220, v1_4_221, v1_4_222]

lemma v2_4_320 : F 2 4 ![3, 2, 0] = 34 := by
  rw [st_4_320]; simp only [v1_4_011, v1_4_012, v1_4_013, v1_4_031, v1_4_032, v1_4_033, v1_4_111, v1_4_112, v1_4_113, v1_4_131, v1_4_132, v1_4_133]

lemma v2_4_321 : F 2 4 ![3, 2, 1] = 34 := by
  rw [st_4_321]; simp only [v1_4_000, v1_4_002, v1_4_003, v1_4_030, v1_4_032, v1_4_033, v1_4_100, v1_4_102, v1_4_103, v1_4_130, v1_4_132, v1_4_133]

lemma v2_4_322 : F 2 4 ![3, 2, 2] = 0 := by
  rw [st_4_322]

lemma v2_4_323 : F 2 4 ![3, 2, 3] = 20 := by
  rw [st_4_323]; simp only [v1_4_000, v1_4_001, v1_4_002, v1_4_010, v1_4_011, v1_4_012, v1_4_100, v1_4_101, v1_4_102, v1_4_110, v1_4_111, v1_4_112]

lemma v2_4_330 : F 2 4 ![3, 3, 0] = 0 := by
  rw [st_4_330]

lemma v2_4_331 : F 2 4 ![3, 3, 1] = 0 := by
  rw [st_4_331]

lemma v2_4_332 : F 2 4 ![3, 3, 2] = 0 := by
  rw [st_4_332]

lemma v2_4_333 : F 2 4 ![3, 3, 3] = 0 := by
  rw [st_4_333]

lemma v3_0_000 : F 3 0 ![0, 0, 0] = 0 := by
  rw [st_0_000]

lemma v3_0_001 : F 3 0 ![0, 0, 1] = 0 := by
  rw [st_0_001]

lemma v3_0_002 : F 3 0 ![0, 0, 2] = 0 := by
  rw [st_0_002]

lemma v3_0_003 : F 3 0 ![0, 0, 3] = 0 := by
  rw [st_0_003]

lemma v3_0_010 : F 3 0 ![0, 1, 0] = 54 := by
  rw [st_0_010]; simp only [v2_2_221, v2_2_222, v2_2_223, v2_2_231, v2_2_232, v2_2_233, v2_2_321, v2_2_322, v2_2_323, v2_2_331, v2_2_332, v2_2_333]

lemma v3_0_011 : F 3 0 ![0, 1, 1] = 0 := by
  rw [st_0_011]

lemma v3_0_012 : F 3 0 ![0, 1, 2] = 190 := by
  rw [st_0_012]; simp only [v2_3_200, v2_3_201, v2_3_203, v2_3_230, v2_3_231, v2_3_233, v2_3_300, v2_3_301, v2_3_303, v2_3_330, v2_3_331, v2_3_333]

lemma v3_0_013 : F 3 0 ![0, 1, 3] = 0 := by
  rw [st_0_013]

lemma v3_0_020 : F 3 0 ![0, 2, 0] = 0 := by
  rw [st_0_020]

lemma v3_0_021 : F 3 0 ![0, 2, 1] = 0 := by
  rw [st_0_021]

lemma v3_0_022 : F 3 0 ![0, 2, 2] = 0 := by
  rw [st_0_022]

lemma v3_0_023 : F 3 0 ![0, 2, 3] = 0 := by
  rw [st_0_023]

lemma v3_0_030 : F 3 0 ![0, 3, 0] = 0 := by
  rw [st_0_030]

lemma v3_0_031 : F 3 0 ![0, 3, 1] = 0 := by
  rw [st_0_031]

lemma v3_0_032 : F 3 0 ![0, 3, 2] = 0 := by
  rw [st_0_032]

lemma v3_0_033 : F 3 0 ![0, 3, 3] = 0 := by
  rw [st_0_033]

lemma v3_0_100 : F 3 0 ![1, 0, 0] = 0 := by
  rw [st_0_100]

lemma v3_0_101 : F 3 0 ![1, 0, 1] = 0 := by
  rw [st_0_101]

lemma v3_0_102 : F 3 0 ![1, 0, 2] = 0 := by
  rw [st_0_102]

lemma v3_0_103 : F 3 0 ![1, 0, 3] = 0 := by
  rw [st_0_103]

lemma v3_0_110 : F 3 0 ![1, 1, 0] = 0 := by
  rw [st_0_110]

lemma v3_0_111 : F 3 0 ![1, 1, 1] = 0 := by
  rw [st_0_111]

lemma v3_0_112 : F 3 0 ![1, 1, 2] = 0 := by
  rw [st_0_112]

lemma v3_0_113 : F 3 0 ![1, 1, 3] = 0 := by
  rw [st_0_113]

lemma v3_0_120 : F 3 0 ![1, 2, 0] = 0 := by
  rw [st_0_120]

lemma v3_0_121 : F 3 0 ![1, 2, 1] = 0 := by
  rw [st_0_121]

lemma v3_0_122 : F 3 0 ![1, 2, 2] = 0 := by
  rw [st_0_122]

lemma v3_0_123 : F 3 0 ![1, 2, 3] = 0 := by
  rw [st_0_123]

lemma v3_0_130 : F 3 0 ![1, 3, 0] = 0 := by
  rw [st_0_130]

lemma v3_0_131 : F 3 0 ![1, 3, 1] = 0 := by
  rw [st_0_131]

lemma v3_0_132 : F 3 0 ![1, 3, 2] = 0 := by
  rw [st_0_132]

lemma v3_0_133 : F 3 0 ![1, 3, 3] = 0 := by
  rw [st_0_133]

lemma v3_0_200 : F 3 0 ![2, 0, 0] = 0 := by
  rw [st_0_200]

lemma v3_0_201 : F 3 0 ![2, 0, 1] = 0 := by
  rw [st_0_201]

lemma v3_0_202 : F 3 0 ![2, 0, 2] = 0 := by
  rw [st_0_202]

lemma v3_0_203 : F 3 0 ![2, 0, 3] = 0 := by
  rw [st_0_203]

lemma v3_0_210 : F 3 0 ![2, 1, 0] = 0 := by
  rw [st_0_210]

lemma v3_0_211 : F 3 0 ![2, 1, 1] = 0 := by
  rw [st_0_211]

lemma v3_0_212 : F 3 0 ![2, 1, 2] = 0 := by
  rw [st_0_212]

lemma v3_0_213 : F 3 0 ![2, 1, 3] = 0 := by
  rw [st_0_213]

lemma v3_0_220 : F 3 0 ![2, 2, 0] = 0 := by
  rw [st_0_220]

lemma v3_0_221 : F 3 0 ![2, 2, 1] = 0 := by
  rw [st_0_221]

lemma v3_0_222 : F 3 0 ![2, 2, 2] = 0 := by
  rw [st_0_222]

lemma v3_0_223 : F 3 0 ![2, 2, 3] = 0 := by
  rw [st_0_223]

lemma v3_0_230 : F 3 0 ![2, 3, 0] = 0 := by
  rw [st_0_230]

lemma v3_0_231 : F 3 0 ![2, 3, 1] = 0 := by
  rw [st_0_231]

lemma v3_0_232 : F 3 0 ![2, 3, 2] = 0 := by
  rw [st_0_232]

lemma v3_0_233 : F 3 0 ![2, 3, 3] = 0 := by
  rw [st_0_233]

lemma v3_0_300 : F 3 0 ![3, 0, 0] = 0 := by
  rw [st_0_300]

lemma v3_0_301 : F 3 0 ![3, 0, 1] = 0 := by
  rw [st_0_301]

lemma v3_0_302 : F 3 0 ![3, 0, 2] = 0 := by
  rw [st_0_302]

lemma v3_0_303 : F 3 0 ![3, 0, 3] = 0 := by
  rw [st_0_303]

lemma v3_0_310 : F 3 0 ![3, 1, 0] = 0 := by
  rw [st_0_310]

lemma v3_0_311 : F 3 0 ![3, 1, 1] = 0 := by
  rw [st_0_311]

lemma v3_0_312 : F 3 0 ![3, 1, 2] = 0 := by
  rw [st_0_312]

lemma v3_0_313 : F 3 0 ![3, 1, 3] = 0 := by
  rw [st_0_313]

lemma v3_0_320 : F 3 0 ![3, 2, 0] = 0 := by
  rw [st_0_320]

lemma v3_0_321 : F 3 0 ![3, 2, 1] = 0 := by
  rw [st_0_321]

lemma v3_0_322 : F 3 0 ![3, 2, 2] = 0 := by
  rw [st_0_322]

lemma v3_0_323 : F 3 0 ![3, 2, 3] = 0 := by
  rw [st_0_323]

lemma v3_0_330 : F 3 0 ![3, 3, 0] = 0 := by
  rw [st_0_330]

lemma v3_0_331 : F 3 0 ![3, 3, 1] = 0 := by
  rw [st_0_331]

lemma v3_0_332 : F 3 0 ![3, 3, 2] = 0 := by
  rw [st_0_332]

lemma v3_0_333 : F 3 0 ![3, 3, 3] = 0 := by
  rw [st_0_333]

lemma v3_1_000 : F 3 1 ![0, 0, 0] = 0 := by
  rw [st_1_000]

lemma v3_1_001 : F 3 1 ![0, 0, 1] = 0 := by
  rw [st_1_001]

lemma v3_1_002 : F 3 1 ![0, 0, 2] = 0 := by
  rw [st_1_002]

lemma v3_1_003 : F 3 1 ![0, 0, 3] = 0 := by
  rw [st_1_003]

lemma v3_1_010 : F 3 1 ![0, 1, 0] = 54 := by
  rw [st_1_010]; simp only [v2_2_221, v2_2_222, v2_2_223, v2_2_231, v2_2_232, v2_2_233, v2_2_321, v2_2_322, v2_2_323, v2_2_331, v2_2_332, v2_2_333]

lemma v3_1_011 : F 3 1 ![0, 1, 1] = 0 := by
  rw [st_1_011]

lemma v3_1_012 : F 3 1 ![0, 1, 2] = 190 := by
  rw [st_1_012]; simp only [v2_3_200, v2_3_201, v2_3_203, v2_3_230, v2_3_231, v2_3_233, v2_3_300, v2_3_301, v2_3_303, v2_3_330, v2_3_331, v2_3_333]

lemma v3_1_013 : F 3 1 ![0, 1, 3] = 0 := by
  rw [st_1_013]

lemma v3_1_020 : F 3 1 ![0, 2, 0] = 0 := by
  rw [st_1_020]

lemma v3_1_021 : F 3 1 ![0, 2, 1] = 0 := by
  rw [st_1_021]

lemma v3_1_022 : F 3 1 ![0, 2, 2] = 0 := by
  rw [st_1_022]

lemma v3_1_023 : F 3 1 ![0, 2, 3] = 0 := by
  rw [st_1_023]

lemma v3_1_030 : F 3 1 ![0, 3, 0] = 0 := by
  rw [st_1_030]

lemma v3_1_031 : F 3 1 ![0, 3, 1] = 0 := by
  rw [st_1_031]

lemma v3_1_032 : F 3 1 ![0, 3, 2] = 0 := by
  rw [st_1_032]

lemma v3_1_033 : F 3 1 ![0, 3, 3] = 0 := by
  rw [st_1_033]

lemma v3_1_100 : F 3 1 ![1, 0, 0] = 0 := by
  rw [st_1_100]

lemma v3_1_101 : F 3 1 ![1, 0, 1] = 54 := by
  rw [st_1_101]; simp only [v2_2_220, v2_2_222, v2_2_223, v2_2_230, v2_2_232, v2_2_233, v2_2_320, v2_2_322, v2_2_323, v2_2_330, v2_2_332, v2_2_333]

lemma v3_1_102 : F 3 1 ![1, 0, 2] = 190 := by
  rw [st_1_102]; simp only [v2_3_210, v2_3_211, v2_3_213, v2_3_230, v2_3_231, v2_3_233, v2_3_310, v2_3_311, v2_3_313, v2_3_330, v2_3_331, v2_3_333]

lemma v3_1_103 : F 3 1 ![1, 0, 3] = 0 := by
  rw [st_1_103]

lemma v3_1_110 : F 3 1 ![1, 1, 0] = 0 := by
  rw [st_1_110]

lemma v3_1_111 : F 3 1 ![1, 1, 1] = 0 := by
  rw [st_1_111]

lemma v3_1_112 : F 3 1 ![1, 1, 2] = 0 := by
  rw [st_1_112]

lemma v3_1_113 : F 3 1 ![1, 1, 3] = 0 := by
  rw [st_1_113]

lemma v3_1_120 : F 3 1 ![1, 2, 0] = 190 := by
  rw [st_1_120]; simp only [v2_3_011, v2_3_012, v2_3_013, v2_3_031, v2_3_032, v2_3_033, v2_3_311, v2_3_312, v2_3_313, v2_3_331, v2_3_332, v2_3_333]

lemma v3_1_121 : F 3 1 ![1, 2, 1] = 108 := by
  rw [st_1_121]; simp only [v2_3_000, v2_3_002, v2_3_003, v2_3_030, v2_3_032, v2_3_033, v2_3_300, v2_3_302, v2_3_303, v2_3_330, v2_3_332, v2_3_333]

lemma v3_1_122 : F 3 1 ![1, 2, 2] = 0 := by
  rw [st_1_122]

lemma v3_1_123 : F 3 1 ![1, 2, 3] = 190 := by
  rw [st_1_123]; simp only [v2_4_000, v2_4_001, v2_4_002, v2_4_010, v2_4_011, v2_4_012, v2_4_300, v2_4_301, v2_4_302, v2_4_310, v2_4_311, v2_4_312]

lemma v3_1_130 : F 3 1 ![1, 3, 0] = 0 := by
  rw [st_1_130]

lemma v3_1_131 : F 3 1 ![1, 3, 1] = 0 := by
  rw [st_1_131]

lemma v3_1_132 : F 3 1 ![1, 3, 2] = 0 := by
  rw [st_1_132]

lemma v3_1_133 : F 3 1 ![1, 3, 3] = 0 := by
  rw [st_1_133]

lemma v3_1_200 : F 3 1 ![2, 0, 0] = 0 := by
  rw [st_1_200]

lemma v3_1_201 : F 3 1 ![2, 0, 1] = 0 := by
  rw [st_1_201]

lemma v3_1_202 : F 3 1 ![2, 0, 2] = 0 := by
  rw [st_1_202]

lemma v3_1_203 : F 3 1 ![2, 0, 3] = 0 := by
  rw [st_1_203]

lemma v3_1_210 : F 3 1 ![2, 1, 0] = 0 := by
  rw [st_1_210]

lemma v3_1_211 : F 3 1 ![2, 1, 1] = 0 := by
  rw [st_1_211]

lemma v3_1_212 : F 3 1 ![2, 1, 2] = 0 := by
  rw [st_1_212]

lemma v3_1_213 : F 3 1 ![2, 1, 3] = 0 := by
  rw [st_1_213]

lemma v3_1_220 : F 3 1 ![2, 2, 0] = 0 := by
  rw [st_1_220]

lemma v3_1_221 : F 3 1 ![2, 2, 1] = 0 := by
  rw [st_1_221]

lemma v3_1_222 : F 3 1 ![2, 2, 2] = 0 := by
  rw [st_1_222]

lemma v3_1_223 : F 3 1 ![2, 2, 3] = 0 := by
  rw [st_1_223]

lemma v3_1_230 : F 3 1 ![2, 3, 0] = 0 := by
  rw [st_1_230]

lemma v3_1_231 : F 3 1 ![2, 3, 1] = 0 := by
  rw [st_1_231]

lemma v3_1_232 : F 3 1 ![2, 3, 2] = 0 := by
  rw [st_1_232]

lemma v3_1_233 : F 3 1 ![2, 3, 3] = 0 := by
  rw [st_1_233]

lemma v3_1_300 : F 3 1 ![3, 0, 0] = 0 := by
  rw [st_1_300]

lemma v3_1_301 : F 3 1 ![3, 0, 1] = 0 := by
  rw [st_1_301]

lemma v3_1_302 : F 3 1 ![3, 0, 2] = 0 := by
  rw [st_1_302]

lemma v3_1_303 : F 3 1 ![3, 0, 3] = 0 := by
  rw [st_1_303]

lemma v3_1_310 : F 3 1 ![3, 1, 0] = 0 := by
  rw [st_1_310]

lemma v3_1_311 : F 3 1 ![3, 1, 1] = 0 := by
  rw [st_1_311]

lemma v3_1_312 : F 3 1 ![3, 1, 2] = 0 := by
  rw [st_1_312]

lemma v3_1_313 : F 3 1 ![3, 1, 3] = 0 := by
  rw [st_1_313]

lemma v3_1_320 : F 3 1 ![3, 2, 0] = 0 := by
  rw [st_1_320]

lemma v3_1_321 : F 3 1 ![3, 2, 1] = 0 := by
  rw [st_1_321]

lemma v3_1_322 : F 3 1 ![3, 2, 2] = 0 := by
  rw [st_1_322]

lemma v3_1_323 : F 3 1 ![3, 2, 3] = 0 := by
  rw [st_1_323]

lemma v3_1_330 : F 3 1 ![3, 3, 0] = 0 := by
  rw [st_1_330]

lemma v3_1_331 : F 3 1 ![3, 3, 1] = 0 := by
  rw [st_1_331]

lemma v3_1_332 : F 3 1 ![3, 3, 2] = 0 := by
  rw [st_1_332]

lemma v3_1_333 : F 3 1 ![3, 3, 3] = 0 := by
  rw [st_1_333]

lemma v3_2_000 : F 3 2 ![0, 0, 0] = 0 := by
  rw [st_2_000]

lemma v3_2_001 : F 3 2 ![0, 0, 1] = 0 := by
  rw [st_2_001]

lemma v3_2_002 : F 3 2 ![0, 0, 2] = 0 := by
  rw [st_2_002]

lemma v3_2_003 : F 3 2 ![0, 0, 3] = 0 := by
  rw [st_2_003]

lemma v3_2_010 : F 3 2 ![0, 1, 0] = 54 := by
  rw [st_2_010]; simp only [v2_2_221, v2_2_222, v2_2_223, v2_2_231, v2_2_232, v2_2_233, v2_2_321, v2_2_322, v2_2_323, v2_2_331, v2_2_332, v2_2_333]

lemma v3_2_011 : F 3 2 ![0, 1, 1] = 0 := by
  rw [st_2_011]

lemma v3_2_012 : F 3 2 ![0, 1, 2] = 190 := by
  rw [st_2_012]; simp only [v2_3_200, v2_3_201, v2_3_203, v2_3_230, v2_3_231, v2_3_233, v2_3_300, v2_3_301, v2_3_303, v2_3_330, v2_3_331, v2_3_333]

lemma v3_2_013 : F 3 2 ![0, 1, 3] = 0 := by
  rw [st_2_013]

lemma v3_2_020 : F 3 2 ![0, 2, 0] = 108 := by
  rw [st_2_020]; simp only [v2_3_111, v2_3_112, v2_3_113, v2_3_131, v2_3_132, v2_3_133, v2_3_311, v2_3_312, v2_3_313, v2_3_331, v2_3_332, v2_3_333]

lemma v3_2_021 : F 3 2 ![0, 2, 1] = 190 := by
  rw [st_2_021]; simp only [v2_3_100, v2_3_102, v2_3_103, v2_3_130, v2_3_132, v2_3_133, v2_3_300, v2_3_302, v2_3_303, v2_3_330, v2_3_332, v2_3_333]

lemma v3_2_022 : F 3 2 ![0, 2, 2] = 0 := by
  rw [st_2_022]

lemma v3_2_023 : F 3 2 ![0, 2, 3] = 190 := by
  rw [st_2_023]; simp only [v2_4_100, v2_4_101, v2_4_102, v2_4_110, v2_4_111, v2_4_112, v2_4_300, v2_4_301, v2_4_302, v2_4_310, v2_4_311, v2_4_312]

lemma v3_2_030 : F 3 2 ![0, 3, 0] = 0 := by
  rw [st_2_030]

lemma v3_2_031 : F 3 2 ![0, 3, 1] = 0 := by
  rw [st_2_031]

lemma v3_2_032 : F 3 2 ![0, 3, 2] = 0 := by
  rw [st_2_032]

lemma v3_2_033 : F 3 2 ![0, 3, 3] = 0 := by
  rw [st_2_033]

lemma v3_2_100 : F 3 2 ![1, 0, 0] = 0 := by
  rw [st_2_100]

lemma v3_2_101 : F 3 2 ![1, 0, 1] = 54 := by
  rw [st_2_101]; simp only [v2_2_220, v2_2_222, v2_2_223, v2_2_230, v2_2_232, v2_2_233, v2_2_320, v2_2_322, v2_2_323, v2_2_330, v2_2_332, v2_2_333]

lemma v3_2_102 : F 3 2 ![1, 0, 2] = 190 := by
  rw [st_2_102]; simp only [v2_3_210, v2_3_211, v2_3_213, v2_3_230, v2_3_231, v2_3_233, v2_3_310, v2_3_311, v2_3_313, v2_3_330, v2_3_331, v2_3_333]

lemma v3_2_103 : F 3 2 ![1, 0, 3] = 0 := by
  rw [st_2_103]

lemma v3_2_110 : F 3 2 ![1, 1, 0] = 0 := by
  rw [st_2_110]

lemma v3_2_111 : F 3 2 ![1, 1, 1] = 0 := by
  rw [st_2_111]

lemma v3_2_112 : F 3 2 ![1, 1, 2] = 0 := by
  rw [st_2_112]

lemma v3_2_113 : F 3 2 ![1, 1, 3] = 0 := by
  rw [st_2_113]

lemma v3_2_120 : F 3 2 ![1, 2, 0] = 190 := by
  rw [st_2_120]; simp only [v2_3_011, v2_3_012, v2_3_013, v2_3_031, v2_3_032, v2_3_033, v2_3_311, v2_3_312, v2_3_313, v2_3_331, v2_3_332, v2_3_333]

lemma v3_2_121 : F 3 2 ![1, 2, 1] = 108 := by
  rw [st_2_121]; simp only [v2_3_000, v2_3_002, v2_3_003, v2_3_030, v2_3_032, v2_3_033, v2_3_300, v2_3_302, v2_3_303, v2_3_330, v2_3_332, v2_3_333]

lemma v3_2_122 : F 3 2 ![1, 2, 2] = 0 := by
  rw [st_2_122]

lemma v3_2_123 : F 3 2 ![1, 2, 3] = 190 := by
  rw [st_2_123]; simp only [v2_4_000, v2_4_001, v2_4_002, v2_4_010, v2_4_011, v2_4_012, v2_4_300, v2_4_301, v2_4_302, v2_4_310, v2_4_311, v2_4_312]

lemma v3_2_130 : F 3 2 ![1, 3, 0] = 0 := by
  rw [st_2_130]

lemma v3_2_131 : F 3 2 ![1, 3, 1] = 0 := by
  rw [st_2_131]

lemma v3_2_132 : F 3 2 ![1, 3, 2] = 0 := by
  rw [st_2_132]

lemma v3_2_133 : F 3 2 ![1, 3, 3] = 0 := by
  rw [st_2_133]

lemma v3_2_200 : F 3 2 ![2, 0, 0] = 0 := by
  rw [st_2_200]

lemma v3_2_201 : F 3 2 ![2, 0, 1] = 190 := by
  rw [st_2_201]; simp only [v2_3_120, v2_3_122, v2_3_123, v2_3_130, v2_3_132, v2_3_133, v2_3_320, v2_3_322, v2_3_323, v2_3_330, v2_3_332, v2_3_333]

lemma v3_2_202 : F 3 2 ![2, 0, 2] = 108 := by
  rw [st_2_202]; simp only [v2_3_110, v2_3_111, v2_3_113, v2_3_130, v2_3_131, v2_3_133, v2_3_310, v2_3_311, v2_3_313, v2_3_330, v2_3_331, v2_3_333]

lemma v3_2_203 : F 3 2 ![2, 0, 3] = 190 := by
  rw [st_2_203]; simp only [v2_4_110, v2_4_111, v2_4_112, v2_4_120, v2_4_121, v2_4_122, v2_4_310, v2_4_311, v2_4_312, v2_4_320, v2_4_321, v2_4_322]

lemma v3_2_210 : F 3 2 ![2, 1, 0] = 190 := by
  rw [st_2_210]; simp only [v2_3_021, v2_3_022, v2_3_023, v2_3_031, v2_3_032, v2_3_033, v2_3_321, v2_3_322, v2_3_323, v2_3_331, v2_3_332, v2_3_333]

lemma v3_2_211 : F 3 2 ![2, 1, 1] = 0 := by
  rw [st_2_211]

lemma v3_2_212 : F 3 2 ![2, 1, 2] = 108 := by
  rw [st_2_212]; simp only [v2_3_000, v2_3_001, v2_3_003, v2_3_030, v2_3_031, v2_3_033, v2_3_300, v2_3_301, v2_3_303, v2_3_330, v2_3_331, v2_3_333]

lemma v3_2_213 : F 3 2 ![2, 1, 3] = 190 := by
  rw [st_2_213]; simp only [v2_4_000, v2_4_001, v2_4_002, v2_4_020, v2_4_021, v2_4_022, v2_4_300, v2_4_301, v2_4_302, v2_4_320, v2_4_321, v2_4_322]

lemma v3_2_220 : F 3 2 ![2, 2, 0] = 0 := by
  rw [st_2_220]

lemma v3_2_221 : F 3 2 ![2, 2, 1] = 0 := by
  rw [st_2_221]

lemma v3_2_222 : F 3 2 ![2, 2, 2] = 0 := by
  rw [st_2_222]

lemma v3_2_223 : F 3 2 ![2, 2, 3] = 0 := by
  rw [st_2_223]

lemma v3_2_230 : F 3 2 ![2, 3, 0] = 190 := by
  rw [st_2_230]; simp only [v2_4_011, v2_4_012, v2_4_013, v2_4_021, v2_4_022, v2_4_023, v2_4_111, v2_4_112, v2_4_113, v2_4_121, v2_4_122, v2_4_123]

lemma v3_2_231 : F 3 2 ![2, 3, 1] = 190 := by
  rw [st_2_231]; simp only [v2_4_000, v2_4_002, v2_4_003, v2_4_020, v2_4_022, v2_4_023, v2_4_100, v2_4_102, v2_4_103, v2_4_120, v2_4_122, v2_4_123]

lemma v3_2_232 : F 3 2 ![2, 3, 2] = 108 := by
  rw [st_2_232]; simp only [v2_4_000, v2_4_001, v2_4_003, v2_4_010, v2_4_011, v2_4_013, v2_4_100, v2_4_101, v2_4_103, v2_4_110, v2_4_111, v2_4_113]

lemma v3_2_233 : F 3 2 ![2, 3, 3] = 0 := by
  rw [st_2_233]

lemma v3_2_300 : F 3 2 ![3, 0, 0] = 0 := by
  rw [st_2_300]

lemma v3_2_301 : F 3 2 ![3, 0, 1] = 0 := by
  rw [st_2_301]

lemma v3_2_302 : F 3 2 ![3, 0, 2] = 0 := by
  rw [st_2_302]

lemma v3_2_303 : F 3 2 ![3, 0, 3] = 0 := by
  rw [st_2_303]

lemma v3_2_310 : F 3 2 ![3, 1, 0] = 0 := by
  rw [st_2_310]

lemma v3_2_311 : F 3 2 ![3, 1, 1] = 0 := by
  rw [st_2_311]

lemma v3_2_312 : F 3 2 ![3, 1, 2] = 0 := by
  rw [st_2_312]

lemma v3_2_313 : F 3 2 ![3, 1, 3] = 0 := by
  rw [st_2_313]

lemma v3_2_320 : F 3 2 ![3, 2, 0] = 0 := by
  rw [st_2_320]

lemma v3_2_321 : F 3 2 ![3, 2, 1] = 0 := by
  rw [st_2_321]

lemma v3_2_322 : F 3 2 ![3, 2, 2] = 0 := by
  rw [st_2_322]

lemma v3_2_323 : F 3 2 ![3, 2, 3] = 0 := by
  rw [st_2_323]

lemma v3_2_330 : F 3 2 ![3, 3, 0] = 0 := by
  rw [st_2_330]

lemma v3_2_331 : F 3 2 ![3, 3, 1] = 0 := by
  rw [st_2_331]

lemma v3_2_332 : F 3 2 ![3, 3, 2] = 0 := by
  rw [st_2_332]

lemma v3_2_333 : F 3 2 ![3, 3, 3] = 0 := by
  rw [st_2_333]

lemma v3_3_000 : F 3 3 ![0, 0, 0] = 0 := by
  rw [st_3_000]

lemma v3_3_001 : F 3 3 ![0, 0, 1] = 0 := by
  rw [st_3_001]

lemma v3_3_002 : F 3 3 ![0, 0, 2] = 0 := by
  rw [st_3_002]

lemma v3_3_003 : F 3 3 ![0, 0, 3] = 0 := by
  rw [st_3_003]

lemma v3_3_010 : F 3 3 ![0, 1, 0] = 108 := by
  rw [st_3_010]; simp only [v2_3_221, v2_3_222, v2_3_223, v2_3_231, v2_3_232, v2_3_233, v2_3_321, v2_3_322, v2_3_323, v2_3_331, v2_3_332, v2_3_333]

lemma v3_3_011 : F 3 3 ![0, 1, 1] = 0 := by
  rw [st_3_011]

lemma v3_3_012 : F 3 3 ![0, 1, 2] = 190 := by
  rw [st_3_012]; simp only [v2_3_200, v2_3_201, v2_3_203, v2_3_230, v2_3_231, v2_3_233, v2_3_300, v2_3_301, v2_3_303, v2_3_330, v2_3_331, v2_3_333]

lemma v3_3_013 : F 3 3 ![0, 1, 3] = 190 := by
  rw [st_3_013]; simp only [v2_4_200, v2_4_201, v2_4_202, v2_4_220, v2_4_221, v2_4_222, v2_4_300, v2_4_301, v2_4_302, v2_4_320, v2_4_321, v2_4_322]

lemma v3_3_020 : F 3 3 ![0, 2, 0] = 108 := by
  rw [st_3_020]; simp only [v2_3_111, v2_3_112, v2_3_113, v2_3_131, v2_3_132, v2_3_133, v2_3_311, v2_3_312, v2_3_313, v2_3_331, v2_3_332, v2_3_333]

lemma v3_3_021 : F 3 3 ![0, 2, 1] = 190 := by
  rw [st_3_021]; simp only [v2_3_100, v2_3_102, v2_3_103, v2_3_130, v2_3_132, v2_3_133, v2_3_300, v2_3_302, v2_3_303, v2_3_330, v2_3_332, v2_3_333]

lemma v3_3_022 : F 3 3 ![0, 2, 2] = 0 := by
  rw [st_3_022]

lemma v3_3_023 : F 3 3 ![0, 2, 3] = 190 := by
  rw [st_3_023]; simp only [v2_4_100, v2_4_101, v2_4_102, v2_4_110, v2_4_111, v2_4_112, v2_4_300, v2_4_301, v2_4_302, v2_4_310, v2_4_311, v2_4_312]

lemma v3_3_030 : F 3 3 ![0, 3, 0] = 108 := by
  rw [st_3_030]; simp only [v2_4_111, v2_4_112, v2_4_113, v2_4_121, v2_4_122, v2_4_123, v2_4_211, v2_4_212, v2_4_213, v2_4_221, v2_4_222, v2_4_223]

lemma v3_3_031 : F 3 3 ![0, 3, 1] = 190 := by
  rw [st_3_031]; simp only [v2_4_100, v2_4_102, v2_4_103, v2_4_120, v2_4_122, v2_4_123, v2_4_200, v2_4_202, v2_4_203, v2_4_220, v2_4_222, v2_4_223]

lemma v3_3_032 : F 3 3 ![0, 3, 2] = 190 := by
  rw [st_3_032]; simp only [v2_4_100, v2_4_101, v2_4_103, v2_4_110, v2_4_111, v2_4_113, v2_4_200, v2_4_201, v2_4_203, v2_4_210, v2_4_211, v2_4_213]

lemma v3_3_033 : F 3 3 ![0, 3, 3] = 0 := by
  rw [st_3_033]

lemma v3_3_100 : F 3 3 ![1, 0, 0] = 0 := by
  rw [st_3_100]

lemma v3_3_101 : F 3 3 ![1, 0, 1] = 108 := by
  rw [st_3_101]; simp only [v2_3_220, v2_3_222, v2_3_223, v2_3_230, v2_3_232, v2_3_233, v2_3_320, v2_3_322, v2_3_323, v2_3_330, v2_3_332, v2_3_333]

lemma v3_3_102 : F 3 3 ![1, 0, 2] = 190 := by
  rw [st_3_102]; simp only [v2_3_210, v2_3_211, v2_3_213, v2_3_230, v2_3_231, v2_3_233, v2_3_310, v2_3_311, v2_3_313, v2_3_330, v2_3_331, v2_3_333]

lemma v3_3_103 : F 3 3 ![1, 0, 3] = 190 := by
  rw [st_3_103]; simp only [v2_4_210, v2_4_211, v2_4_212, v2_4_220, v2_4_221, v2_4_222, v2_4_310, v2_4_311, v2_4_312, v2_4_320, v2_4_321, v2_4_322]

lemma v3_3_110 : F 3 3 ![1, 1, 0] = 0 := by
  rw [st_3_110]

lemma v3_3_111 : F 3 3 ![1, 1, 1] = 0 := by
  rw [st_3_111]

lemma v3_3_112 : F 3 3 ![1, 1, 2] = 0 := by
  rw [st_3_112]

lemma v3_3_113 : F 3 3 ![1, 1, 3] = 0 := by
  rw [st_3_113]

lemma v3_3_120 : F 3 3 ![1, 2, 0] = 190 := by
  rw [st_3_120]; simp only [v2_3_011, v2_3_012, v2_3_013, v2_3_031, v2_3_032, v2_3_033, v2_3_311, v2_3_312, v2_3_313, v2_3_331, v2_3_332, v2_3_333]

lemma v3_3_121 : F 3 3 ![1, 2, 1] = 108 := by
  rw [st_3_121]; simp only [v2_3_000, v2_3_002, v2_3_003, v2_3_030, v2_3_032, v2_3_033, v2_3_300, v2_3_302, v2_3_303, v2_3_330, v2_3_332, v2_3_333]

lemma v3_3_122 : F 3 3 ![1, 2, 2] = 0 := by
  rw [st_3_122]

lemma v3_3_123 : F 3 3 ![1, 2, 3] = 190 := by
  rw [st_3_123]; simp only [v2_4_000, v2_4_001, v2_4_002, v2_4_010, v2_4_011, v2_4_012, v2_4_300, v2_4_301, v2_4_302, v2_4_310, v2_4_311, v2_4_312]

lemma v3_3_130 : F 3 3 ![1, 3, 0] = 190 := by
  rw [st_3_130]; simp only [v2_4_011, v2_4_012, v2_4_013, v2_4_021, v2_4_022, v2_4_023, v2_4_211, v2_4_212, v2_4_213, v2_4_221, v2_4_222, v2_4_223]

lemma v3_3_131 : F 3 3 ![1, 3, 1] = 108 := by
  rw [st_3_131]; simp only [v2_4_000, v2_4_002, v2_4_003, v2_4_020, v2_4_022, v2_4_023, v2_4_200, v2_4_202, v2_4_203, v2_4_220, v2_4_222, v2_4_223]

lemma v3_3_132 : F 3 3 ![1, 3, 2] = 190 := by
  rw [st_3_132]; simp only [v2_4_000, v2_4_001, v2_4_003, v2_4_010, v2_4_011, v2_4_013, v2_4_200, v2_4_201, v2_4_203, v2_4_210, v2_4_211, v2_4_213]

lemma v3_3_133 : F 3 3 ![1, 3, 3] = 0 := by
  rw [st_3_133]

lemma v3_3_200 : F 3 3 ![2, 0, 0] = 0 := by
  rw [st_3_200]

lemma v3_3_201 : F 3 3 ![2, 0, 1] = 190 := by
  rw [st_3_201]; simp only [v2_3_120, v2_3_122, v2_3_123, v2_3_130, v2_3_132, v2_3_133, v2_3_320, v2_3_322, v2_3_323, v2_3_330, v2_3_332, v2_3_333]

lemma v3_3_202 : F 3 3 ![2, 0, 2] = 108 := by
  rw [st_3_202]; simp only [v2_3_110, v2_3_111, v2_3_113, v2_3_130, v2_3_131, v2_3_133, v2_3_310, v2_3_311, v2_3_313, v2_3_330, v2_3_331, v2_3_333]

lemma v3_3_203 : F 3 3 ![2, 0, 3] = 190 := by
  rw [st_3_203]; simp only [v2_4_110, v2_4_111, v2_4_112, v2_4_120, v2_4_121, v2_4_122, v2_4_310, v2_4_311, v2_4_312, v2_4_320, v2_4_321, v2_4_322]

lemma v3_3_210 : F 3 3 ![2, 1, 0] = 190 := by
  rw [st_3_210]; simp only [v2_3_021, v2_3_022, v2_3_023, v2_3_031, v2_3_032, v2_3_033, v2_3_321, v2_3_322, v2_3_323, v2_3_331, v2_3_332, v2_3_333]

lemma v3_3_211 : F 3 3 ![2, 1, 1] = 0 := by
  rw [st_3_211]

lemma v3_3_212 : F 3 3 ![2, 1, 2] = 108 := by
  rw [st_3_212]; simp only [v2_3_000, v2_3_001, v2_3_003, v2_3_030, v2_3_031, v2_3_033, v2_3_300, v2_3_301, v2_3_303, v2_3_330, v2_3_331, v2_3_333]

lemma v3_3_213 : F 3 3 ![2, 1, 3] = 190 := by
  rw [st_3_213]; simp only [v2_4_000, v2_4_001, v2_4_002, v2_4_020, v2_4_021, v2_4_022, v2_4_300, v2_4_301, v2_4_302, v2_4_320, v2_4_321, v2_4_322]

lemma v3_3_220 : F 3 3 ![2, 2, 0] = 0 := by
  rw [st_3_220]

lemma v3_3_221 : F 3 3 ![2, 2, 1] = 0 := by
  rw [st_3_221]

lemma v3_3_222 : F 3 3 ![2, 2, 2] = 0 := by
  rw [st_3_222]

lemma v3_3_223 : F 3 3 ![2, 2, 3] = 0 := by
  rw [st_3_223]

lemma v3_3_230 : F 3 3 ![2, 3, 0] = 190 := by
  rw [st_3_230]; simp only [v2_4_011, v2_4_012, v2_4_013, v2_4_021, v2_4_022, v2_4_023, v2_4_111, v2_4_112, v2_4_113, v2_4_121, v2_4_122, v2_4_123]

lemma v3_3_231 : F 3 3 ![2, 3, 1] = 190 := by
  rw [st_3_231]; simp only [v2_4_000, v2_4_002, v2_4_003, v2_4_020, v2_4_022, v2_4_023, v2_4_100, v2_4_102, v2_4_103, v2_4_120, v2_4_122, v2_4_123]

lemma v3_3_232 : F 3 3 ![2, 3, 2] = 108 := by
  rw [st_3_232]; simp only [v2_4_000, v2_4_001, v2_4_003, v2_4_010, v2_4_011, v2_4_013, v2_4_100, v2_4_101, v2_4_103, v2_4_110, v2_4_111, v2_4_113]

lemma v3_3_233 : F 3 3 ![2, 3, 3] = 0 := by
  rw [st_3_233]

lemma v3_3_300 : F 3 3 ![3, 0, 0] = 0 := by
  rw [st_3_300]

lemma v3_3_301 : F 3 3 ![3, 0, 1] = 190 := by
  rw [st_3_301]; simp only [v2_4_120, v2_4_122, v2_4_123, v2_4_130, v2_4_132, v2_4_133, v2_4_220, v2_4_222, v2_4_223, v2_4_230, v2_4_232, v2_4_233]

lemma v3_3_302 : F 3 3 ![3, 0, 2] = 190 := by
  rw [st_3_302]; simp only [v2_4_110, v2_4_111, v2_4_113, v2_4_130, v2_4_131, v2_4_133, v2_4_210, v2_4_211, v2_4_213, v2_4_230, v2_4_231, v2_4_233]

lemma v3_3_303 : F 3 3 ![3, 0, 3] = 108 := by
  rw [st_3_303]; simp only [v2_4_110, v2_4_111, v2_4_112, v2_4_120, v2_4_121, v2_4_122, v2_4_210, v2_4_211, v2_4_212, v2_4_220, v2_4_221, v2_4_222]

lemma v3_3_310 : F 3 3 ![3, 1, 0] = 190 := by
  rw [st_3_310]; simp only [v2_4_021, v2_4_022, v2_4_023, v2_4_031, v2_4_032, v2_4_033, v2_4_221, v2_4_222, v2_4_223, v2_4_231, v2_4_232, v2_4_233]

lemma v3_3_311 : F 3 3 ![3, 1, 1] = 0 := by
  rw [st_3_311]

lemma v3_3_312 : F 3 3 ![3, 1, 2] = 190 := by
  rw [st_3_312]; simp only [v2_4_000, v2_4_001, v2_4_003, v2_4_030, v2_4_031, v2_4_033, v2_4_200, v2_4_201, v2_4_203, v2_4_230, v2_4_231, v2_4_233]

lemma v3_3_313 : F 3 3 ![3, 1, 3] = 108 := by
  rw [st_3_313]; simp only [v2_4_000, v2_4_001, v2_4_002, v2_4_020, v2_4_021, v2_4_022, v2_4_200, v2_4_201, v2_4_202, v2_4_220, v2_4_221, v2_4_222]

lemma v3_3_320 : F 3 3 ![3, 2, 0] = 190 := by
  rw [st_3_320]; simp only [v2_4_011, v2_4_012, v2_4_013, v2_4_031, v2_4_032, v2_4_033, v2_4_111, v2_4_112, v2_4_113, v2_4_131, v2_4_132, v2_4_133]

lemma v3_3_321 : F 3 3 ![3, 2, 1] = 190 := by
  rw [st_3_321]; simp only [v2_4_000, v2_4_002, v2_4_003, v2_4_030, v2_4_032, v2_4_033, v2_4_100, v2_4_102, v2_4_103, v2_4_130, v2_4_132, v2_4_133]

lemma v3_3_322 : F 3 3 ![3, 2, 2] = 0 := by
  rw [st_3_322]

lemma v3_3_323 : F 3 3 ![3, 2, 3] = 108 := by
  rw [st_3_323]; simp only [v2_4_000, v2_4_001, v2_4_002, v2_4_010, v2_4_011, v2_4_012, v2_4_100, v2_4_101, v2_4_102, v2_4_110, v2_4_111, v2_4_112]

lemma v3_3_330 : F 3 3 ![3, 3, 0] = 0 := by
  rw [st_3_330]

lemma v3_3_331 : F 3 3 ![3, 3, 1] = 0 := by
  rw [st_3_331]

lemma v3_3_332 : F 3 3 ![3, 3, 2] = 0 := by
  rw [st_3_332]

lemma v3_3_333 : F 3 3 ![3, 3, 3] = 0 := by
  rw [st_3_333]

lemma v3_4_000 : F 3 4 ![0, 0, 0] = 0 := by
  rw [st_4_000]

lemma v3_4_001 : F 3 4 ![0, 0, 1] = 0 := by
  rw [st_4_001]

lemma v3_4_002 : F 3 4 ![0, 0, 2] = 0 := by
  rw [st_4_002]

lemma v3_4_003 : F 3 4 ![0, 0, 3] = 0 := by
  rw [st_4_003]

lemma v3_4_010 : F 3 4 ![0, 1, 0] = 108 := by
  rw [st_4_010]; simp only [v2_4_221, v2_4_222, v2_4_223, v2_4_231, v2_4_232, v2_4_233, v2_4_321, v2_4_322, v2_4_323, v2_4_331, v2_4_332, v2_4_333]

lemma v3_4_011 : F 3 4 ![0, 1, 1] = 0 := by
  rw [st_4_011]

lemma v3_4_012 : F 3 4 ![0, 1, 2] = 190 := by
  rw [st_4_012]; simp only [v2_4_200, v2_4_201, v2_4_203, v2_4_230, v2_4_231, v2_4_233, v2_4_300, v2_4_301, v2_4_303, v2_4_330, v2_4_331, v2_4_333]

lemma v3_4_013 : F 3 4 ![0, 1, 3] = 190 := by
  rw [st_4_013]; simp only [v2_4_200, v2_4_201, v2_4_202, v2_4_220, v2_4_221, v2_4_222, v2_4_300, v2_4_301, v2_4_302, v2_4_320, v2_4_321, v2_4_322]

lemma v3_4_020 : F 3 4 ![0, 2, 0] = 108 := by
  rw [st_4_020]; simp only [v2_4_111, v2_4_112, v2_4_113, v2_4_131, v2_4_132, v2_4_133, v2_4_311, v2_4_312, v2_4_313, v2_4_331, v2_4_332, v2_4_333]

lemma v3_4_021 : F 3 4 ![0, 2, 1] = 190 := by
  rw [st_4_021]; simp only [v2_4_100, v2_4_102, v2_4_103, v2_4_130, v2_4_132, v2_4_133, v2_4_300, v2_4_302, v2_4_303, v2_4_330, v2_4_332, v2_4_333]

lemma v3_4_022 : F 3 4 ![0, 2, 2] = 0 := by
  rw [st_4_022]

lemma v3_4_023 : F 3 4 ![0, 2, 3] = 190 := by
  rw [st_4_023]; simp only [v2_4_100, v2_4_101, v2_4_102, v2_4_110, v2_4_111, v2_4_112, v2_4_300, v2_4_301, v2_4_302, v2_4_310, v2_4_311, v2_4_312]

lemma v3_4_030 : F 3 4 ![0, 3, 0] = 108 := by
  rw [st_4_030]; simp only [v2_4_111, v2_4_112, v2_4_113, v2_4_121, v2_4_122, v2_4_123, v2_4_211, v2_4_212, v2_4_213, v2_4_221, v2_4_222, v2_4_223]

lemma v3_4_031 : F 3 4 ![0, 3, 1] = 190 := by
  rw [st_4_031]; simp only [v2_4_100, v2_4_102, v2_4_103, v2_4_120, v2_4_122, v2_4_123, v2_4_200, v2_4_202, v2_4_203, v2_4_220, v2_4_222, v2_4_223]

lemma v3_4_032 : F 3 4 ![0, 3, 2] = 190 := by
  rw [st_4_032]; simp only [v2_4_100, v2_4_101, v2_4_103, v2_4_110, v2_4_111, v2_4_113, v2_4_200, v2_4_201, v2_4_203, v2_4_210, v2_4_211, v2_4_213]

lemma v3_4_033 : F 3 4 ![0, 3, 3] = 0 := by
  rw [st_4_033]

lemma v3_4_100 : F 3 4 ![1, 0, 0] = 0 := by
  rw [st_4_100]

lemma v3_4_101 : F 3 4 ![1, 0, 1] = 108 := by
  rw [st_4_101]; simp only [v2_4_220, v2_4_222, v2_4_223, v2_4_230, v2_4_232, v2_4_233, v2_4_320, v2_4_322, v2_4_323, v2_4_330, v2_4_332, v2_4_333]

lemma v3_4_102 : F 3 4 ![1, 0, 2] = 190 := by
  rw [st_4_102]; simp only [v2_4_210, v2_4_211, v2_4_213, v2_4_230, v2_4_231, v2_4_233, v2_4_310, v2_4_311, v2_4_313, v2_4_330, v2_4_331, v2_4_333]

lemma v3_4_103 : F 3 4 ![1, 0, 3] = 190 := by
  rw [st_4_103]; simp only [v2_4_210, v2_4_211, v2_4_212, v2_4_220, v2_4_221, v2_4_222, v2_4_310, v2_4_311, v2_4_312, v2_4_320, v2_4_321, v2_4_322]

lemma v3_4_110 : F 3 4 ![1, 1, 0] = 0 := by
  rw [st_4_110]

lemma v3_4_111 : F 3 4 ![1, 1, 1] = 0 := by
  rw [st_4_111]

lemma v3_4_112 : F 3 4 ![1, 1, 2] = 0 := by
  rw [st_4_112]

lemma v3_4_113 : F 3 4 ![1, 1, 3] = 0 := by
  rw [st_4_113]

lemma v3_4_120 : F 3 4 ![1, 2, 0] = 190 := by
  rw [st_4_120]; simp only [v2_4_011, v2_4_012, v2_4_013, v2_4_031, v2_4_032, v2_4_033, v2_4_311, v2_4_312, v2_4_313, v2_4_331, v2_4_332, v2_4_333]

lemma v3_4_121 : F 3 4 ![1, 2, 1] = 108 := by
  rw [st_4_121]; simp only [v2_4_000, v2_4_002, v2_4_003, v2_4_030, v2_4_032, v2_4_033, v2_4_300, v2_4_302, v2_4_303, v2_4_330, v2_4_332, v2_4_333]

lemma v3_4_122 : F 3 4 ![1, 2, 2] = 0 := by
  rw [st_4_122]

lemma v3_4_123 : F 3 4 ![1, 2, 3] = 190 := by
  rw [st_4_123]; simp only [v2_4_000, v2_4_001, v2_4_002, v2_4_010, v2_4_011, v2_4_012, v2_4_300, v2_4_301, v2_4_302, v2_4_310, v2_4_311, v2_4_312]

lemma v3_4_130 : F 3 4 ![1, 3, 0] = 190 := by
  rw [st_4_130]; simp only [v2_4_011, v2_4_012, v2_4_013, v2_4_021, v2_4_022, v2_4_023, v2_4_211, v2_4_212, v2_4_213, v2_4_221, v2_4_222, v2_4_223]

lemma v3_4_131 : F 3 4 ![1, 3, 1] = 108 := by
  rw [st_4_131]; simp only [v2_4_000, v2_4_002, v2_4_003, v2_4_020, v2_4_022, v2_4_023, v2_4_200, v2_4_202, v2_4_203, v2_4_220, v2_4_222, v2_4_223]

lemma v3_4_132 : F 3 4 ![1, 3, 2] = 190 := by
  rw [st_4_132]; simp only [v2_4_000, v2_4_001, v2_4_003, v2_4_010, v2_4_011, v2_4_013, v2_4_200, v2_4_201, v2_4_203, v2_4_210, v2_4_211, v2_4_213]

lemma v3_4_133 : F 3 4 ![1, 3, 3] = 0 := by
  rw [st_4_133]

lemma v3_4_200 : F 3 4 ![2, 0, 0] = 0 := by
  rw [st_4_200]

lemma v3_4_201 : F 3 4 ![2, 0, 1] = 190 := by
  rw [st_4_201]; simp only [v2_4_120, v2_4_122, v2_4_123, v2_4_130, v2_4_132, v2_4_133, v2_4_320, v2_4_322, v2_4_323, v2_4_330, v2_4_332, v2_4_333]

lemma v3_4_202 : F 3 4 ![2, 0, 2] = 108 := by
  rw [st_4_202]; simp only [v2_4_110, v2_4_111, v2_4_113, v2_4_130, v2_4_131, v2_4_133, v2_4_310, v2_4_311, v2_4_313, v2_4_330, v2_4_331, v2_4_333]

lemma v3_4_203 : F 3 4 ![2, 0, 3] = 190 := by
  rw [st_4_203]; simp only [v2_4_110, v2_4_111, v2_4_112, v2_4_120, v2_4_121, v2_4_122, v2_4_310, v2_4_311, v2_4_312, v2_4_320, v2_4_321, v2_4_322]

lemma v3_4_210 : F 3 4 ![2, 1, 0] = 190 := by
  rw [st_4_210]; simp only [v2_4_021, v2_4_022, v2_4_023, v2_4_031, v2_4_032, v2_4_033, v2_4_321, v2_4_322, v2_4_323, v2_4_331, v2_4_332, v2_4_333]

lemma v3_4_211 : F 3 4 ![2, 1, 1] = 0 := by
  rw [st_4_211]

lemma v3_4_212 : F 3 4 ![2, 1, 2] = 108 := by
  rw [st_4_212]; simp only [v2_4_000, v2_4_001, v2_4_003, v2_4_030, v2_4_031, v2_4_033, v2_4_300, v2_4_301, v2_4_303, v2_4_330, v2_4_331, v2_4_333]

lemma v3_4_213 : F 3 4 ![2, 1, 3] = 190 := by
  rw [st_4_213]; simp only [v2_4_000, v2_4_001, v2_4_002, v2_4_020, v2_4_021, v2_4_022, v2_4_300, v2_4_301, v2_4_302, v2_4_320, v2_4_321, v2_4_322]

lemma v3_4_220 : F 3 4 ![2, 2, 0] = 0 := by
  rw [st_4_220]

lemma v3_4_221 : F 3 4 ![2, 2, 1] = 0 := by
  rw [st_4_221]

lemma v3_4_222 : F 3 4 ![2, 2, 2] = 0 := by
  rw [st_4_222]

lemma v3_4_223 : F 3 4 ![2, 2, 3] = 0 := by
  rw [st_4_223]

lemma v3_4_230 : F 3 4 ![2, 3, 0] = 190 := by
  rw [st_4_230]; simp only [v2_4_011, v2_4_012, v2_4_013, v2_4_021, v2_4_022, v2_4_023, v2_4_111, v2_4_112, v2_4_113, v2_4_121, v2_4_122, v2_4_123]

lemma v3_4_231 : F 3 4 ![2, 3, 1] = 190 := by
  rw [st_4_231]; simp only [v2_4_000, v2_4_002, v2_4_003, v2_4_020, v2_4_022, v2_4_023, v2_4_100, v2_4_102, v2_4_103, v2_4_120, v2_4_122, v2_4_123]

lemma v3_4_232 : F 3 4 ![2, 3, 2] = 108 := by
  rw [st_4_232]; simp only [v2_4_000, v2_4_001, v2_4_003, v2_4_010, v2_4_011, v2_4_013, v2_4_100, v2_4_101, v2_4_103, v2_4_110, v2_4_111, v2_4_113]

lemma v3_4_233 : F 3 4 ![2, 3, 3] = 0 := by
  rw [st_4_233]

lemma v3_4_300 : F 3 4 ![3, 0, 0] = 0 := by
  rw [st_4_300]

lemma v3_4_301 : F 3 4 ![3, 0, 1] = 190 := by
  rw [st_4_301]; simp only [v2_4_120, v2_4_122, v2_4_123, v2_4_130, v2_4_132, v2_4_133, v2_4_220, v2_4_222, v2_4_223, v2_4_230, v2_4_232, v2_4_233]

lemma v3_4_302 : F 3 4 ![3, 0, 2] = 190 := by
  rw [st_4_302]; simp only [v2_4_110, v2_4_111, v2_4_113, v2_4_130, v2_4_131, v2_4_133, v2_4_210, v2_4_211, v2_4_213, v2_4_230, v2_4_231, v2_4_233]

lemma v3_4_303 : F 3 4 ![3, 0, 3] = 108 := by
  rw [st_4_303]; simp only [v2_4_110, v2_4_111, v2_4_112, v2_4_120, v2_4_121, v2_4_122, v2_4_210, v2_4_211, v2_4_212, v2_4_220, v2_4_221, v2_4_222]

lemma v3_4_310 : F 3 4 ![3, 1, 0] = 190 := by
  rw [st_4_310]; simp only [v2_4_021, v2_4_022, v2_4_023, v2_4_031, v2_4_032, v2_4_033, v2_4_221, v2_4_222, v2_4_223, v2_4_231, v2_4_232, v2_4_233]

lemma v3_4_311 : F 3 4 ![3, 1, 1] = 0 := by
  rw [st_4_311]

lemma v3_4_312 : F 3 4 ![3, 1, 2] = 190 := by
  rw [st_4_312]; simp only [v2_4_000, v2_4_001, v2_4_003, v2_4_030, v2_4_031, v2_4_033, v2_4_200, v2_4_201, v2_4_203, v2_4_230, v2_4_231, v2_4_233]

lemma v3_4_313 : F 3 4 ![3, 1, 3] = 108 := by
  rw [st_4_313]; simp only [v2_4_000, v2_4_001, v2_4_002, v2_4_020, v2_4_021, v2_4_022, v2_4_200, v2_4_201, v2_4_202, v2_4_220, v2_4_221, v2_4_222]

lemma v3_4_320 : F 3 4 ![3, 2, 0] = 190 := by
  rw [st_4_320]; simp only [v2_4_011, v2_4_012, v2_4_013, v2_4_031, v2_4_032, v2_4_033, v2_4_111, v2_4_112, v2_4_113, v2_4_131, v2_4_132, v2_4_133]

lemma v3_4_321 : F 3 4 ![3, 2, 1] = 190 := by
  rw [st_4_321]; simp only [v2_4_000, v2_4_002, v2_4_003, v2_4_030, v2_4_032, v2_4_033, v2_4_100, v2_4_102, v2_4_103, v2_4_130, v2_4_132, v2_4_133]

lemma v3_4_322 : F 3 4 ![3, 2, 2] = 0 := by
  rw [st_4_322]

lemma v3_4_323 : F 3 4 ![3, 2, 3] = 108 := by
  rw [st_4_323]; simp only [v2_4_000, v2_4_001, v2_4_002, v2_4_010, v2_4_011, v2_4_012, v2_4_100, v2_4_101, v2_4_102, v2_4_110, v2_4_111, v2_4_112]

lemma v3_4_330 : F 3 4 ![3, 3, 0] = 0 := by
  rw [st_4_330]

lemma v3_4_331 : F 3 4 ![3, 3, 1] = 0 := by
  rw [st_4_331]

lemma v3_4_332 : F 3 4 ![3, 3, 2] = 0 := by
  rw [st_4_332]

lemma v3_4_333 : F 3 4 ![3, 3, 3] = 0 := by
  rw [st_4_333]

/-- The defect of the recurrence for the counts from a given state. -/
def D (m N : ℕ) (r : R) : ℤ := (F (m + 3) N r : ℤ) - ((7 : ℤ) * (F (m + 2) N r : ℤ) + (-8 : ℤ) * (F (m + 1) N r : ℤ))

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

lemma d0_0_003 : D 0 0 ![0, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_003, v2_0_003, v3_0_003]; norm_num

lemma d0_0_010 : D 0 0 ![0, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_010, v2_0_010, v3_0_010]; norm_num

lemma d0_0_011 : D 0 0 ![0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_011, v2_0_011, v3_0_011]; norm_num

lemma d0_0_012 : D 0 0 ![0, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_012, v2_0_012, v3_0_012]; norm_num

lemma d0_0_013 : D 0 0 ![0, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_013, v2_0_013, v3_0_013]; norm_num

lemma d0_0_020 : D 0 0 ![0, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_020, v2_0_020, v3_0_020]; norm_num

lemma d0_0_021 : D 0 0 ![0, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_021, v2_0_021, v3_0_021]; norm_num

lemma d0_0_022 : D 0 0 ![0, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_022, v2_0_022, v3_0_022]; norm_num

lemma d0_0_023 : D 0 0 ![0, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_023, v2_0_023, v3_0_023]; norm_num

lemma d0_0_030 : D 0 0 ![0, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_030, v2_0_030, v3_0_030]; norm_num

lemma d0_0_031 : D 0 0 ![0, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_031, v2_0_031, v3_0_031]; norm_num

lemma d0_0_032 : D 0 0 ![0, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_032, v2_0_032, v3_0_032]; norm_num

lemma d0_0_033 : D 0 0 ![0, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_033, v2_0_033, v3_0_033]; norm_num

lemma d0_0_100 : D 0 0 ![1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_100, v2_0_100, v3_0_100]; norm_num

lemma d0_0_101 : D 0 0 ![1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_101, v2_0_101, v3_0_101]; norm_num

lemma d0_0_102 : D 0 0 ![1, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_102, v2_0_102, v3_0_102]; norm_num

lemma d0_0_103 : D 0 0 ![1, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_103, v2_0_103, v3_0_103]; norm_num

lemma d0_0_110 : D 0 0 ![1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_110, v2_0_110, v3_0_110]; norm_num

lemma d0_0_111 : D 0 0 ![1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_111, v2_0_111, v3_0_111]; norm_num

lemma d0_0_112 : D 0 0 ![1, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_112, v2_0_112, v3_0_112]; norm_num

lemma d0_0_113 : D 0 0 ![1, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_113, v2_0_113, v3_0_113]; norm_num

lemma d0_0_120 : D 0 0 ![1, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_120, v2_0_120, v3_0_120]; norm_num

lemma d0_0_121 : D 0 0 ![1, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_121, v2_0_121, v3_0_121]; norm_num

lemma d0_0_122 : D 0 0 ![1, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_122, v2_0_122, v3_0_122]; norm_num

lemma d0_0_123 : D 0 0 ![1, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_123, v2_0_123, v3_0_123]; norm_num

lemma d0_0_130 : D 0 0 ![1, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_130, v2_0_130, v3_0_130]; norm_num

lemma d0_0_131 : D 0 0 ![1, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_131, v2_0_131, v3_0_131]; norm_num

lemma d0_0_132 : D 0 0 ![1, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_132, v2_0_132, v3_0_132]; norm_num

lemma d0_0_133 : D 0 0 ![1, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_133, v2_0_133, v3_0_133]; norm_num

lemma d0_0_200 : D 0 0 ![2, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_200, v2_0_200, v3_0_200]; norm_num

lemma d0_0_201 : D 0 0 ![2, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_201, v2_0_201, v3_0_201]; norm_num

lemma d0_0_202 : D 0 0 ![2, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_202, v2_0_202, v3_0_202]; norm_num

lemma d0_0_203 : D 0 0 ![2, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_203, v2_0_203, v3_0_203]; norm_num

lemma d0_0_210 : D 0 0 ![2, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_210, v2_0_210, v3_0_210]; norm_num

lemma d0_0_211 : D 0 0 ![2, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_211, v2_0_211, v3_0_211]; norm_num

lemma d0_0_212 : D 0 0 ![2, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_212, v2_0_212, v3_0_212]; norm_num

lemma d0_0_213 : D 0 0 ![2, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_213, v2_0_213, v3_0_213]; norm_num

lemma d0_0_220 : D 0 0 ![2, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_220, v2_0_220, v3_0_220]; norm_num

lemma d0_0_221 : D 0 0 ![2, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_221, v2_0_221, v3_0_221]; norm_num

lemma d0_0_222 : D 0 0 ![2, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_222, v2_0_222, v3_0_222]; norm_num

lemma d0_0_223 : D 0 0 ![2, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_223, v2_0_223, v3_0_223]; norm_num

lemma d0_0_230 : D 0 0 ![2, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_230, v2_0_230, v3_0_230]; norm_num

lemma d0_0_231 : D 0 0 ![2, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_231, v2_0_231, v3_0_231]; norm_num

lemma d0_0_232 : D 0 0 ![2, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_232, v2_0_232, v3_0_232]; norm_num

lemma d0_0_233 : D 0 0 ![2, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_233, v2_0_233, v3_0_233]; norm_num

lemma d0_0_300 : D 0 0 ![3, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_300, v2_0_300, v3_0_300]; norm_num

lemma d0_0_301 : D 0 0 ![3, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_301, v2_0_301, v3_0_301]; norm_num

lemma d0_0_302 : D 0 0 ![3, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_302, v2_0_302, v3_0_302]; norm_num

lemma d0_0_303 : D 0 0 ![3, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_303, v2_0_303, v3_0_303]; norm_num

lemma d0_0_310 : D 0 0 ![3, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_310, v2_0_310, v3_0_310]; norm_num

lemma d0_0_311 : D 0 0 ![3, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_311, v2_0_311, v3_0_311]; norm_num

lemma d0_0_312 : D 0 0 ![3, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_312, v2_0_312, v3_0_312]; norm_num

lemma d0_0_313 : D 0 0 ![3, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_313, v2_0_313, v3_0_313]; norm_num

lemma d0_0_320 : D 0 0 ![3, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_320, v2_0_320, v3_0_320]; norm_num

lemma d0_0_321 : D 0 0 ![3, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_321, v2_0_321, v3_0_321]; norm_num

lemma d0_0_322 : D 0 0 ![3, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_322, v2_0_322, v3_0_322]; norm_num

lemma d0_0_323 : D 0 0 ![3, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_323, v2_0_323, v3_0_323]; norm_num

lemma d0_0_330 : D 0 0 ![3, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_0_330, v2_0_330, v3_0_330]; norm_num

lemma d0_0_331 : D 0 0 ![3, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_0_331, v2_0_331, v3_0_331]; norm_num

lemma d0_0_332 : D 0 0 ![3, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_0_332, v2_0_332, v3_0_332]; norm_num

lemma d0_0_333 : D 0 0 ![3, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_0_333, v2_0_333, v3_0_333]; norm_num

lemma d0_1_000 : D 0 1 ![0, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_000, v2_1_000, v3_1_000]; norm_num

lemma d0_1_001 : D 0 1 ![0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_001, v2_1_001, v3_1_001]; norm_num

lemma d0_1_002 : D 0 1 ![0, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_002, v2_1_002, v3_1_002]; norm_num

lemma d0_1_003 : D 0 1 ![0, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_003, v2_1_003, v3_1_003]; norm_num

lemma d0_1_010 : D 0 1 ![0, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_010, v2_1_010, v3_1_010]; norm_num

lemma d0_1_011 : D 0 1 ![0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_011, v2_1_011, v3_1_011]; norm_num

lemma d0_1_012 : D 0 1 ![0, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_012, v2_1_012, v3_1_012]; norm_num

lemma d0_1_013 : D 0 1 ![0, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_013, v2_1_013, v3_1_013]; norm_num

lemma d0_1_020 : D 0 1 ![0, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_020, v2_1_020, v3_1_020]; norm_num

lemma d0_1_021 : D 0 1 ![0, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_021, v2_1_021, v3_1_021]; norm_num

lemma d0_1_022 : D 0 1 ![0, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_022, v2_1_022, v3_1_022]; norm_num

lemma d0_1_023 : D 0 1 ![0, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_023, v2_1_023, v3_1_023]; norm_num

lemma d0_1_030 : D 0 1 ![0, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_030, v2_1_030, v3_1_030]; norm_num

lemma d0_1_031 : D 0 1 ![0, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_031, v2_1_031, v3_1_031]; norm_num

lemma d0_1_032 : D 0 1 ![0, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_032, v2_1_032, v3_1_032]; norm_num

lemma d0_1_033 : D 0 1 ![0, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_033, v2_1_033, v3_1_033]; norm_num

lemma d0_1_100 : D 0 1 ![1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_100, v2_1_100, v3_1_100]; norm_num

lemma d0_1_101 : D 0 1 ![1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_101, v2_1_101, v3_1_101]; norm_num

lemma d0_1_102 : D 0 1 ![1, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_102, v2_1_102, v3_1_102]; norm_num

lemma d0_1_103 : D 0 1 ![1, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_103, v2_1_103, v3_1_103]; norm_num

lemma d0_1_110 : D 0 1 ![1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_110, v2_1_110, v3_1_110]; norm_num

lemma d0_1_111 : D 0 1 ![1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_111, v2_1_111, v3_1_111]; norm_num

lemma d0_1_112 : D 0 1 ![1, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_112, v2_1_112, v3_1_112]; norm_num

lemma d0_1_113 : D 0 1 ![1, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_113, v2_1_113, v3_1_113]; norm_num

lemma d0_1_120 : D 0 1 ![1, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_120, v2_1_120, v3_1_120]; norm_num

lemma d0_1_121 : D 0 1 ![1, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_121, v2_1_121, v3_1_121]; norm_num

lemma d0_1_122 : D 0 1 ![1, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_122, v2_1_122, v3_1_122]; norm_num

lemma d0_1_123 : D 0 1 ![1, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_123, v2_1_123, v3_1_123]; norm_num

lemma d0_1_130 : D 0 1 ![1, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_130, v2_1_130, v3_1_130]; norm_num

lemma d0_1_131 : D 0 1 ![1, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_131, v2_1_131, v3_1_131]; norm_num

lemma d0_1_132 : D 0 1 ![1, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_132, v2_1_132, v3_1_132]; norm_num

lemma d0_1_133 : D 0 1 ![1, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_133, v2_1_133, v3_1_133]; norm_num

lemma d0_1_200 : D 0 1 ![2, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_200, v2_1_200, v3_1_200]; norm_num

lemma d0_1_201 : D 0 1 ![2, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_201, v2_1_201, v3_1_201]; norm_num

lemma d0_1_202 : D 0 1 ![2, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_202, v2_1_202, v3_1_202]; norm_num

lemma d0_1_203 : D 0 1 ![2, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_203, v2_1_203, v3_1_203]; norm_num

lemma d0_1_210 : D 0 1 ![2, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_210, v2_1_210, v3_1_210]; norm_num

lemma d0_1_211 : D 0 1 ![2, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_211, v2_1_211, v3_1_211]; norm_num

lemma d0_1_212 : D 0 1 ![2, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_212, v2_1_212, v3_1_212]; norm_num

lemma d0_1_213 : D 0 1 ![2, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_213, v2_1_213, v3_1_213]; norm_num

lemma d0_1_220 : D 0 1 ![2, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_220, v2_1_220, v3_1_220]; norm_num

lemma d0_1_221 : D 0 1 ![2, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_221, v2_1_221, v3_1_221]; norm_num

lemma d0_1_222 : D 0 1 ![2, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_222, v2_1_222, v3_1_222]; norm_num

lemma d0_1_223 : D 0 1 ![2, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_223, v2_1_223, v3_1_223]; norm_num

lemma d0_1_230 : D 0 1 ![2, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_230, v2_1_230, v3_1_230]; norm_num

lemma d0_1_231 : D 0 1 ![2, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_231, v2_1_231, v3_1_231]; norm_num

lemma d0_1_232 : D 0 1 ![2, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_232, v2_1_232, v3_1_232]; norm_num

lemma d0_1_233 : D 0 1 ![2, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_233, v2_1_233, v3_1_233]; norm_num

lemma d0_1_300 : D 0 1 ![3, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_300, v2_1_300, v3_1_300]; norm_num

lemma d0_1_301 : D 0 1 ![3, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_301, v2_1_301, v3_1_301]; norm_num

lemma d0_1_302 : D 0 1 ![3, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_302, v2_1_302, v3_1_302]; norm_num

lemma d0_1_303 : D 0 1 ![3, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_303, v2_1_303, v3_1_303]; norm_num

lemma d0_1_310 : D 0 1 ![3, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_310, v2_1_310, v3_1_310]; norm_num

lemma d0_1_311 : D 0 1 ![3, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_311, v2_1_311, v3_1_311]; norm_num

lemma d0_1_312 : D 0 1 ![3, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_312, v2_1_312, v3_1_312]; norm_num

lemma d0_1_313 : D 0 1 ![3, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_313, v2_1_313, v3_1_313]; norm_num

lemma d0_1_320 : D 0 1 ![3, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_320, v2_1_320, v3_1_320]; norm_num

lemma d0_1_321 : D 0 1 ![3, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_321, v2_1_321, v3_1_321]; norm_num

lemma d0_1_322 : D 0 1 ![3, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_322, v2_1_322, v3_1_322]; norm_num

lemma d0_1_323 : D 0 1 ![3, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_323, v2_1_323, v3_1_323]; norm_num

lemma d0_1_330 : D 0 1 ![3, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_1_330, v2_1_330, v3_1_330]; norm_num

lemma d0_1_331 : D 0 1 ![3, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_1_331, v2_1_331, v3_1_331]; norm_num

lemma d0_1_332 : D 0 1 ![3, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_1_332, v2_1_332, v3_1_332]; norm_num

lemma d0_1_333 : D 0 1 ![3, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_1_333, v2_1_333, v3_1_333]; norm_num

lemma d0_2_000 : D 0 2 ![0, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_000, v2_2_000, v3_2_000]; norm_num

lemma d0_2_001 : D 0 2 ![0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_001, v2_2_001, v3_2_001]; norm_num

lemma d0_2_002 : D 0 2 ![0, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_002, v2_2_002, v3_2_002]; norm_num

lemma d0_2_003 : D 0 2 ![0, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_003, v2_2_003, v3_2_003]; norm_num

lemma d0_2_010 : D 0 2 ![0, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_010, v2_2_010, v3_2_010]; norm_num

lemma d0_2_011 : D 0 2 ![0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_011, v2_2_011, v3_2_011]; norm_num

lemma d0_2_012 : D 0 2 ![0, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_012, v2_2_012, v3_2_012]; norm_num

lemma d0_2_013 : D 0 2 ![0, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_013, v2_2_013, v3_2_013]; norm_num

lemma d0_2_020 : D 0 2 ![0, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_020, v2_2_020, v3_2_020]; norm_num

lemma d0_2_021 : D 0 2 ![0, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_021, v2_2_021, v3_2_021]; norm_num

lemma d0_2_022 : D 0 2 ![0, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_022, v2_2_022, v3_2_022]; norm_num

lemma d0_2_023 : D 0 2 ![0, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_023, v2_2_023, v3_2_023]; norm_num

lemma d0_2_030 : D 0 2 ![0, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_030, v2_2_030, v3_2_030]; norm_num

lemma d0_2_031 : D 0 2 ![0, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_031, v2_2_031, v3_2_031]; norm_num

lemma d0_2_032 : D 0 2 ![0, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_032, v2_2_032, v3_2_032]; norm_num

lemma d0_2_033 : D 0 2 ![0, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_033, v2_2_033, v3_2_033]; norm_num

lemma d0_2_100 : D 0 2 ![1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_100, v2_2_100, v3_2_100]; norm_num

lemma d0_2_101 : D 0 2 ![1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_101, v2_2_101, v3_2_101]; norm_num

lemma d0_2_102 : D 0 2 ![1, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_102, v2_2_102, v3_2_102]; norm_num

lemma d0_2_103 : D 0 2 ![1, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_103, v2_2_103, v3_2_103]; norm_num

lemma d0_2_110 : D 0 2 ![1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_110, v2_2_110, v3_2_110]; norm_num

lemma d0_2_111 : D 0 2 ![1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_111, v2_2_111, v3_2_111]; norm_num

lemma d0_2_112 : D 0 2 ![1, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_112, v2_2_112, v3_2_112]; norm_num

lemma d0_2_113 : D 0 2 ![1, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_113, v2_2_113, v3_2_113]; norm_num

lemma d0_2_120 : D 0 2 ![1, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_120, v2_2_120, v3_2_120]; norm_num

lemma d0_2_121 : D 0 2 ![1, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_121, v2_2_121, v3_2_121]; norm_num

lemma d0_2_122 : D 0 2 ![1, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_122, v2_2_122, v3_2_122]; norm_num

lemma d0_2_123 : D 0 2 ![1, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_123, v2_2_123, v3_2_123]; norm_num

lemma d0_2_130 : D 0 2 ![1, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_130, v2_2_130, v3_2_130]; norm_num

lemma d0_2_131 : D 0 2 ![1, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_131, v2_2_131, v3_2_131]; norm_num

lemma d0_2_132 : D 0 2 ![1, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_132, v2_2_132, v3_2_132]; norm_num

lemma d0_2_133 : D 0 2 ![1, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_133, v2_2_133, v3_2_133]; norm_num

lemma d0_2_200 : D 0 2 ![2, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_200, v2_2_200, v3_2_200]; norm_num

lemma d0_2_201 : D 0 2 ![2, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_201, v2_2_201, v3_2_201]; norm_num

lemma d0_2_202 : D 0 2 ![2, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_202, v2_2_202, v3_2_202]; norm_num

lemma d0_2_203 : D 0 2 ![2, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_203, v2_2_203, v3_2_203]; norm_num

lemma d0_2_210 : D 0 2 ![2, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_210, v2_2_210, v3_2_210]; norm_num

lemma d0_2_211 : D 0 2 ![2, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_211, v2_2_211, v3_2_211]; norm_num

lemma d0_2_212 : D 0 2 ![2, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_212, v2_2_212, v3_2_212]; norm_num

lemma d0_2_213 : D 0 2 ![2, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_213, v2_2_213, v3_2_213]; norm_num

lemma d0_2_220 : D 0 2 ![2, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_220, v2_2_220, v3_2_220]; norm_num

lemma d0_2_221 : D 0 2 ![2, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_221, v2_2_221, v3_2_221]; norm_num

lemma d0_2_222 : D 0 2 ![2, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_222, v2_2_222, v3_2_222]; norm_num

lemma d0_2_223 : D 0 2 ![2, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_223, v2_2_223, v3_2_223]; norm_num

lemma d0_2_230 : D 0 2 ![2, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_230, v2_2_230, v3_2_230]; norm_num

lemma d0_2_231 : D 0 2 ![2, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_231, v2_2_231, v3_2_231]; norm_num

lemma d0_2_232 : D 0 2 ![2, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_232, v2_2_232, v3_2_232]; norm_num

lemma d0_2_233 : D 0 2 ![2, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_233, v2_2_233, v3_2_233]; norm_num

lemma d0_2_300 : D 0 2 ![3, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_300, v2_2_300, v3_2_300]; norm_num

lemma d0_2_301 : D 0 2 ![3, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_301, v2_2_301, v3_2_301]; norm_num

lemma d0_2_302 : D 0 2 ![3, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_302, v2_2_302, v3_2_302]; norm_num

lemma d0_2_303 : D 0 2 ![3, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_303, v2_2_303, v3_2_303]; norm_num

lemma d0_2_310 : D 0 2 ![3, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_310, v2_2_310, v3_2_310]; norm_num

lemma d0_2_311 : D 0 2 ![3, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_311, v2_2_311, v3_2_311]; norm_num

lemma d0_2_312 : D 0 2 ![3, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_312, v2_2_312, v3_2_312]; norm_num

lemma d0_2_313 : D 0 2 ![3, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_313, v2_2_313, v3_2_313]; norm_num

lemma d0_2_320 : D 0 2 ![3, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_320, v2_2_320, v3_2_320]; norm_num

lemma d0_2_321 : D 0 2 ![3, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_321, v2_2_321, v3_2_321]; norm_num

lemma d0_2_322 : D 0 2 ![3, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_322, v2_2_322, v3_2_322]; norm_num

lemma d0_2_323 : D 0 2 ![3, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_323, v2_2_323, v3_2_323]; norm_num

lemma d0_2_330 : D 0 2 ![3, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_2_330, v2_2_330, v3_2_330]; norm_num

lemma d0_2_331 : D 0 2 ![3, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_2_331, v2_2_331, v3_2_331]; norm_num

lemma d0_2_332 : D 0 2 ![3, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_2_332, v2_2_332, v3_2_332]; norm_num

lemma d0_2_333 : D 0 2 ![3, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_2_333, v2_2_333, v3_2_333]; norm_num

lemma d0_3_000 : D 0 3 ![0, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_000, v2_3_000, v3_3_000]; norm_num

lemma d0_3_001 : D 0 3 ![0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_001, v2_3_001, v3_3_001]; norm_num

lemma d0_3_002 : D 0 3 ![0, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_002, v2_3_002, v3_3_002]; norm_num

lemma d0_3_003 : D 0 3 ![0, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_003, v2_3_003, v3_3_003]; norm_num

lemma d0_3_010 : D 0 3 ![0, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_010, v2_3_010, v3_3_010]; norm_num

lemma d0_3_011 : D 0 3 ![0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_011, v2_3_011, v3_3_011]; norm_num

lemma d0_3_012 : D 0 3 ![0, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_012, v2_3_012, v3_3_012]; norm_num

lemma d0_3_013 : D 0 3 ![0, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_013, v2_3_013, v3_3_013]; norm_num

lemma d0_3_020 : D 0 3 ![0, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_020, v2_3_020, v3_3_020]; norm_num

lemma d0_3_021 : D 0 3 ![0, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_021, v2_3_021, v3_3_021]; norm_num

lemma d0_3_022 : D 0 3 ![0, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_022, v2_3_022, v3_3_022]; norm_num

lemma d0_3_023 : D 0 3 ![0, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_023, v2_3_023, v3_3_023]; norm_num

lemma d0_3_030 : D 0 3 ![0, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_030, v2_3_030, v3_3_030]; norm_num

lemma d0_3_031 : D 0 3 ![0, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_031, v2_3_031, v3_3_031]; norm_num

lemma d0_3_032 : D 0 3 ![0, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_032, v2_3_032, v3_3_032]; norm_num

lemma d0_3_033 : D 0 3 ![0, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_033, v2_3_033, v3_3_033]; norm_num

lemma d0_3_100 : D 0 3 ![1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_100, v2_3_100, v3_3_100]; norm_num

lemma d0_3_101 : D 0 3 ![1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_101, v2_3_101, v3_3_101]; norm_num

lemma d0_3_102 : D 0 3 ![1, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_102, v2_3_102, v3_3_102]; norm_num

lemma d0_3_103 : D 0 3 ![1, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_103, v2_3_103, v3_3_103]; norm_num

lemma d0_3_110 : D 0 3 ![1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_110, v2_3_110, v3_3_110]; norm_num

lemma d0_3_111 : D 0 3 ![1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_111, v2_3_111, v3_3_111]; norm_num

lemma d0_3_112 : D 0 3 ![1, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_112, v2_3_112, v3_3_112]; norm_num

lemma d0_3_113 : D 0 3 ![1, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_113, v2_3_113, v3_3_113]; norm_num

lemma d0_3_120 : D 0 3 ![1, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_120, v2_3_120, v3_3_120]; norm_num

lemma d0_3_121 : D 0 3 ![1, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_121, v2_3_121, v3_3_121]; norm_num

lemma d0_3_122 : D 0 3 ![1, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_122, v2_3_122, v3_3_122]; norm_num

lemma d0_3_123 : D 0 3 ![1, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_123, v2_3_123, v3_3_123]; norm_num

lemma d0_3_130 : D 0 3 ![1, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_130, v2_3_130, v3_3_130]; norm_num

lemma d0_3_131 : D 0 3 ![1, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_131, v2_3_131, v3_3_131]; norm_num

lemma d0_3_132 : D 0 3 ![1, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_132, v2_3_132, v3_3_132]; norm_num

lemma d0_3_133 : D 0 3 ![1, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_133, v2_3_133, v3_3_133]; norm_num

lemma d0_3_200 : D 0 3 ![2, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_200, v2_3_200, v3_3_200]; norm_num

lemma d0_3_201 : D 0 3 ![2, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_201, v2_3_201, v3_3_201]; norm_num

lemma d0_3_202 : D 0 3 ![2, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_202, v2_3_202, v3_3_202]; norm_num

lemma d0_3_203 : D 0 3 ![2, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_203, v2_3_203, v3_3_203]; norm_num

lemma d0_3_210 : D 0 3 ![2, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_210, v2_3_210, v3_3_210]; norm_num

lemma d0_3_211 : D 0 3 ![2, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_211, v2_3_211, v3_3_211]; norm_num

lemma d0_3_212 : D 0 3 ![2, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_212, v2_3_212, v3_3_212]; norm_num

lemma d0_3_213 : D 0 3 ![2, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_213, v2_3_213, v3_3_213]; norm_num

lemma d0_3_220 : D 0 3 ![2, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_220, v2_3_220, v3_3_220]; norm_num

lemma d0_3_221 : D 0 3 ![2, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_221, v2_3_221, v3_3_221]; norm_num

lemma d0_3_222 : D 0 3 ![2, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_222, v2_3_222, v3_3_222]; norm_num

lemma d0_3_223 : D 0 3 ![2, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_223, v2_3_223, v3_3_223]; norm_num

lemma d0_3_230 : D 0 3 ![2, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_230, v2_3_230, v3_3_230]; norm_num

lemma d0_3_231 : D 0 3 ![2, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_231, v2_3_231, v3_3_231]; norm_num

lemma d0_3_232 : D 0 3 ![2, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_232, v2_3_232, v3_3_232]; norm_num

lemma d0_3_233 : D 0 3 ![2, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_233, v2_3_233, v3_3_233]; norm_num

lemma d0_3_300 : D 0 3 ![3, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_300, v2_3_300, v3_3_300]; norm_num

lemma d0_3_301 : D 0 3 ![3, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_301, v2_3_301, v3_3_301]; norm_num

lemma d0_3_302 : D 0 3 ![3, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_302, v2_3_302, v3_3_302]; norm_num

lemma d0_3_303 : D 0 3 ![3, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_303, v2_3_303, v3_3_303]; norm_num

lemma d0_3_310 : D 0 3 ![3, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_310, v2_3_310, v3_3_310]; norm_num

lemma d0_3_311 : D 0 3 ![3, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_311, v2_3_311, v3_3_311]; norm_num

lemma d0_3_312 : D 0 3 ![3, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_312, v2_3_312, v3_3_312]; norm_num

lemma d0_3_313 : D 0 3 ![3, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_313, v2_3_313, v3_3_313]; norm_num

lemma d0_3_320 : D 0 3 ![3, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_320, v2_3_320, v3_3_320]; norm_num

lemma d0_3_321 : D 0 3 ![3, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_321, v2_3_321, v3_3_321]; norm_num

lemma d0_3_322 : D 0 3 ![3, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_322, v2_3_322, v3_3_322]; norm_num

lemma d0_3_323 : D 0 3 ![3, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_323, v2_3_323, v3_3_323]; norm_num

lemma d0_3_330 : D 0 3 ![3, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_3_330, v2_3_330, v3_3_330]; norm_num

lemma d0_3_331 : D 0 3 ![3, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_3_331, v2_3_331, v3_3_331]; norm_num

lemma d0_3_332 : D 0 3 ![3, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_3_332, v2_3_332, v3_3_332]; norm_num

lemma d0_3_333 : D 0 3 ![3, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_3_333, v2_3_333, v3_3_333]; norm_num

lemma d0_4_000 : D 0 4 ![0, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_000, v2_4_000, v3_4_000]; norm_num

lemma d0_4_001 : D 0 4 ![0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_001, v2_4_001, v3_4_001]; norm_num

lemma d0_4_002 : D 0 4 ![0, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_002, v2_4_002, v3_4_002]; norm_num

lemma d0_4_003 : D 0 4 ![0, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_003, v2_4_003, v3_4_003]; norm_num

lemma d0_4_010 : D 0 4 ![0, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_010, v2_4_010, v3_4_010]; norm_num

lemma d0_4_011 : D 0 4 ![0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_011, v2_4_011, v3_4_011]; norm_num

lemma d0_4_012 : D 0 4 ![0, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_012, v2_4_012, v3_4_012]; norm_num

lemma d0_4_013 : D 0 4 ![0, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_013, v2_4_013, v3_4_013]; norm_num

lemma d0_4_020 : D 0 4 ![0, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_020, v2_4_020, v3_4_020]; norm_num

lemma d0_4_021 : D 0 4 ![0, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_021, v2_4_021, v3_4_021]; norm_num

lemma d0_4_022 : D 0 4 ![0, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_022, v2_4_022, v3_4_022]; norm_num

lemma d0_4_023 : D 0 4 ![0, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_023, v2_4_023, v3_4_023]; norm_num

lemma d0_4_030 : D 0 4 ![0, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_030, v2_4_030, v3_4_030]; norm_num

lemma d0_4_031 : D 0 4 ![0, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_031, v2_4_031, v3_4_031]; norm_num

lemma d0_4_032 : D 0 4 ![0, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_032, v2_4_032, v3_4_032]; norm_num

lemma d0_4_033 : D 0 4 ![0, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_033, v2_4_033, v3_4_033]; norm_num

lemma d0_4_100 : D 0 4 ![1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_100, v2_4_100, v3_4_100]; norm_num

lemma d0_4_101 : D 0 4 ![1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_101, v2_4_101, v3_4_101]; norm_num

lemma d0_4_102 : D 0 4 ![1, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_102, v2_4_102, v3_4_102]; norm_num

lemma d0_4_103 : D 0 4 ![1, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_103, v2_4_103, v3_4_103]; norm_num

lemma d0_4_110 : D 0 4 ![1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_110, v2_4_110, v3_4_110]; norm_num

lemma d0_4_111 : D 0 4 ![1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_111, v2_4_111, v3_4_111]; norm_num

lemma d0_4_112 : D 0 4 ![1, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_112, v2_4_112, v3_4_112]; norm_num

lemma d0_4_113 : D 0 4 ![1, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_113, v2_4_113, v3_4_113]; norm_num

lemma d0_4_120 : D 0 4 ![1, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_120, v2_4_120, v3_4_120]; norm_num

lemma d0_4_121 : D 0 4 ![1, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_121, v2_4_121, v3_4_121]; norm_num

lemma d0_4_122 : D 0 4 ![1, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_122, v2_4_122, v3_4_122]; norm_num

lemma d0_4_123 : D 0 4 ![1, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_123, v2_4_123, v3_4_123]; norm_num

lemma d0_4_130 : D 0 4 ![1, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_130, v2_4_130, v3_4_130]; norm_num

lemma d0_4_131 : D 0 4 ![1, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_131, v2_4_131, v3_4_131]; norm_num

lemma d0_4_132 : D 0 4 ![1, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_132, v2_4_132, v3_4_132]; norm_num

lemma d0_4_133 : D 0 4 ![1, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_133, v2_4_133, v3_4_133]; norm_num

lemma d0_4_200 : D 0 4 ![2, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_200, v2_4_200, v3_4_200]; norm_num

lemma d0_4_201 : D 0 4 ![2, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_201, v2_4_201, v3_4_201]; norm_num

lemma d0_4_202 : D 0 4 ![2, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_202, v2_4_202, v3_4_202]; norm_num

lemma d0_4_203 : D 0 4 ![2, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_203, v2_4_203, v3_4_203]; norm_num

lemma d0_4_210 : D 0 4 ![2, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_210, v2_4_210, v3_4_210]; norm_num

lemma d0_4_211 : D 0 4 ![2, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_211, v2_4_211, v3_4_211]; norm_num

lemma d0_4_212 : D 0 4 ![2, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_212, v2_4_212, v3_4_212]; norm_num

lemma d0_4_213 : D 0 4 ![2, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_213, v2_4_213, v3_4_213]; norm_num

lemma d0_4_220 : D 0 4 ![2, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_220, v2_4_220, v3_4_220]; norm_num

lemma d0_4_221 : D 0 4 ![2, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_221, v2_4_221, v3_4_221]; norm_num

lemma d0_4_222 : D 0 4 ![2, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_222, v2_4_222, v3_4_222]; norm_num

lemma d0_4_223 : D 0 4 ![2, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_223, v2_4_223, v3_4_223]; norm_num

lemma d0_4_230 : D 0 4 ![2, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_230, v2_4_230, v3_4_230]; norm_num

lemma d0_4_231 : D 0 4 ![2, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_231, v2_4_231, v3_4_231]; norm_num

lemma d0_4_232 : D 0 4 ![2, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_232, v2_4_232, v3_4_232]; norm_num

lemma d0_4_233 : D 0 4 ![2, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_233, v2_4_233, v3_4_233]; norm_num

lemma d0_4_300 : D 0 4 ![3, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_300, v2_4_300, v3_4_300]; norm_num

lemma d0_4_301 : D 0 4 ![3, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_301, v2_4_301, v3_4_301]; norm_num

lemma d0_4_302 : D 0 4 ![3, 0, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_302, v2_4_302, v3_4_302]; norm_num

lemma d0_4_303 : D 0 4 ![3, 0, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_303, v2_4_303, v3_4_303]; norm_num

lemma d0_4_310 : D 0 4 ![3, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_310, v2_4_310, v3_4_310]; norm_num

lemma d0_4_311 : D 0 4 ![3, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_311, v2_4_311, v3_4_311]; norm_num

lemma d0_4_312 : D 0 4 ![3, 1, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_312, v2_4_312, v3_4_312]; norm_num

lemma d0_4_313 : D 0 4 ![3, 1, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_313, v2_4_313, v3_4_313]; norm_num

lemma d0_4_320 : D 0 4 ![3, 2, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_320, v2_4_320, v3_4_320]; norm_num

lemma d0_4_321 : D 0 4 ![3, 2, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_321, v2_4_321, v3_4_321]; norm_num

lemma d0_4_322 : D 0 4 ![3, 2, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_322, v2_4_322, v3_4_322]; norm_num

lemma d0_4_323 : D 0 4 ![3, 2, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_323, v2_4_323, v3_4_323]; norm_num

lemma d0_4_330 : D 0 4 ![3, 3, 0] = 0 := by
  unfold D; simp only [zero_add, v1_4_330, v2_4_330, v3_4_330]; norm_num

lemma d0_4_331 : D 0 4 ![3, 3, 1] = 0 := by
  unfold D; simp only [zero_add, v1_4_331, v2_4_331, v3_4_331]; norm_num

lemma d0_4_332 : D 0 4 ![3, 3, 2] = 0 := by
  unfold D; simp only [zero_add, v1_4_332, v2_4_332, v3_4_332]; norm_num

lemma d0_4_333 : D 0 4 ![3, 3, 3] = 0 := by
  unfold D; simp only [zero_add, v1_4_333, v2_4_333, v3_4_333]; norm_num

lemma eR (q : R) : q = ![q 0, q 1, q 2] := by ext j; fin_cases j <;> rfl

lemma Dz_0 (r : R) : D 0 0 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1, r 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  exacts [d0_0_000, d0_0_001, d0_0_002, d0_0_003, d0_0_010, d0_0_011, d0_0_012, d0_0_013, d0_0_020, d0_0_021, d0_0_022, d0_0_023, d0_0_030, d0_0_031, d0_0_032, d0_0_033, d0_0_100, d0_0_101, d0_0_102, d0_0_103, d0_0_110, d0_0_111, d0_0_112, d0_0_113, d0_0_120, d0_0_121, d0_0_122, d0_0_123, d0_0_130, d0_0_131, d0_0_132, d0_0_133, d0_0_200, d0_0_201, d0_0_202, d0_0_203, d0_0_210, d0_0_211, d0_0_212, d0_0_213, d0_0_220, d0_0_221, d0_0_222, d0_0_223, d0_0_230, d0_0_231, d0_0_232, d0_0_233, d0_0_300, d0_0_301, d0_0_302, d0_0_303, d0_0_310, d0_0_311, d0_0_312, d0_0_313, d0_0_320, d0_0_321, d0_0_322, d0_0_323, d0_0_330, d0_0_331, d0_0_332, d0_0_333]

lemma Dz_1 (r : R) : D 0 1 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1, r 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  exacts [d0_1_000, d0_1_001, d0_1_002, d0_1_003, d0_1_010, d0_1_011, d0_1_012, d0_1_013, d0_1_020, d0_1_021, d0_1_022, d0_1_023, d0_1_030, d0_1_031, d0_1_032, d0_1_033, d0_1_100, d0_1_101, d0_1_102, d0_1_103, d0_1_110, d0_1_111, d0_1_112, d0_1_113, d0_1_120, d0_1_121, d0_1_122, d0_1_123, d0_1_130, d0_1_131, d0_1_132, d0_1_133, d0_1_200, d0_1_201, d0_1_202, d0_1_203, d0_1_210, d0_1_211, d0_1_212, d0_1_213, d0_1_220, d0_1_221, d0_1_222, d0_1_223, d0_1_230, d0_1_231, d0_1_232, d0_1_233, d0_1_300, d0_1_301, d0_1_302, d0_1_303, d0_1_310, d0_1_311, d0_1_312, d0_1_313, d0_1_320, d0_1_321, d0_1_322, d0_1_323, d0_1_330, d0_1_331, d0_1_332, d0_1_333]

lemma Dz_2 (r : R) : D 0 2 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1, r 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  exacts [d0_2_000, d0_2_001, d0_2_002, d0_2_003, d0_2_010, d0_2_011, d0_2_012, d0_2_013, d0_2_020, d0_2_021, d0_2_022, d0_2_023, d0_2_030, d0_2_031, d0_2_032, d0_2_033, d0_2_100, d0_2_101, d0_2_102, d0_2_103, d0_2_110, d0_2_111, d0_2_112, d0_2_113, d0_2_120, d0_2_121, d0_2_122, d0_2_123, d0_2_130, d0_2_131, d0_2_132, d0_2_133, d0_2_200, d0_2_201, d0_2_202, d0_2_203, d0_2_210, d0_2_211, d0_2_212, d0_2_213, d0_2_220, d0_2_221, d0_2_222, d0_2_223, d0_2_230, d0_2_231, d0_2_232, d0_2_233, d0_2_300, d0_2_301, d0_2_302, d0_2_303, d0_2_310, d0_2_311, d0_2_312, d0_2_313, d0_2_320, d0_2_321, d0_2_322, d0_2_323, d0_2_330, d0_2_331, d0_2_332, d0_2_333]

lemma Dz_3 (r : R) : D 0 3 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1, r 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  exacts [d0_3_000, d0_3_001, d0_3_002, d0_3_003, d0_3_010, d0_3_011, d0_3_012, d0_3_013, d0_3_020, d0_3_021, d0_3_022, d0_3_023, d0_3_030, d0_3_031, d0_3_032, d0_3_033, d0_3_100, d0_3_101, d0_3_102, d0_3_103, d0_3_110, d0_3_111, d0_3_112, d0_3_113, d0_3_120, d0_3_121, d0_3_122, d0_3_123, d0_3_130, d0_3_131, d0_3_132, d0_3_133, d0_3_200, d0_3_201, d0_3_202, d0_3_203, d0_3_210, d0_3_211, d0_3_212, d0_3_213, d0_3_220, d0_3_221, d0_3_222, d0_3_223, d0_3_230, d0_3_231, d0_3_232, d0_3_233, d0_3_300, d0_3_301, d0_3_302, d0_3_303, d0_3_310, d0_3_311, d0_3_312, d0_3_313, d0_3_320, d0_3_321, d0_3_322, d0_3_323, d0_3_330, d0_3_331, d0_3_332, d0_3_333]

lemma Dz_4 (r : R) : D 0 4 r = 0 := by
  rw [eR r]
  generalize r 0 = b0, r 1 = b1, r 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  exacts [d0_4_000, d0_4_001, d0_4_002, d0_4_003, d0_4_010, d0_4_011, d0_4_012, d0_4_013, d0_4_020, d0_4_021, d0_4_022, d0_4_023, d0_4_030, d0_4_031, d0_4_032, d0_4_033, d0_4_100, d0_4_101, d0_4_102, d0_4_103, d0_4_110, d0_4_111, d0_4_112, d0_4_113, d0_4_120, d0_4_121, d0_4_122, d0_4_123, d0_4_130, d0_4_131, d0_4_132, d0_4_133, d0_4_200, d0_4_201, d0_4_202, d0_4_203, d0_4_210, d0_4_211, d0_4_212, d0_4_213, d0_4_220, d0_4_221, d0_4_222, d0_4_223, d0_4_230, d0_4_231, d0_4_232, d0_4_233, d0_4_300, d0_4_301, d0_4_302, d0_4_303, d0_4_310, d0_4_311, d0_4_312, d0_4_313, d0_4_320, d0_4_321, d0_4_322, d0_4_323, d0_4_330, d0_4_331, d0_4_332, d0_4_333]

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

theorem a_rec (m : ℕ) : (a (m + 4) : ℤ) = (7 : ℤ) * (a (m + 3) : ℤ) + (-8 : ℤ) * (a (m + 2) : ℤ) := by
  have h2 : (a (m + 2) : ℤ) = ∑ r : R, (F (m + 1) 0 r : ℤ) := by
    rw [show m + 2 = (m + 1) + 1 from rfl, a_eq]; push_cast; rfl
  have h3 : (a (m + 3) : ℤ) = ∑ r : R, (F (m + 2) 0 r : ℤ) := by
    rw [show m + 3 = (m + 2) + 1 from rfl, a_eq]; push_cast; rfl
  have h4 : (a (m + 4) : ℤ) = ∑ r : R, (F (m + 3) 0 r : ℤ) := by
    rw [show m + 4 = (m + 3) + 1 from rfl, a_eq]; push_cast; rfl
  rw [h4, h3, h2]
  have hf : ∀ r, (F (m + 3) 0 r : ℤ) = (7 : ℤ) * (F (m + 2) 0 r : ℤ) + (-8 : ℤ) * (F (m + 1) 0 r : ℤ) := fun r => by
    have := D_all m 0 r (by norm_num); unfold D at this; linarith
  simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma a1 : a 1 = 2 := by
  rw [show 1 = 0 + 1 by rfl, a_eq, sumL]; simp only [v0_0_000, v0_0_001, v0_0_002, v0_0_003, v0_0_010, v0_0_011, v0_0_012, v0_0_013, v0_0_020, v0_0_021, v0_0_022, v0_0_023, v0_0_030, v0_0_031, v0_0_032, v0_0_033, v0_0_100, v0_0_101, v0_0_102, v0_0_103, v0_0_110, v0_0_111, v0_0_112, v0_0_113, v0_0_120, v0_0_121, v0_0_122, v0_0_123, v0_0_130, v0_0_131, v0_0_132, v0_0_133, v0_0_200, v0_0_201, v0_0_202, v0_0_203, v0_0_210, v0_0_211, v0_0_212, v0_0_213, v0_0_220, v0_0_221, v0_0_222, v0_0_223, v0_0_230, v0_0_231, v0_0_232, v0_0_233, v0_0_300, v0_0_301, v0_0_302, v0_0_303, v0_0_310, v0_0_311, v0_0_312, v0_0_313, v0_0_320, v0_0_321, v0_0_322, v0_0_323, v0_0_330, v0_0_331, v0_0_332, v0_0_333]

lemma a2 : a 2 = 8 := by
  rw [show 2 = 1 + 1 by rfl, a_eq, sumL]; simp only [v1_0_000, v1_0_001, v1_0_002, v1_0_003, v1_0_010, v1_0_011, v1_0_012, v1_0_013, v1_0_020, v1_0_021, v1_0_022, v1_0_023, v1_0_030, v1_0_031, v1_0_032, v1_0_033, v1_0_100, v1_0_101, v1_0_102, v1_0_103, v1_0_110, v1_0_111, v1_0_112, v1_0_113, v1_0_120, v1_0_121, v1_0_122, v1_0_123, v1_0_130, v1_0_131, v1_0_132, v1_0_133, v1_0_200, v1_0_201, v1_0_202, v1_0_203, v1_0_210, v1_0_211, v1_0_212, v1_0_213, v1_0_220, v1_0_221, v1_0_222, v1_0_223, v1_0_230, v1_0_231, v1_0_232, v1_0_233, v1_0_300, v1_0_301, v1_0_302, v1_0_303, v1_0_310, v1_0_311, v1_0_312, v1_0_313, v1_0_320, v1_0_321, v1_0_322, v1_0_323, v1_0_330, v1_0_331, v1_0_332, v1_0_333]

lemma a3 : a 3 = 44 := by
  rw [show 3 = 2 + 1 by rfl, a_eq, sumL]; simp only [v2_0_000, v2_0_001, v2_0_002, v2_0_003, v2_0_010, v2_0_011, v2_0_012, v2_0_013, v2_0_020, v2_0_021, v2_0_022, v2_0_023, v2_0_030, v2_0_031, v2_0_032, v2_0_033, v2_0_100, v2_0_101, v2_0_102, v2_0_103, v2_0_110, v2_0_111, v2_0_112, v2_0_113, v2_0_120, v2_0_121, v2_0_122, v2_0_123, v2_0_130, v2_0_131, v2_0_132, v2_0_133, v2_0_200, v2_0_201, v2_0_202, v2_0_203, v2_0_210, v2_0_211, v2_0_212, v2_0_213, v2_0_220, v2_0_221, v2_0_222, v2_0_223, v2_0_230, v2_0_231, v2_0_232, v2_0_233, v2_0_300, v2_0_301, v2_0_302, v2_0_303, v2_0_310, v2_0_311, v2_0_312, v2_0_313, v2_0_320, v2_0_321, v2_0_322, v2_0_323, v2_0_330, v2_0_331, v2_0_332, v2_0_333]

lemma a4 : a 4 = 244 := by
  rw [show 4 = 3 + 1 by rfl, a_eq, sumL]; simp only [v3_0_000, v3_0_001, v3_0_002, v3_0_003, v3_0_010, v3_0_011, v3_0_012, v3_0_013, v3_0_020, v3_0_021, v3_0_022, v3_0_023, v3_0_030, v3_0_031, v3_0_032, v3_0_033, v3_0_100, v3_0_101, v3_0_102, v3_0_103, v3_0_110, v3_0_111, v3_0_112, v3_0_113, v3_0_120, v3_0_121, v3_0_122, v3_0_123, v3_0_130, v3_0_131, v3_0_132, v3_0_133, v3_0_200, v3_0_201, v3_0_202, v3_0_203, v3_0_210, v3_0_211, v3_0_212, v3_0_213, v3_0_220, v3_0_221, v3_0_222, v3_0_223, v3_0_230, v3_0_231, v3_0_232, v3_0_233, v3_0_300, v3_0_301, v3_0_302, v3_0_303, v3_0_310, v3_0_311, v3_0_312, v3_0_313, v3_0_320, v3_0_321, v3_0_322, v3_0_323, v3_0_330, v3_0_331, v3_0_332, v3_0_333]

lemma a_rec_at (m : ℕ) : (a (m + 4) : ℤ) = (7 : ℤ) * (a (m + 3) : ℤ) + (-8 : ℤ) * (a (m + 2) : ℤ) := by
  have h := a_rec (m + 0)
  simp only [show m + 0 + 4 = m + 4 by omega, show m + 0 + 3 = m + 3 by omega, show m + 0 + 2 = m + 2 by omega] at h
  exact h
lemma hs : (√17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)

lemma zB (n : ℕ) : (2 : ℝ) ^ (-5 - (n : ℤ)) = (1 / 32) * (1 / 2) ^ n := by
  rw [show (-5 - (n : ℤ)) = -((n + 5 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [one_div_pow, pow_add]; field_simp; norm_num

lemma dv (x : ℝ) : x / √17 = x * √17 / 17 := by
  have hp : 0 < √17 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_eq_div_iff (ne_of_gt hp) (by norm_num)]
  linear_combination (-x) * hs

noncomputable def S (n : ℕ) : ℝ := (2 ^ (-5 - (n : ℤ)) * ((7 - Real.sqrt 17) ^ n * (-13 + 5 * Real.sqrt 17) +
    (7 + Real.sqrt 17) ^ n * (13 + 5 * Real.sqrt 17))) / Real.sqrt 17

lemma S_rec (n : ℕ) : S (n + 2) = (7 : ℝ) * S (n + 1) + (-8 : ℝ) * S (n + 0) := by
  unfold S
  simp only [zB, dv]
  linear_combination (5*((1 / 2 : ℝ) ^ n)*((7 - √17) ^ n)*(√17)^2/2176 - 13*((1 / 2 : ℝ) ^ n)*((7 - √17) ^ n)*(√17)/2176 + 5*((1 / 2 : ℝ) ^ n)*((7 + √17) ^ n)*(√17)^2/2176 + 13*((1 / 2 : ℝ) ^ n)*((7 + √17) ^ n)*(√17)/2176) * hs

lemma S2 : S 2 = 8 := by
  unfold S; simp only [zB, dv]; linear_combination (5*(√17)^2/1088 + 8/17) * hs

lemma S3 : S 3 = 44 := by
  unfold S; simp only [zB, dv]; linear_combination (59*(√17)^2/1088 + 44/17) * hs

lemma binet (n : ℕ) (hn : 2 ≤ n) : (a n : ℝ) = S n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n
      · rw [S2]; exact_mod_cast a2
      · rw [S3]; exact_mod_cast a3
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have hr := congrArg (Int.cast : ℤ → ℝ) (a_rec_at m)
      push_cast at hr
      have hS := S_rec (m + 2)
      simp only [show m + 2 + 0 = m + 2 by omega, show m + 2 + 1 = m + 3 by omega, show m + 2 + 2 = m + 4 by omega] at hS
      rw [hr, ih (m + 3) (by omega) (by omega), ih (m + 2) (by omega) (by omega), hS]

open PowerSeries in
theorem full :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - 7 * X + 8 * X ^ 2) = 2 * X * (1 - X) * (1 - 2 * X) ∧
    ∀ n : ℕ, 1 < n → (a n : ℝ) =
      (2 ^ (-5 - (n : ℤ)) * ((7 - Real.sqrt 17) ^ n * (-13 + 5 * Real.sqrt 17) +
        (7 + Real.sqrt 17) ^ n * (13 + 5 * Real.sqrt 17))) / Real.sqrt 17 := by
  refine ⟨?_, fun n hn => binet n hn⟩
  set b := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hb
  have hL : b * (1 - 7 * X + 8 * X ^ 2) = b + C (-7 : ℚ) * (b * X ^ 1) + C (8 : ℚ) * (b * X ^ 2) := by
    simp only [map_neg, map_ofNat]; ring
  have hR : (2 * X * (1 - X) * (1 - 2 * X) : PowerSeries ℚ) = C (2 : ℚ) * X ^ 1 + C (-6 : ℚ) * X ^ 2 + C (4 : ℚ) * X ^ 3 := by
    simp only [map_neg, map_ofNat]; ring
  rw [hL, hR]
  ext c
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', hb, coeff_mk, coeff_C]
  rcases Nat.lt_or_ge c 4 with h | h
  · interval_cases c <;> simp [a1, a2, a3] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, c = m + 4 := ⟨c - 4, by omega⟩
    have hr := congrArg (Int.cast : ℤ → ℚ) (a_rec_at (m + 0))
    push_cast at hr
    simp only [show m + 0 + 4 = m + 4 by omega, show m + 0 + 3 = m + 3 by omega, show m + 0 + 2 = m + 2 by omega] at hr
    simp (disch := omega) only [if_pos, if_neg, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
    linarith

end OMA.P_oeis_a208044

theorem OMA.solution : type_of% @OMA.S_oeis_a208044.main := OMA.P_oeis_a208044.full
