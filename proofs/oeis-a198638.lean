import OMAStatements.S_oeis_a198638
import Mathlib

/-!
# oeis-a198638: counting the arrays row by row

Values are introduced in row-major order exactly when every entry is at most the number of values
used before it, and that number is carried from row to row. The neighbor condition at a cell only
involves its row and the rows above and below. So `F m p N r`, the number of ways to complete a top
row `r` (below an optional row `p`, after `N` values) by `m` more rows, satisfies a linear
recursion over the next row. On the 71 reachable states the defect of the recurrence vanishes for
`m = 0` and satisfies the same recursion, so it vanishes. Summing over the top row gives the
recurrence for `a` (every second row count), and the stated formulas follow.
-/

namespace OMA.P_oeis_a198638

open OMA.S_oeis_a198638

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

/-- Equal horizontal neighbors of cell `j` of row `r`. -/
def hc (r : R) (j : Fin 2) : ℕ :=
  ((Finset.univ : Finset (Fin 2)).filter (fun j' => (j'.val + 1 = j.val ∨ j.val + 1 = j'.val) ∧ r j' = r j)).card

/-- 1 if the optional row `o` exists and equals `r` at column `j`. -/
def vc (o : Option R) (r : R) (j : Fin 2) : ℕ :=
  match o with
  | none => 0
  | some q => if q j = r j then 1 else 0

/-- The condition at row `r`, with rows `p` above and `s` below (if any). -/
def W (p : Option R) (r : R) (s : Option R) : Prop := ∀ j : Fin 2, (hc r j + (vc p r j + vc s r j)) % 2 = 0

instance (p : Option R) (r : R) (s : Option R) : Decidable (W p r s) := by unfold W; infer_instance

lemma vcount {n : ℕ} (x : Fin n → R) (i : Fin n) (j : Fin 2) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun i' => (i'.val + 1 = i.val ∨ i.val + 1 = i'.val) ∧ x i' j = x i j)).card =
      vc (if (i : ℕ) = 0 then none else orow x ((i : ℕ) - 1)) (x i) j + vc (orow x ((i : ℕ) + 1)) (x i) j := by
  rw [Finset.card_filter]
  have e : ∀ i' : Fin n, (if (i'.val + 1 = i.val ∨ i.val + 1 = i'.val) ∧ x i' j = x i j then 1 else 0) =
      (if i'.val + 1 = i.val ∧ x i' j = x i j then 1 else 0) +
        (if i.val + 1 = i'.val ∧ x i' j = x i j then 1 else 0) := by
    intro i'
    by_cases h1 : i'.val + 1 = i.val <;> by_cases h2 : i.val + 1 = i'.val <;>
      by_cases h3 : x i' j = x i j <;> simp [h1, h2, h3] <;> omega
  rw [Finset.sum_congr rfl fun i' _ => e i', Finset.sum_add_distrib]
  congr 1
  · by_cases hi : (i : ℕ) = 0
    · rw [if_pos hi]
      exact Finset.sum_eq_zero fun i' _ => by rw [if_neg (by omega)]
    · rw [if_neg hi]
      unfold orow
      rw [dif_pos (by omega), Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · by_cases h3 : x ⟨(i : ℕ) - 1, by omega⟩ j = x i j
        · have e : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
          simp [vc, h3, e]
        · simp [vc, h3]
      · intro b _ hb
        rw [if_neg]
        rintro ⟨h, -⟩
        exact hb (Fin.ext (by simp only; omega))
      · simp
  · unfold orow
    by_cases hi : (i : ℕ) + 1 < n
    · rw [dif_pos hi, Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
      · by_cases h3 : x ⟨(i : ℕ) + 1, hi⟩ j = x i j
        · simp [vc, h3]
        · simp [vc, h3]
      · intro b _ hb
        rw [if_neg]
        rintro ⟨h, -⟩
        exact hb (Fin.ext (by simp only; omega))
      · simp
    · rw [dif_neg hi]
      exact Finset.sum_eq_zero fun i' _ => by rw [if_neg (by omega)]

lemma cond_iff {n : ℕ} (x : Fin n → R) :
    Cond x ↔ ∀ i : Fin n, W (if (i : ℕ) = 0 then none else orow x ((i : ℕ) - 1)) (x i) (orow x ((i : ℕ) + 1)) := by
  unfold Cond W eqNbrs
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [vcount]
  rfl

/-- The conditions on the rows `y`, given the optional row `p` above and `N` values before. -/
def G : (m : ℕ) → Option R → ℕ → (Fin m → R) → Prop
  | 0, _, _, _ => True
  | m + 1, p, N, y => rowOK N (y 0) ∧ W p (y 0) (orow (Fin.tail y) 0) ∧
      G m (some (y 0)) (newN N (y 0)) (Fin.tail y)

instance decG : ∀ (m : ℕ) (p : Option R) (N : ℕ) (y : Fin m → R), Decidable (G m p N y)
  | 0, _, _, _ => isTrue trivial
  | m + 1, p, N, y => by
    unfold G
    haveI := decG m (some (y 0)) (newN N (y 0)) (Fin.tail y)
    infer_instance

lemma orow_tail {m : ℕ} (y : Fin (m + 1) → R) (t : ℕ) :
    orow (Fin.tail y) t = orow y (t + 1) := by
  unfold orow
  by_cases h : t < m
  · rw [dif_pos h, dif_pos (by omega)]
    rfl
  · rw [dif_neg h, dif_neg (by omega)]

lemma G_iff : ∀ (m : ℕ) (p : Option R) (N : ℕ) (y : Fin m → R),
    G m p N y ↔ RG N y ∧ ∀ i : Fin m,
      W (if (i : ℕ) = 0 then p else orow y ((i : ℕ) - 1)) (y i) (orow y ((i : ℕ) + 1)) := by
  intro m
  induction m with
  | zero => intro p N y; simp [G, RG]
  | succ m ih =>
    intro p N y
    rw [G, ih, RG_succ, Fin.forall_fin_succ]
    have e1 : ∀ i : Fin m, orow (Fin.tail y) ((i : ℕ) + 1) = orow y (((i.succ : Fin (m + 1)) : ℕ) + 1) := by
      intro i; rw [orow_tail]; simp
    have e2 : ∀ i : Fin m, (if (i : ℕ) = 0 then some (y 0) else orow (Fin.tail y) ((i : ℕ) - 1)) =
        orow y (((i.succ : Fin (m + 1)) : ℕ) - 1) := by
      intro i
      split_ifs with h
      · have : ((i.succ : Fin (m + 1)) : ℕ) = 1 := by simp [h]
        rw [this]; unfold orow; rw [dif_pos (by omega)]; rfl
      · rw [orow_tail]; congr 1; simp; omega
    have e3 : orow (Fin.tail y) 0 = orow y (((0 : Fin (m + 1)) : ℕ) + 1) := by rw [orow_tail]; simp
    simp only [e1, e2, e3, Fin.val_zero, if_true, Fin.val_succ, Nat.succ_ne_zero, if_false]
    constructor
    · rintro ⟨h1, h2, ⟨h3, h4⟩⟩; exact ⟨⟨h1, h3⟩, h2, fun i => h4 i⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩; exact ⟨h1, h2, h3, h4⟩

lemma valid_iff {n : ℕ} (x : Fin n → R) : (Cond x ∧ RowMajorNew x) ↔ G n none 0 x := by
  rw [G_iff, nvo_iff, cond_iff]
  unfold RG
  simp only [max_eq_right (Nat.zero_le _)]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, fun i => by have := h1 i; split_ifs at this ⊢ <;> exact this⟩
  · rintro ⟨h2, h1⟩; exact ⟨fun i => by have := h1 i; split_ifs at this ⊢ <;> exact this, h2⟩

/-- Ways to complete a top row `r` by `m` more rows, below `p`, after `N` values. -/
def F (m : ℕ) (p : Option R) (N : ℕ) (r : R) : ℕ :=
  (Finset.univ.filter fun y : Fin m → R => G (m + 1) p N (Fin.cons r y)).card

lemma card_succ (m : ℕ) (P : (Fin (m + 1) → R) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ r : R, (Finset.univ.filter fun y : Fin m → R => P (Fin.cons r y)).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => R)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The count for `L` rows. -/
def A (L : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin L → R)).filter (fun x => Cond x ∧ RowMajorNew x)).card

lemma A_eq (k : ℕ) : A (k + 1) = ∑ r : R, F k none 0 r := by
  unfold A F
  rw [card_succ]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg Finset.card (Finset.filter_congr fun y _ => valid_iff _)

lemma a_eq (m : ℕ) : a (m + 1) = ∑ r : R, F (2 * m + 1) none 0 r := by
  rw [show a (m + 1) = A (2 * m + 1 + 1) from rfl, A_eq]

lemma orow_nil (y : Fin 0 → R) (t : ℕ) : orow y t = none := by
  unfold orow; rw [dif_neg (by omega)]

lemma orow_cons0 {m : ℕ} (s : R) (y : Fin m → R) :
    orow (Fin.cons s y : Fin (m + 1) → R) 0 = some s := by
  unfold orow; rw [dif_pos (by omega)]; rfl

lemma F_zero (p : Option R) (N : ℕ) (r : R) : F 0 p N r = if rowOK N r ∧ W p r none then 1 else 0 := by
  unfold F
  have e : ∀ y : Fin 0 → R, G 1 p N (Fin.cons r y) ↔ rowOK N r ∧ W p r none := by
    intro y
    simp only [G, Fin.cons_zero, Fin.tail_cons, orow_nil, and_true]
  simp only [e]
  split_ifs with h
  · rw [Finset.filter_true_of_mem (fun _ _ => h), Finset.card_univ, Fintype.card_unique]
  · rw [Finset.filter_false_of_mem (fun _ _ => h), Finset.card_empty]

lemma F_succ (m : ℕ) (p : Option R) (N : ℕ) (r : R) :
    F (m + 1) p N r = if rowOK N r then ∑ s : R,
      (if W p r (some s) then F m (some r) (newN N r) s else 0) else 0 := by
  have e : ∀ s : R, ∀ y : Fin m → R, G (m + 1 + 1) p N (Fin.cons r (Fin.cons s y)) ↔
      rowOK N r ∧ W p r (some s) ∧ G (m + 1) (some r) (newN N r) (Fin.cons s y) := by
    intro s y
    rw [G]
    simp only [Fin.cons_zero, Fin.tail_cons, orow_cons0]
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
    rw [G] at hy
    exact h (by simpa using hy.1)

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

lemma st0 (m : ℕ) : F (m + 1) none 0 ![0, 0] = F m (some ![0, 0]) 1 ![0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, show newN 0 ![0, 0] = 1 by decide]

lemma st1 (m : ℕ) : F (m + 1) none 0 ![0, 1] = F m (some ![0, 1]) 2 ![1, 0] + F m (some ![0, 1]) 2 ![1, 2] + F m (some ![0, 1]) 2 ![2, 0] + F m (some ![0, 1]) 2 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 0 ![0, 1] = 2 by decide]

lemma st2 (m : ℕ) : F (m + 1) none 0 ![0, 2] = 0 := by
  rw [F_succ, if_neg (by decide)]

lemma st3 (m : ℕ) : F (m + 1) none 0 ![1, 0] = 0 := by
  rw [F_succ, if_neg (by decide)]

lemma st4 (m : ℕ) : F (m + 1) none 0 ![1, 1] = 0 := by
  rw [F_succ, if_neg (by decide)]

lemma st5 (m : ℕ) : F (m + 1) none 0 ![1, 2] = 0 := by
  rw [F_succ, if_neg (by decide)]

lemma st6 (m : ℕ) : F (m + 1) none 0 ![2, 0] = 0 := by
  rw [F_succ, if_neg (by decide)]

lemma st7 (m : ℕ) : F (m + 1) none 0 ![2, 1] = 0 := by
  rw [F_succ, if_neg (by decide)]

lemma st8 (m : ℕ) : F (m + 1) none 0 ![2, 2] = 0 := by
  rw [F_succ, if_neg (by decide)]

lemma st9 (m : ℕ) : F (m + 1) (some ![0, 0]) 1 ![0, 0] = F m (some ![0, 0]) 1 ![1, 1] + F m (some ![0, 0]) 1 ![1, 2] + F m (some ![0, 0]) 1 ![2, 1] + F m (some ![0, 0]) 1 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 1 ![0, 0] = 1 by decide]

lemma st10 (m : ℕ) : F (m + 1) (some ![0, 1]) 2 ![1, 0] = F m (some ![1, 0]) 2 ![0, 1] + F m (some ![1, 0]) 2 ![0, 2] + F m (some ![1, 0]) 2 ![2, 1] + F m (some ![1, 0]) 2 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 2 ![1, 0] = 2 by decide]

lemma st11 (m : ℕ) : F (m + 1) (some ![0, 1]) 2 ![1, 2] = F m (some ![1, 2]) 3 ![0, 0] + F m (some ![1, 2]) 3 ![0, 1] + F m (some ![1, 2]) 3 ![2, 0] + F m (some ![1, 2]) 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 2 ![1, 2] = 3 by decide]

lemma st12 (m : ℕ) : F (m + 1) (some ![0, 1]) 2 ![2, 0] = F m (some ![2, 0]) 3 ![0, 1] + F m (some ![2, 0]) 3 ![0, 2] + F m (some ![2, 0]) 3 ![1, 1] + F m (some ![2, 0]) 3 ![1, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 2 ![2, 0] = 3 by decide]

lemma st13 (m : ℕ) : F (m + 1) (some ![0, 1]) 2 ![2, 2] = F m (some ![2, 2]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, show newN 2 ![2, 2] = 3 by decide]

lemma st14 (m : ℕ) : F (m + 1) (some ![0, 0]) 1 ![1, 1] = F m (some ![1, 1]) 2 ![1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, show newN 1 ![1, 1] = 2 by decide]

lemma st15 (m : ℕ) : F (m + 1) (some ![0, 0]) 1 ![1, 2] = F m (some ![1, 2]) 3 ![0, 0] + F m (some ![1, 2]) 3 ![0, 1] + F m (some ![1, 2]) 3 ![2, 0] + F m (some ![1, 2]) 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 1 ![1, 2] = 3 by decide]

lemma st16 (m : ℕ) : F (m + 1) (some ![0, 0]) 1 ![2, 1] = 0 := by
  rw [F_succ, if_neg (by decide)]

lemma st17 (m : ℕ) : F (m + 1) (some ![0, 0]) 1 ![2, 2] = 0 := by
  rw [F_succ, if_neg (by decide)]

lemma st18 (m : ℕ) : F (m + 1) (some ![1, 0]) 2 ![0, 1] = F m (some ![0, 1]) 2 ![1, 0] + F m (some ![0, 1]) 2 ![1, 2] + F m (some ![0, 1]) 2 ![2, 0] + F m (some ![0, 1]) 2 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 2 ![0, 1] = 2 by decide]

lemma st19 (m : ℕ) : F (m + 1) (some ![1, 0]) 2 ![0, 2] = F m (some ![0, 2]) 3 ![1, 0] + F m (some ![0, 2]) 3 ![1, 1] + F m (some ![0, 2]) 3 ![2, 0] + F m (some ![0, 2]) 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 2 ![0, 2] = 3 by decide]

lemma st20 (m : ℕ) : F (m + 1) (some ![1, 0]) 2 ![2, 1] = F m (some ![2, 1]) 3 ![0, 0] + F m (some ![2, 1]) 3 ![0, 2] + F m (some ![2, 1]) 3 ![1, 0] + F m (some ![2, 1]) 3 ![1, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 2 ![2, 1] = 3 by decide]

lemma st21 (m : ℕ) : F (m + 1) (some ![1, 0]) 2 ![2, 2] = F m (some ![2, 2]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, show newN 2 ![2, 2] = 3 by decide]

lemma st22 (m : ℕ) : F (m + 1) (some ![1, 2]) 3 ![0, 0] = F m (some ![0, 0]) 3 ![0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, show newN 3 ![0, 0] = 3 by decide]

lemma st23 (m : ℕ) : F (m + 1) (some ![1, 2]) 3 ![0, 1] = F m (some ![0, 1]) 3 ![1, 0] + F m (some ![0, 1]) 3 ![1, 2] + F m (some ![0, 1]) 3 ![2, 0] + F m (some ![0, 1]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![0, 1] = 3 by decide]

lemma st24 (m : ℕ) : F (m + 1) (some ![1, 2]) 3 ![2, 0] = F m (some ![2, 0]) 3 ![0, 1] + F m (some ![2, 0]) 3 ![0, 2] + F m (some ![2, 0]) 3 ![1, 1] + F m (some ![2, 0]) 3 ![1, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![2, 0] = 3 by decide]

lemma st25 (m : ℕ) : F (m + 1) (some ![1, 2]) 3 ![2, 1] = F m (some ![2, 1]) 3 ![0, 0] + F m (some ![2, 1]) 3 ![0, 2] + F m (some ![2, 1]) 3 ![1, 0] + F m (some ![2, 1]) 3 ![1, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 3 ![2, 1] = 3 by decide]

lemma st26 (m : ℕ) : F (m + 1) (some ![2, 0]) 3 ![0, 1] = F m (some ![0, 1]) 3 ![1, 0] + F m (some ![0, 1]) 3 ![1, 2] + F m (some ![0, 1]) 3 ![2, 0] + F m (some ![0, 1]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![0, 1] = 3 by decide]

lemma st27 (m : ℕ) : F (m + 1) (some ![2, 0]) 3 ![0, 2] = F m (some ![0, 2]) 3 ![1, 0] + F m (some ![0, 2]) 3 ![1, 1] + F m (some ![0, 2]) 3 ![2, 0] + F m (some ![0, 2]) 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![0, 2] = 3 by decide]

lemma st28 (m : ℕ) : F (m + 1) (some ![2, 0]) 3 ![1, 1] = F m (some ![1, 1]) 3 ![1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, show newN 3 ![1, 1] = 3 by decide]

lemma st29 (m : ℕ) : F (m + 1) (some ![2, 0]) 3 ![1, 2] = F m (some ![1, 2]) 3 ![0, 0] + F m (some ![1, 2]) 3 ![0, 1] + F m (some ![1, 2]) 3 ![2, 0] + F m (some ![1, 2]) 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 3 ![1, 2] = 3 by decide]

lemma st30 (m : ℕ) : F (m + 1) (some ![2, 2]) 3 ![2, 2] = F m (some ![2, 2]) 3 ![0, 0] + F m (some ![2, 2]) 3 ![0, 1] + F m (some ![2, 2]) 3 ![1, 0] + F m (some ![2, 2]) 3 ![1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 3 ![2, 2] = 3 by decide]

lemma st31 (m : ℕ) : F (m + 1) (some ![1, 1]) 2 ![1, 1] = F m (some ![1, 1]) 2 ![0, 0] + F m (some ![1, 1]) 2 ![0, 2] + F m (some ![1, 1]) 2 ![2, 0] + F m (some ![1, 1]) 2 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 2 ![1, 1] = 2 by decide]

lemma st32 (m : ℕ) : F (m + 1) (some ![0, 2]) 3 ![1, 0] = F m (some ![1, 0]) 3 ![0, 1] + F m (some ![1, 0]) 3 ![0, 2] + F m (some ![1, 0]) 3 ![2, 1] + F m (some ![1, 0]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![1, 0] = 3 by decide]

lemma st33 (m : ℕ) : F (m + 1) (some ![0, 2]) 3 ![1, 1] = F m (some ![1, 1]) 3 ![1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, show newN 3 ![1, 1] = 3 by decide]

lemma st34 (m : ℕ) : F (m + 1) (some ![0, 2]) 3 ![2, 0] = F m (some ![2, 0]) 3 ![0, 1] + F m (some ![2, 0]) 3 ![0, 2] + F m (some ![2, 0]) 3 ![1, 1] + F m (some ![2, 0]) 3 ![1, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![2, 0] = 3 by decide]

lemma st35 (m : ℕ) : F (m + 1) (some ![0, 2]) 3 ![2, 1] = F m (some ![2, 1]) 3 ![0, 0] + F m (some ![2, 1]) 3 ![0, 2] + F m (some ![2, 1]) 3 ![1, 0] + F m (some ![2, 1]) 3 ![1, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 3 ![2, 1] = 3 by decide]

lemma st36 (m : ℕ) : F (m + 1) (some ![2, 1]) 3 ![0, 0] = F m (some ![0, 0]) 3 ![0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, show newN 3 ![0, 0] = 3 by decide]

lemma st37 (m : ℕ) : F (m + 1) (some ![2, 1]) 3 ![0, 2] = F m (some ![0, 2]) 3 ![1, 0] + F m (some ![0, 2]) 3 ![1, 1] + F m (some ![0, 2]) 3 ![2, 0] + F m (some ![0, 2]) 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![0, 2] = 3 by decide]

lemma st38 (m : ℕ) : F (m + 1) (some ![2, 1]) 3 ![1, 0] = F m (some ![1, 0]) 3 ![0, 1] + F m (some ![1, 0]) 3 ![0, 2] + F m (some ![1, 0]) 3 ![2, 1] + F m (some ![1, 0]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![1, 0] = 3 by decide]

lemma st39 (m : ℕ) : F (m + 1) (some ![2, 1]) 3 ![1, 2] = F m (some ![1, 2]) 3 ![0, 0] + F m (some ![1, 2]) 3 ![0, 1] + F m (some ![1, 2]) 3 ![2, 0] + F m (some ![1, 2]) 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 3 ![1, 2] = 3 by decide]

lemma st40 (m : ℕ) : F (m + 1) (some ![0, 0]) 3 ![0, 0] = F m (some ![0, 0]) 3 ![1, 1] + F m (some ![0, 0]) 3 ![1, 2] + F m (some ![0, 0]) 3 ![2, 1] + F m (some ![0, 0]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![0, 0] = 3 by decide]

lemma st41 (m : ℕ) : F (m + 1) (some ![0, 1]) 3 ![1, 0] = F m (some ![1, 0]) 3 ![0, 1] + F m (some ![1, 0]) 3 ![0, 2] + F m (some ![1, 0]) 3 ![2, 1] + F m (some ![1, 0]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![1, 0] = 3 by decide]

lemma st42 (m : ℕ) : F (m + 1) (some ![0, 1]) 3 ![1, 2] = F m (some ![1, 2]) 3 ![0, 0] + F m (some ![1, 2]) 3 ![0, 1] + F m (some ![1, 2]) 3 ![2, 0] + F m (some ![1, 2]) 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 3 ![1, 2] = 3 by decide]

lemma st43 (m : ℕ) : F (m + 1) (some ![0, 1]) 3 ![2, 0] = F m (some ![2, 0]) 3 ![0, 1] + F m (some ![2, 0]) 3 ![0, 2] + F m (some ![2, 0]) 3 ![1, 1] + F m (some ![2, 0]) 3 ![1, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![2, 0] = 3 by decide]

lemma st44 (m : ℕ) : F (m + 1) (some ![0, 1]) 3 ![2, 2] = F m (some ![2, 2]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, show newN 3 ![2, 2] = 3 by decide]

lemma st45 (m : ℕ) : F (m + 1) (some ![1, 1]) 3 ![1, 1] = F m (some ![1, 1]) 3 ![0, 0] + F m (some ![1, 1]) 3 ![0, 2] + F m (some ![1, 1]) 3 ![2, 0] + F m (some ![1, 1]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 3 ![1, 1] = 3 by decide]

lemma st46 (m : ℕ) : F (m + 1) (some ![2, 2]) 3 ![0, 0] = F m (some ![0, 0]) 3 ![0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, show newN 3 ![0, 0] = 3 by decide]

lemma st47 (m : ℕ) : F (m + 1) (some ![2, 2]) 3 ![0, 1] = F m (some ![0, 1]) 3 ![1, 0] + F m (some ![0, 1]) 3 ![1, 2] + F m (some ![0, 1]) 3 ![2, 0] + F m (some ![0, 1]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![0, 1] = 3 by decide]

lemma st48 (m : ℕ) : F (m + 1) (some ![2, 2]) 3 ![1, 0] = F m (some ![1, 0]) 3 ![0, 1] + F m (some ![1, 0]) 3 ![0, 2] + F m (some ![1, 0]) 3 ![2, 1] + F m (some ![1, 0]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![1, 0] = 3 by decide]

lemma st49 (m : ℕ) : F (m + 1) (some ![2, 2]) 3 ![1, 1] = F m (some ![1, 1]) 3 ![1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, show newN 3 ![1, 1] = 3 by decide]

lemma st50 (m : ℕ) : F (m + 1) (some ![1, 1]) 2 ![0, 0] = F m (some ![0, 0]) 2 ![0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, show newN 2 ![0, 0] = 2 by decide]

lemma st51 (m : ℕ) : F (m + 1) (some ![1, 1]) 2 ![0, 2] = F m (some ![0, 2]) 3 ![1, 0] + F m (some ![0, 2]) 3 ![1, 1] + F m (some ![0, 2]) 3 ![2, 0] + F m (some ![0, 2]) 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 2 ![0, 2] = 3 by decide]

lemma st52 (m : ℕ) : F (m + 1) (some ![1, 1]) 2 ![2, 0] = F m (some ![2, 0]) 3 ![0, 1] + F m (some ![2, 0]) 3 ![0, 2] + F m (some ![2, 0]) 3 ![1, 1] + F m (some ![2, 0]) 3 ![1, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 2 ![2, 0] = 3 by decide]

lemma st53 (m : ℕ) : F (m + 1) (some ![1, 1]) 2 ![2, 2] = F m (some ![2, 2]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, show newN 2 ![2, 2] = 3 by decide]

lemma st54 (m : ℕ) : F (m + 1) (some ![1, 0]) 3 ![0, 1] = F m (some ![0, 1]) 3 ![1, 0] + F m (some ![0, 1]) 3 ![1, 2] + F m (some ![0, 1]) 3 ![2, 0] + F m (some ![0, 1]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![0, 1] = 3 by decide]

lemma st55 (m : ℕ) : F (m + 1) (some ![1, 0]) 3 ![0, 2] = F m (some ![0, 2]) 3 ![1, 0] + F m (some ![0, 2]) 3 ![1, 1] + F m (some ![0, 2]) 3 ![2, 0] + F m (some ![0, 2]) 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![0, 2] = 3 by decide]

lemma st56 (m : ℕ) : F (m + 1) (some ![1, 0]) 3 ![2, 1] = F m (some ![2, 1]) 3 ![0, 0] + F m (some ![2, 1]) 3 ![0, 2] + F m (some ![2, 1]) 3 ![1, 0] + F m (some ![2, 1]) 3 ![1, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 3 ![2, 1] = 3 by decide]

lemma st57 (m : ℕ) : F (m + 1) (some ![1, 0]) 3 ![2, 2] = F m (some ![2, 2]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, show newN 3 ![2, 2] = 3 by decide]

lemma st58 (m : ℕ) : F (m + 1) (some ![0, 0]) 3 ![1, 1] = F m (some ![1, 1]) 3 ![1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, show newN 3 ![1, 1] = 3 by decide]

lemma st59 (m : ℕ) : F (m + 1) (some ![0, 0]) 3 ![1, 2] = F m (some ![1, 2]) 3 ![0, 0] + F m (some ![1, 2]) 3 ![0, 1] + F m (some ![1, 2]) 3 ![2, 0] + F m (some ![1, 2]) 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 3 ![1, 2] = 3 by decide]

lemma st60 (m : ℕ) : F (m + 1) (some ![0, 0]) 3 ![2, 1] = F m (some ![2, 1]) 3 ![0, 0] + F m (some ![2, 1]) 3 ![0, 2] + F m (some ![2, 1]) 3 ![1, 0] + F m (some ![2, 1]) 3 ![1, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 3 ![2, 1] = 3 by decide]

lemma st61 (m : ℕ) : F (m + 1) (some ![0, 0]) 3 ![2, 2] = F m (some ![2, 2]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, show newN 3 ![2, 2] = 3 by decide]

lemma st62 (m : ℕ) : F (m + 1) (some ![1, 1]) 3 ![0, 0] = F m (some ![0, 0]) 3 ![0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, show newN 3 ![0, 0] = 3 by decide]

lemma st63 (m : ℕ) : F (m + 1) (some ![1, 1]) 3 ![0, 2] = F m (some ![0, 2]) 3 ![1, 0] + F m (some ![0, 2]) 3 ![1, 1] + F m (some ![0, 2]) 3 ![2, 0] + F m (some ![0, 2]) 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![0, 2] = 3 by decide]

lemma st64 (m : ℕ) : F (m + 1) (some ![1, 1]) 3 ![2, 0] = F m (some ![2, 0]) 3 ![0, 1] + F m (some ![2, 0]) 3 ![0, 2] + F m (some ![2, 0]) 3 ![1, 1] + F m (some ![2, 0]) 3 ![1, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 3 ![2, 0] = 3 by decide]

lemma st65 (m : ℕ) : F (m + 1) (some ![1, 1]) 3 ![2, 2] = F m (some ![2, 2]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, show newN 3 ![2, 2] = 3 by decide]

lemma st66 (m : ℕ) : F (m + 1) (some ![0, 0]) 2 ![0, 0] = F m (some ![0, 0]) 2 ![1, 1] + F m (some ![0, 0]) 2 ![1, 2] + F m (some ![0, 0]) 2 ![2, 1] + F m (some ![0, 0]) 2 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, show newN 2 ![0, 0] = 2 by decide]

lemma st67 (m : ℕ) : F (m + 1) (some ![0, 0]) 2 ![1, 1] = F m (some ![1, 1]) 2 ![1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, show newN 2 ![1, 1] = 2 by decide]

lemma st68 (m : ℕ) : F (m + 1) (some ![0, 0]) 2 ![1, 2] = F m (some ![1, 2]) 3 ![0, 0] + F m (some ![1, 2]) 3 ![0, 1] + F m (some ![1, 2]) 3 ![2, 0] + F m (some ![1, 2]) 3 ![2, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 2 ![1, 2] = 3 by decide]

lemma st69 (m : ℕ) : F (m + 1) (some ![0, 0]) 2 ![2, 1] = F m (some ![2, 1]) 3 ![0, 0] + F m (some ![2, 1]) 3 ![0, 2] + F m (some ![2, 1]) 3 ![1, 0] + F m (some ![2, 1]) 3 ![1, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, add_assoc, show newN 2 ![2, 1] = 3 by decide]

lemma st70 (m : ℕ) : F (m + 1) (some ![0, 0]) 2 ![2, 2] = F m (some ![2, 2]) 3 ![2, 2] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, show newN 2 ![2, 2] = 3 by decide]

lemma v0_0 : F 0 none 0 ![0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_1 : F 0 none 0 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_2 : F 0 none 0 ![0, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_3 : F 0 none 0 ![1, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_4 : F 0 none 0 ![1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_5 : F 0 none 0 ![1, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_6 : F 0 none 0 ![2, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_7 : F 0 none 0 ![2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_8 : F 0 none 0 ![2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_9 : F 0 (some ![0, 0]) 1 ![0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_10 : F 0 (some ![0, 1]) 2 ![1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_11 : F 0 (some ![0, 1]) 2 ![1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_12 : F 0 (some ![0, 1]) 2 ![2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_13 : F 0 (some ![0, 1]) 2 ![2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_14 : F 0 (some ![0, 0]) 1 ![1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_15 : F 0 (some ![0, 0]) 1 ![1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_16 : F 0 (some ![0, 0]) 1 ![2, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_17 : F 0 (some ![0, 0]) 1 ![2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_18 : F 0 (some ![1, 0]) 2 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_19 : F 0 (some ![1, 0]) 2 ![0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_20 : F 0 (some ![1, 0]) 2 ![2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_21 : F 0 (some ![1, 0]) 2 ![2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_22 : F 0 (some ![1, 2]) 3 ![0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_23 : F 0 (some ![1, 2]) 3 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_24 : F 0 (some ![1, 2]) 3 ![2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_25 : F 0 (some ![1, 2]) 3 ![2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_26 : F 0 (some ![2, 0]) 3 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_27 : F 0 (some ![2, 0]) 3 ![0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_28 : F 0 (some ![2, 0]) 3 ![1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_29 : F 0 (some ![2, 0]) 3 ![1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_30 : F 0 (some ![2, 2]) 3 ![2, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_31 : F 0 (some ![1, 1]) 2 ![1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_32 : F 0 (some ![0, 2]) 3 ![1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_33 : F 0 (some ![0, 2]) 3 ![1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_34 : F 0 (some ![0, 2]) 3 ![2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_35 : F 0 (some ![0, 2]) 3 ![2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_36 : F 0 (some ![2, 1]) 3 ![0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_37 : F 0 (some ![2, 1]) 3 ![0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_38 : F 0 (some ![2, 1]) 3 ![1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_39 : F 0 (some ![2, 1]) 3 ![1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_40 : F 0 (some ![0, 0]) 3 ![0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_41 : F 0 (some ![0, 1]) 3 ![1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_42 : F 0 (some ![0, 1]) 3 ![1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_43 : F 0 (some ![0, 1]) 3 ![2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_44 : F 0 (some ![0, 1]) 3 ![2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_45 : F 0 (some ![1, 1]) 3 ![1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_46 : F 0 (some ![2, 2]) 3 ![0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_47 : F 0 (some ![2, 2]) 3 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_48 : F 0 (some ![2, 2]) 3 ![1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_49 : F 0 (some ![2, 2]) 3 ![1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_50 : F 0 (some ![1, 1]) 2 ![0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_51 : F 0 (some ![1, 1]) 2 ![0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_52 : F 0 (some ![1, 1]) 2 ![2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_53 : F 0 (some ![1, 1]) 2 ![2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_54 : F 0 (some ![1, 0]) 3 ![0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_55 : F 0 (some ![1, 0]) 3 ![0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_56 : F 0 (some ![1, 0]) 3 ![2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_57 : F 0 (some ![1, 0]) 3 ![2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_58 : F 0 (some ![0, 0]) 3 ![1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_59 : F 0 (some ![0, 0]) 3 ![1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_60 : F 0 (some ![0, 0]) 3 ![2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_61 : F 0 (some ![0, 0]) 3 ![2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_62 : F 0 (some ![1, 1]) 3 ![0, 0] = 0 := by
  rw [F_zero]; decide

lemma v0_63 : F 0 (some ![1, 1]) 3 ![0, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_64 : F 0 (some ![1, 1]) 3 ![2, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_65 : F 0 (some ![1, 1]) 3 ![2, 2] = 0 := by
  rw [F_zero]; decide

lemma v0_66 : F 0 (some ![0, 0]) 2 ![0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_67 : F 0 (some ![0, 0]) 2 ![1, 1] = 0 := by
  rw [F_zero]; decide

lemma v0_68 : F 0 (some ![0, 0]) 2 ![1, 2] = 1 := by
  rw [F_zero]; decide

lemma v0_69 : F 0 (some ![0, 0]) 2 ![2, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_70 : F 0 (some ![0, 0]) 2 ![2, 2] = 0 := by
  rw [F_zero]; decide

lemma v1_0 : F 1 none 0 ![0, 0] = 1 := by
  rw [st0]; simp only [v0_9]

lemma v1_1 : F 1 none 0 ![0, 1] = 3 := by
  rw [st1]; simp only [v0_10, v0_11, v0_12, v0_13]

lemma v1_2 : F 1 none 0 ![0, 2] = 0 := by
  rw [st2]

lemma v1_3 : F 1 none 0 ![1, 0] = 0 := by
  rw [st3]

lemma v1_4 : F 1 none 0 ![1, 1] = 0 := by
  rw [st4]

lemma v1_5 : F 1 none 0 ![1, 2] = 0 := by
  rw [st5]

lemma v1_6 : F 1 none 0 ![2, 0] = 0 := by
  rw [st6]

lemma v1_7 : F 1 none 0 ![2, 1] = 0 := by
  rw [st7]

lemma v1_8 : F 1 none 0 ![2, 2] = 0 := by
  rw [st8]

lemma v1_9 : F 1 (some ![0, 0]) 1 ![0, 0] = 1 := by
  rw [st9]; simp only [v0_14, v0_15, v0_16, v0_17]

lemma v1_10 : F 1 (some ![0, 1]) 2 ![1, 0] = 3 := by
  rw [st10]; simp only [v0_18, v0_19, v0_20, v0_21]

lemma v1_11 : F 1 (some ![0, 1]) 2 ![1, 2] = 3 := by
  rw [st11]; simp only [v0_22, v0_23, v0_24, v0_25]

lemma v1_12 : F 1 (some ![0, 1]) 2 ![2, 0] = 3 := by
  rw [st12]; simp only [v0_26, v0_27, v0_28, v0_29]

lemma v1_13 : F 1 (some ![0, 1]) 2 ![2, 2] = 1 := by
  rw [st13]; simp only [v0_30]

lemma v1_14 : F 1 (some ![0, 0]) 1 ![1, 1] = 1 := by
  rw [st14]; simp only [v0_31]

lemma v1_15 : F 1 (some ![0, 0]) 1 ![1, 2] = 3 := by
  rw [st15]; simp only [v0_22, v0_23, v0_24, v0_25]

lemma v1_16 : F 1 (some ![0, 0]) 1 ![2, 1] = 0 := by
  rw [st16]

lemma v1_17 : F 1 (some ![0, 0]) 1 ![2, 2] = 0 := by
  rw [st17]

lemma v1_18 : F 1 (some ![1, 0]) 2 ![0, 1] = 3 := by
  rw [st18]; simp only [v0_10, v0_11, v0_12, v0_13]

lemma v1_19 : F 1 (some ![1, 0]) 2 ![0, 2] = 3 := by
  rw [st19]; simp only [v0_32, v0_33, v0_34, v0_35]

lemma v1_20 : F 1 (some ![1, 0]) 2 ![2, 1] = 3 := by
  rw [st20]; simp only [v0_36, v0_37, v0_38, v0_39]

lemma v1_21 : F 1 (some ![1, 0]) 2 ![2, 2] = 1 := by
  rw [st21]; simp only [v0_30]

lemma v1_22 : F 1 (some ![1, 2]) 3 ![0, 0] = 1 := by
  rw [st22]; simp only [v0_40]

lemma v1_23 : F 1 (some ![1, 2]) 3 ![0, 1] = 3 := by
  rw [st23]; simp only [v0_41, v0_42, v0_43, v0_44]

lemma v1_24 : F 1 (some ![1, 2]) 3 ![2, 0] = 3 := by
  rw [st24]; simp only [v0_26, v0_27, v0_28, v0_29]

lemma v1_25 : F 1 (some ![1, 2]) 3 ![2, 1] = 3 := by
  rw [st25]; simp only [v0_36, v0_37, v0_38, v0_39]

lemma v1_26 : F 1 (some ![2, 0]) 3 ![0, 1] = 3 := by
  rw [st26]; simp only [v0_41, v0_42, v0_43, v0_44]

lemma v1_27 : F 1 (some ![2, 0]) 3 ![0, 2] = 3 := by
  rw [st27]; simp only [v0_32, v0_33, v0_34, v0_35]

lemma v1_28 : F 1 (some ![2, 0]) 3 ![1, 1] = 1 := by
  rw [st28]; simp only [v0_45]

lemma v1_29 : F 1 (some ![2, 0]) 3 ![1, 2] = 3 := by
  rw [st29]; simp only [v0_22, v0_23, v0_24, v0_25]

lemma v1_30 : F 1 (some ![2, 2]) 3 ![2, 2] = 2 := by
  rw [st30]; simp only [v0_46, v0_47, v0_48, v0_49]

lemma v1_31 : F 1 (some ![1, 1]) 2 ![1, 1] = 2 := by
  rw [st31]; simp only [v0_50, v0_51, v0_52, v0_53]

lemma v1_32 : F 1 (some ![0, 2]) 3 ![1, 0] = 3 := by
  rw [st32]; simp only [v0_54, v0_55, v0_56, v0_57]

lemma v1_33 : F 1 (some ![0, 2]) 3 ![1, 1] = 1 := by
  rw [st33]; simp only [v0_45]

lemma v1_34 : F 1 (some ![0, 2]) 3 ![2, 0] = 3 := by
  rw [st34]; simp only [v0_26, v0_27, v0_28, v0_29]

lemma v1_35 : F 1 (some ![0, 2]) 3 ![2, 1] = 3 := by
  rw [st35]; simp only [v0_36, v0_37, v0_38, v0_39]

lemma v1_36 : F 1 (some ![2, 1]) 3 ![0, 0] = 1 := by
  rw [st36]; simp only [v0_40]

lemma v1_37 : F 1 (some ![2, 1]) 3 ![0, 2] = 3 := by
  rw [st37]; simp only [v0_32, v0_33, v0_34, v0_35]

lemma v1_38 : F 1 (some ![2, 1]) 3 ![1, 0] = 3 := by
  rw [st38]; simp only [v0_54, v0_55, v0_56, v0_57]

lemma v1_39 : F 1 (some ![2, 1]) 3 ![1, 2] = 3 := by
  rw [st39]; simp only [v0_22, v0_23, v0_24, v0_25]

lemma v1_40 : F 1 (some ![0, 0]) 3 ![0, 0] = 2 := by
  rw [st40]; simp only [v0_58, v0_59, v0_60, v0_61]

lemma v1_41 : F 1 (some ![0, 1]) 3 ![1, 0] = 3 := by
  rw [st41]; simp only [v0_54, v0_55, v0_56, v0_57]

lemma v1_42 : F 1 (some ![0, 1]) 3 ![1, 2] = 3 := by
  rw [st42]; simp only [v0_22, v0_23, v0_24, v0_25]

lemma v1_43 : F 1 (some ![0, 1]) 3 ![2, 0] = 3 := by
  rw [st43]; simp only [v0_26, v0_27, v0_28, v0_29]

lemma v1_44 : F 1 (some ![0, 1]) 3 ![2, 2] = 1 := by
  rw [st44]; simp only [v0_30]

lemma v1_45 : F 1 (some ![1, 1]) 3 ![1, 1] = 2 := by
  rw [st45]; simp only [v0_62, v0_63, v0_64, v0_65]

lemma v1_46 : F 1 (some ![2, 2]) 3 ![0, 0] = 1 := by
  rw [st46]; simp only [v0_40]

lemma v1_47 : F 1 (some ![2, 2]) 3 ![0, 1] = 3 := by
  rw [st47]; simp only [v0_41, v0_42, v0_43, v0_44]

lemma v1_48 : F 1 (some ![2, 2]) 3 ![1, 0] = 3 := by
  rw [st48]; simp only [v0_54, v0_55, v0_56, v0_57]

lemma v1_49 : F 1 (some ![2, 2]) 3 ![1, 1] = 1 := by
  rw [st49]; simp only [v0_45]

lemma v1_50 : F 1 (some ![1, 1]) 2 ![0, 0] = 1 := by
  rw [st50]; simp only [v0_66]

lemma v1_51 : F 1 (some ![1, 1]) 2 ![0, 2] = 3 := by
  rw [st51]; simp only [v0_32, v0_33, v0_34, v0_35]

lemma v1_52 : F 1 (some ![1, 1]) 2 ![2, 0] = 3 := by
  rw [st52]; simp only [v0_26, v0_27, v0_28, v0_29]

lemma v1_53 : F 1 (some ![1, 1]) 2 ![2, 2] = 1 := by
  rw [st53]; simp only [v0_30]

lemma v1_54 : F 1 (some ![1, 0]) 3 ![0, 1] = 3 := by
  rw [st54]; simp only [v0_41, v0_42, v0_43, v0_44]

lemma v1_55 : F 1 (some ![1, 0]) 3 ![0, 2] = 3 := by
  rw [st55]; simp only [v0_32, v0_33, v0_34, v0_35]

lemma v1_56 : F 1 (some ![1, 0]) 3 ![2, 1] = 3 := by
  rw [st56]; simp only [v0_36, v0_37, v0_38, v0_39]

lemma v1_57 : F 1 (some ![1, 0]) 3 ![2, 2] = 1 := by
  rw [st57]; simp only [v0_30]

lemma v1_58 : F 1 (some ![0, 0]) 3 ![1, 1] = 1 := by
  rw [st58]; simp only [v0_45]

lemma v1_59 : F 1 (some ![0, 0]) 3 ![1, 2] = 3 := by
  rw [st59]; simp only [v0_22, v0_23, v0_24, v0_25]

lemma v1_60 : F 1 (some ![0, 0]) 3 ![2, 1] = 3 := by
  rw [st60]; simp only [v0_36, v0_37, v0_38, v0_39]

lemma v1_61 : F 1 (some ![0, 0]) 3 ![2, 2] = 1 := by
  rw [st61]; simp only [v0_30]

lemma v1_62 : F 1 (some ![1, 1]) 3 ![0, 0] = 1 := by
  rw [st62]; simp only [v0_40]

lemma v1_63 : F 1 (some ![1, 1]) 3 ![0, 2] = 3 := by
  rw [st63]; simp only [v0_32, v0_33, v0_34, v0_35]

lemma v1_64 : F 1 (some ![1, 1]) 3 ![2, 0] = 3 := by
  rw [st64]; simp only [v0_26, v0_27, v0_28, v0_29]

lemma v1_65 : F 1 (some ![1, 1]) 3 ![2, 2] = 1 := by
  rw [st65]; simp only [v0_30]

lemma v1_66 : F 1 (some ![0, 0]) 2 ![0, 0] = 2 := by
  rw [st66]; simp only [v0_67, v0_68, v0_69, v0_70]

lemma v1_67 : F 1 (some ![0, 0]) 2 ![1, 1] = 1 := by
  rw [st67]; simp only [v0_31]

lemma v1_68 : F 1 (some ![0, 0]) 2 ![1, 2] = 3 := by
  rw [st68]; simp only [v0_22, v0_23, v0_24, v0_25]

lemma v1_69 : F 1 (some ![0, 0]) 2 ![2, 1] = 3 := by
  rw [st69]; simp only [v0_36, v0_37, v0_38, v0_39]

lemma v1_70 : F 1 (some ![0, 0]) 2 ![2, 2] = 1 := by
  rw [st70]; simp only [v0_30]

lemma v2_0 : F 2 none 0 ![0, 0] = 1 := by
  rw [st0]; simp only [v1_9]

lemma v2_1 : F 2 none 0 ![0, 1] = 10 := by
  rw [st1]; simp only [v1_10, v1_11, v1_12, v1_13]

lemma v2_2 : F 2 none 0 ![0, 2] = 0 := by
  rw [st2]

lemma v2_3 : F 2 none 0 ![1, 0] = 0 := by
  rw [st3]

lemma v2_4 : F 2 none 0 ![1, 1] = 0 := by
  rw [st4]

lemma v2_5 : F 2 none 0 ![1, 2] = 0 := by
  rw [st5]

lemma v2_6 : F 2 none 0 ![2, 0] = 0 := by
  rw [st6]

lemma v2_7 : F 2 none 0 ![2, 1] = 0 := by
  rw [st7]

lemma v2_8 : F 2 none 0 ![2, 2] = 0 := by
  rw [st8]

lemma v2_9 : F 2 (some ![0, 0]) 1 ![0, 0] = 4 := by
  rw [st9]; simp only [v1_14, v1_15, v1_16, v1_17]

lemma v2_10 : F 2 (some ![0, 1]) 2 ![1, 0] = 10 := by
  rw [st10]; simp only [v1_18, v1_19, v1_20, v1_21]

lemma v2_11 : F 2 (some ![0, 1]) 2 ![1, 2] = 10 := by
  rw [st11]; simp only [v1_22, v1_23, v1_24, v1_25]

lemma v2_12 : F 2 (some ![0, 1]) 2 ![2, 0] = 10 := by
  rw [st12]; simp only [v1_26, v1_27, v1_28, v1_29]

lemma v2_13 : F 2 (some ![0, 1]) 2 ![2, 2] = 2 := by
  rw [st13]; simp only [v1_30]

lemma v2_14 : F 2 (some ![0, 0]) 1 ![1, 1] = 2 := by
  rw [st14]; simp only [v1_31]

lemma v2_15 : F 2 (some ![0, 0]) 1 ![1, 2] = 10 := by
  rw [st15]; simp only [v1_22, v1_23, v1_24, v1_25]

lemma v2_16 : F 2 (some ![0, 0]) 1 ![2, 1] = 0 := by
  rw [st16]

lemma v2_17 : F 2 (some ![0, 0]) 1 ![2, 2] = 0 := by
  rw [st17]

lemma v2_18 : F 2 (some ![1, 0]) 2 ![0, 1] = 10 := by
  rw [st18]; simp only [v1_10, v1_11, v1_12, v1_13]

lemma v2_19 : F 2 (some ![1, 0]) 2 ![0, 2] = 10 := by
  rw [st19]; simp only [v1_32, v1_33, v1_34, v1_35]

lemma v2_20 : F 2 (some ![1, 0]) 2 ![2, 1] = 10 := by
  rw [st20]; simp only [v1_36, v1_37, v1_38, v1_39]

lemma v2_21 : F 2 (some ![1, 0]) 2 ![2, 2] = 2 := by
  rw [st21]; simp only [v1_30]

lemma v2_22 : F 2 (some ![1, 2]) 3 ![0, 0] = 2 := by
  rw [st22]; simp only [v1_40]

lemma v2_23 : F 2 (some ![1, 2]) 3 ![0, 1] = 10 := by
  rw [st23]; simp only [v1_41, v1_42, v1_43, v1_44]

lemma v2_24 : F 2 (some ![1, 2]) 3 ![2, 0] = 10 := by
  rw [st24]; simp only [v1_26, v1_27, v1_28, v1_29]

lemma v2_25 : F 2 (some ![1, 2]) 3 ![2, 1] = 10 := by
  rw [st25]; simp only [v1_36, v1_37, v1_38, v1_39]

lemma v2_26 : F 2 (some ![2, 0]) 3 ![0, 1] = 10 := by
  rw [st26]; simp only [v1_41, v1_42, v1_43, v1_44]

lemma v2_27 : F 2 (some ![2, 0]) 3 ![0, 2] = 10 := by
  rw [st27]; simp only [v1_32, v1_33, v1_34, v1_35]

lemma v2_28 : F 2 (some ![2, 0]) 3 ![1, 1] = 2 := by
  rw [st28]; simp only [v1_45]

lemma v2_29 : F 2 (some ![2, 0]) 3 ![1, 2] = 10 := by
  rw [st29]; simp only [v1_22, v1_23, v1_24, v1_25]

lemma v2_30 : F 2 (some ![2, 2]) 3 ![2, 2] = 8 := by
  rw [st30]; simp only [v1_46, v1_47, v1_48, v1_49]

lemma v2_31 : F 2 (some ![1, 1]) 2 ![1, 1] = 8 := by
  rw [st31]; simp only [v1_50, v1_51, v1_52, v1_53]

lemma v2_32 : F 2 (some ![0, 2]) 3 ![1, 0] = 10 := by
  rw [st32]; simp only [v1_54, v1_55, v1_56, v1_57]

lemma v2_33 : F 2 (some ![0, 2]) 3 ![1, 1] = 2 := by
  rw [st33]; simp only [v1_45]

lemma v2_34 : F 2 (some ![0, 2]) 3 ![2, 0] = 10 := by
  rw [st34]; simp only [v1_26, v1_27, v1_28, v1_29]

lemma v2_35 : F 2 (some ![0, 2]) 3 ![2, 1] = 10 := by
  rw [st35]; simp only [v1_36, v1_37, v1_38, v1_39]

lemma v2_36 : F 2 (some ![2, 1]) 3 ![0, 0] = 2 := by
  rw [st36]; simp only [v1_40]

lemma v2_37 : F 2 (some ![2, 1]) 3 ![0, 2] = 10 := by
  rw [st37]; simp only [v1_32, v1_33, v1_34, v1_35]

lemma v2_38 : F 2 (some ![2, 1]) 3 ![1, 0] = 10 := by
  rw [st38]; simp only [v1_54, v1_55, v1_56, v1_57]

lemma v2_39 : F 2 (some ![2, 1]) 3 ![1, 2] = 10 := by
  rw [st39]; simp only [v1_22, v1_23, v1_24, v1_25]

lemma v2_40 : F 2 (some ![0, 0]) 3 ![0, 0] = 8 := by
  rw [st40]; simp only [v1_58, v1_59, v1_60, v1_61]

lemma v2_41 : F 2 (some ![0, 1]) 3 ![1, 0] = 10 := by
  rw [st41]; simp only [v1_54, v1_55, v1_56, v1_57]

lemma v2_42 : F 2 (some ![0, 1]) 3 ![1, 2] = 10 := by
  rw [st42]; simp only [v1_22, v1_23, v1_24, v1_25]

lemma v2_43 : F 2 (some ![0, 1]) 3 ![2, 0] = 10 := by
  rw [st43]; simp only [v1_26, v1_27, v1_28, v1_29]

lemma v2_44 : F 2 (some ![0, 1]) 3 ![2, 2] = 2 := by
  rw [st44]; simp only [v1_30]

lemma v2_45 : F 2 (some ![1, 1]) 3 ![1, 1] = 8 := by
  rw [st45]; simp only [v1_62, v1_63, v1_64, v1_65]

lemma v2_46 : F 2 (some ![2, 2]) 3 ![0, 0] = 2 := by
  rw [st46]; simp only [v1_40]

lemma v2_47 : F 2 (some ![2, 2]) 3 ![0, 1] = 10 := by
  rw [st47]; simp only [v1_41, v1_42, v1_43, v1_44]

lemma v2_48 : F 2 (some ![2, 2]) 3 ![1, 0] = 10 := by
  rw [st48]; simp only [v1_54, v1_55, v1_56, v1_57]

lemma v2_49 : F 2 (some ![2, 2]) 3 ![1, 1] = 2 := by
  rw [st49]; simp only [v1_45]

lemma v2_50 : F 2 (some ![1, 1]) 2 ![0, 0] = 2 := by
  rw [st50]; simp only [v1_66]

lemma v2_51 : F 2 (some ![1, 1]) 2 ![0, 2] = 10 := by
  rw [st51]; simp only [v1_32, v1_33, v1_34, v1_35]

lemma v2_52 : F 2 (some ![1, 1]) 2 ![2, 0] = 10 := by
  rw [st52]; simp only [v1_26, v1_27, v1_28, v1_29]

lemma v2_53 : F 2 (some ![1, 1]) 2 ![2, 2] = 2 := by
  rw [st53]; simp only [v1_30]

lemma v2_54 : F 2 (some ![1, 0]) 3 ![0, 1] = 10 := by
  rw [st54]; simp only [v1_41, v1_42, v1_43, v1_44]

lemma v2_55 : F 2 (some ![1, 0]) 3 ![0, 2] = 10 := by
  rw [st55]; simp only [v1_32, v1_33, v1_34, v1_35]

lemma v2_56 : F 2 (some ![1, 0]) 3 ![2, 1] = 10 := by
  rw [st56]; simp only [v1_36, v1_37, v1_38, v1_39]

lemma v2_57 : F 2 (some ![1, 0]) 3 ![2, 2] = 2 := by
  rw [st57]; simp only [v1_30]

lemma v2_58 : F 2 (some ![0, 0]) 3 ![1, 1] = 2 := by
  rw [st58]; simp only [v1_45]

lemma v2_59 : F 2 (some ![0, 0]) 3 ![1, 2] = 10 := by
  rw [st59]; simp only [v1_22, v1_23, v1_24, v1_25]

lemma v2_60 : F 2 (some ![0, 0]) 3 ![2, 1] = 10 := by
  rw [st60]; simp only [v1_36, v1_37, v1_38, v1_39]

lemma v2_61 : F 2 (some ![0, 0]) 3 ![2, 2] = 2 := by
  rw [st61]; simp only [v1_30]

lemma v2_62 : F 2 (some ![1, 1]) 3 ![0, 0] = 2 := by
  rw [st62]; simp only [v1_40]

lemma v2_63 : F 2 (some ![1, 1]) 3 ![0, 2] = 10 := by
  rw [st63]; simp only [v1_32, v1_33, v1_34, v1_35]

lemma v2_64 : F 2 (some ![1, 1]) 3 ![2, 0] = 10 := by
  rw [st64]; simp only [v1_26, v1_27, v1_28, v1_29]

lemma v2_65 : F 2 (some ![1, 1]) 3 ![2, 2] = 2 := by
  rw [st65]; simp only [v1_30]

lemma v2_66 : F 2 (some ![0, 0]) 2 ![0, 0] = 8 := by
  rw [st66]; simp only [v1_67, v1_68, v1_69, v1_70]

lemma v2_67 : F 2 (some ![0, 0]) 2 ![1, 1] = 2 := by
  rw [st67]; simp only [v1_31]

lemma v2_68 : F 2 (some ![0, 0]) 2 ![1, 2] = 10 := by
  rw [st68]; simp only [v1_22, v1_23, v1_24, v1_25]

lemma v2_69 : F 2 (some ![0, 0]) 2 ![2, 1] = 10 := by
  rw [st69]; simp only [v1_36, v1_37, v1_38, v1_39]

lemma v2_70 : F 2 (some ![0, 0]) 2 ![2, 2] = 2 := by
  rw [st70]; simp only [v1_30]

lemma v3_0 : F 3 none 0 ![0, 0] = 4 := by
  rw [st0]; simp only [v2_9]

lemma v3_1 : F 3 none 0 ![0, 1] = 32 := by
  rw [st1]; simp only [v2_10, v2_11, v2_12, v2_13]

lemma v3_2 : F 3 none 0 ![0, 2] = 0 := by
  rw [st2]

lemma v3_3 : F 3 none 0 ![1, 0] = 0 := by
  rw [st3]

lemma v3_4 : F 3 none 0 ![1, 1] = 0 := by
  rw [st4]

lemma v3_5 : F 3 none 0 ![1, 2] = 0 := by
  rw [st5]

lemma v3_6 : F 3 none 0 ![2, 0] = 0 := by
  rw [st6]

lemma v3_7 : F 3 none 0 ![2, 1] = 0 := by
  rw [st7]

lemma v3_8 : F 3 none 0 ![2, 2] = 0 := by
  rw [st8]

lemma v3_9 : F 3 (some ![0, 0]) 1 ![0, 0] = 12 := by
  rw [st9]; simp only [v2_14, v2_15, v2_16, v2_17]

lemma v3_10 : F 3 (some ![0, 1]) 2 ![1, 0] = 32 := by
  rw [st10]; simp only [v2_18, v2_19, v2_20, v2_21]

lemma v3_11 : F 3 (some ![0, 1]) 2 ![1, 2] = 32 := by
  rw [st11]; simp only [v2_22, v2_23, v2_24, v2_25]

lemma v3_12 : F 3 (some ![0, 1]) 2 ![2, 0] = 32 := by
  rw [st12]; simp only [v2_26, v2_27, v2_28, v2_29]

lemma v3_13 : F 3 (some ![0, 1]) 2 ![2, 2] = 8 := by
  rw [st13]; simp only [v2_30]

lemma v3_14 : F 3 (some ![0, 0]) 1 ![1, 1] = 8 := by
  rw [st14]; simp only [v2_31]

lemma v3_15 : F 3 (some ![0, 0]) 1 ![1, 2] = 32 := by
  rw [st15]; simp only [v2_22, v2_23, v2_24, v2_25]

lemma v3_16 : F 3 (some ![0, 0]) 1 ![2, 1] = 0 := by
  rw [st16]

lemma v3_17 : F 3 (some ![0, 0]) 1 ![2, 2] = 0 := by
  rw [st17]

lemma v3_18 : F 3 (some ![1, 0]) 2 ![0, 1] = 32 := by
  rw [st18]; simp only [v2_10, v2_11, v2_12, v2_13]

lemma v3_19 : F 3 (some ![1, 0]) 2 ![0, 2] = 32 := by
  rw [st19]; simp only [v2_32, v2_33, v2_34, v2_35]

lemma v3_20 : F 3 (some ![1, 0]) 2 ![2, 1] = 32 := by
  rw [st20]; simp only [v2_36, v2_37, v2_38, v2_39]

lemma v3_21 : F 3 (some ![1, 0]) 2 ![2, 2] = 8 := by
  rw [st21]; simp only [v2_30]

lemma v3_22 : F 3 (some ![1, 2]) 3 ![0, 0] = 8 := by
  rw [st22]; simp only [v2_40]

lemma v3_23 : F 3 (some ![1, 2]) 3 ![0, 1] = 32 := by
  rw [st23]; simp only [v2_41, v2_42, v2_43, v2_44]

lemma v3_24 : F 3 (some ![1, 2]) 3 ![2, 0] = 32 := by
  rw [st24]; simp only [v2_26, v2_27, v2_28, v2_29]

lemma v3_25 : F 3 (some ![1, 2]) 3 ![2, 1] = 32 := by
  rw [st25]; simp only [v2_36, v2_37, v2_38, v2_39]

lemma v3_26 : F 3 (some ![2, 0]) 3 ![0, 1] = 32 := by
  rw [st26]; simp only [v2_41, v2_42, v2_43, v2_44]

lemma v3_27 : F 3 (some ![2, 0]) 3 ![0, 2] = 32 := by
  rw [st27]; simp only [v2_32, v2_33, v2_34, v2_35]

lemma v3_28 : F 3 (some ![2, 0]) 3 ![1, 1] = 8 := by
  rw [st28]; simp only [v2_45]

lemma v3_29 : F 3 (some ![2, 0]) 3 ![1, 2] = 32 := by
  rw [st29]; simp only [v2_22, v2_23, v2_24, v2_25]

lemma v3_30 : F 3 (some ![2, 2]) 3 ![2, 2] = 24 := by
  rw [st30]; simp only [v2_46, v2_47, v2_48, v2_49]

lemma v3_31 : F 3 (some ![1, 1]) 2 ![1, 1] = 24 := by
  rw [st31]; simp only [v2_50, v2_51, v2_52, v2_53]

lemma v3_32 : F 3 (some ![0, 2]) 3 ![1, 0] = 32 := by
  rw [st32]; simp only [v2_54, v2_55, v2_56, v2_57]

lemma v3_33 : F 3 (some ![0, 2]) 3 ![1, 1] = 8 := by
  rw [st33]; simp only [v2_45]

lemma v3_34 : F 3 (some ![0, 2]) 3 ![2, 0] = 32 := by
  rw [st34]; simp only [v2_26, v2_27, v2_28, v2_29]

lemma v3_35 : F 3 (some ![0, 2]) 3 ![2, 1] = 32 := by
  rw [st35]; simp only [v2_36, v2_37, v2_38, v2_39]

lemma v3_36 : F 3 (some ![2, 1]) 3 ![0, 0] = 8 := by
  rw [st36]; simp only [v2_40]

lemma v3_37 : F 3 (some ![2, 1]) 3 ![0, 2] = 32 := by
  rw [st37]; simp only [v2_32, v2_33, v2_34, v2_35]

lemma v3_38 : F 3 (some ![2, 1]) 3 ![1, 0] = 32 := by
  rw [st38]; simp only [v2_54, v2_55, v2_56, v2_57]

lemma v3_39 : F 3 (some ![2, 1]) 3 ![1, 2] = 32 := by
  rw [st39]; simp only [v2_22, v2_23, v2_24, v2_25]

lemma v3_40 : F 3 (some ![0, 0]) 3 ![0, 0] = 24 := by
  rw [st40]; simp only [v2_58, v2_59, v2_60, v2_61]

lemma v3_41 : F 3 (some ![0, 1]) 3 ![1, 0] = 32 := by
  rw [st41]; simp only [v2_54, v2_55, v2_56, v2_57]

lemma v3_42 : F 3 (some ![0, 1]) 3 ![1, 2] = 32 := by
  rw [st42]; simp only [v2_22, v2_23, v2_24, v2_25]

lemma v3_43 : F 3 (some ![0, 1]) 3 ![2, 0] = 32 := by
  rw [st43]; simp only [v2_26, v2_27, v2_28, v2_29]

lemma v3_44 : F 3 (some ![0, 1]) 3 ![2, 2] = 8 := by
  rw [st44]; simp only [v2_30]

lemma v3_45 : F 3 (some ![1, 1]) 3 ![1, 1] = 24 := by
  rw [st45]; simp only [v2_62, v2_63, v2_64, v2_65]

lemma v3_46 : F 3 (some ![2, 2]) 3 ![0, 0] = 8 := by
  rw [st46]; simp only [v2_40]

lemma v3_47 : F 3 (some ![2, 2]) 3 ![0, 1] = 32 := by
  rw [st47]; simp only [v2_41, v2_42, v2_43, v2_44]

lemma v3_48 : F 3 (some ![2, 2]) 3 ![1, 0] = 32 := by
  rw [st48]; simp only [v2_54, v2_55, v2_56, v2_57]

lemma v3_49 : F 3 (some ![2, 2]) 3 ![1, 1] = 8 := by
  rw [st49]; simp only [v2_45]

lemma v3_50 : F 3 (some ![1, 1]) 2 ![0, 0] = 8 := by
  rw [st50]; simp only [v2_66]

lemma v3_51 : F 3 (some ![1, 1]) 2 ![0, 2] = 32 := by
  rw [st51]; simp only [v2_32, v2_33, v2_34, v2_35]

lemma v3_52 : F 3 (some ![1, 1]) 2 ![2, 0] = 32 := by
  rw [st52]; simp only [v2_26, v2_27, v2_28, v2_29]

lemma v3_53 : F 3 (some ![1, 1]) 2 ![2, 2] = 8 := by
  rw [st53]; simp only [v2_30]

lemma v3_54 : F 3 (some ![1, 0]) 3 ![0, 1] = 32 := by
  rw [st54]; simp only [v2_41, v2_42, v2_43, v2_44]

lemma v3_55 : F 3 (some ![1, 0]) 3 ![0, 2] = 32 := by
  rw [st55]; simp only [v2_32, v2_33, v2_34, v2_35]

lemma v3_56 : F 3 (some ![1, 0]) 3 ![2, 1] = 32 := by
  rw [st56]; simp only [v2_36, v2_37, v2_38, v2_39]

lemma v3_57 : F 3 (some ![1, 0]) 3 ![2, 2] = 8 := by
  rw [st57]; simp only [v2_30]

lemma v3_58 : F 3 (some ![0, 0]) 3 ![1, 1] = 8 := by
  rw [st58]; simp only [v2_45]

lemma v3_59 : F 3 (some ![0, 0]) 3 ![1, 2] = 32 := by
  rw [st59]; simp only [v2_22, v2_23, v2_24, v2_25]

lemma v3_60 : F 3 (some ![0, 0]) 3 ![2, 1] = 32 := by
  rw [st60]; simp only [v2_36, v2_37, v2_38, v2_39]

lemma v3_61 : F 3 (some ![0, 0]) 3 ![2, 2] = 8 := by
  rw [st61]; simp only [v2_30]

lemma v3_62 : F 3 (some ![1, 1]) 3 ![0, 0] = 8 := by
  rw [st62]; simp only [v2_40]

lemma v3_63 : F 3 (some ![1, 1]) 3 ![0, 2] = 32 := by
  rw [st63]; simp only [v2_32, v2_33, v2_34, v2_35]

lemma v3_64 : F 3 (some ![1, 1]) 3 ![2, 0] = 32 := by
  rw [st64]; simp only [v2_26, v2_27, v2_28, v2_29]

lemma v3_65 : F 3 (some ![1, 1]) 3 ![2, 2] = 8 := by
  rw [st65]; simp only [v2_30]

lemma v3_66 : F 3 (some ![0, 0]) 2 ![0, 0] = 24 := by
  rw [st66]; simp only [v2_67, v2_68, v2_69, v2_70]

lemma v3_67 : F 3 (some ![0, 0]) 2 ![1, 1] = 8 := by
  rw [st67]; simp only [v2_31]

lemma v3_68 : F 3 (some ![0, 0]) 2 ![1, 2] = 32 := by
  rw [st68]; simp only [v2_22, v2_23, v2_24, v2_25]

lemma v3_69 : F 3 (some ![0, 0]) 2 ![2, 1] = 32 := by
  rw [st69]; simp only [v2_36, v2_37, v2_38, v2_39]

lemma v3_70 : F 3 (some ![0, 0]) 2 ![2, 2] = 8 := by
  rw [st70]; simp only [v2_30]

lemma v4_0 : F 4 none 0 ![0, 0] = 12 := by
  rw [st0]; simp only [v3_9]

lemma v4_1 : F 4 none 0 ![0, 1] = 104 := by
  rw [st1]; simp only [v3_10, v3_11, v3_12, v3_13]

lemma v4_2 : F 4 none 0 ![0, 2] = 0 := by
  rw [st2]

lemma v4_3 : F 4 none 0 ![1, 0] = 0 := by
  rw [st3]

lemma v4_4 : F 4 none 0 ![1, 1] = 0 := by
  rw [st4]

lemma v4_5 : F 4 none 0 ![1, 2] = 0 := by
  rw [st5]

lemma v4_6 : F 4 none 0 ![2, 0] = 0 := by
  rw [st6]

lemma v4_7 : F 4 none 0 ![2, 1] = 0 := by
  rw [st7]

lemma v4_8 : F 4 none 0 ![2, 2] = 0 := by
  rw [st8]

lemma v4_9 : F 4 (some ![0, 0]) 1 ![0, 0] = 40 := by
  rw [st9]; simp only [v3_14, v3_15, v3_16, v3_17]

lemma v4_10 : F 4 (some ![0, 1]) 2 ![1, 0] = 104 := by
  rw [st10]; simp only [v3_18, v3_19, v3_20, v3_21]

lemma v4_11 : F 4 (some ![0, 1]) 2 ![1, 2] = 104 := by
  rw [st11]; simp only [v3_22, v3_23, v3_24, v3_25]

lemma v4_12 : F 4 (some ![0, 1]) 2 ![2, 0] = 104 := by
  rw [st12]; simp only [v3_26, v3_27, v3_28, v3_29]

lemma v4_13 : F 4 (some ![0, 1]) 2 ![2, 2] = 24 := by
  rw [st13]; simp only [v3_30]

lemma v4_14 : F 4 (some ![0, 0]) 1 ![1, 1] = 24 := by
  rw [st14]; simp only [v3_31]

lemma v4_15 : F 4 (some ![0, 0]) 1 ![1, 2] = 104 := by
  rw [st15]; simp only [v3_22, v3_23, v3_24, v3_25]

lemma v4_16 : F 4 (some ![0, 0]) 1 ![2, 1] = 0 := by
  rw [st16]

lemma v4_17 : F 4 (some ![0, 0]) 1 ![2, 2] = 0 := by
  rw [st17]

lemma v4_18 : F 4 (some ![1, 0]) 2 ![0, 1] = 104 := by
  rw [st18]; simp only [v3_10, v3_11, v3_12, v3_13]

lemma v4_19 : F 4 (some ![1, 0]) 2 ![0, 2] = 104 := by
  rw [st19]; simp only [v3_32, v3_33, v3_34, v3_35]

lemma v4_20 : F 4 (some ![1, 0]) 2 ![2, 1] = 104 := by
  rw [st20]; simp only [v3_36, v3_37, v3_38, v3_39]

lemma v4_21 : F 4 (some ![1, 0]) 2 ![2, 2] = 24 := by
  rw [st21]; simp only [v3_30]

lemma v4_22 : F 4 (some ![1, 2]) 3 ![0, 0] = 24 := by
  rw [st22]; simp only [v3_40]

lemma v4_23 : F 4 (some ![1, 2]) 3 ![0, 1] = 104 := by
  rw [st23]; simp only [v3_41, v3_42, v3_43, v3_44]

lemma v4_24 : F 4 (some ![1, 2]) 3 ![2, 0] = 104 := by
  rw [st24]; simp only [v3_26, v3_27, v3_28, v3_29]

lemma v4_25 : F 4 (some ![1, 2]) 3 ![2, 1] = 104 := by
  rw [st25]; simp only [v3_36, v3_37, v3_38, v3_39]

lemma v4_26 : F 4 (some ![2, 0]) 3 ![0, 1] = 104 := by
  rw [st26]; simp only [v3_41, v3_42, v3_43, v3_44]

lemma v4_27 : F 4 (some ![2, 0]) 3 ![0, 2] = 104 := by
  rw [st27]; simp only [v3_32, v3_33, v3_34, v3_35]

lemma v4_28 : F 4 (some ![2, 0]) 3 ![1, 1] = 24 := by
  rw [st28]; simp only [v3_45]

lemma v4_29 : F 4 (some ![2, 0]) 3 ![1, 2] = 104 := by
  rw [st29]; simp only [v3_22, v3_23, v3_24, v3_25]

lemma v4_30 : F 4 (some ![2, 2]) 3 ![2, 2] = 80 := by
  rw [st30]; simp only [v3_46, v3_47, v3_48, v3_49]

lemma v4_31 : F 4 (some ![1, 1]) 2 ![1, 1] = 80 := by
  rw [st31]; simp only [v3_50, v3_51, v3_52, v3_53]

lemma v4_32 : F 4 (some ![0, 2]) 3 ![1, 0] = 104 := by
  rw [st32]; simp only [v3_54, v3_55, v3_56, v3_57]

lemma v4_33 : F 4 (some ![0, 2]) 3 ![1, 1] = 24 := by
  rw [st33]; simp only [v3_45]

lemma v4_34 : F 4 (some ![0, 2]) 3 ![2, 0] = 104 := by
  rw [st34]; simp only [v3_26, v3_27, v3_28, v3_29]

lemma v4_35 : F 4 (some ![0, 2]) 3 ![2, 1] = 104 := by
  rw [st35]; simp only [v3_36, v3_37, v3_38, v3_39]

lemma v4_36 : F 4 (some ![2, 1]) 3 ![0, 0] = 24 := by
  rw [st36]; simp only [v3_40]

lemma v4_37 : F 4 (some ![2, 1]) 3 ![0, 2] = 104 := by
  rw [st37]; simp only [v3_32, v3_33, v3_34, v3_35]

lemma v4_38 : F 4 (some ![2, 1]) 3 ![1, 0] = 104 := by
  rw [st38]; simp only [v3_54, v3_55, v3_56, v3_57]

lemma v4_39 : F 4 (some ![2, 1]) 3 ![1, 2] = 104 := by
  rw [st39]; simp only [v3_22, v3_23, v3_24, v3_25]

lemma v4_40 : F 4 (some ![0, 0]) 3 ![0, 0] = 80 := by
  rw [st40]; simp only [v3_58, v3_59, v3_60, v3_61]

lemma v4_41 : F 4 (some ![0, 1]) 3 ![1, 0] = 104 := by
  rw [st41]; simp only [v3_54, v3_55, v3_56, v3_57]

lemma v4_42 : F 4 (some ![0, 1]) 3 ![1, 2] = 104 := by
  rw [st42]; simp only [v3_22, v3_23, v3_24, v3_25]

lemma v4_43 : F 4 (some ![0, 1]) 3 ![2, 0] = 104 := by
  rw [st43]; simp only [v3_26, v3_27, v3_28, v3_29]

lemma v4_44 : F 4 (some ![0, 1]) 3 ![2, 2] = 24 := by
  rw [st44]; simp only [v3_30]

lemma v4_45 : F 4 (some ![1, 1]) 3 ![1, 1] = 80 := by
  rw [st45]; simp only [v3_62, v3_63, v3_64, v3_65]

lemma v4_46 : F 4 (some ![2, 2]) 3 ![0, 0] = 24 := by
  rw [st46]; simp only [v3_40]

lemma v4_47 : F 4 (some ![2, 2]) 3 ![0, 1] = 104 := by
  rw [st47]; simp only [v3_41, v3_42, v3_43, v3_44]

lemma v4_48 : F 4 (some ![2, 2]) 3 ![1, 0] = 104 := by
  rw [st48]; simp only [v3_54, v3_55, v3_56, v3_57]

lemma v4_49 : F 4 (some ![2, 2]) 3 ![1, 1] = 24 := by
  rw [st49]; simp only [v3_45]

lemma v4_50 : F 4 (some ![1, 1]) 2 ![0, 0] = 24 := by
  rw [st50]; simp only [v3_66]

lemma v4_51 : F 4 (some ![1, 1]) 2 ![0, 2] = 104 := by
  rw [st51]; simp only [v3_32, v3_33, v3_34, v3_35]

lemma v4_52 : F 4 (some ![1, 1]) 2 ![2, 0] = 104 := by
  rw [st52]; simp only [v3_26, v3_27, v3_28, v3_29]

lemma v4_53 : F 4 (some ![1, 1]) 2 ![2, 2] = 24 := by
  rw [st53]; simp only [v3_30]

lemma v4_54 : F 4 (some ![1, 0]) 3 ![0, 1] = 104 := by
  rw [st54]; simp only [v3_41, v3_42, v3_43, v3_44]

lemma v4_55 : F 4 (some ![1, 0]) 3 ![0, 2] = 104 := by
  rw [st55]; simp only [v3_32, v3_33, v3_34, v3_35]

lemma v4_56 : F 4 (some ![1, 0]) 3 ![2, 1] = 104 := by
  rw [st56]; simp only [v3_36, v3_37, v3_38, v3_39]

lemma v4_57 : F 4 (some ![1, 0]) 3 ![2, 2] = 24 := by
  rw [st57]; simp only [v3_30]

lemma v4_58 : F 4 (some ![0, 0]) 3 ![1, 1] = 24 := by
  rw [st58]; simp only [v3_45]

lemma v4_59 : F 4 (some ![0, 0]) 3 ![1, 2] = 104 := by
  rw [st59]; simp only [v3_22, v3_23, v3_24, v3_25]

lemma v4_60 : F 4 (some ![0, 0]) 3 ![2, 1] = 104 := by
  rw [st60]; simp only [v3_36, v3_37, v3_38, v3_39]

lemma v4_61 : F 4 (some ![0, 0]) 3 ![2, 2] = 24 := by
  rw [st61]; simp only [v3_30]

lemma v4_62 : F 4 (some ![1, 1]) 3 ![0, 0] = 24 := by
  rw [st62]; simp only [v3_40]

lemma v4_63 : F 4 (some ![1, 1]) 3 ![0, 2] = 104 := by
  rw [st63]; simp only [v3_32, v3_33, v3_34, v3_35]

lemma v4_64 : F 4 (some ![1, 1]) 3 ![2, 0] = 104 := by
  rw [st64]; simp only [v3_26, v3_27, v3_28, v3_29]

lemma v4_65 : F 4 (some ![1, 1]) 3 ![2, 2] = 24 := by
  rw [st65]; simp only [v3_30]

lemma v4_66 : F 4 (some ![0, 0]) 2 ![0, 0] = 80 := by
  rw [st66]; simp only [v3_67, v3_68, v3_69, v3_70]

lemma v4_67 : F 4 (some ![0, 0]) 2 ![1, 1] = 24 := by
  rw [st67]; simp only [v3_31]

lemma v4_68 : F 4 (some ![0, 0]) 2 ![1, 2] = 104 := by
  rw [st68]; simp only [v3_22, v3_23, v3_24, v3_25]

lemma v4_69 : F 4 (some ![0, 0]) 2 ![2, 1] = 104 := by
  rw [st69]; simp only [v3_36, v3_37, v3_38, v3_39]

lemma v4_70 : F 4 (some ![0, 0]) 2 ![2, 2] = 24 := by
  rw [st70]; simp only [v3_30]

lemma v5_0 : F 5 none 0 ![0, 0] = 40 := by
  rw [st0]; simp only [v4_9]

lemma v5_1 : F 5 none 0 ![0, 1] = 336 := by
  rw [st1]; simp only [v4_10, v4_11, v4_12, v4_13]

lemma v5_2 : F 5 none 0 ![0, 2] = 0 := by
  rw [st2]

lemma v5_3 : F 5 none 0 ![1, 0] = 0 := by
  rw [st3]

lemma v5_4 : F 5 none 0 ![1, 1] = 0 := by
  rw [st4]

lemma v5_5 : F 5 none 0 ![1, 2] = 0 := by
  rw [st5]

lemma v5_6 : F 5 none 0 ![2, 0] = 0 := by
  rw [st6]

lemma v5_7 : F 5 none 0 ![2, 1] = 0 := by
  rw [st7]

lemma v5_8 : F 5 none 0 ![2, 2] = 0 := by
  rw [st8]

lemma v5_9 : F 5 (some ![0, 0]) 1 ![0, 0] = 128 := by
  rw [st9]; simp only [v4_14, v4_15, v4_16, v4_17]

lemma v5_10 : F 5 (some ![0, 1]) 2 ![1, 0] = 336 := by
  rw [st10]; simp only [v4_18, v4_19, v4_20, v4_21]

lemma v5_11 : F 5 (some ![0, 1]) 2 ![1, 2] = 336 := by
  rw [st11]; simp only [v4_22, v4_23, v4_24, v4_25]

lemma v5_12 : F 5 (some ![0, 1]) 2 ![2, 0] = 336 := by
  rw [st12]; simp only [v4_26, v4_27, v4_28, v4_29]

lemma v5_13 : F 5 (some ![0, 1]) 2 ![2, 2] = 80 := by
  rw [st13]; simp only [v4_30]

lemma v5_14 : F 5 (some ![0, 0]) 1 ![1, 1] = 80 := by
  rw [st14]; simp only [v4_31]

lemma v5_15 : F 5 (some ![0, 0]) 1 ![1, 2] = 336 := by
  rw [st15]; simp only [v4_22, v4_23, v4_24, v4_25]

lemma v5_16 : F 5 (some ![0, 0]) 1 ![2, 1] = 0 := by
  rw [st16]

lemma v5_17 : F 5 (some ![0, 0]) 1 ![2, 2] = 0 := by
  rw [st17]

lemma v5_18 : F 5 (some ![1, 0]) 2 ![0, 1] = 336 := by
  rw [st18]; simp only [v4_10, v4_11, v4_12, v4_13]

lemma v5_19 : F 5 (some ![1, 0]) 2 ![0, 2] = 336 := by
  rw [st19]; simp only [v4_32, v4_33, v4_34, v4_35]

lemma v5_20 : F 5 (some ![1, 0]) 2 ![2, 1] = 336 := by
  rw [st20]; simp only [v4_36, v4_37, v4_38, v4_39]

lemma v5_21 : F 5 (some ![1, 0]) 2 ![2, 2] = 80 := by
  rw [st21]; simp only [v4_30]

lemma v5_22 : F 5 (some ![1, 2]) 3 ![0, 0] = 80 := by
  rw [st22]; simp only [v4_40]

lemma v5_23 : F 5 (some ![1, 2]) 3 ![0, 1] = 336 := by
  rw [st23]; simp only [v4_41, v4_42, v4_43, v4_44]

lemma v5_24 : F 5 (some ![1, 2]) 3 ![2, 0] = 336 := by
  rw [st24]; simp only [v4_26, v4_27, v4_28, v4_29]

lemma v5_25 : F 5 (some ![1, 2]) 3 ![2, 1] = 336 := by
  rw [st25]; simp only [v4_36, v4_37, v4_38, v4_39]

lemma v5_26 : F 5 (some ![2, 0]) 3 ![0, 1] = 336 := by
  rw [st26]; simp only [v4_41, v4_42, v4_43, v4_44]

lemma v5_27 : F 5 (some ![2, 0]) 3 ![0, 2] = 336 := by
  rw [st27]; simp only [v4_32, v4_33, v4_34, v4_35]

lemma v5_28 : F 5 (some ![2, 0]) 3 ![1, 1] = 80 := by
  rw [st28]; simp only [v4_45]

lemma v5_29 : F 5 (some ![2, 0]) 3 ![1, 2] = 336 := by
  rw [st29]; simp only [v4_22, v4_23, v4_24, v4_25]

lemma v5_30 : F 5 (some ![2, 2]) 3 ![2, 2] = 256 := by
  rw [st30]; simp only [v4_46, v4_47, v4_48, v4_49]

lemma v5_31 : F 5 (some ![1, 1]) 2 ![1, 1] = 256 := by
  rw [st31]; simp only [v4_50, v4_51, v4_52, v4_53]

lemma v5_32 : F 5 (some ![0, 2]) 3 ![1, 0] = 336 := by
  rw [st32]; simp only [v4_54, v4_55, v4_56, v4_57]

lemma v5_33 : F 5 (some ![0, 2]) 3 ![1, 1] = 80 := by
  rw [st33]; simp only [v4_45]

lemma v5_34 : F 5 (some ![0, 2]) 3 ![2, 0] = 336 := by
  rw [st34]; simp only [v4_26, v4_27, v4_28, v4_29]

lemma v5_35 : F 5 (some ![0, 2]) 3 ![2, 1] = 336 := by
  rw [st35]; simp only [v4_36, v4_37, v4_38, v4_39]

lemma v5_36 : F 5 (some ![2, 1]) 3 ![0, 0] = 80 := by
  rw [st36]; simp only [v4_40]

lemma v5_37 : F 5 (some ![2, 1]) 3 ![0, 2] = 336 := by
  rw [st37]; simp only [v4_32, v4_33, v4_34, v4_35]

lemma v5_38 : F 5 (some ![2, 1]) 3 ![1, 0] = 336 := by
  rw [st38]; simp only [v4_54, v4_55, v4_56, v4_57]

lemma v5_39 : F 5 (some ![2, 1]) 3 ![1, 2] = 336 := by
  rw [st39]; simp only [v4_22, v4_23, v4_24, v4_25]

lemma v5_40 : F 5 (some ![0, 0]) 3 ![0, 0] = 256 := by
  rw [st40]; simp only [v4_58, v4_59, v4_60, v4_61]

lemma v5_41 : F 5 (some ![0, 1]) 3 ![1, 0] = 336 := by
  rw [st41]; simp only [v4_54, v4_55, v4_56, v4_57]

lemma v5_42 : F 5 (some ![0, 1]) 3 ![1, 2] = 336 := by
  rw [st42]; simp only [v4_22, v4_23, v4_24, v4_25]

lemma v5_43 : F 5 (some ![0, 1]) 3 ![2, 0] = 336 := by
  rw [st43]; simp only [v4_26, v4_27, v4_28, v4_29]

lemma v5_44 : F 5 (some ![0, 1]) 3 ![2, 2] = 80 := by
  rw [st44]; simp only [v4_30]

lemma v5_45 : F 5 (some ![1, 1]) 3 ![1, 1] = 256 := by
  rw [st45]; simp only [v4_62, v4_63, v4_64, v4_65]

lemma v5_46 : F 5 (some ![2, 2]) 3 ![0, 0] = 80 := by
  rw [st46]; simp only [v4_40]

lemma v5_47 : F 5 (some ![2, 2]) 3 ![0, 1] = 336 := by
  rw [st47]; simp only [v4_41, v4_42, v4_43, v4_44]

lemma v5_48 : F 5 (some ![2, 2]) 3 ![1, 0] = 336 := by
  rw [st48]; simp only [v4_54, v4_55, v4_56, v4_57]

lemma v5_49 : F 5 (some ![2, 2]) 3 ![1, 1] = 80 := by
  rw [st49]; simp only [v4_45]

lemma v5_50 : F 5 (some ![1, 1]) 2 ![0, 0] = 80 := by
  rw [st50]; simp only [v4_66]

lemma v5_51 : F 5 (some ![1, 1]) 2 ![0, 2] = 336 := by
  rw [st51]; simp only [v4_32, v4_33, v4_34, v4_35]

lemma v5_52 : F 5 (some ![1, 1]) 2 ![2, 0] = 336 := by
  rw [st52]; simp only [v4_26, v4_27, v4_28, v4_29]

lemma v5_53 : F 5 (some ![1, 1]) 2 ![2, 2] = 80 := by
  rw [st53]; simp only [v4_30]

lemma v5_54 : F 5 (some ![1, 0]) 3 ![0, 1] = 336 := by
  rw [st54]; simp only [v4_41, v4_42, v4_43, v4_44]

lemma v5_55 : F 5 (some ![1, 0]) 3 ![0, 2] = 336 := by
  rw [st55]; simp only [v4_32, v4_33, v4_34, v4_35]

lemma v5_56 : F 5 (some ![1, 0]) 3 ![2, 1] = 336 := by
  rw [st56]; simp only [v4_36, v4_37, v4_38, v4_39]

lemma v5_57 : F 5 (some ![1, 0]) 3 ![2, 2] = 80 := by
  rw [st57]; simp only [v4_30]

lemma v5_58 : F 5 (some ![0, 0]) 3 ![1, 1] = 80 := by
  rw [st58]; simp only [v4_45]

lemma v5_59 : F 5 (some ![0, 0]) 3 ![1, 2] = 336 := by
  rw [st59]; simp only [v4_22, v4_23, v4_24, v4_25]

lemma v5_60 : F 5 (some ![0, 0]) 3 ![2, 1] = 336 := by
  rw [st60]; simp only [v4_36, v4_37, v4_38, v4_39]

lemma v5_61 : F 5 (some ![0, 0]) 3 ![2, 2] = 80 := by
  rw [st61]; simp only [v4_30]

lemma v5_62 : F 5 (some ![1, 1]) 3 ![0, 0] = 80 := by
  rw [st62]; simp only [v4_40]

lemma v5_63 : F 5 (some ![1, 1]) 3 ![0, 2] = 336 := by
  rw [st63]; simp only [v4_32, v4_33, v4_34, v4_35]

lemma v5_64 : F 5 (some ![1, 1]) 3 ![2, 0] = 336 := by
  rw [st64]; simp only [v4_26, v4_27, v4_28, v4_29]

lemma v5_65 : F 5 (some ![1, 1]) 3 ![2, 2] = 80 := by
  rw [st65]; simp only [v4_30]

lemma v5_66 : F 5 (some ![0, 0]) 2 ![0, 0] = 256 := by
  rw [st66]; simp only [v4_67, v4_68, v4_69, v4_70]

lemma v5_67 : F 5 (some ![0, 0]) 2 ![1, 1] = 80 := by
  rw [st67]; simp only [v4_31]

lemma v5_68 : F 5 (some ![0, 0]) 2 ![1, 2] = 336 := by
  rw [st68]; simp only [v4_22, v4_23, v4_24, v4_25]

lemma v5_69 : F 5 (some ![0, 0]) 2 ![2, 1] = 336 := by
  rw [st69]; simp only [v4_36, v4_37, v4_38, v4_39]

lemma v5_70 : F 5 (some ![0, 0]) 2 ![2, 2] = 80 := by
  rw [st70]; simp only [v4_30]

lemma v6_0 : F 6 none 0 ![0, 0] = 128 := by
  rw [st0]; simp only [v5_9]

lemma v6_1 : F 6 none 0 ![0, 1] = 1088 := by
  rw [st1]; simp only [v5_10, v5_11, v5_12, v5_13]

lemma v6_2 : F 6 none 0 ![0, 2] = 0 := by
  rw [st2]

lemma v6_3 : F 6 none 0 ![1, 0] = 0 := by
  rw [st3]

lemma v6_4 : F 6 none 0 ![1, 1] = 0 := by
  rw [st4]

lemma v6_5 : F 6 none 0 ![1, 2] = 0 := by
  rw [st5]

lemma v6_6 : F 6 none 0 ![2, 0] = 0 := by
  rw [st6]

lemma v6_7 : F 6 none 0 ![2, 1] = 0 := by
  rw [st7]

lemma v6_8 : F 6 none 0 ![2, 2] = 0 := by
  rw [st8]

lemma v6_9 : F 6 (some ![0, 0]) 1 ![0, 0] = 416 := by
  rw [st9]; simp only [v5_14, v5_15, v5_16, v5_17]

lemma v6_10 : F 6 (some ![0, 1]) 2 ![1, 0] = 1088 := by
  rw [st10]; simp only [v5_18, v5_19, v5_20, v5_21]

lemma v6_11 : F 6 (some ![0, 1]) 2 ![1, 2] = 1088 := by
  rw [st11]; simp only [v5_22, v5_23, v5_24, v5_25]

lemma v6_12 : F 6 (some ![0, 1]) 2 ![2, 0] = 1088 := by
  rw [st12]; simp only [v5_26, v5_27, v5_28, v5_29]

lemma v6_13 : F 6 (some ![0, 1]) 2 ![2, 2] = 256 := by
  rw [st13]; simp only [v5_30]

lemma v6_14 : F 6 (some ![0, 0]) 1 ![1, 1] = 256 := by
  rw [st14]; simp only [v5_31]

lemma v6_15 : F 6 (some ![0, 0]) 1 ![1, 2] = 1088 := by
  rw [st15]; simp only [v5_22, v5_23, v5_24, v5_25]

lemma v6_16 : F 6 (some ![0, 0]) 1 ![2, 1] = 0 := by
  rw [st16]

lemma v6_17 : F 6 (some ![0, 0]) 1 ![2, 2] = 0 := by
  rw [st17]

lemma v6_18 : F 6 (some ![1, 0]) 2 ![0, 1] = 1088 := by
  rw [st18]; simp only [v5_10, v5_11, v5_12, v5_13]

lemma v6_19 : F 6 (some ![1, 0]) 2 ![0, 2] = 1088 := by
  rw [st19]; simp only [v5_32, v5_33, v5_34, v5_35]

lemma v6_20 : F 6 (some ![1, 0]) 2 ![2, 1] = 1088 := by
  rw [st20]; simp only [v5_36, v5_37, v5_38, v5_39]

lemma v6_21 : F 6 (some ![1, 0]) 2 ![2, 2] = 256 := by
  rw [st21]; simp only [v5_30]

lemma v6_22 : F 6 (some ![1, 2]) 3 ![0, 0] = 256 := by
  rw [st22]; simp only [v5_40]

lemma v6_23 : F 6 (some ![1, 2]) 3 ![0, 1] = 1088 := by
  rw [st23]; simp only [v5_41, v5_42, v5_43, v5_44]

lemma v6_24 : F 6 (some ![1, 2]) 3 ![2, 0] = 1088 := by
  rw [st24]; simp only [v5_26, v5_27, v5_28, v5_29]

lemma v6_25 : F 6 (some ![1, 2]) 3 ![2, 1] = 1088 := by
  rw [st25]; simp only [v5_36, v5_37, v5_38, v5_39]

lemma v6_26 : F 6 (some ![2, 0]) 3 ![0, 1] = 1088 := by
  rw [st26]; simp only [v5_41, v5_42, v5_43, v5_44]

lemma v6_27 : F 6 (some ![2, 0]) 3 ![0, 2] = 1088 := by
  rw [st27]; simp only [v5_32, v5_33, v5_34, v5_35]

lemma v6_28 : F 6 (some ![2, 0]) 3 ![1, 1] = 256 := by
  rw [st28]; simp only [v5_45]

lemma v6_29 : F 6 (some ![2, 0]) 3 ![1, 2] = 1088 := by
  rw [st29]; simp only [v5_22, v5_23, v5_24, v5_25]

lemma v6_30 : F 6 (some ![2, 2]) 3 ![2, 2] = 832 := by
  rw [st30]; simp only [v5_46, v5_47, v5_48, v5_49]

lemma v6_31 : F 6 (some ![1, 1]) 2 ![1, 1] = 832 := by
  rw [st31]; simp only [v5_50, v5_51, v5_52, v5_53]

lemma v6_32 : F 6 (some ![0, 2]) 3 ![1, 0] = 1088 := by
  rw [st32]; simp only [v5_54, v5_55, v5_56, v5_57]

lemma v6_33 : F 6 (some ![0, 2]) 3 ![1, 1] = 256 := by
  rw [st33]; simp only [v5_45]

lemma v6_34 : F 6 (some ![0, 2]) 3 ![2, 0] = 1088 := by
  rw [st34]; simp only [v5_26, v5_27, v5_28, v5_29]

lemma v6_35 : F 6 (some ![0, 2]) 3 ![2, 1] = 1088 := by
  rw [st35]; simp only [v5_36, v5_37, v5_38, v5_39]

lemma v6_36 : F 6 (some ![2, 1]) 3 ![0, 0] = 256 := by
  rw [st36]; simp only [v5_40]

lemma v6_37 : F 6 (some ![2, 1]) 3 ![0, 2] = 1088 := by
  rw [st37]; simp only [v5_32, v5_33, v5_34, v5_35]

lemma v6_38 : F 6 (some ![2, 1]) 3 ![1, 0] = 1088 := by
  rw [st38]; simp only [v5_54, v5_55, v5_56, v5_57]

lemma v6_39 : F 6 (some ![2, 1]) 3 ![1, 2] = 1088 := by
  rw [st39]; simp only [v5_22, v5_23, v5_24, v5_25]

lemma v6_40 : F 6 (some ![0, 0]) 3 ![0, 0] = 832 := by
  rw [st40]; simp only [v5_58, v5_59, v5_60, v5_61]

lemma v6_41 : F 6 (some ![0, 1]) 3 ![1, 0] = 1088 := by
  rw [st41]; simp only [v5_54, v5_55, v5_56, v5_57]

lemma v6_42 : F 6 (some ![0, 1]) 3 ![1, 2] = 1088 := by
  rw [st42]; simp only [v5_22, v5_23, v5_24, v5_25]

lemma v6_43 : F 6 (some ![0, 1]) 3 ![2, 0] = 1088 := by
  rw [st43]; simp only [v5_26, v5_27, v5_28, v5_29]

lemma v6_44 : F 6 (some ![0, 1]) 3 ![2, 2] = 256 := by
  rw [st44]; simp only [v5_30]

lemma v6_45 : F 6 (some ![1, 1]) 3 ![1, 1] = 832 := by
  rw [st45]; simp only [v5_62, v5_63, v5_64, v5_65]

lemma v6_46 : F 6 (some ![2, 2]) 3 ![0, 0] = 256 := by
  rw [st46]; simp only [v5_40]

lemma v6_47 : F 6 (some ![2, 2]) 3 ![0, 1] = 1088 := by
  rw [st47]; simp only [v5_41, v5_42, v5_43, v5_44]

lemma v6_48 : F 6 (some ![2, 2]) 3 ![1, 0] = 1088 := by
  rw [st48]; simp only [v5_54, v5_55, v5_56, v5_57]

lemma v6_49 : F 6 (some ![2, 2]) 3 ![1, 1] = 256 := by
  rw [st49]; simp only [v5_45]

lemma v6_50 : F 6 (some ![1, 1]) 2 ![0, 0] = 256 := by
  rw [st50]; simp only [v5_66]

lemma v6_51 : F 6 (some ![1, 1]) 2 ![0, 2] = 1088 := by
  rw [st51]; simp only [v5_32, v5_33, v5_34, v5_35]

lemma v6_52 : F 6 (some ![1, 1]) 2 ![2, 0] = 1088 := by
  rw [st52]; simp only [v5_26, v5_27, v5_28, v5_29]

lemma v6_53 : F 6 (some ![1, 1]) 2 ![2, 2] = 256 := by
  rw [st53]; simp only [v5_30]

lemma v6_54 : F 6 (some ![1, 0]) 3 ![0, 1] = 1088 := by
  rw [st54]; simp only [v5_41, v5_42, v5_43, v5_44]

lemma v6_55 : F 6 (some ![1, 0]) 3 ![0, 2] = 1088 := by
  rw [st55]; simp only [v5_32, v5_33, v5_34, v5_35]

lemma v6_56 : F 6 (some ![1, 0]) 3 ![2, 1] = 1088 := by
  rw [st56]; simp only [v5_36, v5_37, v5_38, v5_39]

lemma v6_57 : F 6 (some ![1, 0]) 3 ![2, 2] = 256 := by
  rw [st57]; simp only [v5_30]

lemma v6_58 : F 6 (some ![0, 0]) 3 ![1, 1] = 256 := by
  rw [st58]; simp only [v5_45]

lemma v6_59 : F 6 (some ![0, 0]) 3 ![1, 2] = 1088 := by
  rw [st59]; simp only [v5_22, v5_23, v5_24, v5_25]

lemma v6_60 : F 6 (some ![0, 0]) 3 ![2, 1] = 1088 := by
  rw [st60]; simp only [v5_36, v5_37, v5_38, v5_39]

lemma v6_61 : F 6 (some ![0, 0]) 3 ![2, 2] = 256 := by
  rw [st61]; simp only [v5_30]

lemma v6_62 : F 6 (some ![1, 1]) 3 ![0, 0] = 256 := by
  rw [st62]; simp only [v5_40]

lemma v6_63 : F 6 (some ![1, 1]) 3 ![0, 2] = 1088 := by
  rw [st63]; simp only [v5_32, v5_33, v5_34, v5_35]

lemma v6_64 : F 6 (some ![1, 1]) 3 ![2, 0] = 1088 := by
  rw [st64]; simp only [v5_26, v5_27, v5_28, v5_29]

lemma v6_65 : F 6 (some ![1, 1]) 3 ![2, 2] = 256 := by
  rw [st65]; simp only [v5_30]

lemma v6_66 : F 6 (some ![0, 0]) 2 ![0, 0] = 832 := by
  rw [st66]; simp only [v5_67, v5_68, v5_69, v5_70]

lemma v6_67 : F 6 (some ![0, 0]) 2 ![1, 1] = 256 := by
  rw [st67]; simp only [v5_31]

lemma v6_68 : F 6 (some ![0, 0]) 2 ![1, 2] = 1088 := by
  rw [st68]; simp only [v5_22, v5_23, v5_24, v5_25]

lemma v6_69 : F 6 (some ![0, 0]) 2 ![2, 1] = 1088 := by
  rw [st69]; simp only [v5_36, v5_37, v5_38, v5_39]

lemma v6_70 : F 6 (some ![0, 0]) 2 ![2, 2] = 256 := by
  rw [st70]; simp only [v5_30]

lemma v7_0 : F 7 none 0 ![0, 0] = 416 := by
  rw [st0]; simp only [v6_9]

lemma v7_1 : F 7 none 0 ![0, 1] = 3520 := by
  rw [st1]; simp only [v6_10, v6_11, v6_12, v6_13]

lemma v7_2 : F 7 none 0 ![0, 2] = 0 := by
  rw [st2]

lemma v7_3 : F 7 none 0 ![1, 0] = 0 := by
  rw [st3]

lemma v7_4 : F 7 none 0 ![1, 1] = 0 := by
  rw [st4]

lemma v7_5 : F 7 none 0 ![1, 2] = 0 := by
  rw [st5]

lemma v7_6 : F 7 none 0 ![2, 0] = 0 := by
  rw [st6]

lemma v7_7 : F 7 none 0 ![2, 1] = 0 := by
  rw [st7]

lemma v7_8 : F 7 none 0 ![2, 2] = 0 := by
  rw [st8]

lemma v7_9 : F 7 (some ![0, 0]) 1 ![0, 0] = 1344 := by
  rw [st9]; simp only [v6_14, v6_15, v6_16, v6_17]

lemma v7_10 : F 7 (some ![0, 1]) 2 ![1, 0] = 3520 := by
  rw [st10]; simp only [v6_18, v6_19, v6_20, v6_21]

lemma v7_11 : F 7 (some ![0, 1]) 2 ![1, 2] = 3520 := by
  rw [st11]; simp only [v6_22, v6_23, v6_24, v6_25]

lemma v7_12 : F 7 (some ![0, 1]) 2 ![2, 0] = 3520 := by
  rw [st12]; simp only [v6_26, v6_27, v6_28, v6_29]

lemma v7_13 : F 7 (some ![0, 1]) 2 ![2, 2] = 832 := by
  rw [st13]; simp only [v6_30]

lemma v7_14 : F 7 (some ![0, 0]) 1 ![1, 1] = 832 := by
  rw [st14]; simp only [v6_31]

lemma v7_15 : F 7 (some ![0, 0]) 1 ![1, 2] = 3520 := by
  rw [st15]; simp only [v6_22, v6_23, v6_24, v6_25]

lemma v7_16 : F 7 (some ![0, 0]) 1 ![2, 1] = 0 := by
  rw [st16]

lemma v7_17 : F 7 (some ![0, 0]) 1 ![2, 2] = 0 := by
  rw [st17]

lemma v7_18 : F 7 (some ![1, 0]) 2 ![0, 1] = 3520 := by
  rw [st18]; simp only [v6_10, v6_11, v6_12, v6_13]

lemma v7_19 : F 7 (some ![1, 0]) 2 ![0, 2] = 3520 := by
  rw [st19]; simp only [v6_32, v6_33, v6_34, v6_35]

lemma v7_20 : F 7 (some ![1, 0]) 2 ![2, 1] = 3520 := by
  rw [st20]; simp only [v6_36, v6_37, v6_38, v6_39]

lemma v7_21 : F 7 (some ![1, 0]) 2 ![2, 2] = 832 := by
  rw [st21]; simp only [v6_30]

lemma v7_22 : F 7 (some ![1, 2]) 3 ![0, 0] = 832 := by
  rw [st22]; simp only [v6_40]

lemma v7_23 : F 7 (some ![1, 2]) 3 ![0, 1] = 3520 := by
  rw [st23]; simp only [v6_41, v6_42, v6_43, v6_44]

lemma v7_24 : F 7 (some ![1, 2]) 3 ![2, 0] = 3520 := by
  rw [st24]; simp only [v6_26, v6_27, v6_28, v6_29]

lemma v7_25 : F 7 (some ![1, 2]) 3 ![2, 1] = 3520 := by
  rw [st25]; simp only [v6_36, v6_37, v6_38, v6_39]

lemma v7_26 : F 7 (some ![2, 0]) 3 ![0, 1] = 3520 := by
  rw [st26]; simp only [v6_41, v6_42, v6_43, v6_44]

lemma v7_27 : F 7 (some ![2, 0]) 3 ![0, 2] = 3520 := by
  rw [st27]; simp only [v6_32, v6_33, v6_34, v6_35]

lemma v7_28 : F 7 (some ![2, 0]) 3 ![1, 1] = 832 := by
  rw [st28]; simp only [v6_45]

lemma v7_29 : F 7 (some ![2, 0]) 3 ![1, 2] = 3520 := by
  rw [st29]; simp only [v6_22, v6_23, v6_24, v6_25]

lemma v7_30 : F 7 (some ![2, 2]) 3 ![2, 2] = 2688 := by
  rw [st30]; simp only [v6_46, v6_47, v6_48, v6_49]

lemma v7_31 : F 7 (some ![1, 1]) 2 ![1, 1] = 2688 := by
  rw [st31]; simp only [v6_50, v6_51, v6_52, v6_53]

lemma v7_32 : F 7 (some ![0, 2]) 3 ![1, 0] = 3520 := by
  rw [st32]; simp only [v6_54, v6_55, v6_56, v6_57]

lemma v7_33 : F 7 (some ![0, 2]) 3 ![1, 1] = 832 := by
  rw [st33]; simp only [v6_45]

lemma v7_34 : F 7 (some ![0, 2]) 3 ![2, 0] = 3520 := by
  rw [st34]; simp only [v6_26, v6_27, v6_28, v6_29]

lemma v7_35 : F 7 (some ![0, 2]) 3 ![2, 1] = 3520 := by
  rw [st35]; simp only [v6_36, v6_37, v6_38, v6_39]

lemma v7_36 : F 7 (some ![2, 1]) 3 ![0, 0] = 832 := by
  rw [st36]; simp only [v6_40]

lemma v7_37 : F 7 (some ![2, 1]) 3 ![0, 2] = 3520 := by
  rw [st37]; simp only [v6_32, v6_33, v6_34, v6_35]

lemma v7_38 : F 7 (some ![2, 1]) 3 ![1, 0] = 3520 := by
  rw [st38]; simp only [v6_54, v6_55, v6_56, v6_57]

lemma v7_39 : F 7 (some ![2, 1]) 3 ![1, 2] = 3520 := by
  rw [st39]; simp only [v6_22, v6_23, v6_24, v6_25]

lemma v7_40 : F 7 (some ![0, 0]) 3 ![0, 0] = 2688 := by
  rw [st40]; simp only [v6_58, v6_59, v6_60, v6_61]

lemma v7_41 : F 7 (some ![0, 1]) 3 ![1, 0] = 3520 := by
  rw [st41]; simp only [v6_54, v6_55, v6_56, v6_57]

lemma v7_42 : F 7 (some ![0, 1]) 3 ![1, 2] = 3520 := by
  rw [st42]; simp only [v6_22, v6_23, v6_24, v6_25]

lemma v7_43 : F 7 (some ![0, 1]) 3 ![2, 0] = 3520 := by
  rw [st43]; simp only [v6_26, v6_27, v6_28, v6_29]

lemma v7_44 : F 7 (some ![0, 1]) 3 ![2, 2] = 832 := by
  rw [st44]; simp only [v6_30]

lemma v7_45 : F 7 (some ![1, 1]) 3 ![1, 1] = 2688 := by
  rw [st45]; simp only [v6_62, v6_63, v6_64, v6_65]

lemma v7_46 : F 7 (some ![2, 2]) 3 ![0, 0] = 832 := by
  rw [st46]; simp only [v6_40]

lemma v7_47 : F 7 (some ![2, 2]) 3 ![0, 1] = 3520 := by
  rw [st47]; simp only [v6_41, v6_42, v6_43, v6_44]

lemma v7_48 : F 7 (some ![2, 2]) 3 ![1, 0] = 3520 := by
  rw [st48]; simp only [v6_54, v6_55, v6_56, v6_57]

lemma v7_49 : F 7 (some ![2, 2]) 3 ![1, 1] = 832 := by
  rw [st49]; simp only [v6_45]

lemma v7_50 : F 7 (some ![1, 1]) 2 ![0, 0] = 832 := by
  rw [st50]; simp only [v6_66]

lemma v7_51 : F 7 (some ![1, 1]) 2 ![0, 2] = 3520 := by
  rw [st51]; simp only [v6_32, v6_33, v6_34, v6_35]

lemma v7_52 : F 7 (some ![1, 1]) 2 ![2, 0] = 3520 := by
  rw [st52]; simp only [v6_26, v6_27, v6_28, v6_29]

lemma v7_53 : F 7 (some ![1, 1]) 2 ![2, 2] = 832 := by
  rw [st53]; simp only [v6_30]

lemma v7_54 : F 7 (some ![1, 0]) 3 ![0, 1] = 3520 := by
  rw [st54]; simp only [v6_41, v6_42, v6_43, v6_44]

lemma v7_55 : F 7 (some ![1, 0]) 3 ![0, 2] = 3520 := by
  rw [st55]; simp only [v6_32, v6_33, v6_34, v6_35]

lemma v7_56 : F 7 (some ![1, 0]) 3 ![2, 1] = 3520 := by
  rw [st56]; simp only [v6_36, v6_37, v6_38, v6_39]

lemma v7_57 : F 7 (some ![1, 0]) 3 ![2, 2] = 832 := by
  rw [st57]; simp only [v6_30]

lemma v7_58 : F 7 (some ![0, 0]) 3 ![1, 1] = 832 := by
  rw [st58]; simp only [v6_45]

lemma v7_59 : F 7 (some ![0, 0]) 3 ![1, 2] = 3520 := by
  rw [st59]; simp only [v6_22, v6_23, v6_24, v6_25]

lemma v7_60 : F 7 (some ![0, 0]) 3 ![2, 1] = 3520 := by
  rw [st60]; simp only [v6_36, v6_37, v6_38, v6_39]

lemma v7_61 : F 7 (some ![0, 0]) 3 ![2, 2] = 832 := by
  rw [st61]; simp only [v6_30]

lemma v7_62 : F 7 (some ![1, 1]) 3 ![0, 0] = 832 := by
  rw [st62]; simp only [v6_40]

lemma v7_63 : F 7 (some ![1, 1]) 3 ![0, 2] = 3520 := by
  rw [st63]; simp only [v6_32, v6_33, v6_34, v6_35]

lemma v7_64 : F 7 (some ![1, 1]) 3 ![2, 0] = 3520 := by
  rw [st64]; simp only [v6_26, v6_27, v6_28, v6_29]

lemma v7_65 : F 7 (some ![1, 1]) 3 ![2, 2] = 832 := by
  rw [st65]; simp only [v6_30]

lemma v7_66 : F 7 (some ![0, 0]) 2 ![0, 0] = 2688 := by
  rw [st66]; simp only [v6_67, v6_68, v6_69, v6_70]

lemma v7_67 : F 7 (some ![0, 0]) 2 ![1, 1] = 832 := by
  rw [st67]; simp only [v6_31]

lemma v7_68 : F 7 (some ![0, 0]) 2 ![1, 2] = 3520 := by
  rw [st68]; simp only [v6_22, v6_23, v6_24, v6_25]

lemma v7_69 : F 7 (some ![0, 0]) 2 ![2, 1] = 3520 := by
  rw [st69]; simp only [v6_36, v6_37, v6_38, v6_39]

lemma v7_70 : F 7 (some ![0, 0]) 2 ![2, 2] = 832 := by
  rw [st70]; simp only [v6_30]

def D (m : ℕ) (p : Option R) (N : ℕ) (r : R) : ℤ := (F (m + 6) p N r : ℤ) - ((0 : ℤ) * (F (m + 5) p N r : ℤ) + (12 : ℤ) * (F (m + 4) p N r : ℤ) + (0 : ℤ) * (F (m + 3) p N r : ℤ) + (-16 : ℤ) * (F (m + 2) p N r : ℤ))

lemma D_succ (m : ℕ) (p : Option R) (N : ℕ) (r : R) : D (m + 1) p N r = if rowOK N r then ∑ s : R,
      (if W p r (some s) then D m (some r) (newN N r) s else 0) else 0 := by
  unfold D
  rw [show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 3 = (m + 3) + 1 by omega, show m + 1 + 4 = (m + 4) + 1 by omega, show m + 1 + 5 = (m + 5) + 1 by omega, show m + 1 + 6 = (m + 6) + 1 by omega]
  rw [F_succ (m + 2), F_succ (m + 3), F_succ (m + 4), F_succ (m + 5), F_succ (m + 6)]
  split_ifs with h
  · push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> push_cast <;> ring
  · simp

lemma d0_0 : D 0 none 0 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v2_0, v3_0, v4_0, v5_0, v6_0]; norm_num

lemma d0_1 : D 0 none 0 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v2_1, v3_1, v4_1, v5_1, v6_1]; norm_num

lemma d0_2 : D 0 none 0 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v2_2, v3_2, v4_2, v5_2, v6_2]; norm_num

lemma d0_3 : D 0 none 0 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v2_3, v3_3, v4_3, v5_3, v6_3]; norm_num

lemma d0_4 : D 0 none 0 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v2_4, v3_4, v4_4, v5_4, v6_4]; norm_num

lemma d0_5 : D 0 none 0 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v2_5, v3_5, v4_5, v5_5, v6_5]; norm_num

lemma d0_6 : D 0 none 0 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v2_6, v3_6, v4_6, v5_6, v6_6]; norm_num

lemma d0_7 : D 0 none 0 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v2_7, v3_7, v4_7, v5_7, v6_7]; norm_num

lemma d0_8 : D 0 none 0 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v2_8, v3_8, v4_8, v5_8, v6_8]; norm_num

lemma d0_9 : D 0 (some ![0, 0]) 1 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v2_9, v3_9, v4_9, v5_9, v6_9]; norm_num

lemma d0_10 : D 0 (some ![0, 1]) 2 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v2_10, v3_10, v4_10, v5_10, v6_10]; norm_num

lemma d0_11 : D 0 (some ![0, 1]) 2 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v2_11, v3_11, v4_11, v5_11, v6_11]; norm_num

lemma d0_12 : D 0 (some ![0, 1]) 2 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v2_12, v3_12, v4_12, v5_12, v6_12]; norm_num

lemma d0_13 : D 0 (some ![0, 1]) 2 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v2_13, v3_13, v4_13, v5_13, v6_13]; norm_num

lemma d0_14 : D 0 (some ![0, 0]) 1 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v2_14, v3_14, v4_14, v5_14, v6_14]; norm_num

lemma d0_15 : D 0 (some ![0, 0]) 1 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v2_15, v3_15, v4_15, v5_15, v6_15]; norm_num

lemma d0_16 : D 0 (some ![0, 0]) 1 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v2_16, v3_16, v4_16, v5_16, v6_16]; norm_num

lemma d0_17 : D 0 (some ![0, 0]) 1 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v2_17, v3_17, v4_17, v5_17, v6_17]; norm_num

lemma d0_18 : D 0 (some ![1, 0]) 2 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v2_18, v3_18, v4_18, v5_18, v6_18]; norm_num

lemma d0_19 : D 0 (some ![1, 0]) 2 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v2_19, v3_19, v4_19, v5_19, v6_19]; norm_num

lemma d0_20 : D 0 (some ![1, 0]) 2 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v2_20, v3_20, v4_20, v5_20, v6_20]; norm_num

lemma d0_21 : D 0 (some ![1, 0]) 2 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v2_21, v3_21, v4_21, v5_21, v6_21]; norm_num

lemma d0_22 : D 0 (some ![1, 2]) 3 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v2_22, v3_22, v4_22, v5_22, v6_22]; norm_num

lemma d0_23 : D 0 (some ![1, 2]) 3 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v2_23, v3_23, v4_23, v5_23, v6_23]; norm_num

lemma d0_24 : D 0 (some ![1, 2]) 3 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v2_24, v3_24, v4_24, v5_24, v6_24]; norm_num

lemma d0_25 : D 0 (some ![1, 2]) 3 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v2_25, v3_25, v4_25, v5_25, v6_25]; norm_num

lemma d0_26 : D 0 (some ![2, 0]) 3 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v2_26, v3_26, v4_26, v5_26, v6_26]; norm_num

lemma d0_27 : D 0 (some ![2, 0]) 3 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v2_27, v3_27, v4_27, v5_27, v6_27]; norm_num

lemma d0_28 : D 0 (some ![2, 0]) 3 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v2_28, v3_28, v4_28, v5_28, v6_28]; norm_num

lemma d0_29 : D 0 (some ![2, 0]) 3 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v2_29, v3_29, v4_29, v5_29, v6_29]; norm_num

lemma d0_30 : D 0 (some ![2, 2]) 3 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v2_30, v3_30, v4_30, v5_30, v6_30]; norm_num

lemma d0_31 : D 0 (some ![1, 1]) 2 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v2_31, v3_31, v4_31, v5_31, v6_31]; norm_num

lemma d0_32 : D 0 (some ![0, 2]) 3 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v2_32, v3_32, v4_32, v5_32, v6_32]; norm_num

lemma d0_33 : D 0 (some ![0, 2]) 3 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v2_33, v3_33, v4_33, v5_33, v6_33]; norm_num

lemma d0_34 : D 0 (some ![0, 2]) 3 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v2_34, v3_34, v4_34, v5_34, v6_34]; norm_num

lemma d0_35 : D 0 (some ![0, 2]) 3 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v2_35, v3_35, v4_35, v5_35, v6_35]; norm_num

lemma d0_36 : D 0 (some ![2, 1]) 3 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v2_36, v3_36, v4_36, v5_36, v6_36]; norm_num

lemma d0_37 : D 0 (some ![2, 1]) 3 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v2_37, v3_37, v4_37, v5_37, v6_37]; norm_num

lemma d0_38 : D 0 (some ![2, 1]) 3 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v2_38, v3_38, v4_38, v5_38, v6_38]; norm_num

lemma d0_39 : D 0 (some ![2, 1]) 3 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v2_39, v3_39, v4_39, v5_39, v6_39]; norm_num

lemma d0_40 : D 0 (some ![0, 0]) 3 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v2_40, v3_40, v4_40, v5_40, v6_40]; norm_num

lemma d0_41 : D 0 (some ![0, 1]) 3 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v2_41, v3_41, v4_41, v5_41, v6_41]; norm_num

lemma d0_42 : D 0 (some ![0, 1]) 3 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v2_42, v3_42, v4_42, v5_42, v6_42]; norm_num

lemma d0_43 : D 0 (some ![0, 1]) 3 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v2_43, v3_43, v4_43, v5_43, v6_43]; norm_num

lemma d0_44 : D 0 (some ![0, 1]) 3 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v2_44, v3_44, v4_44, v5_44, v6_44]; norm_num

lemma d0_45 : D 0 (some ![1, 1]) 3 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v2_45, v3_45, v4_45, v5_45, v6_45]; norm_num

lemma d0_46 : D 0 (some ![2, 2]) 3 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v2_46, v3_46, v4_46, v5_46, v6_46]; norm_num

lemma d0_47 : D 0 (some ![2, 2]) 3 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v2_47, v3_47, v4_47, v5_47, v6_47]; norm_num

lemma d0_48 : D 0 (some ![2, 2]) 3 ![1, 0] = 0 := by
  unfold D; simp only [zero_add, v2_48, v3_48, v4_48, v5_48, v6_48]; norm_num

lemma d0_49 : D 0 (some ![2, 2]) 3 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v2_49, v3_49, v4_49, v5_49, v6_49]; norm_num

lemma d0_50 : D 0 (some ![1, 1]) 2 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v2_50, v3_50, v4_50, v5_50, v6_50]; norm_num

lemma d0_51 : D 0 (some ![1, 1]) 2 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v2_51, v3_51, v4_51, v5_51, v6_51]; norm_num

lemma d0_52 : D 0 (some ![1, 1]) 2 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v2_52, v3_52, v4_52, v5_52, v6_52]; norm_num

lemma d0_53 : D 0 (some ![1, 1]) 2 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v2_53, v3_53, v4_53, v5_53, v6_53]; norm_num

lemma d0_54 : D 0 (some ![1, 0]) 3 ![0, 1] = 0 := by
  unfold D; simp only [zero_add, v2_54, v3_54, v4_54, v5_54, v6_54]; norm_num

lemma d0_55 : D 0 (some ![1, 0]) 3 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v2_55, v3_55, v4_55, v5_55, v6_55]; norm_num

lemma d0_56 : D 0 (some ![1, 0]) 3 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v2_56, v3_56, v4_56, v5_56, v6_56]; norm_num

lemma d0_57 : D 0 (some ![1, 0]) 3 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v2_57, v3_57, v4_57, v5_57, v6_57]; norm_num

lemma d0_58 : D 0 (some ![0, 0]) 3 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v2_58, v3_58, v4_58, v5_58, v6_58]; norm_num

lemma d0_59 : D 0 (some ![0, 0]) 3 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v2_59, v3_59, v4_59, v5_59, v6_59]; norm_num

lemma d0_60 : D 0 (some ![0, 0]) 3 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v2_60, v3_60, v4_60, v5_60, v6_60]; norm_num

lemma d0_61 : D 0 (some ![0, 0]) 3 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v2_61, v3_61, v4_61, v5_61, v6_61]; norm_num

lemma d0_62 : D 0 (some ![1, 1]) 3 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v2_62, v3_62, v4_62, v5_62, v6_62]; norm_num

lemma d0_63 : D 0 (some ![1, 1]) 3 ![0, 2] = 0 := by
  unfold D; simp only [zero_add, v2_63, v3_63, v4_63, v5_63, v6_63]; norm_num

lemma d0_64 : D 0 (some ![1, 1]) 3 ![2, 0] = 0 := by
  unfold D; simp only [zero_add, v2_64, v3_64, v4_64, v5_64, v6_64]; norm_num

lemma d0_65 : D 0 (some ![1, 1]) 3 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v2_65, v3_65, v4_65, v5_65, v6_65]; norm_num

lemma d0_66 : D 0 (some ![0, 0]) 2 ![0, 0] = 0 := by
  unfold D; simp only [zero_add, v2_66, v3_66, v4_66, v5_66, v6_66]; norm_num

lemma d0_67 : D 0 (some ![0, 0]) 2 ![1, 1] = 0 := by
  unfold D; simp only [zero_add, v2_67, v3_67, v4_67, v5_67, v6_67]; norm_num

lemma d0_68 : D 0 (some ![0, 0]) 2 ![1, 2] = 0 := by
  unfold D; simp only [zero_add, v2_68, v3_68, v4_68, v5_68, v6_68]; norm_num

lemma d0_69 : D 0 (some ![0, 0]) 2 ![2, 1] = 0 := by
  unfold D; simp only [zero_add, v2_69, v3_69, v4_69, v5_69, v6_69]; norm_num

lemma d0_70 : D 0 (some ![0, 0]) 2 ![2, 2] = 0 := by
  unfold D; simp only [zero_add, v2_70, v3_70, v4_70, v5_70, v6_70]; norm_num

/-- The reachable states. -/
def LST : List (Option R × ℕ × R) := [(none, 0, ![0, 0]), (none, 0, ![0, 1]), (none, 0, ![0, 2]), (none, 0, ![1, 0]), (none, 0, ![1, 1]), (none, 0, ![1, 2]), (none, 0, ![2, 0]), (none, 0, ![2, 1]), (none, 0, ![2, 2]), ((some ![0, 0]), 1, ![0, 0]), ((some ![0, 1]), 2, ![1, 0]), ((some ![0, 1]), 2, ![1, 2]), ((some ![0, 1]), 2, ![2, 0]), ((some ![0, 1]), 2, ![2, 2]), ((some ![0, 0]), 1, ![1, 1]), ((some ![0, 0]), 1, ![1, 2]), ((some ![0, 0]), 1, ![2, 1]), ((some ![0, 0]), 1, ![2, 2]), ((some ![1, 0]), 2, ![0, 1]), ((some ![1, 0]), 2, ![0, 2]), ((some ![1, 0]), 2, ![2, 1]), ((some ![1, 0]), 2, ![2, 2]), ((some ![1, 2]), 3, ![0, 0]), ((some ![1, 2]), 3, ![0, 1]), ((some ![1, 2]), 3, ![2, 0]), ((some ![1, 2]), 3, ![2, 1]), ((some ![2, 0]), 3, ![0, 1]), ((some ![2, 0]), 3, ![0, 2]), ((some ![2, 0]), 3, ![1, 1]), ((some ![2, 0]), 3, ![1, 2]), ((some ![2, 2]), 3, ![2, 2]), ((some ![1, 1]), 2, ![1, 1]), ((some ![0, 2]), 3, ![1, 0]), ((some ![0, 2]), 3, ![1, 1]), ((some ![0, 2]), 3, ![2, 0]), ((some ![0, 2]), 3, ![2, 1]), ((some ![2, 1]), 3, ![0, 0]), ((some ![2, 1]), 3, ![0, 2]), ((some ![2, 1]), 3, ![1, 0]), ((some ![2, 1]), 3, ![1, 2]), ((some ![0, 0]), 3, ![0, 0]), ((some ![0, 1]), 3, ![1, 0]), ((some ![0, 1]), 3, ![1, 2]), ((some ![0, 1]), 3, ![2, 0]), ((some ![0, 1]), 3, ![2, 2]), ((some ![1, 1]), 3, ![1, 1]), ((some ![2, 2]), 3, ![0, 0]), ((some ![2, 2]), 3, ![0, 1]), ((some ![2, 2]), 3, ![1, 0]), ((some ![2, 2]), 3, ![1, 1]), ((some ![1, 1]), 2, ![0, 0]), ((some ![1, 1]), 2, ![0, 2]), ((some ![1, 1]), 2, ![2, 0]), ((some ![1, 1]), 2, ![2, 2]), ((some ![1, 0]), 3, ![0, 1]), ((some ![1, 0]), 3, ![0, 2]), ((some ![1, 0]), 3, ![2, 1]), ((some ![1, 0]), 3, ![2, 2]), ((some ![0, 0]), 3, ![1, 1]), ((some ![0, 0]), 3, ![1, 2]), ((some ![0, 0]), 3, ![2, 1]), ((some ![0, 0]), 3, ![2, 2]), ((some ![1, 1]), 3, ![0, 0]), ((some ![1, 1]), 3, ![0, 2]), ((some ![1, 1]), 3, ![2, 0]), ((some ![1, 1]), 3, ![2, 2]), ((some ![0, 0]), 2, ![0, 0]), ((some ![0, 0]), 2, ![1, 1]), ((some ![0, 0]), 2, ![1, 2]), ((some ![0, 0]), 2, ![2, 1]), ((some ![0, 0]), 2, ![2, 2])]

lemma closed : ∀ st ∈ LST, ∀ s : R, rowOK st.2.1 st.2.2 → W st.1 st.2.2 (some s) →
    (some st.2.2, newN st.2.1 st.2.2, s) ∈ LST := by
  decide

lemma init_mem : ∀ r : R, (none, 0, r) ∈ LST := by
  decide

lemma D_zero : ∀ st ∈ LST, D 0 st.1 st.2.1 st.2.2 = 0 := by
  simp only [LST, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
  exact ⟨d0_0, d0_1, d0_2, d0_3, d0_4, d0_5, d0_6, d0_7, d0_8, d0_9, d0_10, d0_11, d0_12, d0_13, d0_14, d0_15, d0_16, d0_17, d0_18, d0_19, d0_20, d0_21, d0_22, d0_23, d0_24, d0_25, d0_26, d0_27, d0_28, d0_29, d0_30, d0_31, d0_32, d0_33, d0_34, d0_35, d0_36, d0_37, d0_38, d0_39, d0_40, d0_41, d0_42, d0_43, d0_44, d0_45, d0_46, d0_47, d0_48, d0_49, d0_50, d0_51, d0_52, d0_53, d0_54, d0_55, d0_56, d0_57, d0_58, d0_59, d0_60, d0_61, d0_62, d0_63, d0_64, d0_65, d0_66, d0_67, d0_68, d0_69, d0_70⟩

lemma D_all (m : ℕ) : ∀ st ∈ LST, D m st.1 st.2.1 st.2.2 = 0 := by
  induction m with
  | zero => exact D_zero
  | succ m ih =>
    intro st hst
    rw [D_succ]
    split_ifs with h
    · refine Finset.sum_eq_zero fun s _ => ?_
      split_ifs with h2
      · exact ih _ (closed st hst s h h2)
      · rfl
    · rfl

theorem a_rec (m : ℕ) : (a (m + 4) : ℤ) = 12 * (a (m + 3) : ℤ) + (-16) * (a (m + 2) : ℤ) := by
  rw [show m + 4 = (m + 3) + 1 from rfl, show m + 3 = (m + 2) + 1 from rfl, show m + 2 = (m + 1) + 1 from rfl,
    a_eq, a_eq, a_eq]
  push_cast
  have hf : ∀ r, (F (2 * (m + 3) + 1) none 0 r : ℤ) =
      12 * (F (2 * (m + 2) + 1) none 0 r : ℤ) + (-16) * (F (2 * (m + 1) + 1) none 0 r : ℤ) := fun r => by
    have := D_all (2 * m + 1) (none, 0, r) (init_mem r)
    unfold D at this
    simp only at this
    rw [show 2 * (m + 3) + 1 = 2 * m + 1 + 6 by ring, show 2 * (m + 2) + 1 = 2 * m + 1 + 4 by ring,
      show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring]
    linarith
  simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma a1 : a 1 = 4 := by
  rw [show 1 = 0 + 1 by rfl, a_eq, show 2 * 0 + 1 = 1 by rfl, sumL]; simp only [v1_0, v1_1, v1_2, v1_3, v1_4, v1_5, v1_6, v1_7, v1_8]

lemma a2 : a 2 = 36 := by
  rw [show 2 = 1 + 1 by rfl, a_eq, show 2 * 1 + 1 = 3 by rfl, sumL]; simp only [v3_0, v3_1, v3_2, v3_3, v3_4, v3_5, v3_6, v3_7, v3_8]

lemma a3 : a 3 = 376 := by
  rw [show 3 = 2 + 1 by rfl, a_eq, show 2 * 2 + 1 = 5 by rfl, sumL]; simp only [v5_0, v5_1, v5_2, v5_3, v5_4, v5_5, v5_6, v5_7, v5_8]

lemma a4 : a 4 = 3936 := by
  rw [show 4 = 3 + 1 by rfl, a_eq, show 2 * 3 + 1 = 7 by rfl, sumL]; simp only [v7_0, v7_1, v7_2, v7_3, v7_4, v7_5, v7_6, v7_7, v7_8]

lemma hs : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma dv (x : ℝ) : x / (16 * √5) = x * √5 / 80 := by
  have hp : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (-16 * x) * hs

lemma a_rec_at (m : ℕ) : (a (m + 4) : ℤ) = (12 : ℤ) * (a (m + 3) : ℤ) + (-16 : ℤ) * (a (m + 2) : ℤ) := a_rec m

noncomputable def S (n : ℕ) : ℝ := ((6 - 2 * Real.sqrt 5) ^ n * (-5 + 3 * Real.sqrt 5) +
    (2 * (3 + Real.sqrt 5)) ^ n * (5 + 3 * Real.sqrt 5)) / (16 * Real.sqrt 5)

lemma S_rec (n : ℕ) : S (n + 2) = (12 : ℝ) * S (n + 1) + (-16 : ℝ) * S (n + 0) := by
  unfold S
  simp only [dv]
  linear_combination (3*((6 - 2 * √5) ^ n)*(√5)^2/20 - ((6 - 2 * √5) ^ n)*(√5)/4 + 3*((2 * (3 + √5)) ^ n)*(√5)^2/20 + ((2 * (3 + √5)) ^ n)*(√5)/4) * hs

lemma S2 : S 2 = 36 := by
  unfold S; simp only [dv]; linear_combination (3*(√5)^2/10 + 36/5) * hs

lemma S3 : S 3 = 376 := by
  unfold S; simp only [dv]; linear_combination (32*(√5)^2/5 + 376/5) * hs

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
      (1 - 12 * X + 16 * X ^ 2) = 4 * X * (1 - X) * (1 - 2 * X) ∧
    ∀ n : ℕ, 1 < n → (a n : ℝ) =
      ((6 - 2 * Real.sqrt 5) ^ n * (-5 + 3 * Real.sqrt 5) +
        (2 * (3 + Real.sqrt 5)) ^ n * (5 + 3 * Real.sqrt 5)) / (16 * Real.sqrt 5) := by
  refine ⟨?_, fun n hn => binet n hn⟩
  set b := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hb
  have hL : b * (1 - 12 * X + 16 * X ^ 2) = b + C (-12 : ℚ) * (b * X ^ 1) + C (16 : ℚ) * (b * X ^ 2) := by
    simp only [map_neg, map_ofNat]; ring
  have hR : (4 * X * (1 - X) * (1 - 2 * X) : PowerSeries ℚ) = C (4 : ℚ) * X ^ 1 + C (-12 : ℚ) * X ^ 2 + C (8 : ℚ) * X ^ 3 := by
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

end OMA.P_oeis_a198638

theorem OMA.solution : type_of% @OMA.S_oeis_a198638.main := OMA.P_oeis_a198638.full
