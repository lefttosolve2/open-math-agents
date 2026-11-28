import OMAStatements.S_oeis_a220030

/-!
Proof of Hardin's quintic and of Barker's g.f. and recurrence for A220030 (the number of n X 6
arrays of minima over horizontal and diagonal neighbours of sorted 0..1 n X 6 arrays).

Outline.
* A sorted array is a staircase: a one has ones below it in its column (`col_up`) and ones to
  its left in its row (`row_prefix`). So `A = stairArr m` for a monotone `m : Fin n → Fin 7`,
  `m i` being the number of ones of row `i` (`sorted_stairArr`); every staircase of a monotone
  `m` is sorted (`stairArr_sorted`), and `stairArr` is injective.
* The array of minima of `stairArr m` is `stairArr (psiT 6 m)` (`minArr_stairArr`): row `i`
  keeps `step (m (i - 1)) (m i) = min (m (i - 1) + 1) (fv (m i))` ones, where
  `fv = (0, 0, 1, 2, 3, 4, 6)` is the effect of the right neighbour (the neighbour below and to
  the right adds nothing, rows being nondecreasing downwards), `m (i - 1) + 1` is the effect of
  the neighbour above and to the left, and the row above the top one counts as full. Hence
  `a n` counts the words `psiT 6 m`, `m` monotone.
* Those words are the ones accepted by an 11-state automaton reading the rows from the top; a
  state is the set of values of the last `m i` still possible (`allowed`; state 10 is the empty
  set). `autNext_spec` and `autStart_spec` check its tables against the definition. Removing the
  first letter gives `accCount (L + 1) q = Sum_c accCount L (autNext q c)` and
  `a (L + 1) = Sum_c accCount L (autStart c)`.
* For `L ≥ 1`, `120 * accCount L q` is a quintic in `L` (`statePoly`), by induction on `L` from
  the coefficient identities `step_facts` and the values at `L = 1`. Summing over the first
  letter gives `120 a(L + 1) = L^5 + 20 L^4 + 95 L^3 + 400 L^2 + 1044 L + 240` for `L ≥ 1`,
  which is Hardin's formula for `n = L + 1 > 1`. The g.f. and the recurrence follow from it and
  from `a 1 = 6`.
* `controls` proves the entry's first seven terms 6, 15, 42, 95, 192, 358, 626.
-/

namespace OMA.Helpers

open OMA.S_oeis_a220030 Finset

theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

theorem fin2_lt : ∀ x y : Fin 2, x < y ↔ x = 0 ∧ y = 1 := by decide

theorem fin2_one_le : ∀ x : Fin 2, 1 ≤ x ↔ x = 1 := by decide

theorem fin2_ne : (0 : Fin 2) ≠ 1 := by decide

theorem fin2_val_le : ∀ x y : Fin 2, (x = 1 → y = 1) → x.val ≤ y.val := by decide

theorem lex_lt_iff' {m : ℕ} (x y : Fin m → Fin 2) :
    toLex x < toLex y ↔ ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i := Iff.rfl

/-- In a sorted array, a one in column `j` has ones below it. -/
theorem col_up {n : ℕ} {A : Fin n → Fin 6 → Fin 2} (hA : Sorted A) :
    ∀ (j : Fin 6) (i i' : Fin n), i < i' → A i j = 1 → A i' j = 1 := by
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  intro i i' hii' hij
  by_contra hne
  have h0 : A i' j = 0 := (fin2_cases _).resolve_right hne
  have hrow : toLex (A i) ≤ toLex (A i') := hA.1 hii'.le
  have hne' : A i ≠ A i' := by
    intro h
    rw [h, h0] at hij
    exact fin2_ne hij
  obtain ⟨j0, hj0eq, hj0lt⟩ :=
    (lex_lt_iff' _ _).mp (lt_of_le_of_ne hrow (fun h => hne' (toLex_inj.mp h)))
  have hA0 : A i j0 = 0 ∧ A i' j0 = 1 := (fin2_lt _ _).mp hj0lt
  have hj0j : j0 < j := by
    rcases lt_trichotomy j0 j with h | h | h
    · exact h
    · subst h
      rw [hij] at hA0
      exact absurd hA0.1.symm fin2_ne
    · have : A i j = A i' j := hj0eq j h
      rw [hij, h0] at this
      exact absurd this.symm fin2_ne
  have hcol : toLex (fun l => A l j) ≤ toLex (fun l => A l j0) := hA.2 hj0j.le
  have hne2 : (fun l => A l j) ≠ (fun l => A l j0) := by
    intro h
    have : A i j = A i j0 := congrFun h i
    rw [hij, hA0.1] at this
    exact fin2_ne this.symm
  obtain ⟨i1, hi1eq, hi1lt⟩ :=
    (lex_lt_iff' _ _).mp (lt_of_le_of_ne hcol (fun h => hne2 (toLex_inj.mp h)))
  have hB : A i1 j = 0 ∧ A i1 j0 = 1 := (fin2_lt _ _).mp hi1lt
  have hi1i : i1 < i := by
    rcases lt_trichotomy i1 i with h | h | h
    · exact h
    · subst h
      rw [hij] at hB
      exact (fin2_ne hB.1.symm).elim
    · have : A i j = A i j0 := hi1eq i h
      rw [hij, hA0.1] at this
      exact (fin2_ne this.symm).elim
  have := ih j0 hj0j i1 i hi1i hB.2
  rw [hA0.1] at this
  exact fin2_ne this

/-- In a sorted array, a one in column `j` has ones to its left. -/
theorem row_prefix {n : ℕ} {A : Fin n → Fin 6 → Fin 2} (hA : Sorted A) :
    ∀ (i : Fin n) (j j' : Fin 6), j' < j → A i j = 1 → A i j' = 1 := by
  intro i j j' hjj' hij
  by_contra hne
  have h0 : A i j' = 0 := (fin2_cases _).resolve_right hne
  have hcol : toLex (fun l => A l j) ≤ toLex (fun l => A l j') := hA.2 hjj'.le
  have hne2 : (fun l => A l j) ≠ (fun l => A l j') := by
    intro h
    have : A i j = A i j' := congrFun h i
    rw [hij, h0] at this
    exact fin2_ne this.symm
  obtain ⟨i1, hi1eq, hi1lt⟩ :=
    (lex_lt_iff' _ _).mp (lt_of_le_of_ne hcol (fun h => hne2 (toLex_inj.mp h)))
  have hB : A i1 j = 0 ∧ A i1 j' = 1 := (fin2_lt _ _).mp hi1lt
  have hi1i : i1 < i := by
    rcases lt_trichotomy i1 i with h | h | h
    · exact h
    · subst h
      rw [hij] at hB
      exact (fin2_ne hB.1.symm).elim
    · have : A i j = A i j' := hi1eq i h
      rw [hij, h0] at this
      exact (fin2_ne this.symm).elim
  have := col_up hA j' i1 i hi1i hB.2
  rw [h0] at this
  exact fin2_ne this

/-- The staircase array: row `i` has ones exactly in its first `m i` columns. -/
def stairArr {n : ℕ} (m : Fin n → Fin 7) : Fin n → Fin 6 → Fin 2 :=
  fun i j => if j.val < (m i).val then 1 else 0

/-- The number of ones of a row. -/
def rowOnes (r : Fin 6 → Fin 2) : Fin 7 :=
  ⟨(r 0).val + (r 1).val + (r 2).val + (r 3).val + (r 4).val + (r 5).val, by
    have := (r 0).isLt; have := (r 1).isLt; have := (r 2).isLt; have := (r 3).isLt
    have := (r 4).isLt; have := (r 5).isLt; omega⟩

theorem row_stairArr : ∀ r : Fin 6 → Fin 2,
    (∀ j j' : Fin 6, j' < j → r j = 1 → r j' = 1) →
      ∀ j : Fin 6, r j = if j.val < (rowOnes r).val then 1 else 0 := by
  decide +kernel

theorem rowOnes_mono (r r' : Fin 6 → Fin 2) (h : ∀ j, r j = 1 → r' j = 1) :
    rowOnes r ≤ rowOnes r' := by
  have h0 := fin2_val_le _ _ (h 0)
  have h1 := fin2_val_le _ _ (h 1)
  have h2 := fin2_val_le _ _ (h 2)
  have h3 := fin2_val_le _ _ (h 3)
  have h4 := fin2_val_le _ _ (h 4)
  have h5 := fin2_val_le _ _ (h 5)
  show (r 0).val + (r 1).val + (r 2).val + (r 3).val + (r 4).val + (r 5).val ≤
    (r' 0).val + (r' 1).val + (r' 2).val + (r' 3).val + (r' 4).val + (r' 5).val
  omega

theorem sorted_stairArr {n : ℕ} {A : Fin n → Fin 6 → Fin 2} (hA : Sorted A) :
    ∃ m : Fin n → Fin 7, Monotone m ∧ A = stairArr m := by
  refine ⟨fun i => rowOnes (A i), ?_, ?_⟩
  · intro i i' h
    rcases h.lt_or_eq with h | h
    · exact rowOnes_mono _ _ (fun j => col_up hA j i i' h)
    · rw [h]
  · funext i j
    exact row_stairArr (A i) (row_prefix hA i) j

theorem stairArr_sorted {n : ℕ} {m : Fin n → Fin 7} (hm : Monotone m) :
    Sorted (stairArr m) := by
  constructor
  · intro i i' h
    show toLex (stairArr m i) ≤ toLex (stairArr m i')
    apply Pi.toLex_monotone
    intro j
    have := Fin.le_def.mp (hm h)
    simp only [stairArr]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact Fin.zero_le _
    · exact le_rfl
  · intro j j' h
    show toLex (fun i => stairArr m i j') ≤ toLex (fun i => stairArr m i j)
    apply Pi.toLex_monotone
    intro i
    have := Fin.le_def.mp h
    simp only [stairArr]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact Fin.zero_le _
    · exact le_rfl

theorem stairArr_injective : ∀ x y : Fin 7,
    (∀ j : Fin 6, (if j.val < x.val then (1 : Fin 2) else 0) =
      (if j.val < y.val then (1 : Fin 2) else 0)) → x = y := by
  decide +kernel

theorem stairArr_inj {n : ℕ} {m m' : Fin n → Fin 7} (h : stairArr m = stairArr m') :
    m = m' := by
  funext i
  exact stairArr_injective (m i) (m' i) (fun j => congrFun (congrFun h i) j)

/-- A row with `x` leading ones keeps `fv x` ones when each entry is replaced by the minimum of
itself and its left and right neighbours. -/
def fv : Fin 7 → Fin 7 := ![0, 0, 1, 2, 3, 4, 6]

theorem fv_spec : ∀ (x : Fin 7) (j : Fin 6),
    j.val < (fv x).val ↔ (j.val < x.val ∧ (j.val = 5 ∨ j.val + 1 < x.val)) := by
  decide +kernel


/-- The number of ones kept by a row with `s` leading ones below a row with `t` leading ones:
`min (t + 1) (fv s)`. -/
def step (t s : Fin 7) : Fin 7 :=
  ⟨min (t.val + 1) (fv s).val, lt_of_le_of_lt (Nat.min_le_right _ _) (fv s).isLt⟩

theorem step_spec : ∀ (t s : Fin 7) (j : Fin 6),
    j.val < (step t s).val ↔
      (j.val < t.val + 1 ∧ j.val < s.val ∧ (j.val = 5 ∨ j.val + 1 < s.val)) := by
  decide +kernel

/-- The staircase of minima: row `i` keeps `step (m (i - 1)) (m i)` ones, where the row above
row 0 is given the length `t`. -/
def psiT {n : ℕ} (t : Fin 7) (m : Fin n → Fin 7) (i : Fin n) : Fin 7 :=
  step ((Fin.cons t m : Fin (n + 1) → Fin 7) (Fin.castSucc i)) (m i)

theorem isNbr_iff {n : ℕ} (p q : Fin n × Fin 6) : IsNbr p q ↔
    (((q.1 : ℤ) - p.1 = 0 ∧ (q.2 : ℤ) - p.2 = 0) ∨ ((q.1 : ℤ) - p.1 = 0 ∧ (q.2 : ℤ) - p.2 = 1) ∨
     ((q.1 : ℤ) - p.1 = 0 ∧ (q.2 : ℤ) - p.2 = -1) ∨ ((q.1 : ℤ) - p.1 = 1 ∧ (q.2 : ℤ) - p.2 = 1) ∨
     ((q.1 : ℤ) - p.1 = -1 ∧ (q.2 : ℤ) - p.2 = -1)) := by
  unfold IsNbr
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]

theorem isNbr_nat {n : ℕ} (p q : Fin n × Fin 6) : IsNbr p q ↔
    ((q.1.val = p.1.val ∧ q.2.val = p.2.val) ∨ (q.1.val = p.1.val ∧ q.2.val = p.2.val + 1) ∨
     (q.1.val = p.1.val ∧ q.2.val + 1 = p.2.val) ∨
     (q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val + 1) ∨
     (q.1.val + 1 = p.1.val ∧ q.2.val + 1 = p.2.val)) := by
  rw [isNbr_iff]
  omega

theorem minNbr_eq_one {n : ℕ} (A : Fin n → Fin 6 → Fin 2) (p : Fin n × Fin 6) :
    minNbr A p = 1 ↔ ∀ q : Fin n × Fin 6, IsNbr p q → A q.1 q.2 = 1 := by
  unfold minNbr
  rw [← fin2_one_le, Finset.le_inf_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fin2_one_le]

theorem stairArr_eq_one {n : ℕ} (m : Fin n → Fin 7) (i : Fin n) (j : Fin 6) :
    stairArr m i j = 1 ↔ j.val < (m i).val := by
  unfold stairArr
  split_ifs with h
  · simp [h]
  · simp [h]

theorem erode_iff {n : ℕ} {m : Fin n → Fin 7} (hm : Monotone m) (i : Fin n) (j : Fin 6) :
    (∀ q : Fin n × Fin 6, IsNbr (i, j) q → q.2.val < (m q.1).val) ↔
      j.val < (psiT 6 m i).val := by
  have hjlt := j.isLt
  have hilt := i.isLt
  unfold psiT
  rw [step_spec]
  constructor
  · intro h
    have hself : j.val < (m i).val := h (i, j) ((isNbr_nat _ _).mpr (Or.inl ⟨rfl, rfl⟩))
    have hright : j.val = 5 ∨ j.val + 1 < (m i).val := by
      by_cases h5 : j.val = 5
      · exact Or.inl h5
      · right
        exact h (i, ⟨j.val + 1, by omega⟩) ((isNbr_nat _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    refine ⟨?_, hself, hright⟩
    by_cases hi : i.val = 0
    · have h0 : (Fin.castSucc i : Fin (n + 1)) = 0 := Fin.ext (by simp [hi])
      rw [h0, Fin.cons_zero]
      show j.val < 6 + 1
      omega
    · by_cases hj : j.val = 0
      · omega
      · have hi1 : i.val - 1 < n := by omega
        have hj1 : j.val - 1 < 6 := by omega
        have hp : j.val - 1 < (m ⟨i.val - 1, hi1⟩).val :=
          h (⟨i.val - 1, hi1⟩, ⟨j.val - 1, hj1⟩)
            ((isNbr_nat _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by show i.val - 1 + 1 = i.val; omega, by show j.val - 1 + 1 = j.val; omega⟩)))))
        have hs : (Fin.castSucc i : Fin (n + 1)) = Fin.succ ⟨i.val - 1, hi1⟩ :=
          Fin.ext (by simp; omega)
        rw [hs, Fin.cons_succ]
        omega
  · rintro ⟨hprev, hself, hright⟩ ⟨q1, q2⟩ hq
    have hq2 := q2.isLt
    have hq' := (isNbr_nat (i, j) (q1, q2)).mp hq
    show q2.val < (m q1).val
    have hq'' : (q1.val = i.val ∧ q2.val = j.val) ∨ (q1.val = i.val ∧ q2.val = j.val + 1) ∨
        (q1.val = i.val ∧ q2.val + 1 = j.val) ∨ (q1.val = i.val + 1 ∧ q2.val = j.val + 1) ∨
        (q1.val + 1 = i.val ∧ q2.val + 1 = j.val) := hq'
    rcases hq'' with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have e : q1 = i := Fin.ext e1
      rw [e]
      omega
    · have e : q1 = i := Fin.ext e1
      rw [e]
      omega
    · have e : q1 = i := Fin.ext e1
      rw [e]
      omega
    · have hle : m i ≤ m q1 := hm (Fin.le_def.mpr (by omega))
      have := Fin.le_def.mp hle
      omega
    · have hs : (Fin.castSucc i : Fin (n + 1)) = Fin.succ q1 := Fin.ext (by simp; omega)
      rw [hs, Fin.cons_succ] at hprev
      omega

theorem minArr_stairArr {n : ℕ} {m : Fin n → Fin 7} (hm : Monotone m) :
    (fun i j => minNbr (stairArr m) (i, j)) = stairArr (psiT 6 m) := by
  funext i j
  have key : minNbr (stairArr m) (i, j) = 1 ↔ stairArr (psiT 6 m) i j = 1 := by
    rw [minNbr_eq_one, stairArr_eq_one, ← erode_iff hm]
    simp only [stairArr_eq_one]
  rcases fin2_cases (minNbr (stairArr m) (i, j)) with h | h <;>
    rcases fin2_cases (stairArr (psiT 6 m) i j) with h' | h'
  · rw [h, h']
  · rw [h'] at key
    rw [key.mpr rfl] at h
    exact absurd h.symm fin2_ne
  · rw [h] at key
    rw [key.mp rfl] at h'
    exact absurd h' fin2_ne.symm
  · rw [h, h']

theorem psiT_cons {L : ℕ} (t s : Fin 7) (m : Fin L → Fin 7) :
    psiT t (Fin.cons s m : Fin (L + 1) → Fin 7) = Fin.cons (step t s) (psiT s m) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [psiT]
  | succ k => simp only [psiT, Fin.cons_succ, Fin.castSucc_succ]

theorem mono_cons {β : Type*} [Preorder β] {n : ℕ} (x : β) (f : Fin n → β) :
    Monotone (Fin.cons x f : Fin (n + 1) → β) ↔ (∀ i, x ≤ f i) ∧ Monotone f := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simpa using h (Fin.zero_le i.succ)
    · simpa using h (Fin.succ_le_succ_iff.mpr hij)
  · rintro ⟨h1, h2⟩ i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j => simpa using h1 j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j => simpa using h2 (Fin.succ_le_succ_iff.mp hij)

theorem mono_cons2 {L : ℕ} (t s : Fin 7) (m : Fin L → Fin 7) :
    Monotone (Fin.cons t (Fin.cons s m : Fin (L + 1) → Fin 7) : Fin (L + 2) → Fin 7) ↔
      t ≤ s ∧ Monotone (Fin.cons s m : Fin (L + 1) → Fin 7) := by
  rw [mono_cons]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa using h1 0, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, h2⟩
    have := h2 (Fin.zero_le i)
    rw [Fin.cons_zero] at this
    exact le_trans h1 this


/-- The states of the automaton: the set of lengths the last row read may have. State 10 is the
empty set. -/
def allowed : Fin 11 → Fin 7 → Bool := ![
  ![true, true, false, false, false, false, false],
  ![false, false, true, false, false, false, false],
  ![false, false, false, true, false, false, false],
  ![false, false, false, false, true, false, false],
  ![false, false, false, false, false, true, false],
  ![false, false, false, false, false, false, true],
  ![false, false, true, true, true, true, true],
  ![false, false, false, true, true, true, true],
  ![false, false, false, false, true, true, true],
  ![false, false, false, false, false, true, true],
  ![false, false, false, false, false, false, false]]

/-- The transitions of the automaton. -/
def autNext : Fin 11 → Fin 7 → Fin 11 := ![
  ![0, 6, 7, 10, 10, 10, 10],
  ![10, 1, 2, 8, 10, 10, 10],
  ![10, 10, 2, 3, 9, 10, 10],
  ![10, 10, 10, 3, 4, 5, 10],
  ![10, 10, 10, 10, 4, 10, 5],
  ![10, 10, 10, 10, 10, 10, 5],
  ![10, 1, 2, 8, 9, 5, 5],
  ![10, 10, 2, 3, 9, 5, 5],
  ![10, 10, 10, 3, 4, 5, 5],
  ![10, 10, 10, 10, 4, 10, 5],
  ![10, 10, 10, 10, 10, 10, 10]]

/-- The state after the first letter. -/
def autStart : Fin 7 → Fin 11 := ![0, 1, 2, 3, 4, 10, 5]

theorem autNext_spec : ∀ (q : Fin 11) (c s : Fin 7),
    allowed (autNext q c) s = true ↔
      ∃ t, allowed q t = true ∧ t ≤ s ∧ step t s = c := by
  decide +kernel

theorem autStart_spec : ∀ c s : Fin 7, allowed (autStart c) s = true ↔ step 6 s = c := by
  decide +kernel

theorem nonempty_spec : ∀ q : Fin 11, (∃ t, allowed q t = true) ↔ q ≠ 10 := by
  decide +kernel

/-- `w` is the word of minima of some monotone continuation of a row length allowed by the
state `q`. -/
def Accepts {L : ℕ} (q : Fin 11) (w : Fin L → Fin 7) : Prop :=
  ∃ t, allowed q t = true ∧
    ∃ m : Fin L → Fin 7, Monotone (Fin.cons t m : Fin (L + 1) → Fin 7) ∧ psiT t m = w

theorem accepts_cons {L : ℕ} (q : Fin 11) (c : Fin 7) (w : Fin L → Fin 7) :
    Accepts q (Fin.cons c w : Fin (L + 1) → Fin 7) ↔ Accepts (autNext q c) w := by
  unfold Accepts
  constructor
  · rintro ⟨t, ht, m, hmono, hpsi⟩
    rw [← Fin.cons_self_tail m] at hmono hpsi
    rw [psiT_cons, Fin.cons_inj] at hpsi
    rw [mono_cons2] at hmono
    exact ⟨m 0, (autNext_spec q c (m 0)).mpr ⟨t, ht, hmono.1, hpsi.1⟩, Fin.tail m, hmono.2,
      hpsi.2⟩
  · rintro ⟨s, hs, m', hmono, hpsi⟩
    obtain ⟨t, ht, hts, hc⟩ := (autNext_spec q c s).mp hs
    refine ⟨t, ht, Fin.cons s m', (mono_cons2 t s m').mpr ⟨hts, hmono⟩, ?_⟩
    rw [psiT_cons, hc, hpsi]

theorem accepts_nil (q : Fin 11) (w : Fin 0 → Fin 7) : Accepts q w ↔ q ≠ 10 := by
  rw [← nonempty_spec]
  unfold Accepts
  constructor
  · rintro ⟨t, ht, -⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, ht, w, ?_, funext (fun i => Fin.elim0 i)⟩
    intro x y _
    have hx := x.isLt
    have hy := y.isLt
    rw [show x = y from Fin.ext (by omega)]

theorem image_iff {L : ℕ} (b : Fin (L + 1) → Fin 7) :
    (∃ m : Fin (L + 1) → Fin 7, Monotone m ∧ psiT 6 m = b) ↔
      Accepts (autStart (b 0)) (Fin.tail b) := by
  constructor
  · rintro ⟨m, hmono, hpsi⟩
    rw [← Fin.cons_self_tail m] at hmono hpsi
    rw [← Fin.cons_self_tail b, psiT_cons, Fin.cons_inj] at hpsi
    exact ⟨m 0, (autStart_spec _ _).mpr hpsi.1, Fin.tail m, hmono, hpsi.2⟩
  · rintro ⟨s, hs, m', hmono, hpsi⟩
    refine ⟨Fin.cons s m', hmono, ?_⟩
    rw [psiT_cons, hpsi, (autStart_spec _ _).mp hs, Fin.cons_self_tail]

/-- The number of words of length `L` accepted from the state `q`. -/
noncomputable def accCount (L : ℕ) (q : Fin 11) : ℕ := by
  classical
  exact ∑ w : Fin L → Fin 7, if Accepts q w then 1 else 0

theorem accCount_zero (q : Fin 11) : accCount 0 q = if q = 10 then 0 else 1 := by
  classical
  unfold accCount
  rw [Fintype.sum_unique]
  by_cases h : q = 10
  · rw [if_pos h, if_neg]
    rw [accepts_nil]
    exact fun h' => h' h
  · rw [if_neg h, if_pos]
    rw [accepts_nil]
    exact h

theorem accCount_succ (L : ℕ) (q : Fin 11) :
    accCount (L + 1) q = ∑ c : Fin 7, accCount L (autNext q c) := by
  classical
  unfold accCount
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 7).symm _
    (fun x => if Accepts q (Fin.cons x.1 x.2 : Fin (L + 1) → Fin 7) then 1 else 0)
    (fun w => by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => ?_
  exact if_congr (accepts_cons q c w) rfl rfl

theorem a_succ (L : ℕ) : a (L + 1) = ∑ c : Fin 7, accCount L (autStart c) := by
  classical
  have hinj : Function.Injective
      (stairArr : (Fin (L + 1) → Fin 7) → Fin (L + 1) → Fin 6 → Fin 2) :=
    fun _ _ h => stairArr_inj h
  have hfin : (Finset.univ.filter (fun A : Fin (L + 1) → Fin 6 → Fin 2 => Sorted A)).image
      (fun A => fun i j => minNbr A (i, j)) =
      ((Finset.univ : Finset (Fin (L + 1) → Fin 7)).filter
        (fun b => ∃ m, Monotone m ∧ psiT 6 m = b)).image stairArr := by
    apply Finset.ext
    intro B
    constructor
    · intro h
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨m, hm, rfl⟩ := sorted_stairArr (Finset.mem_filter.mp hA).2
      exact Finset.mem_image.mpr ⟨psiT 6 m,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, hm, rfl⟩, (minArr_stairArr hm).symm⟩
    · intro h
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨m, hm, rfl⟩ := (Finset.mem_filter.mp hb).2
      exact Finset.mem_image.mpr ⟨stairArr m,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, stairArr_sorted hm⟩, minArr_stairArr hm⟩
  have h1 : a (L + 1) = ((Finset.univ : Finset (Fin (L + 1) → Fin 7)).filter
      (fun b => ∃ m, Monotone m ∧ psiT 6 m = b)).card := by
    unfold a
    rw [← Finset.card_image_of_injective _ hinj]
    exact congrArg Finset.card hfin
  rw [h1, Finset.card_filter]
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 7).symm _
    (fun x => if Accepts (autStart x.1) x.2 then 1 else 0)
    (fun b => by
      simp only [Fin.consEquiv, Equiv.coe_fn_symm_mk]
      exact if_congr (image_iff b) rfl rfl), Fintype.sum_prod_type]
  rfl

/-- The same counts, by the recursion of the automaton. -/
def wordCount : ℕ → Fin 11 → ℕ
  | 0, q => if q = 10 then 0 else 1
  | L + 1, q => ∑ c : Fin 7, wordCount L (autNext q c)

theorem accCount_eq (L : ℕ) : ∀ q, accCount L q = wordCount L q := by
  induction L with
  | zero => intro q; rw [accCount_zero]; rfl
  | succ L ih => intro q; rw [accCount_succ]; simp only [wordCount, ih]

/-- Coefficient of `L ^ 5` in 120 times the number of words of length `L ≥ 1` accepted from
each state. -/
def cf5 : Fin 11 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Coefficient of `L ^ 4`. -/
def cf4 : Fin 11 → ℤ := ![15, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0]

/-- Coefficient of `L ^ 3`. -/
def cf3 : Fin 11 → ℤ := ![25, 50, 20, 0, 0, 0, 50, 20, 0, 0, 0]

/-- Coefficient of `L ^ 2`. -/
def cf2 : Fin 11 → ℤ := ![165, 55, 120, 60, 0, 0, 55, 120, 60, 0, 0]

/-- Coefficient of `L`. -/
def cf1 : Fin 11 → ℤ := ![394, 250, 100, 180, 120, 0, 370, 100, 180, 120, 0]

/-- Constant coefficient. -/
def cf0 : Fin 11 → ℤ := ![-240, 0, 120, 120, 120, 120, 240, 360, 240, 120, 0]

/-- 120 times the number of words of length `L ≥ 1` accepted from the state `q`. -/
def statePoly (q : Fin 11) (L : ℤ) : ℤ :=
  cf5 q * L ^ 5 + cf4 q * L ^ 4 + cf3 q * L ^ 3 + cf2 q * L ^ 2 + cf1 q * L + cf0 q

theorem step_facts : ∀ q : Fin 11,
    (∑ c : Fin 7, cf5 (autNext q c)) = cf5 q ∧
    (∑ c : Fin 7, cf4 (autNext q c)) = 5 * cf5 q + cf4 q ∧
    (∑ c : Fin 7, cf3 (autNext q c)) = 10 * cf5 q + 4 * cf4 q + cf3 q ∧
    (∑ c : Fin 7, cf2 (autNext q c)) = 10 * cf5 q + 6 * cf4 q + 3 * cf3 q + cf2 q ∧
    (∑ c : Fin 7, cf1 (autNext q c)) =
      5 * cf5 q + 4 * cf4 q + 3 * cf3 q + 2 * cf2 q + cf1 q ∧
    (∑ c : Fin 7, cf0 (autNext q c)) = cf5 q + cf4 q + cf3 q + cf2 q + cf1 q + cf0 q := by
  decide +kernel

theorem base_facts : ∀ q : Fin 11, 120 * (wordCount 1 q : ℤ) = statePoly q 1 := by
  decide +kernel

theorem wordCount_closed (L : ℕ) (hL : 1 ≤ L) :
    ∀ q : Fin 11, 120 * (wordCount L q : ℤ) = statePoly q L := by
  induction L, hL using Nat.le_induction with
  | base => exact base_facts
  | succ L hL ih =>
    intro q
    have hsum : 120 * (wordCount (L + 1) q : ℤ) =
        ∑ c : Fin 7, statePoly (autNext q c) L := by
      simp only [wordCount]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => ih (autNext q c)
    rw [hsum]
    simp only [statePoly, Finset.sum_add_distrib, ← Finset.sum_mul]
    obtain ⟨h5, h4, h3, h2, h1, h0⟩ := step_facts q
    rw [h5, h4, h3, h2, h1, h0]
    push_cast
    ring

theorem sum_facts :
    (∑ c : Fin 7, cf5 (autStart c)) = 1 ∧ (∑ c : Fin 7, cf4 (autStart c)) = 20 ∧
    (∑ c : Fin 7, cf3 (autStart c)) = 95 ∧ (∑ c : Fin 7, cf2 (autStart c)) = 400 ∧
    (∑ c : Fin 7, cf1 (autStart c)) = 1044 ∧ (∑ c : Fin 7, cf0 (autStart c)) = 240 := by
  decide +kernel

theorem a_closed120 (L : ℕ) (hL : 1 ≤ L) :
    120 * (a (L + 1) : ℤ) =
      (L : ℤ) ^ 5 + 20 * L ^ 4 + 95 * L ^ 3 + 400 * L ^ 2 + 1044 * L + 240 := by
  rw [a_succ]
  push_cast
  rw [Finset.mul_sum]
  simp only [accCount_eq, wordCount_closed L hL]
  simp only [statePoly, Finset.sum_add_distrib, ← Finset.sum_mul]
  obtain ⟨h5, h4, h3, h2, h1, h0⟩ := sum_facts
  rw [h5, h4, h3, h2, h1, h0]
  ring

theorem closedQ (n : ℕ) (hn : 1 < n) :
    (a n : ℚ) = (1 / 120) * (n : ℚ) ^ 5 + (1 / 8) * (n : ℚ) ^ 4 + (5 / 24) * (n : ℚ) ^ 3 +
      (15 / 8) * (n : ℚ) ^ 2 + (227 / 60) * (n : ℚ) - 4 := by
  obtain ⟨L, rfl⟩ : ∃ L, n = L + 1 := ⟨n - 1, by omega⟩
  have h : ((120 * (a (L + 1) : ℤ) : ℤ) : ℚ) =
      (((L : ℤ) ^ 5 + 20 * L ^ 4 + 95 * L ^ 3 + 400 * L ^ 2 + 1044 * L + 240 : ℤ) : ℚ) := by
    rw [a_closed120 L (by omega)]
  push_cast at h ⊢
  linear_combination (1 / 120 : ℚ) * h

theorem a_one : a 1 = 6 := by
  rw [a_succ]
  simp only [accCount_eq]
  decide +kernel

theorem a_val (n : ℕ) (hn : 1 < n) (v : ℕ)
    (hv : (v : ℚ) = (1 / 120) * (n : ℚ) ^ 5 + (1 / 8) * (n : ℚ) ^ 4 + (5 / 24) * (n : ℚ) ^ 3 +
      (15 / 8) * (n : ℚ) ^ 2 + (227 / 60) * (n : ℚ) - 4) : a n = v := by
  have h := closedQ n hn
  rw [← hv] at h
  exact_mod_cast h

theorem a_two : a 2 = 15 := a_val 2 (by norm_num) 15 (by norm_num)

theorem a_three : a 3 = 42 := a_val 3 (by norm_num) 42 (by norm_num)

theorem a_four : a 4 = 95 := a_val 4 (by norm_num) 95 (by norm_num)

theorem a_five : a 5 = 192 := a_val 5 (by norm_num) 192 (by norm_num)

theorem a_six : a 6 = 358 := a_val 6 (by norm_num) 358 (by norm_num)

theorem a_seven : a 7 = 626 := a_val 7 (by norm_num) 626 (by norm_num)

/-- The first seven terms listed in the entry, from the definition of `a`. -/
theorem controls :
    a 1 = 6 ∧ a 2 = 15 ∧ a 3 = 42 ∧ a 4 = 95 ∧ a 5 = 192 ∧ a 6 = 358 ∧ a 7 = 626 :=
  ⟨a_one, a_two, a_three, a_four, a_five, a_six, a_seven⟩

theorem recurrence (n : ℕ) (hn : 7 < n) :
    (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) +
      6 * a (n - 5) - a (n - 6) := by
  have h : ((a n : ℤ) : ℚ) =
      ((6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) +
        6 * a (n - 5) - a (n - 6) : ℤ) : ℚ) := by
    push_cast
    rw [closedQ n (by omega), closedQ (n - 1) (by omega), closedQ (n - 2) (by omega),
      closedQ (n - 3) (by omega), closedQ (n - 4) (by omega), closedQ (n - 5) (by omega),
      closedQ (n - 6) (by omega)]
    push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega]
    ring
  exact_mod_cast h

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 6 =
      X * (3 - 6 * X + 6 * X ^ 2 - 2 * X ^ 3) * (2 - 3 * X + 4 * X ^ 2 - 2 * X ^ 3) := by
  set F : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  have key : PowerSeries.mk F * (1 - X) ^ 6 =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 6 * (PowerSeries.mk F * X ^ 1) +
        C 15 * (PowerSeries.mk F * X ^ 2) - C 20 * (PowerSeries.mk F * X ^ 3) +
        C 15 * (PowerSeries.mk F * X ^ 4) - C 6 * (PowerSeries.mk F * X ^ 5) +
        C 1 * (PowerSeries.mk F * X ^ 6) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X : ℚ⟦X⟧) * (3 - 6 * X + 6 * X ^ 2 - 2 * X ^ 3) *
      (2 - 3 * X + 4 * X ^ 2 - 2 * X ^ 3) =
      C 6 * X ^ 1 - C 21 * X ^ 2 + C 42 * X ^ 3 - C 52 * X ^ 4 + C 42 * X ^ 5 -
        C 20 * X ^ 6 + C 4 * X ^ 7 := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 8
  · interval_cases k <;>
      norm_num [hF, a_one, a_two, a_three, a_four, a_five, a_six, a_seven]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
    simp only [show 0 ≤ j + 8 by omega, show 1 ≤ j + 8 by omega, show 2 ≤ j + 8 by omega,
      show 3 ≤ j + 8 by omega, show 4 ≤ j + 8 by omega, show 5 ≤ j + 8 by omega,
      show 6 ≤ j + 8 by omega,
      show j + 8 - 0 = j + 8 by omega, show j + 8 - 1 = j + 7 by omega,
      show j + 8 - 2 = j + 6 by omega, show j + 8 - 3 = j + 5 by omega,
      show j + 8 - 4 = j + 4 by omega, show j + 8 - 5 = j + 3 by omega,
      show j + 8 - 6 = j + 2 by omega,
      show ¬ (j + 8 = 1) by omega, show ¬ (j + 8 = 2) by omega, show ¬ (j + 8 = 3) by omega,
      show ¬ (j + 8 = 4) by omega, show ¬ (j + 8 = 5) by omega, show ¬ (j + 8 = 6) by omega,
      show ¬ (j + 8 = 7) by omega,
      show ¬ (j + 8 = 0) by omega, show ¬ (j + 7 = 0) by omega, show ¬ (j + 6 = 0) by omega,
      show ¬ (j + 5 = 0) by omega, show ¬ (j + 4 = 0) by omega, show ¬ (j + 3 = 0) by omega,
      show ¬ (j + 2 = 0) by omega, if_true, if_false, hF]
    rw [closedQ (j + 8) (by omega), closedQ (j + 7) (by omega), closedQ (j + 6) (by omega),
      closedQ (j + 5) (by omega), closedQ (j + 4) (by omega), closedQ (j + 3) (by omega),
      closedQ (j + 2) (by omega)]
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a220030.main :=
  ⟨fun n hn => OMA.Helpers.closedQ n hn, OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
