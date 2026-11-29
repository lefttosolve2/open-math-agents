import OMAStatements.S_oeis_a208284
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Proof of `oeis-a208284`

Proves `OMA.S_oeis_a208284.main` for OEIS A208284: the number `a(n)` of `n x 5` binary arrays
avoiding `0 0 0` and `0 0 1` horizontally and `0 0 1` and `1 1 0` vertically satisfies:
1. the order-6 linear recurrence `(E - 1)^6 a(n) = 0` for `n >= 7`,
2. the rational generating function `4*x*(2 - x)*(2 + 21*x + 6*x^2 - 4*x^3) / (1 - x)^6`, and
3. the closed form `a(n) = (5/6)*n^5 + 9*n^4 + (91/6)*n^3 - 9*n^2` for `n >= 1`.

## Method
1. Encode each column as a 4-state automaton (`0`: alternating 0, `1`: alternating 1, `2`: locked 0,
   `3`: locked 1). Avoiding `0 0 1` and `1 1 0` vertically is equivalent to locking a column once
   two consecutive vertical entries agree. This yields a bijection between `Good` arrays of height
   `n + 1` and valid length-`n` paths starting from alternating initial states.
2. Store the 1024-state DP values in a depth-5 4-ary tree `Table` for O(1) lookup and transition.
3. Express every state's DP sequence for `n = m + 2` in the integer Newton forward-difference basis
   `sum_{d=0}^5 b_d * C(m, d)`. Verify by kernel reduction that shifting the Newton vector of every
   valid state equals the sum of Newton vectors of its successors, and conclude the polynomial
   closed form by induction on `m`.
4. Deduce the recurrence and power-series generating function directly from the closed form.
-/

namespace OMA.P_oeis_a208284

open OMA.S_oeis_a208284

/-! ### Part 1: Horizontal validity and 4-state column automaton -/

/-- Boolean check equivalent to `LineOK`: no adjacent `0, 0` in positions `(0,1)`, `(1,2)`, `(2,3)`. -/
def validRow5 (b0 b1 b2 b3 _b4 : Fin 2) : Bool :=
  !(b0 == 0 && b1 == 0) && !(b1 == 0 && b2 == 0) && !(b2 == 0 && b3 == 0)

def validRow (u : Fin 5 → Fin 2) : Bool :=
  validRow5 (u 0) (u 1) (u 2) (u 3) (u 4)

lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

lemma validRow_iff_lineOK (u : Fin 5 → Fin 2) : validRow u = true ↔ LineOK u := by
  constructor
  · intro h i j l hij hjl
    simp only [validRow, validRow5, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all <;> tauto
  · intro h
    simp only [validRow, validRow5, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra hc
      have h0 : u 0 = 0 := by tauto
      have h1 : u 1 = 0 := by tauto
      have htri := h 0 1 2 rfl rfl
      rcases fin2_eq_zero_or_one (u 2) with h2 | h2 <;> simp_all
    · by_contra hc
      have h1 : u 1 = 0 := by tauto
      have h2 : u 2 = 0 := by tauto
      have htri := h 1 2 3 rfl rfl
      rcases fin2_eq_zero_or_one (u 3) with h3 | h3 <;> simp_all
    · by_contra hc
      have h2 : u 2 = 0 := by tauto
      have h3 : u 3 = 0 := by tauto
      have htri := h 2 3 4 rfl rfl
      rcases fin2_eq_zero_or_one (u 4) with h4 | h4 <;> simp_all

/-- Current bit of a column state: `0, 2 -> 0` and `1, 3 -> 1`. -/
def bitOf (c : Fin 4) : Fin 2 := ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩

/-- Row of bits determined by a 5-column state. -/
def rowOf (s : Fin 5 → Fin 4) : Fin 5 → Fin 2 := fun j => bitOf (s j)

def validState (s : Fin 5 → Fin 4) : Bool := validRow (rowOf s)

def validState5 (c0 c1 c2 c3 c4 : Fin 4) : Bool :=
  validRow5 (bitOf c0) (bitOf c1) (bitOf c2) (bitOf c3) (bitOf c4)

/-- Allowed single-column transitions: `0 -> {1, 2}`, `1 -> {0, 3}`, `2 -> {2}`, `3 -> {3}`. -/
def colStep : Fin 4 → Fin 4 → Bool
  | ⟨0, _⟩, c' => c' == 1 || c' == 2
  | ⟨1, _⟩, c' => c' == 0 || c' == 3
  | ⟨2, _⟩, c' => c' == 2
  | ⟨3, _⟩, c' => c' == 3

/-- Deterministic column state update given the next bit. -/
def nextCol : Fin 4 → Fin 2 → Fin 4
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 3
  | ⟨2, _⟩, _ => 2
  | ⟨3, _⟩, _ => 3

lemma colStep_triOK :
    ∀ c0 c1 c2 : Fin 4, colStep c0 c1 = true → colStep c1 c2 = true →
      (bitOf c0, bitOf c1, bitOf c2) ∉
        ([(0, 0, 1), (1, 1, 0)] : List (Fin 2 × Fin 2 × Fin 2)) := by
  decide

lemma nextCol_of_colStep :
    ∀ c c' : Fin 4, colStep c c' = true → nextCol c (bitOf c') = c' := by
  decide

lemma colStep_nextCol :
    ∀ c : Fin 4, ∀ b : Fin 2, (c = 2 → b = 0) → (c = 3 → b = 1) →
      colStep c (nextCol c b) = true ∧ bitOf (nextCol c b) = b := by
  decide

lemma nextCol_eq_two :
    ∀ c : Fin 4, ∀ b : Fin 2, (c = 2 → b = 0) → nextCol c b = 2 → bitOf c = 0 ∧ b = 0 := by
  decide

lemma nextCol_eq_three :
    ∀ c : Fin 4, ∀ b : Fin 2, (c = 3 → b = 1) → nextCol c b = 3 → bitOf c = 1 ∧ b = 1 := by
  decide

lemma initCol_bitOf :
    ∀ c : Fin 4, c.val < 2 →
      (⟨(bitOf c).val, Nat.lt_trans (bitOf c).isLt (by decide)⟩ : Fin 4) = c := by
  decide

/-! ### Part 2: Bijection between `Good` arrays and state paths -/

def IsInit (s : Fin 5 → Fin 4) : Prop :=
  LineOK (rowOf s) ∧ ∀ j, (s j).val < 2

abbrev PathFrom (k : ℕ) (s : Fin 5 → Fin 4) : Type :=
  {p : Fin (k + 1) → (Fin 5 → Fin 4) //
    p 0 = s ∧ (∀ i, LineOK (rowOf (p i))) ∧
    (∀ i : Fin k, ∀ j : Fin 5, colStep (p i.castSucc j) (p i.succ j) = true)}

/-- Reconstruct the column state at row `i` from a binary array `x`. -/
def stateAt {n : ℕ} (x : Fin (n + 1) → Fin 5 → Fin 2) :
    (i : ℕ) → i < n + 1 → Fin 5 → Fin 4
  | 0, _ => fun j => ⟨(x 0 j).val, Nat.lt_trans (x 0 j).isLt (by decide)⟩
  | i + 1, hi => fun j => nextCol (stateAt x i (Nat.lt_of_succ_lt hi) j) (x ⟨i + 1, hi⟩ j)

lemma stateAt_spec {n : ℕ} (x : Fin (n + 1) → Fin 5 → Fin 2) (hx : Good x) :
    ∀ (i : ℕ) (hi : i < n + 1) (j : Fin 5),
      bitOf (stateAt x i hi j) = x ⟨i, hi⟩ j ∧
      (stateAt x i hi j = 2 → ∃ hi0 : 0 < i, x ⟨i - 1, by omega⟩ j = 0 ∧ x ⟨i, hi⟩ j = 0) ∧
      (stateAt x i hi j = 3 → ∃ hi0 : 0 < i, x ⟨i - 1, by omega⟩ j = 1 ∧ x ⟨i, hi⟩ j = 1) := by
  intro i
  induction i with
  | zero =>
    intro hi j
    refine ⟨?_, ?_, ?_⟩
    · simp only [stateAt, bitOf]
      ext
      exact Nat.mod_eq_of_lt (x 0 j).isLt
    · intro h2
      have hv := congrArg Fin.val h2
      simp only [stateAt] at hv
      have := (x 0 j).isLt
      omega
    · intro h3
      have hv := congrArg Fin.val h3
      simp only [stateAt] at hv
      have := (x 0 j).isLt
      omega
  | succ i ih =>
    intro hi j
    have hi' : i < n + 1 := Nat.lt_of_succ_lt hi
    obtain ⟨hbit, h2, h3⟩ := ih hi' j
    have h2' : stateAt x i hi' j = 2 → x ⟨i + 1, hi⟩ j = 0 := by
      intro hs2
      obtain ⟨hi0, hx0, hx1⟩ := h2 hs2
      have htri := hx.2 ⟨i - 1, by omega⟩ ⟨i, hi'⟩ ⟨i + 1, hi⟩ (by simp; omega) (by simp) j
      rw [hx0, hx1] at htri
      rcases fin2_eq_zero_or_one (x ⟨i + 1, hi⟩ j) with hxb | hxb
      · exact hxb
      · simp [hxb] at htri
    have h3' : stateAt x i hi' j = 3 → x ⟨i + 1, hi⟩ j = 1 := by
      intro hs3
      obtain ⟨hi0, hx0, hx1⟩ := h3 hs3
      have htri := hx.2 ⟨i - 1, by omega⟩ ⟨i, hi'⟩ ⟨i + 1, hi⟩ (by simp; omega) (by simp) j
      rw [hx0, hx1] at htri
      rcases fin2_eq_zero_or_one (x ⟨i + 1, hi⟩ j) with hxb | hxb
      · simp [hxb] at htri
      · exact hxb
    have hcs := colStep_nextCol (stateAt x i hi' j) (x ⟨i + 1, hi⟩ j) h2' h3'
    refine ⟨hcs.2, ?_, ?_⟩
    · intro hne2
      obtain ⟨hb0, hb1⟩ := nextCol_eq_two _ _ h2' hne2
      refine ⟨Nat.succ_pos i, ?_, hb1⟩
      simpa [hbit] using hb0
    · intro hne3
      obtain ⟨hb0, hb1⟩ := nextCol_eq_three _ _ h3' hne3
      refine ⟨Nat.succ_pos i, ?_, hb1⟩
      simpa [hbit] using hb0

lemma stateAt_colStep {n : ℕ} (x : Fin (n + 1) → Fin 5 → Fin 2) (hx : Good x)
    (i : Fin n) (j : Fin 5) :
    colStep (stateAt x i.val (Nat.lt_succ_of_lt i.isLt) j)
      (stateAt x (i.val + 1) (Nat.succ_lt_succ i.isLt) j) = true := by
  have hi' : i.val < n + 1 := Nat.lt_succ_of_lt i.isLt
  have hi : i.val + 1 < n + 1 := Nat.succ_lt_succ i.isLt
  obtain ⟨_, h2, h3⟩ := stateAt_spec x hx i.val hi' j
  have h2' : stateAt x i.val hi' j = 2 → x ⟨i.val + 1, hi⟩ j = 0 := by
    intro hs2
    obtain ⟨hi0, hx0, hx1⟩ := h2 hs2
    have htri := hx.2 ⟨i.val - 1, by omega⟩ ⟨i.val, hi'⟩ ⟨i.val + 1, hi⟩ (by simp; omega) (by simp) j
    rw [hx0, hx1] at htri
    rcases fin2_eq_zero_or_one (x ⟨i.val + 1, hi⟩ j) with hxb | hxb
    · exact hxb
    · simp [hxb] at htri
  have h3' : stateAt x i.val hi' j = 3 → x ⟨i.val + 1, hi⟩ j = 1 := by
    intro hs3
    obtain ⟨hi0, hx0, hx1⟩ := h3 hs3
    have htri := hx.2 ⟨i.val - 1, by omega⟩ ⟨i.val, hi'⟩ ⟨i.val + 1, hi⟩ (by simp; omega) (by simp) j
    rw [hx0, hx1] at htri
    rcases fin2_eq_zero_or_one (x ⟨i.val + 1, hi⟩ j) with hxb | hxb
    · simp [hxb] at htri
    · exact hxb
  exact (colStep_nextCol (stateAt x i.val hi' j) (x ⟨i.val + 1, hi⟩ j) h2' h3').1

/-- Equivalence between `Good` arrays of height `n + 1` and initialized state paths. -/
def goodEquivPaths (n : ℕ) :
    {x : Fin (n + 1) → Fin 5 → Fin 2 // Good x} ≃
      Σ s : {s : Fin 5 → Fin 4 // IsInit s}, PathFrom n s.1 where
  toFun x :=
    let p : Fin (n + 1) → Fin 5 → Fin 4 := fun i => stateAt x.1 i.val i.isLt
    have hrow : ∀ i, rowOf (p i) = x.1 i := by
      intro i
      funext j
      exact (stateAt_spec x.1 x.2 i.val i.isLt j).1
    have hinit : IsInit (p 0) := by
      refine ⟨?_, ?_⟩
      · rw [hrow 0]; exact x.2.1 0
      · intro j; exact (x.1 0 j).isLt
    ⟨⟨p 0, hinit⟩, ⟨p, rfl, fun i => by rw [hrow i]; exact x.2.1 i,
      fun i j => stateAt_colStep x.1 x.2 i j⟩⟩
  invFun sp :=
    let p := sp.2.1
    ⟨fun i => rowOf (p i), by
      refine ⟨fun i => sp.2.2.2.1 i, ?_⟩
      intro i j l hij hjl col
      have hi : i.val < n := by omega
      have hj : j.val < n := by omega
      have hj_eq : j = (⟨i.val, hi⟩ : Fin n).succ := by ext; exact hij
      have hl_eq : l = (⟨j.val, hj⟩ : Fin n).succ := by ext; exact hjl
      have hc1 : colStep (p i col) (p j col) = true := by
        simpa [hj_eq] using sp.2.2.2.2 ⟨i.val, hi⟩ col
      have hc2 : colStep (p j col) (p l col) = true := by
        simpa [hl_eq] using sp.2.2.2.2 ⟨j.val, hj⟩ col
      exact colStep_triOK (p i col) (p j col) (p l col) hc1 hc2⟩
  left_inv x := by
    ext i j
    exact congrArg Fin.val ((stateAt_spec x.1 x.2 i.val i.isLt j).1)
  right_inv sp := by
    rcases sp with ⟨⟨s, hs⟩, ⟨p, hp0, hline, hstep⟩⟩
    have hstate : ∀ (i : ℕ) (hi : i < n + 1),
        stateAt (fun k => rowOf (p k)) i hi = p ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero =>
        intro hi
        funext j
        have hj : (p 0 j).val < 2 := by rw [hp0]; exact hs.2 j
        exact initCol_bitOf (p 0 j) hj
      | succ i ih =>
        intro hi
        funext j
        simp only [stateAt]
        rw [ih (Nat.lt_of_succ_lt hi)]
        have hi' : i < n := Nat.lt_of_succ_lt_succ hi
        have hst : colStep (p ⟨i, Nat.lt_of_succ_lt hi⟩ j) (p ⟨i + 1, hi⟩ j) = true :=
          hstep ⟨i, hi'⟩ j
        exact nextCol_of_colStep _ _ hst
    have h0 : stateAt (fun k => rowOf (p k)) 0 (Nat.zero_lt_succ n) = s := by
      rw [hstate 0 (Nat.zero_lt_succ n)]
      exact hp0
    refine Sigma.ext (Subtype.ext h0) ?_
    refine (heq_of_eqRec_eq (by subst h0; rfl) ?_)
    apply Subtype.ext
    funext i j
    have := hstate i.val i.isLt
    subst h0
    exact congrFun this j

/-! ### Part 3: Depth-5 4-ary tree `Table` for fast kernel evaluation -/

structure T4 (α : Type) where
  c0 : α
  c1 : α
  c2 : α
  c3 : α

def T4.get {α : Type} (t : T4 α) : Fin 4 → α
  | ⟨0, _⟩ => t.c0
  | ⟨1, _⟩ => t.c1
  | ⟨2, _⟩ => t.c2
  | ⟨3, _⟩ => t.c3

def T4.ofFn {α : Type} (f : Fin 4 → α) : T4 α :=
  ⟨f 0, f 1, f 2, f 3⟩

lemma T4.get_ofFn {α : Type} (f : Fin 4 → α) (c : Fin 4) : (T4.ofFn f).get c = f c := by
  fin_cases c <;> rfl

def T4.step {α β : Type} [Add β] (f : α → β) (t : T4 α) : Fin 4 → β
  | ⟨0, _⟩ => f t.c1 + f t.c2
  | ⟨1, _⟩ => f t.c0 + f t.c3
  | ⟨2, _⟩ => f t.c2
  | ⟨3, _⟩ => f t.c3

def T4.all {α : Type} (p : Fin 4 → α → Bool) (t : T4 α) : Bool :=
  p 0 t.c0 && p 1 t.c1 && p 2 t.c2 && p 3 t.c3

lemma T4.all_true {α : Type} (p : Fin 4 → α → Bool) (t : T4 α)
    (h : T4.all p t = true) (c : Fin 4) : p c (t.get c) = true := by
  simp only [T4.all, Bool.and_eq_true] at h
  fin_cases c
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

abbrev Table (α : Type) := T4 (T4 (T4 (T4 (T4 α))))

def Table.get5 {α : Type} (t : Table α) (c0 c1 c2 c3 c4 : Fin 4) : α :=
  ((((T4.get t c0).get c1).get c2).get c3).get c4

def Table.get {α : Type} (t : Table α) (s : Fin 5 → Fin 4) : α :=
  t.get5 (s 0) (s 1) (s 2) (s 3) (s 4)

def Table.ofFn5 {α : Type} (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → α) : Table α :=
  T4.ofFn fun c0 => T4.ofFn fun c1 => T4.ofFn fun c2 => T4.ofFn fun c3 => T4.ofFn fun c4 =>
    f c0 c1 c2 c3 c4

lemma Table.get5_ofFn5 {α : Type} (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → α)
    (c0 c1 c2 c3 c4 : Fin 4) :
    (Table.ofFn5 f).get5 c0 c1 c2 c3 c4 = f c0 c1 c2 c3 c4 := by
  simp [Table.get5, Table.ofFn5, T4.get_ofFn]

def Table.sumNext {α : Type} [Add α] (t : Table α) (c0 c1 c2 c3 c4 : Fin 4) : α :=
  t.step (fun t1 =>
    t1.step (fun t2 =>
      t2.step (fun t3 =>
        t3.step (fun t4 =>
          t4.step id c4) c3) c2) c1) c0

def Table.all5 {α : Type} (p : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → α → Bool)
    (t : Table α) : Bool :=
  T4.all (fun c0 t1 =>
    T4.all (fun c1 t2 =>
      T4.all (fun c2 t3 =>
        T4.all (fun c3 t4 =>
          T4.all (fun c4 a => p c0 c1 c2 c3 c4 a) t4) t3) t2) t1) t

lemma Table.all5_true {α : Type} (p : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → α → Bool)
    (t : Table α) (h : Table.all5 p t = true) (c0 c1 c2 c3 c4 : Fin 4) :
    p c0 c1 c2 c3 c4 (t.get5 c0 c1 c2 c3 c4) = true := by
  have h0 := T4.all_true _ t h c0
  have h1 := T4.all_true _ (T4.get t c0) h0 c1
  have h2 := T4.all_true _ ((T4.get t c0).get c1) h1 c2
  have h3 := T4.all_true _ (((T4.get t c0).get c1).get c2) h2 c3
  exact T4.all_true _ ((((T4.get t c0).get c1).get c2).get c3) h3 c4

def T4.sum01 {α β : Type} [Add β] (f : Fin 4 → α → β) (t : T4 α) : β :=
  f 0 t.c0 + f 1 t.c1

/-- Sum over the 16 alternating initial states `(c0..c4 ∈ {0, 1})` with `validState5`. -/
def Table.sumInit {α : Type} [Add α] [Zero α] (t : Table α) : α :=
  t.sum01 fun c0 t1 =>
    t1.sum01 fun c1 t2 =>
      t2.sum01 fun c2 t3 =>
        t3.sum01 fun c3 t4 =>
          t4.sum01 fun c4 a =>
            if validState5 c0 c1 c2 c3 c4 then a else 0

/-! ### Part 4: DP table and connection to `PathFrom` cardinality -/

def dpTable : ℕ → Table ℕ
  | 0 => Table.ofFn5 fun _ _ _ _ _ => 0
  | 1 => Table.ofFn5 fun c0 c1 c2 c3 c4 => if validState5 c0 c1 c2 c3 c4 then 1 else 0
  | n + 2 =>
    let prev := dpTable (n + 1)
    Table.ofFn5 fun c0 c1 c2 c3 c4 =>
      if validState5 c0 c1 c2 c3 c4 then prev.sumNext c0 c1 c2 c3 c4 else 0

lemma dpTable_zero_of_invalid (k : ℕ) (s : Fin 5 → Fin 4) (hs : ¬ LineOK (rowOf s)) :
    (dpTable (k + 1)).get s = 0 := by
  have hvs : validState5 (s 0) (s 1) (s 2) (s 3) (s 4) = false := by
    cases hv : validState5 (s 0) (s 1) (s 2) (s 3) (s 4)
    · rfl
    · exfalso; exact hs ((validRow_iff_lineOK (rowOf s)).mp hv)
  cases k with
  | zero => simp [dpTable, Table.get, Table.get5_ofFn5, hvs]
  | succ k => simp [dpTable, Table.get, Table.get5_ofFn5, hvs]

lemma T4.step_eq_sum {α : Type} (f : α → ℕ) (t : T4 α) (c : Fin 4) :
    t.step f c = ∑ c' : Fin 4, if colStep c c' = true then f (t.get c') else 0 := by
  fin_cases c <;> simp [T4.step, T4.get, colStep, Fin.sum_univ_four]

/-- Equivalence between `Fin 5 → Fin 4` and 5-tuples of `Fin 4`. -/
def fin5Equiv : (Fin 5 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 where
  toFun s := (s 0, s 1, s 2, s 3, s 4)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  left_inv s := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨c0, c1, c2, c3, c4⟩; rfl

lemma Table.sumNext_eq_sum (t : Table ℕ) (s : Fin 5 → Fin 4) :
    t.sumNext (s 0) (s 1) (s 2) (s 3) (s 4) =
      ∑ s' : Fin 5 → Fin 4,
        if (∀ j : Fin 5, colStep (s j) (s' j) = true) then t.get s' else 0 := by
  rw [Table.sumNext]
  simp only [T4.step_eq_sum, id_eq]
  rw [Fintype.sum_equiv fin5Equiv _ (fun p =>
    if (∀ j : Fin 5, colStep (s j) (fin5Equiv.symm p j) = true) then
      t.get (fin5Equiv.symm p) else 0) (fun s' => by simp)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro c0 _
  by_cases h0 : colStep (s 0) c0 = true
  · simp only [h0, ↓reduceIte]
    apply Finset.sum_congr rfl; intro c1 _
    by_cases h1 : colStep (s 1) c1 = true
    · simp only [h1, ↓reduceIte]
      apply Finset.sum_congr rfl; intro c2 _
      by_cases h2 : colStep (s 2) c2 = true
      · simp only [h2, ↓reduceIte]
        apply Finset.sum_congr rfl; intro c3 _
        by_cases h3 : colStep (s 3) c3 = true
        · simp only [h3, ↓reduceIte]
          apply Finset.sum_congr rfl; intro c4 _
          by_cases h4 : colStep (s 4) c4 = true
          · simp only [h4, ↓reduceIte]
            have hall : ∀ j : Fin 5, colStep (s j) (fin5Equiv.symm (c0, c1, c2, c3, c4) j) = true := by
              intro j; fin_cases j <;> simpa [fin5Equiv]
            rw [if_pos hall]
            rfl
          · have hnot : ¬ ∀ j : Fin 5, colStep (s j) (fin5Equiv.symm (c0, c1, c2, c3, c4) j) = true := by
              intro hall; exact h4 (hall 4)
            simp [h4, hnot]
        · simp only [h3]
          symm; apply Finset.sum_eq_zero; intro c4 _
          have hnot : ¬ ∀ j : Fin 5, colStep (s j) (fin5Equiv.symm (c0, c1, c2, c3, c4) j) = true := by
            intro hall; exact h3 (hall 3)
          simp [hnot]
      · simp only [h2]
        symm; apply Finset.sum_eq_zero; intro c3 _
        apply Finset.sum_eq_zero; intro c4 _
        have hnot : ¬ ∀ j : Fin 5, colStep (s j) (fin5Equiv.symm (c0, c1, c2, c3, c4) j) = true := by
          intro hall; exact h2 (hall 2)
        simp [hnot]
    · simp only [h1]
      symm; apply Finset.sum_eq_zero; intro c2 _
      apply Finset.sum_eq_zero; intro c3 _
      apply Finset.sum_eq_zero; intro c4 _
      have hnot : ¬ ∀ j : Fin 5, colStep (s j) (fin5Equiv.symm (c0, c1, c2, c3, c4) j) = true := by
        intro hall; exact h1 (hall 1)
      simp [hnot]
  · simp only [h0]
    symm; apply Finset.sum_eq_zero; intro c1 _
    apply Finset.sum_eq_zero; intro c2 _
    apply Finset.sum_eq_zero; intro c3 _
    apply Finset.sum_eq_zero; intro c4 _
    have hnot : ¬ ∀ j : Fin 5, colStep (s j) (fin5Equiv.symm (c0, c1, c2, c3, c4) j) = true := by
      intro hall; exact h0 (hall 0)
    simp [hnot]

/-- Recursive decomposition of `PathFrom (k + 1) s` by splitting off the first step. -/
def pathFromSuccEquiv (k : ℕ) (s : Fin 5 → Fin 4) (hs : LineOK (rowOf s)) :
    PathFrom (k + 1) s ≃
      Σ s' : {s' : Fin 5 → Fin 4 // ∀ j, colStep (s j) (s' j) = true}, PathFrom k s'.1 where
  toFun p :=
    ⟨⟨p.1 1, fun j => by simpa [p.2.1] using p.2.2.2 0 j⟩,
     ⟨fun i => p.1 i.succ, rfl, fun i => p.2.2.1 i.succ,
      fun i j => p.2.2.2 i.succ j⟩⟩
  invFun sp :=
    ⟨Fin.cons (α := fun _ => Fin 5 → Fin 4) s sp.2.1,
     by simp,
     by
       intro i
       refine Fin.cases ?_ ?_ i
       · simpa using hs
       · intro i'; simpa using sp.2.2.2.1 i',
     by
       intro i j
       refine Fin.cases ?_ ?_ i
       · simpa [sp.2.2.1] using sp.1.2 j
       · intro i'; simpa using sp.2.2.2.2 i' j⟩
  left_inv p := by
    apply Subtype.ext
    funext i j
    refine Fin.cases ?_ ?_ i
    · simp [p.2.1]
    · intro i'; simp
  right_inv sp := by
    rcases sp with ⟨⟨s', hs'⟩, ⟨q, hq0, hql, hqs⟩⟩
    have h1 : Fin.cons (α := fun _ => Fin 5 → Fin 4) s q 1 = s' := by simpa using hq0
    refine Sigma.ext (Subtype.ext h1) ?_
    refine (heq_of_eqRec_eq (by subst h1; rfl) ?_)
    apply Subtype.ext
    funext i j
    subst h1
    simp

lemma card_pathFrom (k : ℕ) :
    ∀ s : Fin 5 → Fin 4, Nat.card (PathFrom k s) = (dpTable (k + 1)).get s := by
  induction k with
  | zero =>
    intro s
    by_cases hs : LineOK (rowOf s)
    · have hvs : validState5 (s 0) (s 1) (s 2) (s 3) (s 4) = true :=
        (validRow_iff_lineOK (rowOf s)).mpr hs
      have huniq : Unique (PathFrom 0 s) :=
        { default := ⟨fun _ => s, rfl, fun _ => hs, fun i => i.elim0⟩
          uniq := fun p => by
            apply Subtype.ext
            funext i j
            have hi : i = 0 := Fin.eq_zero i
            subst hi
            exact congrFun p.2.1 j }
      rw [Nat.card_unique]
      simp [dpTable, Table.get, Table.get5_ofFn5, hvs]
    · have hempty : IsEmpty (PathFrom 0 s) :=
        ⟨fun p => hs (by simpa [p.2.1] using p.2.2.1 0)⟩
      rw [Nat.card_of_isEmpty]
      exact (dpTable_zero_of_invalid 0 s hs).symm
  | succ k ih =>
    intro s
    by_cases hs : LineOK (rowOf s)
    · have hvs : validState5 (s 0) (s 1) (s 2) (s 3) (s 4) = true :=
        (validRow_iff_lineOK (rowOf s)).mpr hs
      rw [Nat.card_congr (pathFromSuccEquiv k s hs)]
      rw [Nat.card_sigma]
      simp_rw [ih]
      have hdp : (dpTable (k + 2)).get s = (dpTable (k + 1)).sumNext (s 0) (s 1) (s 2) (s 3) (s 4) := by
        simp [dpTable, Table.get, Table.get5_ofFn5, hvs]
      rw [hdp, Table.sumNext_eq_sum]
      classical
      rw [← Finset.sum_subtype (Finset.univ.filter fun s' => ∀ j, colStep (s j) (s' j) = true)
        (by intro x; simp) (fun s' => (dpTable (k + 1)).get s')]
      rw [Finset.sum_filter]
    · have hempty : IsEmpty (PathFrom (k + 1) s) :=
        ⟨fun p => hs (by simpa [p.2.1] using p.2.2.1 0)⟩
      rw [Nat.card_of_isEmpty]
      exact (dpTable_zero_of_invalid (k + 1) s hs).symm

lemma T4.sum01_eq_sum {α : Type} (f : Fin 4 → α → ℕ) (t : T4 α) :
    t.sum01 f = ∑ c : Fin 4, if c.val < 2 then f c (t.get c) else 0 := by
  simp [T4.sum01, T4.get, Fin.sum_univ_four]

lemma Table.sumInit_eq_sum (t : Table ℕ) :
    t.sumInit = open Classical in ∑ s : Fin 5 → Fin 4, if IsInit s then t.get s else 0 := by
  classical
  rw [Table.sumInit]
  simp only [T4.sum01_eq_sum]
  rw [Fintype.sum_equiv fin5Equiv _ (fun p =>
    if IsInit (fin5Equiv.symm p) then t.get (fin5Equiv.symm p) else 0) (fun s => by simp)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro c0 _
  by_cases h0 : c0.val < 2
  · simp only [h0, ↓reduceIte]
    apply Finset.sum_congr rfl; intro c1 _
    by_cases h1 : c1.val < 2
    · simp only [h1, ↓reduceIte]
      apply Finset.sum_congr rfl; intro c2 _
      by_cases h2 : c2.val < 2
      · simp only [h2, ↓reduceIte]
        apply Finset.sum_congr rfl; intro c3 _
        by_cases h3 : c3.val < 2
        · simp only [h3, ↓reduceIte]
          apply Finset.sum_congr rfl; intro c4 _
          by_cases h4 : c4.val < 2
          · simp only [h4, ↓reduceIte]
            have hiff : IsInit (fin5Equiv.symm (c0, c1, c2, c3, c4)) ↔
                validState5 c0 c1 c2 c3 c4 = true := by
              constructor
              · intro hi
                exact (validRow_iff_lineOK (rowOf (fin5Equiv.symm (c0, c1, c2, c3, c4)))).mpr hi.1
              · intro hv
                refine ⟨(validRow_iff_lineOK (rowOf (fin5Equiv.symm (c0, c1, c2, c3, c4)))).mp hv, ?_⟩
                intro j; fin_cases j <;> assumption
            by_cases hv : validState5 c0 c1 c2 c3 c4 = true
            · rw [if_pos hv, if_pos (hiff.mpr hv)]; rfl
            · rw [if_neg hv, if_neg (fun hi => hv (hiff.mp hi))]
          · have hnot : ¬ IsInit (fin5Equiv.symm (c0, c1, c2, c3, c4)) :=
              fun hi => h4 (hi.2 4)
            simp [h4, hnot]
        · simp only [h3, ↓reduceIte]
          symm; apply Finset.sum_eq_zero; intro c4 _
          have hnot : ¬ IsInit (fin5Equiv.symm (c0, c1, c2, c3, c4)) :=
            fun hi => h3 (hi.2 3)
          simp [hnot]
      · simp only [h2, ↓reduceIte]
        symm; apply Finset.sum_eq_zero; intro c3 _
        apply Finset.sum_eq_zero; intro c4 _
        have hnot : ¬ IsInit (fin5Equiv.symm (c0, c1, c2, c3, c4)) :=
          fun hi => h2 (hi.2 2)
        simp [hnot]
    · simp only [h1, ↓reduceIte]
      symm; apply Finset.sum_eq_zero; intro c2 _
      apply Finset.sum_eq_zero; intro c3 _
      apply Finset.sum_eq_zero; intro c4 _
      have hnot : ¬ IsInit (fin5Equiv.symm (c0, c1, c2, c3, c4)) :=
        fun hi => h1 (hi.2 1)
      simp [hnot]
  · simp only [h0, ↓reduceIte]
    symm; apply Finset.sum_eq_zero; intro c1 _
    apply Finset.sum_eq_zero; intro c2 _
    apply Finset.sum_eq_zero; intro c3 _
    apply Finset.sum_eq_zero; intro c4 _
    have hnot : ¬ IsInit (fin5Equiv.symm (c0, c1, c2, c3, c4)) :=
      fun hi => h0 (hi.2 0)
    simp [hnot]

lemma a_succ_eq_sumInit (n : ℕ) : a (n + 1) = (dpTable (n + 1)).sumInit := by
  classical
  unfold a
  rw [Nat.card_congr (goodEquivPaths n)]
  rw [Nat.card_sigma]
  simp_rw [card_pathFrom]
  rw [Table.sumInit_eq_sum]
  rw [← Finset.sum_subtype (Finset.univ.filter fun s => IsInit s)
    (by intro x; simp) (fun s => (dpTable (n + 1)).get s)]
  rw [Finset.sum_filter]

/-! ### Part 5: Integer Newton forward-difference basis `Vec6` -/

structure Vec6 where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
deriving DecidableEq

instance : Zero Vec6 := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : Add Vec6 := ⟨fun a b => ⟨a.v0 + b.v0, a.v1 + b.v1, a.v2 + b.v2, a.v3 + b.v3, a.v4 + b.v4, a.v5 + b.v5⟩⟩

def Vec6.shift (a : Vec6) : Vec6 :=
  ⟨a.v0 + a.v1, a.v1 + a.v2, a.v2 + a.v3, a.v3 + a.v4, a.v4 + a.v5, a.v5⟩

def Vec6.eval (a : Vec6) (m : ℕ) : ℤ :=
  a.v0 * (m.choose 0 : ℤ) + a.v1 * (m.choose 1 : ℤ) + a.v2 * (m.choose 2 : ℤ) +
  a.v3 * (m.choose 3 : ℤ) + a.v4 * (m.choose 4 : ℤ) + a.v5 * (m.choose 5 : ℤ)

lemma Vec6.eval_zero_vec (m : ℕ) : (0 : Vec6).eval m = 0 := by
  change (0 : ℤ) * _ + (0 : ℤ) * _ + (0 : ℤ) * _ + (0 : ℤ) * _ + (0 : ℤ) * _ + (0 : ℤ) * _ = 0
  ring

lemma Vec6.eval_zero_nat (a : Vec6) : a.eval 0 = a.v0 := by
  simp [Vec6.eval]

lemma Vec6.eval_add (a b : Vec6) (m : ℕ) : (a + b).eval m = a.eval m + b.eval m := by
  change (a.v0 + b.v0) * _ + (a.v1 + b.v1) * _ + (a.v2 + b.v2) * _ +
    (a.v3 + b.v3) * _ + (a.v4 + b.v4) * _ + (a.v5 + b.v5) * _ = _
  simp only [Vec6.eval]
  ring

lemma Vec6.eval_shift (a : Vec6) (m : ℕ) : a.shift.eval m = a.eval (m + 1) := by
  simp only [Vec6.eval, Vec6.shift, Nat.choose_succ_succ, Nat.choose_zero_right]
  push_cast
  ring

/-- Newton forward-difference table `bTable` computed from `dpTable 2 .. dpTable 7`. -/
def dp2 : Table ℕ := dpTable 2
def dp3 : Table ℕ := dpTable 3
def dp4 : Table ℕ := dpTable 4
def dp5 : Table ℕ := dpTable 5
def dp6 : Table ℕ := dpTable 6
def dp7 : Table ℕ := dpTable 7

def bTable : Table Vec6 :=
  Table.ofFn5 fun c0 c1 c2 c3 c4 =>
    let d2 : ℤ := dp2.get5 c0 c1 c2 c3 c4
    let d3 : ℤ := dp3.get5 c0 c1 c2 c3 c4
    let d4 : ℤ := dp4.get5 c0 c1 c2 c3 c4
    let d5 : ℤ := dp5.get5 c0 c1 c2 c3 c4
    let d6 : ℤ := dp6.get5 c0 c1 c2 c3 c4
    let d7 : ℤ := dp7.get5 c0 c1 c2 c3 c4
    ⟨d2,
     d3 - d2,
     d4 - 2 * d3 + d2,
     d5 - 3 * d4 + 3 * d3 - d2,
     d6 - 4 * d5 + 6 * d4 - 4 * d3 + d2,
     d7 - 5 * d6 + 10 * d5 - 10 * d4 + 5 * d3 - d2⟩

/-- Kernel-verified base case: `bTable[s].v0 = dpTable 2 [s]` for all 1024 states. -/
lemma bTable_base_check :
    Table.all5 (fun c0 c1 c2 c3 c4 b => decide ((dp2.get5 c0 c1 c2 c3 c4 : ℤ) = b.v0)) bTable = true := by
  rfl

/-- Kernel-verified transition invariance: for every valid state `s`,
    `sum_{s' next of s} bTable[s'] = shift(bTable[s])`; for invalid `s`, `bTable[s] = 0`. -/
lemma bTable_step_check :
    Table.all5 (fun c0 c1 c2 c3 c4 b =>
      if validState5 c0 c1 c2 c3 c4 then
        decide (bTable.sumNext c0 c1 c2 c3 c4 = b.shift)
      else
        decide (b = 0)) bTable = true := by
  rfl

/-- Kernel-verified sum of `bTable` over the 16 initial states. -/
lemma bTable_sumInit : bTable.sumInit = ⟨256, 1004, 1720, 1472, 616, 100⟩ := by
  rfl

/-- Kernel-verified value `a(1) = 16`. -/
lemma dp1_sumInit : (dpTable 1).sumInit = 16 := by
  rfl

lemma T4.step_eval {α : Type} (f : α → Vec6) (t : T4 α) (c : Fin 4) (m : ℕ) :
    (t.step f c).eval m = t.step (fun a => (f a).eval m) c := by
  fin_cases c <;> simp [T4.step, Vec6.eval_add]

lemma Table.sumNext_eval (t : Table Vec6) (c0 c1 c2 c3 c4 : Fin 4) (m : ℕ) :
    (t.sumNext c0 c1 c2 c3 c4).eval m =
      t.step (fun t1 =>
        t1.step (fun t2 =>
          t2.step (fun t3 =>
            t3.step (fun t4 =>
              t4.step (fun v => v.eval m) c4) c3) c2) c1) c0 := by
  simp only [Table.sumNext, T4.step_eval, id_eq]

lemma T4.step_congr {α β γ : Type} [Add γ] (f1 : α → γ) (f2 : β → γ)
    (t1 : T4 α) (t2 : T4 β)
    (h0 : f1 t1.c0 = f2 t2.c0) (h1 : f1 t1.c1 = f2 t2.c1)
    (h2 : f1 t1.c2 = f2 t2.c2) (h3 : f1 t1.c3 = f2 t2.c3) (c : Fin 4) :
    t1.step f1 c = t2.step f2 c := by
  fin_cases c <;> simp [T4.step, h0, h1, h2, h3]

lemma Table.sumNext_nat_cast (t : Table ℕ) (c0 c1 c2 c3 c4 : Fin 4) :
    ((t.sumNext c0 c1 c2 c3 c4 : ℕ) : ℤ) =
      t.step (fun t1 =>
        t1.step (fun t2 =>
          t2.step (fun t3 =>
            t3.step (fun t4 =>
              t4.step (fun (n : ℕ) => (n : ℤ)) c4) c3) c2) c1) c0 := by
  have hstep : ∀ {α : Type} (f : α → ℕ) (u : T4 α) (c : Fin 4),
      ((u.step f c : ℕ) : ℤ) = u.step (fun a => (f a : ℤ)) c := by
    intro α f u c; fin_cases c <;> simp [T4.step]
  simp only [Table.sumNext, hstep, id_eq]

/-- Main induction: for all `m : ℕ` and all 1024 states,
    `(dpTable (m + 2))[s] = bTable[s].eval m`. -/
lemma dpTable_eq_bTable_eval (m : ℕ) :
    ∀ c0 c1 c2 c3 c4 : Fin 4,
      ((dpTable (m + 2)).get5 c0 c1 c2 c3 c4 : ℤ) = (bTable.get5 c0 c1 c2 c3 c4).eval m := by
  induction m with
  | zero =>
    intro c0 c1 c2 c3 c4
    have h := Table.all5_true _ bTable bTable_base_check c0 c1 c2 c3 c4
    rw [decide_eq_true_eq] at h
    rw [Vec6.eval_zero_nat]
    exact h
  | succ m ih =>
    intro c0 c1 c2 c3 c4
    have hstep := Table.all5_true _ bTable bTable_step_check c0 c1 c2 c3 c4
    have hdp : (dpTable (m + 1 + 2)).get5 c0 c1 c2 c3 c4 =
        if validState5 c0 c1 c2 c3 c4 then (dpTable (m + 2)).sumNext c0 c1 c2 c3 c4 else 0 := by
      simp [dpTable, Table.get5_ofFn5]
    rw [hdp]
    by_cases hv : validState5 c0 c1 c2 c3 c4 = true
    · simp only [hv, ↓reduceIte] at hstep ⊢
      rw [decide_eq_true_eq] at hstep
      rw [← Vec6.eval_shift, ← hstep, Table.sumNext_eval, Table.sumNext_nat_cast]
      have h4 : ∀ d0 d1 d2 d3 : Fin 4,
          ((((T4.get (dpTable (m + 2)) d0).get d1).get d2).get d3).step (fun (n : ℕ) => (n : ℤ)) c4 =
          ((((T4.get bTable d0).get d1).get d2).get d3).step (fun v => v.eval m) c4 := by
        intro d0 d1 d2 d3
        apply T4.step_congr
        · exact ih d0 d1 d2 d3 0
        · exact ih d0 d1 d2 d3 1
        · exact ih d0 d1 d2 d3 2
        · exact ih d0 d1 d2 d3 3
      have h3 : ∀ d0 d1 d2 : Fin 4,
          (((T4.get (dpTable (m + 2)) d0).get d1).get d2).step
            (fun t4 => t4.step (fun (n : ℕ) => (n : ℤ)) c4) c3 =
          (((T4.get bTable d0).get d1).get d2).step
            (fun t4 => t4.step (fun v => v.eval m) c4) c3 := by
        intro d0 d1 d2
        apply T4.step_congr
        · exact h4 d0 d1 d2 0
        · exact h4 d0 d1 d2 1
        · exact h4 d0 d1 d2 2
        · exact h4 d0 d1 d2 3
      have h2 : ∀ d0 d1 : Fin 4,
          ((T4.get (dpTable (m + 2)) d0).get d1).step
            (fun t3 => t3.step (fun t4 => t4.step (fun (n : ℕ) => (n : ℤ)) c4) c3) c2 =
          ((T4.get bTable d0).get d1).step
            (fun t3 => t3.step (fun t4 => t4.step (fun v => v.eval m) c4) c3) c2 := by
        intro d0 d1
        apply T4.step_congr
        · exact h3 d0 d1 0
        · exact h3 d0 d1 1
        · exact h3 d0 d1 2
        · exact h3 d0 d1 3
      have h1 : ∀ d0 : Fin 4,
          (T4.get (dpTable (m + 2)) d0).step
            (fun t2 => t2.step (fun t3 => t3.step (fun t4 => t4.step (fun (n : ℕ) => (n : ℤ)) c4) c3) c2) c1 =
          (T4.get bTable d0).step
            (fun t2 => t2.step (fun t3 => t3.step (fun t4 => t4.step (fun v => v.eval m) c4) c3) c2) c1 := by
        intro d0
        apply T4.step_congr
        · exact h2 d0 0
        · exact h2 d0 1
        · exact h2 d0 2
        · exact h2 d0 3
      apply T4.step_congr
      · exact h1 0
      · exact h1 1
      · exact h1 2
      · exact h1 3
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero] at hstep ⊢
      rw [decide_eq_true_eq] at hstep
      rw [hstep, Vec6.eval_zero_vec]

lemma T4.sum01_nat_cast {α : Type} (f : Fin 4 → α → ℕ) (t : T4 α) :
    ((t.sum01 f : ℕ) : ℤ) = t.sum01 (fun c a => (f c a : ℤ)) := by
  simp [T4.sum01]

lemma T4.sum01_eval {α : Type} (f : Fin 4 → α → Vec6) (t : T4 α) (m : ℕ) :
    (t.sum01 f).eval m = t.sum01 (fun c a => (f c a).eval m) := by
  simp [T4.sum01, Vec6.eval_add]

lemma T4.sum01_congr {α β γ : Type} [Add γ] (f1 : Fin 4 → α → γ) (f2 : Fin 4 → β → γ)
    (t1 : T4 α) (t2 : T4 β)
    (h0 : f1 0 t1.c0 = f2 0 t2.c0) (h1 : f1 1 t1.c1 = f2 1 t2.c1) :
    t1.sum01 f1 = t2.sum01 f2 := by
  simp [T4.sum01, h0, h1]

lemma sumInit_dpTable_eq_eval (m : ℕ) :
    ((dpTable (m + 2)).sumInit : ℤ) = bTable.sumInit.eval m := by
  simp only [Table.sumInit, T4.sum01_nat_cast, T4.sum01_eval]
  have hleaf : ∀ c0 c1 c2 c3 c4 : Fin 4,
      ((if validState5 c0 c1 c2 c3 c4 = true then
          ((((T4.get (dpTable (m + 2)) c0).get c1).get c2).get c3).get c4
        else 0 : ℕ) : ℤ) =
      (if validState5 c0 c1 c2 c3 c4 = true then
          ((((T4.get bTable c0).get c1).get c2).get c3).get c4
        else (0 : Vec6)).eval m := by
    intro c0 c1 c2 c3 c4
    by_cases hv : validState5 c0 c1 c2 c3 c4 = true
    · simp only [hv, ↓reduceIte]
      exact dpTable_eq_bTable_eval m c0 c1 c2 c3 c4
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, Vec6.eval_zero_vec]
  apply T4.sum01_congr
  · apply T4.sum01_congr
    · apply T4.sum01_congr
      · apply T4.sum01_congr
        · apply T4.sum01_congr <;> exact hleaf 0 0 0 0 _
        · apply T4.sum01_congr <;> exact hleaf 0 0 0 1 _
      · apply T4.sum01_congr
        · apply T4.sum01_congr <;> exact hleaf 0 0 1 0 _
        · apply T4.sum01_congr <;> exact hleaf 0 0 1 1 _
    · apply T4.sum01_congr
      · apply T4.sum01_congr
        · apply T4.sum01_congr <;> exact hleaf 0 1 0 0 _
        · apply T4.sum01_congr <;> exact hleaf 0 1 0 1 _
      · apply T4.sum01_congr
        · apply T4.sum01_congr <;> exact hleaf 0 1 1 0 _
        · apply T4.sum01_congr <;> exact hleaf 0 1 1 1 _
  · apply T4.sum01_congr
    · apply T4.sum01_congr
      · apply T4.sum01_congr
        · apply T4.sum01_congr <;> exact hleaf 1 0 0 0 _
        · apply T4.sum01_congr <;> exact hleaf 1 0 0 1 _
      · apply T4.sum01_congr
        · apply T4.sum01_congr <;> exact hleaf 1 0 1 0 _
        · apply T4.sum01_congr <;> exact hleaf 1 0 1 1 _
    · apply T4.sum01_congr
      · apply T4.sum01_congr
        · apply T4.sum01_congr <;> exact hleaf 1 1 0 0 _
        · apply T4.sum01_congr <;> exact hleaf 1 1 0 1 _
      · apply T4.sum01_congr
        · apply T4.sum01_congr <;> exact hleaf 1 1 1 0 _
        · apply T4.sum01_congr <;> exact hleaf 1 1 1 1 _

/-! ### Part 6: Closed form, recurrence, and generating function -/

lemma choose_eq_poly (m : ℕ) :
    ((m.choose 0 : ℕ) : ℚ) = 1 ∧
    ((m.choose 1 : ℕ) : ℚ) = (m : ℚ) ∧
    ((m.choose 2 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 ∧
    ((m.choose 3 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 ∧
    ((m.choose 4 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) / 24 ∧
    ((m.choose 5 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m : ℚ) - 3) * ((m : ℚ) - 4) / 120 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
    · rw [Nat.choose_succ_succ, Nat.cast_add, h1, h2]; push_cast; ring
    · rw [Nat.choose_succ_succ, Nat.cast_add, h2, h3]; push_cast; ring
    · rw [Nat.choose_succ_succ, Nat.cast_add, h3, h4]; push_cast; ring
    · rw [Nat.choose_succ_succ, Nat.cast_add, h4, h5]; push_cast; ring

theorem closed_form (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (5 / 6) * (n : ℚ) ^ 5 + 9 * (n : ℚ) ^ 4 + (91 / 6) * (n : ℚ) ^ 3 - 9 * (n : ℚ) ^ 2 := by
  rcases n with _ | n
  · omega
  · rcases n with _ | m
    · have h1 : a 1 = 16 := by rw [a_succ_eq_sumInit 0, dp1_sumInit]
      rw [h1]; norm_num
    · have ha : (a (m + 2) : ℤ) = bTable.sumInit.eval m := by
        rw [a_succ_eq_sumInit (m + 1), sumInit_dpTable_eq_eval m]
      have haq : (a (m + 2) : ℚ) = (bTable.sumInit.eval m : ℚ) := by exact_mod_cast ha
      rw [haq, bTable_sumInit, Vec6.eval]
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := choose_eq_poly m
      push_cast
      rw [h0, h1, h2, h3, h4, h5]
      ring

theorem recurrence (n : ℕ) (hn : 7 ≤ n) :
    (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 15 * (a (n - 2) : ℤ) + 20 * (a (n - 3) : ℤ) -
      15 * (a (n - 4) : ℤ) + 6 * (a (n - 5) : ℤ) - (a (n - 6) : ℤ) := by
  have hq :
      (a n : ℚ) = 6 * (a (n - 1) : ℚ) - 15 * (a (n - 2) : ℚ) + 20 * (a (n - 3) : ℚ) -
        15 * (a (n - 4) : ℚ) + 6 * (a (n - 5) : ℚ) - (a (n - 6) : ℚ) := by
    rw [closed_form n (by omega), closed_form (n - 1) (by omega),
        closed_form (n - 2) (by omega), closed_form (n - 3) (by omega),
        closed_form (n - 4) (by omega), closed_form (n - 5) (by omega),
        closed_form (n - 6) (by omega)]
    have h1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have h3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
    have h4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
    have h5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by rw [Nat.cast_sub (by omega)]; simp
    have h6 : ((n - 6 : ℕ) : ℚ) = (n : ℚ) - 6 := by rw [Nat.cast_sub (by omega)]; simp
    rw [h1, h2, h3, h4, h5, h6]
    ring
  exact_mod_cast hq

lemma coeff_mul_X_pow_rat (f : PowerSeries ℚ) (k n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.X ^ k) = if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  rw [mul_comm, PowerSeries.coeff_X_pow_mul']

theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  set Q : PowerSeries ℚ := (1 - PowerSeries.X) ^ 6
  set P : PowerSeries ℚ :=
    4 * PowerSeries.X * (2 - PowerSeries.X) *
      (2 + 21 * PowerSeries.X + 6 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3)
  have hQ_unit : PowerSeries.constantCoeff Q ≠ 0 := by
    simp [Q, map_pow, map_sub, PowerSeries.constantCoeff_X]
  have hQ_inv : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel Q hQ_unit
  suffices hmul : F * Q = P by
    calc F = F * 1 := (mul_one F).symm
      _ = F * (Q * Q⁻¹) := by rw [hQ_inv]
      _ = (F * Q) * Q⁻¹ := (mul_assoc F Q Q⁻¹).symm
      _ = P * Q⁻¹ := by rw [hmul]
      _ = G := rfl
  have hLHS : F * Q =
      F - PowerSeries.C (6 : ℚ) * (F * PowerSeries.X ^ 1) +
      PowerSeries.C (15 : ℚ) * (F * PowerSeries.X ^ 2) -
      PowerSeries.C (20 : ℚ) * (F * PowerSeries.X ^ 3) +
      PowerSeries.C (15 : ℚ) * (F * PowerSeries.X ^ 4) -
      PowerSeries.C (6 : ℚ) * (F * PowerSeries.X ^ 5) +
      F * PowerSeries.X ^ 6 := by
    simp only [Q, map_ofNat]; ring
  have hRHS : P =
      PowerSeries.C (16 : ℚ) * PowerSeries.X ^ 1 +
      PowerSeries.C (160 : ℚ) * PowerSeries.X ^ 2 -
      PowerSeries.C (36 : ℚ) * PowerSeries.X ^ 3 -
      PowerSeries.C (56 : ℚ) * PowerSeries.X ^ 4 +
      PowerSeries.C (16 : ℚ) * PowerSeries.X ^ 5 := by
    simp only [P, map_ofNat]; ring
  ext n
  rw [hLHS, hRHS]
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, coeff_mul_X_pow_rat,
    PowerSeries.coeff_X_pow, F, PowerSeries.coeff_mk]
  by_cases hn : 7 ≤ n
  · have h0 : n ≠ 0 := by omega
    have h1 : n - 1 ≠ 0 := by omega
    have h2 : n - 2 ≠ 0 := by omega
    have h3 : n - 3 ≠ 0 := by omega
    have h4 : n - 4 ≠ 0 := by omega
    have h5 : n - 5 ≠ 0 := by omega
    have h6 : n - 6 ≠ 0 := by omega
    have hr : (a n : ℚ) = 6 * (a (n - 1) : ℚ) - 15 * (a (n - 2) : ℚ) + 20 * (a (n - 3) : ℚ) -
        15 * (a (n - 4) : ℚ) + 6 * (a (n - 5) : ℚ) - (a (n - 6) : ℚ) := by
      exact_mod_cast recurrence n hn
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 5 by omega,
      h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
    linarith
  · have ha1 : (a 1 : ℚ) = 16 := by rw [closed_form 1 (by decide)]; norm_num
    have ha2 : (a 2 : ℚ) = 256 := by rw [closed_form 2 (by decide)]; norm_num
    have ha3 : (a 3 : ℚ) = 1260 := by rw [closed_form 3 (by decide)]; norm_num
    have ha4 : (a 4 : ℚ) = 3984 := by rw [closed_form 4 (by decide)]; norm_num
    have ha5 : (a 5 : ℚ) = 9900 := by rw [closed_form 5 (by decide)]; norm_num
    have ha6 : (a 6 : ℚ) = 21096 := by rw [closed_form 6 (by decide)]; norm_num
    interval_cases n <;> simp [ha1, ha2, ha3, ha4, ha5, ha6] <;> norm_num

end OMA.P_oeis_a208284

theorem OMA.solution : type_of% @OMA.S_oeis_a208284.main := by
  exact ⟨OMA.P_oeis_a208284.recurrence, OMA.P_oeis_a208284.gen_fun, OMA.P_oeis_a208284.closed_form⟩
