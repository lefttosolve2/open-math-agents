import OMAStatements.S_oeis_a250883
import Mathlib

namespace OMA.ProofA250883

open Finset OMA.S_oeis_a250883

universe u

abbrev Path {V : Type u} (rel : V → V → Prop) (n : ℕ) :=
  {p : Fin (n+1) → V // ∀ i : Fin n, rel (p i.castSucc) (p i.succ)}

abbrev Starts {V : Type u} (rel : V → V → Prop) (n : ℕ) (x : V) :=
  {p : Path rel n // p.1 0 = x}

noncomputable def count {V : Type u} (rel : V → V → Prop) (n : ℕ) (x : V) : ℕ :=
  Nat.card (Starts rel n x)

lemma count_zero {V : Type u} (rel : V → V → Prop) (x : V) : count rel 0 x = 1 := by
  let e : Starts rel 0 x ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨⟨fun _ => x, fun i => Fin.elim0 i⟩, rfl⟩
      left_inv := by
        intro p
        apply Subtype.ext
        apply Subtype.ext
        funext i
        have hi : i = 0 := by
          apply Fin.ext
          have hlt : i.val < 1 := i.isLt
          change i.val = 0
          omega
        change x = p.1.1 i
        rw [hi, p.2]
      right_inv := fun _ => Subsingleton.elim _ _ }
  exact (Nat.card_congr e).trans (by simp)

lemma count_succ {V : Type u} [Fintype V] (rel : V → V → Prop) [DecidableRel rel] (n : ℕ) (x : V) :
    count rel (n+1) x = ∑ y : V, if rel x y then count rel n y else 0 := by
  classical
  let Q := {p : Path rel n // rel x (p.1 0)}
  let e : Starts rel (n+1) x ≃ Q :=
    { toFun := fun p => ⟨⟨fun i => p.1.1 i.succ, fun i => p.1.2 i.succ⟩, by
          have h := p.1.2 (0 : Fin (n+1))
          have h' : rel (p.1.1 0) (p.1.1 (Fin.succ 0)) := h
          rw [p.2] at h'
          exact h'⟩
      invFun := fun p => ⟨⟨Fin.cases x p.1.1, by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · change rel (Fin.cases x p.1.1 0)
                (Fin.cases x p.1.1 (Fin.succ (0 : Fin (n+1))))
            simpa only [Fin.cases_zero, Fin.cases_succ] using p.2
          · simpa using p.1.2 j⟩, by simp⟩
      left_inv := by
        intro p
        apply Subtype.ext
        apply Subtype.ext
        funext i
        change Fin.cases x (fun j => p.1.1 j.succ) i = p.1.1 i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using p.2.symm
        · simp
      right_inv := by
        intro p
        apply Subtype.ext
        apply Subtype.ext
        funext i
        change Fin.cases x p.1.1 i.succ = p.1.1 i
        simp }
  let head (p : Q) : V := p.1.1 0
  calc
    count rel (n+1) x = Nat.card Q := Nat.card_congr e
    _ = ∑ y : V, Nat.card {p : Q // head p = y} := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv head).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : rel x y
      · rw [if_pos h]
        let ey : {p : Q // head p = y} ≃ Starts rel n y :=
          { toFun := fun p => ⟨p.1.1, p.2⟩
            invFun := fun p => ⟨⟨p.1, by simpa only [p.2] using h⟩, p.2⟩
            left_inv := by intro p; rfl
            right_inv := by intro p; rfl }
        exact Nat.card_congr ey
      · rw [if_neg h]
        letI : IsEmpty {p : Q // head p = y} := ⟨fun p => h (by
          have hh : rel x (head p.1) := p.1.2
          rwa [p.2] at hh)⟩
        simp

lemma count_all {V : Type u} [Fintype V] (rel : V → V → Prop) (n : ℕ) :
    Nat.card (Path rel n) = ∑ x : V, count rel n x := by
  unfold count
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv (fun p : Path rel n => p.1 0)).symm

lemma finite_weights {V : Type u} [Fintype V] (rel strict : V → V → Prop)
    [DecidableRel rel] [DecidableRel strict] (rank : V → ℕ)
    (split : ∀ x y, rel x y ↔ x = y ∨ strict x y)
    (raises : ∀ x y, strict x y → rank x < rank y) (cap : ∀ x, rank x ≤ 3)
    (n : ℕ) (x : V) :
    count rel n x = 1 + n * count strict 1 x + n.choose 2 * count strict 2 x +
      n.choose 3 * count strict 3 x := by
  classical
  have vanish (k : ℕ) (v : V) (h : 3 < rank v + k) : count strict k v = 0 := by
    induction k generalizing v with
    | zero => have hb := cap v; omega
    | succ k ih =>
      rw [count_succ]
      apply Finset.sum_eq_zero
      intro w _
      by_cases hw : strict v w
      · have hr := raises v w hw
        rw [if_pos hw]
        exact ih w (by omega)
      · rw [if_neg hw]
  have decompose (v : V) (f : V → ℕ) :
      (∑ y : V, if rel v y then f y else 0) = f v + ∑ y : V, if strict v y then f y else 0 := by
    have h (y : V) : (if rel v y then f y else 0) =
        (if y = v then f y else 0) + (if strict v y then f y else 0) := by
      by_cases hv : y = v
      · subst y
        have hs : ¬ strict v v := fun h => (lt_irrefl _) (raises v v h)
        simp [split, hs]
      · simp [split, hv, Ne.symm hv]
    simp_rw [h, Finset.sum_add_distrib]
    simp
  induction n generalizing x with
  | zero => simp [count_zero]
  | succ n ih =>
    rw [count_succ, decompose, ih]
    simp only [ih]
    have hfold (y : V) :
        (if strict x y then 1 + n*count strict 1 y + n.choose 2*count strict 2 y +
          n.choose 3*count strict 3 y else 0) =
        (if strict x y then count strict 0 y else 0) +
          n*(if strict x y then count strict 1 y else 0) +
          n.choose 2*(if strict x y then count strict 2 y else 0) := by
      by_cases h : strict x y
      · have hr := raises x y h
        have hv := vanish 3 y (by omega)
        simp [h, hv, count_zero]
      · simp [h]
    simp_rw [hfold, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← count_succ strict 0 x, ← count_succ strict 1 x, ← count_succ strict 2 x]
    rw [show (n+1).choose 2 = n.choose 2 + n by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      change n+n.choose 2 = n.choose 2+n
      omega,
      show (n+1).choose 3 = n.choose 3 + n.choose 2 by
        rw [Nat.choose_succ_succ]
        change n.choose 2+n.choose 3 = n.choose 3+n.choose 2
        omega]
    ring

abbrev Col := Fin 7 → Fin 4
abbrev Row (n : ℕ) := Fin (n+1) → Fin 4

def delta (x y : Col) (i : Fin 7) : ℤ := (y i).val - (x i).val

def adjacent (x y : Col) : Prop := ∀ i : Fin 6,
  delta x y i.castSucc ≤ delta x y i.succ ∧
    ((x i.castSucc).val : ℤ) + (x i.succ).val ≤ (y i.castSucc).val + (y i.succ).val

def height (x : Col) : ℕ := (x 6).val

def strict (x y : Col) : Prop := adjacent x y ∧ height x < height y

instance : DecidableRel adjacent := fun x y => by unfold adjacent; infer_instance
instance : DecidableRel strict := fun x y => by unfold strict; infer_instance

lemma adjacent_le {x y : Col} (h : adjacent x y) : height x ≤ height y := by
  have h₅ := h (5 : Fin 6)
  change delta x y 5 ≤ delta x y 6 ∧
      ((x 5).val : ℤ) + (x 6).val ≤ (y 5).val + (y 6).val at h₅
  dsimp [height, delta] at h₅ ⊢
  omega

lemma same_height {x y : Col} (h : adjacent x y) (hh : height x = height y) : x = y := by
  have h0 : delta x y 0 ≤ delta x y 1 ∧
      ((x 0).val : ℤ) + (x 1).val ≤ (y 0).val + (y 1).val := h 0
  have h1 : delta x y 1 ≤ delta x y 2 ∧
      ((x 1).val : ℤ) + (x 2).val ≤ (y 1).val + (y 2).val := h 1
  have h2 : delta x y 2 ≤ delta x y 3 ∧
      ((x 2).val : ℤ) + (x 3).val ≤ (y 2).val + (y 3).val := h 2
  have h3 : delta x y 3 ≤ delta x y 4 ∧
      ((x 3).val : ℤ) + (x 4).val ≤ (y 3).val + (y 4).val := h 3
  have h4 : delta x y 4 ≤ delta x y 5 ∧
      ((x 4).val : ℤ) + (x 5).val ≤ (y 4).val + (y 5).val := h 4
  have h5 : delta x y 5 ≤ delta x y 6 ∧
      ((x 5).val : ℤ) + (x 6).val ≤ (y 5).val + (y 6).val := h 5
  dsimp only [height, delta] at hh h0 h1 h2 h3 h4 h5
  have e0 : (x 0).val = (y 0).val := by omega
  have e1 : (x 1).val = (y 1).val := by omega
  have e2 : (x 2).val = (y 2).val := by omega
  have e3 : (x 3).val = (y 3).val := by omega
  have e4 : (x 4).val = (y 4).val := by omega
  have e5 : (x 5).val = (y 5).val := by omega
  have e6 : (x 6).val = (y 6).val := by omega
  funext i
  apply Fin.ext
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6

lemma adjacent_split (x y : Col) : adjacent x y ↔ x = y ∨ strict x y := by
  constructor
  · intro h
    rcases (adjacent_le h).eq_or_lt with he | hs
    · exact Or.inl (same_height h he)
    · exact Or.inr ⟨h, hs⟩
  · rintro (rfl | hs)
    · intro i
      constructor <;> simp [delta]
    · exact hs.1

lemma original_paths (n : ℕ) : a n = Nat.card (Path adjacent n) := by
  apply Nat.card_congr
  exact
    { toFun := fun p => ⟨fun j i => p.1 i j, fun j i => ⟨p.2.1 i j, p.2.2 i j⟩⟩
      invFun := fun p => ⟨fun i j => p.1 j i, ⟨fun i j => (p.2 j i).1, fun i j => (p.2 j i).2⟩⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }

lemma path_shape (n : ℕ) : a n = 16384 + n * Nat.card (Path strict 1) +
    n.choose 2 * Nat.card (Path strict 2) + n.choose 3 * Nat.card (Path strict 3) := by
  rw [original_paths, count_all adjacent]
  simp_rw [finite_weights adjacent strict height adjacent_split (fun _ _ h => h.2)
    (fun x => Nat.le_of_lt_succ (x 6).isLt) n, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← count_all strict 1, ← count_all strict 2, ← count_all strict 3]
  norm_num [Fintype.card_fun]

def rowDelta {n : ℕ} (x : Row n) (j : Fin n) : ℤ := (x j.succ).val - (x j.castSucc).val

def rowStep (n : ℕ) (x y : Row n) : Prop := ∀ j : Fin n,
  rowDelta y j ≤ rowDelta x j ∧
    ((y j.castSucc).val : ℤ) + (x j.castSucc).val ≤ (y j.succ).val + (x j.succ).val

def increasing (n : ℕ) (x : Row n) : Prop := ∀ j : Fin n, (x j.castSucc).val < (x j.succ).val

instance (n : ℕ) : DecidableRel (rowStep n) := fun x y => by unfold rowStep; infer_instance
instance (n : ℕ) : DecidablePred (increasing n) := fun x => by unfold increasing; infer_instance

lemma transpose_count (n : ℕ) : Nat.card (Path strict n) =
    ∑ x : Row n, if increasing n x then count (rowStep n) 6 x else 0 := by
  classical
  let Q := {p : Path (rowStep n) 6 // increasing n (p.1 0)}
  let e : Path strict n ≃ Q :=
    { toFun := fun p => ⟨⟨fun i j => p.1 j i.rev, by
          intro i j
          have h := (p.2 j).1 i.rev
          simpa only [rowDelta, delta, Fin.rev_castSucc, Fin.rev_succ] using h⟩, by
          intro j
          exact (p.2 j).2⟩
      invFun := fun p => ⟨fun j i => p.1.1 i.rev j, by
        intro j
        refine ⟨?_, ?_⟩
        · intro i
          have h := p.1.2 i.rev j
          simpa only [rowDelta, delta, Fin.rev_castSucc, Fin.rev_succ] using h
        · exact p.2 j⟩
      left_inv := by
        intro p
        apply Subtype.ext
        funext j i
        change p.1 j i.rev.rev = p.1 j i
        rw [Fin.rev_rev]
      right_inv := by
        intro p
        apply Subtype.ext
        apply Subtype.ext
        funext i j
        change p.1.1 i.rev.rev j = p.1.1 i j
        rw [Fin.rev_rev] }
  let head (p : Q) : Row n := p.1.1 0
  calc
    Nat.card (Path strict n) = Nat.card Q := Nat.card_congr e
    _ = ∑ x : Row n, Nat.card {p : Q // head p = x} := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv head).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : increasing n x
      · rw [if_pos h]
        let ex : {p : Q // head p = x} ≃ Starts (rowStep n) 6 x :=
          { toFun := fun p => ⟨p.1.1, p.2⟩
            invFun := fun p => ⟨⟨p.1, by simpa only [p.2] using h⟩, p.2⟩
            left_inv := by intro p; rfl
            right_inv := by intro p; rfl }
        exact Nat.card_congr ex
      · rw [if_neg h]
        letI : IsEmpty {p : Q // head p = x} := ⟨fun p => h (by
          have hh : increasing n (head p.1) := p.1.2
          rwa [p.2] at hh)⟩
        simp



def rowIndex (n : ℕ) (x : Row n) : ℕ :=
  ∑ j : Fin (n+1), (x j).val * 4^j.val

def rowGood (n : ℕ) (x : Row n) : Prop := ∀ j : Fin n, (x j.castSucc).val ≤ (x j.succ).val

instance (n : ℕ) : DecidablePred (rowGood n) := fun x => by unfold rowGood; infer_instance

lemma good_of_step {n : ℕ} {x y : Row n} (h : rowStep n x y) : rowGood n x := by
  intro j
  have hh := h j
  dsimp [rowDelta] at hh
  omega

def table1 (k : ℕ) (x : Row 1) : ℕ :=
  ([[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [4, 0, 0, 0, 10, 4, 0, 0, 14, 10, 4, 0, 16, 14, 10, 4],
    [16, 0, 0, 0, 46, 16, 0, 0, 74, 46, 16, 0, 90, 74, 46, 16],
    [64, 0, 0, 0, 202, 64, 0, 0, 350, 202, 64, 0, 440, 350, 202, 64],
    [256, 0, 0, 0, 862, 256, 0, 0, 1562, 862, 256, 0, 2002, 1562, 862, 256],
    [1024, 0, 0, 0, 3610, 1024, 0, 0, 6734, 3610, 1024, 0, 8736, 6734, 3610, 1024],
    [4096, 0, 0, 0, 14926, 4096, 0, 0, 28394, 14926, 4096, 0, 37130, 28394, 14926, 4096]].getD k []).getD (rowIndex 1 x) 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma table1_good : ∀ k : Fin 6, ∀ x : Row 1, rowGood 1 x →
    table1 (k.val+1) x = ∑ y : Row 1, if rowStep 1 x y then table1 k.val y else 0 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma table1_bad : ∀ k : Fin 6, ∀ x : Row 1, ¬ rowGood 1 x → table1 (k.val+1) x = 0 := by
  decide +kernel

lemma table1_step (k : Fin 6) (x : Row 1) :
    table1 (k.val+1) x = ∑ y : Row 1, if rowStep 1 x y then table1 k.val y else 0 := by
  by_cases h : rowGood 1 x
  · exact table1_good k x h
  · rw [table1_bad k x h]
    symm
    apply Finset.sum_eq_zero
    intro y _
    have hn : ¬ rowStep 1 x y := fun p => h (good_of_step p)
    rw [if_neg hn]

set_option maxRecDepth 20000 in
lemma table1_zero : ∀ x : Row 1, table1 0 x = 1 := by
  decide +kernel

lemma table1_correct (k : ℕ) (h : k ≤ 6) (x : Row 1) : count (rowStep 1) k x = table1 k x := by
  induction k generalizing x with
  | zero => rw [count_zero, table1_zero]
  | succ k ih =>
    rw [count_succ, table1_step ⟨k, by omega⟩]
    simp only [ih (by omega)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma table1_total : (∑ x : Row 1, if increasing 1 x then table1 6 x else 0) = 138696 := by
  decide +kernel

lemma strict1_total : Nat.card (Path strict 1) = 138696 := by
  rw [transpose_count]
  simp only [table1_correct 6 (by decide)]
  exact table1_total

def table2 (k : ℕ) (x : Row 2) : ℕ :=
  ([[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      10, 0, 0, 0, 10, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      14, 0, 0, 0, 26, 10, 0, 0, 14, 10, 4, 0, 0, 0, 0, 0,
      16, 0, 0, 0, 36, 14, 0, 0, 36, 26, 10, 0, 16, 14, 10, 4],
    [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      46, 0, 0, 0, 46, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      74, 0, 0, 0, 128, 46, 0, 0, 74, 46, 16, 0, 0, 0, 0, 0,
      90, 0, 0, 0, 192, 74, 0, 0, 192, 128, 46, 0, 90, 74, 46, 16],
    [64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      202, 0, 0, 0, 202, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      350, 0, 0, 0, 596, 202, 0, 0, 350, 202, 64, 0, 0, 0, 0, 0,
      440, 0, 0, 0, 936, 350, 0, 0, 936, 596, 202, 0, 440, 350, 202, 64],
    [256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      862, 0, 0, 0, 862, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      1562, 0, 0, 0, 2660, 862, 0, 0, 1562, 862, 256, 0, 0, 0, 0, 0,
      2002, 0, 0, 0, 4296, 1562, 0, 0, 4296, 2660, 862, 0, 2002, 1562, 862, 256],
    [1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      3610, 0, 0, 0, 3610, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      6734, 0, 0, 0, 11516, 3610, 0, 0, 6734, 3610, 1024, 0, 0, 0, 0, 0,
      8736, 0, 0, 0, 18936, 6734, 0, 0, 18936, 11516, 3610, 0, 8736, 6734, 3610, 1024],
    [4096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      14926, 0, 0, 0, 14926, 4096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      28394, 0, 0, 0, 48788, 14926, 0, 0, 28394, 14926, 4096, 0, 0, 0, 0, 0,
      37130, 0, 0, 0, 81192, 28394, 0, 0, 81192, 48788, 14926, 0, 37130, 28394, 14926, 4096]].getD k []).getD (rowIndex 2 x) 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma table2_good : ∀ k : Fin 6, ∀ x : Row 2, rowGood 2 x →
    table2 (k.val+1) x = ∑ y : Row 2, if rowStep 2 x y then table2 k.val y else 0 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma table2_bad : ∀ k : Fin 6, ∀ x : Row 2, ¬ rowGood 2 x → table2 (k.val+1) x = 0 := by
  decide +kernel

lemma table2_step (k : Fin 6) (x : Row 2) :
    table2 (k.val+1) x = ∑ y : Row 2, if rowStep 2 x y then table2 k.val y else 0 := by
  by_cases h : rowGood 2 x
  · exact table2_good k x h
  · rw [table2_bad k x h]
    symm
    apply Finset.sum_eq_zero
    intro y _
    have hn : ¬ rowStep 2 x y := fun p => h (good_of_step p)
    rw [if_neg hn]

set_option maxRecDepth 20000 in
lemma table2_zero : ∀ x : Row 2, table2 0 x = 1 := by
  decide +kernel

lemma table2_correct (k : ℕ) (h : k ≤ 6) (x : Row 2) : count (rowStep 2) k x = table2 k x := by
  induction k generalizing x with
  | zero => rw [count_zero, table2_zero]
  | succ k ih =>
    rw [count_succ, table2_step ⟨k, by omega⟩]
    simp only [ih (by omega)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma table2_total : (∑ x : Row 2, if increasing 2 x then table2 6 x else 0) = 259960 := by
  decide +kernel

lemma strict2_total : Nat.card (Path strict 2) = 259960 := by
  rw [transpose_count]
  simp only [table2_correct 6 (by decide)]
  exact table2_total

def table3 (k : ℕ) (x : Row 3) : ℕ :=
  ([[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      10, 0, 0, 0, 10, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      26, 0, 0, 0, 26, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      14, 0, 0, 0, 26, 10, 0, 0, 14, 10, 4, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      36, 0, 0, 0, 36, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      36, 0, 0, 0, 68, 26, 0, 0, 36, 26, 10, 0, 0, 0, 0, 0,
      16, 0, 0, 0, 36, 14, 0, 0, 36, 26, 10, 0, 16, 14, 10, 4],
    [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      46, 0, 0, 0, 46, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      128, 0, 0, 0, 128, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      74, 0, 0, 0, 128, 46, 0, 0, 74, 46, 16, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      192, 0, 0, 0, 192, 74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      192, 0, 0, 0, 330, 128, 0, 0, 192, 128, 46, 0, 0, 0, 0, 0,
      90, 0, 0, 0, 192, 74, 0, 0, 192, 128, 46, 0, 90, 74, 46, 16],
    [64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      202, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      202, 0, 0, 0, 202, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      596, 0, 0, 0, 596, 202, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      350, 0, 0, 0, 596, 202, 0, 0, 350, 202, 64, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      936, 0, 0, 0, 936, 350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      936, 0, 0, 0, 1576, 596, 0, 0, 936, 596, 202, 0, 0, 0, 0, 0,
      440, 0, 0, 0, 936, 350, 0, 0, 936, 596, 202, 0, 440, 350, 202, 64],
    [256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      862, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      862, 0, 0, 0, 862, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      1562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      2660, 0, 0, 0, 2660, 862, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      1562, 0, 0, 0, 2660, 862, 0, 0, 1562, 862, 256, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      2002, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      4296, 0, 0, 0, 4296, 1562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      4296, 0, 0, 0, 7226, 2660, 0, 0, 4296, 2660, 862, 0, 0, 0, 0, 0,
      2002, 0, 0, 0, 4296, 1562, 0, 0, 4296, 2660, 862, 0, 2002, 1562, 862, 256],
    [1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      3610, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      3610, 0, 0, 0, 3610, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      6734, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      11516, 0, 0, 0, 11516, 3610, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      6734, 0, 0, 0, 11516, 3610, 0, 0, 6734, 3610, 1024, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      8736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      18936, 0, 0, 0, 18936, 6734, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      18936, 0, 0, 0, 31968, 11516, 0, 0, 18936, 11516, 3610, 0, 0, 0, 0, 0,
      8736, 0, 0, 0, 18936, 6734, 0, 0, 18936, 11516, 3610, 0, 8736, 6734, 3610, 1024],
    [4096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      14926, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      14926, 0, 0, 0, 14926, 4096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      28394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      48788, 0, 0, 0, 48788, 14926, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      28394, 0, 0, 0, 48788, 14926, 0, 0, 28394, 14926, 4096, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      37130, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      81192, 0, 0, 0, 81192, 28394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      81192, 0, 0, 0, 137650, 48788, 0, 0, 81192, 48788, 14926, 0, 0, 0, 0, 0,
      37130, 0, 0, 0, 81192, 28394, 0, 0, 81192, 48788, 14926, 0, 37130, 28394, 14926, 4096]].getD k []).getD (rowIndex 3 x) 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma table3_good : ∀ k : Fin 6, ∀ x : Row 3, rowGood 3 x →
    table3 (k.val+1) x = ∑ y : Row 3, if rowStep 3 x y then table3 k.val y else 0 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma table3_bad : ∀ k : Fin 6, ∀ x : Row 3, ¬ rowGood 3 x → table3 (k.val+1) x = 0 := by
  decide +kernel

lemma table3_step (k : Fin 6) (x : Row 3) :
    table3 (k.val+1) x = ∑ y : Row 3, if rowStep 3 x y then table3 k.val y else 0 := by
  by_cases h : rowGood 3 x
  · exact table3_good k x h
  · rw [table3_bad k x h]
    symm
    apply Finset.sum_eq_zero
    intro y _
    have hn : ¬ rowStep 3 x y := fun p => h (good_of_step p)
    rw [if_neg hn]

set_option maxRecDepth 20000 in
lemma table3_zero : ∀ x : Row 3, table3 0 x = 1 := by
  decide +kernel

lemma table3_correct (k : ℕ) (h : k ≤ 6) (x : Row 3) : count (rowStep 3) k x = table3 k x := by
  induction k generalizing x with
  | zero => rw [count_zero, table3_zero]
  | succ k ih =>
    rw [count_succ, table3_step ⟨k, by omega⟩]
    simp only [ih (by omega)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma table3_total : (∑ x : Row 3, if increasing 3 x then table3 6 x else 0) = 137650 := by
  decide +kernel

lemma strict3_total : Nat.card (Path strict 3) = 137650 := by
  rw [transpose_count]
  simp only [table3_correct 6 (by decide)]
  exact table3_total

lemma expanded (n : ℕ) : a n = 16384 + n*138696 + n.choose 2*259960 + n.choose 3*137650 := by
  rw [path_shape, strict1_total, strict2_total, strict3_total]

lemma fourth_difference {K : Type*} [CommRing K] (n : ℕ) :
    (a (n+4) : K) - 4*a (n+3) + 6*a (n+2) - 4*a (n+1) + a n = 0 := by
  simp only [expanded, Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]
  push_cast
  ring

lemma recurrence (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+4 := ⟨n-4, by omega⟩
  change (a (m+4) : ℤ) = 4*a (m+3) - 6*a (m+2) + 4*a (m+1) - a m
  linear_combination fourth_difference (K := ℤ) m

open PowerSeries

lemma generating : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X)^4 =
    2 * X * (77540 - 33292 * X + 32769 * X^2 - 8192 * X^3) := by
  let f (n : ℕ) : ℚ := if n = 0 then 0 else a n
  let F := mk f
  change F * (1-X)^4 = _
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f 1 = 155080 := by norm_num [f,expanded,Nat.choose]
  have h2 : f 2 = 553736 := by norm_num [f,expanded,Nat.choose]
  have h3 : f 3 = 1350002 := by norm_num [f,expanded,Nat.choose]
  have h4 : f 4 = 2681528 := by norm_num [f,expanded,Nat.choose]
  have hd (n : ℕ) : f (n+5) - 4*f (n+4) + 6*f (n+3) - 4*f (n+2) + f (n+1) = 0 := by
    simp only [f, if_neg (show n+5 ≠ 0 by omega), if_neg (show n+4 ≠ 0 by omega),
      if_neg (show n+3 ≠ 0 by omega), if_neg (show n+2 ≠ 0 by omega), if_neg (show n+1 ≠ 0 by omega)]
    exact fourth_difference (K := ℚ) (n+1)
  have hl : F * (1-X)^4 = F - (C (4:ℚ)*F)*X + (C (6:ℚ)*F)*X^2 - (C (4:ℚ)*F)*X^3 + F*X^4 := by
    simp only [map_ofNat]
    ring
  have hr : 2 * X * (77540 - 33292 * X + 32769 * X^2 - 8192 * X^3) =
      X * C (155080:ℚ) - X^2 * C (66584:ℚ) + X^3 * C (65538:ℚ) - X^4*C (16384:ℚ) := by
    simp only [map_ofNat]
    ring
  rw [hl,hr]
  apply PowerSeries.ext
  intro n
  have shift (q : PowerSeries ℚ) : coeff n (q*X) = if 1 ≤ n then coeff (n-1) q else 0 := by
    simpa only [pow_one] using PowerSeries.coeff_mul_X_pow' q 1 n
  dsimp only [F]
  simp only [map_sub,map_add,shift,coeff_mul_X_pow',coeff_C_mul,coeff_mul_C,coeff_mk,coeff_X,coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | n
  all_goals
    first
    | have h := hd n
      simp only [if_pos (show 1 ≤ n+5 by omega), if_pos (show 2 ≤ n+5 by omega),
        if_pos (show 3 ≤ n+5 by omega), if_pos (show 4 ≤ n+5 by omega), if_neg (show n+5 ≠ 1 by omega),
        if_neg (show n+5 ≠ 2 by omega), if_neg (show n+5 ≠ 3 by omega), if_neg (show n+5 ≠ 4 by omega),
        zero_mul, zero_add, sub_zero]
      exact h
    | norm_num [h0,h1,h2,h3,h4]

end OMA.ProofA250883

open OMA.ProofA250883 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250883.main := ⟨generating, recurrence⟩
