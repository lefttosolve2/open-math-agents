import OMAStatements.S_oeis_a253493
import Mathlib

open OMA.S_oeis_a253493
open PowerSeries

namespace P253493

/-! ### Part 1: Fast BST-based DP Engine (`NatTree`) -/

inductive NatTree where
  | leaf
  | node (k v : ℕ) (l r : NatTree)
  | branch (l r : NatTree)

def NatTree.insertBST (k v : ℕ) : NatTree → NatTree
  | .leaf => .node k v .leaf .leaf
  | .node k' v' l r =>
    if k = k' then .node k' (v' + v) l r
    else if k < k' then .node k' v' (l.insertBST k v) r
    else .node k' v' l (r.insertBST k v)
  | .branch l r => .branch (l.insertBST k v) r

def NatTree.insertAux : ℕ → ℕ → ℕ → ℕ → NatTree → NatTree
  | 0, _, k, v, t => t.insertBST k v
  | d + 1, bits, k, v, .leaf =>
    if bits % 2 = 0 then .branch (insertAux d (bits / 2) k v .leaf) .leaf
    else .branch .leaf (insertAux d (bits / 2) k v .leaf)
  | d + 1, bits, k, v, .branch l r =>
    if bits % 2 = 0 then .branch (insertAux d (bits / 2) k v l) r
    else .branch l (insertAux d (bits / 2) k v r)
  | d + 1, _, k, v, t => t.insertBST k v

def NatTree.insertAdd (k v : ℕ) (t : NatTree) : NatTree :=
  t.insertAux 8 k k v

def NatTree.eval (f : ℕ → ℕ) : NatTree → ℕ
  | .leaf => 0
  | .node k v l r => v * f k + l.eval f + r.eval f
  | .branch l r => l.eval f + r.eval f

def NatTree.merge : NatTree → NatTree → NatTree
  | .leaf, t2 => t2
  | t1, .leaf => t1
  | .branch l1 r1, .branch l2 r2 => .branch (l1.merge l2) (r1.merge r2)
  | .node k v l r, t2 => r.merge (l.merge (t2.insertBST k v))
  | .branch l1 r1, .node k v l2 r2 => .branch (l1.merge (.node k v l2 r2)) r1

def NatTree.mergeList : List NatTree → NatTree
  | [] => .leaf
  | t :: ts => t.merge (mergeList ts)

def NatTree.step (next : ℕ → List (ℕ × ℕ)) : NatTree → NatTree
  | .leaf => .leaf
  | .node k v l r =>
    let cur : NatTree := (next k).foldl (fun a p => a.insertAdd p.1 (v * p.2)) .leaf
    cur.merge ((l.step next).merge (r.step next))
  | .branch l r => (l.step next).merge (r.step next)

lemma NatTree.eval_insertBST (f : ℕ → ℕ) (k v : ℕ) (t : NatTree) :
    (t.insertBST k v).eval f = t.eval f + v * f k := by
  induction t with
  | leaf => simp [insertBST, eval]
  | node k' v' l r ihl ihr =>
    simp only [insertBST]
    split_ifs with h1 h2
    · subst h1; simp [eval]; ring
    · simp [eval, ihl]; ring
    · simp [eval, ihr]; ring
  | branch l r ihl _ =>
    simp [insertBST, eval, ihl]; ring

lemma NatTree.eval_insertAux (f : ℕ → ℕ) (d bits k v : ℕ) (t : NatTree) :
    (t.insertAux d bits k v).eval f = t.eval f + v * f k := by
  induction d generalizing bits t with
  | zero => exact eval_insertBST f k v t
  | succ d ih =>
    cases t with
    | leaf =>
      simp only [insertAux]
      split_ifs <;> simp [eval, ih]
    | node k' v' l r =>
      exact eval_insertBST f k v (.node k' v' l r)
    | branch l r =>
      simp only [insertAux]
      split_ifs <;> simp [eval, ih] <;> ring

lemma NatTree.eval_insertAdd (f : ℕ → ℕ) (k v : ℕ) (t : NatTree) :
    (t.insertAdd k v).eval f = t.eval f + v * f k :=
  eval_insertAux f 8 k k v t

lemma NatTree.eval_merge (f : ℕ → ℕ) (t1 t2 : NatTree) :
    (t1.merge t2).eval f = t1.eval f + t2.eval f := by
  induction t1 generalizing t2 with
  | leaf => simp [merge, eval]
  | node k v l r ihl ihr =>
    cases t2 with
    | leaf => simp [merge, eval]
    | node k2 v2 l2 r2 =>
      simp only [merge, ihr, ihl, eval_insertBST, eval]; ring
    | branch l2 r2 =>
      simp only [merge, ihr, ihl, eval_insertBST, eval]; ring
  | branch l1 r1 ihl ihr =>
    cases t2 with
    | leaf => simp [merge, eval]
    | node k2 v2 l2 r2 =>
      simp only [merge, eval, ihl]; ring
    | branch l2 r2 =>
      simp only [merge, eval, ihl, ihr]; ring

lemma NatTree.eval_mergeList (f : ℕ → ℕ) (l : List NatTree) :
    (NatTree.mergeList l).eval f = (l.map (NatTree.eval f)).sum := by
  induction l with
  | nil => simp [mergeList, eval]
  | cons t ts ih => simp [mergeList, eval_merge, ih]

lemma NatTree.eval_mergeList_map {α : Type} (f : ℕ → ℕ) (l : List α) (g : α → NatTree) :
    (NatTree.mergeList (l.map g)).eval f = (l.map fun x => (g x).eval f).sum := by
  rw [eval_mergeList, List.map_map]; rfl

lemma NatTree.eval_foldl_insertAdd (f : ℕ → ℕ) (v : ℕ) (l : List (ℕ × ℕ)) (acc : NatTree) :
    (l.foldl (fun a p => a.insertAdd p.1 (v * p.2)) acc).eval f =
      acc.eval f + v * (l.map (fun p => p.2 * f p.1)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, NatTree.eval_insertAdd]
    ring

lemma NatTree.eval_step (next : ℕ → List (ℕ × ℕ)) (f : ℕ → ℕ) (t : NatTree) :
    (t.step next).eval f = t.eval (fun k => ((next k).map (fun p => p.2 * f p.1)).sum) := by
  induction t with
  | leaf => simp [step, eval]
  | node k v l r ihl ihr =>
    simp only [step, eval_merge, eval_foldl_insertAdd, eval, zero_add, ihl, ihr]
    ring
  | branch l r ihl ihr =>
    simp only [step, eval_merge, eval, ihl, ihr]

/-! ### Part 2: Column-by-column DP for `a 1`, `a 2`, `a 3` -/

def subDiffGen {n m : ℕ} (A : Fin (n + 1) → Fin (m + 1) → Fin 3) (i : Fin n) (j : Fin m) : ℤ :=
  ((A i.castSucc j.castSucc : ℕ) : ℤ) + ((A i.succ j.succ : ℕ) : ℤ) -
    ((A i.castSucc j.succ : ℕ) : ℤ) - ((A i.succ j.castSucc : ℕ) : ℤ)

def ValidGen {n m : ℕ} (A : Fin (n + 1) → Fin (m + 1) → Fin 3) : Prop :=
  (∀ (i : Fin n) (j : Fin (m - 1)),
    subDiffGen A i ⟨j.val, by omega⟩ ≤ subDiffGen A i ⟨j.val + 1, by omega⟩) ∧
  (∀ (i : Fin (n - 1)) (j : Fin m),
    subDiffGen A ⟨i.val, by omega⟩ j ≤ subDiffGen A ⟨i.val + 1, by omega⟩ j) ∧
  (∀ (i : Fin (n - 1)) (j : Fin (m - 1)),
    subDiffGen A ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩ ≤
      subDiffGen A ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩)

lemma isValid_iff_validGen {n : ℕ} (A : Fin (n + 1) → Fin 7 → Fin 3) :
    IsValid A ↔ ValidGen A := by
  constructor <;> rintro ⟨h1, h2, h3⟩
  · refine ⟨fun i j => h1 i j, fun i j => h2 i j, fun i j => h3 i j⟩
  · refine ⟨fun i j => h1 i j, fun i j => h2 i j, fun i j => h3 i j⟩

open Classical in
lemma card_validGen_6 (n : ℕ) :
    a n = Fintype.card { A : Fin (n + 1) → Fin 7 → Fin 3 // ValidGen A } := by
  unfold a
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight isValid_iff_validGen

def intRange (lo hi : ℤ) : List ℤ :=
  if lo ≤ hi then (List.range (hi - lo + 1).toNat).map (fun i => lo + (i : ℤ)) else []

lemma mem_intRange {lo hi x : ℤ} : x ∈ intRange lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  unfold intRange
  split_ifs with h
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi', rfl⟩
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨(x - lo).toNat, ?_, ?_⟩ <;> omega
  · simp only [List.not_mem_nil, false_iff]
    omega

lemma nodup_intRange (lo hi : ℤ) : (intRange lo hi).Nodup := by
  unfold intRange
  split_ifs
  · exact (List.nodup_range).map (fun a b hab => by omega)
  · exact List.nodup_nil

lemma list_sum_map_eq_finset {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup) (g : α → ℕ) :
    (l.map g).sum = ∑ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

/-- Column-peeling equivalence for `ValidGen`. -/
def peelLastCol {n m : ℕ} (A : Fin (n + 1) → Fin (m + 2) → Fin 3) :
    (Fin (n + 1) → Fin (m + 1) → Fin 3) × (Fin (n + 1) → Fin 3) :=
  (fun i j => A i j.castSucc, fun i => A i (Fin.last (m + 1)))

def glueLastCol {n m : ℕ} (p : (Fin (n + 1) → Fin (m + 1) → Fin 3) × (Fin (n + 1) → Fin 3)) :
    Fin (n + 1) → Fin (m + 2) → Fin 3 :=
  fun i j => if h : j.val < m + 1 then p.1 i ⟨j.val, h⟩ else p.2 i

def peelEquiv (n m : ℕ) :
    (Fin (n + 1) → Fin (m + 2) → Fin 3) ≃
      (Fin (n + 1) → Fin (m + 1) → Fin 3) × (Fin (n + 1) → Fin 3) where
  toFun := peelLastCol
  invFun := glueLastCol
  left_inv A := by
    funext i j
    simp only [glueLastCol, peelLastCol]
    split_ifs with h
    · rfl
    · congr 1; ext; simp [Fin.last]; omega
  right_inv p := by
    rcases p with ⟨B, c⟩
    ext i j
    · simp [peelLastCol, glueLastCol, j.isLt]
    · simp [peelLastCol, glueLastCol]

def col2Equiv (n : ℕ) :
    (Fin (n + 1) → Fin 2 → Fin 3) ≃ (Fin (n + 1) → Fin 3) × (Fin (n + 1) → Fin 3) where
  toFun A := (fun r => A r 0, fun r => A r 1)
  invFun p := fun r j => if j = 0 then p.1 r else p.2 r
  left_inv A := by funext r j; fin_cases j <;> rfl
  right_inv p := by rcases p with ⟨c0, c1⟩; rfl

def colDiff {n : ℕ} (c : Fin (n + 1) → Fin 3) (i : Fin n) : ℤ :=
  ((c i.succ : ℕ) : ℤ) - ((c i.castSucc : ℕ) : ℤ)

lemma subDiffGen_eq_colDiff {n m : ℕ} (A : Fin (n + 1) → Fin (m + 1) → Fin 3)
    (i : Fin n) (j : Fin m) :
    subDiffGen A i j = colDiff (fun r => A r j.succ) i - colDiff (fun r => A r j.castSucc) i := by
  unfold subDiffGen colDiff
  ring

/-- Step validity when appending column `c` to a valid `(n+1) × (m+1)` array with `m ≥ 1`. -/
def ValidStep {n : ℕ} (prevDC prevD : Fin n → ℤ) (c : Fin (n + 1) → Fin 3) : Prop :=
  let newD : Fin n → ℤ := fun i => colDiff c i - prevDC i
  (∀ i : Fin n, prevD i ≤ newD i) ∧
  (∀ i : Fin (n - 1), newD ⟨i.val, by omega⟩ ≤ newD ⟨i.val + 1, by omega⟩) ∧
  (∀ i : Fin (n - 1), newD ⟨i.val, by omega⟩ ≤ prevD ⟨i.val + 1, by omega⟩)

lemma validGen_succ_iff {n m : ℕ} (hm : 1 ≤ m)
    (B : Fin (n + 1) → Fin (m + 1) → Fin 3) (c : Fin (n + 1) → Fin 3) :
    ValidGen (glueLastCol (B, c)) ↔
      ValidGen B ∧
      ValidStep (colDiff (fun r => B r (Fin.last m)))
        (fun i => subDiffGen B i ⟨m - 1, by omega⟩) c := by
  have hsub_lt : ∀ (i : Fin n) (j : Fin (m + 1)) (hj : j.val < m),
      subDiffGen (glueLastCol (B, c)) i j = subDiffGen B i ⟨j.val, hj⟩ := by
    intro i j hj
    unfold subDiffGen glueLastCol
    have h1 : j.castSucc.val < m + 1 := by simp; omega
    have h2 : j.succ.val < m + 1 := by simp; omega
    simp [h1, h2]
    rfl
  have hsub_last : ∀ (i : Fin n),
      subDiffGen (glueLastCol (B, c)) i (Fin.last m) =
        colDiff c i - colDiff (fun r => B r (Fin.last m)) i := by
    intro i
    rw [subDiffGen_eq_colDiff]
    unfold glueLastCol colDiff
    have h1 : (Fin.last m).castSucc.val < m + 1 := by simp
    have h2 : ¬ (Fin.last m).succ.val < m + 1 := by simp
    simp [h1, h2]
    rfl
  constructor
  · rintro ⟨hH, hV, hA⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i j
      have := hH i ⟨j.val, by omega⟩
      rw [hsub_lt i ⟨j.val, by omega⟩ (by dsimp; omega), hsub_lt i ⟨j.val + 1, by omega⟩ (by dsimp; omega)] at this
      exact this
    · intro i j
      have := hV i ⟨j.val, by omega⟩
      rw [hsub_lt _ ⟨j.val, by omega⟩ (by dsimp; omega), hsub_lt _ ⟨j.val, by omega⟩ (by dsimp; omega)] at this
      exact this
    · intro i j
      have := hA i ⟨j.val, by omega⟩
      rw [hsub_lt _ ⟨j.val + 1, by omega⟩ (by dsimp; omega), hsub_lt _ ⟨j.val, by omega⟩ (by dsimp; omega)] at this
      exact this
    · intro i
      have := hH i ⟨m - 1, by omega⟩
      have heq1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).val < m := by dsimp; omega
      have heq2 : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp; omega
      rw [hsub_lt i ⟨m - 1, by omega⟩ heq1, heq2, hsub_last i] at this
      exact this
    · intro i
      have := hV i (Fin.last m)
      rw [hsub_last, hsub_last] at this
      exact this
    · intro i
      have := hA i ⟨m - 1, by omega⟩
      have heq1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).val < m := by dsimp; omega
      have heq2 : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp; omega
      rw [heq2, hsub_last, hsub_lt _ ⟨m - 1, by omega⟩ heq1] at this
      exact this
  · rintro ⟨⟨hH, hV, hA⟩, sH, sV, sA⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      rcases lt_or_eq_of_le (show j.val ≤ m - 1 by omega) with hj | hj
      · rw [hsub_lt i ⟨j.val, by omega⟩ (by dsimp; omega), hsub_lt i ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
        exact hH i ⟨j.val, by omega⟩
      · have heq2 : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp; omega
        rw [hsub_lt i ⟨j.val, by omega⟩ (by dsimp; omega), heq2, hsub_last i]
        have heq1 : (⟨j.val, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; exact hj
        rw [heq1]; exact sH i
    · intro i j
      rcases lt_or_eq_of_le (show j.val ≤ m by omega) with hj | hj
      · rw [hsub_lt _ j hj, hsub_lt _ j hj]
        exact hV i ⟨j.val, hj⟩
      · have heq : j = Fin.last m := by ext; exact hj
        rw [heq, hsub_last, hsub_last]
        exact sV i
    · intro i j
      rcases lt_or_eq_of_le (show j.val ≤ m - 1 by omega) with hj | hj
      · rw [hsub_lt _ ⟨j.val + 1, by omega⟩ (by dsimp; omega), hsub_lt _ ⟨j.val, by omega⟩ (by dsimp; omega)]
        exact hA i ⟨j.val, by omega⟩
      · have heq2 : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp; omega
        rw [heq2, hsub_last, hsub_lt _ ⟨j.val, by omega⟩ (by dsimp; omega)]
        have heq1 : (⟨j.val, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; exact hj
        rw [heq1]; exact sA i

/-! #### Explicit `n = 1` DP -/

def enc1 (dc0 d0 : ℤ) : ℕ := (dc0 + 2).toNat * 9 + (d0 + 4).toNat

def w1 (dc0 : ℤ) : ℕ :=
  if dc0 = 0 then 3 else if dc0 = 1 ∨ dc0 = -1 then 2 else if dc0 = 2 ∨ dc0 = -2 then 1 else 0

def next1 (k : ℕ) : List (ℕ × ℕ) :=
  let dc0 : ℤ := (k / 9 : ℕ) - 2
  let d0 : ℤ := (k % 9 : ℕ) - 4
  (intRange (max (-2) (dc0 + d0)) 2).map (fun dc0' => (enc1 dc0' (dc0' - dc0), w1 dc0'))

def initTree1 : NatTree :=
  (intRange (-2) 2).foldl (fun acc a0 =>
    (intRange (-2) 2).foldl (fun acc2 b0 =>
      acc2.insertAdd (enc1 b0 (b0 - a0)) (w1 a0 * w1 b0)) acc) .leaf

def endKey1 {m : ℕ} (hm : 1 ≤ m) (A : Fin 2 → Fin (m + 1) → Fin 3) : ℕ :=
  enc1 (colDiff (fun r => A r (Fin.last m)) 0) (subDiffGen A 0 ⟨m - 1, by omega⟩)

lemma card_col1 (dc0 : ℤ) :
    Fintype.card { c : Fin 2 → Fin 3 // colDiff c 0 = dc0 } = w1 dc0 := by
  by_cases h : -2 ≤ dc0 ∧ dc0 ≤ 2
  · rcases h with ⟨h1, h2⟩
    interval_cases dc0 <;> decide
  · have hw : w1 dc0 = 0 := by unfold w1; split_ifs <;> omega
    rw [hw]
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun ⟨c, hc⟩ => ?_⟩
    have hc0 : (c 0).val < 3 := (c 0).isLt
    have hc1 : (c 1).val < 3 := (c 1).isLt
    unfold colDiff at hc
    omega

open Classical in
lemma next1_sound (dc0 d0 : ℤ) (hdc : -2 ≤ dc0 ∧ dc0 ≤ 2) (hd : -4 ≤ d0 ∧ d0 ≤ 4) (f : ℕ → ℕ) :
    (∑ c : Fin 2 → Fin 3,
      if ValidStep (fun _ => dc0) (fun _ => d0) c
      then f (enc1 (colDiff c 0) (colDiff c 0 - dc0)) else 0) =
    ((next1 (enc1 dc0 d0)).map (fun p => p.2 * f p.1)).sum := by
  have hdec1 : (enc1 dc0 d0 / 9 : ℕ) - (2 : ℤ) = dc0 := by unfold enc1; omega
  have hdec2 : (enc1 dc0 d0 % 9 : ℕ) - (4 : ℤ) = d0 := by unfold enc1; omega
  unfold next1
  rw [hdec1, hdec2, List.map_map]
  rw [list_sum_map_eq_finset _ (nodup_intRange _ _)]
  set S := (intRange (max (-2) (dc0 + d0)) 2).toFinset
  have hiff : ∀ c : Fin 2 → Fin 3,
      ValidStep (fun _ => dc0) (fun _ => d0) c ↔ colDiff c 0 ∈ S := by
    intro c
    simp only [S, List.mem_toFinset, mem_intRange]
    have hc0 : (c 0).val < 3 := (c 0).isLt
    have hc1 : (c 1).val < 3 := (c 1).isLt
    unfold ValidStep colDiff
    constructor
    · rintro ⟨h1, _, _⟩
      have := h1 0
      omega
    · intro h
      refine ⟨fun i => by fin_cases i; omega, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  simp_rw [hiff]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun c : Fin 2 → Fin 3 => colDiff c 0 ∈ S))
    (t := S) (g := fun c => colDiff c 0)]
  · apply Finset.sum_congr rfl
    intro x hx
    have hset : (Finset.univ.filter (fun c : Fin 2 → Fin 3 => colDiff c 0 ∈ S)).filter
        (fun c => colDiff c 0 = x) =
        Finset.univ.filter (fun c : Fin 2 → Fin 3 => colDiff c 0 = x) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hx, h⟩⟩
    rw [hset]
    have hconst : ∑ c ∈ Finset.univ.filter (fun c : Fin 2 → Fin 3 => colDiff c 0 = x),
        f (enc1 (colDiff c 0) (colDiff c 0 - dc0)) =
      ∑ _c ∈ Finset.univ.filter (fun c : Fin 2 → Fin 3 => colDiff c 0 = x),
        f (enc1 x (x - dc0)) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [(Finset.mem_filter.mp hc).2]
    rw [hconst, Finset.sum_const, smul_eq_mul, ← card_col1 x, Fintype.card_subtype]
    rfl
  · intro c hc; exact (Finset.mem_filter.mp hc).2

open Classical in
lemma dp1_eval (k : ℕ) (f : ℕ → ℕ) :
    ((NatTree.step next1)^[k] initTree1).eval f =
      ∑ A : { A : Fin 2 → Fin (k + 2) → Fin 3 // ValidGen A }, f (endKey1 (by omega) A.1) := by
  induction k generalizing f with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    -- Base case: 2 columns (k + 2 = 2), ValidGen is trivial for n = 1, m = 1!
    have hinit : initTree1.eval f =
        ∑ a0 ∈ (intRange (-2) 2).toFinset, ∑ b0 ∈ (intRange (-2) 2).toFinset,
          w1 a0 * w1 b0 * f (enc1 b0 (b0 - a0)) := by
      unfold initTree1
      have hfold : ∀ (l1 : List ℤ) (acc : NatTree),
          (l1.foldl (fun acc a0 =>
            (intRange (-2) 2).foldl (fun acc2 b0 =>
              acc2.insertAdd (enc1 b0 (b0 - a0)) (w1 a0 * w1 b0)) acc) acc).eval f =
          acc.eval f + (l1.map (fun a0 =>
            ((intRange (-2) 2).map (fun b0 => w1 a0 * w1 b0 * f (enc1 b0 (b0 - a0)))).sum)).sum := by
        intro l1
        induction l1 with
        | nil => intro acc; simp
        | cons a l1 ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
          have hinner : ∀ (l2 : List ℤ) (acc2 : NatTree),
              (l2.foldl (fun acc2 b0 =>
                acc2.insertAdd (enc1 b0 (b0 - a)) (w1 a * w1 b0)) acc2).eval f =
              acc2.eval f + (l2.map (fun b0 => w1 a * w1 b0 * f (enc1 b0 (b0 - a)))).sum := by
            intro l2
            induction l2 with
            | nil => intro acc2; simp
            | cons b l2 ih2 =>
              intro acc2
              simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih2, NatTree.eval_insertAdd]
              ring
          rw [hinner]
          ring
      rw [hfold]
      simp only [NatTree.eval, zero_add]
      rw [list_sum_map_eq_finset _ (nodup_intRange _ _)]
      apply Finset.sum_congr rfl
      intro a0 _
      rw [list_sum_map_eq_finset _ (nodup_intRange _ _)]
    rw [hinit]
    -- Relate RHS sum over ValidGen (2 x 2 arrays) to pairs of columns (c0, c1)
    have htriv : ∀ A : Fin 2 → Fin 2 → Fin 3, ValidGen A := by
      intro A
      refine ⟨fun _ j => Fin.elim0 j, fun i _ => Fin.elim0 i, fun i _ => Fin.elim0 i⟩
    have hsum_all : (∑ A : { A : Fin 2 → Fin 2 → Fin 3 // ValidGen A }, f (endKey1 (by omega) A.1)) =
        ∑ c0 : Fin 2 → Fin 3, ∑ c1 : Fin 2 → Fin 3,
          f (enc1 (colDiff c1 0) (colDiff c1 0 - colDiff c0 0)) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv
        ((Equiv.subtypeUnivEquiv htriv).trans (col2Equiv 1)) _ _ (fun A => ?_)
      simp only [Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply, col2Equiv, Equiv.coe_fn_mk,
        endKey1]
      apply congrArg f
      simp only [subDiffGen_eq_colDiff]
      rfl
    rw [hsum_all]
    have hgroup : ∀ (g : ℤ → ℕ),
        (∑ c : Fin 2 → Fin 3, g (colDiff c 0)) =
        ∑ x ∈ (intRange (-2) 2).toFinset, w1 x * g x := by
      intro g
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (intRange (-2) 2).toFinset) (g := fun c : Fin 2 → Fin 3 => colDiff c 0)]
      · apply Finset.sum_congr rfl
        intro x _
        have : ∑ c ∈ Finset.univ.filter (fun c : Fin 2 → Fin 3 => colDiff c 0 = x), g (colDiff c 0) =
            ∑ _c ∈ Finset.univ.filter (fun c : Fin 2 → Fin 3 => colDiff c 0 = x), g x := by
          apply Finset.sum_congr rfl; intro c hc; rw [(Finset.mem_filter.mp hc).2]
        rw [this, Finset.sum_const, smul_eq_mul, ← card_col1 x, Fintype.card_subtype]
      · intro c _
        rw [List.mem_toFinset, mem_intRange]
        have := (c 0).isLt; have := (c 1).isLt; unfold colDiff; omega
    have hinner1 : ∀ c0 : Fin 2 → Fin 3,
        (∑ c1 : Fin 2 → Fin 3, f (enc1 (colDiff c1 0) (colDiff c1 0 - colDiff c0 0))) =
        ∑ b0 ∈ (intRange (-2) 2).toFinset, w1 b0 * f (enc1 b0 (b0 - colDiff c0 0)) :=
      fun c0 => hgroup (fun b0 => f (enc1 b0 (b0 - colDiff c0 0)))
    simp_rw [hinner1]
    rw [hgroup (fun a0 => ∑ b0 ∈ (intRange (-2) 2).toFinset, w1 b0 * f (enc1 b0 (b0 - a0)))]
    rw [Finset.sum_congr rfl (fun a0 _ => Finset.mul_sum _ _ _)]
    apply Finset.sum_congr rfl
    intro a0 _
    apply Finset.sum_congr rfl
    intro b0 _
    ring
  | succ k ih =>
    rw [Function.iterate_succ_apply', NatTree.eval_step, ih]
    -- Peel last column on the RHS!
    have hpeel :
        (∑ A : { A : Fin 2 → Fin (k + 3) → Fin 3 // ValidGen A }, f (endKey1 (by omega) A.1)) =
        ∑ B : { B : Fin 2 → Fin (k + 2) → Fin 3 // ValidGen B },
          ∑ c : Fin 2 → Fin 3,
            if ValidStep (colDiff (fun r => B.1 r (Fin.last (k + 1))))
                (fun i => subDiffGen B.1 i ⟨k, by omega⟩) c
            then f (enc1 (colDiff c 0) (colDiff c 0 - colDiff (fun r => B.1 r (Fin.last (k + 1))) 0))
            else 0 := by
      let e1 : { A : Fin 2 → Fin (k + 3) → Fin 3 // ValidGen A } ≃
          Σ B : { B : Fin 2 → Fin (k + 2) → Fin 3 // ValidGen B },
            { c : Fin 2 → Fin 3 //
              ValidStep (colDiff (fun r => B.1 r (Fin.last (k + 1))))
                (fun i => subDiffGen B.1 i ⟨k, by omega⟩) c } :=
        { toFun := fun ⟨A, hA⟩ =>
            let p := peelLastCol A
            have hglue : glueLastCol p = A := (peelEquiv 1 (k + 1)).left_inv A
            have hiff := (validGen_succ_iff (by omega) p.1 p.2).mp (hglue ▸ hA)
            ⟨⟨p.1, hiff.1⟩, ⟨p.2, hiff.2⟩⟩
          invFun := fun ⟨⟨B, hB⟩, ⟨c, hc⟩⟩ =>
            ⟨glueLastCol (B, c), (validGen_succ_iff (by omega) B c).mpr ⟨hB, hc⟩⟩
          left_inv := fun ⟨A, _⟩ => Subtype.ext ((peelEquiv 1 (k + 1)).left_inv A)
          right_inv := fun ⟨⟨B, hB⟩, ⟨c, hc⟩⟩ => by
            dsimp only
            have hr : peelLastCol (glueLastCol (B, c)) = (B, c) :=
              (peelEquiv 1 (k + 1)).right_inv (B, c)
            refine Sigma.ext (Subtype.ext (congrArg Prod.fst hr)) ?_
            dsimp only
            have haux : ∀ (p : (Fin 2 → Fin (k + 2) → Fin 3) × (Fin 2 → Fin 3))
                (hp : p = (B, c))
                (hc1 : ValidStep (colDiff (fun r => p.1 r (Fin.last (k + 1)))) (fun i => subDiffGen p.1 i ⟨k, by omega⟩) p.2),
                HEq (⟨p.2, hc1⟩ : { c' // ValidStep (colDiff (fun r => p.1 r (Fin.last (k + 1)))) (fun i => subDiffGen p.1 i ⟨k, by omega⟩) c' })
                    (⟨c, hc⟩ : { c' // ValidStep (colDiff (fun r => B r (Fin.last (k + 1)))) (fun i => subDiffGen B i ⟨k, by omega⟩) c' }) := by
              intro p hp; subst hp; intro _; rfl
            exact haux _ hr _ }
      refine (Fintype.sum_equiv e1 _
        (fun x => f (enc1 (colDiff x.2.1 0)
          (colDiff x.2.1 0 - colDiff (fun r => x.1.1 r (Fin.last (k + 1))) 0)))
        (fun ⟨A, hA⟩ => ?_)).trans ?_
      · simp only [e1, Equiv.coe_fn_mk, endKey1]
        apply congrArg f
        simp only [subDiffGen_eq_colDiff]
        rfl
      · rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro B _
        let g : (Fin 2 → Fin 3) → ℕ := fun c =>
          f (enc1 (colDiff c 0) (colDiff c 0 - colDiff (fun r => B.1 r (Fin.last (k + 1))) 0))
        change (∑ y : { c : Fin 2 → Fin 3 //
          ValidStep (colDiff (fun r => B.1 r (Fin.last (k + 1))))
            (fun i => subDiffGen B.1 i ⟨k, by omega⟩) c }, g y.1) = _
        rw [← Finset.sum_subtype (Finset.univ.filter (fun c : Fin 2 → Fin 3 =>
          ValidStep (colDiff (fun r => B.1 r (Fin.last (k + 1))))
            (fun i => subDiffGen B.1 i ⟨k, by omega⟩) c)) (fun c => by simp)]
        exact Finset.sum_filter _ _
    rw [hpeel]
    apply Finset.sum_congr rfl
    intro B _
    have hdc : -2 ≤ colDiff (fun r => B.1 r (Fin.last (k + 1))) 0 ∧
        colDiff (fun r => B.1 r (Fin.last (k + 1))) 0 ≤ 2 := by
      have := (B.1 0 (Fin.last (k + 1))).isLt
      have := (B.1 1 (Fin.last (k + 1))).isLt
      unfold colDiff; omega
    have hd : -4 ≤ subDiffGen B.1 0 ⟨k, by omega⟩ ∧ subDiffGen B.1 0 ⟨k, by omega⟩ ≤ 4 := by
      unfold subDiffGen
      have := (B.1 0 ⟨k, by omega⟩).isLt; have := (B.1 1 ⟨k, by omega⟩).isLt
      have := (B.1 0 ⟨k + 1, by omega⟩).isLt; have := (B.1 1 ⟨k + 1, by omega⟩).isLt
      simp only [Fin.castSucc_mk, Fin.succ_mk]
      omega
    have hfun1 : (fun _ : Fin 1 => colDiff (fun r => B.1 r (Fin.last (k + 1))) 0) =
        colDiff (fun r => B.1 r (Fin.last (k + 1))) := by funext i; fin_cases i; rfl
    have hfun2 : (fun _ : Fin 1 => subDiffGen B.1 0 ⟨k, by omega⟩) =
        (fun i => subDiffGen B.1 i ⟨k, by omega⟩) := by funext i; fin_cases i; rfl
    have hns := next1_sound (colDiff (fun r => B.1 r (Fin.last (k + 1))) 0)
      (subDiffGen B.1 0 ⟨k, by omega⟩) hdc hd f
    rw [hfun1, hfun2] at hns
    exact hns.symm

set_option maxRecDepth 8000 in
open Classical in
lemma a_1 : a 1 = 19701 := by
  rw [card_validGen_6 1]
  have h := dp1_eval 5 (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [← h]
  rfl

/-! #### Explicit `n = 2` DP -/

def enc2 (dc0 dc1 d0 d1 : ℤ) : ℕ :=
  (((dc0 + 2).toNat * 5 + (dc1 + 2).toNat) * 9 + (d0 + 4).toNat) * 9 + (d1 + 4).toNat

def w2 (dc0 dc1 : ℤ) : ℕ :=
  let mn := min 0 (min dc0 (dc0 + dc1))
  let mx := max 0 (max dc0 (dc0 + dc1))
  if mx - mn ≤ 2 then (3 - (mx - mn)).toNat else 0

def next2 (k : ℕ) : List (ℕ × ℕ) :=
  let d1 : ℤ := (k % 9 : ℕ) - 4
  let k1 := k / 9
  let d0 : ℤ := (k1 % 9 : ℕ) - 4
  let k2 := k1 / 9
  let dc1 : ℤ := (k2 % 5 : ℕ) - 2
  let dc0 : ℤ := (k2 / 5 : ℕ) - 2
  (intRange (max (-2) (dc0 + d0)) (min 2 (dc0 + d1))).flatMap fun dc0' =>
    (intRange (max (-2) (dc1 + d1)) 2).filterMap fun dc1' =>
      let w := w2 dc0' dc1'
      if w = 0 then none else some (enc2 dc0' dc1' (dc0' - dc0) (dc1' - dc1), w)

def initTree2 : NatTree :=
  (intRange (-2) 2).foldl (fun acc a0 =>
    (intRange (-2) 2).foldl (fun acc1 a1 =>
      let wa := w2 a0 a1
      if wa = 0 then acc1 else
      (intRange (-2) 2).foldl (fun acc2 b0 =>
        (intRange (-2) 2).foldl (fun acc3 b1 =>
          let wb := w2 b0 b1
          if wb = 0 then acc3
          else if b0 - a0 ≤ b1 - a1 then
            acc3.insertAdd (enc2 b0 b1 (b0 - a0) (b1 - a1)) (wa * wb)
          else acc3) acc2) acc1) acc) .leaf

def endKey2 {m : ℕ} (hm : 1 ≤ m) (A : Fin 3 → Fin (m + 1) → Fin 3) : ℕ :=
  enc2
    (colDiff (fun r => A r (Fin.last m)) 0)
    (colDiff (fun r => A r (Fin.last m)) 1)
    (subDiffGen A 0 ⟨m - 1, by omega⟩)
    (subDiffGen A 1 ⟨m - 1, by omega⟩)

lemma card_col2 (dc0 dc1 : ℤ) :
    Fintype.card { c : Fin 3 → Fin 3 // colDiff c 0 = dc0 ∧ colDiff c 1 = dc1 } = w2 dc0 dc1 := by
  by_cases h : (-2 ≤ dc0 ∧ dc0 ≤ 2) ∧ (-2 ≤ dc1 ∧ dc1 ≤ 2)
  · rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    interval_cases dc0 <;> interval_cases dc1 <;> decide
  · have hw : w2 dc0 dc1 = 0 := by unfold w2; split_ifs <;> omega
    rw [hw]
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun ⟨c, hc0, hc1⟩ => ?_⟩
    have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt
    unfold colDiff at hc0 hc1
    omega

lemma list_sum_map_filterMap_some {α β : Type} (l : List α) (g : α → ℕ) (h : α → β) (f : β → ℕ) :
    ((l.filterMap fun x => if g x = 0 then none else some (h x, g x)).map
      (fun p => p.2 * f p.1)).sum =
    (l.map fun x => g x * f (h x)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    split_ifs with h0
    · simp [h0, ih]
    · simp [ih]

lemma list_sum_map_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

open Classical in
lemma next2_sound (dc0 dc1 d0 d1 : ℤ)
    (hdc0 : -2 ≤ dc0 ∧ dc0 ≤ 2) (hdc1 : -2 ≤ dc1 ∧ dc1 ≤ 2)
    (hd0 : -4 ≤ d0 ∧ d0 ≤ 4) (hd1 : -4 ≤ d1 ∧ d1 ≤ 4) (f : ℕ → ℕ) :
    (∑ c : Fin 3 → Fin 3,
      if ValidStep ![dc0, dc1] ![d0, d1] c
      then f (enc2 (colDiff c 0) (colDiff c 1) (colDiff c 0 - dc0) (colDiff c 1 - dc1)) else 0) =
    ((next2 (enc2 dc0 dc1 d0 d1)).map (fun p => p.2 * f p.1)).sum := by
  have hdec_d1 : (enc2 dc0 dc1 d0 d1 % 9 : ℕ) - (4 : ℤ) = d1 := by unfold enc2; omega
  have hdec_d0 : (enc2 dc0 dc1 d0 d1 / 9 % 9 : ℕ) - (4 : ℤ) = d0 := by unfold enc2; omega
  have hdec_dc1 : (enc2 dc0 dc1 d0 d1 / 9 / 9 % 5 : ℕ) - (2 : ℤ) = dc1 := by unfold enc2; omega
  have hdec_dc0 : (enc2 dc0 dc1 d0 d1 / 9 / 9 / 5 : ℕ) - (2 : ℤ) = dc0 := by unfold enc2; omega
  unfold next2
  simp only [hdec_d1, hdec_d0, hdec_dc1, hdec_dc0, list_sum_map_flatMap,
    list_sum_map_filterMap_some]
  rw [list_sum_map_eq_finset _ (nodup_intRange _ _)]
  simp_rw [list_sum_map_eq_finset _ (nodup_intRange _ _)]
  -- Group LHS by (colDiff c 0, colDiff c 1)
  set S0 := (intRange (max (-2) (dc0 + d0)) (min 2 (dc0 + d1))).toFinset
  set S1 := (intRange (max (-2) (dc1 + d1)) 2).toFinset
  have hiff : ∀ c : Fin 3 → Fin 3,
      ValidStep ![dc0, dc1] ![d0, d1] c ↔ (colDiff c 0, colDiff c 1) ∈ S0 ×ˢ S1 := by
    intro c
    simp only [S0, S1, Finset.mem_product, List.mem_toFinset, mem_intRange]
    have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt
    have hc0 : colDiff c 0 = ((c 1).val : ℤ) - (c 0).val := rfl
    have hc1 : colDiff c 1 = ((c 2).val : ℤ) - (c 1).val := rfl
    rw [hc0, hc1]
    unfold ValidStep
    constructor
    · rintro ⟨h1, _, h3⟩
      have h10 : d0 ≤ colDiff c 0 - dc0 := h1 0
      have h11 : d1 ≤ colDiff c 1 - dc1 := h1 1
      have h30 : colDiff c 0 - dc0 ≤ d1 := h3 0
      rw [hc0] at h10 h30
      rw [hc1] at h11
      omega
    · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i; fin_cases i
        · change d0 ≤ colDiff c 0 - dc0; rw [hc0]; omega
        · change d1 ≤ colDiff c 1 - dc1; rw [hc1]; omega
      · intro i; fin_cases i
        change colDiff c 0 - dc0 ≤ colDiff c 1 - dc1; rw [hc0, hc1]; omega
      · intro i; fin_cases i
        change colDiff c 0 - dc0 ≤ d1; rw [hc0]; omega
  have h1 : (∑ c : Fin 3 → Fin 3,
      if ValidStep ![dc0, dc1] ![d0, d1] c
      then f (enc2 (colDiff c 0) (colDiff c 1) (colDiff c 0 - dc0) (colDiff c 1 - dc1)) else 0) =
    ∑ p ∈ S0 ×ˢ S1,
      w2 p.1 p.2 * f (enc2 p.1 p.2 (p.1 - dc0) (p.2 - dc1)) := by
    simp_rw [hiff]
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun c : Fin 3 → Fin 3 => (colDiff c 0, colDiff c 1) ∈ S0 ×ˢ S1))
      (t := S0 ×ˢ S1) (g := fun c => (colDiff c 0, colDiff c 1))]
    · apply Finset.sum_congr rfl
      intro p hp
      have hset : (Finset.univ.filter (fun c : Fin 3 → Fin 3 => (colDiff c 0, colDiff c 1) ∈ S0 ×ˢ S1)).filter
          (fun c => (colDiff c 0, colDiff c 1) = p) =
          Finset.univ.filter (fun c : Fin 3 → Fin 3 => colDiff c 0 = p.1 ∧ colDiff c 1 = p.2) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by have he : (colDiff c 0, colDiff c 1) = p := Prod.ext h.1 h.2; rwa [he], h⟩⟩
      rw [hset]
      have hconst : ∑ c ∈ Finset.univ.filter (fun c : Fin 3 → Fin 3 => colDiff c 0 = p.1 ∧ colDiff c 1 = p.2),
          f (enc2 (colDiff c 0) (colDiff c 1) (colDiff c 0 - dc0) (colDiff c 1 - dc1)) =
        ∑ _c ∈ Finset.univ.filter (fun c : Fin 3 → Fin 3 => colDiff c 0 = p.1 ∧ colDiff c 1 = p.2),
          f (enc2 p.1 p.2 (p.1 - dc0) (p.2 - dc1)) := by
        apply Finset.sum_congr rfl
        intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨e0, e1⟩
        rw [e0, e1]
      rw [hconst, Finset.sum_const, smul_eq_mul, ← card_col2 p.1 p.2, Fintype.card_subtype]
    · intro c hc; exact (Finset.mem_filter.mp hc).2
  rw [h1, Finset.sum_product]

open Classical in
lemma dp2_eval (k : ℕ) (f : ℕ → ℕ) :
    ((NatTree.step next2)^[k] initTree2).eval f =
      ∑ A : { A : Fin 3 → Fin (k + 2) → Fin 3 // ValidGen A }, f (endKey2 (by omega) A.1) := by
  induction k generalizing f with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    have hinit : initTree2.eval f =
        ∑ a0 ∈ (intRange (-2) 2).toFinset, ∑ a1 ∈ (intRange (-2) 2).toFinset,
          ∑ b0 ∈ (intRange (-2) 2).toFinset, ∑ b1 ∈ (intRange (-2) 2).toFinset,
            if b0 - a0 ≤ b1 - a1
            then w2 a0 a1 * w2 b0 b1 * f (enc2 b0 b1 (b0 - a0) (b1 - a1)) else 0 := by
      unfold initTree2
      have hfold4 : ∀ (a0 a1 b0 : ℤ) (l : List ℤ) (acc : NatTree),
          (l.foldl (fun acc3 b1 =>
            let wb := w2 b0 b1
            if wb = 0 then acc3
            else if b0 - a0 ≤ b1 - a1 then
              acc3.insertAdd (enc2 b0 b1 (b0 - a0) (b1 - a1)) (w2 a0 a1 * wb)
            else acc3) acc).eval f =
          acc.eval f + (l.map fun b1 =>
            if b0 - a0 ≤ b1 - a1
            then w2 a0 a1 * w2 b0 b1 * f (enc2 b0 b1 (b0 - a0) (b1 - a1)) else 0).sum := by
        intro a0 a1 b0 l
        induction l with
        | nil => intro acc; simp
        | cons b1 t ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          split_ifs with hwb hle
          · rw [ih, hwb]; simp
          · rw [ih, hwb]; simp
          · rw [ih, NatTree.eval_insertAdd]; ring
          · rw [ih]; ring
      have hfold3 : ∀ (a0 a1 : ℤ) (l : List ℤ) (acc : NatTree),
          (l.foldl (fun acc2 b0 =>
            (intRange (-2) 2).foldl (fun acc3 b1 =>
              let wb := w2 b0 b1
              if wb = 0 then acc3
              else if b0 - a0 ≤ b1 - a1 then
                acc3.insertAdd (enc2 b0 b1 (b0 - a0) (b1 - a1)) (w2 a0 a1 * wb)
              else acc3) acc2) acc).eval f =
          acc.eval f + (l.map fun b0 =>
            ((intRange (-2) 2).map fun b1 =>
              if b0 - a0 ≤ b1 - a1
              then w2 a0 a1 * w2 b0 b1 * f (enc2 b0 b1 (b0 - a0) (b1 - a1)) else 0).sum).sum := by
        intro a0 a1 l
        induction l with
        | nil => intro acc; simp
        | cons b0 t ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, hfold4]
          ring
      have hfold2 : ∀ (a0 : ℤ) (l : List ℤ) (acc : NatTree),
          (l.foldl (fun acc1 a1 =>
            let wa := w2 a0 a1
            if wa = 0 then acc1 else
            (intRange (-2) 2).foldl (fun acc2 b0 =>
              (intRange (-2) 2).foldl (fun acc3 b1 =>
                let wb := w2 b0 b1
                if wb = 0 then acc3
                else if b0 - a0 ≤ b1 - a1 then
                  acc3.insertAdd (enc2 b0 b1 (b0 - a0) (b1 - a1)) (wa * wb)
                else acc3) acc2) acc1) acc).eval f =
          acc.eval f + (l.map fun a1 =>
            ((intRange (-2) 2).map fun b0 =>
              ((intRange (-2) 2).map fun b1 =>
                if b0 - a0 ≤ b1 - a1
                then w2 a0 a1 * w2 b0 b1 * f (enc2 b0 b1 (b0 - a0) (b1 - a1)) else 0).sum).sum).sum := by
        intro a0 l
        induction l with
        | nil => intro acc; simp
        | cons a1 t ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          split_ifs with hwa
          · rw [ih, hwa]
            have hz : ((intRange (-2) 2).map fun b0 =>
                ((intRange (-2) 2).map fun b1 =>
                  if b0 - a0 ≤ b1 - a1 then 0 * w2 b0 b1 * f (enc2 b0 b1 (b0 - a0) (b1 - a1)) else 0).sum).sum = 0 := by
              simp
            rw [hz, add_zero]
          · rw [ih, hfold3]; ring
      have hfold1 : ∀ (l : List ℤ) (acc : NatTree),
          (l.foldl (fun acc a0 =>
            (intRange (-2) 2).foldl (fun acc1 a1 =>
              let wa := w2 a0 a1
              if wa = 0 then acc1 else
              (intRange (-2) 2).foldl (fun acc2 b0 =>
                (intRange (-2) 2).foldl (fun acc3 b1 =>
                  let wb := w2 b0 b1
                  if wb = 0 then acc3
                  else if b0 - a0 ≤ b1 - a1 then
                    acc3.insertAdd (enc2 b0 b1 (b0 - a0) (b1 - a1)) (wa * wb)
                  else acc3) acc2) acc1) acc) acc).eval f =
          acc.eval f + (l.map fun a0 =>
            ((intRange (-2) 2).map fun a1 =>
              ((intRange (-2) 2).map fun b0 =>
                ((intRange (-2) 2).map fun b1 =>
                  if b0 - a0 ≤ b1 - a1
                  then w2 a0 a1 * w2 b0 b1 * f (enc2 b0 b1 (b0 - a0) (b1 - a1)) else 0).sum).sum).sum).sum := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons a0 t ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, hfold2]
          ring
      rw [hfold1]
      simp only [NatTree.eval, zero_add]
      rw [list_sum_map_eq_finset _ (nodup_intRange _ _)]
      simp_rw [list_sum_map_eq_finset _ (nodup_intRange _ _)]
    rw [hinit]
    -- Relate RHS sum over ValidGen (3 x 2 arrays) to pairs of columns (c0, c1)
    have hsum_all :
        (∑ A : { A : Fin 3 → Fin 2 → Fin 3 // ValidGen A }, f (endKey2 (by omega) A.1)) =
        ∑ c0 : Fin 3 → Fin 3, ∑ c1 : Fin 3 → Fin 3,
          if colDiff c1 0 - colDiff c0 0 ≤ colDiff c1 1 - colDiff c0 1
          then f (enc2 (colDiff c1 0) (colDiff c1 1)
            (colDiff c1 0 - colDiff c0 0) (colDiff c1 1 - colDiff c0 1)) else 0 := by
      have hvg : ∀ (A : Fin 3 → Fin 2 → Fin 3),
          ValidGen A ↔
            colDiff (fun r => A r 1) 0 - colDiff (fun r => A r 0) 0 ≤
              colDiff (fun r => A r 1) 1 - colDiff (fun r => A r 0) 1 := by
        intro A
        unfold ValidGen
        constructor
        · rintro ⟨_, hV, _⟩
          have := hV 0 0
          rw [subDiffGen_eq_colDiff, subDiffGen_eq_colDiff] at this
          exact this
        · intro h
          refine ⟨fun _ j => Fin.elim0 j, ?_, fun _ j => Fin.elim0 j⟩
          intro i j; fin_cases i; fin_cases j
          rw [subDiffGen_eq_colDiff, subDiffGen_eq_colDiff]
          exact h
      rw [← Fintype.sum_prod_type']
      have hsub : (∑ A : { A : Fin 3 → Fin 2 → Fin 3 // ValidGen A }, f (endKey2 (by omega) A.1)) =
          ∑ A : Fin 3 → Fin 2 → Fin 3, if ValidGen A then f (endKey2 (by omega) A) else 0 := by
        let g : (Fin 3 → Fin 2 → Fin 3) → ℕ := fun A => f (endKey2 (by omega) A)
        change (∑ A : { A : Fin 3 → Fin 2 → Fin 3 // ValidGen A }, g A.1) = _
        rw [← Finset.sum_subtype (Finset.univ.filter (fun A : Fin 3 → Fin 2 → Fin 3 => ValidGen A))
          (fun A => by simp)]
        exact Finset.sum_filter _ _
      rw [hsub]
      refine Fintype.sum_equiv (col2Equiv 2) _ _ (fun A => ?_)
      dsimp only [col2Equiv, Equiv.coe_fn_mk]
      refine ite_congr (propext (hvg A)) (fun _ => ?_) (fun _ => rfl)
      apply congrArg f; simp only [endKey2, subDiffGen_eq_colDiff]; rfl
    rw [hsum_all]
    have hgroup2 : ∀ (g : ℤ → ℤ → ℕ),
        (∑ c : Fin 3 → Fin 3, g (colDiff c 0) (colDiff c 1)) =
        ∑ x0 ∈ (intRange (-2) 2).toFinset, ∑ x1 ∈ (intRange (-2) 2).toFinset,
          w2 x0 x1 * g x0 x1 := by
      intro g
      set S := (intRange (-2) 2).toFinset
      have hprod : (∑ p ∈ S ×ˢ S, w2 p.1 p.2 * g p.1 p.2) =
          ∑ x0 ∈ S, ∑ x1 ∈ S, w2 x0 x1 * g x0 x1 := by
        rw [Finset.sum_product]
      rw [← hprod]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S ×ˢ S)
        (g := fun c : Fin 3 → Fin 3 => (colDiff c 0, colDiff c 1))]
      · apply Finset.sum_congr rfl
        intro p _
        have hconst : ∑ c ∈ Finset.univ.filter (fun c : Fin 3 → Fin 3 => (colDiff c 0, colDiff c 1) = p),
            g (colDiff c 0) (colDiff c 1) =
          ∑ _c ∈ Finset.univ.filter (fun c : Fin 3 → Fin 3 => (colDiff c 0, colDiff c 1) = p),
            g p.1 p.2 := by
          apply Finset.sum_congr rfl
          intro c hc
          have hpair := (Finset.mem_filter.mp hc).2
          rw [Prod.ext_iff] at hpair
          dsimp only at hpair
          rw [hpair.1, hpair.2]
        rw [hconst, Finset.sum_const, smul_eq_mul, ← card_col2 p.1 p.2, Fintype.card_subtype]
        apply congrArg (· * g p.1 p.2)
        apply congrArg Finset.card
        ext c; simp [Prod.ext_iff]
      · intro c _
        simp only [S, Finset.mem_product, List.mem_toFinset, mem_intRange]
        have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt
        unfold colDiff; omega
    have hinner2 : ∀ c0 : Fin 3 → Fin 3,
        (∑ c1 : Fin 3 → Fin 3,
          if colDiff c1 0 - colDiff c0 0 ≤ colDiff c1 1 - colDiff c0 1
          then f (enc2 (colDiff c1 0) (colDiff c1 1)
            (colDiff c1 0 - colDiff c0 0) (colDiff c1 1 - colDiff c0 1)) else 0) =
        ∑ b0 ∈ (intRange (-2) 2).toFinset, ∑ b1 ∈ (intRange (-2) 2).toFinset,
          w2 b0 b1 *
            (if b0 - colDiff c0 0 ≤ b1 - colDiff c0 1
             then f (enc2 b0 b1 (b0 - colDiff c0 0) (b1 - colDiff c0 1)) else 0) :=
      fun c0 => hgroup2 (fun b0 b1 =>
        if b0 - colDiff c0 0 ≤ b1 - colDiff c0 1
        then f (enc2 b0 b1 (b0 - colDiff c0 0) (b1 - colDiff c0 1)) else 0)
    simp_rw [hinner2]
    rw [hgroup2 (fun a0 a1 =>
      ∑ b0 ∈ (intRange (-2) 2).toFinset, ∑ b1 ∈ (intRange (-2) 2).toFinset,
        w2 b0 b1 *
          (if b0 - a0 ≤ b1 - a1
           then f (enc2 b0 b1 (b0 - a0) (b1 - a1)) else 0))]
    apply Finset.sum_congr rfl; intro a0 _
    apply Finset.sum_congr rfl; intro a1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b0 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b1 _
    split_ifs <;> ring
  | succ k ih =>
    rw [Function.iterate_succ_apply', NatTree.eval_step, ih]
    have hpeel :
        (∑ A : { A : Fin 3 → Fin (k + 3) → Fin 3 // ValidGen A }, f (endKey2 (by omega) A.1)) =
        ∑ B : { B : Fin 3 → Fin (k + 2) → Fin 3 // ValidGen B },
          ∑ c : Fin 3 → Fin 3,
            if ValidStep (colDiff (fun r => B.1 r (Fin.last (k + 1))))
                (fun i => subDiffGen B.1 i ⟨k, by omega⟩) c
            then f (enc2 (colDiff c 0) (colDiff c 1)
              (colDiff c 0 - colDiff (fun r => B.1 r (Fin.last (k + 1))) 0)
              (colDiff c 1 - colDiff (fun r => B.1 r (Fin.last (k + 1))) 1))
            else 0 := by
      let e1 : { A : Fin 3 → Fin (k + 3) → Fin 3 // ValidGen A } ≃
          Σ B : { B : Fin 3 → Fin (k + 2) → Fin 3 // ValidGen B },
            { c : Fin 3 → Fin 3 //
              ValidStep (colDiff (fun r => B.1 r (Fin.last (k + 1))))
                (fun i => subDiffGen B.1 i ⟨k, by omega⟩) c } :=
        { toFun := fun ⟨A, hA⟩ =>
            let p := peelLastCol A
            have hglue : glueLastCol p = A := (peelEquiv 2 (k + 1)).left_inv A
            have hiff := (validGen_succ_iff (by omega) p.1 p.2).mp (hglue ▸ hA)
            ⟨⟨p.1, hiff.1⟩, ⟨p.2, hiff.2⟩⟩
          invFun := fun ⟨⟨B, hB⟩, ⟨c, hc⟩⟩ =>
            ⟨glueLastCol (B, c), (validGen_succ_iff (by omega) B c).mpr ⟨hB, hc⟩⟩
          left_inv := fun ⟨A, _⟩ => Subtype.ext ((peelEquiv 2 (k + 1)).left_inv A)
          right_inv := fun ⟨⟨B, hB⟩, ⟨c, hc⟩⟩ => by
            dsimp only
            have hr : peelLastCol (glueLastCol (B, c)) = (B, c) :=
              (peelEquiv 2 (k + 1)).right_inv (B, c)
            refine Sigma.ext (Subtype.ext (congrArg Prod.fst hr)) ?_
            dsimp only
            have haux : ∀ (p : (Fin 3 → Fin (k + 2) → Fin 3) × (Fin 3 → Fin 3))
                (hp : p = (B, c))
                (hc1 : ValidStep (colDiff (fun r => p.1 r (Fin.last (k + 1)))) (fun i => subDiffGen p.1 i ⟨k, by omega⟩) p.2),
                HEq (⟨p.2, hc1⟩ : { c' // ValidStep (colDiff (fun r => p.1 r (Fin.last (k + 1)))) (fun i => subDiffGen p.1 i ⟨k, by omega⟩) c' })
                    (⟨c, hc⟩ : { c' // ValidStep (colDiff (fun r => B r (Fin.last (k + 1)))) (fun i => subDiffGen B i ⟨k, by omega⟩) c' }) := by
              intro p hp; subst hp; intro _; rfl
            exact haux _ hr _ }
      refine (Fintype.sum_equiv e1 _
        (fun x => f (enc2 (colDiff x.2.1 0) (colDiff x.2.1 1)
          (colDiff x.2.1 0 - colDiff (fun r => x.1.1 r (Fin.last (k + 1))) 0)
          (colDiff x.2.1 1 - colDiff (fun r => x.1.1 r (Fin.last (k + 1))) 1)))
        (fun ⟨A, hA⟩ => ?_)).trans ?_
      · simp only [e1, Equiv.coe_fn_mk, endKey2]
        apply congrArg f
        simp only [subDiffGen_eq_colDiff]
        rfl
      · rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro B _
        let g : (Fin 3 → Fin 3) → ℕ := fun c =>
          f (enc2 (colDiff c 0) (colDiff c 1)
            (colDiff c 0 - colDiff (fun r => B.1 r (Fin.last (k + 1))) 0)
            (colDiff c 1 - colDiff (fun r => B.1 r (Fin.last (k + 1))) 1))
        change (∑ y : { c : Fin 3 → Fin 3 //
          ValidStep (colDiff (fun r => B.1 r (Fin.last (k + 1))))
            (fun i => subDiffGen B.1 i ⟨k, by omega⟩) c }, g y.1) = _
        rw [← Finset.sum_subtype (Finset.univ.filter (fun c : Fin 3 → Fin 3 =>
          ValidStep (colDiff (fun r => B.1 r (Fin.last (k + 1))))
            (fun i => subDiffGen B.1 i ⟨k, by omega⟩) c)) (fun c => by simp)]
        exact Finset.sum_filter _ _
    rw [hpeel]
    apply Finset.sum_congr rfl
    intro B _
    have hdc0 : -2 ≤ colDiff (fun r => B.1 r (Fin.last (k + 1))) 0 ∧
        colDiff (fun r => B.1 r (Fin.last (k + 1))) 0 ≤ 2 := by
      have := (B.1 0 (Fin.last (k + 1))).isLt; have := (B.1 1 (Fin.last (k + 1))).isLt
      unfold colDiff; omega
    have hdc1 : -2 ≤ colDiff (fun r => B.1 r (Fin.last (k + 1))) 1 ∧
        colDiff (fun r => B.1 r (Fin.last (k + 1))) 1 ≤ 2 := by
      have := (B.1 1 (Fin.last (k + 1))).isLt; have := (B.1 2 (Fin.last (k + 1))).isLt
      unfold colDiff; omega
    have hd0 : -4 ≤ subDiffGen B.1 0 ⟨k, by omega⟩ ∧ subDiffGen B.1 0 ⟨k, by omega⟩ ≤ 4 := by
      unfold subDiffGen
      have := (B.1 0 ⟨k, by omega⟩).isLt; have := (B.1 1 ⟨k, by omega⟩).isLt
      have := (B.1 0 ⟨k + 1, by omega⟩).isLt; have := (B.1 1 ⟨k + 1, by omega⟩).isLt
      simp only [Fin.castSucc_mk, Fin.succ_mk]
      omega
    have hd1 : -4 ≤ subDiffGen B.1 1 ⟨k, by omega⟩ ∧ subDiffGen B.1 1 ⟨k, by omega⟩ ≤ 4 := by
      unfold subDiffGen
      have := (B.1 1 ⟨k, by omega⟩).isLt; have := (B.1 2 ⟨k, by omega⟩).isLt
      have := (B.1 1 ⟨k + 1, by omega⟩).isLt; have := (B.1 2 ⟨k + 1, by omega⟩).isLt
      simp only [Fin.castSucc_mk, Fin.succ_mk]
      omega
    have hfun1 : ![colDiff (fun r => B.1 r (Fin.last (k + 1))) 0,
        colDiff (fun r => B.1 r (Fin.last (k + 1))) 1] =
        colDiff (fun r => B.1 r (Fin.last (k + 1))) := by
      funext i; fin_cases i <;> rfl
    have hfun2 : ![subDiffGen B.1 0 ⟨k, by omega⟩, subDiffGen B.1 1 ⟨k, by omega⟩] =
        (fun i => subDiffGen B.1 i ⟨k, by omega⟩) := by
      funext i; fin_cases i <;> rfl
    have hns := next2_sound
      (colDiff (fun r => B.1 r (Fin.last (k + 1))) 0)
      (colDiff (fun r => B.1 r (Fin.last (k + 1))) 1)
      (subDiffGen B.1 0 ⟨k, by omega⟩)
      (subDiffGen B.1 1 ⟨k, by omega⟩)
      hdc0 hdc1 hd0 hd1 f
    rw [hfun1, hfun2] at hns
    exact hns.symm

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8000 in
open Classical in
lemma a_2 : a 2 = 20975 := by
  rw [card_validGen_6 2]
  have h := dp2_eval 5 (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [← h]
  rfl

/-! #### Explicit `n = 3` DP -/

def enc3 (dc0 dc1 dc2 d0 d1 d2 : ℤ) : ℕ :=
  (((((dc0 + 2).toNat * 5 + (dc1 + 2).toNat) * 5 + (dc2 + 2).toNat) * 9 + (d0 + 4).toNat) * 9 +
    (d1 + 4).toNat) * 9 + (d2 + 4).toNat

def w3 (dc0 dc1 dc2 : ℤ) : ℕ :=
  let v1 := dc0
  let v2 := dc0 + dc1
  let v3 := dc0 + dc1 + dc2
  let mn := min 0 (min v1 (min v2 v3))
  let mx := max 0 (max v1 (max v2 v3))
  if mx - mn ≤ 2 then (3 - (mx - mn)).toNat else 0

def next3 (k : ℕ) : List (ℕ × ℕ) :=
  let d2 : ℤ := (k % 9 : ℕ) - 4
  let k1 := k / 9
  let d1 : ℤ := (k1 % 9 : ℕ) - 4
  let k2 := k1 / 9
  let d0 : ℤ := (k2 % 9 : ℕ) - 4
  let k3 := k2 / 9
  let dc2 : ℤ := (k3 % 5 : ℕ) - 2
  let k4 := k3 / 5
  let dc1 : ℤ := (k4 % 5 : ℕ) - 2
  let dc0 : ℤ := (k4 / 5 : ℕ) - 2
  (intRange (max (-2) (dc0 + d0)) (min 2 (dc0 + d1))).flatMap fun dc0' =>
    (intRange (max (-2) (dc1 + d1)) (min 2 (dc1 + d2))).flatMap fun dc1' =>
      (intRange (max (-2) (dc2 + d2)) 2).filterMap fun dc2' =>
        let w := w3 dc0' dc1' dc2'
        if w = 0 then none
        else some (enc3 dc0' dc1' dc2' (dc0' - dc0) (dc1' - dc1) (dc2' - dc2), w)

def initTree3 : NatTree :=
  NatTree.mergeList ((intRange (-2) 2).map fun a0 =>
    NatTree.mergeList ((intRange (-2) 2).map fun a1 =>
      NatTree.mergeList ((intRange (-2) 2).map fun a2 =>
        let wa := w3 a0 a1 a2
        if wa = 0 then .leaf else
        NatTree.mergeList ((intRange (-2) 2).map fun b0 =>
          NatTree.mergeList ((intRange (-2) 2).map fun b1 =>
            if b0 - a0 ≤ b1 - a1 then
              NatTree.mergeList ((intRange (-2) 2).map fun b2 =>
                let wb := w3 b0 b1 b2
                if wb = 0 then .leaf
                else if b1 - a1 ≤ b2 - a2 then
                  NatTree.leaf.insertAdd (enc3 b0 b1 b2 (b0 - a0) (b1 - a1) (b2 - a2)) (wa * wb)
                else .leaf)
            else .leaf)))))

def endKey3 {m : ℕ} (hm : 1 ≤ m) (A : Fin 4 → Fin (m + 1) → Fin 3) : ℕ :=
  enc3
    (colDiff (fun r => A r (Fin.last m)) 0)
    (colDiff (fun r => A r (Fin.last m)) 1)
    (colDiff (fun r => A r (Fin.last m)) 2)
    (subDiffGen A 0 ⟨m - 1, by omega⟩)
    (subDiffGen A 1 ⟨m - 1, by omega⟩)
    (subDiffGen A 2 ⟨m - 1, by omega⟩)

lemma card_col3 (dc0 dc1 dc2 : ℤ) :
    Fintype.card { c : Fin 4 → Fin 3 //
      colDiff c 0 = dc0 ∧ colDiff c 1 = dc1 ∧ colDiff c 2 = dc2 } = w3 dc0 dc1 dc2 := by
  let v1 := dc0
  let v2 := dc0 + dc1
  let v3 := dc0 + dc1 + dc2
  let mn := min 0 (min v1 (min v2 v3))
  let mx := max 0 (max v1 (max v2 v3))
  have hmn0 : mn ≤ 0 := min_le_left _ _
  have hmn1 : mn ≤ v1 := (min_le_right _ _).trans (min_le_left _ _)
  have hmn2 : mn ≤ v2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmn3 : mn ≤ v3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmx0 : 0 ≤ mx := le_max_left _ _
  have hmx1 : v1 ≤ mx := (le_max_left _ _).trans (le_max_right _ _)
  have hmx2 : v2 ≤ mx := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hmx3 : v3 ≤ mx := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  let e : { c : Fin 4 → Fin 3 //
      colDiff c 0 = dc0 ∧ colDiff c 1 = dc1 ∧ colDiff c 2 = dc2 } ≃
      { s : Fin 3 // -mn ≤ (s.val : ℤ) ∧ (s.val : ℤ) ≤ 2 - mx } :=
    { toFun := fun ⟨c, h0, h1, h2⟩ =>
        ⟨c 0, by
          have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; have := (c 3).isLt
          change ((c 1).val : ℤ) - (c 0).val = dc0 at h0
          change ((c 2).val : ℤ) - (c 1).val = dc1 at h1
          change ((c 3).val : ℤ) - (c 2).val = dc2 at h2
          have hlo : -((c 0).val : ℤ) ≤ mn := by
            simp only [mn, le_min_iff, v1, v2, v3]; omega
          have hhi : mx ≤ 2 - ((c 0).val : ℤ) := by
            simp only [mx, max_le_iff, v1, v2, v3]; omega
          omega⟩
      invFun := fun ⟨s, hs⟩ =>
        ⟨![s,
           ⟨((s.val : ℤ) + v1).toNat, by omega⟩,
           ⟨((s.val : ℤ) + v2).toNat, by omega⟩,
           ⟨((s.val : ℤ) + v3).toNat, by omega⟩],
         by
          unfold colDiff
          refine ⟨?_, ?_, ?_⟩ <;> (simp [v1, v2, v3]; try omega)⟩
      left_inv := fun ⟨c, h0, h1, h2⟩ => by
        apply Subtype.ext
        funext i
        have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; have := (c 3).isLt
        change ((c 1).val : ℤ) - (c 0).val = dc0 at h0
        change ((c 2).val : ℤ) - (c 1).val = dc1 at h1
        change ((c 3).val : ℤ) - (c 2).val = dc2 at h2
        fin_cases i <;> (ext; simp [v1, v2, v3]; try omega)
      right_inv := fun ⟨s, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  unfold w3
  change (Finset.univ.filter (fun s : Fin 3 => -mn ≤ (s.val : ℤ) ∧ (s.val : ℤ) ≤ 2 - mx)).card =
    if mx - mn ≤ 2 then (3 - (mx - mn)).toNat else 0
  have hfin3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [hfin3]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp <;> omega

open Classical in
lemma next3_sound (dc0 dc1 dc2 d0 d1 d2 : ℤ)
    (hdc0 : -2 ≤ dc0 ∧ dc0 ≤ 2) (hdc1 : -2 ≤ dc1 ∧ dc1 ≤ 2) (hdc2 : -2 ≤ dc2 ∧ dc2 ≤ 2)
    (hd0 : -4 ≤ d0 ∧ d0 ≤ 4) (hd1 : -4 ≤ d1 ∧ d1 ≤ 4) (hd2 : -4 ≤ d2 ∧ d2 ≤ 4) (f : ℕ → ℕ) :
    (∑ c : Fin 4 → Fin 3,
      if ValidStep ![dc0, dc1, dc2] ![d0, d1, d2] c
      then f (enc3 (colDiff c 0) (colDiff c 1) (colDiff c 2)
        (colDiff c 0 - dc0) (colDiff c 1 - dc1) (colDiff c 2 - dc2)) else 0) =
    ((next3 (enc3 dc0 dc1 dc2 d0 d1 d2)).map (fun p => p.2 * f p.1)).sum := by
  have hdec_d2 : (enc3 dc0 dc1 dc2 d0 d1 d2 % 9 : ℕ) - (4 : ℤ) = d2 := by unfold enc3; omega
  have hdec_d1 : (enc3 dc0 dc1 dc2 d0 d1 d2 / 9 % 9 : ℕ) - (4 : ℤ) = d1 := by unfold enc3; omega
  have hdec_d0 : (enc3 dc0 dc1 dc2 d0 d1 d2 / 9 / 9 % 9 : ℕ) - (4 : ℤ) = d0 := by unfold enc3; omega
  have hdec_dc2 : (enc3 dc0 dc1 dc2 d0 d1 d2 / 9 / 9 / 9 % 5 : ℕ) - (2 : ℤ) = dc2 := by unfold enc3; omega
  have hdec_dc1 : (enc3 dc0 dc1 dc2 d0 d1 d2 / 9 / 9 / 9 / 5 % 5 : ℕ) - (2 : ℤ) = dc1 := by unfold enc3; omega
  have hdec_dc0 : (enc3 dc0 dc1 dc2 d0 d1 d2 / 9 / 9 / 9 / 5 / 5 : ℕ) - (2 : ℤ) = dc0 := by unfold enc3; omega
  unfold next3
  simp only [hdec_d2, hdec_d1, hdec_d0, hdec_dc2, hdec_dc1, hdec_dc0, list_sum_map_flatMap,
    list_sum_map_filterMap_some]
  rw [list_sum_map_eq_finset _ (nodup_intRange _ _)]
  simp_rw [list_sum_map_eq_finset _ (nodup_intRange _ _)]
  set S0 := (intRange (max (-2) (dc0 + d0)) (min 2 (dc0 + d1))).toFinset
  set S1 := (intRange (max (-2) (dc1 + d1)) (min 2 (dc1 + d2))).toFinset
  set S2 := (intRange (max (-2) (dc2 + d2)) 2).toFinset
  have hiff : ∀ c : Fin 4 → Fin 3,
      ValidStep ![dc0, dc1, dc2] ![d0, d1, d2] c ↔
        ((colDiff c 0, colDiff c 1), colDiff c 2) ∈ (S0 ×ˢ S1) ×ˢ S2 := by
    intro c
    simp only [S0, S1, S2, Finset.mem_product, List.mem_toFinset, mem_intRange]
    have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; have := (c 3).isLt
    have hc0 : colDiff c 0 = ((c 1).val : ℤ) - (c 0).val := rfl
    have hc1 : colDiff c 1 = ((c 2).val : ℤ) - (c 1).val := rfl
    have hc2 : colDiff c 2 = ((c 3).val : ℤ) - (c 2).val := rfl
    rw [hc0, hc1, hc2]
    unfold ValidStep
    constructor
    · rintro ⟨h1, _, h3⟩
      have h10 : d0 ≤ colDiff c 0 - dc0 := h1 0
      have h11 : d1 ≤ colDiff c 1 - dc1 := h1 1
      have h12 : d2 ≤ colDiff c 2 - dc2 := h1 2
      have h30 : colDiff c 0 - dc0 ≤ d1 := h3 0
      have h31 : colDiff c 1 - dc1 ≤ d2 := h3 1
      rw [hc0] at h10 h30
      rw [hc1] at h11 h31
      rw [hc2] at h12
      omega
    · rintro ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, ⟨c1, c2⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i; fin_cases i
        · change d0 ≤ colDiff c 0 - dc0; rw [hc0]; omega
        · change d1 ≤ colDiff c 1 - dc1; rw [hc1]; omega
        · change d2 ≤ colDiff c 2 - dc2; rw [hc2]; omega
      · intro i; fin_cases i
        · change colDiff c 0 - dc0 ≤ colDiff c 1 - dc1; rw [hc0, hc1]; omega
        · change colDiff c 1 - dc1 ≤ colDiff c 2 - dc2; rw [hc1, hc2]; omega
      · intro i; fin_cases i
        · change colDiff c 0 - dc0 ≤ d1; rw [hc0]; omega
        · change colDiff c 1 - dc1 ≤ d2; rw [hc1]; omega
  have h1 : (∑ c : Fin 4 → Fin 3,
      if ValidStep ![dc0, dc1, dc2] ![d0, d1, d2] c
      then f (enc3 (colDiff c 0) (colDiff c 1) (colDiff c 2)
        (colDiff c 0 - dc0) (colDiff c 1 - dc1) (colDiff c 2 - dc2)) else 0) =
    ∑ p ∈ (S0 ×ˢ S1) ×ˢ S2,
      w3 p.1.1 p.1.2 p.2 * f (enc3 p.1.1 p.1.2 p.2 (p.1.1 - dc0) (p.1.2 - dc1) (p.2 - dc2)) := by
    simp_rw [hiff]
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun c : Fin 4 → Fin 3 =>
        ((colDiff c 0, colDiff c 1), colDiff c 2) ∈ (S0 ×ˢ S1) ×ˢ S2))
      (t := (S0 ×ˢ S1) ×ˢ S2) (g := fun c => ((colDiff c 0, colDiff c 1), colDiff c 2))]
    · apply Finset.sum_congr rfl
      intro p hp
      have hset : (Finset.univ.filter (fun c : Fin 4 → Fin 3 =>
            ((colDiff c 0, colDiff c 1), colDiff c 2) ∈ (S0 ×ˢ S1) ×ˢ S2)).filter
          (fun c => ((colDiff c 0, colDiff c 1), colDiff c 2) = p) =
          Finset.univ.filter (fun c : Fin 4 → Fin 3 =>
            colDiff c 0 = p.1.1 ∧ colDiff c 1 = p.1.2 ∧ colDiff c 2 = p.2) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
        exact ⟨fun ⟨_, ⟨e0, e1⟩, e2⟩ => ⟨e0, e1, e2⟩,
          fun ⟨e0, e1, e2⟩ => ⟨by
            have he : ((colDiff c 0, colDiff c 1), colDiff c 2) = p := Prod.ext (Prod.ext e0 e1) e2
            rwa [he], ⟨e0, e1⟩, e2⟩⟩
      rw [hset]
      have hconst : ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin 3 =>
            colDiff c 0 = p.1.1 ∧ colDiff c 1 = p.1.2 ∧ colDiff c 2 = p.2),
          f (enc3 (colDiff c 0) (colDiff c 1) (colDiff c 2)
            (colDiff c 0 - dc0) (colDiff c 1 - dc1) (colDiff c 2 - dc2)) =
        ∑ _c ∈ Finset.univ.filter (fun c : Fin 4 → Fin 3 =>
            colDiff c 0 = p.1.1 ∧ colDiff c 1 = p.1.2 ∧ colDiff c 2 = p.2),
          f (enc3 p.1.1 p.1.2 p.2 (p.1.1 - dc0) (p.1.2 - dc1) (p.2 - dc2)) := by
        apply Finset.sum_congr rfl
        intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨e0, e1, e2⟩
        rw [e0, e1, e2]
      rw [hconst, Finset.sum_const, smul_eq_mul, ← card_col3 p.1.1 p.1.2 p.2, Fintype.card_subtype]
    · intro c hc; exact (Finset.mem_filter.mp hc).2
  rw [h1, Finset.sum_product, Finset.sum_product]

open Classical in
lemma dp3_eval (k : ℕ) (f : ℕ → ℕ) :
    ((NatTree.step next3)^[k] initTree3).eval f =
      ∑ A : { A : Fin 4 → Fin (k + 2) → Fin 3 // ValidGen A }, f (endKey3 (by omega) A.1) := by
  induction k generalizing f with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    have hinit : initTree3.eval f =
        ∑ a0 ∈ (intRange (-2) 2).toFinset, ∑ a1 ∈ (intRange (-2) 2).toFinset,
          ∑ a2 ∈ (intRange (-2) 2).toFinset,
            ∑ b0 ∈ (intRange (-2) 2).toFinset, ∑ b1 ∈ (intRange (-2) 2).toFinset,
              ∑ b2 ∈ (intRange (-2) 2).toFinset,
                if b0 - a0 ≤ b1 - a1 ∧ b1 - a1 ≤ b2 - a2
                then w3 a0 a1 a2 * w3 b0 b1 b2 *
                  f (enc3 b0 b1 b2 (b0 - a0) (b1 - a1) (b2 - a2)) else 0 := by
      unfold initTree3
      simp only [NatTree.eval_mergeList_map, apply_ite (NatTree.eval f), NatTree.eval_insertAdd,
        NatTree.eval, zero_add]
      rw [list_sum_map_eq_finset _ (nodup_intRange _ _)]
      simp_rw [list_sum_map_eq_finset _ (nodup_intRange _ _)]
      apply Finset.sum_congr rfl; intro a0 _
      apply Finset.sum_congr rfl; intro a1 _
      apply Finset.sum_congr rfl; intro a2 _
      split_ifs with hwa
      · simp [hwa]
      · apply Finset.sum_congr rfl; intro b0 _
        apply Finset.sum_congr rfl; intro b1 _
        split_ifs with hle1
        · apply Finset.sum_congr rfl; intro b2 _
          by_cases hwb : w3 b0 b1 b2 = 0
          · simp [hwb]
          · by_cases hle2 : b1 - a1 ≤ b2 - a2
            · simp [hwb, hle1, hle2]
            · simp [hwb, hle2]
        · simp [hle1]
    rw [hinit]
    have hsum_all :
        (∑ A : { A : Fin 4 → Fin 2 → Fin 3 // ValidGen A }, f (endKey3 (by omega) A.1)) =
        ∑ c0 : Fin 4 → Fin 3, ∑ c1 : Fin 4 → Fin 3,
          if colDiff c1 0 - colDiff c0 0 ≤ colDiff c1 1 - colDiff c0 1 ∧
             colDiff c1 1 - colDiff c0 1 ≤ colDiff c1 2 - colDiff c0 2
          then f (enc3 (colDiff c1 0) (colDiff c1 1) (colDiff c1 2)
            (colDiff c1 0 - colDiff c0 0) (colDiff c1 1 - colDiff c0 1)
            (colDiff c1 2 - colDiff c0 2)) else 0 := by
      have hvg : ∀ (A : Fin 4 → Fin 2 → Fin 3),
          ValidGen A ↔
            colDiff (fun r => A r 1) 0 - colDiff (fun r => A r 0) 0 ≤
              colDiff (fun r => A r 1) 1 - colDiff (fun r => A r 0) 1 ∧
            colDiff (fun r => A r 1) 1 - colDiff (fun r => A r 0) 1 ≤
              colDiff (fun r => A r 1) 2 - colDiff (fun r => A r 0) 2 := by
        intro A
        unfold ValidGen
        constructor
        · rintro ⟨_, hV, _⟩
          have h0 := hV 0 0; have h1 := hV 1 0
          rw [subDiffGen_eq_colDiff, subDiffGen_eq_colDiff] at h0 h1
          exact ⟨h0, h1⟩
        · rintro ⟨h0, h1⟩
          refine ⟨fun _ j => Fin.elim0 j, ?_, fun _ j => Fin.elim0 j⟩
          intro i j; fin_cases i <;> fin_cases j <;>
            (rw [subDiffGen_eq_colDiff, subDiffGen_eq_colDiff]; assumption)
      rw [← Fintype.sum_prod_type']
      have hsub : (∑ A : { A : Fin 4 → Fin 2 → Fin 3 // ValidGen A }, f (endKey3 (by omega) A.1)) =
          ∑ A : Fin 4 → Fin 2 → Fin 3, if ValidGen A then f (endKey3 (by omega) A) else 0 := by
        let g : (Fin 4 → Fin 2 → Fin 3) → ℕ := fun A => f (endKey3 (by omega) A)
        change (∑ A : { A : Fin 4 → Fin 2 → Fin 3 // ValidGen A }, g A.1) = _
        rw [← Finset.sum_subtype (Finset.univ.filter (fun A : Fin 4 → Fin 2 → Fin 3 => ValidGen A))
          (fun A => by simp)]
        exact Finset.sum_filter _ _
      rw [hsub]
      refine Fintype.sum_equiv (col2Equiv 3) _ _ (fun A => ?_)
      dsimp only [col2Equiv, Equiv.coe_fn_mk]
      refine ite_congr (propext (hvg A)) (fun _ => ?_) (fun _ => rfl)
      apply congrArg f; simp only [endKey3, subDiffGen_eq_colDiff]; rfl
    rw [hsum_all]
    have hgroup3 : ∀ (g : ℤ → ℤ → ℤ → ℕ),
        (∑ c : Fin 4 → Fin 3, g (colDiff c 0) (colDiff c 1) (colDiff c 2)) =
        ∑ x0 ∈ (intRange (-2) 2).toFinset, ∑ x1 ∈ (intRange (-2) 2).toFinset,
          ∑ x2 ∈ (intRange (-2) 2).toFinset, w3 x0 x1 x2 * g x0 x1 x2 := by
      intro g
      set S := (intRange (-2) 2).toFinset
      have hprod : (∑ p ∈ (S ×ˢ S) ×ˢ S, w3 p.1.1 p.1.2 p.2 * g p.1.1 p.1.2 p.2) =
          ∑ x0 ∈ S, ∑ x1 ∈ S, ∑ x2 ∈ S, w3 x0 x1 x2 * g x0 x1 x2 := by
        rw [Finset.sum_product, Finset.sum_product]
      rw [← hprod]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (S ×ˢ S) ×ˢ S)
        (g := fun c : Fin 4 → Fin 3 => ((colDiff c 0, colDiff c 1), colDiff c 2))]
      · apply Finset.sum_congr rfl
        intro p _
        have hconst : ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Fin 3 =>
              ((colDiff c 0, colDiff c 1), colDiff c 2) = p),
            g (colDiff c 0) (colDiff c 1) (colDiff c 2) =
          ∑ _c ∈ Finset.univ.filter (fun c : Fin 4 → Fin 3 =>
              ((colDiff c 0, colDiff c 1), colDiff c 2) = p),
            g p.1.1 p.1.2 p.2 := by
          apply Finset.sum_congr rfl
          intro c hc
          have hpair := (Finset.mem_filter.mp hc).2
          rw [Prod.ext_iff, Prod.ext_iff] at hpair
          dsimp only at hpair
          rw [hpair.1.1, hpair.1.2, hpair.2]
        rw [hconst, Finset.sum_const, smul_eq_mul, ← card_col3 p.1.1 p.1.2 p.2, Fintype.card_subtype]
        apply congrArg (· * g p.1.1 p.1.2 p.2)
        apply congrArg Finset.card
        ext c; simp [Prod.ext_iff, and_assoc]
      · intro c _
        simp only [S, Finset.mem_product, List.mem_toFinset, mem_intRange]
        have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; have := (c 3).isLt
        unfold colDiff; omega
    have hinner3 : ∀ c0 : Fin 4 → Fin 3,
        (∑ c1 : Fin 4 → Fin 3,
          if colDiff c1 0 - colDiff c0 0 ≤ colDiff c1 1 - colDiff c0 1 ∧
             colDiff c1 1 - colDiff c0 1 ≤ colDiff c1 2 - colDiff c0 2
          then f (enc3 (colDiff c1 0) (colDiff c1 1) (colDiff c1 2)
            (colDiff c1 0 - colDiff c0 0) (colDiff c1 1 - colDiff c0 1)
            (colDiff c1 2 - colDiff c0 2)) else 0) =
        ∑ b0 ∈ (intRange (-2) 2).toFinset, ∑ b1 ∈ (intRange (-2) 2).toFinset,
          ∑ b2 ∈ (intRange (-2) 2).toFinset, w3 b0 b1 b2 *
            (if b0 - colDiff c0 0 ≤ b1 - colDiff c0 1 ∧ b1 - colDiff c0 1 ≤ b2 - colDiff c0 2
             then f (enc3 b0 b1 b2 (b0 - colDiff c0 0) (b1 - colDiff c0 1) (b2 - colDiff c0 2)) else 0) :=
      fun c0 => hgroup3 (fun b0 b1 b2 =>
        if b0 - colDiff c0 0 ≤ b1 - colDiff c0 1 ∧ b1 - colDiff c0 1 ≤ b2 - colDiff c0 2
        then f (enc3 b0 b1 b2 (b0 - colDiff c0 0) (b1 - colDiff c0 1) (b2 - colDiff c0 2)) else 0)
    simp_rw [hinner3]
    rw [hgroup3 (fun a0 a1 a2 =>
      ∑ b0 ∈ (intRange (-2) 2).toFinset, ∑ b1 ∈ (intRange (-2) 2).toFinset,
        ∑ b2 ∈ (intRange (-2) 2).toFinset, w3 b0 b1 b2 *
          (if b0 - a0 ≤ b1 - a1 ∧ b1 - a1 ≤ b2 - a2
           then f (enc3 b0 b1 b2 (b0 - a0) (b1 - a1) (b2 - a2)) else 0))]
    apply Finset.sum_congr rfl; intro a0 _
    apply Finset.sum_congr rfl; intro a1 _
    apply Finset.sum_congr rfl; intro a2 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b0 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b2 _
    split_ifs <;> ring
  | succ k ih =>
    rw [Function.iterate_succ_apply', NatTree.eval_step, ih]
    have hpeel :
        (∑ A : { A : Fin 4 → Fin (k + 3) → Fin 3 // ValidGen A }, f (endKey3 (by omega) A.1)) =
        ∑ B : { B : Fin 4 → Fin (k + 2) → Fin 3 // ValidGen B },
          ∑ c : Fin 4 → Fin 3,
            if ValidStep (colDiff (fun r => B.1 r (Fin.last (k + 1))))
                (fun i => subDiffGen B.1 i ⟨k, by omega⟩) c
            then f (enc3 (colDiff c 0) (colDiff c 1) (colDiff c 2)
              (colDiff c 0 - colDiff (fun r => B.1 r (Fin.last (k + 1))) 0)
              (colDiff c 1 - colDiff (fun r => B.1 r (Fin.last (k + 1))) 1)
              (colDiff c 2 - colDiff (fun r => B.1 r (Fin.last (k + 1))) 2))
            else 0 := by
      let e1 : { A : Fin 4 → Fin (k + 3) → Fin 3 // ValidGen A } ≃
          Σ B : { B : Fin 4 → Fin (k + 2) → Fin 3 // ValidGen B },
            { c : Fin 4 → Fin 3 //
              ValidStep (colDiff (fun r => B.1 r (Fin.last (k + 1))))
                (fun i => subDiffGen B.1 i ⟨k, by omega⟩) c } :=
        { toFun := fun ⟨A, hA⟩ =>
            let p := peelLastCol A
            have hglue : glueLastCol p = A := (peelEquiv 3 (k + 1)).left_inv A
            have hiff := (validGen_succ_iff (by omega) p.1 p.2).mp (hglue ▸ hA)
            ⟨⟨p.1, hiff.1⟩, ⟨p.2, hiff.2⟩⟩
          invFun := fun ⟨⟨B, hB⟩, ⟨c, hc⟩⟩ =>
            ⟨glueLastCol (B, c), (validGen_succ_iff (by omega) B c).mpr ⟨hB, hc⟩⟩
          left_inv := fun ⟨A, _⟩ => Subtype.ext ((peelEquiv 3 (k + 1)).left_inv A)
          right_inv := fun ⟨⟨B, hB⟩, ⟨c, hc⟩⟩ => by
            dsimp only
            have hr : peelLastCol (glueLastCol (B, c)) = (B, c) :=
              (peelEquiv 3 (k + 1)).right_inv (B, c)
            refine Sigma.ext (Subtype.ext (congrArg Prod.fst hr)) ?_
            dsimp only
            have haux : ∀ (p : (Fin 4 → Fin (k + 2) → Fin 3) × (Fin 4 → Fin 3))
                (hp : p = (B, c))
                (hc1 : ValidStep (colDiff (fun r => p.1 r (Fin.last (k + 1)))) (fun i => subDiffGen p.1 i ⟨k, by omega⟩) p.2),
                HEq (⟨p.2, hc1⟩ : { c' // ValidStep (colDiff (fun r => p.1 r (Fin.last (k + 1)))) (fun i => subDiffGen p.1 i ⟨k, by omega⟩) c' })
                    (⟨c, hc⟩ : { c' // ValidStep (colDiff (fun r => B r (Fin.last (k + 1)))) (fun i => subDiffGen B i ⟨k, by omega⟩) c' }) := by
              intro p hp; subst hp; intro _; rfl
            exact haux _ hr _ }
      refine (Fintype.sum_equiv e1 _
        (fun x => f (enc3 (colDiff x.2.1 0) (colDiff x.2.1 1) (colDiff x.2.1 2)
          (colDiff x.2.1 0 - colDiff (fun r => x.1.1 r (Fin.last (k + 1))) 0)
          (colDiff x.2.1 1 - colDiff (fun r => x.1.1 r (Fin.last (k + 1))) 1)
          (colDiff x.2.1 2 - colDiff (fun r => x.1.1 r (Fin.last (k + 1))) 2)))
        (fun ⟨A, hA⟩ => ?_)).trans ?_
      · simp only [e1, Equiv.coe_fn_mk, endKey3]
        apply congrArg f
        simp only [subDiffGen_eq_colDiff]
        rfl
      · rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro B _
        let g : (Fin 4 → Fin 3) → ℕ := fun c =>
          f (enc3 (colDiff c 0) (colDiff c 1) (colDiff c 2)
            (colDiff c 0 - colDiff (fun r => B.1 r (Fin.last (k + 1))) 0)
            (colDiff c 1 - colDiff (fun r => B.1 r (Fin.last (k + 1))) 1)
            (colDiff c 2 - colDiff (fun r => B.1 r (Fin.last (k + 1))) 2))
        change (∑ y : { c : Fin 4 → Fin 3 //
          ValidStep (colDiff (fun r => B.1 r (Fin.last (k + 1))))
            (fun i => subDiffGen B.1 i ⟨k, by omega⟩) c }, g y.1) = _
        rw [← Finset.sum_subtype (Finset.univ.filter (fun c : Fin 4 → Fin 3 =>
          ValidStep (colDiff (fun r => B.1 r (Fin.last (k + 1))))
            (fun i => subDiffGen B.1 i ⟨k, by omega⟩) c)) (fun c => by simp)]
        exact Finset.sum_filter _ _
    rw [hpeel]
    apply Finset.sum_congr rfl
    intro B _
    have hdc0 : -2 ≤ colDiff (fun r => B.1 r (Fin.last (k + 1))) 0 ∧
        colDiff (fun r => B.1 r (Fin.last (k + 1))) 0 ≤ 2 := by
      have := (B.1 0 (Fin.last (k + 1))).isLt; have := (B.1 1 (Fin.last (k + 1))).isLt
      unfold colDiff; omega
    have hdc1 : -2 ≤ colDiff (fun r => B.1 r (Fin.last (k + 1))) 1 ∧
        colDiff (fun r => B.1 r (Fin.last (k + 1))) 1 ≤ 2 := by
      have := (B.1 1 (Fin.last (k + 1))).isLt; have := (B.1 2 (Fin.last (k + 1))).isLt
      unfold colDiff; omega
    have hdc2 : -2 ≤ colDiff (fun r => B.1 r (Fin.last (k + 1))) 2 ∧
        colDiff (fun r => B.1 r (Fin.last (k + 1))) 2 ≤ 2 := by
      have := (B.1 2 (Fin.last (k + 1))).isLt; have := (B.1 3 (Fin.last (k + 1))).isLt
      unfold colDiff; omega
    have hd0 : -4 ≤ subDiffGen B.1 0 ⟨k, by omega⟩ ∧ subDiffGen B.1 0 ⟨k, by omega⟩ ≤ 4 := by
      unfold subDiffGen
      have := (B.1 0 ⟨k, by omega⟩).isLt; have := (B.1 1 ⟨k, by omega⟩).isLt
      have := (B.1 0 ⟨k + 1, by omega⟩).isLt; have := (B.1 1 ⟨k + 1, by omega⟩).isLt
      simp only [Fin.castSucc_mk, Fin.succ_mk]
      omega
    have hd1 : -4 ≤ subDiffGen B.1 1 ⟨k, by omega⟩ ∧ subDiffGen B.1 1 ⟨k, by omega⟩ ≤ 4 := by
      unfold subDiffGen
      have := (B.1 1 ⟨k, by omega⟩).isLt; have := (B.1 2 ⟨k, by omega⟩).isLt
      have := (B.1 1 ⟨k + 1, by omega⟩).isLt; have := (B.1 2 ⟨k + 1, by omega⟩).isLt
      simp only [Fin.castSucc_mk, Fin.succ_mk]
      omega
    have hd2 : -4 ≤ subDiffGen B.1 2 ⟨k, by omega⟩ ∧ subDiffGen B.1 2 ⟨k, by omega⟩ ≤ 4 := by
      unfold subDiffGen
      have := (B.1 2 ⟨k, by omega⟩).isLt; have := (B.1 3 ⟨k, by omega⟩).isLt
      have := (B.1 2 ⟨k + 1, by omega⟩).isLt; have := (B.1 3 ⟨k + 1, by omega⟩).isLt
      simp only [Fin.castSucc_mk, Fin.succ_mk]
      omega
    have hfun1 : ![colDiff (fun r => B.1 r (Fin.last (k + 1))) 0,
        colDiff (fun r => B.1 r (Fin.last (k + 1))) 1,
        colDiff (fun r => B.1 r (Fin.last (k + 1))) 2] =
        colDiff (fun r => B.1 r (Fin.last (k + 1))) := by
      funext i; fin_cases i <;> rfl
    have hfun2 : ![subDiffGen B.1 0 ⟨k, by omega⟩, subDiffGen B.1 1 ⟨k, by omega⟩,
        subDiffGen B.1 2 ⟨k, by omega⟩] =
        (fun i => subDiffGen B.1 i ⟨k, by omega⟩) := by
      funext i; fin_cases i <;> rfl
    have hns := next3_sound
      (colDiff (fun r => B.1 r (Fin.last (k + 1))) 0)
      (colDiff (fun r => B.1 r (Fin.last (k + 1))) 1)
      (colDiff (fun r => B.1 r (Fin.last (k + 1))) 2)
      (subDiffGen B.1 0 ⟨k, by omega⟩)
      (subDiffGen B.1 1 ⟨k, by omega⟩)
      (subDiffGen B.1 2 ⟨k, by omega⟩)
      hdc0 hdc1 hdc2 hd0 hd1 hd2 f
    rw [hfun1, hfun2] at hns
    exact hns.symm

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
open Classical in
lemma a_3 : a 3 = 25715 := by
  rw [card_validGen_6 3]
  have h := dp3_eval 5 (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [← h]
  rfl


/-! ### Part 3: Structural Theorem for `n ≥ 4` -/

lemma rect2x3_bounds {n : ℕ} (A : Fin (n + 1) → Fin 7 → Fin 3)
    (i : ℕ) (hi : i + 2 ≤ n) (j : ℕ) (hj : j + 3 ≤ 6) :
    -4 ≤ subblockDiff A ⟨i, by omega⟩ ⟨j, by omega⟩ +
         subblockDiff A ⟨i, by omega⟩ ⟨j + 1, by omega⟩ +
         subblockDiff A ⟨i, by omega⟩ ⟨j + 2, by omega⟩ +
         subblockDiff A ⟨i + 1, by omega⟩ ⟨j, by omega⟩ +
         subblockDiff A ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩ +
         subblockDiff A ⟨i + 1, by omega⟩ ⟨j + 2, by omega⟩ ∧
    subblockDiff A ⟨i, by omega⟩ ⟨j, by omega⟩ +
         subblockDiff A ⟨i, by omega⟩ ⟨j + 1, by omega⟩ +
         subblockDiff A ⟨i, by omega⟩ ⟨j + 2, by omega⟩ +
         subblockDiff A ⟨i + 1, by omega⟩ ⟨j, by omega⟩ +
         subblockDiff A ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩ +
         subblockDiff A ⟨i + 1, by omega⟩ ⟨j + 2, by omega⟩ ≤ 4 := by
  have htel :
      subblockDiff A ⟨i, by omega⟩ ⟨j, by omega⟩ +
      subblockDiff A ⟨i, by omega⟩ ⟨j + 1, by omega⟩ +
      subblockDiff A ⟨i, by omega⟩ ⟨j + 2, by omega⟩ +
      subblockDiff A ⟨i + 1, by omega⟩ ⟨j, by omega⟩ +
      subblockDiff A ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩ +
      subblockDiff A ⟨i + 1, by omega⟩ ⟨j + 2, by omega⟩ =
      ((A ⟨i, by omega⟩ ⟨j, by omega⟩ : ℕ) : ℤ) +
      ((A ⟨i + 2, by omega⟩ ⟨j + 3, by omega⟩ : ℕ) : ℤ) -
      ((A ⟨i, by omega⟩ ⟨j + 3, by omega⟩ : ℕ) : ℤ) -
      ((A ⟨i + 2, by omega⟩ ⟨j, by omega⟩ : ℕ) : ℤ) := by
    unfold subblockDiff
    simp only [Fin.castSucc_mk, Fin.succ_mk]
    ring
  rw [htel]
  have h1 := (A ⟨i, by omega⟩ ⟨j, by omega⟩).isLt
  have h2 := (A ⟨i + 2, by omega⟩ ⟨j + 3, by omega⟩).isLt
  have h3 := (A ⟨i, by omega⟩ ⟨j + 3, by omega⟩).isLt
  have h4 := (A ⟨i + 2, by omega⟩ ⟨j, by omega⟩).isLt
  omega

lemma D_horiz_le {n : ℕ} {A : Fin (n + 1) → Fin 7 → Fin 3} (hA : IsValid A)
    (i : Fin n) {j1 j2 : Fin 6} (hj : j1.val ≤ j2.val) :
    subblockDiff A i j1 ≤ subblockDiff A i j2 := by
  obtain ⟨k, hk⟩ : ∃ k, j2.val = j1.val + k := ⟨j2.val - j1.val, by omega⟩
  induction k generalizing j2 with
  | zero =>
    have heq : j1 = j2 := by ext; omega
    subst heq; exact le_rfl
  | succ k ih =>
    have hprev := ih (j2 := ⟨j1.val + k, by omega⟩) (by dsimp; omega) rfl
    have hstep := hA.1 i ⟨j1.val + k, by omega⟩
    have heq : (⟨j1.val + k, by omega⟩ : Fin 5).succ = j2 := by ext; simp; omega
    rw [heq] at hstep
    exact hprev.trans hstep

lemma D_le_zero_of_mid {n : ℕ} (hn : 4 ≤ n) {A : Fin (n + 1) → Fin 7 → Fin 3} (hA : IsValid A)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 3 ≤ n) (j : Fin 6) :
    subblockDiff A ⟨i, by omega⟩ j ≤ 0 := by
  have hH : ∀ (r : ℕ) (hr : r < n) (c : ℕ) (hc : c < 5),
      subblockDiff A ⟨r, hr⟩ ⟨c, by omega⟩ ≤ subblockDiff A ⟨r, hr⟩ ⟨c + 1, by omega⟩ := by
    intro r hr c hc
    simpa only [Fin.castSucc_mk, Fin.succ_mk] using hA.1 ⟨r, hr⟩ ⟨c, hc⟩
  have hNE : ∀ (r : ℕ) (hr : r + 1 < n) (c : ℕ) (hc : c < 5),
      subblockDiff A ⟨r, by omega⟩ ⟨c + 1, by omega⟩ ≤
        subblockDiff A ⟨r + 1, hr⟩ ⟨c, by omega⟩ := by
    intro r hr c hc
    simpa only [Fin.castSucc_mk, Fin.succ_mk] using hA.2.2 ⟨r, by omega⟩ ⟨c, hc⟩
  by_contra hgt
  push Not at hgt
  have h_i5 : 1 ≤ subblockDiff A ⟨i, by omega⟩ ⟨5, by omega⟩ := by
    have := D_horiz_le hA ⟨i, by omega⟩ (j1 := j) (j2 := ⟨5, by omega⟩) (by dsimp; omega)
    omega
  have h_i14 : 1 ≤ subblockDiff A ⟨i + 1, by omega⟩ ⟨4, by omega⟩ :=
    le_trans h_i5 (hNE i (by omega) 4 (by omega))
  have h_i15 : 1 ≤ subblockDiff A ⟨i + 1, by omega⟩ ⟨5, by omega⟩ :=
    le_trans h_i14 (hH (i + 1) (by omega) 4 (by omega))
  have h_i23 : 1 ≤ subblockDiff A ⟨i + 2, by omega⟩ ⟨3, by omega⟩ :=
    le_trans h_i14 (hNE (i + 1) (by omega) 3 (by omega))
  have h_i24 : 1 ≤ subblockDiff A ⟨i + 2, by omega⟩ ⟨4, by omega⟩ :=
    le_trans h_i23 (hH (i + 2) (by omega) 3 (by omega))
  have h_i25 : 1 ≤ subblockDiff A ⟨i + 2, by omega⟩ ⟨5, by omega⟩ :=
    le_trans h_i24 (hH (i + 2) (by omega) 4 (by omega))
  have hrect1 := (rect2x3_bounds A (i + 1) (by omega) 3 (by omega)).2
  simp only [Nat.add_assoc, Nat.reduceAdd] at hrect1
  have h_i13 : subblockDiff A ⟨i + 1, by omega⟩ ⟨3, by omega⟩ ≤ -1 := by omega
  have h_i4 : subblockDiff A ⟨i, by omega⟩ ⟨4, by omega⟩ ≤ -1 :=
    le_trans (hNE i (by omega) 3 (by omega)) h_i13
  have h_i3 : subblockDiff A ⟨i, by omega⟩ ⟨3, by omega⟩ ≤ -1 :=
    le_trans (hH i (by omega) 3 (by omega)) h_i4
  have h_i2 : subblockDiff A ⟨i, by omega⟩ ⟨2, by omega⟩ ≤ -1 :=
    le_trans (hH i (by omega) 2 (by omega)) h_i3
  have h_i1 : subblockDiff A ⟨i, by omega⟩ ⟨1, by omega⟩ ≤ -1 :=
    le_trans (hH i (by omega) 1 (by omega)) h_i2
  have h_i0 : subblockDiff A ⟨i, by omega⟩ ⟨0, by omega⟩ ≤ -1 :=
    le_trans (hH i (by omega) 0 (by omega)) h_i1
  have h_im3 : subblockDiff A ⟨i - 1, by omega⟩ ⟨3, by omega⟩ ≤ -1 := by
    have := hNE (i - 1) (by omega) 2 (by omega)
    have heq : (⟨i - 1 + 1, by omega⟩ : Fin n) = ⟨i, by omega⟩ := by ext; simp; omega
    rw [heq] at this
    exact le_trans this h_i2
  have h_im2 : subblockDiff A ⟨i - 1, by omega⟩ ⟨2, by omega⟩ ≤ -1 :=
    le_trans (hH (i - 1) (by omega) 2 (by omega)) h_im3
  have h_im1 : subblockDiff A ⟨i - 1, by omega⟩ ⟨1, by omega⟩ ≤ -1 :=
    le_trans (hH (i - 1) (by omega) 1 (by omega)) h_im2
  have h_im0 : subblockDiff A ⟨i - 1, by omega⟩ ⟨0, by omega⟩ ≤ -1 :=
    le_trans (hH (i - 1) (by omega) 0 (by omega)) h_im1
  have hrect2 := (rect2x3_bounds A (i - 1) (by omega) 0 (by omega)).1
  have heq : (⟨i - 1 + 1, by omega⟩ : Fin n) = ⟨i, by omega⟩ := by ext; simp; omega
  simp only [Nat.zero_add, heq] at hrect2
  omega

lemma D_ge_zero_of_mid {n : ℕ} (hn : 4 ≤ n) {A : Fin (n + 1) → Fin 7 → Fin 3} (hA : IsValid A)
    (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i + 2 ≤ n) (j : Fin 6) :
    0 ≤ subblockDiff A ⟨i, by omega⟩ j := by
  have hH : ∀ (r : ℕ) (hr : r < n) (c : ℕ) (hc : c < 5),
      subblockDiff A ⟨r, hr⟩ ⟨c, by omega⟩ ≤ subblockDiff A ⟨r, hr⟩ ⟨c + 1, by omega⟩ := by
    intro r hr c hc
    simpa only [Fin.castSucc_mk, Fin.succ_mk] using hA.1 ⟨r, hr⟩ ⟨c, hc⟩
  have hNE : ∀ (r : ℕ) (hr : r + 1 < n) (c : ℕ) (hc : c < 5),
      subblockDiff A ⟨r, by omega⟩ ⟨c + 1, by omega⟩ ≤
        subblockDiff A ⟨r + 1, hr⟩ ⟨c, by omega⟩ := by
    intro r hr c hc
    simpa only [Fin.castSucc_mk, Fin.succ_mk] using hA.2.2 ⟨r, by omega⟩ ⟨c, hc⟩
  by_contra hlt
  push Not at hlt
  have h_i0 : subblockDiff A ⟨i, by omega⟩ ⟨0, by omega⟩ ≤ -1 := by
    have := D_horiz_le hA ⟨i, by omega⟩ (j1 := ⟨0, by omega⟩) (j2 := j) (by dsimp; omega)
    omega
  have h_im11 : subblockDiff A ⟨i - 1, by omega⟩ ⟨1, by omega⟩ ≤ -1 := by
    have := hNE (i - 1) (by omega) 0 (by omega)
    have heq : (⟨i - 1 + 1, by omega⟩ : Fin n) = ⟨i, by omega⟩ := by ext; simp; omega
    rw [heq] at this
    exact le_trans this h_i0
  have h_im10 : subblockDiff A ⟨i - 1, by omega⟩ ⟨0, by omega⟩ ≤ -1 :=
    le_trans (hH (i - 1) (by omega) 0 (by omega)) h_im11
  have h_im22 : subblockDiff A ⟨i - 2, by omega⟩ ⟨2, by omega⟩ ≤ -1 := by
    have := hNE (i - 2) (by omega) 1 (by omega)
    have heq : (⟨i - 2 + 1, by omega⟩ : Fin n) = ⟨i - 1, by omega⟩ := by ext; simp; omega
    rw [heq] at this
    exact le_trans this h_im11
  have h_im21 : subblockDiff A ⟨i - 2, by omega⟩ ⟨1, by omega⟩ ≤ -1 :=
    le_trans (hH (i - 2) (by omega) 1 (by omega)) h_im22
  have h_im20 : subblockDiff A ⟨i - 2, by omega⟩ ⟨0, by omega⟩ ≤ -1 :=
    le_trans (hH (i - 2) (by omega) 0 (by omega)) h_im21
  have hrect1 := (rect2x3_bounds A (i - 2) (by omega) 0 (by omega)).1
  have heq1 : (⟨i - 2 + 1, by omega⟩ : Fin n) = ⟨i - 1, by omega⟩ := by ext; simp; omega
  simp only [Nat.zero_add, heq1] at hrect1
  have h_im12 : 1 ≤ subblockDiff A ⟨i - 1, by omega⟩ ⟨2, by omega⟩ := by omega
  have h_i1 : 1 ≤ subblockDiff A ⟨i, by omega⟩ ⟨1, by omega⟩ := by
    have := hNE (i - 1) (by omega) 1 (by omega)
    have heq : (⟨i - 1 + 1, by omega⟩ : Fin n) = ⟨i, by omega⟩ := by ext; simp; omega
    rw [heq] at this
    exact le_trans h_im12 this
  have h_i2 : 1 ≤ subblockDiff A ⟨i, by omega⟩ ⟨2, by omega⟩ :=
    le_trans h_i1 (hH i (by omega) 1 (by omega))
  have h_i3 : 1 ≤ subblockDiff A ⟨i, by omega⟩ ⟨3, by omega⟩ :=
    le_trans h_i2 (hH i (by omega) 2 (by omega))
  have h_ip10 : 1 ≤ subblockDiff A ⟨i + 1, by omega⟩ ⟨0, by omega⟩ :=
    le_trans h_i1 (hNE i (by omega) 0 (by omega))
  have h_ip11 : 1 ≤ subblockDiff A ⟨i + 1, by omega⟩ ⟨1, by omega⟩ :=
    le_trans h_ip10 (hH (i + 1) (by omega) 0 (by omega))
  have h_ip12 : 1 ≤ subblockDiff A ⟨i + 1, by omega⟩ ⟨2, by omega⟩ :=
    le_trans h_ip11 (hH (i + 1) (by omega) 1 (by omega))
  have h_ip13 : 1 ≤ subblockDiff A ⟨i + 1, by omega⟩ ⟨3, by omega⟩ :=
    le_trans h_ip12 (hH (i + 1) (by omega) 2 (by omega))
  have hrect2 := (rect2x3_bounds A i (by omega) 1 (by omega)).2
  simp only [Nat.reduceAdd] at hrect2
  omega

/-! ### Part 4: Normalized Rows, Factorization for `n ≥ 4`, and 15-Pair Evaluation -/

abbrev Row := Fin 7 → Fin 3

def rowDiff (r1 r2 : Row) (j : Fin 6) : ℤ :=
  ((r1 j.castSucc : ℕ) : ℤ) + ((r2 j.succ : ℕ) : ℤ) -
    ((r1 j.succ : ℕ) : ℤ) - ((r2 j.castSucc : ℕ) : ℤ)

def rowMinVal (r : Row) : ℕ :=
  min (r 0).val (min (r 1).val (min (r 2).val (min (r 3).val (min (r 4).val (min (r 5).val (r 6).val)))))

def rowMaxVal (r : Row) : ℕ :=
  max (r 0).val (max (r 1).val (max (r 2).val (max (r 3).val (max (r 4).val (max (r 5).val (r 6).val)))))

lemma rowMinVal_le (r : Row) (j : Fin 7) : rowMinVal r ≤ (r j).val := by
  unfold rowMinVal; fin_cases j <;> simp <;> omega

lemma rowMinVal_eq_some (r : Row) : ∃ j : Fin 7, (r j).val = rowMinVal r := by
  unfold rowMinVal
  by_cases h0 : (r 0).val ≤ min (r 1).val (min (r 2).val (min (r 3).val (min (r 4).val (min (r 5).val (r 6).val))))
  · exact ⟨0, by omega⟩
  · by_cases h1 : (r 1).val ≤ min (r 2).val (min (r 3).val (min (r 4).val (min (r 5).val (r 6).val)))
    · exact ⟨1, by omega⟩
    · by_cases h2 : (r 2).val ≤ min (r 3).val (min (r 4).val (min (r 5).val (r 6).val))
      · exact ⟨2, by omega⟩
      · by_cases h3 : (r 3).val ≤ min (r 4).val (min (r 5).val (r 6).val)
        · exact ⟨3, by omega⟩
        · by_cases h4 : (r 4).val ≤ min (r 5).val (r 6).val
          · exact ⟨4, by omega⟩
          · by_cases h5 : (r 5).val ≤ (r 6).val
            · exact ⟨5, by omega⟩
            · exact ⟨6, by omega⟩

lemma le_rowMaxVal (r : Row) (j : Fin 7) : (r j).val ≤ rowMaxVal r := by
  unfold rowMaxVal; fin_cases j <;> simp <;> omega

lemma rowMaxVal_lt (r : Row) : rowMaxVal r < 3 := by
  unfold rowMaxVal
  have := (r 0).isLt; have := (r 1).isLt; have := (r 2).isLt
  have := (r 3).isLt; have := (r 4).isLt; have := (r 5).isLt; have := (r 6).isLt
  omega

abbrev NormRow := { r : Row // rowMinVal r = 0 }

abbrev Shift (r : NormRow) := { c : Fin 3 // c.val + rowMaxVal r.1 ≤ 2 }

def shiftRow (r : NormRow) (c : Shift r) : Row :=
  fun j => ⟨(r.1 j).val + c.1.val, by have := le_rowMaxVal r.1 j; have := c.2; omega⟩

def normOf (r : Row) : NormRow :=
  ⟨fun j => ⟨(r j).val - rowMinVal r, by have := (r j).isLt; omega⟩, by
    obtain ⟨j0, hj0⟩ := rowMinVal_eq_some r
    have hle := rowMinVal_le (fun j : Fin 7 => (⟨(r j).val - rowMinVal r, by have := (r j).isLt; omega⟩ : Fin 3)) j0
    simp only [hj0, Nat.sub_self] at hle
    omega⟩

def shiftOf (r : Row) : Shift (normOf r) :=
  ⟨⟨rowMinVal r, by have := rowMinVal_le r 0; have := (r 0).isLt; omega⟩, by
    simp only [normOf, rowMaxVal]
    have h0 := rowMinVal_le r 0; have h1 := rowMinVal_le r 1; have h2 := rowMinVal_le r 2
    have h3 := rowMinVal_le r 3; have h4 := rowMinVal_le r 4; have h5 := rowMinVal_le r 5
    have h6 := rowMinVal_le r 6
    have l0 := (r 0).isLt; have l1 := (r 1).isLt; have l2 := (r 2).isLt
    have l3 := (r 3).isLt; have l4 := (r 4).isLt; have l5 := (r 5).isLt; have l6 := (r 6).isLt
    omega⟩

lemma shiftRow_normOf_shiftOf (r : Row) : shiftRow (normOf r) (shiftOf r) = r := by
  funext j; ext
  simp only [shiftRow, normOf, shiftOf]
  have := rowMinVal_le r j
  omega

lemma normOf_shiftRow (r : NormRow) (c : Shift r) : normOf (shiftRow r c) = r := by
  have hmin : rowMinVal (shiftRow r c) = c.1.val := by
    have hge : ∀ j : Fin 7, c.1.val ≤ (shiftRow r c j).val := fun j => by
      simp only [shiftRow]; omega
    obtain ⟨j0, hj0⟩ := rowMinVal_eq_some r.1
    rw [r.2] at hj0
    have h1 := rowMinVal_le (shiftRow r c) j0
    simp only [shiftRow, hj0, zero_add] at h1
    obtain ⟨j1, hj1⟩ := rowMinVal_eq_some (shiftRow r c)
    have h2 := hge j1
    omega
  apply Subtype.ext
  funext j; ext
  simp only [normOf, shiftRow, hmin]
  omega

lemma rowDiff_shift_left (r : NormRow) (c : Shift r) (r2 : Row) (j : Fin 6) :
    rowDiff (shiftRow r c) r2 j = rowDiff r.1 r2 j := by
  unfold rowDiff shiftRow
  simp only [Nat.cast_add]
  ring

lemma rowDiff_shift_right (r1 : Row) (r : NormRow) (c : Shift r) (j : Fin 6) :
    rowDiff r1 (shiftRow r c) j = rowDiff r1 r.1 j := by
  unfold rowDiff shiftRow
  simp only [Nat.cast_add]
  ring

lemma rowDiff_zero_iff_normOf_eq (r1 r2 : Row) :
    (∀ j : Fin 6, rowDiff r1 r2 j = 0) ↔ normOf r1 = normOf r2 := by
  constructor
  · intro h
    have hdiff : ∀ j : Fin 7, ((r2 j).val : ℤ) - ((r1 j).val : ℤ) =
        ((r2 0).val : ℤ) - ((r1 0).val : ℤ) := by
      intro j
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
      unfold rowDiff at h0 h1 h2 h3 h4 h5
      fin_cases j <;> simp at h0 h1 h2 h3 h4 h5 ⊢ <;> omega
    have hmin_diff : (rowMinVal r2 : ℤ) - (rowMinVal r1 : ℤ) =
        ((r2 0).val : ℤ) - ((r1 0).val : ℤ) := by
      obtain ⟨j1, hj1⟩ := rowMinVal_eq_some r1
      obtain ⟨j2, hj2⟩ := rowMinVal_eq_some r2
      have l1 := rowMinVal_le r1 j2
      have l2 := rowMinVal_le r2 j1
      have d1 := hdiff j1
      have d2 := hdiff j2
      omega
    apply Subtype.ext
    funext j; ext
    simp only [normOf]
    have dj := hdiff j
    have m1 := rowMinVal_le r1 j
    have m2 := rowMinVal_le r2 j
    omega
  · intro heq j
    rw [← shiftRow_normOf_shiftOf r1, ← shiftRow_normOf_shiftOf r2,
      rowDiff_shift_left, rowDiff_shift_right, heq]
    unfold rowDiff; ring

def IsTopPair (r : NormRow) (p : Row × Row) : Prop :=
  (∀ j : Fin 5, rowDiff p.1 p.2 j.castSucc ≤ rowDiff p.1 p.2 j.succ) ∧
  (∀ j : Fin 5, rowDiff p.2 r.1 j.castSucc ≤ rowDiff p.2 r.1 j.succ) ∧
  (∀ j : Fin 6, rowDiff p.1 p.2 j ≤ rowDiff p.2 r.1 j) ∧
  (∀ j : Fin 5, rowDiff p.1 p.2 j.succ ≤ rowDiff p.2 r.1 j.castSucc) ∧
  (∀ j : Fin 6, rowDiff p.2 r.1 j ≤ 0)

def IsBotPair (r : NormRow) (p : Row × Row) : Prop :=
  (∀ j : Fin 5, rowDiff r.1 p.1 j.castSucc ≤ rowDiff r.1 p.1 j.succ) ∧
  (∀ j : Fin 5, rowDiff p.1 p.2 j.castSucc ≤ rowDiff p.1 p.2 j.succ) ∧
  (∀ j : Fin 6, rowDiff r.1 p.1 j ≤ rowDiff p.1 p.2 j) ∧
  (∀ j : Fin 5, rowDiff r.1 p.1 j.succ ≤ rowDiff p.1 p.2 j.castSucc) ∧
  (∀ j : Fin 6, 0 ≤ rowDiff r.1 p.1 j)

lemma card_shift (r : NormRow) : Fintype.card (Shift r) = 3 - rowMaxVal r.1 := by
  rw [Fintype.card_subtype]
  have hfin3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [hfin3]
  have hlt := rowMaxVal_lt r.1
  simp only [Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp <;> omega

lemma subblockDiff_eq_rowDiff {n : ℕ} (A : Fin (n + 1) → Fin 7 → Fin 3) (i : Fin n) (j : Fin 6) :
    subblockDiff A i j = rowDiff (A i.castSucc) (A i.succ) j := rfl

lemma shiftRow_eqRec_shiftOf (x : Row) (r' : NormRow) (h : normOf x = r') :
    x = shiftRow r' (h ▸ shiftOf x) := by
  subst h; exact (shiftRow_normOf_shiftOf x).symm

/-- Exact bijection decomposing valid `(n+1) × 7` arrays for `n ≥ 4`. -/
def decompEquiv (n : ℕ) (hn : 4 ≤ n) :
    { A : Fin (n + 1) → Fin 7 → Fin 3 // IsValid A } ≃
      Σ r : NormRow,
        { p : Row × Row // IsTopPair r p } ×
        (Fin (n - 3) → Shift r) ×
        { p : Row × Row // IsBotPair r p } where
  toFun := fun ⟨A, hA⟩ =>
    let r : NormRow := normOf (A ⟨2, by omega⟩)
    have hmid_nat : ∀ k : ℕ, (hk : k < n - 3) → normOf (A ⟨k + 2, by omega⟩) = r := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hzero : ∀ j : Fin 6, rowDiff (A ⟨k + 2, by omega⟩) (A ⟨k + 3, by omega⟩) j = 0 := by
          intro j
          have hle := D_le_zero_of_mid hn hA (k + 2) (by omega) (by omega) j
          have hge := D_ge_zero_of_mid hn hA (k + 2) (by omega) (by omega) j
          rw [subblockDiff_eq_rowDiff] at hle hge
          exact le_antisymm hle hge
        exact ((rowDiff_zero_iff_normOf_eq _ _).mp hzero).symm.trans (ih (by omega))
    have hmid : ∀ k : Fin (n - 3), normOf (A ⟨k.val + 2, by omega⟩) = r := fun k => hmid_nat k.val k.isLt
    have htop : IsTopPair r (A ⟨0, by omega⟩, A ⟨1, by omega⟩) := by
      have hA2 : A ⟨2, by omega⟩ = shiftRow r (shiftOf (A ⟨2, by omega⟩)) :=
        (shiftRow_normOf_shiftOf _).symm
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j; exact hA.1 ⟨0, by omega⟩ j
      · intro j
        have := hA.1 ⟨1, by omega⟩ j
        rw [subblockDiff_eq_rowDiff, subblockDiff_eq_rowDiff] at this
        simpa only [Fin.castSucc_mk, Fin.succ_mk, Nat.reduceAdd, hA2, rowDiff_shift_right] using this
      · intro j
        have := hA.2.1 ⟨0, by omega⟩ j
        rw [subblockDiff_eq_rowDiff, subblockDiff_eq_rowDiff] at this
        simpa only [Fin.castSucc_mk, Fin.succ_mk, Nat.reduceAdd, hA2, rowDiff_shift_right] using this
      · intro j
        have := hA.2.2 ⟨0, by omega⟩ j
        rw [subblockDiff_eq_rowDiff, subblockDiff_eq_rowDiff] at this
        simpa only [Fin.castSucc_mk, Fin.succ_mk, Nat.reduceAdd, hA2, rowDiff_shift_right] using this
      · intro j
        have := D_le_zero_of_mid hn hA 1 (by omega) (by omega) j
        rw [subblockDiff_eq_rowDiff] at this
        simpa only [Fin.castSucc_mk, Fin.succ_mk, Nat.reduceAdd, hA2, rowDiff_shift_right] using this
    have hbot : IsBotPair r (A ⟨n - 1, by omega⟩, A ⟨n, by omega⟩) := by
      have hrn2 : normOf (A ⟨n - 2, by omega⟩) = r := by
        have := hmid ⟨n - 4, by omega⟩
        have heq : (⟨n - 4 + 2, by omega⟩ : Fin (n + 1)) = ⟨n - 2, by omega⟩ := by ext; simp; omega
        rw [heq] at this; exact this
      have hAn2 : A ⟨n - 2, by omega⟩ = shiftRow r (hrn2 ▸ shiftOf (A ⟨n - 2, by omega⟩)) :=
        shiftRow_eqRec_shiftOf _ r hrn2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j
        have := hA.1 ⟨n - 2, by omega⟩ j
        rw [subblockDiff_eq_rowDiff, subblockDiff_eq_rowDiff] at this
        have h1 : (⟨n - 2 + 1, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := by ext; simp; omega
        simp only [Fin.castSucc_mk, Fin.succ_mk, h1] at this
        simpa only [hAn2, rowDiff_shift_left] using this
      · intro j
        have := hA.1 ⟨n - 1, by omega⟩ j
        rw [subblockDiff_eq_rowDiff, subblockDiff_eq_rowDiff] at this
        have h1 : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := by ext; simp; omega
        simp only [Fin.castSucc_mk, Fin.succ_mk, h1] at this
        exact this
      · intro j
        have := hA.2.1 ⟨n - 2, by omega⟩ j
        rw [subblockDiff_eq_rowDiff, subblockDiff_eq_rowDiff] at this
        have h1 : (⟨n - 2 + 1, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := by ext; simp; omega
        have h2 : (⟨n - 2 + 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := by ext; simp; omega
        simp only [Fin.castSucc_mk, Fin.succ_mk, h1, h2] at this
        simpa only [hAn2, rowDiff_shift_left] using this
      · intro j
        have := hA.2.2 ⟨n - 2, by omega⟩ j
        rw [subblockDiff_eq_rowDiff, subblockDiff_eq_rowDiff] at this
        have h1 : (⟨n - 2 + 1, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := by ext; simp; omega
        have h2 : (⟨n - 2 + 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := by ext; simp; omega
        simp only [Fin.castSucc_mk, Fin.succ_mk, h1, h2] at this
        simpa only [hAn2, rowDiff_shift_left] using this
      · intro j
        have := D_ge_zero_of_mid hn hA (n - 2) (by omega) (by omega) j
        rw [subblockDiff_eq_rowDiff] at this
        have h1 : (⟨n - 2 + 1, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := by ext; simp; omega
        simp only [Fin.castSucc_mk, Fin.succ_mk, h1] at this
        simpa only [hAn2, rowDiff_shift_left] using this
    ⟨r, ⟨(A ⟨0, by omega⟩, A ⟨1, by omega⟩), htop⟩,
      fun k => (hmid k) ▸ shiftOf (A ⟨k.val + 2, by omega⟩),
      ⟨(A ⟨n - 1, by omega⟩, A ⟨n, by omega⟩), hbot⟩⟩
  invFun := fun ⟨r, ⟨⟨r0, r1⟩, htop⟩, shifts, ⟨⟨rn1, rn⟩, hbot⟩⟩ =>
    let A : Fin (n + 1) → Fin 7 → Fin 3 := fun i =>
      if i.val = 0 then r0
      else if i.val = 1 then r1
      else if h : i.val ≤ n - 2 then shiftRow r (shifts ⟨i.val - 2, by omega⟩)
      else if i.val = n - 1 then rn1
      else rn
    have hD : ∀ (i : Fin n) (j : Fin 6),
        subblockDiff A i j =
          if i.val = 0 then rowDiff r0 r1 j
          else if i.val = 1 then rowDiff r1 r.1 j
          else if i.val ≤ n - 3 then 0
          else if i.val = n - 2 then rowDiff r.1 rn1 j
          else rowDiff rn1 rn j := by
      intro i j
      rw [subblockDiff_eq_rowDiff]
      dsimp only [A]
      by_cases h0 : i.val = 0
      · simp only [Fin.val_castSucc, Fin.val_succ, h0, zero_add, ite_true, ite_false,
          show (1 : ℕ) ≠ 0 by omega]
      · by_cases h1 : i.val = 1
        · have hle : 2 ≤ n - 2 := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, Nat.reduceAdd, hle, ite_false, ite_true,
            show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, dite_true]
          exact rowDiff_shift_right r1 r _ j
        · by_cases hmid : i.val ≤ n - 3
          · have ha : i.val ≤ n - 2 := by omega
            have hb : i.val + 1 ≤ n - 2 := by omega
            have hc : i.val + 1 ≠ 0 := by omega
            have hd : i.val + 1 ≠ 1 := by omega
            simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, hmid, ha, hb, hc, hd, ite_false,
              ite_true, dite_true]
            rw [rowDiff_shift_left, rowDiff_shift_right]
            unfold rowDiff; ring
          · by_cases hn2 : i.val = n - 2
            · have ha : i.val ≤ n - 2 := by omega
              have hb : ¬ (i.val + 1 ≤ n - 2) := by omega
              have hc : i.val + 1 = n - 1 := by omega
              have hd : i.val + 1 ≠ 0 := by omega
              have he : i.val + 1 ≠ 1 := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, hmid, ha, hb, hd, he,
                ite_false, ite_true, dite_true, dite_false, if_pos hn2, if_pos hc]
              exact rowDiff_shift_left r _ rn1 j
            · have hn1 : i.val = n - 1 := by omega
              have ha : ¬ (i.val ≤ n - 2) := by omega
              have hb : ¬ (i.val + 1 ≤ n - 2) := by omega
              have hc : i.val + 1 ≠ n - 1 := by omega
              have hd : i.val + 1 ≠ 0 := by omega
              have he : i.val + 1 ≠ 1 := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, hmid, hn2, ha, hb, hc, hd, he,
                ite_false, dite_false, if_pos hn1]
    ⟨A, by
      rcases htop with ⟨t1, t2, t3, t4, t5⟩
      rcases hbot with ⟨b1, b2, b3, b4, b5⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        rw [hD i j.castSucc, hD i j.succ]
        split_ifs
        · exact t1 j
        · exact t2 j
        · exact le_rfl
        · exact b1 j
        · exact b2 j
      · intro i j
        have hi := i.isLt
        rw [hD ⟨i.val, by omega⟩ j, hD ⟨i.val + 1, by omega⟩ j]
        dsimp only
        split_ifs <;> first | contradiction | omega | exact t3 j | exact t5 j | exact (t5 j).trans (b5 j) | exact le_rfl | exact b5 j | exact b3 j
      · intro i j
        have hi := i.isLt
        rw [hD ⟨i.val, by omega⟩ j.succ, hD ⟨i.val + 1, by omega⟩ j.castSucc]
        dsimp only
        split_ifs <;> first | contradiction | omega | exact t4 j | exact t5 j.succ | exact (t5 j.succ).trans (b5 j.castSucc) | exact le_rfl | exact b5 j.castSucc | exact b4 j⟩
  left_inv := fun ⟨A, hA⟩ => by
    apply Subtype.ext
    funext i
    dsimp only
    by_cases h0 : i.val = 0
    · simp only [if_pos h0]; congr 1; ext; exact h0.symm
    · by_cases h1 : i.val = 1
      · simp only [h0, ite_false, if_pos h1]; congr 1; ext; exact h1.symm
      · by_cases hmid : i.val ≤ n - 2
        · simp only [h0, h1, hmid, ite_false, dite_true]
          have hidx : (⟨i.val - 2 + 2, by omega⟩ : Fin (n + 1)) = i := by ext; simp; omega
          generalize_proofs hp1 hp2 hp3
          have heq : ∀ (r' : NormRow) (h : normOf (A ⟨i.val - 2 + 2, hp2⟩) = r'),
              shiftRow r' (h ▸ shiftOf (A ⟨i.val - 2 + 2, hp2⟩)) =
              shiftRow (normOf (A ⟨i.val - 2 + 2, hp2⟩)) (shiftOf (A ⟨i.val - 2 + 2, hp2⟩)) := by
            intro r' h; subst r'; rfl
          rw [heq _ hp3, shiftRow_normOf_shiftOf, hidx]
        · by_cases hn1 : i.val = n - 1
          · simp only [h0, h1, hmid, ite_false, dite_false, if_pos hn1]; congr 1; ext; exact hn1.symm
          · have hnn : i.val = n := by omega
            simp only [h0, h1, hmid, hn1, ite_false, dite_false]; congr 1; ext; exact hnn.symm
  right_inv := fun ⟨r, ⟨⟨r0, r1⟩, htop⟩, shifts, ⟨⟨rn1, rn⟩, hbot⟩⟩ => by
    have hr : normOf (shiftRow r (shifts ⟨0, by omega⟩)) = r := normOf_shiftRow r _
    have hfst : normOf (if (2 : ℕ) = 0 then r0 else if (2 : ℕ) = 1 then r1
        else if h : (2 : ℕ) ≤ n - 2 then shiftRow r (shifts ⟨2 - 2, by omega⟩)
        else if (2 : ℕ) = n - 1 then rn1 else rn) = r := by
      have h2 : (2 : ℕ) ≤ n - 2 := by omega
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, h2, ite_false, dite_true]
      exact hr
    refine Sigma.ext hfst ?_
    dsimp only
    have hEq : ∀ (r' : NormRow) (hrr : r' = r)
        (p1 : { p : Row × Row // IsTopPair r' p }) (p2 : { p : Row × Row // IsTopPair r p })
        (s1 : Fin (n - 3) → Shift r') (s2 : Fin (n - 3) → Shift r)
        (b1 : { p : Row × Row // IsBotPair r' p }) (b2 : { p : Row × Row // IsBotPair r p }),
        p1.1 = p2.1 →
        (∀ k, (s1 k).1 = (s2 k).1) →
        b1.1 = b2.1 →
        HEq (p1, s1, b1) (p2, s2, b2) := by
      intro r' hrr
      subst hrr
      intro p1 p2 s1 s2 b1 b2 hp hs hb
      exact heq_of_eq (Prod.ext (Subtype.ext hp) (Prod.ext (funext fun k => Subtype.ext (hs k)) (Subtype.ext hb)))
    refine hEq _ hfst _ _ _ _ _ _ ?_ ?_ ?_
    · simp [show n - 2 ≥ 2 by omega]
    · intro k
      have hk2 : k.val + 2 ≤ n - 2 := by omega
      have hk0 : k.val + 2 ≠ 0 := by omega
      have hk1 : k.val + 2 ≠ 1 := by omega
      have hsub : k.val + 2 - 2 = k.val := by omega
      have hfin : (⟨k.val + 2 - 2, by omega⟩ : Fin (n - 3)) = k := by ext; exact hsub
      have hval : ∀ (x : Row) (r' : NormRow) (h' : normOf x = r'),
          ((h' ▸ shiftOf x : Shift r').1).val = rowMinVal x := by
        intro x r' h'; subst h'; rfl
      ext
      rw [hval]
      simp only [hk0, hk1, hk2, ite_false, dite_true]
      rw [hfin]
      have hge : ∀ j : Fin 7, (shifts k).1.val ≤ (shiftRow r (shifts k) j).val := fun j => by
        simp only [shiftRow]; omega
      obtain ⟨j0, hj0⟩ := rowMinVal_eq_some r.1
      rw [r.2] at hj0
      have h1 := rowMinVal_le (shiftRow r (shifts k)) j0
      simp only [shiftRow, hj0, zero_add] at h1
      obtain ⟨j1, hj1⟩ := rowMinVal_eq_some (shiftRow r (shifts k))
      have h2 := hge j1
      omega
    · have hn1_le : ¬ (n - 1 ≤ n - 2) := by omega
      have hn_le : ¬ (n ≤ n - 2) := by omega
      simp [show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, hn1_le,
        show n ≠ 0 by omega, show n ≠ 1 by omega, hn_le, show n ≠ n - 1 by omega]

open Classical in
lemma a_eq_sum_normRow (n : ℕ) (hn : 4 ≤ n) :
    a n = ∑ r : NormRow,
      Fintype.card { p : Row × Row // IsTopPair r p } *
      (3 - rowMaxVal r.1) ^ (n - 3) *
      Fintype.card { p : Row × Row // IsBotPair r p } := by
  unfold a
  rw [Fintype.card_congr (decompEquiv n hn), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_shift r]
  ring

/-! #### Fast 15-pair computation of `TopPair` and `BotPair` counts -/

def validTopDPairs : List ((ℤ × ℤ × ℤ × ℤ) × ℤ) :=
  [ ((0, 0, 0, 0), 0),
    ((-1, 0, 0, 0), 0),
    ((-2, 0, 0, 0), 0),
    ((-1, -1, 0, 0), 0),
    ((-1, -1, 0, 0), -1),
    ((-3, 0, 0, 0), 0),
    ((-2, -1, 0, 0), 0),
    ((-2, -1, 0, 0), -1),
    ((-1, -1, -1, 0), 0),
    ((-1, -1, -1, 0), -1),
    ((-4, 0, 0, 0), 0),
    ((-3, -1, 0, 0), 0),
    ((-2, -2, 0, 0), 0),
    ((-2, -1, -1, 0), 0),
    ((-1, -1, -1, -1), 0) ]

def spanWeight7 (v0 v1 v2 v3 v4 v5 v6 : ℤ) : ℕ :=
  let mn := min v0 (min v1 (min v2 (min v3 (min v4 (min v5 v6)))))
  let mx := max v0 (max v1 (max v2 (max v3 (max v4 (max v5 v6)))))
  if mx - mn ≤ 2 then (3 - (mx - mn)).toNat else 0

lemma card_row_of_diffs (d0 d1 d2 d3 d4 d5 : ℤ) :
    Fintype.card { r : Row //
      ((r 1).val : ℤ) - (r 0).val = d0 ∧
      ((r 2).val : ℤ) - (r 1).val = d1 ∧
      ((r 3).val : ℤ) - (r 2).val = d2 ∧
      ((r 4).val : ℤ) - (r 3).val = d3 ∧
      ((r 5).val : ℤ) - (r 4).val = d4 ∧
      ((r 6).val : ℤ) - (r 5).val = d5 } =
    spanWeight7 0 d0 (d0 + d1) (d0 + d1 + d2) (d0 + d1 + d2 + d3)
      (d0 + d1 + d2 + d3 + d4) (d0 + d1 + d2 + d3 + d4 + d5) := by
  let v1 := d0
  let v2 := d0 + d1
  let v3 := d0 + d1 + d2
  let v4 := d0 + d1 + d2 + d3
  let v5 := d0 + d1 + d2 + d3 + d4
  let v6 := d0 + d1 + d2 + d3 + d4 + d5
  let mn := min 0 (min v1 (min v2 (min v3 (min v4 (min v5 v6)))))
  let mx := max 0 (max v1 (max v2 (max v3 (max v4 (max v5 v6)))))
  have hmn0 : mn ≤ 0 := min_le_left _ _
  have hmn1 : mn ≤ v1 := (min_le_right _ _).trans (min_le_left _ _)
  have hmn2 : mn ≤ v2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmn3 : mn ≤ v3 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hmn4 : mn ≤ v4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hmn5 : mn ≤ v5 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hmn6 : mn ≤ v6 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hmx0 : 0 ≤ mx := le_max_left _ _
  have hmx1 : v1 ≤ mx := (le_max_left _ _).trans (le_max_right _ _)
  have hmx2 : v2 ≤ mx := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hmx3 : v3 ≤ mx := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hmx4 : v4 ≤ mx := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hmx5 : v5 ≤ mx := (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hmx6 : v6 ≤ mx := (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  let e : { r : Row //
      ((r 1).val : ℤ) - (r 0).val = d0 ∧
      ((r 2).val : ℤ) - (r 1).val = d1 ∧
      ((r 3).val : ℤ) - (r 2).val = d2 ∧
      ((r 4).val : ℤ) - (r 3).val = d3 ∧
      ((r 5).val : ℤ) - (r 4).val = d4 ∧
      ((r 6).val : ℤ) - (r 5).val = d5 } ≃
      { s : Fin 3 // -mn ≤ (s.val : ℤ) ∧ (s.val : ℤ) ≤ 2 - mx } :=
    { toFun := fun ⟨r, h0, h1, h2, h3, h4, h5⟩ =>
        ⟨r 0, by
          have := (r 0).isLt; have := (r 1).isLt; have := (r 2).isLt
          have := (r 3).isLt; have := (r 4).isLt; have := (r 5).isLt; have := (r 6).isLt
          have hlo : -((r 0).val : ℤ) ≤ mn := by
            simp only [mn, le_min_iff, v1, v2, v3, v4, v5, v6]; omega
          have hhi : mx ≤ 2 - ((r 0).val : ℤ) := by
            simp only [mx, max_le_iff, v1, v2, v3, v4, v5, v6]; omega
          omega⟩
      invFun := fun ⟨s, hs⟩ =>
        ⟨![s,
           ⟨((s.val : ℤ) + v1).toNat, by omega⟩,
           ⟨((s.val : ℤ) + v2).toNat, by omega⟩,
           ⟨((s.val : ℤ) + v3).toNat, by omega⟩,
           ⟨((s.val : ℤ) + v4).toNat, by omega⟩,
           ⟨((s.val : ℤ) + v5).toNat, by omega⟩,
           ⟨((s.val : ℤ) + v6).toNat, by omega⟩],
         by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [v1, v2, v3, v4, v5, v6]; try omega)⟩
      left_inv := fun ⟨r, h0, h1, h2, h3, h4, h5⟩ => by
        apply Subtype.ext; funext i
        have := (r 0).isLt; have := (r 1).isLt; have := (r 2).isLt
        have := (r 3).isLt; have := (r 4).isLt; have := (r 5).isLt; have := (r 6).isLt
        fin_cases i <;> (ext; simp [v1, v2, v3, v4, v5, v6]; try omega)
      right_inv := fun ⟨s, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  unfold spanWeight7
  change (Finset.univ.filter (fun s : Fin 3 => -mn ≤ (s.val : ℤ) ∧ (s.val : ℤ) ≤ 2 - mx)).card =
    if mx - mn ≤ 2 then (3 - (mx - mn)).toNat else 0
  have hfin3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [hfin3]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp <;> omega

lemma spanWeight7_shift (c v0 v1 v2 v3 v4 v5 v6 : ℤ) :
    spanWeight7 (v0 + c) (v1 + c) (v2 + c) (v3 + c) (v4 + c) (v5 + c) (v6 + c) =
      spanWeight7 v0 v1 v2 v3 v4 v5 v6 := by
  unfold spanWeight7
  dsimp only
  simp only [min_add_add_right, max_add_add_right, add_sub_add_right_eq_sub]

def topCountFast (r0 r1 r2 r3 r4 r5 r6 : ℕ) : ℕ :=
  (validTopDPairs.map fun p =>
    let ((d00, d01, d02, d03), d10) := p
    let w1 := spanWeight7 (r0 : ℤ) (r1 - d10) (r2 - d10) (r3 - d10) (r4 - d10) (r5 - d10) (r6 - d10)
    let w0 := spanWeight7 (r0 : ℤ)
      (r1 - d10 - d00)
      (r2 - d10 - d00 - d01)
      (r3 - d10 - d00 - d01 - d02)
      (r4 - d10 - d00 - d01 - d02 - d03)
      (r5 - d10 - d00 - d01 - d02 - d03)
      (r6 - d10 - d00 - d01 - d02 - d03)
    w1 * w0).sum

lemma topPair_D_mem (r : NormRow) (p : Row × Row) (hp : IsTopPair r p) :
    ((rowDiff p.1 p.2 0, rowDiff p.1 p.2 1, rowDiff p.1 p.2 2, rowDiff p.1 p.2 3),
      rowDiff p.2 r.1 0) ∈ validTopDPairs ∧
    rowDiff p.1 p.2 4 = 0 ∧ rowDiff p.1 p.2 5 = 0 ∧
    rowDiff p.2 r.1 1 = 0 ∧ rowDiff p.2 r.1 2 = 0 ∧ rowDiff p.2 r.1 3 = 0 ∧
    rowDiff p.2 r.1 4 = 0 ∧ rowDiff p.2 r.1 5 = 0 := by
  rcases hp with ⟨h0, h1, hv, ha, hle0⟩
  have a01 : rowDiff p.1 p.2 0 ≤ rowDiff p.1 p.2 1 := h0 0
  have a12 : rowDiff p.1 p.2 1 ≤ rowDiff p.1 p.2 2 := h0 1
  have a23 : rowDiff p.1 p.2 2 ≤ rowDiff p.1 p.2 3 := h0 2
  have a34 : rowDiff p.1 p.2 3 ≤ rowDiff p.1 p.2 4 := h0 3
  have a45 : rowDiff p.1 p.2 4 ≤ rowDiff p.1 p.2 5 := h0 4
  have b01 : rowDiff p.2 r.1 0 ≤ rowDiff p.2 r.1 1 := h1 0
  have b12 : rowDiff p.2 r.1 1 ≤ rowDiff p.2 r.1 2 := h1 1
  have b23 : rowDiff p.2 r.1 2 ≤ rowDiff p.2 r.1 3 := h1 2
  have b34 : rowDiff p.2 r.1 3 ≤ rowDiff p.2 r.1 4 := h1 3
  have b45 : rowDiff p.2 r.1 4 ≤ rowDiff p.2 r.1 5 := h1 4
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2; have v3 := hv 3; have v4 := hv 4; have v5 := hv 5
  have n0 : rowDiff p.1 p.2 1 ≤ rowDiff p.2 r.1 0 := ha 0
  have n1 : rowDiff p.1 p.2 2 ≤ rowDiff p.2 r.1 1 := ha 1
  have n2 : rowDiff p.1 p.2 3 ≤ rowDiff p.2 r.1 2 := ha 2
  have n3 : rowDiff p.1 p.2 4 ≤ rowDiff p.2 r.1 3 := ha 3
  have n4 : rowDiff p.1 p.2 5 ≤ rowDiff p.2 r.1 4 := ha 4
  have z0 := hle0 0; have z1 := hle0 1; have z2 := hle0 2; have z3 := hle0 3; have z4 := hle0 4; have z5 := hle0 5
  have hsum : rowDiff p.1 p.2 0 + rowDiff p.1 p.2 1 + rowDiff p.1 p.2 2 + rowDiff p.1 p.2 3 +
      rowDiff p.1 p.2 4 + rowDiff p.1 p.2 5 +
      rowDiff p.2 r.1 0 + rowDiff p.2 r.1 1 + rowDiff p.2 r.1 2 +
      rowDiff p.2 r.1 3 + rowDiff p.2 r.1 4 + rowDiff p.2 r.1 5 ≥ -4 := by
    have hr0 : ∀ x y : Row, rowDiff x y 0 = ((x 0).val : ℤ) + (y 1).val - (x 1).val - (y 0).val := fun _ _ => rfl
    have hr1 : ∀ x y : Row, rowDiff x y 1 = ((x 1).val : ℤ) + (y 2).val - (x 2).val - (y 1).val := fun _ _ => rfl
    have hr2 : ∀ x y : Row, rowDiff x y 2 = ((x 2).val : ℤ) + (y 3).val - (x 3).val - (y 2).val := fun _ _ => rfl
    have hr3 : ∀ x y : Row, rowDiff x y 3 = ((x 3).val : ℤ) + (y 4).val - (x 4).val - (y 3).val := fun _ _ => rfl
    have hr4 : ∀ x y : Row, rowDiff x y 4 = ((x 4).val : ℤ) + (y 5).val - (x 5).val - (y 4).val := fun _ _ => rfl
    have hr5 : ∀ x y : Row, rowDiff x y 5 = ((x 5).val : ℤ) + (y 6).val - (x 6).val - (y 5).val := fun _ _ => rfl
    have htel : rowDiff p.1 p.2 0 + rowDiff p.1 p.2 1 + rowDiff p.1 p.2 2 + rowDiff p.1 p.2 3 +
        rowDiff p.1 p.2 4 + rowDiff p.1 p.2 5 +
        rowDiff p.2 r.1 0 + rowDiff p.2 r.1 1 + rowDiff p.2 r.1 2 +
        rowDiff p.2 r.1 3 + rowDiff p.2 r.1 4 + rowDiff p.2 r.1 5 =
        ((p.1 0).val : ℤ) + ((r.1 6).val : ℤ) - ((p.1 6).val : ℤ) - ((r.1 0).val : ℤ) := by
      rw [hr0, hr1, hr2, hr3, hr4, hr5, hr0, hr1, hr2, hr3, hr4, hr5]; ring
    rw [htel]
    have := (p.1 0).isLt; have := (p.1 6).isLt; have := (r.1 0).isLt; have := (r.1 6).isLt
    omega
  have hx4 : rowDiff p.1 p.2 4 = 0 := by omega
  have hx5 : rowDiff p.1 p.2 5 = 0 := by omega
  have hz1 : rowDiff p.2 r.1 1 = 0 := by omega
  have hz2 : rowDiff p.2 r.1 2 = 0 := by omega
  have hz3 : rowDiff p.2 r.1 3 = 0 := by omega
  have hz4 : rowDiff p.2 r.1 4 = 0 := by omega
  have hz5 : rowDiff p.2 r.1 5 = 0 := by omega
  refine ⟨?_, hx4, hx5, hz1, hz2, hz3, hz4, hz5⟩
  have hcond : rowDiff p.1 p.2 0 ≤ rowDiff p.1 p.2 1 ∧
      rowDiff p.1 p.2 1 ≤ rowDiff p.1 p.2 2 ∧
      rowDiff p.1 p.2 2 ≤ rowDiff p.1 p.2 3 ∧
      rowDiff p.1 p.2 3 ≤ 0 ∧
      rowDiff p.2 r.1 0 ≤ 0 ∧
      rowDiff p.1 p.2 1 ≤ rowDiff p.2 r.1 0 ∧
      rowDiff p.1 p.2 0 + rowDiff p.1 p.2 1 + rowDiff p.1 p.2 2 +
        rowDiff p.1 p.2 3 + rowDiff p.2 r.1 0 ≥ -4 := by omega
  generalize rowDiff p.1 p.2 0 = x0 at hcond ⊢
  generalize rowDiff p.1 p.2 1 = x1 at hcond ⊢
  generalize rowDiff p.1 p.2 2 = x2 at hcond ⊢
  generalize rowDiff p.1 p.2 3 = x3 at hcond ⊢
  generalize rowDiff p.2 r.1 0 = y0 at hcond ⊢
  have hy0_lo : -1 ≤ y0 := by omega
  have hy0_hi : y0 ≤ 0 := by omega
  have hx3_lo : -1 ≤ x3 := by omega
  have hx3_hi : x3 ≤ 0 := by omega
  have hx2_lo : -1 ≤ x2 := by omega
  have hx2_hi : x2 ≤ 0 := by omega
  have hx1_lo : -2 ≤ x1 := by omega
  have hx1_hi : x1 ≤ 0 := by omega
  have hx0_lo : -4 ≤ x0 := by omega
  have hx0_hi : x0 ≤ 0 := by omega
  interval_cases y0 <;> interval_cases x3 <;> interval_cases x2 <;> interval_cases x1 <;>
    interval_cases x0 <;> first | omega | decide

lemma mem_validTopDPairs_valid :
    ∀ q ∈ validTopDPairs,
      q.1.1 ≤ q.1.2.1 ∧ q.1.2.1 ≤ q.1.2.2.1 ∧ q.1.2.2.1 ≤ q.1.2.2.2 ∧ q.1.2.2.2 ≤ 0 ∧
      q.2 ≤ 0 ∧ q.1.1 ≤ q.2 ∧ q.1.2.1 ≤ q.2 := by decide

lemma validTopDPairs_nodup : validTopDPairs.Nodup := by decide

set_option maxRecDepth 8000 in
open Classical in
lemma card_topPair_eq (r : NormRow) :
    Fintype.card { p : Row × Row // IsTopPair r p } =
      topCountFast (r.1 0).val (r.1 1).val (r.1 2).val (r.1 3).val
        (r.1 4).val (r.1 5).val (r.1 6).val := by
  unfold topCountFast
  rw [list_sum_map_eq_finset _ validTopDPairs_nodup]
  rw [Fintype.card_subtype]
  rw [Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun p : Row × Row => IsTopPair r p))
      (t := validTopDPairs.toFinset)
      (g := fun p : Row × Row =>
        ((rowDiff p.1 p.2 0, rowDiff p.1 p.2 1, rowDiff p.1 p.2 2, rowDiff p.1 p.2 3),
         rowDiff p.2 r.1 0))]
  · apply Finset.sum_congr rfl
    intro q hq
    rcases q with ⟨⟨d00, d01, d02, d03⟩, d10⟩
    have hq_valid := mem_validTopDPairs_valid ((d00, d01, d02, d03), d10) (List.mem_toFinset.mp hq)
    dsimp only at hq_valid
    have hfilt : (Finset.univ.filter (fun p : Row × Row => IsTopPair r p)).filter
        (fun p => ((rowDiff p.1 p.2 0, rowDiff p.1 p.2 1, rowDiff p.1 p.2 2, rowDiff p.1 p.2 3),
          rowDiff p.2 r.1 0) = ((d00, d01, d02, d03), d10)) =
        Finset.univ.filter (fun p : Row × Row =>
          (rowDiff p.2 r.1 0 = d10 ∧ rowDiff p.2 r.1 1 = 0 ∧ rowDiff p.2 r.1 2 = 0 ∧
           rowDiff p.2 r.1 3 = 0 ∧ rowDiff p.2 r.1 4 = 0 ∧ rowDiff p.2 r.1 5 = 0) ∧
          (rowDiff p.1 p.2 0 = d00 ∧ rowDiff p.1 p.2 1 = d01 ∧ rowDiff p.1 p.2 2 = d02 ∧
           rowDiff p.1 p.2 3 = d03 ∧ rowDiff p.1 p.2 4 = 0 ∧ rowDiff p.1 p.2 5 = 0)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨htop, ⟨e0, e1, e2, e3⟩, ey⟩
        have hm := topPair_D_mem r p htop
        exact ⟨⟨ey, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩,
          ⟨e0, e1, e2, e3, hm.2.1, hm.2.2.1⟩⟩
      · rintro ⟨⟨ey0, ey1, ey2, ey3, ey4, ey5⟩, ⟨e0, e1, e2, e3, e4, e5⟩⟩
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨e0, e1, e2, e3⟩, ey0⟩
        · intro j; fin_cases j
          · change rowDiff p.1 p.2 0 ≤ rowDiff p.1 p.2 1; omega
          · change rowDiff p.1 p.2 1 ≤ rowDiff p.1 p.2 2; omega
          · change rowDiff p.1 p.2 2 ≤ rowDiff p.1 p.2 3; omega
          · change rowDiff p.1 p.2 3 ≤ rowDiff p.1 p.2 4; omega
          · change rowDiff p.1 p.2 4 ≤ rowDiff p.1 p.2 5; omega
        · intro j; fin_cases j
          · change rowDiff p.2 r.1 0 ≤ rowDiff p.2 r.1 1; omega
          · change rowDiff p.2 r.1 1 ≤ rowDiff p.2 r.1 2; omega
          · change rowDiff p.2 r.1 2 ≤ rowDiff p.2 r.1 3; omega
          · change rowDiff p.2 r.1 3 ≤ rowDiff p.2 r.1 4; omega
          · change rowDiff p.2 r.1 4 ≤ rowDiff p.2 r.1 5; omega
        · intro j; fin_cases j
          · change rowDiff p.1 p.2 0 ≤ rowDiff p.2 r.1 0; omega
          · change rowDiff p.1 p.2 1 ≤ rowDiff p.2 r.1 1; omega
          · change rowDiff p.1 p.2 2 ≤ rowDiff p.2 r.1 2; omega
          · change rowDiff p.1 p.2 3 ≤ rowDiff p.2 r.1 3; omega
          · change rowDiff p.1 p.2 4 ≤ rowDiff p.2 r.1 4; omega
          · change rowDiff p.1 p.2 5 ≤ rowDiff p.2 r.1 5; omega
        · intro j; fin_cases j
          · change rowDiff p.1 p.2 1 ≤ rowDiff p.2 r.1 0; omega
          · change rowDiff p.1 p.2 2 ≤ rowDiff p.2 r.1 1; omega
          · change rowDiff p.1 p.2 3 ≤ rowDiff p.2 r.1 2; omega
          · change rowDiff p.1 p.2 4 ≤ rowDiff p.2 r.1 3; omega
          · change rowDiff p.1 p.2 5 ≤ rowDiff p.2 r.1 4; omega
        · intro j; fin_cases j
          · change rowDiff p.2 r.1 0 ≤ 0; omega
          · change rowDiff p.2 r.1 1 ≤ 0; omega
          · change rowDiff p.2 r.1 2 ≤ 0; omega
          · change rowDiff p.2 r.1 3 ≤ 0; omega
          · change rowDiff p.2 r.1 4 ≤ 0; omega
          · change rowDiff p.2 r.1 5 ≤ 0; omega
    rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one]
    have heq_card : (Finset.univ.filter (fun p : Row × Row =>
        (rowDiff p.2 r.1 0 = d10 ∧ rowDiff p.2 r.1 1 = 0 ∧ rowDiff p.2 r.1 2 = 0 ∧
         rowDiff p.2 r.1 3 = 0 ∧ rowDiff p.2 r.1 4 = 0 ∧ rowDiff p.2 r.1 5 = 0) ∧
        (rowDiff p.1 p.2 0 = d00 ∧ rowDiff p.1 p.2 1 = d01 ∧ rowDiff p.1 p.2 2 = d02 ∧
         rowDiff p.1 p.2 3 = d03 ∧ rowDiff p.1 p.2 4 = 0 ∧ rowDiff p.1 p.2 5 = 0))).card =
      Fintype.card { r1 : Row //
        ((r1 1).val : ℤ) - (r1 0).val = ((r.1 1).val : ℤ) - (r.1 0).val - d10 ∧
        ((r1 2).val : ℤ) - (r1 1).val = ((r.1 2).val : ℤ) - (r.1 1).val ∧
        ((r1 3).val : ℤ) - (r1 2).val = ((r.1 3).val : ℤ) - (r.1 2).val ∧
        ((r1 4).val : ℤ) - (r1 3).val = ((r.1 4).val : ℤ) - (r.1 3).val ∧
        ((r1 5).val : ℤ) - (r1 4).val = ((r.1 5).val : ℤ) - (r.1 4).val ∧
        ((r1 6).val : ℤ) - (r1 5).val = ((r.1 6).val : ℤ) - (r.1 5).val } *
      Fintype.card { r0 : Row //
        ((r0 1).val : ℤ) - (r0 0).val = ((r.1 1).val : ℤ) - (r.1 0).val - d10 - d00 ∧
        ((r0 2).val : ℤ) - (r0 1).val = ((r.1 2).val : ℤ) - (r.1 1).val - d01 ∧
        ((r0 3).val : ℤ) - (r0 2).val = ((r.1 3).val : ℤ) - (r.1 2).val - d02 ∧
        ((r0 4).val : ℤ) - (r0 3).val = ((r.1 4).val : ℤ) - (r.1 3).val - d03 ∧
        ((r0 5).val : ℤ) - (r0 4).val = ((r.1 5).val : ℤ) - (r.1 4).val ∧
        ((r0 6).val : ℤ) - (r0 5).val = ((r.1 6).val : ℤ) - (r.1 5).val } := by
      rw [← Fintype.card_prod, ← Fintype.card_subtype]
      apply Fintype.card_congr
      have hr0 : ∀ x y : Row, rowDiff x y 0 = ((x 0).val : ℤ) + (y 1).val - (x 1).val - (y 0).val := fun _ _ => rfl
      have hr1 : ∀ x y : Row, rowDiff x y 1 = ((x 1).val : ℤ) + (y 2).val - (x 2).val - (y 1).val := fun _ _ => rfl
      have hr2 : ∀ x y : Row, rowDiff x y 2 = ((x 2).val : ℤ) + (y 3).val - (x 3).val - (y 2).val := fun _ _ => rfl
      have hr3 : ∀ x y : Row, rowDiff x y 3 = ((x 3).val : ℤ) + (y 4).val - (x 4).val - (y 3).val := fun _ _ => rfl
      have hr4 : ∀ x y : Row, rowDiff x y 4 = ((x 4).val : ℤ) + (y 5).val - (x 5).val - (y 4).val := fun _ _ => rfl
      have hr5 : ∀ x y : Row, rowDiff x y 5 = ((x 5).val : ℤ) + (y 6).val - (x 6).val - (y 5).val := fun _ _ => rfl
      refine
        { toFun := fun ⟨⟨r0, r1⟩, ⟨h1, h0⟩⟩ =>
            ⟨⟨r1, by dsimp only at h1; rw [hr0, hr1, hr2, hr3, hr4, hr5] at h1; omega⟩,
             ⟨r0, by dsimp only at h1 h0; rw [hr0, hr1, hr2, hr3, hr4, hr5] at h1 h0; omega⟩⟩
          invFun := fun ⟨⟨r1, h1⟩, ⟨r0, h0⟩⟩ =>
            ⟨(r0, r1), ⟨by dsimp only; rw [hr0, hr1, hr2, hr3, hr4, hr5]; omega,
                        by dsimp only; rw [hr0, hr1, hr2, hr3, hr4, hr5]; omega⟩⟩
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [heq_card, card_row_of_diffs, card_row_of_diffs]
    have hs1 : spanWeight7 0
        (((r.1 1).val : ℤ) - (r.1 0).val - d10)
        (((r.1 1).val : ℤ) - (r.1 0).val - d10 + (((r.1 2).val : ℤ) - (r.1 1).val))
        (((r.1 1).val : ℤ) - (r.1 0).val - d10 + (((r.1 2).val : ℤ) - (r.1 1).val) +
          (((r.1 3).val : ℤ) - (r.1 2).val))
        (((r.1 1).val : ℤ) - (r.1 0).val - d10 + (((r.1 2).val : ℤ) - (r.1 1).val) +
          (((r.1 3).val : ℤ) - (r.1 2).val) + (((r.1 4).val : ℤ) - (r.1 3).val))
        (((r.1 1).val : ℤ) - (r.1 0).val - d10 + (((r.1 2).val : ℤ) - (r.1 1).val) +
          (((r.1 3).val : ℤ) - (r.1 2).val) + (((r.1 4).val : ℤ) - (r.1 3).val) +
          (((r.1 5).val : ℤ) - (r.1 4).val))
        (((r.1 1).val : ℤ) - (r.1 0).val - d10 + (((r.1 2).val : ℤ) - (r.1 1).val) +
          (((r.1 3).val : ℤ) - (r.1 2).val) + (((r.1 4).val : ℤ) - (r.1 3).val) +
          (((r.1 5).val : ℤ) - (r.1 4).val) + (((r.1 6).val : ℤ) - (r.1 5).val)) =
      spanWeight7 ((r.1 0).val : ℤ) ((r.1 1).val - d10) ((r.1 2).val - d10)
        ((r.1 3).val - d10) ((r.1 4).val - d10) ((r.1 5).val - d10) ((r.1 6).val - d10) := by
      rw [← spanWeight7_shift ((r.1 0).val : ℤ) 0]
      rw [show (0 : ℤ) + (r.1 0).val = (r.1 0).val by ring,
          show ((r.1 1).val : ℤ) - (r.1 0).val - d10 + (r.1 0).val = (r.1 1).val - d10 by ring,
          show ((r.1 1).val : ℤ) - (r.1 0).val - d10 + (((r.1 2).val : ℤ) - (r.1 1).val) + (r.1 0).val = (r.1 2).val - d10 by ring,
          show ((r.1 1).val : ℤ) - (r.1 0).val - d10 + (((r.1 2).val : ℤ) - (r.1 1).val) + (((r.1 3).val : ℤ) - (r.1 2).val) + (r.1 0).val = (r.1 3).val - d10 by ring,
          show ((r.1 1).val : ℤ) - (r.1 0).val - d10 + (((r.1 2).val : ℤ) - (r.1 1).val) + (((r.1 3).val : ℤ) - (r.1 2).val) + (((r.1 4).val : ℤ) - (r.1 3).val) + (r.1 0).val = (r.1 4).val - d10 by ring,
          show ((r.1 1).val : ℤ) - (r.1 0).val - d10 + (((r.1 2).val : ℤ) - (r.1 1).val) + (((r.1 3).val : ℤ) - (r.1 2).val) + (((r.1 4).val : ℤ) - (r.1 3).val) + (((r.1 5).val : ℤ) - (r.1 4).val) + (r.1 0).val = (r.1 5).val - d10 by ring,
          show ((r.1 1).val : ℤ) - (r.1 0).val - d10 + (((r.1 2).val : ℤ) - (r.1 1).val) + (((r.1 3).val : ℤ) - (r.1 2).val) + (((r.1 4).val : ℤ) - (r.1 3).val) + (((r.1 5).val : ℤ) - (r.1 4).val) + (((r.1 6).val : ℤ) - (r.1 5).val) + (r.1 0).val = (r.1 6).val - d10 by ring]
    have hs0 : spanWeight7 0
        (((r.1 1).val : ℤ) - (r.1 0).val - d10 - d00)
        (((r.1 1).val : ℤ) - (r.1 0).val - d10 - d00 + (((r.1 2).val : ℤ) - (r.1 1).val - d01))
        (((r.1 1).val : ℤ) - (r.1 0).val - d10 - d00 + (((r.1 2).val : ℤ) - (r.1 1).val - d01) +
          (((r.1 3).val : ℤ) - (r.1 2).val - d02))
        (((r.1 1).val : ℤ) - (r.1 0).val - d10 - d00 + (((r.1 2).val : ℤ) - (r.1 1).val - d01) +
          (((r.1 3).val : ℤ) - (r.1 2).val - d02) + (((r.1 4).val : ℤ) - (r.1 3).val - d03))
        (((r.1 1).val : ℤ) - (r.1 0).val - d10 - d00 + (((r.1 2).val : ℤ) - (r.1 1).val - d01) +
          (((r.1 3).val : ℤ) - (r.1 2).val - d02) + (((r.1 4).val : ℤ) - (r.1 3).val - d03) +
          (((r.1 5).val : ℤ) - (r.1 4).val))
        (((r.1 1).val : ℤ) - (r.1 0).val - d10 - d00 + (((r.1 2).val : ℤ) - (r.1 1).val - d01) +
          (((r.1 3).val : ℤ) - (r.1 2).val - d02) + (((r.1 4).val : ℤ) - (r.1 3).val - d03) +
          (((r.1 5).val : ℤ) - (r.1 4).val) + (((r.1 6).val : ℤ) - (r.1 5).val)) =
      spanWeight7 ((r.1 0).val : ℤ)
        ((r.1 1).val - d10 - d00)
        ((r.1 2).val - d10 - d00 - d01)
        ((r.1 3).val - d10 - d00 - d01 - d02)
        ((r.1 4).val - d10 - d00 - d01 - d02 - d03)
        ((r.1 5).val - d10 - d00 - d01 - d02 - d03)
        ((r.1 6).val - d10 - d00 - d01 - d02 - d03) := by
      rw [← spanWeight7_shift ((r.1 0).val : ℤ) 0]
      rw [show (0 : ℤ) + (r.1 0).val = (r.1 0).val by ring,
          show ((r.1 1).val : ℤ) - (r.1 0).val - d10 - d00 + (r.1 0).val = (r.1 1).val - d10 - d00 by ring,
          show ((r.1 1).val : ℤ) - (r.1 0).val - d10 - d00 + (((r.1 2).val : ℤ) - (r.1 1).val - d01) + (r.1 0).val = (r.1 2).val - d10 - d00 - d01 by ring,
          show ((r.1 1).val : ℤ) - (r.1 0).val - d10 - d00 + (((r.1 2).val : ℤ) - (r.1 1).val - d01) + (((r.1 3).val : ℤ) - (r.1 2).val - d02) + (r.1 0).val = (r.1 3).val - d10 - d00 - d01 - d02 by ring,
          show ((r.1 1).val : ℤ) - (r.1 0).val - d10 - d00 + (((r.1 2).val : ℤ) - (r.1 1).val - d01) + (((r.1 3).val : ℤ) - (r.1 2).val - d02) + (((r.1 4).val : ℤ) - (r.1 3).val - d03) + (r.1 0).val = (r.1 4).val - d10 - d00 - d01 - d02 - d03 by ring,
          show ((r.1 1).val : ℤ) - (r.1 0).val - d10 - d00 + (((r.1 2).val : ℤ) - (r.1 1).val - d01) + (((r.1 3).val : ℤ) - (r.1 2).val - d02) + (((r.1 4).val : ℤ) - (r.1 3).val - d03) + (((r.1 5).val : ℤ) - (r.1 4).val) + (r.1 0).val = (r.1 5).val - d10 - d00 - d01 - d02 - d03 by ring,
          show ((r.1 1).val : ℤ) - (r.1 0).val - d10 - d00 + (((r.1 2).val : ℤ) - (r.1 1).val - d01) + (((r.1 3).val : ℤ) - (r.1 2).val - d02) + (((r.1 4).val : ℤ) - (r.1 3).val - d03) + (((r.1 5).val : ℤ) - (r.1 4).val) + (((r.1 6).val : ℤ) - (r.1 5).val) + (r.1 0).val = (r.1 6).val - d10 - d00 - d01 - d02 - d03 by ring]
    rw [hs1, hs0]
  · intro p hp
    rw [List.mem_toFinset]
    rw [Finset.mem_filter] at hp
    exact (topPair_D_mem r p hp.2).1

/-- Mirror symmetry: `BotPair r ≃ TopPair (revNormRow r)`. -/
def revRow (r : Row) : Row := fun j => ⟨2 - (r ⟨6 - j.val, by omega⟩).val, by omega⟩

lemma revRow_rowDiff (r1 r2 : Row) (j : Fin 6) :
    rowDiff (revRow r2) (revRow r1) j = -rowDiff r1 r2 ⟨5 - j.val, by omega⟩ := by
  unfold rowDiff revRow
  have h1 : (r1 ⟨6 - j.val, by omega⟩).val < 3 := (r1 _).isLt
  have h2 : (r1 ⟨6 - (j.val + 1), by omega⟩).val < 3 := (r1 _).isLt
  have h3 : (r2 ⟨6 - j.val, by omega⟩).val < 3 := (r2 _).isLt
  have h4 : (r2 ⟨6 - (j.val + 1), by omega⟩).val < 3 := (r2 _).isLt
  have heq1 : (⟨6 - j.val, by omega⟩ : Fin 7) = (⟨5 - j.val, by omega⟩ : Fin 6).succ := by
    ext; dsimp; omega
  have heq2 : (⟨6 - (j.val + 1), by omega⟩ : Fin 7) = (⟨5 - j.val, by omega⟩ : Fin 6).castSucc := by
    ext; dsimp; omega
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.castSucc_mk, Fin.succ_mk] at heq1 heq2 ⊢
  rw [heq1, heq2]
  omega

def revNormRow (r : NormRow) : NormRow := normOf (revRow r.1)

open Classical in
lemma card_botPair_eq (r : NormRow) :
    Fintype.card { p : Row × Row // IsBotPair r p } =
      topCountFast (2 - (r.1 6).val) (2 - (r.1 5).val) (2 - (r.1 4).val)
        (2 - (r.1 3).val) (2 - (r.1 2).val) (2 - (r.1 1).val) (2 - (r.1 0).val) := by
  have heq : Fintype.card { p : Row × Row // IsBotPair r p } =
      Fintype.card { p : Row × Row // IsTopPair (revNormRow r) p } := by
    apply Fintype.card_congr
    have hrr : ∀ x : Row, revRow (revRow x) = x := by
      intro x; funext j; ext; simp only [revRow]
      have hidx : (⟨6 - (6 - j.val), by omega⟩ : Fin 7) = j := by ext; simp; omega
      rw [hidx]; have := (x j).isLt; omega
    have hshift : revRow r.1 = shiftRow (revNormRow r) (shiftOf (revRow r.1)) :=
      (shiftRow_normOf_shiftOf _).symm
    refine
      { toFun := fun ⟨⟨p1, p2⟩, hbot⟩ =>
          ⟨(revRow p2, revRow p1), by
            rcases hbot with ⟨b1, b2, b3, b4, b5⟩
            have hD1 : ∀ j : Fin 6, rowDiff (revRow p2) (revRow p1) j = -rowDiff p1 p2 ⟨5 - j.val, by omega⟩ :=
              fun j => revRow_rowDiff p1 p2 j
            have hD2 : ∀ j : Fin 6, rowDiff (revRow p1) (revNormRow r).1 j = -rowDiff r.1 p1 ⟨5 - j.val, by omega⟩ := by
              intro j
              rw [← rowDiff_shift_right _ (revNormRow r) (shiftOf (revRow r.1)), ← hshift]
              exact revRow_rowDiff r.1 p1 j
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro j; rw [hD1, hD1]; have := b2 ⟨4 - j.val, by omega⟩
              have e1 : (⟨5 - (j.val + 1), by omega⟩ : Fin 6) = (⟨4 - j.val, by omega⟩ : Fin 5).castSucc := by ext; dsimp; omega
              have e2 : (⟨5 - j.val, by omega⟩ : Fin 6) = (⟨4 - j.val, by omega⟩ : Fin 5).succ := by ext; dsimp; omega
              simp only [Fin.val_castSucc, Fin.val_succ, Fin.castSucc_mk, Fin.succ_mk] at e1 e2 this ⊢; rw [e1, e2]; linarith
            · intro j; rw [hD2, hD2]; have := b1 ⟨4 - j.val, by omega⟩
              have e1 : (⟨5 - (j.val + 1), by omega⟩ : Fin 6) = (⟨4 - j.val, by omega⟩ : Fin 5).castSucc := by ext; dsimp; omega
              have e2 : (⟨5 - j.val, by omega⟩ : Fin 6) = (⟨4 - j.val, by omega⟩ : Fin 5).succ := by ext; dsimp; omega
              simp only [Fin.val_castSucc, Fin.val_succ, Fin.castSucc_mk, Fin.succ_mk] at e1 e2 this ⊢; rw [e1, e2]; linarith
            · intro j; rw [hD1, hD2]; have := b3 ⟨5 - j.val, by omega⟩; linarith
            · intro j; rw [hD1, hD2]; have := b4 ⟨4 - j.val, by omega⟩
              have e1 : (⟨5 - (j.val + 1), by omega⟩ : Fin 6) = (⟨4 - j.val, by omega⟩ : Fin 5).castSucc := by ext; dsimp; omega
              have e2 : (⟨5 - j.val, by omega⟩ : Fin 6) = (⟨4 - j.val, by omega⟩ : Fin 5).succ := by ext; dsimp; omega
              simp only [Fin.val_castSucc, Fin.val_succ, Fin.castSucc_mk, Fin.succ_mk] at e1 e2 this ⊢; rw [e1, e2]; linarith
            · intro j; rw [hD2]; have := b5 ⟨5 - j.val, by omega⟩; linarith⟩
        invFun := fun ⟨⟨q1, q2⟩, htop⟩ =>
          ⟨(revRow q2, revRow q1), by
            rcases htop with ⟨t1, t2, t3, t4, t5⟩
            have hD1 : ∀ j : Fin 6, rowDiff r.1 (revRow q2) j = -rowDiff q2 (revNormRow r).1 ⟨5 - j.val, by omega⟩ := by
              intro j
              rw [← rowDiff_shift_right _ (revNormRow r) (shiftOf (revRow r.1)), ← hshift]
              have := revRow_rowDiff r.1 (revRow q2) ⟨5 - j.val, by omega⟩
              rw [hrr] at this
              have e : (⟨5 - (5 - j.val), by omega⟩ : Fin 6) = j := by ext; simp; omega
              rw [e] at this; linarith
            have hD2 : ∀ j : Fin 6, rowDiff (revRow q2) (revRow q1) j = -rowDiff q1 q2 ⟨5 - j.val, by omega⟩ :=
              fun j => revRow_rowDiff q1 q2 j
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro j; rw [hD1, hD1]; have := t2 ⟨4 - j.val, by omega⟩
              have e1 : (⟨5 - (j.val + 1), by omega⟩ : Fin 6) = (⟨4 - j.val, by omega⟩ : Fin 5).castSucc := by ext; dsimp; omega
              have e2 : (⟨5 - j.val, by omega⟩ : Fin 6) = (⟨4 - j.val, by omega⟩ : Fin 5).succ := by ext; dsimp; omega
              simp only [Fin.val_castSucc, Fin.val_succ, Fin.castSucc_mk, Fin.succ_mk] at e1 e2 this ⊢; rw [e1, e2]; linarith
            · intro j; rw [hD2, hD2]; have := t1 ⟨4 - j.val, by omega⟩
              have e1 : (⟨5 - (j.val + 1), by omega⟩ : Fin 6) = (⟨4 - j.val, by omega⟩ : Fin 5).castSucc := by ext; dsimp; omega
              have e2 : (⟨5 - j.val, by omega⟩ : Fin 6) = (⟨4 - j.val, by omega⟩ : Fin 5).succ := by ext; dsimp; omega
              simp only [Fin.val_castSucc, Fin.val_succ, Fin.castSucc_mk, Fin.succ_mk] at e1 e2 this ⊢; rw [e1, e2]; linarith
            · intro j; rw [hD1, hD2]; have := t3 ⟨5 - j.val, by omega⟩; linarith
            · intro j; rw [hD1, hD2]; have := t4 ⟨4 - j.val, by omega⟩
              have e1 : (⟨5 - (j.val + 1), by omega⟩ : Fin 6) = (⟨4 - j.val, by omega⟩ : Fin 5).castSucc := by ext; dsimp; omega
              have e2 : (⟨5 - j.val, by omega⟩ : Fin 6) = (⟨4 - j.val, by omega⟩ : Fin 5).succ := by ext; dsimp; omega
              simp only [Fin.val_castSucc, Fin.val_succ, Fin.castSucc_mk, Fin.succ_mk] at e1 e2 this ⊢; rw [e1, e2]; linarith
            · intro j; rw [hD1]; have := t5 ⟨5 - j.val, by omega⟩; linarith⟩
        left_inv := fun ⟨⟨p1, p2⟩, _⟩ => by ext <;> simp [hrr]
        right_inv := fun ⟨⟨q1, q2⟩, _⟩ => by ext <;> simp [hrr] }
  rw [heq, card_topPair_eq]
  have hshift_eq : ∀ (c : ℕ) (a0 a1 a2 a3 a4 a5 a6 : ℕ),
      topCountFast (a0 + c) (a1 + c) (a2 + c) (a3 + c) (a4 + c) (a5 + c) (a6 + c) =
        topCountFast a0 a1 a2 a3 a4 a5 a6 := by
    intro c a0 a1 a2 a3 a4 a5 a6
    unfold topCountFast
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨⟨d00, d01, d02, d03⟩, d10⟩ _
    dsimp only
    push_cast
    have h1 : spanWeight7 ((a0 : ℤ) + c) ((a1 : ℤ) + c - d10) ((a2 : ℤ) + c - d10)
        ((a3 : ℤ) + c - d10) ((a4 : ℤ) + c - d10) ((a5 : ℤ) + c - d10) ((a6 : ℤ) + c - d10) =
      spanWeight7 (a0 : ℤ) (a1 - d10) (a2 - d10) (a3 - d10) (a4 - d10) (a5 - d10) (a6 - d10) := by
      rw [← spanWeight7_shift (c : ℤ) (a0 : ℤ)]
      simp only [add_sub_right_comm]
    have h2 : spanWeight7 ((a0 : ℤ) + c) ((a1 : ℤ) + c - d10 - d00)
        ((a2 : ℤ) + c - d10 - d00 - d01)
        ((a3 : ℤ) + c - d10 - d00 - d01 - d02)
        ((a4 : ℤ) + c - d10 - d00 - d01 - d02 - d03)
        ((a5 : ℤ) + c - d10 - d00 - d01 - d02 - d03)
        ((a6 : ℤ) + c - d10 - d00 - d01 - d02 - d03) =
      spanWeight7 (a0 : ℤ) (a1 - d10 - d00) (a2 - d10 - d00 - d01)
        (a3 - d10 - d00 - d01 - d02) (a4 - d10 - d00 - d01 - d02 - d03)
        (a5 - d10 - d00 - d01 - d02 - d03) (a6 - d10 - d00 - d01 - d02 - d03) := by
      rw [← spanWeight7_shift (c : ℤ) (a0 : ℤ)]
      simp only [add_sub_right_comm]
    rw [h1, h2]
  set m := rowMinVal (revRow r.1)
  rw [← hshift_eq m]
  have hrec : ∀ j : Fin 7, ((revNormRow r).1 j).val + m = (revRow r.1 j).val := by
    intro j
    have hle := rowMinVal_le (revRow r.1) j
    simp only [revNormRow, normOf, m]
    omega
  rw [hrec 0, hrec 1, hrec 2, hrec 3, hrec 4, hrec 5, hrec 6]
  rfl

/-! #### Fast exact evaluation of `C1`, `C2`, `C3` (split by `(a0, a1)` for fast kernel reduction) -/

def rowProd7 (a0 a1 a2 a3 a4 a5 a6 : ℕ) : ℕ :=
  topCountFast a0 a1 a2 a3 a4 a5 a6 *
    topCountFast (2 - a6) (2 - a5) (2 - a4) (2 - a3) (2 - a2) (2 - a1) (2 - a0)

def rowTerm7 (targetWeight a0 a1 a2 a3 a4 a5 a6 : ℕ) : ℕ :=
  let mn := min a0 (min a1 (min a2 (min a3 (min a4 (min a5 a6)))))
  let mx := max a0 (max a1 (max a2 (max a3 (max a4 (max a5 a6)))))
  if mn = 0 ∧ 3 - mx = targetWeight then rowProd7 a0 a1 a2 a3 a4 a5 a6 else 0

def sumC6 (tw a0 a1 a2 a3 a4 a5 : ℕ) : ℕ := ((List.range 3).map (rowTerm7 tw a0 a1 a2 a3 a4 a5)).sum
def sumC5 (tw a0 a1 a2 a3 a4 : ℕ) : ℕ := ((List.range 3).map (sumC6 tw a0 a1 a2 a3 a4)).sum
def sumC4 (tw a0 a1 a2 a3 : ℕ) : ℕ := ((List.range 3).map (sumC5 tw a0 a1 a2 a3)).sum
def sumC3 (tw a0 a1 a2 : ℕ) : ℕ := ((List.range 3).map (sumC4 tw a0 a1 a2)).sum
def sumC_part (tw a0 a1 : ℕ) : ℕ := ((List.range 3).map (sumC3 tw a0 a1)).sum

def sumC (targetWeight : ℕ) : ℕ :=
  (sumC_part targetWeight 0 0 + sumC_part targetWeight 0 1 + sumC_part targetWeight 0 2) +
  (sumC_part targetWeight 1 0 + sumC_part targetWeight 1 1 + sumC_part targetWeight 1 2) +
  (sumC_part targetWeight 2 0 + sumC_part targetWeight 2 1 + sumC_part targetWeight 2 2)

lemma sumC_eq_finset (targetWeight : ℕ) :
    (∑ r : NormRow, if 3 - rowMaxVal r.1 = targetWeight then
      topCountFast (r.1 0).val (r.1 1).val (r.1 2).val (r.1 3).val
        (r.1 4).val (r.1 5).val (r.1 6).val *
      topCountFast (2 - (r.1 6).val) (2 - (r.1 5).val) (2 - (r.1 4).val)
        (2 - (r.1 3).val) (2 - (r.1 2).val) (2 - (r.1 1).val) (2 - (r.1 0).val) else 0) =
    sumC targetWeight := by
  let f : Row → ℕ := fun r => if 3 - rowMaxVal r = targetWeight then
    rowProd7 (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val (r 5).val (r 6).val else 0
  have h1 : (∑ r : NormRow, f r.1) =
    ∑ r : Row, if rowMinVal r = 0 ∧ 3 - rowMaxVal r = targetWeight then
      rowProd7 (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val (r 5).val (r 6).val else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun r : Row => rowMinVal r = 0))
      (fun r => by simp)]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hP : rowMinVal r = 0 <;> by_cases hQ : 3 - rowMaxVal r = targetWeight <;>
      simp [f, hP, hQ]
  change (∑ r : NormRow, f r.1) = _
  rw [h1]
  let eRow : Row ≃ Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun r => (r 0, r 1, r 2, r 3, r 4, r 5, r 6)
      invFun := fun ⟨a0, a1, a2, a3, a4, a5, a6⟩ => ![a0, a1, a2, a3, a4, a5, a6]
      left_inv := fun r => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }
  have he : (∑ r : Row, if rowMinVal r = 0 ∧ 3 - rowMaxVal r = targetWeight then
      rowProd7 (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val (r 5).val (r 6).val else 0) =
    ∑ p : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3,
      rowTerm7 targetWeight p.1.val p.2.1.val p.2.2.1.val p.2.2.2.1.val
        p.2.2.2.2.1.val p.2.2.2.2.2.1.val p.2.2.2.2.2.2.val :=
    Fintype.sum_equiv eRow _ _ (fun r => rfl)
  rw [he]
  simp only [Fintype.sum_prod_type]
  have hfin3 : ∀ g : ℕ → ℕ, (∑ x : Fin 3, g x.val) = ((List.range 3).map g).sum := by
    intro g; simp [Fin.sum_univ_three, List.range_succ, add_assoc]
  simp_rw [hfin3 (rowTerm7 targetWeight _ _ _ _ _ _)]
  change (∑ a0 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ a3 : Fin 3, ∑ a4 : Fin 3, ∑ a5 : Fin 3,
    sumC6 targetWeight a0.val a1.val a2.val a3.val a4.val a5.val) = sumC targetWeight
  simp_rw [hfin3 (sumC6 targetWeight _ _ _ _ _)]
  change (∑ a0 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ a3 : Fin 3, ∑ a4 : Fin 3,
    sumC5 targetWeight a0.val a1.val a2.val a3.val a4.val) = sumC targetWeight
  simp_rw [hfin3 (sumC5 targetWeight _ _ _ _)]
  change (∑ a0 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ a3 : Fin 3,
    sumC4 targetWeight a0.val a1.val a2.val a3.val) = sumC targetWeight
  simp_rw [hfin3 (sumC4 targetWeight _ _ _)]
  change (∑ a0 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3,
    sumC3 targetWeight a0.val a1.val a2.val) = sumC targetWeight
  simp_rw [hfin3 (sumC3 targetWeight _ _)]
  change (∑ a0 : Fin 3, ∑ a1 : Fin 3,
    sumC_part targetWeight a0.val a1.val) = sumC targetWeight
  unfold sumC
  simp [Fin.sum_univ_three]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_1_00 : sumC_part 1 0 0 = 444 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_1_01 : sumC_part 1 0 1 = 444 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_1_02 : sumC_part 1 0 2 = 540 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_1_10 : sumC_part 1 1 0 = 888 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_1_11 : sumC_part 1 1 1 = 1102 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_1_12 : sumC_part 1 1 2 = 1437 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_1_20 : sumC_part 1 2 0 = 2368 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_1_21 : sumC_part 1 2 1 = 3663 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_1_22 : sumC_part 1 2 2 = 3420 := rfl

lemma sumC_1 : sumC 1 = 14306 := by
  unfold sumC
  rw [sumC_1_00, sumC_1_01, sumC_1_02, sumC_1_10, sumC_1_11, sumC_1_12,
    sumC_1_20, sumC_1_21, sumC_1_22]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_2_00 : sumC_part 2 0 0 = 1656 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_2_01 : sumC_part 2 0 1 = 1752 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_2_02 : sumC_part 2 0 2 = 0 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_2_10 : sumC_part 2 1 0 = 3660 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_2_11 : sumC_part 2 1 1 = 3852 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_2_12 : sumC_part 2 1 2 = 0 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_2_20 : sumC_part 2 2 0 = 0 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_2_21 : sumC_part 2 2 1 = 0 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_2_22 : sumC_part 2 2 2 = 0 := rfl

lemma sumC_2 : sumC 2 = 10920 := by
  unfold sumC
  rw [sumC_2_00, sumC_2_01, sumC_2_02, sumC_2_10, sumC_2_11, sumC_2_12,
    sumC_2_20, sumC_2_21, sumC_2_22]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_3_00 : sumC_part 3 0 0 = 441 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_3_01 : sumC_part 3 0 1 = 0 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_3_02 : sumC_part 3 0 2 = 0 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_3_10 : sumC_part 3 1 0 = 0 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_3_11 : sumC_part 3 1 1 = 0 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_3_12 : sumC_part 3 1 2 = 0 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_3_20 : sumC_part 3 2 0 = 0 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_3_21 : sumC_part 3 2 1 = 0 := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma sumC_3_22 : sumC_part 3 2 2 = 0 := rfl

lemma sumC_3 : sumC 3 = 441 := by
  unfold sumC
  rw [sumC_3_00, sumC_3_01, sumC_3_02, sumC_3_10, sumC_3_11, sumC_3_12,
    sumC_3_20, sumC_3_21, sumC_3_22]

open Classical in
lemma a_closed_aux (n : ℕ) (hn : 4 ≤ n) :
    a n = 14306 + 10920 * 2 ^ (n - 3) + 441 * 3 ^ (n - 3) := by
  rw [a_eq_sum_normRow n hn]
  have hterm : ∀ r : NormRow,
      Fintype.card { p : Row × Row // IsTopPair r p } *
        (3 - rowMaxVal r.1) ^ (n - 3) *
        Fintype.card { p : Row × Row // IsBotPair r p } =
      (if 3 - rowMaxVal r.1 = 1 then
        rowProd7 (r.1 0).val (r.1 1).val (r.1 2).val (r.1 3).val (r.1 4).val (r.1 5).val (r.1 6).val else 0) +
      (if 3 - rowMaxVal r.1 = 2 then
        rowProd7 (r.1 0).val (r.1 1).val (r.1 2).val (r.1 3).val (r.1 4).val (r.1 5).val (r.1 6).val else 0) * 2 ^ (n - 3) +
      (if 3 - rowMaxVal r.1 = 3 then
        rowProd7 (r.1 0).val (r.1 1).val (r.1 2).val (r.1 3).val (r.1 4).val (r.1 5).val (r.1 6).val else 0) * 3 ^ (n - 3) := by
    intro r
    rw [card_topPair_eq r, card_botPair_eq r]
    have hlt := rowMaxVal_lt r.1
    have hcases : 3 - rowMaxVal r.1 = 1 ∨ 3 - rowMaxVal r.1 = 2 ∨ 3 - rowMaxVal r.1 = 3 := by omega
    unfold rowProd7
    rcases hcases with h | h | h <;> simp [h] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have h1 := sumC_eq_finset 1
  have h2 := sumC_eq_finset 2
  have h3 := sumC_eq_finset 3
  unfold rowProd7 at h1 h2 h3 ⊢
  rw [h1, h2, h3, sumC_1, sumC_2, sumC_3]

lemma a_closed (n : ℕ) (hn : n > 3) :
    a n = 14306 + 1365 * 2 ^ n + 49 * 3 ^ (n - 1) := by
  rw [a_closed_aux n (by omega)]
  have h2 : 10920 * 2 ^ (n - 3) = 1365 * 2 ^ n := by
    have : n = (n - 3) + 3 := by omega
    conv_rhs => rw [this, pow_add]
    ring
  have h3 : 441 * 3 ^ (n - 3) = 49 * 3 ^ (n - 1) := by
    have : n - 1 = (n - 3) + 2 := by omega
    conv_rhs => rw [this, pow_add]
    ring
  omega

lemma a_4 : a 4 = 37469 := by rw [a_closed 4 (by omega)]; norm_num
lemma a_5 : a 5 = 61955 := by rw [a_closed 5 (by omega)]; norm_num
lemma a_6 : a 6 = 113573 := by rw [a_closed 6 (by omega)]; norm_num

lemma a_rec (n : ℕ) (hn : n > 6) :
    (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 11 * (a (n - 2) : ℤ) + 6 * (a (n - 3) : ℤ) := by
  have h0 := a_closed n (by omega)
  have h1 := a_closed (n - 1) (by omega)
  have h2 := a_closed (n - 2) (by omega)
  have h3 := a_closed (n - 3) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  simp only [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
    show m + 7 - 3 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega,
    show m + 5 - 1 = m + 4 by omega, show m + 4 - 1 = m + 3 by omega] at h0 h1 h2 h3 ⊢
  rw [h0, h1, h2, h3]
  push_cast
  have p2a : (2 : ℤ) ^ (m + 7) = 8 * 2 ^ (m + 4) := by rw [show m + 7 = (m + 4) + 3 by omega, pow_add]; ring
  have p2b : (2 : ℤ) ^ (m + 6) = 4 * 2 ^ (m + 4) := by rw [show m + 6 = (m + 4) + 2 by omega, pow_add]; ring
  have p2c : (2 : ℤ) ^ (m + 5) = 2 * 2 ^ (m + 4) := by rw [show m + 5 = (m + 4) + 1 by omega, pow_add]; ring
  have p3a : (3 : ℤ) ^ (m + 6) = 27 * 3 ^ (m + 3) := by rw [show m + 6 = (m + 3) + 3 by omega, pow_add]; ring
  have p3b : (3 : ℤ) ^ (m + 5) = 9 * 3 ^ (m + 3) := by rw [show m + 5 = (m + 3) + 2 by omega, pow_add]; ring
  have p3c : (3 : ℤ) ^ (m + 4) = 3 * 3 ^ (m + 3) := by rw [show m + 4 = (m + 3) + 1 by omega, pow_add]; ring
  rw [p2a, p2b, p2c, p3a, p3b, p3c]
  ring

end P253493

theorem OMA.solution : type_of% @OMA.S_oeis_a253493.main := by
  refine ⟨P253493.a_rec, P253493.a_closed, ?_⟩
  have hp : ((1 - X) * (1 - 2 * X) * (1 - 3 * X) : PowerSeries ℤ) =
      1 - C 6 * X ^ 1 + C 11 * X ^ 2 - C 6 * X ^ 3 := by
    simp only [map_ofNat]
    ring
  have hq : ∀ F : PowerSeries ℤ,
      (1 - C 6 * X ^ 1 + C 11 * X ^ 2 - C 6 * X ^ 3) * F =
        F - C 6 * (F * X ^ 1) + C 11 * (F * X ^ 2) - C 6 * (F * X ^ 3) := fun F => by ring
  have hr : (X * (19701 - 97231 * X + 116576 * X ^ 2 - 4302 * X ^ 3 - 5844 * X ^ 4 - 288 * X ^ 5) :
      PowerSeries ℤ) =
      C 19701 * X ^ 1 - C 97231 * X ^ 2 + C 116576 * X ^ 3 - C 4302 * X ^ 4 -
        C 5844 * X ^ 5 - C 288 * X ^ 6 := by
    simp only [map_ofNat]
    ring
  rw [hp, hq, hr]
  clear hp hq hr
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;>
      simp [aCoeff, P253493.a_1, P253493.a_2, P253493.a_3, P253493.a_4, P253493.a_5, P253493.a_6]
  · have h := P253493.a_rec n hn
    simp (disch := omega) only [if_pos, if_neg]
    simp only [aCoeff, show n ≠ 0 by omega, show n - 1 ≠ 0 by omega,
      show n - 2 ≠ 0 by omega, show n - 3 ≠ 0 by omega, ite_false]
    linarith
