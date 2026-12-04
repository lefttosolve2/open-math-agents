import OMAStatements.S_arxiv_2309_04494

namespace OMA.X_arxiv_2309_04494

open Filter Topology
open scoped BigOperators Topology

-- The grid has N + 1 subdivisions per coordinate.
-- A cell specifies a base point and the order of coordinate increments.
abbrev Grid (N d : ℕ) := Fin d → Fin (N+2)
abbrev Cell (N d : ℕ) := (Fin d → Fin (N+1)) × Equiv.Perm (Fin d)

def vertex {N d : ℕ} (c : Cell N d) (j : Fin (d+1)) (i : Fin d) : Fin (N+2) :=
  ⟨(c.1 i).val + (if (c.2 i).val < j.val then 1 else 0), by
    have h := (c.1 i).isLt
    split <;> omega⟩

lemma vertex_val {N d : ℕ} (c : Cell N d) (j : Fin (d+1)) (i : Fin d) :
    (vertex c j i).val = (c.1 i).val + (if (c.2 i).val < j.val then 1 else 0) := rfl

def labelMatrix {N d : ℕ} (L : Grid N d → Fin (d+1)) (c : Cell N d) :
    Matrix (Fin (d+1)) (Fin (d+1)) (ZMod 2) :=
  Matrix.of fun j i => if L (vertex c j) = i then 1 else 0

def faceMatrix {N d : ℕ} (L : Grid N d → Fin (d+1)) (c : Cell N d) (k : Fin (d+1)) :
    Matrix (Fin d) (Fin d) (ZMod 2) :=
  (labelMatrix L c).submatrix k.succAbove Fin.castSucc

lemma faceMatrix_apply {N d : ℕ} (L : Grid N d → Fin (d+1)) (c : Cell N d)
    (k : Fin (d+1)) (j i : Fin d) :
    faceMatrix L c k j i = if L (vertex c (k.succAbove j)) = i.castSucc then 1 else 0 := rfl

-- Replacing the last column by the sum of all columns gives the face expansion.
lemma faceSum {N d : ℕ} (L : Grid N d → Fin (d+1)) (c : Cell N d) :
    (labelMatrix L c).det = ∑ k, (faceMatrix L c k).det := by
  classical
  let A := labelMatrix L c
  let B := A.updateCol (Fin.last d) (fun _ => 1)
  have hcols (j : Fin (d+1)) : (∑ i, (1 : ZMod 2) • A j i) = 1 := by
    simp [A, labelMatrix]
  have hBA : B.det = A.det := by
    have h := Matrix.det_updateCol_sum A (Fin.last d) (fun _ => (1 : ZMod 2))
    simp_rw [hcols, one_smul] at h
    exact h
  rw [show (labelMatrix L c).det = B.det from hBA.symm, Matrix.det_succ_column B (Fin.last d)]
  apply Finset.sum_congr rfl
  intro k _
  have hminus : (-1 : ZMod 2) = 1 := by decide
  have hmat : B.submatrix k.succAbove (Fin.last d).succAbove = faceMatrix L c k := by
    ext j i
    simp [B, faceMatrix, A, Fin.castSucc_ne_last]
  rw [hmat]
  simp [B, hminus]

lemma add_self_mod_two (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

def prevIndex {d : ℕ} (k : Fin (d+1)) (h0 : 0 < k.val) : Fin d :=
  ⟨k.val - 1, by omega⟩

def nextIndex {d : ℕ} (k : Fin (d+1)) (hd : k.val < d) : Fin d :=
  ⟨k.val, hd⟩

def exchange {N d : ℕ} (c : Cell N d) (l r : Fin d) : Cell N d :=
  (c.1, c.2.trans (Equiv.swap l r))

lemma exchange_face {N d : ℕ} (L : Grid N d → Fin (d+1)) (c : Cell N d)
    (k : Fin (d+1)) (h0 : 0 < k.val) (hd : k.val < d) :
    faceMatrix L (exchange c (prevIndex k h0) (nextIndex k hd)) k = faceMatrix L c k := by
  have hv (j : Fin d) :
      vertex (exchange c (prevIndex k h0) (nextIndex k hd)) (k.succAbove j) =
        vertex c (k.succAbove j) := by
    funext i
    apply Fin.ext
    rw [vertex_val, vertex_val]
    change (c.1 i).val + (if (Equiv.swap (prevIndex k h0) (nextIndex k hd) (c.2 i)).val <
          (k.succAbove j).val then 1 else 0) = (c.1 i).val +
        (if (c.2 i).val < (k.succAbove j).val then 1 else 0)
    have hne : (k.succAbove j).val ≠ k.val := fun h => k.succAbove_ne j (Fin.ext h)
    have heq :
        (prevIndex k h0).val < (k.succAbove j).val ↔
          (nextIndex k hd).val < (k.succAbove j).val := by
      change k.val - 1 < (k.succAbove j).val ↔ k.val < (k.succAbove j).val
      omega
    by_cases hl : c.2 i = prevIndex k h0
    · simp only [hl, Equiv.swap_apply_left, heq]
    · by_cases hr : c.2 i = nextIndex k hd
      · simp only [hr, Equiv.swap_apply_right, heq]
      · rw [Equiv.swap_apply_of_ne_of_ne hl hr]
  ext j i
  simp only [faceMatrix_apply, hv]

-- Deleting an interior vertex pairs cells obtained by swapping adjacent increments.
lemma interior_sum {N d : ℕ} (L : Grid N d → Fin (d+1))
    (k : Fin (d+1)) (h0 : 0 < k.val) (hd : k.val < d) :
    (∑ c : Cell N d, (faceMatrix L c k).det) = 0 := by
  classical
  let l := prevIndex k h0
  let r := nextIndex k hd
  have hlr : l ≠ r := by
    intro h
    have hv := congrArg Fin.val h
    change k.val - 1 = k.val at hv
    omega
  refine Finset.sum_involution (fun c _ => exchange c l r) ?_ ?_ ?_ ?_
  · intro c _
    rw [exchange_face L c k h0 hd]
    exact add_self_mod_two _
  · intro c _ _ he
    have hh := congrArg (fun b : Cell N d => b.2 (c.2.symm l)) he
    exact hlr.symm (by
      simpa only [exchange, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] using hh)
  · intro c _
    exact Finset.mem_univ _
  · intro c _
    refine Prod.ext rfl ?_
    ext i
    simp [exchange]

def firstCoordinate {N n : ℕ} (c : Cell N (n+1)) : Fin (n+1) :=
  c.2.symm 0

def lastCoordinate {N n : ℕ} (c : Cell N (n+1)) : Fin (n+1) :=
  c.2.symm (Fin.last n)

@[simp]
lemma first_position {N n : ℕ} (c : Cell N (n+1)) : c.2 (firstCoordinate c) = 0 :=
  c.2.apply_symm_apply _

@[simp]
lemma last_position {N n : ℕ} (c : Cell N (n+1)) : c.2 (lastCoordinate c) = Fin.last n :=
  c.2.apply_symm_apply _

lemma finRotate_symm_zero_eq_last (n : ℕ) : (finRotate (n+1)).symm 0 = Fin.last n :=
  (finRotate (n+1)).symm_apply_eq.mpr (finRotate_last (n := n)).symm

def nextCell {N n : ℕ} (c : Cell N (n+1)) : Cell N (n+1) :=
  (Function.update c.1 (firstCoordinate c) (finRotate (N+1) (c.1 (firstCoordinate c))),
    c.2.trans (finRotate (n+1)).symm)

def prevCell {N n : ℕ} (c : Cell N (n+1)) : Cell N (n+1) :=
  (Function.update c.1 (lastCoordinate c) ((finRotate (N+1)).symm (c.1 (lastCoordinate c))),
    c.2.trans (finRotate (n+1)))

@[simp]
lemma last_next {N n : ℕ} (c : Cell N (n+1)) : lastCoordinate (nextCell c) = firstCoordinate c := by
  simp only [lastCoordinate, nextCell, Equiv.symm_trans_apply, Equiv.symm_symm, finRotate_last,
    firstCoordinate]

@[simp]
lemma first_prev {N n : ℕ} (c : Cell N (n+1)) : firstCoordinate (prevCell c) = lastCoordinate c := by
  simp only [firstCoordinate, prevCell, Equiv.symm_trans_apply, finRotate_symm_zero_eq_last,
    lastCoordinate]

@[simp]
lemma nextCell_base_at_last {N n : ℕ} (c : Cell N (n+1)) :
    (nextCell c).1 (lastCoordinate (nextCell c)) = finRotate (N+1) (c.1 (firstCoordinate c)) := by
  rw [last_next]
  exact Function.update_self ..

@[simp]
lemma prevCell_base_at_first {N n : ℕ} (c : Cell N (n+1)) :
    (prevCell c).1 (firstCoordinate (prevCell c)) = (finRotate (N+1)).symm (c.1 (lastCoordinate c)) := by
  rw [first_prev]
  exact Function.update_self ..

lemma prev_next {N n : ℕ} (c : Cell N (n+1)) : prevCell (nextCell c) = c := by
  apply Prod.ext
  · funext i
    change Function.update (nextCell c).1 (lastCoordinate (nextCell c))
        ((finRotate (N+1)).symm ((nextCell c).1 (lastCoordinate (nextCell c)))) i = c.1 i
    rw [nextCell_base_at_last, last_next, Equiv.symm_apply_apply]
    by_cases hi : i = firstCoordinate c
    · subst i
      simp only [Function.update_self]
    · rw [Function.update_of_ne hi]
      simp only [nextCell, Function.update_of_ne hi]
  · apply Equiv.ext
    intro i
    exact (finRotate (n+1)).apply_symm_apply _

lemma next_prev {N n : ℕ} (c : Cell N (n+1)) : nextCell (prevCell c) = c := by
  apply Prod.ext
  · funext i
    change Function.update (prevCell c).1 (firstCoordinate (prevCell c))
        (finRotate (N+1) ((prevCell c).1 (firstCoordinate (prevCell c)))) i = c.1 i
    rw [prevCell_base_at_first, first_prev, Equiv.apply_symm_apply]
    by_cases hi : i = lastCoordinate c
    · subst i
      simp only [Function.update_self]
    · rw [Function.update_of_ne hi]
      simp only [prevCell, Function.update_of_ne hi]
  · apply Equiv.ext
    intro i
    exact (finRotate (n+1)).symm_apply_apply _

lemma vertex_next {N n : ℕ} (c : Cell N (n+1))
    (hc : c.1 (firstCoordinate c) ≠ Fin.last N) (j : Fin (n+1)) :
    vertex c j.succ = vertex (nextCell c) j.castSucc := by
  funext i
  apply Fin.ext
  rw [vertex_val, vertex_val]
  by_cases hi : i = firstCoordinate c
  · subst i
    rw [show (nextCell c).1 (firstCoordinate c) = finRotate (N+1) (c.1 (firstCoordinate c)) from
          Function.update_self .., coe_finRotate_of_ne_last hc]
    change (c.1 (firstCoordinate c)).val +
        (if (c.2 (firstCoordinate c)).val < j.succ.val then 1 else 0) =
      (c.1 (firstCoordinate c)).val + 1 +
        (if ((finRotate (n+1)).symm (c.2 (firstCoordinate c))).val < j.castSucc.val then 1 else 0)
    rw [first_position, finRotate_symm_zero_eq_last]
    simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, if_pos, Fin.val_last, Fin.val_castSucc]
    rw [if_neg (not_lt.mpr (Nat.le_of_lt_succ j.isLt)), add_zero]
  · have hn : c.2 i ≠ 0 := fun h => hi (c.2.eq_symm_apply.mpr h)
    rw [show (nextCell c).1 i = c.1 i from Function.update_of_ne hi ..]
    change (c.1 i).val + (if (c.2 i).val < j.succ.val then 1 else 0) =
      (c.1 i).val + (if ((finRotate (n+1)).symm (c.2 i)).val < j.castSucc.val then 1 else 0)
    rw [coe_finRotate_symm_of_ne_zero hn]
    have hpos : 0 < (c.2 i).val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hn)
    have hiff : (c.2 i).val < j.succ.val ↔ (c.2 i).val - 1 < j.castSucc.val := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    simp only [hiff]

lemma first_face_zero {N n : ℕ} (L : Grid N (n+1) → Fin (n+2))
    (hU : ∀ v i, v i = Fin.last (N+1) → L v ≠ i.castSucc)
    (c : Cell N (n+1)) (hc : c.1 (firstCoordinate c) = Fin.last N) :
    (faceMatrix L c 0).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero (firstCoordinate c)
  intro j
  have hj : vertex c j.succ (firstCoordinate c) = Fin.last (N+1) := by
    apply Fin.ext
    rw [vertex_val, hc, first_position]
    simp
  rw [faceMatrix_apply, Fin.succAbove_zero_apply]
  exact if_neg (hU _ _ hj)

lemma last_face_zero {N n : ℕ} (L : Grid N (n+1) → Fin (n+2))
    (hL : ∀ v i, v i = 0 → (L v).val ≤ i.val)
    (c : Cell N (n+1)) (hc : c.1 (lastCoordinate c) = 0)
    (hi : lastCoordinate c ≠ Fin.last n) :
    (faceMatrix L c (Fin.last (n+1))).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last n)
  intro j
  have hj : vertex c j.castSucc (lastCoordinate c) = 0 := by
    apply Fin.ext
    rw [vertex_val, hc, last_position]
    simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_last, zero_add]
    exact if_neg (not_lt.mpr (Nat.le_of_lt_succ j.isLt))
  have hh : L (vertex c j.castSucc) ≠ (Fin.last n).castSucc := by
    intro he
    have hb := hL _ _ hj
    rw [he] at hb
    simp only [Fin.val_last, Fin.val_castSucc] at hb
    exact hi (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ (lastCoordinate c).isLt) hb))
  simp only [faceMatrix_apply, Fin.succAbove_last, if_neg hh]

-- Endpoint faces of neighboring cells cancel, leaving the lower boundary.
lemma endpoints_sum {N n : ℕ} (L : Grid N (n+1) → Fin (n+2))
    (hU : ∀ v i, v i = Fin.last (N+1) → L v ≠ i.castSucc) :
    (∑ c : Cell N (n+1), (faceMatrix L c 0).det) +
      (∑ c : Cell N (n+1), (faceMatrix L c (Fin.last (n+1))).det) =
    ∑ c ∈ (Finset.univ : Finset (Cell N (n+1))).filter
          (fun c => c.1 (lastCoordinate c) = 0), (faceMatrix L c (Fin.last (n+1))).det := by
  classical
  let S := (Finset.univ : Finset (Cell N (n+1))).filter
    (fun c => c.1 (firstCoordinate c) ≠ Fin.last N)
  let T := (Finset.univ : Finset (Cell N (n+1))).filter
    (fun c => c.1 (lastCoordinate c) ≠ 0)
  have hs : (∑ c : Cell N (n+1), (faceMatrix L c 0).det) =
      ∑ c ∈ S, (faceMatrix L c 0).det := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro c _ hc
    exact first_face_zero L hU c (by simpa [S] using hc)
  have hpair : (∑ c ∈ S, (faceMatrix L c 0).det) =
      ∑ c ∈ T, (faceMatrix L c (Fin.last (n+1))).det := by
    refine Finset.sum_bij' (fun c _ => nextCell c) (fun c _ => prevCell c) ?_ ?_
      (fun c _ => prev_next c) (fun c _ => next_prev c) ?_
    · intro c hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and, nextCell_base_at_last] using
        (fun h => hc ((finRotate _).injective (h.trans (finRotate_last (n := N)).symm)))
    · intro c hc
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, prevCell_base_at_first] using
        (fun h => hc ((finRotate _).symm.injective (h.trans (finRotate_symm_zero_eq_last N).symm)))
    · intro c hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      congr 1
      ext j i
      simp only [faceMatrix_apply, Fin.succAbove_zero, Fin.succAbove_last, vertex_next c hc]
  have hlast := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Cell N (n+1)))) (fun c => c.1 (lastCoordinate c) ≠ 0)
    (fun c => (faceMatrix L c (Fin.last (n+1))).det)
  rw [hs, hpair, ← hlast]
  change (∑ c ∈ T, _) + ((∑ c ∈ T, _) + _) = _
  rw [← add_assoc, add_self_mod_two, zero_add]
  simp only [not_not]

def liftPerm {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (p i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (p.symm i).castSucc)
  left_inv := by
    intro i
    cases i using Fin.lastCases <;> simp
  right_inv := by
    intro i
    cases i using Fin.lastCases <;> simp

def restrictIndex {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (hp : p (Fin.last n) = Fin.last n)
    (i : Fin n) : Fin n :=
  (p i.castSucc).castPred (fun h => i.castSucc_ne_last (p.injective (h.trans hp.symm)))

def restrictPerm {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (hp : p (Fin.last n) = Fin.last n) :
    Equiv.Perm (Fin n) where
  toFun := restrictIndex p hp
  invFun := restrictIndex p.symm (p.symm_apply_eq.mpr hp.symm)
  left_inv := by
    intro i
    apply Fin.castSucc_injective
    simp [restrictIndex]
  right_inv := by
    intro i
    apply Fin.castSucc_injective
    simp [restrictIndex]

lemma lift_restrict {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (hp : p (Fin.last n) = Fin.last n) :
    liftPerm (restrictPerm p hp) = p := by
  apply Equiv.ext
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [liftPerm, Equiv.coe_fn_mk, Fin.lastCases_last] using hp.symm
  | cast j => simp [liftPerm, restrictPerm, restrictIndex]

def addZero {N n : ℕ} (v : Grid N n) : Grid N (n+1) := Fin.lastCases 0 v

def liftCell {N n : ℕ} (c : Cell N n) : Cell N (n+1) :=
  (Fin.lastCases 0 c.1, liftPerm c.2)

lemma liftCell_inj {N n : ℕ} : Function.Injective (@liftCell N n) := by
  intro c d h
  refine Prod.ext ?_ ?_
  · funext i
    have hi := congrArg (fun c : Cell N (n+1) => c.1 i.castSucc) h
    simpa only [liftCell, Fin.lastCases_castSucc] using hi
  · apply Equiv.ext
    intro i
    apply Fin.castSucc_injective
    have hi := congrArg (fun c : Cell N (n+1) => c.2 i.castSucc) h
    simpa only [liftCell, liftPerm, Equiv.coe_fn_mk, Fin.lastCases_castSucc] using hi

lemma liftCell_vertex {N n : ℕ} (c : Cell N n) (j : Fin (n+1)) :
    vertex (liftCell c) j.castSucc = addZero (vertex c j) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    apply Fin.ext
    rw [vertex_val]
    simp only [liftCell, liftPerm, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.val_last,
      Fin.val_zero, Fin.val_castSucc, addZero, zero_add]
    exact if_neg (not_lt.mpr (Nat.le_of_lt_succ j.isLt))
  | cast i =>
    apply Fin.ext
    rw [vertex_val]
    simp only [liftCell, liftPerm, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Fin.val_castSucc,
      addZero, vertex_val]

def restrictLabel {N n : ℕ} (L : Grid N (n+1) → Fin (n+2))
    (hL : ∀ v i, v i = 0 → (L v).val ≤ i.val) (v : Grid N n) : Fin (n+1) :=
  (L (addZero v)).castPred (fun he => by
    have h := hL (addZero v) (Fin.last n) (by simp [addZero])
    rw [he] at h
    simp at h)

lemma restrictLabel_lower {N n : ℕ} (L : Grid N (n+1) → Fin (n+2))
    (hL : ∀ v i, v i = 0 → (L v).val ≤ i.val) (v : Grid N n) (i : Fin n) (hi : v i = 0) :
    (restrictLabel L hL v).val ≤ i.val := by
  change (L (addZero v)).val ≤ i.val
  exact hL (addZero v) i.castSucc (by simpa [addZero] using hi)

lemma restrictLabel_upper {N n : ℕ} (L : Grid N (n+1) → Fin (n+2))
    (hL : ∀ v i, v i = 0 → (L v).val ≤ i.val)
    (hU : ∀ v i, v i = Fin.last (N+1) → L v ≠ i.castSucc)
    (v : Grid N n) (i : Fin n) (hi : v i = Fin.last (N+1)) :
    restrictLabel L hL v ≠ i.castSucc := by
  have hu := hU (addZero v) i.castSucc (by simpa [addZero] using hi)
  intro he
  apply hu
  have hh := congrArg Fin.castSucc he
  simpa only [restrictLabel, Fin.castSucc_castPred] using hh

lemma liftCell_face {N n : ℕ} (L : Grid N (n+1) → Fin (n+2))
    (hL : ∀ v i, v i = 0 → (L v).val ≤ i.val) (c : Cell N n) :
    faceMatrix L (liftCell c) (Fin.last (n+1)) = labelMatrix (restrictLabel L hL) c := by
  ext j i
  rw [faceMatrix_apply, Fin.succAbove_last_apply, liftCell_vertex]
  change (if L (addZero (vertex c j)) = i.castSucc then (1 : ZMod 2) else 0) =
    if restrictLabel L hL (vertex c j) = i then 1 else 0
  have hiff : L (addZero (vertex c j)) = i.castSucc ↔ restrictLabel L hL (vertex c j) = i := by
    constructor
    · intro h
      exact Fin.ext (congrArg (fun j : Fin (n+2) => j.val) h)
    · intro h
      exact Fin.ext (congrArg (fun j : Fin (n+1) => j.val) h)
  simp only [hiff]

lemma lower_face_sum {N n : ℕ} (L : Grid N (n+1) → Fin (n+2))
    (hL : ∀ v i, v i = 0 → (L v).val ≤ i.val) :
    (∑ c ∈ (Finset.univ : Finset (Cell N (n+1))).filter
        (fun c => c.1 (lastCoordinate c) = 0), (faceMatrix L c (Fin.last (n+1))).det) =
      ∑ c : Cell N n, (labelMatrix (restrictLabel L hL) c).det := by
  classical
  let B := (Finset.univ : Finset (Cell N (n+1))).filter
    (fun c => c.1 (lastCoordinate c) = 0)
  let U := (Finset.univ : Finset (Cell N (n+1))).filter
    (fun c => c.1 (Fin.last n) = 0 ∧ c.2 (Fin.last n) = Fin.last n)
  have hcoord {c : Cell N (n+1)} (h : c.2 (Fin.last n) = Fin.last n) :
      lastCoordinate c = Fin.last n :=
    c.2.injective ((last_position c).trans h.symm)
  have hsub : U ⊆ B := by
    intro c hc
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hcoord hc.2, hc.1]
  have hsum : (∑ c ∈ U, (faceMatrix L c (Fin.last (n+1))).det) =
      ∑ c ∈ B, (faceMatrix L c (Fin.last (n+1))).det := by
    apply Finset.sum_subset hsub
    intro c hc hcu
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine last_face_zero L hL c hc fun h => hcu ?_
    have hpos : c.2 (Fin.last n) = Fin.last n :=
      (congrArg c.2 h.symm).trans (last_position c)
    simpa only [U, Finset.mem_filter, Finset.mem_univ, true_and, hpos, and_true] using ((congrArg c.1 h).symm.trans hc)
  change (∑ c ∈ B, (faceMatrix L c (Fin.last (n+1))).det) = _
  rw [← hsum]
  symm
  refine Finset.sum_bij (fun c _ => liftCell c) ?_ ?_ ?_ ?_
  · intro c _
    simp [U, liftCell, liftPerm]
  · intro c _ d _ h
    exact liftCell_inj h
  · intro c hc
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨(fun i => c.1 i.castSucc, restrictPerm c.2 hc.2), Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · funext i
      cases i using Fin.lastCases
      · simpa only [liftCell, Fin.lastCases_last] using hc.1.symm
      · simp only [liftCell, Fin.lastCases_castSucc]
    · exact lift_restrict c.2 hc.2
  · intro c _
    rw [liftCell_face L hL]

-- On the lower boundary only the facet of the last coordinate can contribute.
lemma label_parity (N d : ℕ) (L : Grid N d → Fin (d+1))
    (hL : ∀ v i, v i = 0 → (L v).val ≤ i.val)
    (hU : ∀ v i, v i = Fin.last (N+1) → L v ≠ i.castSucc) :
    (∑ c : Cell N d, (labelMatrix L c).det) = 1 := by
  classical
  induction d with
  | zero =>
    rw [Fintype.sum_eq_single (show Cell N 0 from (fun i => i.elim0, Equiv.refl _))]
    · have hn (i : Fin (0+1)) : i = 0 := by
        apply Fin.ext
        have hi := i.isLt
        simp only [Fin.val_zero]
        omega
      simp [labelMatrix, hn]
    · intro c hc
      exact False.elim (hc (Subsingleton.elim _ _))
  | succ n ih =>
    simp_rw [faceSum]
    rw [Finset.sum_comm, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hinter :
        (∑ j : Fin n, ∑ c : Cell N (n+1), (faceMatrix L c j.castSucc.succ).det) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact interior_sum L _ (by simp) (by simp)
    rw [hinter, zero_add, Fin.succ_last, endpoints_sum L hU, lower_face_sum L hL]
    exact ih (restrictLabel L hL) (restrictLabel_lower L hL) (restrictLabel_upper L hL hU)

lemma fully_labeled (N d : ℕ) (L : Grid N d → Fin (d+1))
    (hL : ∀ v i, v i = 0 → (L v).val ≤ i.val)
    (hU : ∀ v i, v i = Fin.last (N+1) → L v ≠ i.castSucc) :
    ∃ c : Cell N d, ∀ i : Fin (d+1), ∃ j : Fin (d+1), L (vertex c j) = i := by
  classical
  by_contra! h
  have hz (c : Cell N d) : (labelMatrix L c).det = 0 := by
    obtain ⟨i, hi⟩ := h c
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro j
    change (if L (vertex c j) = i then (1 : ZMod 2) else 0) = 0
    exact if_neg (hi j)
  simpa [hz] using label_parity N d L hL hU

noncomputable def activeIndices {d : ℕ} (f : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter (fun i => f x i < 0 ∨ f x i = 0 ∧ x i < 1)

noncomputable def signLabel {d : ℕ} (f : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) : Fin (d+1) := by
  classical
  exact if h : (activeIndices f x).Nonempty then
    ((activeIndices f x).min' h).castSucc else Fin.last d

lemma active_iff {d : ℕ} (f : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    i ∈ activeIndices f x ↔ f x i < 0 ∨ f x i = 0 ∧ x i < 1 := by
  classical
  simp [activeIndices]

lemma sign_label_le {d : ℕ} (f : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d)
    (hi : i ∈ activeIndices f x) : (signLabel f x).val ≤ i.val := by
  classical
  rw [signLabel, dif_pos ⟨i, hi⟩]
  exact (activeIndices f x).min'_le i hi

lemma sign_label_active {d : ℕ} (f : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d)
    (hi : signLabel f x = i.castSucc) : i ∈ activeIndices f x := by
  classical
  unfold signLabel at hi
  split_ifs at hi with h
  · rw [← Fin.castSucc_inj.mp hi]
    exact (activeIndices f x).min'_mem h
  · exact False.elim (i.castSucc_ne_last hi.symm)

lemma sign_label_upper {d : ℕ} (f : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ)
    (hj : signLabel f x = Fin.last d) : ∀ i : Fin d, 0 ≤ f x i := by
  classical
  intro i
  by_contra! h
  have hmem := (active_iff f x i).mpr (Or.inl h)
  have hle := sign_label_le f x i hmem
  rw [hj, Fin.val_last] at hle
  exact (not_le.mpr i.isLt) hle

noncomputable def gridToCube {N d : ℕ} (v : Grid N d) (i : Fin d) : ℝ :=
  (v i).val / ((N : ℝ) + 1)

lemma gridToCube_mem {N d : ℕ} (v : Grid N d) :
    gridToCube v ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
  constructor
  · intro i
    unfold gridToCube
    positivity
  · intro i
    change (v i).val / ((N : ℝ) + 1) ≤ 1
    apply (div_le_iff₀ (by positivity)).2
    rw [one_mul, ← Nat.cast_add_one]
    exact_mod_cast Nat.le_of_lt_succ (v i).isLt

lemma vertex_grid_dist {N d : ℕ} (c : Cell N d) (j : Fin (d+1)) :
    ‖gridToCube (vertex c j) - gridToCube (vertex c 0)‖ ≤ ((N : ℝ) + 1)⁻¹ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  change ‖(vertex c j i).val / ((N : ℝ) + 1) -
    (vertex c 0 i).val / ((N : ℝ) + 1)‖ ≤ ((N : ℝ) + 1)⁻¹
  rw [Real.norm_eq_abs, ← sub_div, vertex_val, vertex_val]
  simp only [Fin.val_zero, Nat.not_lt_zero, if_false, add_zero]
  have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  split_ifs <;> push_cast <;> simp [div_eq_mul_inv, abs_of_nonneg hN, hN]

-- Fully labeled cells shrink along a convergent subsequence.
lemma cubeZero (d : ℕ) (f : (Fin d → ℝ) → Fin d → ℝ) (hf : Continuous f)
    (hL : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ i, x i = 0 → f x i ≤ 0)
    (hU : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ i, x i = 1 → 0 ≤ f x i) :
    ∃ x ∈ Set.Icc (0 : Fin d → ℝ) 1, f x = 0 := by
  classical
  let label (N : ℕ) (v : Grid N d) := signLabel f (gridToCube v)
  have hGridL (N : ℕ) (v : Grid N d) (i : Fin d) (hv : v i = 0) :
      (label N v).val ≤ i.val := by
    have hz : gridToCube v i = 0 := by simp [gridToCube, hv]
    have hn := hL _ (gridToCube_mem v) i hz
    apply sign_label_le
    apply (active_iff _ _ _).mpr
    rcases lt_or_eq_of_le hn with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by simp [hz]⟩
  have hGridU (N : ℕ) (v : Grid N d) (i : Fin d) (hv : v i = Fin.last (N+1)) :
      label N v ≠ i.castSucc := by
    have hone : gridToCube v i = 1 := by
      simp only [gridToCube, hv, Fin.val_last, Nat.cast_add, Nat.cast_one]
      exact div_self (by positivity)
    have hp := hU _ (gridToCube_mem v) i hone
    intro hl
    have h := (active_iff _ _ _).mp (sign_label_active f _ i hl)
    simp [hone, not_lt.mpr hp] at h
  choose c hc using fun N => fully_labeled N d (label N) (hGridL N) (hGridU N)
  choose j hj using hc
  let base (N : ℕ) := gridToCube (vertex (c N) 0)
  let pt (N : ℕ) (i : Fin (d+1)) := gridToCube (vertex (c N) (j N i))
  obtain ⟨x, hx, σ, hσ, hlim⟩ := (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).tendsto_subseq
    (x := base) (fun m => gridToCube_mem (vertex (c m) 0))
  have hmesh : Tendsto (fun m => ((σ m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).comp hσ.tendsto_atTop)
  have hpt (i : Fin (d+1)) : Tendsto (fun m => pt (σ m) i) atTop (𝓝 x) := by
    have hdiff : Tendsto (fun m => pt (σ m) i - base (σ m)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmesh
        (fun _ => norm_nonneg _) (fun m => ?_)
      exact vertex_grid_dist (c (σ m)) (j (σ m) i)
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hdiff.add hlim
  refine ⟨x, hx, funext fun i => le_antisymm ?_ ?_⟩
  · have ht := (((continuous_apply i).comp hf).tendsto x).comp (hpt i.castSucc)
    refine le_of_tendsto ht (Filter.Eventually.of_forall fun m => ?_)
    have hlabel : signLabel f (pt (σ m) i.castSucc) = i.castSucc := hj (σ m) i.castSucc
    rcases (active_iff _ _ _).mp (sign_label_active f _ i hlabel) with h | h
    · exact h.le
    · exact h.1.le
  · have ht := (((continuous_apply i).comp hf).tendsto x).comp (hpt (Fin.last d))
    refine ge_of_tendsto ht (Filter.Eventually.of_forall fun m => ?_)
    exact sign_label_upper f _ (hj (σ m) (Fin.last d)) i

lemma cubeFix (d : ℕ) (R : ℝ) (_hR : 0 < R) (F : (Fin d → ℝ) → Fin d → ℝ)
    (hF : Continuous F) (hbound : ∀ x i, |F x i| ≤ R) : ∃ x, F x = x := by
  let a (x : Fin d → ℝ) (i : Fin d) := 2 * R * x i - R
  have ha : Continuous a := by
    unfold a
    fun_prop
  let f (x : Fin d → ℝ) := a x - F (a x)
  have hc : Continuous f := ha.sub (hF.comp ha)
  have hL (x : Fin d → ℝ) (_ : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (i : Fin d)
      (hi : x i = 0) : f x i ≤ 0 := by
    have h := (abs_le.mp (hbound (a x) i)).1
    change 2 * R * x i - R - F (a x) i ≤ 0
    rw [hi, mul_zero]
    linarith
  have hU (x : Fin d → ℝ) (_ : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (i : Fin d)
      (hi : x i = 1) : 0 ≤ f x i := by
    have h := (abs_le.mp (hbound (a x) i)).2
    change 0 ≤ 2 * R * x i - R - F (a x) i
    rw [hi, mul_one]
    linarith
  obtain ⟨x, _, h⟩ := cubeZero d f hc hL hU
  exact ⟨a x, (sub_eq_zero.mp h).symm⟩

end OMA.X_arxiv_2309_04494
namespace OMA.X_arxiv_2309_04494

open OMA.S_arxiv_2309_04494 Filter Topology
open scoped BigOperators Topology

noncomputable def signedRoot (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.sqrt t else -Real.sqrt (-t)

lemma signedRoot_mul_abs (t : ℝ) : signedRoot t * |signedRoot t| = t := by
  unfold signedRoot
  split_ifs with h
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), ← sq, Real.sq_sqrt h]
  · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul, ← sq,
      Real.sq_sqrt (by linarith)]
    simp

lemma continuous_signedRoot : Continuous signedRoot := by
  unfold signedRoot
  refine Real.continuous_sqrt.if_le (Real.continuous_sqrt.comp continuous_neg).neg
    continuous_const continuous_id ?_
  intro t ht
  have hz : t = 0 := ht.symm
  simp [hz]

lemma signedRoot_pos {t : ℝ} (h : 0 < t) : 0 < signedRoot t := by
  rw [signedRoot, if_pos h.le]
  exact Real.sqrt_pos.2 h

lemma signedRoot_neg {t : ℝ} (h : t < 0) : signedRoot t < 0 := by
  rw [signedRoot, if_neg (not_le.mpr h)]
  exact neg_neg_of_pos (Real.sqrt_pos.2 (neg_pos.mpr h))

lemma signedRoot_smul {a : ℝ} (ha : 0 < a) (t : ℝ) :
    signedRoot (a * t) = Real.sqrt a * signedRoot t := by
  have ha0 := ha.le
  by_cases ht : 0 ≤ t
  · simp [signedRoot, ht, mul_nonneg ha0 ht, Real.sqrt_mul ha0]
  · have hneg := mul_neg_of_pos_of_neg ha (lt_of_not_ge ht)
    simp [signedRoot, ht, not_le.mpr hneg, ← mul_neg, Real.sqrt_mul ha0]

lemma sum_outflow_cut {V E : ℕ} (src dst : Fin E → Fin V) (flow : Fin E → ℝ)
    (s : Finset (Fin V)) :
    ∑ v ∈ s, outflow src dst flow v =
      ∑ e, ((if src e ∈ s then 1 else 0) - (if dst e ∈ s then 1 else 0)) * flow e := by
  classical
  unfold outflow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [sub_mul, Finset.sum_sub_distrib]

variable {V P C K : ℕ}

noncomputable def potential (p : ℝ) : ℝ :=
  cngaPotential (1003 / 1000) (371 / 12500) p

noncomputable def pressureAt (net : Network V P C K) (x : Fin K → ℝ) (v : Fin V) :=
  net.scale v * x (net.part v)

noncomputable def pipeAt (net : Network V P C K) (x : Fin K → ℝ) (e : Fin P) :=
  signedRoot ((potential (pressureAt net x (net.pipeSource e)) -
    potential (pressureAt net x (net.pipeTarget e))) / net.resistance e)

noncomputable def load (net : Network V P C K) (i : Fin K) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v => net.part v = i), net.injection v

noncomputable def partOut (net : Network V P C K) (pipe : Fin P → ℝ) (i : Fin K) : ℝ :=
  outflow (net.part ∘ net.pipeSource) (net.part ∘ net.pipeTarget) pipe i

lemma partOut_eq (net : Network V P C K) (pipe : Fin P → ℝ) (i : Fin K) :
    (∑ v ∈ Finset.univ.filter (fun v => net.part v = i),
      outflow net.pipeSource net.pipeTarget pipe v) = partOut net pipe i := by
  classical
  rw [sum_outflow_cut]
  simp [partOut, outflow]

noncomputable def routed (net : Network V P C K) (r : Fin V → ℝ) (e : Fin C) : ℝ :=
  ∑ w, r w * (net.route w e : ℝ)

-- Route each residual to its component root using the prescribed unit routes.
lemma routed_outflow (net : Network V P C K) (r : Fin V → ℝ) (v : Fin V) :
    outflow net.compressorSource net.compressorTarget (routed net r) v =
      r v - if v = net.root (net.part v) then
        ∑ w ∈ Finset.univ.filter (fun w => net.part w = net.part v), r w else 0 := by
  classical
  have hr (w : Fin V) :
      v = net.root (net.part w) ↔
        v = net.root (net.part v) ∧ net.part w = net.part v := by
    constructor
    · intro h
      obtain rfl := h
      simp [net.root_part]
    · rintro ⟨hv, hw⟩
      simpa only [hw] using hv
  calc
    _ = ∑ w, r w * outflow net.compressorSource net.compressorTarget
          (fun e => (net.route w e : ℝ)) v := by
      unfold routed outflow
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = r v - if v = net.root (net.part v) then
          ∑ w ∈ Finset.univ.filter (fun w => net.part w = net.part v), r w else 0 := by
      simp only [net.route_outflow, mul_sub, Finset.sum_sub_distrib, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      congr 1
      by_cases hv : v = net.root (net.part v)
      · rw [if_pos hv, Finset.sum_filter]
        exact Finset.sum_congr rfl fun w _ => by
          have hiff : v = net.root (net.part w) ↔ net.part w = net.part v :=
            ⟨fun hw => ((hr w).mp hw).2, fun hw => (hr w).mpr ⟨hv, hw⟩⟩
          simp only [hiff]
      · rw [if_neg hv]
        exact Finset.sum_eq_zero fun w _ => by rw [if_neg (fun h => hv ((hr w).mp h).1)]

lemma extend_balance (net : Network V P C K) (x : Fin K → ℝ)
    (hfixed : ∀ i, net.fixed i = true → x i = net.fixedPressure i)
    (hbal : ∀ i, net.fixed i = false → partOut net (pipeAt net x) i + load net i = 0) :
    ∃ (pressure : Fin V → ℝ) (pipeFlow : Fin P → ℝ) (compressorFlow : Fin C → ℝ),
      (∀ e, potential (pressure (net.pipeSource e)) - potential (pressure (net.pipeTarget e)) =
        net.resistance e * (pipeFlow e * |pipeFlow e|)) ∧
      (∀ e, pressure (net.compressorTarget e) =
        net.boost e * pressure (net.compressorSource e)) ∧
      (∀ v, ¬ IsSlack net v →
        -(outflow net.pipeSource net.pipeTarget pipeFlow v +
          outflow net.compressorSource net.compressorTarget compressorFlow v) =
            net.injection v) ∧
      (∀ v, IsSlack net v → pressure v = net.fixedPressure (net.part v)) := by
  let r (v : Fin V) := -net.injection v - outflow net.pipeSource net.pipeTarget (pipeAt net x) v
  refine ⟨pressureAt net x, pipeAt net x, routed net r, ?_, ?_, ?_, ?_⟩
  · intro e
    unfold pipeAt
    rw [signedRoot_mul_abs]
    field_simp [(net.resistance_pos e).ne']
  · intro e
    simp only [pressureAt, net.scale_boost, ← net.compressor_part e, mul_assoc]
  · intro v hv
    rw [routed_outflow]
    split_ifs with hroot
    · have hfree : net.fixed (net.part v) = false := by
        cases h : net.fixed (net.part v)
        · rfl
        · exact False.elim (hv ⟨h, hroot.symm⟩)
      have hz : (∑ w ∈ Finset.univ.filter (fun w => net.part w = net.part v), r w) = 0 := by
        simp only [r, Finset.sum_sub_distrib, Finset.sum_neg_distrib, partOut_eq]
        change -load net (net.part v) - partOut net (pipeAt net x) (net.part v) = 0
        linarith [hbal (net.part v) hfree]
      rw [hz, sub_zero]
      dsimp [r]
      ring
    · dsimp [r]
      ring
  · intro v hv
    have hs : net.scale v = 1 := by rw [← hv.2, net.scale_root]
    rw [pressureAt, hs, one_mul, hfixed (net.part v) hv.1]

lemma signedRoot_neg_arg (t : ℝ) : signedRoot (-t) = -signedRoot t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · simp [signedRoot, not_le.mpr h, neg_nonneg.mpr h.le]
  · simp [signedRoot]
  · simp [signedRoot, h.le, not_le.mpr (neg_neg_of_pos h)]

noncomputable def leadingPotential (net : Network V P C K) (z : Fin K → ℝ) (v : Fin V) :=
  (371 / 12500 : ℝ) * pressureAt net z v ^ 3 / 3

noncomputable def leadingFlow (net : Network V P C K) (z : Fin K → ℝ) (e : Fin P) :=
  signedRoot ((leadingPotential net z (net.pipeSource e) -
    leadingPotential net z (net.pipeTarget e)) / net.resistance e)

lemma leadingPotential_pos (net : Network V P C K) (z : Fin K → ℝ) (v : Fin V)
    (h : 0 < z (net.part v)) : 0 < leadingPotential net z v := by
  have hp : 0 < pressureAt net z v := mul_pos (net.scale_pos v) h
  unfold leadingPotential
  positivity

lemma leadingPotential_nonpos (net : Network V P C K) (z : Fin K → ℝ) (v : Fin V)
    (h : z (net.part v) ≤ 0) : leadingPotential net z v ≤ 0 := by
  have hp : pressureAt net z v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (net.scale_pos v).le h
  unfold leadingPotential
  have hc : pressureAt net z v ^ 3 ≤ 0 := by
    have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (pressureAt net z v)) hp
    simpa only [pow_succ] using h
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hc) (by norm_num)

lemma leadingFlow_neg (net : Network V P C K) (z : Fin K → ℝ) (e : Fin P) :
    leadingFlow net (-z) e = -leadingFlow net z e := by
  have hl (v : Fin V) : leadingPotential net (-z) v = -leadingPotential net z v := by
    unfold leadingPotential pressureAt
    simp only [Pi.neg_apply, mul_neg, neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num,
      neg_one_mul, neg_div]
  unfold leadingFlow
  rw [hl, hl, neg_sub_neg, ← neg_sub, neg_div, signedRoot_neg_arg]

lemma partOut_leading_neg (net : Network V P C K) (z : Fin K → ℝ) (i : Fin K) :
    partOut net (leadingFlow net (-z)) i = -partOut net (leadingFlow net z) i := by
  unfold partOut outflow
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e _ => by rw [leadingFlow_neg net z e, mul_neg]

-- All pipes crossing the cut of strictly positive limiting pressures flow outward.
lemma no_positive_leading (net : Network V P C K) (z : Fin K → ℝ)
    (hfixed : ∀ i, net.fixed i = true → z i = 0)
    (hout : ∀ i, 0 < z i → partOut net (leadingFlow net z) i ≤ 0) :
    ∀ i, z i ≤ 0 := by
  classical
  intro i
  by_contra! hi
  let S : Finset (Fin K) := Finset.univ.filter (fun j => 0 < z j)
  have hmem (j : Fin K) : j ∈ S ↔ 0 < z j := by simp [S]
  have hS : S.Nonempty := ⟨i, (hmem i).mpr hi⟩
  have hfree (j : Fin K) (hj : j ∈ S) : net.fixed j = false := by
    cases h : net.fixed j
    · rfl
    · exact False.elim (((hmem j).mp hj).ne' (hfixed j h))
  have hbalance : (∑ j ∈ S, partOut net (leadingFlow net z) j) ≤ 0 :=
    Finset.sum_nonpos fun j hj => hout j ((hmem j).mp hj)
  simp only [partOut, sum_outflow_cut, Function.comp_apply] at hbalance
  let s (e : Fin P) := net.part (net.pipeSource e)
  let t (e : Fin P) := net.part (net.pipeTarget e)
  let term (e : Fin P) : ℝ :=
    ((if s e ∈ S then 1 else 0) - (if t e ∈ S then 1 else 0)) * leadingFlow net z e
  have hforward (e : Fin P) (hs : s e ∈ S) (ht : t e ∉ S) : 0 < term e := by
    have hps := leadingPotential_pos net z (net.pipeSource e) ((hmem _).mp hs)
    have hpt := leadingPotential_nonpos net z (net.pipeTarget e) (by
      exact le_of_not_gt (mt (hmem _).mpr ht))
    have hf : 0 < leadingFlow net z e := signedRoot_pos (div_pos (sub_pos.mpr (lt_of_le_of_lt hpt hps))
      (net.resistance_pos e))
    simpa [term, hs, ht] using hf
  have hback (e : Fin P) (hs : s e ∉ S) (ht : t e ∈ S) : 0 < term e := by
    have hps := leadingPotential_nonpos net z (net.pipeSource e) (by
      exact le_of_not_gt (mt (hmem _).mpr hs))
    have hpt := leadingPotential_pos net z (net.pipeTarget e) ((hmem _).mp ht)
    have hf : leadingFlow net z e < 0 := signedRoot_neg (div_neg_of_neg_of_pos
      (sub_neg.mpr (lt_of_le_of_lt hps hpt)) (net.resistance_pos e))
    simpa [term, hs, ht] using neg_pos.mpr hf
  have hnonneg (e : Fin P) : 0 ≤ term e := by
    by_cases hs : s e ∈ S <;> by_cases ht : t e ∈ S
    · simp [term, hs, ht]
    · exact (hforward e hs ht).le
    · exact (hback e hs ht).le
    · simp [term, hs, ht]
  obtain ⟨e, he | he⟩ := net.pipe_cut S hS hfree
  · exact (not_lt_of_ge hbalance) (Finset.sum_pos' (fun e _ => hnonneg e)
      ⟨e, Finset.mem_univ _, hforward e he.1 he.2⟩)
  · exact (not_lt_of_ge hbalance) (Finset.sum_pos' (fun e _ => hnonneg e)
      ⟨e, Finset.mem_univ _, hback e he.2 he.1⟩)

noncomputable def residual (net : Network V P C K) (x : Fin K → ℝ) (i : Fin K) : ℝ :=
  if net.fixed i = true then x i - net.fixedPressure i else partOut net (pipeAt net x) i + load net i

lemma continuous_residual (net : Network V P C K) : Continuous (residual net) := by
  refine continuous_pi fun i => ?_
  by_cases hi : net.fixed i = true
  · simp only [residual, if_pos hi]
    change Continuous ((fun x : Fin K → ℝ => x i) - fun _ => net.fixedPressure i)
    exact (continuous_apply i).sub continuous_const
  · simp only [residual, if_neg hi, partOut, outflow]
    apply Continuous.add _ continuous_const
    apply continuous_finsetSum
    intro e _
    apply Continuous.const_mul
    apply continuous_signedRoot.comp
    unfold potential cngaPotential pressureAt
    fun_prop

noncomputable def clipped (R a : ℝ) : ℝ := max (-R) (min R a)

lemma clipped_bounds {R : ℝ} (hR : 0 ≤ R) (a : ℝ) : |clipped R a| ≤ R := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clipped_pos_residual {R x f : ℝ} (hR : 0 < R) (hx : x = clipped R (x-f))
    (h : 0 < x) : f ≤ 0 := by
  unfold clipped at hx
  have hc : -R ≤ min R (x-f) := by
    by_contra! he
    rw [max_eq_left he.le] at hx
    linarith
  rw [max_eq_right hc] at hx
  linarith [min_le_right R (x-f)]

lemma clipped_neg_residual {R x f : ℝ} (hR : 0 < R) (hx : x = clipped R (x-f))
    (h : x < 0) : 0 ≤ f := by
  have hm : min R (x-f) = x-f := by
    apply min_eq_right
    by_contra! hc
    unfold clipped at hx
    rw [min_eq_left hc.le, max_eq_right (by linarith)] at hx
    linarith
  unfold clipped at hx
  rw [hm] at hx
  linarith [le_max_right (-R) (x-f)]

lemma clipped_interior {R x f : ℝ} (hx : x = clipped R (x-f)) (h : |x| < R) : f = 0 := by
  rw [abs_lt] at h
  have h1 : -R ≤ min R (x-f) := by
    by_contra! hc
    rw [clipped, max_eq_left hc.le] at hx
    linarith [h.1]
  have h2 : x-f ≤ R := by
    by_contra! hc
    rw [clipped, min_eq_left hc.le, max_eq_right (by linarith [h.1, h.2])] at hx
    linarith [h.2]
  rw [clipped, max_eq_right h1, min_eq_right h2] at hx
  linarith

-- Divide potentials by the cube of the radius before taking the signed square root.
lemma lead_limit (net : Network V P C K) {x : ℕ → Fin K → ℝ} {R : ℕ → ℝ}
    {z : Fin K → ℝ} (hR : ∀ m, 0 < R m) (htop : Tendsto R atTop atTop)
    (hz : Tendsto (fun m i => x m i / R m) atTop (𝓝 z)) (e : Fin P) :
    Tendsto (fun m => pipeAt net (x m) e / Real.sqrt (R m ^ 3)) atTop
      (𝓝 (leadingFlow net z e)) := by
  let u (m : ℕ) (i : Fin K) := x m i / R m
  have hu (v : Fin V) : Tendsto (fun m => pressureAt net (u m) v) atTop
      (𝓝 (pressureAt net z v)) :=
    tendsto_const_nhds.mul (((continuous_apply (net.part v)).tendsto z).comp hz)
  have hp (v : Fin V) : Tendsto (fun m => potential (pressureAt net (x m) v) / R m ^ 3)
      atTop (𝓝 (leadingPotential net z v)) := by
    have hsmall : Tendsto (fun m => (R m)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp htop
    have hscaled (m : ℕ) : potential (pressureAt net (x m) v) / R m ^ 3 =
        leadingPotential net (u m) v +
          (1003 / 1000 : ℝ) * pressureAt net (u m) v ^ 2 / 2 * (R m)⁻¹ := by
      unfold potential cngaPotential leadingPotential pressureAt u
      field_simp [(hR m).ne']
      ring
    simp_rw [hscaled]
    have hlead : Tendsto (fun m => leadingPotential net (u m) v) atTop
        (𝓝 (leadingPotential net z v)) :=
      (tendsto_const_nhds.mul ((hu v).pow 3)).div_const 3
    simpa only [mul_zero, add_zero] using
      hlead.add (((tendsto_const_nhds.mul ((hu v).pow 2)).div_const 2).mul hsmall)
  have heq (m : ℕ) :
      pipeAt net (x m) e / Real.sqrt (R m ^ 3) =
        signedRoot (((potential (pressureAt net (x m) (net.pipeSource e)) / R m ^ 3) -
          (potential (pressureAt net (x m) (net.pipeTarget e)) / R m ^ 3)) / net.resistance e) := by
    rw [pipeAt]
    have hr : 0 < R m ^ 3 := pow_pos (hR m) _
    rw [div_eq_iff (Real.sqrt_pos.mpr hr).ne', mul_comm, ← signedRoot_smul hr]
    congr 1
    field_simp [(hR m).ne', (net.resistance_pos e).ne']
  simp_rw [heq]
  exact (continuous_signedRoot.tendsto _).comp
    (((hp (net.pipeSource e)).sub (hp (net.pipeTarget e))).div_const _)

lemma component_out_div (net : Network V P C K) (F : Fin P → ℝ) (a : ℝ) (i : Fin K) :
    partOut net (fun e => F e / a) i = partOut net F i / a := by
  simp only [partOut, outflow, Finset.sum_div, mul_div_assoc]

-- Clipped fixed points on expanding boxes would have a nonzero normalized limit
-- if every box failed to supply a zero of the residual.
lemma reduced_exists
    (cubeFix : ∀ (n : ℕ) (R : ℝ), 0 < R →
      ∀ F : (Fin n → ℝ) → Fin n → ℝ, Continuous F →
        (∀ x i, |F x i| ≤ R) → ∃ x, F x = x)
    (net : Network V P C K) : ∃ x, ∀ i, residual net x i = 0 := by
  classical
  by_contra! hnone
  let R (m : ℕ) : ℝ := (m : ℝ) + 1
  have hrp (m : ℕ) : 0 < R m := by unfold R; positivity
  have htop : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  let mapAt (m : ℕ) (x : Fin K → ℝ) (i : Fin K) :=
    clipped (R m) (x i - residual net x i)
  have hcont (m : ℕ) : Continuous (mapAt m) := by
    refine continuous_pi fun i => ?_
    change Continuous (fun x : Fin K → ℝ =>
      max (-R m) (min (R m) (x i - residual net x i)))
    have hres : Continuous (fun x : Fin K → ℝ => residual net x i) :=
      (continuous_apply i).comp (continuous_residual net)
    exact continuous_const.max
      (continuous_const.min ((continuous_apply i).sub hres))
  choose x hx using fun m => cubeFix K (R m) (hrp m) (mapAt m) (hcont m)
    (fun y i => clipped_bounds (hrp m).le (y i - residual net y i))
  have hxclip (m : ℕ) (i : Fin K) :
      x m i = clipped (R m) (x m i - residual net (x m) i) :=
    (congrFun (hx m) i).symm
  have habs (m : ℕ) (i : Fin K) : |x m i| ≤ R m := by
    rw [hxclip m i]
    exact clipped_bounds (hrp m).le _
  have hxedge (m : ℕ) : ∃ i, |x m i| = R m := by
    obtain ⟨i, hi⟩ := hnone (x m)
    exact ⟨i, le_antisymm (habs m i) (le_of_not_gt
      (fun h => hi (clipped_interior (hxclip m i) h)))⟩
  let u (m : ℕ) (i : Fin K) := x m i / R m
  have husphere (m : ℕ) : u m ∈ Metric.sphere (0 : Fin K → ℝ) 1 := by
    change dist (u m) 0 = 1
    rw [dist_zero_right]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      intro i
      change ‖x m i / R m‖ ≤ 1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hrp m), div_le_iff₀ (hrp m), one_mul]
      exact habs m i
    · obtain ⟨i, hi⟩ := hxedge m
      have hnorm : ‖u m i‖ = 1 := by
        change ‖x m i / R m‖ = 1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (hrp m), hi, div_self (hrp m).ne']
      rw [← hnorm]
      exact norm_le_pi_norm (u m) i
  obtain ⟨z, hzSphere, σ, hσ, hz⟩ := (isCompact_sphere (0 : Fin K → ℝ) 1).tendsto_subseq husphere
  have hRσ : Tendsto (R ∘ σ) atTop atTop := htop.comp hσ.tendsto_atTop
  have hcoord (i : Fin K) : Tendsto (fun m => u (σ m) i) atTop (𝓝 (z i)) :=
    ((continuous_apply i).tendsto z).comp hz
  have hfixed (i : Fin K) (hi : net.fixed i = true) : z i = 0 := by
    have hevent : (fun m => u (σ m) i) =ᶠ[atTop]
        (fun m => net.fixedPressure i / R (σ m)) := by
      filter_upwards [hRσ.eventually_ge_atTop |net.fixedPressure i|] with m hm
      change |net.fixedPressure i| ≤ R (σ m) at hm
      have h := hxclip (σ m) i
      simp only [residual, if_pos hi] at h
      rw [show x (σ m) i - (x (σ m) i - net.fixedPressure i) =
          net.fixedPressure i by ring] at h
      rw [clipped, min_eq_right (abs_le.mp hm).2, max_eq_right (abs_le.mp hm).1] at h
      exact congrArg (fun t : ℝ => t / R (σ m)) h
    have hsmall : Tendsto (fun m => net.fixedPressure i / R (σ m)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hRσ)
    exact tendsto_nhds_unique (hcoord i) (hsmall.congr' hevent.symm)
  let sc (m : ℕ) := Real.sqrt (R (σ m) ^ 3)
  have hsc (m : ℕ) : 0 < sc m := Real.sqrt_pos.mpr (pow_pos (hrp _) _)
  have hsc_top : Tendsto sc atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hRσ)
  have hflow (e : Fin P) :
      Tendsto (fun m => pipeAt net (x (σ m)) e / sc m) atTop (𝓝 (leadingFlow net z e)) :=
    lead_limit net (x := x ∘ σ) (R := R ∘ σ) (fun m => hrp _) hRσ hz e
  have hout (i : Fin K) : Tendsto
      (fun m => partOut net (pipeAt net (x (σ m))) i / sc m) atTop
      (𝓝 (partOut net (leadingFlow net z) i)) := by
    simp_rw [← component_out_div]
    unfold partOut outflow
    exact tendsto_finsetSum _ fun e _ => tendsto_const_nhds.mul (hflow e)
  have hload (i : Fin K) : Tendsto (fun m => -load net i / sc m) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsc_top)
  have hfree (i : Fin K) (hi : z i ≠ 0) : net.fixed i ≠ true :=
    fun h => hi (hfixed i h)
  have hpos (i : Fin K) (hi : 0 < z i) : partOut net (leadingFlow net z) i ≤ 0 := by
    refine le_of_tendsto_of_tendsto (hout i) (hload i) ?_
    filter_upwards [(hcoord i).eventually (Ioi_mem_nhds hi)] with m hm
    have hxp : 0 < x (σ m) i := by
      simpa only [u, zero_mul] using (lt_div_iff₀ (hrp (σ m))).mp hm
    have h := clipped_pos_residual (hrp (σ m)) (hxclip (σ m) i) hxp
    simp only [residual, if_neg (hfree i hi.ne')] at h
    apply div_le_div_of_nonneg_right _ (hsc m).le
    linarith
  have hneg (i : Fin K) (hi : z i < 0) : 0 ≤ partOut net (leadingFlow net z) i := by
    refine le_of_tendsto_of_tendsto (hload i) (hout i) ?_
    filter_upwards [(hcoord i).eventually (Iio_mem_nhds hi)] with m hm
    have hxn : x (σ m) i < 0 := by
      simpa only [u, zero_mul] using (div_lt_iff₀ (hrp (σ m))).mp hm
    have h := clipped_neg_residual (hrp (σ m)) (hxclip (σ m) i) hxn
    simp only [residual, if_neg (hfree i hi.ne)] at h
    apply div_le_div_of_nonneg_right _ (hsc m).le
    linarith
  have hle := no_positive_leading net z hfixed hpos
  have hge := no_positive_leading net (-z) (fun i hi => by simp [hfixed i hi])
    (fun i hi => by
      rw [partOut_leading_neg]
      exact neg_nonpos.mpr (hneg i (neg_pos.mp hi)))
  have hzero : z = 0 := funext fun i => le_antisymm (hle i) (neg_nonpos.mp (hge i))
  simp [hzero] at hzSphere

end OMA.X_arxiv_2309_04494

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_04494.main := by
  open OMA.X_arxiv_2309_04494 in
  intro V P C K net
  obtain ⟨x, hx⟩ := reduced_exists cubeFix net
  apply extend_balance net x
  · intro i hi
    simpa only [OMA.X_arxiv_2309_04494.residual, if_pos hi, sub_eq_zero] using hx i
  · intro i hi
    simpa [OMA.X_arxiv_2309_04494.residual, hi] using hx i
