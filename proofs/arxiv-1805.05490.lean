import OMAStatements.S_arxiv_1805_05490

/-!
The Tait graph is the periodic square lattice with a cycle attached at one
corner of each square face. The cycle contributes one new face of degree
1024 and enlarges the surrounding face to degree 1028. All intermediate
vertices have degree two. Each crossing has four distinct incident medial
regions in the periodic lift.

The dimer matrix is block upper triangular. The two-by-two block is the
square lattice matrix, and the cycle block has determinant of modulus 1024.
A uniform bound on the determinant gives the required upper bound on the
Mahler measure. Lower bounds on the two large bipyramid volumes give the
strict reverse inequality.
-/

namespace BipyramidProof

open OMA.S_arxiv_1805_05490

abbrev V (N : ℕ) := Option (Fin N)
abbrev E (N : ℕ) := Fin 2 ⊕ Fin (N + 1)
abbrev D (N : ℕ) := Dart (E N)

def core {N : ℕ} (i : Fin 2) (negative : Bool) : D N := (.inl i, negative)
def cycle {N : ℕ} (i : Fin (N + 1)) (negative : Bool) : D N := (.inr i, negative)

def start {N : ℕ} : D N → V N
  | (.inl _, _) => none
  | (.inr j, false) => if h : j.val = 0 then none else some ⟨j.val - 1, by omega⟩
  | (.inr j, true) => if h : j.val < N then some ⟨j.val, h⟩ else none

def isInner {N : ℕ} : D N → Bool
  | (.inr _, false) => true
  | _ => false

def edgeShift {N : ℕ} : E N → Period
  | .inl i => if i = 0 then (1, 0) else (0, 1)
  | .inr _ => 0

def sourcePosition {N : ℕ} : D N → Period
  | (.inl i, false) => if i = 0 then (0, 0) else (1, 0)
  | (.inl i, true) => if i = 0 then (1, 1) else (0, 1)
  | (.inr _, _) => 0

def faceEncode {N : ℕ} : D N → Fin (N + 5) ⊕ Fin (N + 1)
  | (.inl i, b) => .inl ⟨i.val + if b then 2 else 0, by
      cases b <;> simp <;> omega⟩
  | (.inr i, false) => .inr i
  | (.inr i, true) => .inl ⟨N + 4 - i.val, by omega⟩

def faceDecode {N : ℕ} : Fin (N + 5) ⊕ Fin (N + 1) → D N
  | .inl j => if h : j.val < 4 then core ⟨j.val % 2, by omega⟩ (decide (2 ≤ j.val))
      else cycle ⟨N + 4 - j.val, by omega⟩ true
  | .inr j => cycle j false

lemma finite_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have hi := i.isLt
  rcases Nat.eq_zero_or_pos i.val with hz | hp
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by omega))

def faceCode (N : ℕ) : D N ≃ Fin (N + 5) ⊕ Fin (N + 1) where
  toFun := faceEncode
  invFun := faceDecode
  left_inv := by
    rintro ⟨e, b⟩
    cases e with
    | inl i =>
      rcases finite_two_cases i with rfl | rfl <;> cases b <;>
        norm_num [faceDecode, faceEncode, core]
    | inr i =>
      cases b with
      | false => rfl
      | true =>
        simp [faceEncode, faceDecode, cycle, dif_neg (show ¬ N + 4 - i.val < 4 by omega)]
        apply Fin.ext
        simp
        omega
  right_inv := by
    rintro (j | j)
    · by_cases hj : j.val < 4
      · simp [faceDecode, faceEncode, hj, core]
        apply Fin.ext
        simp
        split <;> omega
      · simp [faceDecode, faceEncode, hj, cycle]
        apply Fin.ext
        simp
        omega
    · rfl

def rotateFaces (N : ℕ) : Equiv.Perm (D N) :=
  (faceCode N).trans (Equiv.sumCongr (finRotate (N + 5)) (finRotate (N + 1))) |>.trans
    (faceCode N).symm

abbrev decoratedGrid (N : ℕ) : PeriodicMap (V N) (E N) Bool :=
  ⟨start, isInner, rotateFaces N, edgeShift, sourcePosition⟩

lemma rotateSmall {N k : ℕ} (h : k < N + 4) :
    finRotate (N + 5) ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ :=
  finRotate_of_lt h

lemma next_core_00 (N : ℕ) : (decoratedGrid N).next (core 0 false) = core 1 false := by
  change faceDecode (.inl (finRotate (N + 5) ⟨0, by omega⟩)) = _
  rw [rotateSmall (by omega)]
  rfl

lemma next_core_10 (N : ℕ) : (decoratedGrid N).next (core 1 false) = core 0 true := by
  change faceDecode (.inl (finRotate (N + 5) ⟨1, by omega⟩)) = _
  rw [rotateSmall (by omega)]
  norm_num [faceDecode, core]

lemma next_core_01 (N : ℕ) : (decoratedGrid N).next (core 0 true) = core 1 true := by
  change faceDecode (.inl (finRotate (N + 5) ⟨2, by omega⟩)) = _
  rw [rotateSmall (by omega)]
  norm_num [faceDecode, core]

lemma next_core_11 (N : ℕ) :
    (decoratedGrid N).next (core 1 true) = cycle (Fin.last N) true := by
  change faceDecode (.inl (finRotate (N + 5) ⟨3, by omega⟩)) = _
  rw [rotateSmall (by omega)]
  simp [faceDecode, cycle, Fin.ext_iff]

lemma next_cycle_pos {N : ℕ} (i : Fin (N + 1)) :
    (decoratedGrid N).next (cycle i false) = cycle (finRotate (N + 1) i) false := rfl

lemma next_cycle_neg_zero (N : ℕ) :
    (decoratedGrid N).next (cycle 0 true) = core 0 false := by
  change faceDecode (.inl (finRotate (N + 5) ⟨N + 4, by omega⟩)) = _
  rw [finRotate_last']
  rfl

lemma next_cycle_neg_pos {N : ℕ} (i : Fin (N + 1)) (hi : 0 < i.val) :
    (decoratedGrid N).next (cycle i true) = cycle ⟨i.val - 1, by omega⟩ true := by
  change faceDecode (.inl (finRotate (N + 5) ⟨N + 4 - i.val, by omega⟩)) = _
  rw [rotateSmall (by omega)]
  have hr : ¬ N + 4 - (i : ℕ) + 1 < 4 := by omega
  rw [faceDecode, dif_neg hr]
  have hi' := i.isLt
  apply congrArg (fun j => cycle j true)
  apply Fin.ext
  change N + 4 - (N + 4 - i.val + 1) = i.val - 1
  omega

end BipyramidProof

namespace BipyramidProof

open OMA.S_arxiv_1805_05490

lemma turn_sides {N : ℕ} (d : D N) :
    let G := decoratedGrid N
    G.vertex (G.next d) = G.vertex (OMA.S_arxiv_1805_05490.flip d) ∧
    G.face (G.next d) = G.face d ∧
    G.facePosition (G.next d) = G.facePosition d + G.step d := by
  change start ((decoratedGrid N).next d) = start (OMA.S_arxiv_1805_05490.flip d) ∧
    isInner ((decoratedGrid N).next d) = isInner d ∧
    sourcePosition ((decoratedGrid N).next d) = sourcePosition d + (decoratedGrid N).step d
  rcases d with ⟨e, b⟩
  cases e with
  | inl i =>
    rcases finite_two_cases i with rfl | rfl <;> cases b
    · rw [show (decoratedGrid N).next (.inl 0, false) = core 1 false from next_core_00 N]
      exact ⟨rfl, rfl, rfl⟩
    · rw [show (decoratedGrid N).next (.inl 0, true) = core 1 true from next_core_01 N]
      exact ⟨rfl, rfl, rfl⟩
    · rw [show (decoratedGrid N).next (.inl 1, false) = core 0 true from next_core_10 N]
      exact ⟨rfl, rfl, rfl⟩
    · rw [show (decoratedGrid N).next (.inl 1, true) = cycle (Fin.last N) true from next_core_11 N]
      simp [cycle, start, isInner, sourcePosition, PeriodicMap.step, edgeShift, OMA.S_arxiv_1805_05490.flip]
      rfl
  | inr i =>
    cases b with
    | false =>
      rw [show (decoratedGrid N).next (.inr i, false) = cycle (finRotate (N + 1) i) false from
        next_cycle_pos i]
      by_cases hi : i.val < N
      · obtain ⟨j, hj⟩ := i
        rw [finRotate_of_lt hi]
        simp [cycle, start, isInner, sourcePosition, PeriodicMap.step,
          edgeShift, OMA.S_arxiv_1805_05490.flip, hi]
      · have hlast : i = Fin.last N := Fin.ext (by have := i.isLt; simp; omega)
        subst i
        rw [finRotate_last]
        simp [cycle, start, isInner, sourcePosition, PeriodicMap.step, edgeShift, OMA.S_arxiv_1805_05490.flip]
    | true =>
      by_cases hi : i.val = 0
      · have h0 : i = 0 := Fin.ext hi
        subst i
        rw [show (decoratedGrid N).next (.inr 0, true) = core 0 false from next_cycle_neg_zero N]
        simp [core, start, isInner, sourcePosition, PeriodicMap.step, edgeShift, OMA.S_arxiv_1805_05490.flip]
      · have hi' : 0 < i.val := Nat.pos_of_ne_zero hi
        rw [show (decoratedGrid N).next (.inr i, true) = cycle ⟨i.val - 1, by omega⟩ true from
          next_cycle_neg_pos i hi']
        simp [cycle, start, isInner, sourcePosition, PeriodicMap.step,
          edgeShift, OMA.S_arxiv_1805_05490.flip, hi, show i.val - 1 < N by omega]

lemma finRotate_transitive {n : ℕ} [NeZero n] (i j : Fin n) :
    ∃ k : ℕ, (finRotate n)^[k] i = j := by
  refine ⟨(j - i).val, ?_⟩
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_comm, sub_add_cancel]

lemma faceCode_iterate (N k : ℕ) (d : D N) :
    faceEncode ((decoratedGrid N).next^[k] d) =
      (faceEncode d).map ((finRotate (N + 5))^[k]) ((finRotate (N + 1))^[k]) := by
  induction k with
  | zero => cases hd : faceEncode d <;> simp [hd]
  | succ k hk =>
    rw [Function.iterate_succ_apply']
    have he : faceEncode ((decoratedGrid N).next ((decoratedGrid N).next^[k] d)) =
        (faceEncode ((decoratedGrid N).next^[k] d)).map (finRotate (N + 5)) (finRotate (N + 1)) :=
      (faceCode N).apply_symm_apply _
    rw [he, hk]
    cases hd : faceEncode d <;>
      simp only [Sum.map_inl, Sum.map_inr, Function.iterate_succ_apply']

lemma face_of_encode {N : ℕ} (d : D N) :
    isInner d = (faceEncode d).isRight := by
  rcases d with ⟨e, b⟩
  cases e <;> cases b <;> rfl

lemma one_face_cycle {N : ℕ} (d e : D N) (h : isInner d = isInner e) :
    ∃ k : ℕ, (decoratedGrid N).next^[k] d = e := by
  rw [face_of_encode, face_of_encode] at h
  cases hd : faceEncode d with
  | inl i =>
    cases he : faceEncode e with
    | inr j => simp [hd, he] at h
    | inl j =>
      obtain ⟨k, hk⟩ := finRotate_transitive i j
      refine ⟨k, (faceCode N).injective ?_⟩
      change faceEncode _ = faceEncode e
      rw [faceCode_iterate, hd, he, Sum.map_inl, hk]
  | inr i =>
    cases he : faceEncode e with
    | inl j => simp [hd, he] at h
    | inr j =>
      obtain ⟨k, hk⟩ := finRotate_transitive i j
      refine ⟨k, (faceCode N).injective ?_⟩
      change faceEncode _ = faceEncode e
      rw [faceCode_iterate, hd, he, Sum.map_inr, hk]

def vertexTurn (N : ℕ) : D N → D N := (decoratedGrid N).next ∘ OMA.S_arxiv_1805_05490.flip

def sixAround (N : ℕ) : Fin 6 → D N :=
  ![core 0 false, core 1 true, core 0 true, core 1 false, cycle (Fin.last N) true, cycle 0 false]

lemma vertex_core_turn (N : ℕ) (i : Fin 6) :
    vertexTurn N (sixAround N i) = sixAround N (finRotate 6 i) := by
  fin_cases i
  · exact next_core_01 N
  · exact next_core_10 N
  · exact next_core_00 N
  · exact next_core_11 N
  · change (decoratedGrid N).next (cycle (Fin.last N) false) = cycle 0 false
    rw [next_cycle_pos, finRotate_last]
  · change (decoratedGrid N).next (cycle 0 true) = core 0 false
    rw [next_cycle_neg_zero]

lemma vertex_core_enum {N : ℕ} {d : D N} (h : start d = none) :
    ∃ i : Fin 6, sixAround N i = d := by
  rcases d with ⟨e, b⟩
  cases e with
  | inl i =>
    rcases finite_two_cases i with rfl | rfl <;> cases b
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
  | inr i =>
    cases b with
    | false =>
      have hi : i.val = 0 := by simpa [start] using h
      have he : i = 0 := Fin.ext hi
      subst i
      exact ⟨5, rfl⟩
    | true =>
      have hi : ¬ i.val < N := by simpa [start] using h
      have he : i = Fin.last N := Fin.ext (by have := i.isLt; simp; omega)
      subst i
      exact ⟨4, rfl⟩

lemma interior_enum {N : ℕ} {d : D N} {v : Fin N} (h : start d = some v) :
    d = cycle v.castSucc true ∨ d = cycle v.succ false := by
  rcases d with ⟨e, b⟩
  cases e with
  | inl i => simp [start] at h
  | inr i =>
    cases b with
    | false =>
      right
      have hi : i.val ≠ 0 := by intro hh; simp [start, hh] at h
      simp [start, hi] at h
      have hp := congrArg Fin.val h
      have he : i = v.succ := Fin.ext (by simp at hp ⊢; omega)
      simp [cycle, he]
    | true =>
      left
      have hi : i.val < N := by by_contra hh; simp [start, hh] at h
      simp [start, hi] at h
      have hp := congrArg Fin.val h
      have he : i = v.castSucc := Fin.ext (by simpa using hp)
      simp [cycle, he]

lemma vertex_interior_turn {N : ℕ} (v : Fin N) :
    vertexTurn N (cycle v.castSucc true) = cycle v.succ false ∧
      vertexTurn N (cycle v.succ false) = cycle v.castSucc true := by
  constructor
  · change (decoratedGrid N).next (cycle v.castSucc false) = _
    rw [next_cycle_pos]
    obtain ⟨j, hj⟩ := v
    rw [show finRotate (N + 1) (Fin.castSucc ⟨j, hj⟩) = ⟨j + 1, by omega⟩ from
      finRotate_of_lt hj]
    rfl
  · change (decoratedGrid N).next (cycle v.succ true) = _
    rw [next_cycle_neg_pos _ (by simp)]
    simp [cycle, Fin.ext_iff]

lemma one_vertex_cycle {N : ℕ} (d e : D N) (h : start d = start e) :
    ∃ k : ℕ, (vertexTurn N)^[k] d = e := by
  cases hds : start d with
  | none =>
    obtain ⟨i, rfl⟩ := vertex_core_enum hds
    obtain ⟨j, rfl⟩ := vertex_core_enum (h.symm.trans hds)
    obtain ⟨k, hk⟩ := finRotate_transitive i j
    refine ⟨k, ?_⟩
    have hsemi : Function.Semiconj (sixAround N) (finRotate 6) (vertexTurn N) :=
      fun a => (vertex_core_turn N a).symm
    exact ((hsemi.iterate_right k i).symm.trans (congrArg (sixAround N) hk))
  | some v =>
    rcases interior_enum hds with rfl | rfl <;>
      rcases interior_enum (h.symm.trans hds) with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, (vertex_interior_turn v).1⟩
    · exact ⟨1, (vertex_interior_turn v).2⟩
    · exact ⟨0, rfl⟩

end BipyramidProof

namespace BipyramidProof

open OMA.S_arxiv_1805_05490
open Relation

lemma lift_edge_symm {V E F : Type} (G : PeriodicMap V E F) :
    Std.Symm G.liftEdge := by
  constructor
  intro a b h
  rcases h with ⟨⟨edge, flag⟩, p, rfl, rfl⟩
  refine ⟨OMA.S_arxiv_1805_05490.flip (edge, flag), p + G.step (edge, flag), rfl, ?_⟩
  cases flag <;> simp [OMA.S_arxiv_1805_05490.flip, PeriodicMap.step, add_assoc]

lemma grid_steps (N : ℕ) (a b : ℤ) :
    let R := (decoratedGrid N).liftEdge
    R (none, a, b) (none, a + 1, b) ∧ R (none, a, b) (none, a - 1, b) ∧
    R (none, a, b) (none, a, b + 1) ∧ R (none, a, b) (none, a, b - 1) := by
  refine ⟨⟨core 0 false, (a, b), rfl, ?_⟩, ⟨core 0 true, (a, b), rfl, ?_⟩,
    ⟨core 1 false, (a, b), rfl, ?_⟩, ⟨core 1 true, (a, b), rfl, ?_⟩⟩ <;>
    simp [core, start, OMA.S_arxiv_1805_05490.flip, PeriodicMap.step, edgeShift, sub_eq_add_neg]

lemma grid_reachable (N : ℕ) (a b : ℤ) :
    ReflTransGen (decoratedGrid N).liftEdge (none, 0) (none, a, b) := by
  have hx (a : ℤ) : ReflTransGen (decoratedGrid N).liftEdge (none, 0) (none, a, 0) := by
    induction a using Int.induction_on with
    | zero => exact .refl
    | succ x hx => exact hx.tail (grid_steps N x 0).1
    | pred x hx => exact hx.tail (grid_steps N (-x) 0).2.1
  induction b using Int.induction_on with
  | zero => exact hx a
  | succ y hy => exact hy.tail (grid_steps N a y).2.2.1
  | pred y hy => exact hy.tail (grid_steps N a (-y)).2.2.2

lemma cycle_reachable {N : ℕ} (p : Period) (i : Fin N) :
    ReflTransGen (decoratedGrid N).liftEdge (none, p) (some i, p) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ N =>
    induction i using Fin.induction with
    | zero =>
      refine .single ⟨cycle 0 false, p, rfl, ?_⟩
      simp [cycle, start, OMA.S_arxiv_1805_05490.flip, PeriodicMap.step, edgeShift]
    | succ i ih =>
      refine ih.tail ⟨cycle i.succ.castSucc false, p, ?_, ?_⟩
      · simp [cycle, start, Fin.castSucc, Fin.ext_iff]
      · simp [cycle, start, OMA.S_arxiv_1805_05490.flip, PeriodicMap.step,
          edgeShift, Fin.castSucc, Fin.ext_iff, i.isLt]

lemma decorated_connected (N : ℕ) (a b : V N × Period) :
    ReflTransGen (decoratedGrid N).liftEdge a b := by
  have h (a : V N × Period) : ReflTransGen (decoratedGrid N).liftEdge (none, 0) a := by
    rcases a with ⟨v, x, y⟩
    cases v with
    | none => exact grid_reachable N x y
    | some i => exact (grid_reachable N x y).trans (cycle_reachable _ i)
  let : Std.Symm (decoratedGrid N).liftEdge := lift_edge_symm _
  exact (symm (h a)).trans (h b)

lemma decorated_reduced (N : ℕ) (hN : 0 < N) (e : E N) :
    let G := decoratedGrid N
    (G.vertex (e, false), (0 : Period)) ≠ (G.vertex (e, true), G.displacement e) ∧
      (G.face (e, false), -G.facePosition (e, false)) ≠
        (G.face (e, true), G.displacement e - G.facePosition (e, true)) := by
  cases e with
  | inl i =>
    rcases finite_two_cases i with rfl | rfl <;>
      norm_num [decoratedGrid, start, isInner, sourcePosition, edgeShift, Prod.mk.injEq]
    · intro h
      have h' : (0 : ℤ) = 1 := congrArg Prod.fst h
      omega
    · intro h
      have h' : (0 : ℤ) = 1 := congrArg Prod.snd h
      omega
  | inr i =>
    constructor
    · intro h
      have hv := congrArg Prod.fst h
      change start (cycle i false) = start (cycle i true) at hv
      by_cases hi : i.val = 0
      · simp [start, cycle, hi, hN] at hv
      · by_cases hj : i.val < N
        · simp [start, cycle, hi, hj, Fin.ext_iff] at hv
          omega
        · simp [start, cycle, hi, hj] at hv
    · simp [isInner]

lemma decorated_valid (N : ℕ) (hN : 0 < N) : (decoratedGrid N).Valid := by
  refine ⟨?_, ?_, (rotateFaces N).bijective, turn_sides,
    one_face_cycle, one_vertex_cycle, ?_, decorated_connected N, decorated_reduced N hN⟩
  · intro v
    cases v with
    | none => exact ⟨core 0 false, rfl⟩
    | some i => exact ⟨cycle i.castSucc true, by simp [start, cycle, i.isLt]⟩
  · intro b
    cases b with
    | false => exact ⟨core 0 false, rfl⟩
    | true => exact ⟨cycle 0 false, rfl⟩
  · simp
    omega

end BipyramidProof

namespace BipyramidProof

open OMA.S_arxiv_1805_05490 MeasureTheory Set
open scoped BigOperators

def rowEncode {N : ℕ} : E N → V N ⊕ Bool
  | .inl i => if i = 0 then .inl none else .inr false
  | .inr i => if h : i.val < N then .inl (some ⟨i.val, h⟩) else .inr true

def rowDecode {N : ℕ} : V N ⊕ Bool → E N
  | .inl none => .inl 0
  | .inl (some i) => .inr i.castSucc
  | .inr false => .inl 1
  | .inr true => .inr (Fin.last N)

def rowIndex (N : ℕ) : E N ≃ V N ⊕ Bool where
  toFun := rowEncode
  invFun := rowDecode
  left_inv := by
    rintro (i | j)
    · rcases finite_two_cases i with rfl | rfl <;> rfl
    · by_cases hj : j.val < N
      · simp [rowEncode, rowDecode, hj]
      · simp [rowEncode, rowDecode, hj, Fin.ext_iff]
        have := j.isLt
        omega
  right_inv := by
    rintro (v | b)
    · cases v with
      | none => rfl
      | some i => simp [rowDecode, rowEncode, i.isLt]
    · cases b <;> simp [rowEncode, rowDecode]

lemma phase_zero (x : ℝ × ℝ) : phase x 0 = 1 := by simp [phase]

lemma norm_phase (x : ℝ × ℝ) (a : Period) : ‖phase x a‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

open Matrix

noncomputable def decoratedMatrix (N : ℕ) (x : ℝ × ℝ) : Matrix (E N) (E N) ℂ :=
  Matrix.of fun i j => (decoratedGrid N).overlay x (rowIndex N i) j

noncomputable def cycleBlock (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun i j => if i.val < N then (if j.val = i.val + 1 then 1 else 0) -
    (if j = i then 1 else 0) else 1

noncomputable def coreBlock (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 - phase x (-1, 0), 1 - phase x (0, -1);
    1 - phase x (0, 1), phase x (1, 0) - 1]

noncomputable def connectorBlock (N : ℕ) (x : ℝ × ℝ) :
    Matrix (Fin 2) (Fin (N + 1)) ℂ :=
  fun i j => decoratedMatrix N x (.inl i) (.inr j)

lemma decorator_blocks (N : ℕ) (x : ℝ × ℝ) :
    decoratedMatrix N x = fromBlocks (coreBlock x)
      (connectorBlock N x) 0 (cycleBlock N) := by
  classical
  apply Matrix.ext
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rcases finite_two_cases i with rfl | rfl <;>
        rcases finite_two_cases j with rfl | rfl <;>
        simp [Matrix.fromBlocks, decoratedMatrix, coreBlock, PeriodicMap.overlay, rowIndex, rowEncode,
          start, sourcePosition, isInner, edgeShift, phase_zero, show ((0, 0) : Period) = 0 from rfl]
    | inr j => rfl
  | inr i =>
    by_cases hi : i.val < N
    · have hi' : (rowIndex N) (.inr i) = Sum.inl (some (⟨i.val, hi⟩ : Fin N)) := by
        simp [rowIndex, rowEncode, hi]
      cases j with
      | inl j => simp [Matrix.fromBlocks, decoratedMatrix, PeriodicMap.overlay, hi', start]
      | inr j =>
        have h₁ : (start (cycle j false) = some (⟨i.val, hi⟩ : Fin N)) ↔ j.val = i.val + 1 := by
          by_cases hj : j.val = 0
          · simp [start, cycle, hj]
          · simp [start, cycle, hj, Fin.ext_iff]
            omega
        have h₂ : (start (cycle j true) = some (⟨i.val, hi⟩ : Fin N)) ↔ j = i := by
          by_cases hj : j.val < N
          · simp [start, cycle, hj, Fin.ext_iff]
          · have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
            simp [start, cycle, hj, hji]
        change (decoratedGrid N).overlay x (rowIndex N (.inr i)) (.inr j) = cycleBlock N i j
        simp only [hi', PeriodicMap.overlay, cycleBlock, hi, if_pos, edgeShift,
          neg_zero, phase_zero]
        simp only [show (start (.inr j, false) = some (⟨i.val, hi⟩ : Fin N)) ↔ _ from h₁,
          show (start (.inr j, true) = some (⟨i.val, hi⟩ : Fin N)) ↔ _ from h₂]
    · have hi' : (rowIndex N) (.inr i) = Sum.inr true := by simp [rowIndex, rowEncode, hi]
      cases j with
      | inl j => simp [Matrix.fromBlocks, decoratedMatrix, PeriodicMap.overlay, hi', isInner]
      | inr j => simp [Matrix.fromBlocks, decoratedMatrix, PeriodicMap.overlay, hi', isInner,
          sourcePosition, phase_zero, cycleBlock, hi]

lemma norm_coreBlock (x : ℝ × ℝ) : ‖(coreBlock x).det‖ ≤ 8 := by
  have h (p : Period) : ‖(1 : ℂ) - phase x p‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans_eq (by norm_num [norm_phase])
  have h' (p : Period) : ‖phase x p - (1 : ℂ)‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans_eq (by norm_num [norm_phase])
  rw [coreBlock, det_fin_two_of]
  calc
    _ ≤ ‖(1 - phase x (-1, 0)) * (phase x (1, 0) - 1)‖ +
        ‖(1 - phase x (0, -1)) * (1 - phase x (0, 1))‖ := norm_sub_le _ _
    _ ≤ _ := by
      simp only [norm_mul]
      calc
        _ ≤ 2 * 2 + 2 * 2 := add_le_add
          (mul_le_mul (h _) (h' _) (norm_nonneg _) (by norm_num))
          (mul_le_mul (h _) (h _) (norm_nonneg _) (by norm_num))
        _ = _ := by norm_num

noncomputable def prefixMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun i j => if i ≤ j then 1 else 0

lemma prefix_det (N : ℕ) : (prefixMatrix N).det = 1 := by
  have h : (prefixMatrix N).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [prefixMatrix, not_le_of_gt hij]
  rw [det_of_isUpperTriangular h]
  simp [prefixMatrix]

lemma cycle_mul_entry {N : ℕ} {i j : Fin (N + 1)} (hi : i.val < N) :
    (cycleBlock N * prefixMatrix N) i j =
      prefixMatrix N ⟨i.val + 1, by omega⟩ j - prefixMatrix N i j := by
  let i' : Fin (N + 1) := ⟨i.val + 1, Nat.succ_lt_succ hi⟩
  change (cycleBlock N * prefixMatrix N) i j = prefixMatrix N i' j - prefixMatrix N i j
  rw [Matrix.mul_apply]
  simp_rw [cycleBlock, if_pos hi, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul]
  have htest (r : Fin (N + 1)) : (r.val = i.val + 1) ↔ r = i' := by
    constructor
    · intro he
      exact Fin.ext he
    · intro he
      exact congrArg (fun r : Fin (N + 1) => r.val) he
  simp [htest]

lemma norm_cycleBlock (N : ℕ) : ‖(cycleBlock N).det‖ = (N + 1 : ℕ) := by
  let P := cycleBlock N * prefixMatrix N
  have h : P.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hi : i.val < N := by have := j.isLt; exact Nat.lt_of_lt_of_le hij (by omega)
    rw [show P i j = (cycleBlock N * prefixMatrix N) i j from rfl, cycle_mul_entry hi]
    have h₁ : (⟨i.val + 1, by omega⟩ : Fin (N + 1)) ≤ j := by exact hij
    simp [prefixMatrix, h₁, hij.le]
  have hd (i : Fin N) : P i.castSucc i.castSucc = -1 := by
    change (cycleBlock N * prefixMatrix N) i.castSucc i.castSucc = _
    rw [cycle_mul_entry (show i.castSucc.val < N from i.isLt)]
    have hn : ¬ (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin (N + 1)) ≤ i.castSucc := by
      simp [Fin.le_def]
    simp [prefixMatrix, hn]
  have hlast : P (Fin.last N) (Fin.last N) = (N + 1 : ℕ) := by
    change (cycleBlock N * prefixMatrix N) (Fin.last N) (Fin.last N) = _
    rw [Matrix.mul_apply]
    simp [cycleBlock, prefixMatrix, Fin.val_last, Fin.le_last]
  have hprod : P.det = (cycleBlock N).det := by
    simp [P, Matrix.det_mul, prefix_det]
  rw [← hprod, det_of_isLowerTriangular _ h, Fin.prod_univ_castSucc, hlast, norm_mul]
  rw [Finset.prod_congr rfl (fun i _ => hd i)]
  simp only [norm_prod, norm_neg, norm_one, Finset.prod_const_one, one_mul]
  exact Complex.norm_natCast (N + 1)

lemma phase_dimer_norm_le (N : ℕ) (x : ℝ × ℝ) :
    ‖(decoratedMatrix N x).det‖ ≤ 8 * (N + 1 : ℕ) := by
  rw [decorator_blocks, det_fromBlocks_zero₂₁ (coreBlock x) (connectorBlock N x) (cycleBlock N),
    norm_mul, norm_cycleBlock]
  exact mul_le_mul_of_nonneg_right (norm_coreBlock _) (by positivity)

lemma dimerMeasure_upper (N : ℕ) :
    (decoratedGrid N).dimerMeasure (rowIndex N) ≤ Real.log (8 * (N + 1 : ℕ)) := by
  let B := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let f := fun x : ℝ × ℝ => Real.log ‖(decoratedMatrix N x).det‖
  change (∫ x in B, f x) ≤ _
  have hm : volume B = 1 := by
    rw [show B = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from rfl]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    norm_num [Real.volume_Icc]
  have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hK : (1 : ℝ) ≤ (8 * (N + 1 : ℕ)) := by
    exact_mod_cast (show 1 ≤ 8 * (N + 1) by omega)
  by_cases hi : IntegrableOn f B
  · have ht : IntegrableOn (fun _ : ℝ × ℝ => Real.log (8 * (N + 1 : ℕ))) B :=
      integrableOn_const (by simp [hm])
    have hle : ∫ x in B, f x ≤ ∫ _x in B, Real.log (8 * (N + 1 : ℕ)) := by
      apply setIntegral_mono_on hi ht hB
      intro x _
      by_cases hx : ‖(decoratedMatrix N x).det‖ = 0
      · simp [f, hx]
        exact Real.log_nonneg (by simpa using hK)
      · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))
          (phase_dimer_norm_le N x)
    simpa [setIntegral_const, Measure.real, hm] using hle
  · rw [integral_undef hi]
    exact Real.log_nonneg (by simpa using hK)

end BipyramidProof

namespace BipyramidProof

open OMA.S_arxiv_1805_05490 MeasureTheory Set
open Real
open scoped Topology

lemma negLogSin_integrable (a b : ℝ) : IntervalIntegrable lobachevsky volume a b := by
  have h : AnalyticOnNhd ℝ (fun t : ℝ => (2 : ℝ) * sin t) (uIcc a b) :=
    analyticOnNhd_const.mul analyticOnNhd_sin
  have hi := (h.meromorphicOn.intervalIntegrable_log).neg
  have he : lobachevsky = -(Real.log ∘ fun t => (2 : ℝ) * sin t) := by
    funext t
    change -log |2 * sin t| = -log (2 * sin t)
    rw [log_abs]
  rw [he]
  exact hi

lemma negLogSin_total :
    (∫ t in (0 : ℝ)..(π / 2), lobachevsky t) = 0 := by
  have he : (∫ t in (0 : ℝ)..(π / 2), lobachevsky t) =
      ∫ t in (0 : ℝ)..(π / 2), -(log 2 + log (sin t)) := by
    simp only [intervalIntegral.integral_of_le (show 0 ≤ π / 2 by positivity)]
    apply setIntegral_congr_fun measurableSet_Ioc
    rintro t ⟨ht, ht'⟩
    have hsin : 0 < sin t := sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
    simp [lobachevsky, abs_of_nonneg, hsin.le, log_mul two_ne_zero hsin.ne']
  rw [he, intervalIntegral.integral_neg, intervalIntegral.integral_add intervalIntegrable_const
    (show IntervalIntegrable (fun t => log (sin t)) volume 0 (π / 2) from intervalIntegrable_log_sin),
    intervalIntegral.integral_const, integral_log_sin_zero_pi_div_two]
  simp only [sub_zero, smul_eq_mul]
  ring

lemma negLogSin_prefix {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π / 2) :
    0 ≤ ∫ t in (0 : ℝ)..a, lobachevsky t := by
  by_cases h : a ≤ π / 6
  · apply intervalIntegral.integral_nonneg ha
    rintro t ⟨ht0, hta⟩
    by_cases ht : t = 0
    · simp [ht, lobachevsky]
    have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne ht0 (Ne.symm ht))
      (by linarith [hta.trans h, Real.pi_pos])
    have hst : sin t ≤ 1 / 2 := by
      rw [← sin_pi_div_six]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (hta.trans h)
    unfold lobachevsky
    rw [abs_of_pos (by positivity)]
    exact neg_nonneg.mpr (log_nonpos (by positivity) (by linarith))
  · have htail : (∫ t in a..(π / 2), lobachevsky t) ≤ 0 := by
      apply nonpos_of_neg_nonneg
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg ha'
      rintro t ⟨ht, ht'⟩
      have hs : 1 / 2 ≤ sin t := by
        rw [← sin_pi_div_six]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ht'
          ((lt_of_not_ge h).le.trans ht)
      unfold lobachevsky
      rw [abs_of_nonneg (by linarith)]
      simpa only [neg_neg] using log_nonneg (by linarith : 1 ≤ 2 * sin t)
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (negLogSin_integrable 0 a) (negLogSin_integrable a (π / 2))
    rw [negLogSin_total] at hsum
    linarith

lemma bipyramid_two : bipyramid 2 = 0 := by
  unfold bipyramid
  norm_num only [Nat.cast_ofNat, sub_self, mul_zero, zero_div, intervalIntegral.integral_same, mul_zero, add_zero]
  have he : (2 * π / 2 : ℝ) = π := by ring
  rw [he]
  have he' : (∫ t in (0 : ℝ)..π, lobachevsky t) =
      (∫ t in (0 : ℝ)..(π / 2), lobachevsky t) + ∫ t in (π / 2)..π, lobachevsky t := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (negLogSin_integrable 0 _) (negLogSin_integrable _ _)
  change (2 : ℝ) * (∫ t in (0 : ℝ)..π, lobachevsky t) = 0
  rw [he', negLogSin_total]
  have hs : (∫ t in (π / 2)..π, lobachevsky t) = ∫ t in (0 : ℝ)..(π / 2), lobachevsky t := by
    have hh := intervalIntegral.integral_comp_sub_left (f := lobachevsky) (a := 0) (b := π / 2) π
    rw [show π - π / 2 = π / 2 by ring, sub_zero] at hh
    simpa [lobachevsky, sin_pi_sub] using hh.symm
  simp [hs, negLogSin_total]

lemma bipyramid_lower {k : ℕ} (hk : 4 ≤ k) :
    2 * π * (log ((k : ℝ) / 8)) ≤ bipyramid k := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  let a := 2 * π / (k : ℝ)
  let b := π * ((k : ℝ) - 2) / (2 * k)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity [show 0 ≤ (k : ℝ) - 2 by linarith]
  have hb' : b ≤ π / 2 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [Real.pi_pos]
  have ha' : a ≤ π / 2 := by
    dsimp [a]
    apply (div_le_iff₀ hk0).2
    nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr hk') Real.pi_pos.le]
  have hlogI : IntervalIntegrable log volume 0 a :=
    (analyticOnNhd_id (𝕜 := ℝ) (s := uIcc 0 a)).meromorphicOn.intervalIntegrable_log
  have hcmp : (∫ t in (0 : ℝ)..a, -(log 2 + log t)) ≤ ∫ t in (0 : ℝ)..a, lobachevsky t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo ha.le
      ((intervalIntegrable_const (c := log 2)).add hlogI).neg
      (negLogSin_integrable 0 a)
    rintro t ⟨ht0, hta⟩
    have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [hta.trans_le ha', Real.pi_pos])
    have h1 := log_le_log (mul_pos zero_lt_two hs)
      (mul_le_mul_of_nonneg_left (Real.sin_le ht0.le) zero_le_two)
    rw [log_mul two_ne_zero ht0.ne'] at h1
    unfold lobachevsky
    rw [abs_of_pos (by positivity)]
    exact neg_le_neg h1
  have hlog : (∫ t in (0 : ℝ)..a, -(log 2 + log t)) =
      a * (1 - log (2 * a)) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add intervalIntegrable_const
      hlogI, intervalIntegral.integral_const, integral_log_from_zero,
      log_mul two_ne_zero ha.ne']
    simp only [sub_zero, smul_eq_mul]
    ring
  have hconst : log (4 * π) - log 8 ≤ 1 := by
    have h : 4 * π / 8 < exp 1 := by linarith [Real.pi_lt_four, Real.exp_one_gt_two]
    have hh := log_le_log (by positivity : 0 < 4 * π / 8) h.le
    rw [log_div (by positivity) (by norm_num), log_exp] at hh
    exact hh
  have hcoeff : log ((k : ℝ) / 8) ≤ 1 - log (2 * a) := by
    have he : 2 * a = 4 * π / (k : ℝ) := by dsimp [a]; ring
    rw [he, log_div hk0.ne' (by norm_num), log_div (by positivity) hk0.ne']
    linarith
  have haM : (k : ℝ) * a = 2 * π := by dsimp [a]; field_simp
  have hbM := negLogSin_prefix hb hb'
  rw [hlog] at hcmp
  change 2 * π * log ((k : ℝ) / 8) ≤ (k : ℝ) * ((∫ t in (0 : ℝ)..a, lobachevsky t) +
    2 * ∫ t in (0 : ℝ)..b, lobachevsky t)
  rw [← haM, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk0.le
  exact (mul_le_mul_of_nonneg_left hcoeff ha.le).trans (hcmp.trans (by linarith))

lemma bipyramid_six_nonneg : 0 ≤ bipyramid 6 := by
  have hp : 0 < π := Real.pi_pos
  have h := negLogSin_prefix (show 0 ≤ π / 3 by positivity) (by linarith)
  unfold bipyramid
  norm_num only [Nat.cast_ofNat]
  rw [show 2 * π / 6 = π / 3 by ring, show π * 4 / 12 = π / 3 by ring]
  change 0 ≤ (6 : ℝ) * ((∫ t in (0 : ℝ)..(π / 3), lobachevsky t) +
    2 * ∫ t in (0 : ℝ)..(π / 3), lobachevsky t)
  positivity

end BipyramidProof

namespace BipyramidProof

open OMA.S_arxiv_1805_05490
open scoped BigOperators

lemma face_outer_degree (N : ℕ) :
    (Finset.univ.filter fun d : D N => isInner d = false).card = N + 5 := by
  classical
  let encode : Fin (N + 5) → D N := fun i => (faceCode N).symm (Sum.inl i)
  have hinj : Function.Injective encode := (faceCode N).symm.injective.comp Sum.inl_injective
  have he : (Finset.univ.filter fun d : D N => isInner d = false) =
      Finset.univ.image encode := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [face_of_encode]
    constructor
    · intro h
      cases he : faceEncode d with
      | inl i => exact ⟨i, (faceCode N).symm_apply_eq.mpr he.symm⟩
      | inr i => simp [he] at h
    · rintro ⟨i, rfl⟩
      change ((faceCode N) ((faceCode N).symm (Sum.inl i))).isRight = false
      simp
  rw [he, Finset.card_image_of_injective _ hinj]
  simp

lemma face_inner_degree (N : ℕ) :
    (Finset.univ.filter fun d : D N => isInner d = true).card = N + 1 := by
  classical
  let encode : Fin (N + 1) → D N := fun i => (faceCode N).symm (Sum.inr i)
  have hinj : Function.Injective encode := (faceCode N).symm.injective.comp Sum.inr_injective
  have he : (Finset.univ.filter fun d : D N => isInner d = true) =
      Finset.univ.image encode := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [face_of_encode]
    constructor
    · intro h
      cases he : faceEncode d with
      | inl i => simp [he] at h
      | inr i => exact ⟨i, (faceCode N).symm_apply_eq.mpr he.symm⟩
    · rintro ⟨i, rfl⟩
      change ((faceCode N) ((faceCode N).symm (Sum.inr i))).isRight = true
      simp
  rw [he, Finset.card_image_of_injective _ hinj]
  simp

lemma vertex_core_degree (N : ℕ) :
    (Finset.univ.filter fun d : D N => start d = none).card = 6 := by
  classical
  have hi : Function.Injective (sixAround N) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | simp [sixAround, core, cycle] at h
  have he : (Finset.univ.filter fun d : D N => start d = none) =
      Finset.univ.image (sixAround N) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · exact vertex_core_enum
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [sixAround, core, cycle, start]
  rw [he, Finset.card_image_of_injective _ hi]
  simp

lemma vertex_cycle_degree {N : ℕ} (v : Fin N) :
    (Finset.univ.filter fun d : D N => start d = some v).card = 2 := by
  classical
  have he : (Finset.univ.filter fun d : D N => start d = some v) =
      {cycle v.castSucc true, cycle v.succ false} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact interior_enum
    · rintro (rfl | rfl)
      · simp [start, cycle, v.isLt]
      · simp [start, cycle]
  rw [he]
  simp [cycle]

lemma volume_lower (N : ℕ) :
    bipyramid (N + 5) + bipyramid (N + 1) ≤ (decoratedGrid N).totalVolume := by
  classical
  simp only [PeriodicMap.totalVolume]
  simp only [Fintype.sum_bool, face_outer_degree, face_inner_degree]
  have h : 0 ≤ ∑ v : V N, bipyramid ((Finset.univ.filter fun d : D N => start d = v).card) := by
    apply Finset.sum_nonneg
    intro v _
    cases v with
    | none => rw [vertex_core_degree]; exact bipyramid_six_nonneg
    | some v => rw [vertex_cycle_degree, bipyramid_two]
  linarith

theorem decorated_fails :
    ¬ (decoratedGrid 1023).totalVolume ≤
      2 * Real.pi * (decoratedGrid 1023).dimerMeasure (rowIndex 1023) := by
  intro he
  have hv := volume_lower 1023
  have hm := dimerMeasure_upper 1023
  have ha := bipyramid_lower (k := 1028) (by decide)
  have hb := bipyramid_lower (k := 1024) (by decide)
  norm_num at hv hm ha hb
  have hlt : Real.log 8192 < Real.log (1028 / 8 : ℝ) + Real.log (1024 / 8 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlt' := mul_lt_mul_of_pos_left hlt (show 0 < 2 * Real.pi by positivity)
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * Real.pi by positivity)
  nlinarith [hlt']

end BipyramidProof

open OMA.S_arxiv_1805_05490 BipyramidProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1805_05490.main) := by
  intro h
  exact decorated_fails (h (V 1023) (E 1023) Bool (decoratedGrid 1023) (rowIndex 1023)
    (decorated_valid 1023 (by decide)))
