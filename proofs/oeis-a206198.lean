import OMAStatements.S_oeis_a206198
import Mathlib

open OMA.S_oeis_a206198

namespace ProofA206198

-- ============================================================================
-- Section A: Fast Bool predicates, exact bridge to Good, symmetries, norm33/44
-- ============================================================================

private def lt1 (x y : Nat) : Nat := if x < y then 1 else 0

private def v23B (a b c d e f : Nat) : Bool :=
  (lt1 a b + lt1 b c + lt1 c f + lt1 f e + lt1 e d + lt1 d a) == 1

private def v32B (a b c d e f : Nat) : Bool :=
  (lt1 a b + lt1 b d + lt1 d f + lt1 f e + lt1 e c + lt1 c a) == 1

private def sum4 (f : Nat → Nat) : Nat := (f 0 + f 1) + (f 2 + f 3)

private def all4 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2 && f 3

private def fold4 {α : Type} (init : α) (f : α → Nat → α) : α :=
  f (f (f (f init 0) 1) 2) 3

private theorem all4_iff (f : Nat → Bool) :
    all4 f = true ↔ ∀ x : Fin 4, f x.val = true := by
  constructor
  · intro h x
    fin_cases x <;> simp [all4] at h <;> tauto
  · intro h
    simp only [all4, Bool.and_eq_true]
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

private theorem sum4_eq_fin_sum (f : Nat → Nat) :
    sum4 f = ∑ x : Fin 4, f x.val := by
  rw [Fin.sum_univ_four]
  simp [sum4]
  omega

private theorem ups_eq_sum_lt1 (c : ℕ → ℕ) :
    ups c = lt1 (c 0) (c 1) + lt1 (c 1) (c 2) + lt1 (c 2) (c 3) +
            lt1 (c 3) (c 4) + lt1 (c 4) (c 5) + lt1 (c 5) (c 0) := by
  unfold ups lt1
  rw [Finset.card_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

private theorem ups_cyc23_iff {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (i j : ℕ) (hi : i + 1 ≤ n) (hj : j + 2 ≤ n) :
    ups (cyc23 (ent v) i j) = 1 ↔
      v23B (v ⟨i, by omega⟩ ⟨j, by omega⟩).val
           (v ⟨i, by omega⟩ ⟨j + 1, by omega⟩).val
           (v ⟨i, by omega⟩ ⟨j + 2, by omega⟩).val
           (v ⟨i + 1, by omega⟩ ⟨j, by omega⟩).val
           (v ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩).val
           (v ⟨i + 1, by omega⟩ ⟨j + 2, by omega⟩).val = true := by
  rw [ups_eq_sum_lt1]
  simp only [cyc23, ent, v23B, beq_iff_eq]
  have h1 : i < n + 1 ∧ j < n + 1 := ⟨by omega, by omega⟩
  have h2 : i < n + 1 ∧ j + 1 < n + 1 := ⟨by omega, by omega⟩
  have h3 : i < n + 1 ∧ j + 2 < n + 1 := ⟨by omega, by omega⟩
  have h4 : i + 1 < n + 1 ∧ j + 2 < n + 1 := ⟨by omega, by omega⟩
  have h5 : i + 1 < n + 1 ∧ j + 1 < n + 1 := ⟨by omega, by omega⟩
  have h6 : i + 1 < n + 1 ∧ j < n + 1 := ⟨by omega, by omega⟩
  simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6]

private theorem ups_cyc32_iff {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (i j : ℕ) (hi : i + 2 ≤ n) (hj : j + 1 ≤ n) :
    ups (cyc32 (ent v) i j) = 1 ↔
      v32B (v ⟨i, by omega⟩ ⟨j, by omega⟩).val
           (v ⟨i, by omega⟩ ⟨j + 1, by omega⟩).val
           (v ⟨i + 1, by omega⟩ ⟨j, by omega⟩).val
           (v ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩).val
           (v ⟨i + 2, by omega⟩ ⟨j, by omega⟩).val
           (v ⟨i + 2, by omega⟩ ⟨j + 1, by omega⟩).val = true := by
  rw [ups_eq_sum_lt1]
  simp only [cyc32, ent, v32B, beq_iff_eq]
  have h1 : i < n + 1 ∧ j < n + 1 := ⟨by omega, by omega⟩
  have h2 : i < n + 1 ∧ j + 1 < n + 1 := ⟨by omega, by omega⟩
  have h3 : i + 1 < n + 1 ∧ j + 1 < n + 1 := ⟨by omega, by omega⟩
  have h4 : i + 2 < n + 1 ∧ j + 1 < n + 1 := ⟨by omega, by omega⟩
  have h5 : i + 2 < n + 1 ∧ j < n + 1 := ⟨by omega, by omega⟩
  have h6 : i + 1 < n + 1 ∧ j < n + 1 := ⟨by omega, by omega⟩
  simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6]

private theorem good_iff {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → Fin 4) :
    Good v ↔
      (∀ (i j : ℕ) (hi : i + 1 ≤ n) (hj : j + 2 ≤ n),
        v23B (v ⟨i, by omega⟩ ⟨j, by omega⟩).val
             (v ⟨i, by omega⟩ ⟨j + 1, by omega⟩).val
             (v ⟨i, by omega⟩ ⟨j + 2, by omega⟩).val
             (v ⟨i + 1, by omega⟩ ⟨j, by omega⟩).val
             (v ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩).val
             (v ⟨i + 1, by omega⟩ ⟨j + 2, by omega⟩).val = true) ∧
      (∀ (i j : ℕ) (hi : i + 2 ≤ n) (hj : j + 1 ≤ n),
        v32B (v ⟨i, by omega⟩ ⟨j, by omega⟩).val
             (v ⟨i, by omega⟩ ⟨j + 1, by omega⟩).val
             (v ⟨i + 1, by omega⟩ ⟨j, by omega⟩).val
             (v ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩).val
             (v ⟨i + 2, by omega⟩ ⟨j, by omega⟩).val
             (v ⟨i + 2, by omega⟩ ⟨j + 1, by omega⟩).val = true) := by
  constructor
  · intro hv
    refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
    · exact (ups_cyc23_iff v i j hi hj).mp ((hv i (by omega) j (by omega)).1 hi hj)
    · exact (ups_cyc32_iff v i j hi hj).mp ((hv i (by omega) j (by omega)).2 hi hj)
  · rintro ⟨h23, h32⟩ i _ j _
    refine ⟨fun hi hj => (ups_cyc23_iff v i j hi hj).mpr (h23 i j hi hj),
            fun hi hj => (ups_cyc32_iff v i j hi hj).mpr (h32 i j hi hj)⟩

private def subgrid {M K : ℕ} (v : Fin M → Fin M → Fin 4) (r c : ℕ)
    (hr : r + K ≤ M) (hc : c + K ≤ M) : Fin K → Fin K → Fin 4 :=
  fun i j => v ⟨r + i.val, by omega⟩ ⟨c + j.val, by omega⟩

private theorem good_subgrid {M K : ℕ} (v : Fin (M + 1) → Fin (M + 1) → Fin 4)
    (hv : Good v) (r c : ℕ) (hr : r + (K + 1) ≤ M + 1) (hc : c + (K + 1) ≤ M + 1) :
    Good (subgrid v r c hr hc) := by
  rw [good_iff] at hv ⊢
  refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
  · simpa only [subgrid, Nat.add_assoc] using hv.1 (r + i) (c + j) (by omega) (by omega)
  · simpa only [subgrid, Nat.add_assoc] using hv.2 (r + i) (c + j) (by omega) (by omega)

-- ============================================================================
-- Symmetries: cyclic shift in Fin 4, rot90, rot180
-- ============================================================================

private theorem v23B_shift1 :
    ∀ a b c d e f : Fin 4,
      v23B (a + 1).val (b + 1).val (c + 1).val (d + 1).val (e + 1).val (f + 1).val =
      v23B a.val b.val c.val d.val e.val f.val := by decide +kernel

private theorem v32B_shift1 :
    ∀ a b c d e f : Fin 4,
      v32B (a + 1).val (b + 1).val (c + 1).val (d + 1).val (e + 1).val (f + 1).val =
      v32B a.val b.val c.val d.val e.val f.val := by decide +kernel

private theorem v23B_add (k a b c d e f : Fin 4) :
    v23B (a + k).val (b + k).val (c + k).val (d + k).val (e + k).val (f + k).val =
    v23B a.val b.val c.val d.val e.val f.val := by
  fin_cases k
  · simp
  · exact v23B_shift1 a b c d e f
  · have h2 : (⟨2, by omega⟩ : Fin 4) = 1 + 1 := rfl
    simp only [h2, ← add_assoc, v23B_shift1]
  · have h3 : (⟨3, by omega⟩ : Fin 4) = 1 + 1 + 1 := rfl
    simp only [h3, ← add_assoc, v23B_shift1]

private theorem v32B_add (k a b c d e f : Fin 4) :
    v32B (a + k).val (b + k).val (c + k).val (d + k).val (e + k).val (f + k).val =
    v32B a.val b.val c.val d.val e.val f.val := by
  fin_cases k
  · simp
  · exact v32B_shift1 a b c d e f
  · have h2 : (⟨2, by omega⟩ : Fin 4) = 1 + 1 := rfl
    simp only [h2, ← add_assoc, v32B_shift1]
  · have h3 : (⟨3, by omega⟩ : Fin 4) = 1 + 1 + 1 := rfl
    simp only [h3, ← add_assoc, v32B_shift1]

private def shiftV {m : ℕ} (k : Fin 4) (v : Fin m → Fin m → Fin 4) : Fin m → Fin m → Fin 4 :=
  fun i j => v i j + k

private theorem good_shiftV {n : ℕ} (k : Fin 4) (v : Fin (n + 1) → Fin (n + 1) → Fin 4) :
    Good (shiftV k v) ↔ Good v := by
  simp only [good_iff, shiftV, v23B_add, v32B_add]

private theorem v23B_rot90 :
    ∀ a b c d e f : Fin 4,
      v23B a.val b.val c.val d.val e.val f.val =
      v32B d.val a.val e.val b.val f.val c.val := by decide +kernel

private theorem v32B_rot90 :
    ∀ a b c d e f : Fin 4,
      v32B a.val b.val c.val d.val e.val f.val =
      v23B e.val c.val a.val f.val d.val b.val := by decide +kernel

private def rot90V {m : ℕ} (v : Fin m → Fin m → Fin 4) : Fin m → Fin m → Fin 4 :=
  fun i j => v j i.rev

private def rot180V {m : ℕ} (v : Fin m → Fin m → Fin 4) : Fin m → Fin m → Fin 4 :=
  fun i j => v i.rev j.rev

private theorem rot90V_rot90V {m : ℕ} (v : Fin m → Fin m → Fin 4) :
    rot90V (rot90V v) = rot180V v := by
  funext i j
  simp [rot90V, rot180V]

private theorem rot180V_rot180V {m : ℕ} (v : Fin m → Fin m → Fin 4) :
    rot180V (rot180V v) = v := by
  funext i j
  simp [rot180V]

private theorem good_rot90V_imp {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → Fin 4) (hv : Good v) :
    Good (rot90V v) := by
  rw [good_iff] at hv ⊢
  refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
  · simp only [rot90V, v23B_rot90]
    have h := hv.2 j (n - 1 - i) (by omega) (by omega)
    have hr0 : (⟨i, by omega⟩ : Fin (n + 1)).rev = ⟨n - 1 - i + 1, by omega⟩ := by
      ext; simp [Fin.rev]; omega
    have hr1 : (⟨i + 1, by omega⟩ : Fin (n + 1)).rev = ⟨n - 1 - i, by omega⟩ := by
      ext; simp [Fin.rev]; omega
    simpa only [hr0, hr1] using h
  · simp only [rot90V, v32B_rot90]
    have h := hv.1 j (n - 2 - i) (by omega) (by omega)
    have hr0 : (⟨i, by omega⟩ : Fin (n + 1)).rev = ⟨n - 2 - i + 2, by omega⟩ := by
      ext; simp [Fin.rev]; omega
    have hr1 : (⟨i + 1, by omega⟩ : Fin (n + 1)).rev = ⟨n - 2 - i + 1, by omega⟩ := by
      ext; simp [Fin.rev]; omega
    have hr2 : (⟨i + 2, by omega⟩ : Fin (n + 1)).rev = ⟨n - 2 - i, by omega⟩ := by
      ext; simp [Fin.rev]; omega
    simpa only [hr0, hr1, hr2] using h

private theorem good_rot180V_imp {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → Fin 4) (hv : Good v) :
    Good (rot180V v) := by
  rw [← rot90V_rot90V]
  exact good_rot90V_imp _ (good_rot90V_imp v hv)

private theorem good_rot90V {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → Fin 4) :
    Good (rot90V v) ↔ Good v := by
  refine ⟨fun h => ?_, good_rot90V_imp v⟩
  have h4 : rot90V (rot90V (rot90V (rot90V v))) = v := by
    rw [rot90V_rot90V, rot90V_rot90V, rot180V_rot180V]
  rw [← h4]
  exact good_rot90V_imp _ (good_rot90V_imp _ (good_rot90V_imp _ h))

private theorem good_rot180V {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → Fin 4) :
    Good (rot180V v) ↔ Good v := by
  rw [← rot90V_rot90V, good_rot90V, good_rot90V]

private theorem card_filter_shift_inv {m : ℕ} (P : (Fin m → Fin m → Fin 4) → Prop)
    (i0 j0 : Fin m) {d1 : DecidablePred P} {d2 : DecidablePred fun v => P v ∧ v i0 j0 = 0}
    (hP : ∀ k v, P (shiftV k v) ↔ P v) :
    (@Finset.filter _ P d1 Finset.univ).card =
      4 * (@Finset.filter _ (fun v => P v ∧ v i0 j0 = 0) d2 Finset.univ).card := by
  let _ := d1
  let _ := d2
  let e : {v : Fin m → Fin m → Fin 4 // P v} ≃
      Fin 4 × {v : Fin m → Fin m → Fin 4 // P v ∧ v i0 j0 = 0} :=
    { toFun := fun ⟨v, hv⟩ =>
        ⟨v i0 j0, ⟨shiftV (-v i0 j0) v, (hP _ v).mpr hv, by simp [shiftV]⟩⟩,
       invFun := fun ⟨k, ⟨v, hv, _⟩⟩ => ⟨shiftV k v, (hP k v).mpr hv⟩,
       left_inv := fun ⟨v, _⟩ => by
         ext i j; simp [shiftV],
       right_inv := fun ⟨k, ⟨v, _, h0⟩⟩ => by
         ext
         · simp [shiftV, h0]
         · simp [shiftV, h0] }
  have h1 := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fin] at h1
  simpa only [Fintype.card_subtype] using h1

-- ============================================================================
-- Literal T4 O(1) lookup tables and exact soundness/completeness
-- ============================================================================

private structure T4 (α : Type) where
  c0 : α
  c1 : α
  c2 : α
  c3 : α

private def T4.get {α : Type} (t : T4 α) : Nat → α
  | 0 => t.c0
  | 1 => t.c1
  | 2 => t.c2
  | _ => t.c3

private def getTbl4 {α : Type} (t : T4 (T4 (T4 (T4 α)))) (a b c d : Nat) : α :=
  (((t.get a).get b).get c).get d

private def v32TopTbl : T4 (T4 (T4 (T4 (List (Nat × Nat))))) :=
  ⟨
    ⟨
      ⟨⟨[(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3)],[(0,0)],[(0,0)],[(0,0)]⟩,⟨[(0,0)],[(0,0)],[(0,0)],[(0,0)]⟩,⟨[(0,0)],[],[(0,0)],[(0,0)]⟩,⟨[(0,0)],[],[],[(0,0)]⟩⟩,
      ⟨⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[],[]⟩,⟨[],[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[],[]⟩,⟨[],[],[],[]⟩,⟨[],[],[],[]⟩⟩,
      ⟨⟨[(0,0),(0,2),(0,3),(2,2),(3,2),(3,3)],[(0,0),(0,2),(0,3),(2,2),(3,2),(3,3)],[(0,0),(0,2),(0,3),(2,2),(3,2),(3,3)],[]⟩,⟨[],[(0,0),(0,2),(0,3),(2,2),(3,2),(3,3)],[(0,0),(0,2),(0,3),(2,2),(3,2),(3,3)],[]⟩,⟨[],[],[(0,0),(0,2),(0,3),(2,2),(3,2),(3,3)],[]⟩,⟨[],[],[],[]⟩⟩,
      ⟨⟨[(0,0),(0,3),(3,3)],[(0,0),(0,3),(3,3)],[(0,0),(0,3),(3,3)],[(0,0),(0,3),(3,3)]⟩,⟨[],[(0,0),(0,3),(3,3)],[(0,0),(0,3),(3,3)],[(0,0),(0,3),(3,3)]⟩,⟨[],[],[(0,0),(0,3),(3,3)],[(0,0),(0,3),(3,3)]⟩,⟨[],[],[],[(0,0),(0,3),(3,3)]⟩⟩
    ⟩,
    ⟨
      ⟨⟨[(0,0),(1,0),(1,1)],[],[],[]⟩,⟨[(0,0),(1,0),(1,1)],[(0,0),(1,0),(1,1)],[(0,0),(1,0),(1,1)],[(0,0),(1,0),(1,1)]⟩,⟨[(0,0),(1,0),(1,1)],[],[(0,0),(1,0),(1,1)],[(0,0),(1,0),(1,1)]⟩,⟨[(0,0),(1,0),(1,1)],[],[],[(0,0),(1,0),(1,1)]⟩⟩,
      ⟨⟨[(1,1)],[(1,1)],[],[]⟩,⟨[(1,1)],[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(2,1),(2,2),(3,1),(3,2),(3,3)],[(1,1)],[(1,1)]⟩,⟨[(1,1)],[(1,1)],[(1,1)],[(1,1)]⟩,⟨[(1,1)],[(1,1)],[],[(1,1)]⟩⟩,
      ⟨⟨[],[],[],[]⟩,⟨[],[(0,0),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2),(3,3)],[(0,0),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2),(3,3)],[]⟩,⟨[],[],[(0,0),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2),(3,3)],[]⟩,⟨[],[],[],[]⟩⟩,
      ⟨⟨[],[],[],[]⟩,⟨[],[(0,0),(0,3),(1,0),(1,1),(1,3),(3,3)],[(0,0),(0,3),(1,0),(1,1),(1,3),(3,3)],[(0,0),(0,3),(1,0),(1,1),(1,3),(3,3)]⟩,⟨[],[],[(0,0),(0,3),(1,0),(1,1),(1,3),(3,3)],[(0,0),(0,3),(1,0),(1,1),(1,3),(3,3)]⟩,⟨[],[],[],[(0,0),(0,3),(1,0),(1,1),(1,3),(3,3)]⟩⟩
    ⟩,
    ⟨
      ⟨⟨[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)],[],[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)],[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)]⟩,⟨[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)],[],[],[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)]⟩⟩,
      ⟨⟨[(1,1),(2,1),(2,2)],[(1,1),(2,1),(2,2)],[],[]⟩,⟨[],[(1,1),(2,1),(2,2)],[],[]⟩,⟨[(1,1),(2,1),(2,2)],[(1,1),(2,1),(2,2)],[(1,1),(2,1),(2,2)],[(1,1),(2,1),(2,2)]⟩,⟨[(1,1),(2,1),(2,2)],[(1,1),(2,1),(2,2)],[],[(1,1),(2,1),(2,2)]⟩⟩,
      ⟨⟨[(2,2)],[(2,2)],[(2,2)],[]⟩,⟨[],[(2,2)],[(2,2)],[]⟩,⟨[(2,2)],[(2,2)],[(0,0),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,3),(3,2),(3,3)],[(2,2)]⟩,⟨[(2,2)],[(2,2)],[(2,2)],[(2,2)]⟩⟩,
      ⟨⟨[],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[],[],[(0,0),(0,3),(1,0),(1,1),(1,3),(2,0),(2,1),(2,2),(2,3),(3,3)],[(0,0),(0,3),(1,0),(1,1),(1,3),(2,0),(2,1),(2,2),(2,3),(3,3)]⟩,⟨[],[],[],[(0,0),(0,3),(1,0),(1,1),(1,3),(2,0),(2,1),(2,2),(2,3),(3,3)]⟩⟩
    ⟩,
    ⟨
      ⟨⟨[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3)],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3)],[],[],[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3)]⟩⟩,
      ⟨⟨[(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[],[]⟩,⟨[],[(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[],[]⟩,⟨[],[],[],[]⟩,⟨[(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[],[(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)]⟩⟩,
      ⟨⟨[(2,2),(3,2),(3,3)],[(2,2),(3,2),(3,3)],[(2,2),(3,2),(3,3)],[]⟩,⟨[],[(2,2),(3,2),(3,3)],[(2,2),(3,2),(3,3)],[]⟩,⟨[],[],[(2,2),(3,2),(3,3)],[]⟩,⟨[(2,2),(3,2),(3,3)],[(2,2),(3,2),(3,3)],[(2,2),(3,2),(3,3)],[(2,2),(3,2),(3,3)]⟩⟩,
      ⟨⟨[(3,3)],[(3,3)],[(3,3)],[(3,3)]⟩,⟨[],[(3,3)],[(3,3)],[(3,3)]⟩,⟨[],[],[(3,3)],[(3,3)]⟩,⟨[(3,3)],[(3,3)],[(3,3)],[(0,0),(0,3),(1,0),(1,1),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2)]⟩⟩
    ⟩
  ⟩

private def v32BotTbl : T4 (T4 (T4 (T4 (List (Nat × Nat))))) :=
  ⟨
    ⟨
      ⟨⟨[(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,2),(2,3),(3,0),(3,3)],[(0,0),(0,1),(1,1)],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)],[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]⟩,⟨[(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,2),(2,3),(3,0),(3,3)],[(1,1)],[(1,1),(1,2),(2,2)],[(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]⟩,⟨[(0,0),(2,0),(2,2),(2,3),(3,0),(3,3)],[],[(2,2)],[(2,2),(2,3),(3,3)]⟩,⟨[(0,0),(3,0),(3,3)],[],[],[(3,3)]⟩⟩,
      ⟨⟨[(0,0)],[(0,0),(0,1),(1,1)],[],[]⟩,⟨[],[(1,1)],[],[]⟩,⟨[],[],[],[]⟩,⟨[],[],[],[]⟩⟩,
      ⟨⟨[(0,0)],[(0,0),(0,1),(1,1)],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)],[]⟩,⟨[],[(1,1)],[(1,1),(1,2),(2,2)],[]⟩,⟨[],[],[(2,2)],[]⟩,⟨[],[],[],[]⟩⟩,
      ⟨⟨[(0,0)],[(0,0),(0,1),(1,1)],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)],[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]⟩,⟨[],[(1,1)],[(1,1),(1,2),(2,2)],[(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]⟩,⟨[],[],[(2,2)],[(2,2),(2,3),(3,3)]⟩,⟨[],[],[],[(3,3)]⟩⟩
    ⟩,
    ⟨
      ⟨⟨[(0,0)],[],[],[]⟩,⟨[(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,2),(2,3),(3,0),(3,3)],[(1,1)],[(1,1),(1,2),(2,2)],[(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]⟩,⟨[(0,0),(2,0),(2,2),(2,3),(3,0),(3,3)],[],[(2,2)],[(2,2),(2,3),(3,3)]⟩,⟨[(0,0),(3,0),(3,3)],[],[],[(3,3)]⟩⟩,
      ⟨⟨[(0,0)],[(0,0),(0,1),(1,1)],[],[]⟩,⟨[(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,2),(2,3),(3,0),(3,3)],[(0,0),(0,1),(1,0),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,3)],[(1,1),(1,2),(2,2)],[(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]⟩,⟨[(0,0),(2,0),(2,2),(2,3),(3,0),(3,3)],[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,3)],[(2,2)],[(2,2),(2,3),(3,3)]⟩,⟨[(0,0),(3,0),(3,3)],[(0,0),(0,1),(1,1),(3,0),(3,1),(3,3)],[],[(3,3)]⟩⟩,
      ⟨⟨[],[],[],[]⟩,⟨[],[(1,1)],[(1,1),(1,2),(2,2)],[]⟩,⟨[],[],[(2,2)],[]⟩,⟨[],[],[],[]⟩⟩,
      ⟨⟨[],[],[],[]⟩,⟨[],[(1,1)],[(1,1),(1,2),(2,2)],[(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]⟩,⟨[],[],[(2,2)],[(2,2),(2,3),(3,3)]⟩,⟨[],[],[],[(3,3)]⟩⟩
    ⟩,
    ⟨
      ⟨⟨[(0,0)],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[(0,0),(2,0),(2,2),(2,3),(3,0),(3,3)],[],[(2,2)],[(2,2),(2,3),(3,3)]⟩,⟨[(0,0),(3,0),(3,3)],[],[],[(3,3)]⟩⟩,
      ⟨⟨[(0,0)],[(0,0),(0,1),(1,1)],[],[]⟩,⟨[],[(1,1)],[],[]⟩,⟨[(0,0),(2,0),(2,2),(2,3),(3,0),(3,3)],[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,3)],[(2,2)],[(2,2),(2,3),(3,3)]⟩,⟨[(0,0),(3,0),(3,3)],[(0,0),(0,1),(1,1),(3,0),(3,1),(3,3)],[],[(3,3)]⟩⟩,
      ⟨⟨[(0,0)],[(0,0),(0,1),(1,1)],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)],[]⟩,⟨[],[(1,1)],[(1,1),(1,2),(2,2)],[]⟩,⟨[(0,0),(2,0),(2,2),(2,3),(3,0),(3,3)],[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,3)],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,0),(2,1),(2,3),(3,0),(3,1),(3,2),(3,3)],[(2,2),(2,3),(3,3)]⟩,⟨[(0,0),(3,0),(3,3)],[(0,0),(0,1),(1,1),(3,0),(3,1),(3,3)],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(3,0),(3,1),(3,2),(3,3)],[(3,3)]⟩⟩,
      ⟨⟨[],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[],[],[(2,2)],[(2,2),(2,3),(3,3)]⟩,⟨[],[],[],[(3,3)]⟩⟩
    ⟩,
    ⟨
      ⟨⟨[(0,0)],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[(0,0),(3,0),(3,3)],[],[],[(3,3)]⟩⟩,
      ⟨⟨[(0,0)],[(0,0),(0,1),(1,1)],[],[]⟩,⟨[],[(1,1)],[],[]⟩,⟨[],[],[],[]⟩,⟨[(0,0),(3,0),(3,3)],[(0,0),(0,1),(1,1),(3,0),(3,1),(3,3)],[],[(3,3)]⟩⟩,
      ⟨⟨[(0,0)],[(0,0),(0,1),(1,1)],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)],[]⟩,⟨[],[(1,1)],[(1,1),(1,2),(2,2)],[]⟩,⟨[],[],[(2,2)],[]⟩,⟨[(0,0),(3,0),(3,3)],[(0,0),(0,1),(1,1),(3,0),(3,1),(3,3)],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(3,0),(3,1),(3,2),(3,3)],[(3,3)]⟩⟩,
      ⟨⟨[(0,0)],[(0,0),(0,1),(1,1)],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)],[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]⟩,⟨[],[(1,1)],[(1,1),(1,2),(2,2)],[(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]⟩,⟨[],[],[(2,2)],[(2,2),(2,3),(3,3)]⟩,⟨[(0,0),(3,0),(3,3)],[(0,0),(0,1),(1,1),(3,0),(3,1),(3,3)],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(3,0),(3,1),(3,2),(3,3)],[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,0),(3,1),(3,2)]⟩⟩
    ⟩
  ⟩

private def v23LeftTbl : T4 (T4 (T4 (T4 (List (Nat × Nat))))) :=
  ⟨
    ⟨
      ⟨⟨[(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,2),(2,3),(3,0),(3,3)],[(0,0)],[(0,0)],[(0,0)]⟩,⟨[(0,0),(0,1),(1,1)],[(0,0),(0,1),(1,1)],[(0,0),(0,1),(1,1)],[(0,0),(0,1),(1,1)]⟩,⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)],[],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]⟩,⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)],[],[],[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]⟩⟩,
      ⟨⟨[(0,0)],[(0,0)],[],[]⟩,⟨[],[(0,0),(0,1),(1,1)],[],[]⟩,⟨[],[],[],[]⟩,⟨[],[],[],[]⟩⟩,
      ⟨⟨[(0,0)],[(0,0)],[(0,0)],[]⟩,⟨[],[(0,0),(0,1),(1,1)],[(0,0),(0,1),(1,1)],[]⟩,⟨[],[],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)],[]⟩,⟨[],[],[],[]⟩⟩,
      ⟨⟨[(0,0)],[(0,0)],[(0,0)],[(0,0)]⟩,⟨[],[(0,0),(0,1),(1,1)],[(0,0),(0,1),(1,1)],[(0,0),(0,1),(1,1)]⟩,⟨[],[],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]⟩,⟨[],[],[],[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]⟩⟩
    ⟩,
    ⟨
      ⟨⟨[(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,2),(2,3),(3,0),(3,3)],[],[],[]⟩,⟨[(1,1)],[(1,1)],[(1,1)],[(1,1)]⟩,⟨[(1,1),(1,2),(2,2)],[],[(1,1),(1,2),(2,2)],[(1,1),(1,2),(2,2)]⟩,⟨[(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)],[],[],[(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]⟩⟩,
      ⟨⟨[(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,2),(2,3),(3,0),(3,3)],[(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,2),(2,3),(3,0),(3,3)],[],[]⟩,⟨[(1,1)],[(0,0),(0,1),(1,0),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,3)],[(1,1)],[(1,1)]⟩,⟨[(1,1),(1,2),(2,2)],[(1,1),(1,2),(2,2)],[(1,1),(1,2),(2,2)],[(1,1),(1,2),(2,2)]⟩,⟨[(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)],[(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)],[],[(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]⟩⟩,
      ⟨⟨[],[],[],[]⟩,⟨[],[(1,1)],[(1,1)],[]⟩,⟨[],[],[(1,1),(1,2),(2,2)],[]⟩,⟨[],[],[],[]⟩⟩,
      ⟨⟨[],[],[],[]⟩,⟨[],[(1,1)],[(1,1)],[(1,1)]⟩,⟨[],[],[(1,1),(1,2),(2,2)],[(1,1),(1,2),(2,2)]⟩,⟨[],[],[],[(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]⟩⟩
    ⟩,
    ⟨
      ⟨⟨[(0,0),(2,0),(2,2),(2,3),(3,0),(3,3)],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[(2,2)],[],[(2,2)],[(2,2)]⟩,⟨[(2,2),(2,3),(3,3)],[],[],[(2,2),(2,3),(3,3)]⟩⟩,
      ⟨⟨[(0,0),(2,0),(2,2),(2,3),(3,0),(3,3)],[(0,0),(2,0),(2,2),(2,3),(3,0),(3,3)],[],[]⟩,⟨[],[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,3)],[],[]⟩,⟨[(2,2)],[(2,2)],[(2,2)],[(2,2)]⟩,⟨[(2,2),(2,3),(3,3)],[(2,2),(2,3),(3,3)],[],[(2,2),(2,3),(3,3)]⟩⟩,
      ⟨⟨[(0,0),(2,0),(2,2),(2,3),(3,0),(3,3)],[(0,0),(2,0),(2,2),(2,3),(3,0),(3,3)],[(0,0),(2,0),(2,2),(2,3),(3,0),(3,3)],[]⟩,⟨[],[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,3)],[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,3)],[]⟩,⟨[(2,2)],[(2,2)],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,0),(2,1),(2,3),(3,0),(3,1),(3,2),(3,3)],[(2,2)]⟩,⟨[(2,2),(2,3),(3,3)],[(2,2),(2,3),(3,3)],[(2,2),(2,3),(3,3)],[(2,2),(2,3),(3,3)]⟩⟩,
      ⟨⟨[],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[],[],[(2,2)],[(2,2)]⟩,⟨[],[],[],[(2,2),(2,3),(3,3)]⟩⟩
    ⟩,
    ⟨
      ⟨⟨[(0,0),(3,0),(3,3)],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[(3,3)],[],[],[(3,3)]⟩⟩,
      ⟨⟨[(0,0),(3,0),(3,3)],[(0,0),(3,0),(3,3)],[],[]⟩,⟨[],[(0,0),(0,1),(1,1),(3,0),(3,1),(3,3)],[],[]⟩,⟨[],[],[],[]⟩,⟨[(3,3)],[(3,3)],[],[(3,3)]⟩⟩,
      ⟨⟨[(0,0),(3,0),(3,3)],[(0,0),(3,0),(3,3)],[(0,0),(3,0),(3,3)],[]⟩,⟨[],[(0,0),(0,1),(1,1),(3,0),(3,1),(3,3)],[(0,0),(0,1),(1,1),(3,0),(3,1),(3,3)],[]⟩,⟨[],[],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(3,0),(3,1),(3,2),(3,3)],[]⟩,⟨[(3,3)],[(3,3)],[(3,3)],[(3,3)]⟩⟩,
      ⟨⟨[(0,0),(3,0),(3,3)],[(0,0),(3,0),(3,3)],[(0,0),(3,0),(3,3)],[(0,0),(3,0),(3,3)]⟩,⟨[],[(0,0),(0,1),(1,1),(3,0),(3,1),(3,3)],[(0,0),(0,1),(1,1),(3,0),(3,1),(3,3)],[(0,0),(0,1),(1,1),(3,0),(3,1),(3,3)]⟩,⟨[],[],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(3,0),(3,1),(3,2),(3,3)],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(3,0),(3,1),(3,2),(3,3)]⟩,⟨[(3,3)],[(3,3)],[(3,3)],[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,0),(3,1),(3,2)]⟩⟩
    ⟩
  ⟩

private def v23RightTbl : T4 (T4 (T4 (T4 (List (Nat × Nat))))) :=
  ⟨
    ⟨
      ⟨⟨[(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3)],[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[(0,0),(0,2),(0,3),(2,2),(3,2),(3,3)],[(0,0),(0,3),(3,3)]⟩,⟨[(0,0)],[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[(0,0),(0,2),(0,3),(2,2),(3,2),(3,3)],[(0,0),(0,3),(3,3)]⟩,⟨[(0,0)],[],[(0,0),(0,2),(0,3),(2,2),(3,2),(3,3)],[(0,0),(0,3),(3,3)]⟩,⟨[(0,0)],[],[],[(0,0),(0,3),(3,3)]⟩⟩,
      ⟨⟨[(0,0),(1,0),(1,1)],[(1,1)],[],[]⟩,⟨[],[(1,1)],[],[]⟩,⟨[],[],[],[]⟩,⟨[],[],[],[]⟩⟩,
      ⟨⟨[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)],[(1,1),(2,1),(2,2)],[(2,2)],[]⟩,⟨[],[(1,1),(2,1),(2,2)],[(2,2)],[]⟩,⟨[],[],[(2,2)],[]⟩,⟨[],[],[],[]⟩⟩,
      ⟨⟨[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3)],[(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[(2,2),(3,2),(3,3)],[(3,3)]⟩,⟨[],[(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[(2,2),(3,2),(3,3)],[(3,3)]⟩,⟨[],[],[(2,2),(3,2),(3,3)],[(3,3)]⟩,⟨[],[],[],[(3,3)]⟩⟩
    ⟩,
    ⟨
      ⟨⟨[(0,0)],[],[],[]⟩,⟨[(0,0)],[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[(0,0),(0,2),(0,3),(2,2),(3,2),(3,3)],[(0,0),(0,3),(3,3)]⟩,⟨[(0,0)],[],[(0,0),(0,2),(0,3),(2,2),(3,2),(3,3)],[(0,0),(0,3),(3,3)]⟩,⟨[(0,0)],[],[],[(0,0),(0,3),(3,3)]⟩⟩,
      ⟨⟨[(0,0),(1,0),(1,1)],[(1,1)],[],[]⟩,⟨[(0,0),(1,0),(1,1)],[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(2,1),(2,2),(3,1),(3,2),(3,3)],[(0,0),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2),(3,3)],[(0,0),(0,3),(1,0),(1,1),(1,3),(3,3)]⟩,⟨[(0,0),(1,0),(1,1)],[(1,1)],[(0,0),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2),(3,3)],[(0,0),(0,3),(1,0),(1,1),(1,3),(3,3)]⟩,⟨[(0,0),(1,0),(1,1)],[(1,1)],[],[(0,0),(0,3),(1,0),(1,1),(1,3),(3,3)]⟩⟩,
      ⟨⟨[],[],[],[]⟩,⟨[],[(1,1),(2,1),(2,2)],[(2,2)],[]⟩,⟨[],[],[(2,2)],[]⟩,⟨[],[],[],[]⟩⟩,
      ⟨⟨[],[],[],[]⟩,⟨[],[(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[(2,2),(3,2),(3,3)],[(3,3)]⟩,⟨[],[],[(2,2),(3,2),(3,3)],[(3,3)]⟩,⟨[],[],[],[(3,3)]⟩⟩
    ⟩,
    ⟨
      ⟨⟨[(0,0)],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[(0,0)],[],[(0,0),(0,2),(0,3),(2,2),(3,2),(3,3)],[(0,0),(0,3),(3,3)]⟩,⟨[(0,0)],[],[],[(0,0),(0,3),(3,3)]⟩⟩,
      ⟨⟨[(0,0),(1,0),(1,1)],[(1,1)],[],[]⟩,⟨[],[(1,1)],[],[]⟩,⟨[(0,0),(1,0),(1,1)],[(1,1)],[(0,0),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2),(3,3)],[(0,0),(0,3),(1,0),(1,1),(1,3),(3,3)]⟩,⟨[(0,0),(1,0),(1,1)],[(1,1)],[],[(0,0),(0,3),(1,0),(1,1),(1,3),(3,3)]⟩⟩,
      ⟨⟨[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)],[(1,1),(2,1),(2,2)],[(2,2)],[]⟩,⟨[],[(1,1),(2,1),(2,2)],[(2,2)],[]⟩,⟨[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)],[(1,1),(2,1),(2,2)],[(0,0),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,3),(3,2),(3,3)],[(0,0),(0,3),(1,0),(1,1),(1,3),(2,0),(2,1),(2,2),(2,3),(3,3)]⟩,⟨[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)],[(1,1),(2,1),(2,2)],[(2,2)],[(0,0),(0,3),(1,0),(1,1),(1,3),(2,0),(2,1),(2,2),(2,3),(3,3)]⟩⟩,
      ⟨⟨[],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[],[],[(2,2),(3,2),(3,3)],[(3,3)]⟩,⟨[],[],[],[(3,3)]⟩⟩
    ⟩,
    ⟨
      ⟨⟨[(0,0)],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[],[],[],[]⟩,⟨[(0,0)],[],[],[(0,0),(0,3),(3,3)]⟩⟩,
      ⟨⟨[(0,0),(1,0),(1,1)],[(1,1)],[],[]⟩,⟨[],[(1,1)],[],[]⟩,⟨[],[],[],[]⟩,⟨[(0,0),(1,0),(1,1)],[(1,1)],[],[(0,0),(0,3),(1,0),(1,1),(1,3),(3,3)]⟩⟩,
      ⟨⟨[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)],[(1,1),(2,1),(2,2)],[(2,2)],[]⟩,⟨[],[(1,1),(2,1),(2,2)],[(2,2)],[]⟩,⟨[],[],[(2,2)],[]⟩,⟨[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)],[(1,1),(2,1),(2,2)],[(2,2)],[(0,0),(0,3),(1,0),(1,1),(1,3),(2,0),(2,1),(2,2),(2,3),(3,3)]⟩⟩,
      ⟨⟨[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3)],[(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[(2,2),(3,2),(3,3)],[(3,3)]⟩,⟨[],[(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[(2,2),(3,2),(3,3)],[(3,3)]⟩,⟨[],[],[(2,2),(3,2),(3,3)],[(3,3)]⟩,⟨[(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3)],[(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)],[(2,2),(3,2),(3,3)],[(0,0),(0,3),(1,0),(1,1),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2)]⟩⟩
    ⟩
  ⟩

private def v32Top (a b c d : Nat) : List (Nat × Nat) := getTbl4 v32TopTbl a b c d
private def v32Bot (a b c d : Nat) : List (Nat × Nat) := getTbl4 v32BotTbl a b c d
private def v23Left (a b c d : Nat) : List (Nat × Nat) := getTbl4 v23LeftTbl a b c d
private def v23Right (a b c d : Nat) : List (Nat × Nat) := getTbl4 v23RightTbl a b c d

private def nodupB : List (Nat × Nat) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs

private theorem nodup_of_nodupB {l : List (Nat × Nat)} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hm
    have hc := List.contains_iff_mem.mpr hm
    rw [h.1] at hc
    exact Bool.false_ne_true hc

private def checkTbl (tbl : Nat → Nat → Nat → Nat → List (Nat × Nat))
    (p : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  all4 fun a => all4 fun b => all4 fun c => all4 fun d =>
    let xs := tbl a b c d
    (xs.all fun (x, y) => (x < 4) && (y < 4)) &&
    (all4 fun x => all4 fun y => (xs.contains (x, y)) == p a b c d x y) &&
    nodupB xs

private theorem check_top : checkTbl v32Top (fun a b c d x y => v32B x y a b c d) = true := by decide +kernel
private theorem check_bot : checkTbl v32Bot (fun a b c d x y => v32B a b c d x y) = true := by decide +kernel
private theorem check_left : checkTbl v23Left (fun a b c d x y => v23B x a b y c d) = true := by decide +kernel
private theorem check_right : checkTbl v23Right (fun a b c d x y => v23B a b x c d y) = true := by decide +kernel

private theorem tbl_spec (tbl : Nat → Nat → Nat → Nat → List (Nat × Nat))
    (p : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (hc : checkTbl tbl p = true)
    (a b c d : Fin 4) :
    (tbl a.val b.val c.val d.val).Nodup ∧
    (∀ x y : Nat, (x, y) ∈ tbl a.val b.val c.val d.val ↔
      x < 4 ∧ y < 4 ∧ p a.val b.val c.val d.val x y = true) := by
  unfold checkTbl at hc
  rw [all4_iff] at hc; have hc := hc a
  rw [all4_iff] at hc; have hc := hc b
  rw [all4_iff] at hc; have hc := hc c
  rw [all4_iff] at hc; have hc := hc d
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨hbd, hiff⟩, hnd⟩
  refine ⟨nodup_of_nodupB hnd, fun x y => ?_⟩
  constructor
  · intro hmem
    have hxy := List.all_eq_true.mp hbd (x, y) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxy
    rw [all4_iff] at hiff; have h1 := hiff ⟨x, hxy.1⟩
    rw [all4_iff] at h1; have h2 := h1 ⟨y, hxy.2⟩
    simp only [beq_iff_eq] at h2
    have hm : (tbl a.val b.val c.val d.val).contains (x, y) = true :=
      List.contains_iff_mem.mpr hmem
    exact ⟨hxy.1, hxy.2, h2.symm.trans hm⟩
  · rintro ⟨hx, hy, hp⟩
    rw [all4_iff] at hiff; have h1 := hiff ⟨x, hx⟩
    rw [all4_iff] at h1; have h2 := h1 ⟨y, hy⟩
    simp only [beq_iff_eq] at h2
    exact List.contains_iff_mem.mp (h2.trans hp)

-- ============================================================================
-- Helper lemmas for foldl / list sums / triples / toGrid
-- ============================================================================

private theorem foldl_add_const {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun s x => s + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem pair_list_sum_eq (l : List (Nat × Nat)) (p : Nat → Nat → Bool)
    (hnd : l.Nodup)
    (hmem : ∀ x y : Nat, (x, y) ∈ l ↔ x < 4 ∧ y < 4 ∧ p x y = true)
    (g : Nat × Nat → Nat) :
    (l.map g).sum =
      ∑ x : Fin 4, ∑ y : Fin 4, if p x.val y.val = true then g (x.val, y.val) else 0 := by
  have h1 : (l.map g).sum = ∑ q ∈ l.toFinset, g q := by
    rw [List.sum_toFinset _ hnd]
  rw [h1, ← Fintype.sum_prod_type', ← Finset.sum_filter]
  refine Finset.sum_bij (fun q hq => (⟨q.1, ((hmem q.1 q.2).mp (List.mem_toFinset.mp hq)).1⟩,
      ⟨q.2, ((hmem q.1 q.2).mp (List.mem_toFinset.mp hq)).2.1⟩)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((hmem q.1 q.2).mp (List.mem_toFinset.mp hq)).2.2
  · intro q1 _ q2 _ heq
    cases q1; cases q2
    simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    exact Prod.ext heq.1 heq.2
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    exact ⟨(x.val, y.val), List.mem_toFinset.mpr ((hmem x.val y.val).mpr ⟨x.isLt, y.isLt, hxy⟩), rfl⟩
  · intro _ _; rfl

private theorem triple_list_sum_eq (l : List (Nat × Nat × Nat)) (p : Nat → Nat → Nat → Bool)
    (hnd : l.Nodup)
    (hmem : ∀ x y z : Nat, (x, y, z) ∈ l ↔ x < 4 ∧ y < 4 ∧ z < 4 ∧ p x y z = true)
    (g : Nat × Nat × Nat → Nat) :
    (l.map g).sum =
      ∑ x : Fin 4, ∑ y : Fin 4, ∑ z : Fin 4,
        if p x.val y.val z.val = true then g (x.val, y.val, z.val) else 0 := by
  have h1 : (l.map g).sum = ∑ q ∈ l.toFinset, g q := by
    rw [List.sum_toFinset _ hnd]
  rw [h1]
  have hprod : (∑ q ∈ Finset.univ.filter (fun q : Fin 4 × Fin 4 × Fin 4 => p q.1.val q.2.1.val q.2.2.val = true),
      g (q.1.val, q.2.1.val, q.2.2.val)) =
      ∑ x : Fin 4, ∑ y : Fin 4, ∑ z : Fin 4,
        if p x.val y.val z.val = true then g (x.val, y.val, z.val) else 0 := by
    rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type]
  rw [← hprod]
  refine Finset.sum_bij (fun q hq =>
      (⟨q.1, ((hmem q.1 q.2.1 q.2.2).mp (List.mem_toFinset.mp hq)).1⟩,
       ⟨q.2.1, ((hmem q.1 q.2.1 q.2.2).mp (List.mem_toFinset.mp hq)).2.1⟩,
       ⟨q.2.2, ((hmem q.1 q.2.1 q.2.2).mp (List.mem_toFinset.mp hq)).2.2.1⟩)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((hmem q.1 q.2.1 q.2.2).mp (List.mem_toFinset.mp hq)).2.2.2
  · intro q1 _ q2 _ heq
    rcases q1 with ⟨a1, b1, c1⟩; rcases q2 with ⟨a2, b2, c2⟩
    simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩; rfl
  · intro ⟨x, y, z⟩ hxyz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxyz
    exact ⟨(x.val, y.val, z.val),
      List.mem_toFinset.mpr ((hmem x.val y.val z.val).mpr ⟨x.isLt, y.isLt, z.isLt, hxyz⟩), rfl⟩
  · intro _ _; rfl

private def extTriples (l : List (Nat × Nat)) (cond : Nat → Nat → Nat → Bool) :
    List (Nat × Nat × Nat) :=
  l.foldl (fun acc (a, b) =>
    fold4 acc fun acc2 c => if cond a b c then (a, b, c) :: acc2 else acc2) []

private theorem extTriples_spec (l : List (Nat × Nat)) (p : Nat → Nat → Bool)
    (cond : Nat → Nat → Nat → Bool)
    (hnd : l.Nodup) (hmem : ∀ a b, (a, b) ∈ l ↔ a < 4 ∧ b < 4 ∧ p a b = true) :
    (extTriples l cond).Nodup ∧
    (∀ a b c, (a, b, c) ∈ extTriples l cond ↔
      a < 4 ∧ b < 4 ∧ c < 4 ∧ p a b = true ∧ cond a b c = true) := by
  have step_aux : ∀ (acc : List (Nat × Nat × Nat)) (a b : Nat),
      acc.Nodup → (∀ c, (a, b, c) ∉ acc) →
      let r := fold4 acc fun acc2 c => if cond a b c then (a, b, c) :: acc2 else acc2
      r.Nodup ∧ (∀ x y z, (x, y, z) ∈ r ↔
        (x, y, z) ∈ acc ∨ (x = a ∧ y = b ∧ z < 4 ∧ cond a b z = true)) := by
    intro acc a b hacc hnot
    dsimp only [fold4]
    have hstep : ∀ (k : Nat) (cur : List (Nat × Nat × Nat)),
        cur.Nodup → (∀ c ≥ k, (a, b, c) ∉ cur) →
        let nxt := if cond a b k then (a, b, k) :: cur else cur
        nxt.Nodup ∧ (∀ x y z, (x, y, z) ∈ nxt ↔ (x, y, z) ∈ cur ∨ (x = a ∧ y = b ∧ z = k ∧ cond a b k = true)) := by
      intro k cur hcur hge
      by_cases hc : cond a b k = true
      · simp only [hc, ↓reduceIte, List.nodup_cons, List.mem_cons, Prod.mk.injEq]
        refine ⟨⟨hge k le_rfl, hcur⟩, fun x y z => ?_⟩
        constructor
        · rintro (⟨rfl, rfl, rfl⟩ | h)
          · exact Or.inr ⟨rfl, rfl, rfl, trivial⟩
          · exact Or.inl h
        · rintro (h | ⟨rfl, rfl, rfl, _⟩)
          · exact Or.inr h
          · exact Or.inl ⟨rfl, rfl, rfl⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hcur, fun x y z => ?_⟩
        simp only [and_false, or_false]
    have s0 := hstep 0 acc hacc (fun c _ => hnot c)
    have s1 := hstep 1 _ s0.1 (fun c hc h => by
      rcases (s0.2 a b c).mp h with h1 | ⟨_, _, h2, _⟩
      · exact hnot c h1
      · omega)
    have s2 := hstep 2 _ s1.1 (fun c hc h => by
      rcases (s1.2 a b c).mp h with h1 | ⟨_, _, h2, _⟩
      · rcases (s0.2 a b c).mp h1 with h3 | ⟨_, _, h4, _⟩
        · exact hnot c h3
        · omega
      · omega)
    have s3 := hstep 3 _ s2.1 (fun c hc h => by
      rcases (s2.2 a b c).mp h with h1 | ⟨_, _, h2, _⟩
      · rcases (s1.2 a b c).mp h1 with h3 | ⟨_, _, h4, _⟩
        · rcases (s0.2 a b c).mp h3 with h5 | ⟨_, _, h6, _⟩
          · exact hnot c h5
          · omega
        · omega
      · omega)
    refine ⟨s3.1, fun x y z => ?_⟩
    rw [s3.2, s2.2, s1.2, s0.2]
    constructor
    · rintro ((((h | ⟨rfl, rfl, rfl, hc⟩) | ⟨rfl, rfl, rfl, hc⟩) | ⟨rfl, rfl, rfl, hc⟩) | ⟨rfl, rfl, rfl, hc⟩)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, rfl, by omega, hc⟩
      · exact Or.inr ⟨rfl, rfl, by omega, hc⟩
      · exact Or.inr ⟨rfl, rfl, by omega, hc⟩
      · exact Or.inr ⟨rfl, rfl, by omega, hc⟩
    · rintro (h | ⟨rfl, rfl, hz, hc⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, rfl, rfl, hc⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨rfl, rfl, rfl, hc⟩))
        · exact Or.inl (Or.inr ⟨rfl, rfl, rfl, hc⟩)
        · exact Or.inr ⟨rfl, rfl, rfl, hc⟩
  suffices hgen : ∀ (xs : List (Nat × Nat)) (acc : List (Nat × Nat × Nat)),
      xs.Nodup → acc.Nodup → (∀ a b c, (a, b) ∈ xs → (a, b, c) ∉ acc) →
      let r := xs.foldl (fun acc (a, b) => fold4 acc fun acc2 c => if cond a b c then (a, b, c) :: acc2 else acc2) acc
      r.Nodup ∧ (∀ x y z, (x, y, z) ∈ r ↔
        (x, y, z) ∈ acc ∨ ((x, y) ∈ xs ∧ z < 4 ∧ cond x y z = true)) by
    have h0 := hgen l [] hnd List.nodup_nil (fun _ _ _ _ => List.not_mem_nil)
    refine ⟨h0.1, fun a b c => ?_⟩
    unfold extTriples
    rw [h0.2]
    simp only [List.not_mem_nil, false_or, hmem]
    tauto
  intro xs
  induction xs with
  | nil =>
    intro acc _ hacc _
    exact ⟨hacc, fun _ _ _ => by simp⟩
  | cons hd tl ih =>
    intro acc hxs hacc hdisj
    rcases hd with ⟨a, b⟩
    rw [List.nodup_cons] at hxs
    have hs := step_aux acc a b hacc (fun c => hdisj a b c (List.mem_cons_self ..))
    have hres := ih _ hxs.2 hs.1 (fun x y z hxy hmem' => by
      rcases (hs.2 x y z).mp hmem' with h1 | ⟨rfl, rfl, _, _⟩
      · exact hdisj x y z (List.mem_cons_of_mem _ hxy) h1
      · exact hxs.1 hxy)
    refine ⟨hres.1, fun x y z => ?_⟩
    rw [List.foldl_cons, hres.2, hs.2]
    simp only [List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ((h | ⟨rfl, rfl, hz, hc⟩) | ⟨htl, hz, hc⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hz, hc⟩
      · exact Or.inr ⟨Or.inr htl, hz, hc⟩
    · rintro (h | ⟨⟨rfl, rfl⟩ | htl, hz, hc⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨rfl, rfl, hz, hc⟩)
      · exact Or.inr ⟨htl, hz, hc⟩

private def toGrid (K : ℕ) (v : Fin K → Fin K → Fin 4) : List (List Nat) :=
  List.ofFn fun i : Fin K => List.ofFn fun j : Fin K => (v i j).val

private def atG (g : List (List Nat)) (i j : Nat) : Nat := (g.getD i []).getD j 0

private theorem atG_toGrid {K : ℕ} (v : Fin K → Fin K → Fin 4) (i j : Fin K) :
    atG (toGrid K v) i.val j.val = (v i j).val := by
  simp [atG, toGrid]

-- ============================================================================
-- Exact norm33 (265) and norm44 (1284) enumerations + a(1), a(2), a(3)
-- ============================================================================

private def sumNorm33 (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Nat :=
  sum4 fun a1 => sum4 fun a2 =>
  sum4 fun b0 => sum4 fun b1 => sum4 fun b2 =>
    if v23B 0 a1 a2 b0 b1 b2 then
      (v32Bot 0 a1 b0 b1).foldl (fun s (c0, c1) =>
        s + sum4 fun c2 =>
          if v23B b0 b1 b2 c0 c1 c2 && v32B a1 a2 b1 b2 c1 c2 then
            f a1 a2 b0 b1 b2 c0 c1 c2
          else 0) 0
    else 0

private def allNorm33 (p : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  all4 fun a1 => all4 fun a2 =>
  all4 fun b0 => all4 fun b1 => all4 fun b2 =>
    if v23B 0 a1 a2 b0 b1 b2 then
      (v32Bot 0 a1 b0 b1).all fun (c0, c1) =>
        all4 fun c2 =>
          if v23B b0 b1 b2 c0 c1 c2 && v32B a1 a2 b1 b2 c1 c2 then
            p a1 a2 b0 b1 b2 c0 c1 c2
          else true
    else true

private theorem good33_iff (v : Fin 3 → Fin 3 → Fin 4) :
    Good v ↔
      v23B (v 0 0).val (v 0 1).val (v 0 2).val (v 1 0).val (v 1 1).val (v 1 2).val = true ∧
      v23B (v 1 0).val (v 1 1).val (v 1 2).val (v 2 0).val (v 2 1).val (v 2 2).val = true ∧
      v32B (v 0 0).val (v 0 1).val (v 1 0).val (v 1 1).val (v 2 0).val (v 2 1).val = true ∧
      v32B (v 0 1).val (v 0 2).val (v 1 1).val (v 1 2).val (v 2 1).val (v 2 2).val = true := by
  rw [good_iff]
  constructor
  · rintro ⟨h23, h32⟩
    exact ⟨h23 0 0 (by omega) (by omega), h23 1 0 (by omega) (by omega),
           h32 0 0 (by omega) (by omega), h32 0 1 (by omega) (by omega)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
    · have hj0 : j = 0 := by omega
      subst hj0
      have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl
      · exact h1
      · exact h2
    · have hi0 : i = 0 := by omega
      subst hi0
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · exact h3
      · exact h4

private theorem allNorm33_sound (p : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (hp : allNorm33 p = true) (v : Fin 3 → Fin 3 → Fin 4) (hv : Good v) (h0 : v 0 0 = 0) :
    p (v 0 1).val (v 0 2).val (v 1 0).val (v 1 1).val (v 1 2).val (v 2 0).val (v 2 1).val (v 2 2).val = true := by
  rw [good33_iff] at hv
  rcases hv with ⟨h23a, h23b, h32a, h32b⟩
  simp only [h0, Fin.val_zero] at h23a h32a
  unfold allNorm33 at hp
  rw [all4_iff] at hp; have hp := hp (v 0 1)
  rw [all4_iff] at hp; have hp := hp (v 0 2)
  rw [all4_iff] at hp; have hp := hp (v 1 0)
  rw [all4_iff] at hp; have hp := hp (v 1 1)
  rw [all4_iff] at hp; have hp := hp (v 1 2)
  rw [if_pos h23a] at hp
  have hmem : ((v 2 0).val, (v 2 1).val) ∈ v32Bot 0 (v 0 1).val (v 1 0).val (v 1 1).val := by
    have hs := (tbl_spec v32Bot _ check_bot 0 (v 0 1) (v 1 0) (v 1 1)).2 (v 2 0).val (v 2 1).val
    exact hs.mpr ⟨(v 2 0).isLt, (v 2 1).isLt, h32a⟩
  have hp2 := List.all_eq_true.mp hp _ hmem
  rw [all4_iff] at hp2
  have hp3 := hp2 (v 2 2)
  rw [if_pos (by simp [h23b, h32b])] at hp3
  exact hp3

private def mk33 (a1 a2 b0 b1 b2 c0 c1 c2 : Fin 4) : Fin 3 → Fin 3 → Fin 4
  | 0, 0 => 0
  | 0, 1 => a1
  | 0, 2 => a2
  | 1, 0 => b0
  | 1, 1 => b1
  | 1, 2 => b2
  | 2, 0 => c0
  | 2, 1 => c1
  | 2, 2 => c2

private theorem sum_norm33_eq (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    {d : DecidablePred fun v : Fin 3 → Fin 3 → Fin 4 => Good v ∧ v 0 0 = 0} :
    (∑ v ∈ (@Finset.filter _ (fun v : Fin 3 → Fin 3 → Fin 4 => Good v ∧ v 0 0 = 0) d Finset.univ),
      f (v 0 1).val (v 0 2).val (v 1 0).val (v 1 1).val (v 1 2).val (v 2 0).val (v 2 1).val (v 2 2).val) =
    sumNorm33 f := by
  classical
  have hdec : (@Finset.filter _ (fun v : Fin 3 → Fin 3 → Fin 4 => Good v ∧ v 0 0 = 0) d Finset.univ) =
      Finset.univ.filter (fun v : Fin 3 → Fin 3 → Fin 4 => Good v ∧ v 0 0 = 0) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hdec]
  have hsum : (∑ v ∈ (Finset.univ.filter fun v : Fin 3 → Fin 3 → Fin 4 => Good v ∧ v 0 0 = 0),
      f (v 0 1).val (v 0 2).val (v 1 0).val (v 1 1).val (v 1 2).val (v 2 0).val (v 2 1).val (v 2 2).val) =
      ∑ a1 : Fin 4, ∑ a2 : Fin 4, ∑ b0 : Fin 4, ∑ b1 : Fin 4, ∑ b2 : Fin 4,
      ∑ c0 : Fin 4, ∑ c1 : Fin 4, ∑ c2 : Fin 4,
        if Good (mk33 a1 a2 b0 b1 b2 c0 c1 c2) then
          f a1.val a2.val b0.val b1.val b2.val c0.val c1.val c2.val
        else 0 := by
    let e : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃
        {v : Fin 3 → Fin 3 → Fin 4 // v 0 0 = 0} :=
      { toFun := fun (a1, a2, b0, b1, b2, c0, c1, c2) => ⟨mk33 a1 a2 b0 b1 b2 c0 c1 c2, rfl⟩,
         invFun := fun ⟨v, _⟩ => (v 0 1, v 0 2, v 1 0, v 1 1, v 1 2, v 2 0, v 2 1, v 2 2),
         left_inv := fun (_, _, _, _, _, _, _, _) => rfl,
         right_inv := fun ⟨v, h0⟩ => by
           ext i j; fin_cases i <;> fin_cases j <;> simp [mk33, h0] }
    rw [Finset.sum_filter]
    have hsub : (∑ v : Fin 3 → Fin 3 → Fin 4,
        if Good v ∧ v 0 0 = 0 then
          f (v 0 1).val (v 0 2).val (v 1 0).val (v 1 1).val (v 1 2).val (v 2 0).val (v 2 1).val (v 2 2).val
        else 0) =
        ∑ v : {v : Fin 3 → Fin 3 → Fin 4 // v 0 0 = 0},
          if Good v.1 then
            f (v.1 0 1).val (v.1 0 2).val (v.1 1 0).val (v.1 1 1).val (v.1 1 2).val (v.1 2 0).val (v.1 2 1).val (v.1 2 2).val
          else 0 := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun v : Fin 3 → Fin 3 → Fin 4 => v 0 0 = 0)]
      have hz : (∑ v : {v : Fin 3 → Fin 3 → Fin 4 // ¬ v 0 0 = 0},
          if Good v.1 ∧ v.1 0 0 = 0 then
            f (v.1 0 1).val (v.1 0 2).val (v.1 1 0).val (v.1 1 1).val (v.1 1 2).val (v.1 2 0).val (v.1 2 1).val (v.1 2 2).val
          else 0) = 0 :=
        Finset.sum_eq_zero fun v _ => if_neg (fun h => v.2 h.2)
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun v _ => by
        simp only [v.2, and_true]
    rw [hsub, ← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk, mk33, Fintype.sum_prod_type]
  rw [hsum]
  unfold sumNorm33
  simp only [sum4_eq_fin_sum]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
    Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ =>
    Finset.sum_congr rfl fun b2 _ => ?_
  by_cases h23a : v23B 0 a1.val a2.val b0.val b1.val b2.val = true
  · rw [if_pos h23a]
    rw [foldl_add_const, zero_add]
    have hsp := tbl_spec v32Bot _ check_bot 0 a1 b0 b1
    simp only [Fin.val_zero] at hsp
    rw [pair_list_sum_eq _ _ hsp.1 hsp.2]
    refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ => ?_
    by_cases h32a : v32B 0 a1.val b0.val b1.val c0.val c1.val = true
    · rw [if_pos h32a]
      refine Finset.sum_congr rfl fun c2 _ => ?_
      have hG : Good (mk33 a1 a2 b0 b1 b2 c0 c1 c2) ↔
          (v23B b0.val b1.val b2.val c0.val c1.val c2.val &&
           v32B a1.val a2.val b1.val b2.val c1.val c2.val) = true := by
        rw [good33_iff]
        simp only [mk33, Fin.val_zero, h23a, h32a, true_and, Bool.and_eq_true]
      simp only [hG]
    · rw [if_neg h32a]
      refine Finset.sum_eq_zero fun c2 _ => if_neg fun hg => ?_
      rw [good33_iff] at hg
      simp only [mk33, Fin.val_zero] at hg
      exact h32a hg.2.2.1
  · rw [if_neg h23a]
    refine Finset.sum_eq_zero fun c0 _ => Finset.sum_eq_zero fun c1 _ =>
      Finset.sum_eq_zero fun c2 _ => if_neg fun hg => ?_
    rw [good33_iff] at hg
    simp only [mk33, Fin.val_zero] at hg
    exact h23a hg.1

private def norm44Inner (f : List (List Nat) → Nat) (a1 a2 b0 b1 b2 c0 c1 c2 : Nat) : Nat :=
  let rcs := extTriples (v23Right a1 a2 b1 b2) fun r0 r1 r2 =>
    v23B b1 b2 r1 c1 c2 r2 && v32B a2 r0 b2 r1 c2 r2
  let brs := extTriples (v32Bot b0 b1 c0 c1) fun d0 d1 d2 =>
    v23B c0 c1 c2 d0 d1 d2 && v32B b1 b2 c1 c2 d1 d2
  rcs.foldl (fun s1 (r0, r1, r2) =>
    s1 + brs.foldl (fun s2 (d0, d1, d2) =>
      s2 + sum4 fun x =>
        if v23B c1 c2 r2 d1 d2 x && v32B b2 r1 c2 r2 d2 x then
          f [[0,a1,a2,r0],[b0,b1,b2,r1],[c0,c1,c2,r2],[d0,d1,d2,x]]
        else 0) 0) 0

private def sumNorm44 (f : List (List Nat) → Nat) : Nat :=
  sumNorm33 (norm44Inner f)

private def allNorm44 (p : List (List Nat) → Bool) : Bool :=
  allNorm33 fun a1 a2 b0 b1 b2 c0 c1 c2 =>
    let rcs := extTriples (v23Right a1 a2 b1 b2) fun r0 r1 r2 =>
      v23B b1 b2 r1 c1 c2 r2 && v32B a2 r0 b2 r1 c2 r2
    let brs := extTriples (v32Bot b0 b1 c0 c1) fun d0 d1 d2 =>
      v23B c0 c1 c2 d0 d1 d2 && v32B b1 b2 c1 c2 d1 d2
    rcs.all fun (r0, r1, r2) =>
      brs.all fun (d0, d1, d2) =>
        all4 fun x =>
          if v23B c1 c2 r2 d1 d2 x && v32B b2 r1 c2 r2 d2 x then
            p [[0,a1,a2,r0],[b0,b1,b2,r1],[c0,c1,c2,r2],[d0,d1,d2,x]]
          else true

private theorem good44_iff (v : Fin 4 → Fin 4 → Fin 4) :
    Good v ↔
      Good (subgrid v 0 0 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) ∧
      (v23B (v 0 1).val (v 0 2).val (v 0 3).val (v 1 1).val (v 1 2).val (v 1 3).val = true ∧
       v23B (v 1 1).val (v 1 2).val (v 1 3).val (v 2 1).val (v 2 2).val (v 2 3).val = true ∧
       v32B (v 0 2).val (v 0 3).val (v 1 2).val (v 1 3).val (v 2 2).val (v 2 3).val = true) ∧
      (v32B (v 1 0).val (v 1 1).val (v 2 0).val (v 2 1).val (v 3 0).val (v 3 1).val = true ∧
       v23B (v 2 0).val (v 2 1).val (v 2 2).val (v 3 0).val (v 3 1).val (v 3 2).val = true ∧
       v32B (v 1 1).val (v 1 2).val (v 2 1).val (v 2 2).val (v 3 1).val (v 3 2).val = true) ∧
      (v23B (v 2 1).val (v 2 2).val (v 2 3).val (v 3 1).val (v 3 2).val (v 3 3).val = true ∧
       v32B (v 1 2).val (v 1 3).val (v 2 2).val (v 2 3).val (v 3 2).val (v 3 3).val = true) := by
  constructor
  · intro hv
    refine ⟨good_subgrid v hv 0 0 (by omega) (by omega), ?_⟩
    rw [good_iff] at hv
    exact ⟨⟨hv.1 0 1 (by omega) (by omega), hv.1 1 1 (by omega) (by omega), hv.2 0 2 (by omega) (by omega)⟩,
           ⟨hv.2 1 0 (by omega) (by omega), hv.1 2 0 (by omega) (by omega), hv.2 1 1 (by omega) (by omega)⟩,
           ⟨hv.1 2 1 (by omega) (by omega), hv.2 1 2 (by omega) (by omega)⟩⟩
  · rintro ⟨h33, ⟨hr1, hr2, hr3⟩, ⟨hb1, hb2, hb3⟩, ⟨hx1, hx2⟩⟩
    rw [good33_iff] at h33
    simp only [subgrid] at h33
    rw [good_iff]
    refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
    · have : (i = 0 ∨ i = 1 ∨ i = 2) ∧ (j = 0 ∨ j = 1) := ⟨by omega, by omega⟩
      rcases this with ⟨rfl | rfl | rfl, rfl | rfl⟩
      · exact h33.1
      · exact hr1
      · exact h33.2.1
      · exact hr2
      · exact hb2
      · exact hx1
    · have : (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1 ∨ j = 2) := ⟨by omega, by omega⟩
      rcases this with ⟨rfl | rfl, rfl | rfl | rfl⟩
      · exact h33.2.2.1
      · exact h33.2.2.2
      · exact hr3
      · exact hb1
      · exact hb3
      · exact hx2

private theorem toGrid4_eq (v : Fin 4 → Fin 4 → Fin 4) (h0 : v 0 0 = 0) :
    toGrid 4 v =
      [[0, (v 0 1).val, (v 0 2).val, (v 0 3).val],
       [(v 1 0).val, (v 1 1).val, (v 1 2).val, (v 1 3).val],
       [(v 2 0).val, (v 2 1).val, (v 2 2).val, (v 2 3).val],
       [(v 3 0).val, (v 3 1).val, (v 3 2).val, (v 3 3).val]] := by
  simp [toGrid, List.ofFn_succ, h0]

private theorem allNorm44_sound (p : List (List Nat) → Bool) (hp : allNorm44 p = true)
    (v : Fin 4 → Fin 4 → Fin 4) (hv : Good v) (h0 : v 0 0 = 0) :
    p (toGrid 4 v) = true := by
  rw [good44_iff] at hv
  rcases hv with ⟨h33, ⟨hr1, hr2, hr3⟩, ⟨hb1, hb2, hb3⟩, ⟨hx1, hx2⟩⟩
  have h1 := allNorm33_sound _ hp (subgrid v 0 0 (by omega) (by omega)) h33 (by simp [subgrid, h0])
  have hsub_eq : ∀ i j : Fin 3, subgrid v 0 0 (by omega) (by omega) i j = v ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ :=
    fun _ _ => by simp [subgrid]
  simp only [hsub_eq] at h1
  have hspR := tbl_spec v23Right _ check_right (v 0 1) (v 0 2) (v 1 1) (v 1 2)
  let condR := fun r0 r1 r2 =>
    v23B (v 1 1).val (v 1 2).val r1 (v 2 1).val (v 2 2).val r2 &&
    v32B (v 0 2).val r0 (v 1 2).val r1 (v 2 2).val r2
  have hrc := (extTriples_spec _ _ condR hspR.1 hspR.2).2 (v 0 3).val (v 1 3).val (v 2 3).val
  have hmR : ((v 0 3).val, (v 1 3).val, (v 2 3).val) ∈
      extTriples (v23Right (v 0 1).val (v 0 2).val (v 1 1).val (v 1 2).val) condR :=
    hrc.mpr ⟨(v 0 3).isLt, (v 1 3).isLt, (v 2 3).isLt, hr1, by simp [condR, hr2, hr3]⟩
  have h2 := List.all_eq_true.mp h1 _ hmR
  have hspB := tbl_spec v32Bot _ check_bot (v 1 0) (v 1 1) (v 2 0) (v 2 1)
  let condB := fun d0 d1 d2 =>
    v23B (v 2 0).val (v 2 1).val (v 2 2).val d0 d1 d2 &&
    v32B (v 1 1).val (v 1 2).val (v 2 1).val (v 2 2).val d1 d2
  have hbr := (extTriples_spec _ _ condB hspB.1 hspB.2).2 (v 3 0).val (v 3 1).val (v 3 2).val
  have hmB : ((v 3 0).val, (v 3 1).val, (v 3 2).val) ∈
      extTriples (v32Bot (v 1 0).val (v 1 1).val (v 2 0).val (v 2 1).val) condB :=
    hbr.mpr ⟨(v 3 0).isLt, (v 3 1).isLt, (v 3 2).isLt, hb1, by simp [condB, hb2, hb3]⟩
  have h3 := List.all_eq_true.mp h2 _ hmB
  rw [all4_iff] at h3
  have h4 := h3 (v 3 3)
  rw [if_pos (by simp [hx1, hx2])] at h4
  rw [toGrid4_eq v h0]
  exact h4

private def mk44 (v3 : Fin 3 → Fin 3 → Fin 4) (r0 r1 r2 d0 d1 d2 x : Fin 4) :
    Fin 4 → Fin 4 → Fin 4
  | 0, 0 => v3 0 0 | 0, 1 => v3 0 1 | 0, 2 => v3 0 2 | 0, 3 => r0
  | 1, 0 => v3 1 0 | 1, 1 => v3 1 1 | 1, 2 => v3 1 2 | 1, 3 => r1
  | 2, 0 => v3 2 0 | 2, 1 => v3 2 1 | 2, 2 => v3 2 2 | 2, 3 => r2
  | 3, 0 => d0     | 3, 1 => d1     | 3, 2 => d2     | 3, 3 => x

private theorem subgrid_mk44 (v3 : Fin 3 → Fin 3 → Fin 4) (r0 r1 r2 d0 d1 d2 x : Fin 4) :
    subgrid (mk44 v3 r0 r1 r2 d0 d1 d2 x) 0 0 (by omega) (by omega) = v3 := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private def mk44Equiv :
    (Fin 3 → Fin 3 → Fin 4) × (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃
    (Fin 4 → Fin 4 → Fin 4) where
  toFun := fun (v3, (r0, r1, r2, d0, d1, d2, x)) => mk44 v3 r0 r1 r2 d0 d1 d2 x
  invFun := fun v => (subgrid v 0 0 (by omega) (by omega),
    (v 0 3, v 1 3, v 2 3, v 3 0, v 3 1, v 3 2, v 3 3))
  left_inv := fun (v3, (r0, r1, r2, d0, d1, d2, x)) => by
    simp only [subgrid_mk44, mk44]
  right_inv := fun v => by
    funext i j; fin_cases i <;> fin_cases j <;> rfl

open Classical in
private theorem sum_norm44_inner (f : List (List Nat) → Nat) (v3 : Fin 3 → Fin 3 → Fin 4)
    (hv3 : Good v3) (h0 : v3 0 0 = 0) :
    (∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4,
      if Good (mk44 v3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) then
        f (toGrid 4 (mk44 v3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2))
      else 0) =
    norm44Inner f (v3 0 1).val (v3 0 2).val (v3 1 0).val (v3 1 1).val (v3 1 2).val
      (v3 2 0).val (v3 2 1).val (v3 2 2).val := by
  simp only [Fintype.sum_prod_type]
  unfold norm44Inner
  rw [foldl_add_const, zero_add]
  have hspR := tbl_spec v23Right _ check_right (v3 0 1) (v3 0 2) (v3 1 1) (v3 1 2)
  have hetR := extTriples_spec _ _
    (fun r0 r1 r2 => v23B (v3 1 1).val (v3 1 2).val r1 (v3 2 1).val (v3 2 2).val r2 &&
      v32B (v3 0 2).val r0 (v3 1 2).val r1 (v3 2 2).val r2) hspR.1 hspR.2
  have hmemR : ∀ r0 r1 r2, (r0, r1, r2) ∈ extTriples (v23Right (v3 0 1).val (v3 0 2).val (v3 1 1).val (v3 1 2).val)
      (fun r0 r1 r2 => v23B (v3 1 1).val (v3 1 2).val r1 (v3 2 1).val (v3 2 2).val r2 &&
        v32B (v3 0 2).val r0 (v3 1 2).val r1 (v3 2 2).val r2) ↔
      r0 < 4 ∧ r1 < 4 ∧ r2 < 4 ∧
      (v23B (v3 0 1).val (v3 0 2).val r0 (v3 1 1).val (v3 1 2).val r1 &&
       v23B (v3 1 1).val (v3 1 2).val r1 (v3 2 1).val (v3 2 2).val r2 &&
       v32B (v3 0 2).val r0 (v3 1 2).val r1 (v3 2 2).val r2) = true := by
    intro r0 r1 r2; rw [hetR.2]; simp only [Bool.and_eq_true, and_assoc]
  rw [triple_list_sum_eq _ _ hetR.1 hmemR]
  refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun r1 _ =>
    Finset.sum_congr rfl fun r2 _ => ?_
  by_cases hR : (v23B (v3 0 1).val (v3 0 2).val r0.val (v3 1 1).val (v3 1 2).val r1.val &&
      v23B (v3 1 1).val (v3 1 2).val r1.val (v3 2 1).val (v3 2 2).val r2.val &&
      v32B (v3 0 2).val r0.val (v3 1 2).val r1.val (v3 2 2).val r2.val) = true
  · rw [if_pos hR, foldl_add_const, zero_add]
    have hspB := tbl_spec v32Bot _ check_bot (v3 1 0) (v3 1 1) (v3 2 0) (v3 2 1)
    have hetB := extTriples_spec _ _
      (fun d0 d1 d2 => v23B (v3 2 0).val (v3 2 1).val (v3 2 2).val d0 d1 d2 &&
        v32B (v3 1 1).val (v3 1 2).val (v3 2 1).val (v3 2 2).val d1 d2) hspB.1 hspB.2
    have hmemB : ∀ d0 d1 d2, (d0, d1, d2) ∈ extTriples (v32Bot (v3 1 0).val (v3 1 1).val (v3 2 0).val (v3 2 1).val)
        (fun d0 d1 d2 => v23B (v3 2 0).val (v3 2 1).val (v3 2 2).val d0 d1 d2 &&
          v32B (v3 1 1).val (v3 1 2).val (v3 2 1).val (v3 2 2).val d1 d2) ↔
        d0 < 4 ∧ d1 < 4 ∧ d2 < 4 ∧
        (v32B (v3 1 0).val (v3 1 1).val (v3 2 0).val (v3 2 1).val d0 d1 &&
         v23B (v3 2 0).val (v3 2 1).val (v3 2 2).val d0 d1 d2 &&
         v32B (v3 1 1).val (v3 1 2).val (v3 2 1).val (v3 2 2).val d1 d2) = true := by
      intro d0 d1 d2; rw [hetB.2]; simp only [Bool.and_eq_true, and_assoc]
    rw [triple_list_sum_eq _ _ hetB.1 hmemB]
    refine Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun d1 _ =>
      Finset.sum_congr rfl fun d2 _ => ?_
    by_cases hB : (v32B (v3 1 0).val (v3 1 1).val (v3 2 0).val (v3 2 1).val d0.val d1.val &&
        v23B (v3 2 0).val (v3 2 1).val (v3 2 2).val d0.val d1.val d2.val &&
        v32B (v3 1 1).val (v3 1 2).val (v3 2 1).val (v3 2 2).val d1.val d2.val) = true
    · rw [if_pos hB]
      simp only [sum4_eq_fin_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hG : Good (mk44 v3 r0 r1 r2 d0 d1 d2 x) ↔
          (v23B (v3 2 1).val (v3 2 2).val r2.val d1.val d2.val x.val &&
           v32B (v3 1 2).val r1.val (v3 2 2).val r2.val d2.val x.val) = true := by
        rw [good44_iff, subgrid_mk44]
        simp only [Bool.and_eq_true] at hR hB ⊢
        simp only [mk44, hR.1.1, hR.1.2, hR.2, hB.1.1, hB.1.2, hB.2, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨hv3, h⟩⟩
      rw [toGrid4_eq (mk44 v3 r0 r1 r2 d0 d1 d2 x) h0]
      simp only [mk44, hG]
    · rw [if_neg hB]
      refine Finset.sum_eq_zero fun x _ => if_neg fun hg => ?_
      rw [good44_iff] at hg
      simp only [mk44, Bool.and_eq_true] at hB hg
      exact hB ⟨⟨hg.2.2.1.1, hg.2.2.1.2.1⟩, hg.2.2.1.2.2⟩
  · rw [if_neg hR]
    refine Finset.sum_eq_zero fun d0 _ => Finset.sum_eq_zero fun d1 _ =>
      Finset.sum_eq_zero fun d2 _ => Finset.sum_eq_zero fun x _ => if_neg fun hg => ?_
    rw [good44_iff] at hg
    simp only [mk44, Bool.and_eq_true] at hR hg
    exact hR ⟨⟨hg.2.1.1, hg.2.1.2.1⟩, hg.2.1.2.2⟩

set_option maxRecDepth 2000 in
private theorem sum_norm44_eq (f : List (List Nat) → Nat)
    {d : DecidablePred fun v : Fin 4 → Fin 4 → Fin 4 => Good v ∧ v 0 0 = 0} :
    (∑ v ∈ (@Finset.filter _ (fun v : Fin 4 → Fin 4 → Fin 4 => Good v ∧ v 0 0 = 0) d Finset.univ),
      f (toGrid 4 v)) =
    sumNorm44 f := by
  classical
  have hdec : (@Finset.filter _ (fun v : Fin 4 → Fin 4 → Fin 4 => Good v ∧ v 0 0 = 0) d Finset.univ) =
      Finset.univ.filter (fun v : Fin 4 → Fin 4 → Fin 4 => Good v ∧ v 0 0 = 0) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hdec, Finset.sum_filter, ← Equiv.sum_comp mk44Equiv, Fintype.sum_prod_type]
  have h1 : (∑ v3 : Fin 3 → Fin 3 → Fin 4,
      ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4,
        if Good (mk44Equiv (v3, p)) ∧ mk44Equiv (v3, p) 0 0 = 0 then
          f (toGrid 4 (mk44Equiv (v3, p)))
        else 0) =
      ∑ v3 ∈ (Finset.univ.filter fun v3 : Fin 3 → Fin 3 → Fin 4 => Good v3 ∧ v3 0 0 = 0),
        ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4,
          if Good (mk44 v3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) then
            f (toGrid 4 (mk44 v3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2))
          else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v3 _ => ?_
    by_cases hv3 : Good v3 ∧ v3 0 0 = 0
    · rw [if_pos hv3]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases p with ⟨r0, r1, r2, d0, d1, d2, x⟩
      by_cases hG : Good (mk44 v3 r0 r1 r2 d0 d1 d2 x)
      · rw [if_pos ⟨hG, hv3.2⟩, if_pos hG]; rfl
      · rw [if_neg (fun h => hG h.1), if_neg hG]
    · rw [if_neg hv3]
      refine Finset.sum_eq_zero fun p _ => ?_
      rcases p with ⟨r0, r1, r2, d0, d1, d2, x⟩
      refine if_neg fun ⟨hg, h0⟩ => hv3 ⟨?_, h0⟩
      rw [← subgrid_mk44 v3 r0 r1 r2 d0 d1 d2 x]
      exact good_subgrid _ hg 0 0 (by omega) (by omega)
  rw [h1]
  unfold sumNorm44
  rw [← sum_norm33_eq]
  refine Finset.sum_congr rfl fun v3 hv3 => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv3
  exact sum_norm44_inner f v3 hv3.1 hv3.2

private theorem a_1 : a 1 = 256 := by
  unfold a
  have h : (Finset.univ.filter fun v : Fin 2 → Fin 2 → Fin 4 => Good v) = Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, good_iff]
    refine ⟨fun _ _ _ hj => by omega, fun _ _ hi _ => by omega⟩
  rw [h, Finset.card_univ]
  simp only [Fintype.card_fun, Fintype.card_fin]
  decide

private theorem card_norm33_val : sumNorm33 (fun _ _ _ _ _ _ _ _ => 1) = 265 := by decide +kernel
private theorem card_norm44_val : sumNorm44 (fun _ => 1) = 1284 := by decide +kernel

open Classical in
private theorem a_2 : a 2 = 1060 := by
  unfold a
  rw [card_filter_shift_inv (fun v : Fin 3 → Fin 3 → Fin 4 => Good v) 0 0
      (d2 := Classical.decPred _) good_shiftV,
      Finset.card_eq_sum_ones, sum_norm33_eq (fun _ _ _ _ _ _ _ _ => 1), card_norm33_val]

open Classical in
private theorem a_3 : a 3 = 5136 := by
  unfold a
  rw [card_filter_shift_inv (fun v : Fin 4 → Fin 4 → Fin 4 => Good v) 0 0
      (d2 := Classical.decPred _) good_shiftV,
      Finset.card_eq_sum_ones, sum_norm44_eq (fun _ => 1), card_norm44_val]


-- ============================================================================
-- Section B1: 2D Arc-Consistency, Diag/Anti Partition, HasCleanStripes (n >= 8)
-- ============================================================================

private inductive NT where
  | e : NT
  | n : Nat → NT → NT → NT

private def NT.mem : NT → Nat → Bool
  | NT.e, _ => false
  | NT.n k l r, x => if x == k then true else if x < k then l.mem x else r.mem x

private def NT.insert : NT → Nat → NT
  | NT.e, x => NT.n x NT.e NT.e
  | NT.n k l r, x =>
    if x < k then NT.n k (l.insert x) r
    else if k < x then NT.n k l (r.insert x)
    else NT.n k l r

private theorem NT.mem_insert_self (t : NT) (x : Nat) : (t.insert x).mem x = true := by
  induction t with
  | e => simp [NT.insert, NT.mem]
  | n k l r ihl ihr =>
    unfold NT.insert
    split_ifs with h1 h2
    · unfold NT.mem
      have hne : (x == k) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, h1, ihl]
    · unfold NT.mem
      have hne : (x == k) = false := beq_false_of_ne (by omega)
      have hlt : ¬ x < k := by omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hlt, ihr]
    · unfold NT.mem
      have heq : (x == k) = true := beq_iff_eq.mpr (by omega)
      simp only [heq, ↓reduceIte]

private theorem NT.mem_insert_of_mem (t : NT) (x y : Nat) (h : t.mem y = true) :
    (t.insert x).mem y = true := by
  induction t with
  | e => simp [NT.mem] at h
  | n k l r ihl ihr =>
    unfold NT.insert
    split_ifs with h1 h2
    · unfold NT.mem at h ⊢
      split_ifs at h ⊢ with hy1 hy2
      · rfl
      · exact ihl h
      · exact h
    · unfold NT.mem at h ⊢
      split_ifs at h ⊢ with hy1 hy2
      · rfl
      · exact h
      · exact ihr h
    · exact h

private def allFresh (xs : List Nat) (t : NT) : Bool :=
  match xs with
  | [] => true
  | x :: rest => if t.mem x then false else allFresh rest (t.insert x)

private theorem nodup_of_allFresh (xs : List Nat) (t : NT) (h : allFresh xs t = true) :
    xs.Nodup ∧ ∀ x ∈ xs, t.mem x = false := by
  induction xs generalizing t with
  | nil => exact ⟨List.nodup_nil, fun _ hx => by cases hx⟩
  | cons a rest ih =>
    unfold allFresh at h
    cases hm : t.mem a
    · rw [hm] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hnd, hmem⟩ := ih (t.insert a) h
      refine ⟨List.nodup_cons.mpr ⟨fun ha => ?_, hnd⟩, fun x hx => ?_⟩
      · have hf := hmem a ha
        rw [NT.mem_insert_self] at hf
        cases hf
      · rcases List.mem_cons.mp hx with rfl | hxr
        · exact hm
        · cases htx : t.mem x
          · rfl
          · have hf := hmem x hxr
            rw [NT.mem_insert_of_mem t a x htx] at hf
            cases hf
    · rw [hm] at h
      simp only [↓reduceIte] at h
      cases h

private def pack8 (a1 a2 b0 b1 b2 c0 c1 c2 : Nat) : Nat :=
  a1 + 4 * (a2 + 4 * (b0 + 4 * (b1 + 4 * (b2 + 4 * (c0 + 4 * (c1 + 4 * c2))))))

private def normCode33 (v : Fin 3 → Fin 3 → Fin 4) : Nat :=
  let s := v 0 0
  pack8 (v 0 1 - s).val (v 0 2 - s).val
        (v 1 0 - s).val (v 1 1 - s).val (v 1 2 - s).val
        (v 2 0 - s).val (v 2 1 - s).val (v 2 2 - s).val

private def sub4 (x s : Nat) : Nat := (x + 4 - s) % 4

private theorem sub4_eq_fin (x s : Fin 4) : sub4 x.val s.val = (x - s).val := by
  fin_cases x <;> fin_cases s <;> decide

private def normCode33G (g : List (List Nat)) (r c : Nat) : Nat :=
  let s := atG g r c
  pack8 (sub4 (atG g r (c + 1)) s) (sub4 (atG g r (c + 2)) s)
        (sub4 (atG g (r + 1) c) s) (sub4 (atG g (r + 1) (c + 1)) s) (sub4 (atG g (r + 1) (c + 2)) s)
        (sub4 (atG g (r + 2) c) s) (sub4 (atG g (r + 2) (c + 1)) s) (sub4 (atG g (r + 2) (c + 2)) s)

private theorem fin4_add_sub_add (k x y : Fin 4) : (x + k) - (y + k) = x - y := by
  fin_cases k <;> fin_cases x <;> fin_cases y <;> decide

private theorem normCode33_shift (k : Fin 4) (v : Fin 3 → Fin 3 → Fin 4) :
    normCode33 (shiftV k v) = normCode33 v := by
  unfold normCode33 shiftV
  simp only [fin4_add_sub_add]

private theorem normCode33G_toGrid {M : ℕ} (v : Fin M → Fin M → Fin 4) (r c : Nat)
    (hr : r + 3 ≤ M) (hc : c + 3 ≤ M) :
    normCode33G (toGrid M v) r c = normCode33 (subgrid v r c hr hc) := by
  unfold normCode33G normCode33 subgrid
  have ha : ∀ (dr dc : Nat) (hdr : dr < 3) (hdc : dc < 3),
      atG (toGrid M v) (r + dr) (c + dc) = (v ⟨r + dr, by omega⟩ ⟨c + dc, by omega⟩).val :=
    fun dr dc hdr hdc => atG_toGrid v ⟨r + dr, by omega⟩ ⟨c + dc, by omega⟩
  have h00 : atG (toGrid M v) r c = (v ⟨r + 0, by omega⟩ ⟨c + 0, by omega⟩).val :=
    atG_toGrid v ⟨r, by omega⟩ ⟨c, by omega⟩
  have hr0 := ha 0 1 (by omega) (by omega)
  have hr1 := ha 0 2 (by omega) (by omega)
  have hc0 := ha 1 0 (by omega) (by omega)
  have hc1 := ha 1 1 (by omega) (by omega)
  have hc2 := ha 1 2 (by omega) (by omega)
  have hd0 := ha 2 0 (by omega) (by omega)
  have hd1 := ha 2 1 (by omega) (by omega)
  have hd2 := ha 2 2 (by omega) (by omega)
  simp only [Nat.add_zero] at hr0 hr1 hc0 hd0
  simp only [h00, hr0, hr1, hc0, hc1, hc2, hd0, hd1, hd2, sub4_eq_fin]
  rfl

private theorem allNorm44_codes_sound (P : Nat → Nat → Nat → Nat → Bool)
    (hp : allNorm44 (fun g => P (normCode33G g 0 0) (normCode33G g 0 1) (normCode33G g 1 0) (normCode33G g 1 1)) = true)
    (v : Fin 4 → Fin 4 → Fin 4) (hv : Good v) :
    P (normCode33 (subgrid v 0 0 (by omega) (by omega)))
      (normCode33 (subgrid v 0 1 (by omega) (by omega)))
      (normCode33 (subgrid v 1 0 (by omega) (by omega)))
      (normCode33 (subgrid v 1 1 (by omega) (by omega))) = true := by
  let v' := shiftV (-v 0 0) v
  have hv' : Good v' := (good_shiftV _ v).mpr hv
  have h0' : v' 0 0 = 0 := by simp [v', shiftV]
  have h1 := allNorm44_sound (fun g => P (normCode33G g 0 0) (normCode33G g 0 1) (normCode33G g 1 0) (normCode33G g 1 1)) hp v' hv' h0'
  rw [normCode33G_toGrid v' 0 0 (by omega) (by omega),
      normCode33G_toGrid v' 0 1 (by omega) (by omega),
      normCode33G_toGrid v' 1 0 (by omega) (by omega),
      normCode33G_toGrid v' 1 1 (by omega) (by omega)] at h1
  have hs : ∀ r c (hr : r + 3 ≤ 4) (hc : c + 3 ≤ 4),
      normCode33 (subgrid v' r c hr hc) = normCode33 (subgrid v r c hr hc) := fun r c hr hc => by
    have : subgrid v' r c hr hc = shiftV (-v 0 0) (subgrid v r c hr hc) := rfl
    rw [this, normCode33_shift]
  simpa only [hs] using h1

private theorem allNorm33_code_sound (P : Nat → Bool)
    (hp : allNorm33 (fun a1 a2 b0 b1 b2 c0 c1 c2 => P (pack8 a1 a2 b0 b1 b2 c0 c1 c2)) = true)
    (v : Fin 3 → Fin 3 → Fin 4) (hv : Good v) :
    P (normCode33 v) = true := by
  let v' := shiftV (-v 0 0) v
  have hv' : Good v' := (good_shiftV _ v).mpr hv
  have h0' : v' 0 0 = 0 := by simp [v', shiftV]
  have h1 := allNorm33_sound (fun a1 a2 b0 b1 b2 c0 c1 c2 => P (pack8 a1 a2 b0 b1 b2 c0 c1 c2)) hp v' hv' h0'
  have hs : normCode33 v' = normCode33 v := normCode33_shift (-v 0 0) v
  have hc : pack8 (v' 0 1).val (v' 0 2).val (v' 1 0).val (v' 1 1).val (v' 1 2).val
      (v' 2 0).val (v' 2 1).val (v' 2 2).val = normCode33 v := by
    rw [← hs]
    unfold normCode33
    simp only [h0', sub_zero]
  rw [← hc]
  exact h1

private def isD33Code (c : Nat) : Bool :=
  let d0 := c % 4; let d2 := (c / 16) % 4; let d3 := (c / 64) % 4
  let d4 := (c / 256) % 4; let d6 := (c / 4096) % 4; let d7 := (c / 16384) % 4
  d3 == 0 && d7 == 0 && d0 == d4 && d2 == d6

private def isA33Code (c : Nat) : Bool :=
  let d0 := c % 4; let d1 := (c / 4) % 4; let d2 := (c / 16) % 4; let d3 := (c / 64) % 4
  let d4 := (c / 256) % 4; let d5 := (c / 1024) % 4; let d6 := (c / 4096) % 4
  d1 == d3 && d3 == d5 && d0 == d2 && d4 == d6

private def IsDiag33 (v : Fin 3 → Fin 3 → Fin 4) : Prop :=
  v 0 0 = v 1 1 ∧ v 1 1 = v 2 2 ∧ v 0 1 = v 1 2 ∧ v 1 0 = v 2 1

private def IsAnti33 (v : Fin 3 → Fin 3 → Fin 4) : Prop :=
  v 0 2 = v 1 1 ∧ v 1 1 = v 2 0 ∧ v 0 1 = v 1 0 ∧ v 1 2 = v 2 1

private theorem pack8_digits (a1 a2 b0 b1 b2 c0 c1 c2 : Fin 4) :
    let c := pack8 a1.val a2.val b0.val b1.val b2.val c0.val c1.val c2.val
    c % 4 = a1.val ∧ (c / 4) % 4 = a2.val ∧ (c / 16) % 4 = b0.val ∧ (c / 64) % 4 = b1.val ∧
    (c / 256) % 4 = b2.val ∧ (c / 1024) % 4 = c0.val ∧ (c / 4096) % 4 = c1.val ∧ (c / 16384) % 4 = c2.val := by
  have ha1 := a1.isLt; have ha2 := a2.isLt; have hb0 := b0.isLt; have hb1 := b1.isLt
  have hb2 := b2.isLt; have hc0 := c0.isLt; have hc1 := c1.isLt; have hc2 := c2.isLt
  dsimp only [pack8]
  omega

private theorem fin4_sub_val_zero (x y : Fin 4) : (x - y).val = 0 ↔ x = y := by
  fin_cases x <;> fin_cases y <;> decide

private theorem isD33Code_iff (v : Fin 3 → Fin 3 → Fin 4) :
    isD33Code (normCode33 v) = true ↔ IsDiag33 v := by
  unfold isD33Code normCode33 IsDiag33
  have hd := pack8_digits (v 0 1 - v 0 0) (v 0 2 - v 0 0) (v 1 0 - v 0 0) (v 1 1 - v 0 0)
    (v 1 2 - v 0 0) (v 2 0 - v 0 0) (v 2 1 - v 0 0) (v 2 2 - v 0 0)
  dsimp only at hd
  rw [hd.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2]
  simp only [Bool.and_eq_true, beq_iff_eq, fin4_sub_val_zero, Fin.val_inj, sub_left_inj]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1.symm, h1.trans h2.symm, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1.symm, (h1.trans h2).symm⟩, h3⟩, h4⟩

private theorem isA33Code_iff (v : Fin 3 → Fin 3 → Fin 4) :
    isA33Code (normCode33 v) = true ↔ IsAnti33 v := by
  unfold isA33Code normCode33 IsAnti33
  have hd := pack8_digits (v 0 1 - v 0 0) (v 0 2 - v 0 0) (v 1 0 - v 0 0) (v 1 1 - v 0 0)
    (v 1 2 - v 0 0) (v 2 0 - v 0 0) (v 2 1 - v 0 0) (v 2 2 - v 0 0)
  dsimp only at hd
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1]
  simp only [Bool.and_eq_true, beq_iff_eq, Fin.val_inj, sub_left_inj]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

-- Witness BST sets
private def ntInTL : NT := (NT.n 38863 (NT.n 20810 (NT.n 10922 (NT.n 2052 (NT.n 523 (NT.n 263 (NT.n 262 (NT.n 261 NT.e NT.e) NT.e) (NT.n 522 NT.e NT.e)) (NT.n 1032 (NT.n 1028 (NT.n 783 NT.e NT.e) NT.e) (NT.n 1036 NT.e NT.e))) (NT.n 3084 (NT.n 3076 (NT.n 2060 (NT.n 2056 NT.e NT.e) NT.e) (NT.n 3080 NT.e NT.e)) (NT.n 10256 (NT.n 5461 (NT.n 5136 NT.e NT.e) NT.e) (NT.n 10272 NT.e NT.e)))) (NT.n 17359 (NT.n 16709 (NT.n 15408 (NT.n 15392 (NT.n 15376 NT.e NT.e) NT.e) (NT.n 16383 NT.e NT.e)) (NT.n 17034 (NT.n 16907 (NT.n 16906 NT.e NT.e) NT.e) (NT.n 17167 NT.e NT.e))) (NT.n 20804 (NT.n 20748 (NT.n 20744 (NT.n 20736 NT.e NT.e) NT.e) (NT.n 20800 NT.e NT.e)) (NT.n 20807 (NT.n 20806 NT.e NT.e) (NT.n 20808 NT.e NT.e))))) (NT.n 22107 (NT.n 21830 (NT.n 21260 (NT.n 20815 (NT.n 20812 (NT.n 20811 NT.e NT.e) NT.e) (NT.n 21000 NT.e NT.e)) (NT.n 21824 (NT.n 21584 (NT.n 21455 NT.e NT.e) NT.e) (NT.n 21828 NT.e NT.e))) (NT.n 21836 (NT.n 21834 (NT.n 21832 (NT.n 21831 NT.e NT.e) NT.e) (NT.n 21835 NT.e NT.e)) (NT.n 22104 (NT.n 21839 NT.e NT.e) (NT.n 22106 NT.e NT.e)))) (NT.n 37968 (NT.n 33295 (NT.n 27306 (NT.n 22367 (NT.n 22364 NT.e NT.e) NT.e) (NT.n 32767 NT.e NT.e)) (NT.n 33743 (NT.n 33551 (NT.n 33418 NT.e NT.e) NT.e) (NT.n 37904 NT.e NT.e))) (NT.n 38554 (NT.n 38412 (NT.n 38400 (NT.n 38229 NT.e NT.e) NT.e) (NT.n 38538 NT.e NT.e)) (NT.n 38748 (NT.n 38668 NT.e NT.e) (NT.n 38751 NT.e NT.e)))))) (NT.n 50127 (NT.n 42648 (NT.n 42000 (NT.n 41608 (NT.n 41484 (NT.n 41472 (NT.n 38879 NT.e NT.e) NT.e) (NT.n 41600 NT.e NT.e)) (NT.n 41615 (NT.n 41612 (NT.n 41611 NT.e NT.e) NT.e) (NT.n 41740 NT.e NT.e))) (NT.n 42635 (NT.n 42624 (NT.n 42508 (NT.n 42496 NT.e NT.e) NT.e) (NT.n 42632 NT.e NT.e)) (NT.n 42639 (NT.n 42636 NT.e NT.e) (NT.n 42640 NT.e NT.e)))) (NT.n 43663 (NT.n 43168 (NT.n 42655 (NT.n 42652 (NT.n 42651 NT.e NT.e) NT.e) (NT.n 42764 NT.e NT.e)) (NT.n 43659 (NT.n 43656 (NT.n 43648 NT.e NT.e) NT.e) (NT.n 43660 NT.e NT.e))) (NT.n 43679 (NT.n 43675 (NT.n 43672 (NT.n 43664 NT.e NT.e) NT.e) (NT.n 43676 NT.e NT.e)) (NT.n 43951 (NT.n 43948 NT.e NT.e) (NT.n 49151 NT.e NT.e))))) (NT.n 63232 (NT.n 59552 (NT.n 55120 (NT.n 54613 (NT.n 54352 (NT.n 54288 NT.e NT.e) NT.e) (NT.n 55040 NT.e NT.e)) (NT.n 59408 (NT.n 55263 (NT.n 55247 NT.e NT.e) NT.e) (NT.n 59424 NT.e NT.e))) (NT.n 60399 (NT.n 60367 (NT.n 60160 (NT.n 60074 NT.e NT.e) NT.e) (NT.n 60383 NT.e NT.e)) (NT.n 62400 (NT.n 62208 NT.e NT.e) (NT.n 62412 NT.e NT.e)))) (NT.n 64480 (NT.n 64256 (NT.n 63440 (NT.n 63436 (NT.n 63424 NT.e NT.e) NT.e) (NT.n 63452 NT.e NT.e)) (NT.n 64464 (NT.n 64460 (NT.n 64448 NT.e NT.e) NT.e) (NT.n 64476 NT.e NT.e))) (NT.n 65488 (NT.n 65472 (NT.n 64752 (NT.n 64492 NT.e NT.e) NT.e) (NT.n 65484 NT.e NT.e)) (NT.n 65504 (NT.n 65500 NT.e NT.e) (NT.n 65516 NT.e NT.e)))))))
private def ntInTR : NT := (NT.n 38488 (NT.n 20736 (NT.n 5136 (NT.n 783 (NT.n 267 (NT.n 263 (NT.n 262 (NT.n 261 NT.e NT.e) NT.e) (NT.n 266 NT.e NT.e)) (NT.n 523 (NT.n 522 (NT.n 271 NT.e NT.e) NT.e) (NT.n 527 NT.e NT.e))) (NT.n 2056 (NT.n 1036 (NT.n 1032 (NT.n 1028 NT.e NT.e) NT.e) (NT.n 2052 NT.e NT.e)) (NT.n 3080 (NT.n 3076 (NT.n 2060 NT.e NT.e) NT.e) (NT.n 3084 NT.e NT.e)))) (NT.n 16646 (NT.n 10922 (NT.n 10272 (NT.n 5461 (NT.n 5200 NT.e NT.e) NT.e) (NT.n 10400 NT.e NT.e)) (NT.n 16383 (NT.n 15600 (NT.n 15408 NT.e NT.e) NT.e) (NT.n 16645 NT.e NT.e))) (NT.n 16906 (NT.n 16651 (NT.n 16650 (NT.n 16647 NT.e NT.e) NT.e) (NT.n 16655 NT.e NT.e)) (NT.n 16911 (NT.n 16907 NT.e NT.e) (NT.n 17167 NT.e NT.e))))) (NT.n 22096 (NT.n 21824 (NT.n 21000 (NT.n 20748 (NT.n 20744 (NT.n 20740 NT.e NT.e) NT.e) (NT.n 20992 NT.e NT.e)) (NT.n 21260 (NT.n 21248 (NT.n 21004 NT.e NT.e) NT.e) (NT.n 21584 NT.e NT.e))) (NT.n 21834 (NT.n 21831 (NT.n 21830 (NT.n 21828 NT.e NT.e) NT.e) (NT.n 21832 NT.e NT.e)) (NT.n 21836 (NT.n 21835 NT.e NT.e) (NT.n 21839 NT.e NT.e)))) (NT.n 32767 (NT.n 22111 (NT.n 22107 (NT.n 22106 (NT.n 22104 NT.e NT.e) NT.e) (NT.n 22108 NT.e NT.e)) (NT.n 22367 (NT.n 22364 (NT.n 22352 NT.e NT.e) NT.e) (NT.n 27306 NT.e NT.e))) (NT.n 37904 (NT.n 33295 (NT.n 33291 (NT.n 33290 NT.e NT.e) NT.e) (NT.n 33551 NT.e NT.e)) (NT.n 38229 (NT.n 37968 NT.e NT.e) (NT.n 38480 NT.e NT.e)))))) (NT.n 43951 (NT.n 42504 (NT.n 38863 (NT.n 38538 (NT.n 38492 (NT.n 38491 (NT.n 38490 NT.e NT.e) NT.e) (NT.n 38495 NT.e NT.e)) (NT.n 38748 (NT.n 38736 (NT.n 38554 NT.e NT.e) NT.e) (NT.n 38751 NT.e NT.e))) (NT.n 41728 (NT.n 41480 (NT.n 41472 (NT.n 38879 NT.e NT.e) NT.e) (NT.n 41484 NT.e NT.e)) (NT.n 42000 (NT.n 41740 NT.e NT.e) (NT.n 42496 NT.e NT.e)))) (NT.n 42975 (NT.n 42636 (NT.n 42632 (NT.n 42624 (NT.n 42508 NT.e NT.e) NT.e) (NT.n 42635 NT.e NT.e)) (NT.n 42764 (NT.n 42752 (NT.n 42639 NT.e NT.e) NT.e) (NT.n 42959 NT.e NT.e))) (NT.n 43660 (NT.n 43656 (NT.n 43648 (NT.n 43168 NT.e NT.e) NT.e) (NT.n 43659 NT.e NT.e)) (NT.n 43936 (NT.n 43663 NT.e NT.e) (NT.n 43948 NT.e NT.e))))) (NT.n 60367 (NT.n 55263 (NT.n 54613 (NT.n 54288 (NT.n 49935 (NT.n 49151 NT.e NT.e) NT.e) (NT.n 54352 NT.e NT.e)) (NT.n 55135 (NT.n 55132 (NT.n 55120 NT.e NT.e) NT.e) (NT.n 55247 NT.e NT.e))) (NT.n 60172 (NT.n 60074 (NT.n 59552 (NT.n 59424 NT.e NT.e) NT.e) (NT.n 60160 NT.e NT.e)) (NT.n 60332 (NT.n 60320 NT.e NT.e) (NT.n 60335 NT.e NT.e)))) (NT.n 63452 (NT.n 63232 (NT.n 62220 (NT.n 62208 (NT.n 60399 NT.e NT.e) NT.e) (NT.n 62480 NT.e NT.e)) (NT.n 63436 (NT.n 63424 (NT.n 63244 NT.e NT.e) NT.e) (NT.n 63440 NT.e NT.e))) (NT.n 64460 (NT.n 64268 (NT.n 64256 (NT.n 63520 NT.e NT.e) NT.e) (NT.n 64448 NT.e NT.e)) (NT.n 65472 (NT.n 64752 NT.e NT.e) (NT.n 65484 NT.e NT.e)))))))
private def ntInBL : NT := (NT.n 38492 (NT.n 20804 (NT.n 10272 (NT.n 2052 (NT.n 783 (NT.n 522 (NT.n 325 (NT.n 261 NT.e NT.e) NT.e) (NT.n 650 NT.e NT.e)) (NT.n 1032 (NT.n 1028 (NT.n 975 NT.e NT.e) NT.e) (NT.n 1036 NT.e NT.e))) (NT.n 3084 (NT.n 3076 (NT.n 2060 (NT.n 2056 NT.e NT.e) NT.e) (NT.n 3080 NT.e NT.e)) (NT.n 9232 (NT.n 5461 (NT.n 5136 NT.e NT.e) NT.e) (NT.n 10256 NT.e NT.e)))) (NT.n 16655 (NT.n 15376 (NT.n 14352 (NT.n 13328 (NT.n 10922 NT.e NT.e) NT.e) (NT.n 14368 NT.e NT.e)) (NT.n 16383 (NT.n 15408 (NT.n 15392 NT.e NT.e) NT.e) (NT.n 16650 NT.e NT.e))) (NT.n 17359 (NT.n 17034 (NT.n 16906 (NT.n 16709 NT.e NT.e) NT.e) (NT.n 17167 NT.e NT.e)) (NT.n 20744 (NT.n 20736 NT.e NT.e) (NT.n 20748 NT.e NT.e))))) (NT.n 22170 (NT.n 21772 (NT.n 21130 (NT.n 20815 (NT.n 20812 (NT.n 20808 NT.e NT.e) NT.e) (NT.n 21000 NT.e NT.e)) (NT.n 21760 (NT.n 21520 (NT.n 21455 NT.e NT.e) NT.e) (NT.n 21768 NT.e NT.e))) (NT.n 22024 (NT.n 21836 (NT.n 21832 (NT.n 21828 NT.e NT.e) NT.e) (NT.n 21839 NT.e NT.e)) (NT.n 22106 (NT.n 22104 NT.e NT.e) (NT.n 22154 NT.e NT.e)))) (NT.n 33743 (NT.n 27306 (NT.n 22479 (NT.n 22367 (NT.n 22364 NT.e NT.e) NT.e) (NT.n 22495 NT.e NT.e)) (NT.n 33418 (NT.n 33295 (NT.n 32767 NT.e NT.e) NT.e) (NT.n 33551 NT.e NT.e))) (NT.n 37904 (NT.n 37514 (NT.n 37388 (NT.n 37376 NT.e NT.e) NT.e) (NT.n 37839 NT.e NT.e)) (NT.n 38400 (NT.n 38229 NT.e NT.e) (NT.n 38412 NT.e NT.e)))))) (NT.n 54223 (NT.n 42652 (NT.n 41608 (NT.n 38751 (NT.n 38554 (NT.n 38538 (NT.n 38495 NT.e NT.e) NT.e) (NT.n 38748 NT.e NT.e)) (NT.n 41472 (NT.n 38879 (NT.n 38863 NT.e NT.e) NT.e) (NT.n 41484 NT.e NT.e))) (NT.n 42508 (NT.n 42000 (NT.n 41935 (NT.n 41612 NT.e NT.e) NT.e) (NT.n 42496 NT.e NT.e)) (NT.n 42636 (NT.n 42632 NT.e NT.e) (NT.n 42648 NT.e NT.e)))) (NT.n 43676 (NT.n 43520 (NT.n 43024 (NT.n 42975 (NT.n 42959 NT.e NT.e) NT.e) (NT.n 43040 NT.e NT.e)) (NT.n 43660 (NT.n 43656 (NT.n 43532 NT.e NT.e) NT.e) (NT.n 43672 NT.e NT.e))) (NT.n 44015 (NT.n 43983 (NT.n 43951 (NT.n 43948 NT.e NT.e) NT.e) (NT.n 43999 NT.e NT.e)) (NT.n 50127 (NT.n 49151 NT.e NT.e) (NT.n 54016 NT.e NT.e))))) (NT.n 62208 (NT.n 59343 (NT.n 55263 (NT.n 55040 (NT.n 54613 (NT.n 54288 NT.e NT.e) NT.e) (NT.n 55247 NT.e NT.e)) (NT.n 58384 (NT.n 58319 (NT.n 58112 NT.e NT.e) NT.e) (NT.n 59136 NT.e NT.e))) (NT.n 60160 (NT.n 59424 (NT.n 59408 (NT.n 59359 NT.e NT.e) NT.e) (NT.n 60074 NT.e NT.e)) (NT.n 60383 (NT.n 60367 NT.e NT.e) (NT.n 60399 NT.e NT.e)))) (NT.n 64476 (NT.n 63452 (NT.n 63232 (NT.n 62480 (NT.n 62412 NT.e NT.e) NT.e) (NT.n 63436 NT.e NT.e)) (NT.n 64256 (NT.n 63520 (NT.n 63504 NT.e NT.e) NT.e) (NT.n 64460 NT.e NT.e))) (NT.n 65280 (NT.n 64544 (NT.n 64528 (NT.n 64492 NT.e NT.e) NT.e) (NT.n 64560 NT.e NT.e)) (NT.n 65500 (NT.n 65484 NT.e NT.e) (NT.n 65516 NT.e NT.e)))))))
private def ntInBR : NT := (NT.n 38495 (NT.n 21260 (NT.n 10922 (NT.n 2052 (NT.n 527 (NT.n 271 (NT.n 266 (NT.n 261 NT.e NT.e) NT.e) (NT.n 522 NT.e NT.e)) (NT.n 1032 (NT.n 1028 (NT.n 783 NT.e NT.e) NT.e) (NT.n 1036 NT.e NT.e))) (NT.n 3084 (NT.n 3076 (NT.n 2060 (NT.n 2056 NT.e NT.e) NT.e) (NT.n 3080 NT.e NT.e)) (NT.n 9232 (NT.n 5461 (NT.n 5136 NT.e NT.e) NT.e) (NT.n 10272 NT.e NT.e)))) (NT.n 17167 (NT.n 16645 (NT.n 15408 (NT.n 14368 (NT.n 13328 NT.e NT.e) NT.e) (NT.n 16383 NT.e NT.e)) (NT.n 16906 (NT.n 16655 (NT.n 16650 NT.e NT.e) NT.e) (NT.n 16911 NT.e NT.e))) (NT.n 20992 (NT.n 20744 (NT.n 20740 (NT.n 20736 NT.e NT.e) NT.e) (NT.n 20748 NT.e NT.e)) (NT.n 21004 (NT.n 21000 NT.e NT.e) (NT.n 21248 NT.e NT.e))))) (NT.n 22284 (NT.n 21839 (NT.n 21772 (NT.n 21764 (NT.n 21760 (NT.n 21520 NT.e NT.e) NT.e) (NT.n 21768 NT.e NT.e)) (NT.n 21834 (NT.n 21832 (NT.n 21828 NT.e NT.e) NT.e) (NT.n 21836 NT.e NT.e))) (NT.n 22111 (NT.n 22028 (NT.n 22024 (NT.n 22016 NT.e NT.e) NT.e) (NT.n 22106 NT.e NT.e)) (NT.n 22170 (NT.n 22154 NT.e NT.e) (NT.n 22272 NT.e NT.e)))) (NT.n 37388 (NT.n 33290 (NT.n 27306 (NT.n 22495 (NT.n 22367 NT.e NT.e) NT.e) (NT.n 32767 NT.e NT.e)) (NT.n 37376 (NT.n 33551 (NT.n 33295 NT.e NT.e) NT.e) (NT.n 37384 NT.e NT.e))) (NT.n 38400 (NT.n 37904 (NT.n 37644 (NT.n 37632 NT.e NT.e) NT.e) (NT.n 38229 NT.e NT.e)) (NT.n 38412 (NT.n 38408 NT.e NT.e) (NT.n 38490 NT.e NT.e)))))) (NT.n 49935 (NT.n 42648 (NT.n 41728 (NT.n 38751 (NT.n 38656 (NT.n 38554 (NT.n 38538 NT.e NT.e) NT.e) (NT.n 38668 NT.e NT.e)) (NT.n 41480 (NT.n 41472 (NT.n 38879 NT.e NT.e) NT.e) (NT.n 41484 NT.e NT.e))) (NT.n 42508 (NT.n 42496 (NT.n 42000 (NT.n 41740 NT.e NT.e) NT.e) (NT.n 42504 NT.e NT.e)) (NT.n 42636 (NT.n 42632 NT.e NT.e) (NT.n 42639 NT.e NT.e)))) (NT.n 43656 (NT.n 42975 (NT.n 42752 (NT.n 42655 (NT.n 42652 NT.e NT.e) NT.e) (NT.n 42764 NT.e NT.e)) (NT.n 43528 (NT.n 43520 (NT.n 43040 NT.e NT.e) NT.e) (NT.n 43532 NT.e NT.e))) (NT.n 43948 (NT.n 43776 (NT.n 43663 (NT.n 43660 NT.e NT.e) NT.e) (NT.n 43788 NT.e NT.e)) (NT.n 44015 (NT.n 43951 NT.e NT.e) (NT.n 49151 NT.e NT.e))))) (NT.n 60332 (NT.n 58124 (NT.n 55040 (NT.n 54288 (NT.n 54028 (NT.n 54016 NT.e NT.e) NT.e) (NT.n 54613 NT.e NT.e)) (NT.n 55263 (NT.n 55135 (NT.n 55052 NT.e NT.e) NT.e) (NT.n 58112 NT.e NT.e))) (NT.n 59424 (NT.n 59148 (NT.n 59136 (NT.n 58384 NT.e NT.e) NT.e) (NT.n 59359 NT.e NT.e)) (NT.n 60160 (NT.n 60074 NT.e NT.e) (NT.n 60172 NT.e NT.e)))) (NT.n 63520 (NT.n 62480 (NT.n 62208 (NT.n 60399 (NT.n 60335 NT.e NT.e) NT.e) (NT.n 62220 NT.e NT.e)) (NT.n 63436 (NT.n 63244 (NT.n 63232 NT.e NT.e) NT.e) (NT.n 63452 NT.e NT.e))) (NT.n 64560 (NT.n 64460 (NT.n 64268 (NT.n 64256 NT.e NT.e) NT.e) (NT.n 64492 NT.e NT.e)) (NT.n 65292 (NT.n 65280 NT.e NT.e) (NT.n 65484 NT.e NT.e)))))))
private def ntR1 : NT := (NT.n 33551 (NT.n 15408 (NT.n 2060 (NT.n 1032 (NT.n 783 (NT.n 522 (NT.n 261 NT.e NT.e) NT.e) (NT.n 1028 NT.e NT.e)) (NT.n 2052 (NT.n 1036 NT.e NT.e) (NT.n 2056 NT.e NT.e))) (NT.n 5136 (NT.n 3080 (NT.n 3076 NT.e NT.e) (NT.n 3084 NT.e NT.e)) (NT.n 10272 (NT.n 5461 NT.e NT.e) (NT.n 10922 NT.e NT.e)))) (NT.n 21832 (NT.n 20744 (NT.n 17167 (NT.n 16906 (NT.n 16383 NT.e NT.e) NT.e) (NT.n 20736 NT.e NT.e)) (NT.n 21000 (NT.n 20748 NT.e NT.e) (NT.n 21828 NT.e NT.e))) (NT.n 22367 (NT.n 21839 (NT.n 21836 NT.e NT.e) (NT.n 22106 NT.e NT.e)) (NT.n 32767 (NT.n 27306 NT.e NT.e) (NT.n 33295 NT.e NT.e))))) (NT.n 43951 (NT.n 42000 (NT.n 38751 (NT.n 38538 (NT.n 38229 (NT.n 37904 NT.e NT.e) NT.e) (NT.n 38554 NT.e NT.e)) (NT.n 41472 (NT.n 38879 NT.e NT.e) (NT.n 41484 NT.e NT.e))) (NT.n 42636 (NT.n 42508 (NT.n 42496 NT.e NT.e) (NT.n 42632 NT.e NT.e)) (NT.n 43660 (NT.n 43656 NT.e NT.e) (NT.n 43948 NT.e NT.e)))) (NT.n 60399 (NT.n 55263 (NT.n 54288 (NT.n 49151 NT.e NT.e) (NT.n 54613 NT.e NT.e)) (NT.n 60074 (NT.n 59424 NT.e NT.e) (NT.n 60160 NT.e NT.e))) (NT.n 63452 (NT.n 63232 (NT.n 62208 NT.e NT.e) (NT.n 63436 NT.e NT.e)) (NT.n 64460 (NT.n 64256 NT.e NT.e) (NT.n 65484 NT.e NT.e))))))
private def ntInTL2 : NT := (NT.n 22106 (NT.n 5136 (NT.n 2052 (NT.n 1028 (NT.n 522 (NT.n 261 NT.e NT.e) (NT.n 783 NT.e NT.e)) (NT.n 1036 (NT.n 1032 NT.e NT.e) NT.e)) (NT.n 3076 (NT.n 2060 (NT.n 2056 NT.e NT.e) NT.e) (NT.n 3084 (NT.n 3080 NT.e NT.e) NT.e))) (NT.n 17167 (NT.n 10922 (NT.n 10272 (NT.n 5461 NT.e NT.e) NT.e) (NT.n 16383 (NT.n 15408 NT.e NT.e) NT.e)) (NT.n 21000 (NT.n 20748 (NT.n 20736 NT.e NT.e) NT.e) (NT.n 21836 (NT.n 21828 NT.e NT.e) NT.e)))) (NT.n 43951 (NT.n 38554 (NT.n 33295 (NT.n 27306 (NT.n 22367 NT.e NT.e) (NT.n 32767 NT.e NT.e)) (NT.n 38538 (NT.n 38229 NT.e NT.e) NT.e)) (NT.n 42636 (NT.n 42000 (NT.n 41472 NT.e NT.e) NT.e) (NT.n 43948 (NT.n 43656 NT.e NT.e) NT.e))) (NT.n 60160 (NT.n 54613 (NT.n 54288 (NT.n 49151 NT.e NT.e) NT.e) (NT.n 60074 (NT.n 55263 NT.e NT.e) NT.e)) (NT.n 63232 (NT.n 62208 (NT.n 60399 NT.e NT.e) NT.e) (NT.n 65484 (NT.n 63436 NT.e NT.e) NT.e)))))
private def ntInTR2 : NT := (NT.n 21836 (NT.n 5136 (NT.n 2052 (NT.n 1028 (NT.n 522 (NT.n 261 NT.e NT.e) (NT.n 783 NT.e NT.e)) (NT.n 1036 (NT.n 1032 NT.e NT.e) NT.e)) (NT.n 3076 (NT.n 2060 (NT.n 2056 NT.e NT.e) NT.e) (NT.n 3084 (NT.n 3080 NT.e NT.e) NT.e))) (NT.n 20736 (NT.n 10922 (NT.n 10272 (NT.n 5461 NT.e NT.e) NT.e) (NT.n 16383 (NT.n 15408 NT.e NT.e) NT.e)) (NT.n 21000 (NT.n 20748 (NT.n 20744 NT.e NT.e) NT.e) (NT.n 21832 (NT.n 21828 NT.e NT.e) NT.e)))) (NT.n 43951 (NT.n 38751 (NT.n 33551 (NT.n 27306 (NT.n 21839 NT.e NT.e) (NT.n 32767 NT.e NT.e)) (NT.n 38538 (NT.n 38229 NT.e NT.e) NT.e)) (NT.n 42000 (NT.n 41484 (NT.n 41472 NT.e NT.e) NT.e) (NT.n 43660 (NT.n 43656 NT.e NT.e) NT.e))) (NT.n 60399 (NT.n 54613 (NT.n 54288 (NT.n 49151 NT.e NT.e) NT.e) (NT.n 60160 (NT.n 60074 NT.e NT.e) NT.e)) (NT.n 63452 (NT.n 63232 (NT.n 62208 NT.e NT.e) NT.e) (NT.n 65484 (NT.n 64460 NT.e NT.e) NT.e)))))
private def ntInBL2 : NT := (NT.n 21839 (NT.n 5136 (NT.n 2052 (NT.n 1028 (NT.n 522 (NT.n 261 NT.e NT.e) (NT.n 783 NT.e NT.e)) (NT.n 1036 (NT.n 1032 NT.e NT.e) NT.e)) (NT.n 3076 (NT.n 2060 (NT.n 2056 NT.e NT.e) NT.e) (NT.n 3084 (NT.n 3080 NT.e NT.e) NT.e))) (NT.n 17167 (NT.n 10922 (NT.n 10272 (NT.n 5461 NT.e NT.e) NT.e) (NT.n 16383 (NT.n 15408 NT.e NT.e) NT.e)) (NT.n 21000 (NT.n 20748 (NT.n 20736 NT.e NT.e) NT.e) (NT.n 21832 (NT.n 21828 NT.e NT.e) NT.e)))) (NT.n 43948 (NT.n 38554 (NT.n 33295 (NT.n 27306 (NT.n 22106 NT.e NT.e) (NT.n 32767 NT.e NT.e)) (NT.n 38229 (NT.n 37904 NT.e NT.e) NT.e)) (NT.n 42496 (NT.n 41472 (NT.n 38879 NT.e NT.e) NT.e) (NT.n 43656 (NT.n 42632 NT.e NT.e) NT.e))) (NT.n 63232 (NT.n 60074 (NT.n 54613 (NT.n 49151 NT.e NT.e) NT.e) (NT.n 62208 (NT.n 60160 NT.e NT.e) NT.e)) (NT.n 64256 (NT.n 63452 (NT.n 63436 NT.e NT.e) NT.e) (NT.n 65484 (NT.n 64460 NT.e NT.e) NT.e)))))
private def ntInBR2 : NT := (NT.n 21839 (NT.n 5136 (NT.n 2052 (NT.n 1028 (NT.n 522 (NT.n 261 NT.e NT.e) (NT.n 783 NT.e NT.e)) (NT.n 1036 (NT.n 1032 NT.e NT.e) NT.e)) (NT.n 3076 (NT.n 2060 (NT.n 2056 NT.e NT.e) NT.e) (NT.n 3084 (NT.n 3080 NT.e NT.e) NT.e))) (NT.n 16906 (NT.n 10922 (NT.n 10272 (NT.n 5461 NT.e NT.e) NT.e) (NT.n 16383 (NT.n 15408 NT.e NT.e) NT.e)) (NT.n 20744 (NT.n 20736 (NT.n 17167 NT.e NT.e) NT.e) (NT.n 21832 (NT.n 21828 NT.e NT.e) NT.e)))) (NT.n 43948 (NT.n 38229 (NT.n 33295 (NT.n 27306 (NT.n 22106 NT.e NT.e) (NT.n 32767 NT.e NT.e)) (NT.n 37904 (NT.n 33551 NT.e NT.e) NT.e)) (NT.n 42000 (NT.n 41472 (NT.n 38538 NT.e NT.e) NT.e) (NT.n 43656 (NT.n 42508 NT.e NT.e) NT.e))) (NT.n 60399 (NT.n 54613 (NT.n 54288 (NT.n 49151 NT.e NT.e) NT.e) (NT.n 60074 (NT.n 59424 NT.e NT.e) NT.e)) (NT.n 64256 (NT.n 63452 (NT.n 62208 NT.e NT.e) NT.e) (NT.n 65484 (NT.n 64460 NT.e NT.e) NT.e)))))
private def ntAbLeft : NT := (NT.n 2060 (NT.n 1032 (NT.n 783 (NT.n 522 (NT.n 261 NT.e NT.e) NT.e) (NT.n 1028 NT.e NT.e)) (NT.n 2052 (NT.n 1036 NT.e NT.e) (NT.n 2056 NT.e NT.e))) (NT.n 10272 (NT.n 3084 (NT.n 3080 (NT.n 3076 NT.e NT.e) NT.e) (NT.n 5136 NT.e NT.e)) (NT.n 43951 (NT.n 15408 NT.e NT.e) (NT.n 60399 NT.e NT.e))))
private def ntAbTL : NT := (NT.n 3084 (NT.n 1036 (NT.n 783 (NT.n 522 (NT.n 261 NT.e NT.e) NT.e) (NT.n 1032 (NT.n 1028 NT.e NT.e) NT.e)) (NT.n 2060 (NT.n 2056 (NT.n 2052 NT.e NT.e) NT.e) (NT.n 3080 (NT.n 3076 NT.e NT.e) NT.e))) (NT.n 38554 (NT.n 15408 (NT.n 10272 (NT.n 5136 NT.e NT.e) NT.e) (NT.n 22367 (NT.n 22106 NT.e NT.e) NT.e)) (NT.n 55263 (NT.n 43951 (NT.n 43948 NT.e NT.e) NT.e) (NT.n 60399 NT.e NT.e))))
private def ntAbTR : NT := (NT.n 2056 (NT.n 1028 (NT.n 522 (NT.n 261 NT.e NT.e) (NT.n 783 NT.e NT.e)) (NT.n 1036 (NT.n 1032 NT.e NT.e) (NT.n 2052 NT.e NT.e))) (NT.n 3084 (NT.n 3076 (NT.n 2060 NT.e NT.e) (NT.n 3080 NT.e NT.e)) (NT.n 10272 (NT.n 5136 NT.e NT.e) (NT.n 15408 NT.e NT.e))))
private def ntRtBot : NT := (NT.n 2060 (NT.n 1032 (NT.n 783 (NT.n 522 (NT.n 261 NT.e NT.e) NT.e) (NT.n 1028 NT.e NT.e)) (NT.n 2052 (NT.n 1036 NT.e NT.e) (NT.n 2056 NT.e NT.e))) (NT.n 10272 (NT.n 3084 (NT.n 3080 (NT.n 3076 NT.e NT.e) NT.e) (NT.n 5136 NT.e NT.e)) (NT.n 33551 (NT.n 15408 NT.e NT.e) (NT.n 54288 NT.e NT.e))))
private def ntRtTR : NT := (NT.n 2056 (NT.n 1028 (NT.n 522 (NT.n 261 NT.e NT.e) (NT.n 783 NT.e NT.e)) (NT.n 1036 (NT.n 1032 NT.e NT.e) (NT.n 2052 NT.e NT.e))) (NT.n 3084 (NT.n 3076 (NT.n 2060 NT.e NT.e) (NT.n 3080 NT.e NT.e)) (NT.n 10272 (NT.n 5136 NT.e NT.e) (NT.n 15408 NT.e NT.e))))
private def ntRtBR : NT := (NT.n 3084 (NT.n 1036 (NT.n 783 (NT.n 522 (NT.n 261 NT.e NT.e) NT.e) (NT.n 1032 (NT.n 1028 NT.e NT.e) NT.e)) (NT.n 2060 (NT.n 2056 (NT.n 2052 NT.e NT.e) NT.e) (NT.n 3080 (NT.n 3076 NT.e NT.e) NT.e))) (NT.n 33295 (NT.n 15408 (NT.n 10272 (NT.n 5136 NT.e NT.e) NT.e) (NT.n 17167 (NT.n 16906 NT.e NT.e) NT.e)) (NT.n 54288 (NT.n 37904 (NT.n 33551 NT.e NT.e) NT.e) (NT.n 59424 NT.e NT.e))))

-- Named Bool predicates (so apply_norm44_at NEVER needs to synthesize P via whnf!)
private def pR1_1 (c0 c1 c2 c3 : Nat) : Bool :=
  ntInTL.mem c0 && ntInTR.mem c1 && ntInBL.mem c2 && ntInBR.mem c3
private def pR1_2 (c : Nat) : Bool :=
  !(ntInTL.mem c && ntInTR.mem c && ntInBL.mem c && ntInBR.mem c) || ntR1.mem c
private def pR2_1 (c0 c1 c2 c3 : Nat) : Bool :=
  !(ntR1.mem c0 && ntR1.mem c1 && ntR1.mem c2 && ntR1.mem c3) ||
  (ntInTL2.mem c0 && ntInTR2.mem c1 && ntInBL2.mem c2 && ntInBR2.mem c3)
private def pR2_2 (c : Nat) : Bool :=
  !(ntInTL2.mem c && ntInTR2.mem c && ntInBL2.mem c && ntInBR2.mem c) ||
  (isD33Code c || isA33Code c)
private def pDisj (c : Nat) : Bool := !(isD33Code c && isA33Code c)
private def pNoOv (c0 c1 c2 _ : Nat) : Bool :=
  !(isD33Code c0 && isA33Code c1) && !(isD33Code c0 && isA33Code c2) &&
  !(isA33Code c0 && isD33Code c1) && !(isA33Code c0 && isD33Code c2)
private def pAbLeft (c0 c1 c2 c3 : Nat) : Bool :=
  !(ntR1.mem c0 && ntR1.mem c1 && ntR1.mem c2 && isD33Code c3) || ntAbLeft.mem c1
private def pAbTL (c0 c1 c2 c3 : Nat) : Bool :=
  !(ntR1.mem c0 && ntR1.mem c1 && isD33Code c2 && isD33Code c3) || ntAbTL.mem c0
private def pAbTR (c0 c1 c2 c3 : Nat) : Bool :=
  !(ntAbLeft.mem c0 && ntR1.mem c1 && isD33Code c2 && isD33Code c3) || ntAbTR.mem c1
private def pAbD33 (c : Nat) : Bool := !(ntAbTL.mem c && ntAbTR.mem c) || isD33Code c
private def pRtBot (c0 c1 c2 c3 : Nat) : Bool :=
  !(isD33Code c0 && ntR1.mem c1 && ntR1.mem c2 && ntR1.mem c3) || ntRtBot.mem c1
private def pRtTR (c0 c1 c2 c3 : Nat) : Bool :=
  !(isD33Code c0 && ntR1.mem c1 && isD33Code c2 && ntRtBot.mem c3) || ntRtTR.mem c1
private def pRtBR (c0 c1 c2 c3 : Nat) : Bool :=
  !(isD33Code c0 && ntR1.mem c1 && isD33Code c2 && ntR1.mem c3) || ntRtBR.mem c3
private def pRtD33 (c : Nat) : Bool := !(ntRtTR.mem c && ntRtBR.mem c) || isD33Code c
private def pTest1a (c0 c1 c2 c3 : Nat) : Bool :=
  !(isD33Code c0 && isD33Code c2 && isD33Code c3 && ntR1.mem c1) || isD33Code c1
private def pD33Stripe (c : Nat) : Bool :=
  !isD33Code c ||
  let a := (c / 1024) % 4; let b := (c / 16) % 4; let d := c % 4; let e := (c / 4) % 4
  ((a == b) && (b != 0) && (0 == d) && (d == e)) ||
  ((a == b) && (b == 0) && (0 != d) && (d == e)) ||
  ((a != b) && (b == 0) && (0 == d) && (d != e))
private def pBlD33Border (g : List (List Nat)) : Bool :=
  !isD33Code (normCode33G g 1 0) ||
  let b0 := atG g 1 0; let b1 := atG g 1 1; let b2 := atG g 1 2
  let u00 := atG g 0 0; let u01 := atG g 0 1; let u02 := atG g 0 2; let u03 := atG g 0 3
  let u13 := atG g 1 3; let u23 := atG g 2 3; let u33 := atG g 3 3
  if b0 == b1 && b1 == b2 then
    u00 == b0 && u01 == b0 && u23 == b0 && u33 == b0
  else if b0 != b1 then
    u01 == b1 && u02 == b1 && u13 == b1 && u23 == b1
  else
    let dc := sub4 b2 b0
    let dx := sub4 u01 b0
    let dy := sub4 u23 b0
    (dc <= dx) && (u02 == b2) && (u03 == b2) && (u13 == b2) && (1 <= dy && dy <= dc)

private def pMaster44_B1 (g : List (List Nat)) : Bool :=
  let c0 := normCode33G g 0 0
  let c1 := normCode33G g 0 1
  let c2 := normCode33G g 1 0
  let c3 := normCode33G g 1 1
  pR1_1 c0 c1 c2 c3 && pR2_1 c0 c1 c2 c3 && pNoOv c0 c1 c2 c3 &&
  pAbLeft c0 c1 c2 c3 && pAbTL c0 c1 c2 c3 && pAbTR c0 c1 c2 c3 &&
  pRtBot c0 c1 c2 c3 && pRtTR c0 c1 c2 c3 && pRtBR c0 c1 c2 c3 &&
  pTest1a c0 c1 c2 c3 && pBlD33Border g

private def pMaster33_B1 (c : Nat) : Bool :=
  pR1_2 c && pR2_2 c && pDisj c && pAbD33 c && pRtD33 c && pD33Stripe c

private theorem chk_master44_B1 : allNorm44 pMaster44_B1 = true := by decide +kernel
private theorem chk_master33_B1 :
    allNorm33 (fun a1 a2 b0 b1 b2 c0 c1 c2 => pMaster33_B1 (pack8 a1 a2 b0 b1 b2 c0 c1 c2)) = true := by decide +kernel

private theorem master33_B1_sound (v : Fin 3 → Fin 3 → Fin 4) (hv : Good v) :
    pR1_2 (normCode33 v) = true ∧ pR2_2 (normCode33 v) = true ∧ pDisj (normCode33 v) = true ∧
    pAbD33 (normCode33 v) = true ∧ pRtD33 (normCode33 v) = true ∧ pD33Stripe (normCode33 v) = true := by
  have h := allNorm33_code_sound pMaster33_B1 chk_master33_B1 v hv
  simp only [pMaster33_B1, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem master44_B1_sound (v : Fin 4 → Fin 4 → Fin 4) (hv : Good v) :
    let c0 := normCode33 (subgrid v 0 0 (by omega) (by omega))
    let c1 := normCode33 (subgrid v 0 1 (by omega) (by omega))
    let c2 := normCode33 (subgrid v 1 0 (by omega) (by omega))
    let c3 := normCode33 (subgrid v 1 1 (by omega) (by omega))
    pR1_1 c0 c1 c2 c3 = true ∧ pR2_1 c0 c1 c2 c3 = true ∧ pNoOv c0 c1 c2 c3 = true ∧
    pAbLeft c0 c1 c2 c3 = true ∧ pAbTL c0 c1 c2 c3 = true ∧ pAbTR c0 c1 c2 c3 = true ∧
    pRtBot c0 c1 c2 c3 = true ∧ pRtTR c0 c1 c2 c3 = true ∧ pRtBR c0 c1 c2 c3 = true ∧
    pTest1a c0 c1 c2 c3 = true ∧ pBlD33Border (toGrid 4 (shiftV (-v 0 0) v)) = true := by
  let v' := shiftV (-v 0 0) v
  have hv' : Good v' := (good_shiftV _ v).mpr hv
  have h0' : v' 0 0 = 0 := by simp [v', shiftV]
  have h1 := allNorm44_sound pMaster44_B1 chk_master44_B1 v' hv' h0'
  unfold pMaster44_B1 at h1
  dsimp only at h1
  rw [normCode33G_toGrid v' 0 0 (by omega) (by omega),
      normCode33G_toGrid v' 0 1 (by omega) (by omega),
      normCode33G_toGrid v' 1 0 (by omega) (by omega),
      normCode33G_toGrid v' 1 1 (by omega) (by omega)] at h1
  have hs : ∀ r c (hr : r + 3 ≤ 4) (hc : c + 3 ≤ 4),
      normCode33 (subgrid v' r c hr hc) = normCode33 (subgrid v r c hr hc) := fun r c hr hc =>
    normCode33_shift (-v 0 0) (subgrid v r c hr hc)
  rw [hs 0 0 (by omega) (by omega), hs 0 1 (by omega) (by omega),
      hs 1 0 (by omega) (by omega), hs 1 1 (by omega) (by omega)] at h1
  simp only [Bool.and_eq_true] at h1
  exact ⟨h1.1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.2,
    h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2,
    h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩

private theorem subgrid_subgrid {M : ℕ} (v : Fin M → Fin M → Fin 4) (r c dr dc K : ℕ)
    (h1 : r + 4 ≤ M) (h2 : c + 4 ≤ M) (h3 : dr + K ≤ 4) (h4 : dc + K ≤ 4) :
    subgrid (subgrid v r c h1 h2) dr dc h3 h4 = subgrid v (r + dr) (c + dc) (by omega) (by omega) := by
  funext i j
  simp only [subgrid, Nat.add_assoc]

private theorem subgrid3_congr {M : ℕ} (v : Fin M → Fin M → Fin 4) {r1 r2 c1 c2 : ℕ}
    (hr1 : r1 + 3 ≤ M) (hc1 : c1 + 3 ≤ M) (hr2 : r2 + 3 ≤ M) (hc2 : c2 + 3 ≤ M)
    (hr : r1 = r2) (hc : c1 = c2) :
    (subgrid v r1 c1 hr1 hc1 : Fin 3 → Fin 3 → Fin 4) = subgrid v r2 c2 hr2 hc2 := by
  subst hr; subst hc; rfl

private theorem master44_B1_at {M : ℕ} (v : Fin (M + 1) → Fin (M + 1) → Fin 4) (hv : Good v)
    (r c : ℕ) (hr : r + 4 ≤ M + 1) (hc : c + 4 ≤ M + 1) :
    let c0 := normCode33 (subgrid v r c (by omega) (by omega))
    let c1 := normCode33 (subgrid v r (c + 1) (by omega) (by omega))
    let c2 := normCode33 (subgrid v (r + 1) c (by omega) (by omega))
    let c3 := normCode33 (subgrid v (r + 1) (c + 1) (by omega) (by omega))
    pR1_1 c0 c1 c2 c3 = true ∧ pR2_1 c0 c1 c2 c3 = true ∧ pNoOv c0 c1 c2 c3 = true ∧
    pAbLeft c0 c1 c2 c3 = true ∧ pAbTL c0 c1 c2 c3 = true ∧ pAbTR c0 c1 c2 c3 = true ∧
    pRtBot c0 c1 c2 c3 = true ∧ pRtTR c0 c1 c2 c3 = true ∧ pRtBR c0 c1 c2 c3 = true ∧
    pTest1a c0 c1 c2 c3 = true := by
  have h := master44_B1_sound (subgrid v r c hr hc) (good_subgrid v hv r c hr hc)
  dsimp only at h ⊢
  simp only [subgrid_subgrid] at h
  have e0 : (subgrid v (r + 0) (c + 0) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid v r c (by omega) (by omega) := subgrid3_congr v _ _ _ _ (by omega) (by omega)
  have e1 : (subgrid v (r + 0) (c + 1) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid v r (c + 1) (by omega) (by omega) := subgrid3_congr v _ _ _ _ (by omega) rfl
  have e2 : (subgrid v (r + 1) (c + 0) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid v (r + 1) c (by omega) (by omega) := subgrid3_congr v _ _ _ _ rfl (by omega)
  rw [e0, e1, e2] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

private theorem sub33_in_R1 {M : ℕ} (v : Fin (M + 1) → Fin (M + 1) → Fin 4) (hv : Good v)
    (i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 4 ≤ M + 1) (hj1 : 1 ≤ j) (hj2 : j + 4 ≤ M + 1) :
    ntR1.mem (normCode33 (subgrid v i j (by omega) (by omega))) = true := by
  have hTL := (master44_B1_at v hv i j (by omega) (by omega)).1
  have hTR := (master44_B1_at v hv i (j - 1) (by omega) (by omega)).1
  have hBL := (master44_B1_at v hv (i - 1) j (by omega) (by omega)).1
  have hBR := (master44_B1_at v hv (i - 1) (j - 1) (by omega) (by omega)).1
  simp only [pR1_1, Bool.and_eq_true] at hTL hTR hBL hBR
  have e2 : (subgrid v i (j - 1 + 1) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid v i j (by omega) (by omega) := subgrid3_congr v _ _ _ _ rfl (by omega)
  have e3 : (subgrid v (i - 1 + 1) j (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid v i j (by omega) (by omega) := subgrid3_congr v _ _ _ _ (by omega) rfl
  have e4 : (subgrid v (i - 1 + 1) (j - 1 + 1) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid v i j (by omega) (by omega) := subgrid3_congr v _ _ _ _ (by omega) (by omega)
  have ht1 := hTL.1.1.1
  have ht2 : ntInTR.mem (normCode33 (subgrid v i j (by omega) (by omega))) = true := by rw [← e2]; exact hTR.1.1.2
  have ht3 : ntInBL.mem (normCode33 (subgrid v i j (by omega) (by omega))) = true := by rw [← e3]; exact hBL.1.2
  have ht4 : ntInBR.mem (normCode33 (subgrid v i j (by omega) (by omega))) = true := by rw [← e4]; exact hBR.2
  have hc := (master33_B1_sound (subgrid v i j (by omega) (by omega)) (good_subgrid v hv i j (by omega) (by omega))).1
  simp only [pR1_2, ht1, ht2, ht3, ht4, Bool.and_self, Bool.not_true, Bool.false_or] at hc
  exact hc

private theorem sub33_in_D33_or_A33 {M : ℕ} (v : Fin (M + 1) → Fin (M + 1) → Fin 4) (hv : Good v)
    (i j : ℕ) (hi1 : 2 ≤ i) (hi2 : i + 5 ≤ M + 1) (hj1 : 2 ≤ j) (hj2 : j + 5 ≤ M + 1) :
    IsDiag33 (subgrid v i j (by omega) (by omega)) ∨ IsAnti33 (subgrid v i j (by omega) (by omega)) := by
  have appR2 : ∀ r c (hr1 : 1 ≤ r) (hr2 : r + 5 ≤ M + 1) (hc1 : 1 ≤ c) (hc2 : c + 5 ≤ M + 1),
      ntInTL2.mem (normCode33 (subgrid v r c (by omega) (by omega))) = true ∧
      ntInTR2.mem (normCode33 (subgrid v r (c + 1) (by omega) (by omega))) = true ∧
      ntInBL2.mem (normCode33 (subgrid v (r + 1) c (by omega) (by omega))) = true ∧
      ntInBR2.mem (normCode33 (subgrid v (r + 1) (c + 1) (by omega) (by omega))) = true := by
    intro r c hr1 hr2 hc1 hc2
    have h := (master44_B1_at v hv r c (by omega) (by omega)).2.1
    have r0 := sub33_in_R1 v hv r c (by omega) (by omega) (by omega) (by omega)
    have r1 := sub33_in_R1 v hv r (c + 1) (by omega) (by omega) (by omega) (by omega)
    have r2 := sub33_in_R1 v hv (r + 1) c (by omega) (by omega) (by omega) (by omega)
    have r3 := sub33_in_R1 v hv (r + 1) (c + 1) (by omega) (by omega) (by omega) (by omega)
    simp only [pR2_1, r0, r1, r2, r3, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hTL := (appR2 i j (by omega) (by omega) (by omega) (by omega)).1
  have hTR := (appR2 i (j - 1) (by omega) (by omega) (by omega) (by omega)).2.1
  have hBL := (appR2 (i - 1) j (by omega) (by omega) (by omega) (by omega)).2.2.1
  have hBR := (appR2 (i - 1) (j - 1) (by omega) (by omega) (by omega) (by omega)).2.2.2
  have e2 : (subgrid v i (j - 1 + 1) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid v i j (by omega) (by omega) := subgrid3_congr v _ _ _ _ rfl (by omega)
  have e3 : (subgrid v (i - 1 + 1) j (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid v i j (by omega) (by omega) := subgrid3_congr v _ _ _ _ (by omega) rfl
  have e4 : (subgrid v (i - 1 + 1) (j - 1 + 1) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid v i j (by omega) (by omega) := subgrid3_congr v _ _ _ _ (by omega) (by omega)
  rw [e2] at hTR; rw [e3] at hBL; rw [e4] at hBR
  have hc := (master33_B1_sound (subgrid v i j (by omega) (by omega)) (good_subgrid v hv i j (by omega) (by omega))).2.1
  simp only [pR2_2, hTL, hTR, hBL, hBR, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    isD33Code_iff, isA33Code_iff] at hc
  exact hc

private theorem d33_not_a33 (v : Fin 3 → Fin 3 → Fin 4) (hv : Good v) :
    ¬ (IsDiag33 v ∧ IsAnti33 v) := by
  rintro ⟨hd, ha⟩
  have h := (master33_B1_sound v hv).2.2.1
  rw [← isD33Code_iff] at hd; rw [← isA33Code_iff] at ha
  simp [pDisj, hd, ha] at h

private theorem d33_step_right {M : ℕ} (v : Fin (M + 1) → Fin (M + 1) → Fin 4) (hv : Good v)
    (i j : ℕ) (hi : i + 4 ≤ M + 1) (hj : j + 4 ≤ M + 1)
    (hd : IsDiag33 (subgrid v i j (by omega) (by omega)))
    (h2 : IsDiag33 (subgrid v i (j + 1) (by omega) (by omega)) ∨
          IsAnti33 (subgrid v i (j + 1) (by omega) (by omega))) :
    IsDiag33 (subgrid v i (j + 1) (by omega) (by omega)) := by
  rcases h2 with h2 | h2
  · exact h2
  · exfalso
    have h := (master44_B1_at v hv i j hi hj).2.2.1
    rw [← isD33Code_iff] at hd; rw [← isA33Code_iff] at h2
    simp [pNoOv, hd, h2] at h

private theorem d33_step_down {M : ℕ} (v : Fin (M + 1) → Fin (M + 1) → Fin 4) (hv : Good v)
    (i j : ℕ) (hi : i + 4 ≤ M + 1) (hj : j + 4 ≤ M + 1)
    (hd : IsDiag33 (subgrid v i j (by omega) (by omega)))
    (h2 : IsDiag33 (subgrid v (i + 1) j (by omega) (by omega)) ∨
          IsAnti33 (subgrid v (i + 1) j (by omega) (by omega))) :
    IsDiag33 (subgrid v (i + 1) j (by omega) (by omega)) := by
  rcases h2 with h2 | h2
  · exact h2
  · exfalso
    have h := (master44_B1_at v hv i j hi hj).2.2.1
    rw [← isD33Code_iff] at hd; rw [← isA33Code_iff] at h2
    simp [pNoOv, hd, h2] at h

private def IsDiag {n : ℕ} (hn : 6 ≤ n) (v : Fin (n + 1) → Fin (n + 1) → Fin 4) : Prop :=
  Good v ∧ IsDiag33 (subgrid v 2 2 (by omega) (by omega))

private def IsAnti {n : ℕ} (hn : 6 ≤ n) (v : Fin (n + 1) → Fin (n + 1) → Fin 4) : Prop :=
  Good v ∧ IsAnti33 (subgrid v 2 2 (by omega) (by omega))

private theorem diag_all_pad2 {n : ℕ} (hn : 6 ≤ n) (v : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hv : IsDiag hn v) (i j : ℕ) (hi1 : 2 ≤ i) (hi2 : i + 5 ≤ n + 1)
    (hj1 : 2 ≤ j) (hj2 : j + 5 ≤ n + 1) :
    IsDiag33 (subgrid v i j (by omega) (by omega)) := by
  have hrow : ∀ d (hd : 2 + d + 5 ≤ n + 1), IsDiag33 (subgrid v (2 + d) 2 (by omega) (by omega)) := by
    intro d
    induction d with
    | zero => intro _; exact hv.2
    | succ d ih =>
      intro hd
      exact d33_step_down v hv.1 (2 + d) 2 (by omega) (by omega) (ih (by omega))
        (sub33_in_D33_or_A33 v hv.1 (2 + d + 1) 2 (by omega) (by omega) (by omega) (by omega))
  have hcol : ∀ d (hd : 2 + d + 5 ≤ n + 1), IsDiag33 (subgrid v i (2 + d) (by omega) (by omega)) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hr := hrow (i - 2) (by omega)
      have heq : (subgrid v (2 + (i - 2)) 2 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
          subgrid v i 2 (by omega) (by omega) := subgrid3_congr v _ _ _ _ (by omega) rfl
      rw [← heq]; exact hr
    | succ d ih =>
      intro hd
      exact d33_step_right v hv.1 i (2 + d) (by omega) (by omega) (ih (by omega))
        (sub33_in_D33_or_A33 v hv.1 i (2 + d + 1) (by omega) (by omega) (by omega) (by omega))
  have hc := hcol (j - 2) (by omega)
  have heq : (subgrid v i (2 + (j - 2)) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid v i j (by omega) (by omega) := subgrid3_congr v _ _ _ _ rfl (by omega)
  rw [← heq]; exact hc

private theorem isDiag33_rot90 {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (i j : ℕ) (hi : i + 3 ≤ n + 1) (hj : j + 3 ≤ n + 1) :
    IsAnti33 (subgrid (rot90V v) i j hi hj) ↔
    IsDiag33 (subgrid v j (n - 2 - i) (by omega) (by omega)) := by
  unfold IsAnti33 IsDiag33 subgrid rot90V
  have r0 : (⟨i + 0, by omega⟩ : Fin (n + 1)).rev = ⟨n - 2 - i + 2, by omega⟩ := by ext; simp [Fin.rev]; omega
  have r1 : (⟨i + 1, by omega⟩ : Fin (n + 1)).rev = ⟨n - 2 - i + 1, by omega⟩ := by ext; simp [Fin.rev]; omega
  have r2 : (⟨i + 2, by omega⟩ : Fin (n + 1)).rev = ⟨n - 2 - i + 0, by omega⟩ := by ext; simp [Fin.rev]; omega
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, r0, r1, r2]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2.symm, h1.symm, h3.symm, h4.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2.symm, h1.symm, h3.symm, h4.symm⟩

private theorem isDiag33_rot180 {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (i j : ℕ) (hi : i + 3 ≤ n + 1) (hj : j + 3 ≤ n + 1) :
    IsDiag33 (subgrid (rot180V v) i j hi hj) ↔
    IsDiag33 (subgrid v (n - 2 - i) (n - 2 - j) (by omega) (by omega)) := by
  unfold IsDiag33 subgrid rot180V
  have ri0 : (⟨i + 0, by omega⟩ : Fin (n + 1)).rev = ⟨n - 2 - i + 2, by omega⟩ := by ext; simp [Fin.rev]; omega
  have ri1 : (⟨i + 1, by omega⟩ : Fin (n + 1)).rev = ⟨n - 2 - i + 1, by omega⟩ := by ext; simp [Fin.rev]; omega
  have ri2 : (⟨i + 2, by omega⟩ : Fin (n + 1)).rev = ⟨n - 2 - i + 0, by omega⟩ := by ext; simp [Fin.rev]; omega
  have rj0 : (⟨j + 0, by omega⟩ : Fin (n + 1)).rev = ⟨n - 2 - j + 2, by omega⟩ := by ext; simp [Fin.rev]; omega
  have rj1 : (⟨j + 1, by omega⟩ : Fin (n + 1)).rev = ⟨n - 2 - j + 1, by omega⟩ := by ext; simp [Fin.rev]; omega
  have rj2 : (⟨j + 2, by omega⟩ : Fin (n + 1)).rev = ⟨n - 2 - j + 0, by omega⟩ := by ext; simp [Fin.rev]; omega
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ri0, ri1, ri2, rj0, rj1, rj2]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2.symm, h1.symm, h4.symm, h3.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2.symm, h1.symm, h4.symm, h3.symm⟩

private theorem isDiag_rot180 {n : ℕ} (hn : 6 ≤ n) (v : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hv : IsDiag hn v) : IsDiag hn (rot180V v) := by
  refine ⟨(good_rot180V v).mpr hv.1, ?_⟩
  rw [isDiag33_rot180]
  exact diag_all_pad2 hn v hv (n - 4) (n - 4) (by omega) (by omega) (by omega) (by omega)

private theorem isAnti_iff_rot90_diag {n : ℕ} (hn : 6 ≤ n) (v : Fin (n + 1) → Fin (n + 1) → Fin 4) :
    IsAnti hn (rot90V v) ↔ IsDiag hn v := by
  constructor
  · rintro ⟨hg, ha⟩
    have hg' : Good v := (good_rot90V v).mp hg
    rw [isDiag33_rot90] at ha
    rcases sub33_in_D33_or_A33 v hg' 2 2 (by omega) (by omega) (by omega) (by omega) with h2 | h2
    · exact ⟨hg', h2⟩
    · exfalso
      have hcol : ∀ d (hd : 2 + d + 5 ≤ n + 1), IsAnti33 (subgrid v 2 (2 + d) (by omega) (by omega)) := by
        intro d
        induction d with
        | zero => intro _; exact h2
        | succ d ih =>
          intro hd
          have hp := ih (by omega)
          rcases sub33_in_D33_or_A33 v hg' 2 (2 + d + 1) (by omega) (by omega) (by omega) (by omega) with hd' | ha'
          · exfalso
            have h := (master44_B1_at v hg' 2 (2 + d) (by omega) (by omega)).2.2.1
            rw [← isA33Code_iff] at hp; rw [← isD33Code_iff] at hd'
            simp [pNoOv, hp, hd'] at h
          · exact ha'
      have hfa := hcol (n - 6) (by omega)
      have heq : (subgrid v 2 (2 + (n - 6)) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
          subgrid v 2 (n - 4) (by omega) (by omega) := subgrid3_congr v _ _ _ _ rfl (by omega)
      rw [heq] at hfa
      have heq2 : (subgrid v 2 (n - 2 - 2) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
          subgrid v 2 (n - 4) (by omega) (by omega) := subgrid3_congr v _ _ _ _ rfl (by omega)
      rw [heq2] at ha
      exact d33_not_a33 _ (good_subgrid v hg' 2 (n - 4) (by omega) (by omega)) ⟨ha, hfa⟩
  · intro hv
    refine ⟨(good_rot90V v).mpr hv.1, ?_⟩
    rw [isDiag33_rot90]
    exact diag_all_pad2 hn v hv 2 (n - 4) (by omega) (by omega) (by omega) (by omega)

open Classical in
private theorem a_eq_two_mul_diag {n : ℕ} (hn : 6 ≤ n) :
    a n = 2 * (Finset.univ.filter fun v : Fin (n + 1) → Fin (n + 1) → Fin 4 => IsDiag hn v).card := by
  unfold a
  have hpart : (Finset.univ.filter fun v : Fin (n + 1) → Fin (n + 1) → Fin 4 => Good v) =
      (Finset.univ.filter fun v => IsDiag hn v) ∪ (Finset.univ.filter fun v => IsAnti hn v) := by
    apply Finset.ext
    intro v
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, IsDiag, IsAnti]
    constructor
    · intro hv
      rcases sub33_in_D33_or_A33 v hv 2 2 (by omega) (by omega) (by omega) (by omega) with hd | ha
      · exact Or.inl ⟨hv, hd⟩
      · exact Or.inr ⟨hv, ha⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hdisj : Disjoint (Finset.univ.filter fun v : Fin (n + 1) → Fin (n + 1) → Fin 4 => IsDiag hn v)
      (Finset.univ.filter fun v => IsAnti hn v) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_filter] at hv1 hv2
    exact d33_not_a33 _ (good_subgrid v hv1.2.1 2 2 (by omega) (by omega)) ⟨hv1.2.2, hv2.2.2⟩
  have heq_card : (Finset.univ.filter fun v : Fin (n + 1) → Fin (n + 1) → Fin 4 => IsAnti hn v).card =
      (Finset.univ.filter fun v : Fin (n + 1) → Fin (n + 1) → Fin 4 => IsDiag hn v).card := by
    have h4 : ∀ v : Fin (n + 1) → Fin (n + 1) → Fin 4, rot90V (rot90V (rot90V (rot90V v))) = v := fun v => by
      rw [rot90V_rot90V, rot90V_rot90V, rot180V_rot180V]
    let e : {v : Fin (n + 1) → Fin (n + 1) → Fin 4 // IsDiag hn v} ≃
        {v : Fin (n + 1) → Fin (n + 1) → Fin 4 // IsAnti hn v} :=
      { toFun := fun x => ⟨rot90V x.1, (isAnti_iff_rot90_diag hn x.1).mpr x.2⟩,
         invFun := fun x => ⟨rot90V (rot90V (rot90V x.1)), (isAnti_iff_rot90_diag hn _).mp (by
           simpa only [h4] using x.2)⟩,
         left_inv := fun x => Subtype.ext (h4 x.1),
         right_inv := fun x => Subtype.ext (h4 x.1) }
    have hc := Fintype.card_congr e
    simpa only [Fintype.card_subtype] using hc.symm
  rw [hpart, Finset.card_union_of_disjoint hdisj, heq_card, two_mul]

private theorem isDiag_shiftV {n : ℕ} (hn : 6 ≤ n) (k : Fin 4) (v : Fin (n + 1) → Fin (n + 1) → Fin 4) :
    IsDiag hn (shiftV k v) ↔ IsDiag hn v := by
  unfold IsDiag
  rw [good_shiftV]
  have h : (subgrid (shiftV k v) 2 2 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      shiftV k (subgrid v 2 2 (by omega) (by omega)) := rfl
  rw [h, ← isD33Code_iff, ← isD33Code_iff, normCode33_shift]

open Classical in
private theorem a_eq_eight_mul_diag_norm {n : ℕ} (hn : 6 ≤ n) :
    a n = 8 * (Finset.univ.filter fun v : Fin (n + 1) → Fin (n + 1) → Fin 4 =>
      IsDiag hn v ∧ v ⟨2, by omega⟩ ⟨2, by omega⟩ = 0).card := by
  rw [a_eq_two_mul_diag hn]
  rw [card_filter_shift_inv (fun v => IsDiag hn v) ⟨2, by omega⟩ ⟨2, by omega⟩
      (d2 := Classical.decPred _) (isDiag_shiftV hn)]
  rw [← Nat.mul_assoc]
  have h8 : 2 * 4 = 8 := rfl
  rw [h8]
  congr 1
  congr 1
  ext v
  simp

private theorem test1a_apply {M : ℕ} (v : Fin (M + 1) → Fin (M + 1) → Fin 4) (hv : Good v)
    (r c : ℕ) (hr : r + 4 ≤ M + 1) (hc : c + 4 ≤ M + 1)
    (h0 : IsDiag33 (subgrid v r c (by omega) (by omega)))
    (h2 : IsDiag33 (subgrid v (r + 1) c (by omega) (by omega)))
    (h3 : IsDiag33 (subgrid v (r + 1) (c + 1) (by omega) (by omega)))
    (h1 : ntR1.mem (normCode33 (subgrid v r (c + 1) (by omega) (by omega))) = true) :
    IsDiag33 (subgrid v r (c + 1) (by omega) (by omega)) := by
  have h := (master44_B1_at v hv r c hr hc).2.2.2.2.2.2.2.2.2
  rw [← isD33Code_iff] at h0 h2 h3 ⊢
  simp only [pTest1a, h0, h2, h3, h1, Bool.and_self, Bool.not_true, Bool.false_or] at h
  exact h

private def HasCleanStripes {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → Fin 4) : Prop :=
  ∀ (i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 4 ≤ n + 1) (hj1 : 1 ≤ j) (hj2 : j + 4 ≤ n + 1),
    ¬ (i + j ≤ 3) → ¬ ((n - 3 - i) + (n - 3 - j) ≤ 1) →
    IsDiag33 (subgrid v i j (by omega) (by omega))

private theorem hasCleanStripes_of_ge8 {n : ℕ} (hn : 8 ≤ n)
    (v : Fin (n + 1) → Fin (n + 1) → Fin 4) (hv : IsDiag (by omega : 6 ≤ n) v) :
    HasCleanStripes v := by
  have hTR_half : ∀ (w : Fin (n + 1) → Fin (n + 1) → Fin 4), IsDiag (by omega : 6 ≤ n) w →
      (∀ (j : ℕ) (_ : 3 ≤ j) (_ : j + 4 ≤ n + 1), IsDiag33 (subgrid w 1 j (by omega) (by omega))) ∧
      (∀ (i : ℕ) (_ : 1 ≤ i) (_ : i + 6 ≤ n + 1), IsDiag33 (subgrid w i (n - 3) (by omega) (by omega))) := by
    intro w hw
    have hrow1_mid : ∀ (j : ℕ) (_ : 3 ≤ j) (_ : j + 6 ≤ n + 1), IsDiag33 (subgrid w 1 j (by omega) (by omega)) := by
      intro j hj1 hj2
      have hL := (master44_B1_at w hw.1 1 (j - 2) (by omega) (by omega)).2.2.2.1
      have r1a := sub33_in_R1 w hw.1 1 (j - 2) (by omega) (by omega) (by omega) (by omega)
      have r1b := sub33_in_R1 w hw.1 1 (j - 2 + 1) (by omega) (by omega) (by omega) (by omega)
      have r1c := sub33_in_R1 w hw.1 2 (j - 2) (by omega) (by omega) (by omega) (by omega)
      have d1d := (isD33Code_iff _).mpr (diag_all_pad2 (by omega) w hw 2 (j - 2 + 1) (by omega) (by omega) (by omega) (by omega))
      simp only [pAbLeft, r1a, r1b, r1c, d1d, Bool.and_self, Bool.not_true, Bool.false_or] at hL
      have hTR := (master44_B1_at w hw.1 1 (j - 1) (by omega) (by omega)).2.2.2.2.2.1
      have eL : (subgrid w 1 (j - 2 + 1) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
          subgrid w 1 (j - 1) (by omega) (by omega) := subgrid3_congr w _ _ _ _ rfl (by omega)
      rw [eL] at hL
      have r2b := sub33_in_R1 w hw.1 1 (j - 1 + 1) (by omega) (by omega) (by omega) (by omega)
      have d2c := (isD33Code_iff _).mpr (diag_all_pad2 (by omega) w hw 2 (j - 1) (by omega) (by omega) (by omega) (by omega))
      have d2d := (isD33Code_iff _).mpr (diag_all_pad2 (by omega) w hw 2 (j - 1 + 1) (by omega) (by omega) (by omega) (by omega))
      simp only [pAbTR, hL, r2b, d2c, d2d, Bool.and_self, Bool.not_true, Bool.false_or] at hTR
      have eJ : (subgrid w 1 (j - 1 + 1) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
          subgrid w 1 j (by omega) (by omega) := subgrid3_congr w _ _ _ _ rfl (by omega)
      rw [eJ] at hTR
      have hTL := (master44_B1_at w hw.1 1 j (by omega) (by omega)).2.2.2.2.1
      have r3a := sub33_in_R1 w hw.1 1 j (by omega) (by omega) (by omega) (by omega)
      have r3b := sub33_in_R1 w hw.1 1 (j + 1) (by omega) (by omega) (by omega) (by omega)
      have d3c := (isD33Code_iff _).mpr (diag_all_pad2 (by omega) w hw 2 j (by omega) (by omega) (by omega) (by omega))
      have d3d := (isD33Code_iff _).mpr (diag_all_pad2 (by omega) w hw 2 (j + 1) (by omega) (by omega) (by omega) (by omega))
      simp only [pAbTL, r3a, r3b, d3c, d3d, Bool.and_self, Bool.not_true, Bool.false_or] at hTL
      have hc := (master33_B1_sound (subgrid w 1 j (by omega) (by omega)) (good_subgrid w hw.1 1 j (by omega) (by omega))).2.2.2.1
      simp only [pAbD33, hTL, hTR, Bool.and_self, Bool.not_true, Bool.false_or, isD33Code_iff] at hc
      exact hc
    have hcol_mid : ∀ (i : ℕ) (_ : 3 ≤ i) (_ : i + 6 ≤ n + 1), IsDiag33 (subgrid w i (n - 3) (by omega) (by omega)) := by
      intro i hi1 hi2
      have hB := (master44_B1_at w hw.1 (i + 1) (n - 4) (by omega) (by omega)).2.2.2.2.2.2.1
      have d1a := (isD33Code_iff _).mpr (diag_all_pad2 (by omega) w hw (i + 1) (n - 4) (by omega) (by omega) (by omega) (by omega))
      have r1b := sub33_in_R1 w hw.1 (i + 1) (n - 4 + 1) (by omega) (by omega) (by omega) (by omega)
      have r1c := sub33_in_R1 w hw.1 (i + 2) (n - 4) (by omega) (by omega) (by omega) (by omega)
      have r1d := sub33_in_R1 w hw.1 (i + 2) (n - 4 + 1) (by omega) (by omega) (by omega) (by omega)
      simp only [pRtBot, d1a, r1b, r1c, r1d, Bool.and_self, Bool.not_true, Bool.false_or] at hB
      have hTR := (master44_B1_at w hw.1 i (n - 4) (by omega) (by omega)).2.2.2.2.2.2.2.1
      have d2a := (isD33Code_iff _).mpr (diag_all_pad2 (by omega) w hw i (n - 4) (by omega) (by omega) (by omega) (by omega))
      have r2b := sub33_in_R1 w hw.1 i (n - 4 + 1) (by omega) (by omega) (by omega) (by omega)
      have d2c := (isD33Code_iff _).mpr (diag_all_pad2 (by omega) w hw (i + 1) (n - 4) (by omega) (by omega) (by omega) (by omega))
      simp only [pRtTR, d2a, r2b, d2c, hB, Bool.and_self, Bool.not_true, Bool.false_or] at hTR
      have hBR := (master44_B1_at w hw.1 (i - 1) (n - 4) (by omega) (by omega)).2.2.2.2.2.2.2.2.1
      have d3a := (isD33Code_iff _).mpr (diag_all_pad2 (by omega) w hw (i - 1) (n - 4) (by omega) (by omega) (by omega) (by omega))
      have r3b := sub33_in_R1 w hw.1 (i - 1) (n - 4 + 1) (by omega) (by omega) (by omega) (by omega)
      have d3c := (isD33Code_iff _).mpr (diag_all_pad2 (by omega) w hw (i - 1 + 1) (n - 4) (by omega) (by omega) (by omega) (by omega))
      have r3d := sub33_in_R1 w hw.1 (i - 1 + 1) (n - 4 + 1) (by omega) (by omega) (by omega) (by omega)
      simp only [pRtBR, d3a, r3b, d3c, r3d, Bool.and_self, Bool.not_true, Bool.false_or] at hBR
      have eI1 : (subgrid w i (n - 4 + 1) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
          subgrid w i (n - 3) (by omega) (by omega) := subgrid3_congr w _ _ _ _ rfl (by omega)
      have eI2 : (subgrid w (i - 1 + 1) (n - 4 + 1) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
          subgrid w i (n - 3) (by omega) (by omega) := subgrid3_congr w _ _ _ _ (by omega) (by omega)
      rw [eI1] at hTR; rw [eI2] at hBR
      have hc := (master33_B1_sound (subgrid w i (n - 3) (by omega) (by omega)) (good_subgrid w hw.1 i (n - 3) (by omega) (by omega))).2.2.2.2.1
      simp only [pRtD33, hTR, hBR, Bool.and_self, Bool.not_true, Bool.false_or, isD33Code_iff] at hc
      exact hc
    have h1_n4 : IsDiag33 (subgrid w 1 (n - 4) (by omega) (by omega)) := by
      have h := test1a_apply w hw.1 1 (n - 5) (by omega) (by omega)
        (hrow1_mid (n - 5) (by omega) (by omega))
        (diag_all_pad2 (by omega) w hw 2 (n - 5) (by omega) (by omega) (by omega) (by omega))
        (diag_all_pad2 (by omega) w hw 2 (n - 5 + 1) (by omega) (by omega) (by omega) (by omega))
        (sub33_in_R1 w hw.1 1 (n - 5 + 1) (by omega) (by omega) (by omega) (by omega))
      have e : (subgrid w 1 (n - 5 + 1) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
          subgrid w 1 (n - 4) (by omega) (by omega) := subgrid3_congr w _ _ _ _ rfl (by omega)
      rw [← e]; exact h
    have h2_n3 : IsDiag33 (subgrid w 2 (n - 3) (by omega) (by omega)) := by
      have h3 := hcol_mid 3 (by omega) (by omega)
      have e3 : (subgrid w 3 (n - 4 + 1) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
          subgrid w 3 (n - 3) (by omega) (by omega) := subgrid3_congr w _ _ _ _ rfl (by omega)
      have h := test1a_apply w hw.1 2 (n - 4) (by omega) (by omega)
        (diag_all_pad2 (by omega) w hw 2 (n - 4) (by omega) (by omega) (by omega) (by omega))
        (diag_all_pad2 (by omega) w hw 3 (n - 4) (by omega) (by omega) (by omega) (by omega))
        (by rw [e3]; exact h3)
        (sub33_in_R1 w hw.1 2 (n - 4 + 1) (by omega) (by omega) (by omega) (by omega))
      have e : (subgrid w 2 (n - 4 + 1) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
          subgrid w 2 (n - 3) (by omega) (by omega) := subgrid3_congr w _ _ _ _ rfl (by omega)
      rw [← e]; exact h
    have h1_n3 : IsDiag33 (subgrid w 1 (n - 3) (by omega) (by omega)) := by
      have e2 : (subgrid w 2 (n - 4 + 1) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
          subgrid w 2 (n - 3) (by omega) (by omega) := subgrid3_congr w _ _ _ _ rfl (by omega)
      have e1 : (subgrid w 1 (n - 4 + 1) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
          subgrid w 1 (n - 3) (by omega) (by omega) := subgrid3_congr w _ _ _ _ rfl (by omega)
      have h := test1a_apply w hw.1 1 (n - 4) (by omega) (by omega)
        h1_n4
        (diag_all_pad2 (by omega) w hw 2 (n - 4) (by omega) (by omega) (by omega) (by omega))
        (by rw [e2]; exact h2_n3)
        (sub33_in_R1 w hw.1 1 (n - 4 + 1) (by omega) (by omega) (by omega) (by omega))
      rw [← e1]; exact h
    refine ⟨fun j hj1 hj2 => ?_, fun i hi1 hi2 => ?_⟩
    · by_cases hjm : j + 6 ≤ n + 1
      · exact hrow1_mid j hj1 hjm
      · by_cases hje : j = n - 4
        · subst j; exact h1_n4
        · have hj3 : j = n - 3 := by omega
          subst j; exact h1_n3
    · by_cases hi3 : 3 ≤ i
      · exact hcol_mid i hi3 hi2
      · by_cases hi1' : i = 1
        · subst i; exact h1_n3
        · have hi2' : i = 2 := by omega
          subst i; exact h2_n3
  intro i j hi1 hi2 hj1 hj2 htl hbr
  by_cases hpad : 2 ≤ i ∧ i + 5 ≤ n + 1 ∧ 2 ≤ j ∧ j + 5 ≤ n + 1
  · exact diag_all_pad2 (by omega) v hv i j hpad.1 hpad.2.1 hpad.2.2.1 hpad.2.2.2
  · have htop := hTR_half v hv
    have hbot := hTR_half (rot180V v) (isDiag_rot180 (by omega) v hv)
    by_cases hi_1 : i = 1
    · subst i; exact htop.1 j (by omega) (by omega)
    · by_cases hj_m : j = n - 3
      · subst j; exact htop.2 i (by omega) (by omega)
      · by_cases hi_m : i = n - 3
        · subst i
          have h := hbot.1 (n - 2 - j) (by omega) (by omega)
          rw [isDiag33_rot180] at h
          have e : (subgrid v (n - 2 - 1) (n - 2 - (n - 2 - j)) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
              subgrid v (n - 3) j (by omega) (by omega) := subgrid3_congr v _ _ _ _ (by omega) (by omega)
          rw [← e]; exact h
        · have hj_1 : j = 1 := by omega
          subst j
          have h := hbot.2 (n - 2 - i) (by omega) (by omega)
          rw [isDiag33_rot180] at h
          have e : (subgrid v (n - 2 - (n - 2 - i)) (n - 2 - (n - 3)) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
              subgrid v i 1 (by omega) (by omega) := subgrid3_congr v _ _ _ _ (by omega) (by omega)
          rw [← e]; exact h

-- ============================================================================
-- Section B2: Generic ringCountFast K g exactness (ALL K >= 3) + a_4, a_5
-- ============================================================================

private def insertMul (k : Nat × Nat × Nat × Nat) (m : Nat) :
    List ((Nat × Nat × Nat × Nat) × Nat) → List ((Nat × Nat × Nat × Nat) × Nat)
  | [] => [(k, m)]
  | (k', m') :: rest => if k == k' then (k', m' + m) :: rest else (k', m') :: insertMul k m rest

private def extendMul (acc : List ((Nat × Nat × Nat × Nat) × Nat))
    (cond : Nat → Nat → Nat → Bool) : List ((Nat × Nat × Nat × Nat) × Nat) :=
  acc.foldl (fun res ((s0, s1, pa, pb), m) =>
    fold4 res fun res2 x => if cond pa pb x then insertMul (s0, s1, pb, x) m res2 else res2) []

private def stripEnds (init : List (Nat × Nat))
    (step : Nat → Nat → Nat → Nat → Bool) (L : Nat) :
    List ((Nat × Nat × Nat × Nat) × Nat) :=
  let acc0 := init.map fun (a, b) => ((a, b, a, b), 1)
  (List.range L).foldl (fun acc d => extendMul acc (step d)) acc0

private def topEnds (K : Nat) (g : List (List Nat)) : List ((Nat × Nat × Nat × Nat) × Nat) :=
  stripEnds (v32Top (atG g 0 0) (atG g 0 1) (atG g 1 0) (atG g 1 1))
    (fun d ta tb x =>
      let j := d + 2
      v23B ta tb x (atG g 0 (j - 2)) (atG g 0 (j - 1)) (atG g 0 j) &&
      v32B tb x (atG g 0 (j - 1)) (atG g 0 j) (atG g 1 (j - 1)) (atG g 1 j))
    (K - 2)

private def botEnds (K : Nat) (g : List (List Nat)) : List ((Nat × Nat × Nat × Nat) × Nat) :=
  stripEnds (v32Bot (atG g (K - 2) 0) (atG g (K - 2) 1) (atG g (K - 1) 0) (atG g (K - 1) 1))
    (fun d ba bb x =>
      let j := d + 2
      v23B (atG g (K - 1) (j - 2)) (atG g (K - 1) (j - 1)) (atG g (K - 1) j) ba bb x &&
      v32B (atG g (K - 2) (j - 1)) (atG g (K - 2) j) (atG g (K - 1) (j - 1)) (atG g (K - 1) j) bb x)
    (K - 2)

private def leftEnds (K : Nat) (g : List (List Nat)) : List ((Nat × Nat × Nat × Nat) × Nat) :=
  stripEnds (v23Left (atG g 0 0) (atG g 0 1) (atG g 1 0) (atG g 1 1))
    (fun d la lb x =>
      let i := d + 2
      v32B la (atG g (i - 2) 0) lb (atG g (i - 1) 0) x (atG g i 0) &&
      v23B lb (atG g (i - 1) 0) (atG g (i - 1) 1) x (atG g i 0) (atG g i 1))
    (K - 2)

private def rightEnds (K : Nat) (g : List (List Nat)) : List ((Nat × Nat × Nat × Nat) × Nat) :=
  stripEnds (v23Right (atG g 0 (K - 2)) (atG g 0 (K - 1)) (atG g 1 (K - 2)) (atG g 1 (K - 1)))
    (fun d ra rb x =>
      let i := d + 2
      v32B (atG g (i - 2) (K - 1)) ra (atG g (i - 1) (K - 1)) rb (atG g i (K - 1)) x &&
      v23B (atG g (i - 1) (K - 2)) (atG g (i - 1) (K - 1)) rb (atG g i (K - 2)) (atG g i (K - 1)) x)
    (K - 2)

private def cnt4 (p : Nat → Bool) : Nat := sum4 fun x => if p x then 1 else 0

private def ringCountFast (K : Nat) (g : List (List Nat)) : Nat :=
  let ts := topEnds K g
  if ts.isEmpty then 0 else
  let bs := botEnds K g
  if bs.isEmpty then 0 else
  let ls := leftEnds K g
  if ls.isEmpty then 0 else
  let rs := rightEnds K g
  if rs.isEmpty then 0 else
  let r00 := atG g 0 0; let r01 := atG g 0 1; let r10 := atG g 1 0
  let r0k2 := atG g 0 (K - 2); let r0k1 := atG g 0 (K - 1); let r1k1 := atG g 1 (K - 1)
  let rk20 := atG g (K - 2) 0; let rk10 := atG g (K - 1) 0; let rk11 := atG g (K - 1) 1
  let rk2k1 := atG g (K - 2) (K - 1); let rk1k2 := atG g (K - 1) (K - 2); let rk1k1 := atG g (K - 1) (K - 1)
  ts.foldl (fun acc ((t0, t1, tk2, tk1), mt) =>
    let tlV := ls.map fun ((l0, l1, lk2, lk1), ml) =>
      ((lk2, lk1), ml * cnt4 fun x => v23B x t0 t1 l0 r00 r01 && v32B x t0 l0 r00 l1 r10)
    let trV := rs.map fun ((r0, r1, rk2, rk1), mr) =>
      ((rk2, rk1), mr * cnt4 fun x => v23B tk2 tk1 x r0k2 r0k1 r0 && v32B tk1 x r0k1 r0 r1k1 r1)
    bs.foldl (fun acc2 ((b0, b1, bk2, bk1), mb) =>
      let blS := tlV.foldl (fun s ((lk2, lk1), c) => if c == 0 then s else
        let c2 := cnt4 fun x => v23B lk1 rk10 rk11 x b0 b1 && v32B lk2 rk20 lk1 rk10 x b0
        s + c * c2) 0
      if blS == 0 then acc2 else
      let brS := trV.foldl (fun s ((rk2, rk1), c) => if c == 0 then s else
        let c2 := cnt4 fun x => v23B rk1k2 rk1k1 rk1 bk2 bk1 x && v32B rk2k1 rk2 rk1k1 rk1 bk1 x
        s + c * c2) 0
      acc2 + mt * mb * blS * brS
    ) acc
  ) 0

private def sumMul (xs : List ((Nat × Nat × Nat × Nat) × Nat))
    (h : Nat × Nat × Nat × Nat → Nat) : Nat :=
  xs.foldl (fun s p => s + p.2 * h p.1) 0

private theorem sumMul_cons (k : Nat × Nat × Nat × Nat) (m : Nat)
    (xs : List ((Nat × Nat × Nat × Nat) × Nat)) (h : Nat × Nat × Nat × Nat → Nat) :
    sumMul ((k, m) :: xs) h = m * h k + sumMul xs h := by
  unfold sumMul
  simp only [List.foldl_cons, zero_add]
  rw [foldl_add_const, foldl_add_const, zero_add]

private theorem sumMul_insertMul (k : Nat × Nat × Nat × Nat) (m : Nat)
    (xs : List ((Nat × Nat × Nat × Nat) × Nat)) (h : Nat × Nat × Nat × Nat → Nat) :
    sumMul (insertMul k m xs) h = sumMul xs h + m * h k := by
  induction xs with
  | nil => simp [insertMul, sumMul]
  | cons p rest ih =>
    rcases p with ⟨k', m'⟩
    unfold insertMul
    by_cases heq : k = k'
    · have hb : (k == k') = true := beq_iff_eq.mpr heq
      rw [hb, if_pos rfl, sumMul_cons, sumMul_cons, heq]
      ring
    · have hb : (k == k') = false := beq_false_of_ne heq
      rw [hb, if_neg Bool.false_ne_true, sumMul_cons, sumMul_cons, ih]
      ring

private theorem sumMul_extendMul (acc : List ((Nat × Nat × Nat × Nat) × Nat))
    (cond : Nat → Nat → Nat → Bool) (h : Nat × Nat × Nat × Nat → Nat) :
    sumMul (extendMul acc cond) h =
      sumMul acc (fun p => sum4 fun x => if cond p.2.2.1 p.2.2.2 x then h (p.1, p.2.1, p.2.2.2, x) else 0) := by
  have gen : ∀ (xs init : List ((Nat × Nat × Nat × Nat) × Nat)),
      sumMul (xs.foldl (fun res p =>
        fold4 res fun res2 x => if cond p.1.2.2.1 p.1.2.2.2 x then insertMul (p.1.1, p.1.2.1, p.1.2.2.2, x) p.2 res2 else res2) init) h =
      sumMul init h +
      sumMul xs (fun p => sum4 fun x => if cond p.2.2.1 p.2.2.2 x then h (p.1, p.2.1, p.2.2.2, x) else 0) := by
    intro xs
    induction xs with
    | nil => intro init; simp [sumMul]
    | cons p rest ih =>
      intro init
      rcases p with ⟨⟨s0, s1, pa, pb⟩, m⟩
      simp only [List.foldl_cons]
      rw [ih, sumMul_cons]
      have hstep : ∀ (r : List ((Nat × Nat × Nat × Nat) × Nat)) (x : Nat),
          sumMul (if cond pa pb x then insertMul (s0, s1, pb, x) m r else r) h =
          sumMul r h + m * (if cond pa pb x then h (s0, s1, pb, x) else 0) := by
        intro r x
        by_cases hc : cond pa pb x = true
        · simp only [hc, ↓reduceIte, sumMul_insertMul]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
      unfold fold4 sum4
      simp only [hstep]
      ring
  have h0 := gen acc []
  simp only [sumMul, List.foldl_nil, zero_add] at h0
  exact h0

private theorem stripEnds_sumMul (init : List (Nat × Nat))
    (initP : Nat → Nat → Bool)
    (hnd : init.Nodup)
    (hinit : ∀ a b, (a, b) ∈ init ↔ a < 4 ∧ b < 4 ∧ initP a b = true)
    (step : Nat → Nat → Nat → Nat → Bool) (L : Nat)
    (h : Nat × Nat × Nat × Nat → Nat) :
    sumMul (stripEnds init step L) h =
      ∑ f : Fin (L + 2) → Fin 4,
        if initP (f 0).val (f 1).val = true ∧
           (∀ d : Fin L, step d.val (f ⟨d.val, by omega⟩).val
             (f ⟨d.val + 1, by omega⟩).val (f ⟨d.val + 2, by omega⟩).val = true)
        then h ((f 0).val, (f 1).val, (f ⟨L, by omega⟩).val, (f ⟨L + 1, by omega⟩).val)
        else 0 := by
  induction L generalizing h with
  | zero =>
    unfold stripEnds
    simp only [List.range_zero, List.foldl_nil, sumMul, List.foldl_map, one_mul]
    rw [foldl_add_const, zero_add]
    rw [pair_list_sum_eq init initP hnd hinit (fun p => h (p.1, p.2, p.1, p.2))]
    let e : (Fin 4 × Fin 4) ≃ (Fin 2 → Fin 4) :=
      { toFun := fun (a, b) i => if i.val = 0 then a else b,
         invFun := fun f => (f 0, f 1),
         left_inv := fun (_, _) => rfl,
         right_inv := fun f => by funext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h0 : e (a, b) 0 = a := rfl
    have h1 : e (a, b) 1 = b := rfl
    simp only [h0, h1, IsEmpty.forall_iff, and_true]
    rfl
  | succ L ih =>
    unfold stripEnds
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change sumMul (extendMul (stripEnds init step L) (step L)) h = _
    rw [sumMul_extendMul, ih]
    let e : ((Fin (L + 2) → Fin 4) × Fin 4) ≃ (Fin (L + 3) → Fin 4) :=
      { toFun := fun (f, x) i => if hi : i.val < L + 2 then f ⟨i.val, hi⟩ else x,
         invFun := fun g => (fun i => g ⟨i.val, by omega⟩, g ⟨L + 2, by omega⟩),
         left_inv := fun (f, x) => by
           refine Prod.ext (funext fun i => ?_) ?_
           · dsimp only; rw [dif_pos i.isLt]
           · dsimp only; rw [dif_neg (by omega)],
         right_inv := fun g => by
           funext i
           dsimp only
           by_cases hi : i.val < L + 2
           · rw [dif_pos hi]
           · rw [dif_neg hi]
             have heq : (⟨L + 2, by omega⟩ : Fin (L + 3)) = i := Fin.ext (by simp; omega)
             rw [heq] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [sum4_eq_fin_sum]
    have he_lt : ∀ (x : Fin 4) (k : ℕ) (hk : k < L + 2),
        e (f, x) ⟨k, by omega⟩ = f ⟨k, hk⟩ := fun x k hk => by simp [e, hk]
    have he_last : ∀ (x : Fin 4), e (f, x) ⟨L + 2, by omega⟩ = x := fun x => by simp [e]
    by_cases hf : initP (f 0).val (f 1).val = true ∧
        ∀ d : Fin L, step d.val (f ⟨d.val, by omega⟩).val
          (f ⟨d.val + 1, by omega⟩).val (f ⟨d.val + 2, by omega⟩).val = true
    · rw [if_pos hf]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h0e : e (f, x) 0 = f 0 := he_lt x 0 (by omega)
      have h1e : e (f, x) 1 = f 1 := he_lt x 1 (by omega)
      have hle : e (f, x) ⟨L + 1, by omega⟩ = f ⟨L + 1, by omega⟩ := he_lt x (L + 1) (by omega)
      have hne : e (f, x) ⟨L + 2, by omega⟩ = x := he_last x
      have hall : (initP (e (f, x) 0).val (e (f, x) 1).val = true ∧
          ∀ d : Fin (L + 1), step d.val (e (f, x) ⟨d.val, by omega⟩).val
            (e (f, x) ⟨d.val + 1, by omega⟩).val (e (f, x) ⟨d.val + 2, by omega⟩).val = true) ↔
          step L (f ⟨L, by omega⟩).val (f ⟨L + 1, by omega⟩).val x.val = true := by
        constructor
        · intro h1
          have hl := h1.2 ⟨L, by omega⟩
          simpa only [he_lt x L (by omega), he_lt x (L + 1) (by omega), he_last x] using hl
        · intro hs
          refine ⟨by rw [h0e, h1e]; exact hf.1, fun d => ?_⟩
          by_cases hd : d.val < L
          · simpa only [he_lt x d.val (by omega), he_lt x (d.val + 1) (by omega),
              he_lt x (d.val + 2) (by omega)] using hf.2 ⟨d.val, hd⟩
          · have hdeq : d.val = L := by omega
            simpa only [hdeq, he_lt x L (by omega), he_lt x (L + 1) (by omega), he_last x] using hs
      by_cases hs : step L (f ⟨L, by omega⟩).val (f ⟨L + 1, by omega⟩).val x.val = true
      · rw [if_pos hs, if_pos (hall.mpr hs), h0e, h1e, hle, hne]
      · rw [if_neg hs, if_neg (fun h => hs (hall.mp h))]
    · rw [if_neg hf]
      symm
      refine Finset.sum_eq_zero fun x _ => if_neg fun h1 => hf ⟨?_, fun d => ?_⟩
      · have h0 := he_lt x 0 (by omega)
        have h1' := he_lt x 1 (by omega)
        have ha := h1.1
        rw [show (0 : Fin (L + 3)) = ⟨0, by omega⟩ from rfl, h0] at ha
        rw [show (1 : Fin (L + 3)) = ⟨1, by omega⟩ from rfl, h1'] at ha
        exact ha
      · have hd := h1.2 ⟨d.val, by omega⟩
        simpa only [he_lt x d.val (by omega), he_lt x (d.val + 1) (by omega),
          he_lt x (d.val + 2) (by omega)] using hd

private theorem foldl_tlV_eq (ls : List ((Nat × Nat × Nat × Nat) × Nat))
    (f1 : Nat → Nat → Nat) (f2 : Nat → Nat → Nat) :
    (ls.map fun ((l0, l1, lk2, lk1), ml) => ((lk2, lk1), ml * f1 l0 l1)).foldl
      (fun s ((lk2, lk1), c) => if c == 0 then s else s + c * f2 lk2 lk1) 0 =
    sumMul ls (fun (l0, l1, lk2, lk1) => f1 l0 l1 * f2 lk2 lk1) := by
  have gen : ∀ (xs : List ((Nat × Nat × Nat × Nat) × Nat)) (acc : Nat),
      (xs.map fun ((l0, l1, lk2, lk1), ml) => ((lk2, lk1), ml * f1 l0 l1)).foldl
        (fun s ((lk2, lk1), c) => if c == 0 then s else s + c * f2 lk2 lk1) acc =
      acc + sumMul xs (fun (l0, l1, lk2, lk1) => f1 l0 l1 * f2 lk2 lk1) := by
    intro xs
    induction xs with
    | nil => intro acc; simp [sumMul]
    | cons p rest ih =>
      intro acc
      rcases p with ⟨⟨l0, l1, lk2, lk1⟩, ml⟩
      simp only [List.map_cons, List.foldl_cons, sumMul_cons]
      by_cases hz : ml * f1 l0 l1 = 0
      · have hb : (ml * f1 l0 l1 == 0) = true := beq_iff_eq.mpr hz
        rw [hb, if_pos rfl, ih]
        have hz2 : ml * (f1 l0 l1 * f2 lk2 lk1) = 0 := by rw [← mul_assoc, hz, zero_mul]
        rw [hz2, zero_add]
      · have hb : (ml * f1 l0 l1 == 0) = false := beq_false_of_ne hz
        rw [hb, if_neg Bool.false_ne_true, ih]
        ring
  simpa only [zero_add] using gen ls 0

private theorem foldl_ring_inner (bs : List ((Nat × Nat × Nat × Nat) × Nat))
    (mt : Nat) (fL fR : Nat → Nat → Nat → Nat → Nat) (acc : Nat) :
    bs.foldl (fun acc2 ((b0, b1, bk2, bk1), mb) =>
      let blS := fL b0 b1 bk2 bk1
      if blS == 0 then acc2 else acc2 + mt * mb * blS * fR b0 b1 bk2 bk1) acc =
    acc + mt * sumMul bs (fun (b0, b1, bk2, bk1) => fL b0 b1 bk2 bk1 * fR b0 b1 bk2 bk1) := by
  induction bs generalizing acc with
  | nil => simp [sumMul]
  | cons p rest ih =>
    rcases p with ⟨⟨b0, b1, bk2, bk1⟩, mb⟩
    simp only [List.foldl_cons, sumMul_cons]
    by_cases hz : fL b0 b1 bk2 bk1 = 0
    · have hb : (fL b0 b1 bk2 bk1 == 0) = true := beq_iff_eq.mpr hz
      rw [hb, if_pos rfl, ih, hz]
      ring
    · have hb : (fL b0 b1 bk2 bk1 == 0) = false := beq_false_of_ne hz
      rw [hb, if_neg Bool.false_ne_true, ih]
      ring

private theorem sumMul_zero (xs : List ((Nat × Nat × Nat × Nat) × Nat)) :
    sumMul xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, m⟩
    rw [sumMul_cons, mul_zero, zero_add, ih]

private theorem ringCountFast_eq_sumMul (K : Nat) (g : List (List Nat)) :
    let r00 := atG g 0 0; let r01 := atG g 0 1; let r10 := atG g 1 0
    let r0k2 := atG g 0 (K - 2); let r0k1 := atG g 0 (K - 1); let r1k1 := atG g 1 (K - 1)
    let rk20 := atG g (K - 2) 0; let rk10 := atG g (K - 1) 0; let rk11 := atG g (K - 1) 1
    let rk2k1 := atG g (K - 2) (K - 1); let rk1k2 := atG g (K - 1) (K - 2); let rk1k1 := atG g (K - 1) (K - 1)
    ringCountFast K g =
      sumMul (topEnds K g) fun (t0, t1, tk2, tk1) =>
      sumMul (botEnds K g) fun (b0, b1, bk2, bk1) =>
        (sumMul (leftEnds K g) fun (l0, l1, lk2, lk1) =>
          (cnt4 fun x => v23B x t0 t1 l0 r00 r01 && v32B x t0 l0 r00 l1 r10) *
          (cnt4 fun x => v23B lk1 rk10 rk11 x b0 b1 && v32B lk2 rk20 lk1 rk10 x b0)) *
        (sumMul (rightEnds K g) fun (r0, r1, rk2, rk1) =>
          (cnt4 fun x => v23B tk2 tk1 x r0k2 r0k1 r0 && v32B tk1 x r0k1 r0 r1k1 r1) *
          (cnt4 fun x => v23B rk1k2 rk1k1 rk1 bk2 bk1 x && v32B rk2k1 rk2 rk1k1 rk1 bk1 x)) := by
  dsimp only
  unfold ringCountFast
  cases hts : topEnds K g with
  | nil => simp [sumMul]
  | cons th tt =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    cases hbs : botEnds K g with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, sumMul, List.foldl_nil]
      exact (sumMul_zero _).symm
    | cons bh bt =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases hls : leftEnds K g with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]
        have h0 : ∀ t0 t1 tk2 tk1, sumMul (bh :: bt) (fun (b0, b1, bk2, bk1) =>
            sumMul [] (fun (l0, l1, lk2, lk1) =>
              (cnt4 fun x => v23B x t0 t1 l0 (atG g 0 0) (atG g 0 1) && v32B x t0 l0 (atG g 0 0) l1 (atG g 1 0)) *
              (cnt4 fun x => v23B lk1 (atG g (K - 1) 0) (atG g (K - 1) 1) x b0 b1 && v32B lk2 (atG g (K - 2) 0) lk1 (atG g (K - 1) 0) x b0)) *
            sumMul (rightEnds K g) (fun (r0, r1, rk2, rk1) =>
              (cnt4 fun x => v23B tk2 tk1 x (atG g 0 (K - 2)) (atG g 0 (K - 1)) r0 && v32B tk1 x (atG g 0 (K - 1)) r0 (atG g 1 (K - 1)) r1) *
              (cnt4 fun x => v23B (atG g (K - 1) (K - 2)) (atG g (K - 1) (K - 1)) rk1 bk2 bk1 x && v32B (atG g (K - 2) (K - 1)) rk2 (atG g (K - 1) (K - 1)) rk1 bk1 x))) = 0 := by
          intro _ _ _ _
          simp only [sumMul, List.foldl_nil, zero_mul]
          exact sumMul_zero _
        symm
        calc sumMul (th :: tt) _ = sumMul (th :: tt) (fun _ => 0) := by
              congr 1; funext ⟨t0, t1, tk2, tk1⟩; exact h0 t0 t1 tk2 tk1
          _ = 0 := sumMul_zero _
      | cons lh lt =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        cases hrs : rightEnds K g with
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte]
          have h0 : ∀ t0 t1 tk2 tk1, sumMul (bh :: bt) (fun (b0, b1, bk2, bk1) =>
              sumMul (lh :: lt) (fun (l0, l1, lk2, lk1) =>
                (cnt4 fun x => v23B x t0 t1 l0 (atG g 0 0) (atG g 0 1) && v32B x t0 l0 (atG g 0 0) l1 (atG g 1 0)) *
                (cnt4 fun x => v23B lk1 (atG g (K - 1) 0) (atG g (K - 1) 1) x b0 b1 && v32B lk2 (atG g (K - 2) 0) lk1 (atG g (K - 1) 0) x b0)) *
              sumMul [] (fun (r0, r1, rk2, rk1) =>
                (cnt4 fun x => v23B tk2 tk1 x (atG g 0 (K - 2)) (atG g 0 (K - 1)) r0 && v32B tk1 x (atG g 0 (K - 1)) r0 (atG g 1 (K - 1)) r1) *
                (cnt4 fun x => v23B (atG g (K - 1) (K - 2)) (atG g (K - 1) (K - 1)) rk1 bk2 bk1 x && v32B (atG g (K - 2) (K - 1)) rk2 (atG g (K - 1) (K - 1)) rk1 bk1 x))) = 0 := by
            intro _ _ _ _
            simp only [sumMul, List.foldl_nil, mul_zero]
            exact sumMul_zero _
          symm
          calc sumMul (th :: tt) _ = sumMul (th :: tt) (fun _ => 0) := by
                congr 1; funext ⟨t0, t1, tk2, tk1⟩; exact h0 t0 t1 tk2 tk1
            _ = 0 := sumMul_zero _
        | cons rh rt =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          let ts := th :: tt
          let bs := bh :: bt
          let ls := lh :: lt
          let rs := rh :: rt
          have hstep : ∀ (xs : List ((Nat × Nat × Nat × Nat) × Nat)) (acc : Nat),
              xs.foldl (fun acc1 ((t0, t1, tk2, tk1), mt) =>
                let tlV := ls.map fun ((l0, l1, lk2, lk1), ml) =>
                  ((lk2, lk1), ml * cnt4 fun x => v23B x t0 t1 l0 (atG g 0 0) (atG g 0 1) && v32B x t0 l0 (atG g 0 0) l1 (atG g 1 0))
                let trV := rs.map fun ((r0, r1, rk2, rk1), mr) =>
                  ((rk2, rk1), mr * cnt4 fun x => v23B tk2 tk1 x (atG g 0 (K - 2)) (atG g 0 (K - 1)) r0 && v32B tk1 x (atG g 0 (K - 1)) r0 (atG g 1 (K - 1)) r1)
                bs.foldl (fun acc2 ((b0, b1, bk2, bk1), mb) =>
                  let blS := tlV.foldl (fun s ((lk2, lk1), c) => if c == 0 then s else
                    let c2 := cnt4 fun x => v23B lk1 (atG g (K - 1) 0) (atG g (K - 1) 1) x b0 b1 && v32B lk2 (atG g (K - 2) 0) lk1 (atG g (K - 1) 0) x b0
                    s + c * c2) 0
                  if blS == 0 then acc2 else
                  let brS := trV.foldl (fun s ((rk2, rk1), c) => if c == 0 then s else
                    let c2 := cnt4 fun x => v23B (atG g (K - 1) (K - 2)) (atG g (K - 1) (K - 1)) rk1 bk2 bk1 x && v32B (atG g (K - 2) (K - 1)) rk2 (atG g (K - 1) (K - 1)) rk1 bk1 x
                    s + c * c2) 0
                  acc2 + mt * mb * blS * brS) acc1) acc =
              acc + sumMul xs (fun (t0, t1, tk2, tk1) =>
                sumMul bs fun (b0, b1, bk2, bk1) =>
                  (sumMul ls fun (l0, l1, lk2, lk1) =>
                    (cnt4 fun x => v23B x t0 t1 l0 (atG g 0 0) (atG g 0 1) && v32B x t0 l0 (atG g 0 0) l1 (atG g 1 0)) *
                    (cnt4 fun x => v23B lk1 (atG g (K - 1) 0) (atG g (K - 1) 1) x b0 b1 && v32B lk2 (atG g (K - 2) 0) lk1 (atG g (K - 1) 0) x b0)) *
                  (sumMul rs fun (r0, r1, rk2, rk1) =>
                    (cnt4 fun x => v23B tk2 tk1 x (atG g 0 (K - 2)) (atG g 0 (K - 1)) r0 && v32B tk1 x (atG g 0 (K - 1)) r0 (atG g 1 (K - 1)) r1) *
                    (cnt4 fun x => v23B (atG g (K - 1) (K - 2)) (atG g (K - 1) (K - 1)) rk1 bk2 bk1 x && v32B (atG g (K - 2) (K - 1)) rk2 (atG g (K - 1) (K - 1)) rk1 bk1 x))) := by
            intro xs
            induction xs with
            | nil => intro acc; simp [sumMul]
            | cons p rest ih =>
              intro acc
              rcases p with ⟨⟨t0, t1, tk2, tk1⟩, mt⟩
              simp only [List.foldl_cons, sumMul_cons]
              rw [ih]
              have h1 : ∀ (b0 b1 : Nat),
                  (ls.map fun ((l0, l1, lk2, lk1), ml) => ((lk2, lk1), ml * cnt4 fun x => v23B x t0 t1 l0 (atG g 0 0) (atG g 0 1) && v32B x t0 l0 (atG g 0 0) l1 (atG g 1 0))).foldl
                    (fun s ((lk2, lk1), c) => if c == 0 then s else s + c * cnt4 fun x => v23B lk1 (atG g (K - 1) 0) (atG g (K - 1) 1) x b0 b1 && v32B lk2 (atG g (K - 2) 0) lk1 (atG g (K - 1) 0) x b0) 0 =
                  sumMul ls (fun (l0, l1, lk2, lk1) =>
                    (cnt4 fun x => v23B x t0 t1 l0 (atG g 0 0) (atG g 0 1) && v32B x t0 l0 (atG g 0 0) l1 (atG g 1 0)) *
                    (cnt4 fun x => v23B lk1 (atG g (K - 1) 0) (atG g (K - 1) 1) x b0 b1 && v32B lk2 (atG g (K - 2) 0) lk1 (atG g (K - 1) 0) x b0)) :=
                fun b0 b1 => foldl_tlV_eq ls
                  (fun l0 l1 => cnt4 fun x => v23B x t0 t1 l0 (atG g 0 0) (atG g 0 1) && v32B x t0 l0 (atG g 0 0) l1 (atG g 1 0))
                  (fun lk2 lk1 => cnt4 fun x => v23B lk1 (atG g (K - 1) 0) (atG g (K - 1) 1) x b0 b1 && v32B lk2 (atG g (K - 2) 0) lk1 (atG g (K - 1) 0) x b0)
              have h2 : ∀ (bk2 bk1 : Nat),
                  (rs.map fun ((r0, r1, rk2, rk1), mr) => ((rk2, rk1), mr * cnt4 fun x => v23B tk2 tk1 x (atG g 0 (K - 2)) (atG g 0 (K - 1)) r0 && v32B tk1 x (atG g 0 (K - 1)) r0 (atG g 1 (K - 1)) r1)).foldl
                    (fun s ((rk2, rk1), c) => if c == 0 then s else s + c * cnt4 fun x => v23B (atG g (K - 1) (K - 2)) (atG g (K - 1) (K - 1)) rk1 bk2 bk1 x && v32B (atG g (K - 2) (K - 1)) rk2 (atG g (K - 1) (K - 1)) rk1 bk1 x) 0 =
                  sumMul rs (fun (r0, r1, rk2, rk1) =>
                    (cnt4 fun x => v23B tk2 tk1 x (atG g 0 (K - 2)) (atG g 0 (K - 1)) r0 && v32B tk1 x (atG g 0 (K - 1)) r0 (atG g 1 (K - 1)) r1) *
                    (cnt4 fun x => v23B (atG g (K - 1) (K - 2)) (atG g (K - 1) (K - 1)) rk1 bk2 bk1 x && v32B (atG g (K - 2) (K - 1)) rk2 (atG g (K - 1) (K - 1)) rk1 bk1 x)) :=
                fun bk2 bk1 => foldl_tlV_eq rs
                  (fun r0 r1 => cnt4 fun x => v23B tk2 tk1 x (atG g 0 (K - 2)) (atG g 0 (K - 1)) r0 && v32B tk1 x (atG g 0 (K - 1)) r0 (atG g 1 (K - 1)) r1)
                  (fun rk2 rk1 => cnt4 fun x => v23B (atG g (K - 1) (K - 2)) (atG g (K - 1) (K - 1)) rk1 bk2 bk1 x && v32B (atG g (K - 2) (K - 1)) rk2 (atG g (K - 1) (K - 1)) rk1 bk1 x)
              have hi := foldl_ring_inner bs mt
                (fun (b0 b1 _ _ : Nat) => sumMul ls fun (l0, l1, lk2, lk1) =>
                  (cnt4 fun x => v23B x t0 t1 l0 (atG g 0 0) (atG g 0 1) && v32B x t0 l0 (atG g 0 0) l1 (atG g 1 0)) *
                  (cnt4 fun x => v23B lk1 (atG g (K - 1) 0) (atG g (K - 1) 1) x b0 b1 && v32B lk2 (atG g (K - 2) 0) lk1 (atG g (K - 1) 0) x b0))
                (fun (_ _ bk2 bk1 : Nat) => sumMul rs fun (r0, r1, rk2, rk1) =>
                  (cnt4 fun x => v23B tk2 tk1 x (atG g 0 (K - 2)) (atG g 0 (K - 1)) r0 && v32B tk1 x (atG g 0 (K - 1)) r0 (atG g 1 (K - 1)) r1) *
                  (cnt4 fun x => v23B (atG g (K - 1) (K - 2)) (atG g (K - 1) (K - 1)) rk1 bk2 bk1 x && v32B (atG g (K - 2) (K - 1)) rk2 (atG g (K - 1) (K - 1)) rk1 bk1 x)) acc
              dsimp only at hi ⊢
              simp only [h1, h2]
              rw [hi]
              ring
          simpa only [zero_add] using hstep ts 0

private def mkRing {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin 4)
    (top bot left right : Fin (m + 1) → Fin 4) (cTL cTR cBL cBR : Fin 4) :
    Fin (m + 3) → Fin (m + 3) → Fin 4 :=
  fun i j =>
    if hi0 : i.val = 0 then
      if hj0 : j.val = 0 then cTL
      else if hjm : j.val = m + 2 then cTR
      else top ⟨j.val - 1, by omega⟩
    else if him : i.val = m + 2 then
      if hj0 : j.val = 0 then cBL
      else if hjm : j.val = m + 2 then cBR
      else bot ⟨j.val - 1, by omega⟩
    else if hj0 : j.val = 0 then left ⟨i.val - 1, by omega⟩
    else if hjm : j.val = m + 2 then right ⟨i.val - 1, by omega⟩
    else c ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩

private theorem mkRing_00 {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin 4)
    (top bot left right : Fin (m + 1) → Fin 4) (cTL cTR cBL cBR : Fin 4) :
    mkRing c top bot left right cTL cTR cBL cBR ⟨0, by omega⟩ ⟨0, by omega⟩ = cTL := by
  simp [mkRing]

private theorem mkRing_0m {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin 4)
    (top bot left right : Fin (m + 1) → Fin 4) (cTL cTR cBL cBR : Fin 4) :
    mkRing c top bot left right cTL cTR cBL cBR ⟨0, by omega⟩ ⟨m + 2, by omega⟩ = cTR := by
  simp [mkRing]

private theorem mkRing_m0 {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin 4)
    (top bot left right : Fin (m + 1) → Fin 4) (cTL cTR cBL cBR : Fin 4) :
    mkRing c top bot left right cTL cTR cBL cBR ⟨m + 2, by omega⟩ ⟨0, by omega⟩ = cBL := by
  simp [mkRing]

private theorem mkRing_mm {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin 4)
    (top bot left right : Fin (m + 1) → Fin 4) (cTL cTR cBL cBR : Fin 4) :
    mkRing c top bot left right cTL cTR cBL cBR ⟨m + 2, by omega⟩ ⟨m + 2, by omega⟩ = cBR := by
  simp [mkRing]

private theorem mkRing_top {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin 4)
    (top bot left right : Fin (m + 1) → Fin 4) (cTL cTR cBL cBR : Fin 4)
    (j : ℕ) (hj : j < m + 1) :
    mkRing c top bot left right cTL cTR cBL cBR ⟨0, by omega⟩ ⟨j + 1, by omega⟩ = top ⟨j, hj⟩ := by
  unfold mkRing
  have h2 : j ≠ m + 1 := by omega
  simp [h2]

private theorem mkRing_bot {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin 4)
    (top bot left right : Fin (m + 1) → Fin 4) (cTL cTR cBL cBR : Fin 4)
    (j : ℕ) (hj : j < m + 1) :
    mkRing c top bot left right cTL cTR cBL cBR ⟨m + 2, by omega⟩ ⟨j + 1, by omega⟩ = bot ⟨j, hj⟩ := by
  unfold mkRing
  have h2 : j ≠ m + 1 := by omega
  simp [h2]

private theorem mkRing_left {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin 4)
    (top bot left right : Fin (m + 1) → Fin 4) (cTL cTR cBL cBR : Fin 4)
    (i : ℕ) (hi : i < m + 1) :
    mkRing c top bot left right cTL cTR cBL cBR ⟨i + 1, by omega⟩ ⟨0, by omega⟩ = left ⟨i, hi⟩ := by
  unfold mkRing
  have h2 : i ≠ m + 1 := by omega
  simp [h2]

private theorem mkRing_right {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin 4)
    (top bot left right : Fin (m + 1) → Fin 4) (cTL cTR cBL cBR : Fin 4)
    (i : ℕ) (hi : i < m + 1) :
    mkRing c top bot left right cTL cTR cBL cBR ⟨i + 1, by omega⟩ ⟨m + 2, by omega⟩ = right ⟨i, hi⟩ := by
  unfold mkRing
  have h2 : i ≠ m + 1 := by omega
  simp [h2]

private theorem mkRing_mid {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin 4)
    (top bot left right : Fin (m + 1) → Fin 4) (cTL cTR cBL cBR : Fin 4)
    (i j : ℕ) (hi : i < m + 1) (hj : j < m + 1) :
    mkRing c top bot left right cTL cTR cBL cBR ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩ = c ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold mkRing
  have hi2 : i ≠ m + 1 := by omega
  have hj2 : j ≠ m + 1 := by omega
  simp [hi2, hj2]

private def mkRingEquiv {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin 4) :
    ((Fin (m + 1) → Fin 4) × (Fin (m + 1) → Fin 4) × (Fin (m + 1) → Fin 4) × (Fin (m + 1) → Fin 4) ×
     Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃
    {v : Fin (m + 3) → Fin (m + 3) → Fin 4 // subgrid v 1 1 (by omega) (by omega) = c} where
  toFun p := ⟨mkRing c p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2, by
    funext i j
    have hi : 1 + i.val = i.val + 1 := by omega
    have hj : 1 + j.val = j.val + 1 := by omega
    simp only [subgrid, hi, hj]
    exact mkRing_mid c _ _ _ _ _ _ _ _ i.val j.val i.isLt j.isLt⟩
  invFun v :=
    (fun j => v.1 ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩,
     fun j => v.1 ⟨m + 2, by omega⟩ ⟨j.val + 1, by omega⟩,
     fun i => v.1 ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩,
     fun i => v.1 ⟨i.val + 1, by omega⟩ ⟨m + 2, by omega⟩,
     v.1 ⟨0, by omega⟩ ⟨0, by omega⟩,
     v.1 ⟨0, by omega⟩ ⟨m + 2, by omega⟩,
     v.1 ⟨m + 2, by omega⟩ ⟨0, by omega⟩,
     v.1 ⟨m + 2, by omega⟩ ⟨m + 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨top, bot, left, right, cTL, cTR, cBL, cBR⟩
    dsimp only
    refine Prod.ext (funext fun j => mkRing_top c top bot left right cTL cTR cBL cBR j.val j.isLt) ?_
    refine Prod.ext (funext fun j => mkRing_bot c top bot left right cTL cTR cBL cBR j.val j.isLt) ?_
    refine Prod.ext (funext fun i => mkRing_left c top bot left right cTL cTR cBL cBR i.val i.isLt) ?_
    refine Prod.ext (funext fun i => mkRing_right c top bot left right cTL cTR cBL cBR i.val i.isLt) ?_
    refine Prod.ext (mkRing_00 c top bot left right cTL cTR cBL cBR) ?_
    refine Prod.ext (mkRing_0m c top bot left right cTL cTR cBL cBR) ?_
    refine Prod.ext (mkRing_m0 c top bot left right cTL cTR cBL cBR) (mkRing_mm c top bot left right cTL cTR cBL cBR)
  right_inv v := by
    apply Subtype.ext
    funext i j
    dsimp only
    unfold mkRing
    by_cases hi0 : i.val = 0
    · rw [dif_pos hi0]
      by_cases hj0 : j.val = 0
      · rw [dif_pos hj0]; exact congr_arg₂ v.1 (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
      · rw [dif_neg hj0]
        by_cases hjm : j.val = m + 2
        · rw [dif_pos hjm]; exact congr_arg₂ v.1 (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
        · rw [dif_neg hjm]; exact congr_arg₂ v.1 (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
    · rw [dif_neg hi0]
      by_cases him : i.val = m + 2
      · rw [dif_pos him]
        by_cases hj0 : j.val = 0
        · rw [dif_pos hj0]; exact congr_arg₂ v.1 (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
        · rw [dif_neg hj0]
          by_cases hjm : j.val = m + 2
          · rw [dif_pos hjm]; exact congr_arg₂ v.1 (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
          · rw [dif_neg hjm]; exact congr_arg₂ v.1 (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
      · rw [dif_neg him]
        by_cases hj0 : j.val = 0
        · rw [dif_pos hj0]; exact congr_arg₂ v.1 (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
        · rw [dif_neg hj0]
          by_cases hjm : j.val = m + 2
          · rw [dif_pos hjm]; exact congr_arg₂ v.1 (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
          · rw [dif_neg hjm]
            have hsub := congr_fun (congr_fun v.2 ⟨i.val - 1, by omega⟩) ⟨j.val - 1, by omega⟩
            rw [← hsub]
            simp only [subgrid]
            exact congr_arg₂ v.1 (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))

private theorem good_mkRing_iff {m : ℕ} (hm : 2 ≤ m)
    (c : Fin (m + 1) → Fin (m + 1) → Fin 4) (hc : Good c)
    (top bot left right : Fin (m + 1) → Fin 4) (cTL cTR cBL cBR : Fin 4) :
    Good (mkRing c top bot left right cTL cTR cBL cBR) ↔
      (v32B (top ⟨0, by omega⟩).val (top ⟨1, by omega⟩).val
            (c ⟨0, by omega⟩ ⟨0, by omega⟩).val (c ⟨0, by omega⟩ ⟨1, by omega⟩).val
            (c ⟨1, by omega⟩ ⟨0, by omega⟩).val (c ⟨1, by omega⟩ ⟨1, by omega⟩).val = true ∧
       ∀ d : Fin (m - 1),
         (v23B (top ⟨d.val, by omega⟩).val (top ⟨d.val + 1, by omega⟩).val (top ⟨d.val + 2, by omega⟩).val
               (c ⟨0, by omega⟩ ⟨d.val, by omega⟩).val (c ⟨0, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨0, by omega⟩ ⟨d.val + 2, by omega⟩).val &&
          v32B (top ⟨d.val + 1, by omega⟩).val (top ⟨d.val + 2, by omega⟩).val
               (c ⟨0, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨0, by omega⟩ ⟨d.val + 2, by omega⟩).val
               (c ⟨1, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨1, by omega⟩ ⟨d.val + 2, by omega⟩).val) = true) ∧
      (v32B (c ⟨m - 1, by omega⟩ ⟨0, by omega⟩).val (c ⟨m - 1, by omega⟩ ⟨1, by omega⟩).val
            (c ⟨m, by omega⟩ ⟨0, by omega⟩).val (c ⟨m, by omega⟩ ⟨1, by omega⟩).val
            (bot ⟨0, by omega⟩).val (bot ⟨1, by omega⟩).val = true ∧
       ∀ d : Fin (m - 1),
         (v23B (c ⟨m, by omega⟩ ⟨d.val, by omega⟩).val (c ⟨m, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨m, by omega⟩ ⟨d.val + 2, by omega⟩).val
               (bot ⟨d.val, by omega⟩).val (bot ⟨d.val + 1, by omega⟩).val (bot ⟨d.val + 2, by omega⟩).val &&
          v32B (c ⟨m - 1, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨m - 1, by omega⟩ ⟨d.val + 2, by omega⟩).val
               (c ⟨m, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨m, by omega⟩ ⟨d.val + 2, by omega⟩).val
               (bot ⟨d.val + 1, by omega⟩).val (bot ⟨d.val + 2, by omega⟩).val) = true) ∧
      (v23B (left ⟨0, by omega⟩).val (c ⟨0, by omega⟩ ⟨0, by omega⟩).val (c ⟨0, by omega⟩ ⟨1, by omega⟩).val
            (left ⟨1, by omega⟩).val (c ⟨1, by omega⟩ ⟨0, by omega⟩).val (c ⟨1, by omega⟩ ⟨1, by omega⟩).val = true ∧
       ∀ d : Fin (m - 1),
         (v32B (left ⟨d.val, by omega⟩).val (c ⟨d.val, by omega⟩ ⟨0, by omega⟩).val
               (left ⟨d.val + 1, by omega⟩).val (c ⟨d.val + 1, by omega⟩ ⟨0, by omega⟩).val
               (left ⟨d.val + 2, by omega⟩).val (c ⟨d.val + 2, by omega⟩ ⟨0, by omega⟩).val &&
          v23B (left ⟨d.val + 1, by omega⟩).val (c ⟨d.val + 1, by omega⟩ ⟨0, by omega⟩).val (c ⟨d.val + 1, by omega⟩ ⟨1, by omega⟩).val
               (left ⟨d.val + 2, by omega⟩).val (c ⟨d.val + 2, by omega⟩ ⟨0, by omega⟩).val (c ⟨d.val + 2, by omega⟩ ⟨1, by omega⟩).val) = true) ∧
      (v23B (c ⟨0, by omega⟩ ⟨m - 1, by omega⟩).val (c ⟨0, by omega⟩ ⟨m, by omega⟩).val (right ⟨0, by omega⟩).val
            (c ⟨1, by omega⟩ ⟨m - 1, by omega⟩).val (c ⟨1, by omega⟩ ⟨m, by omega⟩).val (right ⟨1, by omega⟩).val = true ∧
       ∀ d : Fin (m - 1),
         (v32B (c ⟨d.val, by omega⟩ ⟨m, by omega⟩).val (right ⟨d.val, by omega⟩).val
               (c ⟨d.val + 1, by omega⟩ ⟨m, by omega⟩).val (right ⟨d.val + 1, by omega⟩).val
               (c ⟨d.val + 2, by omega⟩ ⟨m, by omega⟩).val (right ⟨d.val + 2, by omega⟩).val &&
          v23B (c ⟨d.val + 1, by omega⟩ ⟨m - 1, by omega⟩).val (c ⟨d.val + 1, by omega⟩ ⟨m, by omega⟩).val (right ⟨d.val + 1, by omega⟩).val
               (c ⟨d.val + 2, by omega⟩ ⟨m - 1, by omega⟩).val (c ⟨d.val + 2, by omega⟩ ⟨m, by omega⟩).val (right ⟨d.val + 2, by omega⟩).val) = true) ∧
      (v23B cTL.val (top ⟨0, by omega⟩).val (top ⟨1, by omega⟩).val
            (left ⟨0, by omega⟩).val (c ⟨0, by omega⟩ ⟨0, by omega⟩).val (c ⟨0, by omega⟩ ⟨1, by omega⟩).val &&
       v32B cTL.val (top ⟨0, by omega⟩).val (left ⟨0, by omega⟩).val (c ⟨0, by omega⟩ ⟨0, by omega⟩).val
            (left ⟨1, by omega⟩).val (c ⟨1, by omega⟩ ⟨0, by omega⟩).val) = true ∧
      (v23B (left ⟨m, by omega⟩).val (c ⟨m, by omega⟩ ⟨0, by omega⟩).val (c ⟨m, by omega⟩ ⟨1, by omega⟩).val
            cBL.val (bot ⟨0, by omega⟩).val (bot ⟨1, by omega⟩).val &&
       v32B (left ⟨m - 1, by omega⟩).val (c ⟨m - 1, by omega⟩ ⟨0, by omega⟩).val
            (left ⟨m, by omega⟩).val (c ⟨m, by omega⟩ ⟨0, by omega⟩).val
            cBL.val (bot ⟨0, by omega⟩).val) = true ∧
      (v23B (top ⟨m - 1, by omega⟩).val (top ⟨m, by omega⟩).val cTR.val
            (c ⟨0, by omega⟩ ⟨m - 1, by omega⟩).val (c ⟨0, by omega⟩ ⟨m, by omega⟩).val (right ⟨0, by omega⟩).val &&
       v32B (top ⟨m, by omega⟩).val cTR.val (c ⟨0, by omega⟩ ⟨m, by omega⟩).val (right ⟨0, by omega⟩).val
            (c ⟨1, by omega⟩ ⟨m, by omega⟩).val (right ⟨1, by omega⟩).val) = true ∧
      (v23B (c ⟨m, by omega⟩ ⟨m - 1, by omega⟩).val (c ⟨m, by omega⟩ ⟨m, by omega⟩).val (right ⟨m, by omega⟩).val
            (bot ⟨m - 1, by omega⟩).val (bot ⟨m, by omega⟩).val cBR.val &&
       v32B (c ⟨m - 1, by omega⟩ ⟨m, by omega⟩).val (right ⟨m - 1, by omega⟩).val
            (c ⟨m, by omega⟩ ⟨m, by omega⟩).val (right ⟨m, by omega⟩).val
            (bot ⟨m, by omega⟩).val cBR.val) = true := by
  let v := mkRing c top bot left right cTL cTR cBL cBR
  have v00 : v ⟨0, by omega⟩ ⟨0, by omega⟩ = cTL := mkRing_00 c top bot left right cTL cTR cBL cBR
  have v0m : v ⟨0, by omega⟩ ⟨m + 2, by omega⟩ = cTR := mkRing_0m c top bot left right cTL cTR cBL cBR
  have vm0 : v ⟨m + 2, by omega⟩ ⟨0, by omega⟩ = cBL := mkRing_m0 c top bot left right cTL cTR cBL cBR
  have vmm : v ⟨m + 2, by omega⟩ ⟨m + 2, by omega⟩ = cBR := mkRing_mm c top bot left right cTL cTR cBL cBR
  have vtop : ∀ j (hj : j < m + 1), v ⟨0, by omega⟩ ⟨j + 1, by omega⟩ = top ⟨j, hj⟩ :=
    mkRing_top c top bot left right cTL cTR cBL cBR
  have vbot : ∀ j (hj : j < m + 1), v ⟨m + 2, by omega⟩ ⟨j + 1, by omega⟩ = bot ⟨j, hj⟩ :=
    mkRing_bot c top bot left right cTL cTR cBL cBR
  have vleft : ∀ i (hi : i < m + 1), v ⟨i + 1, by omega⟩ ⟨0, by omega⟩ = left ⟨i, hi⟩ :=
    mkRing_left c top bot left right cTL cTR cBL cBR
  have vright : ∀ i (hi : i < m + 1), v ⟨i + 1, by omega⟩ ⟨m + 2, by omega⟩ = right ⟨i, hi⟩ :=
    mkRing_right c top bot left right cTL cTR cBL cBR
  have vmid : ∀ i j (hi : i < m + 1) (hj : j < m + 1), v ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩ = c ⟨i, hi⟩ ⟨j, hj⟩ :=
    mkRing_mid c top bot left right cTL cTR cBL cBR
  have f_eq : ∀ (a b : ℕ) (ha : a < m + 3) (hb : b < m + 3), a = b → (⟨a, ha⟩ : Fin (m + 3)) = ⟨b, hb⟩ :=
    fun _ _ _ _ h => by ext; exact h
  change Good v ↔ _
  rw [good_iff]
  rw [good_iff] at hc
  constructor
  · rintro ⟨h23, h32⟩
    refine ⟨⟨?_, fun d => ?_⟩, ⟨?_, fun d => ?_⟩, ⟨?_, fun d => ?_⟩, ⟨?_, fun d => ?_⟩, ?_, ?_, ?_, ?_⟩
    · have h := h32 0 1 (by omega) (by omega)
      simpa only [vtop 0 (by omega), vtop 1 (by omega), vmid 0 0 (by omega) (by omega),
        vmid 0 1 (by omega) (by omega), vmid 1 0 (by omega) (by omega), vmid 1 1 (by omega) (by omega)] using h
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have h := h23 0 (d.val + 1) (by omega) (by omega)
        simpa only [vtop d.val (by omega), vtop (d.val + 1) (by omega), vtop (d.val + 2) (by omega),
          vmid 0 d.val (by omega) (by omega), vmid 0 (d.val + 1) (by omega) (by omega), vmid 0 (d.val + 2) (by omega) (by omega)] using h
      · have h := h32 0 (d.val + 2) (by omega) (by omega)
        simpa only [vtop (d.val + 1) (by omega), vtop (d.val + 2) (by omega),
          vmid 0 (d.val + 1) (by omega) (by omega), vmid 0 (d.val + 2) (by omega) (by omega),
          vmid 1 (d.val + 1) (by omega) (by omega), vmid 1 (d.val + 2) (by omega) (by omega)] using h
    · have h := h32 m 1 (by omega) (by omega)
      have hm1 : (⟨m, by omega⟩ : Fin (m + 3)) = ⟨m - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
      simpa only [hm1, vmid (m - 1) 0 (by omega) (by omega), vmid (m - 1) 1 (by omega) (by omega),
        vmid m 0 (by omega) (by omega), vmid m 1 (by omega) (by omega),
        vbot 0 (by omega), vbot 1 (by omega)] using h
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have h := h23 (m + 1) (d.val + 1) (by omega) (by omega)
        simpa only [vmid m d.val (by omega) (by omega), vmid m (d.val + 1) (by omega) (by omega),
          vmid m (d.val + 2) (by omega) (by omega), vbot d.val (by omega), vbot (d.val + 1) (by omega),
          vbot (d.val + 2) (by omega)] using h
      · have h := h32 m (d.val + 2) (by omega) (by omega)
        have hm1 : (⟨m, by omega⟩ : Fin (m + 3)) = ⟨m - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
        simpa only [hm1, vmid (m - 1) (d.val + 1) (by omega) (by omega), vmid (m - 1) (d.val + 2) (by omega) (by omega),
          vmid m (d.val + 1) (by omega) (by omega), vmid m (d.val + 2) (by omega) (by omega),
          vbot (d.val + 1) (by omega), vbot (d.val + 2) (by omega)] using h
    · have h := h23 1 0 (by omega) (by omega)
      simpa only [vleft 0 (by omega), vmid 0 0 (by omega) (by omega), vmid 0 1 (by omega) (by omega),
        vleft 1 (by omega), vmid 1 0 (by omega) (by omega), vmid 1 1 (by omega) (by omega)] using h
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have h := h32 (d.val + 1) 0 (by omega) (by omega)
        simpa only [vleft d.val (by omega), vmid d.val 0 (by omega) (by omega),
          vleft (d.val + 1) (by omega), vmid (d.val + 1) 0 (by omega) (by omega),
          vleft (d.val + 2) (by omega), vmid (d.val + 2) 0 (by omega) (by omega)] using h
      · have h := h23 (d.val + 2) 0 (by omega) (by omega)
        simpa only [vleft (d.val + 1) (by omega), vmid (d.val + 1) 0 (by omega) (by omega),
          vmid (d.val + 1) 1 (by omega) (by omega), vleft (d.val + 2) (by omega),
          vmid (d.val + 2) 0 (by omega) (by omega), vmid (d.val + 2) 1 (by omega) (by omega)] using h
    · have h := h23 1 m (by omega) (by omega)
      have hm1 : (⟨m, by omega⟩ : Fin (m + 3)) = ⟨m - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
      simpa only [hm1, vmid 0 (m - 1) (by omega) (by omega), vmid 0 m (by omega) (by omega),
        vright 0 (by omega), vmid 1 (m - 1) (by omega) (by omega), vmid 1 m (by omega) (by omega),
        vright 1 (by omega)] using h
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have h := h32 (d.val + 1) (m + 1) (by omega) (by omega)
        simpa only [vmid d.val m (by omega) (by omega), vright d.val (by omega),
          vmid (d.val + 1) m (by omega) (by omega), vright (d.val + 1) (by omega),
          vmid (d.val + 2) m (by omega) (by omega), vright (d.val + 2) (by omega)] using h
      · have h := h23 (d.val + 2) m (by omega) (by omega)
        have hm1 : (⟨m, by omega⟩ : Fin (m + 3)) = ⟨m - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
        simpa only [hm1, vmid (d.val + 1) (m - 1) (by omega) (by omega), vmid (d.val + 1) m (by omega) (by omega),
          vright (d.val + 1) (by omega), vmid (d.val + 2) (m - 1) (by omega) (by omega),
          vmid (d.val + 2) m (by omega) (by omega), vright (d.val + 2) (by omega)] using h
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have h := h23 0 0 (by omega) (by omega)
        simpa only [v00, vtop 0 (by omega), vtop 1 (by omega), vleft 0 (by omega),
          vmid 0 0 (by omega) (by omega), vmid 0 1 (by omega) (by omega)] using h
      · have h := h32 0 0 (by omega) (by omega)
        simpa only [v00, vtop 0 (by omega), vleft 0 (by omega), vmid 0 0 (by omega) (by omega),
          vleft 1 (by omega), vmid 1 0 (by omega) (by omega)] using h
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have h := h23 (m + 1) 0 (by omega) (by omega)
        simpa only [vleft m (by omega), vmid m 0 (by omega) (by omega), vmid m 1 (by omega) (by omega),
          vm0, vbot 0 (by omega), vbot 1 (by omega)] using h
      · have h := h32 m 0 (by omega) (by omega)
        have hm1 : (⟨m, by omega⟩ : Fin (m + 3)) = ⟨m - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
        simpa only [hm1, vleft (m - 1) (by omega), vmid (m - 1) 0 (by omega) (by omega),
          vleft m (by omega), vmid m 0 (by omega) (by omega), vm0, vbot 0 (by omega)] using h
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have h := h23 0 m (by omega) (by omega)
        have hm1 : (⟨m, by omega⟩ : Fin (m + 3)) = ⟨m - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
        simpa only [hm1, vtop (m - 1) (by omega), vtop m (by omega), v0m,
          vmid 0 (m - 1) (by omega) (by omega), vmid 0 m (by omega) (by omega), vright 0 (by omega)] using h
      · have h := h32 0 (m + 1) (by omega) (by omega)
        simpa only [vtop m (by omega), v0m, vmid 0 m (by omega) (by omega), vright 0 (by omega),
          vmid 1 m (by omega) (by omega), vright 1 (by omega)] using h
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have h := h23 (m + 1) m (by omega) (by omega)
        have hm1 : (⟨m, by omega⟩ : Fin (m + 3)) = ⟨m - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
        simpa only [hm1, vmid m (m - 1) (by omega) (by omega), vmid m m (by omega) (by omega),
          vright m (by omega), vbot (m - 1) (by omega), vbot m (by omega), vmm] using h
      · have h := h32 m (m + 1) (by omega) (by omega)
        have hm1 : (⟨m, by omega⟩ : Fin (m + 3)) = ⟨m - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
        simpa only [hm1, vmid (m - 1) m (by omega) (by omega), vright (m - 1) (by omega),
          vmid m m (by omega) (by omega), vright m (by omega), vbot m (by omega), vmm] using h
  · rintro ⟨⟨ht0, hts⟩, ⟨hb0, hbs⟩, ⟨hl0, hls⟩, ⟨hr0, hrs⟩, hTL, hBL, hTR, hBR⟩
    rw [Bool.and_eq_true] at hTL hBL hTR hBR
    refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
    · by_cases hi0 : i = 0
      · subst i
        by_cases hj0 : j = 0
        · subst j
          simpa only [v00, vtop 0 (by omega), vtop 1 (by omega), vleft 0 (by omega),
            vmid 0 0 (by omega) (by omega), vmid 0 1 (by omega) (by omega)] using hTL.1
        · by_cases hjm : j = m
          · subst j
            have hm1 : (⟨m, by omega⟩ : Fin (m + 3)) = ⟨m - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
            simpa only [hm1, vtop (m - 1) (by omega), vtop m (by omega), v0m,
              vmid 0 (m - 1) (by omega) (by omega), vmid 0 m (by omega) (by omega), vright 0 (by omega)] using hTR.1
          · have h := (Bool.and_eq_true _ _).mp (hts ⟨j - 1, by omega⟩) |>.1
            have e0 : (⟨j, by omega⟩ : Fin (m + 3)) = ⟨j - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
            have e1 : (⟨j + 1, by omega⟩ : Fin (m + 3)) = ⟨j - 1 + 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
            have e2 : (⟨j + 2, by omega⟩ : Fin (m + 3)) = ⟨j - 1 + 2 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
            simpa only [e0, e1, e2, vtop (j - 1) (by omega), vtop (j - 1 + 1) (by omega), vtop (j - 1 + 2) (by omega),
              vmid 0 (j - 1) (by omega) (by omega), vmid 0 (j - 1 + 1) (by omega) (by omega), vmid 0 (j - 1 + 2) (by omega) (by omega)] using h
      · by_cases him : i = m + 1
        · subst i
          by_cases hj0 : j = 0
          · subst j
            simpa only [vleft m (by omega), vmid m 0 (by omega) (by omega), vmid m 1 (by omega) (by omega),
              vm0, vbot 0 (by omega), vbot 1 (by omega)] using hBL.1
          · by_cases hjm : j = m
            · subst j
              have hm1 : (⟨m, by omega⟩ : Fin (m + 3)) = ⟨m - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              simpa only [hm1, vmid m (m - 1) (by omega) (by omega), vmid m m (by omega) (by omega),
                vright m (by omega), vbot (m - 1) (by omega), vbot m (by omega), vmm] using hBR.1
            · have h := (Bool.and_eq_true _ _).mp (hbs ⟨j - 1, by omega⟩) |>.1
              have e0 : (⟨j, by omega⟩ : Fin (m + 3)) = ⟨j - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              have e1 : (⟨j + 1, by omega⟩ : Fin (m + 3)) = ⟨j - 1 + 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              have e2 : (⟨j + 2, by omega⟩ : Fin (m + 3)) = ⟨j - 1 + 2 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              simpa only [e0, e1, e2, vmid m (j - 1) (by omega) (by omega), vmid m (j - 1 + 1) (by omega) (by omega),
                vmid m (j - 1 + 2) (by omega) (by omega), vbot (j - 1) (by omega), vbot (j - 1 + 1) (by omega),
                vbot (j - 1 + 2) (by omega)] using h
        · by_cases hj0 : j = 0
          · subst j
            by_cases hi1 : i = 1
            · subst i
              simpa only [vleft 0 (by omega), vmid 0 0 (by omega) (by omega), vmid 0 1 (by omega) (by omega),
                vleft 1 (by omega), vmid 1 0 (by omega) (by omega), vmid 1 1 (by omega) (by omega)] using hl0
            · have h := (Bool.and_eq_true _ _).mp (hls ⟨i - 2, by omega⟩) |>.2
              have e0 : (⟨i, by omega⟩ : Fin (m + 3)) = ⟨i - 2 + 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              have e1 : (⟨i + 1, by omega⟩ : Fin (m + 3)) = ⟨i - 2 + 2 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              simpa only [e0, e1, vleft (i - 2 + 1) (by omega), vmid (i - 2 + 1) 0 (by omega) (by omega),
                vmid (i - 2 + 1) 1 (by omega) (by omega), vleft (i - 2 + 2) (by omega),
                vmid (i - 2 + 2) 0 (by omega) (by omega), vmid (i - 2 + 2) 1 (by omega) (by omega)] using h
          · by_cases hjm : j = m
            · subst j
              have hm1 : (⟨m, by omega⟩ : Fin (m + 3)) = ⟨m - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              by_cases hi1 : i = 1
              · subst i
                simpa only [hm1, vmid 0 (m - 1) (by omega) (by omega), vmid 0 m (by omega) (by omega),
                  vright 0 (by omega), vmid 1 (m - 1) (by omega) (by omega), vmid 1 m (by omega) (by omega),
                  vright 1 (by omega)] using hr0
              · have h := (Bool.and_eq_true _ _).mp (hrs ⟨i - 2, by omega⟩) |>.2
                have e0 : (⟨i, by omega⟩ : Fin (m + 3)) = ⟨i - 2 + 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
                have e1 : (⟨i + 1, by omega⟩ : Fin (m + 3)) = ⟨i - 2 + 2 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
                simpa only [hm1, e0, e1, vmid (i - 2 + 1) (m - 1) (by omega) (by omega), vmid (i - 2 + 1) m (by omega) (by omega),
                  vright (i - 2 + 1) (by omega), vmid (i - 2 + 2) (m - 1) (by omega) (by omega),
                  vmid (i - 2 + 2) m (by omega) (by omega), vright (i - 2 + 2) (by omega)] using h
            · have h := hc.1 (i - 1) (j - 1) (by omega) (by omega)
              have ei0 : (⟨i, by omega⟩ : Fin (m + 3)) = ⟨i - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              have ei1 : (⟨i + 1, by omega⟩ : Fin (m + 3)) = ⟨i - 1 + 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              have ej0 : (⟨j, by omega⟩ : Fin (m + 3)) = ⟨j - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              have ej1 : (⟨j + 1, by omega⟩ : Fin (m + 3)) = ⟨j - 1 + 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              have ej2 : (⟨j + 2, by omega⟩ : Fin (m + 3)) = ⟨j - 1 + 2 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              simpa only [ei0, ei1, ej0, ej1, ej2,
                vmid (i - 1) (j - 1) (by omega) (by omega), vmid (i - 1) (j - 1 + 1) (by omega) (by omega),
                vmid (i - 1) (j - 1 + 2) (by omega) (by omega), vmid (i - 1 + 1) (j - 1) (by omega) (by omega),
                vmid (i - 1 + 1) (j - 1 + 1) (by omega) (by omega), vmid (i - 1 + 1) (j - 1 + 2) (by omega) (by omega)] using h
    · by_cases hi0 : i = 0
      · subst i
        by_cases hj0 : j = 0
        · subst j
          simpa only [v00, vtop 0 (by omega), vleft 0 (by omega), vmid 0 0 (by omega) (by omega),
            vleft 1 (by omega), vmid 1 0 (by omega) (by omega)] using hTL.2
        · by_cases hjm : j = m + 1
          · subst j
            simpa only [vtop m (by omega), v0m, vmid 0 m (by omega) (by omega), vright 0 (by omega),
              vmid 1 m (by omega) (by omega), vright 1 (by omega)] using hTR.2
          · by_cases hj1 : j = 1
            · subst j
              simpa only [vtop 0 (by omega), vtop 1 (by omega), vmid 0 0 (by omega) (by omega),
                vmid 0 1 (by omega) (by omega), vmid 1 0 (by omega) (by omega), vmid 1 1 (by omega) (by omega)] using ht0
            · have h := (Bool.and_eq_true _ _).mp (hts ⟨j - 2, by omega⟩) |>.2
              have ej0 : (⟨j, by omega⟩ : Fin (m + 3)) = ⟨j - 2 + 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              have ej1 : (⟨j + 1, by omega⟩ : Fin (m + 3)) = ⟨j - 2 + 2 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              simpa only [ej0, ej1, vtop (j - 2 + 1) (by omega), vtop (j - 2 + 2) (by omega),
                vmid 0 (j - 2 + 1) (by omega) (by omega), vmid 0 (j - 2 + 2) (by omega) (by omega),
                vmid 1 (j - 2 + 1) (by omega) (by omega), vmid 1 (j - 2 + 2) (by omega) (by omega)] using h
      · by_cases him : i = m
        · subst i
          have hm1 : (⟨m, by omega⟩ : Fin (m + 3)) = ⟨m - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
          by_cases hj0 : j = 0
          · subst j
            simpa only [hm1, vleft (m - 1) (by omega), vmid (m - 1) 0 (by omega) (by omega),
              vleft m (by omega), vmid m 0 (by omega) (by omega), vm0, vbot 0 (by omega)] using hBL.2
          · by_cases hjm : j = m + 1
            · subst j
              simpa only [hm1, vmid (m - 1) m (by omega) (by omega), vright (m - 1) (by omega),
                vmid m m (by omega) (by omega), vright m (by omega), vbot m (by omega), vmm] using hBR.2
            · by_cases hj1 : j = 1
              · subst j
                simpa only [hm1, vmid (m - 1) 0 (by omega) (by omega), vmid (m - 1) 1 (by omega) (by omega),
                  vmid m 0 (by omega) (by omega), vmid m 1 (by omega) (by omega),
                  vbot 0 (by omega), vbot 1 (by omega)] using hb0
              · have h := (Bool.and_eq_true _ _).mp (hbs ⟨j - 2, by omega⟩) |>.2
                have ej0 : (⟨j, by omega⟩ : Fin (m + 3)) = ⟨j - 2 + 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
                have ej1 : (⟨j + 1, by omega⟩ : Fin (m + 3)) = ⟨j - 2 + 2 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
                simpa only [hm1, ej0, ej1, vmid (m - 1) (j - 2 + 1) (by omega) (by omega),
                  vmid (m - 1) (j - 2 + 2) (by omega) (by omega), vmid m (j - 2 + 1) (by omega) (by omega),
                  vmid m (j - 2 + 2) (by omega) (by omega), vbot (j - 2 + 1) (by omega),
                  vbot (j - 2 + 2) (by omega)] using h
        · by_cases hj0 : j = 0
          · subst j
            have h := (Bool.and_eq_true _ _).mp (hls ⟨i - 1, by omega⟩) |>.1
            have ei0 : (⟨i, by omega⟩ : Fin (m + 3)) = ⟨i - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
            have ei1 : (⟨i + 1, by omega⟩ : Fin (m + 3)) = ⟨i - 1 + 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
            have ei2 : (⟨i + 2, by omega⟩ : Fin (m + 3)) = ⟨i - 1 + 2 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
            simpa only [ei0, ei1, ei2, vleft (i - 1) (by omega), vmid (i - 1) 0 (by omega) (by omega),
              vleft (i - 1 + 1) (by omega), vmid (i - 1 + 1) 0 (by omega) (by omega),
              vleft (i - 1 + 2) (by omega), vmid (i - 1 + 2) 0 (by omega) (by omega)] using h
          · by_cases hjm : j = m + 1
            · subst j
              have h := (Bool.and_eq_true _ _).mp (hrs ⟨i - 1, by omega⟩) |>.1
              have ei0 : (⟨i, by omega⟩ : Fin (m + 3)) = ⟨i - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              have ei1 : (⟨i + 1, by omega⟩ : Fin (m + 3)) = ⟨i - 1 + 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              have ei2 : (⟨i + 2, by omega⟩ : Fin (m + 3)) = ⟨i - 1 + 2 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              simpa only [ei0, ei1, ei2, vmid (i - 1) m (by omega) (by omega), vright (i - 1) (by omega),
                vmid (i - 1 + 1) m (by omega) (by omega), vright (i - 1 + 1) (by omega),
                vmid (i - 1 + 2) m (by omega) (by omega), vright (i - 1 + 2) (by omega)] using h
            · have h := hc.2 (i - 1) (j - 1) (by omega) (by omega)
              have ei0 : (⟨i, by omega⟩ : Fin (m + 3)) = ⟨i - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              have ei1 : (⟨i + 1, by omega⟩ : Fin (m + 3)) = ⟨i - 1 + 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              have ei2 : (⟨i + 2, by omega⟩ : Fin (m + 3)) = ⟨i - 1 + 2 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              have ej0 : (⟨j, by omega⟩ : Fin (m + 3)) = ⟨j - 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              have ej1 : (⟨j + 1, by omega⟩ : Fin (m + 3)) = ⟨j - 1 + 1 + 1, by omega⟩ := f_eq _ _ _ _ (by omega)
              simpa only [ei0, ei1, ei2, ej0, ej1,
                vmid (i - 1) (j - 1) (by omega) (by omega), vmid (i - 1) (j - 1 + 1) (by omega) (by omega),
                vmid (i - 1 + 1) (j - 1) (by omega) (by omega), vmid (i - 1 + 1) (j - 1 + 1) (by omega) (by omega),
                vmid (i - 1 + 2) (j - 1) (by omega) (by omega), vmid (i - 1 + 2) (j - 1 + 1) (by omega) (by omega)] using h

private theorem ringCountFast_eq {m : ℕ} (hm : 2 ≤ m)
    (c : Fin (m + 1) → Fin (m + 1) → Fin 4) (hc : Good c)
    {d : DecidablePred fun v : Fin (m + 3) → Fin (m + 3) → Fin 4 =>
        Good v ∧ subgrid v 1 1 (by omega) (by omega) = c} :
    (@Finset.filter _ (fun v : Fin (m + 3) → Fin (m + 3) → Fin 4 =>
        Good v ∧ subgrid v 1 1 (by omega) (by omega) = c) d Finset.univ).card =
      ringCountFast (m + 1) (toGrid (m + 1) c) := by
  classical
  have h1m : 1 + (m + 1) ≤ m + 3 := by omega
  have hdec : (@Finset.filter _ (fun v : Fin (m + 3) → Fin (m + 3) → Fin 4 =>
        Good v ∧ subgrid v 1 1 h1m h1m = c) d Finset.univ) =
      Finset.univ.filter (fun v : Fin (m + 3) → Fin (m + 3) → Fin 4 =>
        Good v ∧ subgrid v 1 1 h1m h1m = c) := by
    apply Finset.ext; intro v
    simp only [Finset.mem_filter]
  rw [hdec, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsub : (∑ v : Fin (m + 3) → Fin (m + 3) → Fin 4,
      if Good v ∧ (subgrid v 1 1 h1m h1m : Fin (m + 1) → Fin (m + 1) → Fin 4) = c then 1 else 0) =
      ∑ v : {v : Fin (m + 3) → Fin (m + 3) → Fin 4 // (subgrid v 1 1 h1m h1m : Fin (m + 1) → Fin (m + 1) → Fin 4) = c},
        if Good v.1 then 1 else 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun v : Fin (m + 3) → Fin (m + 3) → Fin 4 =>
      (subgrid v 1 1 h1m h1m : Fin (m + 1) → Fin (m + 1) → Fin 4) = c)]
    have hz : (∑ v : {v : Fin (m + 3) → Fin (m + 3) → Fin 4 // ¬ (subgrid v 1 1 h1m h1m : Fin (m + 1) → Fin (m + 1) → Fin 4) = c},
        if Good v.1 ∧ (subgrid v.1 1 1 h1m h1m : Fin (m + 1) → Fin (m + 1) → Fin 4) = c then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun v _ => if_neg (fun h => v.2 h.2)
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun v _ => by simp only [v.2, and_true]
  rw [hsub, ← Equiv.sum_comp (mkRingEquiv c)]
  have hprod : (∑ p : (Fin (m + 1) → Fin 4) × (Fin (m + 1) → Fin 4) × (Fin (m + 1) → Fin 4) × (Fin (m + 1) → Fin 4) ×
        Fin 4 × Fin 4 × Fin 4 × Fin 4, if Good (mkRingEquiv c p).1 then (1 : Nat) else 0) =
      ∑ top : Fin (m + 1) → Fin 4, ∑ bot : Fin (m + 1) → Fin 4,
      ∑ left : Fin (m + 1) → Fin 4, ∑ right : Fin (m + 1) → Fin 4,
      ∑ cTL : Fin 4, ∑ cTR : Fin 4, ∑ cBL : Fin 4, ∑ cBR : Fin 4,
        if Good (mkRing c top bot left right cTL cTR cBL cBR) then (1 : Nat) else 0 := by
    simp_rw [Fintype.sum_prod_type]
    rfl
  rw [hprod, ringCountFast_eq_sumMul]
  have hL : m + 1 - 2 = m - 1 := by omega
  have hK1 : m + 1 - 1 = m := by omega
  have hat : ∀ i j (hi : i < m + 1) (hj : j < m + 1),
      atG (toGrid (m + 1) c) i j = (c ⟨i, hi⟩ ⟨j, hj⟩).val :=
    fun i j hi hj => atG_toGrid c ⟨i, hi⟩ ⟨j, hj⟩
  have hspT := tbl_spec v32Top _ check_top (c ⟨0, by omega⟩ ⟨0, by omega⟩) (c ⟨0, by omega⟩ ⟨1, by omega⟩)
    (c ⟨1, by omega⟩ ⟨0, by omega⟩) (c ⟨1, by omega⟩ ⟨1, by omega⟩)
  have hspB := tbl_spec v32Bot _ check_bot (c ⟨m - 1, by omega⟩ ⟨0, by omega⟩) (c ⟨m - 1, by omega⟩ ⟨1, by omega⟩)
    (c ⟨m, by omega⟩ ⟨0, by omega⟩) (c ⟨m, by omega⟩ ⟨1, by omega⟩)
  have hspL := tbl_spec v23Left _ check_left (c ⟨0, by omega⟩ ⟨0, by omega⟩) (c ⟨0, by omega⟩ ⟨1, by omega⟩)
    (c ⟨1, by omega⟩ ⟨0, by omega⟩) (c ⟨1, by omega⟩ ⟨1, by omega⟩)
  have hspR := tbl_spec v23Right _ check_right (c ⟨0, by omega⟩ ⟨m - 1, by omega⟩) (c ⟨0, by omega⟩ ⟨m, by omega⟩)
    (c ⟨1, by omega⟩ ⟨m - 1, by omega⟩) (c ⟨1, by omega⟩ ⟨m, by omega⟩)
  let eF : (Fin (m - 1 + 2) → Fin 4) ≃ (Fin (m + 1) → Fin 4) :=
    { toFun := fun f i => f ⟨i.val, by omega⟩,
      invFun := fun g i => g ⟨i.val, by omega⟩,
      left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  have h0f : (0 : Fin (m - 1 + 2)) = ⟨0, by omega⟩ := rfl
  have h1f : (1 : Fin (m - 1 + 2)) = ⟨1, by omega⟩ := Fin.ext (by simp)
  have hmf : (⟨m - 1 + 1, by omega⟩ : Fin (m - 1 + 2)) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
  have htop_eq : ∀ h, sumMul (topEnds (m + 1) (toGrid (m + 1) c)) h =
      ∑ top : Fin (m + 1) → Fin 4,
        if v32B (top ⟨0, by omega⟩).val (top ⟨1, by omega⟩).val
             (c ⟨0, by omega⟩ ⟨0, by omega⟩).val (c ⟨0, by omega⟩ ⟨1, by omega⟩).val
             (c ⟨1, by omega⟩ ⟨0, by omega⟩).val (c ⟨1, by omega⟩ ⟨1, by omega⟩).val = true ∧
           ∀ d : Fin (m - 1),
             (v23B (top ⟨d.val, by omega⟩).val (top ⟨d.val + 1, by omega⟩).val (top ⟨d.val + 2, by omega⟩).val
                   (c ⟨0, by omega⟩ ⟨d.val, by omega⟩).val (c ⟨0, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨0, by omega⟩ ⟨d.val + 2, by omega⟩).val &&
              v32B (top ⟨d.val + 1, by omega⟩).val (top ⟨d.val + 2, by omega⟩).val
                   (c ⟨0, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨0, by omega⟩ ⟨d.val + 2, by omega⟩).val
                   (c ⟨1, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨1, by omega⟩ ⟨d.val + 2, by omega⟩).val) = true
        then h ((top ⟨0, by omega⟩).val, (top ⟨1, by omega⟩).val, (top ⟨m - 1, by omega⟩).val, (top ⟨m, by omega⟩).val)
        else 0 := by
    intro h
    unfold topEnds
    rw [hL, hat 0 0 (by omega) (by omega), hat 0 1 (by omega) (by omega),
        hat 1 0 (by omega) (by omega), hat 1 1 (by omega) (by omega)]
    rw [stripEnds_sumMul _ _ hspT.1 hspT.2]
    rw [← Equiv.sum_comp eF]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hstep : ∀ d : Fin (m - 1),
        (v23B (f ⟨d.val, by omega⟩).val (f ⟨d.val + 1, by omega⟩).val (f ⟨d.val + 2, by omega⟩).val
              (atG (toGrid (m + 1) c) 0 (d.val + 2 - 2)) (atG (toGrid (m + 1) c) 0 (d.val + 2 - 1)) (atG (toGrid (m + 1) c) 0 (d.val + 2)) &&
         v32B (f ⟨d.val + 1, by omega⟩).val (f ⟨d.val + 2, by omega⟩).val
              (atG (toGrid (m + 1) c) 0 (d.val + 2 - 1)) (atG (toGrid (m + 1) c) 0 (d.val + 2))
              (atG (toGrid (m + 1) c) 1 (d.val + 2 - 1)) (atG (toGrid (m + 1) c) 1 (d.val + 2))) =
        (v23B (f ⟨d.val, by omega⟩).val (f ⟨d.val + 1, by omega⟩).val (f ⟨d.val + 2, by omega⟩).val
              (c ⟨0, by omega⟩ ⟨d.val, by omega⟩).val (c ⟨0, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨0, by omega⟩ ⟨d.val + 2, by omega⟩).val &&
         v32B (f ⟨d.val + 1, by omega⟩).val (f ⟨d.val + 2, by omega⟩).val
              (c ⟨0, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨0, by omega⟩ ⟨d.val + 2, by omega⟩).val
              (c ⟨1, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨1, by omega⟩ ⟨d.val + 2, by omega⟩).val) := by
      intro d
      have d0 : d.val + 2 - 2 = d.val := by omega
      have d1 : d.val + 2 - 1 = d.val + 1 := by omega
      simp only [d0, d1, hat 0 d.val (by omega) (by omega), hat 0 (d.val + 1) (by omega) (by omega),
        hat 0 (d.val + 2) (by omega) (by omega), hat 1 (d.val + 1) (by omega) (by omega),
        hat 1 (d.val + 2) (by omega) (by omega)]
    dsimp only [eF, Equiv.coe_fn_mk]
    simp only [hstep, h0f, h1f, hmf]
  have hbot_eq : ∀ h, sumMul (botEnds (m + 1) (toGrid (m + 1) c)) h =
      ∑ bot : Fin (m + 1) → Fin 4,
        if v32B (c ⟨m - 1, by omega⟩ ⟨0, by omega⟩).val (c ⟨m - 1, by omega⟩ ⟨1, by omega⟩).val
             (c ⟨m, by omega⟩ ⟨0, by omega⟩).val (c ⟨m, by omega⟩ ⟨1, by omega⟩).val
             (bot ⟨0, by omega⟩).val (bot ⟨1, by omega⟩).val = true ∧
           ∀ d : Fin (m - 1),
             (v23B (c ⟨m, by omega⟩ ⟨d.val, by omega⟩).val (c ⟨m, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨m, by omega⟩ ⟨d.val + 2, by omega⟩).val
                   (bot ⟨d.val, by omega⟩).val (bot ⟨d.val + 1, by omega⟩).val (bot ⟨d.val + 2, by omega⟩).val &&
              v32B (c ⟨m - 1, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨m - 1, by omega⟩ ⟨d.val + 2, by omega⟩).val
                   (c ⟨m, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨m, by omega⟩ ⟨d.val + 2, by omega⟩).val
                   (bot ⟨d.val + 1, by omega⟩).val (bot ⟨d.val + 2, by omega⟩).val) = true
        then h ((bot ⟨0, by omega⟩).val, (bot ⟨1, by omega⟩).val, (bot ⟨m - 1, by omega⟩).val, (bot ⟨m, by omega⟩).val)
        else 0 := by
    intro h
    unfold botEnds
    rw [hL, hK1, hat (m - 1) 0 (by omega) (by omega), hat (m - 1) 1 (by omega) (by omega),
        hat m 0 (by omega) (by omega), hat m 1 (by omega) (by omega)]
    rw [stripEnds_sumMul _ _ hspB.1 hspB.2]
    rw [← Equiv.sum_comp eF]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hstep : ∀ d : Fin (m - 1),
        (v23B (atG (toGrid (m + 1) c) m (d.val + 2 - 2)) (atG (toGrid (m + 1) c) m (d.val + 2 - 1)) (atG (toGrid (m + 1) c) m (d.val + 2))
              (f ⟨d.val, by omega⟩).val (f ⟨d.val + 1, by omega⟩).val (f ⟨d.val + 2, by omega⟩).val &&
         v32B (atG (toGrid (m + 1) c) (m - 1) (d.val + 2 - 1)) (atG (toGrid (m + 1) c) (m - 1) (d.val + 2))
              (atG (toGrid (m + 1) c) m (d.val + 2 - 1)) (atG (toGrid (m + 1) c) m (d.val + 2))
              (f ⟨d.val + 1, by omega⟩).val (f ⟨d.val + 2, by omega⟩).val) =
        (v23B (c ⟨m, by omega⟩ ⟨d.val, by omega⟩).val (c ⟨m, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨m, by omega⟩ ⟨d.val + 2, by omega⟩).val
              (f ⟨d.val, by omega⟩).val (f ⟨d.val + 1, by omega⟩).val (f ⟨d.val + 2, by omega⟩).val &&
         v32B (c ⟨m - 1, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨m - 1, by omega⟩ ⟨d.val + 2, by omega⟩).val
              (c ⟨m, by omega⟩ ⟨d.val + 1, by omega⟩).val (c ⟨m, by omega⟩ ⟨d.val + 2, by omega⟩).val
              (f ⟨d.val + 1, by omega⟩).val (f ⟨d.val + 2, by omega⟩).val) := by
      intro d
      have d0 : d.val + 2 - 2 = d.val := by omega
      have d1 : d.val + 2 - 1 = d.val + 1 := by omega
      simp only [d0, d1, hat m d.val (by omega) (by omega), hat m (d.val + 1) (by omega) (by omega),
        hat m (d.val + 2) (by omega) (by omega), hat (m - 1) (d.val + 1) (by omega) (by omega),
        hat (m - 1) (d.val + 2) (by omega) (by omega)]
    dsimp only [eF, Equiv.coe_fn_mk]
    simp only [hstep, h0f, h1f, hmf]
  have hleft_eq : ∀ h, sumMul (leftEnds (m + 1) (toGrid (m + 1) c)) h =
      ∑ left : Fin (m + 1) → Fin 4,
        if v23B (left ⟨0, by omega⟩).val (c ⟨0, by omega⟩ ⟨0, by omega⟩).val (c ⟨0, by omega⟩ ⟨1, by omega⟩).val
             (left ⟨1, by omega⟩).val (c ⟨1, by omega⟩ ⟨0, by omega⟩).val (c ⟨1, by omega⟩ ⟨1, by omega⟩).val = true ∧
           ∀ d : Fin (m - 1),
             (v32B (left ⟨d.val, by omega⟩).val (c ⟨d.val, by omega⟩ ⟨0, by omega⟩).val
                   (left ⟨d.val + 1, by omega⟩).val (c ⟨d.val + 1, by omega⟩ ⟨0, by omega⟩).val
                   (left ⟨d.val + 2, by omega⟩).val (c ⟨d.val + 2, by omega⟩ ⟨0, by omega⟩).val &&
              v23B (left ⟨d.val + 1, by omega⟩).val (c ⟨d.val + 1, by omega⟩ ⟨0, by omega⟩).val (c ⟨d.val + 1, by omega⟩ ⟨1, by omega⟩).val
                   (left ⟨d.val + 2, by omega⟩).val (c ⟨d.val + 2, by omega⟩ ⟨0, by omega⟩).val (c ⟨d.val + 2, by omega⟩ ⟨1, by omega⟩).val) = true
        then h ((left ⟨0, by omega⟩).val, (left ⟨1, by omega⟩).val, (left ⟨m - 1, by omega⟩).val, (left ⟨m, by omega⟩).val)
        else 0 := by
    intro h
    unfold leftEnds
    rw [hL, hat 0 0 (by omega) (by omega), hat 0 1 (by omega) (by omega),
        hat 1 0 (by omega) (by omega), hat 1 1 (by omega) (by omega)]
    rw [stripEnds_sumMul _ _ hspL.1 hspL.2]
    rw [← Equiv.sum_comp eF]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hstep : ∀ d : Fin (m - 1),
        (v32B (f ⟨d.val, by omega⟩).val (atG (toGrid (m + 1) c) (d.val + 2 - 2) 0)
              (f ⟨d.val + 1, by omega⟩).val (atG (toGrid (m + 1) c) (d.val + 2 - 1) 0)
              (f ⟨d.val + 2, by omega⟩).val (atG (toGrid (m + 1) c) (d.val + 2) 0) &&
         v23B (f ⟨d.val + 1, by omega⟩).val (atG (toGrid (m + 1) c) (d.val + 2 - 1) 0) (atG (toGrid (m + 1) c) (d.val + 2 - 1) 1)
              (f ⟨d.val + 2, by omega⟩).val (atG (toGrid (m + 1) c) (d.val + 2) 0) (atG (toGrid (m + 1) c) (d.val + 2) 1)) =
        (v32B (f ⟨d.val, by omega⟩).val (c ⟨d.val, by omega⟩ ⟨0, by omega⟩).val
              (f ⟨d.val + 1, by omega⟩).val (c ⟨d.val + 1, by omega⟩ ⟨0, by omega⟩).val
              (f ⟨d.val + 2, by omega⟩).val (c ⟨d.val + 2, by omega⟩ ⟨0, by omega⟩).val &&
         v23B (f ⟨d.val + 1, by omega⟩).val (c ⟨d.val + 1, by omega⟩ ⟨0, by omega⟩).val (c ⟨d.val + 1, by omega⟩ ⟨1, by omega⟩).val
              (f ⟨d.val + 2, by omega⟩).val (c ⟨d.val + 2, by omega⟩ ⟨0, by omega⟩).val (c ⟨d.val + 2, by omega⟩ ⟨1, by omega⟩).val) := by
      intro d
      have d0 : d.val + 2 - 2 = d.val := by omega
      have d1 : d.val + 2 - 1 = d.val + 1 := by omega
      simp only [d0, d1, hat d.val 0 (by omega) (by omega), hat (d.val + 1) 0 (by omega) (by omega),
        hat (d.val + 2) 0 (by omega) (by omega), hat (d.val + 1) 1 (by omega) (by omega),
        hat (d.val + 2) 1 (by omega) (by omega)]
    dsimp only [eF, Equiv.coe_fn_mk]
    simp only [hstep, h0f, h1f, hmf]
  have hright_eq : ∀ h, sumMul (rightEnds (m + 1) (toGrid (m + 1) c)) h =
      ∑ right : Fin (m + 1) → Fin 4,
        if v23B (c ⟨0, by omega⟩ ⟨m - 1, by omega⟩).val (c ⟨0, by omega⟩ ⟨m, by omega⟩).val (right ⟨0, by omega⟩).val
             (c ⟨1, by omega⟩ ⟨m - 1, by omega⟩).val (c ⟨1, by omega⟩ ⟨m, by omega⟩).val (right ⟨1, by omega⟩).val = true ∧
           ∀ d : Fin (m - 1),
             (v32B (c ⟨d.val, by omega⟩ ⟨m, by omega⟩).val (right ⟨d.val, by omega⟩).val
                   (c ⟨d.val + 1, by omega⟩ ⟨m, by omega⟩).val (right ⟨d.val + 1, by omega⟩).val
                   (c ⟨d.val + 2, by omega⟩ ⟨m, by omega⟩).val (right ⟨d.val + 2, by omega⟩).val &&
              v23B (c ⟨d.val + 1, by omega⟩ ⟨m - 1, by omega⟩).val (c ⟨d.val + 1, by omega⟩ ⟨m, by omega⟩).val (right ⟨d.val + 1, by omega⟩).val
                   (c ⟨d.val + 2, by omega⟩ ⟨m - 1, by omega⟩).val (c ⟨d.val + 2, by omega⟩ ⟨m, by omega⟩).val (right ⟨d.val + 2, by omega⟩).val) = true
        then h ((right ⟨0, by omega⟩).val, (right ⟨1, by omega⟩).val, (right ⟨m - 1, by omega⟩).val, (right ⟨m, by omega⟩).val)
        else 0 := by
    intro h
    unfold rightEnds
    rw [hL, hK1, hat 0 (m - 1) (by omega) (by omega), hat 0 m (by omega) (by omega),
        hat 1 (m - 1) (by omega) (by omega), hat 1 m (by omega) (by omega)]
    rw [stripEnds_sumMul _ _ hspR.1 hspR.2]
    rw [← Equiv.sum_comp eF]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hstep : ∀ d : Fin (m - 1),
        (v32B (atG (toGrid (m + 1) c) (d.val + 2 - 2) m) (f ⟨d.val, by omega⟩).val
              (atG (toGrid (m + 1) c) (d.val + 2 - 1) m) (f ⟨d.val + 1, by omega⟩).val
              (atG (toGrid (m + 1) c) (d.val + 2) m) (f ⟨d.val + 2, by omega⟩).val &&
         v23B (atG (toGrid (m + 1) c) (d.val + 2 - 1) (m - 1)) (atG (toGrid (m + 1) c) (d.val + 2 - 1) m) (f ⟨d.val + 1, by omega⟩).val
              (atG (toGrid (m + 1) c) (d.val + 2) (m - 1)) (atG (toGrid (m + 1) c) (d.val + 2) m) (f ⟨d.val + 2, by omega⟩).val) =
        (v32B (c ⟨d.val, by omega⟩ ⟨m, by omega⟩).val (f ⟨d.val, by omega⟩).val
              (c ⟨d.val + 1, by omega⟩ ⟨m, by omega⟩).val (f ⟨d.val + 1, by omega⟩).val
              (c ⟨d.val + 2, by omega⟩ ⟨m, by omega⟩).val (f ⟨d.val + 2, by omega⟩).val &&
         v23B (c ⟨d.val + 1, by omega⟩ ⟨m - 1, by omega⟩).val (c ⟨d.val + 1, by omega⟩ ⟨m, by omega⟩).val (f ⟨d.val + 1, by omega⟩).val
              (c ⟨d.val + 2, by omega⟩ ⟨m - 1, by omega⟩).val (c ⟨d.val + 2, by omega⟩ ⟨m, by omega⟩).val (f ⟨d.val + 2, by omega⟩).val) := by
      intro d
      have d0 : d.val + 2 - 2 = d.val := by omega
      have d1 : d.val + 2 - 1 = d.val + 1 := by omega
      simp only [d0, d1, hat d.val m (by omega) (by omega), hat (d.val + 1) m (by omega) (by omega),
        hat (d.val + 2) m (by omega) (by omega), hat (d.val + 1) (m - 1) (by omega) (by omega),
        hat (d.val + 2) (m - 1) (by omega) (by omega)]
    dsimp only [eF, Equiv.coe_fn_mk]
    simp only [hstep, h0f, h1f, hmf]
  rw [htop_eq]
  refine Finset.sum_congr rfl fun top _ => ?_
  dsimp only
  split_ifs with hT
  · rw [hbot_eq]
    refine Finset.sum_congr rfl fun bot _ => ?_
    dsimp only
    split_ifs with hB
    · rw [hleft_eq, hright_eq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun left _ => Finset.sum_congr rfl fun right _ => ?_
      dsimp only
      split_ifs with hL' hR'
      · simp only [cnt4, sum4_eq_fin_sum, hL, hK1,
          hat 0 0 (by omega) (by omega), hat 0 1 (by omega) (by omega), hat 1 0 (by omega) (by omega),
          hat 0 (m - 1) (by omega) (by omega), hat 0 m (by omega) (by omega), hat 1 m (by omega) (by omega),
          hat (m - 1) 0 (by omega) (by omega), hat m 0 (by omega) (by omega), hat m 1 (by omega) (by omega),
          hat (m - 1) m (by omega) (by omega), hat m (m - 1) (by omega) (by omega), hat m m (by omega) (by omega)]
        have h4prod : ∀ (pTL pBL pTR pBR : Fin 4 → Bool),
            (∑ cTL : Fin 4, ∑ cTR : Fin 4, ∑ cBL : Fin 4, ∑ cBR : Fin 4,
              if pTL cTL = true ∧ pBL cBL = true ∧ pTR cTR = true ∧ pBR cBR = true then (1 : Nat) else 0) =
            ((∑ cTL : Fin 4, if pTL cTL = true then (1 : Nat) else 0) *
             (∑ cBL : Fin 4, if pBL cBL = true then (1 : Nat) else 0)) *
            ((∑ cTR : Fin 4, if pTR cTR = true then (1 : Nat) else 0) *
             (∑ cBR : Fin 4, if pBR cBR = true then (1 : Nat) else 0)) := by
          intro pTL pBL pTR pBR
          have h1 : ∀ cTL cTR cBL cBR : Fin 4,
              (if pTL cTL = true ∧ pBL cBL = true ∧ pTR cTR = true ∧ pBR cBR = true then (1 : Nat) else 0) =
              (if pTL cTL = true then 1 else 0) * (if pTR cTR = true then 1 else 0) *
              (if pBL cBL = true then 1 else 0) * (if pBR cBR = true then 1 else 0) := by
            intro a b c' d'
            cases pTL a <;> cases pBL c' <;> cases pTR b <;> cases pBR d' <;> rfl
          simp only [h1, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        rw [← h4prod]
        refine Finset.sum_congr rfl fun cTL _ => Finset.sum_congr rfl fun cTR _ =>
          Finset.sum_congr rfl fun cBL _ => Finset.sum_congr rfl fun cBR _ => ?_
        have hG := good_mkRing_iff hm c hc top bot left right cTL cTR cBL cBR
        exact if_congr (by simp only [hG, hT, hB, hL', hR', implies_true, true_and]) rfl rfl
      · simp only [mul_zero]
        refine Finset.sum_eq_zero fun cTL _ => Finset.sum_eq_zero fun cTR _ =>
          Finset.sum_eq_zero fun cBL _ => Finset.sum_eq_zero fun cBR _ =>
          if_neg fun hg => hR' ((good_mkRing_iff hm c hc top bot left right cTL cTR cBL cBR).mp hg).2.2.2.1
      · simp only [zero_mul]
        refine Finset.sum_eq_zero fun cTL _ => Finset.sum_eq_zero fun cTR _ =>
          Finset.sum_eq_zero fun cBL _ => Finset.sum_eq_zero fun cBR _ =>
          if_neg fun hg => hL' ((good_mkRing_iff hm c hc top bot left right cTL cTR cBL cBR).mp hg).2.2.1
      · simp only [zero_mul]
        refine Finset.sum_eq_zero fun cTL _ => Finset.sum_eq_zero fun cTR _ =>
          Finset.sum_eq_zero fun cBL _ => Finset.sum_eq_zero fun cBR _ =>
          if_neg fun hg => hL' ((good_mkRing_iff hm c hc top bot left right cTL cTR cBL cBR).mp hg).2.2.1
    · refine Finset.sum_eq_zero fun left _ => Finset.sum_eq_zero fun right _ =>
        Finset.sum_eq_zero fun cTL _ => Finset.sum_eq_zero fun cTR _ =>
        Finset.sum_eq_zero fun cBL _ => Finset.sum_eq_zero fun cBR _ =>
        if_neg fun hg => hB ((good_mkRing_iff hm c hc top bot left right cTL cTR cBL cBR).mp hg).2.1
  · refine Finset.sum_eq_zero fun bot _ => Finset.sum_eq_zero fun left _ => Finset.sum_eq_zero fun right _ =>
      Finset.sum_eq_zero fun cTL _ => Finset.sum_eq_zero fun cTR _ =>
      Finset.sum_eq_zero fun cBL _ => Finset.sum_eq_zero fun cBR _ =>
      if_neg fun hg => hT ((good_mkRing_iff hm c hc top bot left right cTL cTR cBL cBR).mp hg).1

private theorem card_subgrid_sum {m : ℕ} (hm : 2 ≤ m)
    {d1 : DecidablePred fun v : Fin (m + 3) → Fin (m + 3) → Fin 4 => Good v ∧ v ⟨1, by omega⟩ ⟨1, by omega⟩ = 0}
    {d2 : DecidablePred fun c : Fin (m + 1) → Fin (m + 1) → Fin 4 => Good c ∧ c 0 0 = 0} :
    (@Finset.filter _ (fun v : Fin (m + 3) → Fin (m + 3) → Fin 4 => Good v ∧ v ⟨1, by omega⟩ ⟨1, by omega⟩ = 0) d1 Finset.univ).card =
      ∑ c ∈ (@Finset.filter _ (fun c : Fin (m + 1) → Fin (m + 1) → Fin 4 => Good c ∧ c 0 0 = 0) d2 Finset.univ),
        ringCountFast (m + 1) (toGrid (m + 1) c) := by
  classical
  let sV := @Finset.filter _ (fun v : Fin (m + 3) → Fin (m + 3) → Fin 4 => Good v ∧ v ⟨1, by omega⟩ ⟨1, by omega⟩ = 0) d1 Finset.univ
  let sC := @Finset.filter _ (fun c : Fin (m + 1) → Fin (m + 1) → Fin 4 => Good c ∧ c 0 0 = 0) d2 Finset.univ
  have hmap : ∀ v ∈ sV, subgrid v 1 1 (by omega) (by omega) ∈ sC := by
    intro v hv
    simp only [sV, sC, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine ⟨good_subgrid v hv.1 1 1 (by omega) (by omega), ?_⟩
    simpa only [subgrid, Fin.val_zero, Nat.add_zero] using hv.2
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' : Good c ∧ c 0 0 = 0 := by
    simpa only [sC, Finset.mem_filter, Finset.mem_univ, true_and] using hc
  have hfib : (sV.filter fun v => subgrid v 1 1 (by omega) (by omega) = c) =
      Finset.univ.filter (fun v : Fin (m + 3) → Fin (m + 3) → Fin 4 =>
        Good v ∧ subgrid v 1 1 (by omega) (by omega) = c) := by
    apply Finset.ext
    intro v
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hg, _⟩, hsub⟩; exact ⟨hg, hsub⟩
    · rintro ⟨hg, hsub⟩
      refine ⟨⟨hg, ?_⟩, hsub⟩
      have h00 := congr_fun (congr_fun hsub 0) 0
      simpa only [subgrid, Fin.val_zero, Nat.add_zero, hc'.2] using h00
  rw [hfib, ringCountFast_eq hm c hc'.1]

private theorem card_5x5_val :
    4 * sumNorm33 (fun a1 a2 b0 b1 b2 c0 c1 c2 =>
      ringCountFast 3 [[0, a1, a2], [b0, b1, b2], [c0, c1, c2]]) = 32920 := by decide +kernel

set_option maxRecDepth 2000 in
private theorem card_6x6_val :
    4 * sumNorm44 (fun g => ringCountFast 4 g) = 118936 := by decide +kernel

set_option maxRecDepth 2000 in
open Classical in
private theorem a_4 : a 4 = 32920 := by
  unfold a
  rw [card_filter_shift_inv (fun v : Fin 5 → Fin 5 → Fin 4 => Good v) ⟨1, by omega⟩ ⟨1, by omega⟩
      (d2 := Classical.decPred _) good_shiftV]
  rw [card_subgrid_sum (m := 2) (by omega) (d2 := Classical.decPred _)]
  have htg : ∀ c : Fin 3 → Fin 3 → Fin 4, c 0 0 = 0 →
      toGrid 3 c = [[0, (c 0 1).val, (c 0 2).val],
                    [(c 1 0).val, (c 1 1).val, (c 1 2).val],
                    [(c 2 0).val, (c 2 1).val, (c 2 2).val]] := by
    intro c h0
    simp only [toGrid, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h0, Fin.val_zero]
  have hsum : (∑ c ∈ (@Finset.filter _ (fun c : Fin 3 → Fin 3 → Fin 4 => Good c ∧ c 0 0 = 0) (Classical.decPred _) Finset.univ),
        ringCountFast (2 + 1) (toGrid (2 + 1) c)) =
      ∑ c ∈ (@Finset.filter _ (fun c : Fin 3 → Fin 3 → Fin 4 => Good c ∧ c 0 0 = 0) (Classical.decPred _) Finset.univ),
        ringCountFast 3 [[0, (c 0 1).val, (c 0 2).val],
                         [(c 1 0).val, (c 1 1).val, (c 1 2).val],
                         [(c 2 0).val, (c 2 1).val, (c 2 2).val]] := by
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact congr_arg (ringCountFast 3) (htg c hc.2)
  rw [hsum, sum_norm33_eq (fun a1 a2 b0 b1 b2 c0 c1 c2 =>
      ringCountFast 3 [[0, a1, a2], [b0, b1, b2], [c0, c1, c2]]), card_5x5_val]

set_option maxRecDepth 2000 in
open Classical in
private theorem a_5 : a 5 = 118936 := by
  unfold a
  rw [card_filter_shift_inv (fun v : Fin 6 → Fin 6 → Fin 4 => Good v) ⟨1, by omega⟩ ⟨1, by omega⟩
      (d2 := Classical.decPred _) good_shiftV]
  rw [card_subgrid_sum (m := 3) (by omega) (d2 := Classical.decPred _)]
  rw [sum_norm44_eq (fun g => ringCountFast (3 + 1) g)]
  have h4 : (3 + 1 : Nat) = 4 := rfl
  rw [h4]
  exact card_6x6_val


-- ============================================================================
-- Section B3: Q4 tables, card_from_centers, a_6, a_7, stripe_structure, a_8
-- ============================================================================

private structure Q4 where
  tl : Nat
  tr : Nat
  bl : Nat
  br : Nat
  g : List (List Nat)

private def beqQ4 (q1 q2 : Q4) : Bool :=
  q1.tl == q2.tl && q1.tr == q2.tr && q1.bl == q2.bl && q1.br == q2.br && q1.g == q2.g

private theorem beqQ4_iff (q1 q2 : Q4) : beqQ4 q1 q2 = true ↔ q1 = q2 := by
  rcases q1 with ⟨a1, b1, c1, d1, g1⟩
  rcases q2 with ⟨a2, b2, c2, d2, g2⟩
  simp only [beqQ4, Bool.and_eq_true, beq_iff_eq, Q4.mk.injEq, and_assoc]

private def pack9 (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat) : Nat :=
  a0 + 4 * (a1 + 4 * (a2 + 4 * (b0 + 4 * (b1 + 4 * (b2 + 4 * (c0 + 4 * (c1 + 4 * c2)))))))

private def code9 (v : Fin 3 → Fin 3 → Fin 4) : Nat :=
  pack9 (v 0 0).val (v 0 1).val (v 0 2).val
        (v 1 0).val (v 1 1).val (v 1 2).val
        (v 2 0).val (v 2 1).val (v 2 2).val

private def code9G (g : List (List Nat)) (r c : Nat) : Nat :=
  pack9 (atG g r c) (atG g r (c + 1)) (atG g r (c + 2))
        (atG g (r + 1) c) (atG g (r + 1) (c + 1)) (atG g (r + 1) (c + 2))
        (atG g (r + 2) c) (atG g (r + 2) (c + 1)) (atG g (r + 2) (c + 2))

private def q4OfGrid (g : List (List Nat)) : Q4 :=
  ⟨code9G g 0 0, code9G g 0 1, code9G g 1 0, code9G g 1 1, g⟩

private theorem code9G_toGrid {M : ℕ} (v : Fin M → Fin M → Fin 4) (r c : Nat)
    (hr : r + 3 ≤ M) (hc : c + 3 ≤ M) :
    code9G (toGrid M v) r c = code9 (subgrid v r c hr hc) := by
  unfold code9G code9 subgrid
  have ha : ∀ (dr dc : Nat) (hdr : dr < 3) (hdc : dc < 3),
      atG (toGrid M v) (r + dr) (c + dc) = (v ⟨r + dr, by omega⟩ ⟨c + dc, by omega⟩).val :=
    fun dr dc hdr hdc => atG_toGrid v ⟨r + dr, by omega⟩ ⟨c + dc, by omega⟩
  have h00 : atG (toGrid M v) r c = (v ⟨r + 0, by omega⟩ ⟨c + 0, by omega⟩).val :=
    atG_toGrid v ⟨r, by omega⟩ ⟨c, by omega⟩
  have hr0 := ha 0 1 (by omega) (by omega)
  have hr1 := ha 0 2 (by omega) (by omega)
  have hc0 := ha 1 0 (by omega) (by omega)
  have hc1 := ha 1 1 (by omega) (by omega)
  have hc2 := ha 1 2 (by omega) (by omega)
  have hd0 := ha 2 0 (by omega) (by omega)
  have hd1 := ha 2 1 (by omega) (by omega)
  have hd2 := ha 2 2 (by omega) (by omega)
  simp only [Nat.add_zero] at hr0 hr1 hc0 hd0
  simp only [h00, hr0, hr1, hc0, hc1, hc2, hd0, hd1, hd2]
  rfl

private def shiftCode9 (s c : Nat) : Nat :=
  if s == 0 then c else
  let f (k : Nat) := ((c / k) % 4 + s) % 4
  pack9 (f 1) (f 4) (f 16) (f 64) (f 256) (f 1024) (f 4096) (f 16384) (f 65536)

private def shiftQ4 (s : Nat) (q : Q4) : Q4 :=
  if s == 0 then q else
  ⟨shiftCode9 s q.tl, shiftCode9 s q.tr, shiftCode9 s q.bl, shiftCode9 s q.br,
   q.g.map fun row => row.map fun x => (x + s) % 4⟩

private theorem shiftCode9_code9 (k : Fin 4) (v : Fin 3 → Fin 3 → Fin 4) :
    shiftCode9 k.val (code9 v) = code9 (shiftV k v) := by
  have hadd : ∀ a : Fin 4, (a.val + k.val) % 4 = (a + k).val := fun a => by
    fin_cases a <;> fin_cases k <;> decide
  by_cases hk : k.val = 0
  · have hk0 : k = 0 := Fin.ext hk
    subst hk0
    have h0 : shiftV 0 v = v := by funext i j; simp [shiftV]
    rw [h0]
    simp only [Fin.val_zero, shiftCode9, beq_self_eq_true, ↓reduceIte]
  · have hbf : (k.val == 0) = false := beq_false_of_ne hk
    unfold shiftCode9
    rw [hbf, if_neg Bool.false_ne_true]
    have hd : let c := code9 v
        c % 4 = (v 0 0).val ∧ (c / 4) % 4 = (v 0 1).val ∧ (c / 16) % 4 = (v 0 2).val ∧
        (c / 64) % 4 = (v 1 0).val ∧ (c / 256) % 4 = (v 1 1).val ∧ (c / 1024) % 4 = (v 1 2).val ∧
        (c / 4096) % 4 = (v 2 0).val ∧ (c / 16384) % 4 = (v 2 1).val ∧ (c / 65536) % 4 = (v 2 2).val := by
      have := (v 0 0).isLt; have := (v 0 1).isLt; have := (v 0 2).isLt
      have := (v 1 0).isLt; have := (v 1 1).isLt; have := (v 1 2).isLt
      have := (v 2 0).isLt; have := (v 2 1).isLt; have := (v 2 2).isLt
      dsimp only [code9, pack9]
      omega
    dsimp only at hd ⊢
    simp only [Nat.div_one, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1,
      hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2, hadd]
    rfl

private theorem toGrid_shiftV {M : ℕ} (k : Fin 4) (v : Fin M → Fin M → Fin 4) :
    (toGrid M v).map (fun row => row.map fun x => (x + k.val) % 4) = toGrid M (shiftV k v) := by
  have hadd : ∀ a : Fin 4, (a.val + k.val) % 4 = (a + k).val := fun a => by
    fin_cases a <;> fin_cases k <;> decide
  unfold toGrid shiftV
  rw [List.map_ofFn]
  exact congr_arg List.ofFn (funext fun i => by
    rw [Function.comp_apply, List.map_ofFn]
    exact congr_arg List.ofFn (funext fun j => hadd (v i j)))

private theorem q4_tl (v : Fin 4 → Fin 4 → Fin 4) :
    (q4OfGrid (toGrid 4 v)).tl = code9 (subgrid v 0 0 (by omega) (by omega)) :=
  code9G_toGrid v 0 0 (by omega) (by omega)
private theorem q4_tr (v : Fin 4 → Fin 4 → Fin 4) :
    (q4OfGrid (toGrid 4 v)).tr = code9 (subgrid v 0 1 (by omega) (by omega)) :=
  code9G_toGrid v 0 1 (by omega) (by omega)
private theorem q4_bl (v : Fin 4 → Fin 4 → Fin 4) :
    (q4OfGrid (toGrid 4 v)).bl = code9 (subgrid v 1 0 (by omega) (by omega)) :=
  code9G_toGrid v 1 0 (by omega) (by omega)
private theorem q4_br (v : Fin 4 → Fin 4 → Fin 4) :
    (q4OfGrid (toGrid 4 v)).br = code9 (subgrid v 1 1 (by omega) (by omega)) :=
  code9G_toGrid v 1 1 (by omega) (by omega)

private theorem code9_subgrid_eq {M : ℕ} (v : Fin M → Fin M → Fin 4)
    {r1 c1 dr1 dc1 r2 c2 dr2 dc2 : ℕ}
    (hr1 : r1 + 4 ≤ M) (hc1 : c1 + 4 ≤ M) (hdr1 : dr1 + 3 ≤ 4) (hdc1 : dc1 + 3 ≤ 4)
    (hr2 : r2 + 4 ≤ M) (hc2 : c2 + 4 ≤ M) (hdr2 : dr2 + 3 ≤ 4) (hdc2 : dc2 + 3 ≤ 4)
    (hr : r1 + dr1 = r2 + dr2) (hc : c1 + dc1 = c2 + dc2) :
    code9 (subgrid (subgrid v r1 c1 hr1 hc1) dr1 dc1 hdr1 hdc1) =
    code9 (subgrid (subgrid v r2 c2 hr2 hc2) dr2 dc2 hdr2 hdc2) := by
  rw [subgrid_subgrid, subgrid_subgrid, subgrid3_congr v _ _ _ _ hr hc]

private theorem code9_subgrid_of {M : ℕ} (v : Fin M → Fin M → Fin 4)
    {r1 c1 dr1 dc1 r2 c2 : ℕ}
    (hr1 : r1 + 4 ≤ M) (hc1 : c1 + 4 ≤ M) (hdr1 : dr1 + 3 ≤ 4) (hdc1 : dc1 + 3 ≤ 4)
    (hr2 : r2 + 3 ≤ M) (hc2 : c2 + 3 ≤ M)
    (hr : r1 + dr1 = r2) (hc : c1 + dc1 = c2) :
    code9 (subgrid (subgrid v r1 c1 hr1 hc1) dr1 dc1 hdr1 hdc1) =
    code9 (subgrid v r2 c2 hr2 hc2) := by
  rw [subgrid_subgrid, subgrid3_congr v _ _ _ _ hr hc]

private theorem shiftQ4_q4OfGrid (k : Fin 4) (v : Fin 4 → Fin 4 → Fin 4) :
    shiftQ4 k.val (q4OfGrid (toGrid 4 v)) = q4OfGrid (toGrid 4 (shiftV k v)) := by
  by_cases hk : k.val = 0
  · have hk0 : k = 0 := Fin.ext hk
    subst hk0
    have h0 : shiftV 0 v = v := by funext i j; simp [shiftV]
    rw [h0]
    simp only [Fin.val_zero, shiftQ4, beq_self_eq_true, ↓reduceIte]
  · have hbf : (k.val == 0) = false := beq_false_of_ne hk
    unfold shiftQ4
    rw [hbf, if_neg Bool.false_ne_true]
    have hsub : ∀ r c (hr : r + 3 ≤ 4) (hc : c + 3 ≤ 4),
        shiftV k (subgrid v r c hr hc) = subgrid (shiftV k v) r c hr hc := fun _ _ _ _ => rfl
    rw [q4_tl, q4_tr, q4_bl, q4_br, shiftCode9_code9, shiftCode9_code9, shiftCode9_code9, shiftCode9_code9]
    have hg : (q4OfGrid (toGrid 4 v)).g = toGrid 4 v := rfl
    rw [hg, toGrid_shiftV]
    cases hq : q4OfGrid (toGrid 4 (shiftV k v)) with
    | mk a b c d g =>
      have h1 : a = code9 (subgrid (shiftV k v) 0 0 (by omega) (by omega)) := by rw [← q4_tl, hq]
      have h2 : b = code9 (subgrid (shiftV k v) 0 1 (by omega) (by omega)) := by rw [← q4_tr, hq]
      have h3 : c = code9 (subgrid (shiftV k v) 1 0 (by omega) (by omega)) := by rw [← q4_bl, hq]
      have h4 : d = code9 (subgrid (shiftV k v) 1 1 (by omega) (by omega)) := by rw [← q4_br, hq]
      have h5 : g = toGrid 4 (shiftV k v) := by
        have : (q4OfGrid (toGrid 4 (shiftV k v))).g = toGrid 4 (shiftV k v) := rfl
        rw [hq] at this; exact this
      rw [h1, h2, h3, h4, h5, hsub, hsub, hsub, hsub]

private theorem code9_mod4 (v : Fin 3 → Fin 3 → Fin 4) : code9 v % 4 = (v 0 0).val := by
  have := (v 0 0).isLt
  dsimp only [code9, pack9]
  omega

private theorem fin4_neg_val (x : Fin 4) : (4 - x.val) % 4 = (-x).val := by
  fin_cases x <;> decide

private def byBrD33Norm (c : Nat) : List Q4 :=
  match c with
  | 20544 => [⟨20544,4112,86337,20544,[[0,0,0,1],[1,0,0,0],[1,1,0,0],[1,1,1,0]]⟩, ⟨20544,4128,86337,20544,[[0,0,0,2],[1,0,0,0],[1,1,0,0],[1,1,1,0]]⟩, ⟨20544,4144,86337,20544,[[0,0,0,3],[1,0,0,0],[1,1,0,0],[1,1,1,0]]⟩]
  | 41088 => [⟨41088,8208,172674,41088,[[0,0,0,1],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩, ⟨41088,8224,172674,41088,[[0,0,0,2],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩, ⟨41088,8240,172674,41088,[[0,0,0,3],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩, ⟨41089,8208,172674,41088,[[1,0,0,1],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩, ⟨41089,8224,172674,41088,[[1,0,0,2],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩, ⟨41089,8240,172674,41088,[[1,0,0,3],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩]
  | 61632 => [⟨61632,12304,259011,61632,[[0,0,0,1],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61632,12320,259011,61632,[[0,0,0,2],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61632,12336,259011,61632,[[0,0,0,3],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61633,12304,259011,61632,[[1,0,0,1],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61633,12320,259011,61632,[[1,0,0,2],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61633,12336,259011,61632,[[1,0,0,3],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61570,12304,259010,61632,[[2,0,0,1],[2,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61570,12320,259010,61632,[[2,0,0,2],[2,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61570,12336,259010,61632,[[2,0,0,3],[2,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61634,12304,259011,61632,[[2,0,0,1],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61634,12320,259011,61632,[[2,0,0,2],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61634,12336,259011,61632,[[2,0,0,3],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩]
  | 4112 => [⟨4112,1044,20544,4112,[[0,0,1,1],[0,0,0,1],[1,0,0,0],[1,1,0,0]]⟩]
  | 8208 => [⟨8208,1044,41088,8208,[[0,0,1,1],[0,0,0,1],[2,0,0,0],[2,2,0,0]]⟩]
  | 12304 => [⟨12304,1044,61632,12304,[[0,0,1,1],[0,0,0,1],[3,0,0,0],[3,3,0,0]]⟩, ⟨12442,1046,61634,12304,[[2,2,1,1],[2,0,0,1],[3,0,0,0],[3,3,0,0]]⟩]
  | 4128 => [⟨4128,2088,20544,4128,[[0,0,2,2],[0,0,0,2],[1,0,0,0],[1,1,0,0]]⟩]
  | 8224 => [⟨8224,2088,41088,8224,[[0,0,2,2],[0,0,0,2],[2,0,0,0],[2,2,0,0]]⟩]
  | 12320 => [⟨12320,2088,61632,12320,[[0,0,2,2],[0,0,0,2],[3,0,0,0],[3,3,0,0]]⟩]
  | 4144 => [⟨4144,3132,20544,4144,[[0,0,3,3],[0,0,0,3],[1,0,0,0],[1,1,0,0]]⟩]
  | 8240 => [⟨8240,3132,41088,8240,[[0,0,3,3],[0,0,0,3],[2,0,0,0],[2,2,0,0]]⟩]
  | 12336 => [⟨12336,3132,61632,12336,[[0,0,3,3],[0,0,0,3],[3,0,0,0],[3,3,0,0]]⟩]
  | 1044 => [⟨1044,66837,4112,1044,[[0,1,1,1],[0,0,1,1],[0,0,0,1],[1,0,0,0]]⟩, ⟨1044,66837,8208,1044,[[0,1,1,1],[0,0,1,1],[0,0,0,1],[2,0,0,0]]⟩, ⟨1044,66837,12304,1044,[[0,1,1,1],[0,0,1,1],[0,0,0,1],[3,0,0,0]]⟩, ⟨1046,66837,4112,1044,[[2,1,1,1],[0,0,1,1],[0,0,0,1],[1,0,0,0]]⟩, ⟨1046,66837,8208,1044,[[2,1,1,1],[0,0,1,1],[0,0,0,1],[2,0,0,0]]⟩, ⟨1046,66837,12304,1044,[[2,1,1,1],[0,0,1,1],[0,0,0,1],[3,0,0,0]]⟩, ⟨1050,66838,4112,1044,[[2,2,1,1],[0,0,1,1],[0,0,0,1],[1,0,0,0]]⟩, ⟨1050,66838,8208,1044,[[2,2,1,1],[0,0,1,1],[0,0,0,1],[2,0,0,0]]⟩, ⟨1050,66838,12304,1044,[[2,2,1,1],[0,0,1,1],[0,0,0,1],[3,0,0,0]]⟩, ⟨1047,66837,4112,1044,[[3,1,1,1],[0,0,1,1],[0,0,0,1],[1,0,0,0]]⟩, ⟨1047,66837,8208,1044,[[3,1,1,1],[0,0,1,1],[0,0,0,1],[2,0,0,0]]⟩, ⟨1047,66837,12304,1044,[[3,1,1,1],[0,0,1,1],[0,0,0,1],[3,0,0,0]]⟩]
  | 2088 => [⟨2088,133674,4128,2088,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[1,0,0,0]]⟩, ⟨2088,133674,8224,2088,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[2,0,0,0]]⟩, ⟨2088,133674,12320,2088,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[3,0,0,0]]⟩, ⟨2091,133674,4128,2088,[[3,2,2,2],[0,0,2,2],[0,0,0,2],[1,0,0,0]]⟩, ⟨2091,133674,8224,2088,[[3,2,2,2],[0,0,2,2],[0,0,0,2],[2,0,0,0]]⟩, ⟨2091,133674,12320,2088,[[3,2,2,2],[0,0,2,2],[0,0,0,2],[3,0,0,0]]⟩]
  | 3132 => [⟨3132,200511,4144,3132,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[1,0,0,0]]⟩, ⟨3132,200511,8240,3132,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[2,0,0,0]]⟩, ⟨3132,200511,12336,3132,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[3,0,0,0]]⟩]
  | _ => []
private def byBlD33Norm (c : Nat) : List Q4 :=
  match c with
  | 20544 => [⟨4112,1044,20544,4112,[[0,0,1,1],[0,0,0,1],[1,0,0,0],[1,1,0,0]]⟩, ⟨4128,2088,20544,4128,[[0,0,2,2],[0,0,0,2],[1,0,0,0],[1,1,0,0]]⟩, ⟨4144,3132,20544,4144,[[0,0,3,3],[0,0,0,3],[1,0,0,0],[1,1,0,0]]⟩]
  | 41088 => [⟨8208,1044,41088,8208,[[0,0,1,1],[0,0,0,1],[2,0,0,0],[2,2,0,0]]⟩, ⟨8224,2088,41088,8224,[[0,0,2,2],[0,0,0,2],[2,0,0,0],[2,2,0,0]]⟩, ⟨8240,3132,41088,8240,[[0,0,3,3],[0,0,0,3],[2,0,0,0],[2,2,0,0]]⟩]
  | 61632 => [⟨12304,1044,61632,12304,[[0,0,1,1],[0,0,0,1],[3,0,0,0],[3,3,0,0]]⟩, ⟨12320,2088,61632,12320,[[0,0,2,2],[0,0,0,2],[3,0,0,0],[3,3,0,0]]⟩, ⟨12336,3132,61632,12336,[[0,0,3,3],[0,0,0,3],[3,0,0,0],[3,3,0,0]]⟩]
  | 4112 => [⟨1044,66837,4112,1044,[[0,1,1,1],[0,0,1,1],[0,0,0,1],[1,0,0,0]]⟩, ⟨1046,66837,4112,1044,[[2,1,1,1],[0,0,1,1],[0,0,0,1],[1,0,0,0]]⟩, ⟨1050,66838,4112,1044,[[2,2,1,1],[0,0,1,1],[0,0,0,1],[1,0,0,0]]⟩, ⟨1047,66837,4112,1044,[[3,1,1,1],[0,0,1,1],[0,0,0,1],[1,0,0,0]]⟩]
  | 8208 => [⟨1044,66837,8208,1044,[[0,1,1,1],[0,0,1,1],[0,0,0,1],[2,0,0,0]]⟩, ⟨1046,66837,8208,1044,[[2,1,1,1],[0,0,1,1],[0,0,0,1],[2,0,0,0]]⟩, ⟨1050,66838,8208,1044,[[2,2,1,1],[0,0,1,1],[0,0,0,1],[2,0,0,0]]⟩, ⟨1047,66837,8208,1044,[[3,1,1,1],[0,0,1,1],[0,0,0,1],[2,0,0,0]]⟩]
  | 12304 => [⟨1044,66837,12304,1044,[[0,1,1,1],[0,0,1,1],[0,0,0,1],[3,0,0,0]]⟩, ⟨1046,66837,12304,1044,[[2,1,1,1],[0,0,1,1],[0,0,0,1],[3,0,0,0]]⟩, ⟨1050,66838,12304,1044,[[2,2,1,1],[0,0,1,1],[0,0,0,1],[3,0,0,0]]⟩, ⟨1047,66837,12304,1044,[[3,1,1,1],[0,0,1,1],[0,0,0,1],[3,0,0,0]]⟩]
  | 4128 => [⟨2088,133674,4128,2088,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[1,0,0,0]]⟩, ⟨2088,133674,4128,67624,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[1,0,0,1]]⟩, ⟨2091,133674,4128,2088,[[3,2,2,2],[0,0,2,2],[0,0,0,2],[1,0,0,0]]⟩, ⟨2091,133674,4128,67624,[[3,2,2,2],[0,0,2,2],[0,0,0,2],[1,0,0,1]]⟩]
  | 8224 => [⟨2088,133674,8224,2088,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[2,0,0,0]]⟩, ⟨2088,133674,8224,67624,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[2,0,0,1]]⟩, ⟨2091,133674,8224,2088,[[3,2,2,2],[0,0,2,2],[0,0,0,2],[2,0,0,0]]⟩, ⟨2091,133674,8224,67624,[[3,2,2,2],[0,0,2,2],[0,0,0,2],[2,0,0,1]]⟩]
  | 12320 => [⟨2088,133674,12320,2088,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[3,0,0,0]]⟩, ⟨2088,133674,12320,67624,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[3,0,0,1]]⟩, ⟨2091,133674,12320,2088,[[3,2,2,2],[0,0,2,2],[0,0,0,2],[3,0,0,0]]⟩, ⟨2091,133674,12320,67624,[[3,2,2,2],[0,0,2,2],[0,0,0,2],[3,0,0,1]]⟩]
  | 4144 => [⟨3132,134975,4144,133180,[[0,3,3,3],[0,0,3,3],[0,0,0,2],[1,0,0,2]]⟩, ⟨3132,200511,4144,3132,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[1,0,0,0]]⟩, ⟨3132,200511,4144,68668,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[1,0,0,1]]⟩, ⟨3132,200511,4144,134204,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[1,0,0,2]]⟩]
  | 8240 => [⟨3132,134975,8240,133180,[[0,3,3,3],[0,0,3,3],[0,0,0,2],[2,0,0,2]]⟩, ⟨3132,200511,8240,3132,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[2,0,0,0]]⟩, ⟨3132,200511,8240,68668,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[2,0,0,1]]⟩, ⟨3132,200511,8240,134204,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[2,0,0,2]]⟩]
  | 12336 => [⟨3132,134975,12336,133180,[[0,3,3,3],[0,0,3,3],[0,0,0,2],[3,0,0,2]]⟩, ⟨3132,200511,12336,3132,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[3,0,0,0]]⟩, ⟨3132,200511,12336,68668,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[3,0,0,1]]⟩, ⟨3132,200511,12336,134204,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[3,0,0,2]]⟩]
  | 1044 => [⟨66837,83269,1044,66837,[[1,1,1,0],[0,1,1,1],[0,0,1,1],[0,0,0,1]]⟩, ⟨66837,83301,1044,66837,[[1,1,1,2],[0,1,1,1],[0,0,1,1],[0,0,0,1]]⟩, ⟨66837,83317,1044,66837,[[1,1,1,3],[0,1,1,1],[0,0,1,1],[0,0,0,1]]⟩, ⟨66838,83269,1044,66837,[[2,1,1,0],[0,1,1,1],[0,0,1,1],[0,0,0,1]]⟩, ⟨66838,83301,1044,66837,[[2,1,1,2],[0,1,1,1],[0,0,1,1],[0,0,0,1]]⟩, ⟨66838,83317,1044,66837,[[2,1,1,3],[0,1,1,1],[0,0,1,1],[0,0,0,1]]⟩, ⟨66839,83269,1044,66837,[[3,1,1,0],[0,1,1,1],[0,0,1,1],[0,0,0,1]]⟩, ⟨66839,83301,1044,66837,[[3,1,1,2],[0,1,1,1],[0,0,1,1],[0,0,0,1]]⟩, ⟨66839,83317,1044,66837,[[3,1,1,3],[0,1,1,1],[0,0,1,1],[0,0,0,1]]⟩]
  | 2088 => [⟨133674,166538,2088,68138,[[2,2,2,0],[0,2,2,2],[0,0,2,2],[0,0,0,1]]⟩, ⟨133674,166538,2088,133674,[[2,2,2,0],[0,2,2,2],[0,0,2,2],[0,0,0,2]]⟩, ⟨133674,166554,2088,68138,[[2,2,2,1],[0,2,2,2],[0,0,2,2],[0,0,0,1]]⟩, ⟨133674,166554,2088,133674,[[2,2,2,1],[0,2,2,2],[0,0,2,2],[0,0,0,2]]⟩, ⟨133674,166586,2088,68138,[[2,2,2,3],[0,2,2,2],[0,0,2,2],[0,0,0,1]]⟩, ⟨133674,166586,2088,133674,[[2,2,2,3],[0,2,2,2],[0,0,2,2],[0,0,0,2]]⟩, ⟨133675,166538,2088,68138,[[3,2,2,0],[0,2,2,2],[0,0,2,2],[0,0,0,1]]⟩, ⟨133675,166538,2088,133674,[[3,2,2,0],[0,2,2,2],[0,0,2,2],[0,0,0,2]]⟩, ⟨133675,166554,2088,68138,[[3,2,2,1],[0,2,2,2],[0,0,2,2],[0,0,0,1]]⟩, ⟨133675,166554,2088,133674,[[3,2,2,1],[0,2,2,2],[0,0,2,2],[0,0,0,2]]⟩, ⟨133675,166586,2088,68138,[[3,2,2,3],[0,2,2,2],[0,0,2,2],[0,0,0,1]]⟩, ⟨133675,166586,2088,133674,[[3,2,2,3],[0,2,2,2],[0,0,2,2],[0,0,0,2]]⟩]
  | 3132 => [⟨200511,249807,3132,69439,[[3,3,3,0],[0,3,3,3],[0,0,3,3],[0,0,0,1]]⟩, ⟨200511,249807,3132,134975,[[3,3,3,0],[0,3,3,3],[0,0,3,3],[0,0,0,2]]⟩, ⟨200511,249807,3132,200511,[[3,3,3,0],[0,3,3,3],[0,0,3,3],[0,0,0,3]]⟩, ⟨200511,249823,3132,69439,[[3,3,3,1],[0,3,3,3],[0,0,3,3],[0,0,0,1]]⟩, ⟨200511,249823,3132,134975,[[3,3,3,1],[0,3,3,3],[0,0,3,3],[0,0,0,2]]⟩, ⟨200511,249823,3132,200511,[[3,3,3,1],[0,3,3,3],[0,0,3,3],[0,0,0,3]]⟩, ⟨200511,249839,3132,69439,[[3,3,3,2],[0,3,3,3],[0,0,3,3],[0,0,0,1]]⟩, ⟨200511,249839,3132,134975,[[3,3,3,2],[0,3,3,3],[0,0,3,3],[0,0,0,2]]⟩, ⟨200511,249839,3132,200511,[[3,3,3,2],[0,3,3,3],[0,0,3,3],[0,0,0,3]]⟩]
  | _ => []
private def byTrD33Norm (c : Nat) : List Q4 :=
  match c with
  | 20544 => [⟨86337,20544,83269,86337,[[1,0,0,0],[1,1,0,0],[1,1,1,0],[0,1,1,1]]⟩, ⟨86337,20544,83269,151873,[[1,0,0,0],[1,1,0,0],[1,1,1,0],[0,1,1,2]]⟩, ⟨86337,20544,83269,217409,[[1,0,0,0],[1,1,0,0],[1,1,1,0],[0,1,1,3]]⟩, ⟨86337,20544,91461,86337,[[1,0,0,0],[1,1,0,0],[1,1,1,0],[2,1,1,1]]⟩, ⟨86337,20544,91461,151873,[[1,0,0,0],[1,1,0,0],[1,1,1,0],[2,1,1,2]]⟩, ⟨86337,20544,91461,217409,[[1,0,0,0],[1,1,0,0],[1,1,1,0],[2,1,1,3]]⟩, ⟨86337,20544,95557,86337,[[1,0,0,0],[1,1,0,0],[1,1,1,0],[3,1,1,1]]⟩, ⟨86337,20544,95557,151873,[[1,0,0,0],[1,1,0,0],[1,1,1,0],[3,1,1,2]]⟩, ⟨86337,20544,95557,217409,[[1,0,0,0],[1,1,0,0],[1,1,1,0],[3,1,1,3]]⟩]
  | 41088 => [⟨172673,41088,166538,172674,[[1,0,0,0],[2,2,0,0],[2,2,2,0],[0,2,2,2]]⟩, ⟨172673,41088,166538,238210,[[1,0,0,0],[2,2,0,0],[2,2,2,0],[0,2,2,3]]⟩, ⟨172673,41088,170634,172674,[[1,0,0,0],[2,2,0,0],[2,2,2,0],[1,2,2,2]]⟩, ⟨172673,41088,170634,238210,[[1,0,0,0],[2,2,0,0],[2,2,2,0],[1,2,2,3]]⟩, ⟨172673,41088,178826,172674,[[1,0,0,0],[2,2,0,0],[2,2,2,0],[3,2,2,2]]⟩, ⟨172673,41088,178826,238210,[[1,0,0,0],[2,2,0,0],[2,2,2,0],[3,2,2,3]]⟩, ⟨172674,41088,166538,172674,[[2,0,0,0],[2,2,0,0],[2,2,2,0],[0,2,2,2]]⟩, ⟨172674,41088,166538,238210,[[2,0,0,0],[2,2,0,0],[2,2,2,0],[0,2,2,3]]⟩, ⟨172674,41088,170634,172674,[[2,0,0,0],[2,2,0,0],[2,2,2,0],[1,2,2,2]]⟩, ⟨172674,41088,170634,238210,[[2,0,0,0],[2,2,0,0],[2,2,2,0],[1,2,2,3]]⟩, ⟨172674,41088,178826,172674,[[2,0,0,0],[2,2,0,0],[2,2,2,0],[3,2,2,2]]⟩, ⟨172674,41088,178826,238210,[[2,0,0,0],[2,2,0,0],[2,2,2,0],[3,2,2,3]]⟩]
  | 61632 => [⟨259009,61632,249807,259011,[[1,0,0,0],[3,3,0,0],[3,3,3,0],[0,3,3,3]]⟩, ⟨259009,61632,253903,259011,[[1,0,0,0],[3,3,0,0],[3,3,3,0],[1,3,3,3]]⟩, ⟨259009,61632,257999,259011,[[1,0,0,0],[3,3,0,0],[3,3,3,0],[2,3,3,3]]⟩, ⟨259010,61632,249807,259011,[[2,0,0,0],[3,3,0,0],[3,3,3,0],[0,3,3,3]]⟩, ⟨259010,61632,253903,259011,[[2,0,0,0],[3,3,0,0],[3,3,3,0],[1,3,3,3]]⟩, ⟨259010,61632,257999,259011,[[2,0,0,0],[3,3,0,0],[3,3,3,0],[2,3,3,3]]⟩, ⟨259011,61632,249807,259011,[[3,0,0,0],[3,3,0,0],[3,3,3,0],[0,3,3,3]]⟩, ⟨259011,61632,253903,259011,[[3,0,0,0],[3,3,0,0],[3,3,3,0],[1,3,3,3]]⟩, ⟨259011,61632,257999,259011,[[3,0,0,0],[3,3,0,0],[3,3,3,0],[2,3,3,3]]⟩]
  | 4112 => [⟨20544,4112,86337,20544,[[0,0,0,1],[1,0,0,0],[1,1,0,0],[1,1,1,0]]⟩, ⟨20544,4112,86337,151616,[[0,0,0,1],[1,0,0,0],[1,1,0,0],[1,1,1,2]]⟩, ⟨20544,4112,86337,217152,[[0,0,0,1],[1,0,0,0],[1,1,0,0],[1,1,1,3]]⟩, ⟨20544,4112,151873,168000,[[0,0,0,1],[1,0,0,0],[1,1,0,0],[1,1,2,2]]⟩]
  | 8208 => [⟨41088,8208,172674,41088,[[0,0,0,1],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩, ⟨41088,8208,172674,237696,[[0,0,0,1],[2,0,0,0],[2,2,0,0],[2,2,2,3]]⟩, ⟨41089,8208,172674,41088,[[1,0,0,1],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩, ⟨41089,8208,172674,237696,[[1,0,0,1],[2,0,0,0],[2,2,0,0],[2,2,2,3]]⟩]
  | 12304 => [⟨61632,12304,259011,61632,[[0,0,0,1],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61633,12304,259011,61632,[[1,0,0,1],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61570,12304,259010,61632,[[2,0,0,1],[2,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61634,12304,259011,61632,[[2,0,0,1],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩]
  | 4128 => [⟨20544,4128,86337,20544,[[0,0,0,2],[1,0,0,0],[1,1,0,0],[1,1,1,0]]⟩, ⟨20544,4128,86337,151616,[[0,0,0,2],[1,0,0,0],[1,1,0,0],[1,1,1,2]]⟩, ⟨20544,4128,86337,217152,[[0,0,0,2],[1,0,0,0],[1,1,0,0],[1,1,1,3]]⟩, ⟨20544,4128,151873,168000,[[0,0,0,2],[1,0,0,0],[1,1,0,0],[1,1,2,2]]⟩]
  | 8224 => [⟨41088,8224,172674,41088,[[0,0,0,2],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩, ⟨41088,8224,172674,237696,[[0,0,0,2],[2,0,0,0],[2,2,0,0],[2,2,2,3]]⟩, ⟨41089,8224,172674,41088,[[1,0,0,2],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩, ⟨41089,8224,172674,237696,[[1,0,0,2],[2,0,0,0],[2,2,0,0],[2,2,2,3]]⟩]
  | 12320 => [⟨61632,12320,259011,61632,[[0,0,0,2],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61633,12320,259011,61632,[[1,0,0,2],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61570,12320,259010,61632,[[2,0,0,2],[2,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61634,12320,259011,61632,[[2,0,0,2],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩]
  | 4144 => [⟨20544,4144,86337,20544,[[0,0,0,3],[1,0,0,0],[1,1,0,0],[1,1,1,0]]⟩, ⟨20544,4144,86337,151616,[[0,0,0,3],[1,0,0,0],[1,1,0,0],[1,1,1,2]]⟩, ⟨20544,4144,86337,217152,[[0,0,0,3],[1,0,0,0],[1,1,0,0],[1,1,1,3]]⟩, ⟨20544,4144,151873,168000,[[0,0,0,3],[1,0,0,0],[1,1,0,0],[1,1,2,2]]⟩]
  | 8240 => [⟨41088,8240,172674,41088,[[0,0,0,3],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩, ⟨41088,8240,172674,237696,[[0,0,0,3],[2,0,0,0],[2,2,0,0],[2,2,2,3]]⟩, ⟨41089,8240,172674,41088,[[1,0,0,3],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩, ⟨41089,8240,172674,237696,[[1,0,0,3],[2,0,0,0],[2,2,0,0],[2,2,2,3]]⟩]
  | 12336 => [⟨61632,12336,259011,61632,[[0,0,0,3],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61633,12336,259011,61632,[[1,0,0,3],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61570,12336,259010,61632,[[2,0,0,3],[2,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61634,12336,259011,61632,[[2,0,0,3],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩]
  | 1044 => [⟨4112,1044,20544,4112,[[0,0,1,1],[0,0,0,1],[1,0,0,0],[1,1,0,0]]⟩, ⟨8208,1044,41088,8208,[[0,0,1,1],[0,0,0,1],[2,0,0,0],[2,2,0,0]]⟩, ⟨12304,1044,61632,12304,[[0,0,1,1],[0,0,0,1],[3,0,0,0],[3,3,0,0]]⟩]
  | 2088 => [⟨4128,2088,20544,4128,[[0,0,2,2],[0,0,0,2],[1,0,0,0],[1,1,0,0]]⟩, ⟨8224,2088,41088,8224,[[0,0,2,2],[0,0,0,2],[2,0,0,0],[2,2,0,0]]⟩, ⟨12320,2088,61632,12320,[[0,0,2,2],[0,0,0,2],[3,0,0,0],[3,3,0,0]]⟩]
  | 3132 => [⟨4144,3132,20544,4144,[[0,0,3,3],[0,0,0,3],[1,0,0,0],[1,1,0,0]]⟩, ⟨8240,3132,41088,8240,[[0,0,3,3],[0,0,0,3],[2,0,0,0],[2,2,0,0]]⟩, ⟨12336,3132,61632,12336,[[0,0,3,3],[0,0,0,3],[3,0,0,0],[3,3,0,0]]⟩]
  | _ => []
private def byTlD33Norm (c : Nat) : List Q4 :=
  match c with
  | 20544 => [⟨20544,4112,86337,20544,[[0,0,0,1],[1,0,0,0],[1,1,0,0],[1,1,1,0]]⟩, ⟨20544,4112,86337,151616,[[0,0,0,1],[1,0,0,0],[1,1,0,0],[1,1,1,2]]⟩, ⟨20544,4112,86337,217152,[[0,0,0,1],[1,0,0,0],[1,1,0,0],[1,1,1,3]]⟩, ⟨20544,4112,151873,168000,[[0,0,0,1],[1,0,0,0],[1,1,0,0],[1,1,2,2]]⟩, ⟨20544,4128,86337,20544,[[0,0,0,2],[1,0,0,0],[1,1,0,0],[1,1,1,0]]⟩, ⟨20544,4128,86337,151616,[[0,0,0,2],[1,0,0,0],[1,1,0,0],[1,1,1,2]]⟩, ⟨20544,4128,86337,217152,[[0,0,0,2],[1,0,0,0],[1,1,0,0],[1,1,1,3]]⟩, ⟨20544,4128,151873,168000,[[0,0,0,2],[1,0,0,0],[1,1,0,0],[1,1,2,2]]⟩, ⟨20544,4144,86337,20544,[[0,0,0,3],[1,0,0,0],[1,1,0,0],[1,1,1,0]]⟩, ⟨20544,4144,86337,151616,[[0,0,0,3],[1,0,0,0],[1,1,0,0],[1,1,1,2]]⟩, ⟨20544,4144,86337,217152,[[0,0,0,3],[1,0,0,0],[1,1,0,0],[1,1,1,3]]⟩, ⟨20544,4144,151873,168000,[[0,0,0,3],[1,0,0,0],[1,1,0,0],[1,1,2,2]]⟩]
  | 41088 => [⟨41088,8208,172674,41088,[[0,0,0,1],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩, ⟨41088,8208,172674,237696,[[0,0,0,1],[2,0,0,0],[2,2,0,0],[2,2,2,3]]⟩, ⟨41088,8224,172674,41088,[[0,0,0,2],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩, ⟨41088,8224,172674,237696,[[0,0,0,2],[2,0,0,0],[2,2,0,0],[2,2,2,3]]⟩, ⟨41088,8240,172674,41088,[[0,0,0,3],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩, ⟨41088,8240,172674,237696,[[0,0,0,3],[2,0,0,0],[2,2,0,0],[2,2,2,3]]⟩]
  | 61632 => [⟨61632,12304,259011,61632,[[0,0,0,1],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61632,12320,259011,61632,[[0,0,0,2],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩, ⟨61632,12336,259011,61632,[[0,0,0,3],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩]
  | 4112 => [⟨4112,1044,20544,4112,[[0,0,1,1],[0,0,0,1],[1,0,0,0],[1,1,0,0]]⟩]
  | 8208 => [⟨8208,1044,41088,8208,[[0,0,1,1],[0,0,0,1],[2,0,0,0],[2,2,0,0]]⟩]
  | 12304 => [⟨12304,1044,61632,12304,[[0,0,1,1],[0,0,0,1],[3,0,0,0],[3,3,0,0]]⟩]
  | 4128 => [⟨4128,2088,20544,4128,[[0,0,2,2],[0,0,0,2],[1,0,0,0],[1,1,0,0]]⟩]
  | 8224 => [⟨8224,2088,41088,8224,[[0,0,2,2],[0,0,0,2],[2,0,0,0],[2,2,0,0]]⟩]
  | 12320 => [⟨12320,2088,61632,12320,[[0,0,2,2],[0,0,0,2],[3,0,0,0],[3,3,0,0]]⟩]
  | 4144 => [⟨4144,3132,20544,4144,[[0,0,3,3],[0,0,0,3],[1,0,0,0],[1,1,0,0]]⟩, ⟨4144,134204,151616,170032,[[0,0,3,3],[0,0,0,3],[1,0,0,2],[1,1,2,2]]⟩]
  | 8240 => [⟨8240,3132,41088,8240,[[0,0,3,3],[0,0,0,3],[2,0,0,0],[2,2,0,0]]⟩]
  | 12336 => [⟨12336,3132,61632,12336,[[0,0,3,3],[0,0,0,3],[3,0,0,0],[3,3,0,0]]⟩]
  | 1044 => [⟨1044,66837,4112,1044,[[0,1,1,1],[0,0,1,1],[0,0,0,1],[1,0,0,0]]⟩, ⟨1044,66837,8208,1044,[[0,1,1,1],[0,0,1,1],[0,0,0,1],[2,0,0,0]]⟩, ⟨1044,66837,12304,1044,[[0,1,1,1],[0,0,1,1],[0,0,0,1],[3,0,0,0]]⟩]
  | 2088 => [⟨2088,133674,4128,2088,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[1,0,0,0]]⟩, ⟨2088,133674,4128,67624,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[1,0,0,1]]⟩, ⟨2088,133674,8224,2088,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[2,0,0,0]]⟩, ⟨2088,133674,8224,67624,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[2,0,0,1]]⟩, ⟨2088,133674,12320,2088,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[3,0,0,0]]⟩, ⟨2088,133674,12320,67624,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[3,0,0,1]]⟩]
  | 3132 => [⟨3132,134975,4144,133180,[[0,3,3,3],[0,0,3,3],[0,0,0,2],[1,0,0,2]]⟩, ⟨3132,134975,8240,133180,[[0,3,3,3],[0,0,3,3],[0,0,0,2],[2,0,0,2]]⟩, ⟨3132,134975,12336,133180,[[0,3,3,3],[0,0,3,3],[0,0,0,2],[3,0,0,2]]⟩, ⟨3132,200511,4144,3132,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[1,0,0,0]]⟩, ⟨3132,200511,4144,68668,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[1,0,0,1]]⟩, ⟨3132,200511,4144,134204,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[1,0,0,2]]⟩, ⟨3132,200511,8240,3132,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[2,0,0,0]]⟩, ⟨3132,200511,8240,68668,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[2,0,0,1]]⟩, ⟨3132,200511,8240,134204,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[2,0,0,2]]⟩, ⟨3132,200511,12336,3132,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[3,0,0,0]]⟩, ⟨3132,200511,12336,68668,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[3,0,0,1]]⟩, ⟨3132,200511,12336,134204,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[3,0,0,2]]⟩]
  | _ => []
private def d44D33Norm : List Q4 := [
  ⟨20544,4112,86337,20544,[[0,0,0,1],[1,0,0,0],[1,1,0,0],[1,1,1,0]]⟩,
  ⟨20544,4128,86337,20544,[[0,0,0,2],[1,0,0,0],[1,1,0,0],[1,1,1,0]]⟩,
  ⟨20544,4144,86337,20544,[[0,0,0,3],[1,0,0,0],[1,1,0,0],[1,1,1,0]]⟩,
  ⟨41088,8208,172674,41088,[[0,0,0,1],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩,
  ⟨41088,8224,172674,41088,[[0,0,0,2],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩,
  ⟨41088,8240,172674,41088,[[0,0,0,3],[2,0,0,0],[2,2,0,0],[2,2,2,0]]⟩,
  ⟨61632,12304,259011,61632,[[0,0,0,1],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩,
  ⟨61632,12320,259011,61632,[[0,0,0,2],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩,
  ⟨61632,12336,259011,61632,[[0,0,0,3],[3,0,0,0],[3,3,0,0],[3,3,3,0]]⟩,
  ⟨4112,1044,20544,4112,[[0,0,1,1],[0,0,0,1],[1,0,0,0],[1,1,0,0]]⟩,
  ⟨8208,1044,41088,8208,[[0,0,1,1],[0,0,0,1],[2,0,0,0],[2,2,0,0]]⟩,
  ⟨12304,1044,61632,12304,[[0,0,1,1],[0,0,0,1],[3,0,0,0],[3,3,0,0]]⟩,
  ⟨4128,2088,20544,4128,[[0,0,2,2],[0,0,0,2],[1,0,0,0],[1,1,0,0]]⟩,
  ⟨8224,2088,41088,8224,[[0,0,2,2],[0,0,0,2],[2,0,0,0],[2,2,0,0]]⟩,
  ⟨12320,2088,61632,12320,[[0,0,2,2],[0,0,0,2],[3,0,0,0],[3,3,0,0]]⟩,
  ⟨4144,3132,20544,4144,[[0,0,3,3],[0,0,0,3],[1,0,0,0],[1,1,0,0]]⟩,
  ⟨8240,3132,41088,8240,[[0,0,3,3],[0,0,0,3],[2,0,0,0],[2,2,0,0]]⟩,
  ⟨12336,3132,61632,12336,[[0,0,3,3],[0,0,0,3],[3,0,0,0],[3,3,0,0]]⟩,
  ⟨1044,66837,4112,1044,[[0,1,1,1],[0,0,1,1],[0,0,0,1],[1,0,0,0]]⟩,
  ⟨1044,66837,8208,1044,[[0,1,1,1],[0,0,1,1],[0,0,0,1],[2,0,0,0]]⟩,
  ⟨1044,66837,12304,1044,[[0,1,1,1],[0,0,1,1],[0,0,0,1],[3,0,0,0]]⟩,
  ⟨2088,133674,4128,2088,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[1,0,0,0]]⟩,
  ⟨2088,133674,8224,2088,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[2,0,0,0]]⟩,
  ⟨2088,133674,12320,2088,[[0,2,2,2],[0,0,2,2],[0,0,0,2],[3,0,0,0]]⟩,
  ⟨3132,200511,4144,3132,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[1,0,0,0]]⟩,
  ⟨3132,200511,8240,3132,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[2,0,0,0]]⟩,
  ⟨3132,200511,12336,3132,[[0,3,3,3],[0,0,3,3],[0,0,0,3],[3,0,0,0]]⟩
]

private def byBrD33 (c : Nat) : List Q4 :=
  let s := c % 4; (byBrD33Norm (shiftCode9 ((4 - s) % 4) c)).map (shiftQ4 s)
private def byBlD33 (c : Nat) : List Q4 :=
  let s := c % 4; (byBlD33Norm (shiftCode9 ((4 - s) % 4) c)).map (shiftQ4 s)
private def byTrD33 (c : Nat) : List Q4 :=
  let s := c % 4; (byTrD33Norm (shiftCode9 ((4 - s) % 4) c)).map (shiftQ4 s)
private def byTlD33 (c : Nat) : List Q4 :=
  let s := c % 4; (byTlD33Norm (shiftCode9 ((4 - s) % 4) c)).map (shiftQ4 s)

private def d33NormC9 : List Nat := [20544, 41088, 61632, 4112, 8208, 12304, 4128, 8224, 12320, 4144, 8240, 12336, 1044, 2088, 3132]

private def pQ4Tables (g : List (List Nat)) : Bool :=
  if !(ntR1.mem (normCode33G g 0 0) && ntR1.mem (normCode33G g 0 1) &&
       ntR1.mem (normCode33G g 1 0) && ntR1.mem (normCode33G g 1 1)) then true
  else
    let q := q4OfGrid g
    let okBr := !isD33Code (normCode33G g 1 1) ||
      let s := (4 - atG g 1 1) % 4
      (byBrD33Norm (shiftCode9 s q.br)).any (beqQ4 (shiftQ4 s q))
    let okBl := !isD33Code (normCode33G g 1 0) ||
      let s := (4 - atG g 1 0) % 4
      (byBlD33Norm (shiftCode9 s q.bl)).any (beqQ4 (shiftQ4 s q))
    let okTr := !isD33Code (normCode33G g 0 1) ||
      let s := (4 - atG g 0 1) % 4
      (byTrD33Norm (shiftCode9 s q.tr)).any (beqQ4 (shiftQ4 s q))
    let okTl := !isD33Code (normCode33G g 0 0) ||
      (byTlD33Norm q.tl).any (beqQ4 q)
    let okD44 := !(isD33Code (normCode33G g 0 0) && isD33Code (normCode33G g 0 1) &&
                   isD33Code (normCode33G g 1 0) && isD33Code (normCode33G g 1 1)) ||
      d44D33Norm.any (beqQ4 q)
    okBr && okBl && okTr && okTl && okD44

private def pD33NormC9 (c : Nat) : Bool :=
  !isD33Code c || d33NormC9.contains (4 * c)

private theorem chk_q4_tables : allNorm44 pQ4Tables = true := by decide +kernel
private theorem chk_d33NormC9 : allNorm33 (fun a1 a2 b0 b1 b2 c0 c1 c2 => pD33NormC9 (pack8 a1 a2 b0 b1 b2 c0 c1 c2)) = true := by decide +kernel

private theorem mem_of_any_beqQ4 {q : Q4} {qs : List Q4} (h : qs.any (beqQ4 q) = true) : q ∈ qs := by
  obtain ⟨q', hmem, hbeq⟩ := List.any_eq_true.mp h
  rw [beqQ4_iff] at hbeq
  subst hbeq; exact hmem

private theorem mem_d33NormC9 (v : Fin 3 → Fin 3 → Fin 4) (hv : Good v)
    (hd : IsDiag33 v) (h0 : v 0 0 = 0) : code9 v ∈ d33NormC9 := by
  have h := allNorm33_code_sound pD33NormC9 chk_d33NormC9 v hv
  have hd' : isD33Code (normCode33 v) = true := (isD33Code_iff v).mpr hd
  simp only [pD33NormC9, hd', Bool.not_true, Bool.false_or, List.contains_iff_mem] at h
  have hc : 4 * normCode33 v = code9 v := by
    unfold normCode33 code9 pack8 pack9
    simp only [h0, sub_zero, Fin.val_zero, zero_add]
  rw [← hc]; exact h

private theorem q4_tables_apply (v : Fin 4 → Fin 4 → Fin 4) (hv : Good v)
    (hr0 : ntR1.mem (normCode33 (subgrid v 0 0 (by omega) (by omega))) = true)
    (hr1 : ntR1.mem (normCode33 (subgrid v 0 1 (by omega) (by omega))) = true)
    (hr2 : ntR1.mem (normCode33 (subgrid v 1 0 (by omega) (by omega))) = true)
    (hr3 : ntR1.mem (normCode33 (subgrid v 1 1 (by omega) (by omega))) = true) :
    (IsDiag33 (subgrid v 1 1 (by omega) (by omega)) → v 1 1 = 0 →
      q4OfGrid (toGrid 4 v) ∈ byBrD33Norm (code9 (subgrid v 1 1 (by omega) (by omega)))) ∧
    (IsDiag33 (subgrid v 1 0 (by omega) (by omega)) → v 1 0 = 0 →
      q4OfGrid (toGrid 4 v) ∈ byBlD33Norm (code9 (subgrid v 1 0 (by omega) (by omega)))) ∧
    (IsDiag33 (subgrid v 0 1 (by omega) (by omega)) → v 0 1 = 0 →
      q4OfGrid (toGrid 4 v) ∈ byTrD33Norm (code9 (subgrid v 0 1 (by omega) (by omega)))) ∧
    (IsDiag33 (subgrid v 0 0 (by omega) (by omega)) → v 0 0 = 0 →
      q4OfGrid (toGrid 4 v) ∈ byTlD33Norm (code9 (subgrid v 0 0 (by omega) (by omega)))) ∧
    (IsDiag33 (subgrid v 0 0 (by omega) (by omega)) → IsDiag33 (subgrid v 0 1 (by omega) (by omega)) →
     IsDiag33 (subgrid v 1 0 (by omega) (by omega)) → IsDiag33 (subgrid v 1 1 (by omega) (by omega)) →
     v 0 0 = 0 → q4OfGrid (toGrid 4 v) ∈ d44D33Norm) := by
  let v' := shiftV (-v 0 0) v
  have hv' : Good v' := (good_shiftV _ v).mpr hv
  have h0' : v' 0 0 = 0 := by simp [v', shiftV]
  have h := allNorm44_sound pQ4Tables chk_q4_tables v' hv' h0'
  unfold pQ4Tables at h
  have hs : ∀ r c (hr : r + 3 ≤ 4) (hc : c + 3 ≤ 4),
      normCode33G (toGrid 4 v') r c = normCode33 (subgrid v r c hr hc) := fun r c hr hc => by
    rw [normCode33G_toGrid v' r c hr hc]
    exact normCode33_shift (-v 0 0) (subgrid v r c hr hc)
  rw [hs 0 0 (by omega) (by omega), hs 0 1 (by omega) (by omega),
      hs 1 0 (by omega) (by omega), hs 1 1 (by omega) (by omega)] at h
  simp only [hr0, hr1, hr2, hr3, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  have hback : shiftV (v 0 0) v' = v := by
    funext i j; simp [v', shiftV]
  refine ⟨fun hd h11 => ?_, fun hd h10 => ?_, fun hd h01 => ?_, fun hd h00 => ?_, fun d0 d1 d2 d3 h00 => ?_⟩
  · have hok := h.1.1.1.1
    have hd' : isD33Code (normCode33 (subgrid v 1 1 (by omega) (by omega))) = true := (isD33Code_iff _).mpr hd
    simp only [hd', Bool.not_true, Bool.false_or] at hok
    have hat11 : atG (toGrid 4 v') 1 1 = (v' 1 1).val := atG_toGrid v' 1 1
    have hv11' : v' 1 1 = -v 0 0 := by simp [v', shiftV, h11]
    have h4m : (4 - atG (toGrid 4 v') 1 1) % 4 = (v 0 0).val := by
      rw [hat11, fin4_neg_val, hv11', neg_neg]
    rw [h4m, q4_br, shiftCode9_code9, shiftQ4_q4OfGrid] at hok
    have hsub : shiftV (v 0 0) (subgrid v' 1 1 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
        subgrid v 1 1 (by omega) (by omega) := by
      funext i j; simp [subgrid, v', shiftV]
    rw [hsub, hback] at hok
    exact mem_of_any_beqQ4 hok
  · have hok := h.1.1.1.2
    have hd' : isD33Code (normCode33 (subgrid v 1 0 (by omega) (by omega))) = true := (isD33Code_iff _).mpr hd
    simp only [hd', Bool.not_true, Bool.false_or] at hok
    have hat10 : atG (toGrid 4 v') 1 0 = (v' 1 0).val := atG_toGrid v' 1 0
    have hv10' : v' 1 0 = -v 0 0 := by simp [v', shiftV, h10]
    have h4m : (4 - atG (toGrid 4 v') 1 0) % 4 = (v 0 0).val := by
      rw [hat10, fin4_neg_val, hv10', neg_neg]
    rw [h4m, q4_bl, shiftCode9_code9, shiftQ4_q4OfGrid] at hok
    have hsub : shiftV (v 0 0) (subgrid v' 1 0 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
        subgrid v 1 0 (by omega) (by omega) := by
      funext i j; simp [subgrid, v', shiftV]
    rw [hsub, hback] at hok
    exact mem_of_any_beqQ4 hok
  · have hok := h.1.1.2
    have hd' : isD33Code (normCode33 (subgrid v 0 1 (by omega) (by omega))) = true := (isD33Code_iff _).mpr hd
    simp only [hd', Bool.not_true, Bool.false_or] at hok
    have hat01 : atG (toGrid 4 v') 0 1 = (v' 0 1).val := atG_toGrid v' 0 1
    have hv01' : v' 0 1 = -v 0 0 := by simp [v', shiftV, h01]
    have h4m : (4 - atG (toGrid 4 v') 0 1) % 4 = (v 0 0).val := by
      rw [hat01, fin4_neg_val, hv01', neg_neg]
    rw [h4m, q4_tr, shiftCode9_code9, shiftQ4_q4OfGrid] at hok
    have hsub : shiftV (v 0 0) (subgrid v' 0 1 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
        subgrid v 0 1 (by omega) (by omega) := by
      funext i j; simp [subgrid, v', shiftV]
    rw [hsub, hback] at hok
    exact mem_of_any_beqQ4 hok
  · have hok := h.1.2
    have hd' : isD33Code (normCode33 (subgrid v 0 0 (by omega) (by omega))) = true := (isD33Code_iff _).mpr hd
    simp only [hd', Bool.not_true, Bool.false_or] at hok
    have hv'eq : v' = v := by funext i j; simp [v', shiftV, h00]
    rw [q4_tl, hv'eq] at hok
    exact mem_of_any_beqQ4 hok
  · have hok := h.2
    have hd0 : isD33Code (normCode33 (subgrid v 0 0 (by omega) (by omega))) = true := (isD33Code_iff _).mpr d0
    have hd1 : isD33Code (normCode33 (subgrid v 0 1 (by omega) (by omega))) = true := (isD33Code_iff _).mpr d1
    have hd2 : isD33Code (normCode33 (subgrid v 1 0 (by omega) (by omega))) = true := (isD33Code_iff _).mpr d2
    have hd3 : isD33Code (normCode33 (subgrid v 1 1 (by omega) (by omega))) = true := (isD33Code_iff _).mpr d3
    simp only [hd0, hd1, hd2, hd3, Bool.and_self, Bool.not_true, Bool.false_or] at hok
    have hv'eq : v' = v := by funext i j; simp [v', shiftV, h00]
    rw [hv'eq] at hok
    exact mem_of_any_beqQ4 hok

private theorem mem_byBlD33 (v : Fin 4 → Fin 4 → Fin 4) (hv : Good v)
    (hr0 : ntR1.mem (normCode33 (subgrid v 0 0 (by omega) (by omega))) = true)
    (hr1 : ntR1.mem (normCode33 (subgrid v 0 1 (by omega) (by omega))) = true)
    (hr2 : ntR1.mem (normCode33 (subgrid v 1 0 (by omega) (by omega))) = true)
    (hr3 : ntR1.mem (normCode33 (subgrid v 1 1 (by omega) (by omega))) = true)
    (hd : IsDiag33 (subgrid v 1 0 (by omega) (by omega))) :
    q4OfGrid (toGrid 4 v) ∈ byBlD33 (code9 (subgrid v 1 0 (by omega) (by omega))) := by
  let k := v 1 0
  let v' := shiftV (-k) v
  have hv' : Good v' := (good_shiftV _ v).mpr hv
  have hs : ∀ r c (hr : r + 3 ≤ 4) (hc : c + 3 ≤ 4),
      normCode33 (subgrid v' r c hr hc) = normCode33 (subgrid v r c hr hc) := fun r c hr hc =>
    normCode33_shift (-k) (subgrid v r c hr hc)
  have hd' : IsDiag33 (subgrid v' 1 0 (by omega) (by omega)) := by
    rw [← isD33Code_iff, hs 1 0 (by omega) (by omega), isD33Code_iff]; exact hd
  have h10' : v' 1 0 = 0 := by simp [v', shiftV, k]
  have hmem := (q4_tables_apply v' hv' (by rw [hs]; exact hr0) (by rw [hs]; exact hr1)
    (by rw [hs]; exact hr2) (by rw [hs]; exact hr3)).2.1 hd' h10'
  unfold byBlD33
  dsimp only
  rw [code9_mod4, show (subgrid v 1 0 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) 0 0 = k from rfl,
      fin4_neg_val, shiftCode9_code9]
  have hsub : shiftV (-k) (subgrid v 1 0 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid v' 1 0 (by omega) (by omega) := rfl
  rw [hsub]
  refine List.mem_map.mpr ⟨q4OfGrid (toGrid 4 v'), hmem, ?_⟩
  rw [shiftQ4_q4OfGrid]
  have hback : shiftV k v' = v := by funext i j; simp [v', shiftV]
  rw [hback]

private theorem mem_byTrD33 (v : Fin 4 → Fin 4 → Fin 4) (hv : Good v)
    (hr0 : ntR1.mem (normCode33 (subgrid v 0 0 (by omega) (by omega))) = true)
    (hr1 : ntR1.mem (normCode33 (subgrid v 0 1 (by omega) (by omega))) = true)
    (hr2 : ntR1.mem (normCode33 (subgrid v 1 0 (by omega) (by omega))) = true)
    (hr3 : ntR1.mem (normCode33 (subgrid v 1 1 (by omega) (by omega))) = true)
    (hd : IsDiag33 (subgrid v 0 1 (by omega) (by omega))) :
    q4OfGrid (toGrid 4 v) ∈ byTrD33 (code9 (subgrid v 0 1 (by omega) (by omega))) := by
  let k := v 0 1
  let v' := shiftV (-k) v
  have hv' : Good v' := (good_shiftV _ v).mpr hv
  have hs : ∀ r c (hr : r + 3 ≤ 4) (hc : c + 3 ≤ 4),
      normCode33 (subgrid v' r c hr hc) = normCode33 (subgrid v r c hr hc) := fun r c hr hc =>
    normCode33_shift (-k) (subgrid v r c hr hc)
  have hd' : IsDiag33 (subgrid v' 0 1 (by omega) (by omega)) := by
    rw [← isD33Code_iff, hs 0 1 (by omega) (by omega), isD33Code_iff]; exact hd
  have h01' : v' 0 1 = 0 := by simp [v', shiftV, k]
  have hmem := (q4_tables_apply v' hv' (by rw [hs]; exact hr0) (by rw [hs]; exact hr1)
    (by rw [hs]; exact hr2) (by rw [hs]; exact hr3)).2.2.1 hd' h01'
  unfold byTrD33
  dsimp only
  rw [code9_mod4, show (subgrid v 0 1 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) 0 0 = k from rfl,
      fin4_neg_val, shiftCode9_code9]
  have hsub : shiftV (-k) (subgrid v 0 1 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid v' 0 1 (by omega) (by omega) := rfl
  rw [hsub]
  refine List.mem_map.mpr ⟨q4OfGrid (toGrid 4 v'), hmem, ?_⟩
  rw [shiftQ4_q4OfGrid]
  have hback : shiftV k v' = v := by funext i j; simp [v', shiftV]
  rw [hback]

private theorem mem_byTlD33 (v : Fin 4 → Fin 4 → Fin 4) (hv : Good v)
    (hr0 : ntR1.mem (normCode33 (subgrid v 0 0 (by omega) (by omega))) = true)
    (hr1 : ntR1.mem (normCode33 (subgrid v 0 1 (by omega) (by omega))) = true)
    (hr2 : ntR1.mem (normCode33 (subgrid v 1 0 (by omega) (by omega))) = true)
    (hr3 : ntR1.mem (normCode33 (subgrid v 1 1 (by omega) (by omega))) = true)
    (hd : IsDiag33 (subgrid v 0 0 (by omega) (by omega))) :
    q4OfGrid (toGrid 4 v) ∈ byTlD33 (code9 (subgrid v 0 0 (by omega) (by omega))) := by
  let k := v 0 0
  let v' := shiftV (-k) v
  have hv' : Good v' := (good_shiftV _ v).mpr hv
  have hs : ∀ r c (hr : r + 3 ≤ 4) (hc : c + 3 ≤ 4),
      normCode33 (subgrid v' r c hr hc) = normCode33 (subgrid v r c hr hc) := fun r c hr hc =>
    normCode33_shift (-k) (subgrid v r c hr hc)
  have hd' : IsDiag33 (subgrid v' 0 0 (by omega) (by omega)) := by
    rw [← isD33Code_iff, hs 0 0 (by omega) (by omega), isD33Code_iff]; exact hd
  have h00' : v' 0 0 = 0 := by simp [v', shiftV, k]
  have hmem := (q4_tables_apply v' hv' (by rw [hs]; exact hr0) (by rw [hs]; exact hr1)
    (by rw [hs]; exact hr2) (by rw [hs]; exact hr3)).2.2.2.1 hd' h00'
  unfold byTlD33
  dsimp only
  rw [code9_mod4, show (subgrid v 0 0 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) 0 0 = k from rfl,
      fin4_neg_val, shiftCode9_code9]
  have hsub : shiftV (-k) (subgrid v 0 0 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid v' 0 0 (by omega) (by omega) := rfl
  rw [hsub]
  refine List.mem_map.mpr ⟨q4OfGrid (toGrid 4 v'), hmem, ?_⟩
  rw [shiftQ4_q4OfGrid]
  have hback : shiftV k v' = v := by funext i j; simp [v', shiftV]
  rw [hback]

-- ============================================================================
-- Generic foldl list membership + card_from_centers (for n = 6, 7, 8)
-- ============================================================================

private theorem mem_foldl_sub {α β : Type} (xs : List α) (f : List β → α → List β)
    (hmono : ∀ s a y, y ∈ s → y ∈ f s a) (init : List β) (y : β) (hy : y ∈ init) :
    y ∈ xs.foldl f init := by
  induction xs generalizing init with
  | nil => exact hy
  | cons a rest ih => exact ih (f init a) (hmono init a y hy)

private theorem mem_foldl_of_mem {α β : Type} (xs : List α) (f : List β → α → List β)
    (hmono : ∀ s a y, y ∈ s → y ∈ f s a)
    (init : List β) (a : α) (ha : a ∈ xs) (y : β) (hy : ∀ s, y ∈ f s a) :
    y ∈ xs.foldl f init := by
  induction xs generalizing init with
  | nil => cases ha
  | cons b rest ih =>
    rcases List.mem_cons.mp ha with rfl | hrest
    · exact mem_foldl_sub rest f hmono (f init a) y (hy init)
    · exact ih (f init b) hrest

private theorem mono_ite {α β : Type} (p : α → Bool) (f : List β → α → List β)
    (hf : ∀ s a y, y ∈ s → y ∈ f s a) :
    ∀ s a y, y ∈ s → y ∈ (if p a then s else f s a) := by
  intro s a y hy; split_ifs; exact hy; exact hf s a y hy

private theorem mono_cons {α β : Type} (g : α → β) :
    ∀ s a y, y ∈ s → y ∈ g a :: s :=
  fun _ _ _ hy => List.mem_cons_of_mem _ hy

private theorem mono_foldl {α β γ : Type} (xs : α → List γ) (f : α → List β → γ → List β)
    (hf : ∀ a s c y, y ∈ s → y ∈ f a s c) :
    ∀ s a y, y ∈ s → y ∈ (xs a).foldl (f a) s :=
  fun s a y hy => mem_foldl_sub (xs a) (f a) (hf a) s y hy

private def isGridOfSize (K : Nat) (g : List (List Nat)) : Bool :=
  g.length == K && g.all fun row => row.length == K && row.all fun x => x < 4

private def ofGrid (K : Nat) (g : List (List Nat)) : Fin K → Fin K → Fin 4 :=
  fun i j => ⟨atG g i.val j.val % 4, Nat.mod_lt _ (by omega)⟩

private theorem ofGrid_toGrid {K : ℕ} (v : Fin K → Fin K → Fin 4) :
    ofGrid K (toGrid K v) = v := by
  funext i j
  apply Fin.ext
  dsimp only [ofGrid]
  rw [atG_toGrid v i j, Nat.mod_eq_of_lt (v i j).isLt]

private theorem toGrid_ofGrid (K : ℕ) (g : List (List Nat)) (hg : isGridOfSize K g = true) :
    toGrid K (ofGrid K g) = g := by
  simp only [isGridOfSize, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hlen, hrows⟩ := hg
  apply List.ext_getElem
  · simp [toGrid, hlen]
  · intro i hi1 hi2
    simp only [toGrid, List.getElem_ofFn]
    have hri := hrows g[i] (List.getElem_mem hi2)
    apply List.ext_getElem
    · simp [hri.1]
    · intro j hj1 hj2
      simp only [List.getElem_ofFn, ofGrid, atG]
      have hgi : g.getD i [] = g[i] := by simp [List.getD, hi2]
      have hgj : g[i].getD j 0 = g[i][j] := by simp [List.getD, hj2]
      rw [hgi, hgj]
      exact Nat.mod_eq_of_lt (hri.2 g[i][j] (List.getElem_mem hj2))

private def isGoodG (K : Nat) (g : List (List Nat)) : Bool :=
  (List.range (K - 1)).all (fun i =>
    (List.range (K - 2)).all fun j =>
      v23B (atG g i j) (atG g i (j + 1)) (atG g i (j + 2))
           (atG g (i + 1) j) (atG g (i + 1) (j + 1)) (atG g (i + 1) (j + 2))) &&
  (List.range (K - 2)).all (fun i =>
    (List.range (K - 1)).all fun j =>
      v32B (atG g i j) (atG g i (j + 1))
           (atG g (i + 1) j) (atG g (i + 1) (j + 1))
           (atG g (i + 2) j) (atG g (i + 2) (j + 1)))

private theorem good_ofGrid_of_isGoodG (m : ℕ) (g : List (List Nat))
    (hs : isGridOfSize (m + 1) g = true) (hg : isGoodG (m + 1) g = true) :
    Good (ofGrid (m + 1) g) := by
  have hat : ∀ i j (hi : i < m + 1) (hj : j < m + 1),
      (ofGrid (m + 1) g ⟨i, hi⟩ ⟨j, hj⟩).val = atG g i j := by
    intro i j hi hj
    have h := atG_toGrid (ofGrid (m + 1) g) ⟨i, hi⟩ ⟨j, hj⟩
    rw [toGrid_ofGrid (m + 1) g hs] at h
    exact h.symm
  simp only [isGoodG, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hg
  rw [good_iff]
  refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
  · have h := hg.1 i (by omega) j (by omega)
    simpa only [hat i j (by omega) (by omega), hat i (j + 1) (by omega) (by omega),
      hat i (j + 2) (by omega) (by omega), hat (i + 1) j (by omega) (by omega),
      hat (i + 1) (j + 1) (by omega) (by omega), hat (i + 1) (j + 2) (by omega) (by omega)] using h
  · have h := hg.2 i (by omega) j (by omega)
    simpa only [hat i j (by omega) (by omega), hat i (j + 1) (by omega) (by omega),
      hat (i + 1) j (by omega) (by omega), hat (i + 1) (j + 1) (by omega) (by omega),
      hat (i + 2) j (by omega) (by omega), hat (i + 2) (j + 1) (by omega) (by omega)] using h

private def packGrid (g : List (List Nat)) : Nat :=
  g.foldl (fun acc row => row.foldl (fun a x => a * 4 + x) acc) 0

private def evalBundleAux (K : Nat) (cleanP : List (List Nat) → Bool)
    (xs : List (List (List Nat))) (acc : Nat) (ok : Bool) (t : NT) : Nat × Bool :=
  match xs with
  | [] => (acc, ok)
  | g :: rest =>
    let pk := packGrid g
    let rc := ringCountFast K g
    let gOk := !t.mem pk && isGridOfSize K g && isGoodG K g &&
      isD33Code (normCode33G g 1 1) && (atG g 1 1 == 0) && (rc == 0 || cleanP g)
    evalBundleAux K cleanP rest (acc + rc) (ok && gOk) (t.insert pk)

private def evalBundle (K : Nat) (cleanP : List (List Nat) → Bool)
    (centers : List (List (List Nat))) : Nat × Bool :=
  evalBundleAux K cleanP centers 0 true NT.e

private theorem evalBundleAux_snd_false (K : Nat) (cleanP : List (List Nat) → Bool)
    (xs : List (List (List Nat))) (acc : Nat) (t : NT) :
    (evalBundleAux K cleanP xs acc false t).2 = false := by
  induction xs generalizing acc t with
  | nil => rfl
  | cons g rest ih =>
    unfold evalBundleAux
    simp only [Bool.false_and]
    exact ih _ _

private theorem evalBundleAux_spec (K : Nat) (cleanP : List (List Nat) → Bool)
    (xs : List (List (List Nat))) (acc : Nat) (t : NT) (total : Nat)
    (h : evalBundleAux K cleanP xs acc true t = (total, true)) :
    acc + (xs.map (ringCountFast K)).sum = total ∧
    (xs.map packGrid).Nodup ∧
    (∀ g ∈ xs, t.mem (packGrid g) = false) ∧
    (∀ g ∈ xs, isGridOfSize K g = true ∧ isGoodG K g = true ∧
      isD33Code (normCode33G g 1 1) = true ∧ atG g 1 1 = 0 ∧
      (ringCountFast K g = 0 ∨ cleanP g = true)) := by
  induction xs generalizing acc t with
  | nil =>
    unfold evalBundleAux at h
    have heq := (Prod.mk.inj h).1
    refine ⟨by simp [heq], List.nodup_nil, fun _ hg => (by cases hg), fun _ hg => (by cases hg)⟩
  | cons g rest ih =>
    unfold evalBundleAux at h
    dsimp only at h
    simp only [Bool.true_and] at h
    cases hgOk : (!t.mem (packGrid g) && isGridOfSize K g && isGoodG K g &&
      isD33Code (normCode33G g 1 1) && (atG g 1 1 == 0) && (ringCountFast K g == 0 || cleanP g))
    · rw [hgOk] at h
      have hf := congr_arg Prod.snd h
      rw [evalBundleAux_snd_false] at hf
      cases hf
    · rw [hgOk] at h
      obtain ⟨hsum, hndR, hmemR, hokR⟩ := ih (acc + ringCountFast K g) (t.insert (packGrid g)) h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hgOk
      obtain ⟨⟨⟨⟨⟨htf, hsz⟩, hgd⟩, hd33⟩, h00⟩, hcl⟩ := hgOk
      refine ⟨by simp only [List.map_cons, List.sum_cons]; omega, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, hndR⟩
        obtain ⟨g', hg', hpk⟩ := List.mem_map.mp hmem
        have hf := hmemR g' hg'
        rw [hpk, NT.mem_insert_self] at hf
        cases hf
      · intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hgr
        · exact htf
        · cases htx : t.mem (packGrid g')
          · rfl
          · have hf := hmemR g' hgr
            rw [NT.mem_insert_of_mem t (packGrid g) (packGrid g') htx] at hf
            cases hf
      · intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hgr
        · exact ⟨hsz, hgd, hd33, h00, hcl⟩
        · exact hokR g' hgr

open Classical in
private theorem card_from_centers {n : ℕ} (hn : 6 ≤ n)
    (centers : List (List (List Nat))) (cleanP : List (List Nat) → Bool) (total : Nat)
    (h_bundle : evalBundle (n - 1) cleanP centers = (total, true))
    (h_comp : ∀ v : Fin (n + 1) → Fin (n + 1) → Fin 4, IsDiag hn v → v ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 →
      toGrid (n - 1) (subgrid v 1 1 (by omega) (by omega)) ∈ centers) :
    a n = 8 * total ∧
    (∀ v : Fin (n + 1) → Fin (n + 1) → Fin 4, IsDiag hn v → v ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 →
      cleanP (toGrid (n - 1) (subgrid v 1 1 (by omega) (by omega))) = true) := by
  obtain ⟨hsum_tot, hndP, _, hokAll⟩ := evalBundleAux_spec (n - 1) cleanP centers 0 NT.e total h_bundle
  rw [zero_add] at hsum_tot
  have hndC : centers.Nodup := hndP.of_map packGrid
  have hok : ∀ g ∈ centers, isGridOfSize (n - 1) g = true ∧ isGoodG (n - 1) g = true ∧
      isD33Code (normCode33G g 1 1) = true ∧ atG g 1 1 = 0 := fun g hg => by
    obtain ⟨a1, a2, a3, a4, _⟩ := hokAll g hg
    exact ⟨a1, a2, a3, a4⟩
  let m := n - 2
  have hm : 2 ≤ m := by omega
  have hnm : n - 1 = m + 1 := by omega
  have hnm3 : n + 1 = m + 3 := by omega
  let eG : (Fin (n + 1) → Fin (n + 1) → Fin 4) ≃ (Fin (m + 3) → Fin (m + 3) → Fin 4) :=
    { toFun := fun v i j => v ⟨i.val, by omega⟩ ⟨j.val, by omega⟩,
      invFun := fun v i j => v ⟨i.val, by omega⟩ ⟨j.val, by omega⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eC : (Fin (n - 1) → Fin (n - 1) → Fin 4) ≃ (Fin (m + 1) → Fin (m + 1) → Fin 4) :=
    { toFun := fun c i j => c ⟨i.val, by omega⟩ ⟨j.val, by omega⟩,
      invFun := fun c i j => c ⟨i.val, by omega⟩ ⟨j.val, by omega⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hndM : (centers.map (ofGrid (n - 1))).Nodup := by
    refine hndC.map_on fun g1 hg1 g2 hg2 heq => ?_
    have h1 := toGrid_ofGrid (n - 1) g1 (hok g1 hg1).1
    have h2 := toGrid_ofGrid (n - 1) g2 (hok g2 hg2).1
    rw [← h1, ← h2, heq]
  let sC : Finset (Fin (n - 1) → Fin (n - 1) → Fin 4) := (centers.map (ofGrid (n - 1))).toFinset
  let sV : Finset (Fin (n + 1) → Fin (n + 1) → Fin 4) :=
    Finset.univ.filter fun v => IsDiag hn v ∧ v ⟨2, by omega⟩ ⟨2, by omega⟩ = 0
  have hmap : ∀ v ∈ sV, subgrid v 1 1 (by omega) (by omega) ∈ sC := by
    intro v hv
    simp only [sV, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [sC, List.mem_toFinset, List.mem_map]
    exact ⟨toGrid (n - 1) (subgrid v 1 1 (by omega) (by omega)), h_comp v hv.1 hv.2, ofGrid_toGrid _⟩
  have hfib_card : ∀ c ∈ sC,
      (sV.filter fun v => subgrid v 1 1 (by omega) (by omega) = c).card =
      ringCountFast (n - 1) (toGrid (n - 1) c) := by
    intro c hc
    simp only [sC, List.mem_toFinset, List.mem_map] at hc
    obtain ⟨g, hg, rfl⟩ := hc
    obtain ⟨hsz, hgd, hd33, h00⟩ := hok g hg
    have htg : toGrid (n - 1) (ofGrid (n - 1) g) = g := toGrid_ofGrid (n - 1) g hsz
    have hszM : isGridOfSize (m + 1) g = true := by rwa [← hnm]
    have hgdM : isGoodG (m + 1) g = true := by rwa [← hnm]
    have hc_good : Good (eC (ofGrid (n - 1) g)) := by
      have h1 := good_ofGrid_of_isGoodG m g hszM hgdM
      have heq : eC (ofGrid (n - 1) g) = ofGrid (m + 1) g := by funext i j; rfl
      rw [heq]; exact h1
    have hc_d33 : IsDiag33 (subgrid (ofGrid (n - 1) g) 1 1 (by omega) (by omega)) := by
      rw [← isD33Code_iff, ← normCode33G_toGrid (ofGrid (n - 1) g) 1 1 (by omega) (by omega), htg]
      exact hd33
    have hc_00 : ofGrid (n - 1) g ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 := by
      apply Fin.ext
      have h := atG_toGrid (ofGrid (n - 1) g) ⟨1, by omega⟩ ⟨1, by omega⟩
      rw [htg, h00] at h
      exact h.symm
    have hrc := ringCountFast_eq hm (eC (ofGrid (n - 1) g)) hc_good (d := Classical.decPred _)
    have htg_eq : toGrid (m + 1) (eC (ofGrid (n - 1) g)) = g := by
      have heq : eC (ofGrid (n - 1) g) = ofGrid (m + 1) g := by funext i j; rfl
      rw [heq, toGrid_ofGrid (m + 1) g hszM]
    rw [htg_eq] at hrc
    have hrc_eq : ringCountFast (m + 1) g = ringCountFast (n - 1) g :=
      congr_arg (fun k => ringCountFast k g) hnm.symm
    rw [hrc_eq] at hrc
    rw [htg, ← hrc]
    have heq_good : ∀ v : Fin (n + 1) → Fin (n + 1) → Fin 4, Good (eG v) ↔ Good v := by
      intro v; simp only [good_iff, eG, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i j hi hj => h1 i j (by omega) (by omega), fun i j hi hj => h2 i j (by omega) (by omega)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun i j hi hj => h1 i j (by omega) (by omega), fun i j hi hj => h2 i j (by omega) (by omega)⟩
    have heq_sub : ∀ v : Fin (n + 1) → Fin (n + 1) → Fin 4,
        (subgrid (eG v) 1 1 (by omega) (by omega) = eC (ofGrid (n - 1) g)) ↔
        (subgrid v 1 1 (by omega) (by omega) = ofGrid (n - 1) g) := by
      intro v
      constructor
      · intro h; funext i j
        have hij := congr_fun (congr_fun h ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
        simpa only [subgrid, eG, eC, Equiv.coe_fn_mk] using hij
      · intro h; funext i j
        have hij := congr_fun (congr_fun h ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
        simpa only [subgrid, eG, eC, Equiv.coe_fn_mk] using hij
    let eFib : {v : Fin (n + 1) → Fin (n + 1) → Fin 4 // v ∈ sV.filter fun v => subgrid v 1 1 (by omega) (by omega) = ofGrid (n - 1) g} ≃
        {w : Fin (m + 3) → Fin (m + 3) → Fin 4 // Good w ∧ subgrid w 1 1 (by omega) (by omega) = eC (ofGrid (n - 1) g)} :=
      { toFun := fun x => ⟨eG x.1, by
          have hx := x.2
          simp only [sV, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨(heq_good x.1).mpr hx.1.1.1, (heq_sub x.1).mpr hx.2⟩⟩,
        invFun := fun y => ⟨eG.symm y.1, by
          have hy := y.2
          have hsub : subgrid (eG.symm y.1) 1 1 (by omega) (by omega) = ofGrid (n - 1) g :=
            (heq_sub (eG.symm y.1)).mp (by simpa only [Equiv.apply_symm_apply] using hy.2)
          have hgv : Good (eG.symm y.1) :=
            (heq_good (eG.symm y.1)).mp (by simpa only [Equiv.apply_symm_apply] using hy.1)
          have hd22 : IsDiag33 (subgrid (eG.symm y.1) 2 2 (by omega) (by omega)) := by
            have h11 : (subgrid (subgrid (eG.symm y.1) 1 1 (by omega) (by omega) : Fin (n - 1) → Fin (n - 1) → Fin 4) 1 1 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
                subgrid (eG.symm y.1) 2 2 (by omega) (by omega) := by
              funext i j; simp only [subgrid]; exact congr_arg₂ (eG.symm y.1) (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
            rw [← h11, hsub]; exact hc_d33
          have hv22 : eG.symm y.1 ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 := by
            have h11 := congr_fun (congr_fun hsub ⟨1, by omega⟩) ⟨1, by omega⟩
            simpa only [subgrid, hc_00] using h11
          simp only [sV, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨⟨hgv, hd22⟩, hv22⟩, hsub⟩⟩,
        left_inv := fun x => Subtype.ext (eG.symm_apply_apply x.1),
        right_inv := fun y => Subtype.ext (eG.apply_symm_apply y.1) }
    have hcard := Fintype.card_congr eFib
    rw [Fintype.card_coe, Fintype.card_subtype] at hcard
    rw [hcard]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum_sC : ∑ c ∈ sC, ringCountFast (n - 1) (toGrid (n - 1) c) = total := by
    rw [← hsum_tot]
    have h1 : ∑ c ∈ sC, ringCountFast (n - 1) (toGrid (n - 1) c) =
        ((centers.map (ofGrid (n - 1))).map (fun c => ringCountFast (n - 1) (toGrid (n - 1) c))).sum :=
      List.sum_toFinset _ hndM
    rw [h1, List.map_map]
    congr 1
    refine List.map_congr_left fun g hg => ?_
    simp only [Function.comp_apply, toGrid_ofGrid (n - 1) g (hok g hg).1]
  refine ⟨?_, fun v hv hv0 => ?_⟩
  · rw [a_eq_eight_mul_diag_norm hn]
    change 8 * sV.card = 8 * total
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    congr 1
    rw [← hsum_sC]
    exact Finset.sum_congr rfl hfib_card
  · have hg_mem := h_comp v hv hv0
    rcases (hokAll _ hg_mem).2.2.2.2 with hrc0 | hclean
    · exfalso
      let c0 : Fin (n - 1) → Fin (n - 1) → Fin 4 := subgrid v 1 1 (by omega) (by omega)
      have hc_mem : c0 ∈ sC := by
        simp only [sC, List.mem_toFinset, List.mem_map]
        exact ⟨toGrid (n - 1) c0, hg_mem, ofGrid_toGrid _⟩
      have hfc := hfib_card c0 hc_mem
      rw [hrc0] at hfc
      have hv_mem : v ∈ sV.filter fun w => subgrid w 1 1 (by omega) (by omega) = c0 := by
        rw [Finset.mem_filter]
        refine ⟨?_, rfl⟩
        simp only [sV, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hv, hv0⟩
      have hpos := Finset.card_pos.mpr ⟨v, hv_mem⟩
      omega
    · exact hclean

-- ============================================================================
-- Exact a_6 = 484704, hasCleanStripes_6, a_7 = 3270240, hasCleanStripes_7
-- ============================================================================

private def centers5 : List (List (List Nat)) :=
  d33NormC9.foldl (fun acc c =>
    let brs := byBrD33Norm c
    let bls := byBlD33Norm c
    let trs := byTrD33Norm c
    let tls := byTlD33Norm c
    brs.foldl (fun s1 qUL =>
      bls.foldl (fun s2 qUR =>
        if qUR.tl != qUL.tr then s2 else
        trs.foldl (fun s3 qLL =>
          if qLL.tl != qUL.bl then s3 else
          tls.foldl (fun s4 qLR =>
            if qLR.tr != qUR.br || qLR.bl != qLL.br then s4 else
            [ [atG qUL.g 0 0, atG qUL.g 0 1, atG qUL.g 0 2, atG qUL.g 0 3, atG qUR.g 0 3],
              [atG qUL.g 1 0, atG qUL.g 1 1, atG qUL.g 1 2, atG qUL.g 1 3, atG qUR.g 1 3],
              [atG qUL.g 2 0, atG qUL.g 2 1, atG qUL.g 2 2, atG qUL.g 2 3, atG qUR.g 2 3],
              [atG qUL.g 3 0, atG qUL.g 3 1, atG qUL.g 3 2, atG qUL.g 3 3, atG qUR.g 3 3],
              [atG qLL.g 3 0, atG qLL.g 3 1, atG qLL.g 3 2, atG qLL.g 3 3, atG qLR.g 3 3] ] :: s4
          ) s3
        ) s2
      ) s1
    ) acc
  ) []

private def clean5 (g : List (List Nat)) : Bool :=
  isD33Code (normCode33G g 0 2) && isD33Code (normCode33G g 2 0)

private theorem chk_centers5 : evalBundle 5 clean5 centers5 = (60588, true) := by decide +kernel

private theorem centers5_complete (v : Fin 7 → Fin 7 → Fin 4) (hv : IsDiag (by omega : 6 ≤ 6) v)
    (hv0 : v ⟨2, by omega⟩ ⟨2, by omega⟩ = 0) :
    toGrid 5 (subgrid v 1 1 (by omega) (by omega)) ∈ centers5 := by
  have hR1 : ∀ r c (hr1 : 1 ≤ r) (hr2 : r + 4 ≤ 7) (hc1 : 1 ≤ c) (hc2 : c + 4 ≤ 7),
      ntR1.mem (normCode33 (subgrid v r c (by omega) (by omega))) = true :=
    fun r c hr1 hr2 hc1 hc2 => sub33_in_R1 v hv.1 r c hr1 hr2 hc1 hc2
  have hR1_sub : ∀ (r c dr dc : ℕ) (hr : r + 4 ≤ 7) (hc : c + 4 ≤ 7)
      (hdr : dr + 3 ≤ 4) (hdc : dc + 3 ≤ 4) (h1 : 1 ≤ r + dr) (h2 : r + dr + 4 ≤ 7)
      (h3 : 1 ≤ c + dc) (h4 : c + dc + 4 ≤ 7),
      ntR1.mem (normCode33 (subgrid (subgrid v r c hr hc) dr dc hdr hdc)) = true := by
    intro r c dr dc hr hc hdr hdc h1 h2 h3 h4
    rw [subgrid_subgrid]; exact hR1 (r + dr) (c + dc) h1 h2 h3 h4
  have hc22 : code9 (subgrid v 2 2 (by omega) (by omega)) ∈ d33NormC9 :=
    mem_d33NormC9 (subgrid v 2 2 (by omega) (by omega)) (good_subgrid v hv.1 2 2 (by omega) (by omega)) hv.2 hv0
  let qUL := q4OfGrid (toGrid 4 (subgrid v 1 1 (by omega) (by omega)))
  let qUR := q4OfGrid (toGrid 4 (subgrid v 1 2 (by omega) (by omega)))
  let qLL := q4OfGrid (toGrid 4 (subgrid v 2 1 (by omega) (by omega)))
  let qLR := q4OfGrid (toGrid 4 (subgrid v 2 2 (by omega) (by omega)))
  have hUL : qUL ∈ byBrD33Norm (code9 (subgrid v 2 2 (by omega) (by omega))) := by
    have h := (q4_tables_apply (subgrid v 1 1 (by omega) (by omega)) (good_subgrid v hv.1 1 1 (by omega) (by omega))
      (hR1_sub 1 1 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 1 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 1 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 1 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))).1
    rw [subgrid_subgrid] at h
    exact h hv.2 hv0
  have hUR : qUR ∈ byBlD33Norm (code9 (subgrid v 2 2 (by omega) (by omega))) := by
    have h := (q4_tables_apply (subgrid v 1 2 (by omega) (by omega)) (good_subgrid v hv.1 1 2 (by omega) (by omega))
      (hR1_sub 1 2 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 2 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 2 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 2 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))).2.1
    rw [subgrid_subgrid] at h
    exact h hv.2 hv0
  have hLL : qLL ∈ byTrD33Norm (code9 (subgrid v 2 2 (by omega) (by omega))) := by
    have h := (q4_tables_apply (subgrid v 2 1 (by omega) (by omega)) (good_subgrid v hv.1 2 1 (by omega) (by omega))
      (hR1_sub 2 1 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 1 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 1 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 1 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))).2.2.1
    rw [subgrid_subgrid] at h
    exact h hv.2 hv0
  have hLR : qLR ∈ byTlD33Norm (code9 (subgrid v 2 2 (by omega) (by omega))) := by
    have h := (q4_tables_apply (subgrid v 2 2 (by omega) (by omega)) (good_subgrid v hv.1 2 2 (by omega) (by omega))
      (hR1_sub 2 2 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 2 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 2 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 2 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))).2.2.2.1
    rw [subgrid_subgrid] at h
    exact h hv.2 hv0
  have hm1 : qUR.tl = qUL.tr := by dsimp only [qUR, qUL]; rw [q4_tl, q4_tr]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl
  have hm2 : qLL.tl = qUL.bl := by dsimp only [qLL, qUL]; rw [q4_tl, q4_bl]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl
  have hm3 : qLR.tr = qUR.br := by dsimp only [qLR, qUR]; rw [q4_tr, q4_br]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl
  have hm4 : qLR.bl = qLL.br := by dsimp only [qLR, qLL]; rw [q4_bl, q4_br]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl
  have hg5 : [ [atG qUL.g 0 0, atG qUL.g 0 1, atG qUL.g 0 2, atG qUL.g 0 3, atG qUR.g 0 3],
               [atG qUL.g 1 0, atG qUL.g 1 1, atG qUL.g 1 2, atG qUL.g 1 3, atG qUR.g 1 3],
               [atG qUL.g 2 0, atG qUL.g 2 1, atG qUL.g 2 2, atG qUL.g 2 3, atG qUR.g 2 3],
               [atG qUL.g 3 0, atG qUL.g 3 1, atG qUL.g 3 2, atG qUL.g 3 3, atG qUR.g 3 3],
               [atG qLL.g 3 0, atG qLL.g 3 1, atG qLL.g 3 2, atG qLL.g 3 3, atG qLR.g 3 3] ] =
      toGrid 5 (subgrid v 1 1 (by omega) (by omega)) := by
    have ha : ∀ (r c dr dc : ℕ) (hr : r + 4 ≤ 7) (hc : c + 4 ≤ 7) (hdr : dr < 4) (hdc : dc < 4),
        atG (toGrid 4 (subgrid v r c hr hc)) dr dc = (v ⟨r + dr, by omega⟩ ⟨c + dc, by omega⟩).val :=
      fun r c dr dc hr hc hdr hdc => atG_toGrid (subgrid v r c hr hc) ⟨dr, hdr⟩ ⟨dc, hdc⟩
    dsimp only [qUL, qUR, qLL, qLR, q4OfGrid]
    rw [ha 1 1 0 0 _ _ (by omega) (by omega), ha 1 1 0 1 _ _ (by omega) (by omega),
        ha 1 1 0 2 _ _ (by omega) (by omega), ha 1 1 0 3 _ _ (by omega) (by omega),
        ha 1 2 0 3 _ _ (by omega) (by omega), ha 1 1 1 0 _ _ (by omega) (by omega),
        ha 1 1 1 1 _ _ (by omega) (by omega), ha 1 1 1 2 _ _ (by omega) (by omega),
        ha 1 1 1 3 _ _ (by omega) (by omega), ha 1 2 1 3 _ _ (by omega) (by omega),
        ha 1 1 2 0 _ _ (by omega) (by omega), ha 1 1 2 1 _ _ (by omega) (by omega),
        ha 1 1 2 2 _ _ (by omega) (by omega), ha 1 1 2 3 _ _ (by omega) (by omega),
        ha 1 2 2 3 _ _ (by omega) (by omega), ha 1 1 3 0 _ _ (by omega) (by omega),
        ha 1 1 3 1 _ _ (by omega) (by omega), ha 1 1 3 2 _ _ (by omega) (by omega),
        ha 1 1 3 3 _ _ (by omega) (by omega), ha 1 2 3 3 _ _ (by omega) (by omega),
        ha 2 1 3 0 _ _ (by omega) (by omega), ha 2 1 3 1 _ _ (by omega) (by omega),
        ha 2 1 3 2 _ _ (by omega) (by omega), ha 2 1 3 3 _ _ (by omega) (by omega),
        ha 2 2 3 3 _ _ (by omega) (by omega)]
    simp only [toGrid, List.ofFn_succ, List.ofFn_zero, subgrid]
    rfl
  unfold centers5
  refine mem_foldl_of_mem d33NormC9 _
    (mono_foldl _ _ fun _ => mono_foldl _ _ fun _ =>
      mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_cons _))))
    [] (code9 (subgrid v 2 2 (by omega) (by omega))) hc22 _ fun s0 => ?_
  refine mem_foldl_of_mem _ _
    (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_cons _))))
    s0 qUL hUL _ fun s1 => ?_
  refine mem_foldl_of_mem _ _
    (mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_cons _))))
    s1 qUR hUR _ fun s2 => ?_
  rw [if_neg (by simp [hm1])]
  refine mem_foldl_of_mem _ _
    (mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_cons _)))
    s2 qLL hLL _ fun s3 => ?_
  rw [if_neg (by simp [hm2])]
  refine mem_foldl_of_mem _ _
    (mono_ite _ _ (mono_cons _))
    s3 qLR hLR _ fun s4 => ?_
  rw [if_neg (by simp [hm3, hm4]), hg5]
  exact List.mem_cons.mpr (Or.inl rfl)

private theorem a_6_and_clean :
    a 6 = 484704 ∧ (∀ v : Fin 7 → Fin 7 → Fin 4, IsDiag (by omega : 6 ≤ 6) v → HasCleanStripes v) := by
  have h := card_from_centers (n := 6) (by omega) centers5 clean5 60588 chk_centers5 centers5_complete
  refine ⟨by rw [h.1], fun v hv => ?_⟩
  let v' := shiftV (-v ⟨2, by omega⟩ ⟨2, by omega⟩) v
  have hv' : IsDiag (by omega : 6 ≤ 6) v' := (isDiag_shiftV (by omega) _ v).mpr hv
  have hv0' : v' ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 := by simp [v', shiftV]
  have hcl := h.2 v' hv' hv0'
  simp only [clean5, Bool.and_eq_true] at hcl
  intro i j hi1 hi2 hj1 hj2 htl hbr
  have hcases : (i = 2 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hv.2
  · have h1 := hcl.1
    rw [normCode33G_toGrid (subgrid v' 1 1 (by omega) (by omega)) 0 2 (by omega) (by omega)] at h1
    rw [← isD33Code_iff]
    have heq : (subgrid (subgrid v' 1 1 (by omega) (by omega) : Fin 5 → Fin 5 → Fin 4) 0 2 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
        shiftV (-v ⟨2, by omega⟩ ⟨2, by omega⟩) (subgrid v 1 3 (by omega) (by omega)) := by
      funext a b; simp only [subgrid, v', shiftV]; congr 1
      exact congr_arg₂ v (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    rw [heq, normCode33_shift] at h1; exact h1
  · have h2 := hcl.2
    rw [normCode33G_toGrid (subgrid v' 1 1 (by omega) (by omega)) 2 0 (by omega) (by omega)] at h2
    rw [← isD33Code_iff]
    have heq : (subgrid (subgrid v' 1 1 (by omega) (by omega) : Fin 5 → Fin 5 → Fin 4) 2 0 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
        shiftV (-v ⟨2, by omega⟩ ⟨2, by omega⟩) (subgrid v 3 1 (by omega) (by omega)) := by
      funext a b; simp only [subgrid, v', shiftV]; congr 1
      exact congr_arg₂ v (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    rw [heq, normCode33_shift] at h2; exact h2

private theorem a_6 : a 6 = 484704 := a_6_and_clean.1
private theorem hasCleanStripes_6 : ∀ v : Fin 7 → Fin 7 → Fin 4, IsDiag (by omega : 6 ≤ 6) v → HasCleanStripes v :=
  a_6_and_clean.2

private def centers6 : List (List (List Nat)) :=
  d44D33Norm.foldl (fun acc qC =>
    let c00 := qC.tl; let c01 := qC.tr; let c10 := qC.bl; let c11 := qC.br
    let uls := byBrD33Norm c00
    let tms := (byBlD33Norm c00).filter fun q => q.br == c01
    let lms := (byTrD33Norm c00).filter fun q => q.br == c10
    let lrs := byTlD33 c11
    let rms := (byTlD33 c01).filter fun q => q.bl == c11
    let bms := (byTlD33 c10).filter fun q => q.tr == c11
    let urs := byBlD33 c01
    let lls := byTrD33 c10
    uls.foldl (fun s1 qUL =>
      tms.foldl (fun s2 qTM =>
        if qTM.tl != qUL.tr then s2 else
        lms.foldl (fun s3 qLM =>
          if qLM.tl != qUL.bl then s3 else
          lrs.foldl (fun s4 qLR =>
            rms.foldl (fun s5 qRM =>
              if qRM.br != qLR.tr then s5 else
              urs.foldl (fun s6 qUR =>
                if qUR.tl != qTM.tr || qUR.br != qRM.tr then s6 else
                bms.foldl (fun s7 qBM =>
                  if qBM.br != qLR.bl then s7 else
                  lls.foldl (fun s8 qLL =>
                    if qLL.tl != qLM.bl || qLL.br != qBM.bl then s8 else
                    [ [atG qUL.g 0 0, atG qUL.g 0 1, atG qUL.g 0 2, atG qUL.g 0 3, atG qTM.g 0 3, atG qUR.g 0 3],
                      [atG qUL.g 1 0, atG qUL.g 1 1, atG qUL.g 1 2, atG qUL.g 1 3, atG qTM.g 1 3, atG qUR.g 1 3],
                      [atG qUL.g 2 0, atG qUL.g 2 1, atG qUL.g 2 2, atG qUL.g 2 3, atG qTM.g 2 3, atG qUR.g 2 3],
                      [atG qUL.g 3 0, atG qUL.g 3 1, atG qUL.g 3 2, atG qUL.g 3 3, atG qTM.g 3 3, atG qUR.g 3 3],
                      [atG qLM.g 3 0, atG qLM.g 3 1, atG qLM.g 3 2, atG qLM.g 3 3, atG qLR.g 2 2, atG qLR.g 2 3],
                      [atG qLL.g 3 0, atG qLL.g 3 1, atG qLL.g 3 2, atG qLL.g 3 3, atG qLR.g 3 2, atG qLR.g 3 3] ] :: s8
                  ) s7
                ) s6
              ) s5
            ) s4
          ) s3
        ) s2
      ) s1
    ) acc
  ) []

private def clean6 (g : List (List Nat)) : Bool :=
  isD33Code (normCode33G g 0 2) && isD33Code (normCode33G g 0 3) && isD33Code (normCode33G g 1 3) &&
  isD33Code (normCode33G g 3 1) && isD33Code (normCode33G g 3 0) && isD33Code (normCode33G g 2 0)

private theorem chk_centers6 : evalBundle 6 clean6 centers6 = (408780, true) := by decide +kernel

private theorem centers6_complete (v : Fin 8 → Fin 8 → Fin 4) (hv : IsDiag (by omega : 6 ≤ 7) v)
    (hv0 : v ⟨2, by omega⟩ ⟨2, by omega⟩ = 0) :
    toGrid 6 (subgrid v 1 1 (by omega) (by omega)) ∈ centers6 := by
  have hR1_sub : ∀ (r c dr dc : ℕ) (hr : r + 4 ≤ 8) (hc : c + 4 ≤ 8)
      (hdr : dr + 3 ≤ 4) (hdc : dc + 3 ≤ 4) (h1 : 1 ≤ r + dr) (h2 : r + dr + 4 ≤ 8)
      (h3 : 1 ≤ c + dc) (h4 : c + dc + 4 ≤ 8),
      ntR1.mem (normCode33 (subgrid (subgrid v r c hr hc) dr dc hdr hdc)) = true := by
    intro r c dr dc hr hc hdr hdc h1 h2 h3 h4
    rw [subgrid_subgrid]; exact sub33_in_R1 v hv.1 (r + dr) (c + dc) h1 h2 h3 h4
  have hpad : ∀ r c (hr1 : 2 ≤ r) (hr2 : r + 5 ≤ 8) (hc1 : 2 ≤ c) (hc2 : c + 5 ≤ 8),
      IsDiag33 (subgrid v r c (by omega) (by omega)) :=
    fun r c hr1 hr2 hc1 hc2 => diag_all_pad2 (by omega) v hv r c hr1 hr2 hc1 hc2
  let qC  := q4OfGrid (toGrid 4 (subgrid v 2 2 (by omega) (by omega)))
  let qUL := q4OfGrid (toGrid 4 (subgrid v 1 1 (by omega) (by omega)))
  let qTM := q4OfGrid (toGrid 4 (subgrid v 1 2 (by omega) (by omega)))
  let qLM := q4OfGrid (toGrid 4 (subgrid v 2 1 (by omega) (by omega)))
  let qLR := q4OfGrid (toGrid 4 (subgrid v 3 3 (by omega) (by omega)))
  let qRM := q4OfGrid (toGrid 4 (subgrid v 2 3 (by omega) (by omega)))
  let qUR := q4OfGrid (toGrid 4 (subgrid v 1 3 (by omega) (by omega)))
  let qBM := q4OfGrid (toGrid 4 (subgrid v 3 2 (by omega) (by omega)))
  let qLL := q4OfGrid (toGrid 4 (subgrid v 3 1 (by omega) (by omega)))
  have hqC : qC ∈ d44D33Norm := by
    have h := (q4_tables_apply (subgrid v 2 2 (by omega) (by omega)) (good_subgrid v hv.1 2 2 (by omega) (by omega))
      (hR1_sub 2 2 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 2 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 2 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 2 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))).2.2.2.2
    simp only [subgrid_subgrid] at h
    exact h (hpad 2 2 (by omega) (by omega) (by omega) (by omega))
            (hpad 2 3 (by omega) (by omega) (by omega) (by omega))
            (hpad 3 2 (by omega) (by omega) (by omega) (by omega))
            (hpad 3 3 (by omega) (by omega) (by omega) (by omega)) hv0
  have hUL : qUL ∈ byBrD33Norm qC.tl := by
    have h := (q4_tables_apply (subgrid v 1 1 (by omega) (by omega)) (good_subgrid v hv.1 1 1 (by omega) (by omega))
      (hR1_sub 1 1 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 1 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 1 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 1 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))).1
    dsimp only [qC]; rw [q4_tl, subgrid_subgrid]; rw [subgrid_subgrid] at h
    exact h (hpad 2 2 (by omega) (by omega) (by omega) (by omega)) hv0
  have hTM : qTM ∈ (byBlD33Norm qC.tl).filter fun q => q.br == qC.tr := by
    refine List.mem_filter.mpr ⟨?_, beq_iff_eq.mpr (by dsimp only [qTM, qC]; rw [q4_br, q4_tr]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl)⟩
    have h := (q4_tables_apply (subgrid v 1 2 (by omega) (by omega)) (good_subgrid v hv.1 1 2 (by omega) (by omega))
      (hR1_sub 1 2 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 2 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 2 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 2 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))).2.1
    dsimp only [qC]; rw [q4_tl, subgrid_subgrid]; rw [subgrid_subgrid] at h
    exact h (hpad 2 2 (by omega) (by omega) (by omega) (by omega)) hv0
  have hLM : qLM ∈ (byTrD33Norm qC.tl).filter fun q => q.br == qC.bl := by
    refine List.mem_filter.mpr ⟨?_, beq_iff_eq.mpr (by dsimp only [qLM, qC]; rw [q4_br, q4_bl]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl)⟩
    have h := (q4_tables_apply (subgrid v 2 1 (by omega) (by omega)) (good_subgrid v hv.1 2 1 (by omega) (by omega))
      (hR1_sub 2 1 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 1 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 1 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 1 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))).2.2.1
    dsimp only [qC]; rw [q4_tl, subgrid_subgrid]; rw [subgrid_subgrid] at h
    exact h (hpad 2 2 (by omega) (by omega) (by omega) (by omega)) hv0
  have hLR : qLR ∈ byTlD33 qC.br := by
    have h := mem_byTlD33 (subgrid v 3 3 (by omega) (by omega)) (good_subgrid v hv.1 3 3 (by omega) (by omega))
      (hR1_sub 3 3 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 3 3 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 3 3 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 3 3 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (by rw [subgrid_subgrid]; exact hpad 3 3 (by omega) (by omega) (by omega) (by omega))
    dsimp only [qC]; rw [q4_br, subgrid_subgrid]; rw [subgrid_subgrid] at h; exact h
  have hRM : qRM ∈ (byTlD33 qC.tr).filter fun q => q.bl == qC.br := by
    refine List.mem_filter.mpr ⟨?_, beq_iff_eq.mpr (by dsimp only [qRM, qC]; rw [q4_bl, q4_br]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl)⟩
    have h := mem_byTlD33 (subgrid v 2 3 (by omega) (by omega)) (good_subgrid v hv.1 2 3 (by omega) (by omega))
      (hR1_sub 2 3 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 3 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 3 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 3 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (by rw [subgrid_subgrid]; exact hpad 2 3 (by omega) (by omega) (by omega) (by omega))
    dsimp only [qC]; rw [q4_tr, subgrid_subgrid]; rw [subgrid_subgrid] at h; exact h
  have hUR : qUR ∈ byBlD33 qC.tr := by
    have h := mem_byBlD33 (subgrid v 1 3 (by omega) (by omega)) (good_subgrid v hv.1 1 3 (by omega) (by omega))
      (hR1_sub 1 3 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 3 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 3 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 3 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (by rw [subgrid_subgrid]; exact hpad 2 3 (by omega) (by omega) (by omega) (by omega))
    dsimp only [qC]; rw [q4_tr, subgrid_subgrid]; rw [subgrid_subgrid] at h; exact h
  have hBM : qBM ∈ (byTlD33 qC.bl).filter fun q => q.tr == qC.br := by
    refine List.mem_filter.mpr ⟨?_, beq_iff_eq.mpr (by dsimp only [qBM, qC]; rw [q4_tr, q4_br]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl)⟩
    have h := mem_byTlD33 (subgrid v 3 2 (by omega) (by omega)) (good_subgrid v hv.1 3 2 (by omega) (by omega))
      (hR1_sub 3 2 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 3 2 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 3 2 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 3 2 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (by rw [subgrid_subgrid]; exact hpad 3 2 (by omega) (by omega) (by omega) (by omega))
    dsimp only [qC]; rw [q4_bl, subgrid_subgrid]; rw [subgrid_subgrid] at h; exact h
  have hLL : qLL ∈ byTrD33 qC.bl := by
    have h := mem_byTrD33 (subgrid v 3 1 (by omega) (by omega)) (good_subgrid v hv.1 3 1 (by omega) (by omega))
      (hR1_sub 3 1 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 3 1 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 3 1 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 3 1 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (by rw [subgrid_subgrid]; exact hpad 3 2 (by omega) (by omega) (by omega) (by omega))
    dsimp only [qC]; rw [q4_bl, subgrid_subgrid]; rw [subgrid_subgrid] at h; exact h
  have hg6 : [ [atG qUL.g 0 0, atG qUL.g 0 1, atG qUL.g 0 2, atG qUL.g 0 3, atG qTM.g 0 3, atG qUR.g 0 3],
               [atG qUL.g 1 0, atG qUL.g 1 1, atG qUL.g 1 2, atG qUL.g 1 3, atG qTM.g 1 3, atG qUR.g 1 3],
               [atG qUL.g 2 0, atG qUL.g 2 1, atG qUL.g 2 2, atG qUL.g 2 3, atG qTM.g 2 3, atG qUR.g 2 3],
               [atG qUL.g 3 0, atG qUL.g 3 1, atG qUL.g 3 2, atG qUL.g 3 3, atG qTM.g 3 3, atG qUR.g 3 3],
               [atG qLM.g 3 0, atG qLM.g 3 1, atG qLM.g 3 2, atG qLM.g 3 3, atG qLR.g 2 2, atG qLR.g 2 3],
               [atG qLL.g 3 0, atG qLL.g 3 1, atG qLL.g 3 2, atG qLL.g 3 3, atG qLR.g 3 2, atG qLR.g 3 3] ] =
      toGrid 6 (subgrid v 1 1 (by omega) (by omega)) := by
    have ha : ∀ (r c dr dc : ℕ) (hr : r + 4 ≤ 8) (hc : c + 4 ≤ 8) (hdr : dr < 4) (hdc : dc < 4),
        atG (toGrid 4 (subgrid v r c hr hc)) dr dc = (v ⟨r + dr, by omega⟩ ⟨c + dc, by omega⟩).val :=
      fun r c dr dc hr hc hdr hdc => atG_toGrid (subgrid v r c hr hc) ⟨dr, hdr⟩ ⟨dc, hdc⟩
    dsimp only [qUL, qTM, qUR, qLM, qLR, qLL, q4OfGrid]
    rw [ha 1 1 0 0 _ _ (by omega) (by omega), ha 1 1 0 1 _ _ (by omega) (by omega),
        ha 1 1 0 2 _ _ (by omega) (by omega), ha 1 1 0 3 _ _ (by omega) (by omega),
        ha 1 2 0 3 _ _ (by omega) (by omega), ha 1 3 0 3 _ _ (by omega) (by omega),
        ha 1 1 1 0 _ _ (by omega) (by omega), ha 1 1 1 1 _ _ (by omega) (by omega),
        ha 1 1 1 2 _ _ (by omega) (by omega), ha 1 1 1 3 _ _ (by omega) (by omega),
        ha 1 2 1 3 _ _ (by omega) (by omega), ha 1 3 1 3 _ _ (by omega) (by omega),
        ha 1 1 2 0 _ _ (by omega) (by omega), ha 1 1 2 1 _ _ (by omega) (by omega),
        ha 1 1 2 2 _ _ (by omega) (by omega), ha 1 1 2 3 _ _ (by omega) (by omega),
        ha 1 2 2 3 _ _ (by omega) (by omega), ha 1 3 2 3 _ _ (by omega) (by omega),
        ha 1 1 3 0 _ _ (by omega) (by omega), ha 1 1 3 1 _ _ (by omega) (by omega),
        ha 1 1 3 2 _ _ (by omega) (by omega), ha 1 1 3 3 _ _ (by omega) (by omega),
        ha 1 2 3 3 _ _ (by omega) (by omega), ha 1 3 3 3 _ _ (by omega) (by omega),
        ha 2 1 3 0 _ _ (by omega) (by omega), ha 2 1 3 1 _ _ (by omega) (by omega),
        ha 2 1 3 2 _ _ (by omega) (by omega), ha 2 1 3 3 _ _ (by omega) (by omega),
        ha 3 3 2 2 _ _ (by omega) (by omega), ha 3 3 2 3 _ _ (by omega) (by omega),
        ha 3 1 3 0 _ _ (by omega) (by omega), ha 3 1 3 1 _ _ (by omega) (by omega),
        ha 3 1 3 2 _ _ (by omega) (by omega), ha 3 1 3 3 _ _ (by omega) (by omega),
        ha 3 3 3 2 _ _ (by omega) (by omega), ha 3 3 3 3 _ _ (by omega) (by omega)]
    simp only [toGrid, List.ofFn_succ, List.ofFn_zero, subgrid]
    rfl
  have eq1 : qTM.tl = qUL.tr := by dsimp only [qTM, qUL]; rw [q4_tl, q4_tr]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl
  have eq2 : qLM.tl = qUL.bl := by dsimp only [qLM, qUL]; rw [q4_tl, q4_bl]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl
  have eq3 : qRM.br = qLR.tr := by dsimp only [qRM, qLR]; rw [q4_br, q4_tr]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl
  have eq4 : qUR.tl = qTM.tr := by dsimp only [qUR, qTM]; rw [q4_tl, q4_tr]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl
  have eq5 : qUR.br = qRM.tr := by dsimp only [qUR, qRM]; rw [q4_br, q4_tr]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl
  have eq6 : qBM.br = qLR.bl := by dsimp only [qBM, qLR]; rw [q4_br, q4_bl]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl
  have eq7 : qLL.tl = qLM.bl := by dsimp only [qLL, qLM]; rw [q4_tl, q4_bl]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl
  have eq8 : qLL.br = qBM.bl := by dsimp only [qLL, qBM]; rw [q4_br, q4_bl]; exact code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl
  unfold centers6
  refine mem_foldl_of_mem d44D33Norm _
    (mono_foldl _ _ fun _ => mono_foldl _ _ fun _ =>
      mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ =>
        mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ =>
          mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_cons _)))))))
    [] qC hqC _ fun s0 => ?_
  refine mem_foldl_of_mem _ _
    (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ =>
      mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ =>
        mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_cons _)))))))
    s0 qUL hUL _ fun s1 => ?_
  refine mem_foldl_of_mem _ _
    (mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ =>
      mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ =>
        mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_cons _)))))))
    s1 qTM hTM _ fun s2 => ?_
  rw [if_neg (by simp [eq1])]
  refine mem_foldl_of_mem _ _
    (mono_ite _ _ (mono_foldl _ _ fun _ => mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ =>
      mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_cons _))))))
    s2 qLM hLM _ fun s3 => ?_
  rw [if_neg (by simp [eq2])]
  refine mem_foldl_of_mem _ _
    (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ =>
      mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_cons _)))))
    s3 qLR hLR _ fun s4 => ?_
  refine mem_foldl_of_mem _ _
    (mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_cons _)))))
    s4 qRM hRM _ fun s5 => ?_
  rw [if_neg (by simp [eq3])]
  refine mem_foldl_of_mem _ _
    (mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_cons _))))
    s5 qUR hUR _ fun s6 => ?_
  rw [if_neg (by simp [eq4, eq5])]
  refine mem_foldl_of_mem _ _
    (mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_cons _)))
    s6 qBM hBM _ fun s7 => ?_
  rw [if_neg (by simp [eq6])]
  refine mem_foldl_of_mem _ _
    (mono_ite _ _ (mono_cons _))
    s7 qLL hLL _ fun s8 => ?_
  rw [if_neg (by simp [eq7, eq8]), hg6]
  exact List.mem_cons.mpr (Or.inl rfl)

private theorem a_7_and_clean :
    a 7 = 3270240 ∧ (∀ v : Fin 8 → Fin 8 → Fin 4, IsDiag (by omega : 6 ≤ 7) v → HasCleanStripes v) := by
  have h := card_from_centers (n := 7) (by omega) centers6 clean6 408780 chk_centers6 centers6_complete
  refine ⟨by rw [h.1], fun v hv => ?_⟩
  let v' := shiftV (-v ⟨2, by omega⟩ ⟨2, by omega⟩) v
  have hv' : IsDiag (by omega : 6 ≤ 7) v' := (isDiag_shiftV (by omega) _ v).mpr hv
  have hv0' : v' ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 := by simp [v', shiftV]
  have hcl := h.2 v' hv' hv0'
  simp only [clean6, Bool.and_eq_true] at hcl
  have hsh : ∀ r c (hr : r + 3 ≤ 6) (hc : c + 3 ≤ 6),
      isD33Code (normCode33G (toGrid 6 (subgrid v' 1 1 (by omega) (by omega))) r c) = true →
      IsDiag33 (subgrid v (1 + r) (1 + c) (by omega) (by omega)) := by
    intro r c hr hc hd
    rw [normCode33G_toGrid (subgrid v' 1 1 (by omega) (by omega)) r c hr hc] at hd
    rw [← isD33Code_iff]
    have heq : subgrid (subgrid v' 1 1 (by omega) (by omega)) r c hr hc =
        shiftV (-v ⟨2, by omega⟩ ⟨2, by omega⟩) (subgrid v (1 + r) (1 + c) (by omega) (by omega)) := by
      funext a b; simp [subgrid, v', shiftV, Nat.add_assoc]
    rw [heq, normCode33_shift] at hd; exact hd
  intro i j hi1 hi2 hj1 hj2 htl hbr
  by_cases hpad : 2 ≤ i ∧ i + 5 ≤ 8 ∧ 2 ≤ j ∧ j + 5 ≤ 8
  · exact diag_all_pad2 (by omega) v hv i j hpad.1 hpad.2.1 hpad.2.2.1 hpad.2.2.2
  · have hcases : (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4) ∨
        (i = 4 ∧ j = 2) ∨ (i = 4 ∧ j = 1) ∨ (i = 3 ∧ j = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsh 0 2 (by omega) (by omega) hcl.1.1.1.1.1
    · exact hsh 0 3 (by omega) (by omega) hcl.1.1.1.1.2
    · exact hsh 1 3 (by omega) (by omega) hcl.1.1.1.2
    · exact hsh 3 1 (by omega) (by omega) hcl.1.1.2
    · exact hsh 3 0 (by omega) (by omega) hcl.1.2
    · exact hsh 2 0 (by omega) (by omega) hcl.2

private theorem a_7 : a 7 = 3270240 := a_7_and_clean.1

private theorem hasCleanStripes_all {n : ℕ} (hn : 6 ≤ n)
    (v : Fin (n + 1) → Fin (n + 1) → Fin 4) (hv : IsDiag hn v) : HasCleanStripes v := by
  by_cases h8 : 8 ≤ n
  · exact hasCleanStripes_of_ge8 h8 v hv
  · by_cases h6 : n = 6
    · subst n; exact hasCleanStripes_6 v hv
    · have h7 : n = 7 := by omega
      subst n; exact a_7_and_clean.2 v hv

-- ============================================================================
-- Global Width-3 Stripe Structure (ALL n >= 6) + a_8 = 11893600
-- ============================================================================

private def InClean (n i j : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ n - 1 ∧ 1 ≤ j ∧ j ≤ n - 1 ∧ 4 ≤ i + j ∧ 4 ≤ (n - i) + (n - j)

private theorem diag_step_inClean {n : ℕ} (hn : 6 ≤ n)
    (v : Fin (n + 1) → Fin (n + 1) → Fin 4) (hc : HasCleanStripes v)
    (i j : ℕ) (h1 : InClean n i j) (h2 : InClean n (i + 1) (j + 1)) :
    v ⟨i, by unfold InClean at h1; omega⟩ ⟨j, by unfold InClean at h1; omega⟩ =
    v ⟨i + 1, by unfold InClean at h2; omega⟩ ⟨j + 1, by unfold InClean at h2; omega⟩ := by
  unfold InClean at h1 h2
  by_cases c1 : i ≤ n - 3 ∧ j ≤ n - 3 ∧ ¬ ((n - 3 - i) + (n - 3 - j) ≤ 1)
  · have hd := hc i j (by omega) (by omega) (by omega) (by omega) (by omega) c1.2.2
    simpa only [IsDiag33, subgrid, Fin.val_zero, Fin.val_one, Nat.add_zero] using hd.1
  · by_cases c2 : 2 ≤ i ∧ 2 ≤ j ∧ ¬ ((i - 1) + (j - 1) ≤ 3)
    · have hd := hc (i - 1) (j - 1) (by omega) (by omega) (by omega) (by omega) c2.2.2 (by omega)
      have h := hd.2.1
      simp only [subgrid, Fin.val_one, Fin.val_two] at h
      have e1 : (⟨i - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
      have e2 : (⟨j - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
      have e3 : (⟨i - 1 + 2, by omega⟩ : Fin (n + 1)) = ⟨i + 1, by omega⟩ := Fin.ext (by simp; omega)
      have e4 : (⟨j - 1 + 2, by omega⟩ : Fin (n + 1)) = ⟨j + 1, by omega⟩ := Fin.ext (by simp; omega)
      simpa only [e1, e2, e3, e4] using h
    · by_cases c3 : i = 1 ∧ j = n - 2
      · have hd := hc 1 (n - 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have h := hd.2.2.1
        simp only [subgrid, Fin.val_zero, Fin.val_one, Fin.val_two] at h
        have e1 : (⟨1 + 0, by omega⟩ : Fin (n + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
        have e2 : (⟨n - 3 + 1, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
        have e3 : (⟨1 + 1, by omega⟩ : Fin (n + 1)) = ⟨i + 1, by omega⟩ := Fin.ext (by simp; omega)
        have e4 : (⟨n - 3 + 2, by omega⟩ : Fin (n + 1)) = ⟨j + 1, by omega⟩ := Fin.ext (by simp; omega)
        simpa only [e1, e2, e3, e4] using h
      · by_cases c4 : j = 1 ∧ i = n - 2
        · have hd := hc (n - 3) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          have h := hd.2.2.2
          simp only [subgrid, Fin.val_zero, Fin.val_one, Fin.val_two] at h
          have e1 : (⟨n - 3 + 1, by omega⟩ : Fin (n + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
          have e2 : (⟨1 + 0, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
          have e3 : (⟨n - 3 + 2, by omega⟩ : Fin (n + 1)) = ⟨i + 1, by omega⟩ := Fin.ext (by simp; omega)
          have e4 : (⟨1 + 1, by omega⟩ : Fin (n + 1)) = ⟨j + 1, by omega⟩ := Fin.ext (by simp; omega)
          simpa only [e1, e2, e3, e4] using h
        · by_cases c5 : i = 2 ∧ j = 3
          · rcases c5 with ⟨rfl, rfl⟩
            exact (hc 2 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.1
          · have c6 : i = 3 ∧ j = 2 := by omega
            rcases c6 with ⟨rfl, rfl⟩
            exact (hc 2 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2

private theorem diag_eq_inClean {n : ℕ} (hn : 6 ≤ n)
    (v : Fin (n + 1) → Fin (n + 1) → Fin 4) (hc : HasCleanStripes v)
    (i1 j1 i2 j2 : ℕ) (h1 : InClean n i1 j1) (h2 : InClean n i2 j2)
    (hd : j1 + i2 = j2 + i1) :
    v ⟨i1, by unfold InClean at h1; omega⟩ ⟨j1, by unfold InClean at h1; omega⟩ =
    v ⟨i2, by unfold InClean at h2; omega⟩ ⟨j2, by unfold InClean at h2; omega⟩ := by
  have hle : ∀ (a b k : ℕ) (ha : InClean n a b) (hab : InClean n (a + k) (b + k)),
      v ⟨a, by unfold InClean at ha; omega⟩ ⟨b, by unfold InClean at ha; omega⟩ =
      v ⟨a + k, by unfold InClean at hab; omega⟩ ⟨b + k, by unfold InClean at hab; omega⟩ := by
    intro a b k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro ha hab
      have hmid : InClean n (a + k) (b + k) := by
        unfold InClean at ha hab ⊢; omega
      exact (ih ha hmid).trans (diag_step_inClean hn v hc (a + k) (b + k) hmid hab)
  by_cases hi : i1 ≤ i2
  · have h := hle i1 j1 (i2 - i1) h1 (by
      have e1 : i1 + (i2 - i1) = i2 := by omega
      have e2 : j1 + (i2 - i1) = j2 := by omega
      rw [e1, e2]; exact h2)
    have e1 : (⟨i1 + (i2 - i1), by unfold InClean at h1 h2; omega⟩ : Fin (n + 1)) = ⟨i2, by unfold InClean at h2; omega⟩ := Fin.ext (by simp; omega)
    have e2 : (⟨j1 + (i2 - i1), by unfold InClean at h1 h2; omega⟩ : Fin (n + 1)) = ⟨j2, by unfold InClean at h2; omega⟩ := Fin.ext (by simp; omega)
    simpa only [e1, e2] using h
  · have h := hle i2 j2 (i1 - i2) h2 (by
      have e1 : i2 + (i1 - i2) = i1 := by omega
      have e2 : j2 + (i1 - i2) = j1 := by omega
      rw [e1, e2]; exact h1)
    have e1 : (⟨i2 + (i1 - i2), by unfold InClean at h1 h2; omega⟩ : Fin (n + 1)) = ⟨i1, by unfold InClean at h1; omega⟩ := Fin.ext (by simp; omega)
    have e2 : (⟨j2 + (i1 - i2), by unfold InClean at h1 h2; omega⟩ : Fin (n + 1)) = ⟨j1, by unfold InClean at h1; omega⟩ := Fin.ext (by simp; omega)
    simpa only [e1, e2] using h.symm

private def diagColorZ {n : ℕ} (hn : 6 ≤ n) (v : Fin (n + 1) → Fin (n + 1) → Fin 4) (d : ℤ) : Fin 4 :=
  if hneg : -(n - 2 : ℤ) ≤ d ∧ d ≤ -2 then
    v ⟨(-d).toNat + 1, by omega⟩ ⟨1, by omega⟩
  else if d = -1 then v ⟨3, by omega⟩ ⟨2, by omega⟩
  else if d = 0 then v ⟨2, by omega⟩ ⟨2, by omega⟩
  else if d = 1 then v ⟨2, by omega⟩ ⟨3, by omega⟩
  else if hpos : 2 ≤ d ∧ d ≤ (n - 2 : ℤ) then
    v ⟨1, by omega⟩ ⟨d.toNat + 1, by omega⟩
  else 0

private theorem inClean_eq_diagColorZ {n : ℕ} (hn : 6 ≤ n)
    (v : Fin (n + 1) → Fin (n + 1) → Fin 4) (hc : HasCleanStripes v)
    (i j : ℕ) (hij : InClean n i j) :
    v ⟨i, by unfold InClean at hij; omega⟩ ⟨j, by unfold InClean at hij; omega⟩ =
    diagColorZ hn v ((j : ℤ) - (i : ℤ)) := by
  have hij' := hij
  unfold InClean at hij
  unfold diagColorZ
  split_ifs with h1 h2 h3 h4 h5
  · exact diag_eq_inClean hn v hc i j ((-((j : ℤ) - (i : ℤ))).toNat + 1) 1 hij'
      (by unfold InClean; omega) (by omega)
  · exact diag_eq_inClean hn v hc i j 3 2 hij' (by unfold InClean; omega) (by omega)
  · exact diag_eq_inClean hn v hc i j 2 2 hij' (by unfold InClean; omega) (by omega)
  · exact diag_eq_inClean hn v hc i j 2 3 hij' (by unfold InClean; omega) (by omega)
  · exact diag_eq_inClean hn v hc i j 1 (((j : ℤ) - (i : ℤ)).toNat + 1) hij'
      (by unfold InClean; omega) (by omega)
  · omega

private theorem d33_stripe_cases (u : Fin 3 → Fin 3 → Fin 4) (hu : Good u) (hd : IsDiag33 u) :
    (u 2 0 = u 1 0 ∧ u 1 0 ≠ u 0 0 ∧ u 0 0 = u 0 1 ∧ u 0 1 = u 0 2) ∨
    (u 2 0 = u 1 0 ∧ u 1 0 = u 0 0 ∧ u 0 0 ≠ u 0 1 ∧ u 0 1 = u 0 2) ∨
    (u 2 0 ≠ u 1 0 ∧ u 1 0 = u 0 0 ∧ u 0 0 = u 0 1 ∧ u 0 1 ≠ u 0 2) := by
  have h := (master33_B1_sound u hu).2.2.2.2.2
  have hd' : isD33Code (normCode33 u) = true := (isD33Code_iff u).mpr hd
  unfold pD33Stripe at h
  rw [hd', Bool.not_true, Bool.false_or] at h
  unfold normCode33 at h
  have hg := pack8_digits (u 0 1 - u 0 0) (u 0 2 - u 0 0) (u 1 0 - u 0 0) (u 1 1 - u 0 0)
    (u 1 2 - u 0 0) (u 2 0 - u 0 0) (u 2 1 - u 0 0) (u 2 2 - u 0 0)
  dsimp only at hg h
  rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.2.2.1] at h
  have hz : ∀ x : Fin 4, (x - u 0 0).val = 0 ↔ x = u 0 0 := fun x => fin4_sub_val_zero x (u 0 0)
  have hze : ∀ x : Fin 4, 0 = (x - u 0 0).val ↔ u 0 0 = x := fun x => by rw [eq_comm, hz, eq_comm]
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Fin.val_inj, sub_left_inj, hz, hze] at h
  rcases h with (⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact Or.inl ⟨h1, h2, h3, h4⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)

private def diagPhase {n : ℕ} (hn : 6 ≤ n) (v : Fin (n + 1) → Fin (n + 1) → Fin 4) : Fin 3 :=
  if v ⟨3, by omega⟩ ⟨2, by omega⟩ ≠ v ⟨2, by omega⟩ ⟨2, by omega⟩ then 0
  else if v ⟨2, by omega⟩ ⟨2, by omega⟩ ≠ v ⟨2, by omega⟩ ⟨3, by omega⟩ then 1
  else 2

private theorem d33_block_jumps {n : ℕ} (hn : 6 ≤ n)
    (v : Fin (n + 1) → Fin (n + 1) → Fin 4) (hv : Good v) (hc : HasCleanStripes v)
    (r c : ℕ) (hr1 : 1 ≤ r) (hr2 : r + 4 ≤ n + 1) (hc1 : 1 ≤ c) (hc2 : c + 4 ≤ n + 1)
    (htl : ¬ (r + c ≤ 3)) (hbr : ¬ ((n - 3 - r) + (n - 3 - c) ≤ 1)) :
    ∃ p : Fin 3, ∀ k : ℤ, -2 ≤ k → k ≤ 1 →
      (diagColorZ hn v ((c : ℤ) - (r : ℤ) + k) ≠ diagColorZ hn v ((c : ℤ) - (r : ℤ) + k + 1) ↔
       ((c : ℤ) - (r : ℤ) + k + 1) % 3 = (p.val : ℤ)) := by
  have hd := hc r c hr1 hr2 hc1 hc2 htl hbr
  have hs := d33_stripe_cases (subgrid v r c (by omega) (by omega)) (good_subgrid v hv r c (by omega) (by omega)) hd
  have hc_at : ∀ (dr dc : Fin 3), InClean n (r + dr.val) (c + dc.val) →
      subgrid v r c (by omega) (by omega) dr dc =
      diagColorZ hn v ((c : ℤ) - (r : ℤ) + ((dc.val : ℤ) - (dr.val : ℤ))) := by
    intro dr dc hinc
    simp only [subgrid]
    rw [inClean_eq_diagColorZ hn v hc (r + dr.val) (c + dc.val) hinc]
    congr 1; omega
  have e_m2 := hc_at 2 0 (by unfold InClean; simp; omega)
  have e_m1 := hc_at 1 0 (by unfold InClean; simp; omega)
  have e_0  := hc_at 0 0 (by unfold InClean; simp; omega)
  have e_1  := hc_at 0 1 (by unfold InClean; simp; omega)
  have e_2  := hc_at 0 2 (by unfold InClean; simp; omega)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at e_m2 e_m1 e_0 e_1 e_2
  rw [e_m2, e_m1, e_0, e_1, e_2] at hs
  set d0 : ℤ := (c : ℤ) - (r : ℤ)
  have a_m2 : d0 + ((0 : ℤ) - 2) = d0 + -2 := by omega
  have a_m1 : d0 + ((0 : ℤ) - 1) = d0 + -1 := by omega
  have a_0  : d0 + ((0 : ℤ) - 0) = d0 + 0 := by omega
  have a_1  : d0 + ((1 : ℤ) - 0) = d0 + 1 := by omega
  have a_2  : d0 + ((2 : ℤ) - 0) = d0 + 2 := by omega
  rw [a_m2, a_m1, a_0, a_1, a_2] at hs
  have b_m2 : d0 + -2 + 1 = d0 + -1 := by omega
  have b_m1 : d0 + -1 + 1 = d0 + 0 := by omega
  have b_0  : d0 + 0 + 1 = d0 + 1 := by omega
  have b_1  : d0 + 1 + 1 = d0 + 2 := by omega
  have hk_cases : ∀ k : ℤ, -2 ≤ k → k ≤ 1 → k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := fun k _ _ => by omega
  rcases hs with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨⟨(d0 % 3).toNat, by omega⟩, fun k hk1 hk2 => ?_⟩
    have hp : (((d0 % 3).toNat : ℕ) : ℤ) = d0 % 3 := by omega
    rw [hp]
    rcases hk_cases k hk1 hk2 with rfl | rfl | rfl | rfl
    · rw [b_m2]; exact ⟨fun hx => absurd h1 hx, fun hx => by omega⟩
    · rw [b_m1]; exact ⟨fun _ => by omega, fun _ => h2⟩
    · rw [b_0];  exact ⟨fun hx => absurd h3 hx, fun hx => by omega⟩
    · rw [b_1];  exact ⟨fun hx => absurd h4 hx, fun hx => by omega⟩
  · refine ⟨⟨((d0 + 1) % 3).toNat, by omega⟩, fun k hk1 hk2 => ?_⟩
    have hp : ((((d0 + 1) % 3).toNat : ℕ) : ℤ) = (d0 + 1) % 3 := by omega
    rw [hp]
    rcases hk_cases k hk1 hk2 with rfl | rfl | rfl | rfl
    · rw [b_m2]; exact ⟨fun hx => absurd h1 hx, fun hx => by omega⟩
    · rw [b_m1]; exact ⟨fun hx => absurd h2 hx, fun hx => by omega⟩
    · rw [b_0];  exact ⟨fun _ => by omega, fun _ => h3⟩
    · rw [b_1];  exact ⟨fun hx => absurd h4 hx, fun hx => by omega⟩
  · refine ⟨⟨((d0 + 2) % 3).toNat, by omega⟩, fun k hk1 hk2 => ?_⟩
    have hp : ((((d0 + 2) % 3).toNat : ℕ) : ℤ) = (d0 + 2) % 3 := by omega
    rw [hp]
    rcases hk_cases k hk1 hk2 with rfl | rfl | rfl | rfl
    · rw [b_m2]; exact ⟨fun _ => by omega, fun _ => h1⟩
    · rw [b_m1]; exact ⟨fun hx => absurd h2 hx, fun hx => by omega⟩
    · rw [b_0];  exact ⟨fun hx => absurd h3 hx, fun hx => by omega⟩
    · rw [b_1];  exact ⟨fun _ => by omega, fun _ => h4⟩

private theorem diagColorZ_jump_iff {n : ℕ} (hn : 6 ≤ n)
    (v : Fin (n + 1) → Fin (n + 1) → Fin 4) (hv : IsDiag hn v) :
    ∀ d : ℤ, -(n - 2 : ℤ) ≤ d → d + 1 ≤ (n - 2 : ℤ) →
      (diagColorZ hn v d ≠ diagColorZ hn v (d + 1) ↔ (d + 1) % 3 = ((diagPhase hn v).val : ℤ)) := by
  have hc := hasCleanStripes_all hn v hv
  have hmid : ∀ d : ℤ, -2 ≤ d → d ≤ 1 →
      (diagColorZ hn v d ≠ diagColorZ hn v (d + 1) ↔ (d + 1) % 3 = ((diagPhase hn v).val : ℤ)) := by
    obtain ⟨p, hp⟩ := d33_block_jumps hn v hv.1 hc 2 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hp_eq : p = diagPhase hn v := by
      have hm1 := hp (-1) (by omega) (by omega)
      have h0  := hp 0 (by omega) (by omega)
      have dm1 : diagColorZ hn v (-1) = v ⟨3, by omega⟩ ⟨2, by omega⟩ := by simp [diagColorZ]
      have d0  : diagColorZ hn v 0 = v ⟨2, by omega⟩ ⟨2, by omega⟩ := by simp [diagColorZ]
      have d1  : diagColorZ hn v 1 = v ⟨2, by omega⟩ ⟨3, by omega⟩ := by simp [diagColorZ]
      have e_m1 : (-1 : ℤ) + 1 = 0 := by omega
      simp only [sub_self, zero_add, e_m1, dm1, d0, d1] at hm1 h0
      unfold diagPhase
      split_ifs with hne1 hne2
      · apply Fin.ext; have := hm1.mp hne1; omega
      · apply Fin.ext; have := h0.mp hne2; omega
      · apply Fin.ext
        have h1' : (p.val : ℤ) ≠ 0 := fun h => hne1 (hm1.mpr (by omega))
        have h2' : (p.val : ℤ) ≠ 1 := fun h => hne2 (h0.mpr (by omega))
        have := p.isLt; omega
    subst hp_eq
    intro d hd1 hd2
    simpa only [sub_self, zero_add] using hp d hd1 hd2
  have hpos : ∀ k : ℕ, 2 ≤ k → k ≤ n - 4 → ∀ d : ℤ, -2 ≤ d → d ≤ (k : ℤ) + 1 →
      (diagColorZ hn v d ≠ diagColorZ hn v (d + 1) ↔ (d + 1) % 3 = ((diagPhase hn v).val : ℤ)) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      have hprev : ∀ d : ℤ, -2 ≤ d → d ≤ (k : ℤ) →
          (diagColorZ hn v d ≠ diagColorZ hn v (d + 1) ↔ (d + 1) % 3 = ((diagPhase hn v).val : ℤ)) := by
        by_cases hk2' : 2 ≤ k
        · intro d hd1 hd2; exact ih hk2' (by omega) d hd1 (by omega)
        · intro d hd1 hd2; exact hmid d hd1 (by omega)
      obtain ⟨p, hp⟩ := d33_block_jumps hn v hv.1 hc 1 (k + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hp_eq : p = diagPhase hn v := by
        have ha1 := hp (-2) (by omega) (by omega)
        have ha2 := hp (-1) (by omega) (by omega)
        have hb1 := hprev ((k : ℤ) - 1) (by omega) (by omega)
        have hb2 := hprev (k : ℤ) (by omega) (by omega)
        have e1 : ((k + 2 : ℕ) : ℤ) - (1 : ℕ) + -2 = (k : ℤ) - 1 := by omega
        have e2 : ((k + 2 : ℕ) : ℤ) - (1 : ℕ) + -1 = (k : ℤ) := by omega
        rw [e1] at ha1; rw [e2] at ha2
        have hiff1 : ((k : ℤ) - 1 + 1) % 3 = (p.val : ℤ) ↔ ((k : ℤ) - 1 + 1) % 3 = ((diagPhase hn v).val : ℤ) := ha1.symm.trans hb1
        have hiff2 : ((k : ℤ) + 1) % 3 = (p.val : ℤ) ↔ ((k : ℤ) + 1) % 3 = ((diagPhase hn v).val : ℤ) := ha2.symm.trans hb2
        have hp_lt := p.isLt; have hr_lt := (diagPhase hn v).isLt
        apply Fin.ext
        by_cases hc1 : (k : ℤ) % 3 = (p.val : ℤ)
        · have := hiff1.mp (by omega); omega
        · by_cases hc2 : ((k : ℤ) + 1) % 3 = (p.val : ℤ)
          · have := hiff2.mp hc2; omega
          · have hr1 : (k : ℤ) % 3 ≠ ((diagPhase hn v).val : ℤ) := fun h => hc1 (by have := hiff1.mpr (by omega); omega)
            have hr2 : ((k : ℤ) + 1) % 3 ≠ ((diagPhase hn v).val : ℤ) := fun h => hc2 (hiff2.mpr h)
            omega
      subst hp_eq
      intro d hd1 hd2
      by_cases hdk : d ≤ (k : ℤ)
      · exact hprev d hd1 hdk
      · have h := hp (d - ((k : ℤ) + 1)) (by omega) (by omega)
        have heq : ((k + 2 : ℕ) : ℤ) - (1 : ℕ) + (d - ((k : ℤ) + 1)) = d := by omega
        rw [heq] at h; exact h
  have hneg : ∀ k : ℕ, 2 ≤ k → k ≤ n - 4 → ∀ d : ℤ, -((k : ℤ) + 2) ≤ d → d ≤ 1 →
      (diagColorZ hn v d ≠ diagColorZ hn v (d + 1) ↔ (d + 1) % 3 = ((diagPhase hn v).val : ℤ)) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      have hprev : ∀ d : ℤ, -((k : ℤ) + 1) ≤ d → d ≤ 1 →
          (diagColorZ hn v d ≠ diagColorZ hn v (d + 1) ↔ (d + 1) % 3 = ((diagPhase hn v).val : ℤ)) := by
        by_cases hk2' : 2 ≤ k
        · intro d hd1 hd2; exact ih hk2' (by omega) d (by omega) hd2
        · intro d hd1 hd2; exact hmid d (by omega) hd2
      obtain ⟨p, hp⟩ := d33_block_jumps hn v hv.1 hc (k + 2) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hp_eq : p = diagPhase hn v := by
        have ha1 := hp 0 (by omega) (by omega)
        have ha2 := hp 1 (by omega) (by omega)
        have hb1 := hprev (-((k : ℤ) + 1)) (by omega) (by omega)
        have hb2 := hprev (-(k : ℤ)) (by omega) (by omega)
        have e1 : (1 : ℕ) - ((k + 2 : ℕ) : ℤ) + 0 = -((k : ℤ) + 1) := by omega
        have e2 : (1 : ℕ) - ((k + 2 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
        rw [e1] at ha1; rw [e2] at ha2
        have hiff1 : (-((k : ℤ) + 1) + 1) % 3 = (p.val : ℤ) ↔ (-((k : ℤ) + 1) + 1) % 3 = ((diagPhase hn v).val : ℤ) := ha1.symm.trans hb1
        have hiff2 : (-(k : ℤ) + 1) % 3 = (p.val : ℤ) ↔ (-(k : ℤ) + 1) % 3 = ((diagPhase hn v).val : ℤ) := ha2.symm.trans hb2
        have hp_lt := p.isLt; have hr_lt := (diagPhase hn v).isLt
        apply Fin.ext
        by_cases hc1 : (-(k : ℤ)) % 3 = (p.val : ℤ)
        · have := hiff1.mp (by omega); omega
        · by_cases hc2 : (-(k : ℤ) + 1) % 3 = (p.val : ℤ)
          · have := hiff2.mp hc2; omega
          · have hr1 : (-(k : ℤ)) % 3 ≠ ((diagPhase hn v).val : ℤ) := fun h => hc1 (by have := hiff1.mpr (by omega); omega)
            have hr2 : (-(k : ℤ) + 1) % 3 ≠ ((diagPhase hn v).val : ℤ) := fun h => hc2 (hiff2.mpr h)
            omega
      subst hp_eq
      intro d hd1 hd2
      by_cases hdk : -((k : ℤ) + 1) ≤ d
      · exact hprev d hdk hd2
      · have h := hp (d + ((k : ℤ) + 1)) (by omega) (by omega)
        have heq : (1 : ℕ) - ((k + 2 : ℕ) : ℤ) + (d + ((k : ℤ) + 1)) = d := by omega
        rw [heq] at h; exact h
  intro d hd1 hd2
  by_cases h0 : -2 ≤ d
  · exact hpos (n - 4) (by omega) (by omega) d h0 (by omega)
  · exact hneg (n - 4) (by omega) (by omega) d (by omega) (by omega)

private theorem diagColorZ_eq_of_div3 {n : ℕ} (hn : 6 ≤ n)
    (v : Fin (n + 1) → Fin (n + 1) → Fin 4) (hv : IsDiag hn v)
    (d1 d2 : ℤ) (h1l : -(n - 2 : ℤ) ≤ d1) (h1u : d1 ≤ (n - 2 : ℤ))
    (h2l : -(n - 2 : ℤ) ≤ d2) (h2u : d2 ≤ (n - 2 : ℤ))
    (hdiv : (d1 - (diagPhase hn v).val) / 3 = (d2 - (diagPhase hn v).val) / 3) :
    diagColorZ hn v d1 = diagColorZ hn v d2 := by
  have hle : ∀ a b : ℤ, -(n - 2 : ℤ) ≤ a → a ≤ b → b ≤ (n - 2 : ℤ) →
      (a - (diagPhase hn v).val) / 3 = (b - (diagPhase hn v).val) / 3 →
      diagColorZ hn v a = diagColorZ hn v b := by
    intro a b ha hab hb hq
    have hdiff : b - a ≤ 2 := by omega
    have hstep : ∀ d : ℤ, a ≤ d → d < b → diagColorZ hn v d = diagColorZ hn v (d + 1) := by
      intro d hda hdb
      by_contra hne
      have hj := (diagColorZ_jump_iff hn v hv d (by omega) (by omega)).mp hne
      omega
    have hc : b = a ∨ b = a + 1 ∨ b = a + 2 := by omega
    rcases hc with rfl | rfl | rfl
    · rfl
    · exact hstep a (by omega) (by omega)
    · have h2 := hstep (a + 1) (by omega) (by omega)
      have ea2 : a + 1 + 1 = a + 2 := by omega
      rw [ea2] at h2
      exact (hstep a (by omega) (by omega)).trans h2
  by_cases h12 : d1 ≤ d2
  · exact hle d1 d2 h1l h12 h2u hdiv
  · exact (hle d2 d1 h2l (by omega) h1u hdiv.symm).symm

private theorem diagColorZ_ne_of_adj_div3 {n : ℕ} (hn : 6 ≤ n)
    (v : Fin (n + 1) → Fin (n + 1) → Fin 4) (hv : IsDiag hn v)
    (d1 d2 : ℤ) (h1l : -(n - 2 : ℤ) ≤ d1) (h1u : d1 ≤ (n - 2 : ℤ))
    (h2l : -(n - 2 : ℤ) ≤ d2) (h2u : d2 ≤ (n - 2 : ℤ))
    (hdiv : (d2 - (diagPhase hn v).val) / 3 = (d1 - (diagPhase hn v).val) / 3 + 1) :
    diagColorZ hn v d1 ≠ diagColorZ hn v d2 := by
  let r : ℤ := (diagPhase hn v).val
  let dj : ℤ := ((d1 - r) / 3 + 1) * 3 + r
  have e1 := diagColorZ_eq_of_div3 hn v hv d1 (dj - 1) h1l h1u (by omega) (by omega) (by omega)
  have e2 := diagColorZ_eq_of_div3 hn v hv dj d2 (by omega) (by omega) h2l h2u (by omega)
  have hne := (diagColorZ_jump_iff hn v hv (dj - 1) (by omega) (by omega)).mpr (by omega)
  have e3 : dj - 1 + 1 = dj := by omega
  rw [e3] at hne
  rw [e1, ← e2]; exact hne

-- ============================================================================
-- Exact a_8 = 11893600 via centers7
-- ============================================================================

private def stripeColor (s0 s1 s2 s3 s4 : Nat) (r : Nat) (dOff : Nat) : Nat :=
  let q := if r == 0 then dOff / 3 else (dOff + (3 - r)) / 3
  match q with
  | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | _ => s4

private def makeD33Code (col : Nat → Nat) (bi bj : Nat) : Nat :=
  let c := fun r k => col (bj + k + 6 - (bi + r))
  pack9 (c 0 0) (c 0 1) (c 0 2) (c 1 0) (c 1 1) (c 1 2) (c 2 0) (c 2 1) (c 2 2)

private def centers7 : List (List (List Nat)) :=
  [0, 1, 2].foldl (fun accR r =>
    [0, 1, 2, 3].foldl (fun acc0 s0 =>
      [0, 1, 2, 3].foldl (fun acc1 s1 =>
        if s0 == s1 || s1 == 0 then acc1 else
        [0, 1, 2, 3].foldl (fun acc3 s3 =>
          if 0 == s3 then acc3 else
          [0, 1, 2, 3].foldl (fun acc4 s4 =>
            if s3 == s4 then acc4 else
            let col := stripeColor s0 s1 0 s3 s4 r
            let b22 := makeD33Code col 2 2; let b13 := makeD33Code col 1 3; let b31 := makeD33Code col 3 1
            let b23 := makeD33Code col 2 3; let b32 := makeD33Code col 3 2
            let b44 := makeD33Code col 4 4; let b34 := makeD33Code col 3 4; let b43 := makeD33Code col 4 3
            let b35 := makeD33Code col 3 5; let b53 := makeD33Code col 5 3
            let bl22 := byBlD33Norm b22
            let tr22 := byTrD33Norm b22
            let tls := (byBrD33Norm b22).filter fun q =>
              (bl22.any fun q2 => q2.tl == q.tr && q2.tr == b13 && q2.br == b23) &&
              (tr22.any fun q2 => q2.tl == q.bl && q2.bl == b31 && q2.br == b32)
            let bl44 := byBlD33Norm b44
            let tr44 := byTrD33Norm b44
            let brs := (byTlD33Norm b44).filter fun q =>
              (bl44.any fun q2 => q2.tl == b34 && q2.tr == b35 && q2.br == q.tr) &&
              (tr44.any fun q2 => q2.tl == b43 && q2.bl == b53 && q2.br == q.bl)
            tls.foldl (fun a1 qTL =>
              brs.foldl (fun a2 qBR =>
                [ [atG qTL.g 0 0, atG qTL.g 0 1, atG qTL.g 0 2, atG qTL.g 0 3, col 10, col 11, col 12],
                  [atG qTL.g 1 0, atG qTL.g 1 1, atG qTL.g 1 2, atG qTL.g 1 3, col 9,  col 10, col 11],
                  [atG qTL.g 2 0, atG qTL.g 2 1, atG qTL.g 2 2, atG qTL.g 2 3, col 8,  col 9,  col 10],
                  [atG qTL.g 3 0, atG qTL.g 3 1, atG qTL.g 3 2, atG qBR.g 0 0, atG qBR.g 0 1, atG qBR.g 0 2, atG qBR.g 0 3],
                  [col 2, col 3, col 4, atG qBR.g 1 0, atG qBR.g 1 1, atG qBR.g 1 2, atG qBR.g 1 3],
                  [col 1, col 2, col 3, atG qBR.g 2 0, atG qBR.g 2 1, atG qBR.g 2 2, atG qBR.g 2 3],
                  [col 0, col 1, col 2, atG qBR.g 3 0, atG qBR.g 3 1, atG qBR.g 3 2, atG qBR.g 3 3] ] :: a2
              ) a1
            ) acc4
          ) acc3
        ) acc1
      ) acc0
    ) accR
  ) []

private theorem chk_centers7 : evalBundle 7 (fun _ => true) centers7 = (1486700, true) := by decide +kernel

private theorem centers7_complete (v : Fin 9 → Fin 9 → Fin 4) (hv : IsDiag (by omega : 6 ≤ 8) v)
    (hv0 : v ⟨2, by omega⟩ ⟨2, by omega⟩ = 0) :
    toGrid 7 (subgrid v 1 1 (by omega) (by omega)) ∈ centers7 := by
  have hc := hasCleanStripes_all (by omega : 6 ≤ 8) v hv
  let rF := diagPhase (by omega : 6 ≤ 8) v
  let r := rF.val
  have hrlt : r < 3 := rF.isLt
  let s0F := diagColorZ (by omega : 6 ≤ 8) v (-6)
  let s1F := diagColorZ (by omega : 6 ≤ 8) v (-3)
  let s2F := diagColorZ (by omega : 6 ≤ 8) v 0
  let s3F := diagColorZ (by omega : 6 ≤ 8) v 3
  let s4F := diagColorZ (by omega : 6 ≤ 8) v 6
  have hs2 : s2F = 0 := by
    have h0 : s2F = v ⟨2, by omega⟩ ⟨2, by omega⟩ := by
      dsimp only [s2F]; unfold diagColorZ; split_ifs <;> first | rfl | omega | contradiction
    rw [h0, hv0]
  have hne01 : s0F ≠ s1F := diagColorZ_ne_of_adj_div3 (by omega) v hv (-6) (-3) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hne12 : s1F ≠ s2F := diagColorZ_ne_of_adj_div3 (by omega) v hv (-3) 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hne23 : s2F ≠ s3F := diagColorZ_ne_of_adj_div3 (by omega) v hv 0 3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hne34 : s3F ≠ s4F := diagColorZ_ne_of_adj_div3 (by omega) v hv 3 6 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcol : ∀ dOff : ℕ, dOff ≤ 12 →
      stripeColor s0F.val s1F.val 0 s3F.val s4F.val r dOff = (diagColorZ (by omega : 6 ≤ 8) v ((dOff : ℤ) - 6)).val := by
    intro dOff hdOff
    have hr_eq : (r : ℤ) = ((diagPhase (by omega : 6 ≤ 8) v).val : ℤ) := rfl
    have hq_def : (if r == 0 then dOff / 3 else (dOff + (3 - r)) / 3) =
        ((((dOff : ℤ) - 6) - (r : ℤ)) / 3 + (if r = 0 then 2 else 3)).toNat := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr | hr | hr <;> simp [hr] <;> omega
    unfold stripeColor
    rw [hq_def]
    have hq_cases : ((((dOff : ℤ) - 6) - (r : ℤ)) / 3 + (if r = 0 then 2 else 3)).toNat = 0 ∨
        ((((dOff : ℤ) - 6) - (r : ℤ)) / 3 + (if r = 0 then 2 else 3)).toNat = 1 ∨
        ((((dOff : ℤ) - 6) - (r : ℤ)) / 3 + (if r = 0 then 2 else 3)).toNat = 2 ∨
        ((((dOff : ℤ) - 6) - (r : ℤ)) / 3 + (if r = 0 then 2 else 3)).toNat = 3 ∨
        ((((dOff : ℤ) - 6) - (r : ℤ)) / 3 + (if r = 0 then 2 else 3)).toNat = 4 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr | hr | hr <;> simp [hr] <;> omega
    rcases hq_cases with hq | hq | hq | hq | hq
    · rw [hq]
      exact congr_arg Fin.val (diagColorZ_eq_of_div3 (by omega) v hv (-6) ((dOff : ℤ) - 6) (by omega) (by omega) (by omega) (by omega) (by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr | hr | hr <;> simp [hr] at hq <;> omega))
    · rw [hq]
      exact congr_arg Fin.val (diagColorZ_eq_of_div3 (by omega) v hv (-3) ((dOff : ℤ) - 6) (by omega) (by omega) (by omega) (by omega) (by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr | hr | hr <;> simp [hr] at hq <;> omega))
    · rw [hq, show (0 : Nat) = (0 : Fin 4).val from rfl, ← hs2]
      exact congr_arg Fin.val (diagColorZ_eq_of_div3 (by omega) v hv 0 ((dOff : ℤ) - 6) (by omega) (by omega) (by omega) (by omega) (by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr | hr | hr <;> simp [hr] at hq <;> omega))
    · rw [hq]
      exact congr_arg Fin.val (diagColorZ_eq_of_div3 (by omega) v hv 3 ((dOff : ℤ) - 6) (by omega) (by omega) (by omega) (by omega) (by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr | hr | hr <;> simp [hr] at hq <;> omega))
    · rw [hq]
      exact congr_arg Fin.val (diagColorZ_eq_of_div3 (by omega) v hv 6 ((dOff : ℤ) - 6) (by omega) (by omega) (by omega) (by omega) (by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr | hr | hr <;> simp [hr] at hq <;> omega))
  have hcell : ∀ i j (hi : i < 9) (hj : j < 9), InClean 8 i j →
      stripeColor s0F.val s1F.val 0 s3F.val s4F.val r (j + 6 - i) = (v ⟨i, hi⟩ ⟨j, hj⟩).val := by
    intro i j hi hj hinc
    rw [hcol (j + 6 - i) (by unfold InClean at hinc; omega), inClean_eq_diagColorZ (by omega) v hc i j hinc]
    congr 2; unfold InClean at hinc; omega
  have hmk : ∀ bi bj (hbi : bi + 3 ≤ 9) (hbj : bj + 3 ≤ 9),
      (∀ dr dc, dr < 3 → dc < 3 → InClean 8 (bi + dr) (bj + dc)) →
      makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) bi bj =
      code9 (subgrid v bi bj hbi hbj) := by
    intro bi bj hbi hbj hinc
    unfold makeD33Code code9 subgrid
    have e : ∀ dr dc (hdr : dr < 3) (hdc : dc < 3),
        stripeColor s0F.val s1F.val 0 s3F.val s4F.val r (bj + dc + 6 - (bi + dr)) =
        (v ⟨bi + dr, by omega⟩ ⟨bj + dc, by omega⟩).val :=
      fun dr dc hdr hdc => hcell (bi + dr) (bj + dc) (by omega) (by omega) (hinc dr dc hdr hdc)
    simp only [e 0 0 (by omega) (by omega), e 0 1 (by omega) (by omega), e 0 2 (by omega) (by omega),
      e 1 0 (by omega) (by omega), e 1 1 (by omega) (by omega), e 1 2 (by omega) (by omega),
      e 2 0 (by omega) (by omega), e 2 1 (by omega) (by omega), e 2 2 (by omega) (by omega)]
    rfl
  have hR1_sub : ∀ (r' c' dr dc : ℕ) (hr' : r' + 4 ≤ 9) (hc' : c' + 4 ≤ 9)
      (hdr : dr + 3 ≤ 4) (hdc : dc + 3 ≤ 4) (h1 : 1 ≤ r' + dr) (h2 : r' + dr + 4 ≤ 9)
      (h3 : 1 ≤ c' + dc) (h4 : c' + dc + 4 ≤ 9),
      ntR1.mem (normCode33 (subgrid (subgrid v r' c' hr' hc') dr dc hdr hdc)) = true := by
    intro r' c' dr dc hr' hc' hdr hdc h1 h2 h3 h4
    rw [subgrid_subgrid]; exact sub33_in_R1 v hv.1 (r' + dr) (c' + dc) h1 h2 h3 h4
  have hv44 : v ⟨4, by omega⟩ ⟨4, by omega⟩ = 0 := by
    have h := diag_eq_inClean (by omega : 6 ≤ 8) v hc 4 4 2 2 (by unfold InClean; omega) (by unfold InClean; omega) (by omega)
    rw [h, hv0]
  have hb22 : makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 2 2 = code9 (subgrid v 2 2 (by omega) (by omega)) :=
    hmk 2 2 (by omega) (by omega) (fun _ _ _ _ => by unfold InClean; omega)
  have hb13 : makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 1 3 = code9 (subgrid v 1 3 (by omega) (by omega)) :=
    hmk 1 3 (by omega) (by omega) (fun _ _ _ _ => by unfold InClean; omega)
  have hb31 : makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 3 1 = code9 (subgrid v 3 1 (by omega) (by omega)) :=
    hmk 3 1 (by omega) (by omega) (fun _ _ _ _ => by unfold InClean; omega)
  have hb23 : makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 2 3 = code9 (subgrid v 2 3 (by omega) (by omega)) :=
    hmk 2 3 (by omega) (by omega) (fun _ _ _ _ => by unfold InClean; omega)
  have hb32 : makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 3 2 = code9 (subgrid v 3 2 (by omega) (by omega)) :=
    hmk 3 2 (by omega) (by omega) (fun _ _ _ _ => by unfold InClean; omega)
  have hb44 : makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 4 4 = code9 (subgrid v 4 4 (by omega) (by omega)) :=
    hmk 4 4 (by omega) (by omega) (fun _ _ _ _ => by unfold InClean; omega)
  have hb34 : makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 3 4 = code9 (subgrid v 3 4 (by omega) (by omega)) :=
    hmk 3 4 (by omega) (by omega) (fun _ _ _ _ => by unfold InClean; omega)
  have hb43 : makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 4 3 = code9 (subgrid v 4 3 (by omega) (by omega)) :=
    hmk 4 3 (by omega) (by omega) (fun _ _ _ _ => by unfold InClean; omega)
  have hb35 : makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 3 5 = code9 (subgrid v 3 5 (by omega) (by omega)) :=
    hmk 3 5 (by omega) (by omega) (fun _ _ _ _ => by unfold InClean; omega)
  have hb53 : makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 5 3 = code9 (subgrid v 5 3 (by omega) (by omega)) :=
    hmk 5 3 (by omega) (by omega) (fun _ _ _ _ => by unfold InClean; omega)
  let qTL := q4OfGrid (toGrid 4 (subgrid v 1 1 (by omega) (by omega)))
  let qBR := q4OfGrid (toGrid 4 (subgrid v 4 4 (by omega) (by omega)))
  let q12 := q4OfGrid (toGrid 4 (subgrid v 1 2 (by omega) (by omega)))
  let q21 := q4OfGrid (toGrid 4 (subgrid v 2 1 (by omega) (by omega)))
  let q34 := q4OfGrid (toGrid 4 (subgrid v 3 4 (by omega) (by omega)))
  let q43 := q4OfGrid (toGrid 4 (subgrid v 4 3 (by omega) (by omega)))
  have hTL_mem : qTL ∈ byBrD33Norm (code9 (subgrid v 2 2 (by omega) (by omega))) := by
    have h := (q4_tables_apply (subgrid v 1 1 (by omega) (by omega)) (good_subgrid v hv.1 1 1 (by omega) (by omega))
      (hR1_sub 1 1 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 1 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 1 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 1 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))).1
    rw [subgrid_subgrid] at h; exact h hv.2 hv0
  have h12_mem : q12 ∈ byBlD33Norm (code9 (subgrid v 2 2 (by omega) (by omega))) := by
    have h := (q4_tables_apply (subgrid v 1 2 (by omega) (by omega)) (good_subgrid v hv.1 1 2 (by omega) (by omega))
      (hR1_sub 1 2 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 2 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 2 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 1 2 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))).2.1
    rw [subgrid_subgrid] at h; exact h hv.2 hv0
  have h21_mem : q21 ∈ byTrD33Norm (code9 (subgrid v 2 2 (by omega) (by omega))) := by
    have h := (q4_tables_apply (subgrid v 2 1 (by omega) (by omega)) (good_subgrid v hv.1 2 1 (by omega) (by omega))
      (hR1_sub 2 1 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 1 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 1 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 2 1 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))).2.2.1
    rw [subgrid_subgrid] at h; exact h hv.2 hv0
  have hd44 : IsDiag33 (subgrid v 4 4 (by omega) (by omega)) :=
    diag_all_pad2 (by omega) v hv 4 4 (by omega) (by omega) (by omega) (by omega)
  have hBR_mem : qBR ∈ byTlD33Norm (code9 (subgrid v 4 4 (by omega) (by omega))) := by
    have h := (q4_tables_apply (subgrid v 4 4 (by omega) (by omega)) (good_subgrid v hv.1 4 4 (by omega) (by omega))
      (hR1_sub 4 4 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 4 4 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 4 4 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 4 4 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))).2.2.2.1
    rw [subgrid_subgrid] at h; exact h hd44 hv44
  have h34_mem : q34 ∈ byBlD33Norm (code9 (subgrid v 4 4 (by omega) (by omega))) := by
    have h := (q4_tables_apply (subgrid v 3 4 (by omega) (by omega)) (good_subgrid v hv.1 3 4 (by omega) (by omega))
      (hR1_sub 3 4 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 3 4 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 3 4 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 3 4 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))).2.1
    rw [subgrid_subgrid] at h; exact h hd44 hv44
  have h43_mem : q43 ∈ byTrD33Norm (code9 (subgrid v 4 4 (by omega) (by omega))) := by
    have h := (q4_tables_apply (subgrid v 4 3 (by omega) (by omega)) (good_subgrid v hv.1 4 3 (by omega) (by omega))
      (hR1_sub 4 3 0 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 4 3 0 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 4 3 1 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      (hR1_sub 4 3 1 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega))).2.2.1
    rw [subgrid_subgrid] at h; exact h hd44 hv44
  have hTL_filt : qTL ∈ (byBrD33Norm (makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 2 2)).filter fun q =>
      ((byBlD33Norm (makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 2 2)).any fun q2 =>
        q2.tl == q.tr && q2.tr == makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 1 3 &&
        q2.br == makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 2 3) &&
      ((byTrD33Norm (makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 2 2)).any fun q2 =>
        q2.tl == q.bl && q2.bl == makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 3 1 &&
        q2.br == makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 3 2) := by
    rw [hb22, hb13, hb23, hb31, hb32, List.mem_filter]
    refine ⟨hTL_mem, ?_⟩
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
    refine ⟨⟨q12, h12_mem, ?_⟩, ⟨q21, h21_mem, ?_⟩⟩
    · dsimp only [q12, qTL]; rw [q4_tl, q4_tr, q4_tr, q4_br]
      exact ⟨⟨code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl, code9_subgrid_of v _ _ _ _ _ _ rfl rfl⟩,
              code9_subgrid_of v _ _ _ _ _ _ rfl rfl⟩
    · dsimp only [q21, qTL]; rw [q4_tl, q4_bl, q4_bl, q4_br]
      exact ⟨⟨code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl, code9_subgrid_of v _ _ _ _ _ _ rfl rfl⟩,
              code9_subgrid_of v _ _ _ _ _ _ rfl rfl⟩
  have hBR_filt : qBR ∈ (byTlD33Norm (makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 4 4)).filter fun q =>
      ((byBlD33Norm (makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 4 4)).any fun q2 =>
        q2.tl == makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 3 4 &&
        q2.tr == makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 3 5 && q2.br == q.tr) &&
      ((byTrD33Norm (makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 4 4)).any fun q2 =>
        q2.tl == makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 4 3 &&
        q2.bl == makeD33Code (stripeColor s0F.val s1F.val 0 s3F.val s4F.val r) 5 3 && q2.br == q.bl) := by
    rw [hb44, hb34, hb35, hb43, hb53, List.mem_filter]
    refine ⟨hBR_mem, ?_⟩
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
    refine ⟨⟨q34, h34_mem, ?_⟩, ⟨q43, h43_mem, ?_⟩⟩
    · dsimp only [q34, qBR]; rw [q4_tl, q4_tr, q4_br, q4_tr]
      exact ⟨⟨code9_subgrid_of v _ _ _ _ _ _ rfl rfl, code9_subgrid_of v _ _ _ _ _ _ rfl rfl⟩,
              code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl⟩
    · dsimp only [q43, qBR]; rw [q4_tl, q4_bl, q4_br, q4_bl]
      exact ⟨⟨code9_subgrid_of v _ _ _ _ _ _ rfl rfl, code9_subgrid_of v _ _ _ _ _ _ rfl rfl⟩,
              code9_subgrid_eq v _ _ _ _ _ _ _ _ rfl rfl⟩
  have hg7 :
      let col := stripeColor s0F.val s1F.val 0 s3F.val s4F.val r
      [ [atG qTL.g 0 0, atG qTL.g 0 1, atG qTL.g 0 2, atG qTL.g 0 3, col 10, col 11, col 12],
        [atG qTL.g 1 0, atG qTL.g 1 1, atG qTL.g 1 2, atG qTL.g 1 3, col 9,  col 10, col 11],
        [atG qTL.g 2 0, atG qTL.g 2 1, atG qTL.g 2 2, atG qTL.g 2 3, col 8,  col 9,  col 10],
        [atG qTL.g 3 0, atG qTL.g 3 1, atG qTL.g 3 2, atG qBR.g 0 0, atG qBR.g 0 1, atG qBR.g 0 2, atG qBR.g 0 3],
        [col 2, col 3, col 4, atG qBR.g 1 0, atG qBR.g 1 1, atG qBR.g 1 2, atG qBR.g 1 3],
        [col 1, col 2, col 3, atG qBR.g 2 0, atG qBR.g 2 1, atG qBR.g 2 2, atG qBR.g 2 3],
        [col 0, col 1, col 2, atG qBR.g 3 0, atG qBR.g 3 1, atG qBR.g 3 2, atG qBR.g 3 3] ] =
      toGrid 7 (subgrid v 1 1 (by omega) (by omega)) := by
    have ha : ∀ (r' c' dr dc : ℕ) (hr' : r' + 4 ≤ 9) (hc' : c' + 4 ≤ 9) (hdr : dr < 4) (hdc : dc < 4),
        atG (toGrid 4 (subgrid v r' c' hr' hc')) dr dc = (v ⟨r' + dr, by omega⟩ ⟨c' + dc, by omega⟩).val :=
      fun r' c' dr dc hr' hc' hdr hdc => atG_toGrid (subgrid v r' c' hr' hc') ⟨dr, hdr⟩ ⟨dc, hdc⟩
    have hc_eq : ∀ i j (hi : i < 9) (hj : j < 9) (dOff : ℕ), InClean 8 i j → dOff = j + 6 - i →
        stripeColor s0F.val s1F.val 0 s3F.val s4F.val r dOff = (v ⟨i, hi⟩ ⟨j, hj⟩).val := by
      intro i j hi hj dOff hinc heq; subst heq; exact hcell i j hi hj hinc
    dsimp only [qTL, qBR, q4OfGrid]
    have r0 : [atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 0 0,
               atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 0 1,
               atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 0 2,
               atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 0 3,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 10,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 11,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 12] =
              [(v ⟨1, by omega⟩ ⟨1, by omega⟩).val, (v ⟨1, by omega⟩ ⟨2, by omega⟩).val, (v ⟨1, by omega⟩ ⟨3, by omega⟩).val,
               (v ⟨1, by omega⟩ ⟨4, by omega⟩).val, (v ⟨1, by omega⟩ ⟨5, by omega⟩).val, (v ⟨1, by omega⟩ ⟨6, by omega⟩).val,
               (v ⟨1, by omega⟩ ⟨7, by omega⟩).val] := by
      rw [ha 1 1 0 0 _ _ (by omega) (by omega), ha 1 1 0 1 _ _ (by omega) (by omega),
          ha 1 1 0 2 _ _ (by omega) (by omega), ha 1 1 0 3 _ _ (by omega) (by omega),
          hc_eq 1 5 (by omega) (by omega) 10 (by unfold InClean; omega) rfl,
          hc_eq 1 6 (by omega) (by omega) 11 (by unfold InClean; omega) rfl,
          hc_eq 1 7 (by omega) (by omega) 12 (by unfold InClean; omega) rfl]
    have r1 : [atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 1 0,
               atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 1 1,
               atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 1 2,
               atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 1 3,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 9,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 10,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 11] =
              [(v ⟨2, by omega⟩ ⟨1, by omega⟩).val, (v ⟨2, by omega⟩ ⟨2, by omega⟩).val, (v ⟨2, by omega⟩ ⟨3, by omega⟩).val,
               (v ⟨2, by omega⟩ ⟨4, by omega⟩).val, (v ⟨2, by omega⟩ ⟨5, by omega⟩).val, (v ⟨2, by omega⟩ ⟨6, by omega⟩).val,
               (v ⟨2, by omega⟩ ⟨7, by omega⟩).val] := by
      rw [ha 1 1 1 0 _ _ (by omega) (by omega), ha 1 1 1 1 _ _ (by omega) (by omega),
          ha 1 1 1 2 _ _ (by omega) (by omega), ha 1 1 1 3 _ _ (by omega) (by omega),
          hc_eq 2 5 (by omega) (by omega) 9  (by unfold InClean; omega) rfl,
          hc_eq 2 6 (by omega) (by omega) 10 (by unfold InClean; omega) rfl,
          hc_eq 2 7 (by omega) (by omega) 11 (by unfold InClean; omega) rfl]
    have r2 : [atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 2 0,
               atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 2 1,
               atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 2 2,
               atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 2 3,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 8,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 9,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 10] =
              [(v ⟨3, by omega⟩ ⟨1, by omega⟩).val, (v ⟨3, by omega⟩ ⟨2, by omega⟩).val, (v ⟨3, by omega⟩ ⟨3, by omega⟩).val,
               (v ⟨3, by omega⟩ ⟨4, by omega⟩).val, (v ⟨3, by omega⟩ ⟨5, by omega⟩).val, (v ⟨3, by omega⟩ ⟨6, by omega⟩).val,
               (v ⟨3, by omega⟩ ⟨7, by omega⟩).val] := by
      rw [ha 1 1 2 0 _ _ (by omega) (by omega), ha 1 1 2 1 _ _ (by omega) (by omega),
          ha 1 1 2 2 _ _ (by omega) (by omega), ha 1 1 2 3 _ _ (by omega) (by omega),
          hc_eq 3 5 (by omega) (by omega) 8  (by unfold InClean; omega) rfl,
          hc_eq 3 6 (by omega) (by omega) 9  (by unfold InClean; omega) rfl,
          hc_eq 3 7 (by omega) (by omega) 10 (by unfold InClean; omega) rfl]
    have r3 : [atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 3 0,
               atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 3 1,
               atG (toGrid 4 (subgrid v 1 1 (by omega) (by omega))) 3 2,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 0 0,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 0 1,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 0 2,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 0 3] =
              [(v ⟨4, by omega⟩ ⟨1, by omega⟩).val, (v ⟨4, by omega⟩ ⟨2, by omega⟩).val, (v ⟨4, by omega⟩ ⟨3, by omega⟩).val,
               (v ⟨4, by omega⟩ ⟨4, by omega⟩).val, (v ⟨4, by omega⟩ ⟨5, by omega⟩).val, (v ⟨4, by omega⟩ ⟨6, by omega⟩).val,
               (v ⟨4, by omega⟩ ⟨7, by omega⟩).val] := by
      rw [ha 1 1 3 0 _ _ (by omega) (by omega), ha 1 1 3 1 _ _ (by omega) (by omega),
          ha 1 1 3 2 _ _ (by omega) (by omega), ha 4 4 0 0 _ _ (by omega) (by omega),
          ha 4 4 0 1 _ _ (by omega) (by omega), ha 4 4 0 2 _ _ (by omega) (by omega),
          ha 4 4 0 3 _ _ (by omega) (by omega)]
    have r4 : [stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 2,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 3,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 4,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 1 0,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 1 1,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 1 2,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 1 3] =
              [(v ⟨5, by omega⟩ ⟨1, by omega⟩).val, (v ⟨5, by omega⟩ ⟨2, by omega⟩).val, (v ⟨5, by omega⟩ ⟨3, by omega⟩).val,
               (v ⟨5, by omega⟩ ⟨4, by omega⟩).val, (v ⟨5, by omega⟩ ⟨5, by omega⟩).val, (v ⟨5, by omega⟩ ⟨6, by omega⟩).val,
               (v ⟨5, by omega⟩ ⟨7, by omega⟩).val] := by
      rw [hc_eq 5 1 (by omega) (by omega) 2 (by unfold InClean; omega) rfl,
          hc_eq 5 2 (by omega) (by omega) 3 (by unfold InClean; omega) rfl,
          hc_eq 5 3 (by omega) (by omega) 4 (by unfold InClean; omega) rfl,
          ha 4 4 1 0 _ _ (by omega) (by omega), ha 4 4 1 1 _ _ (by omega) (by omega),
          ha 4 4 1 2 _ _ (by omega) (by omega), ha 4 4 1 3 _ _ (by omega) (by omega)]
    have r5 : [stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 1,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 2,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 3,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 2 0,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 2 1,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 2 2,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 2 3] =
              [(v ⟨6, by omega⟩ ⟨1, by omega⟩).val, (v ⟨6, by omega⟩ ⟨2, by omega⟩).val, (v ⟨6, by omega⟩ ⟨3, by omega⟩).val,
               (v ⟨6, by omega⟩ ⟨4, by omega⟩).val, (v ⟨6, by omega⟩ ⟨5, by omega⟩).val, (v ⟨6, by omega⟩ ⟨6, by omega⟩).val,
               (v ⟨6, by omega⟩ ⟨7, by omega⟩).val] := by
      rw [hc_eq 6 1 (by omega) (by omega) 1 (by unfold InClean; omega) rfl,
          hc_eq 6 2 (by omega) (by omega) 2 (by unfold InClean; omega) rfl,
          hc_eq 6 3 (by omega) (by omega) 3 (by unfold InClean; omega) rfl,
          ha 4 4 2 0 _ _ (by omega) (by omega), ha 4 4 2 1 _ _ (by omega) (by omega),
          ha 4 4 2 2 _ _ (by omega) (by omega), ha 4 4 2 3 _ _ (by omega) (by omega)]
    have r6 : [stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 0,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 1,
               stripeColor s0F.val s1F.val 0 s3F.val s4F.val r 2,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 3 0,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 3 1,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 3 2,
               atG (toGrid 4 (subgrid v 4 4 (by omega) (by omega))) 3 3] =
              [(v ⟨7, by omega⟩ ⟨1, by omega⟩).val, (v ⟨7, by omega⟩ ⟨2, by omega⟩).val, (v ⟨7, by omega⟩ ⟨3, by omega⟩).val,
               (v ⟨7, by omega⟩ ⟨4, by omega⟩).val, (v ⟨7, by omega⟩ ⟨5, by omega⟩).val, (v ⟨7, by omega⟩ ⟨6, by omega⟩).val,
               (v ⟨7, by omega⟩ ⟨7, by omega⟩).val] := by
      rw [hc_eq 7 1 (by omega) (by omega) 0 (by unfold InClean; omega) rfl,
          hc_eq 7 2 (by omega) (by omega) 1 (by unfold InClean; omega) rfl,
          hc_eq 7 3 (by omega) (by omega) 2 (by unfold InClean; omega) rfl,
          ha 4 4 3 0 _ _ (by omega) (by omega), ha 4 4 3 1 _ _ (by omega) (by omega),
          ha 4 4 3 2 _ _ (by omega) (by omega), ha 4 4 3 3 _ _ (by omega) (by omega)]
    rw [r0, r1, r2, r3, r4, r5, r6]
    simp only [toGrid, List.ofFn_succ, List.ofFn_zero, subgrid]
    rfl
  have hmem3 : ∀ x : Fin 3, x.val ∈ [0, 1, 2] := fun x => by fin_cases x <;> decide
  have hmem4 : ∀ x : Fin 4, x.val ∈ [0, 1, 2, 3] := fun x => by fin_cases x <;> decide
  have hneq1 : s0F.val ≠ s1F.val := fun h => hne01 (Fin.ext h)
  have hneq2 : s1F.val ≠ 0 := fun h => hne12 (by rw [hs2]; exact Fin.ext h)
  have hneq3 : 0 ≠ s3F.val := fun h => hne23 (by rw [hs2]; exact Fin.ext h)
  have hneq4 : s3F.val ≠ s4F.val := fun h => hne34 (Fin.ext h)
  unfold centers7
  refine mem_foldl_of_mem [0, 1, 2] _
    (mono_foldl _ _ fun _ => mono_foldl _ _ fun _ =>
      mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ =>
        mono_ite _ _ (mono_foldl _ _ fun _ => mono_foldl _ _ fun _ => mono_cons _))))
    [] r (hmem3 rF) _ fun aR => ?_
  refine mem_foldl_of_mem [0, 1, 2, 3] _
    (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ =>
      mono_ite _ _ (mono_foldl _ _ fun _ => mono_foldl _ _ fun _ => mono_cons _))))
    aR s0F.val (hmem4 s0F) _ fun a0 => ?_
  refine mem_foldl_of_mem [0, 1, 2, 3] _
    (mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ =>
      mono_ite _ _ (mono_foldl _ _ fun _ => mono_foldl _ _ fun _ => mono_cons _))))
    a0 s1F.val (hmem4 s1F) _ fun a1 => ?_
  rw [if_neg (by simp [hneq1, hneq2])]
  refine mem_foldl_of_mem [0, 1, 2, 3] _
    (mono_ite _ _ (mono_foldl _ _ fun _ => mono_ite _ _ (mono_foldl _ _ fun _ => mono_foldl _ _ fun _ => mono_cons _)))
    a1 s3F.val (hmem4 s3F) _ fun a3 => ?_
  rw [if_neg (by simp [hneq3])]
  refine mem_foldl_of_mem [0, 1, 2, 3] _
    (mono_ite _ _ (mono_foldl _ _ fun _ => mono_foldl _ _ fun _ => mono_cons _))
    a3 s4F.val (hmem4 s4F) _ fun a4 => ?_
  rw [if_neg (by simp [hneq4])]
  refine mem_foldl_of_mem _ _ (mono_foldl _ _ fun _ => mono_cons _) a4 qTL hTL_filt _ fun aTL => ?_
  refine mem_foldl_of_mem _ _ (mono_cons _) aTL qBR hBR_filt _ fun aBR => ?_
  rw [hg7]
  exact List.mem_cons.mpr (Or.inl rfl)

private theorem a_8 : a 8 = 11893600 := by
  have h := card_from_centers (n := 8) (by omega) centers7 (fun _ => true) 1486700 chk_centers7 centers7_complete
  rw [h.1]


-- ============================================================================
-- Section C: Border Seam Lemmas, Bijection a(n+3) = 100*a(n) (n >= 6), Main
-- ============================================================================

private theorem bl_d33_border (u : Fin 4 → Fin 4 → Fin 4) (hu : Good u)
    (hd : IsDiag33 (subgrid u 1 0 (by omega) (by omega))) :
    (u 1 0 = u 1 1 → u 1 1 = u 1 2 →
      u 0 0 = u 1 0 ∧ u 0 1 = u 1 0 ∧ u 2 3 = u 1 0 ∧ u 3 3 = u 1 0) ∧
    (u 1 0 ≠ u 1 1 →
      u 0 1 = u 1 1 ∧ u 0 2 = u 1 1 ∧ u 1 3 = u 1 1 ∧ u 2 3 = u 1 1) ∧
    (u 1 0 = u 1 1 → u 1 1 ≠ u 1 2 →
      (u 1 2 - u 1 0).val ≤ (u 0 1 - u 1 0).val ∧ u 0 2 = u 1 2 ∧ u 0 3 = u 1 2 ∧
      u 1 3 = u 1 2 ∧ 1 ≤ (u 2 3 - u 1 0).val ∧ (u 2 3 - u 1 0).val ≤ (u 1 2 - u 1 0).val) := by
  have h := (master44_B1_sound u hu).2.2.2.2.2.2.2.2.2.2
  let u' := shiftV (-u 0 0) u
  have hd' : isD33Code (normCode33G (toGrid 4 u') 1 0) = true := by
    rw [normCode33G_toGrid u' 1 0 (by omega) (by omega)]
    have hs : (subgrid u' 1 0 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
        shiftV (-u 0 0) (subgrid u 1 0 (by omega) (by omega)) := rfl
    rw [hs, normCode33_shift, isD33Code_iff]
    exact hd
  unfold pBlD33Border at h
  dsimp only at h
  rw [hd', Bool.not_true, Bool.false_or] at h
  have h10 : atG (toGrid 4 (shiftV (-u 0 0) u)) 1 0 = (u' 1 0).val := atG_toGrid u' 1 0
  have h11 : atG (toGrid 4 (shiftV (-u 0 0) u)) 1 1 = (u' 1 1).val := atG_toGrid u' 1 1
  have h12 : atG (toGrid 4 (shiftV (-u 0 0) u)) 1 2 = (u' 1 2).val := atG_toGrid u' 1 2
  have h00 : atG (toGrid 4 (shiftV (-u 0 0) u)) 0 0 = (u' 0 0).val := atG_toGrid u' 0 0
  have h01 : atG (toGrid 4 (shiftV (-u 0 0) u)) 0 1 = (u' 0 1).val := atG_toGrid u' 0 1
  have h02 : atG (toGrid 4 (shiftV (-u 0 0) u)) 0 2 = (u' 0 2).val := atG_toGrid u' 0 2
  have h03 : atG (toGrid 4 (shiftV (-u 0 0) u)) 0 3 = (u' 0 3).val := atG_toGrid u' 0 3
  have h13 : atG (toGrid 4 (shiftV (-u 0 0) u)) 1 3 = (u' 1 3).val := atG_toGrid u' 1 3
  have h23 : atG (toGrid 4 (shiftV (-u 0 0) u)) 2 3 = (u' 2 3).val := atG_toGrid u' 2 3
  have h33 : atG (toGrid 4 (shiftV (-u 0 0) u)) 3 3 = (u' 3 3).val := atG_toGrid u' 3 3
  rw [h10, h11, h12, h00, h01, h02, h03, h13, h23, h33] at h
  have heq : ∀ i1 j1 i2 j2 : Fin 4, ((u' i1 j1).val == (u' i2 j2).val) = true ↔ u i1 j1 = u i2 j2 := by
    intro i1 j1 i2 j2
    simp only [beq_iff_eq, Fin.val_inj, u', shiftV, add_left_inj]
  have heqf : ∀ i1 j1 i2 j2 : Fin 4, u i1 j1 ≠ u i2 j2 → ((u' i1 j1).val == (u' i2 j2).val) = false := by
    intro i1 j1 i2 j2 hne
    exact beq_false_of_ne fun hv => hne ((heq i1 j1 i2 j2).mp (beq_iff_eq.mpr hv))
  have hsub : ∀ i1 j1 i2 j2 : Fin 4, sub4 (u' i1 j1).val (u' i2 j2).val = (u i1 j1 - u i2 j2).val := by
    intro i1 j1 i2 j2
    rw [sub4_eq_fin]
    dsimp only [u', shiftV]
    rw [fin4_add_sub_add]
  refine ⟨fun h01 h12 => ?_, fun h01 => ?_, fun h01 h12 => ?_⟩
  · have b1 : ((u' 1 0).val == (u' 1 1).val) = true := (heq 1 0 1 1).mpr h01
    have b2 : ((u' 1 1).val == (u' 1 2).val) = true := (heq 1 1 1 2).mpr h12
    rw [b1, b2] at h
    simp only [Bool.and_self, ↓reduceIte, Bool.and_eq_true, heq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · have b1 : ((u' 1 0).val == (u' 1 1).val) = false := heqf 1 0 1 1 h01
    have b1' : ((u' 1 0).val != (u' 1 1).val) = true := by simp [bne, b1]
    rw [b1, b1'] at h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, heq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · have b1 : ((u' 1 0).val == (u' 1 1).val) = true := (heq 1 0 1 1).mpr h01
    have b2 : ((u' 1 1).val == (u' 1 2).val) = false := heqf 1 1 1 2 h12
    have b1' : ((u' 1 0).val != (u' 1 1).val) = false := by simp [bne, b1]
    rw [b1, b2, b1'] at h
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, hsub, heq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2.1, h.2.2⟩

private theorem topRight_border {m : ℕ} (hm : 6 ≤ m)
    (v : Fin (m + 1) → Fin (m + 1) → Fin 4) (hv : IsDiag hm v)
    (c : ℕ) (hc1 : 3 ≤ c) (hc2 : c + 3 ≤ m) :
    let r : ℤ := ((diagPhase hm v).val : ℤ)
    let sc := diagColorZ hm v
    ((c : ℤ) % 3 ≠ r → ((c : ℤ) + 1) % 3 ≠ r →
      v ⟨0, by omega⟩ ⟨c, by omega⟩ = sc (c : ℤ) ∧
      v ⟨0, by omega⟩ ⟨c + 1, by omega⟩ = sc (c : ℤ) ∧
      v ⟨m - 1 - c, by omega⟩ ⟨m, by omega⟩ = sc (c : ℤ) ∧
      v ⟨m - c, by omega⟩ ⟨m, by omega⟩ = sc (c : ℤ)) ∧
    ((c : ℤ) % 3 = r →
      v ⟨0, by omega⟩ ⟨c + 1, by omega⟩ = sc (c : ℤ) ∧
      v ⟨0, by omega⟩ ⟨c + 2, by omega⟩ = sc (c : ℤ) ∧
      v ⟨m - 2 - c, by omega⟩ ⟨m, by omega⟩ = sc (c : ℤ) ∧
      v ⟨m - 1 - c, by omega⟩ ⟨m, by omega⟩ = sc (c : ℤ)) ∧
    (((c : ℤ) + 1) % 3 = r →
      (sc ((c : ℤ) + 1) - sc (c : ℤ)).val ≤ (v ⟨0, by omega⟩ ⟨c + 1, by omega⟩ - sc (c : ℤ)).val ∧
      v ⟨0, by omega⟩ ⟨c + 2, by omega⟩ = sc ((c : ℤ) + 1) ∧
      v ⟨0, by omega⟩ ⟨c + 3, by omega⟩ = sc ((c : ℤ) + 1) ∧
      v ⟨m - 2 - c, by omega⟩ ⟨m, by omega⟩ = sc ((c : ℤ) + 1) ∧
      1 ≤ (v ⟨m - 1 - c, by omega⟩ ⟨m, by omega⟩ - sc (c : ℤ)).val ∧
      (v ⟨m - 1 - c, by omega⟩ ⟨m, by omega⟩ - sc (c : ℤ)).val ≤ (sc ((c : ℤ) + 1) - sc (c : ℤ)).val) := by
  have hcl := hasCleanStripes_all hm v hv
  let uT : Fin 4 → Fin 4 → Fin 4 := subgrid v 0 c (by omega) (by omega)
  have huT : Good uT := good_subgrid v hv.1 0 c (by omega) (by omega)
  have hdT : IsDiag33 (subgrid uT 1 0 (by omega) (by omega)) := by
    rw [subgrid_subgrid]
    have h := hcl 1 c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have e : (subgrid v (0 + 1) (c + 0) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
        subgrid v 1 c (by omega) (by omega) := subgrid3_congr v _ _ _ _ (by omega) (by omega)
    rw [e]; exact h
  have hT := bl_d33_border uT huT hdT
  let uR : Fin 4 → Fin 4 → Fin 4 := subgrid v (m - 3 - c) (m - 3) (by omega) (by omega)
  have huR : Good uR := good_subgrid v hv.1 (m - 3 - c) (m - 3) (by omega) (by omega)
  have hdR : IsDiag33 (subgrid uR 1 0 (by omega) (by omega)) := by
    rw [subgrid_subgrid]
    have h := hcl (m - 2 - c) (m - 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have e : (subgrid v (m - 3 - c + 1) (m - 3 + 0) (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
        subgrid v (m - 2 - c) (m - 3) (by omega) (by omega) := subgrid3_congr v _ _ _ _ (by omega) (by omega)
    rw [e]; exact h
  have hR := bl_d33_border uR huR hdR
  have hscT : ∀ j : Fin 3, uT 1 ⟨j.val, by omega⟩ = diagColorZ hm v ((c : ℤ) - 1 + (j.val : ℤ)) := by
    intro j
    dsimp only [uT, subgrid]
    simp only [Fin.val_one]
    rw [inClean_eq_diagColorZ hm v hcl (0 + 1) (c + j.val) (by unfold InClean; omega)]
    congr 1; omega
  have hscR : ∀ j : Fin 3, uR 1 ⟨j.val, by omega⟩ = diagColorZ hm v ((c : ℤ) - 1 + (j.val : ℤ)) := by
    intro j
    dsimp only [uR, subgrid]
    simp only [Fin.val_one]
    rw [inClean_eq_diagColorZ hm v hcl (m - 3 - c + 1) (m - 3 + j.val) (by unfold InClean; omega)]
    congr 1; omega
  have t10 : uT 1 0 = diagColorZ hm v ((c : ℤ) - 1) := by simpa using hscT 0
  have t11 : uT 1 1 = diagColorZ hm v (c : ℤ) := by simpa using hscT 1
  have t12 : uT 1 2 = diagColorZ hm v ((c : ℤ) + 1) := by rw [show uT 1 2 = uT 1 ⟨(2 : Fin 3).val, by omega⟩ from rfl, hscT 2]; congr 1; dsimp; omega
  have r10 : uR 1 0 = diagColorZ hm v ((c : ℤ) - 1) := by simpa using hscR 0
  have r11 : uR 1 1 = diagColorZ hm v (c : ℤ) := by simpa using hscR 1
  have r12 : uR 1 2 = diagColorZ hm v ((c : ℤ) + 1) := by rw [show uR 1 2 = uR 1 ⟨(2 : Fin 3).val, by omega⟩ from rfl, hscR 2]; congr 1; dsimp; omega
  have hj1 := diagColorZ_jump_iff hm v hv ((c : ℤ) - 1) (by omega) (by omega)
  have hj2 := diagColorZ_jump_iff hm v hv (c : ℤ) (by omega) (by omega)
  have e_cm1 : (c : ℤ) - 1 + 1 = (c : ℤ) := by omega
  rw [e_cm1] at hj1
  have eT : ∀ k : Fin 4, uT 0 k = v ⟨0, by omega⟩ ⟨c + k.val, by omega⟩ := fun k => by
    dsimp only [uT, subgrid]; exact congr_arg₂ v (Fin.ext (by simp)) (Fin.ext (by simp))
  have eR1 : uR 1 3 = v ⟨m - 2 - c, by omega⟩ ⟨m, by omega⟩ := by
    dsimp only [uR, subgrid]; exact congr_arg₂ v (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have eR2 : uR 2 3 = v ⟨m - 1 - c, by omega⟩ ⟨m, by omega⟩ := by
    dsimp only [uR, subgrid]; exact congr_arg₂ v (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have eR3 : uR 3 3 = v ⟨m - c, by omega⟩ ⟨m, by omega⟩ := by
    dsimp only [uR, subgrid]; exact congr_arg₂ v (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  dsimp only
  refine ⟨fun h1 h2 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · have eq01 : diagColorZ hm v ((c : ℤ) - 1) = diagColorZ hm v (c : ℤ) := by
      by_contra hne; exact h1 (hj1.mp hne)
    have eq12 : diagColorZ hm v (c : ℤ) = diagColorZ hm v ((c : ℤ) + 1) := by
      by_contra hne; exact h2 (hj2.mp hne)
    have aT := hT.1 (by rw [t10, t11, eq01]) (by rw [t11, t12, eq12])
    have aR := hR.1 (by rw [r10, r11, eq01]) (by rw [r11, r12, eq12])
    rw [eT 0, eT 1, t10, eq01] at aT
    rw [eR2, eR3, r10, eq01] at aR
    exact ⟨aT.1, aT.2.1, aR.2.2.1, aR.2.2.2⟩
  · have ne01 : diagColorZ hm v ((c : ℤ) - 1) ≠ diagColorZ hm v (c : ℤ) := hj1.mpr h1
    have aT := hT.2.1 (by rw [t10, t11]; exact ne01)
    have aR := hR.2.1 (by rw [r10, r11]; exact ne01)
    rw [eT 1, eT 2, t11] at aT
    rw [eR1, eR2, r11] at aR
    exact ⟨aT.1, aT.2.1, aR.2.2.1, aR.2.2.2⟩
  · have h1 : (c : ℤ) % 3 ≠ ((diagPhase hm v).val : ℤ) := by omega
    have eq01 : diagColorZ hm v ((c : ℤ) - 1) = diagColorZ hm v (c : ℤ) := by
      by_contra hne; exact h1 (hj1.mp hne)
    have ne12 : diagColorZ hm v (c : ℤ) ≠ diagColorZ hm v ((c : ℤ) + 1) := hj2.mpr h2
    have aT := hT.2.2 (by rw [t10, t11, eq01]) (by rw [t11, t12]; exact ne12)
    have aR := hR.2.2 (by rw [r10, r11, eq01]) (by rw [r11, r12]; exact ne12)
    rw [eT 1, eT 2, eT 3, t10, t12, eq01] at aT
    rw [eR1, eR2, r10, r12, eq01] at aR
    exact ⟨aT.1, aT.2.1, aT.2.2.1, aR.2.2.2.1, aR.2.2.2.2.1, aR.2.2.2.2.2⟩

private def rotPhase (r : Fin 3) : Fin 3 := ⟨(4 - r.val) % 3, by omega⟩

private theorem rotPhase_rotPhase (r : Fin 3) : rotPhase (rotPhase r) = r := by
  fin_cases r <;> decide

private theorem diagColorZ_rot180 {m : ℕ} (hm : 6 ≤ m)
    (v : Fin (m + 1) → Fin (m + 1) → Fin 4) (hv : IsDiag hm v)
    (d : ℤ) (hd1 : -(m - 2 : ℤ) ≤ d) (hd2 : d ≤ (m - 2 : ℤ)) :
    diagColorZ hm (rot180V v) d = diagColorZ hm v (-d) := by
  have hc1 := hasCleanStripes_all hm v hv
  have hc2 := hasCleanStripes_all hm (rot180V v) (isDiag_rot180 hm v hv)
  have hstep : ∀ i j (hinc : InClean m i j), (j : ℤ) - (i : ℤ) = d →
      diagColorZ hm (rot180V v) d = diagColorZ hm v (-d) := by
    intro i j hinc hji
    have hrev : InClean m (m - i) (m - j) := by unfold InClean at hinc ⊢; omega
    have h1 := inClean_eq_diagColorZ hm (rot180V v) hc2 i j hinc
    have h2 := inClean_eq_diagColorZ hm v hc1 (m - i) (m - j) hrev
    have hr : rot180V v ⟨i, by unfold InClean at hinc; omega⟩ ⟨j, by unfold InClean at hinc; omega⟩ =
        v ⟨m - i, by unfold InClean at hrev; omega⟩ ⟨m - j, by unfold InClean at hrev; omega⟩ := by
      dsimp only [rot180V]
      exact congr_arg₂ v (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega))
    rw [hji] at h1
    rw [← h1, hr, h2]
    congr 1; unfold InClean at hinc; omega
  by_cases hneg : d ≤ -2
  · exact hstep ((-d).toNat + 1) 1 (by unfold InClean; omega) (by omega)
  · by_cases hm1 : d = -1
    · exact hstep 3 2 (by unfold InClean; omega) (by omega)
    · by_cases h0 : d = 0
      · exact hstep 2 2 (by unfold InClean; omega) (by omega)
      · by_cases h1 : d = 1
        · exact hstep 2 3 (by unfold InClean; omega) (by omega)
        · exact hstep 1 (d.toNat + 1) (by unfold InClean; omega) (by omega)

private theorem diagPhase_rot180 {m : ℕ} (hm : 6 ≤ m)
    (v : Fin (m + 1) → Fin (m + 1) → Fin 4) (hv : IsDiag hm v) :
    diagPhase hm (rot180V v) = rotPhase (diagPhase hm v) := by
  have hrv := isDiag_rot180 hm v hv
  have h1 := diagColorZ_jump_iff hm (rot180V v) hrv (-1) (by omega) (by omega)
  have h2 := diagColorZ_jump_iff hm (rot180V v) hrv 0 (by omega) (by omega)
  have g1 := diagColorZ_jump_iff hm v hv 0 (by omega) (by omega)
  have g2 := diagColorZ_jump_iff hm v hv (-1) (by omega) (by omega)
  have e1 : (-1 : ℤ) + 1 = 0 := by omega
  have e2 : (0 : ℤ) + 1 = 1 := by omega
  rw [e1] at h1 g2; rw [e2] at h2 g1
  rw [diagColorZ_rot180 hm v hv (-1) (by omega) (by omega),
      diagColorZ_rot180 hm v hv 0 (by omega) (by omega)] at h1
  rw [diagColorZ_rot180 hm v hv 0 (by omega) (by omega),
      diagColorZ_rot180 hm v hv 1 (by omega) (by omega)] at h2
  have en1 : -(-1 : ℤ) = 1 := by omega
  have en0 : -(0 : ℤ) = 0 := by omega
  rw [en1, en0] at h1; rw [en0] at h2
  have eq1 : ((0 : ℤ) % 3 = ((diagPhase hm (rot180V v)).val : ℤ)) ↔
      ((1 : ℤ) % 3 = ((diagPhase hm v).val : ℤ)) := by
    rw [← h1, ne_comm, g1]
  have eq2 : ((1 : ℤ) % 3 = ((diagPhase hm (rot180V v)).val : ℤ)) ↔
      ((0 : ℤ) % 3 = ((diagPhase hm v).val : ℤ)) := by
    rw [← h2, ne_comm, g2]
  have hp1 := (diagPhase hm (rot180V v)).isLt
  have hp2 := (diagPhase hm v).isLt
  apply Fin.ext
  dsimp only [rotPhase]
  by_cases c0 : (diagPhase hm v).val = 0
  · have : (diagPhase hm (rot180V v)).val = 1 := by have := eq2.mpr (by omega); omega
    omega
  · by_cases c1 : (diagPhase hm v).val = 1
    · have : (diagPhase hm (rot180V v)).val = 0 := by have := eq1.mpr (by omega); omega
      omega
    · have hne0 : (diagPhase hm (rot180V v)).val ≠ 0 := fun h => c1 (by have := eq1.mp (by omega); omega)
      have hne1 : (diagPhase hm (rot180V v)).val ≠ 1 := fun h => c0 (by have := eq2.mp (by omega); omega)
      omega

private def kR (n : ℕ) (r : Fin 3) : ℤ :=
  if ((n : ℤ) - 4) % 3 = (r.val : ℤ) then (n : ℤ) - 4
  else if ((n : ℤ) - 3) % 3 = (r.val : ℤ) then (n : ℤ) - 3
  else (n : ℤ) - 2

private def kL (n : ℕ) (r : Fin 3) : ℤ := -(kR n (rotPhase r)) - 2

private theorem kR_bounds (n : ℕ) (r : Fin 3) :
    (n : ℤ) - 4 ≤ kR n r ∧ kR n r ≤ (n : ℤ) - 2 ∧ kR n r % 3 = (r.val : ℤ) := by
  have hr := r.isLt
  unfold kR
  split_ifs <;> omega

private theorem kL_bounds (n : ℕ) (r : Fin 3) :
    -(n : ℤ) ≤ kL n r ∧ kL n r ≤ -((n : ℤ) - 2) ∧ kL n r % 3 = (r.val : ℤ) := by
  have hb := kR_bounds n (rotPhase r)
  have hr := r.isLt
  unfold kL
  have hrm : ((rotPhase r).val : ℤ) = ((4 - r.val) % 3 : ℕ) := rfl
  rw [hrm] at hb
  omega

private theorem kR_rotPhase (n : ℕ) (r : Fin 3) : kR n (rotPhase r) = -(kL n r) - 2 := by
  unfold kL; omega

private theorem kL_rotPhase (n : ℕ) (r : Fin 3) : kL n (rotPhase r) = -(kR n r) - 2 := by
  unfold kL; rw [rotPhase_rotPhase]

private theorem g_border_kR {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hg : IsDiag hn g) :
    let kr := kR n (diagPhase hn g)
    let bR := diagColorZ hn g kr
    g ⟨0, by omega⟩ ⟨(kr + 1).toNat, by have := (kR_bounds n (diagPhase hn g)).2.1; omega⟩ = bR ∧
    g ⟨0, by omega⟩ ⟨(kr + 2).toNat, by have := (kR_bounds n (diagPhase hn g)).2.1; omega⟩ = bR ∧
    g ⟨(n - (kr + 1)).toNat, by have := (kR_bounds n (diagPhase hn g)).1; omega⟩ ⟨n, by omega⟩ = bR ∧
    g ⟨(n - (kr + 2)).toNat, by have := (kR_bounds n (diagPhase hn g)).1; omega⟩ ⟨n, by omega⟩ = bR := by
  have hb := kR_bounds n (diagPhase hn g)
  set kr := kR n (diagPhase hn g)
  set bR := diagColorZ hn g kr
  have htr := topRight_border hn g hg (n - 3) (by omega) (by omega)
  have hcases : kr = (n : ℤ) - 4 ∨ kr = (n : ℤ) - 3 ∨ kr = (n : ℤ) - 2 := by omega
  rcases hcases with hk | hk | hk
  · have h := htr.1 (by omega) (by omega)
    have hsc : diagColorZ hn g ((n - 3 : ℕ) : ℤ) = bR :=
      diagColorZ_eq_of_div3 hn g hg _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hsc] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert h.1 using 2; exact Fin.ext (by dsimp; omega)
    · convert h.2.1 using 2; exact Fin.ext (by dsimp; omega)
    · convert h.2.2.2 using 2; exact Fin.ext (by dsimp; omega)
    · convert h.2.2.1 using 2; exact Fin.ext (by dsimp; omega)
  · have h := htr.2.1 (by omega)
    have hsc : diagColorZ hn g ((n - 3 : ℕ) : ℤ) = bR :=
      diagColorZ_eq_of_div3 hn g hg _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hsc] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert h.1 using 2; exact Fin.ext (by dsimp; omega)
    · convert h.2.1 using 2; exact Fin.ext (by dsimp; omega)
    · convert h.2.2.2 using 2; exact Fin.ext (by dsimp; omega)
    · convert h.2.2.1 using 2; exact Fin.ext (by dsimp; omega)
  · have h := htr.2.2 (by omega)
    have hsc : diagColorZ hn g (((n - 3 : ℕ) : ℤ) + 1) = bR :=
      diagColorZ_eq_of_div3 hn g hg _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hsc] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert h.2.1 using 2; exact Fin.ext (by dsimp; omega)
    · convert h.2.2.1 using 2; exact Fin.ext (by dsimp; omega)
    · convert h.2.2.2.1 using 2; exact Fin.ext (by dsimp; omega)
    · convert h.2.2.1 using 2
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext (by dsimp; omega)

private theorem G_borders {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4)
    (hG : IsDiag (by omega : 6 ≤ n + 3) G) :
    let hn3 : 6 ≤ n + 3 := by omega
    let kr := kR n (diagPhase hn3 G)
    let bR := diagColorZ hn3 G kr
    let cR := diagColorZ hn3 G (kr + 3)
    bR ≠ cR ∧
    G ⟨0, by omega⟩ ⟨(kr + 1).toNat, by have := (kR_bounds n (diagPhase hn3 G)).2.1; omega⟩ = bR ∧
    G ⟨0, by omega⟩ ⟨(kr + 2).toNat, by have := (kR_bounds n (diagPhase hn3 G)).2.1; omega⟩ = bR ∧
    G ⟨(n + 3 - (kr + 1)).toNat, by have := (kR_bounds n (diagPhase hn3 G)).1; omega⟩ ⟨n + 3, by omega⟩ = bR ∧
    G ⟨(n + 3 - (kr + 2)).toNat, by have := (kR_bounds n (diagPhase hn3 G)).1; omega⟩ ⟨n + 3, by omega⟩ = bR ∧
    (cR - bR).val ≤ (G ⟨0, by omega⟩ ⟨(kr + 3).toNat, by have := (kR_bounds n (diagPhase hn3 G)).2.1; omega⟩ - bR).val ∧
    G ⟨0, by omega⟩ ⟨(kr + 4).toNat, by have := (kR_bounds n (diagPhase hn3 G)).2.1; omega⟩ = cR ∧
    G ⟨0, by omega⟩ ⟨(kr + 5).toNat, by have := (kR_bounds n (diagPhase hn3 G)).2.1; omega⟩ = cR ∧
    G ⟨(n + 3 - (kr + 4)).toNat, by have := (kR_bounds n (diagPhase hn3 G)).1; omega⟩ ⟨n + 3, by omega⟩ = cR ∧
    G ⟨(n + 3 - (kr + 5)).toNat, by have := (kR_bounds n (diagPhase hn3 G)).1; omega⟩ ⟨n + 3, by omega⟩ = cR ∧
    1 ≤ (G ⟨(n + 3 - (kr + 3)).toNat, by have := (kR_bounds n (diagPhase hn3 G)).1; omega⟩ ⟨n + 3, by omega⟩ - bR).val ∧
    (G ⟨(n + 3 - (kr + 3)).toNat, by have := (kR_bounds n (diagPhase hn3 G)).1; omega⟩ ⟨n + 3, by omega⟩ - bR).val ≤ (cR - bR).val := by
  have hn3 : 6 ≤ n + 3 := by omega
  have hb := kR_bounds n (diagPhase hn3 G)
  set kr := kR n (diagPhase hn3 G)
  set bR := diagColorZ hn3 G kr
  set cR := diagColorZ hn3 G (kr + 3)
  have hne : bR ≠ cR := diagColorZ_ne_of_adj_div3 hn3 G hG kr (kr + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h1 := (topRight_border hn3 G hG (kr + 1).toNat (by omega) (by omega)).1 (by omega) (by omega)
  have hsc1 : diagColorZ hn3 G (((kr + 1).toNat : ℕ) : ℤ) = bR :=
    diagColorZ_eq_of_div3 hn3 G hG _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hsc1] at h1
  have h2 := (topRight_border hn3 G hG (kr + 2).toNat (by omega) (by omega)).2.2 (by omega)
  have hsc2a : diagColorZ hn3 G (((kr + 2).toNat : ℕ) : ℤ) = bR :=
    diagColorZ_eq_of_div3 hn3 G hG _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsc2b : diagColorZ hn3 G ((((kr + 2).toNat : ℕ) : ℤ) + 1) = cR :=
    diagColorZ_eq_of_div3 hn3 G hG _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hsc2a, hsc2b] at h2
  have hkr5_r : G ⟨(n + 3 - (kr + 5)).toNat, by omega⟩ ⟨n + 3, by omega⟩ = cR := by
    by_cases hke : kr = (n : ℤ) - 2
    · convert h2.2.2.1 using 2
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext (by dsimp; omega)
    · have h3 := (topRight_border hn3 G hG (kr + 3).toNat (by omega) (by omega)).2.1 (by omega)
      have hsc3 : diagColorZ hn3 G (((kr + 3).toNat : ℕ) : ℤ) = cR :=
        diagColorZ_eq_of_div3 hn3 G hG _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hsc3] at h3
      convert h3.2.2.1 using 2; exact Fin.ext (by dsimp; omega)
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hkr5_r, ?_, ?_⟩
  · convert h1.1 using 2
  · convert h1.2.1 using 2; exact Fin.ext (by dsimp; omega)
  · convert h1.2.2.2 using 2; exact Fin.ext (by dsimp; omega)
  · convert h1.2.2.1 using 2; exact Fin.ext (by dsimp; omega)
  · convert h2.1 using 4; exact Fin.ext (by dsimp; omega)
  · convert h2.2.1 using 2; exact Fin.ext (by dsimp; omega)
  · convert h2.2.2.1 using 2; exact Fin.ext (by dsimp; omega)
  · convert h2.2.2.2.1 using 2; exact Fin.ext (by dsimp; omega)
  · convert h2.2.2.2.2.1 using 4; exact Fin.ext (by dsimp; omega)
  · convert h2.2.2.2.2.2 using 4; exact Fin.ext (by dsimp; omega)

private theorem G_rborder_kr_eq_n2 {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4)
    (hG : IsDiag (by omega : 6 ≤ n + 3) G)
    (hkr : kR n (diagPhase (by omega : 6 ≤ n + 3) G) = (n : ℤ) - 2) :
    let hn3 : 6 ≤ n + 3 := by omega
    let aR := diagColorZ hn3 G ((n : ℤ) - 3)
    let bR := diagColorZ hn3 G ((n : ℤ) - 2)
    aR ≠ bR ∧
    1 ≤ (G ⟨5, by omega⟩ ⟨n + 3, by omega⟩ - aR).val ∧
    (G ⟨5, by omega⟩ ⟨n + 3, by omega⟩ - aR).val ≤ (bR - aR).val := by
  have hn3 : 6 ≤ n + 3 := by omega
  have hb := kR_bounds n (diagPhase hn3 G)
  have hne : diagColorZ hn3 G ((n : ℤ) - 3) ≠ diagColorZ hn3 G ((n : ℤ) - 2) :=
    diagColorZ_ne_of_adj_div3 hn3 G hG ((n : ℤ) - 3) ((n : ℤ) - 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h := (topRight_border hn3 G hG (n - 3) (by omega) (by omega)).2.2 (by omega)
  have e1 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  have e2 : (n : ℤ) - 3 + 1 = (n : ℤ) - 2 := by omega
  rw [e1, e2] at h
  refine ⟨hne, ?_, ?_⟩
  · convert h.2.2.2.2.1 using 4; exact Fin.ext (by dsimp; omega)
  · convert h.2.2.2.2.2 using 4; exact Fin.ext (by dsimp; omega)

private def isChoice10 (p : Fin 4 × Fin 4 × Fin 4) : Prop :=
  1 ≤ p.1.val ∧ p.1.val ≤ p.2.1.val ∧ 1 ≤ p.2.2.val ∧ p.2.2.val ≤ p.1.val

private instance : DecidablePred isChoice10 := fun p => by
  unfold isChoice10; infer_instance

private abbrev Choice10 := { p : Fin 4 × Fin 4 × Fin 4 // isChoice10 p }

private theorem card_choice10 : Fintype.card Choice10 = 10 := by decide

private def expandDiag {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (cR cL : Choice10) : Fin (n + 4) → Fin (n + 4) → Fin 4 :=
  let r := diagPhase hn g
  let kr := kR n r
  let kl := kL n r
  let bR := diagColorZ hn g kr
  let bL := diagColorZ hn g (kl + 2)
  let dcR := cR.1.1; let dxR := cR.1.2.1; let dyR := cR.1.2.2
  let dcL := cL.1.1; let dxL := cL.1.2.1; let dyL := cL.1.2.2
  fun i j =>
    let d : ℤ := (j.val : ℤ) - (i.val : ℤ)
    if h1 : kr + 6 ≤ d then
      g ⟨i.val, by have := (kR_bounds n r).1; omega⟩ ⟨j.val - 3, by have := (kR_bounds n r).1; omega⟩ + dcR
    else if h2 : kr + 3 ≤ d then
      if d = kr + 3 ∧ i.val = 0 then bR + dxR
      else if d = kr + 3 ∧ j.val = n + 3 then bR + dyR
      else bR + dcR
    else if h3 : d ≤ kl - 4 then
      g ⟨i.val - 3, by have := (kL_bounds n r).2.1; omega⟩ ⟨j.val, by have := (kL_bounds n r).2.1; omega⟩ + dcL
    else if h4 : d ≤ kl - 1 then
      if d = kl - 1 ∧ i.val = n + 3 then bL + dxL
      else if d = kl - 1 ∧ j.val = 0 then bL + dyL
      else bL + dcL
    else if h5 : i.val = 0 ∨ j.val = 0 ∨ i.val + j.val ≤ 3 then
      g ⟨i.val, by have := (kL_bounds n r).1; omega⟩ ⟨j.val, by have := (kR_bounds n r).2.1; omega⟩
    else if h6 : i.val = n + 3 ∨ j.val = n + 3 ∨ (n + 3 - i.val) + (n + 3 - j.val) ≤ 3 then
      g ⟨i.val - 3, by have := (kR_bounds n r).2.1; omega⟩ ⟨j.val - 3, by have := (kL_bounds n r).1; omega⟩
    else if (n : ℤ) - 2 < d then bR
    else if d < -((n : ℤ) - 2) then bL
    else diagColorZ hn g d

private theorem rot180V_expandDiag {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hg : IsDiag hn g) (cR cL : Choice10) :
    rot180V (expandDiag hn g cR cL) = expandDiag hn (rot180V g) cL cR := by
  funext i j
  dsimp only [rot180V, expandDiag]
  have hph : diagPhase hn (rot180V g) = rotPhase (diagPhase hn g) := diagPhase_rot180 hn g hg
  have hkr' : kR n (diagPhase hn (rot180V g)) = -(kL n (diagPhase hn g)) - 2 := by
    rw [hph, kR_rotPhase]
  have hkl' : kL n (diagPhase hn (rot180V g)) = -(kR n (diagPhase hn g)) - 2 := by
    rw [hph, kL_rotPhase]
  have hkrB := kR_bounds n (diagPhase hn g)
  have hklB := kL_bounds n (diagPhase hn g)
  have hbR' : diagColorZ hn (rot180V g) (kR n (diagPhase hn (rot180V g))) =
      diagColorZ hn g (kL n (diagPhase hn g) + 2) := by
    rw [diagColorZ_rot180 hn g hg _ (by omega) (by omega)]
    congr 1; omega
  have hbL' : diagColorZ hn (rot180V g) (kL n (diagPhase hn (rot180V g)) + 2) =
      diagColorZ hn g (kR n (diagPhase hn g)) := by
    rw [diagColorZ_rot180 hn g hg _ (by omega) (by omega)]
    congr 1; omega
  have hiRev : (i.rev).val = n + 3 - i.val := by dsimp [Fin.rev]; omega
  have hjRev : (j.rev).val = n + 3 - j.val := by dsimp [Fin.rev]; omega
  have hdRev : ((j.rev).val : ℤ) - ((i.rev).val : ℤ) = -((j.val : ℤ) - (i.val : ℤ)) := by omega
  set d : ℤ := (j.val : ℤ) - (i.val : ℤ)
  set kr := kR n (diagPhase hn g)
  set kl := kL n (diagPhase hn g)
  set kr' := kR n (diagPhase hn (rot180V g))
  set kl' := kL n (diagPhase hn (rot180V g))
  by_cases c1 : kr' + 6 ≤ d
  · rw [dif_pos c1, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    congr 1; exact congr_arg₂ g (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega))
  · by_cases c2 : kr' + 3 ≤ d
    · rw [dif_neg c1, dif_pos c2, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      rw [hbR']
      by_cases e1 : d = kr' + 3 ∧ i.val = 0
      · rw [if_pos e1, if_pos (by omega)]
      · by_cases e2 : d = kr' + 3 ∧ j.val = n + 3
        · rw [if_neg e1, if_pos e2, if_neg (by omega), if_pos (by omega)]
        · rw [if_neg e1, if_neg e2, if_neg (by omega), if_neg (by omega)]
    · by_cases c3 : d ≤ kl' - 4
      · rw [dif_neg c1, dif_neg c2, dif_pos c3, dif_pos (by omega)]
        congr 1; exact congr_arg₂ g (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega))
      · by_cases c4 : d ≤ kl' - 1
        · rw [dif_neg c1, dif_neg c2, dif_neg c3, dif_pos c4, dif_neg (by omega), dif_pos (by omega)]
          rw [hbL']
          by_cases e1 : d = kl' - 1 ∧ i.val = n + 3
          · rw [if_pos e1, if_pos (by omega)]
          · by_cases e2 : d = kl' - 1 ∧ j.val = 0
            · rw [if_neg e1, if_pos e2, if_neg (by omega), if_pos (by omega)]
            · rw [if_neg e1, if_neg e2, if_neg (by omega), if_neg (by omega)]
        · rw [dif_neg c1, dif_neg c2, dif_neg c3, dif_neg c4,
              dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          by_cases c5 : i.val = 0 ∨ j.val = 0 ∨ i.val + j.val ≤ 3
          · rw [dif_pos c5, dif_neg (by omega), dif_pos (by omega)]
            exact congr_arg₂ g (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega))
          · by_cases c6 : i.val = n + 3 ∨ j.val = n + 3 ∨ (n + 3 - i.val) + (n + 3 - j.val) ≤ 3
            · rw [dif_neg c5, dif_pos c6, dif_pos (by omega)]
              exact congr_arg₂ g (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega))
            · rw [dif_neg c5, dif_neg c6, dif_neg (by omega), dif_neg (by omega)]
              by_cases c7 : (n : ℤ) - 2 < d
              · rw [if_pos c7, if_neg (by omega), if_pos (by omega), hbR']
              · by_cases c8 : d < -((n : ℤ) - 2)
                · rw [if_neg c7, if_pos c8, if_pos (by omega), hbL']
                · rw [if_neg c7, if_neg c8, if_neg (by omega), if_neg (by omega), hdRev]
                  exact (diagColorZ_rot180 hn g hg d (by omega) (by omega)).symm

private theorem pure_stripe_v23 (a b : Fin 4) (hne : a ≠ b) :
    v23B b.val b.val b.val a.val b.val b.val = true ∧
    v23B a.val b.val b.val a.val a.val b.val = true ∧
    v23B a.val a.val b.val a.val a.val a.val = true := by
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

private theorem pure_stripe_v32 (a b : Fin 4) (hne : a ≠ b) :
    v32B b.val b.val b.val b.val a.val b.val = true ∧
    v32B b.val b.val a.val b.val a.val a.val = true ∧
    v32B a.val b.val a.val a.val a.val a.val = true := by
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

private def seamVal (b : Fin 4) (c : Choice10) (relD : ℤ) (top right : Bool) : Fin 4 :=
  if relD < 3 then b
  else if relD = 3 ∧ top = true then b + c.1.2.1
  else if relD = 3 ∧ right = true then b + c.1.2.2
  else b + c.1.1

private theorem seam_v23_ok (b : Fin 4) (c : Choice10) (d0 : Fin 3) (top right : Bool)
    (hguard : ¬ (d0.val = 0 ∧ top = true ∧ right = true)) :
    let f := fun k t r => (seamVal b c (d0.val + k) t r).val
    v23B (f 1 top false) (f 2 top false) (f 3 top right)
         (f 0 false false) (f 1 false false) (f 2 false right) = true := by
  revert b c d0 top right hguard; decide +kernel

private theorem seam_v32_ok (b : Fin 4) (c : Choice10) (d0 : Fin 3) (top right : Bool)
    (hguard : ¬ (d0.val = 0 ∧ top = true ∧ right = true)) :
    let f := fun k t r => (seamVal b c (d0.val + k) t r).val
    v32B (f 2 top false) (f 3 top right)
         (f 1 false false) (f 2 false right)
         (f 0 false false) (f 1 false right) = true := by
  revert b c d0 top right hguard; decide +kernel

private theorem shrink_corner_v32_ok (a b y : Fin 4) (hne : a ≠ b)
    (h1 : 1 ≤ (y - a).val) (h2 : (y - a).val ≤ (b - a).val) :
    v32B b.val b.val b.val b.val a.val y.val = true := by
  revert a b y hne h1 h2; decide +kernel

private theorem v23B_add1 (a b c d e f : Fin 4) :
    v23B (a + 1).val (b + 1).val (c + 1).val (d + 1).val (e + 1).val (f + 1).val =
    v23B a.val b.val c.val d.val e.val f.val := by
  revert a b c d e f; decide +kernel

private theorem v32B_add1 (a b c d e f : Fin 4) :
    v32B (a + 1).val (b + 1).val (c + 1).val (d + 1).val (e + 1).val (f + 1).val =
    v32B a.val b.val c.val d.val e.val f.val := by
  revert a b c d e f; decide +kernel

private theorem v23B_shift (k : Fin 4) (a b c d e f : Fin 4) :
    v23B (a + k).val (b + k).val (c + k).val (d + k).val (e + k).val (f + k).val =
    v23B a.val b.val c.val d.val e.val f.val := by
  fin_cases k
  · simp
  · exact v23B_add1 a b c d e f
  · have h2 : ∀ x : Fin 4, x + ⟨2, by omega⟩ = (x + 1) + 1 := fun x => by fin_cases x <;> decide
    simp only [h2, v23B_add1]
  · have h3 : ∀ x : Fin 4, x + ⟨3, by omega⟩ = ((x + 1) + 1) + 1 := fun x => by fin_cases x <;> decide
    simp only [h3, v23B_add1]

private theorem v32B_shift (k : Fin 4) (a b c d e f : Fin 4) :
    v32B (a + k).val (b + k).val (c + k).val (d + k).val (e + k).val (f + k).val =
    v32B a.val b.val c.val d.val e.val f.val := by
  fin_cases k
  · simp
  · exact v32B_add1 a b c d e f
  · have h2 : ∀ x : Fin 4, x + ⟨2, by omega⟩ = (x + 1) + 1 := fun x => by fin_cases x <;> decide
    simp only [h2, v32B_add1]
  · have h3 : ∀ x : Fin 4, x + ⟨3, by omega⟩ = ((x + 1) + 1) + 1 := fun x => by fin_cases x <;> decide
    simp only [h3, v32B_add1]

private theorem v23B_rot180 (a b c d e f : Fin 4) :
    v23B f.val e.val d.val c.val b.val a.val = v23B a.val b.val c.val d.val e.val f.val := by
  revert a b c d e f; decide +kernel

private theorem v32B_rot180 (a b c d e f : Fin 4) :
    v32B f.val e.val d.val c.val b.val a.val = v32B a.val b.val c.val d.val e.val f.val := by
  revert a b c d e f; decide +kernel

private theorem pure_stripe_block_v23 (f : ℤ → Fin 4) (d0 : ℤ) (r : Fin 3)
    (hjump : ∀ k : ℤ, 0 ≤ k → k ≤ 2 → (f (d0 + k) ≠ f (d0 + k + 1) ↔ (d0 + k + 1) % 3 = (r.val : ℤ))) :
    v23B (f (d0 + 1)).val (f (d0 + 2)).val (f (d0 + 3)).val
         (f d0).val (f (d0 + 1)).val (f (d0 + 2)).val = true := by
  have j0 := hjump 0 (by omega) (by omega)
  have j1 := hjump 1 (by omega) (by omega)
  have j2 := hjump 2 (by omega) (by omega)
  have e0 : d0 + 0 = d0 := by omega
  have e2 : d0 + 1 + 1 = d0 + 2 := by omega
  have e3 : d0 + 2 + 1 = d0 + 3 := by omega
  rw [e0] at j0; rw [e2] at j1; rw [e3] at j2
  have hr := r.isLt
  by_cases c1 : (d0 + 1) % 3 = (r.val : ℤ)
  · have hne := j0.mpr c1
    have eq12 : f (d0 + 1) = f (d0 + 2) := by by_contra h; have := j1.mp h; omega
    have eq23 : f (d0 + 2) = f (d0 + 3) := by by_contra h; have := j2.mp h; omega
    rw [← eq23, ← eq12]; exact (pure_stripe_v23 (f d0) (f (d0 + 1)) hne).1
  · by_cases c2 : (d0 + 2) % 3 = (r.val : ℤ)
    · have hne := j1.mpr c2
      have eq01 : f d0 = f (d0 + 1) := by by_contra h; exact c1 (j0.mp h)
      have eq23 : f (d0 + 2) = f (d0 + 3) := by by_contra h; have := j2.mp h; omega
      rw [← eq01] at hne; rw [← eq23, ← eq01]; exact (pure_stripe_v23 (f d0) (f (d0 + 2)) hne).2.1
    · have c3 : (d0 + 3) % 3 = (r.val : ℤ) := by omega
      have hne := j2.mpr c3
      have eq01 : f d0 = f (d0 + 1) := by by_contra h; exact c1 (j0.mp h)
      have eq12 : f (d0 + 1) = f (d0 + 2) := by by_contra h; exact c2 (j1.mp h)
      rw [← eq12, ← eq01] at hne ⊢; exact (pure_stripe_v23 (f d0) (f (d0 + 3)) hne).2.2

private theorem pure_stripe_block_v32 (f : ℤ → Fin 4) (d0 : ℤ) (r : Fin 3)
    (hjump : ∀ k : ℤ, 0 ≤ k → k ≤ 2 → (f (d0 + k) ≠ f (d0 + k + 1) ↔ (d0 + k + 1) % 3 = (r.val : ℤ))) :
    v32B (f (d0 + 2)).val (f (d0 + 3)).val
         (f (d0 + 1)).val (f (d0 + 2)).val
         (f d0).val (f (d0 + 1)).val = true := by
  have j0 := hjump 0 (by omega) (by omega)
  have j1 := hjump 1 (by omega) (by omega)
  have j2 := hjump 2 (by omega) (by omega)
  have e0 : d0 + 0 = d0 := by omega
  have e2 : d0 + 1 + 1 = d0 + 2 := by omega
  have e3 : d0 + 2 + 1 = d0 + 3 := by omega
  rw [e0] at j0; rw [e2] at j1; rw [e3] at j2
  have hr := r.isLt
  by_cases c1 : (d0 + 1) % 3 = (r.val : ℤ)
  · have hne := j0.mpr c1
    have eq12 : f (d0 + 1) = f (d0 + 2) := by by_contra h; have := j1.mp h; omega
    have eq23 : f (d0 + 2) = f (d0 + 3) := by by_contra h; have := j2.mp h; omega
    rw [← eq23, ← eq12]; exact (pure_stripe_v32 (f d0) (f (d0 + 1)) hne).1
  · by_cases c2 : (d0 + 2) % 3 = (r.val : ℤ)
    · have hne := j1.mpr c2
      have eq01 : f d0 = f (d0 + 1) := by by_contra h; exact c1 (j0.mp h)
      have eq23 : f (d0 + 2) = f (d0 + 3) := by by_contra h; have := j2.mp h; omega
      rw [← eq01] at hne; rw [← eq23, ← eq01]; exact (pure_stripe_v32 (f d0) (f (d0 + 2)) hne).2.1
    · have c3 : (d0 + 3) % 3 = (r.val : ℤ) := by omega
      have hne := j2.mpr c3
      have eq01 : f d0 = f (d0 + 1) := by by_contra h; exact c1 (j0.mp h)
      have eq12 : f (d0 + 1) = f (d0 + 2) := by by_contra h; exact c2 (j1.mp h)
      rw [← eq12, ← eq01] at hne ⊢; exact (pure_stripe_v32 (f d0) (f (d0 + 3)) hne).2.2

private def midF {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4) (d : ℤ) : Fin 4 :=
  let r := diagPhase hn g
  if (n : ℤ) - 2 < d then diagColorZ hn g (kR n r)
  else if d < -((n : ℤ) - 2) then diagColorZ hn g (kL n r + 2)
  else diagColorZ hn g d

private theorem expandDiag_mid_jump {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hg : IsDiag hn g) (d : ℤ)
    (hd1 : kL n (diagPhase hn g) ≤ d) (hd2 : d + 1 ≤ kR n (diagPhase hn g) + 2) :
    midF hn g d ≠ midF hn g (d + 1) ↔ (d + 1) % 3 = ((diagPhase hn g).val : ℤ) := by
  have hkrB := kR_bounds n (diagPhase hn g)
  have hklB := kL_bounds n (diagPhase hn g)
  have hrlt := (diagPhase hn g).isLt
  dsimp only [midF]
  by_cases c1 : (n : ℤ) - 2 < d
  · rw [if_pos c1, if_pos (by omega)]
    exact ⟨fun h => absurd rfl h, fun h => by omega⟩
  · by_cases c2 : (n : ℤ) - 2 < d + 1
    · rw [if_neg c1, if_neg (by omega), if_pos c2]
      have heq : diagColorZ hn g d = diagColorZ hn g (kR n (diagPhase hn g)) :=
        diagColorZ_eq_of_div3 hn g hg d (kR n (diagPhase hn g)) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [heq]
      exact ⟨fun h => absurd rfl h, fun h => by omega⟩
    · by_cases c3 : d + 1 < -((n : ℤ) - 2)
      · rw [if_neg c1, if_pos (by omega), if_neg c2, if_pos c3]
        exact ⟨fun h => absurd rfl h, fun h => by omega⟩
      · by_cases c4 : d < -((n : ℤ) - 2)
        · rw [if_neg c1, if_pos c4, if_neg c2, if_neg c3]
          have heq : diagColorZ hn g (d + 1) = diagColorZ hn g (kL n (diagPhase hn g) + 2) :=
            diagColorZ_eq_of_div3 hn g hg (d + 1) (kL n (diagPhase hn g) + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [heq]
          exact ⟨fun h => absurd rfl h, fun h => by omega⟩
        · rw [if_neg c1, if_neg c4, if_neg c2, if_neg c3]
          exact diagColorZ_jump_iff hn g hg d (by omega) (by omega)

private theorem expandDiag_seam {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hg : IsDiag hn g) (cR cL : Choice10)
    (a b : ℕ) (ha : a < n + 4) (hb : b < n + 4)
    (hlo : kR n (diagPhase hn g) ≤ (b : ℤ) - (a : ℤ))
    (hhi : (b : ℤ) - (a : ℤ) ≤ kR n (diagPhase hn g) + 5)
    (hne0 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn g) → a ≠ 0 ∧ b ≠ n + 3) :
    expandDiag hn g cR cL ⟨a, ha⟩ ⟨b, hb⟩ =
      seamVal (diagColorZ hn g (kR n (diagPhase hn g))) cR
        (((b : ℤ) - (a : ℤ)) - kR n (diagPhase hn g)) (a == 0) (b == n + 3) := by
  have hkrB := kR_bounds n (diagPhase hn g)
  have hklB := kL_bounds n (diagPhase hn g)
  have hgb := g_border_kR hn g hg
  dsimp only [expandDiag, seamVal]
  have hneg1 : ¬ (kR n (diagPhase hn g) + 6 ≤ (b : ℤ) - (a : ℤ)) := by omega
  rw [dif_neg hneg1]
  by_cases h3 : kR n (diagPhase hn g) + 3 ≤ (b : ℤ) - (a : ℤ)
  · rw [dif_pos h3]
    rw [if_neg (show ¬ (((b : ℤ) - (a : ℤ)) - kR n (diagPhase hn g) < 3) by omega)]
    by_cases htop : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn g) + 3 ∧ a = 0
    · rw [if_pos htop, if_pos (show ((b : ℤ) - (a : ℤ)) - kR n (diagPhase hn g) = 3 ∧ (a == 0) = true by simp [htop.2]; omega)]
    · by_cases hrt : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn g) + 3 ∧ b = n + 3
      · rw [if_neg htop, if_pos hrt,
            if_neg (show ¬ (((b : ℤ) - (a : ℤ)) - kR n (diagPhase hn g) = 3 ∧ (a == 0) = true) by simp; omega),
            if_pos (show ((b : ℤ) - (a : ℤ)) - kR n (diagPhase hn g) = 3 ∧ (b == n + 3) = true by simp [hrt.2]; omega)]
      · rw [if_neg htop, if_neg hrt,
            if_neg (show ¬ (((b : ℤ) - (a : ℤ)) - kR n (diagPhase hn g) = 3 ∧ (a == 0) = true) by simp; omega),
            if_neg (show ¬ (((b : ℤ) - (a : ℤ)) - kR n (diagPhase hn g) = 3 ∧ (b == n + 3) = true) by simp; omega)]
  · rw [dif_neg h3, dif_neg (by omega), dif_neg (by omega)]
    rw [if_pos (show ((b : ℤ) - (a : ℤ)) - kR n (diagPhase hn g) < 3 by omega)]
    by_cases htl : a = 0 ∨ b = 0 ∨ a + b ≤ 3
    · rw [dif_pos htl]
      have ha0 : a = 0 := by omega
      by_cases h1 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn g) + 1
      · convert hgb.1 using 2 <;> exact Fin.ext (by dsimp; omega)
      · have h2 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn g) + 2 := by
          have : (b : ℤ) - (a : ℤ) ≠ kR n (diagPhase hn g) := fun heq => (hne0 heq).1 ha0
          omega
        convert hgb.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
    · rw [dif_neg htl]
      by_cases hbr : a = n + 3 ∨ b = n + 3 ∨ (n + 3 - a) + (n + 3 - b) ≤ 3
      · rw [dif_pos hbr]
        have hbM : b = n + 3 := by omega
        by_cases h1 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn g) + 1
        · convert hgb.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
        · have h2 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn g) + 2 := by
            have : (b : ℤ) - (a : ℤ) ≠ kR n (diagPhase hn g) := fun heq => (hne0 heq).2 hbM
            omega
          convert hgb.2.2.2 using 2 <;> exact Fin.ext (by dsimp; omega)
      · rw [dif_neg hbr]
        by_cases hgt : (n : ℤ) - 2 < (b : ℤ) - (a : ℤ)
        · rw [if_pos hgt]
        · rw [if_neg hgt, if_neg (by omega)]
          exact diagColorZ_eq_of_div3 hn g hg _ _ (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem expandDiag_right {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hg : IsDiag hn g) (cR cL : Choice10)
    (a b : ℕ) (ha : a < n + 4) (hb : b < n + 4)
    (hlo : kR n (diagPhase hn g) + 3 ≤ (b : ℤ) - (a : ℤ))
    (hne3 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn g) + 3 → a ≠ 0 ∧ b ≠ n + 3) :
    expandDiag hn g cR cL ⟨a, ha⟩ ⟨b, hb⟩ =
      g ⟨a, by have := (kR_bounds n (diagPhase hn g)).1; omega⟩
        ⟨b - 3, by have := (kR_bounds n (diagPhase hn g)).1; omega⟩ + cR.1.1 := by
  have hkrB := kR_bounds n (diagPhase hn g)
  have hc_g := hasCleanStripes_all hn g hg
  have hgb := g_border_kR hn g hg
  dsimp only [expandDiag]
  by_cases h6 : kR n (diagPhase hn g) + 6 ≤ (b : ℤ) - (a : ℤ)
  · rw [dif_pos h6]
  · rw [dif_neg h6, dif_pos hlo]
    have hnt : ¬ ((b : ℤ) - (a : ℤ) = kR n (diagPhase hn g) + 3 ∧ a = 0) := fun h => (hne3 h.1).1 h.2
    have hnr : ¬ ((b : ℤ) - (a : ℤ) = kR n (diagPhase hn g) + 3 ∧ b = n + 3) := fun h => (hne3 h.1).2 h.2
    rw [if_neg hnt, if_neg hnr]
    congr 1
    by_cases ha0 : a = 0
    · by_cases h1 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn g) + 4
      · symm; convert hgb.1 using 2 <;> exact Fin.ext (by dsimp; omega)
      · have h2 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn g) + 5 := by
          have : (b : ℤ) - (a : ℤ) ≠ kR n (diagPhase hn g) + 3 := fun heq => (hne3 heq).1 ha0
          omega
        symm; convert hgb.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
    · by_cases hbM : b = n + 3
      · by_cases h1 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn g) + 4
        · symm; convert hgb.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
        · have h2 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn g) + 5 := by
            have : (b : ℤ) - (a : ℤ) ≠ kR n (diagPhase hn g) + 3 := fun heq => (hne3 heq).2 hbM
            omega
          symm; convert hgb.2.2.2 using 2 <;> exact Fin.ext (by dsimp; omega)
      · have hinc : InClean n a (b - 3) := by unfold InClean; omega
        rw [inClean_eq_diagColorZ hn g hc_g a (b - 3) hinc]
        exact diagColorZ_eq_of_div3 hn g hg _ _ (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem expandDiag_mid_eq_g {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hg : IsDiag hn g) (cR cL : Choice10)
    (a b : ℕ) (ha : a < n + 1) (hb : b < n + 1)
    (hlo : kL n (diagPhase hn g) ≤ (b : ℤ) - (a : ℤ))
    (hhi : (b : ℤ) - (a : ℤ) ≤ kR n (diagPhase hn g) + 2)
    (hok : a = 0 ∨ b = 0 ∨ a + b ≤ 3 ∨ InClean n a b ∨ (a = 1 ∧ b = n) ∨ (a = n ∧ b = 1)) :
    expandDiag hn g cR cL ⟨a, by omega⟩ ⟨b, by omega⟩ = g ⟨a, ha⟩ ⟨b, hb⟩ := by
  have hkrB := kR_bounds n (diagPhase hn g)
  have hklB := kL_bounds n (diagPhase hn g)
  have hc_g := hasCleanStripes_all hn g hg
  have hgb := g_border_kR hn g hg
  have hgbL := g_border_kR hn (rot180V g) (isDiag_rot180 hn g hg)
  dsimp only [expandDiag]
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  by_cases htl : a = 0 ∨ b = 0 ∨ a + b ≤ 3
  · rw [dif_pos htl]
  · rw [dif_neg htl, dif_neg (by omega)]
    rcases hok with h | h | h | hinc | ⟨ha1, hbn⟩ | ⟨han, hb1⟩
    · exact absurd (Or.inl h) htl
    · exact absurd (Or.inr (Or.inl h)) htl
    · exact absurd (Or.inr (Or.inr h)) htl
    · rw [if_neg (by unfold InClean at hinc; omega), if_neg (by unfold InClean at hinc; omega)]
      exact (inClean_eq_diagColorZ hn g hc_g a b hinc).symm
    · rw [if_pos (by omega)]
      by_cases hkr2 : kR n (diagPhase hn g) = (n : ℤ) - 2
      · symm; convert hgb.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
      · symm; convert hgb.2.2.2 using 2 <;> exact Fin.ext (by dsimp; omega)
    · rw [if_neg (by omega), if_pos (by omega)]
      have hph := diagPhase_rot180 hn g hg
      have hkr' : kR n (diagPhase hn (rot180V g)) = -kL n (diagPhase hn g) - 2 := by rw [hph, kR_rotPhase]
      have hbR' : diagColorZ hn (rot180V g) (kR n (diagPhase hn (rot180V g))) = diagColorZ hn g (kL n (diagPhase hn g) + 2) := by
        rw [diagColorZ_rot180 hn g hg _ (by omega) (by omega)]; congr 1; omega
      by_cases hkl0 : kL n (diagPhase hn g) = -(n : ℤ)
      · have h1 := hgbL.1; rw [hbR'] at h1
        dsimp only [rot180V] at h1
        symm; convert h1 using 2 <;> exact Fin.ext (by dsimp [Fin.rev]; omega)
      · have h1 := hgbL.2.1; rw [hbR'] at h1
        dsimp only [rot180V] at h1
        symm; convert h1 using 2 <;> exact Fin.ext (by dsimp [Fin.rev]; omega)

private theorem expandDiag_v23_half {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hg : IsDiag hn g) (cR cL : Choice10)
    (i j : ℕ) (hi : i + 1 < n + 4) (hj : j + 2 < n + 4)
    (hcond : (kL n (diagPhase hn g) ≤ (j : ℤ) - ((i : ℤ) + 1) ∧ ¬ ((j : ℤ) + 2 - (i : ℤ) ≤ kR n (diagPhase hn g) + 2)) ∨
      (kL n (diagPhase hn g) ≤ (j : ℤ) - ((i : ℤ) + 1) ∧ (j : ℤ) + 2 - (i : ℤ) ≤ kR n (diagPhase hn g) + 2 ∧
        ¬ (i + 1 = n + 3 ∨ j + 2 = n + 3 ∨ (n + 3 - (i + 1)) + (n + 3 - (j + 2)) ≤ 3))) :
    v23B (expandDiag hn g cR cL ⟨i, by omega⟩ ⟨j, by omega⟩).val
         (expandDiag hn g cR cL ⟨i, by omega⟩ ⟨j + 1, by omega⟩).val
         (expandDiag hn g cR cL ⟨i, by omega⟩ ⟨j + 2, by omega⟩).val
         (expandDiag hn g cR cL ⟨i + 1, by omega⟩ ⟨j, by omega⟩).val
         (expandDiag hn g cR cL ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩).val
         (expandDiag hn g cR cL ⟨i + 1, by omega⟩ ⟨j + 2, by omega⟩).val = true := by
  have hkrB := kR_bounds n (diagPhase hn g)
  have hklB := kL_bounds n (diagPhase hn g)
  have hgv := (good_iff g).mp hg.1
  rcases hcond with ⟨hdlo, hdgt⟩ | ⟨hdlo, hdhi, hnbr⟩
  · by_cases h6 : kR n (diagPhase hn g) + 6 ≤ (j : ℤ) + 2 - (i : ℤ)
    · rw [expandDiag_right hn g hg cR cL i j (by omega) (by omega) (by omega) (by omega),
          expandDiag_right hn g hg cR cL i (j + 1) (by omega) (by omega) (by omega) (by omega),
          expandDiag_right hn g hg cR cL i (j + 2) (by omega) (by omega) (by omega) (by omega),
          expandDiag_right hn g hg cR cL (i + 1) j (by omega) (by omega) (by omega) (by omega),
          expandDiag_right hn g hg cR cL (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
          expandDiag_right hn g hg cR cL (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega),
          v23B_shift]
      have h := hgv.1 i (j - 3) (by omega) (by omega)
      have ej1 : j - 3 + 1 = j + 1 - 3 := by omega
      have ej2 : j - 3 + 2 = j + 2 - 3 := by omega
      simpa only [ej1, ej2] using h
    · have hd0 : 0 ≤ (j : ℤ) - ((i : ℤ) + 1) - kR n (diagPhase hn g) ∧
          (j : ℤ) - ((i : ℤ) + 1) - kR n (diagPhase hn g) < 3 := by omega
      let d0 : Fin 3 := ⟨((j : ℤ) - ((i : ℤ) + 1) - kR n (diagPhase hn g)).toNat, by omega⟩
      have hd0v : (d0.val : ℤ) = (j : ℤ) - ((i : ℤ) + 1) - kR n (diagPhase hn g) := by dsimp only [d0]; omega
      have hs := seam_v23_ok (diagColorZ hn g (kR n (diagPhase hn g))) cR d0 (i == 0) (j + 2 == n + 3) (by simp [d0]; omega)
      rw [expandDiag_seam hn g hg cR cL i j (by omega) (by omega) (by omega) (by omega) (by omega),
          expandDiag_seam hn g hg cR cL i (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
          expandDiag_seam hn g hg cR cL i (j + 2) (by omega) (by omega) (by omega) (by omega) (by omega),
          expandDiag_seam hn g hg cR cL (i + 1) j (by omega) (by omega) (by omega) (by omega) (by omega),
          expandDiag_seam hn g hg cR cL (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
          expandDiag_seam hn g hg cR cL (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega) (by omega)]
      have f1 : (j == n + 3) = false := beq_false_of_ne (by omega)
      have f2 : (j + 1 == n + 3) = false := beq_false_of_ne (by omega)
      have f3 : (i + 1 == 0) = false := beq_false_of_ne (by omega)
      have a0 : ((j : ℤ) - ((i + 1 : ℕ) : ℤ)) - kR n (diagPhase hn g) = (d0.val : ℤ) + 0 := by omega
      have a1 : ((j : ℤ) - (i : ℤ)) - kR n (diagPhase hn g) = (d0.val : ℤ) + 1 := by omega
      have a2 : (((j + 1 : ℕ) : ℤ) - (i : ℤ)) - kR n (diagPhase hn g) = (d0.val : ℤ) + 2 := by omega
      have a3 : (((j + 2 : ℕ) : ℤ) - (i : ℤ)) - kR n (diagPhase hn g) = (d0.val : ℤ) + 3 := by omega
      have a4 : (((j + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) - kR n (diagPhase hn g) = (d0.val : ℤ) + 1 := by omega
      have a5 : (((j + 2 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) - kR n (diagPhase hn g) = (d0.val : ℤ) + 2 := by omega
      simpa only [f1, f2, f3, a0, a1, a2, a3, a4, a5] using hs
  · by_cases htl : i = 0 ∨ j = 0 ∨ i + j ≤ 3
    · by_cases hspec : i = n - 1 ∧ j = 0
      · rcases hspec with ⟨rfl, rfl⟩
        have hkl_eq : kL n (diagPhase hn g) = -(n : ℤ) := by omega
        have hgbL := g_border_kR hn (rot180V g) (isDiag_rot180 hn g hg)
        have hph := diagPhase_rot180 hn g hg
        have hkr' : kR n (diagPhase hn (rot180V g)) = -kL n (diagPhase hn g) - 2 := by rw [hph, kR_rotPhase]
        have hbR' : diagColorZ hn (rot180V g) (kR n (diagPhase hn (rot180V g))) = diagColorZ hn g (kL n (diagPhase hn g) + 2) := by
          rw [diagColorZ_rot180 hn g hg _ (by omega) (by omega)]; congr 1; omega
        have h1 : expandDiag hn g cR cL ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = diagColorZ hn g (kL n (diagPhase hn g) + 2) := by
          rw [expandDiag_mid_eq_g hn g hg cR cL (n - 1) 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl))]
          have h2 := hgbL.2.2.1; rw [hbR'] at h2; dsimp only [rot180V] at h2
          convert h2 using 2 <;> exact Fin.ext (by dsimp [Fin.rev]; omega)
        have h2 : expandDiag hn g cR cL ⟨n, by omega⟩ ⟨0, by omega⟩ = diagColorZ hn g (kL n (diagPhase hn g) + 2) := by
          rw [expandDiag_mid_eq_g hn g hg cR cL n 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl))]
          have h2' := hgbL.2.2.2; rw [hbR'] at h2'; dsimp only [rot180V] at h2'
          convert h2' using 2 <;> exact Fin.ext (by dsimp [Fin.rev]; omega)
        have h3 : expandDiag hn g cR cL ⟨n - 1, by omega⟩ ⟨1, by omega⟩ = diagColorZ hn g (kL n (diagPhase hn g) + 2) := by
          dsimp only [expandDiag]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
          congr 1; omega
        have h4 : expandDiag hn g cR cL ⟨n, by omega⟩ ⟨1, by omega⟩ = diagColorZ hn g (kL n (diagPhase hn g) + 2) := by
          dsimp only [expandDiag]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have h5 : expandDiag hn g cR cL ⟨n, by omega⟩ ⟨2, by omega⟩ = diagColorZ hn g (kL n (diagPhase hn g) + 2) := by
          dsimp only [expandDiag]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
          congr 1; omega
        have h6 : expandDiag hn g cR cL ⟨n - 1, by omega⟩ ⟨2, by omega⟩ = diagColorZ hn g (-((n : ℤ) - 3)) := by
          dsimp only [expandDiag]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
          congr 1; omega
        have hne : diagColorZ hn g (kL n (diagPhase hn g) + 2) ≠ diagColorZ hn g (-((n : ℤ) - 3)) :=
          diagColorZ_ne_of_adj_div3 hn g hg (kL n (diagPhase hn g) + 2) (-((n : ℤ) - 3)) (by omega) (by omega) (by omega) (by omega) (by omega)
        have e_n1 : n - 1 + 1 = n := by omega
        simp only [e_n1, Nat.zero_add]
        rw [h1, h2, h3, h4, h5, h6]
        exact (pure_stripe_v23 (diagColorZ hn g (kL n (diagPhase hn g) + 2)) _ hne).2.2
      · rw [expandDiag_mid_eq_g hn g hg cR cL i j (by omega) (by omega) (by omega) (by omega) (by unfold InClean; omega),
            expandDiag_mid_eq_g hn g hg cR cL i (j + 1) (by omega) (by omega) (by omega) (by omega) (by unfold InClean; omega),
            expandDiag_mid_eq_g hn g hg cR cL i (j + 2) (by omega) (by omega) (by omega) (by omega) (by unfold InClean; omega),
            expandDiag_mid_eq_g hn g hg cR cL (i + 1) j (by omega) (by omega) (by omega) (by omega) (by unfold InClean; omega),
            expandDiag_mid_eq_g hn g hg cR cL (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by unfold InClean; omega),
            expandDiag_mid_eq_g hn g hg cR cL (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega) (by unfold InClean; omega)]
        exact hgv.1 i j (by omega) (by omega)
    · have hint : ∀ a b (ha : a < n + 4) (hb : b < n + 4),
          i ≤ a → a ≤ i + 1 → j ≤ b → b ≤ j + 2 →
          expandDiag hn g cR cL ⟨a, ha⟩ ⟨b, hb⟩ = midF hn g ((b : ℤ) - (a : ℤ)) := by
        intro a b ha hb ha1 ha2 hb1 hb2
        dsimp only [expandDiag, midF]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
            dif_neg (by omega), dif_neg (by omega)]
      rw [hint i j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hint i (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hint i (j + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hint (i + 1) j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hint (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hint (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      have hs := pure_stripe_block_v23 (midF hn g) ((j : ℤ) - ((i : ℤ) + 1)) (diagPhase hn g)
        (fun k hk1 hk2 => expandDiag_mid_jump hn g hg _ (by omega) (by omega))
      have e1 : (j : ℤ) - (i : ℤ) = (j : ℤ) - ((i : ℤ) + 1) + 1 := by omega
      have e2 : ((j + 1 : ℕ) : ℤ) - (i : ℤ) = (j : ℤ) - ((i : ℤ) + 1) + 2 := by omega
      have e3 : ((j + 2 : ℕ) : ℤ) - (i : ℤ) = (j : ℤ) - ((i : ℤ) + 1) + 3 := by omega
      have e4 : (j : ℤ) - ((i + 1 : ℕ) : ℤ) = (j : ℤ) - ((i : ℤ) + 1) := by omega
      have e5 : ((j + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = (j : ℤ) - ((i : ℤ) + 1) + 1 := by omega
      have e6 : ((j + 2 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = (j : ℤ) - ((i : ℤ) + 1) + 2 := by omega
      rw [e1, e2, e3, e4, e5, e6]; exact hs

set_option maxHeartbeats 400000 in
private theorem expandDiag_v32_half {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hg : IsDiag hn g) (cR cL : Choice10)
    (i j : ℕ) (hi : i + 2 < n + 4) (hj : j + 1 < n + 4)
    (hcond : (kL n (diagPhase hn g) ≤ (j : ℤ) - ((i : ℤ) + 2) ∧ ¬ ((j : ℤ) + 1 - (i : ℤ) ≤ kR n (diagPhase hn g) + 2)) ∨
      (kL n (diagPhase hn g) ≤ (j : ℤ) - ((i : ℤ) + 2) ∧ (j : ℤ) + 1 - (i : ℤ) ≤ kR n (diagPhase hn g) + 2 ∧
        ¬ (i + 2 = n + 3 ∨ j + 1 = n + 3 ∨ (n + 3 - (i + 2)) + (n + 3 - (j + 1)) ≤ 3))) :
    v32B (expandDiag hn g cR cL ⟨i, by omega⟩ ⟨j, by omega⟩).val
         (expandDiag hn g cR cL ⟨i, by omega⟩ ⟨j + 1, by omega⟩).val
         (expandDiag hn g cR cL ⟨i + 1, by omega⟩ ⟨j, by omega⟩).val
         (expandDiag hn g cR cL ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩).val
         (expandDiag hn g cR cL ⟨i + 2, by omega⟩ ⟨j, by omega⟩).val
         (expandDiag hn g cR cL ⟨i + 2, by omega⟩ ⟨j + 1, by omega⟩).val = true := by
  have hkrB := kR_bounds n (diagPhase hn g)
  have hklB := kL_bounds n (diagPhase hn g)
  have hgv := (good_iff g).mp hg.1
  rcases hcond with ⟨hdlo, hdgt⟩ | ⟨hdlo, hdhi, hnbr⟩
  · by_cases h6 : kR n (diagPhase hn g) + 6 ≤ (j : ℤ) + 1 - (i : ℤ)
    · rw [expandDiag_right hn g hg cR cL i j (by omega) (by omega) (by omega) (by omega),
          expandDiag_right hn g hg cR cL i (j + 1) (by omega) (by omega) (by omega) (by omega),
          expandDiag_right hn g hg cR cL (i + 1) j (by omega) (by omega) (by omega) (by omega),
          expandDiag_right hn g hg cR cL (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
          expandDiag_right hn g hg cR cL (i + 2) j (by omega) (by omega) (by omega) (by omega),
          expandDiag_right hn g hg cR cL (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega),
          v32B_shift]
      have h := hgv.2 i (j - 3) (by omega) (by omega)
      have ej1 : j - 3 + 1 = j + 1 - 3 := by omega
      simpa only [ej1] using h
    · have hd0 : 0 ≤ (j : ℤ) - ((i : ℤ) + 2) - kR n (diagPhase hn g) ∧
          (j : ℤ) - ((i : ℤ) + 2) - kR n (diagPhase hn g) < 3 := by omega
      let d0 : Fin 3 := ⟨((j : ℤ) - ((i : ℤ) + 2) - kR n (diagPhase hn g)).toNat, by omega⟩
      have hd0v : (d0.val : ℤ) = (j : ℤ) - ((i : ℤ) + 2) - kR n (diagPhase hn g) := by dsimp only [d0]; omega
      have hs := seam_v32_ok (diagColorZ hn g (kR n (diagPhase hn g))) cR d0 (i == 0) (j + 1 == n + 3) (by simp [d0]; omega)
      rw [expandDiag_seam hn g hg cR cL i j (by omega) (by omega) (by omega) (by omega) (by omega),
          expandDiag_seam hn g hg cR cL i (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
          expandDiag_seam hn g hg cR cL (i + 1) j (by omega) (by omega) (by omega) (by omega) (by omega),
          expandDiag_seam hn g hg cR cL (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
          expandDiag_seam hn g hg cR cL (i + 2) j (by omega) (by omega) (by omega) (by omega) (by omega),
          expandDiag_seam hn g hg cR cL (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega)]
      have f1 : (j == n + 3) = false := beq_false_of_ne (by omega)
      have f2 : (i + 1 == 0) = false := beq_false_of_ne (by omega)
      have f3 : (i + 2 == 0) = false := beq_false_of_ne (by omega)
      have a0 : ((j : ℤ) - ((i + 2 : ℕ) : ℤ)) - kR n (diagPhase hn g) = (d0.val : ℤ) + 0 := by omega
      have a1 : (((j + 1 : ℕ) : ℤ) - ((i + 2 : ℕ) : ℤ)) - kR n (diagPhase hn g) = (d0.val : ℤ) + 1 := by omega
      have a2 : ((j : ℤ) - ((i + 1 : ℕ) : ℤ)) - kR n (diagPhase hn g) = (d0.val : ℤ) + 1 := by omega
      have a3 : (((j + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) - kR n (diagPhase hn g) = (d0.val : ℤ) + 2 := by omega
      have a4 : ((j : ℤ) - (i : ℤ)) - kR n (diagPhase hn g) = (d0.val : ℤ) + 2 := by omega
      have a5 : (((j + 1 : ℕ) : ℤ) - (i : ℤ)) - kR n (diagPhase hn g) = (d0.val : ℤ) + 3 := by omega
      simpa only [f1, f2, f3, a0, a1, a2, a3, a4, a5] using hs
  · by_cases htl : i = 0 ∨ j = 0 ∨ i + j ≤ 3
    · by_cases hspec : i = 0 ∧ j = n - 1
      · rcases hspec with ⟨rfl, rfl⟩
        have hkr_eq : kR n (diagPhase hn g) = (n : ℤ) - 2 := by omega
        have hgb := g_border_kR hn g hg
        have h1 : expandDiag hn g cR cL ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = diagColorZ hn g (kR n (diagPhase hn g)) := by
          rw [expandDiag_mid_eq_g hn g hg cR cL 0 (n - 1) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)]
          convert hgb.1 using 2; exact Fin.ext (by dsimp; omega)
        have h2 : expandDiag hn g cR cL ⟨0, by omega⟩ ⟨n, by omega⟩ = diagColorZ hn g (kR n (diagPhase hn g)) := by
          rw [expandDiag_mid_eq_g hn g hg cR cL 0 n (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)]
          convert hgb.2.1 using 2; exact Fin.ext (by dsimp; omega)
        have h3 : expandDiag hn g cR cL ⟨1, by omega⟩ ⟨n - 1, by omega⟩ = diagColorZ hn g (kR n (diagPhase hn g)) := by
          dsimp only [expandDiag]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
          congr 1; omega
        have h4 : expandDiag hn g cR cL ⟨1, by omega⟩ ⟨n, by omega⟩ = diagColorZ hn g (kR n (diagPhase hn g)) := by
          dsimp only [expandDiag]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), dif_neg (by omega), if_pos (by omega)]
        have h5 : expandDiag hn g cR cL ⟨2, by omega⟩ ⟨n, by omega⟩ = diagColorZ hn g (kR n (diagPhase hn g)) := by
          dsimp only [expandDiag]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
          congr 1; omega
        have h6 : expandDiag hn g cR cL ⟨2, by omega⟩ ⟨n - 1, by omega⟩ = diagColorZ hn g ((n : ℤ) - 3) := by
          dsimp only [expandDiag]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
          congr 1; omega
        have hne : diagColorZ hn g ((n : ℤ) - 3) ≠ diagColorZ hn g (kR n (diagPhase hn g)) :=
          diagColorZ_ne_of_adj_div3 hn g hg ((n : ℤ) - 3) (kR n (diagPhase hn g)) (by omega) (by omega) (by omega) (by omega) (by omega)
        have e_n1 : n - 1 + 1 = n := by omega
        simp only [e_n1, Nat.zero_add]
        rw [h1, h2, h3, h4, h5, h6]
        exact (pure_stripe_v32 _ (diagColorZ hn g (kR n (diagPhase hn g))) hne).1
      · rw [expandDiag_mid_eq_g hn g hg cR cL i j (by omega) (by omega) (by omega) (by omega) (by unfold InClean; omega),
            expandDiag_mid_eq_g hn g hg cR cL i (j + 1) (by omega) (by omega) (by omega) (by omega) (by unfold InClean; omega),
            expandDiag_mid_eq_g hn g hg cR cL (i + 1) j (by omega) (by omega) (by omega) (by omega) (by unfold InClean; omega),
            expandDiag_mid_eq_g hn g hg cR cL (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by unfold InClean; omega),
            expandDiag_mid_eq_g hn g hg cR cL (i + 2) j (by omega) (by omega) (by omega) (by omega) (by unfold InClean; omega),
            expandDiag_mid_eq_g hn g hg cR cL (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega) (by unfold InClean; omega)]
        exact hgv.2 i j (by omega) (by omega)
    · have hint : ∀ a b (ha : a < n + 4) (hb : b < n + 4),
          i ≤ a → a ≤ i + 2 → j ≤ b → b ≤ j + 1 →
          expandDiag hn g cR cL ⟨a, ha⟩ ⟨b, hb⟩ = midF hn g ((b : ℤ) - (a : ℤ)) := by
        intro a b ha hb ha1 ha2 hb1 hb2
        dsimp only [expandDiag, midF]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
            dif_neg (by omega), dif_neg (by omega)]
      rw [hint i j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hint i (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hint (i + 1) j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hint (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hint (i + 2) j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hint (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      have hs := pure_stripe_block_v32 (midF hn g) ((j : ℤ) - ((i : ℤ) + 2)) (diagPhase hn g)
        (fun k hk1 hk2 => expandDiag_mid_jump hn g hg _ (by omega) (by omega))
      have e1 : (j : ℤ) - (i : ℤ) = (j : ℤ) - ((i : ℤ) + 2) + 2 := by omega
      have e2 : ((j + 1 : ℕ) : ℤ) - (i : ℤ) = (j : ℤ) - ((i : ℤ) + 2) + 3 := by omega
      have e3 : (j : ℤ) - ((i + 1 : ℕ) : ℤ) = (j : ℤ) - ((i : ℤ) + 2) + 1 := by omega
      have e4 : ((j + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = (j : ℤ) - ((i : ℤ) + 2) + 2 := by omega
      have e5 : (j : ℤ) - ((i + 2 : ℕ) : ℤ) = (j : ℤ) - ((i : ℤ) + 2) := by omega
      have e6 : ((j + 1 : ℕ) : ℤ) - ((i + 2 : ℕ) : ℤ) = (j : ℤ) - ((i : ℤ) + 2) + 1 := by omega
      rw [e1, e2, e3, e4, e5, e6]; exact hs

private theorem expandDiag_isDiag {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hg : IsDiag hn g) (cR cL : Choice10) :
    IsDiag (by omega : 6 ≤ n + 3) (expandDiag hn g cR cL) := by
  have hph := diagPhase_rot180 hn g hg
  have hkr' : kR n (diagPhase hn (rot180V g)) = -(kL n (diagPhase hn g)) - 2 := by rw [hph, kR_rotPhase]
  have hkl' : kL n (diagPhase hn (rot180V g)) = -(kR n (diagPhase hn g)) - 2 := by rw [hph, kL_rotPhase]
  have hkrB := kR_bounds n (diagPhase hn g)
  have hklB := kL_bounds n (diagPhase hn g)
  have hrot := rot180V_expandDiag hn g hg cR cL
  have hgood : Good (expandDiag hn g cR cL) := by
    rw [good_iff]
    refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
    · by_cases hc1 : (kL n (diagPhase hn g) ≤ (j : ℤ) - ((i : ℤ) + 1) ∧ ¬ ((j : ℤ) + 2 - (i : ℤ) ≤ kR n (diagPhase hn g) + 2)) ∨
          (kL n (diagPhase hn g) ≤ (j : ℤ) - ((i : ℤ) + 1) ∧ (j : ℤ) + 2 - (i : ℤ) ≤ kR n (diagPhase hn g) + 2 ∧
            ¬ (i + 1 = n + 3 ∨ j + 2 = n + 3 ∨ (n + 3 - (i + 1)) + (n + 3 - (j + 2)) ≤ 3))
      · exact expandDiag_v23_half hn g hg cR cL i j (by omega) (by omega) hc1
      · have hrev := expandDiag_v23_half hn (rot180V g) (isDiag_rot180 hn g hg) cL cR (n + 2 - i) (n + 1 - j) (by omega) (by omega) (by omega)
        rw [← hrot, v23B_rot180] at hrev
        convert hrev using 2 <;> dsimp only [rot180V] <;> exact congr_arg Fin.val (congr_arg₂ (expandDiag hn g cR cL) (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega)))
    · by_cases hc1 : (kL n (diagPhase hn g) ≤ (j : ℤ) - ((i : ℤ) + 2) ∧ ¬ ((j : ℤ) + 1 - (i : ℤ) ≤ kR n (diagPhase hn g) + 2)) ∨
          (kL n (diagPhase hn g) ≤ (j : ℤ) - ((i : ℤ) + 2) ∧ (j : ℤ) + 1 - (i : ℤ) ≤ kR n (diagPhase hn g) + 2 ∧
            ¬ (i + 2 = n + 3 ∨ j + 1 = n + 3 ∨ (n + 3 - (i + 2)) + (n + 3 - (j + 1)) ≤ 3))
      · exact expandDiag_v32_half hn g hg cR cL i j (by omega) (by omega) hc1
      · have hrev := expandDiag_v32_half hn (rot180V g) (isDiag_rot180 hn g hg) cL cR (n + 1 - i) (n + 2 - j) (by omega) (by omega) (by omega)
        rw [← hrot, v32B_rot180] at hrev
        convert hrev using 2 <;> dsimp only [rot180V] <;> exact congr_arg Fin.val (congr_arg₂ (expandDiag hn g cR cL) (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega)))
  refine ⟨hgood, ?_⟩
  have hsub22 : (subgrid (expandDiag hn g cR cL) 2 2 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid g 2 2 (by omega) (by omega) := by
    funext a b
    dsimp only [subgrid, expandDiag]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact (inClean_eq_diagColorZ hn g (hasCleanStripes_all hn g hg) (2 + a.val) (2 + b.val) (by unfold InClean; omega)).symm
  rw [hsub22]; exact hg.2

private def shrinkGrid {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4) :
    Fin (n + 1) → Fin (n + 1) → Fin 4 :=
  let hn3 : 6 ≤ n + 3 := by omega
  let r := diagPhase hn3 G
  let kr := kR n r
  let kl := kL n r
  let dcR := diagColorZ hn3 G (kr + 3) - diagColorZ hn3 G kr
  let dcL := diagColorZ hn3 G (kl - 1) - diagColorZ hn3 G (kl + 2)
  fun i j =>
    let d : ℤ := (j.val : ℤ) - (i.val : ℤ)
    if kr + 3 ≤ d then
      G ⟨i.val, by omega⟩ ⟨j.val + 3, by omega⟩ - dcR
    else if d ≤ kl - 1 then
      G ⟨i.val + 3, by omega⟩ ⟨j.val, by omega⟩ - dcL
    else if i.val = 0 ∨ j.val = 0 ∨ i.val + j.val ≤ 3 then
      G ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    else if i.val = n ∨ j.val = n ∨ (n - i.val) + (n - j.val) ≤ 3 then
      G ⟨i.val + 3, by omega⟩ ⟨j.val + 3, by omega⟩
    else
      diagColorZ hn3 G d

private def shrinkCR {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4) :
    Fin 4 × Fin 4 × Fin 4 :=
  let hn3 : 6 ≤ n + 3 := by omega
  let r := diagPhase hn3 G
  let kr := kR n r
  let bR := diagColorZ hn3 G kr
  let cR := diagColorZ hn3 G (kr + 3)
  (cR - bR,
   G ⟨0, by omega⟩ ⟨(kr + 3).toNat, by have := (kR_bounds n r).2.1; omega⟩ - bR,
   G ⟨(n + 3 - (kr + 3)).toNat, by have := (kR_bounds n r).1; omega⟩ ⟨n + 3, by omega⟩ - bR)

private def shrinkCL {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4) :
    Fin 4 × Fin 4 × Fin 4 :=
  shrinkCR hn (rot180V G)

private theorem shrinkCR_isChoice10 {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4)
    (hG : IsDiag (by omega : 6 ≤ n + 3) G) : isChoice10 (shrinkCR hn G) := by
  have hb := G_borders hn G hG
  dsimp only [isChoice10, shrinkCR]
  have h1 : 1 ≤ (diagColorZ (by omega : 6 ≤ n + 3) G (kR n (diagPhase (by omega : 6 ≤ n + 3) G) + 3) -
      diagColorZ (by omega : 6 ≤ n + 3) G (kR n (diagPhase (by omega : 6 ≤ n + 3) G))).val := by
    by_contra h0
    have hz : (diagColorZ (by omega : 6 ≤ n + 3) G (kR n (diagPhase (by omega : 6 ≤ n + 3) G) + 3) -
        diagColorZ (by omega : 6 ≤ n + 3) G (kR n (diagPhase (by omega : 6 ≤ n + 3) G))).val = 0 := by omega
    exact hb.1 ((fin4_sub_val_zero _ _).mp hz).symm
  exact ⟨h1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem shrinkCL_isChoice10 {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4)
    (hG : IsDiag (by omega : 6 ≤ n + 3) G) : isChoice10 (shrinkCL hn G) :=
  shrinkCR_isChoice10 hn (rot180V G) (isDiag_rot180 (by omega) G hG)

private theorem rot180V_shrinkGrid {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4)
    (hG : IsDiag (by omega : 6 ≤ n + 3) G) :
    rot180V (shrinkGrid hn G) = shrinkGrid hn (rot180V G) := by
  have hn3 : 6 ≤ n + 3 := by omega
  have hph : diagPhase hn3 (rot180V G) = rotPhase (diagPhase hn3 G) := diagPhase_rot180 hn3 G hG
  have hkr' : kR n (diagPhase hn3 (rot180V G)) = -(kL n (diagPhase hn3 G)) - 2 := by rw [hph, kR_rotPhase]
  have hkl' : kL n (diagPhase hn3 (rot180V G)) = -(kR n (diagPhase hn3 G)) - 2 := by rw [hph, kL_rotPhase]
  have hkrB := kR_bounds n (diagPhase hn3 G)
  have hklB := kL_bounds n (diagPhase hn3 G)
  have hbG := G_borders hn G hG
  have hbGR := G_borders hn (rot180V G) (isDiag_rot180 hn3 G hG)
  have hdcR' : diagColorZ hn3 (rot180V G) (kR n (diagPhase hn3 (rot180V G)) + 3) -
      diagColorZ hn3 (rot180V G) (kR n (diagPhase hn3 (rot180V G))) =
      diagColorZ hn3 G (kL n (diagPhase hn3 G) - 1) - diagColorZ hn3 G (kL n (diagPhase hn3 G) + 2) := by
    rw [diagColorZ_rot180 hn3 G hG _ (by omega) (by omega),
        diagColorZ_rot180 hn3 G hG _ (by omega) (by omega)]
    congr 1 <;> congr 1 <;> omega
  have hdcL' : diagColorZ hn3 (rot180V G) (kL n (diagPhase hn3 (rot180V G)) - 1) -
      diagColorZ hn3 (rot180V G) (kL n (diagPhase hn3 (rot180V G)) + 2) =
      diagColorZ hn3 G (kR n (diagPhase hn3 G) + 3) - diagColorZ hn3 G (kR n (diagPhase hn3 G)) := by
    rw [diagColorZ_rot180 hn3 G hG _ (by omega) (by omega),
        diagColorZ_rot180 hn3 G hG _ (by omega) (by omega)]
    congr 1 <;> congr 1 <;> omega
  funext i j
  dsimp only [rot180V, shrinkGrid]
  have hiRev : (i.rev).val = n - i.val := by dsimp [Fin.rev]; omega
  have hjRev : (j.rev).val = n - j.val := by dsimp [Fin.rev]; omega
  have hdRev : ((j.rev).val : ℤ) - ((i.rev).val : ℤ) = -((j.val : ℤ) - (i.val : ℤ)) := by omega
  set d : ℤ := (j.val : ℤ) - (i.val : ℤ)
  set kr := kR n (diagPhase hn3 G)
  set kl := kL n (diagPhase hn3 G)
  set kr' := kR n (diagPhase hn3 (rot180V G))
  set kl' := kL n (diagPhase hn3 (rot180V G))
  by_cases c1 : kr' + 3 ≤ d
  · rw [if_pos c1, if_neg (by omega), if_pos (by omega), hdcR']
    congr 1; exact congr_arg₂ G (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega))
  · by_cases c2 : d ≤ kl' - 1
    · rw [if_neg c1, if_pos c2, if_pos (by omega), hdcL']
      congr 1; exact congr_arg₂ G (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega))
    · rw [if_neg c1, if_neg c2, if_neg (by omega), if_neg (by omega)]
      by_cases c3 : i.val = 0 ∨ j.val = 0 ∨ i.val + j.val ≤ 3
      · rw [if_pos c3]
        by_cases c3' : (i.rev).val = 0 ∨ (j.rev).val = 0 ∨ (i.rev).val + (j.rev).val ≤ 3
        · rw [if_pos c3']
          -- Corner collision: either (i, j) = (0, n) (so kr' = n - 2) or (i, j) = (n, 0) (so kr = n - 2)!
          by_cases hc0n : i.val = 0 ∧ j.val = n
          · have hkr'_eq : kr' = (n : ℤ) - 2 := by omega
            have e1 : G (⟨i.val, by omega⟩ : Fin (n + 4)).rev (⟨j.val, by omega⟩ : Fin (n + 4)).rev = diagColorZ hn3 (rot180V G) kr' := by
              have h := hbGR.2.2.1
              dsimp only [rot180V] at h
              convert h using 2 <;> exact Fin.ext (by dsimp [Fin.rev]; omega)
            have e2 : G ⟨(i.rev).val, by omega⟩ ⟨(j.rev).val, by omega⟩ = diagColorZ hn3 (rot180V G) kr' := by
              have h := hbGR.2.2.2.2.1
              dsimp only [rot180V] at h
              convert h using 2 <;> exact Fin.ext (by dsimp [Fin.rev]; omega)
            rw [e1, e2]
          · have hcn0 : i.val = n ∧ j.val = 0 := by omega
            have hkr_eq : kr = (n : ℤ) - 2 := by omega
            have e1 : G ⟨(i.rev).val, by omega⟩ ⟨(j.rev).val, by omega⟩ = diagColorZ hn3 G kr := by
              convert hbG.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
            have e2 : G (⟨i.val, by omega⟩ : Fin (n + 4)).rev (⟨j.val, by omega⟩ : Fin (n + 4)).rev = diagColorZ hn3 G kr := by
              convert hbG.2.2.2.2.1 using 2 <;> exact Fin.ext (by dsimp [Fin.rev]; omega)
            rw [e1, e2]
        · rw [if_neg c3', if_pos (by omega)]
          exact congr_arg₂ G (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega))
      · by_cases c4 : i.val = n ∨ j.val = n ∨ (n - i.val) + (n - j.val) ≤ 3
        · rw [if_neg c3, if_pos c4, if_pos (by omega)]
          exact congr_arg₂ G (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega))
        · rw [if_neg c3, if_neg c4, if_neg (by omega), if_neg (by omega), hdRev]
          exact (diagColorZ_rot180 hn3 G hG d (by omega) (by omega)).symm

private theorem shrinkGrid_right {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4)
    (hG : IsDiag (by omega : 6 ≤ n + 3) G)
    (a b : ℕ) (ha : a < n + 1) (hb : b < n + 1)
    (hlo : kR n (diagPhase (by omega : 6 ≤ n + 3) G) ≤ (b : ℤ) - (a : ℤ))
    (hne0 : (b : ℤ) - (a : ℤ) = kR n (diagPhase (by omega : 6 ≤ n + 3) G) → a ≠ 0 ∧ b ≠ n) :
    shrinkGrid hn G ⟨a, ha⟩ ⟨b, hb⟩ =
      G ⟨a, by omega⟩ ⟨b + 3, by omega⟩ -
        (diagColorZ (by omega : 6 ≤ n + 3) G (kR n (diagPhase (by omega : 6 ≤ n + 3) G) + 3) -
         diagColorZ (by omega : 6 ≤ n + 3) G (kR n (diagPhase (by omega : 6 ≤ n + 3) G))) := by
  have hn3 : 6 ≤ n + 3 := by omega
  have hkrB := kR_bounds n (diagPhase hn3 G)
  have hklB := kL_bounds n (diagPhase hn3 G)
  have hcG := hasCleanStripes_all hn3 G hG
  have hbG := G_borders hn G hG
  dsimp only [shrinkGrid]
  by_cases h3 : kR n (diagPhase hn3 G) + 3 ≤ (b : ℤ) - (a : ℤ)
  · rw [if_pos h3]
  · rw [if_neg h3, if_neg (by omega)]
    have hg_eq_bR : shrinkGrid hn G ⟨a, ha⟩ ⟨b, hb⟩ = diagColorZ hn3 G (kR n (diagPhase hn3 G)) := by
      dsimp only [shrinkGrid]
      rw [if_neg h3, if_neg (by omega)]
      by_cases htl : a = 0 ∨ b = 0 ∨ a + b ≤ 3
      · rw [if_pos htl]
        have ha0 : a = 0 := by omega
        by_cases h1 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn3 G) + 1
        · convert hbG.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
        · have h2 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn3 G) + 2 := by
            have : (b : ℤ) - (a : ℤ) ≠ kR n (diagPhase hn3 G) := fun heq => (hne0 heq).1 ha0
            omega
          convert hbG.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
      · rw [if_neg htl]
        by_cases hbr : a = n ∨ b = n ∨ (n - a) + (n - b) ≤ 3
        · rw [if_pos hbr]
          have hbn : b = n := by omega
          by_cases h1 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn3 G) + 1
          · convert hbG.2.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
          · have h2 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn3 G) + 2 := by
              have : (b : ℤ) - (a : ℤ) ≠ kR n (diagPhase hn3 G) := fun heq => (hne0 heq).2 hbn
              omega
            convert hbG.2.2.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
        · rw [if_neg hbr]
          exact diagColorZ_eq_of_div3 hn3 G hG _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have hG_eq_cR : G ⟨a, by omega⟩ ⟨b + 3, by omega⟩ = diagColorZ hn3 G (kR n (diagPhase hn3 G) + 3) := by
      by_cases ha0 : a = 0
      · by_cases h1 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn3 G) + 1
        · convert hbG.2.2.2.2.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
        · have h2 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn3 G) + 2 := by
            have : (b : ℤ) - (a : ℤ) ≠ kR n (diagPhase hn3 G) := fun heq => (hne0 heq).1 ha0
            omega
          convert hbG.2.2.2.2.2.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
      · by_cases hbn : b = n
        · by_cases h1 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn3 G) + 1
          · convert hbG.2.2.2.2.2.2.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
          · have h2 : (b : ℤ) - (a : ℤ) = kR n (diagPhase hn3 G) + 2 := by
              have : (b : ℤ) - (a : ℤ) ≠ kR n (diagPhase hn3 G) := fun heq => (hne0 heq).2 hbn
              omega
            convert hbG.2.2.2.2.2.2.2.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
        · have hinc : InClean (n + 3) a (b + 3) := by unfold InClean; omega
          rw [inClean_eq_diagColorZ hn3 G hcG a (b + 3) hinc]
          exact diagColorZ_eq_of_div3 hn3 G hG _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have hret : shrinkGrid hn G ⟨a, ha⟩ ⟨b, hb⟩ =
        diagColorZ hn3 G (kR n (diagPhase hn3 G) + 3) -
        (diagColorZ hn3 G (kR n (diagPhase hn3 G) + 3) - diagColorZ hn3 G (kR n (diagPhase hn3 G))) := by
      rw [hg_eq_bR]; abel
    rw [hG_eq_cR]
    dsimp only [shrinkGrid] at hret
    rw [if_neg h3, if_neg (by omega)] at hret
    exact hret

private theorem shrinkGrid_mid_eq_G {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4)
    (hG : IsDiag (by omega : 6 ≤ n + 3) G)
    (a b : ℕ) (ha : a < n + 1) (hb : b < n + 1)
    (hlo : kL n (diagPhase (by omega : 6 ≤ n + 3) G) ≤ (b : ℤ) - (a : ℤ))
    (hhi : (b : ℤ) - (a : ℤ) ≤ kR n (diagPhase (by omega : 6 ≤ n + 3) G) + 2)
    (hok : a = 0 ∨ b = 0 ∨ a + b ≤ 3 ∨ ¬ (a = n ∨ b = n ∨ (n - a) + (n - b) ≤ 3) ∨ (a = 1 ∧ b = n)) :
    shrinkGrid hn G ⟨a, ha⟩ ⟨b, hb⟩ = G ⟨a, by omega⟩ ⟨b, by omega⟩ := by
  have hn3 : 6 ≤ n + 3 := by omega
  have hkrB := kR_bounds n (diagPhase hn3 G)
  have hklB := kL_bounds n (diagPhase hn3 G)
  have hcG := hasCleanStripes_all hn3 G hG
  have hbG := G_borders hn G hG
  dsimp only [shrinkGrid]
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases htl : a = 0 ∨ b = 0 ∨ a + b ≤ 3
  · rw [if_pos htl]
  · rw [if_neg htl]
    rcases hok with h | h | h | hnbr | ⟨ha1, hbn⟩
    · exact absurd (Or.inl h) htl
    · exact absurd (Or.inr (Or.inl h)) htl
    · exact absurd (Or.inr (Or.inr h)) htl
    · rw [if_neg hnbr]
      exact (inClean_eq_diagColorZ hn3 G hcG a b (by unfold InClean; omega)).symm
    · rw [if_pos (by omega)]
      have h1 : G ⟨a + 3, by omega⟩ ⟨b + 3, by omega⟩ = diagColorZ hn3 G (kR n (diagPhase hn3 G)) := by
        by_cases hkr2 : kR n (diagPhase hn3 G) = (n : ℤ) - 2
        · convert hbG.2.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
        · convert hbG.2.2.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
      have h2 : G ⟨a, by omega⟩ ⟨b, by omega⟩ = diagColorZ hn3 G (kR n (diagPhase hn3 G)) := by
        rw [inClean_eq_diagColorZ hn3 G hcG a b (by unfold InClean; omega)]
        exact diagColorZ_eq_of_div3 hn3 G hG _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [h1, h2]

set_option maxHeartbeats 400000 in
private theorem shrinkGrid_v23_half {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4)
    (hG : IsDiag (by omega : 6 ≤ n + 3) G)
    (i j : ℕ) (hi : i + 1 < n + 1) (hj : j + 2 < n + 1)
    (hcond : (kL n (diagPhase (by omega : 6 ≤ n + 3) G) ≤ (j : ℤ) - ((i : ℤ) + 1) ∧
        ¬ ((j : ℤ) + 2 - (i : ℤ) ≤ kR n (diagPhase (by omega : 6 ≤ n + 3) G) + 2)) ∨
      (kL n (diagPhase (by omega : 6 ≤ n + 3) G) ≤ (j : ℤ) - ((i : ℤ) + 1) ∧
        (j : ℤ) + 2 - (i : ℤ) ≤ kR n (diagPhase (by omega : 6 ≤ n + 3) G) + 2 ∧
        ((i = 0 ∨ j = 0 ∨ i + j ≤ 3) ∨
         ¬ (i + 1 = n ∨ j + 2 = n ∨ (n - (i + 1)) + (n - (j + 2)) ≤ 3)))) :
    v23B (shrinkGrid hn G ⟨i, by omega⟩ ⟨j, by omega⟩).val
         (shrinkGrid hn G ⟨i, by omega⟩ ⟨j + 1, by omega⟩).val
         (shrinkGrid hn G ⟨i, by omega⟩ ⟨j + 2, by omega⟩).val
         (shrinkGrid hn G ⟨i + 1, by omega⟩ ⟨j, by omega⟩).val
         (shrinkGrid hn G ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩).val
         (shrinkGrid hn G ⟨i + 1, by omega⟩ ⟨j + 2, by omega⟩).val = true := by
  have hn3 : 6 ≤ n + 3 := by omega
  have hkrB := kR_bounds n (diagPhase hn3 G)
  have hklB := kL_bounds n (diagPhase hn3 G)
  have hGv := (good_iff G).mp hG.1
  rcases hcond with ⟨hdlo, hdgt⟩ | ⟨hdlo, hdhi, hside⟩
  · rw [shrinkGrid_right hn G hG i j (by omega) (by omega) (by omega) (by omega),
        shrinkGrid_right hn G hG i (j + 1) (by omega) (by omega) (by omega) (by omega),
        shrinkGrid_right hn G hG i (j + 2) (by omega) (by omega) (by omega) (by omega),
        shrinkGrid_right hn G hG (i + 1) j (by omega) (by omega) (by omega) (by omega),
        shrinkGrid_right hn G hG (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
        shrinkGrid_right hn G hG (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega)]
    simp only [sub_eq_add_neg, v23B_shift]
    exact hGv.1 i (j + 3) (by omega) (by omega)
  · by_cases hspec : i = n - 1 ∧ j = 0
    · rcases hspec with ⟨rfl, rfl⟩
      have hkl_eq : kL n (diagPhase hn3 G) = -(n : ℤ) := by omega
      have hrot := rot180V_shrinkGrid hn G hG
      have hph := diagPhase_rot180 hn3 G hG
      have hkr' : kR n (diagPhase hn3 (rot180V G)) = (n : ℤ) - 2 := by rw [hph, kR_rotPhase]; omega
      have hkl' : kL n (diagPhase hn3 (rot180V G)) = -(kR n (diagPhase hn3 G)) - 2 := by rw [hph, kL_rotPhase]
      have hkrB' := kR_bounds n (diagPhase hn3 (rot180V G))
      have hklB' := kL_bounds n (diagPhase hn3 (rot180V G))
      rw [← v23B_rot180]
      have hGRv := (good_iff (rot180V G)).mp (isDiag_rot180 hn3 G hG).1
      have h23 := hGRv.1 0 (n - 2) (by omega) (by omega)
      have hGRb := G_borders hn (rot180V G) (isDiag_rot180 hn3 G hG)
      have hcGR := hasCleanStripes_all hn3 (rot180V G) (isDiag_rot180 hn3 G hG)
      have eq_cell : ∀ dr dc (hdr : dr < 2) (hdc : dc < 3),
          shrinkGrid hn G ⟨n - 1 + dr, by omega⟩ ⟨0 + dc, by omega⟩ =
          rot180V G ⟨1 - dr, by omega⟩ ⟨n - dc, by omega⟩ := by
        intro dr dc hdr hdc
        have hr1 : rot180V (shrinkGrid hn G) ⟨1 - dr, by omega⟩ ⟨n - dc, by omega⟩ = shrinkGrid hn G ⟨n - 1 + dr, by omega⟩ ⟨0 + dc, by omega⟩ := by
          dsimp only [rot180V]; exact congr_arg₂ (shrinkGrid hn G) (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega))
        rw [← hr1, hrot]
        dsimp only [shrinkGrid]
        rw [if_neg (by omega), if_neg (by omega)]
        by_cases htl : 1 - dr = 0 ∨ n - dc = 0 ∨ (1 - dr) + (n - dc) ≤ 3
        · rw [if_pos htl]
        · rw [if_neg htl]
          by_cases hbr : 1 - dr = n ∨ n - dc = n ∨ (n - (1 - dr)) + (n - (n - dc)) ≤ 3
          · rw [if_pos hbr]
            have h1 : 1 - dr = 1 ∧ n - dc = n := by omega
            have eA : rot180V G ⟨1 - dr + 3, by omega⟩ ⟨n - dc + 3, by omega⟩ = diagColorZ hn3 (rot180V G) (kR n (diagPhase hn3 (rot180V G))) := by
              convert hGRb.2.2.2.1 using 2 <;> exact Fin.ext (by dsimp only; omega)
            have eB : rot180V G ⟨1 - dr, by omega⟩ ⟨n - dc, by omega⟩ = diagColorZ hn3 (rot180V G) (kR n (diagPhase hn3 (rot180V G))) := by
              rw [inClean_eq_diagColorZ hn3 (rot180V G) hcGR (1 - dr) (n - dc) (by unfold InClean; omega)]
              exact diagColorZ_eq_of_div3 hn3 (rot180V G) (isDiag_rot180 hn3 G hG) _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
            rw [eA, eB]
          · rw [if_neg hbr]
            exact (inClean_eq_diagColorZ hn3 (rot180V G) hcGR (1 - dr) (n - dc) (by unfold InClean; omega)).symm
      have e_n1 : n - 1 + 1 = n := by omega
      have c00 := eq_cell 0 0 (by omega) (by omega); have c01 := eq_cell 0 1 (by omega) (by omega); have c02 := eq_cell 0 2 (by omega) (by omega)
      have c10 := eq_cell 1 0 (by omega) (by omega); have c11 := eq_cell 1 1 (by omega) (by omega); have c12 := eq_cell 1 2 (by omega) (by omega)
      simp only [Nat.add_zero, Nat.zero_add, e_n1] at c00 c01 c02 c10 c11 c12 ⊢
      rw [c00, c01, c02, c10, c11, c12]
      convert h23 using 2 <;> exact congr_arg Fin.val (congr_arg₂ (rot180V G) rfl (Fin.ext (by first | rfl | (dsimp only; omega))))
    · rw [shrinkGrid_mid_eq_G hn G hG i j (by omega) (by omega) (by omega) (by omega) (by omega),
          shrinkGrid_mid_eq_G hn G hG i (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
          shrinkGrid_mid_eq_G hn G hG i (j + 2) (by omega) (by omega) (by omega) (by omega) (by omega),
          shrinkGrid_mid_eq_G hn G hG (i + 1) j (by omega) (by omega) (by omega) (by omega) (by omega),
          shrinkGrid_mid_eq_G hn G hG (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
          shrinkGrid_mid_eq_G hn G hG (i + 1) (j + 2) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hGv.1 i j (by omega) (by omega)

private theorem shrinkGrid_v32_corner {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4)
    (hG : IsDiag (by omega : 6 ≤ n + 3) G)
    (hkr_eq : kR n (diagPhase (by omega : 6 ≤ n + 3) G) = (n : ℤ) - 2) :
    v32B (shrinkGrid hn G ⟨0, by omega⟩ ⟨n - 1, by omega⟩).val
         (shrinkGrid hn G ⟨0, by omega⟩ ⟨n, by omega⟩).val
         (shrinkGrid hn G ⟨1, by omega⟩ ⟨n - 1, by omega⟩).val
         (shrinkGrid hn G ⟨1, by omega⟩ ⟨n, by omega⟩).val
         (shrinkGrid hn G ⟨2, by omega⟩ ⟨n - 1, by omega⟩).val
         (shrinkGrid hn G ⟨2, by omega⟩ ⟨n, by omega⟩).val = true := by
  have hn3 : 6 ≤ n + 3 := by omega
  have hklB := kL_bounds n (diagPhase hn3 G)
  have hbG := G_borders hn G hG
  have hrb := G_rborder_kr_eq_n2 hn G hG hkr_eq
  have h00 : shrinkGrid hn G ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = diagColorZ hn3 G ((n : ℤ) - 2) := by
    rw [shrinkGrid_mid_eq_G hn G hG 0 (n - 1) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)]
    rw [← hkr_eq]; convert hbG.2.1 using 2; exact Fin.ext (by dsimp; omega)
  have h01 : shrinkGrid hn G ⟨0, by omega⟩ ⟨n, by omega⟩ = diagColorZ hn3 G ((n : ℤ) - 2) := by
    rw [shrinkGrid_mid_eq_G hn G hG 0 n (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)]
    rw [← hkr_eq]; convert hbG.2.2.1 using 2; exact Fin.ext (by dsimp; omega)
  have h10 : shrinkGrid hn G ⟨1, by omega⟩ ⟨n - 1, by omega⟩ = diagColorZ hn3 G ((n : ℤ) - 2) := by
    dsimp only [shrinkGrid]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 1; omega
  have h11 : shrinkGrid hn G ⟨1, by omega⟩ ⟨n, by omega⟩ = diagColorZ hn3 G ((n : ℤ) - 2) := by
    dsimp only [shrinkGrid]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [← hkr_eq]; convert hbG.2.2.2.1 using 2; exact Fin.ext (by dsimp; omega)
  have h20 : shrinkGrid hn G ⟨2, by omega⟩ ⟨n - 1, by omega⟩ = diagColorZ hn3 G ((n : ℤ) - 3) := by
    dsimp only [shrinkGrid]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 1; omega
  have h21 : shrinkGrid hn G ⟨2, by omega⟩ ⟨n, by omega⟩ = G ⟨5, by omega⟩ ⟨n + 3, by omega⟩ := by
    dsimp only [shrinkGrid]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  rw [h00, h01, h10, h11, h20, h21]
  exact shrink_corner_v32_ok _ _ _ hrb.1 hrb.2.1 hrb.2.2

set_option maxHeartbeats 400000 in
private theorem shrinkGrid_v32_half {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4)
    (hG : IsDiag (by omega : 6 ≤ n + 3) G)
    (i j : ℕ) (hi : i + 2 < n + 1) (hj : j + 1 < n + 1)
    (hcond : (kL n (diagPhase (by omega : 6 ≤ n + 3) G) ≤ (j : ℤ) - ((i : ℤ) + 2) ∧
        ¬ ((j : ℤ) + 1 - (i : ℤ) ≤ kR n (diagPhase (by omega : 6 ≤ n + 3) G) + 2)) ∨
      (kL n (diagPhase (by omega : 6 ≤ n + 3) G) ≤ (j : ℤ) - ((i : ℤ) + 2) ∧
        (j : ℤ) + 1 - (i : ℤ) ≤ kR n (diagPhase (by omega : 6 ≤ n + 3) G) + 2 ∧
        ((i = 0 ∨ j = 0 ∨ i + j ≤ 3) ∨
         ¬ (i + 2 = n ∨ j + 1 = n ∨ (n - (i + 2)) + (n - (j + 1)) ≤ 3)))) :
    v32B (shrinkGrid hn G ⟨i, by omega⟩ ⟨j, by omega⟩).val
         (shrinkGrid hn G ⟨i, by omega⟩ ⟨j + 1, by omega⟩).val
         (shrinkGrid hn G ⟨i + 1, by omega⟩ ⟨j, by omega⟩).val
         (shrinkGrid hn G ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩).val
         (shrinkGrid hn G ⟨i + 2, by omega⟩ ⟨j, by omega⟩).val
         (shrinkGrid hn G ⟨i + 2, by omega⟩ ⟨j + 1, by omega⟩).val = true := by
  have hn3 : 6 ≤ n + 3 := by omega
  have hkrB := kR_bounds n (diagPhase hn3 G)
  have hklB := kL_bounds n (diagPhase hn3 G)
  have hGv := (good_iff G).mp hG.1
  rcases hcond with ⟨hdlo, hdgt⟩ | ⟨hdlo, hdhi, hside⟩
  · rw [shrinkGrid_right hn G hG i j (by omega) (by omega) (by omega) (by omega),
        shrinkGrid_right hn G hG i (j + 1) (by omega) (by omega) (by omega) (by omega),
        shrinkGrid_right hn G hG (i + 1) j (by omega) (by omega) (by omega) (by omega),
        shrinkGrid_right hn G hG (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
        shrinkGrid_right hn G hG (i + 2) j (by omega) (by omega) (by omega) (by omega),
        shrinkGrid_right hn G hG (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega)]
    simp only [sub_eq_add_neg, v32B_shift]
    exact hGv.2 i (j + 3) (by omega) (by omega)
  · by_cases hspec1 : i = 0 ∧ j = n - 1
    · rcases hspec1 with ⟨rfl, rfl⟩
      have hkr_eq : kR n (diagPhase hn3 G) = (n : ℤ) - 2 := by omega
      have e_n1 : n - 1 + 1 = n := by omega
      simp only [Nat.zero_add, e_n1]
      exact shrinkGrid_v32_corner hn G hG hkr_eq
    · by_cases hspec2 : i = n - 2 ∧ j = 0
      · rcases hspec2 with ⟨rfl, rfl⟩
        have hkl_eq : kL n (diagPhase hn3 G) = -(n : ℤ) := by omega
        have hrot := rot180V_shrinkGrid hn G hG
        have hph := diagPhase_rot180 hn3 G hG
        have hkr' : kR n (diagPhase hn3 (rot180V G)) = (n : ℤ) - 2 := by rw [hph, kR_rotPhase]; omega
        rw [← v32B_rot180]
        have hflip : ∀ a b (ha : a < n + 1) (hb : b < n + 1),
            shrinkGrid hn G ⟨a, ha⟩ ⟨b, hb⟩ = shrinkGrid hn (rot180V G) ⟨n - a, by omega⟩ ⟨n - b, by omega⟩ := by
          intro a b ha hb
          have h1 : rot180V (shrinkGrid hn G) ⟨n - a, by omega⟩ ⟨n - b, by omega⟩ = shrinkGrid hn G ⟨a, ha⟩ ⟨b, hb⟩ := by
            dsimp only [rot180V]; exact congr_arg₂ (shrinkGrid hn G) (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega))
          rw [← h1, hrot]
        rw [hflip (n - 2 + 2) (0 + 1) (by omega) (by omega), hflip (n - 2 + 2) 0 (by omega) (by omega),
            hflip (n - 2 + 1) (0 + 1) (by omega) (by omega), hflip (n - 2 + 1) 0 (by omega) (by omega),
            hflip (n - 2) (0 + 1) (by omega) (by omega), hflip (n - 2) 0 (by omega) (by omega)]
        have e0 : n - (n - 2 + 2) = 0 := by omega
        have e1 : n - (n - 2 + 1) = 1 := by omega
        have e2 : n - (n - 2) = 2 := by omega
        have ec0 : n - 0 = n := by omega
        have ec1 : n - (0 + 1) = n - 1 := by omega
        simp only [e0, e1, e2, ec0, ec1]
        exact shrinkGrid_v32_corner hn (rot180V G) (isDiag_rot180 hn3 G hG) hkr'
      · rw [shrinkGrid_mid_eq_G hn G hG i j (by omega) (by omega) (by omega) (by omega) (by omega),
            shrinkGrid_mid_eq_G hn G hG i (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
            shrinkGrid_mid_eq_G hn G hG (i + 1) j (by omega) (by omega) (by omega) (by omega) (by omega),
            shrinkGrid_mid_eq_G hn G hG (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
            shrinkGrid_mid_eq_G hn G hG (i + 2) j (by omega) (by omega) (by omega) (by omega) (by omega),
            shrinkGrid_mid_eq_G hn G hG (i + 2) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hGv.2 i j (by omega) (by omega)

private theorem shrinkGrid_isDiag {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4)
    (hG : IsDiag (by omega : 6 ≤ n + 3) G) : IsDiag hn (shrinkGrid hn G) := by
  have hn3 : 6 ≤ n + 3 := by omega
  have hph := diagPhase_rot180 hn3 G hG
  have hkr' : kR n (diagPhase hn3 (rot180V G)) = -(kL n (diagPhase hn3 G)) - 2 := by rw [hph, kR_rotPhase]
  have hkl' : kL n (diagPhase hn3 (rot180V G)) = -(kR n (diagPhase hn3 G)) - 2 := by rw [hph, kL_rotPhase]
  have hkrB := kR_bounds n (diagPhase hn3 G)
  have hklB := kL_bounds n (diagPhase hn3 G)
  have hrot := rot180V_shrinkGrid hn G hG
  have hgood : Good (shrinkGrid hn G) := by
    rw [good_iff]
    refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
    · by_cases hc1 : (kL n (diagPhase hn3 G) ≤ (j : ℤ) - ((i : ℤ) + 1) ∧ ¬ ((j : ℤ) + 2 - (i : ℤ) ≤ kR n (diagPhase hn3 G) + 2)) ∨
          (kL n (diagPhase hn3 G) ≤ (j : ℤ) - ((i : ℤ) + 1) ∧ (j : ℤ) + 2 - (i : ℤ) ≤ kR n (diagPhase hn3 G) + 2 ∧
            ((i = 0 ∨ j = 0 ∨ i + j ≤ 3) ∨
             ¬ (i + 1 = n ∨ j + 2 = n ∨ (n - (i + 1)) + (n - (j + 2)) ≤ 3)))
      · exact shrinkGrid_v23_half hn G hG i j (by omega) (by omega) hc1
      · have hrev := shrinkGrid_v23_half hn (rot180V G) (isDiag_rot180 hn3 G hG) (n - 1 - i) (n - 2 - j) (by omega) (by omega) (by omega)
        rw [← hrot, v23B_rot180] at hrev
        convert hrev using 2 <;> dsimp only [rot180V] <;> exact congr_arg Fin.val (congr_arg₂ (shrinkGrid hn G) (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega)))
    · by_cases hc1 : (kL n (diagPhase hn3 G) ≤ (j : ℤ) - ((i : ℤ) + 2) ∧ ¬ ((j : ℤ) + 1 - (i : ℤ) ≤ kR n (diagPhase hn3 G) + 2)) ∨
          (kL n (diagPhase hn3 G) ≤ (j : ℤ) - ((i : ℤ) + 2) ∧ (j : ℤ) + 1 - (i : ℤ) ≤ kR n (diagPhase hn3 G) + 2 ∧
            ((i = 0 ∨ j = 0 ∨ i + j ≤ 3) ∨
             ¬ (i + 2 = n ∨ j + 1 = n ∨ (n - (i + 2)) + (n - (j + 1)) ≤ 3)))
      · exact shrinkGrid_v32_half hn G hG i j (by omega) (by omega) hc1
      · have hrev := shrinkGrid_v32_half hn (rot180V G) (isDiag_rot180 hn3 G hG) (n - 2 - i) (n - 1 - j) (by omega) (by omega) (by omega)
        rw [← hrot, v32B_rot180] at hrev
        convert hrev using 2 <;> dsimp only [rot180V] <;> exact congr_arg Fin.val (congr_arg₂ (shrinkGrid hn G) (Fin.ext (by dsimp [Fin.rev]; omega)) (Fin.ext (by dsimp [Fin.rev]; omega)))
  refine ⟨hgood, ?_⟩
  have hsub22 : (subgrid (shrinkGrid hn G) 2 2 (by omega) (by omega) : Fin 3 → Fin 3 → Fin 4) =
      subgrid G 2 2 (by omega) (by omega) := by
    funext a b
    dsimp only [subgrid, shrinkGrid]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact (inClean_eq_diagColorZ hn3 G (hasCleanStripes_all hn3 G hG) (2 + a.val) (2 + b.val) (by unfold InClean; omega)).symm
  rw [hsub22]; exact hG.2

private theorem diagPhase_expandDiag {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hg : IsDiag hn g) (cR cL : Choice10) :
    diagPhase (by omega : 6 ≤ n + 3) (expandDiag hn g cR cL) = diagPhase hn g := by
  have hkrB := kR_bounds n (diagPhase hn g)
  have hklB := kL_bounds n (diagPhase hn g)
  have hc := hasCleanStripes_all hn g hg
  have hat : ∀ a b (ha : 2 ≤ a) (ha' : a ≤ 3) (hb : 2 ≤ b) (hb' : b ≤ 3),
      expandDiag hn g cR cL ⟨a, by omega⟩ ⟨b, by omega⟩ = g ⟨a, by omega⟩ ⟨b, by omega⟩ := by
    intro a b ha ha' hb hb'
    dsimp only [expandDiag]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact (inClean_eq_diagColorZ hn g hc a b (by unfold InClean; omega)).symm
  unfold diagPhase
  rw [hat 3 2 (by omega) (by omega) (by omega) (by omega),
      hat 2 2 (by omega) (by omega) (by omega) (by omega),
      hat 2 3 (by omega) (by omega) (by omega) (by omega)]

private theorem diagPhase_shrinkGrid {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4)
    (hG : IsDiag (by omega : 6 ≤ n + 3) G) :
    diagPhase hn (shrinkGrid hn G) = diagPhase (by omega : 6 ≤ n + 3) G := by
  have hn3 : 6 ≤ n + 3 := by omega
  have hkrB := kR_bounds n (diagPhase hn3 G)
  have hklB := kL_bounds n (diagPhase hn3 G)
  have hc := hasCleanStripes_all hn3 G hG
  have hat : ∀ a b (ha : 2 ≤ a) (ha' : a ≤ 3) (hb : 2 ≤ b) (hb' : b ≤ 3),
      shrinkGrid hn G ⟨a, by omega⟩ ⟨b, by omega⟩ = G ⟨a, by omega⟩ ⟨b, by omega⟩ := by
    intro a b ha ha' hb hb'
    dsimp only [shrinkGrid]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact (inClean_eq_diagColorZ hn3 G hc a b (by unfold InClean; omega)).symm
  unfold diagPhase
  rw [hat 3 2 (by omega) (by omega) (by omega) (by omega),
      hat 2 2 (by omega) (by omega) (by omega) (by omega),
      hat 2 3 (by omega) (by omega) (by omega) (by omega)]

private theorem diagColorZ_expandDiag {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hg : IsDiag hn g) (cR cL : Choice10) :
    let hn3 : 6 ≤ n + 3 := by omega
    let G := expandDiag hn g cR cL
    let r := diagPhase hn g
    let kr := kR n r
    let kl := kL n r
    (∀ d : ℤ, -(n - 2 : ℤ) ≤ d → d ≤ (n - 2 : ℤ) → diagColorZ hn3 G d = diagColorZ hn g d) ∧
    diagColorZ hn3 G (kr + 3) = diagColorZ hn g kr + cR.1.1 ∧
    diagColorZ hn3 G (kl - 1) = diagColorZ hn g (kl + 2) + cL.1.1 := by
  have hn3 : 6 ≤ n + 3 := by omega
  have hG := expandDiag_isDiag hn g hg cR cL
  have hcG := hasCleanStripes_all hn3 (expandDiag hn g cR cL) hG
  have hkrB := kR_bounds n (diagPhase hn g)
  have hklB := kL_bounds n (diagPhase hn g)
  have hmid : ∀ d : ℤ, -(n - 2 : ℤ) ≤ d → d ≤ (n - 2 : ℤ) →
      diagColorZ hn3 (expandDiag hn g cR cL) d = diagColorZ hn g d := by
    intro d hd1 hd2
    have hstep : ∀ a b (hinc : InClean (n + 3) a b), (b : ℤ) - (a : ℤ) = d →
        ¬ (a = 0 ∨ b = 0 ∨ a + b ≤ 3) → ¬ (a = n + 3 ∨ b = n + 3 ∨ (n + 3 - a) + (n + 3 - b) ≤ 3) →
        diagColorZ hn3 (expandDiag hn g cR cL) d = diagColorZ hn g d := by
      intro a b hinc hji hntl hnbr
      rw [← hji, ← inClean_eq_diagColorZ hn3 (expandDiag hn g cR cL) hcG a b hinc]
      dsimp only [expandDiag]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_neg hntl, dif_neg hnbr, if_neg (by omega), if_neg (by omega), hji]
    by_cases hneg : d ≤ -2
    · exact hstep ((-d).toNat + 2) 2 (by unfold InClean; omega) (by omega) (by omega) (by omega)
    · by_cases hm1 : d = -1
      · exact hstep 3 2 (by unfold InClean; omega) (by omega) (by omega) (by omega)
      · by_cases h0 : d = 0
        · exact hstep 2 2 (by unfold InClean; omega) (by omega) (by omega) (by omega)
        · by_cases h1 : d = 1
          · exact hstep 2 3 (by unfold InClean; omega) (by omega) (by omega) (by omega)
          · exact hstep 2 (d.toNat + 2) (by unfold InClean; omega) (by omega) (by omega) (by omega)
  have hcR : diagColorZ hn3 (expandDiag hn g cR cL) (kR n (diagPhase hn g) + 3) =
      diagColorZ hn g (kR n (diagPhase hn g)) + cR.1.1 := by
    have hinc : InClean (n + 3) 1 (kR n (diagPhase hn g) + 4).toNat := by unfold InClean; omega
    have h := inClean_eq_diagColorZ hn3 (expandDiag hn g cR cL) hcG 1 (kR n (diagPhase hn g) + 4).toNat hinc
    have hd_eq : (((kR n (diagPhase hn g) + 4).toNat : ℕ) : ℤ) - (1 : ℕ) = kR n (diagPhase hn g) + 3 := by omega
    rw [hd_eq] at h; rw [← h]
    dsimp only [expandDiag]
    rw [dif_neg (by omega), dif_pos (by omega), if_neg (by omega), if_neg (by omega)]
  have hcL : diagColorZ hn3 (expandDiag hn g cR cL) (kL n (diagPhase hn g) - 1) =
      diagColorZ hn g (kL n (diagPhase hn g) + 2) + cL.1.1 := by
    have hinc : InClean (n + 3) (-(kL n (diagPhase hn g)) + 2).toNat 1 := by unfold InClean; omega
    have h := inClean_eq_diagColorZ hn3 (expandDiag hn g cR cL) hcG (-(kL n (diagPhase hn g)) + 2).toNat 1 hinc
    have hd_eq : (1 : ℕ) - ((-(kL n (diagPhase hn g)) + 2).toNat : ℤ) = kL n (diagPhase hn g) - 1 := by omega
    rw [hd_eq] at h; rw [← h]
    dsimp only [expandDiag]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega),
        if_neg (by omega), if_neg (by omega)]
  exact ⟨hmid, hcR, hcL⟩

private theorem shrinkCR_expandDiag {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hg : IsDiag hn g) (cR cL : Choice10) :
    shrinkCR hn (expandDiag hn g cR cL) = cR.1 := by
  have hph := diagPhase_expandDiag hn g hg cR cL
  have hcol := diagColorZ_expandDiag hn g hg cR cL
  have hkrB := kR_bounds n (diagPhase hn g)
  have htop : expandDiag hn g cR cL ⟨0, by omega⟩ ⟨(kR n (diagPhase hn g) + 3).toNat, by omega⟩ =
      diagColorZ hn g (kR n (diagPhase hn g)) + cR.1.2.1 := by
    dsimp only [expandDiag]
    rw [dif_neg (by omega), dif_pos (by omega), if_pos (by omega)]
  have hrt : expandDiag hn g cR cL ⟨(n + 3 - (kR n (diagPhase hn g) + 3)).toNat, by omega⟩ ⟨n + 3, by omega⟩ =
      diagColorZ hn g (kR n (diagPhase hn g)) + cR.1.2.2 := by
    dsimp only [expandDiag]
    rw [dif_neg (by omega), dif_pos (by omega), if_neg (by omega), if_pos (by omega)]
  dsimp only [shrinkCR]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    rw [hph, hcol.2.1, hcol.1 (kR n (diagPhase hn g)) (by omega) (by omega)]
    simp only [add_sub_cancel_left]
  · dsimp only
    have e1 : expandDiag hn g cR cL ⟨0, by omega⟩ ⟨(kR n (diagPhase (by omega : 6 ≤ n + 3) (expandDiag hn g cR cL)) + 3).toNat, by have := (kR_bounds n (diagPhase (by omega : 6 ≤ n + 3) (expandDiag hn g cR cL))).2.1; omega⟩ =
        expandDiag hn g cR cL ⟨0, by omega⟩ ⟨(kR n (diagPhase hn g) + 3).toNat, by omega⟩ :=
      congr_arg₂ (expandDiag hn g cR cL) rfl (Fin.ext (by dsimp; rw [hph]))
    rw [e1, htop, hph, hcol.1 (kR n (diagPhase hn g)) (by omega) (by omega)]
    simp only [add_sub_cancel_left]
  · dsimp only
    have e2 : expandDiag hn g cR cL ⟨(n + 3 - (kR n (diagPhase (by omega : 6 ≤ n + 3) (expandDiag hn g cR cL)) + 3)).toNat, by have := (kR_bounds n (diagPhase (by omega : 6 ≤ n + 3) (expandDiag hn g cR cL))).1; omega⟩ ⟨n + 3, by omega⟩ =
        expandDiag hn g cR cL ⟨(n + 3 - (kR n (diagPhase hn g) + 3)).toNat, by omega⟩ ⟨n + 3, by omega⟩ :=
      congr_arg₂ (expandDiag hn g cR cL) (Fin.ext (by dsimp; rw [hph])) rfl
    rw [e2, hrt, hph, hcol.1 (kR n (diagPhase hn g)) (by omega) (by omega)]
    simp only [add_sub_cancel_left]

private theorem shrinkCL_expandDiag {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hg : IsDiag hn g) (cR cL : Choice10) :
    shrinkCL hn (expandDiag hn g cR cL) = cL.1 := by
  unfold shrinkCL
  rw [rot180V_expandDiag hn g hg cR cL]
  exact shrinkCR_expandDiag hn (rot180V g) (isDiag_rot180 hn g hg) cL cR

private theorem shrinkGrid_expandDiag {n : ℕ} (hn : 6 ≤ n) (g : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hg : IsDiag hn g) (cR cL : Choice10) :
    shrinkGrid hn (expandDiag hn g cR cL) = g := by
  have hph := diagPhase_expandDiag hn g hg cR cL
  have hcol := diagColorZ_expandDiag hn g hg cR cL
  have hkrB := kR_bounds n (diagPhase hn g)
  have hklB := kL_bounds n (diagPhase hn g)
  have hc_g := hasCleanStripes_all hn g hg
  funext i j
  dsimp only [shrinkGrid]
  rw [hph, hcol.2.1, hcol.2.2,
      hcol.1 (kR n (diagPhase hn g)) (by omega) (by omega),
      hcol.1 (kL n (diagPhase hn g) + 2) (by omega) (by omega)]
  simp only [add_sub_cancel_left]
  by_cases c1 : kR n (diagPhase hn g) + 3 ≤ (j.val : ℤ) - (i.val : ℤ)
  · rw [if_pos c1]
    dsimp only [expandDiag]
    rw [dif_pos (by omega)]
    simp only [Nat.add_sub_cancel, add_sub_cancel_right]
  · by_cases c2 : (j.val : ℤ) - (i.val : ℤ) ≤ kL n (diagPhase hn g) - 1
    · rw [if_neg c1, if_pos c2]
      dsimp only [expandDiag]
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      simp only [Nat.add_sub_cancel, add_sub_cancel_right]
    · rw [if_neg c1, if_neg c2]
      by_cases c3 : i.val = 0 ∨ j.val = 0 ∨ i.val + j.val ≤ 3
      · rw [if_pos c3]
        dsimp only [expandDiag]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos c3]
      · by_cases c4 : i.val = n ∨ j.val = n ∨ (n - i.val) + (n - j.val) ≤ 3
        · rw [if_neg c3, if_pos c4]
          dsimp only [expandDiag]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), dif_pos (by omega)]
          simp only [Nat.add_sub_cancel]
        · rw [if_neg c3, if_neg c4]
          have hinc : InClean n i.val j.val := by unfold InClean; omega
          rw [hcol.1 _ (by unfold InClean at hinc; omega) (by unfold InClean at hinc; omega)]
          exact (inClean_eq_diagColorZ hn g hc_g i.val j.val hinc).symm

private theorem expandDiag_shrinkDiag {n : ℕ} (hn : 6 ≤ n) (G : Fin (n + 4) → Fin (n + 4) → Fin 4)
    (hG : IsDiag (by omega : 6 ≤ n + 3) G) :
    expandDiag hn (shrinkGrid hn G)
      ⟨shrinkCR hn G, shrinkCR_isChoice10 hn G hG⟩
      ⟨shrinkCL hn G, shrinkCL_isChoice10 hn G hG⟩ = G := by
  have hn3 : 6 ≤ n + 3 := by omega
  have hg := shrinkGrid_isDiag hn G hG
  have hph := diagPhase_shrinkGrid hn G hG
  have hkrB := kR_bounds n (diagPhase hn3 G)
  have hklB := kL_bounds n (diagPhase hn3 G)
  have hcG := hasCleanStripes_all hn3 G hG
  have hcol : ∀ d : ℤ, -(n - 2 : ℤ) ≤ d → d ≤ (n - 2 : ℤ) →
      diagColorZ hn (shrinkGrid hn G) d = diagColorZ hn3 G d := by
    intro d hd1 hd2
    have hcg := hasCleanStripes_all hn (shrinkGrid hn G) hg
    have hstep : ∀ a b (hinc : InClean n a b), (b : ℤ) - (a : ℤ) = d →
        diagColorZ hn (shrinkGrid hn G) d = diagColorZ hn3 G d := by
      intro a b hinc hji
      rw [← hji, ← inClean_eq_diagColorZ hn (shrinkGrid hn G) hcg a b hinc]
      dsimp only [shrinkGrid]
      rw [if_neg (by unfold InClean at hinc; omega), if_neg (by unfold InClean at hinc; omega)]
      by_cases htl : a = 0 ∨ b = 0 ∨ a + b ≤ 3
      · unfold InClean at hinc; omega
      · rw [if_neg htl]
        by_cases hbr : a = n ∨ b = n ∨ (n - a) + (n - b) ≤ 3
        · unfold InClean at hinc; omega
        · rw [if_neg hbr, hji]
    by_cases hneg : d ≤ -2
    · exact hstep ((-d).toNat + 1) 1 (by unfold InClean; omega) (by omega)
    · by_cases hm1 : d = -1
      · exact hstep 3 2 (by unfold InClean; omega) (by omega)
      · by_cases h0 : d = 0
        · exact hstep 2 2 (by unfold InClean; omega) (by omega)
        · by_cases h1 : d = 1
          · exact hstep 2 3 (by unfold InClean; omega) (by omega)
          · exact hstep 1 (d.toNat + 1) (by unfold InClean; omega) (by omega)
  have hhalf : ∀ (G : Fin (n + 4) → Fin (n + 4) → Fin 4) (hG : IsDiag hn3 G) (i j : Fin (n + 4)),
      kL n (diagPhase hn3 G) ≤ (j.val : ℤ) - (i.val : ℤ) →
      ¬ ((j.val : ℤ) - (i.val : ℤ) ≤ kR n (diagPhase hn3 G) + 2 ∧
         (i.val = n + 3 ∨ j.val = n + 3 ∨ (n + 3 - i.val) + (n + 3 - j.val) ≤ 3)) →
      expandDiag hn (shrinkGrid hn G)
        ⟨shrinkCR hn G, shrinkCR_isChoice10 hn G hG⟩
        ⟨shrinkCL hn G, shrinkCL_isChoice10 hn G hG⟩ i j = G i j := by
    intro G hG i j hdlo hnbr
    have hg := shrinkGrid_isDiag hn G hG
    have hph := diagPhase_shrinkGrid hn G hG
    have hkrB := kR_bounds n (diagPhase hn3 G)
    have hklB := kL_bounds n (diagPhase hn3 G)
    have hcG := hasCleanStripes_all hn3 G hG
    have hbG := G_borders hn G hG
    have hcol' : ∀ d : ℤ, -(n - 2 : ℤ) ≤ d → d ≤ (n - 2 : ℤ) →
        diagColorZ hn (shrinkGrid hn G) d = diagColorZ hn3 G d := by
      intro d hd1 hd2
      have hcg := hasCleanStripes_all hn (shrinkGrid hn G) hg
      have hstep : ∀ a b (hinc : InClean n a b), (b : ℤ) - (a : ℤ) = d →
          diagColorZ hn (shrinkGrid hn G) d = diagColorZ hn3 G d := by
        intro a b hinc hji
        rw [← hji, ← inClean_eq_diagColorZ hn (shrinkGrid hn G) hcg a b hinc]
        dsimp only [shrinkGrid]
        rw [if_neg (by unfold InClean at hinc; omega), if_neg (by unfold InClean at hinc; omega),
            if_neg (by unfold InClean at hinc; omega), if_neg (by unfold InClean at hinc; omega), hji]
      by_cases hneg : d ≤ -2
      · exact hstep ((-d).toNat + 1) 1 (by unfold InClean; omega) (by omega)
      · by_cases hm1 : d = -1
        · exact hstep 3 2 (by unfold InClean; omega) (by omega)
        · by_cases h0 : d = 0
          · exact hstep 2 2 (by unfold InClean; omega) (by omega)
          · by_cases h1 : d = 1
            · exact hstep 2 3 (by unfold InClean; omega) (by omega)
            · exact hstep 1 (d.toNat + 1) (by unfold InClean; omega) (by omega)
    have hkr_eq : kR n (diagPhase hn (shrinkGrid hn G)) = kR n (diagPhase hn3 G) := congr_arg (kR n) hph
    have hkl_eq : kL n (diagPhase hn (shrinkGrid hn G)) = kL n (diagPhase hn3 G) := congr_arg (kL n) hph
    dsimp only [expandDiag, shrinkCR]
    by_cases c1 : kR n (diagPhase hn (shrinkGrid hn G)) + 6 ≤ (j.val : ℤ) - (i.val : ℤ)
    · rw [dif_pos c1]
      dsimp only [shrinkGrid]
      rw [if_pos (by omega)]
      have ej : j.val - 3 + 3 = j.val := by omega
      have eG : G ⟨i.val, by omega⟩ ⟨j.val - 3 + 3, by omega⟩ = G i j :=
        congr_arg₂ G (Fin.ext rfl) (Fin.ext ej)
      rw [eG, sub_add_cancel]
    · by_cases c2 : kR n (diagPhase hn (shrinkGrid hn G)) + 3 ≤ (j.val : ℤ) - (i.val : ℤ)
      · rw [dif_neg c1, dif_pos c2, hkr_eq, hcol' _ (by omega) (by omega)]
        by_cases e1 : (j.val : ℤ) - (i.val : ℤ) = kR n (diagPhase hn3 G) + 3 ∧ i.val = 0
        · rw [if_pos e1, add_sub_cancel]
          exact congr_arg₂ G (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        · by_cases e2 : (j.val : ℤ) - (i.val : ℤ) = kR n (diagPhase hn3 G) + 3 ∧ j.val = n + 3
          · rw [if_neg e1, if_pos e2, add_sub_cancel]
            exact congr_arg₂ G (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          · rw [if_neg e1, if_neg e2, add_sub_cancel]
            by_cases hi0 : i.val = 0
            · by_cases hd4 : (j.val : ℤ) - (i.val : ℤ) = kR n (diagPhase hn3 G) + 4
              · symm; convert hbG.2.2.2.2.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
              · have hd5 : (j.val : ℤ) - (i.val : ℤ) = kR n (diagPhase hn3 G) + 5 := by omega
                symm; convert hbG.2.2.2.2.2.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
            · by_cases hjM : j.val = n + 3
              · by_cases hd4 : (j.val : ℤ) - (i.val : ℤ) = kR n (diagPhase hn3 G) + 4
                · symm; convert hbG.2.2.2.2.2.2.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
                · have hd5 : (j.val : ℤ) - (i.val : ℤ) = kR n (diagPhase hn3 G) + 5 := by omega
                  symm; convert hbG.2.2.2.2.2.2.2.2.2.1 using 2 <;> exact Fin.ext (by dsimp; omega)
              · have hinc : InClean (n + 3) i.val j.val := by unfold InClean; omega
                rw [inClean_eq_diagColorZ hn3 G hcG i.val j.val hinc]
                exact diagColorZ_eq_of_div3 hn3 G hG _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [dif_neg c1, dif_neg c2, dif_neg (by omega), dif_neg (by omega)]
        by_cases htl : i.val = 0 ∨ j.val = 0 ∨ i.val + j.val ≤ 3
        · rw [dif_pos htl]
          dsimp only [shrinkGrid]
          rw [if_neg (by omega), if_neg (by omega), if_pos htl]
        · rw [dif_neg htl, dif_neg (by omega)]
          have hinc : InClean (n + 3) i.val j.val := by unfold InClean; omega
          rw [inClean_eq_diagColorZ hn3 G hcG i.val j.val hinc]
          by_cases hgt : (n : ℤ) - 2 < (j.val : ℤ) - (i.val : ℤ)
          · rw [if_pos hgt, hkr_eq, hcol' _ (by omega) (by omega)]
            exact diagColorZ_eq_of_div3 hn3 G hG _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hlt : (j.val : ℤ) - (i.val : ℤ) < -((n : ℤ) - 2)
            · rw [if_neg hgt, if_pos hlt, hkl_eq, hcol' _ (by omega) (by omega)]
              exact diagColorZ_eq_of_div3 hn3 G hG _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
            · rw [if_neg hgt, if_neg hlt, hcol' _ (by omega) (by omega)]
  funext i j
  by_cases hc : kL n (diagPhase hn3 G) ≤ (j.val : ℤ) - (i.val : ℤ) ∧
      ¬ ((j.val : ℤ) - (i.val : ℤ) ≤ kR n (diagPhase hn3 G) + 2 ∧
         (i.val = n + 3 ∨ j.val = n + 3 ∨ (n + 3 - i.val) + (n + 3 - j.val) ≤ 3))
  · exact hhalf G hG i j hc.1 hc.2
  · have hph' := diagPhase_rot180 hn3 G hG
    have hkr' : kR n (diagPhase hn3 (rot180V G)) = -(kL n (diagPhase hn3 G)) - 2 := by rw [hph', kR_rotPhase]
    have hkl' : kL n (diagPhase hn3 (rot180V G)) = -(kR n (diagPhase hn3 G)) - 2 := by rw [hph', kL_rotPhase]
    have hrev := hhalf (rot180V G) (isDiag_rot180 hn3 G hG) i.rev j.rev
      (by dsimp [Fin.rev]; omega) (by dsimp [Fin.rev]; omega)
    have hcl_rot : shrinkCL hn (rot180V G) = shrinkCR hn G := by
      unfold shrinkCL; rw [rot180V_rot180V]
    have hsub1 : (⟨shrinkCL hn (rot180V G), shrinkCL_isChoice10 hn (rot180V G) (isDiag_rot180 hn3 G hG)⟩ : Choice10) =
        ⟨shrinkCR hn G, shrinkCR_isChoice10 hn G hG⟩ := Subtype.ext hcl_rot
    have hsub2 : (⟨shrinkCR hn (rot180V G), shrinkCR_isChoice10 hn (rot180V G) (isDiag_rot180 hn3 G hG)⟩ : Choice10) =
        ⟨shrinkCL hn G, shrinkCL_isChoice10 hn G hG⟩ := rfl
    rw [hsub1, hsub2, ← rot180V_shrinkGrid hn G hG, ← rot180V_expandDiag hn _ hg] at hrev
    simpa only [rot180V, Fin.rev_rev] using hrev

open Classical in
private theorem a_recurrence {n : ℕ} (hn : 6 ≤ n) : a (n + 3) = 100 * a n := by
  have hn3 : 6 ≤ n + 3 := by omega
  rw [a_eq_two_mul_diag hn3, a_eq_two_mul_diag hn]
  let e : {g : Fin (n + 1) → Fin (n + 1) → Fin 4 // IsDiag hn g} × Choice10 × Choice10 ≃
      {G : Fin (n + 4) → Fin (n + 4) → Fin 4 // IsDiag hn3 G} :=
    { toFun := fun ⟨⟨g, hg⟩, cR, cL⟩ => ⟨expandDiag hn g cR cL, expandDiag_isDiag hn g hg cR cL⟩,
      invFun := fun ⟨G, hG⟩ =>
        (⟨shrinkGrid hn G, shrinkGrid_isDiag hn G hG⟩,
         ⟨shrinkCR hn G, shrinkCR_isChoice10 hn G hG⟩,
         ⟨shrinkCL hn G, shrinkCL_isChoice10 hn G hG⟩),
      left_inv := fun ⟨⟨g, hg⟩, cR, cL⟩ => by
        refine Prod.ext (Subtype.ext (shrinkGrid_expandDiag hn g hg cR cL)) (Prod.ext ?_ ?_)
        · exact Subtype.ext (shrinkCR_expandDiag hn g hg cR cL)
        · exact Subtype.ext (shrinkCL_expandDiag hn g hg cR cL),
      right_inv := fun ⟨G, hG⟩ => Subtype.ext (expandDiag_shrinkDiag hn G hG) }
  have hcard := Fintype.card_congr e
  have hch : Fintype.card Choice10 = 10 := by convert card_choice10
  simp only [Fintype.card_prod, hch, Fintype.card_subtype] at hcard
  have heq : 2 * (Finset.univ.filter fun v : Fin (n + 4) → Fin (n + 4) → Fin 4 => IsDiag hn3 v).card =
      100 * (2 * (Finset.univ.filter fun v : Fin (n + 1) → Fin (n + 1) → Fin 4 => IsDiag hn v).card) := by
    omega
  exact heq

private theorem rec_int : ∀ n > 7, (a n : ℤ) = 100 * a (n - 3) := by
  intro n hn
  by_cases h8 : n = 8
  · subst h8; rw [a_8, a_5]; norm_num
  · have h6 : 6 ≤ n - 3 := by omega
    have h := a_recurrence h6
    have heq : n - 3 + 3 = n := by omega
    rw [heq] at h
    exact_mod_cast h

open PowerSeries in
private theorem main_proof :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - 100 * X ^ 3) =
      4 * X * (64 + 265 * X + 1284 * X ^ 2 + 1830 * X ^ 3 + 3234 * X ^ 4 - 7224 * X ^ 5
        - 5440 * X ^ 6) ∧
    ∀ n > 7, (a n : ℤ) = 100 * a (n - 3) := by
  refine ⟨?_, rec_int⟩
  set F : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)
  have hR : (4 * X * (64 + 265 * X + 1284 * X ^ 2 + 1830 * X ^ 3 + 3234 * X ^ 4 - 7224 * X ^ 5
        - 5440 * X ^ 6) : PowerSeries ℚ) =
      PowerSeries.C 256 * X ^ 1 + PowerSeries.C 1060 * X ^ 2 + PowerSeries.C 5136 * X ^ 3 +
      PowerSeries.C 7320 * X ^ 4 + PowerSeries.C 12936 * X ^ 5 + PowerSeries.C (-28896) * X ^ 6 +
      PowerSeries.C (-21760) * X ^ 7 := by
    simp only [map_neg, map_ofNat]
    ring
  rw [hR]
  ext k
  have h100 : F * (1 - 100 * X ^ 3) = F - PowerSeries.C (100 : ℚ) * (X ^ 3 * F) := by
    simp only [map_ofNat]; ring
  rw [h100, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  dsimp only [F]
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  have hrec : ∀ m : ℕ, 8 ≤ m → (a m : ℚ) = 100 * (a (m - 3) : ℚ) := by
    intro m hm
    have h := rec_int m (by omega)
    exact_mod_cast h
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · simp
  · simp [a_1]
  · simp [a_2]
  · simp [a_3]
  · simp [a_4, a_1]; norm_num
  · simp [a_5, a_2]; norm_num
  · simp [a_6, a_3]; norm_num
  · simp [a_7, a_4]; norm_num
  · have ek : k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = k + 8 := by omega
    rw [ek]
    have hk8 : 8 ≤ k + 8 := by omega
    have hr := hrec (k + 8) hk8
    have hsub : k + 8 - 3 = k + 5 := by omega
    rw [hsub] at hr
    simp only [show k + 8 ≠ 0 by omega, show 3 ≤ k + 8 by omega,
      show k + 5 ≠ 0 by omega, show k + 8 ≠ 1 by omega, show k + 8 ≠ 2 by omega,
      show k + 8 ≠ 3 by omega, show k + 8 ≠ 4 by omega, show k + 8 ≠ 5 by omega,
      show k + 8 ≠ 6 by omega, show k + 8 ≠ 7 by omega,
      ↓reduceIte, mul_zero, add_zero, hsub]
    linarith

end ProofA206198

theorem OMA.solution : type_of% @OMA.S_oeis_a206198.main :=
  ProofA206198.main_proof
