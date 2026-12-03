import OMAStatements.S_mo_201043
import Mathlib

namespace OMA.W245b

open OMA.S_mo_201043

def shp : Set (ℤ × ℤ) := squareCells 3 (16, 1) ∪ squareCells 4 (12, 0) ∪ squareCells 6 (0, 0)

noncomputable def F0 : Finset (ℤ × ℤ) :=
  (Finset.Ico (16:ℤ) 19 ×ˢ Finset.Ico (1:ℤ) 4) ∪ (Finset.Ico (12:ℤ) 16 ×ˢ Finset.Ico (0:ℤ) 4) ∪
    (Finset.Ico (0:ℤ) 6 ×ˢ Finset.Ico (0:ℤ) 6)

noncomputable def F1 : Finset (ℤ × ℤ) :=
  (Finset.Ico (-7:ℤ) (-4) ×ˢ Finset.Ico (2:ℤ) 5) ∪ (Finset.Ico (-4:ℤ) 0 ×ˢ Finset.Ico (2:ℤ) 6) ∪
    (Finset.Ico (6:ℤ) 12 ×ˢ Finset.Ico (0:ℤ) 6)

def w : ℤ × ℤ := (11, 5)

def lat (i j : ℤ) : ℤ × ℤ := (61 * i + 19 * j, 2 * j)

def red (u : ℤ × ℤ) : ℤ × ℤ := ((u.1 - (u.2 / 2) * 19) % 61, u.2 % 2)

def memF : Bool → (ℤ × ℤ) → Prop
  | false, u => u ∈ F0
  | true, u => u ∈ F1

noncomputable instance (k : Bool) (u : ℤ × ℤ) : Decidable (memF k u) := by
  cases k <;> unfold memF <;> infer_instance

def tile (v : ℤ × ℤ) : Bool → Set (ℤ × ℤ)
  | false => (fun p => v + orientCell false false false p) '' shp
  | true => (fun p => (v + w) + orientCell false true true p) '' shp

theorem mem_shp (u : ℤ × ℤ) : u ∈ shp ↔ u ∈ F0 := by
  obtain ⟨x, y⟩ := u
  simp only [shp, F0, squareCells, Set.mem_union, Set.mem_setOf_eq, Finset.mem_union,
    Finset.mem_product, Finset.mem_Ico, Nat.cast_ofNat]
  omega

theorem mem_F1 (u : ℤ × ℤ) : w - u ∈ F0 ↔ u ∈ F1 := by
  obtain ⟨x, y⟩ := u
  simp only [w, F0, F1, Finset.mem_union, Finset.mem_product, Finset.mem_Ico, Prod.mk_sub_mk]
  omega

theorem or0 (q : ℤ × ℤ) : orientCell false false false q = q := by
  obtain ⟨x, y⟩ := q
  rfl

theorem or1 (q : ℤ × ℤ) : orientCell false true true q = -q := by
  obtain ⟨x, y⟩ := q
  rfl

theorem mem_tile (v p : ℤ × ℤ) (k : Bool) : p ∈ tile v k ↔ memF k (p - v) := by
  cases k
  · simp only [tile, memF, Set.mem_image, or0]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [add_sub_cancel_left]
      exact (mem_shp q).1 hq
    · intro h
      exact ⟨p - v, (mem_shp _).2 h, add_sub_cancel v p⟩
  · simp only [tile, memF, Set.mem_image, or1]
    rw [← mem_F1]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have : w - (v + w + -q - v) = q := by abel
      rw [this]
      exact (mem_shp q).1 hq
    · intro h
      refine ⟨w - (p - v), (mem_shp _).2 h, ?_⟩
      abel

theorem red_add (u : ℤ × ℤ) (i j : ℤ) : red (u + lat i j) = red u := by
  obtain ⟨x, y⟩ := u
  simp only [red, lat, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> omega

theorem ex_box : ∀ r ∈ (Finset.Ico (0:ℤ) 61 ×ˢ Finset.Ico (0:ℤ) 2),
    ∃ i ∈ Finset.Icc (-1:ℤ) 2, ∃ j ∈ Finset.Icc (-3:ℤ) 1, ∃ k : Bool, memF k (r - lat i j) := by
  decide +kernel

theorem uniq_fin : ∀ u ∈ F0 ∪ F1, ∀ u' ∈ F0 ∪ F1, ∀ k k' : Bool,
    memF k u → memF k' u' → red u = red u' → u = u' ∧ k = k' := by
  decide +kernel

theorem memF_sub (k : Bool) (u : ℤ × ℤ) (h : memF k u) : u ∈ F0 ∪ F1 := by
  cases k
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ h

set_option maxRecDepth 100000 in
theorem cover (p : ℤ × ℤ) : ∃ i j : ℤ, ∃ k : Bool, memF k (p - lat i j) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℤ, j0 = y / 2 := ⟨_, rfl⟩
  obtain ⟨i0, hi0⟩ : ∃ i0 : ℤ, i0 = (x - 19 * j0) / 61 := ⟨_, rfl⟩
  have hr : (x - (61 * i0 + 19 * j0), y - 2 * j0) ∈
      (Finset.Ico (0:ℤ) 61 ×ˢ Finset.Ico (0:ℤ) 2) := by
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    dsimp only
    omega
  obtain ⟨i, -, j, -, k, hk⟩ := ex_box _ hr
  refine ⟨i0 + i, j0 + j, k, ?_⟩
  have e : (x, y) - lat (i0 + i) (j0 + j) =
      (x - (61 * i0 + 19 * j0), y - 2 * j0) - lat i j := by
    simp only [lat, Prod.mk_sub_mk, Prod.mk.injEq]
    constructor <;> ring
  rw [e]
  exact hk

theorem uniq (p : ℤ × ℤ) (i j i' j' : ℤ) (k k' : Bool) (h : memF k (p - lat i j))
    (h' : memF k' (p - lat i' j')) : lat i j = lat i' j' ∧ k = k' := by
  have e : p - lat i j = (p - lat i' j') + lat (i' - i) (j' - j) := by
    obtain ⟨x, y⟩ := p
    simp only [lat, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  have hr : red (p - lat i j) = red (p - lat i' j') := by
    rw [e, red_add]
  obtain ⟨h1, h2⟩ := uniq_fin _ (memF_sub _ _ h) _ (memF_sub _ _ h') k k' h h' hr
  exact ⟨sub_right_injective h1, h2⟩

theorem tiles_ok : TilesPlane shp := by
  refine ⟨{T | ∃ i j : ℤ, ∃ k : Bool, T = tile (lat i j) k}, ?_, ?_⟩
  · rintro T ⟨i, j, k, rfl⟩
    cases k
    · exact ⟨lat i j, false, false, false, rfl⟩
    · exact ⟨lat i j + w, false, true, true, rfl⟩
  · intro p
    obtain ⟨i, j, k, hk⟩ := cover p
    refine ⟨tile (lat i j) k, ⟨⟨i, j, k, rfl⟩, (mem_tile _ _ _).2 hk⟩, ?_⟩
    rintro T ⟨⟨i', j', k', rfl⟩, hp⟩
    rw [mem_tile] at hp
    obtain ⟨e1, e2⟩ := uniq p i' j' i j k' k hp hk
    rw [e1, e2]

theorem three : ThreeSquares 3 4 6 shp := by
  refine ⟨(16, 1), (12, 0), (0, 0), ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, rfl⟩ <;>
  · refine Set.disjoint_left.2 (fun p h1 h2 => ?_)
    simp only [squareCells, Set.mem_setOf_eq, Nat.cast_ofNat] at h1 h2
    omega

theorem notCond : ¬ SideLengthCondition 3 4 6 := by
  rintro (h | ⟨l, m, hmem, h⟩)
  · omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    push_cast at h
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> omega

end OMA.W245b

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201043.main) := by
  intro h
  exact OMA.W245b.notCond (h 3 4 6 (by norm_num) (by norm_num) (by norm_num)
    ⟨OMA.W245b.shp, OMA.W245b.three, OMA.W245b.tiles_ok⟩)
