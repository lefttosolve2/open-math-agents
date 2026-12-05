import OMAStatements.S_mo_201043
import Mathlib

namespace OMA.X_mo_201043
open OMA.S_mo_201043

def Lv (i j : ℤ) : Cell := (61 * i + 19 * j, 2 * j)

def Y : Cell := (-1, 5)

def shape : Set Cell := squareCells 3 (-9, -4) ∪ squareCells 4 (-10, 2) ∪ squareCells 6 (0, 0)

def T (k : Bool) (i j : ℤ) : Set Cell :=
  (fun p => (Lv i j + if k then Y else 0) + orientCell false k k p) '' shape

def box (x0 y0 s : ℤ) (w : Cell) : Prop := x0 ≤ w.1 ∧ w.1 < x0 + s ∧ y0 ≤ w.2 ∧ w.2 < y0 + s

instance (x0 y0 s : ℤ) (w : Cell) : Decidable (box x0 y0 s w) := by
  unfold box; infer_instance

def inW (k : Bool) (w : Cell) : Prop :=
  if k then box (-6) 0 6 w ∨ box 6 0 4 w ∨ box 6 7 3 w
  else box 0 0 6 w ∨ box (-10) 2 4 w ∨ box (-9) (-4) 3 w

instance (k : Bool) (w : Cell) : Decidable (inW k w) := by
  unfold inW; split <;> infer_instance

theorem mem_T (k : Bool) (i j : ℤ) (p : Cell) : p ∈ T k i j ↔ inW k (p - Lv i j) := by
  obtain ⟨x, y⟩ := p
  cases k
  · simp only [T, shape, Set.mem_image, Set.mem_union]
    constructor
    · rintro ⟨⟨a, b⟩, h, h1⟩
      simp [squareCells, orientCell, Lv, inW, box, Prod.ext_iff] at h h1 ⊢
      omega
    · intro h
      refine ⟨(x - (61 * i + 19 * j), y - 2 * j), ?_, ?_⟩
      · simp [squareCells, Lv, inW, box] at h ⊢
        omega
      · simp [orientCell, Lv]
  · simp only [T, shape, Set.mem_image, Set.mem_union]
    constructor
    · rintro ⟨⟨a, b⟩, h, h1⟩
      simp [squareCells, orientCell, Lv, Y, inW, box, Prod.ext_iff] at h h1 ⊢
      omega
    · intro h
      refine ⟨(61 * i + 19 * j - 1 - x, 2 * j + 5 - y), ?_, ?_⟩
      · simp [squareCells, Lv, inW, box] at h ⊢
        omega
      · simp [orientCell, Lv, Y, Prod.ext_iff]
        omega

def tab : List (Bool × ℤ × ℤ) := [(false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (true, 0, 0), (true, 0, 0), (true, 0, 0), (true, 0, 0), (true, 0, 0), (true, 0, 0), (true, 0, 0), (true, 0, 0), (false, 0, 1), (true, 1, -3), (false, 0, 1), (true, 1, -3), (false, 0, 1), (true, 1, -3), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (true, 1, -2), (true, 1, -2), (true, 1, -2), (true, 1, -2), (true, 1, -2), (true, 1, -2), (true, 1, -2), (true, 1, -2), (true, 1, -2), (true, 1, -2), (true, 1, -2), (true, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 1, -2), (false, 0, 2), (false, 0, 2), (false, 0, 2), (false, 0, 2), (false, 0, 2), (false, 0, 2), (false, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (false, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 1, -1), (true, 2, -4), (true, 2, -4), (true, 2, -4), (true, 2, -4), (true, 2, -4), (true, 2, -4), (true, 1, 0), (true, 1, 0), (true, 1, 0), (true, 1, 0), (true, 1, 0), (true, 1, 0), (true, 1, 0), (true, 1, 0), (true, 1, 0), (true, 1, 0), (true, 1, 0), (true, 1, 0)]

theorem tab_ok : ∀ r : Fin 61, ∀ s : Fin 2,
    inW (tab.getD (2 * r.val + s.val) (false, 0, 0)).1
      (((r.val : ℤ), (s.val : ℤ)) - Lv (tab.getD (2 * r.val + s.val) (false, 0, 0)).2.1
        (tab.getD (2 * r.val + s.val) (false, 0, 0)).2.2) := by
  decide

theorem exists_T (p : Cell) : ∃ k i j, inW k (p - Lv i j) := by
  obtain ⟨x, y⟩ := p
  have h := tab_ok ⟨((x - 19 * (y / 2)) % 61).toNat, by omega⟩ ⟨(y % 2).toNat, by omega⟩
  dsimp only at h
  generalize tab.getD (2 * ((x - 19 * (y / 2)) % 61).toNat + (y % 2).toNat) (false, 0, 0) = e at h
  obtain ⟨k, a, b⟩ := e
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h
  refine ⟨k, (x - 19 * (y / 2)) / 61 + a, y / 2 + b, ?_⟩
  have hv : ((x, y) : Cell) - Lv ((x - 19 * (y / 2)) / 61 + a) (y / 2 + b)
      = ((x - 19 * (y / 2)) % 61, y % 2) - Lv a b := by
    simp only [Lv, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
    constructor <;> omega
  rw [hv]
  exact h

theorem uniq_T {k k' : Bool} {i j i' j' : ℤ} {p : Cell}
    (h : inW k (p - Lv i j)) (h' : inW k' (p - Lv i' j')) : k = k' ∧ i = i' ∧ j = j' := by
  obtain ⟨x, y⟩ := p
  obtain ⟨d, rfl⟩ : ∃ d, j' = j + d := ⟨j' - j, by ring⟩
  cases k <;> cases k' <;>
    simp only [inW, box, Lv, Prod.fst_sub, Prod.snd_sub, Bool.false_eq_true, if_false,
      if_true] at h h' <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] <;>
    (have hd : -7 ≤ d ∧ d ≤ 7 := by omega
     obtain ⟨hd1, hd2⟩ := hd
     interval_cases d <;> omega)

end OMA.X_mo_201043

open OMA.S_mo_201043 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201043.main) := by
  intro h
  have key := h 3 4 6 (by norm_num) (by norm_num) (by norm_num) ⟨OMA.X_mo_201043.shape, ?_, ?_⟩
  · rcases key with h1 | ⟨l, m, hm, he⟩
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;> norm_num at he
  · refine ⟨(-9, -4), (-10, 2), (0, 0), ?_, ?_, ?_, rfl⟩ <;>
      (rw [Set.disjoint_left]
       rintro ⟨x, y⟩ h1 h2
       simp only [squareCells, Set.mem_ofPred_eq] at h1 h2
       push_cast at h1 h2
       omega)
  · refine ⟨{t | ∃ k i j, t = OMA.X_mo_201043.T k i j}, ?_, ?_⟩
    · rintro t ⟨k, i, j, rfl⟩
      exact ⟨_, false, k, k, rfl⟩
    · intro p
      obtain ⟨k, i, j, hk⟩ := OMA.X_mo_201043.exists_T p
      refine ⟨OMA.X_mo_201043.T k i j, ⟨⟨k, i, j, rfl⟩, (OMA.X_mo_201043.mem_T k i j p).2 hk⟩, ?_⟩
      rintro t ⟨⟨k', i', j', rfl⟩, hp⟩
      obtain ⟨rfl, rfl, rfl⟩ := OMA.X_mo_201043.uniq_T ((OMA.X_mo_201043.mem_T k' i' j' p).1 hp) hk
      rfl
