import MedialPartition
import SignedLatticeWidth
import TriangleDissectionSpectrum

/-! Tile counts in the three congruent chambers surrounding a medial tile. -/

open Fig8 Finset

namespace TriLower.LatticeTable.Medial

variable {d n : ℕ} {T : Fin n → Tile} {m : Fin n}

private theorem row_mem {k : Fin 3} {i : Fin n} :
    i ∈ cornerRows d T m k ↔ i ≠ m ∧ CornerFits d k (T i) := by
  simp [cornerRows]

private theorem rows_disjoint (C : CertifiedTable (2*d) T) {k l : Fin 3} (h : k ≠ l) :
    Disjoint (cornerRows d T m k) (cornerRows d T m l) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact h (corners_disjoint (C.nonzero i) (row_mem.mp hi).2 (row_mem.mp hj).2)

/-- Removing the medial tile leaves the three corner tables, with each row counted once. -/
theorem order_eq_corner_sum (C : CertifiedTable (2*d) T) (hm : T m = central d) :
    n = 1 + (cornerRows d T m 0).card + (cornerRows d T m 1).card +
      (cornerRows d T m 2).card := by
  let G := cornerRows d T m
  have cov : (univ.erase m) = (G 0 ∪ G 1) ∪ G 2 := by
    ext i
    simp only [mem_erase,mem_univ,and_true,mem_union,G,row_mem]
    constructor
    · intro hi
      obtain ⟨k,hk,_⟩ := unique_corner C hm hi
      fin_cases k
      · exact Or.inl (Or.inl ⟨hi,hk⟩)
      · exact Or.inl (Or.inr ⟨hi,hk⟩)
      · exact Or.inr ⟨hi,hk⟩
    · tauto
  have h01 : Disjoint (G 0) (G 1) := rows_disjoint C (by decide)
  have h02 : Disjoint (G 0) (G 2) := rows_disjoint C (by decide)
  have h12 : Disjoint (G 1) (G 2) := rows_disjoint C (by decide)
  have h := Finset.card_erase_add_one (mem_univ m)
  rw [cov,card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02,h12⟩),
    card_union_of_disjoint h01,card_univ,Fintype.card_fin] at h
  dsimp [G] at h
  omega

private theorem corner_order (C : CertifiedTable (2*d) T) (hm : T m = central d) (k : Fin 3) :
    (cornerRows d T m k).card = 1 ∨ 15 ≤ (cornerRows d T m k).card := by
  obtain ⟨_, h⟩ := corner_certificate C hm k
  have ne := C.nonzero m
  rw [hm] at ne
  change -(d : ℤ) ≠ 0 at ne
  apply (all_perfect_dissection_orders _).mp
  exact hasPerfectDissection (by omega : 0 < d) _ h.nonzero h.unique h.bounded h.separated h.cover

private theorem one_has_width (C : CertifiedTable (2*d) T) (hm : T m = central d) {k : Fin 3}
    (one : (cornerRows d T m k).card = 1) : ∃ i ∈ cornerRows d T m k, (T i).d = d := by
  obtain ⟨E,h⟩ := corner_certificate C hm k
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp one
  have eq (j : Fin (cornerRows d T m k).card) : (E j).1 = i := by
    have mem := (E j).2
    simpa [hi] using mem
  have widths := h.signed_sum
  simp only [localTile,eq,Finset.sum_const,card_univ,Fintype.card_fin,one,one_nsmul] at widths
  exact ⟨i,by simp [hi],widths⟩

private theorem shared_width_same_corner (C : CertifiedTable (2*d) T) {k l : Fin 3} {w : ℤ}
    (hk : ∃ i ∈ cornerRows d T m k, (T i).d = w)
    (hl : ∃ i ∈ cornerRows d T m l, (T i).d = w) : k = l := by
  obtain ⟨i,hi,wi⟩ := hk
  obtain ⟨j,hj,wj⟩ := hl
  have ij : i=j := by by_contra h; exact C.unique _ _ h (wi.trans wj.symm)
  subst j
  exact corners_disjoint (C.nonzero i) (row_mem.mp hi).2 (row_mem.mp hj).2

private theorem singleton_apart (C : CertifiedTable (2*d) T) (hm : T m = central d)
    (k l : Fin 3) (ne : k ≠ l) :
    ¬ ((cornerRows d T m k).card = 1 ∧ (cornerRows d T m l).card = 1) :=
  fun h => ne (shared_width_same_corner C (one_has_width C hm h.1) (one_has_width C hm h.2))

/-- At most one corner can be a single upright tile. The other two contain at least fifteen rows. -/
theorem medial_order_ge_thirty_two (C : CertifiedTable (2*d) T) (hm : T m = central d) :
    32 ≤ n := by
  have count := order_eq_corner_sum C hm
  have a := corner_order C hm 0
  have b := corner_order C hm 1
  have c := corner_order C hm 2
  have := singleton_apart C hm 0 1 (by decide)
  have := singleton_apart C hm 1 2 (by decide)
  have := singleton_apart C hm 0 2 (by decide)
  omega

/-- Equality at order 32 requires one uncut corner and two disjoint order-fifteen tables. -/
theorem corners_at_thirty_two (C : CertifiedTable (2*d) T) (hm : T m = central d) (hn : n=32) :
    ∃ k : Fin 3, (cornerRows d T m k).card=1 ∧ ∀ l ≠ k, (cornerRows d T m l).card=15 := by
  have count := order_eq_corner_sum C hm
  have a := corner_order C hm 0
  have b := corner_order C hm 1
  have c := corner_order C hm 2
  have := singleton_apart C hm 0 1 (by decide)
  have := singleton_apart C hm 1 2 (by decide)
  have := singleton_apart C hm 0 2 (by decide)
  have cases (l : Fin 3) : l=0 ∨ l=1 ∨ l=2 := by fin_cases l <;> decide
  by_cases x : (cornerRows d T m 0).card=1
  · exact ⟨0,x, fun l h => by rcases cases l with rfl | rfl | rfl <;> first | contradiction | omega⟩
  by_cases y : (cornerRows d T m 1).card=1
  · exact ⟨1,y, fun l h => by rcases cases l with rfl | rfl | rfl <;> first | contradiction | omega⟩
  exact ⟨2,by omega, fun l h => by rcases cases l with rfl | rfl | rfl <;> first | contradiction | omega⟩

/-- If all three corners are divided, each contains at least fifteen tiles. -/
theorem medial_order_ge_forty_six (C : CertifiedTable (2*d) T) (hm : T m = central d)
    (split : ∀ k, (cornerRows d T m k).card ≠ 1) : 46 ≤ n := by
  have h (k) := (corner_order C hm k).resolve_left (split k)
  have total := order_eq_corner_sum C hm
  have := h 0
  have := h 1
  have := h 2
  omega

/-- If every fifteen-tile board at the corner scale has a common signed width, then two
corners cannot both have fifteen rows. This isolates the use of the order-fifteen catalogue. -/
theorem medial_order_ge_thirty_three_of_common_width (C : CertifiedTable (2*d) T)
    (hm : T m = central d) (w : ℤ)
    (common : ∀ U : Fin 15 → Tile, CertifiedTable d U → ∃ i, (U i).d = w) : 33 ≤ n := by
  have fifteen {v : ℕ} (U : Fin v → Tile) (cc : CertifiedTable d U) (hv : v = 15) :
      ∃ i, (U i).d = w := by subst v; exact common U cc
  have mem {k : Fin 3} (h : (cornerRows d T m k).card = 15) :
      ∃ i ∈ cornerRows d T m k, (T i).d = w := by
    obtain ⟨E,cc⟩ := corner_certificate C hm k
    obtain ⟨j,hj⟩ := fifteen _ cc h
    exact ⟨(E j).1,(E j).2,hj⟩
  have apart (k l : Fin 3) (hk : k ≠ l) :
      ¬ ((cornerRows d T m k).card = 15 ∧ (cornerRows d T m l).card = 15) :=
    fun h => hk (shared_width_same_corner C (mem h.1) (mem h.2))
  by_contra! small
  have low := medial_order_ge_thirty_two C hm
  obtain ⟨k,_,h⟩ := corners_at_thirty_two C hm (by omega)
  fin_cases k
  · exact apart 1 2 (by decide) ⟨h 1 (by decide),h 2 (by decide)⟩
  · exact apart 0 2 (by decide) ⟨h 0 (by decide),h 2 (by decide)⟩
  · exact apart 0 1 (by decide) ⟨h 0 (by decide),h 1 (by decide)⟩

end TriLower.LatticeTable.Medial
