import CornerFanRay

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges TriLower.JunctionValence
namespace TriLower.JunctionRay

private theorem board_corner {D : ℕ} {t : Tile} (h : Bounded D t) (s i : Fin 3) :
    boardLevel D i ≤ bary (corner t s) i := by
  unfold Bounded at h
  rw [corner_height]
  fin_cases s <;> fin_cases i <;> simp [boardLevel,base] <;> omega

theorem inward_of_interior {n D : ℕ} {T : Fin n → Tile} {p : Point} (f : FanRay T p)
    (hp : InteriorPoint D p) : f.inward D := by
  intro i _ _
  unfold InteriorPoint at hp
  fin_cases i <;> simp [boardLevel,bary] <;> omega

/-- The differing side lengths carry a ray strictly into the board, including
a ray starting from an outer-side subdivision. -/
theorem FanRay.arrives {n D : ℕ} {T : Fin n → Tile} {p : Point} (f : FanRay T p)
    (C : CertifiedTable D T) (inside : f.inward D) (unequal : (T f.up).d≠ -(T f.down).d) :
    ∃ q : Point, ∃ i, InteriorPoint D q ∧ (∃ l, atVertex (T l) q.1 q.2) ∧
      (∃ d : ℤ, 0<d ∧ travels p q f.r f.s d) ∧ Nonempty (Trace p q f.r (T i)) := by
  have from_short {t : Tile} {r s : Fin 3} : travels (corner t r) (corner t s) r s t.d := by
    intro i
    rw [corner_height,corner_height]
    split_ifs <;> omega
  have from_negative {t : Tile} {r s : Fin 3} : travels (corner t s) (corner t r) r s (-t.d) := by
    intro i
    rw [corner_height,corner_height]
    split_ifs <;> omega
  have inner {t : Fin n} {q : Point} {d : ℤ} (tr : Trace p q f.r (T t))
      (motion : travels p q f.r f.s d) (pos : 0<d) : InteriorPoint D q := by
    have more (i : Fin 3) : boardLevel D i < bary q i := by
      by_cases ir : i=f.r
      · exact ir ▸ lt_of_le_of_lt (board_corner (C.bounded t) tr.finish f.r) tr.beyond
      · by_cases is : i=f.s
        · have h := f.up_corner ▸ board_corner (C.bounded f.up) f.r i
          have v := motion i
          simp only [if_pos is,if_neg ir,sub_zero] at v
          omega
        · have v := motion i
          simp only [if_neg is,if_neg ir,sub_zero,add_zero] at v
          exact v ▸ inside i ir is
    have a := more 0
    have b := more 1
    have c := more 2
    simp [boardLevel,bary] at a b c
    unfold InteriorPoint
    omega
  rcases mismatch_trace _ _ _ _ _ f.diff f.positive f.negative unequal f.up_corner f.down_corner with
    ⟨_,⟨tr⟩⟩ | ⟨_,⟨tr⟩⟩
  · have motion := f.up_corner ▸ (from_short (t:=T f.up) (r:=f.r) (s:=f.s))
    exact ⟨_,f.down,inner tr motion f.positive,⟨f.up,(at_corner_iff _ _).mpr ⟨f.s,rfl⟩⟩,
      ⟨_,f.positive,motion⟩,⟨tr⟩⟩
  · have motion := f.down_corner ▸ (from_negative (t:=T f.down) (r:=f.r) (s:=f.s))
    exact ⟨_,f.up,inner tr motion (neg_pos.mpr f.negative),⟨f.down,(at_corner_iff _ _).mpr ⟨f.r,rfl⟩⟩,
      ⟨_,neg_pos.mpr f.negative,motion⟩,⟨tr⟩⟩

theorem increasing_label {p q : Point} {r s : Fin 3} {d : ℤ}
    (ne : r≠s) (pos : 0<d) (motion : travels p q r s d) (i : Fin 3) :
    bary p i < bary q i ↔ i=s := by
  rw [motion i]
  split_ifs <;> simp_all [le_of_lt pos]

end TriLower.JunctionRay
#print axioms TriLower.JunctionRay.FanRay.arrives
