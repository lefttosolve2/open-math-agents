import JunctionRayFibres

open Fig8
namespace TriLower.JunctionRay

def travels (p q : Point) (r s : Fin 3) (g : ℤ) : Prop :=
  ∀ i, bary q i = bary p i + (if i=s then g else 0) - (if i=r then g else 0)

private theorem up_moves (t : Tile) (r s : Fin 3) :
    travels (corner t r) (corner t s) r s t.d := by
  intro i
  rw [corner_height,corner_height]
  split_ifs <;> omega

private theorem down_moves (t : Tile) (r s : Fin 3) :
    travels (corner t s) (corner t r) r s (-t.d) := by
  intro i
  rw [corner_height,corner_height]
  split_ifs <;> omega

private theorem moves_decrease {p q : Point} {r s : Fin 3} {g : ℤ}
    (diff : r≠s) (pos : 0<g) (h : travels p q r s g) (i : Fin 3) :
    bary q i < bary p i ↔ i=r := by
  rw [h i]
  split_ifs <;> simp_all [le_of_lt pos]

private def upTrace (t : Tile) (p q : Point) (r s : Fin 3) {g : ℤ}
    (diff : r≠s) (src : corner t r=p) (small : 0<g ∧ g<t.d)
    (h : travels p q r s g) : Trace p q r t where
  start := r
  finish := s
  different := diff
  origin := src
  beyond := by
    rw [h r,←src,corner_height,corner_height]
    simp [diff]
    omega
  within i := by
    rw [h i,←src,corner_height]
    by_cases ir : i=r <;> by_cases is : i=s <;> simp_all <;> omega
  face i := by
    rw [h i,←src,corner_height]
    by_cases ir : i=r <;> by_cases is : i=s <;> simp_all <;> omega
  decrease := moves_decrease diff small.1 h

private def downTrace (t : Tile) (p q : Point) (r s : Fin 3) {g : ℤ}
    (diff : r≠s) (src : corner t s=p) (small : 0<g ∧ g< -t.d)
    (h : travels p q r s g) : Trace p q r t where
  start := s
  finish := r
  different := diff.symm
  origin := src
  beyond := by
    rw [h r,←src,corner_height,corner_height]
    simp [diff]
    omega
  within i := by
    rw [h i,←src,corner_height]
    by_cases ir : i=r <;> by_cases is : i=s <;> simp_all <;> omega
  face i := by
    rw [h i,←src,corner_height]
    by_cases ir : i=r <;> by_cases is : i=s <;> simp_all <;> omega
  decrease := moves_decrease diff small.1 h

/-- The nearest endpoint of the two incident sides is a corner of one tile and
gives an oriented trace within the longer side of the other tile. -/
theorem mismatch_trace (u v : Tile) (p : Point) (r s : Fin 3) (diff : r≠s)
    (up : 0<u.d) (down : v.d<0) (unequal : u.d≠ -v.d)
    (origin_u : corner u r=p) (origin_v : corner v s=p) :
    (u.d < -v.d ∧ Nonempty (Trace p (corner u s) r v)) ∨
      (-v.d < u.d ∧ Nonempty (Trace p (corner v r) r u)) := by
  rcases lt_or_gt_of_ne unequal with lt | gt
  · exact Or.inl ⟨lt,⟨downTrace v p _ r s diff origin_v ⟨up,lt⟩
      (origin_u ▸ up_moves u r s)⟩⟩
  · exact Or.inr ⟨gt,⟨upTrace u p _ r s diff origin_u ⟨by omega,gt⟩
      (origin_v ▸ down_moves v r s)⟩⟩

end TriLower.JunctionRay
#print axioms TriLower.JunctionRay.mismatch_trace
