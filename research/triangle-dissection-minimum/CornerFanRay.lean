import JunctionChargeCount

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges TriLower.JunctionValence
namespace TriLower.JunctionRay

/-- An internal ray at p, between the upright and inverted corner sectors. -/
structure FanRay {n : ℕ} (T : Fin n → Tile) (p : Point) where
  r : Fin 3
  s : Fin 3
  up : Fin n
  down : Fin n
  diff : r≠s
  positive : 0<(T up).d
  negative : (T down).d<0
  up_corner : corner (T up) r=p
  down_corner : corner (T down) s=p

def boardLevel (D : ℕ) : Fin 3 → ℤ := ![-(D:ℤ),0,0]

/-- The ray does not lie on an outer edge parallel to it. -/
def FanRay.inward {n : ℕ} {T : Fin n → Tile} {p : Point} (f : FanRay T p) (D : ℕ) : Prop :=
  ∀ i, i≠f.r → i≠f.s → boardLevel D i < bary p i

def FanRay.labels {n : ℕ} {T : Fin n → Tile} {p : Point} (f : FanRay T p) : Fin 3 × Fin 3 :=
  (f.r,f.s)

end TriLower.JunctionRay
