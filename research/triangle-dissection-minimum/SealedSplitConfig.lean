import SixUpBasic

open Set OMA.S_oeis_a290653
namespace TriLower

/-- Side ik has one gap owner; the two owners on jk are ordered from j toward k. -/
structure SealedSplitConfig {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (i j k : Fin 3) where
  p : Fin n
  q : Fin n
  r : Fin n
  p_out : p∉range f
  q_out : q∉range f
  r_out : r∉range f
  pq : p≠q
  pr : p≠r
  qr : q≠r
  P : UpTriangle b (T p)
  Q : UpTriangle b (T q)
  R : UpTriangle b (T r)
  p_base : P.a k=t i
  p_side : P.a j=0
  p_width : P.g=1-t i-t k
  q_base : Q.a k=t j
  q_side : Q.a i=0
  r_base : R.a k=t j+Q.g
  r_side : R.a i=0
  r_end : R.a k+R.g=1-t k
  exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z∈range f ∨ z=p ∨ z=q ∨ z=r

end TriLower
