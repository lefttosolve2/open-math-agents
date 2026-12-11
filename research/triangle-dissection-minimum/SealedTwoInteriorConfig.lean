import TenStrictConfig
import StrictThreeDown
import EdgeBalance
import ProfileTile
import LevelWidth

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

structure SealedTwoInteriorConfig {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (i j k : Fin 3) where
  p : Fin n
  q : Fin n
  e : Fin n
  r : Fin n
  P : UpTriangle b (T p)
  Q : UpTriangle b (T q)
  U : UpTriangle b (T e)
  R : UpTriangle b (T r)
  pout : p ∉ range f
  qout : q ∉ range f
  eout : e ∉ range f
  rout : r ∉ range f
  pq : p ≠ q
  pe : p ≠ e
  qe : q ≠ e
  pr : p ≠ r
  qr : q ≠ r
  er : e ≠ r
  Pcoords : P.a i=t k ∧ P.a j=0 ∧ P.a k=t i ∧ P.g=1-t i-t k
  Qcoords : Q.a i=0 ∧ Q.a j=t k ∧ Q.a k=t j ∧ Q.g=1-t j-t k
  inward : ∀ l, 0 < U.a l
  rinward : ∀ l, 0 < R.a l
  witness : ∃ (d : Fin n) (D : DownTriangle b (T d)), D.a i=t j ∧ D.a j=t i ∧ D.a k=D.g ∧ U.a k=D.g ∧ U.a i+U.g=t j ∧ U.a j=t i-D.g
  exhaust : ∀ v, Nonempty (UpTriangle b (T v)) → v∈range f ∨ v=p ∨ v=q ∨ v=e ∨ v=r

end TriLower
