import LocalTwoBalance
import MatchUpright
import LevelWidth
import ThreeLevels
import NineMiddle
open Set OMA.S_oeis_a290653
namespace TriLower

theorem cap_formula_at_single {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n → Set Plane}
    {s : Fin n → ℝ} (shape : ∀ v, IsEquilateralTriangle (s v) (T v)) (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    {k : Fin 3} {u : Fin n} (U : UpTriangle b (T u)) (pos : 0<U.a k) (small : U.a k<1)
    (d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}) (cap : (D d).a k=U.a k)
    (uniq : ∀ v (V : UpTriangle b (T v)),V.a k=U.a k → v=u)
    (alone : ∀ e, (D e).a k=U.a k → e=d) {l : Fin 3} (lk : l≠k) : (D d).a l=U.a l+U.g := by
  have matched : T u ∩ {x | b.coord k x=U.a k} = T d.val ∩ {x | b.coord k x=U.a k} := by
    apply match_upright_level b k pos small shape cov dis _ _ U rfl (cap ▸ (D d).capContact k) uniq
    · intro j nu; exact ⟨_,(D ⟨j,nu⟩).capContact k⟩
    · intro j nu ce
      let e : {d : Fin n // ¬Nonempty (UpTriangle b (T d))} := ⟨j,nu⟩
      exact congrArg Subtype.val (alone e (upperContact_unique ((D e).capContact k) ce))
  exact (base_widths U (D d) lk cap.symm matched).2.symm
end TriLower
