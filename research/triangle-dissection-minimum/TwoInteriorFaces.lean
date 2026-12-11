import LocalDownWidth
import SealedTwoInteriorConfig
import GlobalSealedDown
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem sole_supplier_caps {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n→Set Plane} {side : Fin n→ℕ}
    (shape : ∀ z,IsEquilateralTriangle (side z : ℝ) (T z)) (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ x y,x≠y → Disjoint (interior (T x)) (interior (T y)))
    (ori : ∀ z, Nonempty (UpTriangle b (T z)) ∨ Nonempty (DownTriangle b (T z)))
    {x y : Fin n} (D : DownTriangle b (T x)) (U : UpTriangle b (T y))
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (only : ∀ z (V : UpTriangle b (T z)),V.a i=D.a i → z=y) (eq : U.g=D.g) :
    D.a j=U.a j+D.g ∧ D.a k=U.a k+D.g := by
  have hit := down_edge_covered shape cov dis ori D ij ik jk
  have incl (p) (hp : p∈segment ℝ (D.v j) (D.v k)) : p∈T y := by
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hit hp)
    obtain ⟨V,he⟩ := z.property
    exact only _ V he ▸ hz
  have left := incl _ (left_mem_segment ..)
  have right := incl _ (right_mem_segment ..)
  have le1 := (U.mem_iff _).mp left j
  have ge1 := U.upper_bound j _ right
  have le2 := (U.mem_iff _).mp right k
  have ge2 := U.upper_bound k _ left
  simp [D.coords,jk,jk.symm] at le1 ge1 le2 ge2
  exact ⟨by linarith,by linarith⟩

theorem two_interior_only_x_level {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3→ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n→Set Plane} {i j k : Fin 3}
    (G : SealedTwoInteriorConfig b t f T i j k)
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (ab : t i+t j=1) (ex : G.U.a i≠t j) (ec : G.U.a i≠t k) (rx : G.R.a i≠G.U.a i)
    (z : Fin n) (V : UpTriangle b (T z)) (he : V.a i=G.U.a i) : z=G.e := by
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  rcases G.exhaust z ⟨V⟩ with ⟨l,rfl⟩|rfl|rfl|rfl|rfl
  · have v := V.lower_unique (C l) i
    rw [show (C l).a i=(1-t l)*(if i=l then 1 else 0) from UpTriangle.castSet_a ..] at v
    by_cases hh : i=l
    · subst l; simp at v; exact (ex (by linarith)).elim
    · simp [hh] at v; linarith [G.inward i]
  · have v := V.lower_unique G.P i; rw [G.Pcoords.1] at v; exact (ec (by linarith)).elim
  · have v := V.lower_unique G.Q i; rw [G.Qcoords.1] at v; linarith [G.inward i]
  · rfl
  · have v := V.lower_unique G.R i; exact (rx (by linarith)).elim

end TriLower
