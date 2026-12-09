import SealedSplitWitness
open Set OMA.S_oeis_a290653 Classical
namespace TriLower

theorem split_row_projection {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane}
    {T : Fin n → Set Plane} {s : Fin n → ℕ} (shape : ∀ v,IsEquilateralTriangle (s v : ℝ) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b)) (dis : ∀ u v,u≠v → Disjoint (interior (T u)) (interior (T v)))
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))},DownTriangle b (T d.val))
    (g : Fin 4 ≃ {d : Fin n // ¬Nonempty (UpTriangle b (T d))})
    {e : Fin n} (E : UpTriangle b (T e)) (z : Fin 4 → Fin n) (U : ∀ r,UpTriangle b (T (z r)))
    {k hi : Fin 3} (hk : hi≠k) (eh : 0<E.a hi) (caps : ∀ r,(D (g r)).a k=(U r).a k)
    (alone : ∀ r d,(D d).a k=(U r).a k → d=g r)
    (only : ∀ r v (V : UpTriangle b (T v)),V.a k=(U r).a k → v=z r ∨ v=e)
    (refl : ∀ r l,l≠k → E.a k≠(U r).a k → (D (g r)).a l=(U r).a l+(U r).g)
    {h : ℝ} (r0 : Fin 4) (base : (U r0).a k=h) (least : ∀ r,r≠r0 → h<(U r).a k)
    (distinct : z r0≠e)
    (d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}) (dh : (D d).a hi=h)
    (dk : (D d).a k=(D d).g) (mu : E.a k=(D d).g) (reach : E.a hi+E.g=h) (le : (D d).g≤h) :
    E.a hi=(U r0).g ∧ (E.a hi=h ∨ ∃ r,r≠r0 ∧ E.a hi=(U r).a hi+(U r).g) := by
  obtain ⟨r,hr⟩ := g.surjective d
  have eq : r=r0 := by
    by_contra neq
    have c := caps r
    rw [hr,dk] at c
    linarith [least r neq]
  subst r
  have de : (D d).g=h := by have c := caps r0; rw [hr,dk,base] at c; exact c
  have width := two_up_one_down b shape cov dis D (by linarith [(D d).pos] : 0<h)
    distinct (U r0) E base (mu.trans de)
    (fun v V hv => only r0 v V (hv.trans base.symm)) d (dk.trans de)
    (fun v hv => (alone r0 v (hv.trans base.symm)).trans hr)
  refine ⟨by linarith,?_⟩
  obtain ⟨x,hx⟩ := up_opposite_exists b T s shape cov dis E eh
  have edge := upperContact_unique ((D x).capContact hi) hx
  obtain ⟨r,rfl⟩ := g.surjective x
  by_cases e0 : r=r0
  · subst r; exact Or.inl (edge.symm.trans (hr ▸ dh))
  · apply Or.inr
    refine ⟨r,e0,edge.symm.trans (refl r hi hk ?_)⟩
    linarith [least r e0]
end TriLower
