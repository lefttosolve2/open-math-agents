import ProfileTile
import EightProfile
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem boundary_seven_balance {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) {s : Fin n → ℝ}
    (shape : ∀ v, IsEquilateralTriangle (s v) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (small : ∀ l,t l<1) {p q r u : Fin n}
    (P : UpTriangle b (T p)) (Q : UpTriangle b (T q)) (R : UpTriangle b (T r)) (U : UpTriangle b (T u))
    (pout : p∉range f) (qout : q∉range f) (rout : r∉range f) (uout : u∉range f)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (pu : p≠u) (qu : q≠u) (ru : r≠u)
    (exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z∈range f ∨ z=p ∨ z=q ∨ z=r ∨ z=u)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    (if P.a i=0 then P.g else 0)+(if Q.a i=0 then Q.g else 0)+(if R.a i=0 then R.g else 0)+(if U.a i=0 then U.g else 0)
      = 1-t j-t k := by
  classical
  have orient (v) := orientations_of_tiling b shape cov dis (e:=f 0) (corn 0).1.ne' (corn 0).2.2 v
  let tile (v : Fin n) : OrientedTile b (T v) :=
    if h : Nonempty (UpTriangle b (T v)) then Sum.inl h.some else Sum.inr ((orient v).resolve_left h).some
  let c (v : Fin n) := if (tile v).level i=0 then (tile v).signedWidth else 0
  have total : ∑ v,c v=1 := by simpa [c,OrientedTile.signedWidth] using signed_edge_balance b shape cov dis tile i 0
  have up {v : Fin n} (U : UpTriangle b (T v)) : c v=if U.a i=0 then U.g else 0 := by
    have h : Nonempty (UpTriangle b (T v)) := ⟨U⟩
    let V := h.some
    have ha : V.a=U.a := funext (V.lower_unique U)
    have hg : V.g=U.g := by linarith [V.sum_lower,ha ▸ U.sum_lower]
    change (if (tile v).level i=0 then (tile v).signedWidth else 0)=_
    rw [show tile v=Sum.inl V by simp [tile,h,V]]
    change (if V.a i=0 then V.g else 0)=_
    rw [ha,hg]
  have corner (l : Fin 3) : c (f l)=if i=l then 0 else t l := by
    let C := UpTriangle.corner b l _ (corn l).1
    rw [up (C.castSet (corn l).2.2.symm),UpTriangle.castSet_a,UpTriangle.castSet_g]
    change (if (1-t l)*(if i=l then 1 else 0)=0 then t l else 0)=_
    by_cases eq : i=l
    · simp [eq,sub_ne_zero.mpr (small l).ne']
    · simp [eq]
  let S := insert p (insert q (insert r (insert u (Finset.univ.image f))))
  have toS : ∑ v ∈ S,c v=∑ v,c v := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ h
    have down : ¬Nonempty (UpTriangle b (T v)) := by
      intro uv
      apply h
      rcases exhaust v uv with ⟨l,rfl⟩|rfl|rfl|rfl|rfl <;> simp [S]
    let D := ((orient v).resolve_left down).some
    have le := (OrientedTile.level_bounds (S:=T v) (Sum.inr D) (cov ▸ subset_iUnion _ v) i).2.1
    change 0≤D.a i + -D.g at le
    have nz : D.a i≠0 := by linarith [D.pos]
    change (if (tile v).level i=0 then (tile v).signedWidth else 0)=0
    rw [show tile v=Sum.inr D by simp [tile,down,D]]
    exact if_neg nz
  rw [←toS] at total
  dsimp only [S] at total
  rw [Finset.sum_insert (by simpa [pq,pr,pu] using pout),
    Finset.sum_insert (by simpa [qr,qu] using qout),Finset.sum_insert (by simpa [ru] using rout),Finset.sum_insert (by simpa using uout),
    Finset.sum_image (fun a _ b _ h => f.injective h),up P,up Q,up R,up U] at total
  simp_rw [corner] at total
  have e : ∑ l : Fin 3, (if i=l then 0 else t l) = t j+t k := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
  rw [e] at total
  linarith

end TriLower
