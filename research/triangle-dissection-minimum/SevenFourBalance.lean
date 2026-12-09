import SealedTwoInteriorConfig
import ProfileTile

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem seven_four_level_balance {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3→ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (side : Fin n→ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (corn : ∀ z, 0<t z ∧ T (f z)=homothety (b z) (t z) '' convexHull ℝ (range b))
    {i j k : Fin 3} (G : SealedTwoInteriorConfig b t f T i j k)
    (W : ∀ d : {v : Fin n // ¬Nonempty (UpTriangle b (T v))}, DownTriangle b (T d.val))
    (A B C H : {v : Fin n // ¬Nonempty (UpTriangle b (T v))})
    (ab : A≠B) (ac : A≠C) (ah : A≠H) (bc : B≠C) (bh : B≠H) (ch : C≠H)
    (all : ∀ d, d=A ∨ d=B ∨ d=C ∨ d=H) (l : Fin 3) (h : ℝ) (hp : 0<h) :
    let w (lev width : ℝ) := if lev=h then width else 0
    w (1-t l) (t l)+w (G.P.a l) G.P.g+w (G.Q.a l) G.Q.g+w (G.U.a l) G.U.g+w (G.R.a l) G.R.g =
      w ((W A).a l) (W A).g+w ((W B).a l) (W B).g+w ((W C).a l) (W C).g+w ((W H).a l) (W H).g := by
  classical
  let z (lev width : ℝ) := if lev=h then width else 0
  let tile (v : Fin n) : OrientedTile b (T v) :=
    if uv : Nonempty (UpTriangle b (T v)) then Sum.inl uv.some else Sum.inr (W ⟨v,uv⟩)
  let c (v : Fin n) := z ((tile v).level l) (tile v).signedWidth
  have total : ∑ v,c v=0 := by
    simpa [c,z,OrientedTile.signedWidth,hp.ne'] using signed_edge_balance b shape cov dis tile l h
  have up {v} (U : UpTriangle b (T v)) : c v=z (U.a l) U.g := by
    have yes : Nonempty (UpTriangle b (T v)) := ⟨U⟩
    let V := yes.some
    have va : V.a=U.a := funext (V.lower_unique U)
    have vw : V.g=U.g := by linarith [V.sum_lower,va ▸ U.sum_lower]
    change z ((tile v).level l) (tile v).signedWidth=_
    rw [show tile v = Sum.inl V by simp [tile,yes,V]]
    change z (V.a l) V.g=_
    rw [va,vw]
  have dn (d : {v : Fin n // ¬Nonempty (UpTriangle b (T v))}) : c d.val= -z ((W d).a l) (W d).g := by
    change z ((tile d.val).level l) (tile d.val).signedWidth=_
    rw [show tile d.val = Sum.inr (W d) by simp [tile,d.property]]
    change z ((W d).a l) (-(W d).g)=_
    by_cases H : (W d).a l=h <;> simp [z,H]
  have corner (a : Fin 3) : c (f a)=if a=l then z (1-t l) (t l) else 0 := by
    let X := (UpTriangle.corner b a (t a) (corn a).1).castSet (corn a).2.symm
    have ax : X.a l=(1-t a)*(if l=a then 1 else 0) := UpTriangle.castSet_a ..
    have wx : X.g=t a := UpTriangle.castSet_g ..
    rw [up X,ax,wx]
    by_cases e : a=l
    · simp [e]
    · simp [z,e,Ne.symm e,hp.ne]
  let F := insert G.p (insert G.q (insert G.e (insert G.r (Finset.univ.image f))))
  let N : Finset (Fin n) := {A.val,B.val,C.val,H.val}
  have uf (v) (uv : Nonempty (UpTriangle b (T v))) : v∈F := by
    rcases G.exhaust v uv with ⟨a,rfl⟩|rfl|rfl|rfl|rfl <;> simp [F]
  have fu (v) (hv : v∈F) : Nonempty (UpTriangle b (T v)) := by
    have hh : v=G.p ∨ v=G.q ∨ v=G.e ∨ v=G.r ∨ v∈range f := by simpa [F] using hv
    rcases hh with rfl|rfl|rfl|rfl|⟨a,rfl⟩
    · exact ⟨G.P⟩
    · exact ⟨G.Q⟩
    · exact ⟨G.U⟩
    · exact ⟨G.R⟩
    · rw [(corn a).2]; exact ⟨UpTriangle.corner b a _ (corn a).1⟩
  have sep : Disjoint F N := by
    apply Finset.disjoint_left.mpr
    intro v vf vn
    have hu := fu v vf
    have hh : v=A.val ∨ v=B.val ∨ v=C.val ∨ v=H.val := by simpa [N] using vn
    rcases hh with rfl|rfl|rfl|rfl <;> first | exact A.property hu | exact B.property hu | exact C.property hu | exact H.property hu
  have full : F∪N=Finset.univ := by
    ext v
    simp only [Finset.mem_univ,iff_true,Finset.mem_union]
    by_cases uv : Nonempty (UpTriangle b (T v))
    · exact Or.inl (uf v uv)
    · right
      have hh := all ⟨v,uv⟩
      simpa [N,Subtype.ext_iff] using hh
  rw [←full,Finset.sum_union sep] at total
  have sF : ∑ a∈F,c a=c G.p+(c G.q+(c G.e+(c G.r+z (1-t l) (t l)))) := by
    dsimp only [F]
    rw [Finset.sum_insert (by simpa [G.pq,G.pe,G.pr] using G.pout),Finset.sum_insert (by simpa [G.qe,G.qr] using G.qout),
      Finset.sum_insert (by simpa [G.er] using G.eout),Finset.sum_insert (by simpa using G.rout),
      Finset.sum_image (fun a _ b _ eq => f.injective eq)]
    simp [corner]
  have sN : ∑ a∈N,c a=c A.val+(c B.val+(c C.val+c H.val)) := by
    have vne {a e : {v : Fin n // ¬Nonempty (UpTriangle b (T v))}} (ne : a≠e) : a.val≠e.val := fun eq => ne (Subtype.ext eq)
    simp [N,vne ab,vne ac,vne ah,vne bc,vne bh,vne ch]
  rw [sF,sN,up G.P,up G.Q,up G.U,up G.R,dn A,dn B,dn C,dn H] at total
  change z _ _+z _ _+z _ _+z _ _+z _ _=z _ _+z _ _+z _ _+z _ _
  linarith only [total]

end TriLower
