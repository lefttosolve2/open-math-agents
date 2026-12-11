import SealedSplitRows
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem split_meeting_owner {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {side : Fin n → ℕ}
    (shape : ∀ v,IsEquilateralTriangle (side v : ℝ) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v,u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v,u≠v → ∀ w : Plane,T v≠(fun x=>x+w) '' T u)
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t=⋃ z : {z : Fin n // z∉range f},T z.val)
    {i j k hi lo : Fin 3} (lh : hi≠lo) (hk : hi≠k) (lk : lo≠k)
    (sat : t hi+t lo=1) (big : t lo<t hi) (gap : t hi+t k<1)
    (G : SealedSevenSplitConfig b t f T i j k)
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))},DownTriangle b (T d.val)) :
    ∃ d, (D d).a hi=t lo ∧ (D d).a k=(D d).g ∧ G.E.a k=(D d).g ∧
       G.E.a hi+G.E.g=t lo ∧ (D d).g≤t lo := by
  obtain ⟨d,v,B,V,bh,_,bk,vk,vh,_,vp⟩ := sealed_interior_witness b t f T side shape cov dis per corn res lh hk lk sat big gap
  have eq : v=G.e := by
    rcases G.exhaust v ⟨V⟩ with ⟨l,rfl⟩|rfl|rfl|rfl|e
    · let C := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
      obtain ⟨m,hm⟩ := exists_ne l
      have h := V.lower_unique C m
      have a : C.a m=(1-t l)*(if m=l then 1 else 0) := UpTriangle.castSet_a ..
      rw [a,if_neg hm,mul_zero] at h
      exact (ne_of_gt (vp m) h).elim
    · exact (ne_of_gt (vp j) ((V.lower_unique G.P j).trans G.p_side)).elim
    · exact (ne_of_gt (vp i) ((V.lower_unique G.Q i).trans G.q_side)).elim
    · exact (ne_of_gt (vp i) ((V.lower_unique G.R i).trans G.r_side)).elim
    · exact e
  subst v
  let e : {d : Fin n // ¬Nonempty (UpTriangle b (T d))} := ⟨d,B.not_upright⟩
  have upper (x) : (D e).a x=B.a x := upperContact_unique ((D e).capContact x) (B.capContact x)
  have low (x) := V.lower_unique G.E x
  have vs := V.sum_lower
  have ds := (D e).sum_upper
  simp_rw [upper] at ds
  simp_rw [low] at vs
  have widths : B.g=(D e).g := by linarith [B.sum_upper]
  have uw : V.g=G.E.g := by linarith [G.E.sum_lower]
  refine ⟨e,(upper hi).trans bh,(upper k).trans (bk.trans widths),(low k).symm.trans (vk.trans widths),?_,?_⟩
  · simpa only [low,uw] using vh
  · rw [←widths,←bh]
    exact B.width_le_cap (cov ▸ subset_iUnion T d) hi
end TriLower
