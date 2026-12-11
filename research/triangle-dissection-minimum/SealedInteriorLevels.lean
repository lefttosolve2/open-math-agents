import SealedInteriorConfig
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

def ThreeLevelRow {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin n → Set Plane) (l k : Fin 3) : Prop :=
  ∃ (z : Fin 3→Fin n) (W : ∀ r, UpTriangle b (T (z r))),
    (∀ r, 0<(W r).a l ∧ (W r).a l<1) ∧ Function.Injective (fun r => (W r).a l) ∧
    ∃ bad : Fin 3, ∀ r, l≠k ∨ r≠bad →
      ∀ j (V : UpTriangle b (T j)), V.a l=(W r).a l → j=z r

theorem weak_three_of_classification {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n → Set Plane} {l k : Fin 3}
    {x y z : Fin n} (X : UpTriangle b (T x)) (Y : UpTriangle b (T y)) (Z : UpTriangle b (T z))
    (xp : 0<X.a l ∧ X.a l<1) (yp : 0<Y.a l ∧ Y.a l<1) (zp : 0<Z.a l ∧ Z.a l<1)
    (xy : X.a l≠Y.a l) (xz : X.a l≠Z.a l) (yz : Y.a l≠Z.a l) (h : ℝ)
    (ex : ∀ v (V : UpTriangle b (T v)), 0<V.a l → v=x ∨ v=y ∨ v=z ∨ l=k ∧ V.a l=h) :
    ThreeLevelRow b T l k := by
  classical
  let p : Fin 3 → Fin n := ![x,y,z]
  let W : ∀ r, UpTriangle b (T (p r)) :=
    Fin.cases X (Fin.cases Y (Fin.cases Z (fun v => Fin.elim0 v)))
  have z0 : (W 0).a l=X.a l := rfl
  have z1 : (W 1).a l=Y.a l := rfl
  have z2 : (W 2).a l=Z.a l := rfl
  have pos (r : Fin 3) : 0<(W r).a l ∧ (W r).a l<1 := by
    fin_cases r <;> first | exact xp | exact yp | exact zp
  have inj : Function.Injective (fun r => (W r).a l) := by
    intro u v eq
    fin_cases u <;> fin_cases v <;> first | rfl |
      (simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,z0,z1,z2] at eq; solve_by_elim [Ne.symm])
  obtain ⟨bad,hbad⟩ : ∃ bad : Fin 3, ∀ u, (W u).a l=h → u=bad := by
    by_cases e : ∃ u, (W u).a l=h
    · exact ⟨e.choose,fun u H => inj (H.trans e.choose_spec.symm)⟩
    · exact ⟨0,fun u H => (e ⟨u,H⟩).elim⟩
  refine ⟨p,W,pos,inj,bad,?_⟩
  intro r good v V eq
  rcases ex v V (eq ▸ (pos r).1) with rfl|rfl|rfl|⟨kl,H⟩
  · have rr : r=0 := inj (eq.symm.trans (V.lower_unique X l))
    exact rr ▸ rfl
  · have rr : r=1 := inj (eq.symm.trans (V.lower_unique Y l))
    exact rr ▸ rfl
  · have rr : r=2 := inj (eq.symm.trans (V.lower_unique Z l))
    exact rr ▸ rfl
  · exact (good.elim (fun q => q kl) (fun q => q (hbad _ (eq.symm.trans H)))).elim

theorem sealed_interior_levels {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n→Set Plane}
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) (ba : t j<t i) (cb : t k<t j)
    (sealed : t i+t j=1) (G : SealedInteriorConfig b t f T i j k)
    (si : G.U.a i≠t k) (sj : G.U.a j≠t k) (l : Fin 3) : ThreeLevelRow b T l k := by
  classical
  let C (r) := (UpTriangle.corner b r (t r) (corn r).1).castSet (corn r).2.2.symm
  have ca (r m) : (C r).a m=(1-t r)*(if m=r then 1 else 0) := UpTriangle.castSet_a ..
  have self (r) : (C r).a r=1-t r := by simp [ca]
  have ceil (r) : G.U.a r < 1-t r := by
    have h : G.U.v r ∈ T G.e := (Set.ext_iff.mp G.U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self r))
    have hc : G.U.v r ∈ clipped b t := res ▸ mem_iUnion.mpr ⟨⟨G.e,G.eout⟩,h⟩
    have hh := (hc r).2
    simp [G.U.coords] at hh
    linarith [G.U.pos]
  obtain ⟨pi,pj,pk,pw⟩ := G.Pcoords
  obtain ⟨qi,qj,qk,qw⟩ := G.Qcoords
  have owner (r v) (V : UpTriangle b (T v)) (pos : 0<V.a r) : v=f r ∨ v=G.p ∨ v=G.q ∨ v=G.e := by
    rcases G.exhaust v ⟨V⟩ with ⟨a,eq⟩|p|q|e
    · by_cases h : r=a
      · exact Or.inl (h ▸ eq.symm)
      · have s := V.lower_unique ((C a).castSet (congrArg T eq)) r
        rw [UpTriangle.castSet_a,ca,if_neg h,mul_zero] at s
        linarith
    · exact Or.inr (Or.inl p)
    · exact Or.inr (Or.inr (Or.inl q))
    · exact Or.inr (Or.inr (Or.inr e))
  have cases : l=i ∨ l=j ∨ l=k := by omega
  rcases cases with rfl|rfl|rfl
  · refine weak_three_of_classification (C l) G.P G.U ?_ ?_ ?_ ?_ ?_ ?_ 0 ?_
    · rw [self]; exact ⟨by linarith [(corn l).2.1],by linarith [(corn l).1]⟩
    · rw [pi]; exact ⟨(corn k).1,(corn k).2.1⟩
    · exact ⟨G.inward l,by linarith [ceil l,(corn l).1]⟩
    · rw [self,pi]; linarith
    · rw [self]; linarith [ceil l]
    · rw [pi]; exact si.symm
    · intro v V pos
      rcases owner l v V pos with H|H|H|H
      · exact Or.inl H
      · exact Or.inr (Or.inl H)
      · have hh := V.lower_unique (G.Q.castSet (congrArg T H.symm)) l
        rw [UpTriangle.castSet_a,qi] at hh; linarith
      · exact Or.inr (Or.inr (Or.inl H))
  · refine weak_three_of_classification (C l) G.Q G.U ?_ ?_ ?_ ?_ ?_ ?_ 0 ?_
    · rw [self]; exact ⟨by linarith [(corn l).2.1],by linarith [(corn l).1]⟩
    · rw [qj]; exact ⟨(corn k).1,(corn k).2.1⟩
    · exact ⟨G.inward l,by linarith [ceil l,(corn l).1]⟩
    · rw [self,qj]; linarith
    · rw [self]; linarith [ceil l]
    · rw [qj]; exact sj.symm
    · intro v V pos
      rcases owner l v V pos with H|H|H|H
      · exact Or.inl H
      · have hh := V.lower_unique (G.P.castSet (congrArg T H.symm)) l
        rw [UpTriangle.castSet_a,pj] at hh; linarith
      · exact Or.inr (Or.inl H)
      · exact Or.inr (Or.inr (Or.inl H))
  · refine weak_three_of_classification (C l) G.P G.Q ?_ ?_ ?_ ?_ ?_ ?_ (G.U.a l) ?_
    · rw [self]; exact ⟨by linarith [(corn l).2.1],by linarith [(corn l).1]⟩
    · rw [pk]; exact ⟨(corn i).1,(corn i).2.1⟩
    · rw [qk]; exact ⟨(corn j).1,(corn j).2.1⟩
    · rw [self,pk]; linarith
    · rw [self,qk]; linarith
    · rw [pk,qk]; linarith
    · intro v V pos
      rcases owner l v V pos with H|H|H|H
      · exact Or.inl H
      · exact Or.inr (Or.inl H)
      · exact Or.inr (Or.inr (Or.inl H))
      · have hh := V.lower_unique (G.U.castSet (congrArg T H.symm)) l
        rw [UpTriangle.castSet_a] at hh
        exact Or.inr (Or.inr (Or.inr ⟨rfl,hh⟩))

end TriLower
