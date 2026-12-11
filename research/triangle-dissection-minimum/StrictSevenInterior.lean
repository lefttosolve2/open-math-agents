import StrictSevenOwners
import FourCandidates
import SealedSixOwners

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem strict_seven_interior_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (t : Fin 3→ℝ) (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (side : Fin n→ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    (inj : Function.Injective t) (G : StrictSevenOwners b t f T) (inward : ∀ l, 0<G.E.a l)
    (card : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4) : False := by
  classical
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  have ca (l m) : (C l).a m=(1-t l)*(if m=l then 1 else 0) := UpTriangle.castSet_a ..
  have ce (l) : (C l).a l=1-t l := by simp [ca]
  have row (l m q : Fin 3) (lm : l≠m) (lq : l≠q) (mq : m≠q) :
      ∃ F : FourCandidates b T l, F.E.a l=G.E.a l ∧ F.X.a l=1-t l ∧ F.Y.a l=t q ∧ F.Z.a l=t m := by
    have dim := G.dims
    have my := (dim m q l mq lm.symm lq.symm (inward _)).2.1
    have qz := (dim q m l mq.symm lq.symm lm.symm (inward _)).2.1
    have ls := (dim l m q lm lq mq (inward _)).1
    have H (v) (V : UpTriangle b (T v)) (pos : 0<V.a l) : v=f l ∨ v=G.p m ∨ v=G.p q ∨ v=G.e := by
      rcases G.exhaust v ⟨V⟩ with ⟨a,eq⟩|⟨a,eq⟩|h
      · by_cases h : l=a
        · exact Or.inl (h ▸ eq.symm)
        · have e := V.lower_unique ((C a).castSet (congrArg T eq)) l
          rw [UpTriangle.castSet_a,ca,if_neg h,mul_zero] at e
          linarith
      · have cases : a=l ∨ a=m ∨ a=q := by omega
        rcases cases with rfl|rfl|rfl
        · have e := V.lower_unique ((G.U a).castSet (congrArg T eq)) a
          rw [UpTriangle.castSet_a,ls] at e; linarith
        · exact Or.inr (Or.inl eq.symm)
        · exact Or.inr (Or.inr (Or.inl eq.symm))
      · exact Or.inr (Or.inr (Or.inr h))
    refine ⟨⟨f l,G.p m,G.p q,G.e,C l,G.U m,G.U q,G.E,?_,?_,?_,?_,?_,?_,H⟩,rfl,ce l,my,qz⟩
    · rw [ce]; exact ⟨by linarith [(corn l).2.1],by linarith [(corn l).1]⟩
    · rw [my]; exact ⟨(corn q).1,(corn q).2.1⟩
    · rw [qz]; exact ⟨(corn m).1,(corn m).2.1⟩
    · rw [ce,my]; linarith [G.strict l q lq]
    · rw [ce,qz]; linarith [G.strict l m lm]
    · rw [my,qz]; exact inj.ne mq.symm
  let D (d : {v : Fin n // ¬Nonempty (UpTriangle b (T v))}) :=
    ((orientations_of_tiling b shape cov dis (corn 0).1.ne' (corn 0).2.2 d.val).resolve_left d.property).some
  have options (l m q : Fin 3) (lm : l≠m) (lq : l≠q) (mq : m≠q) : G.E.a l=t m ∨ G.E.a l=t q := by
    by_contra! h
    obtain ⟨F,fe,fx,fy,fz⟩ := row l m q lm lq mq
    obtain ⟨V,_⟩ := row m l q lm.symm mq lq
    have eh := (clipped_up_bounds res G.eout G.E l).2
    have full := F.strong (by rw [fe]; exact ⟨inward l,by linarith [G.E.pos,(corn l).1]⟩)
      (by rw [fe,fx]; linarith [G.E.pos]) (by rw [fe,fy]; tauto) (by rw [fe,fz]; tauto)
    exact four_with_weak_three b T side shape cov dis per card D lm full V.weak
  obtain ⟨i,_,maxi⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  obtain ⟨j,k,ij,ik,jk⟩ : ∃ j k : Fin 3, i≠j ∧ i≠k ∧ j≠k := by fin_cases i <;> decide
  have ej : t k ≤ G.E.a j := by
    rcases options j i k ij.symm jk ik with h|h <;> linarith [maxi k (Finset.mem_univ _)]
  have ek : t j ≤ G.E.a k := by
    rcases options k i j ik.symm jk.symm ij with h|h <;> linarith [maxi j (Finset.mem_univ _)]
  obtain ⟨zi,zk,zj,_⟩ := G.dims i j k ij ik jk (inward i)
  have sub : T G.e ⊆ T (G.p i) := by
    intro p hp
    apply ((G.U i).mem_iff _).mpr
    intro r
    have h := (G.E.mem_iff _).mp hp r
    have cases : r=i ∨ r=j ∨ r=k := by omega
    rcases cases with rfl|rfl|rfl <;> linarith [inward r]
  obtain ⟨x,hx⟩ := equilateral_interior_nonempty (shape G.e)
  exact disjoint_left.mp (dis _ _ (fun eq => G.eother ⟨i,eq.symm⟩)) hx (interior_mono sub hx)

end TriLower
