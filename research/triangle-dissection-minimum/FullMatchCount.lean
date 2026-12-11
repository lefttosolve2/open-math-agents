import SealedInteriorLevels
import SealedInteriorCount

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

def SingleLevelRow {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin n → Set Plane) (l : Fin 3) (m : ℕ) : Prop :=
  ∃ (z : Fin m → Fin n) (W : ∀ r, UpTriangle b (T (z r))),
    (∀ r, 0<(W r).a l ∧ (W r).a l<1) ∧ Function.Injective (fun r => (W r).a l) ∧
    ∀ r j (V : UpTriangle b (T j)), V.a l=(W r).a l → j=z r

/-- Each level with one tile of either orientation on its two sides gives a full matched edge.
Counting all such edges over different directions gives distinct inverted tiles. -/
theorem single_levels_dominate {n m : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (T : Fin n → Set Plane) (side : Fin n → ℕ) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (card : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=m)
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    {k l : Fin 3} (kl : k≠l) (main : SingleLevelRow b T k m)
    (other : ∃ u d, ∃ V : UpTriangle b (T u), 0<V.a l ∧ V.a l<1 ∧ (D d).a l=V.a l ∧
      (∀ v (W : UpTriangle b (T v)), W.a l=V.a l → v=u) ∧ ∀ e, (D e).a l=V.a l → e=d) : False := by
  classical
  let E := {d : Fin n // ¬Nonempty (UpTriangle b (T d))}
  let M (k : Fin 3) (d : E) := ∃ j, ∃ U : UpTriangle b (T j), U.a k=(D d).a k ∧
    T j ∩ {x | b.coord k x=U.a k} = T d.val ∩ {x | b.coord k x=U.a k}
  have sameWidth (k) (d : E) {j} (U : UpTriangle b (T j)) (h : U.a k=(D d).a k)
      (face : T j ∩ {x | b.coord k x=U.a k} = T d.val ∩ {x | b.coord k x=U.a k}) : U.g=(D d).g := by
    obtain ⟨l,lk⟩ := exists_ne k
    obtain ⟨a,c⟩ := base_widths U (D d) lk h face
    linarith
  have axis (k l : Fin 3) (d : E) (a : M k d) (c : M l d) : k=l := by
    by_contra ne
    obtain ⟨j,U,uk,uc⟩ := a
    obtain ⟨m,V,vl,vc⟩ := c
    have e := (sameWidth k d U uk uc).trans (sameWidth l d V vl vc).symm
    have jm : j=m := by
      by_contra je
      obtain ⟨v,eq⟩ := U.translate_of_equal_width V e
      exact per j m je v eq
    subst m
    have low := (base_widths U (D d) (Ne.symm ne) uk uc).1
    have eq := U.lower_unique V l
    linarith [(D d).pos]
  have matchOne (l : Fin 3) (u : Fin n) (d : E) (V : UpTriangle b (T u)) (hp : 0<V.a l)
      (hs : V.a l<1) (dh : (D d).a l=V.a l)
      (un : ∀ v (W : UpTriangle b (T v)), W.a l=V.a l → v=u)
      (dn : ∀ e, (D e).a l=V.a l → e=d) : M l d := by
    refine ⟨u,V,dh.symm,?_⟩
    apply match_upright_level b l hp hs shape cov dis _ _ V rfl (dh ▸ (D d).capContact l) un
    · intro j nu; exact ⟨_,(D ⟨j,nu⟩).capContact l⟩
    · intro j nu hc
      exact congrArg Subtype.val (dn ⟨j,nu⟩ (upperContact_unique ((D ⟨j,nu⟩).capContact l) hc))
  obtain ⟨z,W,pos,inj,uniq⟩ := main
  have hit (r : Fin m) : ∃ d : E, (D d).a k=(W r).a k := by
    obtain ⟨d,h⟩ := up_opposite_exists b T side shape cov dis (W r) (pos r).1
    exact ⟨d,upperContact_unique ((D d).capContact k) h⟩
  choose g gh using hit
  have gi : Function.Injective g := fun p q h => inj ((gh p).symm.trans ((congrArg (fun d:E => (D d).a k) h).trans (gh q)))
  have gs : Function.Surjective g := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨gi,by rw [Fintype.card_fin]; exact card.symm⟩).2
  obtain ⟨u,d,V,hp,hs,dh,un,dn⟩ := other
  obtain ⟨r,hr⟩ := gs d
  have alone (e : E) (he : (D e).a k=(W r).a k) : e=d := by
    obtain ⟨q,rfl⟩ := gs e
    exact (congrArg g (inj ((gh q).symm.trans he))).trans hr
  exact kl (axis k l d (matchOne k _ d (W r) (pos r).1 (pos r).2 (hr ▸ gh r) (uniq r) alone)
    (matchOne l _ d V hp hs dh un dn))

theorem four_with_weak_three {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (T : Fin n → Set Plane) (side : Fin n → ℕ) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (card : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4)
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    {k l : Fin 3} (kl : k≠l) (main : SingleLevelRow b T k 4) (other : ThreeLevelRow b T l l) : False := by
  apply single_levels_dominate b T side shape cov dis per card D kl main
  obtain ⟨z,W,pos,inj,bad,uniq⟩ := other
  have hit (r : Fin 3) : ∃ d, (D d).a l=(W r).a l := by
    obtain ⟨d,h⟩ := up_opposite_exists b T side shape cov dis (W r) (pos r).1
    exact ⟨d,upperContact_unique ((D d).capContact l) h⟩
  obtain ⟨a,c,ac,d,e,de,hd,he,ud,ue⟩ := two_single_levels card (fun d => (D d).a l) (fun r => (W r).a l) inj hit
  by_cases ab : a=bad
  · exact ⟨_,e,W c,(pos c).1,(pos c).2,he,uniq c (Or.inr (fun cb => ac (ab.trans cb.symm))),ue⟩
  · exact ⟨_,d,W a,(pos a).1,(pos a).2,hd,uniq a (Or.inr ab),ud⟩

end TriLower
