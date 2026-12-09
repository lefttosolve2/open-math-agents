import SealedInteriorConfig
import TenFibers
import TenStrictLevels
import NineMiddle

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

/-- Two axes with three singly supplied levels, and one axis with at most one
exceptional level, require more than four inverted triangles. -/
theorem four_inverted_six_levels {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (T : Fin n → Set Plane) (side : Fin n → ℕ) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (card : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4)
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (levels : ∀ l : Fin 3, ∃ (z : Fin 3→Fin n) (W : ∀ r, UpTriangle b (T (z r))),
      (∀ r, 0<(W r).a l ∧ (W r).a l<1) ∧ Function.Injective (fun r => (W r).a l) ∧
      ∃ bad : Fin 3, ∀ r, l≠k ∨ r≠bad →
        ∀ j (V : UpTriangle b (T j)), V.a l=(W r).a l → j=z r) : False := by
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
  have row (l : Fin 3) : (∃ d : E, M l d) ∧ (l≠k → ∃ d e : E, d≠e ∧ M l d ∧ M l e) := by
    obtain ⟨z,W,pos,inj,bad,uniq⟩ := levels l
    have hit (r : Fin 3) : ∃ d : E, (D d).a l=(W r).a l := by
      obtain ⟨d,h⟩ := up_opposite_exists b T side shape cov dis (W r) (pos r).1
      exact ⟨d,upperContact_unique ((D d).capContact l) h⟩
    obtain ⟨a,c,ac,d,e,de,hd,he,ud,ue⟩ :=
      two_single_levels card (fun (d : E) => (D d).a l) (fun r => (W r).a l) inj hit
    have one (r) (d : E) (h : (D d).a l=(W r).a l) (good : l≠k ∨ r≠bad) (un : ∀ e : E,(D e).a l=(W r).a l → e=d) : M l d := by
      refine ⟨z r,W r,h.symm,?_⟩
      apply match_upright_level b l (pos r).1 (pos r).2 shape cov dis _ _ (W r) rfl
        (h ▸ (D d).capContact l) (uniq r good)
      · intro j nu
        exact ⟨_,(D ⟨j,nu⟩).capContact l⟩
      · intro j nu ce
        let e : E := ⟨j,nu⟩
        exact congrArg Subtype.val (un e (upperContact_unique ((D e).capContact l) ce))
    constructor
    · by_cases h : a=bad
      · exact ⟨e,one c e he (Or.inr (fun H => ac (h.trans H.symm))) ue⟩
      · exact ⟨d,one a d hd (Or.inr h) ud⟩
    · intro h
      exact ⟨d,e,de,one a d hd (Or.inl h) ud,one c e he (Or.inl h) ue⟩
  obtain ⟨d,e,de,md,me⟩ := (row i).2 ik
  obtain ⟨p,q,pq,mp,mq⟩ := (row j).2 jk
  obtain ⟨u,mu⟩ := (row k).1
  have diff {l m : Fin 3} {v w : E} (ne : l≠m) (a : M l v) (c : M m w) : v≠w := by
    rintro rfl
    exact ne (axis l m v a c)
  have dp := diff ij md mp
  have dq := diff ij md mq
  have ep := diff ij me mp
  have eq := diff ij me mq
  have du := diff ik md mu
  have eu := diff ik me mu
  have pu := diff jk mp mu
  have qu := diff jk mq mu
  have c5 : ({d,e,p,q,u} : Finset E).card=5 := by
    simp [de,dp,dq,du,ep,eq,eu,pq,pu,qu]
  have H := Finset.card_le_univ ({d,e,p,q,u} : Finset E)
  have ce : Fintype.card E=4 := card
  omega

end TriLower
