import TenFibers
import TenStrictLevels
import NineMiddle

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

/-- When each of three directions has three distinct, singly supplied upright edge levels,
four inverted tiles cannot cover all the matching sides. -/
theorem four_inverted_three_single_levels {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (T : Fin n → Set Plane) (side : Fin n → ℕ) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (card : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4)
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    (levels : ∀ k : Fin 3, ∃ (z : Fin 3→Fin n) (W : ∀ r, UpTriangle b (T (z r))),
      (∀ r, 0<(W r).a k ∧ (W r).a k<1) ∧ Function.Injective (fun r => (W r).a k) ∧
      ∀ r j (V : UpTriangle b (T j)), V.a k=(W r).a k → j=z r) : False := by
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
  have row (k : Fin 3) : ∃ d e : E, d≠e ∧ M k d ∧ M k e := by
    obtain ⟨z,W,pos,inj,uniq⟩ := levels k
    have hit (r : Fin 3) : ∃ d : E, (D d).a k=(W r).a k := by
      obtain ⟨d,h⟩ := up_opposite_exists b T side shape cov dis (W r) (pos r).1
      exact ⟨d,upperContact_unique ((D d).capContact k) h⟩
    obtain ⟨a,c,_,d,e,de,hd,he,ud,ue⟩ :=
      two_single_levels card (fun (d : E) => (D d).a k) (fun r => (W r).a k) inj hit
    have one (r) (d : E) (h : (D d).a k=(W r).a k) (un : ∀ e : E,(D e).a k=(W r).a k → e=d) : M k d := by
      refine ⟨z r,W r,h.symm,?_⟩
      apply match_upright_level b k (pos r).1 (pos r).2 shape cov dis _ _ (W r) rfl
        (h ▸ (D d).capContact k) (uniq r)
      · intro j nu
        exact ⟨_,(D ⟨j,nu⟩).capContact k⟩
      · intro j nu ce
        let e : E := ⟨j,nu⟩
        exact congrArg Subtype.val (un e (upperContact_unique ((D e).capContact k) ce))
    exact ⟨d,e,de,one a d hd ud,one c e he ue⟩
  choose d e de hd he using row
  let F (p : Fin 3 × Bool) := if p.2 then d p.1 else e p.1
  have fm (p) : M p.1 (F p) := by
    rcases p with ⟨k,s⟩
    cases s <;> simp [F,hd,he]
  have fi : Function.Injective F := by
    rintro ⟨k,a⟩ ⟨l,c⟩ h
    have kl := axis k l (F (k,a)) (fm (k,a)) (h ▸ fm (l,c))
    subst l
    cases a <;> cases c <;> first | rfl | exact (de k h).elim | exact (de k h.symm).elim
  have bound := Fintype.card_le_of_injective F fi
  have ce : Fintype.card E=4 := card
  simp [ce] at bound

end TriLower
