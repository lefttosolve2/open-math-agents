import OMAStatements.S_mo_345634

open OMA.S_mo_345634

namespace OMA.P_mo_345634

variable {K : HomotopyCatWithRel}

def lift {P X Y : K.Obj} (w : GProjWitness K P) (s : K.HomK X Y)
    (hs : K.IsGQis s) (f : K.HomK P Y) : K.HomK P X :=
  (w.postCompEquiv s hs).invFun f

theorem lift_spec {P X Y : K.Obj} (w : GProjWitness K P) (s : K.HomK X Y)
    (hs : K.IsGQis s) (f : K.HomK P Y) :
    K.compK (lift w s hs f) s = f := by
  rw [← w.postCompEquiv_toFun s hs]
  exact (w.postCompEquiv s hs).right_inv f

theorem cancel {P X Y : K.Obj} (w : GProjWitness K P) (s : K.HomK X Y)
    (hs : K.IsGQis s) {f g : K.HomK P X}
    (h : K.compK f s = K.compK g s) : f = g := by
  apply (w.postCompEquiv s hs).injective
  change (w.postCompEquiv s hs).toFun f = (w.postCompEquiv s hs).toFun g
  simpa only [w.postCompEquiv_toFun] using h

theorem inverse_of_comm {P Q X : K.Obj} (wp : GProjWitness K P) (wq : GProjWitness K Q)
    (a : K.HomK P X) (b : K.HomK Q X) (ha : K.IsGQis a) (hb : K.IsGQis b)
    (u : K.HomK P Q) (v : K.HomK Q P) (hu : K.compK u b = a)
    (hv : K.compK v a = b) :
    K.compK u v = K.idK P ∧ K.compK v u = K.idK Q := by
  constructor
  · apply cancel wp a ha
    rw [K.compK_assoc, hv, hu, K.idK_compK]
  · apply cancel wq b hb
    rw [K.compK_assoc, hu, hv, K.idK_compK]

def compare {X Y : K.Obj} (P Q : GProperRes K X) :
    Equiv (K.HomK P.obj Y) (K.HomK Q.obj Y) := by
  let u := lift P.gproj Q.aug Q.aug_gqis P.aug
  let v := lift Q.gproj P.aug P.aug_gqis Q.aug
  have h := inverse_of_comm P.gproj Q.gproj P.aug Q.aug P.aug_gqis Q.aug_gqis u v
    (lift_spec P.gproj Q.aug Q.aug_gqis P.aug)
    (lift_spec Q.gproj P.aug P.aug_gqis Q.aug)
  exact {
    toFun := K.compK v
    invFun := K.compK u
    left_inv := fun f => by rw [← K.compK_assoc, h.1, K.idK_compK]
    right_inv := fun f => by rw [← K.compK_assoc, h.2, K.idK_compK] }

theorem loc_spec (R : GResAssignment K) {X Y : K.Obj} (f : K.HomK X Y) :
    K.compK (relLocMap K R f) (R.res Y).aug = K.compK (R.res X).aug f :=
  lift_spec (R.res X).gproj (R.res Y).aug (R.res Y).aug_gqis _

end OMA.P_mo_345634

open OMA.P_mo_345634

theorem OMA.solution : type_of% @OMA.S_mo_345634.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K X Y P Q
    exact ⟨compare P Q⟩
  · intro K R
    refine ⟨?_, ?_, ?_⟩
    · intro X
      change relLocMap K R (K.idK X) = K.idK (R.res X).obj
      apply cancel (R.res X).gproj (R.res X).aug (R.res X).aug_gqis
      rw [loc_spec, K.compK_idK, K.idK_compK]
    · intro X Y Z f g
      change relLocMap K R (K.compK f g) = K.compK (relLocMap K R f) (relLocMap K R g)
      apply cancel (R.res X).gproj (R.res Z).aug (R.res Z).aug_gqis
      let u : K.HomK (R.res X).obj (R.res Y).obj := relLocMap K R f
      let v : K.HomK (R.res Y).obj (R.res Z).obj := relLocMap K R g
      have hu : K.compK u (R.res Y).aug = K.compK (R.res X).aug f := loc_spec R f
      have hv : K.compK v (R.res Z).aug = K.compK (R.res Y).aug g := loc_spec R g
      change K.compK (relLocMap K R (K.compK f g)) (R.res Z).aug =
        K.compK (K.compK u v) (R.res Z).aug
      rw [loc_spec]
      calc
        K.compK (R.res X).aug (K.compK f g) =
            K.compK (K.compK (R.res X).aug f) g := (K.compK_assoc _ _ _).symm
        _ = K.compK (K.compK u (R.res Y).aug) g := by rw [hu]
        _ = K.compK u (K.compK (R.res Y).aug g) := K.compK_assoc _ _ _
        _ = K.compK u (K.compK v (R.res Z).aug) := by rw [hv]
        _ = K.compK (K.compK u v) (R.res Z).aug := (K.compK_assoc _ _ _).symm
    · intro X Y s hs
      let a := K.compK (R.res X).aug s
      let v := lift (R.res Y).gproj a (K.gqis_comp (R.res X).aug_gqis hs) (R.res Y).aug
      exact ⟨v, inverse_of_comm (R.res X).gproj (R.res Y).gproj a (R.res Y).aug
        (K.gqis_comp (R.res X).aug_gqis hs) (R.res Y).aug_gqis (relLocMap K R s) v
        (loc_spec R s) (lift_spec (R.res Y).gproj a _ _)⟩
  · intro K R M N P n
    exact ⟨(compare P (R.res M)).trans
      (((R.res M).gproj.postCompEquiv (R.res (K.shift n N)).aug
        (R.res (K.shift n N)).aug_gqis).symm)⟩
  · intro K R G N w n
    let Q : GProperRes K G := ⟨G, w, K.idK G, K.gqis_id G⟩
    exact ⟨((R.res G).gproj.postCompEquiv (R.res (K.shift n N)).aug
      (R.res (K.shift n N)).aug_gqis).trans (compare (R.res G) Q)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change ∃ u v : {b : Bool // 0 = 0 ∨ b = false}, u ≠ v
      refine ⟨⟨true, Or.inl rfl⟩, ⟨false, Or.inl rfl⟩, ?_⟩
      intro h
      cases congrArg Subtype.val h
    · intro n u v
      change {b : Bool // 0 = 0 + (n + 1) ∨ b = false} at u v
      have hu : u.val = false := u.property.resolve_left (by omega)
      have hv : v.val = false := v.property.resolve_left (by omega)
      exact Subtype.ext (hu.trans hv.symm)
    · intro n
      change ∃ u v : {b : Bool // 0 ≤ 0 + n ∨ b = false}, u ≠ v
      refine ⟨⟨true, Or.inl (Nat.zero_le _)⟩, ⟨false, Or.inr rfl⟩, ?_⟩
      intro h
      cases congrArg Subtype.val h
    · intro n u v
      change {b : Bool // n + 1 ≤ 0 ∨ b = false} at u v
      have hu : u.val = false := u.property.resolve_left (by omega)
      have hv : v.val = false := v.property.resolve_left (by omega)
      exact Subtype.ext (hu.trans hv.symm)
    · intro n
      exact ⟨true, false, fun h => Bool.noConfusion h⟩
    · intro n
      exact ⟨true, false, fun h => Bool.noConfusion h⟩
