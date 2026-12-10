import OMAStatements.S_mo_188063
import Mathlib

-- Problem: mo-188063
-- Upstream: https://mathoverflow.net/questions/188063
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_188063
open OMA.S_mo_188063
variable {C : CylCat} {T : MonadData C.toSmallCat}
variable (W : WhiskerPushouts C T)

theorem post {A B D E : C.Obj} {f : C.Hom A B} {g : C.Hom B D}
    {h : C.Hom A D} (e : C.comp f g = h) (k : C.Hom D E) :
    C.comp f (C.comp g k) = C.comp h k := by rw [← C.comp_assoc, e]

theorem pi_l (X : C.Obj) : C.comp (W.inl X) (whiskerPi W X) = C.id (T.obj X) :=
  W.desc_inl _ _ _
theorem pi_r (X : C.Obj) : C.comp (W.inr X) (whiskerPi W X) = C.comp (C.proj X) (T.eta X) :=
  W.desc_inr _ _ _
theorem map_l {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (W.inl X) (whiskerMap W f) = C.comp (T.map f) (W.inl Y) :=
  W.desc_inl _ _ _
theorem map_r {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (W.inr X) (whiskerMap W f) = C.comp (C.cylMap f) (W.inr Y) :=
  W.desc_inr _ _ _
theorem def_l (X : C.Obj) :
    C.comp (C.cylMap (W.inl X)) (whiskerDeform W X) = C.comp (C.proj (T.obj X)) (W.inl X) :=
  W.cylDesc_inl _ _ _
theorem def_r (X : C.Obj) :
    C.comp (C.cylMap (W.inr X)) (whiskerDeform W X) = C.comp (C.join X) (W.inr X) :=
  W.cylDesc_inr _ _ _
theorem mul_l (X : C.Obj) :
    C.comp (W.inl (W.obj X)) (whiskerMul W X) =
    C.comp (T.map (whiskerPi W X)) (C.comp (T.mul X) (W.inl X)) :=
  W.desc_inl _ _ _
theorem mul_r (X : C.Obj) :
    C.comp (W.inr (W.obj X)) (whiskerMul W X) = whiskerDeform W X :=
  W.desc_inr _ _ _

theorem map_id (X : C.Obj) : whiskerMap W (C.id X) = C.id (W.obj X) := by
  apply W.desc_uniq <;> simp only [map_l, map_r, T.map_id, C.cylMap_id, C.id_comp, C.comp_id]

theorem map_comp {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    whiskerMap W (C.comp f g) = C.comp (whiskerMap W f) (whiskerMap W g) := by
  apply W.desc_uniq <;>
    simp only [map_l, map_r, T.map_comp, C.cylMap_comp, C.comp_assoc,
      post (map_l W f), post (map_r W f)]

theorem eta_nat {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (whiskerEta W Y) = C.comp (whiskerEta W X) (whiskerMap W f) := by
  simp only [whiskerEta, C.comp_assoc, map_r, post (C.i0_nat f)]

theorem pi_nat {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (whiskerMap W f) (whiskerPi W Y) = C.comp (whiskerPi W X) (T.map f) := by
  apply W.desc_uniq
  · simp only [← C.comp_assoc, map_l, pi_l, C.id_comp, C.comp_assoc, C.comp_id]
  · simp only [C.comp_assoc, post (map_r W f), pi_r, post (pi_r W X),
      post (C.proj_nat f), ← T.eta_nat]

theorem pi_eta (X : C.Obj) :
    C.comp (whiskerEta W X) (whiskerPi W X) = T.eta X := by
  simp only [whiskerEta, C.comp_assoc, pi_r, post (C.i0_proj X), C.id_comp]

theorem def_i0 (X : C.Obj) :
    C.comp (C.i0 (W.obj X)) (whiskerDeform W X) = C.id (W.obj X) := by
  apply W.desc_uniq
  · simp only [C.comp_assoc, C.comp_id, post (C.i0_nat (W.inl X)), def_l,
      post (C.i0_proj (T.obj X)), C.id_comp]
  · simp only [C.comp_assoc, C.comp_id, post (C.i0_nat (W.inr X)), def_r,
      post (C.i0_join X), C.id_comp]

theorem def_i1 (X : C.Obj) :
    C.comp (C.i1 (W.obj X)) (whiskerDeform W X) = C.comp (whiskerPi W X) (W.inl X) := by
  apply W.desc_uniq
  · simp only [C.comp_assoc, post (C.i1_nat (W.inl X)), def_l,
      post (C.i1_proj (T.obj X)), C.id_comp, post (pi_l W X)]
  · simp only [C.comp_assoc, post (C.i1_nat (W.inr X)), def_r,
      post (C.i1_join X), post (pi_r W X), ← W.glue]

theorem sdr (X : C.Obj) : IsStrongDeformRetract C (whiskerPi W X) (W.inl X) :=
  ⟨pi_l W X, whiskerDeform W X, def_i0 W X, def_i1 W X, def_l W X⟩

theorem hequiv (X : C.Obj) : IsHomotopyEquiv C (whiskerPi W X) := by
  refine ⟨W.inl X, ⟨C.proj (T.obj X), ?_, C.i1_proj _⟩,
    ⟨C.comp (C.rev _) (whiskerDeform W X), ?_, ?_⟩⟩
  · rw [pi_l, C.i0_proj]
  · rw [← C.comp_assoc, C.i0_rev, def_i1]
  · rw [← C.comp_assoc, C.i1_rev, def_i0]

end OMA.Aux_mo_188063

namespace OMA.Aux_mo_188063
open OMA.S_mo_188063
variable {C : CylCat} {T : MonadData C.toSmallCat}
variable (W : WhiskerPushouts C T)

theorem def_nat {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.cylMap (whiskerMap W f)) (whiskerDeform W Y) =
    C.comp (whiskerDeform W X) (whiskerMap W f) := by
  apply W.cylDesc_uniq
  · rw [← C.comp_assoc, ← C.cylMap_comp, map_l, C.cylMap_comp]
    simp only [C.comp_assoc, def_l, post (def_l W X), map_l,
      post (C.proj_nat (T.map f))]
  · rw [← C.comp_assoc, ← C.cylMap_comp, map_r, C.cylMap_comp]
    simp only [C.comp_assoc, def_r, post (def_r W X), map_r,
      post (C.join_nat f)]

theorem def_pi (X : C.Obj) :
    C.comp (whiskerDeform W X) (whiskerPi W X) =
    C.comp (C.proj (W.obj X)) (whiskerPi W X) := by
  apply W.cylDesc_uniq
  · simp only [C.comp_assoc, post (def_l W X), pi_l, post (C.proj_nat (W.inl X)), C.comp_id]
  · simp only [post (def_r W X), pi_r, post (C.proj_nat (W.inr X)),
      post (C.join_proj X), C.comp_assoc]

theorem pi_mul (X : C.Obj) :
    C.comp (whiskerMul W X) (whiskerPi W X) =
    C.comp (whiskerMap W (whiskerPi W X)) (C.comp (whiskerPi W (T.obj X)) (T.mul X)) := by
  apply W.desc_uniq
  · simp only [C.comp_assoc, post (mul_l W X), pi_l, C.comp_id,
      post (map_l W (whiskerPi W X)), post (pi_l W (T.obj X)), C.id_comp]
  · simp only [C.comp_assoc, post (mul_r W X), def_pi,
      post (map_r W (whiskerPi W X)), post (pi_r W (T.obj X)),
      C.proj_nat, T.unit_left, C.comp_id]

theorem mul_nat {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (whiskerMap W (whiskerMap W f)) (whiskerMul W Y) =
    C.comp (whiskerMul W X) (whiskerMap W f) := by
  apply W.desc_uniq
  · simp only [C.comp_assoc, post (map_l W (whiskerMap W f)), mul_l,
      post (mul_l W X), map_l]
    rw [← C.comp_assoc (T.map (whiskerMap W f)), ← T.map_comp, pi_nat, T.map_comp,
      C.comp_assoc, post (T.mul_nat f), C.comp_assoc]
  · simp only [C.comp_assoc, post (map_r W (whiskerMap W f)), mul_r,
      post (mul_r W X), def_nat]

theorem mul_unit_l (X : C.Obj) :
    C.comp (whiskerEta W (W.obj X)) (whiskerMul W X) = C.id (W.obj X) := by
  simp only [whiskerEta, C.comp_assoc, mul_r, def_i0]

theorem mul_unit_r (X : C.Obj) :
    C.comp (whiskerMap W (whiskerEta W X)) (whiskerMul W X) = C.id (W.obj X) := by
  apply W.desc_uniq
  · simp only [C.comp_assoc, post (map_l W (whiskerEta W X)), mul_l, C.comp_id]
    rw [← C.comp_assoc, ← T.map_comp, pi_eta, ← C.comp_assoc, T.unit_right, C.id_comp]
  · simp only [C.comp_assoc, post (map_r W (whiskerEta W X)), mul_r, C.comp_id]
    rw [whiskerEta, C.cylMap_comp, C.comp_assoc, def_r, ← C.comp_assoc, C.join_i0, C.id_comp]

theorem def_assoc (X : C.Obj) :
    C.comp (C.cylMap (whiskerDeform W X)) (whiskerDeform W X) =
    C.comp (C.join (W.obj X)) (whiskerDeform W X) := by
  apply W.cyl2Desc_uniq
  · rw [← C.comp_assoc, ← C.cylMap_comp, def_l, C.cylMap_comp]
    simp only [def_l, post (C.join_nat (W.inl X)),
      post (C.join_proj (T.obj X)), C.comp_assoc]
    rw [post (C.proj_nat (C.proj (T.obj X))), C.comp_assoc]
  · rw [← C.comp_assoc, ← C.cylMap_comp, def_r, C.cylMap_comp]
    simp only [C.comp_assoc, def_r, post (C.join_nat (W.inr X)),
      post (C.join_assoc X)]

theorem def_mul (X : C.Obj) :
    C.comp (C.cylMap (whiskerMul W X)) (whiskerDeform W X) =
    C.comp (whiskerDeform W (W.obj X)) (whiskerMul W X) := by
  apply W.cylDesc_uniq
  · rw [← C.comp_assoc, ← C.cylMap_comp, mul_l, C.cylMap_comp, C.cylMap_comp]
    simp only [C.comp_assoc, def_l, post (def_l W (W.obj X)), mul_l,
      post (C.proj_nat (T.mul X)), post (C.proj_nat (T.map (whiskerPi W X)))]
  · rw [← C.comp_assoc, ← C.cylMap_comp, mul_r]
    simp only [C.comp_assoc, post (def_r W (W.obj X)), mul_r, def_assoc]

theorem mul_assoc (X : C.Obj) :
    C.comp (whiskerMap W (whiskerMul W X)) (whiskerMul W X) =
    C.comp (whiskerMul W (W.obj X)) (whiskerMul W X) := by
  apply W.desc_uniq
  · simp only [C.comp_assoc, post (map_l W (whiskerMul W X)), mul_l, post (mul_l W (W.obj X))]
    rw [← C.comp_assoc (T.map (whiskerMul W X)), ← T.map_comp, pi_mul,
      T.map_comp, T.map_comp]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (T.map (whiskerMap W (whiskerPi W X))), ← T.map_comp, pi_nat, T.map_comp]
    simp only [C.comp_assoc]
    rw [post (T.assoc X)]
    simp only [C.comp_assoc, post (T.mul_nat (whiskerPi W X))]
  · simp only [C.comp_assoc, post (map_r W (whiskerMul W X)), mul_r,
      post (mul_r W (W.obj X)), def_mul]

theorem hep (X : C.Obj) : HasHEP C (whiskerEta W X) := by
  intro Z f h hh
  have he : C.comp (C.i0 X) (C.comp (W.inr X) f) = C.comp (C.i0 X) h := by
    rw [hh, whiskerEta, C.comp_assoc]
  obtain ⟨K, K0, Kh, K1⟩ := C.relHEP (C.comp (W.inr X) f) h he
  let u := C.comp (C.proj (T.obj X)) (C.comp (W.inl X) f)
  have glue : C.comp (C.cylMap (T.eta X)) u = C.comp (C.cylMap (C.i1 X)) K := by
    rw [K1]
    dsimp [u]
    rw [post (C.proj_nat (T.eta X)), C.comp_assoc, post (W.glue X), C.comp_assoc]
  let H := W.cylDesc u K glue
  have Hl : C.comp (C.cylMap (W.inl X)) H = u := W.cylDesc_inl _ _ _
  have Hr : C.comp (C.cylMap (W.inr X)) H = K := W.cylDesc_inr _ _ _
  refine ⟨H, ?_, ?_⟩
  · apply W.desc_uniq
    · simp only [C.comp_assoc, post (C.i0_nat (W.inl X)), Hl, u,
        post (C.i0_proj (T.obj X)), C.id_comp]
    · simp only [C.comp_assoc, post (C.i0_nat (W.inr X)), Hr, K0]
  · rw [whiskerEta, C.cylMap_comp, C.comp_assoc, Hr, Kh]

end OMA.Aux_mo_188063

namespace OMA.Aux_mo_188063
open OMA.S_mo_188063
variable {C : CylCat} {S T : MonadData C.toSmallCat}
variable (WS : WhiskerPushouts C S) (WT : WhiskerPushouts C T)
variable (phi : (X : C.Obj) → C.Hom (S.obj X) (T.obj X)) (hp : IsMonadHom S T phi)

theorem lift_l (X : C.Obj) :
    C.comp (WS.inl X) (whiskerLiftHom WS WT phi hp X) = C.comp (phi X) (WT.inl X) :=
  WS.desc_inl _ _ _
theorem lift_r (X : C.Obj) :
    C.comp (WS.inr X) (whiskerLiftHom WS WT phi hp X) = WT.inr X :=
  WS.desc_inr _ _ _

theorem lift_pi (X : C.Obj) :
    C.comp (whiskerLiftHom WS WT phi hp X) (whiskerPi WT X) =
    C.comp (whiskerPi WS X) (phi X) := by
  apply WS.desc_uniq
  · simp only [C.comp_assoc, post (lift_l WS WT phi hp X), pi_l,
      post (pi_l WS X), C.id_comp, C.comp_id]
  · simp only [C.comp_assoc, post (lift_r WS WT phi hp X), pi_r,
      post (pi_r WS X), hp.unit]

theorem lift_nat {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (whiskerMap WS f) (whiskerLiftHom WS WT phi hp Y) =
    C.comp (whiskerLiftHom WS WT phi hp X) (whiskerMap WT f) := by
  apply WS.desc_uniq
  · simp only [C.comp_assoc, post (map_l WS f), lift_l, post (lift_l WS WT phi hp X),
      map_l, post (hp.nat f)]
  · simp only [C.comp_assoc, post (map_r WS f), lift_r, post (lift_r WS WT phi hp X), map_r]

theorem lift_eta (X : C.Obj) :
    C.comp (whiskerEta WS X) (whiskerLiftHom WS WT phi hp X) = whiskerEta WT X := by
  simp only [whiskerEta, C.comp_assoc, lift_r]

theorem lift_def (X : C.Obj) :
    C.comp (whiskerDeform WS X) (whiskerLiftHom WS WT phi hp X) =
    C.comp (C.cylMap (whiskerLiftHom WS WT phi hp X)) (whiskerDeform WT X) := by
  apply WS.cylDesc_uniq
  · rw [← C.comp_assoc (C.cylMap (WS.inl X)) (C.cylMap (whiskerLiftHom WS WT phi hp X)),
      ← C.cylMap_comp, lift_l, C.cylMap_comp]
    simp only [C.comp_assoc, post (def_l WS X), lift_l, def_l, post (C.proj_nat (phi X))]
  · rw [← C.comp_assoc (C.cylMap (WS.inr X)) (C.cylMap (whiskerLiftHom WS WT phi hp X)),
      ← C.cylMap_comp, lift_r]
    simp only [C.comp_assoc, post (def_r WS X), lift_r, def_r]

theorem lift_mul (X : C.Obj) :
    C.comp (whiskerMul WS X) (whiskerLiftHom WS WT phi hp X) =
    C.comp (whiskerMap WS (whiskerLiftHom WS WT phi hp X))
      (C.comp (whiskerLiftHom WS WT phi hp (WT.obj X)) (whiskerMul WT X)) := by
  apply WS.desc_uniq
  · simp only [C.comp_assoc, post (mul_l WS X), lift_l,
      post (map_l WS (whiskerLiftHom WS WT phi hp X)),
      post (lift_l WS WT phi hp (WT.obj X)), mul_l]
    rw [post (hp.mul X)]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (S.map (whiskerPi WS X)), ← S.map_comp, ← lift_pi WS WT phi hp X, S.map_comp]
    simp only [C.comp_assoc, post (hp.nat (whiskerPi WT X))]
  · simp only [C.comp_assoc, post (mul_r WS X),
      post (map_r WS (whiskerLiftHom WS WT phi hp X)),
      post (lift_r WS WT phi hp (WT.obj X)), mul_r, lift_def]

def tag (T : MonadData topCat) (X : TopSpace) : (topWhiskerSpace T X).Carrier → Option X.Carrier :=
  Quot.lift (fun s => match s with
    | Sum.inl _ => none
    | Sum.inr (x, b) => if b then none else some x)
    (by intro a b h; cases h; rfl)

theorem top_inj (T : MonadData topCat) (X : TopSpace) (x y : X.Carrier) :
    (whiskerEta (topWhiskerPushouts T) X).toFun x =
    (whiskerEta (topWhiskerPushouts T) X).toFun y → x = y := by
  intro h
  have ht : some x = some y := congrArg (tag T X) h
  exact Option.some.inj ht

theorem not_inl (T : MonadData topCat) (X : TopSpace) (x : X.Carrier)
    (y : (T.obj X).Carrier) :
    (whiskerEta (topWhiskerPushouts T) X).toFun x ≠ Quot.mk (TopWhiskerRel T X) (Sum.inl y) := by
  intro h
  have ht : some x = none := congrArg (tag T X) h
  cases ht

theorem not_true (T : MonadData topCat) (X : TopSpace) (x y : X.Carrier) :
    (whiskerEta (topWhiskerPushouts T) X).toFun x ≠ Quot.mk (TopWhiskerRel T X) (Sum.inr (y, true)) := by
  intro h
  have ht : some x = none := congrArg (tag T X) h
  cases ht

theorem top_closed (T : MonadData topCat) (X : TopSpace) :
    (topWhiskerSpace T X).IsClosed
        (fun z => ∃ x : X.Carrier, (whiskerEta (topWhiskerPushouts T) X).toFun x = z) := by
  change (T.obj X).IsClosed (fun y => ∃ x : X.Carrier, _ = Quot.mk (TopWhiskerRel T X) (Sum.inl y)) ∧
    (X.IsClosed (fun y => ∃ x : X.Carrier, _ = Quot.mk (TopWhiskerRel T X) (Sum.inr (y, false))) ∧
     X.IsClosed (fun y => ∃ x : X.Carrier, _ = Quot.mk (TopWhiskerRel T X) (Sum.inr (y, true))))
  have e1 : (fun y : (T.obj X).Carrier => ∃ x : X.Carrier,
      (whiskerEta (topWhiskerPushouts T) X).toFun x = Quot.mk (TopWhiskerRel T X) (Sum.inl y)) =
      (fun _ => False) := by
    funext y
    apply propext
    exact ⟨fun ⟨x, h⟩ => not_inl T X x y h, False.elim⟩
  have e2 : (fun y : X.Carrier => ∃ x : X.Carrier,
      (whiskerEta (topWhiskerPushouts T) X).toFun x = Quot.mk (TopWhiskerRel T X) (Sum.inr (y, false))) =
      (fun _ => True) := by
    funext y
    apply propext
    exact ⟨fun _ => trivial, fun _ => ⟨y, rfl⟩⟩
  have e3 : (fun y : X.Carrier => ∃ x : X.Carrier,
      (whiskerEta (topWhiskerPushouts T) X).toFun x = Quot.mk (TopWhiskerRel T X) (Sum.inr (y, true))) =
      (fun _ => False) := by
    funext y
    apply propext
    exact ⟨fun ⟨x, h⟩ => not_true T X x y h, False.elim⟩
  exact ⟨Eq.mpr (congrArg (T.obj X).IsClosed e1) ((T.obj X).closed_const False),
    Eq.mpr (congrArg X.IsClosed e2) (X.closed_const True),
    Eq.mpr (congrArg X.IsClosed e3) (X.closed_const False)⟩

theorem negative_hep : ¬ HasHEP topCylCat (terminalMonad.eta indiscreteBool) := by
  intro hep
  let f : ContMap punitSpace indiscreteBool := ⟨fun _ => false, fun _ => trivial⟩
  let h : ContMap (topCylObj indiscreteBool) indiscreteBool :=
    ⟨fun p => if p.2 then p.1 else false, fun hc => ⟨Iff.rfl, hc⟩⟩
  obtain ⟨H, _, HH⟩ := hep (Z := indiscreteBool) f h rfl
  have hfalse := congrFun (congrArg ContMap.toFun HH) (false, true)
  have htrue := congrFun (congrArg ContMap.toFun HH) (true, true)
  have hf : H.toFun (PUnit.unit, true) = false := hfalse
  have ht : H.toFun (PUnit.unit, true) = true := htrue
  exact Bool.noConfusion (hf.symm.trans ht)

end OMA.Aux_mo_188063

open OMA.S_mo_188063 OMA.Aux_mo_188063 in
theorem OMA.solution : type_of% @OMA.S_mo_188063.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C T W
    exact ⟨⟨map_id W, map_comp W, eta_nat W, mul_nat W, mul_unit_l W, mul_unit_r W, mul_assoc W⟩,
      ⟨pi_nat W, pi_eta W, pi_mul W⟩,
      fun X => ⟨sdr W X, hequiv W X⟩, hep W⟩
  · intro C S T WS WT phi hp
    exact ⟨⟨lift_nat WS WT phi hp, lift_eta WS WT phi hp, lift_mul WS WT phi hp⟩,
      lift_pi WS WT phi hp⟩
  · refine ⟨fun T X => ⟨top_inj T X, top_closed T X, hep (topWhiskerPushouts T) X⟩,
      ⟨Quot.mk _ (Sum.inl PUnit.unit), fun x => not_inl terminalMonad indiscreteBool x PUnit.unit⟩,
      sdr (topWhiskerPushouts terminalMonad) indiscreteBool⟩
  · exact ⟨negative_hep, fun hn => Bool.noConfusion (hn false true rfl)⟩
