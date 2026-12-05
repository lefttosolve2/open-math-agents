import OMAStatements.S_mo_188717

namespace OMA.P_mo_188717

private lemma w_1 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x16 x18) x16)) = (op x18 (op (op x16 x17) (op (op (op x16 x17) (op x16 (op (op x16 x18) x16))) (op x16 x17)))) :=
  (((h0 (op x16 x17) x18 (op x16 (op (op x16 x18) x16))).symm).trans (congrArg (fun _hole => (op _hole (op (op x16 x17) (op (op (op x16 x17) (op x16 (op (op x16 x18) x16))) (op x16 x17))))) (h0 x16 x17 x18)))

private lemma w_2 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x18 x16) (op (op (op x17 x19) x18) (op (op (op (op x17 x19) x18) x16) (op (op x17 x19) x18)))) :=
  (((h0 (op (op x17 x19) x18) (op x17 (op (op x17 x18) x17)) x16).symm).trans (congrArg (fun _hole => (op (op _hole x16) (op (op (op x17 x19) x18) (op (op (op (op x17 x19) x18) x16) (op (op x17 x19) x18))))) (h0 x17 x19 x18)))

private lemma w_3 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op (op (op x18 (op (op x18 x16) x18)) x17) x16) (op (op x18 (op (op x18 x16) x18)) x16)) :=
  (((h0 (op x18 (op (op x18 x16) x18)) x17 x16).symm).trans (congrArg (fun _hole => (op (op (op (op x18 (op (op x18 x16) x18)) x17) x16) (op (op x18 (op (op x18 x16) x18)) _hole))) (h0 x18 (op (op x18 x16) x18) x16)))

private lemma w_4 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x16 x18) x16)) = (op (op (op (op (op x16 x17) x18) x19) (op x16 (op (op x16 x18) x16))) (op (op (op x16 x17) x18) (op x18 (op (op x16 x17) x18)))) :=
  (((h0 (op (op x16 x17) x18) x19 (op x16 (op (op x16 x18) x16))).symm).trans (congrArg (fun _hole => (op (op (op (op (op x16 x17) x18) x19) (op x16 (op (op x16 x18) x16))) (op (op (op x16 x17) x18) (op _hole (op (op x16 x17) x18))))) (h0 x16 x17 x18)))

private lemma w_6 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op x18 (op (op x18 x17) x18)) x16) (op x17 (op (op (op (op (op x18 x19) x17) (op x18 (op (op x18 x17) x18))) x16) (op (op (op x18 x19) x17) (op x18 (op (op x18 x17) x18)))))) :=
  ((w_2 op h0 x16 (op x18 x19) (op x18 (op (op x18 x17) x18)) x17).trans (congrArg (fun _hole => (op (op (op x18 (op (op x18 x17) x18)) x16) (op _hole (op (op (op (op (op x18 x19) x17) (op x18 (op (op x18 x17) x18))) x16) (op (op (op x18 x19) x17) (op x18 (op (op x18 x17) x18))))))) (h0 x18 x19 x17)))

private lemma w_7 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op x18 (op (op x18 x17) x18)) x16) (op x17 (op (op x17 x16) (op (op (op x18 x19) x17) (op x18 (op (op x18 x17) x18)))))) :=
  ((w_6 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op (op (op x18 (op (op x18 x17) x18)) x16) (op x17 (op (op _hole x16) (op (op (op x18 x19) x17) (op x18 (op (op x18 x17) x18))))))) (h0 x18 x19 x17)))

private lemma w_8 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op (op x18 (op (op x18 x17) x18)) x16) (op x17 (op (op x17 x16) x17))) :=
  ((w_7 op h0 x16 x17 x18 x16).trans (congrArg (fun _hole => (op (op (op x18 (op (op x18 x17) x18)) x16) (op x17 (op (op x17 x16) _hole)))) (h0 x18 x16 x17)))

private lemma w_10 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x20 : α) :
    x16 = (op (op x18 x16) (op (op x17 x18) (op (op (op (op (op (op x19 x20) x17) (op x19 (op (op x19 x17) x19))) x18) x16) (op (op (op (op x19 x20) x17) (op x19 (op (op x19 x17) x19))) x18)))) :=
  ((w_2 op h0 x16 (op (op x19 x20) x17) x18 (op x19 (op (op x19 x17) x19))).trans (congrArg (fun _hole => (op (op x18 x16) (op (op _hole x18) (op (op (op (op (op (op x19 x20) x17) (op x19 (op (op x19 x17) x19))) x18) x16) (op (op (op (op x19 x20) x17) (op x19 (op (op x19 x17) x19))) x18))))) (h0 x19 x20 x17)))

private lemma w_11 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x20 : α) :
    x16 = (op (op x18 x16) (op (op x17 x18) (op (op (op x17 x18) x16) (op (op (op (op x19 x20) x17) (op x19 (op (op x19 x17) x19))) x18)))) :=
  ((w_10 op h0 x16 x17 x18 x19 x20).trans (congrArg (fun _hole => (op (op x18 x16) (op (op x17 x18) (op (op (op _hole x18) x16) (op (op (op (op x19 x20) x17) (op x19 (op (op x19 x17) x19))) x18))))) (h0 x19 x20 x17)))

private lemma w_12 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x18 x16) (op (op x17 x18) (op (op (op x17 x18) x16) (op x17 x18)))) :=
  ((w_11 op h0 x16 x17 x18 x16 x16).trans (congrArg (fun _hole => (op (op x18 x16) (op (op x17 x18) (op (op (op x17 x18) x16) (op _hole x18))))) (h0 x16 x16 x17)))

private lemma w_14 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op (op (op x18 (op (op x18 x17) x18)) x17) x16) (op x17 (op (op x17 x16) x17))) :=
  ((w_8 op h0 x16 x17 (op x18 (op (op x18 x17) x18))).trans (congrArg (fun _hole => (op (op (op (op x18 (op (op x18 x17) x18)) _hole) x16) (op x17 (op (op x17 x16) x17)))) (h0 x18 (op (op x18 x17) x18) x17)))

private lemma w_17 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op (op (op (op x18 (op (op x18 x17) x18)) x19) x17) (op x17 (op (op (op x18 (op (op x18 x17) x18)) x19) x17))) x16) (op (op (op x18 (op (op x18 x17) x18)) x17) (op (op (op (op x18 (op (op x18 x17) x18)) x17) x16) (op (op x18 (op (op x18 x17) x18)) x17)))) :=
  ((w_8 op h0 x16 (op (op x18 (op (op x18 x17) x18)) x17) (op (op (op x18 (op (op x18 x17) x18)) x19) x17)).trans (congrArg (fun _hole => (op (op (op (op (op (op x18 (op (op x18 x17) x18)) x19) x17) (op _hole (op (op (op x18 (op (op x18 x17) x18)) x19) x17))) x16) (op (op (op x18 (op (op x18 x17) x18)) x17) (op (op (op (op x18 (op (op x18 x17) x18)) x17) x16) (op (op x18 (op (op x18 x17) x18)) x17))))) ((w_3 op h0 x17 x19 x18).symm)))

private lemma w_19 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x16 x18) x16)) = (op x18 (op (op x17 (op (op x17 x16) x17)) (op (op (op x17 (op (op x17 x16) x17)) (op x16 (op (op x16 x18) x16))) (op x17 (op (op x17 x16) x17))))) :=
  (((h0 (op x17 (op (op x17 x16) x17)) x18 (op x16 (op (op x16 x18) x16))).symm).trans (congrArg (fun _hole => (op _hole (op (op x17 (op (op x17 x16) x17)) (op (op (op x17 (op (op x17 x16) x17)) (op x16 (op (op x16 x18) x16))) (op x17 (op (op x17 x16) x17)))))) ((w_8 op h0 x18 x16 x17).symm)))

private lemma w_21 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x16 x18) x16)) = (op (op x18 (op x16 (op (op x16 x18) x16))) (op (op (op x16 x17) x18) (op x18 (op (op x16 x17) x18)))) :=
  ((w_2 op h0 (op x16 (op (op x16 x18) x16)) x16 x18 x17).trans (congrArg (fun _hole => (op (op x18 (op x16 (op (op x16 x18) x16))) (op (op (op x16 x17) x18) (op _hole (op (op x16 x17) x18))))) (h0 x16 x17 x18)))

private lemma w_24 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x16 x18) x16)) = (op (op x18 (op x16 (op (op x16 x18) x16))) (op (op (op x17 (op (op x17 x16) x17)) x18) (op x18 (op (op x17 (op (op x17 x16) x17)) x18)))) :=
  ((w_2 op h0 (op x16 (op (op x16 x18) x16)) x17 x18 (op (op x17 x16) x17)).trans (congrArg (fun _hole => (op (op x18 (op x16 (op (op x16 x18) x16))) (op (op (op x17 (op (op x17 x16) x17)) x18) (op _hole (op (op x17 (op (op x17 x16) x17)) x18))))) ((w_8 op h0 x18 x16 x17).symm)))

private lemma w_26 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18))) = (op x17 (op x18 (op (op x18 (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18)))) x18))) :=
  (((h0 x18 x17 (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18)))).symm).trans (congrArg (fun _hole => (op _hole (op x18 (op (op x18 (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18)))) x18)))) ((w_12 op h0 x17 x16 x18).symm)))

private lemma w_28 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18))) = (op (op (op (op x18 x17) x19) (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18)))) (op (op x18 x17) (op x17 (op x18 x17)))) :=
  (((h0 (op x18 x17) x19 (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18)))).symm).trans (congrArg (fun _hole => (op (op (op (op x18 x17) x19) (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18)))) (op (op x18 x17) (op _hole (op x18 x17))))) ((w_12 op h0 x17 x16 x18).symm)))

private lemma w_36 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x16 x18) x16)) = (op x18 (op x18 (op (op x18 (op x16 (op (op x16 x18) x16))) x18))) :=
  ((w_14 op h0 (op x16 (op (op x16 x18) x16)) x18 x16).trans (congrArg (fun _hole => (op _hole (op x18 (op (op x18 (op x16 (op (op x16 x18) x16))) x18)))) (h0 x16 (op (op x16 x18) x16) x18)))

private lemma w_39 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 (op (op x16 x18) x16)) x18) = (op x18 (op x18 (op (op x18 (op (op x16 (op (op x16 x18) x16)) x18)) x18))) :=
  ((w_14 op h0 (op (op x16 (op (op x16 x18) x16)) x18) x18 (op x16 (op (op x16 x18) x16))).trans (congrArg (fun _hole => (op _hole (op x18 (op (op x18 (op (op x16 (op (op x16 x18) x16)) x18)) x18)))) ((w_3 op h0 x18 (op (op (op x16 (op (op x16 x18) x16)) x18) (op x16 (op (op x16 x18) x16))) x16).symm)))

private lemma w_42 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18))) = (op (op (op (op x19 (op (op x19 (op x18 x17)) x19)) (op x18 x17)) (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18)))) (op (op x18 x17) (op x17 (op x18 x17)))) :=
  ((w_14 op h0 (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18))) (op x18 x17) x19).trans (congrArg (fun _hole => (op (op (op (op x19 (op (op x19 (op x18 x17)) x19)) (op x18 x17)) (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18)))) (op (op x18 x17) (op _hole (op x18 x17))))) ((w_12 op h0 x17 x16 x18).symm)))

private lemma w_44 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x16 x18) x16)) = (op x18 (op (op (op x17 (op (op x17 x16) x17)) x16) (op (op (op (op x17 (op (op x17 x16) x17)) x16) (op x16 (op (op x16 x18) x16))) (op (op x17 (op (op x17 x16) x17)) x16)))) :=
  (((h0 (op (op x17 (op (op x17 x16) x17)) x16) x18 (op x16 (op (op x16 x18) x16))).symm).trans (congrArg (fun _hole => (op _hole (op (op (op x17 (op (op x17 x16) x17)) x16) (op (op (op (op x17 (op (op x17 x16) x17)) x16) (op x16 (op (op x16 x18) x16))) (op (op x17 (op (op x17 x16) x17)) x16))))) ((w_14 op h0 x18 x16 x17).symm)))

private lemma w_47 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op (op (op x16 x18) (op x16 (op (op x16 (op (op x16 x18) x17)) x16))) (op x16 x18))) = (op (op x16 (op (op x16 (op (op x16 x18) x17)) x16)) (op (op (op x16 x18) x17) (op (op x16 (op (op x16 (op (op x16 x18) x17)) x16)) (op (op x16 x18) x17)))) :=
  ((w_1 op h0 (op x16 x18) x17 (op x16 (op (op x16 (op (op x16 x18) x17)) x16))).trans (congrArg (fun _hole => (op (op x16 (op (op x16 (op (op x16 x18) x17)) x16)) (op (op (op x16 x18) x17) (op _hole (op (op x16 x18) x17))))) ((w_1 op h0 x16 x18 (op (op x16 x18) x17)).symm)))

private lemma w_49 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x16 x16) x16)) = (op (op (op (op (op x16 x16) x16) x18) (op x16 (op (op x16 x16) x16))) x16) :=
  ((w_4 op h0 x16 x16 x16 x18).trans (congrArg (fun _hole => (op (op (op (op (op x16 x16) x16) x18) (op x16 (op (op x16 x16) x16))) _hole)) (h0 x16 x16 x16)))

private lemma w_51 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op x16 (op (op x16 x16) x16)) = (op (op x16 (op x16 (op (op x16 x16) x16))) x16) :=
  ((w_49 op h0 x16 (op x16 (op (op x16 x16) x16))).trans (congrArg (fun _hole => (op (op _hole (op x16 (op (op x16 x16) x16))) x16)) (h0 x16 x16 x16)))

private lemma w_52 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    x16 = (op (op x16 (op (op x16 x16) x16)) (op x16 (op (op x16 x16) x16))) :=
  (((h0 x16 (op x16 (op (op x16 x16) x16)) x16).symm).trans (congrArg (fun _hole => (op _hole (op x16 (op (op x16 x16) x16)))) ((w_51 op h0 x16).symm)))

private lemma w_55 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    x16 = (op (op (op x18 (op x18 (op (op x18 x18) x18))) x16) (op (op x18 (op (op x18 x18) x18)) (op (op (op x18 (op (op x18 x18) x18)) x16) (op x18 (op (op x18 x18) x18))))) :=
  ((w_8 op h0 x16 (op x18 (op (op x18 x18) x18)) x18).trans (congrArg (fun _hole => (op (op (op x18 _hole) x16) (op (op x18 (op (op x18 x18) x18)) (op (op (op x18 (op (op x18 x18) x18)) x16) (op x18 (op (op x18 x18) x18)))))) ((w_51 op h0 x18).symm)))

private lemma w_59 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op x16 (op (op x16 x16) x16)) = (op (op (op (op x16 x16) x16) (op x16 (op (op x16 x16) x16))) (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16))))) :=
  ((w_12 op h0 (op x16 (op (op x16 x16) x16)) x16 (op (op x16 x16) x16)).trans (congrArg (fun _hole => (op (op (op (op x16 x16) x16) (op x16 (op (op x16 x16) x16))) (op (op x16 (op (op x16 x16) x16)) (op _hole (op x16 (op (op x16 x16) x16)))))) ((w_52 op h0 x16).symm)))

private lemma w_60 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op x16 (op (op x16 x16) x16)) = (op x16 (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16))))) :=
  ((w_59 op h0 x16).trans (congrArg (fun _hole => (op _hole (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16)))))) (h0 x16 x16 x16)))

private lemma w_63 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op x16 (op (op x16 x16) x16)) = (op (op x16 (op x16 (op (op x16 x16) x16))) (op (op x16 (op (op x16 x16) x16)) (op x16 (op (op x16 (op x16 (op (op x16 x16) x16))) x16)))) :=
  ((w_21 op h0 x16 (op x16 (op (op x16 x16) x16)) x16).trans (congrArg (fun _hole => (op (op x16 (op x16 (op (op x16 x16) x16))) (op _hole (op x16 (op (op x16 (op x16 (op (op x16 x16) x16))) x16))))) ((w_51 op h0 x16).symm)))

private lemma w_65 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op x16 (op (op x16 x16) x16)) = (op (op x16 (op x16 (op (op x16 x16) x16))) (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16))))) :=
  ((w_63 op h0 x16).trans (congrArg (fun _hole => (op (op x16 (op x16 (op (op x16 x16) x16))) (op (op x16 (op (op x16 x16) x16)) (op x16 _hole)))) ((w_51 op h0 x16).symm)))

private lemma w_67 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op (op x16 x18) x17) (op x17 (op (op x16 x18) x17))) = (op (op x16 (op (op x16 x17) x16)) (op x17 (op (op x17 (op (op (op x16 x18) x17) (op x17 (op (op x16 x18) x17)))) x17))) :=
  (((h0 x17 (op x16 (op (op x16 x17) x16)) (op (op (op x16 x18) x17) (op x17 (op (op x16 x18) x17)))).symm).trans (congrArg (fun _hole => (op _hole (op x17 (op (op x17 (op (op (op x16 x18) x17) (op x17 (op (op x16 x18) x17)))) x17)))) ((w_21 op h0 x16 x18 x17).symm)))

private lemma w_70 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 x18) (op (op (op x16 x18) (op x16 (op (op x16 x18) x16))) (op x16 x18))) = (op (op x16 (op (op x16 x18) x16)) (op x18 (op (op x16 (op (op x16 x18) x16)) x18))) :=
  ((w_26 op h0 x16 (op x16 (op (op x16 x18) x16)) x18).trans (congrArg (fun _hole => (op (op x16 (op (op x16 x18) x16)) (op x18 (op _hole x18)))) ((w_1 op h0 x16 x18 x18).symm)))

private lemma w_71 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16)))) = (op (op x16 (op (op x16 x16) x16)) (op x16 (op (op x16 (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16))))) x16))) :=
  (((h0 x16 (op x16 (op (op x16 x16) x16)) (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16))))).symm).trans (congrArg (fun _hole => (op _hole (op x16 (op (op x16 (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16))))) x16)))) ((w_65 op h0 x16).symm)))

private lemma w_73 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16)))) = (op (op x16 (op (op x16 x16) x16)) (op x16 (op (op x16 (op (op x16 x16) x16)) x16))) :=
  ((w_71 op h0 x16).trans (congrArg (fun _hole => (op (op x16 (op (op x16 x16) x16)) (op x16 (op _hole x16)))) ((w_60 op h0 x16).symm)))

private lemma w_75 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16)))) = (op (op x16 x16) (op (op (op x16 x16) (op x16 (op (op x16 x16) x16))) (op x16 x16))) :=
  ((w_73 op h0 x16).trans ((w_70 op h0 x16 x16).symm))

private lemma w_77 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op x16 (op (op x16 x16) x16)) = (op (op (op x16 (op x16 (op (op x16 x16) x16))) (op x16 (op (op x16 x16) x16))) (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16))))) :=
  ((w_55 op h0 (op x16 (op (op x16 x16) x16)) x16).trans (congrArg (fun _hole => (op (op (op x16 (op x16 (op (op x16 x16) x16))) (op x16 (op (op x16 x16) x16))) (op (op x16 (op (op x16 x16) x16)) (op _hole (op x16 (op (op x16 x16) x16)))))) ((w_52 op h0 x16).symm)))

private lemma w_80 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x16 x16) x16)) = (op x16 (op (op (op x18 (op (op x18 x16) x18)) x16) (op x16 (op (op x18 (op (op x18 x16) x18)) x16)))) :=
  ((w_44 op h0 x16 x18 x16).trans (congrArg (fun _hole => (op x16 (op (op (op x18 (op (op x18 x16) x18)) x16) (op _hole (op (op x18 (op (op x18 x16) x18)) x16))))) ((w_8 op h0 x16 x16 x18).symm)))

private lemma w_83 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op (op x16 (op (op x16 x18) x16)) x18) (op x18 (op (op x16 (op (op x16 x18) x16)) x18))) = (op (op x16 (op (op x16 x18) x16)) (op x18 (op (op x18 (op (op x18 x18) x18)) x18))) :=
  ((w_67 op h0 x16 x18 (op (op x16 x18) x16)).trans (congrArg (fun _hole => (op (op x16 (op (op x16 x18) x16)) (op x18 (op _hole x18)))) ((w_80 op h0 x18 x16).symm)))

private lemma w_85 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x16 x18) x16)) = (op (op x18 (op x16 (op (op x16 x18) x16))) (op (op x16 (op (op x16 x18) x16)) (op x18 (op (op x18 (op (op x18 x18) x18)) x18)))) :=
  ((w_21 op h0 x16 (op (op x16 x18) x16) x18).trans (congrArg (fun _hole => (op (op x18 (op x16 (op (op x16 x18) x16))) _hole)) (w_83 op h0 x16 x18)))

private lemma w_87 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x16 x16) x16)) = (op x16 (op (op x18 (op (op x18 x16) x18)) (op x16 (op (op x16 (op (op x16 x16) x16)) x16)))) :=
  ((w_80 op h0 x16 x18).trans (congrArg (fun _hole => (op x16 _hole)) (w_83 op h0 x18 x16)))

private lemma w_90 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x16 x16) x16)) = (op (op x16 (op x16 (op (op x16 x16) x16))) (op (op x18 (op (op x18 x16) x18)) (op x16 (op (op x16 (op (op x16 x16) x16)) x16)))) :=
  ((w_24 op h0 x16 x18 x16).trans (congrArg (fun _hole => (op (op x16 (op x16 (op (op x16 x16) x16))) _hole)) (w_83 op h0 x18 x16)))

private lemma w_92 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 (op (op x16 x18) x16)) (op x18 (op (op x18 (op (op x18 x18) x18)) x18))) = (op (op x18 (op (op x18 x18) x18)) (op x18 (op (op x18 (op (op x16 (op (op x16 x18) x16)) (op x18 (op (op x18 (op (op x18 x18) x18)) x18)))) x18))) :=
  (((h0 x18 (op x18 (op (op x18 x18) x18)) (op (op x16 (op (op x16 x18) x16)) (op x18 (op (op x18 (op (op x18 x18) x18)) x18)))).symm).trans (congrArg (fun _hole => (op _hole (op x18 (op (op x18 (op (op x16 (op (op x16 x18) x16)) (op x18 (op (op x18 (op (op x18 x18) x18)) x18)))) x18)))) ((w_90 op h0 x18 x16).symm)))

private lemma w_94 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 (op (op x16 x18) x16)) (op x18 (op (op x18 (op (op x18 x18) x18)) x18))) = (op (op x18 (op (op x18 x18) x18)) (op x18 (op (op x18 (op (op x18 x18) x18)) x18))) :=
  ((w_92 op h0 x16 x18).trans (congrArg (fun _hole => (op (op x18 (op (op x18 x18) x18)) (op x18 (op _hole x18)))) ((w_87 op h0 x18 x16).symm)))

private lemma w_96 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 (op (op x16 x18) x16)) (op x18 (op (op x18 (op (op x18 x18) x18)) x18))) = (op (op x18 x18) (op (op (op x18 x18) (op x18 (op (op x18 x18) x18))) (op x18 x18))) :=
  ((w_94 op h0 x16 x18).trans ((w_70 op h0 x18 x18).symm))

private lemma w_98 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 (op (op x16 x18) x16)) (op x18 (op (op x18 (op (op x18 x18) x18)) x18))) = (op (op x18 (op (op x18 x18) x18)) (op x18 (op x18 (op (op x18 x18) x18)))) :=
  ((w_96 op h0 x16 x18).trans ((w_75 op h0 x18).symm))

private lemma w_99 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x16 x18) x16)) = (op (op x18 (op x16 (op (op x16 x18) x16))) (op (op x18 (op (op x18 x18) x18)) (op x18 (op x18 (op (op x18 x18) x18))))) :=
  ((w_85 op h0 x16 x18).trans (congrArg (fun _hole => (op (op x18 (op x16 (op (op x16 x18) x16))) _hole)) (w_98 op h0 x16 x18)))

private lemma w_102 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op (op (op x16 x18) (op x18 (op (op x18 x18) x18))) (op x16 x18))) = (op (op (op (op x18 (op x18 (op (op x18 x18) x18))) x17) (op (op x16 x18) (op (op (op x16 x18) (op x18 (op (op x18 x18) x18))) (op x16 x18)))) (op x18 (op (op x18 x18) x18))) :=
  ((w_28 op h0 x16 (op x18 (op (op x18 x18) x18)) x18 x17).trans (congrArg (fun _hole => (op (op (op (op x18 (op x18 (op (op x18 x18) x18))) x17) (op (op x16 x18) (op (op (op x16 x18) (op x18 (op (op x18 x18) x18))) (op x16 x18)))) _hole)) ((w_65 op h0 x18).symm)))

private lemma w_112 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op (op (op x16 x18) (op x16 (op (op x16 (op (op x16 x18) x17)) x16))) (op x16 x18))) = (op (op x16 (op (op x16 x18) x17)) (op (op (op x16 (op (op x16 x18) x17)) (op x16 (op (op x16 (op (op x16 x18) x17)) x16))) (op x16 (op (op x16 x18) x17)))) :=
  ((w_47 op h0 x16 x17 x18).trans ((w_70 op h0 x16 (op (op x16 x18) x17)).symm))

private lemma w_115 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 x16) (op (op (op x16 x16) (op x16 (op (op x16 x16) x16))) (op x16 x16))) = (op (op (op (op x16 (op x16 (op (op x16 x16) x16))) x18) (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16))))) (op x16 (op (op x16 x16) x16))) :=
  ((w_102 op h0 x16 x18 x16).trans (congrArg (fun _hole => (op (op (op (op x16 (op x16 (op (op x16 x16) x16))) x18) _hole) (op x16 (op (op x16 x16) x16)))) ((w_75 op h0 x16).symm)))

private lemma w_117 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16)))) = (op (op (op (op x16 (op x16 (op (op x16 x16) x16))) x18) (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16))))) (op x16 (op (op x16 x16) x16))) :=
  (((w_75 op h0 x16).symm).symm.trans (w_115 op h0 x16 x18))

private lemma w_119 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16)))) = (op (op x16 (op (op x16 x16) x16)) (op x16 (op (op x16 x16) x16))) :=
  ((w_117 op h0 x16 (op x16 (op (op x16 x16) x16))).trans (congrArg (fun _hole => (op _hole (op x16 (op (op x16 x16) x16)))) ((w_77 op h0 x16).symm)))

private lemma w_121 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op (op x16 (op (op x16 x16) x16)) (op x16 (op x16 (op (op x16 x16) x16)))) = x16 :=
  ((w_119 op h0 x16).trans ((w_52 op h0 x16).symm))

private lemma w_126 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 (op x18 (op (op x18 x16) x18))) x16) = (op x18 (op (op x18 x16) x18)) :=
  ((congrArg (fun _hole => (op (op x16 (op x18 (op (op x18 x16) x18))) _hole)) (w_121 op h0 x16)).symm.trans ((w_99 op h0 x18 x16).symm))

private lemma w_128 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op x16 x16) = (op x16 (op (op x16 x16) x16)) :=
  ((congrArg (fun _hole => (op x16 _hole)) (w_121 op h0 x16)).symm.trans ((w_60 op h0 x16).symm))

private lemma w_130 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op (op x16 (op (op x16 x16) x16)) x16) = (op x16 (op x16 (op (op x16 (op (op x16 x16) x16)) x16))) :=
  ((w_39 op h0 x16 x16).trans (congrArg (fun _hole => (op x16 (op x16 (op (op x16 (op _hole x16)) x16)))) ((w_128 op h0 x16).symm)))

private lemma w_132 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op (op x16 x16) x16) = (op x16 (op x16 (op (op x16 (op (op x16 x16) x16)) x16))) :=
  ((congrArg (fun _hole => (op _hole x16)) ((w_128 op h0 x16).symm)).symm.trans (w_130 op h0 x16))

private lemma w_134 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op (op x16 x16) x16) = (op x16 (op x16 (op (op x16 x16) x16))) :=
  ((w_132 op h0 x16).trans (congrArg (fun _hole => (op x16 (op x16 (op _hole x16)))) ((w_128 op h0 x16).symm)))

private lemma w_136 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op (op x16 x16) x16) = (op x16 (op x16 x16)) :=
  ((w_134 op h0 x16).trans (congrArg (fun _hole => (op x16 _hole)) ((w_128 op h0 x16).symm)))

private lemma w_138 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op (op x16 x16) (op x16 (op (op x16 x16) x16))) = x16 :=
  ((congrArg (fun _hole => (op _hole (op x16 (op (op x16 x16) x16)))) ((w_128 op h0 x16).symm)).symm.trans ((w_52 op h0 x16).symm))

private lemma w_140 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op (op x16 x16) (op x16 x16)) = x16 :=
  ((congrArg (fun _hole => (op (op x16 x16) _hole)) ((w_128 op h0 x16).symm)).symm.trans (w_138 op h0 x16))

private lemma w_142 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    x16 = (op (op (op x16 x18) x16) (op x16 (op x16 (op x16 x16)))) :=
  (((h0 x16 x18 x16).symm).trans (congrArg (fun _hole => (op (op (op x16 x18) x16) (op x16 _hole))) (w_136 op h0 x16)))

private lemma w_145 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 : α) :
    (op x16 x16) = (op x16 (op x16 (op x16 x16))) :=
  ((w_128 op h0 x16).trans (congrArg (fun _hole => (op x16 _hole)) (w_136 op h0 x16)))

private lemma w_147 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    x16 = (op (op (op x16 x18) x16) (op x16 x16)) :=
  ((w_142 op h0 x16 x18).trans (congrArg (fun _hole => (op (op (op x16 x18) x16) _hole)) ((w_145 op h0 x16).symm)))

private lemma w_149 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 x16) = (op (op (op (op x16 x16) x18) (op x16 x16)) x16) :=
  ((w_147 op h0 (op x16 x16) x18).trans (congrArg (fun _hole => (op (op (op (op x16 x16) x18) (op x16 x16)) _hole)) (w_140 op h0 x16)))

private lemma w_151 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    x16 = (op (op x18 (op (op x18 x16) x18)) (op x16 x16)) :=
  ((w_147 op h0 x16 (op x18 (op (op x18 x16) x18))).trans (congrArg (fun _hole => (op _hole (op x16 x16))) (w_126 op h0 x16 x18)))

private lemma w_154 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 x16) = (op (op x18 (op (op x18 (op x16 x16)) x18)) x16) :=
  ((w_149 op h0 x16 (op x18 (op (op x18 (op x16 x16)) x18))).trans (congrArg (fun _hole => (op _hole x16)) (w_126 op h0 (op x16 x16) x18)))

private lemma w_156 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op x16 (op x18 (op (op x18 x16) x18)))) = (op x18 (op (op x18 x16) x18)) :=
  ((congrArg (fun _hole => (op x16 (op x16 _hole))) (w_126 op h0 x16 x18)).symm.trans ((w_36 op h0 x18 x16).symm))

private lemma w_157 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 x16) = (op x16 (op x18 (op (op x18 (op x16 x16)) x18))) :=
  (((h0 x18 (op (op x18 x16) x18) (op x16 x16)).symm).trans (congrArg (fun _hole => (op _hole (op x18 (op (op x18 (op x16 x16)) x18)))) ((w_151 op h0 x16 x18).symm)))

private lemma w_158 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    x16 = (op (op x16 x16) (op x18 (op (op x18 x16) x18))) :=
  (((h0 x18 (op (op x18 (op x16 x16)) x18) x16).symm).trans (congrArg (fun _hole => (op _hole (op x18 (op (op x18 x16) x18)))) ((w_154 op h0 x16 x18).symm)))

private lemma w_161 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x16 (op (op x16 x18) (op x16 x18))) x16)) = (op (op (op x16 x18) (op x16 x18)) (op (op x16 x18) (op (op (op x16 x18) (op x16 x18)) (op x16 x18)))) :=
  ((w_1 op h0 x16 x18 (op (op x16 x18) (op x16 x18))).trans (congrArg (fun _hole => (op (op (op x16 x18) (op x16 x18)) (op (op x16 x18) (op _hole (op x16 x18))))) ((w_157 op h0 (op x16 x18) x16).symm)))

private lemma w_163 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x16 (op (op x16 x18) (op x16 x18))) x16)) = (op x16 x18) :=
  ((w_161 op h0 x16 x18).trans (w_138 op h0 (op x16 x18)))

private lemma w_165 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op (op x16 x18) x16) (op x16 x16)) = (op (op (op x16 x18) x16) (op (op (op (op x16 x18) x16) (op x16 (op (op (op x16 x18) x16) (op x16 x16)))) (op (op x16 x18) x16))) :=
  (((w_163 op h0 (op (op x16 x18) x16) (op x16 x16)).symm).trans (congrArg (fun _hole => (op (op (op x16 x18) x16) (op (op (op (op x16 x18) x16) (op _hole (op (op (op x16 x18) x16) (op x16 x16)))) (op (op x16 x18) x16)))) ((w_147 op h0 x16 x18).symm)))

private lemma w_167 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    x16 = (op (op (op x16 x18) x16) (op (op (op (op x16 x18) x16) (op x16 (op (op (op x16 x18) x16) (op x16 x16)))) (op (op x16 x18) x16))) :=
  (((w_147 op h0 x16 x18).symm).symm.trans (w_165 op h0 x16 x18))

private lemma w_169 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    x16 = (op (op (op x16 x18) x16) (op (op (op (op x16 x18) x16) (op x16 x16)) (op (op x16 x18) x16))) :=
  ((w_167 op h0 x16 x18).trans (congrArg (fun _hole => (op (op (op x16 x18) x16) (op (op (op (op x16 x18) x16) (op x16 _hole)) (op (op x16 x18) x16)))) ((w_147 op h0 x16 x18).symm)))

private lemma w_171 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    x16 = (op (op (op x16 x18) x16) (op x16 (op (op x16 x18) x16))) :=
  ((w_169 op h0 x16 x18).trans (congrArg (fun _hole => (op (op (op x16 x18) x16) (op _hole (op (op x16 x18) x16)))) ((w_147 op h0 x16 x18).symm)))

private lemma w_173 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 x18) x16) = (op (op x16 (op (op x16 x18) x16)) (op (op (op x16 x18) x16) (op (op (op (op x16 x18) x16) (op x16 x16)) (op (op x16 x18) x16)))) :=
  ((w_171 op h0 (op (op x16 x18) x16) (op x16 x16)).trans (congrArg (fun _hole => (op (op _hole (op (op x16 x18) x16)) (op (op (op x16 x18) x16) (op (op (op (op x16 x18) x16) (op x16 x16)) (op (op x16 x18) x16))))) ((w_147 op h0 x16 x18).symm)))

private lemma w_175 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 x18) x16) = (op (op x16 (op (op x16 x18) x16)) (op (op (op x16 x18) x16) (op x16 (op (op x16 x18) x16)))) :=
  ((w_173 op h0 x16 x18).trans (congrArg (fun _hole => (op (op x16 (op (op x16 x18) x16)) (op (op (op x16 x18) x16) (op _hole (op (op x16 x18) x16))))) ((w_147 op h0 x16 x18).symm)))

private lemma w_177 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 x18) x16) = (op (op x16 (op (op x16 x18) x16)) x16) :=
  ((w_175 op h0 x16 x18).trans (congrArg (fun _hole => (op (op x16 (op (op x16 x18) x16)) _hole)) ((w_171 op h0 x16 x18).symm)))

private lemma w_179 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x16 (op (op x16 x18) x16)) x16)) = (op (op (op x16 x18) x16) (op (op (op x16 x18) x16) (op x16 (op (op x16 x18) x16)))) :=
  (((w_156 op h0 (op (op x16 x18) x16) x16).symm).trans (congrArg (fun _hole => (op (op (op x16 x18) x16) (op (op (op x16 x18) x16) (op x16 _hole)))) ((w_177 op h0 x16 x18).symm)))

private lemma w_181 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x16 x18) x16)) = (op (op (op x16 x18) x16) (op (op (op x16 x18) x16) (op x16 (op (op x16 x18) x16)))) :=
  ((congrArg (fun _hole => (op x16 _hole)) ((w_177 op h0 x16 x18).symm)).symm.trans (w_179 op h0 x16 x18))

private lemma w_183 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x16 x18) x16)) = (op (op (op x16 x18) x16) x16) :=
  ((w_181 op h0 x16 x18).trans (congrArg (fun _hole => (op (op (op x16 x18) x16) _hole)) ((w_171 op h0 x16 x18).symm)))

private lemma w_185 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x16 (op (op x16 (op (op x16 x18) (op x16 x18))) x16)) x16)) = (op (op (op x16 x18) x16) x16) :=
  ((w_183 op h0 x16 (op (op x16 (op (op x16 x18) (op x16 x18))) x16)).trans (congrArg (fun _hole => (op (op _hole x16) x16)) (w_163 op h0 x16 x18)))

private lemma w_187 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x16 (op (op x16 x18) (op x16 x18))) x16)) = (op (op (op x16 x18) x16) x16) :=
  ((congrArg (fun _hole => (op x16 _hole)) ((w_177 op h0 x16 (op (op x16 x18) (op x16 x18))).symm)).symm.trans (w_185 op h0 x16 x18))

private lemma w_189 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 x18) = (op (op (op x16 x18) x16) x16) :=
  ((w_163 op h0 x16 x18).symm.trans (w_187 op h0 x16 x18))

private lemma w_191 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 x18) = (op x16 (op (op x16 x18) x16)) :=
  ((w_189 op h0 x16 x18).trans ((w_183 op h0 x16 x18).symm))

private lemma w_195 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op (op x16 x18) x17) (op x16 x17)) = x17 :=
  ((congrArg (fun _hole => (op (op (op x16 x18) x17) _hole)) ((w_191 op h0 x16 x17).symm)).symm.trans (h0 x16 x18 x17))

private lemma w_197 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op (op x16 x18) x16) (op x16 x18)) = x16 :=
  ((congrArg (fun _hole => (op (op (op x16 x18) x16) _hole)) ((w_191 op h0 x16 x18).symm)).symm.trans ((w_171 op h0 x16 x18).symm))

private lemma w_199 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 x16) (op x18 x16)) = x16 :=
  ((congrArg (fun _hole => (op (op x16 x16) _hole)) ((w_191 op h0 x18 x16).symm)).symm.trans ((w_158 op h0 x16 x18).symm))

private lemma w_201 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 x18) (op x18 x18)) = x18 :=
  ((congrArg (fun _hole => (op _hole (op x18 x18))) ((w_191 op h0 x16 x18).symm)).symm.trans ((w_151 op h0 x18 x16).symm))

private lemma w_203 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op x16 (op x18 x16))) = (op x18 (op (op x18 x16) x18)) :=
  ((congrArg (fun _hole => (op x16 (op x16 _hole))) ((w_191 op h0 x18 x16).symm)).symm.trans (w_156 op h0 x16 x18))

private lemma w_205 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op x16 (op x18 x16))) = (op x18 x16) :=
  ((w_203 op h0 x16 x18).trans ((w_191 op h0 x18 x16).symm))

private lemma w_207 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op (op x17 x16) x18)) = x18 :=
  ((congrArg (fun _hole => (op (op x16 x18) _hole)) ((w_191 op h0 (op x17 x16) x18).symm)).symm.trans ((w_12 op h0 x18 x17 x16).symm))

private lemma w_209 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 (op (op x18 x17) x18)) (op x17 (op (op x17 x16) x17)))) = (op x17 (op (op x17 x16) x17)) :=
  ((congrArg (fun _hole => (op x16 _hole)) ((w_191 op h0 (op x18 (op (op x18 x17) x18)) (op x17 (op (op x17 x16) x17))).symm)).symm.trans ((w_19 op h0 x17 x18 x16).symm))

private lemma w_211 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x17) (op x17 (op (op x17 x16) x17)))) = (op x17 (op (op x17 x16) x17)) :=
  ((congrArg (fun _hole => (op x16 (op _hole (op x17 (op (op x17 x16) x17))))) ((w_191 op h0 x18 x17).symm)).symm.trans (w_209 op h0 x16 x17 x18))

private lemma w_213 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x17) (op x17 x16))) = (op x17 (op (op x17 x16) x17)) :=
  ((congrArg (fun _hole => (op x16 (op (op x18 x17) _hole))) ((w_191 op h0 x17 x16).symm)).symm.trans (w_211 op h0 x16 x17 x18))

private lemma w_215 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x17) (op x17 x16))) = (op x17 x16) :=
  ((w_213 op h0 x16 x17 x18).trans ((w_191 op h0 x17 x16).symm))

private lemma w_217 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x17) (op x18 (op (op x18 x16) x18)))) = (op x18 (op (op x18 x16) x18)) :=
  ((congrArg (fun _hole => (op x16 _hole)) ((w_191 op h0 (op x18 x17) (op x18 (op (op x18 x16) x18))).symm)).symm.trans ((w_1 op h0 x18 x17 x16).symm))

private lemma w_219 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x17) (op x18 x16))) = (op x18 (op (op x18 x16) x18)) :=
  ((congrArg (fun _hole => (op x16 (op (op x18 x17) _hole))) ((w_191 op h0 x18 x16).symm)).symm.trans (w_217 op h0 x16 x17 x18))

private lemma w_221 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x17) (op x18 x16))) = (op x18 x16) :=
  ((w_219 op h0 x16 x17 x18).trans ((w_191 op h0 x18 x16).symm))

private lemma w_223 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 (op (op x17 x18) (op (op (op x17 x18) x16) (op x17 x18))))) = (op (op x17 x18) (op (op (op x17 x18) x16) (op x17 x18))) :=
  ((congrArg (fun _hole => (op x16 _hole)) ((w_191 op h0 x18 (op (op x17 x18) (op (op (op x17 x18) x16) (op x17 x18)))).symm)).symm.trans ((w_26 op h0 x17 x16 x18).symm))

private lemma w_225 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 (op (op x17 x18) x16))) = (op (op x17 x18) (op (op (op x17 x18) x16) (op x17 x18))) :=
  ((congrArg (fun _hole => (op x16 (op x18 _hole))) ((w_191 op h0 (op x17 x18) x16).symm)).symm.trans (w_223 op h0 x16 x17 x18))

private lemma w_227 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 (op (op x17 x18) x16))) = (op (op x17 x18) x16) :=
  ((w_225 op h0 x16 x17 x18).trans ((w_191 op h0 (op x17 x18) x16).symm))

private lemma w_235 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    x16 = (op (op x16 x16) (op x16 x18)) :=
  (((w_199 op h0 x16 (op (op x16 x18) x16)).symm).trans (congrArg (fun _hole => (op (op x16 x16) _hole)) ((w_189 op h0 x16 x18).symm)))

private lemma w_237 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    x16 = (op (op x16 x18) (op x16 x16)) :=
  (((w_201 op h0 (op (op x16 x18) x16) x16).symm).trans (congrArg (fun _hole => (op _hole (op x16 x16))) ((w_189 op h0 x16 x18).symm)))

private lemma w_240 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 x16) = (op x16 (op (op x16 x16) x18)) :=
  ((w_235 op h0 (op x16 x16) x18).trans (congrArg (fun _hole => (op _hole (op (op x16 x16) x18))) (w_140 op h0 x16)))

private lemma w_242 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 x18) x16) = (op x16 (op x16 x18)) :=
  (((w_205 op h0 x16 (op x16 x18)).symm).trans (congrArg (fun _hole => (op x16 _hole)) ((w_191 op h0 x16 x18).symm)))

private lemma w_244 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op x16 (op x16 x18))) = (op x16 x18) :=
  ((congrArg (fun _hole => (op x16 _hole)) (w_242 op h0 x16 x18)).symm.trans ((w_191 op h0 x16 x18).symm))

private lemma w_247 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x18 x16) (op (op x18 x17) x16)) :=
  (((w_195 op h0 (op x18 x17) x16 (op x18 x18)).symm).trans (congrArg (fun _hole => (op (op _hole x16) (op (op x18 x17) x16))) ((w_237 op h0 x18 x17).symm)))

private lemma w_249 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 x18) (op (op x16 x18) x16)) = x16 :=
  ((w_242 op h0 (op x16 x18) x16).symm.trans (w_197 op h0 x16 x18))

private lemma w_251 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 x18) (op x16 (op x16 x18))) = x16 :=
  ((congrArg (fun _hole => (op (op x16 x18) _hole)) (w_242 op h0 x16 x18)).symm.trans (w_249 op h0 x16 x18))

private lemma w_254 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op x18 (op (op x17 (op x18 x18)) (op x16 x18))) :=
  (((w_207 op h0 (op x18 x18) x17 (op x16 x18)).symm).trans (congrArg (fun _hole => (op _hole (op (op x17 (op x18 x18)) (op x16 x18)))) (w_199 op h0 x18 x16)))

private lemma w_256 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op x16 (op (op x17 (op x16 x16)) (op x16 x18))) :=
  (((w_207 op h0 (op x16 x16) x17 (op x16 x18)).symm).trans (congrArg (fun _hole => (op _hole (op (op x17 (op x16 x16)) (op x16 x18)))) ((w_235 op h0 x16 x18).symm)))

private lemma w_259 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) x17) = (op (op x16 (op (op x16 x18) x17)) x17) :=
  ((w_247 op h0 (op (op x16 x18) x17) x17 x16).trans (congrArg (fun _hole => (op (op x16 (op (op x16 x18) x17)) _hole)) ((w_247 op h0 x17 x18 x16).symm)))

private lemma w_262 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 x18) = (op x18 (op (op x16 x18) (op (op x16 x18) x16))) :=
  (((w_215 op h0 x18 x16 (op x16 x18)).symm).trans (congrArg (fun _hole => (op x18 _hole)) (w_242 op h0 (op x16 x18) x16)))

private lemma w_264 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 x18) = (op x18 (op (op x16 x18) (op x16 (op x16 x18)))) :=
  ((w_262 op h0 x16 x18).trans (congrArg (fun _hole => (op x18 (op (op x16 x18) _hole))) (w_242 op h0 x16 x18)))

private lemma w_266 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 x18) = (op x18 x16) :=
  ((w_264 op h0 x16 x18).trans (congrArg (fun _hole => (op x18 _hole)) (w_251 op h0 x16 x18)))

private lemma w_268 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x18) (op (op x17 x16) x18)) = (op (op (op x17 x16) x18) (op (op x19 (op x16 x18)) x18)) :=
  (((w_215 op h0 (op (op x17 x16) x18) (op x16 x18) x19).symm).trans (congrArg (fun _hole => (op (op (op x17 x16) x18) (op (op x19 (op x16 x18)) _hole))) (w_207 op h0 x16 x17 x18)))

private lemma w_270 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op x18 x17) x16) (op (op x19 (op x17 x16)) x16)) :=
  ((w_207 op h0 x17 x18 x16).symm.trans (w_268 op h0 x17 x18 x16 x19))

private lemma w_273 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op x18 (op x17 (op x16 x18)))) = (op (op x18 (op x17 (op x16 x18))) (op x18 (op x17 (op x16 x18)))) :=
  (((w_215 op h0 (op x18 (op x17 (op x16 x18))) (op x16 x18) x17).symm).trans (congrArg (fun _hole => (op (op x18 (op x17 (op x16 x18))) _hole)) (w_215 op h0 (op x17 (op x16 x18)) x18 x16)))

private lemma w_279 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op x18 (op (op x17 x16) (op x18 x16))) :=
  (((w_215 op h0 x18 x16 x17).symm).trans (congrArg (fun _hole => (op x18 (op (op x17 x16) _hole))) (w_266 op h0 x16 x18)))

private lemma w_281 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x16 x18) (op (op x18 x17) x16)) :=
  ((w_247 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op _hole (op (op x18 x17) x16))) (w_266 op h0 x18 x16)))

private lemma w_283 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x18 x16) (op x16 (op x18 x17))) :=
  ((w_247 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op (op x18 x16) _hole)) (w_266 op h0 (op x18 x17) x16)))

private lemma w_286 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x16 x18) (op (op x17 x18) x16)) :=
  (((w_207 op h0 x18 x17 x16).symm).trans (congrArg (fun _hole => (op _hole (op (op x17 x18) x16))) (w_266 op h0 x18 x16)))

private lemma w_289 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x18 x16) (op x16 (op x17 x18))) :=
  (((w_207 op h0 x18 x17 x16).symm).trans (congrArg (fun _hole => (op (op x18 x16) _hole)) (w_266 op h0 (op x17 x18) x16)))

private lemma w_291 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x16 x18) (op x16 (op x18 x17))) :=
  ((w_281 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op (op x16 x18) _hole)) (w_266 op h0 (op x18 x17) x16)))

private lemma w_294 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op x18 (op (op x16 x18) (op (op x18 x18) x17))) :=
  ((w_283 op h0 (op x16 x18) x17 (op x18 x18)).trans (congrArg (fun _hole => (op _hole (op (op x16 x18) (op (op x18 x18) x17)))) (w_199 op h0 x18 x16)))

private lemma w_296 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op (op (op x18 x17) (op x16 x18)) x16) :=
  ((w_283 op h0 (op x16 x18) x16 (op x18 x17)).trans (congrArg (fun _hole => (op (op (op x18 x17) (op x16 x18)) _hole)) ((w_281 op h0 x16 x17 x18).symm)))

private lemma w_298 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op (op (op x16 (op x18 x17)) x18) x16) :=
  ((w_281 op h0 (op x16 (op x18 x17)) x16 x18).trans (congrArg (fun _hole => (op (op (op x16 (op x18 x17)) x18) _hole)) ((w_283 op h0 x16 x17 x18).symm)))

private lemma w_301 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x18) (op x18 (op x16 x17))) = (op (op x18 (op x16 x17)) (op (op x19 (op x16 x18)) x18)) :=
  (((w_215 op h0 (op x18 (op x16 x17)) (op x16 x18) x19).symm).trans (congrArg (fun _hole => (op (op x18 (op x16 x17)) (op (op x19 (op x16 x18)) _hole))) ((w_283 op h0 x18 x17 x16).symm)))

private lemma w_303 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 x17)) (op (op x19 (op x18 x16)) x16)) :=
  (((w_283 op h0 x16 x17 x18).symm).symm.trans (w_301 op h0 x18 x17 x16 x19))

private lemma w_305 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x16 x18) (op x16 (op x17 x18))) :=
  ((w_286 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op (op x16 x18) _hole)) (w_266 op h0 (op x17 x18) x16)))

private lemma w_308 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op x18 (op (op x16 x18) (op x17 (op x18 x18)))) :=
  ((w_289 op h0 (op x16 x18) x17 (op x18 x18)).trans (congrArg (fun _hole => (op _hole (op (op x16 x18) (op x17 (op x18 x18))))) (w_199 op h0 x18 x16)))

private lemma w_310 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op x16 (op (op x16 x18) (op x17 (op x16 x16)))) :=
  ((w_289 op h0 (op x16 x18) x17 (op x16 x16)).trans (congrArg (fun _hole => (op _hole (op (op x16 x18) (op x17 (op x16 x16))))) ((w_235 op h0 x16 x18).symm)))

private lemma w_313 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op (op (op x16 (op x18 x17)) x17) x16) :=
  ((w_281 op h0 (op x16 (op x18 x17)) x16 x17).trans (congrArg (fun _hole => (op (op (op x16 (op x18 x17)) x17) _hole)) ((w_289 op h0 x16 x18 x17).symm)))

private lemma w_316 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x18 x17)) = (op x16 (op (op (op x17 x16) x19) (op x16 (op x18 x17)))) :=
  ((w_247 op h0 (op x16 (op x18 x17)) x19 (op x17 x16)).trans (congrArg (fun _hole => (op _hole (op (op (op x17 x16) x19) (op x16 (op x18 x17))))) ((w_289 op h0 x16 x18 x17).symm)))

private lemma w_318 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op (op (op x16 x18) (op x18 x17)) x16) :=
  ((w_291 op h0 (op x16 x18) x16 (op x18 x17)).trans (congrArg (fun _hole => (op (op (op x16 x18) (op x18 x17)) _hole)) ((w_281 op h0 x16 x17 x18).symm)))

private lemma w_320 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op (op (op x16 x18) (op x17 x18)) x16) :=
  ((w_291 op h0 (op x16 x18) x16 (op x17 x18)).trans (congrArg (fun _hole => (op (op (op x16 x18) (op x17 x18)) _hole)) ((w_286 op h0 x16 x17 x18).symm)))

private lemma w_322 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x18) (op x16 (op x18 x17))) = (op (op x16 (op x18 x17)) (op (op x19 (op x16 x18)) x16)) :=
  (((w_215 op h0 (op x16 (op x18 x17)) (op x16 x18) x19).symm).trans (congrArg (fun _hole => (op (op x16 (op x18 x17)) (op (op x19 (op x16 x18)) _hole))) ((w_291 op h0 x16 x17 x18).symm)))

private lemma w_324 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 x17)) (op (op x19 (op x16 x18)) x16)) :=
  (((w_291 op h0 x16 x17 x18).symm).symm.trans (w_322 op h0 x16 x17 x18 x19))

private lemma w_331 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x18) (op x16 (op x17 x18))) = (op (op x16 (op x17 x18)) (op (op (op x16 x18) x19) x16)) :=
  (((w_221 op h0 (op x16 (op x17 x18)) x19 (op x16 x18)).symm).trans (congrArg (fun _hole => (op (op x16 (op x17 x18)) (op (op (op x16 x18) x19) _hole))) ((w_305 op h0 x16 x17 x18).symm)))

private lemma w_333 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 x17)) (op (op (op x16 x17) x19) x16)) :=
  (((w_305 op h0 x16 x18 x17).symm).symm.trans (w_331 op h0 x16 x18 x17 x19))

private lemma w_335 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op x16 (op (op x18 x17) (op x16 x18))) :=
  ((w_296 op h0 x16 x17 x18).trans (w_266 op h0 (op (op x18 x17) (op x16 x18)) x16))

private lemma w_338 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x18) (op x18 (op x16 x17))) = (op (op x16 x18) (op (op (op x18 (op x16 x17)) x19) x18)) :=
  ((w_335 op h0 (op x16 x18) x19 (op x18 (op x16 x17))).trans (congrArg (fun _hole => (op (op x16 x18) (op (op (op x18 (op x16 x17)) x19) _hole))) ((w_283 op h0 x18 x17 x16).symm)))

private lemma w_340 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x18 x16) (op (op (op x16 (op x18 x17)) x19) x16)) :=
  (((w_283 op h0 x16 x17 x18).symm).symm.trans (w_338 op h0 x18 x17 x16 x19))

private lemma w_342 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op x16 (op (op x16 x18) (op x18 x17))) :=
  ((w_318 op h0 x16 x17 x18).trans (w_266 op h0 (op (op x16 x18) (op x18 x17)) x16))

private lemma w_344 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op x16 (op (op x16 x18) (op x17 x18))) :=
  ((w_320 op h0 x16 x17 x18).trans (w_266 op h0 (op (op x16 x18) (op x17 x18)) x16))

private lemma w_346 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x18) (op x16 (op x17 x18))) = (op (op x16 x18) (op x16 (op x19 (op x16 (op x17 x18))))) :=
  ((w_344 op h0 (op x16 x18) x19 (op x16 (op x17 x18))).trans (congrArg (fun _hole => (op (op x16 x18) (op _hole (op x19 (op x16 (op x17 x18)))))) ((w_305 op h0 x16 x17 x18).symm)))

private lemma w_348 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 x18) (op x16 (op x17 (op x16 (op x19 x18))))) :=
  (((w_305 op h0 x16 x19 x18).symm).symm.trans (w_346 op h0 x16 x19 x18 x17))

private lemma w_351 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 (op x18 x16)) x18) = (op x18 x18) :=
  (((w_227 op h0 x18 x16 (op x18 x16)).symm).trans (congrArg (fun _hole => (op x18 _hole)) ((w_281 op h0 x18 (op x18 x16) x16).symm)))

private lemma w_353 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op x18 (op x16 x18))) = (op x16 x16) :=
  ((w_266 op h0 (op x18 (op x16 x18)) x16).symm.trans (w_351 op h0 x18 x16))

private lemma w_357 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op x16 x18)) = (op (op x16 x18) (op (op x16 (op x18 x17)) x16)) :=
  (((w_353 op h0 (op x16 x18) (op x16 (op x18 x17))).symm).trans (congrArg (fun _hole => (op (op x16 x18) (op (op x16 (op x18 x17)) _hole))) ((w_291 op h0 x16 x17 x18).symm)))

private lemma w_359 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op x16 x18)) = (op (op x16 x18) (op (op x16 (op x17 x18)) x16)) :=
  (((w_353 op h0 (op x16 x18) (op x16 (op x17 x18))).symm).trans (congrArg (fun _hole => (op (op x16 x18) (op (op x16 (op x17 x18)) _hole))) ((w_305 op h0 x16 x17 x18).symm)))

private lemma w_362 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x16 (op x18 (op x17 x18))) (op (op x17 x17) x16)) :=
  ((w_286 op h0 x16 x17 (op x18 (op x17 x18))).trans (congrArg (fun _hole => (op (op x16 (op x18 (op x17 x18))) (op _hole x16))) (w_353 op h0 x17 x18)))

private lemma w_364 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) x17) = (op x17 (op x16 (op (op x16 x18) x17))) :=
  ((w_259 op h0 x16 x17 x18).trans (w_266 op h0 (op x16 (op (op x16 x18) x17)) x17))

private lemma w_366 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op x16 (op (op x16 (op x18 x17)) x18)) :=
  ((w_298 op h0 x16 x17 x18).trans (w_266 op h0 (op (op x16 (op x18 x17)) x18) x16))

private lemma w_368 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op x16 (op x18 (op x16 (op x18 x17)))) :=
  ((w_366 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x16 _hole)) (w_266 op h0 (op x16 (op x18 x17)) x18)))

private lemma w_371 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op x18 x16)) = (op x16 (op x18 x18)) :=
  ((w_368 op h0 x16 x16 x18).trans (congrArg (fun _hole => (op x16 _hole)) (w_353 op h0 x18 x16)))

private lemma w_373 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op x18 x18)) = (op x16 (op x16 x18)) :=
  (((w_371 op h0 x16 x18).symm).trans (congrArg (fun _hole => (op x16 _hole)) (w_266 op h0 x18 x16)))

private lemma w_376 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 x18) = (op x18 (op x18 (op x16 x16))) :=
  (((w_205 op h0 x18 x16).symm).trans (congrArg (fun _hole => (op x18 _hole)) (w_371 op h0 x18 x16)))

private lemma w_379 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x16 (op x18 x17)) (op x16 (op x17 (op x18 x18)))) :=
  ((w_305 op h0 x16 x17 (op x18 x17)).trans (congrArg (fun _hole => (op (op x16 (op x18 x17)) (op x16 _hole))) (w_371 op h0 x17 x18)))

private lemma w_381 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op x18 x16)) = (op (op x18 x18) x16) :=
  ((w_371 op h0 x16 x18).trans (w_266 op h0 x16 (op x18 x18)))

private lemma w_384 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op (op x18 x18) x16)) = (op x16 x18) :=
  ((w_371 op h0 x16 (op x18 x18)).trans (congrArg (fun _hole => (op x16 _hole)) (w_140 op h0 x18)))

private lemma w_387 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 x16) x18) = (op x18 (op x18 x16)) :=
  ((w_376 op h0 (op x16 x16) x18).trans (congrArg (fun _hole => (op x18 (op x18 _hole))) (w_140 op h0 x16)))

private lemma w_390 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x16 (op x18 x17)) (op x16 (op (op x18 x18) x17))) :=
  ((w_305 op h0 x16 x17 (op x18 x17)).trans (congrArg (fun _hole => (op (op x16 (op x18 x17)) (op x16 _hole))) (w_381 op h0 x17 x18)))

private lemma w_393 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op (op x18 x17) x16) (op x16 (op (op x18 x18) x17))) :=
  ((w_289 op h0 x16 x17 (op x18 x17)).trans (congrArg (fun _hole => (op (op (op x18 x17) x16) (op x16 _hole))) (w_381 op h0 x17 x18)))

private lemma w_396 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x16 (op x18 x17)) (op (op (op x18 x18) x17) x16)) :=
  ((w_286 op h0 x16 x17 (op x18 x17)).trans (congrArg (fun _hole => (op (op x16 (op x18 x17)) (op _hole x16))) (w_381 op h0 x17 x18)))

private lemma w_398 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op x16 (op (op x16 (op x18 x17)) x17)) :=
  ((w_313 op h0 x16 x17 x18).trans (w_266 op h0 (op (op x16 (op x18 x17)) x17) x16))

private lemma w_400 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op x16 (op x17 (op x16 (op x18 x17)))) :=
  ((w_398 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x16 _hole)) (w_266 op h0 (op x16 (op x18 x17)) x17)))

private lemma w_402 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op x18 (op (op x17 (op x17 x18)) (op x16 x18))) :=
  ((w_254 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x18 (op _hole (op x16 x18)))) (w_373 op h0 x17 x18)))

private lemma w_404 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op x18 (op (op x17 (op x18 x17)) (op x16 x18))) :=
  ((w_254 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x18 (op _hole (op x16 x18)))) ((w_371 op h0 x17 x18).symm)))

private lemma w_406 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op x16 (op (op x17 (op x16 x17)) (op x16 x18))) :=
  ((w_256 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x16 (op _hole (op x16 x18)))) ((w_371 op h0 x17 x16).symm)))

private lemma w_408 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op x18 x17) x16) (op x16 (op x19 (op x17 x16)))) :=
  ((w_270 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op (op (op x18 x17) x16) _hole)) (w_266 op h0 (op x19 (op x17 x16)) x16)))

private lemma w_411 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 (op x17 x16))) (op (op x19 x17) x16)) :=
  ((w_408 op h0 x16 x17 x19 x18).trans (w_266 op h0 (op (op x19 x17) x16) (op x16 (op x18 (op x17 x16)))))

private lemma w_413 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 x17)) (op x16 (op x19 (op x18 x16)))) :=
  ((w_303 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op (op x16 (op x18 x17)) _hole)) (w_266 op h0 (op x19 (op x18 x16)) x16)))

private lemma w_416 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 (op x17 x16))) (op x16 (op x17 x19))) :=
  ((w_413 op h0 x16 x19 x17 x18).trans (w_266 op h0 (op x16 (op x17 x19)) (op x16 (op x18 (op x17 x16)))))

private lemma w_421 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 x17)) (op x16 (op x19 (op x16 x18)))) :=
  ((w_324 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op (op x16 (op x18 x17)) _hole)) (w_266 op h0 (op x19 (op x16 x18)) x16)))

private lemma w_424 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 (op x16 x17))) (op x16 (op x17 x19))) :=
  ((w_421 op h0 x16 x19 x17 x18).trans (w_266 op h0 (op x16 (op x17 x19)) (op x16 (op x18 (op x16 x17)))))

private lemma w_431 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 x17)) (op x16 (op (op x16 x17) x19))) :=
  ((w_333 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op (op x16 (op x18 x17)) _hole)) (w_266 op h0 (op (op x16 x17) x19) x16)))

private lemma w_434 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op (op x16 x18) x17)) (op x16 (op x19 x18))) :=
  ((w_431 op h0 x16 x18 x19 x17).trans (w_266 op h0 (op x16 (op x19 x18)) (op x16 (op (op x16 x18) x17))))

private lemma w_436 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x18 x16) (op x16 (op (op x16 (op x18 x17)) x19))) :=
  ((w_340 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op (op x18 x16) _hole)) (w_266 op h0 (op (op x16 (op x18 x17)) x19) x16)))

private lemma w_439 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op x18 (op x18 x18))) = (op (op (op x16 (op x18 (op x18 x18))) (op (op x18 x18) x16)) x16) :=
  ((w_379 op h0 (op x16 (op x18 (op x18 x18))) x16 (op x18 x18)).trans (congrArg (fun _hole => (op (op (op x16 (op x18 (op x18 x18))) (op (op x18 x18) x16)) _hole)) ((w_379 op h0 x16 (op x18 x18) x18).symm)))

private lemma w_441 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 (op x18 (op x18 x18))) = (op x16 x16) :=
  ((w_439 op h0 x16 x18).trans (congrArg (fun _hole => (op _hole x16)) ((w_362 op h0 x16 x18 x18).symm)))

private lemma w_444 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op x16 x16) = (op (op x18 (op x18 x18)) x16) :=
  (((w_441 op h0 x16 x18).symm).trans (w_266 op h0 x16 (op x18 (op x18 x18))))

private lemma w_447 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 (op x18 (op x16 x18))) (op x17 (op x17 x17))) = x16 :=
  ((w_441 op h0 (op x16 (op x18 (op x16 x18))) x17).trans ((w_421 op h0 x16 (op x16 x18) x18 x18).symm))

private lemma w_449 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 x16) (op x18 (op x18 x18))) = x16 :=
  ((congrArg (fun _hole => (op _hole (op x18 (op x18 x18)))) (w_353 op h0 x16 x18)).symm.trans (w_447 op h0 x16 x18 x18))

private lemma w_452 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 x18)) = (op (op x18 (op x17 (op x17 x17))) x16) :=
  (((w_387 op h0 x18 x16).symm).trans (congrArg (fun _hole => (op _hole x16)) ((w_441 op h0 x18 x17).symm)))

private lemma w_454 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x16) = (op x16 (op (op x16 (op x18 (op x18 x18))) x17)) :=
  ((w_240 op h0 x16 x17).trans (congrArg (fun _hole => (op x16 (op _hole x17))) ((w_441 op h0 x16 x18).symm)))

private lemma w_456 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    x16 = (op (op x18 (op x18 x18)) (op x16 x16)) :=
  (((w_449 op h0 x16 x18).symm).trans (w_266 op h0 (op x16 x16) (op x18 (op x18 x18))))

private lemma w_459 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op (op x18 (op x18 x18)) x16) (op x16 x17)) :=
  ((w_289 op h0 x16 (op x17 x17) (op x18 (op x18 x18))).trans (congrArg (fun _hole => (op (op (op x18 (op x18 x18)) x16) (op x16 _hole))) (w_449 op h0 x17 x18)))

private lemma w_462 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op (op x18 (op x18 x18)) x16) (op x17 x16)) :=
  (((w_207 op h0 (op x18 (op x18 x18)) (op x17 x17) x16).symm).trans (congrArg (fun _hole => (op (op (op x18 (op x18 x18)) x16) (op _hole x16))) (w_449 op h0 x17 x18)))

private lemma w_465 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x18) (op x17 (op x17 x17)))) = (op x16 (op (op x17 (op x17 x17)) (op x16 x18))) :=
  ((w_400 op h0 x16 (op x17 (op x17 x17)) (op x18 x18)).trans (congrArg (fun _hole => (op x16 (op (op x17 (op x17 x17)) (op x16 _hole)))) (w_449 op h0 x18 x17)))

private lemma w_467 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op x16 (op (op x17 (op x17 x17)) (op x16 x18))) :=
  ((congrArg (fun _hole => (op x16 _hole)) (w_449 op h0 x18 x17)).symm.trans (w_465 op h0 x16 x17 x18))

private lemma w_469 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x16 x18) (op (op x17 (op x17 x17)) x16)) :=
  ((w_237 op h0 x16 x18).trans (congrArg (fun _hole => (op (op x16 x18) _hole)) (w_444 op h0 x16 x17)))

private lemma w_471 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x18 (op x18 x18)) (op (op x17 (op x17 x17)) x16)) :=
  ((w_456 op h0 x16 x18).trans (congrArg (fun _hole => (op (op x18 (op x18 x18)) _hole)) (w_444 op h0 x16 x17)))

private lemma w_476 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 x18)) = (op (op (op x17 (op x17 x17)) x18) x16) :=
  (((w_387 op h0 x18 x16).symm).trans (congrArg (fun _hole => (op _hole x16)) (w_444 op h0 x18 x17)))

private lemma w_478 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x16)) = (op (op (op x17 (op x17 x17)) x18) x16) :=
  ((w_381 op h0 x16 x18).trans (congrArg (fun _hole => (op _hole x16)) (w_444 op h0 x18 x17)))

private lemma w_480 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 x18)) = (op x16 (op (op x17 (op x17 x17)) x18)) :=
  (((w_373 op h0 x16 x18).symm).trans (congrArg (fun _hole => (op x16 _hole)) (w_444 op h0 x18 x17)))

private lemma w_482 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x16)) = (op x16 (op (op x17 (op x17 x17)) x18)) :=
  ((w_371 op h0 x16 x18).trans (congrArg (fun _hole => (op x16 _hole)) (w_444 op h0 x18 x17)))

private lemma w_484 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 (op x18 (op x18 x18))) x17) = (op x17 (op x16 x16)) :=
  ((w_364 op h0 x16 x17 (op x18 (op x18 x18))).trans (congrArg (fun _hole => (op x17 _hole)) ((w_454 op h0 x16 x17 x18).symm)))

private lemma w_490 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 (op (op x17 (op (op x18 x18) x17)) (op x19 (op x18 x18))))) (op x16 (op x19 (op x18 x18)))) :=
  ((w_390 op h0 x16 (op (op x17 (op (op x18 x18) x17)) (op x19 (op x18 x18))) x18).trans (congrArg (fun _hole => (op (op x16 (op x18 (op (op x17 (op (op x18 x18) x17)) (op x19 (op x18 x18))))) (op x16 _hole))) ((w_404 op h0 x19 x17 (op x18 x18)).symm)))

private lemma w_492 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 (op (op x17 x18) (op x19 (op x18 x18))))) (op x16 (op x19 (op x18 x18)))) :=
  ((w_490 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op (op x16 (op x18 (op _hole (op x19 (op x18 x18))))) (op x16 (op x19 (op x18 x18))))) (w_384 op h0 x17 x18)))

private lemma w_494 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 x17)) (op x16 (op x19 (op x17 x17)))) :=
  ((w_492 op h0 x16 x18 x17 x19).trans (congrArg (fun _hole => (op (op x16 _hole) (op x16 (op x19 (op x17 x17))))) ((w_308 op h0 x18 x19 x17).symm)))

private lemma w_497 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op x18 (op (op x17 (op (op x18 x18) x17)) (op x19 (op x18 x18)))) x16) (op x16 (op x19 (op x18 x18)))) :=
  ((w_393 op h0 x16 (op (op x17 (op (op x18 x18) x17)) (op x19 (op x18 x18))) x18).trans (congrArg (fun _hole => (op (op (op x18 (op (op x17 (op (op x18 x18) x17)) (op x19 (op x18 x18)))) x16) (op x16 _hole))) ((w_404 op h0 x19 x17 (op x18 x18)).symm)))

private lemma w_499 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op x18 (op (op x17 x18) (op x19 (op x18 x18)))) x16) (op x16 (op x19 (op x18 x18)))) :=
  ((w_497 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op (op (op x18 (op _hole (op x19 (op x18 x18)))) x16) (op x16 (op x19 (op x18 x18))))) (w_384 op h0 x17 x18)))

private lemma w_501 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op x18 x17) x16) (op x16 (op x19 (op x17 x17)))) :=
  ((w_499 op h0 x16 x18 x17 x19).trans (congrArg (fun _hole => (op (op _hole x16) (op x16 (op x19 (op x17 x17))))) ((w_308 op h0 x18 x19 x17).symm)))

private lemma w_504 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op x18 (op (op x17 (op (op x18 x18) x17)) (op (op x18 x18) x19))) x16) (op x16 (op (op x18 x18) x19))) :=
  ((w_393 op h0 x16 (op (op x17 (op (op x18 x18) x17)) (op (op x18 x18) x19)) x18).trans (congrArg (fun _hole => (op (op (op x18 (op (op x17 (op (op x18 x18) x17)) (op (op x18 x18) x19))) x16) (op x16 _hole))) ((w_406 op h0 (op x18 x18) x17 x19).symm)))

private lemma w_506 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op x18 (op (op x17 x18) (op (op x18 x18) x19))) x16) (op x16 (op (op x18 x18) x19))) :=
  ((w_504 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op (op (op x18 (op _hole (op (op x18 x18) x19))) x16) (op x16 (op (op x18 x18) x19)))) (w_384 op h0 x17 x18)))

private lemma w_508 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op x18 x17) x16) (op x16 (op (op x17 x17) x19))) :=
  ((w_506 op h0 x16 x18 x17 x19).trans (congrArg (fun _hole => (op (op _hole x16) (op x16 (op (op x17 x17) x19)))) ((w_294 op h0 x18 x19 x17).symm)))

private lemma w_511 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op x18 (op (op x17 (op x17 (op x18 x18))) (op x19 (op x18 x18)))) x16) (op x16 (op x19 (op x18 x18)))) :=
  ((w_393 op h0 x16 (op (op x17 (op x17 (op x18 x18))) (op x19 (op x18 x18))) x18).trans (congrArg (fun _hole => (op (op (op x18 (op (op x17 (op x17 (op x18 x18))) (op x19 (op x18 x18)))) x16) (op x16 _hole))) ((w_402 op h0 x19 x17 (op x18 x18)).symm)))

private lemma w_513 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op x18 (op (op x18 x17) (op x19 (op x18 x18)))) x16) (op x16 (op x19 (op x18 x18)))) :=
  ((w_511 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op (op (op x18 (op _hole (op x19 (op x18 x18)))) x16) (op x16 (op x19 (op x18 x18))))) ((w_376 op h0 x18 x17).symm)))

private lemma w_515 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op x18 x17) x16) (op x16 (op x19 (op x18 x18)))) :=
  ((w_513 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op (op _hole x16) (op x16 (op x19 (op x18 x18))))) ((w_310 op h0 x18 x19 x17).symm)))

private lemma w_518 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 (op (op x17 (op (op x18 x18) x17)) (op x19 (op x18 x18))))) (op (op x19 (op x18 x18)) x16)) :=
  ((w_396 op h0 x16 (op (op x17 (op (op x18 x18) x17)) (op x19 (op x18 x18))) x18).trans (congrArg (fun _hole => (op (op x16 (op x18 (op (op x17 (op (op x18 x18) x17)) (op x19 (op x18 x18))))) (op _hole x16))) ((w_404 op h0 x19 x17 (op x18 x18)).symm)))

private lemma w_520 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 (op (op x17 x18) (op x19 (op x18 x18))))) (op (op x19 (op x18 x18)) x16)) :=
  ((w_518 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op (op x16 (op x18 (op _hole (op x19 (op x18 x18))))) (op (op x19 (op x18 x18)) x16))) (w_384 op h0 x17 x18)))

private lemma w_522 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 x17)) (op (op x19 (op x17 x17)) x16)) :=
  ((w_520 op h0 x16 x18 x17 x19).trans (congrArg (fun _hole => (op (op x16 _hole) (op (op x19 (op x17 x17)) x16))) ((w_308 op h0 x18 x19 x17).symm)))

private lemma w_532 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op (op x16 (op x18 (op x17 x16))) x17) x16) = (op x16 x16) :=
  ((w_364 op h0 (op x16 (op x18 (op x17 x16))) x16 x17).trans (congrArg (fun _hole => (op x16 _hole)) ((w_411 op h0 x16 x17 x18 (op x16 (op x18 (op x17 x16)))).symm)))

private lemma w_534 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x16 (op x18 (op x17 x16))) x17)) = (op x16 x16) :=
  ((w_266 op h0 (op (op x16 (op x18 (op x17 x16))) x17) x16).symm.trans (w_532 op h0 x16 x17 x18))

private lemma w_536 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 (op x16 (op x17 (op x18 x16))))) = (op x16 x16) :=
  ((congrArg (fun _hole => (op x16 _hole)) (w_266 op h0 (op x16 (op x17 (op x18 x16))) x18)).symm.trans (w_534 op h0 x16 x18 x17))

private lemma w_539 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 (op x17 (op x16 x18)))) = (op x16 (op x18 x18)) :=
  ((w_368 op h0 x16 (op x17 (op x16 x18)) x18).trans (congrArg (fun _hole => (op x16 _hole)) (w_536 op h0 x18 x17 x16)))

private lemma w_541 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x18)) = (op x16 (op x18 (op (op x16 x18) x17))) :=
  (((w_539 op h0 x16 x17 x18).symm).trans (congrArg (fun _hole => (op x16 (op x18 _hole))) (w_266 op h0 x17 (op x16 x18))))

private lemma w_543 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x18) (op x18 x18))) = (op x16 (op (op x18 x18) (op x17 (op x16 (op x18 x16))))) :=
  (((w_539 op h0 x16 x17 (op x18 x18)).symm).trans (congrArg (fun _hole => (op x16 (op (op x18 x18) (op x17 _hole)))) ((w_371 op h0 x16 x18).symm)))

private lemma w_545 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x18) = (op x16 (op (op x18 x18) (op x17 (op x16 (op x18 x16))))) :=
  ((congrArg (fun _hole => (op x16 _hole)) (w_140 op h0 x18)).symm.trans (w_543 op h0 x16 x17 x18))

private lemma w_546 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x18)) = (op x16 (op x18 (op (op x18 x16) x17))) :=
  ((w_541 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x16 (op x18 (op _hole x17)))) (w_266 op h0 x16 x18)))

private lemma w_554 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x16 (op x18 x17)) (op x17 x17))) = (op x16 x16) :=
  ((w_368 op h0 x16 (op x17 x17) (op x16 (op x18 x17))).trans (congrArg (fun _hole => (op x16 _hole)) ((w_494 op h0 x16 x17 x18 (op x16 (op x18 x17))).symm)))

private lemma w_557 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x16) = (op x16 (op (op x16 (op x18 (op x18 x17))) (op (op x17 x17) (op x17 x17)))) :=
  (((w_554 op h0 x16 (op x17 x17) x18).symm).trans (congrArg (fun _hole => (op x16 (op (op x16 _hole) (op (op x17 x17) (op x17 x17))))) (w_373 op h0 x18 x17)))

private lemma w_559 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x16) = (op x16 (op (op x16 (op x18 (op x18 x17))) x17)) :=
  ((w_557 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x16 (op (op x16 (op x18 (op x18 x17))) _hole))) (w_140 op h0 x17)))

private lemma w_561 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x16) = (op x16 (op x18 (op x16 (op x17 (op x17 x18))))) :=
  ((w_559 op h0 x16 x18 x17).trans (congrArg (fun _hole => (op x16 _hole)) (w_266 op h0 (op x16 (op x17 (op x17 x18))) x18)))

private lemma w_564 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x16) = (op x16 (op x18 (op x18 (op x17 (op x16 x17))))) :=
  ((w_561 op h0 x16 x18 (op x17 (op x16 x17))).trans ((w_406 op h0 x16 x17 (op x18 (op x18 (op x17 (op x16 x17))))).symm))

private lemma w_567 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 (op x17 (op x17 x16)))) = (op x16 (op x18 x18)) :=
  ((w_368 op h0 x16 (op x17 (op x17 x16)) x18).trans (congrArg (fun _hole => (op x16 _hole)) ((w_561 op h0 x18 x17 x16).symm)))

private lemma w_573 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x16) = (op x16 (op (op x18 (op x17 (op x18 x16))) x18)) :=
  ((w_564 op h0 x16 x18 (op x18 (op x17 (op x18 x16)))).trans (congrArg (fun _hole => (op x16 (op (op x18 (op x17 (op x18 x16))) _hole))) ((w_424 op h0 x18 x16 x17 x18).symm)))

private lemma w_576 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x16) = (op x16 (op (op x18 (op x17 (op x16 x18))) x18)) :=
  ((w_564 op h0 x16 x18 (op x18 (op x17 (op x16 x18)))).trans (congrArg (fun _hole => (op x16 (op (op x18 (op x17 (op x16 x18))) _hole))) ((w_416 op h0 x18 x16 x17 x18).symm)))

private lemma w_579 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x16) (op x16 x16)) = (op (op x16 x16) (op x18 (op x18 (op x17 x16)))) :=
  ((w_564 op h0 (op x16 x16) x17 x18).trans (congrArg (fun _hole => (op (op x16 x16) (op x18 (op x18 _hole)))) (w_384 op h0 x17 x16)))

private lemma w_581 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x16 x16) (op x18 (op x18 (op x17 x16)))) :=
  ((w_140 op h0 x16).symm.trans (w_579 op h0 x16 x17 x18))

private lemma w_583 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    x16 = (op (op x16 x16) (op x18 (op (op x17 x16) x18))) :=
  ((w_581 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op (op x16 x16) (op x18 _hole))) (w_266 op h0 x18 (op x17 x16))))

private lemma w_586 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 (op x18 x17))) = (op (op (op x16 (op x16 (op x18 x17))) x17) x17) :=
  ((w_281 op h0 (op x16 (op x16 (op x18 x17))) x17 x17).trans (congrArg (fun _hole => (op (op (op x16 (op x16 (op x18 x17))) x17) _hole)) ((w_581 op h0 x17 x18 x16).symm)))

private lemma w_589 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 x16) (op (op x18 (op x17 (op x18 (op x19 x16)))) x18)) :=
  ((w_583 op h0 x16 x18 (op x18 (op x17 (op x18 (op x19 x16))))).trans (congrArg (fun _hole => (op (op x16 x16) (op (op x18 (op x17 (op x18 (op x19 x16)))) _hole))) ((w_348 op h0 x18 x17 x16 x19).symm)))

private lemma w_592 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x17) x16)) = (op (op (op x16 (op (op x18 x17) x16)) x17) x17) :=
  ((w_281 op h0 (op x16 (op (op x18 x17) x16)) x17 x17).trans (congrArg (fun _hole => (op (op (op x16 (op (op x18 x17) x16)) x17) _hole)) ((w_583 op h0 x17 x18 x16).symm)))

private lemma w_596 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x16) = (op x16 (op x18 (op x18 (op x17 (op x18 x16))))) :=
  ((w_573 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x16 _hole)) (w_242 op h0 x18 (op x17 (op x18 x16)))))

private lemma w_598 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 x16) = (op x16 (op x18 (op x18 (op x17 (op x16 x18))))) :=
  ((w_576 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x16 _hole)) (w_242 op h0 x18 (op x17 (op x16 x18)))))

private lemma w_601 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op (op x16 x18) (op x16 x18)) (op (op x18 x18) x17)) = (op (op x19 (op x19 x19)) (op (op x16 x18) (op x16 x18))) :=
  ((w_471 op h0 (op (op (op x16 x18) (op x16 x18)) (op (op x18 x18) x17)) (op x16 x18) x19).trans (congrArg (fun _hole => (op (op x19 (op x19 x19)) _hole)) ((w_508 op h0 (op (op x16 x18) (op x16 x18)) x18 x16 x17).symm)))

private lemma w_603 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op (op x16 x18) (op x16 x18)) (op (op x18 x18) x17)) = (op x16 x18) :=
  ((w_601 op h0 x16 x17 x18 x16).trans ((w_456 op h0 (op x16 x18) x16).symm))

private lemma w_606 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op (op x16 x18) (op x16 x18)) (op x17 (op x16 x16))) = (op (op x19 (op x19 x19)) (op (op x16 x18) (op x16 x18))) :=
  ((w_471 op h0 (op (op (op x16 x18) (op x16 x18)) (op x17 (op x16 x16))) (op x16 x18) x19).trans (congrArg (fun _hole => (op (op x19 (op x19 x19)) _hole)) ((w_515 op h0 (op (op x16 x18) (op x16 x18)) x18 x16 x17).symm)))

private lemma w_608 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op (op x16 x18) (op x16 x18)) (op x17 (op x16 x16))) = (op x16 x18) :=
  ((w_606 op h0 x16 x17 x18 x16).trans ((w_456 op h0 (op x16 x18) x16).symm))

private lemma w_611 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 (op x18 (op x17 x19))) (op (op x19 x17) x16)) :=
  ((w_522 op h0 x16 (op x17 x19) x18 x17).trans (congrArg (fun _hole => (op (op x16 (op x18 (op x17 x19))) (op _hole x16))) ((w_279 op h0 x19 x17 x17).symm)))

private lemma w_617 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op (op x18 x17) x16) (op x16 (op x19 (op x17 x18)))) :=
  ((w_611 op h0 x16 x17 x19 x18).trans (w_266 op h0 (op x16 (op x19 (op x17 x18))) (op (op x18 x17) x16)))

private lemma w_620 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op (op (op x17 x18) (op x16 (op x18 x17))) (op x18 x17)) :=
  ((w_617 op h0 (op x16 (op x18 x17)) x18 x17 (op x18 x17)).trans (congrArg (fun _hole => (op (op (op x17 x18) (op x16 (op x18 x17))) _hole)) (w_201 op h0 x16 (op x18 x17))))

private lemma w_623 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 (op (op x18 x17) (op x17 x18)))) = (op (op x17 x18) x16) :=
  ((w_452 op h0 x16 (op x17 x18) (op (op x18 x17) (op x17 x18))).trans (congrArg (fun _hole => (op _hole x16)) ((w_617 op h0 (op x17 x18) x17 x18 (op x17 x18)).symm)))

private lemma w_626 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) x17) = (op x17 (op (op (op x18 x16) (op x16 x18)) x17)) :=
  (((w_623 op h0 x17 x16 x18).symm).trans (congrArg (fun _hole => (op x17 _hole)) (w_266 op h0 x17 (op (op x18 x16) (op x16 x18)))))

private lemma w_627 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) x17) = (op x17 (op (op (op x18 x16) (op x18 x16)) x17)) :=
  ((w_626 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x17 (op (op (op x18 x16) _hole) x17))) (w_266 op h0 x16 x18)))

private lemma w_629 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) x17) = (op x17 (op x18 x16)) :=
  ((w_627 op h0 x16 x17 x18).trans (w_384 op h0 x17 (op x18 x16)))

private lemma w_632 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 (op x18 x18)) x17)) = (op (op x17 x17) x16) :=
  (((w_629 op h0 x17 x16 (op x18 (op x18 x18))).symm).trans (congrArg (fun _hole => (op _hole x16)) (w_441 op h0 x17 x18)))

private lemma w_638 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x17) x17)) = (op (op (op x18 x18) x17) x16) :=
  (((w_629 op h0 x17 x16 (op x18 x17)).symm).trans (congrArg (fun _hole => (op _hole x16)) (w_381 op h0 x17 x18)))

private lemma w_641 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x17) x17)) = (op (op x17 (op x18 x18)) x16) :=
  (((w_629 op h0 x17 x16 (op x18 x17)).symm).trans (congrArg (fun _hole => (op _hole x16)) (w_371 op h0 x17 x18)))

private lemma w_644 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x18) x17)) = (op (op x17 (op x18 x17)) x16) :=
  (((w_629 op h0 x17 x16 (op x18 x18)).symm).trans (congrArg (fun _hole => (op _hole x16)) ((w_371 op h0 x17 x18).symm)))

private lemma w_647 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 (op x17 x17))) = (op (op x18 (op x17 x18)) x16) :=
  (((w_629 op h0 (op x17 x17) x16 x18).symm).trans (congrArg (fun _hole => (op _hole x16)) ((w_381 op h0 x18 x17).symm)))

private lemma w_650 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op (op x18 x17) (op (op x16 x16) (op x17 x18))) :=
  ((w_376 op h0 x16 (op x18 x17)).trans (congrArg (fun _hole => (op (op x18 x17) _hole)) (w_629 op h0 x18 (op x16 x16) x17)))

private lemma w_652 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x18) x17) = (op (op x16 x18) (op (op x17 (op x18 x16)) (op x17 x19))) :=
  ((w_342 op h0 (op x16 x18) x19 x17).trans (congrArg (fun _hole => (op (op x16 x18) (op _hole (op x17 x19)))) (w_629 op h0 x16 x17 x18)))

private lemma w_655 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 (op x18 x17)) x19) = (op x19 (op x16 (op x17 x18))) :=
  ((w_629 op h0 x16 x19 (op x18 x17)).trans (congrArg (fun _hole => (op x19 _hole)) (w_629 op h0 x18 x16 x17)))

private lemma w_658 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x18) (op x17 x19)) = (op (op x18 x16) (op x19 x17)) :=
  ((w_629 op h0 x16 (op x17 x19) x18).trans (w_629 op h0 x17 (op x18 x16) x19))

private lemma w_661 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op (op x16 x18) x17) x19) = (op x19 (op (op x18 x16) x17)) :=
  ((w_629 op h0 (op x16 x18) x19 x17).trans (congrArg (fun _hole => (op x19 _hole)) ((w_629 op h0 x18 x17 x16).symm)))

private lemma w_662 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 (op x17 (op x17 x16)))) = (op x16 (op x16 x18)) :=
  ((w_567 op h0 x16 x17 x18).trans (w_373 op h0 x16 x18))

private lemma w_665 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x16) (op (op x16 x16) (op (op x18 x16) x17))) = (op (op x16 x16) x17) :=
  (((w_662 op h0 (op x16 x16) x17 (op (op x18 x16) x17)).symm).trans (congrArg (fun _hole => (op (op x16 x16) _hole)) ((w_501 op h0 x17 x16 x18 x17).symm)))

private lemma w_668 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x16) (op (op x16 x16) (op (op x16 x18) x17))) = (op (op x16 x16) x17) :=
  (((w_662 op h0 (op x16 x16) x17 (op (op x16 x18) x17)).symm).trans (congrArg (fun _hole => (op (op x16 x16) _hole)) ((w_515 op h0 x17 x18 x16 x17).symm)))

private lemma w_670 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 x18)) = (op x16 (op (op (op x17 x16) x17) x18)) :=
  (((w_662 op h0 x16 x17 x18).symm).trans (congrArg (fun _hole => (op x16 _hole)) ((w_629 op h0 (op x17 x16) x18 x17).symm)))

private lemma w_672 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 x18)) = (op x16 (op (op x17 (op x17 x16)) x18)) :=
  (((w_662 op h0 x16 x17 x18).symm).trans (congrArg (fun _hole => (op x16 _hole)) (w_266 op h0 x18 (op x17 (op x17 x16)))))

private lemma w_674 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 x18)) = (op x16 (op x18 (op (op x16 x16) x17))) :=
  (((w_662 op h0 x16 x17 x18).symm).trans (congrArg (fun _hole => (op x16 (op x18 _hole))) ((w_387 op h0 x16 x17).symm)))

private lemma w_676 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 x18)) = (op x16 (op (op x17 (op x16 x17)) x18)) :=
  ((w_670 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x16 (op _hole x18))) (w_629 op h0 x17 x17 x16)))

private lemma w_678 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 x18)) = (op x16 (op (op (op x16 x16) x17) x18)) :=
  ((w_676 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x16 (op _hole x18))) (w_381 op h0 x17 x16)))

private lemma w_682 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 (op x18 x17))) = (op (op (op x17 x17) x18) x16) :=
  ((congrArg (fun _hole => (op x16 _hole)) (w_629 op h0 x17 x18 x18)).symm.trans (w_638 op h0 x16 x18 x17))

private lemma w_684 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 (op x18 x17))) = (op (op x18 (op x17 x17)) x16) :=
  ((congrArg (fun _hole => (op x16 _hole)) (w_629 op h0 x17 x18 x18)).symm.trans (w_641 op h0 x16 x18 x17))

private lemma w_687 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x18 (op x17 x19))) = (op (op (op x19 x17) x18) x16) :=
  (((w_655 op h0 x18 x17 x19 x16).symm).trans (congrArg (fun _hole => (op _hole x16)) (w_266 op h0 x18 (op x19 x17))))

private lemma w_689 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 (op x18 x17)) x19) = (op x19 (op (op x17 x18) x16)) :=
  ((w_655 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op x19 _hole)) (w_266 op h0 x16 (op x17 x18))))

private lemma w_693 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op x16 x18)) = (op (op x16 x18) (op x16 (op (op x17 x18) x16))) :=
  ((w_357 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op (op x16 x18) _hole)) (w_689 op h0 x16 x17 x18 x16)))

private lemma w_695 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op x16 x18)) = (op (op x16 x18) (op x16 (op (op x18 x17) x16))) :=
  ((w_359 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op (op x16 x18) _hole)) (w_689 op h0 x16 x18 x17 x16)))

private lemma w_697 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 (op x18 x17))) = (op x17 (op x17 (op (op x16 (op x18 x17)) x16))) :=
  ((w_586 op h0 x16 x17 x18).trans ((w_687 op h0 x17 (op x16 (op x18 x17)) x17 x16).symm))

private lemma w_699 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 (op x18 x17))) = (op x17 (op x17 (op x16 (op (op x17 x18) x16)))) :=
  ((w_697 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x17 (op x17 _hole))) (w_689 op h0 x16 x17 x18 x16)))

private lemma w_702 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x16 x18)) = (op x16 (op (op x17 (op x17 (op x19 (op x16 x16)))) x18)) :=
  ((w_678 op h0 x16 (op (op x16 x16) (op x17 (op (op (op x16 x16) x19) x17))) x18).trans (congrArg (fun _hole => (op x16 (op _hole x18))) ((w_699 op h0 x17 (op x16 x16) x19).symm)))

private lemma w_705 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x16 x18)) = (op x16 (op x18 (op x17 (op x17 (op x19 (op x16 x16)))))) :=
  ((w_674 op h0 x16 (op (op x16 x16) (op x17 (op (op (op x16 x16) x19) x17))) x18).trans (congrArg (fun _hole => (op x16 (op x18 _hole))) ((w_699 op h0 x17 (op x16 x16) x19).symm)))

private lemma w_710 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x17) x16)) = (op x17 (op x17 (op (op (op x18 x17) x16) x16))) :=
  ((w_592 op h0 x16 x17 x18).trans ((w_687 op h0 x17 (op (op x18 x17) x16) x17 x16).symm))

private lemma w_712 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x17) x16)) = (op x17 (op x17 (op x16 (op x16 (op x17 x18))))) :=
  ((w_710 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x17 (op x17 _hole))) ((w_687 op h0 x16 x17 x16 x18).symm)))

private lemma w_715 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op (op x18 (op x18 x18)) x17) (op x17 x19)) x16)) = (op (op x17 x19) (op (op x17 x19) (op x16 (op x16 x17)))) :=
  ((w_712 op h0 x16 (op x17 x19) (op (op x18 (op x18 x18)) x17)).trans (congrArg (fun _hole => (op (op x17 x19) (op (op x17 x19) (op x16 (op x16 _hole))))) ((w_469 op h0 x17 x18 x19).symm)))

private lemma w_717 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x16)) = (op (op x18 x17) (op (op x18 x17) (op x16 (op x16 x18)))) :=
  ((congrArg (fun _hole => (op x16 (op _hole x16))) ((w_459 op h0 x18 x17 x18).symm)).symm.trans (w_715 op h0 x16 x18 x18 x17))

private lemma w_724 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op (op x16 x18) x17)) = (op (op x18 x16) (op x17 (op x18 x16))) :=
  ((w_629 op h0 x16 (op (op x16 x18) x17) x18).trans ((w_687 op h0 (op x18 x16) x18 x17 x16).symm))

private lemma w_727 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x16) x18) = (op (op x16 x16) (op (op x18 x18) (op x17 x16))) :=
  ((w_545 op h0 (op x16 x16) (op (op x17 x16) (op x17 x16)) x18).trans (congrArg (fun _hole => (op (op x16 x16) (op (op x18 x18) _hole))) (w_603 op h0 x17 (op x18 (op x16 x16)) x16)))

private lemma w_729 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x16) x18) = (op (op x16 x16) (op (op x18 x18) (op x16 x17))) :=
  ((w_727 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op (op x16 x16) _hole)) (w_658 op h0 x18 x17 x18 x16)))

private lemma w_731 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x16) x18) = (op (op x16 x16) (op (op x17 x16) (op (op x17 x16) x18))) :=
  ((w_727 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op (op x16 x16) _hole)) (w_387 op h0 x18 (op x17 x16))))

private lemma w_734 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x18)) = (op (op (op x16 (op x18 x18)) (op x18 x17)) (op x18 x17)) :=
  ((w_281 op h0 (op x16 (op x18 x18)) (op x18 x17) (op x18 x17)).trans (congrArg (fun _hole => (op (op (op x16 (op x18 x18)) (op x18 x17)) _hole)) (w_608 op h0 x18 x16 x17)))

private lemma w_736 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op (op x16 x18) (op x18 (op x16 x18))) (op (op (op x17 x16) (op (op (op x17 x16) x18) (op x17 x16))) (op (op x16 x18) (op x19 (op (op x19 (op x16 x18)) x19))))) = (op (op x17 x16) (op (op (op x17 x16) x18) (op x17 x16))) :=
  (((w_687 op h0 (op (op x16 x18) (op x18 (op x16 x18))) (op x16 x18) (op (op x17 x16) (op (op (op x17 x16) x18) (op x17 x16))) (op x19 (op (op x19 (op x16 x18)) x19))).symm).symm.trans ((w_42 op h0 x17 x18 x16 x19).symm))

private lemma w_738 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18))) (op (op x18 x17) (op x19 (op (op x19 (op x18 x17)) x19)))) (op (op x18 x17) (op x17 x17))) = (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18))) :=
  (((w_647 op h0 (op (op (op x16 x18) (op (op (op x16 x18) x17) (op x16 x18))) (op (op x18 x17) (op x19 (op (op x19 (op x18 x17)) x19)))) x17 (op x18 x17)).symm).symm.trans (w_736 op h0 x18 x16 x17 x19))

private lemma w_740 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op (op x16 x18) (op x18 x18)) (op (op (op x16 x18) (op x17 (op (op x17 (op x16 x18)) x17))) (op (op (op (op x19 x16) x18) (op x19 x16)) (op x19 x16)))) = (op (op x19 x16) (op (op (op x19 x16) x18) (op x19 x16))) :=
  (((w_687 op h0 (op (op x16 x18) (op x18 x18)) (op (op (op x19 x16) x18) (op x19 x16)) (op (op x16 x18) (op x17 (op (op x17 (op x16 x18)) x17))) (op x19 x16)).symm).symm.trans (w_738 op h0 x19 x18 x16 x17))

private lemma w_742 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op x18 x16) (op x17 (op (op x17 (op x18 x16)) x17))) (op (op (op (op x19 x18) x16) (op x19 x18)) (op x19 x18)))) = (op (op x19 x18) (op (op (op x19 x18) x16) (op x19 x18))) :=
  ((congrArg (fun _hole => (op _hole (op (op (op x18 x16) (op x17 (op (op x17 (op x18 x16)) x17))) (op (op (op (op x19 x18) x16) (op x19 x18)) (op x19 x18))))) (w_201 op h0 x18 x16)).symm.trans (w_740 op h0 x18 x17 x16 x19))

private lemma w_744 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op x18 x16) (op x17 x17)) (op (op (op (op x19 x18) x16) (op x19 x18)) (op x19 x18)))) = (op (op x19 x18) (op (op (op x19 x18) x16) (op x19 x18))) :=
  ((congrArg (fun _hole => (op x16 (op _hole (op (op (op (op x19 x18) x16) (op x19 x18)) (op x19 x18))))) ((w_546 op h0 (op x18 x16) x17 x17).symm)).symm.trans (w_742 op h0 x16 x17 x18 x19))

private lemma w_746 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op x18 x16) (op x17 x17)) (op (op x19 x18) (op (op x19 x18) (op x16 (op x19 x18)))))) = (op (op x19 x18) (op (op (op x19 x18) x16) (op x19 x18))) :=
  ((congrArg (fun _hole => (op x16 (op (op (op x18 x16) (op x17 x17)) _hole))) ((w_687 op h0 (op x19 x18) x16 (op x19 x18) (op x19 x18)).symm)).symm.trans (w_744 op h0 x16 x17 x18 x19))

private lemma w_748 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op x18 x16) (op x17 x17)) (op x16 (op x19 x18)))) = (op (op x19 x18) (op (op (op x19 x18) x16) (op x19 x18))) :=
  ((congrArg (fun _hole => (op x16 (op (op (op x18 x16) (op x17 x17)) _hole))) (w_205 op h0 (op x19 x18) x16)).symm.trans (w_746 op h0 x16 x17 x18 x19))

private lemma w_750 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op (op x18 x17) (op (op (op x18 x17) x16) (op x18 x17))) :=
  (((w_316 op h0 x16 x17 x18 (op x17 x17)).symm).symm.trans (w_748 op h0 x16 x17 x17 x18))

private lemma w_752 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op (op x18 x17) (op (op x18 x17) (op x16 (op x17 x18)))) :=
  ((w_750 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op (op x18 x17) _hole)) ((w_687 op h0 (op x18 x17) x17 x16 x18).symm)))

private lemma w_754 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op (op x18 x17) (op (op x16 (op x18 x17)) (op x18 x17))) :=
  ((w_620 op h0 x16 x17 x18).trans ((w_687 op h0 (op x18 x17) x18 (op x16 (op x18 x17)) x17).symm))

private lemma w_756 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op (op x18 x17) (op (op x18 x17) (op (op x17 x18) x16))) :=
  ((w_754 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op (op x18 x17) _hole)) (w_689 op h0 x16 x17 x18 (op x18 x17))))

private lemma w_759 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x16) (op (op x18 (op x16 x17)) (op x18 x19))) = (op (op x16 x16) (op (op x16 x16) (op (op x17 x16) x18))) :=
  (((w_665 op h0 x16 (op (op x18 (op x16 x17)) (op x18 x19)) x17).symm).trans (congrArg (fun _hole => (op (op x16 x16) (op (op x16 x16) _hole))) ((w_652 op h0 x17 x18 x16 x19).symm)))

private lemma w_761 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x16) (op (op x18 (op x16 x17)) (op x18 x19))) = (op (op x16 x16) x18) :=
  ((w_759 op h0 x16 x17 x18 x19).trans (w_665 op h0 x16 x18 x17))

private lemma w_764 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x16) (op (op x18 (op x17 x16)) (op x18 x19))) = (op (op x16 x16) (op (op x16 x16) (op (op x16 x17) x18))) :=
  (((w_668 op h0 x16 (op (op x18 (op x17 x16)) (op x18 x19)) x17).symm).trans (congrArg (fun _hole => (op (op x16 x16) (op (op x16 x16) _hole))) ((w_652 op h0 x16 x18 x17 x19).symm)))

private lemma w_766 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x16) (op (op x18 (op x17 x16)) (op x18 x19))) = (op (op x16 x16) x18) :=
  ((w_764 op h0 x16 x17 x18 x19).trans (w_668 op h0 x16 x18 x17))

private lemma w_774 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x16 x18)) = (op x16 (op (op (op x17 (op (op x17 x16) x19)) x17) x18)) :=
  ((w_702 op h0 x16 (op x17 (op (op x17 x16) x19)) x18 x17).trans (congrArg (fun _hole => (op x16 (op (op (op x17 (op (op x17 x16) x19)) _hole) x18))) ((w_434 op h0 x17 x19 x16 x16).symm)))

private lemma w_780 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x16 x18)) = (op x16 (op x18 (op (op x17 (op (op x17 x16) x19)) x17))) :=
  ((w_705 op h0 x16 (op x17 (op (op x17 x16) x19)) x18 x17).trans (congrArg (fun _hole => (op x16 (op x18 (op (op x17 (op (op x17 x16) x19)) _hole)))) ((w_434 op h0 x17 x19 x16 x16).symm)))

private lemma w_782 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 (op (op x16 x18) x17)) (op (op x22 (op x22 x22)) (op (op x16 (op (op x16 x18) x17)) (op x16 (op (op x16 (op (op x16 x18) x17)) x16))))) = (op (op x16 x18) (op (op (op x16 x18) (op x16 (op (op x16 (op (op x16 x18) x17)) x16))) (op x16 x18))) :=
  ((w_482 op h0 (op x16 (op (op x16 x18) x17)) x22 (op (op x16 (op (op x16 x18) x17)) (op x16 (op (op x16 (op (op x16 x18) x17)) x16)))).symm.trans ((w_112 op h0 x16 x17 x18).symm))

private lemma w_784 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 (op (op x16 x18) x17)) (op x16 (op (op x16 (op (op x16 x18) x17)) x16))) = (op (op x16 x18) (op (op (op x16 x18) (op x16 (op (op x16 (op (op x16 x18) x17)) x16))) (op x16 x18))) :=
  (((w_467 op h0 (op x16 (op (op x16 x18) x17)) x16 (op x16 (op (op x16 (op (op x16 x18) x17)) x16))).symm).symm.trans (w_782 op h0 x16 x17 x18 x16))

private lemma w_786 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 (op (op x16 x18) x17)) (op x16 (op (op x16 x18) x17))) = (op (op x16 x18) (op (op (op x16 x18) (op x16 (op (op x16 (op (op x16 x18) x17)) x16))) (op x16 x18))) :=
  ((w_353 op h0 (op x16 (op (op x16 x18) x17)) x16).symm.trans (w_784 op h0 x16 x17 x18))

private lemma w_788 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op x22 x22)) (op x16 (op (op x16 x18) x17))) = (op (op x16 x18) (op (op (op x16 x18) (op x16 (op (op x16 (op (op x16 x18) x17)) x16))) (op x16 x18))) :=
  ((w_444 op h0 (op x16 (op (op x16 x18) x17)) x22).symm.trans (w_786 op h0 x16 x17 x18))

private lemma w_790 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op x22 x22)) (op x16 (op (op x16 x18) x17))) = (op (op x16 x18) (op (op x16 x18) (op (op x16 (op (op x16 (op (op x16 x18) x17)) x16)) (op x18 x16)))) :=
  ((w_788 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op (op x16 x18) _hole)) ((w_687 op h0 (op x16 x18) x18 (op x16 (op (op x16 (op (op x16 x18) x17)) x16)) x16).symm)))

private lemma w_792 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op x22 x22)) (op x16 (op (op x16 x18) x17))) = (op (op x16 (op (op x16 (op (op x16 x18) x17)) x16)) (op x16 x18)) :=
  ((w_790 op h0 x16 x17 x18 x22).trans ((w_752 op h0 (op x16 (op (op x16 (op (op x16 x18) x17)) x16)) x18 x16).symm))

private lemma w_794 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op x22 x22)) (op x16 (op (op x16 x18) x17))) = (op (op x16 x18) (op (op x16 (op x16 (op (op x16 x18) x17))) x16)) :=
  ((w_792 op h0 x16 x17 x18 x22).trans (w_689 op h0 x16 x16 (op x16 (op (op x16 x18) x17)) (op x16 x18)))

private lemma w_796 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op x22 x22)) (op x16 (op (op x16 x18) x17))) = (op (op x16 x18) (op x16 (op (op (op (op x16 x18) x17) x16) x16))) :=
  ((w_794 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op (op x16 x18) _hole)) (w_689 op h0 x16 (op (op x16 x18) x17) x16 x16)))

private lemma w_798 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op x22 x22)) (op x16 (op (op x16 x18) x17))) = (op (op x16 x18) (op x16 (op x16 (op x16 (op x17 (op x16 x18)))))) :=
  ((w_796 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op (op x16 x18) (op x16 _hole))) ((w_687 op h0 x16 x17 x16 (op x16 x18)).symm)))

private lemma w_800 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op x22 x22)) (op x16 (op (op x16 x18) x17))) = (op (op x16 x18) (op x16 (op x17 (op x16 x18)))) :=
  ((w_798 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op (op x16 x18) _hole)) (w_244 op h0 x16 (op x17 (op x16 x18)))))

private lemma w_802 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 x18) (op x16 (op (op x16 (op (op x18 x17) x16)) (op x16 x18)))) = (op (op x22 (op x22 x22)) (op x16 (op (op x16 x18) (op x16 x18)))) :=
  (((w_800 op h0 x16 (op x16 (op (op x18 x17) x16)) x18 x22).symm).trans (congrArg (fun _hole => (op (op x22 (op x22 x22)) (op x16 _hole))) ((w_695 op h0 x16 x17 x18).symm)))

private lemma w_804 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 (op (op x18 x17) x16)) (op x16 x18)) = (op (op x22 (op x22 x22)) (op x16 (op (op x16 x18) (op x16 x18)))) :=
  (((w_364 op h0 x16 (op x16 x18) (op (op x18 x17) x16)).symm).symm.trans (w_802 op h0 x16 x17 x18 x22))

private lemma w_806 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 (op (op x18 x17) x16)) (op x16 x18)) = (op (op x22 (op x22 x22)) (op x18 x16)) :=
  ((w_804 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op (op x22 (op x22 x22)) _hole)) ((w_279 op h0 x18 x16 x16).symm)))

private lemma w_808 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 x18) (op (op x16 (op x18 x17)) x16)) = (op (op x22 (op x22 x22)) (op x18 x16)) :=
  ((w_689 op h0 x16 x16 (op x18 x17) (op x16 x18)).symm.trans (w_806 op h0 x16 x17 x18 x22))

private lemma w_810 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 x18) (op x16 (op (op x17 x18) x16))) = (op (op x22 (op x22 x22)) (op x18 x16)) :=
  ((congrArg (fun _hole => (op (op x16 x18) _hole)) (w_689 op h0 x16 x17 x18 x16)).symm.trans (w_808 op h0 x16 x17 x18 x22))

private lemma w_812 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op (op x16 x18) (op x16 x18)) = (op (op x22 (op x22 x22)) (op x18 x16)) :=
  (((w_693 op h0 x16 x16 x18).symm).symm.trans (w_810 op h0 x16 x16 x18 x22))

private lemma w_814 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x18)) = (op (op x18 x17) (op (op x18 x17) (op (op x18 x18) x16))) :=
  ((w_734 op h0 x16 x17 x18).trans ((w_687 op h0 (op x18 x17) (op x18 x18) (op x18 x17) x16).symm))

private lemma w_816 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x16 x18)) = (op x16 (op (op x17 (op (op x19 (op x17 x16)) x17)) x18)) :=
  ((w_774 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op x16 (op _hole x18))) (w_689 op h0 x17 x19 (op x17 x16) x17)))

private lemma w_818 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x16 x18)) = (op x16 (op (op x17 (op x17 (op (op x16 x17) x19))) x18)) :=
  ((w_816 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op x16 (op (op x17 _hole) x18))) (w_689 op h0 x19 x16 x17 x17)))

private lemma w_824 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x16 x18)) = (op x16 (op x18 (op x17 (op (op x19 (op x17 x16)) x17)))) :=
  ((w_780 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op x16 (op x18 _hole))) (w_689 op h0 x17 x19 (op x17 x16) x17)))

private lemma w_826 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x16 x18)) = (op x16 (op x18 (op x17 (op x17 (op (op x16 x17) x19))))) :=
  ((w_824 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op x16 (op x18 (op x17 _hole)))) (w_689 op h0 x19 x16 x17 x17)))

private lemma w_829 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x16 (op x18 x18))) = (op x16 (op (op x18 x18) (op (op x16 (op x17 x18)) x19))) :=
  ((w_826 op h0 x16 (op x17 x18) (op x18 x18) x19).trans (congrArg (fun _hole => (op x16 _hole)) ((w_731 op h0 x18 x17 (op (op x16 (op x17 x18)) x19)).symm)))

private lemma w_831 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 x18) = (op x18 (op (op x16 x16) (op (op x18 (op x17 x16)) x19))) :=
  (((w_376 op h0 x16 x18).symm).symm.trans (w_829 op h0 x18 x17 x16 x19))

private lemma w_834 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 x18) = (op x18 (op (op x17 (op x18 (op x19 x16))) (op x16 x16))) :=
  ((w_831 op h0 x16 x19 x18 (op (op x17 (op x18 (op x19 x16))) (op x16 x16))).trans (congrArg (fun _hole => (op x18 _hole)) (w_227 op h0 (op x16 x16) x17 (op x18 (op x19 x16)))))

private lemma w_837 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 (op x18 x17)) x17) = (op x17 (op (op x18 x18) (op (op x16 (op x18 x17)) (op x16 (op x18 x17))))) :=
  ((w_834 op h0 (op x16 (op x18 x17)) x18 x17 x17).trans (congrArg (fun _hole => (op x17 (op _hole (op (op x16 (op x18 x17)) (op x16 (op x18 x17)))))) ((w_598 op h0 x18 x16 x17).symm)))

private lemma w_839 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 (op x18 x17)) x17) = (op x17 (op (op x18 x18) x16)) :=
  ((w_837 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x17 _hole)) (w_761 op h0 x18 x17 x16 (op x18 x17))))

private lemma w_842 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 (op x18 x17)) x18) = (op x18 (op (op x17 x17) (op (op x16 (op x18 x17)) (op x16 (op x18 x17))))) :=
  ((w_834 op h0 (op x16 (op x18 x17)) x17 x18 x18).trans (congrArg (fun _hole => (op x18 (op _hole (op (op x16 (op x18 x17)) (op x16 (op x18 x17)))))) ((w_596 op h0 x17 x16 x18).symm)))

private lemma w_844 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 (op x18 x17)) x18) = (op x18 (op (op x17 x17) x16)) :=
  ((w_842 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x18 _hole)) (w_766 op h0 x17 x18 x16 (op x18 x17))))

private lemma w_850 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x16 x18) x17)) = (op x16 (op (op x18 x18) x17)) :=
  ((w_689 op h0 x17 x16 x18 x16).symm.trans (w_839 op h0 x17 x16 x18))

private lemma w_853 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op (op x18 x18) (op x18 x18)) x17)) = (op x16 (op x17 (op x16 (op x16 x18)))) :=
  (((w_850 op h0 x16 x17 (op x18 x18)).symm).trans (congrArg (fun _hole => (op x16 _hole)) ((w_684 op h0 x17 x18 x16).symm)))

private lemma w_855 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op x16 (op x17 (op x16 (op x16 x18)))) :=
  ((congrArg (fun _hole => (op x16 (op _hole x17))) (w_140 op h0 x18)).symm.trans (w_853 op h0 x16 x17 x18))

private lemma w_862 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op (op x18 (op x18 x18)) x17) (op (op x18 (op x18 x18)) x17)) x19)) = (op x16 (op (op (op x17 x17) x16) x19)) :=
  (((w_850 op h0 x16 x19 (op (op x18 (op x18 x18)) x17)).symm).trans (congrArg (fun _hole => (op x16 (op _hole x19))) (w_632 op h0 x16 x17 x18)))

private lemma w_864 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op x16 (op (op (op x18 x18) x16) x17)) :=
  ((congrArg (fun _hole => (op x16 (op _hole x17))) ((w_462 op h0 x18 (op x18 (op x18 x18)) x18).symm)).symm.trans (w_862 op h0 x16 x18 x18 x17))

private lemma w_872 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op (op x18 (op x18 x18)) x17) (op (op x18 (op x18 x18)) x17)) x19)) = (op x16 (op (op x16 (op x16 x17)) x19)) :=
  (((w_850 op h0 x16 x19 (op (op x18 (op x18 x18)) x17)).symm).trans (congrArg (fun _hole => (op x16 (op _hole x19))) ((w_480 op h0 x16 x18 x17).symm)))

private lemma w_874 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op x16 (op (op x16 (op x16 x18)) x17)) :=
  ((congrArg (fun _hole => (op x16 (op _hole x17))) ((w_462 op h0 x18 (op x18 (op x18 x18)) x18).symm)).symm.trans (w_872 op h0 x16 x18 x18 x17))

private lemma w_875 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) x17) = (op x17 (op x16 (op (op x18 x18) x17))) :=
  ((w_364 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x17 _hole)) (w_850 op h0 x16 x17 x18)))

private lemma w_876 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x16 x18) x17)) = (op (op x17 (op x18 x17)) x16) :=
  ((w_850 op h0 x16 x17 x18).trans (w_644 op h0 x16 x17 x18))

private lemma w_878 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x16 x18) x17)) = (op x16 (op x17 (op x17 x18))) :=
  ((w_850 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x16 _hole)) (w_387 op h0 x18 x17)))

private lemma w_880 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x16 x18) x17)) = (op x16 (op x17 (op x18 x17))) :=
  ((w_850 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x16 _hole)) ((w_381 op h0 x17 x18).symm)))

private lemma w_887 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x18 x17)) = (op x16 (op x17 (op (op (op x19 (op x19 x19)) x18) x16))) :=
  ((w_855 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x16 (op x17 _hole))) (w_476 op h0 x16 x19 x18)))

private lemma w_890 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op (op x16 x16) x18) x17) x19)) = (op x16 (op x19 (op x16 (op x16 (op x16 x17))))) :=
  ((w_855 op h0 x16 x19 (op (op (op x16 x16) x18) x17)).trans (congrArg (fun _hole => (op x16 (op x19 (op x16 _hole)))) ((w_678 op h0 x16 x18 x17).symm)))

private lemma w_892 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op (op x16 x16) x18) x17) x19)) = (op x16 (op (op x16 x17) x19)) :=
  ((w_890 op h0 x16 x17 x18 x19).trans ((w_855 op h0 x16 x19 (op x16 x17)).symm))

private lemma w_894 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 (op (op x16 x18) x17)) x19)) = (op x16 (op x19 (op x16 (op x16 (op x18 x18))))) :=
  ((w_855 op h0 x16 x19 (op x18 (op (op x16 x18) x17))).trans (congrArg (fun _hole => (op x16 (op x19 (op x16 _hole)))) ((w_541 op h0 x16 x17 x18).symm)))

private lemma w_896 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 (op (op x16 x18) x17)) x19)) = (op x16 (op (op x18 x18) x19)) :=
  ((w_894 op h0 x16 x17 x18 x19).trans ((w_855 op h0 x16 x19 (op x18 x18)).symm))

private lemma w_899 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op x18 x17) (op x16 x18)) x19)) = (op x16 (op x19 (op x16 (op x16 x18)))) :=
  ((w_855 op h0 x16 x19 (op (op x18 x17) (op x16 x18))).trans (congrArg (fun _hole => (op x16 (op x19 (op x16 _hole)))) ((w_335 op h0 x16 x17 x18).symm)))

private lemma w_901 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op x18 x17) (op x16 x18)) x19)) = (op x16 (op x18 x19)) :=
  ((w_899 op h0 x16 x17 x18 x19).trans ((w_855 op h0 x16 x19 x18).symm))

private lemma w_903 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op x16 x18) (op x17 x18)) x19)) = (op x16 (op x19 (op x16 (op x16 x18)))) :=
  ((w_855 op h0 x16 x19 (op (op x16 x18) (op x17 x18))).trans (congrArg (fun _hole => (op x16 (op x19 (op x16 _hole)))) ((w_344 op h0 x16 x17 x18).symm)))

private lemma w_905 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op x16 x18) (op x17 x18)) x19)) = (op x16 (op x18 x19)) :=
  ((w_903 op h0 x16 x17 x18 x19).trans ((w_855 op h0 x16 x19 x18).symm))

private lemma w_908 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 (op x16 (op x16 x17))) x19)) = (op x16 (op x19 (op x16 (op x16 (op x17 x18))))) :=
  ((w_855 op h0 x16 x19 (op x18 (op x16 (op x16 x17)))).trans (congrArg (fun _hole => (op x16 (op x19 (op x16 _hole)))) ((w_855 op h0 x16 x18 x17).symm)))

private lemma w_910 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 (op x16 (op x16 x17))) x19)) = (op x16 (op (op x17 x18) x19)) :=
  ((w_908 op h0 x16 x17 x18 x19).trans ((w_855 op h0 x16 x19 (op x17 x18)).symm))

private lemma w_912 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op (op x18 x18) x16) x17) x19)) = (op x16 (op x19 (op x16 (op x16 (op x18 x17))))) :=
  ((w_855 op h0 x16 x19 (op (op (op x18 x18) x16) x17)).trans (congrArg (fun _hole => (op x16 (op x19 (op x16 _hole)))) ((w_864 op h0 x16 x17 x18).symm)))

private lemma w_914 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op (op (op x18 x18) x16) x17) x19)) = (op x16 (op (op x18 x17) x19)) :=
  ((w_912 op h0 x16 x17 x18 x19).trans ((w_855 op h0 x16 x19 (op x18 x17)).symm))

private lemma w_917 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op x17 (op x16 x18))) = (op (op x18 x16) (op (op x18 x16) (op (op x16 x18) (op (op x16 x18) x17)))) :=
  ((w_874 op h0 (op x16 x18) (op x16 x18) x17).trans ((w_724 op h0 x18 (op (op x16 x18) (op (op x16 x18) x17)) x16).symm))

private lemma w_919 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op x17 (op x16 x18))) = (op (op (op x16 x18) x17) (op x18 x16)) :=
  ((w_917 op h0 x16 x17 x18).trans ((w_756 op h0 (op (op x16 x18) x17) x16 x18).symm))

private lemma w_926 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 (op x16 x18)) x17) = (op x17 (op x16 (op x18 x17))) :=
  ((w_364 op h0 x16 x17 (op x16 x18)).trans (congrArg (fun _hole => (op x17 _hole)) ((w_874 op h0 x16 x17 x18).symm)))

private lemma w_928 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op x17 (op x16 x18))) = (op (op x18 x16) (op x17 (op x18 x16))) :=
  ((w_919 op h0 x16 x17 x18).trans ((w_687 op h0 (op x18 x16) x18 x17 x16).symm))

private lemma w_931 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x18 (op (op x17 x17) x16))) = (op (op (op (op x18 x19) (op x16 x18)) x17) x16) :=
  (((w_901 op h0 x16 x19 x18 (op (op x17 x17) x16)).symm).trans ((w_875 op h0 (op (op x18 x19) (op x16 x18)) x16 x17).symm))

private lemma w_933 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x18) x17) = (op (op (op (op x16 x19) (op x17 x16)) x18) x17) :=
  (((w_875 op h0 x16 x17 x18).symm).symm.trans (w_931 op h0 x17 x18 x16 x19))

private lemma w_936 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op x16 (op x17 (op (op x16 x18) x17))) :=
  (((w_901 op h0 x16 (op x18 x18) x18 x17).symm).trans (congrArg (fun _hole => (op x16 _hole)) ((w_478 op h0 x17 x18 (op x16 x18)).symm)))

private lemma w_939 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x18 x17)) = (op x16 (op x17 (op x17 (op x16 x18)))) :=
  (((w_901 op h0 x16 (op x18 x18) x18 x17).symm).trans (congrArg (fun _hole => (op x16 _hole)) ((w_476 op h0 x17 x18 (op x16 x18)).symm)))

private lemma w_949 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 (op (op x16 x17) x18)) x19)) = (op x16 (op x19 (op (op x16 (op x17 x18)) x19))) :=
  ((w_936 op h0 x16 x19 (op x18 (op (op x16 x17) x18))).trans (congrArg (fun _hole => (op x16 (op x19 (op _hole x19)))) ((w_936 op h0 x16 x18 x17).symm)))

private lemma w_951 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 (op (op x16 x17) x18)) x19)) = (op x16 (op (op x17 x18) x19)) :=
  ((w_949 op h0 x16 x17 x18 x19).trans ((w_936 op h0 x16 x19 (op x17 x18)).symm))

private lemma w_954 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 (op x18 (op x16 x17))) x19)) = (op x16 (op x19 (op x19 (op x16 (op x17 x18))))) :=
  ((w_939 op h0 x16 x19 (op x18 (op x18 (op x16 x17)))).trans (congrArg (fun _hole => (op x16 (op x19 (op x19 _hole)))) ((w_939 op h0 x16 x18 x17).symm)))

private lemma w_956 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 (op x18 (op x16 x17))) x19)) = (op x16 (op (op x17 x18) x19)) :=
  ((w_954 op h0 x16 x17 x18 x19).trans ((w_939 op h0 x16 x19 (op x17 x18)).symm))

private lemma w_959 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x18 x17)) = (op x16 (op x17 (op (op x19 x18) (op x18 x16)))) :=
  (((w_905 op h0 x16 x19 x18 x17).symm).trans (congrArg (fun _hole => (op x16 _hole)) ((w_687 op h0 x17 x18 (op x19 x18) x16).symm)))

private lemma w_961 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 (op (op (op (op x18 (op (op x18 x17) x18)) x19) x17) (op x17 x17))) (op (op (op x18 (op (op x18 x17) x18)) x17) (op (op (op (op x18 (op (op x18 x17) x18)) x17) x16) (op (op x18 (op (op x18 x17) x18)) x17)))) = x16 :=
  ((congrArg (fun _hole => (op _hole (op (op (op x18 (op (op x18 x17) x18)) x17) (op (op (op (op x18 (op (op x18 x17) x18)) x17) x16) (op (op x18 (op (op x18 x17) x18)) x17))))) ((w_647 op h0 x16 x17 (op (op (op x18 (op (op x18 x17) x18)) x19) x17)).symm)).symm.trans ((w_17 op h0 x16 x17 x18 x19).symm))

private lemma w_963 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op (op (op x17 (op (op x17 x18) x17)) x18) (op (op (op (op x17 (op (op x17 x18) x17)) x18) x16) (op (op x17 (op (op x17 x18) x17)) x18)))) = x16 :=
  ((congrArg (fun _hole => (op (op x16 _hole) (op (op (op x17 (op (op x17 x18) x17)) x18) (op (op (op (op x17 (op (op x17 x18) x17)) x18) x16) (op (op x17 (op (op x17 x18) x17)) x18))))) (w_201 op h0 (op (op x17 (op (op x17 x18) x17)) x16) x18)).symm.trans (w_961 op h0 x16 x18 x17 x16))

private lemma w_965 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op (op x18 (op x17 (op (op x17 x18) x17))) (op (op (op (op x17 (op (op x17 x18) x17)) x18) x16) (op x18 (op x17 (op (op x17 x18) x17)))))) = x16 :=
  ((congrArg (fun _hole => (op (op x16 x18) _hole)) (w_928 op h0 (op x17 (op (op x17 x18) x17)) (op (op (op x17 (op (op x17 x18) x17)) x18) x16) x18)).symm.trans (w_963 op h0 x16 x17 x18))

private lemma w_967 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 x18) (op (op x18 (op x17 (op (op x17 x18) x17))) (op (op x22 (op x22 x22)) (op (op (op x17 (op (op x17 x18) x17)) x18) x16)))) = x16 :=
  ((congrArg (fun _hole => (op (op x16 x18) _hole)) (w_482 op h0 (op x18 (op x17 (op (op x17 x18) x17))) x22 (op (op (op x17 (op (op x17 x18) x17)) x18) x16))).symm.trans (w_965 op h0 x16 x17 x18))

private lemma w_969 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 x18) (op (op x18 (op x17 x17)) (op (op x22 (op x22 x22)) (op (op (op x17 (op (op x17 x18) x17)) x18) x16)))) = x16 :=
  ((congrArg (fun _hole => (op (op x16 x18) (op _hole (op (op x22 (op x22 x22)) (op (op (op x17 (op (op x17 x18) x17)) x18) x16))))) ((w_546 op h0 x18 x17 x17).symm)).symm.trans (w_967 op h0 x16 x17 x18 x22))

private lemma w_971 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 x18) (op (op x18 (op x17 x17)) (op (op x22 (op x22 x22)) (op (op x18 (op (op x17 (op x17 x18)) x17)) x16)))) = x16 :=
  ((congrArg (fun _hole => (op (op x16 x18) (op (op x18 (op x17 x17)) (op (op x22 (op x22 x22)) (op _hole x16))))) (w_689 op h0 x17 x17 (op x17 x18) x18)).symm.trans (w_969 op h0 x16 x17 x18 x22))

private lemma w_973 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 x18) (op (op x18 (op x17 x17)) (op (op x22 (op x22 x22)) (op (op x18 (op x18 x17)) x16)))) = x16 :=
  ((congrArg (fun _hole => (op (op x16 x18) (op (op x18 (op x17 x17)) (op (op x22 (op x22 x22)) (op _hole x16))))) ((w_672 op h0 x18 x17 x17).symm)).symm.trans (w_971 op h0 x16 x17 x18 x22))

private lemma w_976 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x22 : α) :
    (op x16 (op (op x18 x17) (op x18 x17))) = (op x18 (op (op (op x18 x17) (op (op x17 (op x19 x19)) (op (op x22 (op x22 x22)) (op (op x17 (op x17 x19)) x18)))) (op (op (op x18 x17) (op x18 x17)) x16))) :=
  ((w_814 op h0 x16 (op (op x17 (op x19 x19)) (op (op x22 (op x22 x22)) (op (op x17 (op x17 x19)) x18))) (op x18 x17)).trans (congrArg (fun _hole => (op _hole (op (op (op x18 x17) (op (op x17 (op x19 x19)) (op (op x22 (op x22 x22)) (op (op x17 (op x17 x19)) x18)))) (op (op (op x18 x17) (op x18 x17)) x16)))) (w_973 op h0 x18 x19 x17 x22)))

private lemma w_978 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x17) (op x18 x17))) = (op x18 (op x18 (op (op (op x18 x17) (op x18 x17)) x16))) :=
  ((w_976 op h0 x16 x17 x18 x16 x16).trans (congrArg (fun _hole => (op x18 (op _hole (op (op (op x18 x17) (op x18 x17)) x16)))) (w_973 op h0 x18 x16 x17 x16)))

private lemma w_980 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x17) (op x18 x17))) = (op x18 (op x18 (op x17 x16))) :=
  ((w_978 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x18 _hole)) (w_905 op h0 x18 x18 x17 x16)))

private lemma w_983 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 (op x18 x17))) = (op (op (op x16 x18) (op x18 x16)) x17) :=
  (((w_980 op h0 x17 x18 x16).symm).trans ((w_655 op h0 (op x16 x18) x16 x18 x17).symm))

private lemma w_986 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 (op x18 x17))) = (op (op (op x18 x16) (op x16 x18)) x17) :=
  (((w_980 op h0 x17 x18 x16).symm).trans ((w_661 op h0 x18 (op x16 x18) x16 x17).symm))

private lemma w_989 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 (op x18 x17))) = (op (op (op x16 x18) (op x16 x18)) x17) :=
  (((w_980 op h0 x17 x18 x16).symm).trans (w_266 op h0 x17 (op (op x16 x18) (op x16 x18))))

private lemma w_991 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 (op x18 x17))) = (op x18 (op x18 (op x16 x17))) :=
  ((w_986 op h0 x16 x17 x18).trans ((w_983 op h0 x18 x17 x16).symm))

private lemma w_994 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 (op x18 x17))) = (op x18 (op (op x17 x16) x18)) :=
  ((w_991 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op x18 _hole)) ((w_629 op h0 x17 x18 x16).symm)))

private lemma w_996 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 x18) x17) = (op x17 (op x18 (op (op x17 x16) (op x16 x19)))) :=
  ((w_933 op h0 x16 x17 x18 x19).trans ((w_687 op h0 x17 (op x17 x16) x18 (op x16 x19)).symm))

private lemma w_998 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x16) x17)) = (op x16 (op (op x18 x18) x17)) :=
  ((w_689 op h0 x17 x18 x16 x16).symm.trans (w_844 op h0 x17 x18 x16))

private lemma w_1001 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x18) (op (op x17 x17) x16))) = (op (op (op x18 x16) x17) x16) :=
  (((w_998 op h0 x16 (op (op x17 x17) x16) x18).symm).trans ((w_875 op h0 (op x18 x16) x16 x17).symm))

private lemma w_1003 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op (op x16 x16) x18) x17) = (op (op (op x16 x17) x18) x17) :=
  (((w_875 op h0 (op x16 x16) x17 x18).symm).symm.trans (w_1001 op h0 x17 x18 x16))

private lemma w_1013 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 (op (op (op (op x18 x18) x17) x19) x16)) x18) = (op x18 (op (op x18 (op x18 x19)) x16)) :=
  (((w_876 op h0 x18 x16 (op (op (op x18 x18) x17) x19)).symm).trans (congrArg (fun _hole => (op x18 (op _hole x16))) ((w_678 op h0 x18 x17 x19).symm)))

private lemma w_1015 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op x16 (op (op (op (op x18 x18) x17) x19) x16)) x18) = (op x18 (op x19 x16)) :=
  ((w_1013 op h0 x16 x17 x18 x19).trans ((w_874 op h0 x18 x16 x19).symm))

private lemma w_1022 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 : α) :
    (op (op x16 (op x18 (op (op x18 x16) x18))) (op (op x16 (op (op x16 (op (op x18 (op (op x18 x16) x18)) x16)) x16)) (op x16 (op x18 (op (op x18 x16) x18))))) = (op x16 (op (op x16 (op (op x18 (op (op x18 x16) x18)) x16)) x16)) :=
  ((w_724 op h0 (op x18 (op (op x18 x16) x18)) (op x16 (op (op x16 (op (op x18 (op (op x18 x16) x18)) x16)) x16)) x16).symm.trans (w_156 op h0 (op (op x18 (op (op x18 x16) x18)) x16) x16))

private lemma w_1024 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op (op x16 (op x18 (op (op x18 x16) x18))) (op (op x22 (op x22 x22)) (op x16 (op (op x16 (op (op x18 (op (op x18 x16) x18)) x16)) x16)))) = (op x16 (op (op x16 (op (op x18 (op (op x18 x16) x18)) x16)) x16)) :=
  ((w_482 op h0 (op x16 (op x18 (op (op x18 x16) x18))) x22 (op x16 (op (op x16 (op (op x18 (op (op x18 x16) x18)) x16)) x16))).symm.trans (w_1022 op h0 x16 x18))

private lemma w_1026 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op (op x16 (op x18 x18)) (op (op x22 (op x22 x22)) (op x16 (op (op x16 (op (op x18 (op (op x18 x16) x18)) x16)) x16)))) = (op x16 (op (op x16 (op (op x18 (op (op x18 x16) x18)) x16)) x16)) :=
  ((congrArg (fun _hole => (op _hole (op (op x22 (op x22 x22)) (op x16 (op (op x16 (op (op x18 (op (op x18 x16) x18)) x16)) x16))))) ((w_546 op h0 x16 x18 x18).symm)).symm.trans (w_1024 op h0 x16 x18 x22))

private lemma w_1028 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op (op x16 (op x18 x18)) (op (op x22 (op x22 x22)) (op x16 (op (op x18 (op (op x18 x16) x18)) x16)))) = (op x16 (op (op x16 (op (op x18 (op (op x18 x16) x18)) x16)) x16)) :=
  ((congrArg (fun _hole => (op (op x16 (op x18 x18)) (op (op x22 (op x22 x22)) _hole))) ((w_191 op h0 x16 (op (op x18 (op (op x18 x16) x18)) x16)).symm)).symm.trans (w_1026 op h0 x16 x18 x22))

private lemma w_1030 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op (op x16 (op x18 x18)) (op (op x22 (op x22 x22)) (op x16 (op x16 (op (op x18 (op x18 x16)) x18))))) = (op x16 (op (op x16 (op (op x18 (op (op x18 x16) x18)) x16)) x16)) :=
  ((congrArg (fun _hole => (op (op x16 (op x18 x18)) (op (op x22 (op x22 x22)) (op x16 _hole)))) (w_689 op h0 x18 x18 (op x18 x16) x16)).symm.trans (w_1028 op h0 x16 x18 x22))

private lemma w_1032 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op (op x16 (op x18 x18)) (op (op x22 (op x22 x22)) (op x16 (op x16 (op x16 x18))))) = (op x16 (op (op x16 (op (op x18 (op (op x18 x16) x18)) x16)) x16)) :=
  ((congrArg (fun _hole => (op (op x16 (op x18 x18)) (op (op x22 (op x22 x22)) (op x16 _hole)))) ((w_672 op h0 x16 x18 x18).symm)).symm.trans (w_1030 op h0 x16 x18 x22))

private lemma w_1034 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op (op x16 (op x18 x18)) (op (op x22 (op x22 x22)) (op x16 x18))) = (op x16 (op (op x16 (op (op x18 (op (op x18 x16) x18)) x16)) x16)) :=
  ((congrArg (fun _hole => (op (op x16 (op x18 x18)) (op (op x22 (op x22 x22)) _hole))) (w_244 op h0 x16 x18)).symm.trans (w_1032 op h0 x16 x18 x22))

private lemma w_1036 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op (op x16 (op x18 x18)) (op (op x22 (op x22 x22)) (op x16 x18))) = (op x16 (op (op x18 (op (op x18 x16) x18)) x16)) :=
  ((w_1034 op h0 x16 x18 x22).trans ((w_191 op h0 x16 (op (op x18 (op (op x18 x16) x18)) x16)).symm))

private lemma w_1038 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op (op x16 (op x18 x18)) (op (op x22 (op x22 x22)) (op x16 x18))) = (op x16 (op x16 (op (op x18 (op x18 x16)) x18))) :=
  ((w_1036 op h0 x16 x18 x22).trans (congrArg (fun _hole => (op x16 _hole)) (w_689 op h0 x18 x18 (op x18 x16) x16)))

private lemma w_1040 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op (op x16 (op x18 x18)) (op (op x22 (op x22 x22)) (op x16 x18))) = (op x16 (op x16 (op x16 x18))) :=
  ((w_1038 op h0 x16 x18 x22).trans (congrArg (fun _hole => (op x16 _hole)) ((w_672 op h0 x16 x18 x18).symm)))

private lemma w_1042 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op (op x16 (op x18 x18)) (op (op x22 (op x22 x22)) (op x16 x18))) = (op x16 x18) :=
  ((w_1040 op h0 x16 x18 x22).trans (w_244 op h0 x16 x18))

private lemma w_1044 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op (op x16 x16) x18) x17) = (op x17 (op x18 (op x17 x16))) :=
  ((w_1003 op h0 x16 x17 x18).trans ((w_687 op h0 x17 x17 x18 x16).symm))

private lemma w_1050 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x20 : α) :
    (op x16 (op (op x16 x18) (op (op x17 x19) (op x19 x16)))) = (op x16 (op x19 (op (op (op x16 x16) x20) x18))) :=
  (((w_892 op h0 x16 x18 x20 (op (op x17 x19) (op x19 x16))).symm).trans ((w_959 op h0 x16 (op (op (op x16 x16) x20) x18) x19 x17).symm))

private lemma w_1052 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x18 (op x16 x17))) = (op x16 (op x18 (op (op (op x16 x16) x19) x17))) :=
  (((w_959 op h0 x16 (op x16 x17) x18 x17).symm).symm.trans (w_1050 op h0 x16 x17 x17 x18 x19))

private lemma w_1055 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x16 x18) x17)) = (op x16 (op x17 (op x18 (op x19 (op x16 x16))))) :=
  (((w_892 op h0 x16 x18 x19 x17).symm).trans (congrArg (fun _hole => (op x16 _hole)) ((w_687 op h0 x17 x19 x18 (op x16 x16)).symm)))

private lemma w_1058 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 x18) (op (op x17 x17) x16))) = (op (op (op x18 (op (op x16 x18) x19)) x17) x16) :=
  (((w_896 op h0 x16 x19 x18 (op (op x17 x17) x16)).symm).trans ((w_875 op h0 (op x18 (op (op x16 x18) x19)) x16 x17).symm))

private lemma w_1060 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op (op x16 x16) x18) x17) = (op (op (op x16 (op (op x17 x16) x19)) x18) x17) :=
  (((w_875 op h0 (op x16 x16) x17 x18).symm).symm.trans (w_1058 op h0 x17 x18 x16 x19))

private lemma w_1063 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 x18) x17)) = (op x16 (op x17 (op x18 (op x19 (op x16 x18))))) :=
  (((w_896 op h0 x16 x19 x18 x17).symm).trans (congrArg (fun _hole => (op x16 _hole)) (w_655 op h0 x18 x19 (op x16 x18) x17)))

private lemma w_1066 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op (op x16 x16) x17)) = (op (op x16 x18) (op (op x16 (op x18 x16)) x17)) :=
  (((w_956 op h0 (op x16 x18) x16 x16 x17).symm).trans (congrArg (fun _hole => (op (op x16 x18) (op _hole x17))) ((w_936 op h0 x16 x16 x18).symm)))

private lemma w_1069 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 x17) (op (op x19 x19) x16))) = (op (op (op x17 (op x16 (op x16 x18))) x19) x16) :=
  (((w_910 op h0 x16 x18 x17 (op (op x19 x19) x16)).symm).trans ((w_875 op h0 (op x17 (op x16 (op x16 x18))) x16 x19).symm))

private lemma w_1071 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op (op x16 x18) x17) x19) = (op (op (op x18 (op x19 (op x19 x16))) x17) x19) :=
  (((w_875 op h0 (op x16 x18) x19 x17).symm).symm.trans (w_1069 op h0 x19 x18 x16 x17))

private lemma w_1074 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 x17) x19)) = (op x16 (op x19 (op (op (op x16 x18) x16) x17))) :=
  (((w_910 op h0 x16 x18 x17 x19).symm).trans (congrArg (fun _hole => (op x16 _hole)) (w_689 op h0 x17 (op x16 x18) x16 x19)))

private lemma w_1081 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 x17) x19)) = (op x16 (op x19 (op (op x16 (op x18 x18)) x17))) :=
  (((w_914 op h0 x16 x17 x18 x19).symm).trans (congrArg (fun _hole => (op x16 _hole)) (w_661 op h0 (op x18 x18) x17 x16 x19)))

private lemma w_1087 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 x17) x19)) = (op x16 (op x19 (op (op x19 (op x16 x18)) x17))) :=
  (((w_951 op h0 x16 x18 x17 x19).symm).trans (congrArg (fun _hole => (op x16 _hole)) ((w_876 op h0 x19 x17 (op x16 x18)).symm)))

private lemma w_1099 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op (op x16 x16) x18) x17) = (op x17 (op x18 (op (op (op x17 x16) x19) x16))) :=
  ((w_1060 op h0 x16 x17 x18 x19).trans ((w_687 op h0 x17 (op (op x17 x16) x19) x18 x16).symm))

private lemma w_1101 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op (op x16 x16) x18) x17) = (op x17 (op x18 (op x16 (op x19 (op x16 x17))))) :=
  ((w_1099 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op x17 (op x18 _hole))) ((w_687 op h0 x16 x16 x19 x17).symm)))

private lemma w_1103 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op (op x16 x18) x17) x19) = (op x19 (op x17 (op (op x19 (op x19 x16)) x18))) :=
  ((w_1071 op h0 x16 x17 x18 x19).trans ((w_687 op h0 x19 (op x19 (op x19 x16)) x17 x18).symm))

private lemma w_1106 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op (op (op (op (op x16 x18) x17) x19) x16) x18) = (op x18 (op x16 (op x16 x19))) :=
  ((w_1103 op h0 (op (op x16 x18) x17) x16 x19 x18).trans (congrArg (fun _hole => (op x18 _hole)) ((w_818 op h0 x16 x18 x19 x17).symm)))

private lemma w_1108 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 x17) x19)) = (op x16 (op x19 (op (op x16 (op x18 x16)) x17))) :=
  ((w_1074 op h0 x16 x17 x18 x19).trans (congrArg (fun _hole => (op x16 (op x19 (op _hole x17)))) (w_629 op h0 x16 x16 x18)))

private lemma w_1115 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x18 (op x17 (op (op x18 x16) x19)))) = (op x16 (op x18 (op x18 x17))) :=
  (((w_687 op h0 x16 x17 x18 (op (op x18 x16) x19)).symm).symm.trans (w_1106 op h0 x18 x19 x16 x17))

private lemma w_1118 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op (op x18 x17) (op x18 x17))) = (op (op (op x18 x17) (op (op x18 x18) (op (op x18 (op x17 x18)) (op x18 (op x17 x18))))) x16) :=
  (((w_484 op h0 (op x18 x17) x16 (op x18 (op x17 x18))).symm).trans (congrArg (fun _hole => (op _hole x16)) ((w_1066 op h0 x18 (op (op x18 (op x17 x18)) (op x18 (op x17 x18))) x17).symm)))

private lemma w_1120 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 (op x18 x17))) = (op (op (op x16 x18) (op (op x16 x16) (op (op x16 (op x18 x16)) (op x16 (op x18 x16))))) x17) :=
  ((w_980 op h0 x17 x18 x16).symm.trans (w_1118 op h0 x17 x18 x16))

private lemma w_1122 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 (op x18 x17))) = (op (op (op x16 x18) (op (op x16 x16) x16)) x17) :=
  ((w_1120 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op (op (op x16 x18) _hole) x17)) (w_766 op h0 x16 x18 x16 (op x18 x16))))

private lemma w_1124 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 (op x18 x17))) = (op (op (op x16 x18) (op x16 (op x16 x16))) x17) :=
  ((w_1122 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op (op (op x16 x18) _hole) x17)) (w_136 op h0 x16)))

private lemma w_1126 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 (op x18 x17))) = (op x17 (op (op x16 (op x16 x16)) (op x16 x18))) :=
  ((w_1124 op h0 x16 x17 x18).trans (w_629 op h0 (op x16 x18) x17 (op x16 (op x16 x16))))

private lemma w_1128 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op x16 (op x16 (op x18 x17))) = (op (op (op x16 (op x16 x16)) (op x18 x16)) x17) :=
  ((w_1124 op h0 x16 x17 x18).trans (congrArg (fun _hole => (op _hole x17)) (w_629 op h0 x16 (op x16 (op x16 x16)) x18)))

private lemma w_1140 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 x18) (op x16 (op x17 x16))) = (op (op x16 (op x16 x17)) (op x18 x16)) :=
  ((w_687 op h0 (op x16 x18) x17 x16 x16).trans (w_658 op h0 (op x16 x17) x16 x16 x18))

private lemma w_1142 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 : α) :
    (op (op x16 (op x16 x18)) (op x17 x16)) = (op (op x16 (op x18 (op x17 x16))) (op x16 (op x18 (op x17 x16)))) :=
  (((w_926 op h0 x16 (op x17 x16) x18).symm).symm.trans (w_273 op h0 x17 x18 x16))

private lemma w_1144 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 (op x16 x18)) (op x17 x16)) = (op (op x22 (op x22 x22)) (op (op x18 (op x17 x16)) x16)) :=
  ((w_1142 op h0 x16 x17 x18).trans (w_812 op h0 x16 (op x18 (op x17 x16)) x22))

private lemma w_1146 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 (op x16 x18)) (op x17 x16)) = (op (op x22 (op x22 x22)) (op x16 (op (op x16 x17) x18))) :=
  ((w_1144 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op (op x22 (op x22 x22)) _hole)) (w_689 op h0 x18 x16 x17 x16)))

private lemma w_1148 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op (op x18 (op (op (op x16 x16) x17) x19)) x18)) = (op x16 (op x19 x18)) :=
  ((w_689 op h0 x18 x18 (op (op (op x16 x16) x17) x19) x16).symm.trans (w_1015 op h0 x18 x17 x16 x19))

private lemma w_1150 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x18 (op (op x17 (op (op x16 x16) x19)) x18))) = (op x16 (op x17 x18)) :=
  ((congrArg (fun _hole => (op x16 _hole)) (w_689 op h0 x18 x17 (op (op x16 x16) x19) x18)).symm.trans (w_1148 op h0 x16 x19 x18 x17))

private lemma w_1153 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x20 : α) :
    (op x16 (op x18 (op (op (op x16 x16) x17) (op (op (op (op x16 x16) x17) (op x18 x19)) x20)))) = (op x16 (op (op (op (op x16 x16) x17) (op (op (op (op x16 x16) x17) (op x18 x19)) x20)) (op (op x16 x16) x17))) :=
  (((w_1150 op h0 x16 x18 (op (op (op x16 x16) x17) (op (op (op (op x16 x16) x17) (op x18 x19)) x20)) x17).symm).trans (congrArg (fun _hole => (op x16 (op (op (op (op x16 x16) x17) (op (op (op (op x16 x16) x17) (op x18 x19)) x20)) _hole))) ((w_436 op h0 (op (op x16 x16) x17) x19 x18 x20).symm)))

private lemma w_1155 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x20 : α) :
    (op x16 (op x18 (op x16 (op (op (op (op x16 x16) x17) (op x18 x19)) x20)))) = (op x16 (op (op (op (op x16 x16) x17) (op (op (op (op x16 x16) x17) (op x18 x19)) x20)) (op (op x16 x16) x17))) :=
  (((w_1052 op h0 x16 (op (op (op (op x16 x16) x17) (op x18 x19)) x20) x18 x17).symm).symm.trans (w_1153 op h0 x16 x17 x18 x19 x20))

private lemma w_1157 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x20 : α) :
    (op x16 (op x18 (op x16 (op (op x16 (op x18 x17)) x19)))) = (op x16 (op (op (op (op x16 x16) x20) (op (op (op (op x16 x16) x20) (op x18 x17)) x19)) (op (op x16 x16) x20))) :=
  ((congrArg (fun _hole => (op x16 (op x18 _hole))) (w_892 op h0 x16 (op x18 x17) x20 x19)).symm.trans (w_1155 op h0 x16 x20 x18 x17 x19))

private lemma w_1159 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x20 : α) :
    (op x16 (op x18 (op (op x17 x19) x16))) = (op x16 (op (op (op (op x16 x16) x20) (op (op (op (op x16 x16) x20) (op x18 x17)) x19)) (op (op x16 x16) x20))) :=
  ((congrArg (fun _hole => (op x16 _hole)) ((w_1087 op h0 x18 x19 x17 x16).symm)).symm.trans (w_1157 op h0 x16 x17 x18 x19 x20))

private lemma w_1161 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x20 : α) :
    (op x16 (op x18 (op (op x17 x19) x16))) = (op x16 (op (op x16 (op (op (op (op x16 x16) x20) (op x18 x17)) x19)) (op (op x16 x16) x20))) :=
  ((w_1159 op h0 x16 x17 x18 x19 x20).trans (w_892 op h0 x16 (op (op (op (op x16 x16) x20) (op x18 x17)) x19) x20 (op (op x16 x16) x20)))

private lemma w_1163 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x20 : α) :
    (op x16 (op x18 (op (op x17 x19) x16))) = (op x16 (op x16 (op x16 (op (op (op (op x16 x16) x20) (op x18 x17)) x19)))) :=
  ((w_1161 op h0 x16 x17 x18 x19 x20).trans ((w_674 op h0 x16 x20 (op x16 (op (op (op (op x16 x16) x20) (op x18 x17)) x19))).symm))

private lemma w_1165 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x20 : α) :
    (op x16 (op x18 (op (op x17 x19) x16))) = (op x16 (op (op (op (op x16 x16) x20) (op x18 x17)) x19)) :=
  ((w_1163 op h0 x16 x17 x18 x19 x20).trans (w_244 op h0 x16 (op (op (op (op x16 x16) x20) (op x18 x17)) x19)))

private lemma w_1167 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    (op x16 (op x18 (op (op x17 x19) x16))) = (op x16 (op (op x16 (op x18 x17)) x19)) :=
  ((w_1165 op h0 x16 x17 x18 x19 x16).trans (w_892 op h0 x16 (op x18 x17) x16 x19))

private lemma w_1207 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 : α) :
    x16 = (op (op x16 x16) (op x18 (op x18 (op x17 (op x18 (op x19 x16)))))) :=
  ((w_589 op h0 x16 x17 x18 x19).trans (w_658 op h0 x16 (op x18 (op x17 (op x18 (op x19 x16)))) x16 x18))

private lemma w_1210 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x22 : α) :
    (op (op x22 (op x22 x22)) (op x16 x18)) = (op (op (op (op x22 (op x22 x22)) (op x16 x18)) (op (op x22 (op x22 x22)) (op x16 x18))) (op x17 (op x17 (op x19 (op x17 (op x16 x18)))))) :=
  ((w_1207 op h0 (op (op x22 (op x22 x22)) (op x16 x18)) x19 x17 (op x16 (op x18 x18))).trans (congrArg (fun _hole => (op (op (op (op x22 (op x22 x22)) (op x16 x18)) (op (op x22 (op x22 x22)) (op x16 x18))) (op x17 (op x17 (op x19 (op x17 _hole)))))) (w_1042 op h0 x16 x18 x22)))

private lemma w_1212 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x22 : α) :
    (op (op x22 (op x22 x22)) (op x16 x18)) = (op (op x22 (op x22 x22)) (op (op x22 (op x22 x22)) (op (op x16 x18) (op x17 (op x17 (op x19 (op x17 (op x16 x18)))))))) :=
  ((w_1210 op h0 x16 x17 x18 x19 x22).trans ((w_989 op h0 (op x22 (op x22 x22)) (op x17 (op x17 (op x19 (op x17 (op x16 x18))))) (op x16 x18)).symm))

private lemma w_1214 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x22 : α) :
    (op (op x22 (op x22 x22)) (op x16 x18)) = (op (op x16 x18) (op x17 (op x17 (op x19 (op x17 (op x16 x18)))))) :=
  ((w_1212 op h0 x16 x17 x18 x19 x22).trans ((w_471 op h0 (op (op x16 x18) (op x17 (op x17 (op x19 (op x17 (op x16 x18)))))) x22 x22).symm))

private lemma w_1216 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op x22 x22)) (op x16 x18)) = (op (op (op x17 x17) x17) (op x16 x18)) :=
  ((w_1214 op h0 x16 x17 x18 x16 x22).trans ((w_1101 op h0 x17 (op x16 x18) x17 x16).symm))

private lemma w_1218 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op x22 x22)) (op x16 x18)) = (op (op x17 (op x17 x17)) (op x18 x16)) :=
  ((w_1216 op h0 x16 x17 x18 x22).trans (w_658 op h0 (op x17 x17) x16 x17 x18))

private lemma w_1221 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op x22 (op x22 (op x16 x18))) = (op (op (op x17 (op x17 x17)) (op x22 x16)) x18) :=
  ((w_1128 op h0 x22 x18 x16).trans (congrArg (fun _hole => (op _hole x18)) (w_1218 op h0 x16 x17 x22 x22)))

private lemma w_1224 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op x22 (op x22 (op x16 x18))) = (op x18 (op (op x17 (op x17 x17)) (op x16 x22))) :=
  ((w_1126 op h0 x22 x18 x16).trans (congrArg (fun _hole => (op x18 _hole)) (w_1218 op h0 x22 x17 x16 x22)))

private lemma w_1227 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op x22 (op x22 (op x16 x18))) = (op x18 (op (op x17 (op x17 x17)) (op x22 x16))) :=
  ((w_1224 op h0 x16 x22 x18 x22).trans (congrArg (fun _hole => (op x18 _hole)) (w_1218 op h0 x16 x17 x22 x22)))

private lemma w_1230 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x22 : α) :
    (op (op (op x16 (op x16 x16)) (op x22 x18)) (op x17 x19)) = (op (op x17 x19) (op (op x22 (op x22 (op x18 (op (op x16 (op x16 x16)) (op x22 x18))))) (op x19 x17))) :=
  ((w_650 op h0 (op (op x16 (op x16 x16)) (op x22 x18)) x19 x17).trans (congrArg (fun _hole => (op (op x17 x19) (op _hole (op x19 x17)))) ((w_1221 op h0 x18 x16 (op (op x16 (op x16 x16)) (op x22 x18)) x22).symm)))

private lemma w_1232 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x22 : α) :
    (op x22 (op x22 (op x16 (op x18 x17)))) = (op (op x18 x17) (op (op x22 (op x22 (op x16 (op (op x19 (op x19 x19)) (op x22 x16))))) (op x17 x18))) :=
  (((w_1221 op h0 x16 x19 (op x18 x17) x22).symm).symm.trans (w_1230 op h0 x19 x18 x16 x17 x22))

private lemma w_1234 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op x22 (op x22 (op x16 (op x18 x17)))) = (op (op x18 x17) (op (op x22 (op (op x16 x16) x22)) (op x17 x18))) :=
  ((w_1232 op h0 x16 x17 x18 x16 x22).trans (congrArg (fun _hole => (op (op x18 x17) (op _hole (op x17 x18)))) ((w_1063 op h0 x22 x22 x16 (op x16 (op x16 x16))).symm)))

private lemma w_1236 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op x22 (op x22 (op x16 (op x18 x17)))) = (op (op x18 x17) (op (op x22 x16) (op x17 x18))) :=
  ((w_1234 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op (op x18 x17) (op _hole (op x17 x18)))) (w_384 op h0 x22 x16)))

private lemma w_1248 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op x16 (op x16 (op (op x16 x18) x22))) = (op (op x16 x18) (op (op x16 x18) (op x22 x16))) :=
  (((w_373 op h0 x16 (op (op x16 x18) x22)).symm).trans (w_980 op h0 x16 x22 (op x16 x18)))

private lemma w_1251 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x22 : α) :
    (op (op x16 x16) (op (op x18 (op x18 x18)) (op x22 x17))) = (op (op x16 x16) (op (op x22 (op x22 (op x17 (op (op x18 (op x18 x18)) (op x22 x17))))) (op x16 x19))) :=
  ((w_729 op h0 x16 x19 (op (op x18 (op x18 x18)) (op x22 x17))).trans (congrArg (fun _hole => (op (op x16 x16) (op _hole (op x16 x19)))) ((w_1221 op h0 x17 x18 (op (op x18 (op x18 x18)) (op x22 x17)) x22).symm)))

private lemma w_1253 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x22 : α) :
    (op x22 (op x22 (op x16 (op x18 x18)))) = (op (op x18 x18) (op (op x22 (op x22 (op x16 (op (op x17 (op x17 x17)) (op x22 x16))))) (op x18 x19))) :=
  (((w_1227 op h0 x16 x17 (op x18 x18) x22).symm).symm.trans (w_1251 op h0 x18 x16 x17 x19 x22))

private lemma w_1255 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op x22 (op x22 (op x16 (op x18 x18)))) = (op (op x18 x18) (op (op x22 (op (op x16 x16) x22)) (op x18 x17))) :=
  ((w_1253 op h0 x16 x17 x18 x17 x22).trans (congrArg (fun _hole => (op (op x18 x18) (op _hole (op x18 x17)))) ((w_1063 op h0 x22 x22 x16 (op x17 (op x17 x17))).symm)))

private lemma w_1257 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op x22 (op x22 (op x16 (op x18 x18)))) = (op (op x18 x18) (op (op x22 x16) (op x18 x17))) :=
  ((w_1255 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op (op x18 x18) (op _hole (op x18 x17)))) (w_384 op h0 x22 x16)))

private lemma w_1259 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op x16 (op x16 (op x22 (op x18 x22)))) = (op (op x16 x18) (op (op x16 x18) (op x22 x16))) :=
  ((congrArg (fun _hole => (op x16 _hole)) (w_880 op h0 x16 x22 x18)).symm.trans (w_1248 op h0 x16 x18 x22))

private lemma w_1261 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op x16 (op x16 (op x22 (op x18 x22)))) = (op x22 (op (op x16 (op x16 x18)) x22)) :=
  ((w_1259 op h0 x16 x18 x22).trans (w_994 op h0 (op x16 x18) x16 x22))

private lemma w_1263 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op x16 (op x16 (op x22 (op x18 x22)))) = (op x22 (op x22 (op (op x18 x16) x16))) :=
  ((w_1261 op h0 x16 x18 x22).trans (congrArg (fun _hole => (op x22 _hole)) (w_689 op h0 x16 x18 x16 x22)))

private lemma w_1265 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op x16 (op x16 (op x22 (op x18 x22)))) = (op x22 (op x22 (op x16 (op x16 x18)))) :=
  ((w_1263 op h0 x16 x18 x22).trans (congrArg (fun _hole => (op x22 (op x22 _hole))) (w_629 op h0 x18 x16 x16)))

private lemma w_1268 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op x16 (op x18 (op (op x16 (op x22 (op x17 x22))) x18))) = (op x16 (op (op x22 (op x22 (op x16 (op x16 x17)))) x18)) :=
  (((w_880 op h0 x16 x18 (op x16 (op x22 (op x17 x22)))).symm).trans (congrArg (fun _hole => (op x16 (op _hole x18))) (w_1265 op h0 x16 x17 x22)))

private lemma w_1270 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op x16 (op (op x22 (op x18 x22)) x17)) = (op x16 (op (op x22 (op x22 (op x16 (op x16 x18)))) x17)) :=
  (((w_936 op h0 x16 x17 (op x22 (op x18 x22))).symm).symm.trans (w_1268 op h0 x16 x18 x17 x22))

private lemma w_1272 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op x16 (op (op x22 (op x18 x22)) x17)) = (op x16 (op (op (op x16 x18) x22) x17)) :=
  ((w_1270 op h0 x16 x17 x18 x22).trans (w_956 op h0 x16 (op x16 x18) x22 x17))

private lemma w_1274 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op x16 (op (op x22 (op x18 x22)) x17)) = (op x16 (op (op x22 (op x18 x16)) x17)) :=
  ((w_1272 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op x16 (op _hole x17))) (w_629 op h0 x16 x22 x18)))

private lemma w_1277 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 x18) (op x22 (op x22 x18))) = (op (op x16 x18) (op x22 (op x18 (op (op x22 (op x16 x22)) x17)))) :=
  (((w_1115 op h0 (op x16 x18) x18 x22 x17).symm).trans (congrArg (fun _hole => (op (op x16 x18) (op x22 _hole))) ((w_1274 op h0 x18 x17 x16 x22).symm)))

private lemma w_1279 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 x18) (op x22 (op x22 x18))) = (op (op x16 x18) (op x22 (op (op x16 x17) x18))) :=
  ((w_1277 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op (op x16 x18) _hole)) ((w_1108 op h0 x22 x17 x16 x18).symm)))

private lemma w_1282 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x22 : α) :
    (op (op (op x16 x16) x18) x17) = (op x17 (op x18 (op (op x17 (op x16 x16)) (op x22 (op x22 (op x19 (op x16 x16))))))) :=
  ((w_996 op h0 (op x16 x16) x17 x18 (op (op x22 x19) (op x16 x16))).trans (congrArg (fun _hole => (op x17 (op x18 (op (op x17 (op x16 x16)) _hole)))) ((w_1257 op h0 x19 x16 x16 x22).symm)))

private lemma w_1284 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x19 x22 : α) :
    (op (op (op x16 x16) x18) x17) = (op x17 (op (op x16 (op x22 (op x22 (op x19 (op x16 x16))))) x18)) :=
  ((w_1282 op h0 x16 x17 x18 x19 x22).trans ((w_1081 op h0 x17 (op x22 (op x22 (op x19 (op x16 x16)))) x16 x18).symm))

private lemma w_1286 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op (op x16 x16) x18) x17) = (op x17 (op (op x16 (op (op x16 x22) x22)) x18)) :=
  ((w_1284 op h0 x16 x17 x18 x16 x22).trans (congrArg (fun _hole => (op x17 (op _hole x18))) ((w_1055 op h0 x16 x22 x22 x16).symm)))

private lemma w_1288 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op (op x16 x16) x18) x17) = (op x17 (op (op x16 (op x22 (op x22 x22))) x18)) :=
  ((w_1286 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op x17 (op _hole x18))) (w_878 op h0 x16 x22 x22)))

private lemma w_1291 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op (op x16 x16) x18) (op x18 (op x18 x17))) = (op (op x22 (op x22 x22)) (op x18 (op (op x18 (op x16 (op x22 (op x22 x22)))) x17))) :=
  ((w_1288 op h0 x16 (op x18 (op x18 x17)) x18 x22).trans (w_1146 op h0 x18 (op x16 (op x22 (op x22 x22))) x17 x22))

private lemma w_1293 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op (op x16 x16) x18) (op x18 (op x18 x17))) = (op (op x22 (op x22 x22)) (op x18 (op x16 (op (op (op x22 (op x22 x22)) x17) x18)))) :=
  ((w_1291 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op (op x22 (op x22 x22)) _hole)) ((w_1167 op h0 x18 (op x22 (op x22 x22)) x16 x17).symm)))

private lemma w_1295 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op (op x16 x16) x18) (op x18 (op x18 x17))) = (op (op x22 (op x22 x22)) (op x18 (op x17 x16))) :=
  ((w_1293 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op (op x22 (op x22 x22)) _hole)) ((w_887 op h0 x18 x16 x17 x22).symm)))

private lemma w_1298 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op (op x16 x18) x17)) (op x17 x16)) = (op (op x17 x16) (op (op x17 x16) (op (op x16 x17) (op x22 (op x22 x17))))) :=
  ((w_756 op h0 (op x22 (op (op x16 x18) x17)) x16 x17).trans (congrArg (fun _hole => (op (op x17 x16) (op (op x17 x16) _hole))) ((w_1279 op h0 x16 x18 x17 x22).symm)))

private lemma w_1300 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op (op x16 x18) x17)) (op x17 x16)) = (op (op x22 (op x22 x17)) (op x17 x16)) :=
  ((w_1298 op h0 x16 x17 x18 x22).trans ((w_756 op h0 (op x22 (op x22 x17)) x16 x17).symm))

private lemma w_1302 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 x18) (op (op x16 (op x18 x17)) x22)) = (op (op x22 (op x22 x16)) (op x16 x18)) :=
  ((w_689 op h0 x22 x16 (op x18 x17) (op x16 x18)).symm.trans (w_1300 op h0 x18 x16 x17 x22))

private lemma w_1304 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x16 x18) (op x22 (op (op x17 x18) x16))) = (op (op x22 (op x22 x16)) (op x16 x18)) :=
  ((congrArg (fun _hole => (op (op x16 x18) _hole)) (w_689 op h0 x16 x17 x18 x22)).symm.trans (w_1302 op h0 x16 x17 x18 x22))

private lemma w_1307 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op (op x22 (op x22 x16)) (op x16 x18)) = (op (op (op x16 x16) x22) (op x16 x18)) :=
  (((w_1304 op h0 x16 x16 x18 x22).symm).trans ((w_1044 op h0 x16 (op x16 x18) x22).symm))

private lemma w_1309 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x18 x22 : α) :
    (op (op x22 (op x22 x16)) (op x16 x18)) = (op (op x22 (op x16 x16)) (op x18 x16)) :=
  ((w_1307 op h0 x16 x18 x22).trans (w_658 op h0 (op x16 x16) x16 x22 x18))

private lemma w_1311 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op (op x16 x18) (op (op x16 x18) (op x22 (op x22 x16)))) (op x17 (op x16 x18))) = (op (op (op x16 x18) x17) (op (op x16 x18) (op (op x22 (op x16 x16)) (op x18 x16)))) :=
  (((w_1140 op h0 (op x16 x18) (op x22 (op x22 x16)) x17).symm).trans (congrArg (fun _hole => (op (op (op x16 x18) x17) (op (op x16 x18) _hole))) (w_1309 op h0 x16 x18 x22)))

private lemma w_1313 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op x16 x22)) (op x18 (op x16 x17))) = (op (op (op x16 x17) x18) (op (op x16 x17) (op (op x22 (op x16 x16)) (op x17 x16)))) :=
  ((congrArg (fun _hole => (op _hole (op x18 (op x16 x17)))) ((w_717 op h0 x22 x17 x16).symm)).symm.trans (w_1311 op h0 x16 x18 x17 x22))

private lemma w_1315 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op x16 x22)) (op x18 (op x16 x17))) = (op (op (op x16 x17) x18) (op x22 (op x22 (op (op x16 x16) (op x16 x17))))) :=
  ((w_1313 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op (op (op x16 x17) x18) _hole)) ((w_1236 op h0 (op x16 x16) x17 x16 x22).symm)))

private lemma w_1317 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op x16 x22)) (op x18 (op x16 x17))) = (op (op (op x16 x17) x18) (op x22 (op x22 x16))) :=
  ((w_1315 op h0 x16 x17 x18 x22).trans (congrArg (fun _hole => (op (op (op x16 x17) x18) (op x22 (op x22 _hole)))) ((w_235 op h0 x16 x17).symm)))

private lemma w_1320 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op x22 x22)) (op x16 (op x18 x17))) = (op (op (op x18 x18) x16) (op (op x17 x17) x16)) :=
  (((w_1295 op h0 x17 x18 x16 x22).symm).trans (w_682 op h0 (op (op x17 x17) x16) x18 x16))

private lemma w_1322 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x16 x17 x18 x22 : α) :
    (op (op x22 (op x16 x22)) (op x18 (op x16 x17))) = (op (op x22 (op x22 x16)) (op x18 (op x17 x16))) :=
  ((w_1317 op h0 x16 x17 x18 x22).trans ((w_687 op h0 (op x22 (op x22 x16)) x17 x18 x16).symm))

private lemma w_1327 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x22 x29 x30 : α) :
    (op (op (op x29 x29) x30) (op (op x22 x22) x30)) = (op (op x22 (op x22 x22)) (op x30 (op x22 x29))) :=
  ((w_1320 op h0 x30 x22 x29 x22).symm.trans ((w_1322 op h0 x22 x29 x30 x22).symm))

private lemma w_1328 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x22 x29 x30 : α) :
    (op (op (op x29 x29) x30) (op (op x22 x22) x30)) = (op (op x30 (op x22 x29)) (op x22 (op x22 x22))) :=
  ((w_1327 op h0 x22 x29 x30).trans (w_266 op h0 (op x22 (op x22 x22)) (op x30 (op x22 x29))))

private lemma w_1329 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x22 x29 x30 : α) :
    (op (op (op x29 x29) x30) (op (op x22 x22) x30)) = (op (op x30 (op x29 x22)) (op x22 (op x22 x22))) :=
  ((w_1328 op h0 x22 x29 x30).trans (congrArg (fun _hole => (op (op x30 _hole) (op x22 (op x22 x22)))) (w_266 op h0 x22 x29)))

private lemma w_1330 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x22 x29 x30 : α) :
    (op (op (op x29 x29) x30) (op (op x22 x22) x30)) = (op (op x30 (op x29 x22)) (op x30 (op x29 x22))) :=
  ((w_1329 op h0 x22 x29 x30).trans (w_441 op h0 (op x30 (op x29 x22)) x22))

private lemma sheffer_1 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 : α) :
    (op (op x0 x0) (op x0 x0)) = x0 :=
  (w_140 op h0 x0)

private lemma sheffer_2 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op x0 (op x1 (op x1 x1))) = (op x0 x0) :=
  (w_441 op h0 x0 x1)

private lemma sheffer_3 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 x2 : α) :
    (op (op x0 (op x1 x2)) (op x0 (op x1 x2))) = (op (op (op x1 x1) x0) (op (op x2 x2) x0)) :=
  ((w_1330 op h0 x2 x1 x0).symm)

private lemma h_3 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op (op x14 x14) (op x15 (op x15 x15))) = x14 :=
  (((sheffer_2 op h0) (op x14 x14) x15).trans ((sheffer_1 op h0) x14))

private lemma h_4 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op (op x14 x14) (op x14 (op x15 x16))) (op (op (op x15 x16) (op x15 x16)) (op x14 (op x15 x16)))) = (op (op (op x14 (op x15 x16)) (op x14 (op x15 x16))) (op (op (op x15 x15) x14) (op (op x16 x16) x14))) :=
  ((((sheffer_3 op h0) (op x14 (op x15 x16)) x14 (op x15 x16)).symm).trans (congrArg (fun _hole => (op (op (op x14 (op x15 x16)) (op x14 (op x15 x16))) _hole)) ((sheffer_3 op h0) x14 x15 x16)))

private lemma h_5 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op (op (op x14 x14) (op x14 x14)) (op (op x15 x15) x16)) (op (op x16 x16) (op (op x15 x15) x16))) = (op (op (op x16 (op x15 x14)) (op x16 (op x15 x14))) (op (op (op x15 x15) x16) (op (op x14 x14) x16))) :=
  ((((sheffer_3 op h0) (op (op x15 x15) x16) (op x14 x14) x16).symm).trans (congrArg (fun _hole => (op _hole (op (op (op x15 x15) x16) (op (op x14 x14) x16)))) (((sheffer_3 op h0) x16 x15 x14).symm)))

private lemma h_6 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 (op (op x15 x15) x16)) (op (op x16 x16) (op (op x15 x15) x16))) = (op (op (op x16 (op x15 x14)) (op x16 (op x15 x14))) (op (op (op x15 x15) x16) (op (op x14 x14) x16))) :=
  ((congrArg (fun _hole => (op (op _hole (op (op x15 x15) x16)) (op (op x16 x16) (op (op x15 x15) x16)))) ((sheffer_1 op h0) x14)).symm.trans (h_5 op h0 x14 x15 x16))

private lemma h_8 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 x14) x15) = (op (op (op x15 (op x14 x14)) (op x15 (op x14 x14))) (op x16 (op x16 x16))) :=
  (((h_3 op h0 (op (op x14 x14) x15) x16).symm).trans (congrArg (fun _hole => (op _hole (op x16 (op x16 x16)))) (((sheffer_3 op h0) x15 x14 x14).symm)))

private lemma h_10 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op (op x14 x14) x15) = (op x15 (op x14 x14)) :=
  ((h_8 op h0 x14 x15 x14).trans (h_3 op h0 (op x15 (op x14 x14)) x14))

private lemma h_12 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op x14 (op (op x15 x15) (op x15 x15))) = (op x15 x14) :=
  (((h_10 op h0 (op x15 x15) x14).symm).trans (congrArg (fun _hole => (op _hole x14)) ((sheffer_1 op h0) x15)))

private lemma h_13 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op x14 x15) = (op x15 x14) :=
  ((congrArg (fun _hole => (op x14 _hole)) ((sheffer_1 op h0) x15)).symm.trans (h_12 op h0 x14 x15))

private lemma h_16 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op (op x14 (op x14 x14)) (op x15 x15)) = x15 :=
  (((h_10 op h0 x15 (op x14 (op x14 x14))).symm).trans (h_3 op h0 x15 x14))

private lemma h_18 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op x14 x14) = (op (op x15 (op x15 x15)) x14) :=
  (((h_16 op h0 x15 (op x14 x14)).symm).trans (congrArg (fun _hole => (op (op x15 (op x15 x15)) _hole)) ((sheffer_1 op h0) x14)))

private lemma h_20 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    x14 = (op (op x14 (op x15 (op x15 x15))) (op x14 x14)) :=
  ((((sheffer_1 op h0) x14).symm).trans (congrArg (fun _hole => (op _hole (op x14 x14))) (((sheffer_2 op h0) x14 x15).symm)))

private lemma h_22 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x14 (op x15 (op x15 x15))) (op x16 (op x16 x16))) :=
  (((h_3 op h0 x14 x16).symm).trans (congrArg (fun _hole => (op _hole (op x16 (op x16 x16)))) (((sheffer_2 op h0) x14 x15).symm)))

private lemma h_24 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 x14) (op (op x15 x15) (op x15 x15))) = (op (op (op (op (op x15 x15) (op x15 x15)) (op x14 x15)) (op (op (op x15 x15) (op x15 x15)) (op x14 x15))) (op x16 (op x16 x16))) :=
  ((h_22 op h0 (op (op x14 x14) (op (op x15 x15) (op x15 x15))) (op x15 x15) x16).trans (congrArg (fun _hole => (op _hole (op x16 (op x16 x16)))) (((sheffer_3 op h0) (op (op x15 x15) (op x15 x15)) x14 x15).symm)))

private lemma h_25 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 x14) x15) = (op (op (op (op (op x15 x15) (op x15 x15)) (op x14 x15)) (op (op (op x15 x15) (op x15 x15)) (op x14 x15))) (op x16 (op x16 x16))) :=
  ((congrArg (fun _hole => (op (op x14 x14) _hole)) ((sheffer_1 op h0) x15)).symm.trans (h_24 op h0 x14 x15 x16))

private lemma h_27 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op (op x14 x14) x15) = (op (op (op x15 x15) (op x15 x15)) (op x14 x15)) :=
  ((h_25 op h0 x14 x15 x14).trans (h_3 op h0 (op (op (op x15 x15) (op x15 x15)) (op x14 x15)) x14))

private lemma h_28 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op (op x14 x14) x15) = (op x15 (op x14 x15)) :=
  ((h_27 op h0 x14 x15).trans (congrArg (fun _hole => (op _hole (op x14 x15))) ((sheffer_1 op h0) x15)))

private lemma h_31 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op x14 (op x15 x14)) = (op x14 (op x15 x15)) :=
  (((h_28 op h0 x15 x14).symm).trans (h_10 op h0 x15 x14))

private lemma h_33 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op x14 (op (op x15 x15) x14)) = (op x15 x14) :=
  (((h_28 op h0 (op x15 x15) x14).symm).trans (congrArg (fun _hole => (op _hole x14)) ((sheffer_1 op h0) x15)))

private lemma h_36 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 x14)) = (op (op (op x16 (op x16 x16)) x15) x14) :=
  (((h_28 op h0 x15 x14).symm).trans (congrArg (fun _hole => (op _hole x14)) (h_18 op h0 x15 x16)))

private lemma h_38 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 x14)) = (op (op x15 (op x16 (op x16 x16))) x14) :=
  (((h_28 op h0 x15 x14).symm).trans (congrArg (fun _hole => (op _hole x14)) (((sheffer_2 op h0) x15 x16).symm)))

private lemma h_39 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op (op x14 x14) x15) = (op x15 (op x15 x14)) :=
  ((h_28 op h0 x14 x15).trans (congrArg (fun _hole => (op x15 _hole)) (h_13 op h0 x14 x15)))

private lemma h_42 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op x14 x15) = (op x15 (op x15 (op x14 x14))) :=
  (((h_33 op h0 x15 x14).symm).trans (congrArg (fun _hole => (op x15 _hole)) (h_10 op h0 x14 x15)))

private lemma h_44 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x15) = (op x15 (op (op x14 (op x16 (op x16 x16))) x15)) :=
  (((h_33 op h0 x15 x14).symm).trans (congrArg (fun _hole => (op x15 (op _hole x15))) (((sheffer_2 op h0) x14 x16).symm)))

private lemma h_46 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op x14 (op x15 x15)) = (op x14 (op x14 x15)) :=
  (((h_31 op h0 x14 x15).symm).trans (congrArg (fun _hole => (op x14 _hole)) (h_13 op h0 x15 x14)))

private lemma h_48 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x14 x15)) = (op (op x15 (op x16 (op x16 x16))) x14) :=
  (((h_39 op h0 x15 x14).symm).trans (congrArg (fun _hole => (op _hole x14)) (((sheffer_2 op h0) x15 x16).symm)))

private lemma h_50 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x14 x15)) = (op x14 (op (op x16 (op x16 x16)) x15)) :=
  (((h_46 op h0 x14 x15).symm).trans (congrArg (fun _hole => (op x14 _hole)) (h_18 op h0 x15 x16)))

private lemma h_51 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x14 x15)) = (op x14 (op x15 (op x16 (op x16 x16)))) :=
  (((h_46 op h0 x14 x15).symm).trans (congrArg (fun _hole => (op x14 _hole)) (((sheffer_2 op h0) x15 x16).symm)))

private lemma h_54 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op (op x14 (op x14 x14)) x15) x16) = (op x16 (op x15 x15)) :=
  (((h_36 op h0 x16 x15 x14).symm).trans (h_31 op h0 x16 x15))

private lemma h_57 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 (op x15 (op x15 x15))) x16) = (op x16 (op x14 x14)) :=
  (((h_38 op h0 x16 x14 x15).symm).trans (h_31 op h0 x16 x14))

private lemma h_59 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op (op x14 (op x15 (op x15 x15))) (op x14 x14)) = (op (op (op x15 x15) x14) (op (op (op x15 x15) (op x15 x15)) x14)) :=
  (((h_57 op h0 x14 x15 (op x14 (op x15 (op x15 x15)))).symm).trans ((sheffer_3 op h0) x14 x15 (op x15 x15)))

private lemma h_61 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    x14 = (op (op (op x15 x15) x14) (op (op (op x15 x15) (op x15 x15)) x14)) :=
  (((h_20 op h0 x14 x15).symm).symm.trans (h_59 op h0 x14 x15))

private lemma h_67 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    x14 = (op (op x14 (op x15 x14)) (op (op (op x15 x15) (op x15 x15)) x14)) :=
  ((h_61 op h0 x14 x15).trans (congrArg (fun _hole => (op _hole (op (op (op x15 x15) (op x15 x15)) x14))) (h_28 op h0 x15 x14)))

private lemma h_68 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    x14 = (op (op x14 (op x15 x14)) (op x15 x14)) :=
  ((h_67 op h0 x14 x15).trans (congrArg (fun _hole => (op (op x14 (op x15 x14)) (op _hole x14))) ((sheffer_1 op h0) x15)))

private lemma h_70 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    x14 = (op (op x15 x14) (op x14 (op x15 x14))) :=
  ((h_68 op h0 x14 x15).trans (h_13 op h0 (op x14 (op x15 x14)) (op x15 x14)))

private lemma h_72 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    x14 = (op (op x15 x14) (op x14 x14)) :=
  ((h_70 op h0 x14 x15).trans (h_31 op h0 (op x15 x14) x14))

private lemma h_74 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    x14 = (op (op x14 x14) (op x15 x14)) :=
  ((h_72 op h0 x14 x15).trans ((h_10 op h0 x14 (op x15 x14)).symm))

private lemma h_76 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    x14 = (op (op x14 x15) (op x14 x14)) :=
  ((h_72 op h0 x14 x15).trans (congrArg (fun _hole => (op _hole (op x14 x14))) (h_13 op h0 x15 x14)))

private lemma h_79 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op x14 x14) = (op (op x15 (op x15 x14)) (op (op x14 x14) (op x14 x14))) :=
  ((h_72 op h0 (op x14 x14) x15).trans (congrArg (fun _hole => (op _hole (op (op x14 x14) (op x14 x14)))) (h_46 op h0 x15 x14)))

private lemma h_81 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op x14 x14) = (op (op x15 (op x15 x14)) x14) :=
  ((h_79 op h0 x14 x15).trans (congrArg (fun _hole => (op (op x15 (op x15 x14)) _hole)) ((sheffer_1 op h0) x14)))

private lemma h_84 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op x14 x14) = (op (op x15 (op x14 x15)) (op (op x14 x14) (op x14 x14))) :=
  ((h_72 op h0 (op x14 x14) x15).trans (congrArg (fun _hole => (op _hole (op (op x14 x14) (op x14 x14)))) ((h_31 op h0 x15 x14).symm)))

private lemma h_86 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op x14 x14) = (op (op x15 (op x14 x15)) x14) :=
  ((h_84 op h0 x14 x15).trans (congrArg (fun _hole => (op (op x15 (op x14 x15)) _hole)) ((sheffer_1 op h0) x14)))

private lemma h_88 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op (op x14 x14) (op (op x15 x14) (op x15 x14))) = (op (op x14 x14) x14) :=
  (((h_31 op h0 (op x14 x14) (op x15 x14)).symm).trans (congrArg (fun _hole => (op (op x14 x14) _hole)) ((h_72 op h0 x14 x15).symm)))

private lemma h_90 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    x14 = (op (op x14 x14) (op x14 x15)) :=
  ((h_74 op h0 x14 x15).trans (congrArg (fun _hole => (op (op x14 x14) _hole)) (h_13 op h0 x15 x14)))

private lemma h_93 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x14 (op x15 (op x15 x15))) (op x14 x16)) :=
  ((h_76 op h0 x14 x16).trans ((h_57 op h0 x14 x15 (op x14 x16)).symm))

private lemma h_96 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op (op x15 (op x15 x15)) x14) (op x14 x16)) :=
  ((h_76 op h0 x14 x16).trans ((h_54 op h0 x15 x14 (op x14 x16)).symm))

private lemma h_98 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op x14 x14) = (op x14 (op x15 (op x15 x14))) :=
  ((h_81 op h0 x14 x15).trans (h_13 op h0 (op x15 (op x15 x14)) x14))

private lemma h_100 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op x14 x14) = (op x14 (op x15 (op x14 x15))) :=
  ((h_86 op h0 x14 x15).trans (h_13 op h0 (op x15 (op x14 x15)) x14))

private lemma h_102 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 : α) :
    (op (op x14 x14) (op (op x15 x14) (op x15 x14))) = (op x14 (op x14 x14)) :=
  ((h_88 op h0 x14 x15).trans (h_10 op h0 x14 x14))

private lemma h_104 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op (op (op x14 x14) (op x14 x14)) x15) (op (op (op (op x16 x14) (op x16 x14)) (op (op x16 x14) (op x16 x14))) x15)) = (op (op x15 (op x14 (op x14 x14))) (op x15 (op (op x14 x14) (op (op x16 x14) (op x16 x14))))) :=
  ((((sheffer_3 op h0) x15 (op x14 x14) (op (op x16 x14) (op x16 x14))).symm).trans (congrArg (fun _hole => (op (op x15 _hole) (op x15 (op (op x14 x14) (op (op x16 x14) (op x16 x14)))))) (h_102 op h0 x14 x16)))

private lemma h_105 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 x15) (op (op (op (op x16 x14) (op x16 x14)) (op (op x16 x14) (op x16 x14))) x15)) = (op (op x15 (op x14 (op x14 x14))) (op x15 (op (op x14 x14) (op (op x16 x14) (op x16 x14))))) :=
  ((congrArg (fun _hole => (op (op _hole x15) (op (op (op (op x16 x14) (op x16 x14)) (op (op x16 x14) (op x16 x14))) x15))) ((sheffer_1 op h0) x14)).symm.trans (h_104 op h0 x14 x15 x16))

private lemma h_106 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 x15) (op (op x16 x14) x15)) = (op (op x15 (op x14 (op x14 x14))) (op x15 (op (op x14 x14) (op (op x16 x14) (op x16 x14))))) :=
  ((congrArg (fun _hole => (op (op x14 x15) (op _hole x15))) ((sheffer_1 op h0) (op x16 x14))).symm.trans (h_105 op h0 x14 x15 x16))

private lemma h_108 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 x15) (op (op x16 x14) x15)) = x15 :=
  ((h_106 op h0 x14 x15 x16).trans ((h_93 op h0 x15 x14 (op (op x14 x14) (op (op x16 x14) (op x16 x14)))).symm))

private lemma h_111 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x15) = (op x15 (op (op x16 (op x15 x15)) (op x14 x15))) :=
  (((h_108 op h0 (op x15 x15) (op x14 x15) x16).symm).trans (congrArg (fun _hole => (op _hole (op (op x16 (op x15 x15)) (op x14 x15)))) ((h_74 op h0 x15 x14).symm)))

private lemma h_114 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x14 x15) (op (op x16 x15) x14)) :=
  (((h_108 op h0 x15 x14 x16).symm).trans (congrArg (fun _hole => (op _hole (op (op x16 x15) x14))) (h_13 op h0 x15 x14)))

private lemma h_118 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x15 x14) (op x14 (op x16 x15))) :=
  (((h_108 op h0 x15 x14 x16).symm).trans (congrArg (fun _hole => (op (op x15 x14) _hole)) (h_13 op h0 (op x16 x15) x14)))

private lemma h_121 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op (op x15 (op x15 x16)) x14) (op (op x16 x16) x14)) :=
  (((h_108 op h0 (op x15 (op x15 x16)) x14 x16).symm).trans (congrArg (fun _hole => (op (op (op x15 (op x15 x16)) x14) (op _hole x14))) ((h_98 op h0 x16 x15).symm)))

private lemma h_124 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op (op x15 x16) x14) (op x15 x14)) :=
  (((h_108 op h0 (op x15 x16) x14 (op (op x14 (op x14 x14)) x15)).symm).trans (congrArg (fun _hole => (op (op (op x15 x16) x14) (op _hole x14))) ((h_96 op h0 x15 x14 x16).symm)))

private lemma h_126 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 x15) (op x14 x15)) = (op (op x14 x15) (op (op (op x16 x14) x15) x15)) :=
  ((h_100 op h0 (op x14 x15) (op (op x16 x14) x15)).trans (congrArg (fun _hole => (op (op x14 x15) (op (op (op x16 x14) x15) _hole))) (h_108 op h0 x14 x15 x16)))

private lemma h_128 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x14 x15) (op x14 (op x16 x15))) :=
  ((h_114 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op (op x14 x15) _hole)) (h_13 op h0 (op x16 x15) x14)))

private lemma h_131 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x14 (op x15 x16)) (op x15 x14)) :=
  ((h_114 op h0 x14 (op x15 x16) (op (op x14 (op x14 x14)) x15)).trans (congrArg (fun _hole => (op (op x14 (op x15 x16)) (op _hole x14))) ((h_96 op h0 x15 x14 x16).symm)))

private lemma h_133 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x14 x15) (op (op x15 x16) x14)) :=
  ((h_114 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op (op x14 x15) (op _hole x14))) (h_13 op h0 x16 x15)))

private lemma h_136 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 x15) x16) = (op (op (op (op x14 x15) x16) x15) x16) :=
  ((h_114 op h0 (op (op x14 x15) x16) x15 x16).trans (congrArg (fun _hole => (op (op (op (op x14 x15) x16) x15) _hole)) ((h_114 op h0 x16 x15 x14).symm)))

private lemma h_138 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 x15) (op x14 x15)) = (op (op x14 x15) (op (op (op x16 x15) x14) x14)) :=
  ((h_100 op h0 (op x14 x15) (op (op x16 x15) x14)).trans (congrArg (fun _hole => (op (op x14 x15) (op (op (op x16 x15) x14) _hole))) ((h_114 op h0 x14 x15 x16).symm)))

private lemma h_140 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x15 x14) (op (op x15 x16) x14)) :=
  ((h_124 op h0 x14 x15 x16).trans (h_13 op h0 (op (op x15 x16) x14) (op x15 x14)))

private lemma h_143 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 x16)) = (op (op x16 (op x14 (op x15 x16))) x14) :=
  ((h_140 op h0 (op x14 (op x15 x16)) x16 x14).trans (congrArg (fun _hole => (op (op x16 (op x14 (op x15 x16))) _hole)) ((h_118 op h0 x14 x16 x15).symm)))

private lemma h_146 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x14 (op x15 x16)) (op x14 x15)) :=
  ((h_128 op h0 x14 (op x15 x16) (op (op x14 (op x14 x14)) x15)).trans (congrArg (fun _hole => (op (op x14 (op x15 x16)) (op x14 _hole))) ((h_96 op h0 x15 x14 x16).symm)))

private lemma h_148 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x15) = (op (op (op x16 x15) (op x14 x15)) x14) :=
  ((h_118 op h0 (op x14 x15) (op x16 x15) x14).trans (congrArg (fun _hole => (op (op (op x16 x15) (op x14 x15)) _hole)) ((h_128 op h0 x14 x15 x16).symm)))

private lemma h_150 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x15 x14) (op x14 (op x15 x16))) :=
  ((h_131 op h0 x14 x15 x16).trans (h_13 op h0 (op x14 (op x15 x16)) (op x15 x14)))

private lemma h_152 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 x16)) = (op (op x15 (op x14 (op x15 x16))) x14) :=
  ((h_140 op h0 (op x14 (op x15 x16)) x15 x14).trans (congrArg (fun _hole => (op (op x15 (op x14 (op x15 x16))) _hole)) ((h_150 op h0 x14 x15 x16).symm)))

private lemma h_154 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x14 x15) (op x14 (op x15 x16))) :=
  ((h_146 op h0 x14 x15 x16).trans (h_13 op h0 (op x14 (op x15 x16)) (op x14 x15)))

private lemma h_156 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x15) = (op (op (op x14 x15) (op x15 x16)) x14) :=
  ((h_154 op h0 (op x14 x15) (op x15 x16) x14).trans (congrArg (fun _hole => (op (op (op x14 x15) (op x15 x16)) _hole)) ((h_133 op h0 x14 x15 x16).symm)))

private lemma h_158 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x15) = (op x14 (op (op x16 x15) (op x14 x15))) :=
  ((h_148 op h0 x14 x15 x16).trans (h_13 op h0 (op (op x16 x15) (op x14 x15)) x14))

private lemma h_160 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x15) = (op x14 (op (op x14 x15) (op x15 x16))) :=
  ((h_156 op h0 x14 x15 x16).trans (h_13 op h0 (op (op x14 x15) (op x15 x16)) x14))

private lemma h_162 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 x15) x16) = (op x16 (op (op (op x14 x15) x16) x15)) :=
  ((h_136 op h0 x14 x15 x16).trans (h_13 op h0 (op (op (op x14 x15) x16) x15) x16))

private lemma h_164 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 x15) x16) = (op x16 (op x15 (op (op x14 x15) x16))) :=
  ((h_162 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op x16 _hole)) (h_13 op h0 (op (op x14 x15) x16) x15)))

private lemma h_166 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 x16)) = (op x14 (op x16 (op x14 (op x15 x16)))) :=
  ((h_143 op h0 x14 x15 x16).trans (h_13 op h0 (op x16 (op x14 (op x15 x16))) x14))

private lemma h_168 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 x16)) = (op x14 (op x15 (op x14 (op x15 x16)))) :=
  ((h_152 op h0 x14 x15 x16).trans (h_13 op h0 (op x15 (op x14 (op x15 x16))) x14))

private lemma h_170 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x15) = (op x15 (op (op x16 (op x15 x16)) (op x14 x15))) :=
  ((h_111 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op x15 (op _hole (op x14 x15)))) ((h_31 op h0 x16 x15).symm)))

private lemma h_172 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op (op (op x14 x14) (op x14 x14)) (op (op x15 (op x15 x14)) x16)) (op (op x16 x16) (op (op x15 (op x15 x14)) x16))) = (op x16 (op (op (op x15 (op x15 x14)) x16) (op (op x14 x14) x16))) :=
  ((((sheffer_3 op h0) (op (op x15 (op x15 x14)) x16) (op x14 x14) x16).symm).trans (congrArg (fun _hole => (op _hole (op (op (op x15 (op x15 x14)) x16) (op (op x14 x14) x16)))) ((h_121 op h0 x16 x15 x14).symm)))

private lemma h_173 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 (op (op x15 (op x15 x14)) x16)) (op (op x16 x16) (op (op x15 (op x15 x14)) x16))) = (op x16 (op (op (op x15 (op x15 x14)) x16) (op (op x14 x14) x16))) :=
  ((congrArg (fun _hole => (op (op _hole (op (op x15 (op x15 x14)) x16)) (op (op x16 x16) (op (op x15 (op x15 x14)) x16)))) ((sheffer_1 op h0) x14)).symm.trans (h_172 op h0 x14 x15 x16))

private lemma h_175 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 (op (op x15 (op x15 x14)) x16)) x16) = (op x16 (op (op (op x15 (op x15 x14)) x16) (op (op x14 x14) x16))) :=
  ((congrArg (fun _hole => (op (op x14 (op (op x15 (op x15 x14)) x16)) _hole)) ((h_74 op h0 x16 (op x15 (op x15 x14))).symm)).symm.trans (h_173 op h0 x14 x15 x16))

private lemma h_177 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 (op (op x15 (op x15 x14)) x16)) x16) = (op x16 x16) :=
  ((h_175 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op x16 _hole)) ((h_121 op h0 x16 x15 x14).symm)))

private lemma h_179 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 (op (op x16 (op x16 x15)) x14))) = (op x14 x14) :=
  ((h_13 op h0 (op x15 (op (op x16 (op x16 x15)) x14)) x14).symm.trans (h_177 op h0 x15 x16 x14))

private lemma h_182 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x14) = (op (op x15 (op x15 (op x16 (op x14 x16)))) x14) :=
  (((h_179 op h0 x14 (op x16 (op x14 x16)) x15).symm).trans ((h_170 op h0 (op x15 (op x15 (op x16 (op x14 x16)))) x14 x16).symm))

private lemma h_184 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x14) = (op x14 (op x15 (op x15 (op x16 (op x14 x16))))) :=
  ((h_182 op h0 x14 x15 x16).trans (h_13 op h0 (op x15 (op x15 (op x16 (op x14 x16)))) x14))

private lemma h_187 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x13 x14 x15 x16 : α) :
    (op (op x14 (op x15 (op x15 x15))) (op x14 (op x15 (op x15 x15)))) = (op (op x16 (op x16 (op x13 (op (op x14 (op x15 (op x15 x15))) x13)))) (op x14 x14)) :=
  ((h_184 op h0 (op x14 (op x15 (op x15 x15))) x16 x13).trans (h_57 op h0 x14 x15 (op x16 (op x16 (op x13 (op (op x14 (op x15 (op x15 x15))) x13))))))

private lemma h_189 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x13 x14 x15 x16 : α) :
    x14 = (op (op x15 (op x15 (op x16 (op (op x14 (op x13 (op x13 x13))) x16)))) (op x14 x14)) :=
  (((h_93 op h0 x14 x13 (op x13 (op x13 x13))).symm).symm.trans (h_187 op h0 x16 x14 x13 x15))

private lemma h_191 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x15 (op x15 (op x14 x16))) (op x14 x14)) :=
  ((h_189 op h0 x14 x14 x15 x16).trans (congrArg (fun _hole => (op (op x15 (op x15 _hole)) (op x14 x14))) ((h_44 op h0 x14 x16 x14).symm)))

private lemma h_193 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x14) = (op x14 (op x15 (op (op x16 (op x14 x16)) x15))) :=
  ((h_184 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op x14 (op x15 _hole))) (h_13 op h0 x15 (op x16 (op x14 x16)))))

private lemma h_196 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x15 (op x15 (op x16 x14))) (op x14 x14)) :=
  ((h_191 op h0 x14 x15 (op x15 (op x16 x14))).trans (congrArg (fun _hole => (op (op x15 _hole) (op x14 x14))) ((h_166 op h0 x15 x16 x14).symm)))

private lemma h_199 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x13 x14 x15 x16 : α) :
    x14 = (op (op (op x15 (op x15 (op x16 x13))) x14) (op x14 x13)) :=
  ((h_150 op h0 x14 (op x15 (op x15 (op x16 x13))) (op x13 x13)).trans (congrArg (fun _hole => (op (op (op x15 (op x15 (op x16 x13))) x14) (op x14 _hole))) ((h_196 op h0 x13 x15 x16).symm)))

private lemma h_202 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x14) = (op x14 (op (op x15 (op (op x14 x15) x16)) x15)) :=
  ((h_193 op h0 x14 (op x15 (op (op x14 x15) x16)) x15).trans (congrArg (fun _hole => (op x14 (op (op x15 (op (op x14 x15) x16)) _hole))) ((h_154 op h0 x15 (op x14 x15) x16).symm)))

private lemma h_205 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x14) = (op x14 (op (op (op x15 (op x14 x16)) x16) x16)) :=
  ((h_193 op h0 x14 (op (op x15 (op x14 x16)) x16) x16).trans (congrArg (fun _hole => (op x14 (op (op (op x15 (op x14 x16)) x16) _hole))) ((h_114 op h0 x16 (op x14 x16) x15).symm)))

private lemma h_207 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x14) = (op x14 (op x15 (op x15 (op (op x14 x15) x16)))) :=
  ((h_202 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op x14 _hole)) (h_13 op h0 (op x15 (op (op x14 x15) x16)) x15)))

private lemma h_209 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x14) = (op x14 (op x15 (op (op x16 (op x14 x15)) x15))) :=
  ((h_205 op h0 x14 x16 x15).trans (congrArg (fun _hole => (op x14 _hole)) (h_13 op h0 (op (op x16 (op x14 x15)) x15) x15)))

private lemma h_211 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x14) = (op x14 (op x15 (op x15 (op x16 (op x14 x15))))) :=
  ((h_209 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op x14 (op x15 _hole))) (h_13 op h0 (op x16 (op x14 x15)) x15)))

private lemma h_214 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x14) = (op x14 (op (op x14 (op (op x15 x14) x16)) (op (op x14 (op (op x15 x14) x16)) (op x15 x15)))) :=
  ((h_211 op h0 x14 (op x14 (op (op x15 x14) x16)) x15).trans (congrArg (fun _hole => (op x14 (op (op x14 (op (op x15 x14) x16)) (op (op x14 (op (op x15 x14) x16)) _hole)))) ((h_207 op h0 x15 x14 x16).symm)))

private lemma h_216 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 x14) = (op x14 (op x15 (op x14 (op (op x15 x14) x16)))) :=
  ((h_214 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op x14 _hole)) ((h_42 op h0 x15 (op x14 (op (op x15 x14) x16))).symm)))

private lemma h_219 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 (op (op x14 x15) x16))) = (op x14 (op x15 x15)) :=
  ((h_168 op h0 x14 x15 (op (op x14 x15) x16)).trans (congrArg (fun _hole => (op x14 _hole)) ((h_216 op h0 x15 x14 x16).symm)))

private lemma h_222 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 x15)) = (op x14 (op (op x16 (op x14 x15)) x15)) :=
  (((h_219 op h0 x14 x15 (op (op x16 (op x14 x15)) x15)).symm).trans (congrArg (fun _hole => (op x14 _hole)) ((h_164 op h0 x16 (op x14 x15) x15).symm)))

private lemma h_224 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 x15)) = (op x14 (op x15 (op x16 (op x14 x15)))) :=
  ((h_222 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op x14 _hole)) (h_13 op h0 (op x16 (op x14 x15)) x15)))

private lemma h_226 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op (op (op x15 x16) (op x15 x16)) (op x14 (op x15 x16)))) = (op (op (op x14 (op x15 x16)) (op x14 (op x15 x16))) (op (op (op x15 x15) x14) (op (op x16 x16) x14))) :=
  ((congrArg (fun _hole => (op _hole (op (op (op x15 x16) (op x15 x16)) (op x14 (op x15 x16))))) ((h_90 op h0 x14 (op x15 x16)).symm)).symm.trans (h_4 op h0 x14 x15 x16))

private lemma h_228 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 x16)) = (op (op (op x14 (op x15 x16)) (op x14 (op x15 x16))) (op (op (op x15 x15) x14) (op (op x16 x16) x14))) :=
  (((h_158 op h0 x14 (op x15 x16) (op x15 x16)).symm).symm.trans (h_226 op h0 x14 x15 x16))

private lemma h_230 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x13 x14 x15 x16 : α) :
    x14 = (op (op x14 x15) (op (op x16 (op x16 (op x13 x15))) x14)) :=
  ((h_199 op h0 x15 x14 x16 x13).trans (h_13 op h0 (op (op x16 (op x16 (op x13 x15))) x14) (op x14 x15)))

private lemma h_233 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x13 x14 x15 x16 : α) :
    x14 = (op (op x14 (op x15 (op x16 x13))) (op (op x16 (op x16 (op x13 x13))) x14)) :=
  ((h_230 op h0 x13 x14 (op x15 (op x16 x13)) x16).trans (congrArg (fun _hole => (op (op x14 (op x15 (op x16 x13))) (op (op x16 _hole) x14))) ((h_224 op h0 x16 x13 x15).symm)))

private lemma h_235 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x13 x14 x15 x16 : α) :
    x14 = (op (op x14 (op x15 (op x16 x13))) (op (op x13 x16) x14)) :=
  ((h_233 op h0 x13 x14 x15 x16).trans (congrArg (fun _hole => (op (op x14 (op x15 (op x16 x13))) (op _hole x14))) ((h_42 op h0 x13 x16).symm)))

private lemma h_237 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op (op x15 x16) x14) (op x14 (op x14 (op x16 x15)))) :=
  ((h_235 op h0 x15 x14 x14 x16).trans (h_13 op h0 (op x14 (op x14 (op x16 x15))) (op (op x15 x16) x14)))

private lemma h_240 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x14 (op (op x15 x16) (op x16 x15)))) = (op x14 (op x16 x15)) :=
  ((h_51 op h0 x14 (op (op x15 x16) (op x16 x15)) (op x16 x15)).trans (congrArg (fun _hole => (op x14 _hole)) ((h_237 op h0 (op x16 x15) x15 x16).symm)))

private lemma h_243 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 x16)) = (op x14 (op x14 (op (op x16 x15) (op x16 x15)))) :=
  (((h_240 op h0 x14 x16 x15).symm).trans (congrArg (fun _hole => (op x14 (op x14 (op (op x16 x15) _hole)))) (h_13 op h0 x15 x16)))

private lemma h_245 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 x16)) = (op (op x16 x15) x14) :=
  ((h_243 op h0 x14 x15 x16).trans ((h_42 op h0 (op x16 x15) x14).symm))

private lemma h_248 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 (op x15 x15)) x16) = (op x16 (op x14 (op x14 x15))) :=
  (((h_245 op h0 x16 (op x15 x15) x14).symm).trans (congrArg (fun _hole => (op x16 _hole)) (h_39 op h0 x15 x14)))

private lemma h_251 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x13 x14 x15 x16 : α) :
    (op x14 (op (op x15 x16) x13)) = (op (op (op x16 x15) x13) x14) :=
  ((h_245 op h0 x14 (op x15 x16) x13).trans (congrArg (fun _hole => (op _hole x14)) (h_245 op h0 x13 x15 x16)))

private lemma h_254 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x13 x14 x15 x16 : α) :
    (op (op x14 x15) (op x16 x13)) = (op (op x15 x14) (op x13 x16)) :=
  ((h_245 op h0 (op x14 x15) x16 x13).trans (h_245 op h0 (op x13 x16) x14 x15))

private lemma h_256 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x13 x14 x15 x16 : α) :
    x14 = (op (op (op x15 x16) x14) (op (op x13 (op x16 x15)) x14)) :=
  ((h_235 op h0 x15 x14 x13 x16).trans ((h_245 op h0 (op (op x15 x16) x14) (op x13 (op x16 x15)) x14).symm))

private lemma h_259 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x13 x14 x15 x16 : α) :
    (op (op (op x14 x15) x16) x13) = (op x13 (op x16 (op x15 x14))) :=
  (((h_251 op h0 x16 x13 x15 x14).symm).trans (congrArg (fun _hole => (op x13 _hole)) (h_13 op h0 (op x15 x14) x16)))

private lemma h_261 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x13 x14 x15 x16 : α) :
    (op x14 (op (op x15 x16) x13)) = (op (op x13 (op x16 x15)) x14) :=
  ((h_251 op h0 x13 x14 x15 x16).trans (congrArg (fun _hole => (op _hole x14)) (h_13 op h0 (op x16 x15) x13)))

private lemma h_263 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 x15) (op x14 x15)) = (op (op x14 x15) (op x15 (op x15 (op x14 x16)))) :=
  ((h_126 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op (op x14 x15) _hole)) (h_259 op h0 x15 x16 x14 x15)))

private lemma h_265 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 x15) (op x14 x15)) = (op (op x14 x15) (op x14 (op x14 (op x15 x16)))) :=
  ((h_138 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op (op x14 x15) _hole)) (h_259 op h0 x14 x16 x15 x14)))

private lemma h_267 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 (op (op x15 x15) x16)) x16) = (op (op (op x16 (op x15 x14)) (op x16 (op x15 x14))) (op (op (op x15 x15) x16) (op (op x14 x14) x16))) :=
  ((congrArg (fun _hole => (op (op x14 (op (op x15 x15) x16)) _hole)) ((h_74 op h0 x16 (op x15 x15)).symm)).symm.trans (h_6 op h0 x14 x15 x16))

private lemma h_269 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op (op x14 (op x15 x15)) x16)) = (op (op (op x14 (op x15 x16)) (op x14 (op x15 x16))) (op (op (op x15 x15) x14) (op (op x16 x16) x14))) :=
  (((h_261 op h0 x16 x14 x14 (op x15 x15)).symm).symm.trans (h_267 op h0 x16 x15 x14))

private lemma h_271 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op (op x14 (op x15 x15)) x16)) = (op x14 (op x15 x16)) :=
  ((h_269 op h0 x14 x15 x16).trans ((h_228 op h0 x14 x15 x16).symm))

private lemma h_272 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 x16)) = (op x14 (op x16 (op x14 (op x14 x15)))) :=
  (((h_271 op h0 x14 x15 x16).symm).trans (congrArg (fun _hole => (op x14 _hole)) (h_248 op h0 x14 x15 x16)))

private lemma h_274 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x13 x14 x15 x16 : α) :
    (op x14 (op (op (op x14 x15) (op x15 x16)) x13)) = (op x14 (op x13 (op x14 (op x14 x15)))) :=
  ((h_272 op h0 x14 (op (op x14 x15) (op x15 x16)) x13).trans (congrArg (fun _hole => (op x14 (op x13 (op x14 _hole)))) ((h_160 op h0 x14 x15 x16).symm)))

private lemma h_276 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x13 x14 x15 x16 : α) :
    (op x14 (op (op (op x14 x15) (op x15 x16)) x13)) = (op x14 (op x15 x13)) :=
  ((h_274 op h0 x13 x14 x15 x16).trans ((h_272 op h0 x14 x15 x13).symm))

private lemma h_279 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x15 x16)) = (op x14 (op x16 (op x16 (op x14 x15)))) :=
  (((h_276 op h0 x16 x14 x15 (op x15 x15)).symm).trans (congrArg (fun _hole => (op x14 _hole)) ((h_48 op h0 x16 (op x14 x15) x15).symm)))

private lemma h_282 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op (op x14 (op x14 (op x15 x16))) (op x15 x15)) = (op (op x14 (op x14 (op x15 x16))) (op x15 (op x16 x14))) :=
  (((h_31 op h0 (op x14 (op x14 (op x15 x16))) x15).symm).trans (congrArg (fun _hole => (op (op x14 (op x14 (op x15 x16))) _hole)) ((h_279 op h0 x15 x16 x14).symm)))

private lemma h_284 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x15 (op x15 (op x14 x16))) (op x14 (op x16 x15))) :=
  (((h_191 op h0 x14 x15 x16).symm).symm.trans (h_282 op h0 x15 x14 x16))

private lemma h_286 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x14 (op x15 x16)) (op (op (op x14 x15) x16) x16)) :=
  ((h_284 op h0 x14 x16 x15).trans ((h_261 op h0 x16 (op x14 (op x15 x16)) (op x14 x15) x16).symm))

private lemma h_288 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    x14 = (op (op x14 (op x15 x16)) (op x16 (op x16 (op x15 x14)))) :=
  ((h_286 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op (op x14 (op x15 x16)) _hole)) (h_259 op h0 x16 x14 x15 x16)))

private lemma h_291 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x14 (op x15 x16))) = (op (op (op x15 x14) (op x14 (op x14 (op x15 x16)))) x16) :=
  (((h_108 op h0 (op x15 x14) (op x14 (op x14 (op x15 x16))) x16).symm).trans (congrArg (fun _hole => (op (op (op x15 x14) (op x14 (op x14 (op x15 x16)))) _hole)) ((h_288 op h0 x16 x15 x14).symm)))

private lemma h_293 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x14 (op x15 x16))) = (op (op (op x15 x14) (op x15 x14)) x16) :=
  ((h_291 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op _hole x16)) ((h_263 op h0 x15 x14 x16).symm)))

private lemma h_296 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x14 (op x15 x16))) = (op (op (op x14 x15) (op x14 (op x14 (op x15 x16)))) x16) :=
  ((h_256 op h0 x16 (op x14 (op x14 (op x15 x16))) x14 x15).trans (congrArg (fun _hole => (op (op (op x14 x15) (op x14 (op x14 (op x15 x16)))) _hole)) ((h_288 op h0 x16 x15 x14).symm)))

private lemma h_298 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x14 (op x15 x16))) = (op (op (op x14 x15) (op x14 x15)) x16) :=
  ((h_296 op h0 x14 x15 x16).trans (congrArg (fun _hole => (op _hole x16)) ((h_265 op h0 x14 x15 x16).symm)))

private lemma h_300 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x14 x15 x16 : α) :
    (op x14 (op x14 (op x15 x16))) = (op x15 (op x15 (op x14 x16))) :=
  ((h_298 op h0 x14 x15 x16).trans ((h_293 op h0 x15 x14 x16).symm))

private lemma h_307 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 x2 : α) :
    (op (op x2 x2) (op (op x2 x2) (op (op x1 x1) (op x0 x0)))) = (op (op x2 x2) (op (op x2 x2) (op (op x0 x0) (op x1 x1)))) :=
  (rfl.trans (congrArg (fun _hole => (op (op x2 x2) _hole)) (h_254 op h0 (op x0 x0) x2 x2 (op x1 x1))))

private lemma h_356 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op (op x0 (op x1 x1)) (op x1 (op x1 (op x0 x0)))) = x0 :=
  ((congrArg (fun _hole => (op (op x0 (op x1 x1)) _hole)) (h_42 op h0 x0 x1)).symm.trans ((h_146 op h0 x0 x1 x1).symm))

private lemma h_359 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 x2 : α) :
    (op (op x2 x2) (op (op x2 x2) (op (op x1 x1) (op x0 x0)))) = (op (op x0 x0) (op (op x0 x0) (op (op x2 x2) (op x1 x1)))) :=
  ((h_307 op h0 x0 x1 x2).trans (h_300 op h0 (op x2 x2) (op x0 x0) (op x1 x1)))

private lemma h_360 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op (op x0 (op x1 x1)) (op x1 (op (op x0 x0) (op x0 x0)))) = x0 :=
  ((congrArg (fun _hole => (op (op x0 (op x1 x1)) _hole)) ((h_46 op h0 x1 (op x0 x0)).symm)).symm.trans (h_356 op h0 x0 x1))

private lemma h_361 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 x2 : α) :
    (op (op x2 x2) (op (op x2 x2) (op (op x1 x1) (op x0 x0)))) = (op (op x0 x0) (op (op x2 (op x2 x2)) (op (op x2 x2) (op x1 x1)))) :=
  ((h_359 op h0 x0 x1 x2).trans (h_50 op h0 (op x0 x0) (op (op x2 x2) (op x1 x1)) x2))

private lemma h_362 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op (op x0 (op x1 x1)) (op (op (op x1 x1) (op x1 x1)) (op (op x0 x0) (op x0 x0)))) = x0 :=
  ((congrArg (fun _hole => (op (op x0 (op x1 x1)) (op _hole (op (op x0 x0) (op x0 x0))))) (((sheffer_1 op h0) x1).symm)).symm.trans (h_360 op h0 x0 x1))

private lemma h_363 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 x2 : α) :
    (op (op x2 x2) (op (op x2 x2) (op (op x1 x1) (op x0 x0)))) = (op (op (op (op x1 x1) (op x2 x2)) (op x2 (op x2 x2))) (op x0 x0)) :=
  ((h_361 op h0 x0 x1 x2).trans ((h_259 op h0 (op x0 x0) (op x1 x1) (op x2 x2) (op x2 (op x2 x2))).symm))

private lemma h_364 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op (op x0 (op x1 x1)) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))) = x0 :=
  ((congrArg (fun _hole => (op (op x0 (op x1 x1)) _hole)) (h_10 op h0 (op x1 x1) (op (op x0 x0) (op x0 x0)))).symm.trans (h_362 op h0 x0 x1))

private lemma h_365 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 x2 : α) :
    (op (op x2 x2) (op (op x2 x2) (op (op x1 x1) (op x0 x0)))) = (op (op x0 x0) (op (op (op x1 x1) (op x2 x2)) (op (op x1 x1) (op x2 x2)))) :=
  ((h_363 op h0 x0 x1 x2).trans (h_57 op h0 (op (op x1 x1) (op x2 x2)) x2 (op x0 x0)))

private lemma h_366 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op x0 (op x1 x1))) = x0 :=
  ((h_13 op h0 (op x0 (op x1 x1)) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))).symm.trans (h_364 op h0 x0 x1))

private lemma h_367 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 x2 : α) :
    (op (op x1 x1) (op (op x1 x1) (op (op x2 x2) (op x0 x0)))) = (op (op x0 x0) (op (op (op x1 x1) (op x2 x2)) (op (op x1 x1) (op x2 x2)))) :=
  ((h_300 op h0 (op x2 x2) (op x1 x1) (op x0 x0)).symm.trans (h_365 op h0 x0 x1 x2))

private lemma h_368 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))))) = x0 :=
  ((h_42 op h0 (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op x0 (op x1 x1))).symm.trans (h_366 op h0 x0 x1))

private lemma h_369 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 x2 : α) :
    (op (op x1 x1) (op (op x1 x1) (op (op x0 x0) (op x2 x2)))) = (op (op x0 x0) (op (op (op x1 x1) (op x2 x2)) (op (op x1 x1) (op x2 x2)))) :=
  ((congrArg (fun _hole => (op (op x1 x1) _hole)) (h_254 op h0 (op x0 x0) x1 x1 (op x2 x2))).symm.trans (h_367 op h0 x0 x1 x2))

private lemma h_370 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op (op x0 (op x1 x1)) (op (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))) (op x1 (op x1 x1)))) = x0 :=
  ((h_51 op h0 (op x0 (op x1 x1)) (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))) x1).symm.trans (h_368 op h0 x0 x1))

private lemma h_371 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 x2 : α) :
    (op (op (op (op x0 x0) (op x1 x1)) (op (op x0 x0) (op x1 x1))) (op x2 x2)) = (op (op x0 x0) (op (op (op x1 x1) (op x2 x2)) (op (op x1 x1) (op x2 x2)))) :=
  ((h_293 op h0 (op x1 x1) (op x0 x0) (op x2 x2)).symm.trans (h_369 op h0 x0 x1 x2))

private lemma h_372 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op (op (op x1 x1) (op (op x1 x1) (op x0 x0))) (op (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))) (op x1 (op x1 x1)))) = x0 :=
  ((congrArg (fun _hole => (op _hole (op (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))) (op x1 (op x1 x1))))) (h_42 op h0 x0 (op x1 x1))).symm.trans (h_370 op h0 x0 x1))

private lemma h_373 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op (op (op (op x0 x0) (op x0 x0)) (op x1 x1)) (op (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))) (op x1 (op x1 x1)))) = x0 :=
  ((congrArg (fun _hole => (op _hole (op (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))) (op x1 (op x1 x1))))) ((h_39 op h0 (op x0 x0) (op x1 x1)).symm)).symm.trans (h_372 op h0 x0 x1))

private lemma h_374 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op (op (op (op (op (op x0 x0) (op x0 x0)) (op x1 x1)) (op (op (op x0 x0) (op x0 x0)) (op x1 x1))) (op x1 (op x1 x1))) (op (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))) (op x1 (op x1 x1)))) = x0 :=
  ((congrArg (fun _hole => (op _hole (op (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))) (op x1 (op x1 x1))))) ((h_3 op h0 (op (op (op x0 x0) (op x0 x0)) (op x1 x1)) x1).symm)).symm.trans (h_373 op h0 x0 x1))

private lemma h_375 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op (op (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))) (op x1 (op x1 x1))) (op (op (op (op (op x0 x0) (op x0 x0)) (op x1 x1)) (op (op (op x0 x0) (op x0 x0)) (op x1 x1))) (op (op (op (op x0 x0) (op x0 x0)) (op x1 x1)) (op (op (op x0 x0) (op x0 x0)) (op x1 x1))))) = x0 :=
  ((h_57 op h0 (op (op (op (op x0 x0) (op x0 x0)) (op x1 x1)) (op (op (op x0 x0) (op x0 x0)) (op x1 x1))) x1 (op (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))) (op x1 (op x1 x1)))).symm.trans (h_374 op h0 x0 x1))

private lemma h_376 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op (op (op (op (op (op x0 x0) (op x0 x0)) (op x1 x1)) (op (op (op x0 x0) (op x0 x0)) (op x1 x1))) (op (op (op (op x0 x0) (op x0 x0)) (op x1 x1)) (op (op (op x0 x0) (op x0 x0)) (op x1 x1)))) (op (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))) (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))))) = x0 :=
  ((h_57 op h0 (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))) x1 (op (op (op (op (op x0 x0) (op x0 x0)) (op x1 x1)) (op (op (op x0 x0) (op x0 x0)) (op x1 x1))) (op (op (op (op x0 x0) (op x0 x0)) (op x1 x1)) (op (op (op x0 x0) (op x0 x0)) (op x1 x1))))).symm.trans (h_375 op h0 x0 x1))

private lemma huntington_1 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op (op x0 x0) (op x1 x1)) = (op (op x1 x1) (op x0 x0)) :=
  (h_10 op h0 x0 (op x1 x1))

private lemma huntington_2 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 x2 : α) :
    (op (op x0 x0) (op (op (op x1 x1) (op x2 x2)) (op (op x1 x1) (op x2 x2)))) = (op (op (op (op x0 x0) (op x1 x1)) (op (op x0 x0) (op x1 x1))) (op x2 x2)) :=
  ((h_371 op h0 x0 x1 x2).symm)

private lemma huntington_3 {α : Type*} (op : α → α → α) (h0 : OMA.S_mo_188717.WolframAxiom op) (x0 x1 : α) :
    (op (op (op (op (op (op x0 x0) (op x0 x0)) (op x1 x1)) (op (op (op x0 x0) (op x0 x0)) (op x1 x1))) (op (op (op (op x0 x0) (op x0 x0)) (op x1 x1)) (op (op (op x0 x0) (op x0 x0)) (op x1 x1)))) (op (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))) (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1))) (op (op (op x0 x0) (op x0 x0)) (op (op x1 x1) (op x1 x1)))))) = x0 :=
  (h_376 op h0 x0 x1)


end OMA.P_mo_188717
theorem OMA.solution : type_of% @OMA.S_mo_188717.main := by
  intro α hne op hW
  let c := OMA.S_mo_188717.strokeCompl op
  let sup := OMA.S_mo_188717.strokeSup op
  let inf := OMA.S_mo_188717.strokeInf op
  have hcc : ∀ a : α, c (c a) = a := fun a => OMA.P_mo_188717.sheffer_1 op hW a
  have hsup_comm : ∀ a b : α, sup a b = sup b a := fun a b => OMA.P_mo_188717.huntington_1 op hW a b
  have hsup_assoc : ∀ a b c' : α, sup a (sup b c') = sup (sup a b) c' :=
    fun a b c' => OMA.P_mo_188717.huntington_2 op hW a b c'
  have hhunt : ∀ a b : α, sup (c (sup (c a) b)) (c (sup (c a) (c b))) = a :=
    fun a b => OMA.P_mo_188717.huntington_3 op hW a b
  have hop_comm : ∀ a b : α, op a b = op b a := fun a b => by
    calc op a b = op (c (c a)) (c (c b)) := by rw [hcc a, hcc b]
      _ = sup (c a) (c b) := rfl
      _ = sup (c b) (c a) := hsup_comm (c a) (c b)
      _ = op (c (c b)) (c (c a)) := rfl
      _ = op b a := by rw [hcc b, hcc a]
  have hcompl_inf : ∀ a b : α, c (inf a b) = op a b := fun a b => hcc (op a b)
  have hinf_comm : ∀ a b : α, inf a b = inf b a := fun a b => by
    change op (op a b) (op a b) = op (op b a) (op b a)
    rw [hop_comm a b]
  have hdemorgan_sup : ∀ a b : α, c (sup a b) = inf (c a) (c b) := fun a b => by
    change op (sup a b) (sup a b) = op (op (c a) (c b)) (op (c a) (c b))
    have h1 : op (c a) (c b) = sup a b := by
      change op (op a a) (op b b) = op (op a a) (op b b)
      rfl
    rw [h1]
  have hinf_def : ∀ a b : α, inf a b = c (sup (c a) (c b)) := fun a b => by
    change op (op a b) (op a b) = c (op (c (c a)) (c (c b)))
    rw [hcc a, hcc b]
    rfl
  have hinf_assoc : ∀ a b d : α, inf a (inf b d) = inf (inf a b) d := fun a b d => by
    rw [hinf_def a (inf b d), hinf_def b d, hcc (sup (c b) (c d)), hsup_assoc (c a) (c b) (c d),
      ← hcc (sup (c a) (c b)), ← hinf_def a b, ← hinf_def (inf a b) d]
  have hop_top : ∀ a b : α, op a (sup b (c b)) = c a := fun a b => by
    have h2 := OMA.P_mo_188717.sheffer_2 op hW a (c b)
    change op a (op (c b) (op (c b) (c b))) = op a a at h2
    change op a (op (c b) (c (c b))) = op a a
    exact h2
  have hsup_bot_right : ∀ a b : α, sup a (c (sup b (c b))) = a := fun a b => by
    have h1 := hop_top (c a) b
    change op (c a) (sup b (c b)) = c (c a) at h1
    rw [hcc a] at h1
    calc sup a (c (sup b (c b))) = op (c a) (c (c (sup b (c b)))) := rfl
      _ = op (c a) (sup b (c b)) := by rw [hcc (sup b (c b))]
      _ = a := h1
  let a0 : α := Classical.arbitrary α
  let top : α := sup a0 (c a0)
  let bot : α := c top
  have hbot_eq : ∀ b : α, c (sup b (c b)) = bot := fun b => by
    calc c (sup b (c b)) = sup (c (sup b (c b))) bot := (hsup_bot_right (c (sup b (c b))) a0).symm
      _ = sup bot (c (sup b (c b))) := hsup_comm _ _
      _ = bot := hsup_bot_right bot b
  have htop_eq : ∀ b : α, sup b (c b) = top := fun b => by
    calc sup b (c b) = c (c (sup b (c b))) := (hcc _).symm
      _ = c bot := by rw [hbot_eq b]
      _ = top := hcc top
  have hinf_compl : ∀ a : α, inf a (c a) = bot := fun a => by
    rw [hinf_def a (c a), hcc a, hsup_comm (c a) a, htop_eq a]
  have hsup_idem : ∀ a : α, sup a a = a := fun a => by
    have h1 := hhunt (c a) (c a)
    rw [hcc a, htop_eq a] at h1
    have h2 : c (sup a a) = c a := by
      calc c (sup a a) = sup (c (sup a a)) bot := (hsup_bot_right (c (sup a a)) a0).symm
        _ = sup bot (c (sup a a)) := hsup_comm _ _
        _ = c a := h1
    calc sup a a = c (c (sup a a)) := (hcc _).symm
      _ = c (c a) := by rw [h2]
      _ = a := hcc a
  have htop_sup : ∀ a : α, sup top a = top := fun a => by
    calc sup top a = sup (sup (c a) a) a := by rw [hsup_comm (c a) a, htop_eq a]
      _ = sup (c a) (sup a a) := (hsup_assoc (c a) a a).symm
      _ = sup (c a) a := by rw [hsup_idem a]
      _ = top := by rw [hsup_comm (c a) a, htop_eq a]
  have htop_inf : ∀ a : α, inf top a = a := fun a => by
    rw [hinf_def]
    change c (sup bot (c a)) = a
    rw [hsup_comm bot (c a), hsup_bot_right (c a) a0, hcc a]
  have hinf_top : ∀ a : α, inf a top = a := fun a => (hinf_comm a top).trans (htop_inf a)
  have hsup_inf_distrib : ∀ a b d : α, sup a (inf b d) = inf (sup a b) (sup a d) := fun a b d => by
    have h3 := OMA.P_mo_188717.sheffer_3 op hW (c a) b d
    change c (op (c a) (op b d)) = op (op (c b) (c a)) (op (c d) (c a)) at h3
    have hlhs : op (c a) (op b d) = sup a (inf b d) := by
      change op (c a) (op b d) = op (c a) (c (c (op b d)))
      rw [hcc (op b d)]
    have hcrhs1 : op (c b) (c a) = sup b a := rfl
    have hcrhs2 : op (c d) (c a) = sup d a := rfl
    rw [hlhs, hcrhs1, hcrhs2, hsup_comm b a, hsup_comm d a] at h3
    have hc4 : c (c (sup a (inf b d))) = c (op (sup a b) (sup a d)) := congrArg c h3
    rw [hcc (sup a (inf b d))] at hc4
    exact hc4
  have hinf_sup_distrib : ∀ a b d : α, inf a (sup b d) = sup (inf a b) (inf a d) := fun a b d => by
    have h1 := hsup_inf_distrib (c a) (c b) (c d)
    have hc1 : c (sup (c a) (inf (c b) (c d))) = c (inf (sup (c a) (c b)) (sup (c a) (c d))) :=
      congrArg c h1
    have hL : c (sup (c a) (inf (c b) (c d))) = inf a (sup b d) := by
      rw [hinf_def a (sup b d), hdemorgan_sup b d]
    have hR : c (inf (sup (c a) (c b)) (sup (c a) (c d))) = sup (inf a b) (inf a d) := by
      rw [hinf_def (sup (c a) (c b)) (sup (c a) (c d)), hcc _, ← hinf_def a b, ← hinf_def a d]
    exact hL.symm.trans (hc1.trans hR)
  have hsup_inf_abs : ∀ a b : α, sup a (inf a b) = a := fun a b => by
    calc sup a (inf a b) = sup (inf a top) (inf a b) := by rw [hinf_top a]
      _ = inf a (sup top b) := (hinf_sup_distrib a top b).symm
      _ = inf a top := by rw [htop_sup b]
      _ = a := hinf_top a
  have hinf_sup_abs : ∀ a b : α, inf a (sup a b) = a := fun a b => by
    calc inf a (sup a b) = inf (sup a a) (sup a b) := by rw [hsup_idem a]
      _ = sup a (inf a b) := (hsup_inf_distrib a a b).symm
      _ = a := hsup_inf_abs a b
  exact ⟨bot, top, hsup_comm, hsup_assoc, hinf_comm, hinf_assoc,
    hinf_sup_distrib, hsup_inf_distrib, hsup_inf_abs, hinf_sup_abs,
    htop_eq, hinf_compl, hcc, hcompl_inf⟩
