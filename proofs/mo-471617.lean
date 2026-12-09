import OMAStatements.S_mo_471617
import Mathlib

open OMA.S_mo_471617

namespace OMA
namespace S_mo_471617

lemma st_self_mem_of_isElm {U : Type} (h : StructureTheory U) {y : U}
    (hy : isElm h.mem y) : h.mem y y := by
  rcases hy with ⟨x, hyx⟩
  rcases h.elements y with ⟨w, hwy⟩
  have hw : w = y := by
    by_contra hne
    have hy_ne_w : y ≠ w := by
      intro hyw
      exact hne hyw.symm
    exact (h.flatness w y x hwy hy_ne_w) hyx
  simpa [hw] using hwy

lemma st_mem_isAtom {U : Type} (h : StructureTheory U) {y x : U}
    (hyx : h.mem y x) : isAtom h.mem y := by
  have hyelm : isElm h.mem y := ⟨x, hyx⟩
  have hyy : h.mem y y := st_self_mem_of_isElm h hyelm
  intro z
  constructor
  · intro hzy
    have hz_elm : isElm h.mem z := ⟨y, hzy⟩
    have hzy_eq : z = y := by
      by_contra hne
      have hy_ne_z : y ≠ z := by
        intro hyz
        exact hne hyz.symm
      exact (h.flatness z y x hzy hy_ne_z) hyx
    exact ⟨hz_elm, hzy_eq⟩
  · rintro ⟨_hz_elm, hzy⟩
    subst z
    exact hyy

lemma st_isElm_of_isAtom {U : Type} (h : StructureTheory U) {a : U}
    (ha : isAtom h.mem a) : isElm h.mem a := by
  rcases h.elements a with ⟨z, hz⟩
  have hz' := (ha z).1 hz
  have hza : z = a := hz'.2
  simpa [hza] using hz'.1

lemma st_isElm_of_isNode {U : Type} (h : StructureTheory U) {a : U}
    (ha : isNode h.edge a) : isElm h.mem a := by
  rcases ha with ⟨b, x, hx | hx⟩
  · have ha_atom : isAtom h.mem a := (h.simplicity x a b hx).2.1
    exact st_isElm_of_isAtom h ha_atom
  · have ha_atom : isAtom h.mem a := (h.simplicity x b a hx).2.2
    exact st_isElm_of_isAtom h ha_atom

lemma st_isNode_left {U : Type} (h : StructureTheory U) {x a b : U}
    (hx : h.edge x a b) : isNode h.edge a :=
  ⟨b, x, Or.inl hx⟩

lemma st_false_of_edge_noNode {U : Type} (h : StructureTheory U)
    (hN : ¬ ∃ a : U, isNode h.edge a) {x a b : U}
    (hx : h.edge x a b) : False :=
  hN ⟨a, st_isNode_left h hx⟩

end S_mo_471617
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_471617.main := by
  intro U h
  by_cases hnode : ∃ a : U, isNode h.edge a
  · rcases hnode with ⟨n, hn⟩
    have hnElm : isElm h.mem n := st_isElm_of_isNode h hn
    have hnodes_nonempty : ∃ y : U, isElm h.mem y ∧ isNode h.edge y :=
      ⟨n, hnElm, hn⟩
    rcases h.comprehension (fun y : U => isNode h.edge y) hnodes_nonempty with ⟨G, hG⟩
    have hGraphG : isGraph h.mem h.edge G := by
      intro x a b hxG hxab
      have hxNode : isNode h.edge x := ((hG x).1 hxG).2
      have hxEdge : isEdge h.edge x := ⟨a, b, hxab⟩
      exact False.elim ((h.dichotomy x hxNode) hxEdge)
    have hSimpleG : isSimple h.mem h.edge G := by
      constructor
      · exact hGraphG
      · intro u v e1 e2 he1G he2G he1 _he2
        have he1Node : isNode h.edge e1 := ((hG e1).1 he1G).2
        have hfalse : False := by
          rcases he1 with he1 | he1
          · exact (h.dichotomy e1 he1Node) ⟨u, v, he1⟩
          · exact (h.dichotomy e1 he1Node) ⟨v, u, he1⟩
        exact False.elim hfalse
    have hContinuousG : isContinuous h.mem h.edge G := by
      constructor
      · exact hGraphG
      · intro H
        rcases H with ⟨X, Y, _hXY, hSep, hUnion⟩
        rcases h.elements X with ⟨a, haX⟩
        rcases h.elements Y with ⟨b, hbY⟩
        have haG : h.mem a G := (hUnion a).2 (Or.inl haX)
        have hbG : h.mem b G := (hUnion b).2 (Or.inr hbY)
        have haNode : isNode h.edge a := ((hG a).1 haG).2
        have hbNode : isNode h.edge b := ((hG b).1 hbG).2
        rcases h.edges_total a b haNode hbNode with ⟨e, _, heab, _⟩
        have hconn : isConnected h.mem h.edge X Y :=
          ⟨e, a, b, heab, Or.inl ⟨haX, hbY⟩⟩
        exact hSep.2.2 hconn
    have hSCGG : isSCG h.mem h.edge G := ⟨hSimpleG, hContinuousG⟩
    rcases h.nodes_exhaust G hSCGG with ⟨a, haNode, haNotMem⟩
    have haElm : isElm h.mem a := st_isElm_of_isNode h haNode
    have haMem : h.mem a G := (hG a).2 ⟨haElm, haNode⟩
    exact haNotMem haMem
  · rcases h.nonempty with ⟨u⟩
    rcases h.elements u with ⟨a, haU⟩
    have haAtom : isAtom h.mem a := st_mem_isAtom h haU
    have hGraphA : isGraph h.mem h.edge a := by
      intro _x _p _q _ hxedge
      exact False.elim (st_false_of_edge_noNode h hnode hxedge)
    have hSimpleA : isSimple h.mem h.edge a := by
      constructor
      · exact hGraphA
      · intro _u _v e1 _e2 _he1G _he2G he1 _he2
        have hfalse : False := by
          rcases he1 with he1 | he1
          · exact st_false_of_edge_noNode h hnode he1
          · exact st_false_of_edge_noNode h hnode he1
        exact False.elim hfalse
    have hContinuousA : isContinuous h.mem h.edge a := by
      constructor
      · exact hGraphA
      · intro H
        rcases H with ⟨X, Y, hXY, _, hUnion⟩
        have hXeq : X = a := by
          apply h.extensionality X a
          intro z
          constructor
          · intro hzX
            exact (hUnion z).2 (Or.inl hzX)
          · intro hza
            rcases h.elements X with ⟨x0, hx0⟩
            have hx0a : h.mem x0 a := (hUnion x0).2 (Or.inl hx0)
            have hx0_eq : x0 = a := ((haAtom x0).1 hx0a).2
            have haX : h.mem a X := by simpa [hx0_eq] using hx0
            have hza_eq : z = a := ((haAtom z).1 hza).2
            simpa [hza_eq] using haX
        have hYeq : Y = a := by
          apply h.extensionality Y a
          intro z
          constructor
          · intro hzY
            exact (hUnion z).2 (Or.inr hzY)
          · intro hza
            rcases h.elements Y with ⟨y0, hy0⟩
            have hy0a : h.mem y0 a := (hUnion y0).2 (Or.inr hy0)
            have hy0_eq : y0 = a := ((haAtom y0).1 hy0a).2
            have haY : h.mem a Y := by simpa [hy0_eq] using hy0
            have hza_eq : z = a := ((haAtom z).1 hza).2
            simpa [hza_eq] using haY
        exact hXY (hXeq.trans hYeq.symm)
    have hSCGA : isSCG h.mem h.edge a := ⟨hSimpleA, hContinuousA⟩
    rcases h.nodes_exhaust a hSCGA with ⟨b, hbNode, _⟩
    exact hnode ⟨b, hbNode⟩
