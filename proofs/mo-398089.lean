import OMAStatements.S_mo_398089

namespace OMA.P_mo_398089

open OMA.S_mo_398089

-- ============================================================================
-- Section 1: Part 1 — Every Internal Equivalence Relation is an Internal Groupoid
-- ============================================================================

private def toInternalGroupoid (C : SmallCat) (E : InternalEquivRel C) :
    InternalGroupoid C where
  X := E.X
  R := E.R
  d0 := E.d0
  d1 := E.d1
  n := E.n
  tau := E.tau
  pb := E.pb
  m := E.m
  g2_d0 := E.refl_d0
  g2_d1 := E.refl_d1
  g3_d0 := E.trans_d0
  g3_d1 := E.trans_d1
  g4_left h := by
    apply E.mono
    · rw [C.comp_assoc, E.trans_d0, ← C.comp_assoc, E.pb.lift_fst,
        C.comp_assoc, E.refl_d0, C.comp_id, C.id_comp]
    · rw [C.comp_assoc, E.trans_d1, ← C.comp_assoc, E.pb.lift_snd]
  g4_right h := by
    apply E.mono
    · rw [C.comp_assoc, E.trans_d0, ← C.comp_assoc, E.pb.lift_fst]
    · rw [C.comp_assoc, E.trans_d1, ← C.comp_assoc, E.pb.lift_snd,
        C.comp_assoc, E.refl_d1, C.comp_id, C.id_comp]
  g5_assoc u v w huv hvw h_l h_r := by
    apply E.mono
    · rw [C.comp_assoc, E.trans_d0, ← C.comp_assoc, E.pb.lift_fst,
        C.comp_assoc, E.trans_d0, ← C.comp_assoc, E.pb.lift_fst]
      rw [C.comp_assoc, E.trans_d0, ← C.comp_assoc, E.pb.lift_fst]
    · rw [C.comp_assoc, E.trans_d1, ← C.comp_assoc, E.pb.lift_snd]
      rw [C.comp_assoc, E.trans_d1, ← C.comp_assoc, E.pb.lift_snd,
        C.comp_assoc, E.trans_d1, ← C.comp_assoc, E.pb.lift_snd]
  g6_d0 := E.symm_d0
  g6_d1 := E.symm_d1
  g7_right h := by
    apply E.mono
    · rw [C.comp_assoc, E.trans_d0, ← C.comp_assoc, E.pb.lift_fst, C.id_comp,
        C.comp_assoc, E.refl_d0, C.comp_id]
    · rw [C.comp_assoc, E.trans_d1, ← C.comp_assoc, E.pb.lift_snd, E.symm_d1,
        C.comp_assoc, E.refl_d1, C.comp_id]
  g7_left h := by
    apply E.mono
    · rw [C.comp_assoc, E.trans_d0, ← C.comp_assoc, E.pb.lift_fst, E.symm_d0,
        C.comp_assoc, E.refl_d0, C.comp_id]
    · rw [C.comp_assoc, E.trans_d1, ← C.comp_assoc, E.pb.lift_snd, C.id_comp,
        C.comp_assoc, E.refl_d1, C.comp_id]

private theorem equivRel_extends_to_groupoid (C : SmallCat) (E : InternalEquivRel C) :
    ∃ G : InternalGroupoid C,
      G.X = E.X ∧ G.R = E.R ∧
      HEq G.d0 E.d0 ∧ HEq G.d1 E.d1 ∧
      HEq G.n E.n ∧ HEq G.tau E.tau ∧ HEq G.m E.m :=
  ⟨toInternalGroupoid C E, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

-- ============================================================================
-- Section 2: Part 2 — Subterminal Hom-Objects & Trivial Automorphisms
-- ============================================================================

private theorem equivRel_auto_trivial (C : SmallCat) (E : InternalEquivRel C)
    {Z : C.Obj} (a : C.Hom Z E.X) (u : C.Hom Z E.R)
    (h0 : C.comp u E.d0 = a) (h1 : C.comp u E.d1 = a) :
    u = C.comp a E.n := by
  apply E.mono
  · rw [h0, C.comp_assoc, E.refl_d0, C.comp_id]
  · rw [h1, C.comp_assoc, E.refl_d1, C.comp_id]

-- ============================================================================
-- Section 3: Part 3 — Effectiveness of Equivalence Relations in Set
-- ============================================================================

private def relSetoid (E : InternalEquivRel setCat) : Setoid E.X where
  r a b := ∃ r : E.R, E.d0 r = a ∧ E.d1 r = b
  iseqv :=
    { refl := fun a =>
        ⟨E.n a, congrFun E.refl_d0 a, congrFun E.refl_d1 a⟩
      symm := fun ⟨r, hr0, hr1⟩ =>
        ⟨E.tau r,
         (congrFun E.symm_d0 r).trans hr1,
         (congrFun E.symm_d1 r).trans hr0⟩
      trans := fun {a b c} ⟨r₁, hr10, hr11⟩ ⟨r₂, hr20, hr21⟩ => by
        have hcomp : setCat.comp (fun _ : Unit => r₁) E.d1 =
            setCat.comp (fun _ : Unit => r₂) E.d0 := by
          funext _
          exact hr11.trans hr20.symm
        let p := E.pb.lift (fun _ : Unit => r₁) (fun _ : Unit => r₂) hcomp ()
        refine ⟨E.m p, ?_, ?_⟩
        · have h0 := congrFun E.trans_d0 p
          have hfst := congrFun (E.pb.lift_fst (fun _ : Unit => r₁) (fun _ : Unit => r₂) hcomp) ()
          exact h0.trans ((congrArg E.d0 hfst).trans hr10)
        · have h1 := congrFun E.trans_d1 p
          have hsnd := congrFun (E.pb.lift_snd (fun _ : Unit => r₁) (fun _ : Unit => r₂) hcomp) ()
          exact h1.trans ((congrArg E.d1 hsnd).trans hr21) }

private theorem set_equivRel_effective (E : InternalEquivRel setCat) :
    (∀ r₁ r₂ : E.R, setEffectiveMap E r₁ = setEffectiveMap E r₂ → r₁ = r₂) ∧
    (∀ kp : setKernelPair E, ∃ r : E.R, setEffectiveMap E r = kp) := by
  constructor
  · intro r₁ r₂ h
    have hp : (E.d0 r₁, E.d1 r₁) = (E.d0 r₂, E.d1 r₂) := congrArg Subtype.val h
    have h0 : setCat.comp (fun _ : Unit => r₁) E.d0 = setCat.comp (fun _ : Unit => r₂) E.d0 := by
      funext _
      exact congrArg Prod.fst hp
    have h1 : setCat.comp (fun _ : Unit => r₁) E.d1 = setCat.comp (fun _ : Unit => r₂) E.d1 := by
      funext _
      exact congrArg Prod.snd hp
    exact congrFun (E.mono (fun _ : Unit => r₁) (fun _ : Unit => r₂) h0 h1) ()
  · intro ⟨⟨a, b⟩, hq⟩
    let toQ : setQuotient E → Quotient (relSetoid E) :=
      Quot.lift (Quotient.mk (relSetoid E)) (fun _ _ h => Quotient.sound h)
    have hq' : Quotient.mk (relSetoid E) a = Quotient.mk (relSetoid E) b :=
      congrArg toQ hq
    obtain ⟨r, hr0, hr1⟩ := Quotient.exact hq'
    refine ⟨r, ?_⟩
    apply Subtype.ext
    change (E.d0 r, E.d1 r) = (a, b)
    rw [hr0, hr1]

-- ============================================================================
-- Section 4: Part 4 — Concrete Separation Witnesses in Set
-- ============================================================================

private theorem bz2_not_jointlyMonic :
    ¬ JointlyMonic bz2InternalGroupoid.d0 bz2InternalGroupoid.d1 := by
  intro hm
  have heq : (fun _ : Unit => false) = (fun _ : Unit => true) :=
    hm (fun _ : Unit => false) (fun _ : Unit => true) rfl rfl
  exact Bool.false_ne_true (congrFun heq ())

end OMA.P_mo_398089

-- ============================================================================
-- Official OMA Solution Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_398089.main :=
  ⟨OMA.P_mo_398089.equivRel_extends_to_groupoid,
   OMA.P_mo_398089.equivRel_auto_trivial,
   OMA.P_mo_398089.set_equivRel_effective,
   ⟨OMA.S_mo_398089.mod2EquivRel.mono,
    OMA.P_mo_398089.bz2_not_jointlyMonic⟩⟩
