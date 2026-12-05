import OMAStatements.S_mo_377875

-- Problem: Quotients by algebraic group actions at the level of the Grothendieck ring
-- Upstream: formal-conjectures statements/mo-377875.lean:0 (declaration OMA.S_mo_377875.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_377875

private lemma helper.{u, v} {A : Type v} (cls : Type u → A)
    (hcls : ∀ X Y : Type u, [Finite X] → [Finite Y] → Nat.card X ≠ Nat.card Y → cls X ≠ cls Y) :
    ¬ ∃ Q : A → A, RespectsFiniteQuotients cls (ULift.{u} (Multiplicative (ZMod 2))) Q := by
  rintro ⟨Q, hQ⟩
  let G : Type u := ULift.{u} (Multiplicative (ZMod 2))
  let instLeft : MulAction G G := Monoid.toMulAction G
  let instTriv : MulAction G G :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have h1 : Q (cls G) = cls (@MulAction.orbitRel.Quotient G G _ instLeft) :=
    @hQ G inferInstance instLeft
  have h2 : Q (cls G) = cls (@MulAction.orbitRel.Quotient G G _ instTriv) :=
    @hQ G inferInstance instTriv
  let Q1 : Type u := @MulAction.orbitRel.Quotient G G _ instLeft
  let Q2 : Type u := @MulAction.orbitRel.Quotient G G _ instTriv
  have hcard1 : Nat.card Q1 = 1 := by
    haveI : Unique Q1 :=
      { default := @Quotient.mk' G (@MulAction.orbitRel G G _ instLeft) 1
        uniq := fun q => Quotient.inductionOn' q (fun x => Quotient.sound' ⟨x, mul_one x⟩) }
    exact Nat.card_unique
  have hcard2 : Nat.card Q2 = 2 := by
    let e : Q2 ≃ G :=
      { toFun := Quotient.lift (id : G → G) (by
          intro a b hab
          obtain ⟨_, hg⟩ := hab
          exact hg.symm)
        invFun := @Quotient.mk' G (@MulAction.orbitRel G G _ instTriv)
        left_inv := fun q => Quotient.inductionOn' q (fun _ => rfl)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    change Nat.card (ULift.{u} (Multiplicative (ZMod 2))) = 2
    rw [Nat.card_congr Equiv.ulift, Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card,
      ZMod.card 2]
  have hne : cls Q1 ≠ cls Q2 := hcls Q1 Q2 (by omega)
  exact hne (h1.symm.trans h2)

theorem OMA.solution : type_of% @OMA.S_mo_377875.main :=
  fun {_} cls hcls => helper cls hcls
