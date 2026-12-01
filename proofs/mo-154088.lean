import OMAStatements.S_mo_154088

namespace OMA.Mo154088

open OMA.S_mo_154088

private def chain : Cat (Fin 3) where
  hom x y := PLift (x ≤ y)
  id _ := ⟨le_rfl⟩
  comp a b := ⟨a.down.trans b.down⟩
  lid _ := Subsingleton.elim _ _
  rid _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private def integers : Cat Unit where
  hom _ _ := ℤ
  id _ := 0
  comp a b := a + b
  lid a := zero_add a
  rid a := add_zero a
  assoc a b c := add_assoc a b c

private def zeroMap {X : Type} (C : Cat X) (f : X → Unit) : Map C integers f where
  act _ := (0 : ℤ)
  mid _ := rfl
  mcomp _ _ := show (0 : ℤ) = 0 + 0 by simp

private def length (x y : Fin 3) : ℤ := (y.val : ℤ) - x.val

private theorem length_comp (x y z : Fin 3) :
    length x z = length x y + length y z := by
  unfold length
  ring

private theorem length_id (x : Fin 3) : length x x = 0 := sub_self _

private def identifyEnds (x : Fin 3) : Bool := x != 1

private def atMiddle : Unit → Fin 3 := fun _ => 1

private def atFalse : Unit → Bool := fun _ => false

private def lengthMap : Map chain integers ((fun _ : Bool => ()) ∘ identifyEnds) where
  act {x y} _ := length x y
  mid x := length_id x
  mcomp {x y z} _ _ := length_comp x y z

/-- Identifying the outside vertices of a chain creates a loop at its middle vertex. -/
private theorem notBC : ¬ BC := by
  intro h
  obtain ⟨D, u, hu, stable⟩ := h (Fin 3) Bool chain identifyEnds
  obtain ⟨v, hv, _⟩ := stable Unit Unit atMiddle id atFalse (fun _ => rfl) (by
    intro x s hx
    cases s
    have hx' : x = 1 := by
      revert hx
      fin_cases x <;> decide
    subst x
    exact ⟨(), ⟨rfl, Subsingleton.elim _ _⟩, fun t _ => Subsingleton.elim t ()⟩)
  obtain ⟨w, hw, _⟩ := hu Unit integers (fun _ => ()) lengthMap
  let restriction : Map (res D atFalse) integers id := {
    act a := w.act a
    mid x := w.mid (atFalse x)
    mcomp a b := w.mcomp a b }
  obtain ⟨uniqueMap, _, unique⟩ := hv Unit integers id (zeroMap (res chain atMiddle) (id ∘ id))
  have hre : restriction = uniqueMap := unique restriction (by
    intro x y a
    cases x
    cases y
    have ha : a = (res chain atMiddle).id () :=
      Subsingleton.elim (α := PLift ((1 : Fin 3) ≤ 1)) _ _
    rw [ha, v.mid]
    exact restriction.mid ())
  have hzero : zeroMap (res D atFalse) id = uniqueMap := unique _ (by intro _ _ _; rfl)
  have hmaps : restriction = zeroMap (res D atFalse) id := hre.trans hzero.symm
  let up : chain.hom 1 2 := ⟨by decide⟩
  let down : chain.hom 0 1 := ⟨by decide⟩
  let a : D.hom false true := u.act up
  let b : D.hom true false := u.act down
  let loop : (res D atFalse).hom () () := D.comp a b
  have hz : restriction.act loop = (0 : ℤ) :=
    congrArg (fun m : Map (res D atFalse) integers id => m.act loop) hmaps
  have hsum : Int.add (w.act a) (w.act b) = 0 := (w.mcomp a b).symm.trans hz
  have hlength : length 1 2 + length 0 1 = Int.add (w.act a) (w.act b) :=
    congrArg₂ Int.add (hw 1 2 up).symm (hw 0 1 down).symm
  exact (by decide : length 1 2 + length 0 1 ≠ 0) (hlength.trans hsum)

private def weighted : Cat (Fin 3) where
  hom x y := {n : ℤ // x ≤ y ∧ (x = y → n = 0)}
  id _ := ⟨0, le_rfl, fun _ => rfl⟩
  comp {x y z} a b := ⟨a.val + b.val, a.property.1.trans b.property.1, by
    intro h
    subst z
    have hxy := a.property.1.antisymm b.property.1
    rw [a.property.2 hxy, b.property.2 hxy.symm, add_zero]⟩
  lid a := Subtype.ext (zero_add a.val)
  rid a := Subtype.ext (add_zero a.val)
  assoc a b c := Subtype.ext (add_assoc a.val b.val c.val)

private def weightPair : Map chain (sq weighted) id where
  act {x y} a := (⟨length x y, a.down, fun h => by
      change x = y at h
      rw [← h, length_id]⟩,
    ⟨0, a.down, fun _ => rfl⟩)
  mid x := Prod.ext (Subtype.ext (length_id x)) (Subtype.ext rfl)
  mcomp {x y z} _ _ := Prod.ext (Subtype.ext (length_comp x y z))
    (Subtype.ext (zero_add (0 : ℤ)).symm)

private def ends : Bool → Fin 3
  | false => 0
  | true => 2

private def test (n : ℤ) : ℤ := if n = 1 then 1 else 0

private theorem test_length (x y : Bool) : test (length (ends x) (ends y)) = 0 := by
  cases x <;> cases y <;> decide

/-- Every composable pair between the endpoints has an identity factor. -/
private def endpointTest : Map (res weighted ends) integers (fun _ => ()) where
  act a := test a.val
  mid _ := rfl
  mcomp {x y z} a b := by
    have ha : ends x ≤ ends y := a.property.1
    have hb : ends y ≤ ends z := b.property.1
    have h : x = y ∨ y = z := by
      revert ha hb
      cases x <;> cases y <;> cases z <;> decide
    change test (a.val + b.val) = test a.val + test b.val
    rcases h with h | h
    · rw [a.property.2 (congrArg ends h), zero_add, show test 0 = 0 from rfl, zero_add]
    · rw [b.property.2 (congrArg ends h), add_zero, show test 0 = 0 from rfl, add_zero]

/-- Restriction to the outside vertices loses the decomposition into the two successive arrows. -/
private theorem notFib : ¬ Fib := by
  intro h
  obtain ⟨L, e, he, stable⟩ := h (Fin 3) chain
  obtain ⟨w, hw, _⟩ := he (Fin 3) weighted id weightPair
  let composite : Map (res L ends) integers (fun _ => ()) := {
    act {x y} a := endpointTest.act (x := x) (y := y) (w.act a)
    mid x := by
      have h := congrArg (fun c => endpointTest.act (x := x) (y := x) c) (w.mid (ends x))
      exact h.trans (endpointTest.mid x)
    mcomp {x y z} a b := by
      have h := congrArg (fun c => endpointTest.act (x := x) (y := z) c)
        (w.mcomp (x := ends x) (y := ends y) (z := ends z) a b)
      exact h.trans (endpointTest.mcomp (w.act a) (w.act b)) }
  let input : Map (res chain ends) (sq integers) (fun _ => ()) := {
    act _ := ((0 : ℤ), (0 : ℤ))
    mid _ := rfl
    mcomp _ _ := rfl }
  obtain ⟨uniqueMap, _, unique⟩ := stable Bool ends Unit integers (fun _ => ()) input
  have hcomp : composite = uniqueMap := unique composite (by
    intro x y a
    have h₁ : w.act (e.act a).1 = (weightPair.act a).1 := congrArg Prod.fst (hw _ _ a)
    have h₂ : w.act (e.act a).2 = (weightPair.act a).2 := congrArg Prod.snd (hw _ _ a)
    change (test (w.act (e.act a).1).val, test (w.act (e.act a).2).val) = (0, 0)
    rw [h₁, h₂]
    exact Prod.ext (test_length x y) (show test 0 = 0 from rfl))
  have hzero : zeroMap (res L ends) (fun _ => ()) = uniqueMap := unique _ (by intro _ _ _; rfl)
  have hmaps : composite = zeroMap (res L ends) (fun _ => ()) := hcomp.trans hzero.symm
  let a : chain.hom 0 1 := ⟨by decide⟩
  let b : chain.hom 1 2 := ⟨by decide⟩
  let mixed : (res L ends).hom false true := L.comp (e.act a).1 (e.act b).2
  have hz : composite.act mixed = (0 : ℤ) :=
    congrArg (fun m : Map (res L ends) integers (fun _ => ()) => m.act mixed) hmaps
  have ha : w.act (e.act a).1 = (weightPair.act a).1 := congrArg Prod.fst (hw 0 1 a)
  have hb : w.act (e.act b).2 = (weightPair.act b).2 := congrArg Prod.snd (hw 1 2 b)
  change test (w.act (L.comp (e.act a).1 (e.act b).2)).val = 0 at hz
  rw [w.mcomp, ha, hb] at hz
  exact (by decide : (1 : ℤ) ≠ 0) hz

end OMA.Mo154088

open OMA.S_mo_154088 OMA.Mo154088 in
theorem OMA.solution : type_of% @OMA.S_mo_154088.main := by
  exact ⟨notBC, notFib⟩
