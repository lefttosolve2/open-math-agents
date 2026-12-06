import OMAStatements.S_mo_441514

/-!
# Disproof of OMA.S_mo_441514.main

Refutes the claim using the `ℤ/2ℤ`-writer polynomial monad `M` on `P X := Bool × (PUnit → X)`
(with `pure x := ⟨false, fun _ => x⟩` and `bind` multiplying shapes by `Bool.xor`).
* `M` has a nontrivial natural section `beta` of `Term.interpret M` (`beta X ⟨false, g⟩ := .leaf (g ())`,
  `beta X ⟨true, g⟩ := Term.lift ⟨true, g⟩`), since `beta Unit (M.pure ()) = .leaf () ≠ Term.lift _`.
* `M` is not isomorphic to any free monad `Term Q`: taking `a = ⟨true, fun _ => ()⟩` gives
  `M.bind a (fun _ => a) = M.pure ()`, forcing `Term.subst _ (e Unit a) = .leaf ()`; hence
  `e Unit a` would have to be `.leaf () = e Unit (M.pure ())`, contradicting injectivity of `e`.
-/

namespace OMA.P_mo_441514

open OMA.S_mo_441514

theorem main : ¬ (∀ (P : Signature) (M : PolyMonad P), HasQuine M → IsFree M) := by
  intro hclaim
  let P : Signature := ⟨Bool, fun _ => PUnit⟩
  let M : PolyMonad P :=
    { pure := fun x => ⟨false, fun _ => x⟩
      bind := fun a f =>
        ⟨Bool.xor a.1 (f (a.2 PUnit.unit)).1, fun _ => (f (a.2 PUnit.unit)).2 PUnit.unit⟩
      pure_bind := by
        intro X Y x f
        refine Sigma.ext (Bool.false_xor (f x).1) (heq_of_eq (funext fun u => ?_))
        cases u
        rfl
      bind_pure := by
        intro X ⟨s, g⟩
        cases s
        · refine Sigma.ext rfl (heq_of_eq (funext fun u => ?_))
          cases u; rfl
        · refine Sigma.ext rfl (heq_of_eq (funext fun u => ?_))
          cases u; rfl
      bind_assoc := by
        intro X Y Z ⟨s, g⟩ f g'
        dsimp only
        congr 1
        exact Bool.xor_assoc s _ _
      bind_map := by
        intro X Y ⟨s, g⟩ f
        dsimp only [Signature.map, Function.comp]
        cases s
        · refine Sigma.ext rfl (heq_of_eq (funext fun u => ?_))
          cases u; rfl
        · refine Sigma.ext rfl (heq_of_eq (funext fun u => ?_))
          cases u; rfl }
  let beta : (X : Type) → P.Obj X → Term P X := fun _ v =>
    match v.1 with
    | false => .leaf (v.2 PUnit.unit)
    | true => .node true fun _ => .leaf (v.2 PUnit.unit)
  have hquine : HasQuine M := by
    refine ⟨beta, ?_, ?_, ?_⟩
    · intro X Y f ⟨s, g⟩
      cases s <;> rfl
    · intro X ⟨s, g⟩
      cases s <;> exact Sigma.ext rfl (heq_of_eq (funext fun u => by cases u; rfl))
    · refine ⟨PUnit, ⟨false, fun _ => PUnit.unit⟩, ?_⟩
      intro heq
      cases heq
  obtain ⟨Q, e, he_pure, he_bind⟩ := hclaim P M hquine
  let a : P.Obj PUnit := ⟨true, fun _ => PUnit.unit⟩
  have hbind : M.bind a (fun _ => a) = M.pure PUnit.unit := rfl
  have hsubst : Term.subst (fun _ => e PUnit a) (e PUnit a) = .leaf PUnit.unit := by
    calc
      Term.subst (fun _ => e PUnit a) (e PUnit a)
          = e PUnit (M.bind a (fun _ => a)) := (he_bind PUnit PUnit a (fun _ => a)).symm
      _ = e PUnit (M.pure PUnit.unit) := by rw [hbind]
      _ = .leaf PUnit.unit := he_pure PUnit PUnit.unit
  cases ht : e PUnit a with
  | leaf x =>
    have hx : x = PUnit.unit := Subsingleton.elim _ _
    have heq_e : e PUnit a = e PUnit (M.pure PUnit.unit) := by
      rw [ht, hx, he_pure PUnit PUnit.unit]
    have ha : a = M.pure PUnit.unit := (e PUnit).injective heq_e
    have hfst : a.1 = (M.pure PUnit.unit).1 := congrArg Sigma.fst ha
    cases hfst
  | node s args =>
    rw [ht, Term.subst] at hsubst
    cases hsubst

end OMA.P_mo_441514

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441514.main) :=
  OMA.P_mo_441514.main
