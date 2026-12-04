import OMAStatements.S_mo_438082
import Mathlib
open OMA.S_mo_438082
theorem OMA.solution : type_of% @OMA.S_mo_438082.main := by
  intro G M _ _ E _ _ _ _ _ _ _ _ _ _ _ _ _ _ IG IT _ _
  let toRep (A : EquivariantBundleAction (G := G) E) : ActionGroupoidRep (G := G) E :=
    ⟨fun g x => (A.linear g x).choose, fun x v => by rw [← (A.linear 1 x).choose_spec]; exact A.action.one_smul _,
      fun g h x v => by rw [← (A.linear _ x).choose_spec, ← (A.linear g _).choose_spec, ← (A.linear h x).choose_spec]; exact A.action.mul_smul g h _⟩
  have eval (A : EquivariantBundleAction (G := G) E) (g : G) (p : Sigma E) : (⟨g • p.1, (toRep A).map g p.1 p.2⟩ : Sigma E) = A.action.smul g p :=
    ((A.linear g p.1).choose_spec p.2).symm
  refine ⟨⟨fun A => ⟨toRep A.1, by convert A.2 using 1; exact funext fun p => eval A.1 p.1 p.2⟩,
    fun R => ⟨⟨{ smul g p := ⟨g • p.1, R.1.map g p.1 p.2⟩, one_smul := fun ⟨x, v⟩ => R.1.identity x v, mul_smul g h := fun ⟨x, v⟩ => R.1.composition g h x v }, fun _ _ => rfl, fun g x => ⟨R.1.map g x, fun _ => rfl⟩⟩, R.2⟩,
    fun ⟨⟨a, c, l⟩, _⟩ => ?_, fun ⟨⟨m, _, _⟩, _⟩ => ?_⟩, fun A g x v => eval A.1 g ⟨x, v⟩⟩
  · apply Subtype.ext; dsimp only; congr 1; exact MulAction.ext (funext₂ fun g p => eval ⟨a, c, l⟩ g p)
  · apply Subtype.ext; dsimp only [toRep]; congr; funext g x; ext v
    exact eq_of_heq (Sigma.mk.inj (eval ⟨_, fun _ _ => rfl, fun g x => ⟨m g x, fun _ => rfl⟩⟩ g ⟨x, v⟩)).2
