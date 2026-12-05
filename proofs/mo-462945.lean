import OMAStatements.S_mo_462945
import Mathlib

/-!
Evaluation of an element t of the free model on one generator is natural in the model, by the
uniqueness of lifts. Evaluating t at the generator of the free model itself gives back t, since the
identity is the lift of the generator. Any operation sending the generator to t agrees with
evaluation of t, by naturality. So the condition on generators is exactly the statement that
evaluation of t preserves the basic operations on free models, and since every tuple in a model is
the image of the free generators under a lift, this is the same as preserving them everywhere.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462945.main := by
  intro S arity n valid F t
  have hN : ∀ (X Y : OMA.S_mo_462945.Model arity n) (hX : valid X) (hY : valid Y)
      (φ : OMA.S_mo_462945.Hom X Y) (x : X.carrier),
      φ.map (OMA.S_mo_462945.eval (F 1) t X hX x) =
        OMA.S_mo_462945.eval (F 1) t Y hY (φ.map x) := by
    intro X Y hX hY φ x
    let ψ := (F 1).lift X hX (fun _ => x)
    let c : OMA.S_mo_462945.Hom (F 1).model Y :=
      { map := fun a => φ.map (ψ.map a)
        op := by
          intro s a
          show φ.map (ψ.map _) = Y.op s (fun j => φ.map (ψ.map (a j)))
          rw [ψ.op, φ.op]
        input := by
          intro i a
          show φ.map (ψ.map _) = Y.input i (φ.map (ψ.map a))
          rw [ψ.input, φ.input] }
    have hc : c = (F 1).lift Y hY (fun _ => φ.map x) :=
      (F 1).lift_unique Y hY _ c (fun j => by
        show φ.map (ψ.map ((F 1).gen j)) = φ.map x
        rw [(F 1).lift_gen])
    show φ.map (ψ.map t) = _
    exact congrArg (fun h => OMA.S_mo_462945.Hom.map h t) hc
  let idH : OMA.S_mo_462945.Hom (F 1).model (F 1).model :=
    { map := id
      op := fun _ _ => rfl
      input := fun _ _ => rfl }
  have hI : idH = (F 1).lift (F 1).model (F 1).isValid (fun _ => (F 1).gen 0) :=
    (F 1).lift_unique _ _ _ idH (fun j => by rw [Subsingleton.elim j 0]; rfl)
  have hE : OMA.S_mo_462945.eval (F 1) t (F 1).model (F 1).isValid ((F 1).gen 0) = t := by
    show ((F 1).lift _ _ (fun _ => (F 1).gen 0)).map t = t
    rw [← hI]
    rfl
  have hη : ∀ η : OMA.S_mo_462945.Operation valid,
      η.apply (F 1).model (F 1).isValid ((F 1).gen 0) = t →
      ∀ X h x, OMA.S_mo_462945.eval (F 1) t X h x = η.apply X h x := by
    intro η hη0 X h x
    show ((F 1).lift X h (fun _ => x)).map t = _
    rw [← hη0, η.natural (F 1).model X (F 1).isValid h, (F 1).lift_gen]
  constructor
  · intro hyp
    refine ⟨⟨fun X h x => OMA.S_mo_462945.eval (F 1) t X h x, ?_,
      fun X Y hX hY φ x => hN X Y hX hY φ x⟩, hE, ?_⟩
    · intro X h s x
      have key : OMA.S_mo_462945.eval (F 1) t (F (arity s)).model (F (arity s)).isValid
          ((F (arity s)).model.op s (F (arity s)).gen) =
          (F (arity s)).model.op s (fun j => OMA.S_mo_462945.eval (F 1) t (F (arity s)).model
            (F (arity s)).isValid ((F (arity s)).gen j)) := hyp s
      let ψ := (F (arity s)).lift X h x
      have hx : x = fun j => ψ.map ((F (arity s)).gen j) :=
        funext fun j => ((F (arity s)).lift_gen X h x j).symm
      show OMA.S_mo_462945.eval (F 1) t X h (X.op s x) =
        X.op s (fun j => OMA.S_mo_462945.eval (F 1) t X h (x j))
      rw [hx, ← ψ.op s (F (arity s)).gen,
        ← hN _ X (F (arity s)).isValid h ψ ((F (arity s)).model.op s (F (arity s)).gen), key, ψ.op]
      congr 1
      funext j
      exact hN _ X (F (arity s)).isValid h ψ _
    · intro η' hη'
      have hfun := hη η' hη'
      obtain ⟨app, pres, nat⟩ := η'
      congr 1
      funext X h x
      exact (hfun X h x).symm
  · rintro ⟨η, hη0, -⟩
    intro s
    simp only [hη η hη0]
    exact η.preserves _ _ _ _
