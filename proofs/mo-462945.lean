import OMAStatements.S_mo_462945
import Mathlib

namespace OMA.S_mo_462945

universe u v

def homComp {S : Type v} {arity : S → ℕ} {n : ℕ} {X Y Z : Model.{u, v} arity n}
    (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  map := fun x => g.map (f.map x)
  op := by
    intro s x
    rw [f.op, g.op]
  input := by
    intro i x
    rw [f.input, g.input]

def homId {S : Type v} {arity : S → ℕ} {n : ℕ} (X : Model.{u, v} arity n) : Hom X X where
  map := fun x => x
  op := by
    intro s x
    rfl
  input := by
    intro i x
    rfl

theorem eval_nat {S : Type v} {arity : S → ℕ} {n : ℕ} {valid : Model.{u, v} arity n → Prop}
    (F : Free valid 1) (t : F.model.carrier) (X Y : Model.{u, v} arity n)
    (hX : valid X) (hY : valid Y) (φ : Hom X Y) (x : X.carrier) :
    φ.map (eval F t X hX x) = eval F t Y hY (φ.map x) := by
  have h := F.lift_unique Y hY (fun _ => φ.map x) (homComp φ (F.lift X hX (fun _ => x)))
    (by
      intro j
      show φ.map ((F.lift X hX (fun _ => x)).map (F.gen j)) = φ.map x
      rw [F.lift_gen])
  exact congrArg (fun g => Hom.map g t) h

theorem eval_gen {S : Type v} {arity : S → ℕ} {n : ℕ} {valid : Model.{u, v} arity n → Prop}
    (F : Free valid 1) (t : F.model.carrier) :
    eval F t F.model F.isValid (F.gen 0) = t := by
  have h := F.lift_unique F.model F.isValid (fun _ => F.gen 0) (homId F.model)
    (by
      intro j
      show F.gen j = F.gen 0
      rw [Subsingleton.elim j 0])
  exact (congrArg (fun g => Hom.map g t) h).symm

theorem op_eval {S : Type v} {arity : S → ℕ} {n : ℕ} {valid : Model.{u, v} arity n → Prop}
    (F : Free valid 1) (η : Operation valid) (X : Model.{u, v} arity n) (hX : valid X)
    (x : X.carrier) :
    η.apply X hX x = eval F (η.apply F.model F.isValid (F.gen 0)) X hX x := by
  unfold eval
  rw [η.natural F.model X F.isValid hX, F.lift_gen]

theorem op_ext {S : Type v} {arity : S → ℕ} {n : ℕ} {valid : Model.{u, v} arity n → Prop}
    (η η' : Operation valid) (h : η.apply = η'.apply) : η = η' := by
  cases η with
  | mk a p n =>
    cases η' with
    | mk a' p' n' =>
      obtain rfl : a = a' := h
      rfl

end OMA.S_mo_462945

open OMA.S_mo_462945 in
theorem OMA.solution : type_of% @OMA.S_mo_462945.main := by
  intro S arity n valid F t
  constructor
  · intro hcomm
    refine ⟨⟨fun X h x => eval (F 1) t X h x, ?_, ?_⟩, ?_, ?_⟩
    · intro X h s x
      have hs : eval (F 1) t (F (arity s)).model (F (arity s)).isValid
          ((F (arity s)).model.op s (F (arity s)).gen) =
          (F (arity s)).model.op s
            (fun j => eval (F 1) t (F (arity s)).model (F (arity s)).isValid
              ((F (arity s)).gen j)) :=
        hcomm s
      have e1 : ((F (arity s)).lift X h x).map
          ((F (arity s)).model.op s (F (arity s)).gen) = X.op s x := by
        rw [((F (arity s)).lift X h x).op]
        exact congrArg (X.op s) (funext fun j => (F (arity s)).lift_gen X h x j)
      show eval (F 1) t X h (X.op s x) = X.op s (fun j => eval (F 1) t X h (x j))
      rw [← e1, ← eval_nat (F 1) t _ X (F (arity s)).isValid h ((F (arity s)).lift X h x), hs,
        ((F (arity s)).lift X h x).op]
      refine congrArg (X.op s) (funext fun j => ?_)
      rw [eval_nat (F 1) t _ X (F (arity s)).isValid h ((F (arity s)).lift X h x),
        (F (arity s)).lift_gen]
    · intro X Y hX hY φ x
      exact eval_nat (F 1) t X Y hX hY φ x
    · exact eval_gen (F 1) t
    · intro η' hη'
      apply op_ext
      funext X h x
      exact (op_eval (F 1) η' X h x).trans (congrArg (fun t' => eval (F 1) t' X h x) hη')
  · rintro ⟨η, hη, -⟩ s
    have key : ∀ X h x, eval (F 1) t X h x = η.apply X h x := by
      intro X h x
      exact ((op_eval (F 1) η X h x).trans
        (congrArg (fun t' => eval (F 1) t' X h x) hη)).symm
    show eval (F 1) t (F (arity s)).model (F (arity s)).isValid
          ((F (arity s)).model.op s (F (arity s)).gen) =
          (F (arity s)).model.op s
            (fun j => eval (F 1) t (F (arity s)).model (F (arity s)).isValid
              ((F (arity s)).gen j))
    simp only [key]
    exact η.preserves _ _ _ _
