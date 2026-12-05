import OMAStatements.S_mo_441514
import Mathlib

-- Counterexample: the writer monad of the two-element group (Bool with xor).
-- Its functor X ↦ Bool × X is polynomial (two shapes, one position each), it has a nontrivial
-- natural section of evaluation (wrap the lifted term under the unit shape), and it is not free:
-- the shape `true` squares to the unit, which cannot happen in a free monad.

open OMA.S_mo_441514

def wSig : Signature := ⟨Bool, fun _ => Unit⟩

def wPure {X : Type} (x : X) : Σ _s : Bool, Unit → X := ⟨false, fun _ => x⟩

def wBind {X Y : Type} (a : Σ _s : Bool, Unit → X) (f : X → Σ _s : Bool, Unit → Y) :
    Σ _s : Bool, Unit → Y :=
  ⟨Bool.xor a.1 (f (a.2 ())).1, (f (a.2 ())).2⟩

def wMonad : PolyMonad wSig where
  pure := wPure
  bind := wBind
  pure_bind := by
    intro X Y x f
    simp only [wBind, wPure, Bool.false_xor]
    rfl
  bind_pure := by
    intro X a
    obtain ⟨s, u⟩ := a
    cases s <;> rfl
  bind_assoc := by
    intro X Y Z a f g
    simp only [wBind, Bool.xor_assoc]
    rfl
  bind_map := by
    intro X Y a f
    obtain ⟨s, u⟩ := a
    cases s <;> rfl

theorem wQuine : HasQuine wMonad := by
  refine ⟨fun X v => Term.node (P := wSig) false (fun _ => Term.lift v), ?_, ?_, ?_⟩
  · intro X Y f v
    obtain ⟨s, u⟩ := v
    rfl
  · intro X v
    obtain ⟨s, u⟩ := v
    cases s <;> rfl
  · refine ⟨Unit, ⟨false, fun _ => ()⟩, ?_⟩
    intro h
    injection h with _ h2
    have h3 := congrFun h2 ()
    exact absurd h3 (by simp [Term.lift])

theorem wNotFree : ¬ IsFree wMonad := by
  rintro ⟨Q, e, hpure, hbind⟩
  have h1 := hbind Unit Unit ⟨true, fun _ => ()⟩ (fun _ => ⟨true, fun _ => ()⟩)
  have h2 : wMonad.bind (⟨true, fun _ => ()⟩ : wSig.Obj Unit) (fun _ => ⟨true, fun _ => ()⟩)
      = wMonad.pure () := rfl
  rw [h2, hpure] at h1
  cases hT : e Unit ⟨true, fun _ => ()⟩ with
  | leaf u =>
    have h4 : e Unit ⟨true, fun _ => ()⟩ = e Unit (wMonad.pure ()) := by rw [hT, hpure]
    have h5 := congrArg Sigma.fst ((e Unit).injective h4)
    exact Bool.noConfusion h5
  | node s args =>
    rw [hT] at h1
    exact absurd h1 (by simp [Term.subst])

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441514.main) := by
  intro h
  exact wNotFree (h wSig wMonad wQuine)
