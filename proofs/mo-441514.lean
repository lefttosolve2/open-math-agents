import OMAStatements.S_mo_441514
import Mathlib

open OMA.S_mo_441514

private abbrev writer : Signature := ⟨Bool, fun _ => Unit⟩

private def writerMonad : PolyMonad writer where
  pure x := ⟨false, fun _ => x⟩
  bind v f := ⟨v.1 ^^ (f (v.2 ())).1, (f (v.2 ())).2⟩
  pure_bind := by
    intro X Y x f
    rcases f x with ⟨b, vals⟩
    cases b <;> rfl
  bind_pure := by
    rintro X ⟨b, f⟩
    cases b <;> congr
  bind_assoc := by
    rintro X Y Z ⟨b, vals⟩ f g
    change (⟨(b ^^ (f (vals ())).1) ^^ (g ((f (vals ())).2 ())).1,
      (g ((f (vals ())).2 ())).2⟩ : writer.Obj Z) =
      ⟨b ^^ ((f (vals ())).1 ^^ (g ((f (vals ())).2 ())).1),
        (g ((f (vals ())).2 ())).2⟩
    rw [Bool.xor_assoc]
  bind_map := by
    rintro X Y ⟨b, vals⟩ f
    cases b <;> congr

private def extraLayer (X : Type) (a : writer.Obj X) : Term writer X :=
  .node false (fun _ => Term.lift a)

private theorem writerQuine : HasQuine writerMonad := by
  refine ⟨extraLayer, ?_, ?_, ?_⟩
  · rintro X Y f ⟨b, vals⟩
    rfl
  · rintro X ⟨b, vals⟩
    change (⟨false ^^ (b ^^ false), fun _ => vals ()⟩ : writer.Obj X) = ⟨b, vals⟩
    cases b <;> congr
  · refine ⟨Unit, ⟨false, fun _ => ()⟩, ?_⟩
    change Term.node (P := writer) false (fun _ => Term.node false (fun _ => Term.leaf ())) ≠
      Term.node false (fun _ => Term.leaf ())
    intro h
    have hh := Term.node.inj h
    have he := congrFun (eq_of_heq hh.2) ()
    cases he

private theorem writerEmpty : IsEmpty (writer.Obj Empty) :=
  ⟨fun a => (a.2 ()).elim⟩

private theorem writerUnitEq {a b : writer.Obj Unit} (h : a.1 = b.1) : a = b := by
  rcases a with ⟨a, f⟩
  rcases b with ⟨b, g⟩
  change a = b at h
  subst b
  congr
  funext u
  exact Subsingleton.elim _ _

private theorem writerNotFree : ¬ IsFree writerMonad := by
  classical
  rintro ⟨Q, e, -, -⟩
  by_cases hQ : Nonempty Q.Shape
  · obtain ⟨s⟩ := hQ
    have hpos : Nonempty (Q.Pos s) := by
      by_contra hn
      let bad : Term Q Empty := .node s (fun p => False.elim (hn ⟨p⟩))
      exact writerEmpty.false ((e Empty).symm bad)
    obtain ⟨p⟩ := hpos
    let t₀ : Term Q Unit := .leaf ()
    let t₁ : Term Q Unit := .node s fun _ => t₀
    let t₂ : Term Q Unit := .node s fun _ => t₁
    have leaf_ne_node (f : Q.Pos s → Term Q Unit) : t₀ ≠ Term.node s f := by
      intro h
      change Term.leaf () = Term.node s f at h
      cases h
    have h01 : t₀ ≠ t₁ := leaf_ne_node _
    have h02 : t₀ ≠ t₂ := leaf_ne_node _
    have h12 : t₁ ≠ t₂ := by
      intro h
      have hh := Term.node.inj h
      exact h01 (congrFun (eq_of_heq hh.2) p)
    let E := e Unit
    have out {a b : Term Q Unit} (h : a ≠ b) :
        (E.symm a).1 ≠ (E.symm b).1 :=
      fun hh => h (E.symm.injective (writerUnitEq hh))
    have h01' := out h01
    have h02' := out h02
    have h12' := out h12
    cases h0 : (E.symm t₀).1 <;> cases h1 : (E.symm t₁).1 <;>
      cases h2 : (E.symm t₂).1 <;> simp_all
  · have leaves (t : Term Q Unit) : t = Term.leaf () := by
      cases t with
      | leaf x => cases x; rfl
      | node s _ => exact (hQ ⟨s⟩).elim
    let a : writer.Obj Unit := ⟨false, fun _ => ()⟩
    let b : writer.Obj Unit := ⟨true, fun _ => ()⟩
    have h := (e Unit).injective ((leaves ((e Unit) a)).trans (leaves ((e Unit) b)).symm)
    exact Bool.false_ne_true (congrArg Sigma.fst h)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441514.main) := by
  intro h
  exact writerNotFree (h writer writerMonad writerQuine)
