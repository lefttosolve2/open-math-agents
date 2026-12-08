import OMAStatements.S_arxiv_1805_09535

namespace ThreeWords
open OMA.S_arxiv_1805_09535
universe u

abbrev W := List (Fin 3)
abbrev Letter := ULift.{u} (Fin 3)
def x : W := [0]
def a : W := [1]
def b : W := [2]
def ab : W := a ++ b
def sub (v : W) (i : Fin 3) : W := if i = 0 then v else [i]
def put (v w : W) : W := w.flatMap (sub v)
def subst (v : W) (i : Fin 3) : List Letter.{u} := (sub v i).map ULift.up

def equation (w : W) : WordEquation :=
  let t := put [] w
  let p := x ++ w ++ x
  let v := put t p
  (p ++ put t (w ++ x) ++ w ++ v, v ++ w ++ put t (x ++ w) ++ p)

def first := equation (x ++ x ++ a ++ x ++ x ++ b ++ x)
def second := equation (ab ++ a ++ x ++ b)
def third : WordEquation := (x ++ ab, ab ++ x)
def sys : Finset WordEquation := {first, second, third}
def longWord : W := ab ++ ab ++ ab ++ a ++ ab ++ ab ++ b ++ ab ++ ab

def omitted (e : WordEquation) : Fin 3 → List Letter.{u} :=
  subst (if e = first then ab ++ ab else if e = second then ab else longWord)

instance (t : Fin 3 → List Letter.{u}) (e : WordEquation) : Decidable (Satisfies t e) :=
  inferInstanceAs (Decidable (e.1.flatMap t = e.2.flatMap t))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma checks : ∀ e ∈ sys, (∀ f ∈ sys.erase e, Satisfies (omitted.{u} e) f) ∧ ¬ Satisfies (omitted.{u} e) e := by
  decide

lemma ind : Independent Letter.{u} sys := fun e he => ⟨omitted e, checks e he⟩

lemma nonper : Nonperiodic (subst.{u} []) := by
  intro ⟨w, _, h⟩
  obtain ⟨m, h1⟩ := h 1
  obtain ⟨n, h2⟩ := h 2
  have hne : FreeMonoid.ofList (subst.{u} [] 1) * FreeMonoid.ofList (subst.{u} [] 2) ≠
      FreeMonoid.ofList (subst.{u} [] 2) * FreeMonoid.ofList (subst.{u} [] 1) := by
    change ([ULift.up (1 : Fin 3), ULift.up (2 : Fin 3)] : List Letter.{u}) ≠ [ULift.up (2 : Fin 3), ULift.up (1 : Fin 3)]
    decide
  apply hne
  rw [h1, h2, ← pow_add, ← pow_add, Nat.add_comm]

set_option maxRecDepth 10000 in
lemma common : ∀ e ∈ sys, Satisfies (subst.{u} []) e := by decide

lemma sz : sys.card = 3 := by decide

end ThreeWords

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1805_09535.main) := by
  intro h
  have hc := h ThreeWords.Letter ThreeWords.sys ThreeWords.ind ⟨_, ThreeWords.nonper, ThreeWords.common⟩
  rw [ThreeWords.sz] at hc
  omega