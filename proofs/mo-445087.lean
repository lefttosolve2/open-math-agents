import OMAStatements.S_mo_445087
import Mathlib

-- Problem: mo-445087
-- Upstream: https://mathoverflow.net/questions/445087
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_445087

theorem OMA.solution : type_of% @OMA.S_mo_445087.main := by
  refine ⟨?_, by decide⟩
  intro H f e z assoc comm unit self
  have left (x : H) : f e x = x := by rw [comm, unit]
  have cancel (x y : H) : f x (f x y) = y := by rw [← assoc, self, left]
  have swap (a b c : H) : f a (f b c) = f b (f a c) := by
    rw [← assoc, comm a b, assoc]
  have fold (l : List H) (a : H) : l.foldl f a = f a (l.foldl f e) := by
    induction l generalizing a with
    | nil => exact (unit a).symm
    | cons x xs ih =>
      simp only [List.foldl_cons, left]
      rw [ih (f a x), ih x, assoc]
  let J := johnsonLift f e z
  have empty : J [] = e := unit e
  have cons (x : H) (l : List H) : J (x :: l) = f (f x z) (J l) := by
    have flip : parityBool (l.length + 1) = !(parityBool l.length) := by
      apply Bool.eq_iff_iff.mpr
      simp [parityBool]
      omega
    simp only [J, johnsonLift, List.foldl_cons, left, List.length_cons, flip]
    rw [fold l x, assoc, assoc x z, swap z (l.foldl f e)]
    cases parityBool l.length <;> simp [unit, self]
  have band (u v t : H) (l : List H) (h : t = f (f u v) z) :
      J (u :: v :: l) = J (t :: l) := by
    rw [cons, cons, cons, h, assoc (f u v), self, unit,
      assoc u z, assoc v z, swap z v, cancel, assoc]
  have move (a b : List H) (h : johnsonMove f e z a b) : J a = J b := by
    have birth (l : List H) : J (z :: l) = J l := by rw [cons, self, left]
    rcases h with ⟨hl, hs⟩ | ⟨l, h⟩ | ⟨u, v, t, l, ht, h⟩
    · simp only [J, johnsonLift, hl, hs]
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (birth _).symm
      · exact birth _
    · have eq : t = f (f u v) z := by rw [← ht, comm t, cancel]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact band u v t _ eq
      · exact (band u v t _ eq).symm
  have app (a b : List H) : J (a ++ b) = f (J a) (J b) := by
    induction a with
    | nil => rw [List.nil_append, empty, left]
    | cons x xs ih => rw [List.cons_append, cons, ih, cons, assoc (f x z)]
  refine ⟨fun u v t => band u v t [], move, ?_, app, ?_, ?_⟩
  · intro chain a b ha hb hc
    induction chain generalizing a with
    | nil => simp at ha
    | cons x xs ih =>
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst a
      cases xs with
      | nil =>
        simp at hb
        rw [hb]
      | cons y ys =>
        rw [isMoveChain] at hc
        exact (move x y hc.1).trans (ih y rfl (by simpa using hb) hc.2)
  · intro ξ lin he hz
    constructor
    · intro a b
      unfold spinQuad
      exact (congrArg ξ (app a b)).trans (lin _ _)
    · intro a b c k h
      unfold spinQuad
      rw [h, lin, lin]
      cases parityBool k <;> simp [he, hz]
  · intro ξ ψ _ _ hx hy
    exact ⟨by rw [hx, hy]; rfl, fun _ => rfl⟩
