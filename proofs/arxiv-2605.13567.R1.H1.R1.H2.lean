import OMAReductions.R_arxiv_2605_13567_R1_H1_R1

-- Step arxiv-2605.13567.R1.H1.R1.H2: hypothesis H2 of reduction arxiv-2605.13567.R1.H1.R1
-- Credit: @MatEE404
-- H2 := a symmetric relation whose parity double cover never joins (e, false) to (e, true) is
-- properly 2-colourable.
-- Proof: call x, y linked when (x, false) reaches (y, b) for some b; this is an equivalence
-- (flipping both parities preserves reachability, and reachability is symmetric). Pick a
-- representative r of each class by Classical.epsilon and colour x by whether (r, false) reaches
-- (x, false). Adjacent x, y share r; equal colours would join (y, false) to (y, true) or
-- (x, false) to (x, true).

namespace OMA.A2605Colour

open Relation

def T {V : Type} (R : V → V → Prop) : V × Bool → V × Bool → Prop :=
  fun x y => R x.1 y.1 ∧ x.2 ≠ y.2

theorem flip {V : Type} (R : V → V → Prop) (a b : V × Bool)
    (h : ReflTransGen (T R) a b) : ReflTransGen (T R) (a.1, !a.2) (b.1, !b.2) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hst ih =>
    refine ih.tail ⟨hst.1, ?_⟩
    intro he
    apply hst.2
    simpa using he

theorem symm' {V : Type} (R : V → V → Prop) (hR : ∀ x y, R x y → R y x) (a b : V × Bool)
    (h : ReflTransGen (T R) a b) : ReflTransGen (T R) b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hst ih => exact ReflTransGen.head ⟨hR _ _ hst.1, Ne.symm hst.2⟩ ih

def rel {V : Type} (R : V → V → Prop) (x y : V) : Prop :=
  ∃ b : Bool, ReflTransGen (T R) (x, false) (y, b)

theorem rtrans {V : Type} (R : V → V → Prop) (x y z : V) (hzx : rel R z x) (hxy : rel R x y) :
    rel R z y := by
  obtain ⟨b, h1⟩ := hzx
  obtain ⟨b', h2⟩ := hxy
  cases b
  · exact ⟨b', h1.trans h2⟩
  · exact ⟨!b', h1.trans (flip R _ _ h2)⟩

theorem rsymm {V : Type} (R : V → V → Prop) (hR : ∀ x y, R x y → R y x) (x y : V)
    (hxy : rel R x y) : rel R y x := by
  obtain ⟨b, h⟩ := hxy
  have h' := symm' R hR _ _ h
  cases b
  · exact ⟨false, h'⟩
  · exact ⟨true, flip R _ _ h'⟩

end OMA.A2605Colour

open OMA.A2605Colour Relation in
theorem OMA.solution : OMA.R_arxiv_2605_13567_R1_H1_R1.H2 := by
  intro V _ R hR hno
  classical
  let rep : V → V := fun x => @Classical.epsilon V ⟨x⟩ (fun r => rel R r x)
  have hrep : ∀ x, rel R (rep x) x := fun x =>
    @Classical.epsilon_spec V (fun r => rel R r x) ⟨x, ⟨false, ReflTransGen.refl⟩⟩
  have hrepeq : ∀ x y, rel R x y → rep x = rep y := by
    intro x y h
    have hp : (fun r => rel R r x) = (fun r => rel R r y) :=
      funext fun r => propext ⟨fun h' => rtrans R _ _ _ h' h,
        fun h' => rtrans R _ _ _ h' (rsymm R hR _ _ h)⟩
    exact congrArg (fun p => @Classical.epsilon V ⟨x⟩ p) hp
  refine ⟨fun x => decide (ReflTransGen (T R) (rep x, false) (x, false)), ?_⟩
  intro x y hxy hc
  have hst : T R (x, false) (y, true) := ⟨hxy, Bool.false_ne_true⟩
  have hst' : T R (x, true) (y, false) := ⟨hxy, Bool.false_ne_true.symm⟩
  have he : rep x = rep y := hrepeq x y ⟨true, ReflTransGen.single hst⟩
  have hx : rel R (rep y) x := he ▸ hrep x
  simp only [he] at hc
  obtain ⟨b, hb⟩ := hx
  cases b
  · have h1 : decide (ReflTransGen (T R) (rep y, false) (x, false)) = true := decide_eq_true hb
    rw [h1] at hc
    have h2 := of_decide_eq_true hc.symm
    exact hno y ((symm' R hR _ _ h2).trans (hb.tail hst))
  · have h3 : ReflTransGen (T R) (rep y, false) (y, false) := hb.tail hst'
    rw [decide_eq_true h3] at hc
    have h2 := of_decide_eq_true hc
    exact hno x ((symm' R hR _ _ h2).trans hb)
