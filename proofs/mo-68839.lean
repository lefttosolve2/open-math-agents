import OMAStatements.S_mo_68839
import Mathlib

-- Problem: mo-68839
-- Upstream: https://mathoverflow.net/questions/68839
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_68839

namespace OMA.Aux_mo_68839

variable {C D : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
  {d : ∀ n, C n →+ C (n + 1)} {e : ∀ n, D n →+ D (n + 1)}

def induced (f : ∀ n, C n →+ D n)
    (hf : ∀ n x, e n (f n x) = f (n + 1) (d n x)) (n : ℕ) :
    Cohom d n → Cohom e n :=
  Quot.lift (fun x : Cocycles d n =>
    Quot.mk (CohomRel e n) ⟨f (n + 1) x.val, by rw [hf, x.property, map_zero]⟩)
    (by
      rintro x y ⟨z, hz⟩
      apply Quot.sound
      exact ⟨f n z, by rw [hf, hz, map_sub]⟩)

end OMA.Aux_mo_68839

open OMA.Aux_mo_68839

theorem OMA.solution : type_of% @OMA.S_mo_68839.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ C _ d a h n
    refine ⟨⟨?_, ?_, ?_⟩, fun g => induced (d := d) (e := d)
      (fun i => a i g) (fun i => h.2.2.2 i g) n, fun _ _ _ => rfl, ?_, ?_⟩
    · intro x
      exact ⟨0, by rw [map_zero, sub_self]⟩
    · rintro x y ⟨z, hz⟩
      exact ⟨-z, by rw [map_neg, hz, neg_sub]⟩
    · rintro x y w ⟨z, hz⟩ ⟨u, hu⟩
      exact ⟨z + u, by rw [map_add, hz, hu, sub_add_sub_cancel]⟩
    · intro c
      refine Quot.inductionOn c (fun x => ?_)
      exact congrArg (Quot.mk (CohomRel d n)) (Subtype.ext (h.2.1 _ x.val))
    · intro g k c
      refine Quot.inductionOn c (fun x => ?_)
      exact congrArg (Quot.mk (CohomRel d n)) (Subtype.ext (h.2.2.1 _ g k x.val))
  · intro G _ C D _ _ d a e b hc hd f hf n A B ha hb
    let F := induced (d := d) (e := e) f hf.1 n
    have eqv : ∀ g c, F (A g c) = B g (F c) := by
      intro g c
      refine Quot.inductionOn c (fun x => ?_)
      let y : Cocycles e n := ⟨f (n + 1) x.val, by rw [hf.1, x.property, map_zero]⟩
      change F (A g (Quot.mk _ x)) = B g (Quot.mk _ y)
      rw [ha g x (by rw [hc.2.2.2, x.property, map_zero]),
          hb g y (by rw [hd.2.2.2, y.property, map_zero])]
      exact congrArg (Quot.mk (CohomRel e n)) (Subtype.ext (hf.2 _ g x.val))
    refine ⟨F, fun _ _ => rfl, eqv, ?_, ?_⟩
    · rintro f' F' hF' hclosed ⟨s, hs⟩ c
      refine Quot.inductionOn c (fun x => ?_)
      rw [hF' x (hclosed x)]
      unfold F induced
      dsimp only [Quot.lift_mk]
      apply Quot.sound
      refine ⟨s n x.val, ?_⟩
      change e n (s n x.val) = f (n + 1) x.val - f' (n + 1) x.val
      rw [hs, x.property, map_zero, add_zero]
    · intro I l r g c
      exact (congrArg I (by rw [eqv, r] : F (A g (I c)) = B g c)).symm.trans (l _)
  · intro G _ C _ d a h
    constructor
    · intro n x hx g
      rw [← h.2.2.2, hx]
    · intro n A ha x hx g
      rw [ha g x (by rw [hx, x.property])]
      exact congrArg (Quot.mk (CohomRel d n)) (Subtype.ext (hx g))
  · intro G _ C _ d a p h hp
    let D : ∀ n, InvLim C p n → InvLim C p (n + 1) :=
      fun n s => ⟨fun k => d k n (s.val k), by
        intro k
        rw [← (hp k).1, s.property]⟩
    let A : ∀ n, G → InvLim C p n → InvLim C p n :=
      fun n g s => ⟨fun k => a k n g (s.val k), by
        intro k
        rw [(hp k).2, s.property]⟩
    refine ⟨D, A, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun n s k => (h k).1 n (s.val k), ?_, ?_, ?_, ?_⟩
    · intro n s
      exact Subtype.ext (funext fun k => (h k).2.1 n (s.val k))
    · intro n g j s
      exact Subtype.ext (funext fun k => (h k).2.2.1 n g j (s.val k))
    · intro n g s
      exact Subtype.ext (funext fun k => (h k).2.2.2 n g (s.val k))
    · intro m n H hH s hs g hg
      exact hH g ⟨s.val m, hs m⟩ hg
