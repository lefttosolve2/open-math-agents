import OMAStatements.S_mo_68839
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic

open OMA.S_mo_68839

namespace OMA.P_mo_68839

variable {C D : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
variable {dC : ∀ n, C n →+ C (n + 1)} {dD : ∀ n, D n →+ D (n + 1)}

theorem cohomRelEquivalence (n : ℕ) : Equivalence (CohomRel dC n) := by
  constructor
  · intro x
    exact ⟨0, by rw [map_zero, sub_self]⟩
  · intro x y h
    obtain ⟨z, hz⟩ := h
    exact ⟨-z, by rw [map_neg, hz, neg_sub]⟩
  · intro x y w hxy hyw
    obtain ⟨a, ha⟩ := hxy
    obtain ⟨b, hb⟩ := hyw
    exact ⟨a + b, by rw [map_add, ha, hb, sub_add_sub_cancel]⟩

def cohomMap (f : ∀ n, C n →+ D n)
    (hf : ∀ n x, dD n (f n x) = f (n + 1) (dC n x)) (n : ℕ) :
    Cohom dC n → Cohom dD n :=
  Quot.lift
    (fun x : Cocycles dC n =>
      Quot.mk (CohomRel dD n) ⟨f (n + 1) x.1, by rw [hf, x.2, map_zero]⟩)
    (by
      intro x y h
      obtain ⟨z, hz⟩ := h
      apply Quot.sound
      refine ⟨f n z, ?_⟩
      change dD n (f n z) = f (n + 1) x.1 - f (n + 1) y.1
      rw [hf, hz, map_sub])

end OMA.P_mo_68839

open OMA.P_mo_68839

theorem OMA.solution : type_of% @OMA.S_mo_68839.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ C _ d act hc n
    refine ⟨cohomRelEquivalence n, fun g => cohomMap (fun m => act m g) (fun m => hc.2.2.2 m g) n, ?_, ?_, ?_⟩
    · intros
      rfl
    · intro c
      induction c using Quot.ind with
      | mk x =>
        apply congrArg (Quot.mk (CohomRel d n))
        apply Subtype.ext
        exact hc.2.1 (n + 1) x.1
    · intro g h c
      induction c using Quot.ind with
      | mk x =>
        apply congrArg (Quot.mk (CohomRel d n))
        apply Subtype.ext
        exact hc.2.2.1 (n + 1) g h x.1
  · intro G _ C D _ _ dC actC dD actD hc hd f hf n HactC HactD repC repD
    let Hf := cohomMap f hf.1 n
    have fcycle (x : Cocycles dC n) : dD (n + 1) (f (n + 1) x.1) = 0 := by
      rw [hf.1, x.2, map_zero]
    have repF (x : Cocycles dC n) : Hf (Quot.mk _ x) =
        Quot.mk _ ⟨f (n + 1) x.1, fcycle x⟩ := rfl
    have equiv (g : G) (c : Cohom dC n) : Hf (HactC g c) = HactD g (Hf c) := by
      induction c using Quot.ind with
      | mk x =>
        have hx : dC (n + 1) (actC (n + 1) g x.1) = 0 := by
          rw [hc.2.2.2, x.2, map_zero]
        have hy : dD (n + 1) (actD (n + 1) g (f (n + 1) x.1)) = 0 := by
          rw [hd.2.2.2, fcycle x, map_zero]
        rw [repC g x hx, repF x, repD g ⟨f (n + 1) x.1, fcycle x⟩ hy, repF ⟨actC (n + 1) g x.1, hx⟩]
        apply congrArg (Quot.mk (CohomRel dD n))
        apply Subtype.ext
        exact hf.2 (n + 1) g x.1
    refine ⟨Hf, fun x hx => repF x, equiv, ?_, ?_⟩
    · intro f' Hf' repF' f'cycle hom c
      obtain ⟨h, hh⟩ := hom
      induction c using Quot.ind with
      | mk x =>
        rw [repF x, repF' x (f'cycle x)]
        apply Quot.sound
        refine ⟨h n x.1, ?_⟩
        change dD n (h n x.1) = f (n + 1) x.1 - f' (n + 1) x.1
        symm
        simpa only [x.2, map_zero, add_zero] using hh x.1
    · intro Hinv leftInv rightInv g c
      calc
        Hinv (HactD g c) = Hinv (HactD g (Hf (Hinv c))) :=
          congrArg (fun y => Hinv (HactD g y)) (rightInv c).symm
        _ = Hinv (Hf (HactC g (Hinv c))) := congrArg Hinv (equiv g (Hinv c)).symm
        _ = HactC g (Hinv c) := leftInv _
  · intro G _ C _ d act hc
    constructor
    · intro n x fixed g
      rw [← hc.2.2.2, fixed g]
    · intro n Hact rep x fixed g
      have hx : d (n + 1) (act (n + 1) g x.1) = 0 := by
        rw [fixed g, x.2]
      rw [rep g x hx]
      apply congrArg (Quot.mk (CohomRel d n))
      exact Subtype.ext (fixed g)
  · intro G _ C _ d act π hc hp
    let dLim (n : ℕ) (s : InvLim C π n) : InvLim C π (n + 1) :=
      ⟨fun k => d k n (s.1 k), fun k => by rw [← (hp k).1, s.2 k]⟩
    let actLim (n : ℕ) (g : G) (s : InvLim C π n) : InvLim C π n :=
      ⟨fun k => act k n g (s.1 k), fun k => by rw [(hp k).2, s.2 k]⟩
    refine ⟨dLim, actLim, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intros
      rfl
    · intros
      rfl
    · intro n s k
      exact (hc k).1 n (s.1 k)
    · intro n s
      exact Subtype.ext (funext fun k => (hc k).2.1 n (s.1 k))
    · intro n g h s
      exact Subtype.ext (funext fun k => (hc k).2.2.1 n g h (s.1 k))
    · intro n g s
      exact Subtype.ext (funext fun k => (hc k).2.2.2 n g (s.1 k))
    · intro m n Hactm rep s hs g hgs
      exact rep g ⟨s.1 m, hs m⟩ hgs
