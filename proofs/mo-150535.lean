import OMAStatements.S_mo_150535
import Mathlib

open OMA.S_mo_150535

namespace OMA.P_mo_150535

lemma cancelZero (C : PreadditiveCat) {X Y : C.Obj} (a b : C.Hom X Y)
    (h : C.addMor a b = a) : b = C.zeroMor X Y := by
  calc
    b = C.addMor b (C.zeroMor X Y) := (C.add_zero b).symm
    _ = C.addMor b (C.addMor a (C.negMor a)) := by rw [C.add_neg]
    _ = C.addMor (C.addMor b a) (C.negMor a) := (C.add_assoc _ _ _).symm
    _ = C.zeroMor X Y := by rw [C.add_comm b a, h, C.add_neg]

lemma general (C : PreadditiveCat) (A B D : C.Obj)
    (i : C.Hom A B) (k : C.Hom B D) :
    (∀ (p : C.Hom B A) (s : C.Hom D B),
        IsCompletedSplitting C A B D i k p s →
        IsOrderTwo C A B D i k ∧ C.comp p s = C.zeroMor D A ∧
        IsShortExact C A B D i k) ∧
      (IsShortExact C A B D i k →
        IsExactAt C A B D i k ∧ IsOrderTwo C A B D i k) ∧
      (IsExactAt C A B D i k → IsOrderTwo C A B D i k) := by
  refine ⟨?_, ?_, fun h => h.1⟩
  · intro p s ⟨hp, hs, hb⟩
    have hi := congrArg (fun x => C.comp x i) hb
    simp only [C.add_comp, C.comp_assoc, hp, C.comp_id, C.id_comp] at hi
    have hki := congrArg (fun x => C.comp k x) (cancelZero C _ _ hi)
    rw [← C.comp_assoc, hs, C.id_comp, C.comp_zero] at hki
    have hj := congrArg (fun x => C.comp p x) hb
    simp only [C.comp_add, ← C.comp_assoc, hp, C.id_comp, C.comp_id] at hj
    have hps := congrArg (fun x => C.comp x s) (cancelZero C _ _ hj)
    rw [C.comp_assoc, hs, C.comp_id, C.zero_comp] at hps
    have hm : IsMono C i := by
      intro W g f h
      have e := congrArg (fun x => C.comp p x) h
      simpa only [← C.comp_assoc, hp, C.id_comp] using e
    have he : IsEpi C k := by
      intro W g f h
      have e := congrArg (fun x => C.comp x s) h
      simpa only [C.comp_assoc, hs, C.comp_id] using e
    refine ⟨hki, hps, hm, he, ⟨hki, ?_⟩, ⟨hki, ?_⟩⟩
    · intro W f hf
      have e := congrArg (fun x => C.comp x f) hb
      simp only [C.add_comp, C.comp_assoc, hf, C.comp_zero, C.add_zero, C.id_comp] at e
      exact ⟨C.comp p f, e, fun v hv => hm v _ (hv.trans e.symm)⟩
    · intro W f hf
      have e := congrArg (fun x => C.comp f x) hb
      simp only [C.comp_add, ← C.comp_assoc, hf, C.zero_comp, C.zero_add, C.comp_id] at e
      exact ⟨C.comp f s, e, fun v hv => he v _ (hv.trans e.symm)⟩
  · intro ⟨hm, he, hk, hc⟩
    refine ⟨⟨hk.1, A, i, C.id A, hk, ?_, C.comp_id i⟩, hk.1⟩
    intro W f g h
    simpa only [C.comp_id] using h

def size (b : Fin 3) : ℕ := 2 ^ b.val
abbrev G (b : Fin 3) := Fin (size b)
instance (b : Fin 3) : NeZero (size b) := ⟨by unfold size; positivity⟩
def Valid {a b : Fin 3} (f : G a → G b) : Prop :=
  f 0 = 0 ∧ ∀ x y, f (x + y) = f x + f y
instance {a b : Fin 3} (f : G a → G b) : Decidable (Valid f) := by
  unfold Valid
  infer_instance
abbrev H (a b : Fin 3) := {f : G a → G b // Valid f}

abbrev Cfin : PreadditiveCat where
  Obj := Fin 3
  Hom := H
  id := fun _ => ⟨fun x => x, ⟨rfl, fun _ _ => rfl⟩⟩
  comp := fun g f => ⟨fun x => g.val (f.val x), by
    refine ⟨?_, ?_⟩
    · dsimp only; rw [f.property.1, g.property.1]
    · intro x y; dsimp only; rw [f.property.2, g.property.2]⟩
  id_comp := by intros; apply Subtype.ext; rfl
  comp_id := by intros; apply Subtype.ext; rfl
  comp_assoc := by intros; apply Subtype.ext; rfl
  zeroMor := fun _ _ => ⟨fun _ => 0, ⟨rfl, fun _ _ => (zero_add _).symm⟩⟩
  addMor := fun f g => ⟨fun x => f.val x + g.val x, by
    refine ⟨?_, ?_⟩
    · dsimp only; rw [f.property.1, g.property.1, zero_add]
    · intro x y; dsimp only; rw [f.property.2, g.property.2]; ac_rfl⟩
  negMor := fun f => ⟨fun x => -f.val x, by
    refine ⟨?_, ?_⟩
    · dsimp only; rw [f.property.1, neg_zero]
    · intro x y; dsimp only; rw [f.property.2, neg_add]⟩
  add_assoc := by intros; apply Subtype.ext; funext x; exact add_assoc _ _ _
  zero_add := by intros; apply Subtype.ext; funext x; exact zero_add _
  add_zero := by intros; apply Subtype.ext; funext x; exact add_zero _
  add_neg := by intros; apply Subtype.ext; funext x; exact add_neg_cancel _
  add_comm := by intros; apply Subtype.ext; funext x; exact add_comm _ _
  comp_add := by intro X Y Z g f h; apply Subtype.ext; funext x; exact g.property.2 _ _
  add_comp := by intros; apply Subtype.ext; rfl
  comp_zero := by intro X Y Z g; apply Subtype.ext; funext x; exact g.property.1
  zero_comp := by intros; apply Subtype.ext; rfl

instance : Fintype Cfin.Obj := inferInstanceAs (Fintype (Fin 3))
instance (n : ℕ) : OfNat Cfin.Obj n := inferInstanceAs (OfNat (Fin 3) n)
instance (a b : Cfin.Obj) : DecidableEq (Cfin.Hom a b) :=
  inferInstanceAs (DecidableEq (H a b))
instance (a b : Cfin.Obj) : Fintype (Cfin.Hom a b) :=
  Subtype.fintype (@Valid a b)

def incl : H 1 2 := ⟨fun x => if x = 0 then 0 else 2, by decide +kernel⟩
def proj : H 2 1 := ⟨fun x => ⟨x.val % 2, by change x.val % 2 < 2; omega⟩, by decide +kernel⟩

instance (a b d : Cfin.Obj) (i : Cfin.Hom a b) (k : Cfin.Hom b d) :
    Decidable (IsOrderTwo Cfin a b d i k) := by
  unfold IsOrderTwo
  infer_instance
instance (a b : Cfin.Obj) (i : Cfin.Hom a b) :
    Decidable (IsMono Cfin i) := by
  unfold IsMono
  change Decidable (∀ (W : Cfin.Obj) (g1 g2 : Cfin.Hom W a), _)
  infer_instance
instance (a b : Cfin.Obj) (i : Cfin.Hom a b) :
    Decidable (IsEpi Cfin i) := by
  unfold IsEpi
  change Decidable (∀ (Z : Cfin.Obj) (h1 h2 : Cfin.Hom b Z), _)
  infer_instance
instance (a b d : Cfin.Obj) (i : Cfin.Hom a b) (k : Cfin.Hom b d) :
    Decidable (IsKernel Cfin k i) := by
  unfold IsKernel
  change Decidable (_ ∧ ∀ (W : Cfin.Obj) (h : Cfin.Hom W b), _)
  infer_instance
instance (a b d : Cfin.Obj) (i : Cfin.Hom a b) (k : Cfin.Hom b d) :
    Decidable (IsCokernel Cfin i k) := by
  unfold IsCokernel
  change Decidable (_ ∧ ∀ (Z : Cfin.Obj) (h : Cfin.Hom b Z), _)
  infer_instance
instance (a b d : Cfin.Obj) (i : Cfin.Hom a b) (k : Cfin.Hom b d) :
    Decidable (IsShortExact Cfin a b d i k) := by
  unfold IsShortExact
  infer_instance
instance (a b d : Cfin.Obj) (i : Cfin.Hom a b) (k : Cfin.Hom b d)
    (p : Cfin.Hom b a) (s : Cfin.Hom d b) :
    Decidable (IsCompletedSplitting Cfin a b d i k p s) := by
  unfold IsCompletedSplitting
  infer_instance

lemma notExact (C : PreadditiveCat) (A : C.Obj) (h : C.id A ≠ C.zeroMor A A) :
    ¬ IsExactAt C A A A (C.zeroMor A A) (C.zeroMor A A) := by
  intro ⟨_, K, k, e, hk, he, hke⟩
  have hz : k = C.zeroMor K A := he k _ (hke.trans (C.zero_comp e).symm)
  obtain ⟨u, hu, _⟩ := hk.2 (C.id A) (C.zero_comp _)
  rw [hz, C.zero_comp] at hu
  exact h hu.symm

end OMA.P_mo_150535

open OMA.P_mo_150535

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_150535.main := by
  refine ⟨general, Cfin, ?_, ?_, ?_, ?_⟩
  · exact ⟨1, 1, 1, Cfin.id 1, Cfin.id 1, by decide +kernel⟩
  · exact ⟨1, 1, 1, Cfin.zeroMor 1 1, Cfin.zeroMor 1 1,
      by decide +kernel, notExact Cfin 1 (by decide +kernel)⟩
  · refine ⟨1, 2, 1, incl, proj, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
  · exact ⟨1, 1, 0, Cfin.id 1, Cfin.zeroMor 1 0,
      Cfin.id 1, Cfin.zeroMor 0 1, by decide +kernel⟩
