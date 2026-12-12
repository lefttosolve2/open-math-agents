-- Upstream: statements/mo-513076.lean (declaration OMA.S_mo_513076.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_513076
import Mathlib

namespace OMA.S_mo_513076

def disc (α : Type) : TopSpace :=
  ⟨α, fun _ => True, trivial, trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩

def sier (α : Type) (A : α → Prop) : TopSpace where
  carrier := α
  IsOpen W := (∀ x, ¬ W x) ∨ (∀ x, (W x ↔ A x)) ∨ (∀ x, W x)
  isOpen_univ := Or.inr (Or.inr fun _ => trivial)
  isOpen_empty := Or.inl fun _ h => h
  isOpen_inter := by
    intro U V hU hV
    rcases hU with hU|hU|hU <;> rcases hV with hV|hV|hV
    all_goals first
      | exact Or.inl fun x h => hU x h.1
      | exact Or.inl fun x h => hV x h.2
      | exact Or.inr (Or.inr fun x => ⟨hU x, hV x⟩)
      | exact Or.inr (Or.inl fun x => by simp only [hU x, hV x, and_self, and_true, true_and])
  isOpen_sUnion := by
    intro F hF
    by_cases h1 : ∃ U, F U ∧ ∀ x, U x
    · obtain ⟨U, hU, hU'⟩ := h1
      exact Or.inr (Or.inr fun x => ⟨U, hU, hU' x⟩)
    by_cases h2 : ∃ U, F U ∧ ∀ x, (U x ↔ A x)
    · obtain ⟨U, hU, hU'⟩ := h2
      refine Or.inr (Or.inl fun x => ⟨?_, fun hx => ⟨U, hU, (hU' x).2 hx⟩⟩)
      rintro ⟨V, hV, hVx⟩
      rcases hF V hV with h|h|h
      · exact absurd hVx (h x)
      · exact (h x).1 hVx
      · exact absurd ⟨V, hV, h⟩ h1
    · refine Or.inl fun x ⟨V, hV, hVx⟩ => ?_
      rcases hF V hV with h|h|h
      · exact h x hVx
      · exact h2 ⟨V, hV, h⟩
      · exact h1 ⟨V, hV, h⟩

def PD : AlgSpacePres where
  U := disc Bool
  UxU := disc (Bool × Bool)
  carrier_eq := rfl
  rel := fun (p : Bool × Bool) => p.1 = p.2
  rel_refl := fun _ => rfl
  rel_symm := fun _ _ h => h.symm
  rel_trans := fun _ _ _ h1 h2 => h1.trans h2
  slice_open := fun _ _ _ => trivial

def PS (A : Bool × Bool → Prop) : AlgSpacePres where
  U := disc Bool
  UxU := sier (Bool × Bool) A
  carrier_eq := rfl
  rel := fun (p : Bool × Bool) => p.1 = p.2
  rel_refl := fun _ => rfl
  rel_symm := fun _ _ h => h.symm
  rel_trans := fun _ _ _ h1 h2 => h1.trans h2
  slice_open := fun _ _ _ => trivial

theorem lcb (X : TopSpace) (S : X.carrier → Prop) : IsLocallyClosed X S ↔
    ∃ W : X.carrier → Prop, X.IsOpen W ∧ (∀ x, S x → W x) ∧ X.IsOpen (fun x => W x ∧ ¬ S x) := by
  constructor
  · rintro ⟨U, C, hU, hC, h⟩
    refine ⟨U, hU, fun x hx => ((h x).1 hx).1, ?_⟩
    have e : (fun x => U x ∧ ¬ S x) = (fun x => U x ∧ ¬ C x) := funext fun x =>
      propext ⟨fun ⟨a, b⟩ => ⟨a, fun c => b ((h x).2 ⟨a, c⟩)⟩, fun ⟨a, b⟩ => ⟨a, fun s => b ((h x).1 s).2⟩⟩
    rw [e]
    exact X.isOpen_inter _ _ hU hC
  · rintro ⟨W, hW, hS, hWS⟩
    refine ⟨W, fun x => ¬ (W x ∧ ¬ S x), hW, ?_, fun x => ⟨fun s => ⟨hS x s, fun hh => hh.2 s⟩,
      fun ⟨a, b⟩ => Classical.byContradiction fun ns => b ⟨a, ns⟩⟩⟩
    have e : (fun x => ¬ ¬ (W x ∧ ¬ S x)) = (fun x => W x ∧ ¬ S x) := funext fun x => propext not_not
    show X.IsOpen (fun x => ¬ ¬ (W x ∧ ¬ S x))
    rw [e]
    exact hWS

theorem p1c (X : TopSpace) (S : X.carrier → Prop) : ∀ (ι : Type) (W : ι → X.carrier → Prop),
        (∀ i, X.IsOpen (W i)) →
        (∀ x, S x → ∃ i, W i x) →
        (∀ i, X.IsOpen (fun x => W i x ∧ ¬ S x)) →
        IsLocallyClosed X S := by
  intro ι W hW hS hWS
  rw [lcb]
  refine ⟨fun x => ∃ i, W i x, ?_, hS, ?_⟩
  · have h0 := X.isOpen_sUnion (fun U => ∃ i, U = W i) (by rintro U ⟨i, rfl⟩; exact hW i)
    have e : (fun x => ∃ U, (∃ i, U = W i) ∧ U x) = (fun x => ∃ i, W i x) := funext fun x =>
      propext ⟨fun ⟨U, ⟨i, hi⟩, hx⟩ => by subst hi; exact ⟨i, hx⟩, fun ⟨i, hx⟩ => ⟨W i, ⟨i, rfl⟩, hx⟩⟩
    rwa [e] at h0
  · have h0 := X.isOpen_sUnion (fun U => ∃ i, U = fun x => W i x ∧ ¬ S x)
      (by rintro U ⟨i, rfl⟩; exact hWS i)
    have e : (fun x => ∃ U, (∃ i, U = fun x => W i x ∧ ¬ S x) ∧ U x) =
        (fun x => (∃ i, W i x) ∧ ¬ S x) := funext fun x =>
      propext ⟨fun ⟨U, ⟨i, hi⟩, hx⟩ => by subst hi; exact ⟨⟨i, hx.1⟩, hx.2⟩,
        fun ⟨⟨i, hx⟩, hs⟩ => ⟨_, ⟨i, rfl⟩, hx, hs⟩⟩
    rwa [e] at h0

theorem p1d (X : TopSpace) : ∀ (Y : TopSpace) (f : ContMap X Y) (T : Y.carrier → Prop),
        IsLocallyClosed Y T → IsLocallyClosed X (fun x => T (f.fn x)) := by
  rintro Y f T ⟨U, C, hU, hC, h⟩
  exact ⟨fun x => U (f.fn x), fun x => C (f.fn x), f.isOpen_preimage U hU,
    f.isOpen_preimage _ hC, fun x => h (f.fn x)⟩

theorem p2 (P : AlgSpacePres) :
      (IsLocallySeparated P →
        ∀ x : P.U.carrier, IsLocallyClosed P.U (fun y => P.rel (P.carrier_eq.mpr (x, y)))) ∧
      (IsLocallySeparated P →
        ∀ (T : TopSpace) (fg : ContMap T P.UxU),
          IsLocallyClosed T (fun t => P.rel (fg.fn t))) ∧
      (∀ (W C : P.UxU.carrier → Prop),
        P.UxU.IsOpen W → IsClosed P.UxU C →
        (∀ p, P.rel p ↔ (W p ∧ C p)) →
        (∀ p, C p → W p) →
        IsSeparated P) := by
  refine ⟨?_, fun hl T fg => p1d T P.UxU fg P.rel hl, ?_⟩
  · rintro ⟨U, C, hU, hC, h⟩ x
    exact ⟨fun y => U (P.carrier_eq.mpr (x, y)), fun y => C (P.carrier_eq.mpr (x, y)),
      P.slice_open x U hU, P.slice_open x _ hC, fun y => h _⟩
  · intro W C hW hC h hCW
    have e : P.rel = C := funext fun p => propext ⟨fun r => ((h p).1 r).2, fun c => (h p).2 ⟨hCW p c, c⟩⟩
    unfold IsSeparated
    rw [e]
    exact hC

theorem p4a : IsLocallySeparated (PS fun (p : Bool × Bool) => p.1 = p.2) :=
  ⟨fun (p : Bool × Bool) => p.1 = p.2, fun _ => True, Or.inr (Or.inl fun _ => Iff.rfl),
    Or.inl fun _ h => h trivial, fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩⟩

theorem p4b : ¬ IsSeparated (PS fun (p : Bool × Bool) => p.1 = p.2) := by
  intro h
  rcases h with h|h|h
  · exact h (true, false) (show ¬ (true = false) by decide)
  · exact (h (true, true)).2 rfl rfl
  · exact h (true, true) rfl

theorem p5 : ¬ IsLocallySeparated (PS fun _ => False) := by
  rintro ⟨U, C, hU, hC, h⟩
  have h1 := (h (true, true)).1 rfl
  have h2 : ¬ (U (true, false) ∧ C (true, false)) := fun hh =>
    (show ¬ (true = false) by decide) ((h (true, false)).2 hh)
  have hU' : U (true, false) := by
    rcases hU with hU|hU|hU
    · exact absurd h1.1 (hU _)
    · exact absurd ((hU _).1 h1.1) (fun h => h)
    · exact hU _
  have hC' : C (true, false) := by
    rcases hC with hC|hC|hC
    · exact not_not.mp (hC _)
    · exact not_not.mp (fun hn => (hC _).1 hn)
    · exact absurd h1.2 (hC _)
  exact h2 ⟨hU', hC'⟩

end OMA.S_mo_513076

open OMA.S_mo_513076 in
theorem OMA.solution : type_of% @OMA.S_mo_513076.main :=
  ⟨fun X S => ⟨fun h => ⟨fun _ => True, S, X.isOpen_univ, h, fun _ => ⟨fun s => ⟨trivial, s⟩, fun hh => hh.2⟩⟩,
      lcb X S, p1c X S, p1d X⟩,
    p2,
    ⟨PD, trivial, ⟨fun _ => True, PD.rel, trivial, trivial, fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩⟩,
      true, false, show ¬ (true = false) by decide, show ¬ (true = false) by decide⟩,
    ⟨_, p4a, p4b⟩, ⟨_, p5⟩⟩
