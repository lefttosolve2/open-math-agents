import OMAStatements.S_mo_513076
import Mathlib
namespace OMA.S_mo_513076

def alexTop (α : Type) (R : α → α → Prop) : TopSpace where
  carrier := α
  IsOpen W := ∀ p q, R p q → W p → W q
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_empty := fun _ _ _ h => h
  isOpen_inter := fun _ _ hU hV p q h ⟨a, b⟩ => ⟨hU p q h a, hV p q h b⟩
  isOpen_sUnion := fun _ hF p q h ⟨U, hU, hp⟩ => ⟨U, hU, hF U hU p q h hp⟩

def mkP (R : Bool × Bool → Bool × Bool → Prop) : AlgSpacePres where
  U := alexTop Bool (· = ·)
  UxU := alexTop (Bool × Bool) R
  carrier_eq := rfl
  rel := fun (p : Bool × Bool) => p.1 = p.2
  rel_refl := fun _ => rfl
  rel_symm := fun _ _ h => h.symm
  rel_trans := fun _ _ _ h1 h2 => h1.trans h2
  slice_open := fun _ _ _ p q h hp => h ▸ hp

theorem lc_iff (X : TopSpace) (S : X.carrier → Prop) :
    IsLocallyClosed X S ↔
      ∃ W : X.carrier → Prop, X.IsOpen W ∧ (∀ x, S x → W x) ∧ X.IsOpen (fun x => W x ∧ ¬ S x) := by
  constructor
  · rintro ⟨U, C, hU, hC, hS⟩
    refine ⟨U, hU, fun x hx => ((hS x).1 hx).1, ?_⟩
    have e : (fun x => U x ∧ ¬ S x) = (fun x => U x ∧ ¬ C x) := by
      funext x; apply propext; rw [hS x]; tauto
    rw [e]; exact X.isOpen_inter _ _ hU hC
  · rintro ⟨W, hW, hSW, hWS⟩
    refine ⟨W, fun x => ¬ (W x ∧ ¬ S x), hW, ?_, fun x => ?_⟩
    · have e : (fun x => ¬¬(W x ∧ ¬ S x)) = fun x => W x ∧ ¬ S x :=
        funext fun x => propext not_not
      unfold IsClosed; rw [e]; exact hWS
    · constructor
      · intro h; exact ⟨hSW x h, fun ⟨_, h2⟩ => h2 h⟩
      · rintro ⟨h1, h2⟩; by_contra h3; exact h2 ⟨h1, h3⟩

end OMA.S_mo_513076

open OMA.S_mo_513076 in
/-- Elementary manipulations of open/closed predicates (locally closed = open minus open), with Alexandrov topologies on Bool × Bool giving the three examples. -/
theorem OMA.solution : type_of% @OMA.S_mo_513076.main := by
  refine ⟨fun X S => ⟨?_, lc_iff X S, ?_, ?_⟩, fun P => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro hS
    exact ⟨fun _ => True, S, X.isOpen_univ, hS, fun x => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩⟩
  · intro ι W hW hcov hWS
    apply (lc_iff X S).2
    refine ⟨fun x => ∃ U, (∃ i, U = W i) ∧ U x,
      X.isOpen_sUnion _ (by rintro U ⟨i, rfl⟩; exact hW i),
      fun x hx => by obtain ⟨i, hi⟩ := hcov x hx; exact ⟨W i, ⟨i, rfl⟩, hi⟩, ?_⟩
    have e : (fun x => (∃ U, (∃ i, U = W i) ∧ U x) ∧ ¬ S x) =
        fun x => ∃ U, (∃ i, U = fun y => W i y ∧ ¬ S y) ∧ U x := by
      funext x; apply propext; constructor
      · rintro ⟨⟨U, ⟨i, rfl⟩, h⟩, hs⟩; exact ⟨_, ⟨i, rfl⟩, h, hs⟩
      · rintro ⟨U, ⟨i, rfl⟩, h, hs⟩; exact ⟨⟨W i, ⟨i, rfl⟩, h⟩, hs⟩
    rw [e]
    exact X.isOpen_sUnion _ (by rintro U ⟨i, rfl⟩; exact hWS i)
  · rintro Y f T ⟨U, C, hU, hC, hT⟩
    exact ⟨fun x => U (f.fn x), fun x => C (f.fn x), f.isOpen_preimage U hU,
      f.isOpen_preimage _ hC, fun x => hT (f.fn x)⟩
  · rintro ⟨W, C, hW, hC, hr⟩ x
    exact ⟨fun y => W (P.carrier_eq.mpr (x, y)), fun y => C (P.carrier_eq.mpr (x, y)),
      P.slice_open x W hW, P.slice_open x _ hC, fun y => hr _⟩
  · rintro ⟨W, C, hW, hC, hr⟩ T fg
    exact ⟨fun t => W (fg.fn t), fun t => C (fg.fn t), fg.isOpen_preimage W hW,
      fg.isOpen_preimage _ hC, fun t => hr _⟩
  · intro W C hW hC hr hCW
    unfold IsSeparated OMA.S_mo_513076.IsClosed
    have e : (fun p => ¬ P.rel p) = fun p => ¬ C p :=
      funext fun p => propext (by
        rw [hr p]; exact ⟨fun h hc => h ⟨hCW p hc, hc⟩, fun h ⟨_, hc⟩ => h hc⟩)
    rw [e]; exact hC
  · refine ⟨mkP (· = ·), fun p q h hp => h ▸ hp, ?_, true, false, ⟨by show (true : Bool) ≠ false; decide, ?_⟩⟩
    · refine ⟨fun _ => True, fun (p : Bool × Bool) => p.1 = p.2, fun _ _ _ _ => trivial,
        fun p q h hp => h ▸ hp, fun p => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩⟩
    · show ¬ ((true, false).1 = (true, false).2)
      decide
  · refine ⟨mkP (fun _ q => q.1 = q.2), ?_, ?_⟩
    · refine ⟨fun (p : Bool × Bool) => p.1 = p.2, fun _ => True, fun _ _ h _ => h,
        fun _ _ _ hp => hp, fun p => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩⟩
    · intro h
      exact h (true, false) (true, true) rfl (by show ¬ ((true : Bool) = false); decide) rfl
  · refine ⟨mkP (fun _ _ => True), ?_⟩
    rintro ⟨U, C, hU, hC, hr⟩
    obtain ⟨u, c⟩ := (hr (true, true)).1 rfl
    have u' := hU (true, true) (true, false) trivial u
    have c' : C (true, false) := by
      by_contra hc; exact hC (true, false) (true, true) trivial hc c
    have := (hr (true, false)).2 ⟨u', c'⟩
    exact Bool.noConfusion (this : (true : Bool) = false)
