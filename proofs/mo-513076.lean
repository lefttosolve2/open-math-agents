import OMAStatements.S_mo_513076

open OMA.S_mo_513076

namespace OMA.P_mo_513076

theorem closed_local {X : TopSpace} {S : X.carrier → Prop}
    (h : IsClosed X S) : IsLocallyClosed X S :=
  ⟨fun _ => True, S, X.isOpen_univ, h, fun x => by simp⟩

theorem pullback {X Y : TopSpace} (f : ContMap X Y) {S : Y.carrier → Prop}
    (h : IsLocallyClosed Y S) : IsLocallyClosed X (fun x => S (f.fn x)) := by
  obtain ⟨U, C, hU, hC, hS⟩ := h
  exact ⟨_, _, f.isOpen_preimage U hU, f.isOpen_preimage _ hC, fun x => hS (f.fn x)⟩

theorem neighborhood (X : TopSpace) (S : X.carrier → Prop) :
    IsLocallyClosed X S ↔
      ∃ W : X.carrier → Prop,
        X.IsOpen W ∧ (∀ x, S x → W x) ∧ X.IsOpen (fun x => W x ∧ ¬ S x) := by
  classical
  constructor
  · rintro ⟨U, C, hU, hC, hS⟩
    refine ⟨U, hU, fun x hx => ((hS x).mp hx).1, ?_⟩
    have he : (fun x => U x ∧ ¬ S x) = (fun x => U x ∧ ¬ C x) := by
      funext x
      rw [hS x]
      apply propext
      exact ⟨fun h => ⟨h.1, fun hc => h.2 ⟨h.1, hc⟩⟩,
        fun h => ⟨h.1, fun hc => h.2 hc.2⟩⟩
    rw [he]
    exact X.isOpen_inter _ _ hU hC
  · rintro ⟨W, hW, hSW, hD⟩
    refine ⟨W, fun x => ¬ (W x ∧ ¬ S x), hW, ?_, ?_⟩
    · unfold IsClosed
      simpa only [not_not] using hD
    · intro x
      exact ⟨fun hx => ⟨hSW x hx, fun hd => hd.2 hx⟩,
        fun h => Classical.byContradiction (fun hn => h.2 ⟨h.1, hn⟩)⟩

theorem indexed_union (X : TopSpace) {ι : Type} (W : ι → X.carrier → Prop)
    (h : ∀ i, X.IsOpen (W i)) : X.IsOpen (fun x => ∃ i, W i x) := by
  have hu := X.isOpen_sUnion (fun U => ∃ i, U = W i) (by
    rintro U ⟨i, rfl⟩
    exact h i)
  have he : (fun x => ∃ U, (∃ i, U = W i) ∧ U x) = (fun x => ∃ i, W i x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨U, ⟨i, rfl⟩, hx⟩
      exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨W i, ⟨i, rfl⟩, hx⟩
  exact he ▸ hu

def upward (A : Type) (r : A → A → Prop) : TopSpace where
  carrier := A
  IsOpen U := ∀ a b, r a b → U a → U b
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_empty := fun _ _ _ h => h
  isOpen_inter := fun _ _ hU hV a b hab hx => ⟨hU a b hab hx.1, hV a b hab hx.2⟩
  isOpen_sUnion := by
    rintro F hF a b hab ⟨U, hU, hx⟩
    exact ⟨U, hU, hF U hU a b hab hx⟩

def boolPres (r : (Bool × Bool) → (Bool × Bool) → Prop) : AlgSpacePres where
  U := upward Bool (fun _ _ => False)
  UxU := upward (Bool × Bool) r
  carrier_eq := rfl
  rel p := p.1 = p.2
  rel_refl := fun _ => rfl
  rel_symm := fun _ _ h => h.symm
  rel_trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
  slice_open := fun _ _ _ _ _ h _ => False.elim h

end OMA.P_mo_513076

open OMA.P_mo_513076

theorem OMA.solution : type_of% @OMA.S_mo_513076.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X S
    refine ⟨closed_local, neighborhood X S, ?_, fun _ f _ => pullback f⟩
    intro ι W hW hcover hD
    apply (neighborhood X S).mpr
    refine ⟨fun x => ∃ i, W i x, indexed_union X W hW, hcover, ?_⟩
    have he : (fun x => (∃ i, W i x) ∧ ¬ S x) =
        (fun x => ∃ i, W i x ∧ ¬ S x) := by
      funext x
      apply propext
      constructor
      · rintro ⟨⟨i, hi⟩, hx⟩
        exact ⟨i, hi, hx⟩
      · rintro ⟨i, hi, hx⟩
        exact ⟨⟨i, hi⟩, hx⟩
    rw [he]
    exact indexed_union X _ hD
  · intro P
    refine ⟨?_, fun h _ fg => pullback fg h, ?_⟩
    · intro h x
      exact pullback ⟨fun y => P.carrier_eq.mpr (x, y), P.slice_open x⟩ h
    · intro W C _ hC hrel hCW
      have he : P.rel = C := by
        funext p
        exact propext ((hrel p).trans ⟨And.right, fun hp => ⟨hCW p hp, hp⟩⟩)
      unfold IsSeparated
      rwa [he]
  · let P := boolPres (fun _ _ => False)
    have h : IsSeparated P := fun _ _ hab _ => False.elim hab
    exact ⟨P, h, closed_local h, false, true, by intro h; exact Bool.noConfusion h, by intro h; exact Bool.noConfusion h⟩
  · let P := boolPres (fun a b => a = (false, true) ∧ b = (false, false))
    have hU : P.UxU.IsOpen P.rel := by
      intro a b hab _
      change a = (false, true) ∧ b = (false, false) at hab
      rw [hab.2]
      rfl
    have hC : IsClosed P.UxU (fun _ => True) := by
      intro a b hab ha
      exact ha
    refine ⟨P, ⟨P.rel, fun _ => True, hU, hC, fun p => by simp⟩, ?_⟩
    intro h
    have hn : ¬ P.rel (false, true) := by intro h; exact Bool.noConfusion h
    exact h (false, true) (false, false) ⟨rfl, rfl⟩ hn rfl
  · let P := boolPres (fun _ _ => True)
    refine ⟨P, ?_⟩
    rintro ⟨U, C, hU, hC, he⟩
    have hd : P.rel (false, false) := rfl
    have hx := (he (false, false)).mp hd
    have hu : U (false, true) := hU (false, false) (false, true) trivial hx.1
    have hc : C (false, true) := by
      exact Classical.byContradiction (fun hn => hC (false, true) (false, false) trivial hn hx.2)
    have hf : ¬ P.rel (false, true) := by intro h; exact Bool.noConfusion h
    exact hf ((he (false, true)).mpr ⟨hu, hc⟩)
