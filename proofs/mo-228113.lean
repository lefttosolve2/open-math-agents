import OMAStatements.S_mo_228113
import Mathlib

open OMA.S_mo_228113

lemma key {S : Type} [Semigroup S] (t e : S) {X : Type} (ι : X → S) (hι : Function.Injective ι)
    (hrange : ∀ s, s * t = e ↔ ∃ x, ι x = s) (r : X → X → Prop)
    (hr : ∀ x y, r x y ↔ ι x * ι y = e) :
    ∀ {n : Nat} (p : F MemAt n) (v : Fin n → X),
      Holds (si t e) (tr p) (ι ∘ v) ↔ Holds (mi r) p v := by
  intro n p
  induction p with
  | a q => intro v; cases q <;> simp [tr, Holds, si, mi, hι.eq_iff, hr]
  | bot => intro v; simp [tr, Holds]
  | imp p q ihp ihq => intro v; simp [tr, Holds, ihp, ihq]
  | all p ih => intro v; simp [tr, Holds, si, hrange, ← Fin.comp_cons, ih]

theorem OMA.solution : type_of% @OMA.S_mo_228113.main := by
  intro T
  constructor
  · rintro ⟨X, ⟨x0⟩, r, hT⟩
    classical
    let _ : Semigroup (X ⊕ Option Bool) :=
      { mul := fun a b => Sum.inr (some (match a, b with
          | Sum.inl x, Sum.inl y => decide (r x y)
          | Sum.inl _, Sum.inr o => o.isNone
          | Sum.inr _, _ => false))
        mul_assoc := fun a b c => by rcases a with x | k <;> rfl }
    have hrange : ∀ s : X ⊕ Option Bool, s * Sum.inr none = Sum.inr (some true) ↔ ∃ x, Sum.inl x = s := by
      rintro (x | k)
      · exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
      · exact ⟨nofun, fun ⟨_, h⟩ => nomatch h⟩
    refine ⟨X ⊕ Option Bool, inferInstance, Sum.inr none, Sum.inr (some true),
      ⟨Sum.inl x0, (hrange _).2 ⟨x0, rfl⟩⟩, fun p hp => ?_⟩
    convert (key (Sum.inr none) (Sum.inr (some true)) Sum.inl Sum.inl_injective hrange r
      (fun x y => by
        show _ ↔ Sum.inr (some (decide (r x y))) = _
        simp) p Fin.elim0).2 (hT p hp)
  · rintro ⟨S, inst, t, e, ⟨x0, hx0⟩, hT⟩
    refine ⟨{s : S // s * t = e}, ⟨⟨x0, hx0⟩⟩, fun x y => x.1 * y.1 = e, fun p hp => ?_⟩
    convert (key t e Subtype.val Subtype.val_injective
      (fun s => ⟨fun hs => ⟨⟨s, hs⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩)
      (fun x y => x.1 * y.1 = e) (fun x y => Iff.rfl) p Fin.elim0).1 (by convert hT p hp)
