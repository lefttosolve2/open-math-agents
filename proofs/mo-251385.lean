import OMAStatements.S_mo_251385
import Mathlib

/-!
The meet is given pointwise by the infimum over binary decompositions. It preserves binary
suprema: one inequality merges two decompositions using coframe distributivity, the other
restricts a decomposition of `a ⊔ b` to `a` and to `b`. It is below `f` and `g` (trivial
decompositions) and above every common lower bound (use `map_sup` on the decomposition).
Distributivity follows from `sup_iInf_eq` termwise.
-/

open OMA.S_mo_251385 in
theorem OMA.solution : type_of% @OMA.S_mo_251385.main := by
  intro A B _ _
  have hsup : ∀ (f g : SupHom A B) (a b : A),
      meetValue f g (a ⊔ b) = meetValue f g a ⊔ meetValue f g b := by
    intro f g a b
    apply le_antisymm
    · unfold OMA.S_mo_251385.meetValue
      rw [iInf_sup_iInf]
      refine le_iInf fun pq => ?_
      obtain ⟨p, q⟩ := pq
      have hd : (p.val.1 ⊔ q.val.1) ⊔ (p.val.2 ⊔ q.val.2) = ((a ⊔ b : A) : WithBot A) := by
        rw [sup_sup_sup_comm, p.2, q.2, WithBot.coe_sup]
      refine iInf_le_of_le ⟨(p.val.1 ⊔ q.val.1, p.val.2 ⊔ q.val.2), hd⟩ ?_
      show extend f (p.val.1 ⊔ q.val.1) ⊔ extend g (p.val.2 ⊔ q.val.2) ≤ _
      exact le_of_eq (by rw [map_sup, map_sup]; exact sup_sup_sup_comm _ _ _ _)
    · have key : ∀ c : A, c ≤ a ⊔ b → meetValue f g c ≤ meetValue f g (a ⊔ b) := by
        intro c hc
        refine le_iInf fun p => ?_
        have hd : (p.val.1 ⊓ (c : WithBot A)) ⊔ (p.val.2 ⊓ (c : WithBot A)) = (c : WithBot A) := by
          rw [← inf_sup_right, p.2]
          exact inf_eq_right.mpr (WithBot.coe_le_coe.mpr hc)
        exact iInf_le_of_le ⟨(p.val.1 ⊓ (c : WithBot A), p.val.2 ⊓ (c : WithBot A)), hd⟩
          (sup_le_sup (OrderHomClass.mono (extend f) inf_le_left)
            (OrderHomClass.mono (extend g) inf_le_left))
      exact sup_le (key a le_sup_left) (key b le_sup_right)
  have hle : ∀ h f : SupHom A B, h ≤ f → ∀ x, extend h x ≤ extend f x := by
    intro h f hhf x
    induction x using WithBot.recBotCoe with
    | bot => exact le_rfl
    | coe a => exact (show ∀ a, h a ≤ f a from hhf) a
  refine ⟨fun f g => ⟨fun a => meetValue f g a, fun a b => hsup f g a b⟩,
    fun f g a => rfl, ?_, ?_⟩
  · intro f g
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show ∀ a, meetValue f g a ≤ f a
      intro a
      exact iInf_le_of_le ⟨((a : WithBot A), ⊥), sup_bot_eq (a : WithBot A)⟩
        (le_of_eq (sup_bot_eq (f a)))
    · show ∀ a, meetValue f g a ≤ g a
      intro a
      exact iInf_le_of_le ⟨(⊥, (a : WithBot A)), bot_sup_eq (a : WithBot A)⟩
        (le_of_eq (bot_sup_eq (g a)))
    · intro h hh
      obtain ⟨hf, hg⟩ := hh
      show ∀ a, h a ≤ meetValue f g a
      intro a
      refine le_iInf fun p => ?_
      calc h a = extend h (a : WithBot A) := rfl
        _ = extend h (p.val.1 ⊔ p.val.2) := by rw [p.2]
        _ = extend h p.val.1 ⊔ extend h p.val.2 := map_sup _ _ _
        _ ≤ extend f p.val.1 ⊔ extend g p.val.2 := sup_le_sup (hle h f hf _) (hle h g hg _)
  · intro f g h
    have hext : ∀ (f' : SupHom A B) x, extend (h ⊔ f') x = extend h x ⊔ extend f' x := by
      intro f' x
      induction x using WithBot.recBotCoe with
      | bot => exact (sup_bot_eq ⊥).symm
      | coe a => exact SupHom.sup_apply h f' a
    apply SupHom.ext
    intro a
    show h a ⊔ meetValue f g a = meetValue (h ⊔ f) (h ⊔ g) a
    unfold OMA.S_mo_251385.meetValue
    rw [sup_iInf_eq]
    refine iInf_congr fun p => ?_
    have hp : extend h p.val.1 ⊔ extend h p.val.2 = h a :=
      (map_sup (extend h) _ _).symm.trans (congrArg (extend h) p.2)
    rw [hext f, hext g, sup_sup_sup_comm, hp]
