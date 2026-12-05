import OMAStatements.S_mo_377875
import Mathlib

/-- The trivial action of a monoid on a type. -/
def OMA.trivAct377875 (G X : Type*) [Monoid G] : MulAction G X where
  smul := fun _ x => x
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl

/-- For the trivial action the orbit quotient has the cardinality of the type. -/
lemma OMA.card_triv377875 (G X : Type*) [Group G] :
    Nat.card (@MulAction.orbitRel.Quotient G X _ (OMA.trivAct377875 G X)) = Nat.card X := by
  letI : MulAction G X := OMA.trivAct377875 G X
  apply Nat.card_congr
  symm
  refine Equiv.ofBijective
    (fun x => (Quotient.mk'' x : MulAction.orbitRel.Quotient G X)) ⟨?_, ?_⟩
  · intro a b h
    have h' := Quotient.exact' h
    rw [MulAction.orbitRel_apply] at h'
    obtain ⟨g, hg⟩ := h'
    exact hg.symm
  · exact Quotient.mk''_surjective

/-- For the left regular action the orbit quotient has exactly one element. -/
lemma OMA.card_reg377875 (G : Type*) [Group G] :
    Nat.card (@MulAction.orbitRel.Quotient G G _ (Monoid.toMulAction G)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨Quotient.mk'' 1⟩⟩
  intro a b
  induction a using Quotient.inductionOn' with
  | _ a =>
    induction b using Quotient.inductionOn' with
    | _ b =>
      apply Quotient.sound'
      rw [MulAction.orbitRel_apply]
      exact ⟨a * b⁻¹, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_377875.main := by
  intro A cls hsep ⟨Q, hQ⟩
  have h1 := @hQ (ULift (Multiplicative (ZMod 2))) _
    (Monoid.toMulAction (ULift (Multiplicative (ZMod 2))))
  have h2 := @hQ (ULift (Multiplicative (ZMod 2))) _
    (OMA.trivAct377875 (ULift (Multiplicative (ZMod 2))) (ULift (Multiplicative (ZMod 2))))
  have hc1 := OMA.card_reg377875 (ULift (Multiplicative (ZMod 2)))
  have hc2 := OMA.card_triv377875 (ULift (Multiplicative (ZMod 2)))
    (ULift (Multiplicative (ZMod 2)))
  have hG : Nat.card (ULift (Multiplicative (ZMod 2))) = 2 := by
    rw [Nat.card_congr Equiv.ulift, Nat.card_congr Multiplicative.toAdd]
    simp
  refine hsep _ _ ?_ (h1.symm.trans h2)
  rw [hc1, hc2, hG]
  norm_num
