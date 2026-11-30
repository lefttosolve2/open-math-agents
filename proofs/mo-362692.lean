import OMAStatements.S_mo_362692
import Mathlib

namespace OMA.B362692

theorem card_ineq {E : Type*} [DecidableEq E] (a b A B : Finset E) :
    ((a ∩ b) \ (A ∩ B)).card + ((a ∪ b) \ (A ∪ B)).card ≤ (a \ A).card + (b \ B).card := by
  have hU : ((a ∩ b) \ (A ∩ B)) ∪ ((a ∪ b) \ (A ∪ B)) ⊆ (a \ A) ∪ (b \ B) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
    tauto
  have hI : ((a ∩ b) \ (A ∩ B)) ∩ ((a ∪ b) \ (A ∪ B)) ⊆ (a \ A) ∩ (b \ B) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
    tauto
  have h1 := Finset.card_union_add_card_inter ((a ∩ b) \ (A ∩ B)) ((a ∪ b) \ (A ∪ B))
  have h2 := Finset.card_union_add_card_inter (a \ A) (b \ B)
  have h3 := Finset.card_le_card hU
  have h4 := Finset.card_le_card hI
  omega

end OMA.B362692

theorem OMA.solution : type_of% @OMA.S_mo_362692.main := by
  intro E _ _ M g h0 huniv hlat hsub hmono hcov
  classical
  have chain : ∀ n, ∀ A ∈ M, ∀ B ∈ M, A ⊆ B → (B \ A).card = n → g B ≤ g A + n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hA B hB hAB hn
      by_cases hEq : A = B
      · subst hEq
        omega
      have hss : A ⊂ B := Finset.ssubset_iff_subset_ne.2 ⟨hAB, hEq⟩
      have eAB := Finset.card_sdiff_add_card_eq_card hAB
      have hlt := Finset.card_lt_card hss
      by_cases hc : ∃ c ∈ M, A ⊂ c ∧ c ⊂ B
      · obtain ⟨c, hc, hAc, hcB⟩ := hc
        have e1 := Finset.card_sdiff_add_card_eq_card hAc.subset
        have e2 := Finset.card_sdiff_add_card_eq_card hcB.subset
        have l1 := Finset.card_lt_card hAc
        have l2 := Finset.card_lt_card hcB
        have i1 := ih (B \ c).card (by omega) c hc B hB hcB.subset rfl
        have i2 := ih (c \ A).card (by omega) A hA c hc hAc.subset rfl
        omega
      · rcases hcov A hA B hB hss hc with h | h <;> omega
  let f : Finset E → ℕ := fun S => sInf {n | ∃ A ∈ M, n = g A + (S \ A).card}
  have hne : ∀ S, ({n | ∃ A ∈ M, n = g A + (S \ A).card} : Set ℕ).Nonempty :=
    fun S => ⟨_, ∅, h0, rfl⟩
  have hle : ∀ S, ∀ A ∈ M, f S ≤ g A + (S \ A).card := fun S A hA => Nat.sInf_le ⟨A, hA, rfl⟩
  have hatt : ∀ S, ∃ A ∈ M, f S = g A + (S \ A).card := fun S => Nat.sInf_mem (hne S)
  have hlow : ∀ a ∈ M, ∀ A ∈ M, g a ≤ g A + (a \ A).card := by
    intro a ha A hA
    have hU := (hlat a ha A hA).2
    have h1 := hmono a ha (a ∪ A) hU Finset.subset_union_left
    have h2 := chain _ A hA (a ∪ A) hU Finset.subset_union_right rfl
    rw [Finset.union_sdiff_right] at h2
    omega
  have hmon : ∀ a b : Finset E, a ⊆ b → f a ≤ f b := by
    intro a b hab
    obtain ⟨B, hB, hfb⟩ := hatt b
    have h1 := hle a B hB
    have h2 : (a \ B).card ≤ (b \ B).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff hab (le_refl B))
    omega
  refine ⟨f, fun a ha => ?_, fun a b => ?_, hmon, fun a b hab hnc => ?_⟩
  · apply le_antisymm
    · have := hle a a ha
      simpa using this
    · obtain ⟨A, hA, hfa⟩ := hatt a
      rw [hfa]
      exact hlow a ha A hA
  · obtain ⟨A, hA, hfa⟩ := hatt a
    obtain ⟨B, hB, hfb⟩ := hatt b
    have h1 := hle (a ∩ b) (A ∩ B) (hlat A hA B hB).1
    have h2 := hle (a ∪ b) (A ∪ B) (hlat A hA B hB).2
    have h3 := hsub A hA B hB
    have h4 := OMA.B362692.card_ineq a b A B
    omega
  · have hm := hmon a b hab.subset
    have eab := Finset.card_sdiff_add_card_eq_card hab.subset
    have hcard : (b \ a).card ≤ 1 := by
      by_contra hgt
      push_neg at hgt
      obtain ⟨e, he⟩ : (b \ a).Nonempty := Finset.card_pos.1 (by omega)
      rw [Finset.mem_sdiff] at he
      apply hnc
      refine ⟨insert e a, Finset.ssubset_insert he.2, ?_⟩
      have hci := Finset.card_insert_of_notMem he.2
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.insert_subset he.1 hab.subset, ?_⟩
      intro hEq
      rw [hEq] at hci
      omega
    obtain ⟨A, hA, hfa⟩ := hatt a
    have h1 := hle b A hA
    have h2 : (b \ A).card ≤ (a \ A).card + (b \ a).card := by
      calc (b \ A).card ≤ ((a \ A) ∪ (b \ a)).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢
            tauto
        _ ≤ _ := Finset.card_union_le _ _
    omega
