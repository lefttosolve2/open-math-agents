import OMAStatements.S_mo_229548
import Mathlib

namespace OMA.B229548

theorem card_left (n : ℕ) :
    (Finset.univ.filter (fun x : Fin n ⊕ Fin n => x.isLeft)).card ≤ n := by
  calc _ ≤ ((Finset.univ : Finset (Fin n)).map Function.Embedding.inl).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        cases x with
        | inl a => simp
        | inr a => simp at hx
    _ = n := by simp

theorem card_right (n : ℕ) :
    (Finset.univ.filter (fun x : Fin n ⊕ Fin n => ¬ x.isLeft)).card ≤ n := by
  calc _ ≤ ((Finset.univ : Finset (Fin n)).map Function.Embedding.inr).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        cases x with
        | inl a => simp at hx
        | inr a => simp
    _ = n := by simp

end OMA.B229548

theorem OMA.solution : type_of% @OMA.S_mo_229548.main := by
  intro n c hc hc2
  classical
  refine ⟨(Finset.univ.filter (fun x : Fin n ⊕ Fin n => x.isLeft)).powerset ∪
    (Finset.univ.filter (fun x : Fin n ⊕ Fin n => ¬ x.isLeft)).powerset, ?_, ?_⟩
  · intro A hA
    have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun x : Fin n ⊕ Fin n => x.isLeft)
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    by_cases hle : (A.filter (fun x : Fin n ⊕ Fin n => ¬ x.isLeft)).card ≤
        (A.filter (fun x : Fin n ⊕ Fin n => x.isLeft)).card
    · refine ⟨A.filter (fun x : Fin n ⊕ Fin n => x.isLeft), ?_, Finset.filter_subset _ _, ?_⟩
      · apply Finset.mem_union_left
        rw [Finset.mem_powerset]
        exact Finset.filter_subset_filter _ (Finset.subset_univ _)
      · have h1 : (A.card : ℝ) ≤ 2 * ((A.filter (fun x : Fin n ⊕ Fin n => x.isLeft)).card : ℝ) := by
          have : A.card ≤ 2 * (A.filter (fun x : Fin n ⊕ Fin n => x.isLeft)).card := by omega
          exact_mod_cast this
        nlinarith
    · refine ⟨A.filter (fun x : Fin n ⊕ Fin n => ¬ x.isLeft), ?_, Finset.filter_subset _ _, ?_⟩
      · apply Finset.mem_union_right
        rw [Finset.mem_powerset]
        exact Finset.filter_subset_filter _ (Finset.subset_univ _)
      · have h1 : (A.card : ℝ) ≤ 2 * ((A.filter (fun x : Fin n ⊕ Fin n => ¬ x.isLeft)).card : ℝ) := by
          have : A.card ≤ 2 * (A.filter (fun x : Fin n ⊕ Fin n => ¬ x.isLeft)).card := by omega
          exact_mod_cast this
        nlinarith
  · calc _ ≤ _ := Finset.card_union_le _ _
      _ = 2 ^ (Finset.univ.filter (fun x : Fin n ⊕ Fin n => x.isLeft)).card +
          2 ^ (Finset.univ.filter (fun x : Fin n ⊕ Fin n => ¬ x.isLeft)).card := by
          rw [Finset.card_powerset, Finset.card_powerset]
      _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) (OMA.B229548.card_left n))
          (Nat.pow_le_pow_right (by norm_num) (OMA.B229548.card_right n))
      _ = 2 ^ (n + 1) := by ring
