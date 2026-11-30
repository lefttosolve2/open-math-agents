import OMAStatements.S_mo_287565
import Mathlib

open OMA.S_mo_287565 in
theorem OMA.solution : type_of% @OMA.S_mo_287565.main := by
  classical
  intro n hn G _ _ M x hM
  let P : G → Finset (Fin n × Fin n) := fun t => Finset.univ.filter (fun p => x p.2 = x p.1 + t)
  have hsym : ∀ t, t ≠ 0 → PartialSymmetry M (P t) := by
    intro t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, P] at hab hcd
      simp only at h
      subst h
      have : x b = x d := by rw [hab, hcd]
      rw [x.injective this]
    · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, P] at hab hcd
      simp only at h
      subst h
      have : x a = x c := by
        have := hab.symm.trans hcd
        exact add_right_cancel this
      rw [x.injective this]
    · rintro ⟨a, b⟩ hab h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hab
      simp only at h
      subst h
      exact ht (by simpa using hab)
    · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hab hcd
      apply hM
      rw [hab, hcd]; abel
  -- counting
  have hcount : ∑ t ∈ Finset.univ.erase (0 : G), (P t).card = n * (n - 1) := by
    have h1 : (Finset.univ : Finset (Fin n)).offDiag.card =
        ∑ t ∈ Finset.univ.erase (0 : G),
          ((Finset.univ : Finset (Fin n)).offDiag.filter (fun p => x p.2 - x p.1 = t)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro p hp
      have hp' : p.1 ≠ p.2 := by simpa using hp
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun h => hp' (x.injective (sub_eq_zero.mp h)).symm, Finset.mem_univ _⟩
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h1
    rw [show n * (n - 1) = n * n - n by rw [Nat.mul_sub, mul_one], h1]
    apply Finset.sum_congr rfl
    intro t ht
    have ht0 : t ≠ 0 := Finset.ne_of_mem_erase ht
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, P]
    constructor
    · intro h
      refine ⟨?_, by rw [h]; abel⟩
      rintro rfl
      exact ht0 (by simpa using h)
    · rintro ⟨_, h⟩; rw [← h]; abel
  have hG : 2 ≤ Fintype.card G := by
    have := Fintype.card_le_of_injective x x.injective
    simp at this; omega
  have hne : (Finset.univ.erase (0 : G)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  have hsum : ∑ _t ∈ Finset.univ.erase (0 : G), n * (n - 1) ≤
      ∑ t ∈ Finset.univ.erase (0 : G), (Fintype.card G - 1) * (P t).card := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Finset.mul_sum, hcount, smul_eq_mul]
  obtain ⟨t, ht, hle⟩ := Finset.exists_le_of_sum_le hne hsum
  refine ⟨t, P t, Finset.ne_of_mem_erase ht, ?_, hsym t (Finset.ne_of_mem_erase ht), hle⟩
  intro p hp
  simpa [P] using hp
