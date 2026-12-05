import OMAStatements.S_mse_1418951
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1418951.main := by
  intro s hs
  let e : Quotient s → Set.range (fun a : ℤ => a ^ 2 % 7) :=
    Quotient.lift (fun a => (⟨a ^ 2 % 7, a, rfl⟩ : Set.range (fun a : ℤ => a ^ 2 % 7)))
      (fun a b h => Subtype.ext ((hs a b).1 h))
  have he : Function.Bijective e := by
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep y
      apply Quotient.sound
      exact (hs a b).2 (congrArg Subtype.val hxy)
    · rintro ⟨y, a, rfl⟩
      exact ⟨Quotient.mk s a, rfl⟩
  have hr : Set.range (fun a : ℤ => a ^ 2 % 7) = ((({0, 1, 2, 4} : Finset ℤ)) : Set ℤ) := by
    ext y
    simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl⟩
      have h : a ^ 2 % 7 = (a % 7) ^ 2 % 7 := by rw [sq, sq, Int.mul_emod]
      rw [h]
      have h0 : 0 ≤ a % 7 := Int.emod_nonneg a (by norm_num)
      have h7 : a % 7 < 7 := Int.emod_lt_of_pos a (by norm_num)
      generalize a % 7 = r at h0 h7 ⊢
      interval_cases r <;> norm_num
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩]
  rw [Nat.card_congr (Equiv.ofBijective e he), hr]
  first | (rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; rfl) | (rw [Nat.card_eq_fintype_card, Fintype.card_coe]; rfl) | simp
