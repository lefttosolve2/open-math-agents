import OMAStatements.S_mo_33767
import Mathlib

private lemma pow_mem_of_index {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (m : ℕ) (hm : Nat.card G = m * Nat.card N) (g : G) : g ^ m ∈ N := by
  have hq : Nat.card (G ⧸ N) = m := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    have hpos : 0 < Nat.card N := Nat.card_pos
    rw [hm] at h
    exact (Nat.eq_of_mul_eq_mul_right hpos h).symm
  have : ((g : G ⧸ N)) ^ m = 1 := by
    rw [← hq]; exact pow_card_eq_one'
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at this
  exact this

private lemma card_perm4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_33767.main := by
  refine ⟨fun G _ _ k hG => ?_, ?_⟩
  · obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 3 (n := k)
      (by rw [hG]; exact dvd_mul_right _ _)
    refine ⟨H, ?_, hH⟩
    apply Subgroup.normal_of_index_eq_two
    have h := H.index_mul_card
    rw [hG, hH] at h
    have hpos : 0 < 3 ^ k := by positivity
    exact Nat.eq_of_mul_eq_mul_right hpos (by rw [h, mul_comm])
  · rintro ⟨N, hN, h8 | h3⟩
    · have hall : ∀ g : Equiv.Perm (Fin 4), g ^ 3 ∈ N :=
        pow_mem_of_index N 3 (by rw [card_perm4, h8])
      have htop : (⊤ : Subgroup (Equiv.Perm (Fin 4))) ≤ N := by
        rw [← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
        intro σ hσ
        have h2 : σ ^ 2 = 1 := by
          obtain ⟨x, y, hxy, rfl⟩ := hσ
          rw [sq, Equiv.swap_mul_self]
        have := hall σ
        rwa [pow_succ, h2, one_mul] at this
      have := Subgroup.card_le_of_le htop
      rw [Subgroup.card_top, card_perm4, h8] at this
      omega
    · have hall : ∀ g : Equiv.Perm (Fin 4), g ^ 8 ∈ N :=
        pow_mem_of_index N 8 (by rw [card_perm4, h3])
      have hA : alternatingGroup (Fin 4) ≤ N := by
        rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
        intro σ hσ
        have h3' : σ ^ 3 = 1 := by
          have := hσ.orderOf
          rw [← this]; exact pow_orderOf_eq_one σ
        have hsq : σ ^ 2 ∈ N := by
          have := hall σ
          rwa [show (8 : ℕ) = 3 * 2 + 2 by rfl, pow_add, pow_mul, h3', one_pow, one_mul] at this
        have : (σ ^ 2) ^ 2 ∈ N := N.pow_mem hsq 2
        rwa [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, h3', one_mul, pow_one] at this
      have := Subgroup.card_le_of_le hA
      have hc : Nat.card (alternatingGroup (Fin 4)) = 12 := by
        rw [Nat.card_eq_fintype_card]
        have := two_mul_card_alternatingGroup (α := Fin 4)
        rw [Fintype.card_perm, Fintype.card_fin] at this
        have : (4 : ℕ).factorial = 24 := rfl
        omega
      rw [hc, h3] at this
      omega
