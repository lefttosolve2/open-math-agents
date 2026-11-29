import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1
import Mathlib

/-!
Let `o` be the order of `2` modulo the odd prime `r ∣ 2 ^ a + 1`. Then `2 ^ a = -1 ≠ 1`, so
`o ∣ 2 a` but `o ∤ a`; comparing `2`-adic valuations gives `2 ^ (v₂ a + 1) ∣ o ∣ r - 1`.
If `r % 8 = 7`, then `2` is a square mod `r`, so `o ∣ (r - 1) / 2`, which is odd, while `o` is even.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H3 := by
  intro a r ha hr hr3 hdvd
  haveI := Fact.mk hr
  have hr2 : r ≠ 2 := by omega
  have hneg : (2 : ZMod r) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hone_ne : (-1 : ZMod r) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod r) = 0 := by
      have : (1 : ZMod r) + 1 = 0 := by
        calc (1 : ZMod r) + 1 = -1 + 1 := by rw [h]
          _ = 0 := by ring
      push_cast; rw [← this]; norm_num
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hneg
    have h1 : (1 : ZMod r) = 0 := neg_eq_zero.1 hneg.symm
    exact one_ne_zero h1
  have h2a : (2 : ZMod r) ^ (2 * a) = 1 := by
    rw [pow_mul', hneg]; ring
  have hoa : orderOf (2 : ZMod r) ∣ 2 * a := orderOf_dvd_of_pow_eq_one h2a
  have hnoa : ¬ orderOf (2 : ZMod r) ∣ a := by
    intro h
    apply hone_ne
    rw [← hneg]
    exact orderOf_dvd_iff_pow_eq_one.1 h
  have ho0 : orderOf (2 : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hoa
    omega
  have ha0 : a ≠ 0 := by omega
  have hpow : 2 ^ (a.factorization 2 + 1) ∣ orderOf (2 : ZMod r) := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization ho0]
    by_contra hlt
    push_neg at hlt
    apply hnoa
    rw [← Nat.factorization_le_iff_dvd ho0 ha0]
    have hle := (Nat.factorization_le_iff_dvd ho0 (by omega)).2 hoa
    intro p
    have hp := hle p
    rw [Nat.factorization_mul (by norm_num) ha0, Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two] at hp
    by_cases hp2 : p = 2
    · subst hp2; omega
    · rw [Finsupp.single_apply, if_neg (by omega)] at hp
      omega
  have hord : orderOf (2 : ZMod r) ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one h2ne
  refine ⟨hpow.trans hord, ?_⟩
  intro h7
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff hr2).2 (Or.inr h7)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h2ne (by rw [hx]; ring)
  have hhalf : (2 : ZMod r) ^ ((r - 1) / 2) = 1 := by
    rw [hx, ← pow_two, ← pow_mul]
    have : 2 * ((r - 1) / 2) = r - 1 := by omega
    rw [this]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hodvd : orderOf (2 : ZMod r) ∣ (r - 1) / 2 := orderOf_dvd_of_pow_eq_one hhalf
  have h2o : 2 ∣ orderOf (2 : ZMod r) :=
    (dvd_pow_self 2 (by omega : a.factorization 2 + 1 ≠ 0)).trans hpow
  have := h2o.trans hodvd
  omega
