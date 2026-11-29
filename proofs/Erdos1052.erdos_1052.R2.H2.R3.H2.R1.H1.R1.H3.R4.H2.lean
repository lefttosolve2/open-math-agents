import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4
import Mathlib

private lemma not_dvd_two_pow_add_one_of_eight_dvd {p a : ℕ} (hp : p.Prime)
    (h8 : 8 ∣ 1 + p) : ¬ p ∣ 2 ^ a + 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hpmod8 : p % 8 = 7 := by obtain ⟨k, hk⟩ := h8; omega
  have hpmod4 : p % 4 = 3 := by omega
  have hsq2 : ∃ x : ZMod p, x ^ 2 = 2 := by
    obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff (p := p) hp2).mpr (Or.inr hpmod8)
    exact ⟨x, by rw [sq, ← hx]⟩
  have hnsq_neg1 : ¬ ∃ y : ZMod p, y ^ 2 = -1 := by
    rintro ⟨y, hy⟩
    have his : IsSquare (-1 : ZMod p) := ⟨y, by rw [← hy, sq]⟩
    exact ((ZMod.exists_sq_eq_neg_one_iff (p := p)).mp his) hpmod4
  intro hdvd
  have hpow_neg : (2 : ZMod p) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨x, hx⟩ := hsq2
  apply hnsq_neg1
  refine ⟨x ^ a, ?_⟩
  rw [← pow_mul, mul_comm a 2, pow_mul, hx, hpow_neg]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4.H2 := by
  intro q a hq h32
  have h8 : 8 ∣ 1 + q := dvd_trans (by decide : 8 ∣ 32) h32
  have hmod32 : q % 32 = 31 := by obtain ⟨k, hk⟩ := h32; omega
  have hv5 : 5 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h32
  exact ⟨hmod32, hv5, not_dvd_two_pow_add_one_of_eight_dvd hq h8⟩
