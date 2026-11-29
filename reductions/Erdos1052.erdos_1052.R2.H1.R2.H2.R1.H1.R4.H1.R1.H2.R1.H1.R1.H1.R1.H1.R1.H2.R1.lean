import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-! Split the exponents according to whether a proper divisor already gives minus one. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
open scoped Classical

def H1 : Prop :=
  ∃ K B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
      ∀ j : ℕ, ((n.primeFactors.filter (fun q =>
        let e := n.factorization q
        q ≠ p ∧ K < e ∧ Nat.log2 e = j ∧ (p ∣ 1 + q ^ e ∧ ∀ d, d ∣ e → d < e → ¬ p ∣ 1 + q ^ d))).image
          (fun q => n.factorization q)).card ≤ B

def H2 : Prop :=
  ∃ K B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
      ∀ j : ℕ, ((n.primeFactors.filter (fun q =>
        let e := n.factorization q
        q ≠ p ∧ K < e ∧ Nat.log2 e = j ∧ (∃ d, d ∣ e ∧ d < e ∧ p ∣ 1 + q ^ d ∧ Odd (e / d)))).image
          (fun q => n.factorization q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  rintro ⟨K, A, ha⟩ ⟨L, C, hc⟩
  refine ⟨max K L, A + C, ?_⟩
  intro n hn hfour p hp hodd hmod hlarge j
  specialize ha n hn hfour p hp hodd hmod (by omega) j
  specialize hc n hn hfour p hp hodd hmod (by omega) j
  apply le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hc))
  intro e he
  obtain ⟨him, hj⟩ := Finset.mem_filter.mp he
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp him
  obtain ⟨hq, ⟨hne, hdvd⟩, hcut⟩ := Finset.mem_filter.mp hq
  by_cases h : ∃ d, d ∣ n.factorization q ∧ d < n.factorization q ∧ p ∣ 1 + q ^ d
  · obtain ⟨d, hde, hlt, hd⟩ := h
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨q, Finset.mem_filter.mpr ⟨hq, hne, by omega, hj, d, hde, hlt, hd, ?_⟩, rfl⟩
    by_contra hno
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hno
    have heq := Nat.mul_div_cancel' hde
    have hm : (q : ZMod p) ^ d = -1 := by
      have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
      push_cast at hz
      linear_combination hz
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    push_cast at hz
    rw [← heq, pow_mul, hk, pow_add, hm] at hz
    have hs : ((-1 : ZMod p) ^ k) * (-1) ^ k = 1 := by
      rw [← mul_pow]
      simp
    rw [hs] at hz
    have ht : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by
      change (2 : ZMod p) = 0
      rw [← one_add_one_eq_two]
      exact hz)
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht)
  · apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨q, Finset.mem_filter.mpr ⟨hq, hne, by omega, hj, hdvd, ?_⟩, rfl⟩
    exact fun d hde hlt hd => h ⟨d, hde, hlt, hd⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
