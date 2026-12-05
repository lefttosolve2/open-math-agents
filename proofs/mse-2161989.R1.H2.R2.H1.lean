import OMAReductions.R_mse_2161989_R1_H2_R2
import Mathlib

/-! Counting primes with small Pell denominator: from `a² = p b² + 1`, `p` divides `a - 1` or
`a + 1`, so `b² = k (k p ± 2)`; the triple `(b, k, sign)` with `k ∣ b²` recovers `p`. -/

namespace OMASol2161989

/-- Recover the prime from `(b, k, sign)`. -/
def g (x : (Σ _ : ℕ, ℕ) × Bool) : ℕ :=
  if x.2 then (x.1.1 ^ 2 / x.1.2 - 2) / x.1.2 else (x.1.1 ^ 2 / x.1.2 + 2) / x.1.2

end OMASol2161989

open OMASol2161989 OMA.S_mse_2161989 in
theorem OMA.solution : OMA.R_mse_2161989_R1_H2_R2.H1 := by
  intro s B
  set T : Finset ((Σ _ : ℕ, ℕ) × Bool) :=
    ((Finset.Icc 1 B).sigma (fun b => (b ^ 2).divisors)) ×ˢ (Finset.univ : Finset Bool) with hT
  have hcard : T.card = 2 * ∑ b ∈ Finset.Icc 1 B, (b ^ 2).divisors.card := by
    rw [hT, Finset.card_product, Finset.card_sigma, Finset.card_univ, Fintype.card_bool, mul_comm]
  rw [← hcard]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := g))
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨-, hpp, hfB⟩ := hp
  obtain ⟨hb, a, ha⟩ := OMA.R_mse_2161989_R1_H2_R2.f_prime_spec hpp
  set b := f p with hbdef
  have hp2 : 2 ≤ p := hpp.two_le
  have hb2 : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ hb
  have hpb : 2 ≤ p * b ^ 2 := by nlinarith
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at ha
    · exact h
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have hc : c * (c + 2) = p * b ^ 2 := by
    have : c * (c + 2) + 1 = p * b ^ 2 + 1 := by rw [ha]; ring
    omega
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hc; omega
    · exact h
  have hdvd : p ∣ c * (c + 2) := hc ▸ dvd_mul_right _ _
  rw [Finset.mem_image]
  rcases hpp.dvd_mul.mp hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- c = p * k, b² = k * (p * k + 2)
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hk; omega
      · exact h
    have hbk : b ^ 2 = k * (p * k + 2) := by
      have : p * (k * (p * k + 2)) = p * b ^ 2 := by rw [← hc, hk]; ring
      exact (Nat.eq_of_mul_eq_mul_left hpp.pos this).symm
    refine ⟨(⟨b, k⟩, true), ?_, ?_⟩
    · simp only [hT, Finset.mem_product, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors,
        Finset.mem_univ, and_true]
      exact ⟨⟨hb, hfB⟩, ⟨_, hbk⟩, by omega⟩
    · simp only [g, if_true]
      rw [hbk, Nat.mul_div_cancel_left _ hk1, Nat.add_sub_cancel, Nat.mul_div_cancel _ hk1]
  · -- c + 2 = p * k, b² = k * (p * k - 2)
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hk
      · exact h
    have hce : c = p * k - 2 := by omega
    have hbk : b ^ 2 = k * (p * k - 2) := by
      have : p * (k * (p * k - 2)) = p * b ^ 2 := by rw [← hc, hk, ← hce]; ring
      exact (Nat.eq_of_mul_eq_mul_left hpp.pos this).symm
    refine ⟨(⟨b, k⟩, false), ?_, ?_⟩
    · simp only [hT, Finset.mem_product, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors,
        Finset.mem_univ, and_true]
      exact ⟨⟨hb, hfB⟩, ⟨_, hbk⟩, by omega⟩
    · simp only [g, Bool.false_eq_true, if_false]
      rw [hbk, Nat.mul_div_cancel_left _ hk1, Nat.sub_add_cancel (by omega),
        Nat.mul_div_cancel _ hk1]
