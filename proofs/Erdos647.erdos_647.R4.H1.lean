import OMAReductions.R_Erdos647_erdos_647_R4
import Mathlib

/-!
# Proof of Erdos647.erdos_647.R4.H1

Proves `(σ 0 m) ^ 6 ≤ 139 ^ 6 * m` for all `m : ℕ` via the multiplicative local bound
`(a + 1) ^ 6 * p ^ e(p) ≤ (e(p) + 1) ^ 6 * p ^ a` at every prime `p` (with `e(p) = 0` for
`p ≥ 64`), combined with the exact finite product inequality over the 18 primes below `64`.
-/

namespace OMA.P_Erdos647_erdos_647_R4_H1

open ArithmeticFunction.sigma

private def optExp (p : ℕ) : ℕ :=
  if p = 2 then 8
  else if p = 3 then 4
  else if p = 5 then 3
  else if p = 7 ∨ p = 11 then 2
  else if p < 64 then 1
  else 0

private lemma step_ge {p a : ℕ} (hp : 64 ≤ p) : (a + 1) ^ 6 ≤ p ^ a := by
  induction a with
  | zero => simp
  | succ k ih =>
    have h2 : (k + 2) ^ 6 ≤ 64 * (k + 1) ^ 6 := by
      have : k + 2 ≤ 2 * (k + 1) := by omega
      calc (k + 2) ^ 6 ≤ (2 * (k + 1)) ^ 6 := Nat.pow_le_pow_left this 6
        _ = 64 * (k + 1) ^ 6 := by ring
    calc (k + 2) ^ 6 ≤ 64 * (k + 1) ^ 6 := h2
      _ ≤ p * p ^ k := Nat.mul_le_mul hp ih
      _ = p ^ (k + 1) := by rw [pow_succ']

private lemma tail_bound {p e a : ℕ} (ha : e ≤ a)
    (hstep : ∀ k ≥ e, (k + 2) ^ 6 ≤ p * (k + 1) ^ 6) :
    (a + 1) ^ 6 * p ^ e ≤ (e + 1) ^ 6 * p ^ a := by
  induction a, ha using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    calc (k + 2) ^ 6 * p ^ e
        ≤ (p * (k + 1) ^ 6) * p ^ e := Nat.mul_le_mul_right _ (hstep k hk)
      _ = p * ((k + 1) ^ 6 * p ^ e) := by ring
      _ ≤ p * ((e + 1) ^ 6 * p ^ k) := Nat.mul_le_mul_left p ih
      _ = (e + 1) ^ 6 * p ^ (k + 1) := by rw [pow_succ']; ring

private lemma local_bound {p a : ℕ} (hp : p.Prime) :
    (a + 1) ^ 6 * p ^ optExp p ≤ (optExp p + 1) ^ 6 * p ^ a := by
  by_cases h64 : 64 ≤ p
  · have he : optExp p = 0 := by unfold optExp; split_ifs <;> omega
    rw [he]; simpa using step_ge h64
  · have hlt : p < 64 := by omega
    by_cases ha : optExp p ≤ a
    · apply tail_bound ha
      intro k hk
      by_cases h2 : p = 2
      · subst h2; simp only [optExp, ↓reduceIte] at hk
        have hlin : 9 * (k + 2) ≤ 10 * (k + 1) := by omega
        have hpow : (9 * (k + 2)) ^ 6 ≤ (10 * (k + 1)) ^ 6 := Nat.pow_le_pow_left hlin 6
        have hnum : 10 ^ 6 ≤ 2 * 9 ^ 6 := by decide
        have : 9 ^ 6 * (k + 2) ^ 6 ≤ 9 ^ 6 * (2 * (k + 1) ^ 6) := by
          calc 9 ^ 6 * (k + 2) ^ 6 = (9 * (k + 2)) ^ 6 := by ring
            _ ≤ (10 * (k + 1)) ^ 6 := hpow
            _ = 10 ^ 6 * (k + 1) ^ 6 := by ring
            _ ≤ (2 * 9 ^ 6) * (k + 1) ^ 6 := Nat.mul_le_mul_right _ hnum
            _ = 9 ^ 6 * (2 * (k + 1) ^ 6) := by ring
        exact Nat.le_of_mul_le_mul_left this (by decide)
      · by_cases h3 : p = 3
        · subst h3; simp only [optExp, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hk
          have hlin : 5 * (k + 2) ≤ 6 * (k + 1) := by omega
          have hpow : (5 * (k + 2)) ^ 6 ≤ (6 * (k + 1)) ^ 6 := Nat.pow_le_pow_left hlin 6
          have hnum : 6 ^ 6 ≤ 3 * 5 ^ 6 := by decide
          have : 5 ^ 6 * (k + 2) ^ 6 ≤ 5 ^ 6 * (3 * (k + 1) ^ 6) := by
            calc 5 ^ 6 * (k + 2) ^ 6 = (5 * (k + 2)) ^ 6 := by ring
              _ ≤ (6 * (k + 1)) ^ 6 := hpow
              _ = 6 ^ 6 * (k + 1) ^ 6 := by ring
              _ ≤ (3 * 5 ^ 6) * (k + 1) ^ 6 := Nat.mul_le_mul_right _ hnum
              _ = 5 ^ 6 * (3 * (k + 1) ^ 6) := by ring
          exact Nat.le_of_mul_le_mul_left this (by decide)
        · by_cases h5 : p = 5
          · subst h5; simp only [optExp, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, ↓reduceIte] at hk
            have hlin : 4 * (k + 2) ≤ 5 * (k + 1) := by omega
            have hpow : (4 * (k + 2)) ^ 6 ≤ (5 * (k + 1)) ^ 6 := Nat.pow_le_pow_left hlin 6
            have hnum : 5 ^ 6 ≤ 5 * 4 ^ 6 := by decide
            have : 4 ^ 6 * (k + 2) ^ 6 ≤ 4 ^ 6 * (5 * (k + 1) ^ 6) := by
              calc 4 ^ 6 * (k + 2) ^ 6 = (4 * (k + 2)) ^ 6 := by ring
                _ ≤ (5 * (k + 1)) ^ 6 := hpow
                _ = 5 ^ 6 * (k + 1) ^ 6 := by ring
                _ ≤ (5 * 4 ^ 6) * (k + 1) ^ 6 := Nat.mul_le_mul_right _ hnum
                _ = 4 ^ 6 * (5 * (k + 1) ^ 6) := by ring
            exact Nat.le_of_mul_le_mul_left this (by decide)
          · by_cases h711 : p = 7 ∨ p = 11
            · have hp7 : 7 ≤ p := by omega
              have hk2 : 2 ≤ k := by
                rcases h711 with rfl | rfl <;> simp [optExp] at hk <;> omega
              have hlin : 3 * (k + 2) ≤ 4 * (k + 1) := by omega
              have hpow : (3 * (k + 2)) ^ 6 ≤ (4 * (k + 1)) ^ 6 := Nat.pow_le_pow_left hlin 6
              have hnum : 4 ^ 6 ≤ p * 3 ^ 6 := by
                have : 4 ^ 6 ≤ 7 * 3 ^ 6 := by decide
                exact this.trans (Nat.mul_le_mul_right _ hp7)
              have : 3 ^ 6 * (k + 2) ^ 6 ≤ 3 ^ 6 * (p * (k + 1) ^ 6) := by
                calc 3 ^ 6 * (k + 2) ^ 6 = (3 * (k + 2)) ^ 6 := by ring
                  _ ≤ (4 * (k + 1)) ^ 6 := hpow
                  _ = 4 ^ 6 * (k + 1) ^ 6 := by ring
                  _ ≤ (p * 3 ^ 6) * (k + 1) ^ 6 := Nat.mul_le_mul_right _ hnum
                  _ = 3 ^ 6 * (p * (k + 1) ^ 6) := by ring
              exact Nat.le_of_mul_le_mul_left this (by decide)
            · have hp13 : 13 ≤ p := by
                have hsmall : ∀ q < 13, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by decide
                by_contra h13
                have := hsmall p (by omega) hp
                tauto
              have hk1 : 1 ≤ k := by
                simp only [optExp, h2, h3, h5, h711, hlt, ↓reduceIte] at hk; exact hk
              have hlin : 2 * (k + 2) ≤ 3 * (k + 1) := by omega
              have hpow : (2 * (k + 2)) ^ 6 ≤ (3 * (k + 1)) ^ 6 := Nat.pow_le_pow_left hlin 6
              have hnum : 3 ^ 6 ≤ p * 2 ^ 6 := by
                have : 3 ^ 6 ≤ 13 * 2 ^ 6 := by decide
                exact this.trans (Nat.mul_le_mul_right _ hp13)
              have : 2 ^ 6 * (k + 2) ^ 6 ≤ 2 ^ 6 * (p * (k + 1) ^ 6) := by
                calc 2 ^ 6 * (k + 2) ^ 6 = (2 * (k + 2)) ^ 6 := by ring
                  _ ≤ (3 * (k + 1)) ^ 6 := hpow
                  _ = 3 ^ 6 * (k + 1) ^ 6 := by ring
                  _ ≤ (p * 2 ^ 6) * (k + 1) ^ 6 := Nat.mul_le_mul_right _ hnum
                  _ = 2 ^ 6 * (p * (k + 1) ^ 6) := by ring
              exact Nat.le_of_mul_le_mul_left this (by decide)
    · have ha_lt : a < optExp p := by omega
      have hcheck : ∀ q < 64, q.Prime → ∀ b < optExp q,
          (b + 1) ^ 6 * q ^ optExp q ≤ (optExp q + 1) ^ 6 * q ^ b := by decide
      exact hcheck p hlt hp a ha_lt

private lemma finite_prod_bound :
    ∏ p ∈ (Finset.range 64).filter Nat.Prime, (optExp p + 1) ^ 6 ≤
      139 ^ 6 * ∏ p ∈ (Finset.range 64).filter Nat.Prime, p ^ optExp p := by
  decide

end OMA.P_Erdos647_erdos_647_R4_H1

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R4.H1 := by
  intro m
  by_cases hm : m = 0
  · subst hm; simp
  let S : Finset ℕ := (Finset.range 64).filter Nat.Prime
  let U : Finset ℕ := m.primeFactors ∪ S
  have hU_prime : ∀ p ∈ U, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact (Finset.mem_filter.mp h).2
  have hσ : ArithmeticFunction.sigma 0 m = ∏ p ∈ U, (m.factorization p + 1) := by
    rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hm]
    apply Finset.prod_subset Finset.subset_union_left
    intro p hpU hnot
    have h0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨hU_prime p hpU, hd, hm⟩))
    simp [h0]
  have hm_eq : m = ∏ p ∈ U, p ^ (m.factorization p) := by
    have hfac := Nat.prod_factorization_pow_eq_self hm
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    calc m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := hfac.symm
      _ = ∏ p ∈ U, p ^ (m.factorization p) := by
          apply Finset.prod_subset Finset.subset_union_left
          intro p hpU hnot
          have h0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd =>
            hnot (Nat.mem_primeFactors.mpr ⟨hU_prime p hpU, hd, hm⟩))
          simp [h0]
  have hprod_le :
      (∏ p ∈ U, (m.factorization p + 1) ^ 6) * (∏ p ∈ U, p ^ OMA.P_Erdos647_erdos_647_R4_H1.optExp p) ≤
      (∏ p ∈ U, (OMA.P_Erdos647_erdos_647_R4_H1.optExp p + 1) ^ 6) * (∏ p ∈ U, p ^ (m.factorization p)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun p hp => OMA.P_Erdos647_erdos_647_R4_H1.local_bound (hU_prime p hp)
  have hnum_eq : ∏ p ∈ U, (OMA.P_Erdos647_erdos_647_R4_H1.optExp p + 1) ^ 6 =
      ∏ p ∈ S, (OMA.P_Erdos647_erdos_647_R4_H1.optExp p + 1) ^ 6 := by
    symm
    apply Finset.prod_subset Finset.subset_union_right
    intro p hpU hnotS
    have hge : 64 ≤ p := by
      by_contra hlt
      exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hU_prime p hpU⟩)
    have : OMA.P_Erdos647_erdos_647_R4_H1.optExp p = 0 := by
      unfold OMA.P_Erdos647_erdos_647_R4_H1.optExp; split_ifs <;> omega
    simp [this]
  have hden_eq : ∏ p ∈ U, p ^ OMA.P_Erdos647_erdos_647_R4_H1.optExp p =
      ∏ p ∈ S, p ^ OMA.P_Erdos647_erdos_647_R4_H1.optExp p := by
    symm
    apply Finset.prod_subset Finset.subset_union_right
    intro p hpU hnotS
    have hge : 64 ≤ p := by
      by_contra hlt
      exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hU_prime p hpU⟩)
    have : OMA.P_Erdos647_erdos_647_R4_H1.optExp p = 0 := by
      unfold OMA.P_Erdos647_erdos_647_R4_H1.optExp; split_ifs <;> omega
    simp [this]
  have hden_pos : 0 < ∏ p ∈ S, p ^ OMA.P_Erdos647_erdos_647_R4_H1.optExp p :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  have hmain : (ArithmeticFunction.sigma 0 m) ^ 6 * (∏ p ∈ S, p ^ OMA.P_Erdos647_erdos_647_R4_H1.optExp p) ≤
      (139 ^ 6 * m) * (∏ p ∈ S, p ^ OMA.P_Erdos647_erdos_647_R4_H1.optExp p) := by
    calc (ArithmeticFunction.sigma 0 m) ^ 6 * (∏ p ∈ S, p ^ OMA.P_Erdos647_erdos_647_R4_H1.optExp p)
        = (∏ p ∈ U, (m.factorization p + 1) ^ 6) * (∏ p ∈ U, p ^ OMA.P_Erdos647_erdos_647_R4_H1.optExp p) := by
          rw [hσ, Finset.prod_pow, hden_eq]
      _ ≤ (∏ p ∈ U, (OMA.P_Erdos647_erdos_647_R4_H1.optExp p + 1) ^ 6) * (∏ p ∈ U, p ^ (m.factorization p)) := hprod_le
      _ = (∏ p ∈ S, (OMA.P_Erdos647_erdos_647_R4_H1.optExp p + 1) ^ 6) * m := by rw [hnum_eq, ← hm_eq]
      _ ≤ (139 ^ 6 * ∏ p ∈ S, p ^ OMA.P_Erdos647_erdos_647_R4_H1.optExp p) * m :=
          Nat.mul_le_mul_right m OMA.P_Erdos647_erdos_647_R4_H1.finite_prod_bound
      _ = (139 ^ 6 * m) * (∏ p ∈ S, p ^ OMA.P_Erdos647_erdos_647_R4_H1.optExp p) := by ring
  exact Nat.le_of_mul_le_mul_right hmain hden_pos
