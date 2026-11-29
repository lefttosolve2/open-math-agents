import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1

open Finset

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3.H2 := by
  intro h1 h2 h3 k hk5
  obtain ⟨n, hnk, hsmall, hlarge⟩ := h3 k hk5
  have hn1 : 1 ≤ n := by omega
  exact ⟨n, hnk,
    fun p hp hpk => (hsmall p hp hpk).trans ((h2 n p hp hn1).trans (h1 p n hp)),
    fun p hp hkp i hik => (hlarge p hp hkp i hik).trans ((h2 n p hp hn1).trans (h1 p n hp))⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1
