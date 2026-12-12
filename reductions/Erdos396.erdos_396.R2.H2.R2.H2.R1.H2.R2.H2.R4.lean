import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2

-- Reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R2.H2.R4 of step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R2.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R4

open Finset

-- A digit strictly above half the base forces a carry when doubling.
def H1 : Prop :=
  ∀ n p a : ℕ, 2 ≤ p → p < 2 * ((n / p ^ a) % p) →
    p ^ (a + 1) ≤ 2 * (n % p ^ (a + 1))

-- Count indices admitting a large prime for which every digit is small.
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, ∀ p : ℕ, p.Prime → B < p →
        (M * (t + 1) - 1) % p ≤ k →
        (∀ a : ℕ, 2 * (((M * (t + 1) - 1) / p ^ a) % p) ≤ p) → t ∈ E

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2.H2 := by
  intro hdigit hcount k
  obtain ⟨B, hB, hk, h⟩ := hcount k
  refine ⟨B, hB, hk, fun M hM hs => ?_⟩
  obtain ⟨T, E, hsub, hcard, hbad⟩ := h M hM hs
  refine ⟨T, E, hsub, hcard, fun t ht he p hp hBp i hi hmod => ?_⟩
  by_cases hu : p ≤ 2 * i
  · exact Or.inl hu
  right
  by_contra hn
  apply he
  apply hbad t ht p hp hBp (hmod.trans_le hi)
  intro a
  cases a with
  | zero => simp [hmod, Nat.le_of_lt (lt_of_not_ge hu)]
  | succ a =>
    by_contra! hlarge
    exact hn ⟨a + 1 + 1, by omega, hdigit _ p (a + 1) hp.two_le hlarge⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R4
