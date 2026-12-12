import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R4

open Finset

/-- A large digit of the cofactor gives a carry one place higher after
appending the units digit i. -/
def H1 : Prop :=
  ∀ p q i a : ℕ, 2 ≤ p → i < p → p ≤ 2 * ((q / p ^ a) % p) →
    p ^ (a + 2) ≤ 2 * ((p * q + i) % p ^ (a + 2))

/-- Count the indices admitting a factorization with a cofactor whose
base-p digits all lie in the lower half. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ,
      ((range T).filter (fun t => ∃ p ∈ range (M * (t + 1)), p.Prime ∧ B < p ∧
        ∃ i ∈ range (k + 1), 2 * i < p ∧
        ∀ a ∈ range (M * (t + 1)), 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ a) % p) < p ∧
          p ∣ M * (t + 1) - 1 - i)).card +
        (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3.H2 := by
  classical
  intro digit count k
  obtain ⟨B, hB, hk, h⟩ := count k
  refine ⟨B, hB, hk, ?_⟩
  intro M hM hs
  obtain ⟨T, hT⟩ := h M hM hs
  refine ⟨T, _, filter_subset _ _, hT, ?_⟩
  intro t ht hout p hp hBp hpn i hi hd
  by_cases hsml : p ≤ 2 * i
  · exact Or.inl hsml
  right
  let n := M * (t + 1) - 1
  let q := (n - i) / p
  have hm : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
  have he : p * q + i = n := by
    dsimp [q]
    rw [Nat.mul_div_cancel' hd]
    dsimp [n]
    omega
  by_contra hn
  apply hout
  refine mem_filter.mpr ⟨mem_range.mpr ht, p, mem_range.mpr (by omega), hp, hBp,
    i, mem_range.mpr (by omega), by omega, ?_⟩
  intro a ha
  refine ⟨?_, hd⟩
  change 2 * ((q / p ^ a) % p) < p
  by_contra! hlarge
  have hc := digit p q i a hp.two_le (by omega) hlarge
  rw [he] at hc
  exact hn ⟨a + 2, by omega, hc⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R4
