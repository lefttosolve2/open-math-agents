import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

-- Simultaneous square-root smoothness of the shifted progression values.
-- The density margin can absorb any fixed multiplicative sieve loss.
def H1 : Prop :=
  ∀ k V : ℕ, 0 < V → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, ∃ T ≥ L, ∃ S : Finset ℕ,
      S ⊆ range T ∧
      V * (T / B + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) + T / C) < S.card ∧
      ∀ t ∈ S, ∀ r ≤ k, ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - r →
        p ^ 2 ≤ M * T

-- Among the simultaneous smooth values, a fixed fraction survives
-- the digit tests at primes up to the square root.
open scoped Classical in
def H2 : Prop :=
  ∀ k : ℕ, ∃ V : ℕ, 0 < V ∧ ∀ M : ℕ, k + 1 < M → ∀ D : ℕ, ∃ N : ℕ, ∀ T ≥ N,
    let S := (range T).filter fun t => ∀ r ≤ k, ∀ p : ℕ, p.Prime →
      p ∣ M * (t + 1) - 1 - r → p ^ 2 ≤ M * T
    ∃ A : Finset ℕ, A ⊆ S ∧ S.card ≤ V * A.card ∧
      ∀ t ∈ A, ∀ p : ℕ, p.Prime → Nat.log 2 T < p → M * T < p ^ D →
        p ^ 2 ≤ M * T → (M * (t + 1) - 1) % p ≤ k →
        ∃ a : ℕ, p < 2 * (((M * (t + 1) - 1) / p ^ a) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro hs hd k
  obtain ⟨V, hv, h⟩ := hd k
  obtain ⟨B, hb, hkb, hbnd⟩ := hs k V hv
  refine ⟨B, hb, hkb, ?_⟩
  intro M hm hpM
  obtain ⟨C, hc, hmany⟩ := hbnd M hm hpM
  refine ⟨C, hc, ?_⟩
  intro D L
  obtain ⟨N, hn⟩ := h M hm D
  obtain ⟨T, ht, S, hst, hcard, hsm⟩ := hmany (max L N)
  obtain ⟨A, ha, hsize, hdigit⟩ := hn T (le_trans (le_max_right _ _) ht)
  have hsub : S ⊆ (range T).filter (fun t => ∀ r ≤ k, ∀ p : ℕ, p.Prime →
      p ∣ M * (t + 1) - 1 - r → p ^ 2 ≤ M * T) := by
    intro t hts
    exact mem_filter.mpr ⟨hst hts, hsm t hts⟩
  refine ⟨T, le_trans (le_max_left _ _) ht, A, ha.trans (filter_subset _ _), ?_, ?_⟩
  · exact lt_of_mul_lt_mul_left (hcard.trans_le ((card_le_card hsub).trans hsize)) (by omega)
  · intro t hta p hp hlog hpow hr
    have hdiv : p ∣ (M * (t + 1) - 1) - (M * (t + 1) - 1) % p := by
      exact ⟨(M * (t + 1) - 1) / p, by have := Nat.mod_add_div (M * (t + 1) - 1) p; omega⟩
    exact hdigit t hta p hp hlog hpow ((mem_filter.mp (ha hta)).2 _ hr p hp hdiv) hr

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
