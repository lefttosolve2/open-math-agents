import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R1

namespace OMA.R_Erdos11_erdos_11_variants_all_odd_R1_H2_R1

/-- Local sieve. The differences among x, 2x, 4x are x, 2x, 3x.
For x a positive power of two none is divisible by 9 or 25, so each
square removes at most one candidate. All three differences from n are odd. -/
def H1 : Prop :=
  ∀ n a : ℕ, Odd n → 0 < a → 2 ^ (a + 2) < n →
    ∃ i : ℕ, i < 3 ∧ ∀ p : ℕ, p.Prime → p < 7 → ¬ p * p ∣ n - 2 ^ (a + i)

/-- Large-square sieve. Among some initial b complete disjoint triples,
fewer than b exponents are hit by a prime square starting at 49.
Counting only exponents avoids overcounting simultaneous hits. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 8 < n → ¬ Squarefree (n - 1) →
    ∃ b : ℕ, 2 ^ (3 * b) < n ∧
      ((Finset.range (3 * b)).filter fun j =>
        ∃ p : ℕ, p ≤ n ∧ p.Prime ∧ 7 ≤ p ∧ p * p ∣ n - 2 ^ (j + 1)).card < b

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_all_odd_R1.H2 := by
  classical
  intro localSieve tailSieve n hn hn' hs
  by_cases small : n ≤ 8
  · refine ⟨n - 2, 1, ?_, by simp; omega⟩
    obtain ⟨m, hm⟩ := hn
    have cases' : n - 2 = 1 ∨ n - 2 = 3 ∨ n - 2 = 5 := by omega
    rcases cases' with h | h | h <;> rw [h]
    · exact squarefree_one
    · exact (Nat.prime_iff.mp (by decide : Nat.Prime 3)).squarefree
    · exact (Nat.prime_iff.mp (by decide : Nat.Prime 5)).squarefree
  obtain ⟨b, hb, count⟩ := tailSieve n hn (by omega) hs
  let bad := (Finset.range (3 * b)).filter fun j =>
    ∃ p : ℕ, p ≤ n ∧ p.Prime ∧ 7 ≤ p ∧ p * p ∣ n - 2 ^ (j + 1)
  change bad.card < b at count
  have gap : ∃ t : ℕ, t < b ∧ ∀ i : ℕ, i < 3 → 3 * t + i ∉ bad := by
    by_contra! cover
    choose! f hf hmem using cover
    have sub : (Finset.range b).image (fun t => 3 * t + f t) ⊆ bad := by
      intro j hj
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
      exact hmem t (Finset.mem_range.mp ht)
    have bound := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn, Finset.card_range] at bound
    · omega
    · intro x hx y hy he
      have hx' := hf x (Finset.mem_range.mp hx)
      have hy' := hf y (Finset.mem_range.mp hy)
      dsimp at he
      omega
  obtain ⟨t, ht, clean⟩ := gap
  have below : ∀ e : ℕ, e ≤ 3 * b → 2 ^ e < n :=
    fun e he => lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) he) hb
  obtain ⟨i, hi, good⟩ := localSieve n (3 * t + 1) hn (by omega) (below _ (by omega))
  have pos := below (3 * t + 1 + i) (by omega)
  refine ⟨n - 2 ^ (3 * t + 1 + i), 3 * t + 1 + i, ?_, (Nat.sub_add_cancel pos.le).symm⟩
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  by_cases h : p < 7
  · exact good p hp h hd
  have ple := Nat.le_of_dvd (Nat.sub_pos_of_lt pos) (dvd_trans (dvd_mul_right p p) hd)
  apply clean i hi
  apply Finset.mem_filter.mpr
  have idx : 3 * t + i < 3 * b := by omega
  refine ⟨Finset.mem_range.mpr idx, p, ple.trans (Nat.sub_le _ _), hp, Nat.le_of_not_lt h, ?_⟩
  rwa [show 3 * t + i + 1 = 3 * t + 1 + i by omega]

end OMA.R_Erdos11_erdos_11_variants_all_odd_R1_H2_R1
