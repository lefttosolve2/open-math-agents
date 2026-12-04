import OMAReductions.R_oeis_a233386_R1

-- Step oeis-a233386.R1.H1: hypothesis H1 of reduction oeis-a233386.R1
-- Credit: @absane

/-!
For `3 k ≤ n ≤ 6 k` take parts `u, v` followed by `q` sixes and `k - 2 - q` threes, where
`q = min ((n - 3 k) / 3) (k - 2)`. The remaining pair sum `S = u + v` lies in `[6, 12]` and is
realised with `φ u * φ v = 4` (`1+5, 2+5, 4+4, 1+8, 2+8, 1+10, 2+10`), so the totient product is
`4 * 2 ^ (k - 2) = 2 ^ k`. Since `u ∉ {3, 6}`, parts `0` and `2` differ.
-/

namespace OMA.A233386H1

open Finset

/-- The part sequence. -/
def g (u v q : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then u else if i = 1 then v else if i < 2 + q then 6 else 3

theorem sum_g (u v q s : ℕ) :
    ∑ i ∈ range (2 + q + s), g u v q i = u + v + 6 * q + 3 * s := by
  rw [sum_range_add, sum_range_add]
  have h1 : ∑ x ∈ range q, g u v q (2 + x) = ∑ _x ∈ range q, 6 :=
    sum_congr rfl fun x hx => by
      rw [mem_range] at hx
      unfold g; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have h2 : ∑ x ∈ range s, g u v q (2 + q + x) = ∑ _x ∈ range s, 3 :=
    sum_congr rfl fun x _ => by
      unfold g; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [h1, h2, sum_range_succ, sum_range_succ, sum_range_zero]
  simp only [sum_const, card_range, smul_eq_mul, g]
  simp
  ring

theorem prod_g (u v q s : ℕ) :
    ∏ i ∈ range (2 + q + s), Nat.totient (g u v q i) =
      Nat.totient u * Nat.totient v * 2 ^ q * 2 ^ s := by
  rw [prod_range_add, prod_range_add]
  have h1 : ∏ x ∈ range q, Nat.totient (g u v q (2 + x)) = ∏ _x ∈ range q, 2 :=
    prod_congr rfl fun x hx => by
      rw [mem_range] at hx
      unfold g; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; decide
  have h2 : ∏ x ∈ range s, Nat.totient (g u v q (2 + q + x)) = ∏ _x ∈ range s, 2 :=
    prod_congr rfl fun x _ => by
      unfold g; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; decide
  rw [h1, h2, prod_range_succ, prod_range_succ, prod_range_zero]
  simp only [prod_const, card_range, g]
  simp

theorem pair (S : ℕ) (h6 : 6 ≤ S) (h12 : S ≤ 12) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u + v = S ∧ u ≠ 3 ∧ u ≠ 6 ∧
      Nat.totient u * Nat.totient v = 4 := by
  interval_cases S
  · exact ⟨1, 5, by decide⟩
  · exact ⟨2, 5, by decide⟩
  · exact ⟨4, 4, by decide⟩
  · exact ⟨1, 8, by decide⟩
  · exact ⟨2, 8, by decide⟩
  · exact ⟨1, 10, by decide⟩
  · exact ⟨2, 10, by decide⟩

end OMA.A233386H1

open OMA.A233386H1 Finset in
theorem OMA.solution : OMA.R_oeis_a233386_R1.H1 := by
  intro k n hk hn1 hn2
  obtain ⟨q, hq⟩ : ∃ q, q = min ((n - 3 * k) / 3) (k - 2) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = k - 2 - q := ⟨_, rfl⟩
  have hks : k = 2 + q + s := by omega
  obtain ⟨u, v, hu, hv, huv, hu3, hu6, hφ⟩ := pair (n - 3 * (k - 2) - 3 * q) (by omega) (by omega)
  refine ⟨fun i => g u v q i.val, ?_, ?_, ?_, 2, ?_⟩
  · intro i
    simp only [g]
    split_ifs
    exacts [hu, hv, by norm_num, by norm_num]
  · rw [Fin.sum_univ_eq_sum_range (fun i => g u v q i) k, hks, sum_g]
    omega
  · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_⟩
    simp only [g, show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, if_false]
    split_ifs <;> first | exact hu6 | exact hu3
  · rw [Fin.prod_univ_eq_prod_range (fun i => Nat.totient (g u v q i)) k, hks, prod_g, hφ,
      pow_add, pow_add]
    ring
