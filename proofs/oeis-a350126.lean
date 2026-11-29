import OMAStatements.S_oeis_a350126
import Mathlib

namespace OMA.S_oeis_a350126

lemma S_succ (K : ℕ → ℕ) (k : ℕ) : S K (k + 1) = S K k + K k := by
  simp [S, Finset.sum_range_succ]

lemma S_mono (K : ℕ → ℕ) : Monotone (S K) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [S_succ]
  omega

lemma S_ge (K : ℕ → ℕ) (hK : ∀ n, K n = 1 ∨ K n = 2) : ∀ k, k ≤ S K k := by
  intro k
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [S_succ]
    rcases hK k with h | h <;> omega

lemma b_eq (K : ℕ → ℕ) (n k : ℕ) (h1 : S K k < n) (h2 : n ≤ S K (k + 1)) : b K n = k + 1 := by
  unfold b
  apply le_antisymm
  · exact Nat.sInf_le h2
  · apply le_csInf ⟨k + 1, h2⟩
    intro j hj
    by_contra hlt
    have : S K j ≤ S K k := S_mono K (by omega)
    have hj' : n ≤ S K j := hj
    omega

lemma b_spec (K : ℕ → ℕ) (hK : ∀ n, K n = 1 ∨ K n = 2) (n : ℕ) (hn : 1 ≤ n) :
    ∃ k, S K k < n ∧ n ≤ S K (k + 1) := by
  have hne : ({k : ℕ | n ≤ S K k}).Nonempty := ⟨n, S_ge K hK n⟩
  have hmem : n ≤ S K (b K n) := Nat.sInf_mem hne
  have h0 : b K n ≠ 0 := by
    intro h
    rw [h] at hmem
    simp [S] at hmem
    omega
  refine ⟨b K n - 1, ?_, ?_⟩
  · by_contra hc
    have hc' : n ≤ S K (b K n - 1) := by omega
    have : b K n ≤ b K n - 1 := Nat.sInf_le hc'
    omega
  · rw [show b K n - 1 + 1 = b K n by omega]
    exact hmem

lemma K_at (K : ℕ → ℕ) (hK : IsKolakoski K) (n k : ℕ) (h1 : S K k < n) (h2 : n ≤ S K (k + 1)) :
    K (n - 1) = if k % 2 = 0 then 1 else 2 := by
  rw [S_succ] at h2
  have := hK.2.2 k (n - 1 - S K k) (by omega)
  rw [show (∑ i ∈ Finset.range k, K i) + (n - 1 - S K k) = n - 1 by unfold S at h1 ⊢; omega] at this
  exact this

end OMA.S_oeis_a350126

open OMA.S_oeis_a350126 in
theorem OMA.solution : type_of% @OMA.S_oeis_a350126.main := by
  intro K hK n hn
  have h12 := hK.1
  obtain ⟨k, hk1, hk2⟩ := b_spec K h12 (n - 1) (by omega)
  have hb1 : b K (n - 1) = k + 1 := b_eq K _ k hk1 hk2
  obtain ⟨m, hm1, hm2⟩ := b_spec K h12 (k + 1) (by omega)
  have hbk : b K (k + 1) = m + 1 := b_eq K _ m hm1 hm2
  have hKk := K_at K hK (k + 1) m hm1 hm2
  rw [show k + 1 - 1 = k by omega] at hKk
  have hS1 := S_succ K k
  have hS2 := S_succ K (k + 1)
  have hk0 : k ≠ 0 := by
    intro h
    subst h
    have h0 := hK.2.1
    simp [S] at hk1 hk2
    omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hS0 := S_succ K k'
  have hKk' := h12 k'
  have hKk1 := h12 (k' + 1 + 1)
  rw [hb1, hbk]
  rcases h12 (k' + 1) with h | h
  · have hm : m % 2 = 0 := by
      by_contra hc
      rw [if_neg hc] at hKk
      omega
    rw [b_eq K n (k' + 1 + 1) (by omega) (by omega), b_eq K (n - 2) k' (by omega) (by omega)]
    omega
  · have hm : m % 2 = 1 := by
      by_contra hc
      rw [if_pos (by omega)] at hKk
      omega
    by_cases hc : n - 1 = S K (k' + 1) + 1
    · rw [b_eq K n (k' + 1) (by omega) (by omega), b_eq K (n - 2) k' (by omega) (by omega)]
      omega
    · rw [b_eq K n (k' + 1 + 1) (by omega) (by omega),
        b_eq K (n - 2) (k' + 1) (by omega) (by omega)]
      omega
