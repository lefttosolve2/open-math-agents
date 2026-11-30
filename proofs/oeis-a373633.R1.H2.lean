import OMAReductions.R_oeis_a373633_R1
import Mathlib

/-! Step H2 of reduction oeis-a373633.R1: for every k < 479 a table gives m <= N_k = 1486748 - polygonal k
whose divisors of N_k up to m sum to less than m.  The divisor sum is computed by a recursive function `dsum`
that is proved equal to the filtered Finset sum; the table is checked in the kernel. -/

namespace OMA.A373633H2

open OMA.S_oeis_a373633 Finset

def dsum (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => dsum N j + if j ∣ N then j else 0

theorem dsum_eq (N : ℕ) : ∀ n, (∑ d ∈ (range n).filter (· ∣ N), d) = dsum N n
  | 0 => by simp [dsum]
  | n + 1 => by
    have ih := dsum_eq N n
    rw [Finset.sum_filter] at ih ⊢
    rw [Finset.sum_range_succ, ih]
    rfl

def ok : ℕ → List ℕ → Bool
  | _, [] => true
  | k, m :: t => (decide (m ≤ 1486748 - polygonal k) && decide (dsum (1486748 - polygonal k) (m + 1) < m))
      && ok (k + 1) t

theorem ok_spec : ∀ (l : List ℕ) (k : ℕ), ok k l = true → ∀ j, k ≤ j → j < k + l.length →
    ∃ m, m ≤ 1486748 - polygonal j ∧ dsum (1486748 - polygonal j) (m + 1) < m
  | [], k, _, j, h1, h2 => by simp at h2; omega
  | m :: t, k, h, j, h1, h2 => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, ht⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨m, ha, hb⟩
    · exact ok_spec t (k + 1) ht j hlt (by simp at h2; omega)

def t0 : List ℕ := [8, 2, 2, 4, 4, 2, 2, 8, 16, 2, 2, 4, 4, 2, 2, 16, 8, 2, 2, 4, 4, 2, 2, 8, 256, 2, 2, 4, 4, 2, 2, 64, 8, 2, 2, 4, 4, 2, 2, 8, 16, 2, 2, 4, 4, 2, 2, 16, 8, 2, 2, 4, 4, 2, 2, 8, 993, 2, 2, 4, 4, 2, 2, 32, 8, 2, 2, 4, 4, 2, 2, 8, 16, 2, 2, 4, 4, 2, 2, 16, 8, 2, 2, 4, 4, 2, 2, 8, 64, 2, 2, 4, 4, 2, 2, 256, 8, 2, 2, 4, 4, 2, 2, 8, 16, 2, 2, 4, 4, 2, 2, 16, 8, 2, 2, 4, 4, 2, 2, 8, 435, 2, 2, 4, 4, 2, 2, 32, 8, 2, 2, 4, 4, 2, 2, 8, 16, 2, 2, 4, 4, 2, 2, 16, 8, 2, 2, 4, 4, 2, 2, 8, 128, 2, 2, 4, 4, 2, 2, 883, 8, 2, 2, 4, 4, 2, 2, 8, 16, 2, 2, 4, 4, 2, 2, 16, 8, 2, 2, 4, 4, 2, 2, 8, 32, 2, 2, 4, 4, 2, 2, 32, 8, 2, 2, 4, 4, 2, 2, 8, 16, 2, 2, 4, 4, 2, 2, 16, 8, 2, 2, 4, 4, 2, 2, 8, 64, 2, 2, 4, 4, 2, 2, 128, 8, 2, 2, 4, 4, 2, 2, 8, 16, 2, 2, 4, 4, 2, 2, 16, 8, 2, 2, 4, 4, 2, 2, 8, 32, 2, 2, 4, 4, 2, 2, 32, 8, 2, 2, 4, 4, 2, 2, 8, 16, 2, 2, 4, 4, 2, 2, 16, 8, 2, 2, 4, 4, 2, 2, 8, 512, 2, 2, 4, 4, 2, 2, 64, 8, 2, 2, 4, 4, 2, 2, 8, 16, 2, 2, 4, 4, 2, 2, 16, 8, 2, 2, 4, 4, 2, 2, 8, 32, 2, 2, 4, 4, 2, 2, 32, 8, 2, 2, 4, 4, 2, 2, 8, 211, 2, 2, 4, 4, 2, 2, 16, 8, 2, 2, 4, 4, 2, 2, 8, 64, 2, 2, 4, 4, 2, 2, 512, 8, 2, 2, 4, 4, 2, 2, 8, 16, 2, 2, 4, 4, 2, 2, 211, 8, 2, 2, 4, 4, 2, 2, 8, 32, 2, 2, 4, 4, 2, 2, 32, 8, 2, 2, 4, 4, 2, 2, 8, 16, 2, 2, 4, 4, 2, 2, 16, 8, 2, 2, 4, 4, 2, 2, 8, 128, 2, 2, 4, 4, 2, 2, 64, 8, 2, 2, 4, 4, 2, 2, 8, 16, 2, 2, 4, 4, 2, 2, 16, 8, 2, 2, 4, 4, 2, 2, 8, 32, 2, 2, 4, 4, 2, 2, 32, 8, 2, 2, 4, 4, 2, 2, 8, 16, 2, 2, 4, 4, 2, 2, 16, 8, 2, 2, 4, 4, 2, 2, 8, 64, 2, 2, 4, 4, 2, 2]

set_option maxRecDepth 100000 in
theorem t0_ok : ok 0 t0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem t0_len : t0.length = 479 := by decide +kernel

end OMA.A373633H2

open OMA.A373633H2 in
theorem OMA.solution : OMA.R_oeis_a373633_R1.H2 := by
  intro k hk
  obtain ⟨m, h1, h2⟩ := ok_spec t0 0 t0_ok k (by omega) (by rw [t0_len]; omega)
  exact ⟨m, h1, by rw [dsum_eq]; exact h2⟩
