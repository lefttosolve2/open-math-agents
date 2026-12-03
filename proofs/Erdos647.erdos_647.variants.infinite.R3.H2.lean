import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R3
import Mathlib

-- Step Erdos647.erdos_647.variants.infinite.R3.H2: hypothesis H2 of reduction Erdos647.erdos_647.variants.infinite.R3
-- Credit: @YevhenDiachenko0

/-!
`τ(j * p) ≤ τ(j) * τ(p) = 2 * τ(j)` (divisors of a product are products of divisors), and
`τ(j) ≤ j / 2 + 1` since every proper divisor of `j` is at most `j / 2`.
-/

namespace OMA.Erdos647R3H2

lemma two_mul_le_of_dvd {d j : ℕ} (hj : 0 < j) (hd : d ∣ j) (hne : d ≠ j) : 2 * d ≤ j := by
  obtain ⟨k, rfl⟩ := hd
  rcases k with _ | _ | k
  · simp at hj
  · simp at hne
  · nlinarith

lemma card_divisors_le (j : ℕ) (hj : 0 < j) : 2 * j.divisors.card ≤ j + 2 := by
  have hsub : j.divisors ⊆ insert j (Finset.Icc 1 (j / 2)) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_insert, Finset.mem_Icc]
    by_cases h : d = j
    · exact Or.inl h
    · right
      have h2 := two_mul_le_of_dvd hj hd.1 h
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 hj
      refine ⟨hd0, ?_⟩
      omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le j (Finset.Icc 1 (j / 2))
  rw [Nat.card_Icc] at h2
  omega

end OMA.Erdos647R3H2

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R3.H2 := by
  intro j p hj hp
  rw [Nat.divisors_mul]
  have h1 := Finset.card_mul_le (s := j.divisors) (t := p.divisors)
  rw [hp.divisors, Finset.card_pair hp.one_lt.ne] at h1
  rw [hp.divisors]
  have h2 := OMA.Erdos647R3H2.card_divisors_le j hj
  omega
