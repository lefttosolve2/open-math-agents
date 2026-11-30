import OMAStatements.S_oeis_a105876
import Mathlib

open OMA.S_oeis_a105876

private lemma exp_le_one (k : ℕ) (h : ∃ b : ℤ, b ^ k = -4) : k ≤ 1 := by
  obtain ⟨b, hb⟩ := h
  by_contra hk
  rcases Nat.even_or_odd k with he | ho
  · have h0 := he.pow_nonneg b
    rw [hb] at h0
    norm_num at h0
  · have h3 : 3 ≤ k := by
      obtain ⟨m, hm⟩ := ho
      omega
    have hn : b.natAbs ^ k = 4 := by
      rw [← Int.natAbs_pow, hb]
      rfl
    rcases le_or_gt b.natAbs 1 with h1 | h2
    · have h4 := Nat.pow_le_pow_left h1 k
      rw [one_pow, hn] at h4
      omega
    · have h4 : 2 ^ 3 ≤ b.natAbs ^ k :=
        le_trans (Nat.pow_le_pow_right (by norm_num) h3) (Nat.pow_le_pow_left h2 k)
      rw [hn] at h4
      norm_num at h4

private lemma density_eq : artinDensity 1 (-1) = artinConstant := by
  have h1 : ¬ ((-1 : ℤ) % 4 = 1) := by omega
  unfold artinDensity
  rw [if_neg h1]
  unfold artinFactor artinConstant
  apply tprod_congr
  intro q
  have h2 : ¬ (q : ℕ) ∣ 1 := fun hq => q.2.one_lt.ne' (Nat.dvd_one.mp hq)
  rw [if_neg h2]

theorem OMA.solution : type_of% @OMA.S_oeis_a105876.main := by
  intro hA
  have hsq : ¬ IsSquare (-4 : ℤ) := by
    rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
  have hsf : Squarefree (-1 : ℤ) := (isUnit_one.neg).squarefree
  have key := hA (-4) 1 (-1) 2 (by norm_num) hsq ⟨-4, pow_one _⟩ exp_le_one hsf (by norm_num)
  rw [density_eq] at key
  exact key
