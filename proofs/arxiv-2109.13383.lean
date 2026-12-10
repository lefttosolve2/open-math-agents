import OMAStatements.S_arxiv_2109_13383
import Mathlib

/-!
# Sylvester-sequence Calabi–Yau weights

Key facts: `syl m - 1 = ∏_{j<m} syl j`, hence `∑_{j<m} (syl m - 1) / syl j = syl m - 2`,
and `2^(2^m) ≤ syl (m+1) - 1`. Writing `t = u + 2`, everything reduces to polynomial identities.
-/

namespace OMA.P210913383
open OMA.S_arxiv_2109_13383

lemma syl_succ (m : ℕ) : syl (m + 1) = syl m * (syl m - 1) + 1 := rfl

lemma two_le_syl (m : ℕ) : 2 ≤ syl m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [syl_succ]
    have : 2 * 1 ≤ syl m * (syl m - 1) := Nat.mul_le_mul ih (by omega)
    omega

lemma syl_sub_one (m : ℕ) : syl m - 1 = ∏ j ∈ Finset.range m, syl j := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [syl_succ, Finset.prod_range_succ, ← ih, Nat.add_sub_cancel, mul_comm]

lemma dvd_syl_sub_one {j m : ℕ} (h : j < m) : syl j ∣ syl m - 1 := by
  rw [syl_sub_one]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr h)

lemma sum_div (m : ℕ) :
    ∑ j ∈ Finset.range m, (syl m - 1) / syl j = syl m - 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∀ j ∈ Finset.range m, (syl (m + 1) - 1) / syl j =
        syl m * ((syl m - 1) / syl j) := by
      intro j hj
      rw [syl_succ, Nat.add_sub_cancel]
      exact Nat.mul_div_assoc _ (dvd_syl_sub_one (Finset.mem_range.mp hj))
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ih, syl_succ, Nat.add_sub_cancel,
      Nat.mul_div_cancel_left _ (by have := two_le_syl m; omega)]
    have h2 := two_le_syl m
    obtain ⟨q, hq⟩ : ∃ q, syl m = q + 2 := ⟨syl m - 2, by omega⟩
    rw [hq]
    simp only [Nat.add_sub_cancel]
    have : (q + 2) * (q + 2 - 1) + 1 - 2 = (q + 2) * q + (q + 2 - 1) := by
      rw [show q + 2 - 1 = q + 1 by omega]
      have : (q + 2) * (q + 1) + 1 = (q + 2) * q + (q + 1) + 2 := by ring
      omega
    rw [this]

lemma pow_le_syl (m : ℕ) : 2 ^ (2 ^ m) ≤ syl (m + 1) - 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [syl_succ (m + 1), Nat.add_sub_cancel, pow_succ, pow_mul, sq]
    have h := two_le_syl (m + 1)
    calc 2 ^ 2 ^ m * 2 ^ 2 ^ m ≤ (syl (m + 1) - 1) * (syl (m + 1) - 1) :=
          Nat.mul_le_mul ih ih
      _ ≤ syl (m + 1) * (syl (m + 1) - 1) := Nat.mul_le_mul_right _ (by omega)

end OMA.P210913383

open OMA.S_arxiv_2109_13383 OMA.P210913383 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13383.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have ht : t (k + 1) = syl k := by simp [t]
  obtain ⟨u, hu⟩ : ∃ u, syl k = u + 2 := ⟨syl k - 2, by have := two_le_syl k; omega⟩
  have hd : d (k + 1) = (u + 1) * (3 * u + 2) ^ 2 := by
    simp only [d, ht, hu]
    rw [show u + 2 - 1 = u + 1 by omega, show 3 * (u + 2) - 4 = 3 * u + 2 by omega]
  have ha : a (k + 1) = (u + 1) * (3 * u + 2) := by
    simp only [a, ht, hu]
    rw [show u + 2 - 1 = u + 1 by omega, show 3 * (u + 2) - 4 = 3 * u + 2 by omega]
  have hb : b (k + 1) = (u + 1) * (3 * u + 1) := by
    simp only [b, ht, hu]
    rw [show u + 2 - 1 = u + 1 by omega, show 3 * (u + 2) - 5 = 3 * u + 1 by omega]
  have hc : c (k + 1) = 3 * u ^ 2 + 3 * u + 1 := by
    simp only [c, ht, hu]
    have : 3 * (u + 2) ^ 2 + 7 = 3 * u ^ 2 + 3 * u + 1 + 9 * (u + 2) := by ring
    omega
  have hP : syl k - 1 = u + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [hd, ← hP]
    exact Dvd.dvd.mul_right (dvd_syl_sub_one hj) _
  · have h1 : ∀ j ∈ Finset.range k, d (k + 1) / syl j =
        ((syl k - 1) / syl j) * (3 * u + 2) ^ 2 := by
      intro j hj
      rw [hd, ← hP]
      exact (Nat.div_mul_right_comm (dvd_syl_sub_one (Finset.mem_range.mp hj)) _).symm
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sum_div, hu, ha, hb, hc, hd]
    simp only [Nat.add_sub_cancel]
    ring
  · intro h2
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hb2 := pow_le_syl m
    rw [hP] at hb2
    have hpos : 2 ≤ 2 ^ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ m := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    rw [hc, pow_succ, pow_mul, sq]
    have hsq : 2 ^ 2 ^ m * 2 ^ 2 ^ m ≤ (u + 1) * (u + 1) := Nat.mul_le_mul hb2 hb2
    nlinarith
