import OMAStatements.S_oeis_a302392
import Mathlib

namespace OMA.A302392proof

open OMA.S_oeis_a302392

lemma sum_top (f : ℕ → ℕ) (k U m : ℕ) (h : k ≤ U + 1) :
    ∑ i ∈ Finset.Icc k (U + m), f i = ∑ i ∈ Finset.Icc k U, f i + ∑ t ∈ Finset.range m, f (U + 1 + t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show U + (m + 1) = U + m + 1 by ring, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_range_succ]
    ring_nf

lemma empty_sum (f : ℕ → ℕ) (n : ℕ) : ∑ i ∈ Finset.Icc (n + 1) n, f i = 0 := by
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

lemma par_sum (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (6 * (k % 2) + 6) = 6 * ((n + 1) / 2) + 6 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; omega

set_option maxHeartbeats 4000000 in
lemma shift (n : ℕ) : a (n + 4) = a n + (6 * ((n + 1) / 2) + 6 * n) + 18 := by
  unfold a
  rw [sum_top _ 1 n 4 (by omega)]
  have hrow : ∀ k ∈ Finset.Icc 1 n,
      ∑ i ∈ Finset.Icc k ((3 * (n + 4) - k) / 2), (k % 2 + i % 2 + (3 * (n + 4) - i - k) % 2) =
        ∑ i ∈ Finset.Icc k ((3 * n - k) / 2), (k % 2 + i % 2 + (3 * n - i - k) % 2) +
          (6 * (k % 2) + 6) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [show (3 * (n + 4) - k) / 2 = (3 * n - k) / 2 + 6 by omega, sum_top _ k _ 6 (by omega)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      omega
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      omega
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, par_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (3 * (n + 4) - (n + 1 + 0)) / 2 = n + 0 + 5 by omega, sum_top _ _ (n + 0) 5 (by omega),
    show (3 * (n + 4) - (n + 1 + 1)) / 2 = n + 1 + 4 by omega, sum_top _ _ (n + 1) 4 (by omega),
    show (3 * (n + 4) - (n + 1 + 2)) / 2 = n + 2 + 2 by omega, sum_top _ _ (n + 2) 2 (by omega),
    show (3 * (n + 4) - (n + 1 + 3)) / 2 = n + 3 + 1 by omega, sum_top _ _ (n + 3) 1 (by omega)]
  simp (disch := omega) only [Finset.Icc_eq_empty_of_lt, Finset.sum_empty, Finset.sum_range_succ,
    Finset.sum_range_zero]
  omega

def Cf : ℕ → ℕ → ℕ
  | 0, q => 18 * q ^ 2
  | 1, q => 18 * q ^ 2 + 12 * q + 3
  | 2, q => 18 * q ^ 2 + 18 * q + 4
  | _, q => 18 * q ^ 2 + 30 * q + 13

lemma vals : a 0 = 0 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 13 := by decide

lemma closed (q r : ℕ) (hr : r < 4) : a (4 * q + r) = Cf r q := by
  induction q with
  | zero =>
    obtain ⟨v0, v1, v2, v3⟩ := vals
    interval_cases r <;> simp [Cf, v0, v1, v2, v3]
  | succ q ih =>
    rw [show 4 * (q + 1) + r = 4 * q + r + 4 by ring, shift, ih,
      show (4 * q + r + 1) / 2 = 2 * q + (r + 1) / 2 by omega]
    interval_cases r <;> simp only [Cf] <;> ring_nf

lemma closed_all (q x : ℕ) : (a (4 * q + x) : ℤ) = Cf (x % 4) (q + x / 4) := by
  rw [show 4 * q + x = 4 * (q + x / 4) + x % 4 by omega, closed _ _ (Nat.mod_lt _ (by norm_num))]

theorem a302392 : type_of% @OMA.S_oeis_a302392.main := by
  intro n hn
  obtain ⟨q, c, h1, h2, rfl⟩ : ∃ q c, 8 ≤ c ∧ c < 12 ∧ n = 4 * q + c :=
    ⟨(n - 8) / 4, 8 + (n - 8) % 4, by omega, by omega, by omega⟩
  have key : ∀ j, j ≤ 7 → (a (4 * q + c - j) : ℤ) = Cf ((c - j) % 4) (q + (c - j) / 4) :=
    fun j hj => by rw [Nat.add_sub_assoc (by omega), closed_all]
  rw [closed_all, key 1 (by norm_num), key 2 (by norm_num), key 3 (by norm_num),
    key 4 (by norm_num), key 5 (by norm_num), key 6 (by norm_num), key 7 (by norm_num)]
  interval_cases c <;> norm_num [Cf] <;> ring

end OMA.A302392proof

theorem OMA.solution : type_of% @OMA.S_oeis_a302392.main := OMA.A302392proof.a302392
