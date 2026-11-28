import OMAStatements.S_oeis_a340882
import Mathlib

namespace OMA.S_oeis_a340882

lemma R_succ (n : ℕ) (q : ℤ) :
    R (n + 1) q = ((1 + q) ^ (2 * n) - 1) * R n q + (1 + q) ^ (n ^ 2) := by
  unfold R
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have : ∀ k ∈ Finset.range n, (1 + q) ^ (k ^ 2) * ∏ j ∈ Finset.Ico (k + 1) (n + 1), ((1 + q) ^ (2 * j) - 1)
      = ((1 + q) ^ (2 * n) - 1) * ((1 + q) ^ (k ^ 2) * ∏ j ∈ Finset.Ico (k + 1) n, ((1 + q) ^ (2 * j) - 1)) := by
    intro k hk
    have hk' : k + 1 ≤ n := Finset.mem_range.mp hk
    rw [Finset.prod_Ico_succ_top hk']
    ring
  rw [Finset.sum_congr rfl this]
  simp

lemma R3 : R 3 1 = 91 := by
  decide +kernel

lemma R2 : R 2 1 = 5 := by
  decide +kernel

lemma tail (m : ℕ) (hm : 3 ≤ m) : R m 1 % 64 = 27 ∨ R m 1 % 64 = 37 := by
  induction m, hm using Nat.le_induction with
  | base => rw [R3]; left; norm_num
  | succ m hm ih =>
    rw [R_succ]
    have h1 : (64 : ℤ) ∣ (1 + 1 : ℤ) ^ (2 * m) := by
      have : (2 : ℤ) ^ 6 ∣ 2 ^ (2 * m) := pow_dvd_pow 2 (by omega)
      norm_num at this ⊢
      exact this
    have h2 : (64 : ℤ) ∣ (1 + 1 : ℤ) ^ (m ^ 2) := by
      have : (2 : ℤ) ^ 6 ∣ 2 ^ (m ^ 2) := pow_dvd_pow 2 (by nlinarith)
      norm_num at this ⊢
      exact this
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    rw [ha, hb]
    generalize R m 1 = r at *
    have e : (64 * a - 1) * r = 64 * (a * r) - r := by ring
    rw [e]
    generalize a * r = c
    omega

end OMA.S_oeis_a340882

open OMA.S_oeis_a340882 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340882.main) := by
  intro h
  have key : ∀ p : ℕ, 0 < p → R (2 + p) 1 % 64 ≠ R 2 1 % 64 := by
    intro p hp
    rw [R2]
    rcases tail (2 + p) (by omega) with h | h <;> omega
  rcases h 1 64 (by norm_num) with ⟨p, hp, hn⟩ | ⟨p, hp, hn⟩
  · have := hn 2 (by norm_num)
    exact key p hp this
  · have := hn 2 (by norm_num)
    exact key p hp this
