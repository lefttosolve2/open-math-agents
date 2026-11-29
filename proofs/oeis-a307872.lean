import OMAStatements.S_oeis_a307872
import Mathlib

namespace OMA.A307872proof

open OMA.S_oeis_a307872

/-- The `k`-th summand (shifted to start at 0). -/
def f (N k : ℕ) : ℕ := ((N - (1 + k)) / 2 + 1 - (1 + k)) * (1 + k)

lemma a_range (n : ℕ) : a n = ∑ k ∈ Finset.range (n / 3), f n k := by
  unfold a f
  simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  rw [show Finset.Icc 1 (n / 3) = Finset.Ico 1 (n / 3 + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range, show n / 3 + 1 - 1 = n / 3 by omega]

lemma shift (n : ℕ) : a (n + 6) = a n + 3 * ∑ k ∈ Finset.range (n / 3), (1 + k) +
    f (n + 6) (n / 3) + f (n + 6) (n / 3 + 1) := by
  rw [a_range, a_range, show (n + 6) / 3 = n / 3 + 1 + 1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  unfold f
  rw [show (n + 6 - (1 + k)) / 2 + 1 - (1 + k) = ((n - (1 + k)) / 2 + 1 - (1 + k)) + 3 by omega]
  ring

lemma gauss (M : ℕ) : ∑ k ∈ Finset.range M, (1 + (k : ℚ)) = M * (M + 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma vals : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 1 ∧ a 4 = 1 ∧ a 5 = 2 := by decide

def C : ℕ → ℚ → ℚ
  | 0, q => q / 2 + 3 / 2 * q ^ 2 + 2 * q ^ 3
  | 1, q => q / 2 + 5 / 2 * q ^ 2 + 2 * q ^ 3
  | 2, q => 3 / 2 * q + 7 / 2 * q ^ 2 + 2 * q ^ 3
  | 3, q => 1 + 7 / 2 * q + 9 / 2 * q ^ 2 + 2 * q ^ 3
  | 4, q => 1 + 9 / 2 * q + 11 / 2 * q ^ 2 + 2 * q ^ 3
  | _, q => 2 + 13 / 2 * q + 13 / 2 * q ^ 2 + 2 * q ^ 3

lemma closed (q r : ℕ) (hr : r < 6) : (a (6 * q + r) : ℚ) = C r q := by
  induction q with
  | zero =>
    obtain ⟨v0, v1, v2, v3, v4, v5⟩ := vals
    interval_cases r <;> norm_num [C, v0, v1, v2, v3, v4, v5]
  | succ q ih =>
    rw [show 6 * (q + 1) + r = 6 * q + r + 6 by ring, shift]
    have hM : (6 * q + r) / 3 = 2 * q + r / 3 := by omega
    rw [hM]
    push_cast
    rw [gauss, ih]
    unfold f
    interval_cases r
    · rw [show (6 * q + 0 + 6 - (1 + (2 * q + 0 / 3))) / 2 + 1 - (1 + (2 * q + 0 / 3)) = 2 by omega,
        show (6 * q + 0 + 6 - (1 + (2 * q + 0 / 3 + 1))) / 2 + 1 - (1 + (2 * q + 0 / 3 + 1)) = 1 by omega]
      push_cast; simp only [C]; ring
    · rw [show (6 * q + 1 + 6 - (1 + (2 * q + 1 / 3))) / 2 + 1 - (1 + (2 * q + 1 / 3)) = 3 by omega,
        show (6 * q + 1 + 6 - (1 + (2 * q + 1 / 3 + 1))) / 2 + 1 - (1 + (2 * q + 1 / 3 + 1)) = 1 by omega]
      push_cast; simp only [C]; ring
    · rw [show (6 * q + 2 + 6 - (1 + (2 * q + 2 / 3))) / 2 + 1 - (1 + (2 * q + 2 / 3)) = 3 by omega,
        show (6 * q + 2 + 6 - (1 + (2 * q + 2 / 3 + 1))) / 2 + 1 - (1 + (2 * q + 2 / 3 + 1)) = 2 by omega]
      push_cast; simp only [C]; ring
    · rw [show (6 * q + 3 + 6 - (1 + (2 * q + 3 / 3))) / 2 + 1 - (1 + (2 * q + 3 / 3)) = 2 by omega,
        show (6 * q + 3 + 6 - (1 + (2 * q + 3 / 3 + 1))) / 2 + 1 - (1 + (2 * q + 3 / 3 + 1)) = 1 by omega]
      push_cast; simp only [C]; ring
    · rw [show (6 * q + 4 + 6 - (1 + (2 * q + 4 / 3))) / 2 + 1 - (1 + (2 * q + 4 / 3)) = 3 by omega,
        show (6 * q + 4 + 6 - (1 + (2 * q + 4 / 3 + 1))) / 2 + 1 - (1 + (2 * q + 4 / 3 + 1)) = 1 by omega]
      push_cast; simp only [C]; ring
    · rw [show (6 * q + 5 + 6 - (1 + (2 * q + 5 / 3))) / 2 + 1 - (1 + (2 * q + 5 / 3)) = 3 by omega,
        show (6 * q + 5 + 6 - (1 + (2 * q + 5 / 3 + 1))) / 2 + 1 - (1 + (2 * q + 5 / 3 + 1)) = 2 by omega]
      push_cast; simp only [C]; ring

lemma closed_all (q x : ℕ) : (a (6 * q + x) : ℚ) = C (x % 6) ((q : ℚ) + (x / 6 : ℕ)) := by
  rw [show 6 * q + x = 6 * (q + x / 6) + x % 6 by omega, closed _ _ (Nat.mod_lt _ (by norm_num))]
  push_cast; ring_nf

theorem a307872 : type_of% @OMA.S_oeis_a307872.main := by
  intro n hn
  obtain ⟨q, c, h1, h2, rfl⟩ : ∃ q c, 10 ≤ c ∧ c < 16 ∧ n = 6 * q + c :=
    ⟨(n - 10) / 6, 10 + (n - 10) % 6, by omega, by omega, by omega⟩
  have key : ∀ j, j ≤ 9 → (a (6 * q + c - j) : ℚ) = C ((c - j) % 6) ((q : ℚ) + ((c - j) / 6 : ℕ)) :=
    fun j hj => by rw [Nat.add_sub_assoc (by omega), closed_all]
  have goalQ : (a (6 * q + c) : ℚ) = a (6 * q + c - 1) + a (6 * q + c - 2) + a (6 * q + c - 3)
      - 2 * a (6 * q + c - 4) - 2 * a (6 * q + c - 5) + a (6 * q + c - 6) + a (6 * q + c - 7)
      + a (6 * q + c - 8) - a (6 * q + c - 9) := by
    rw [closed_all, key 1 (by norm_num), key 2 (by norm_num), key 3 (by norm_num),
      key 4 (by norm_num), key 5 (by norm_num), key 6 (by norm_num), key 7 (by norm_num),
      key 8 (by norm_num), key 9 (by norm_num)]
    interval_cases c <;> norm_num [C] <;> ring
  exact_mod_cast goalQ

end OMA.A307872proof

theorem OMA.solution : type_of% @OMA.S_oeis_a307872.main := OMA.A307872proof.a307872
