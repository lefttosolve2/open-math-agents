import OMAStatements.S_oeis_a095800
import Mathlib

namespace OMAa095800

open OMA.S_oeis_a095800

lemma T_val (n k : ℕ) (x : ℤ)
    (h : (k : ℤ) * ((2 * (n : ℤ) + 1) * (-1 : ℤ) ^ (n + k) + 2 * (k : ℤ) - 1) = 4 * x) :
    T n k = |x| := by
  unfold T
  rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]

lemma T_rec (n k : ℕ) (hk : k ≤ n) : T (n + 2) k = T n k + k := by
  rcases Nat.even_or_odd (n + k) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hp1 : (-1 : ℤ) ^ (n + k) = 1 := by
      rw [show n + k = 2 * m by omega, pow_mul]; norm_num
    have hp2 : (-1 : ℤ) ^ (n + 2 + k) = 1 := by
      rw [show n + 2 + k = 2 * (m + 1) by omega, pow_mul]; norm_num
    have hc : (n : ℤ) + k = 2 * m := by exact_mod_cast (show n + k = 2 * m by omega)
    rw [T_val n k ((k : ℤ) * m) (by rw [hp1]; linear_combination 2 * (k : ℤ) * hc),
      T_val (n + 2) k ((k : ℤ) * (m + 1))
        (by rw [hp2]; push_cast; linear_combination 2 * (k : ℤ) * hc)]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    ring
  · have hp1 : (-1 : ℤ) ^ (n + k) = -1 := by
      rw [hm, pow_succ, pow_mul]; norm_num
    have hp2 : (-1 : ℤ) ^ (n + 2 + k) = -1 := by
      rw [show n + 2 + k = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    have hc : (n : ℤ) + k = 2 * m + 1 := by exact_mod_cast hm
    have hkm : (k : ℤ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
    have hk0 : (0 : ℤ) ≤ k := by positivity
    rw [T_val n k ((k : ℤ) * (k - m - 1)) (by rw [hp1]; linear_combination (-2) * (k : ℤ) * hc),
      T_val (n + 2) k ((k : ℤ) * (k - m - 2))
        (by rw [hp2]; push_cast; linear_combination (-2) * (k : ℤ) * hc)]
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk0 (by linarith)),
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk0 (by linarith))]
    ring

lemma gauss (n : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℤ) = (n : ℤ) * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

lemma T_top1 (n : ℕ) : T (n + 2) (n + 1) = (n : ℤ) + 1 := by
  have hp : (-1 : ℤ) ^ (n + 2 + (n + 1)) = -1 := by
    rw [show n + 2 + (n + 1) = 2 * (n + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
  rw [T_val (n + 2) (n + 1) (-((n : ℤ) + 1)) (by rw [hp]; push_cast; ring)]
  rw [abs_neg, abs_of_nonneg (by positivity)]

lemma T_top2 (n : ℕ) : T (n + 2) (n + 2) = ((n : ℤ) + 2) ^ 2 := by
  have hp : (-1 : ℤ) ^ (n + 2 + (n + 2)) = 1 := by
    rw [show n + 2 + (n + 2) = 2 * (n + 2) by omega, pow_mul]; norm_num
  rw [T_val (n + 2) (n + 2) (((n : ℤ) + 2) ^ 2) (by rw [hp]; push_cast; ring)]
  rw [abs_of_nonneg (by positivity)]

lemma row_rec (n : ℕ) :
    rowSum (n + 2) = rowSum n + ∑ k ∈ Finset.Icc 1 n, (k : ℤ) + ((n : ℤ) + 1) + ((n : ℤ) + 2) ^ 2 := by
  unfold rowSum
  rw [show n + 2 = n + 1 + 1 from rfl, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega)]
  rw [show n + 1 + 1 = n + 2 from rfl, T_top1, T_top2]
  have hs : ∑ k ∈ Finset.Icc 1 n, T (n + 2) k = ∑ k ∈ Finset.Icc 1 n, (T n k + (k : ℤ)) :=
    Finset.sum_congr rfl (fun k hk => T_rec n k (Finset.mem_Icc.mp hk).2)
  rw [hs, Finset.sum_add_distrib]

lemma A_rec (n : ℕ) : ∃ t : ℕ, 2 * t = (n + 2) * (3 * n + 5) ∧ A002717 (n + 2) = A002717 n + t := by
  have hev : 2 ∣ (n + 2) * (3 * n + 5) := by
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Dvd.dvd.mul_right ⟨j + 1, by omega⟩ _
    · exact Dvd.dvd.mul_left ⟨3 * j + 4, by omega⟩ _
  obtain ⟨t, ht⟩ := hev
  refine ⟨t, ht.symm, ?_⟩
  unfold A002717
  have h8 : (n + 2) * (n + 2 + 2) * (2 * (n + 2) + 1) = n * (n + 2) * (2 * n + 1) + t * 8 := by
    nlinarith [ht]
  rw [h8, Nat.add_mul_div_right _ _ (by norm_num)]

end OMAa095800

open OMAa095800 in
theorem OMA.solution : type_of% @OMA.S_oeis_a095800.main := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | n
    · omega
    · decide
    · decide
    · obtain ⟨t, ht, hA⟩ := A_rec (n + 1)
      rw [row_rec, ih (n + 1) (by omega) (by omega), hA]
      have hg := gauss (n + 1)
      have htz : 2 * (t : ℤ) = ((n + 1 : ℕ) + 2) * (3 * ((n + 1 : ℕ) : ℤ) + 5) := by
        exact_mod_cast ht
      have h2 : 2 * (∑ k ∈ Finset.Icc 1 (n + 1), (k : ℤ) + (((n + 1 : ℕ) : ℤ) + 1)
          + (((n + 1 : ℕ) : ℤ) + 2) ^ 2) = 2 * (t : ℤ) := by
        linear_combination hg - htz
      have h3 := mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2
      push_cast at h3 ⊢
      linarith
