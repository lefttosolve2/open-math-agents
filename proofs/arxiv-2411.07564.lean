import OMAStatements.S_arxiv_2411_07564
import Mathlib

-- Proposition 2.3 and Theorem 3.1 of arXiv:2411.07564. Both Bessel series are (x/2)^m A(z, m) with
-- A(z, m) the sum of z^k / (k! Gamma(m+k+1)), z = (x/2)^2 or -(x/2)^2. Termwise,
-- 1/Gamma(s) = s/Gamma(s+1) (also at the poles in the Mathlib convention) gives
-- A(z, m-1) = m A(z, m) + z A(z, m+1), which is both recursions. Theorem 3.1 is then algebra.

namespace OMA.Proof_arxiv_2411_07564

open Real OMA.S_arxiv_2411_07564

noncomputable def c (z m : ℝ) (k : ℕ) : ℝ := z ^ k * ((k.factorial : ℝ)⁻¹ * (Gamma (m + k + 1))⁻¹)

lemma inv_gamma (s : ℝ) : (Gamma s)⁻¹ = s * (Gamma (s + 1))⁻¹ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Gamma_zero]
  · rw [Gamma_add_one hs]
    rcases eq_or_ne (Gamma s) 0 with h | h
    · simp [h]
    · field_simp

lemma c_succ (z m : ℝ) (k : ℕ) :
    c z m k * z = c z m (k + 1) * (((k : ℝ) + 1) * (m + k + 1)) := by
  unfold c
  rw [inv_gamma (m + k + 1), Nat.factorial_succ]
  have e : m + ((k + 1 : ℕ) : ℝ) + 1 = m + k + 1 + 1 := by push_cast; ring
  rw [e]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma summable_c (z m : ℝ) : Summable (c z m) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * |z|) + Nat.ceil |m|)] with n hn
  have h1 : 2 * |z| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ _).trans hn)
  have h2 : |m| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_left _ _).trans hn)
  have h3 : 1 ≤ m + n + 1 := by linarith [neg_abs_le m]
  have h := congrArg abs (c_succ z m n)
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (m + n + 1))] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have ha := abs_nonneg (c z m n)
  have hb := abs_nonneg (c z m (n + 1))
  have h4 : |c z m (n + 1)| * ((n : ℝ) + 1) ≤ |c z m (n + 1)| * (((n : ℝ) + 1) * (m + n + 1)) := by
    apply mul_le_mul_of_nonneg_left _ hb
    nlinarith
  have h5 : |c z m n| * |z| ≤ |c z m n| * (((n : ℝ) + 1) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have h6 : |c z m (n + 1)| * ((n : ℝ) + 1) ≤ (1 / 2 * |c z m n|) * ((n : ℝ) + 1) := by linarith
  exact le_of_mul_le_mul_right h6 (by positivity)

noncomputable def A (z m : ℝ) : ℝ := ∑' k, c z m k

lemma A_rec (z m : ℝ) : A z (m - 1) = m * A z m + z * A z (m + 1) := by
  have h0 : c z (m - 1) 0 = m * c z m 0 := by
    unfold c
    have := inv_gamma m
    simp only [Nat.cast_zero, add_zero, sub_add_cancel, pow_zero, one_mul, Nat.factorial_zero,
      Nat.cast_one, inv_one]
    exact this
  have hk : ∀ k : ℕ, c z (m - 1) (k + 1) = m * c z m (k + 1) + z * c z (m + 1) k := by
    intro k
    unfold c
    have e1 : m - 1 + ((k + 1 : ℕ) : ℝ) + 1 = m + k + 1 := by push_cast; ring
    have e2 : m + ((k + 1 : ℕ) : ℝ) + 1 = m + k + 1 + 1 := by push_cast; ring
    have e3 : m + 1 + (k : ℝ) + 1 = m + k + 1 + 1 := by ring
    rw [e1, e2, e3, inv_gamma (m + k + 1), Nat.factorial_succ]
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have s1 := summable_c z m
  have s2 := summable_c z (m + 1)
  have s1' : Summable (fun k => c z m (k + 1)) := (summable_nat_add_iff 1).2 s1
  unfold A
  rw [(summable_c z (m - 1)).tsum_eq_zero_add, s1.tsum_eq_zero_add, tsum_congr hk,
    (s1'.mul_left m).tsum_add (s2.mul_left z), tsum_mul_left, tsum_mul_left, h0]
  ring

lemma I_eq (m x : ℝ) : besselI m x = (x / 2) ^ m * A ((x / 2) ^ 2) m := by
  unfold besselI A c
  congr 1
  refine tsum_congr fun k => ?_
  rw [pow_mul, one_div, mul_inv, mul_comm]

lemma J_eq (m x : ℝ) : besselJ m x = (x / 2) ^ m * A (-(x / 2) ^ 2) m := by
  unfold besselJ A c
  congr 1
  refine tsum_congr fun k => ?_
  rw [pow_mul, neg_pow ((x / 2) ^ 2), div_eq_mul_inv, mul_inv]
  ring

theorem recJ (m x : ℝ) (hx : 0 < x) :
    besselJ (m + 1) x = 2 * m / x * besselJ m x - besselJ (m - 1) x := by
  have ht : 0 < x / 2 := by positivity
  rw [J_eq, J_eq, J_eq, rpow_add_one ht.ne', rpow_sub_one ht.ne', A_rec]
  field_simp
  ring

theorem recI (m x : ℝ) (hx : 0 < x) :
    besselI (m + 1) x = -(2 * m / x) * besselI m x + besselI (m - 1) x := by
  have ht : 0 < x / 2 := by positivity
  rw [I_eq, I_eq, I_eq, rpow_add_one ht.ne', rpow_sub_one ht.ne', A_rec]
  field_simp
  ring

end OMA.Proof_arxiv_2411_07564

open OMA.S_arxiv_2411_07564 OMA.Proof_arxiv_2411_07564 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_07564.main := by
  intro m x hx
  have hJ := recJ m x hx
  have hI := recI m x hx
  have hJ' := recJ (m - 1) x hx
  have hI' := recI (m - 1) x hx
  rw [sub_add_cancel] at hJ' hI'
  have e2 : besselI (m - 1 - 1) x = besselI m x + 2 * (m - 1) / x * besselI (m - 1) x := by
    rw [hI']; ring
  have e3 : besselJ (m - 1 - 1) x = 2 * (m - 1) / x * besselJ (m - 1) x - besselJ m x := by
    rw [hJ']; ring
  refine ⟨hJ, hI, fun h => ?_, fun h => ?_⟩
  · unfold W F
    rw [add_sub_cancel_right, hJ, hI, e2, e3]
    field_simp
    ring
  · have e4 : besselI (m - 1) x = besselI (m + 1) x + 2 * m / x * besselI m x := by
      rw [hI]; ring
    have e5 : besselJ (m - 1) x = 2 * m / x * besselJ m x - besselJ (m + 1) x := by
      rw [hJ]; ring
    unfold W G
    rw [add_sub_cancel_right, e2, e3, e4, e5]
    field_simp
    ring
