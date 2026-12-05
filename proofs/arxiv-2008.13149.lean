import OMAStatements.S_arxiv_2008_13149
import Mathlib

namespace OMA.H2008

noncomputable def q (m : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / 2 ^ m)

lemma q_ne (m : ℕ) : q m ≠ 0 := Complex.exp_ne_zero _

lemma q_sq (m : ℕ) : q (m + 1) ^ 2 = q m := by
  unfold q
  rw [← Complex.exp_nat_mul]
  congr 1
  rw [pow_succ]
  push_cast
  field_simp

lemma q_pow (m : ℕ) : q m ^ (2 ^ m) = -1 := by
  unfold q
  rw [← Complex.exp_nat_mul]
  have h : ((2 ^ m : ℕ) : ℂ) * (Real.pi * Complex.I / 2 ^ m) = Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [h, Complex.exp_pi_mul_I]

lemma om_pow (m k : ℕ) : (q m ^ (2 * k + 1)) ^ (2 ^ m) = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, q_pow]
  exact Odd.neg_one_pow ⟨k, rfl⟩

lemma ne_aux {N : ℕ} (hN : Even N) {w z : ℂ} (hw : w ^ N = -1) (hz : z ^ N ≠ -1) :
    1 - w * z ≠ 0 ∧ 1 + w * z ≠ 0 := by
  constructor
  · intro h
    have h1 : w * z = 1 := by linear_combination -h
    have h2 : (w * z) ^ N = 1 := by rw [h1, one_pow]
    rw [mul_pow, hw] at h2
    exact hz (by linear_combination -h2)
  · intro h
    have h1 : w * z = -1 := by linear_combination h
    have h2 : (w * z) ^ N = 1 := by rw [h1, hN.neg_one_pow]
    rw [mul_pow, hw] at h2
    exact hz (by linear_combination -h2)

lemma geom_aux (w : ℂ) (K : ℕ) :
    (1 + w) * ∑ j ∈ Finset.range K, w ^ (2 * j) = ∑ j ∈ Finset.range (2 * K), w ^ j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih, show 2 * (K + 1) = 2 * K + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

lemma pair_aux (w v z P : ℂ) (hv : w * v = 1)
    (h1 : 1 - w * z ≠ 0) (h2 : 1 + w * z ≠ 0) (h3 : 1 - v * z ≠ 0) (h4 : 1 + v * z ≠ 0) :
    (1 + P) / ((1 - w * z) * (1 - v * z)) + (1 + P) / ((1 - (-v) * z) * (1 - (-w) * z)) =
      2 * (1 + z ^ 2) * ((1 + P) / ((1 - w ^ 2 * z ^ 2) * (1 - v ^ 2 * z ^ 2))) := by
  have h3' : 1 - (-v) * z ≠ 0 := by rwa [neg_mul, sub_neg_eq_add]
  have h4' : 1 - (-w) * z ≠ 0 := by rwa [neg_mul, sub_neg_eq_add]
  have h5 : 1 - w ^ 2 * z ^ 2 ≠ 0 := by
    rw [show 1 - w ^ 2 * z ^ 2 = (1 - w * z) * (1 + w * z) by ring]
    exact mul_ne_zero h1 h2
  have h6 : 1 - v ^ 2 * z ^ 2 ≠ 0 := by
    rw [show 1 - v ^ 2 * z ^ 2 = (1 - v * z) * (1 + v * z) by ring]
    exact mul_ne_zero h3 h4
  rw [div_add_div _ _ (mul_ne_zero h1 h3) (mul_ne_zero h3' h4'), ← mul_div_assoc,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 h3) (mul_ne_zero h3' h4')) (mul_ne_zero h5 h6)]
  linear_combination (2 * z ^ 2 * (1 + P) * ((1 - w ^ 2 * z ^ 2) * (1 - v ^ 2 * z ^ 2))) * hv

lemma pair2 (m k : ℕ) (hk : k < 2 ^ m) (z : ℂ) (hz : z ^ (2 ^ (m + 1 + 1)) ≠ -1) :
    (1 + z ^ (2 ^ (m + 1 + 1))) /
        ((1 - q (m + 1 + 1) ^ (2 * k + 1) * z) * (1 - (q (m + 1 + 1) ^ (2 * k + 1))⁻¹ * z)) +
      (1 + z ^ (2 ^ (m + 1 + 1))) /
        ((1 - q (m + 1 + 1) ^ (2 * (2 ^ m + (2 ^ m - 1 - k)) + 1) * z) *
          (1 - (q (m + 1 + 1) ^ (2 * (2 ^ m + (2 ^ m - 1 - k)) + 1))⁻¹ * z)) =
      2 * (1 + z ^ 2) * ((1 + (z ^ 2) ^ (2 ^ (m + 1))) /
        ((1 - q (m + 1) ^ (2 * k + 1) * z ^ 2) * (1 - (q (m + 1) ^ (2 * k + 1))⁻¹ * z ^ 2))) := by
  have hw0 : q (m + 1 + 1) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ (q_ne _)
  have hwN := om_pow (m + 1 + 1) k
  have h4 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by ring
  have hw' : q (m + 1 + 1) ^ (2 * (2 ^ m + (2 ^ m - 1 - k)) + 1) =
      -(q (m + 1 + 1) ^ (2 * k + 1))⁻¹ := by
    have h5 : q (m + 1 + 1) ^ (2 * (2 ^ m + (2 ^ m - 1 - k)) + 1) *
        q (m + 1 + 1) ^ (2 * k + 1) = -1 := by
      rw [← pow_add, show 2 * (2 ^ m + (2 ^ m - 1 - k)) + 1 + (2 * k + 1) = 2 ^ (m + 1 + 1) by omega]
      exact q_pow (m + 1 + 1)
    rw [eq_div_of_mul_eq hw0 h5, neg_div, one_div]
  have hq1 : q (m + 1) ^ (2 * k + 1) = (q (m + 1 + 1) ^ (2 * k + 1)) ^ 2 := by
    rw [← q_sq (m + 1), ← pow_mul, ← pow_mul, mul_comm]
  have e1 : (z ^ 2) ^ (2 ^ (m + 1)) = z ^ (2 ^ (m + 1 + 1)) := by rw [← pow_mul, ← pow_succ']
  have hE : Even (2 ^ (m + 1 + 1)) := ⟨2 ^ (m + 1), by ring⟩
  generalize q (m + 1 + 1) ^ (2 * k + 1) = w at hw0 hwN hw' hq1 ⊢
  obtain ⟨h1, h2⟩ := ne_aux hE hwN hz
  have hwiN : (w⁻¹) ^ (2 ^ (m + 1 + 1)) = -1 := by rw [inv_pow, hwN]; norm_num
  obtain ⟨h3, h4'⟩ := ne_aux hE hwiN hz
  rw [hw', hq1, e1, inv_neg, inv_inv, ← inv_pow]
  exact pair_aux w w⁻¹ z _ (mul_inv_cancel₀ hw0) h1 h2 h3 h4'

lemma key (m : ℕ) : ∀ z : ℂ, z ^ (2 ^ (m + 1)) ≠ -1 →
    ∑ k ∈ Finset.range (2 ^ m), (1 + z ^ (2 ^ (m + 1))) /
      ((1 - q (m + 1) ^ (2 * k + 1) * z) * (1 - (q (m + 1) ^ (2 * k + 1))⁻¹ * z)) =
    2 ^ m * ∑ j ∈ Finset.range (2 ^ m), z ^ (2 * j) := by
  induction m with
  | zero =>
    intro z hz
    have hq : q 1 ^ 2 = -1 := by simpa using q_pow 1
    have hinv : (q 1)⁻¹ = -q 1 := inv_eq_of_mul_eq_one_right (by linear_combination (-1) * hq)
    have hD : (1 - q 1 * z) * (1 - (q 1)⁻¹ * z) = 1 + z ^ 2 := by
      rw [hinv]
      linear_combination (-z ^ 2) * hq
    simp only [pow_zero, Finset.sum_range_one, mul_zero, zero_add, pow_one, one_mul] at hz ⊢
    rw [hD]
    exact div_self (fun h => hz (by linear_combination h))
  | succ m ih =>
    intro z hz
    have hz2 : (z ^ 2) ^ (2 ^ (m + 1)) ≠ -1 := by rwa [← pow_mul, ← pow_succ']
    have IH := ih (z ^ 2) hz2
    have hsplit : ∀ f : ℕ → ℂ, ∑ k ∈ Finset.range (2 ^ (m + 1)), f k =
        ∑ k ∈ Finset.range (2 ^ m), (f k + f (2 ^ m + (2 ^ m - 1 - k))) := by
      intro f
      rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by ring, Finset.sum_range_add, Finset.sum_add_distrib]
      congr 1
      exact (Finset.sum_range_reflect (fun j => f (2 ^ m + j)) (2 ^ m)).symm
    refine (hsplit _).trans ?_
    refine (Finset.sum_congr rfl fun k hk => pair2 m k (Finset.mem_range.1 hk) z hz).trans ?_
    rw [← Finset.mul_sum, IH]
    have hg := geom_aux (z ^ 2) (2 ^ m)
    have e2 : ∑ j ∈ Finset.range (2 ^ (m + 1)), z ^ (2 * j) =
        ∑ j ∈ Finset.range (2 * 2 ^ m), (z ^ 2) ^ j := by
      rw [pow_succ']
      exact Finset.sum_congr rfl fun j _ => pow_mul z 2 j
    rw [e2, ← hg, pow_succ]
    ring

end OMA.H2008

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13149.main := by
  intro n hn z hz
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨?_, fun hz2 => ?_⟩
  · have h := OMA.H2008.key m z hz
    unfold OMA.H2008.q at h
    rw [h]
    field_simp
  · rw [div_eq_iff (sub_ne_zero.2 (Ne.symm hz2))]
    have h1 := mul_neg_geom_sum (z ^ 2) (2 ^ m)
    rw [← pow_mul, ← pow_succ'] at h1
    rw [← h1, mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (pow_mul z 2 j).symm
