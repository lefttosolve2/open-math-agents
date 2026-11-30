import OMAStatements.S_arxiv_2608_15219
import Mathlib

open OMA.S_arxiv_2608_15219 Finset

namespace OMA.P_arxiv_2608_15219

lemma qPoch_succ (q : ℂ) (n : ℕ) : qPoch q (n + 1) = qPoch q n * (1 - q ^ (n + 1)) := by
  simp [qPoch, Finset.prod_range_succ]

lemma qPoch_zero (q : ℂ) : qPoch q 0 = 1 := by simp [qPoch]

lemma qPoch_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : qPoch q n ≠ 0 := by
  unfold qPoch
  rw [Finset.prod_ne_zero_iff]
  intro j _ h
  have h1 : q ^ (j + 1) = 1 := by linear_combination -h
  have h2 : ‖q ^ (j + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

lemma qbinom_of_lt {q : ℂ} {n k : ℕ} (h : n < k) : qbinom q n k = 0 := by
  simp [qbinom, show ¬ k ≤ n by omega]

lemma qbinom_zero_right {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : qbinom q n 0 = 1 := by
  simp [qbinom, qPoch_zero, qPoch_ne_zero hq]

lemma qbinom_self {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : qbinom q n n = 1 := by
  simp [qbinom, qPoch_zero, qPoch_ne_zero hq]

lemma qbinom_zero_succ {q : ℂ} (k : ℕ) : qbinom q 0 (k + 1) = 0 := qbinom_of_lt (by omega)

lemma qbinom_pascal {q : ℂ} (hq : ‖q‖ < 1) (n j : ℕ) :
    qbinom q (n + 1) (j + 1) = q ^ (n - j) * qbinom q n j + qbinom q n (j + 1) := by
  rcases lt_trichotomy j n with h | rfl | h
  · obtain ⟨s, rfl⟩ : ∃ s, n = j + s + 1 := ⟨n - j - 1, by omega⟩
    have e1 : j + s + 1 - j = s + 1 := by omega
    have e2 : j + s + 1 + 1 - (j + 1) = s + 1 := by omega
    have e3 : j + s + 1 - (j + 1) = s := by omega
    simp only [qbinom, show j + 1 ≤ j + s + 1 + 1 by omega, show j ≤ j + s + 1 by omega,
      show j + 1 ≤ j + s + 1 by omega, if_true, e1, e2, e3]
    have hj := qPoch_ne_zero hq j
    have hs := qPoch_ne_zero hq s
    have hj1 := qPoch_ne_zero hq (j + 1)
    have hs1 := qPoch_ne_zero hq (s + 1)
    rw [qPoch_succ q j] at hj1 ⊢
    rw [qPoch_succ q s] at hs1 ⊢
    rw [qPoch_succ q (j + s + 1)]
    have hj1' : (1 - q ^ (j + 1)) ≠ 0 := right_ne_zero_of_mul hj1
    have hs1' : (1 - q ^ (s + 1)) ≠ 0 := right_ne_zero_of_mul hs1
    field_simp
    ring
  · rw [qbinom_self hq, qbinom_self hq, qbinom_of_lt (by omega)]
    simp
  · rw [qbinom_of_lt (by omega), qbinom_of_lt h, qbinom_of_lt (by omega)]
    simp

lemma vandermonde {q : ℂ} (hq : ‖q‖ < 1) (A : ℕ) : ∀ B m : ℕ,
    qbinom q (A + B) m =
      ∑ k ∈ range (m + 1), q ^ ((A - k) * (m - k)) * qbinom q A k * qbinom q B (m - k) := by
  intro B
  induction B with
  | zero =>
    intro m
    rw [Finset.sum_eq_single m]
    · simp [qbinom_zero_right hq]
    · intro k hk hne
      have : k < m := by simp at hk; omega
      obtain ⟨t, ht⟩ : ∃ t, m - k = t + 1 := ⟨m - k - 1, by omega⟩
      rw [ht, qbinom_zero_succ]; simp
    · intro h; simp at h
  | succ B ih =>
    intro m
    cases m with
    | zero => simp [qbinom_zero_right hq]
    | succ m =>
      rw [show A + (B + 1) = (A + B) + 1 by ring, qbinom_pascal hq, ih m, ih (m + 1)]
      rw [Finset.sum_range_succ (fun k => q ^ ((A - k) * (m + 1 - k)) * qbinom q A k *
          qbinom q (B + 1) (m + 1 - k)),
        Finset.sum_range_succ (fun k => q ^ ((A - k) * (m + 1 - k)) * qbinom q A k *
          qbinom q B (m + 1 - k))]
      simp only [Nat.sub_self, mul_zero, pow_zero, one_mul, qbinom_zero_right hq, mul_one]
      rw [Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k ≤ m := by simp at hk; omega
      rw [show m + 1 - k = (m - k) + 1 by omega, qbinom_pascal hq]
      by_cases hA : k ≤ A
      · by_cases hB : m - k ≤ B
        · have : q ^ (A + B - m) * (q ^ ((A - k) * (m - k)) * qbinom q A k * qbinom q B (m - k))
              = q ^ ((A - k) * (m - k + 1)) * qbinom q A k * (q ^ (B - (m - k)) * qbinom q B (m - k)) := by
            have he : A + B - m + (A - k) * (m - k) = (A - k) * (m - k + 1) + (B - (m - k)) := by
              obtain ⟨a, rfl⟩ : ∃ a, A = k + a := ⟨A - k, by omega⟩
              obtain ⟨b, rfl⟩ : ∃ b, m = k + b := ⟨m - k, by omega⟩
              obtain ⟨c, rfl⟩ : ∃ c, B = b + c := ⟨B - b, by omega⟩
              simp only [show k + a + (b + c) - (k + b) = a + c by omega,
                show k + a - k = a by omega, show k + b - k = b by omega,
                show b + c - b = c by omega]
              ring
            calc _ = q ^ (A + B - m + (A - k) * (m - k)) * qbinom q A k * qbinom q B (m - k) := by
                    rw [pow_add]; ring
              _ = _ := by rw [he, pow_add]; ring
          rw [this]; ring
        · rw [qbinom_of_lt (show B < m - k by omega)]; simp
      · rw [qbinom_of_lt (show A < k by omega)]; simp

end OMA.P_arxiv_2608_15219

open OMA.P_arxiv_2608_15219
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15219.main := by
  intro q hq r
  set F : ℕ → ℕ → ℂ := fun i j => q ^ ((i : ℤ) ^ 2 + (j : ℤ) ^ 2 + (r : ℤ) ^ 2 + i * j - i * r) *
    qbinom q r i * qbinom q r j with hF
  have hRHS : ∑ m ∈ range (2 * r + 1), q ^ ((r : ℤ) ^ 2 - r * m + (m : ℤ) ^ 2) * qbinom q (2 * r) m
      = ∑ m ∈ range (2 * r + 1), ∑ k ∈ range (m + 1), F k (m - k) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [show 2 * r = r + r by ring, vandermonde hq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := by simp at hk; omega
    simp only [hF]
    by_cases h1 : k ≤ r
    · by_cases h2 : m - k ≤ r
      · have hle : r * m ≤ r * r + m * m := by nlinarith
        have e1 : ((r : ℤ) ^ 2 - r * m + (m : ℤ) ^ 2) = ((r * r + m * m - r * m : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle]; push_cast; ring
        have e2 : ((k : ℤ) ^ 2 + ((m - k : ℕ) : ℤ) ^ 2 + (r : ℤ) ^ 2 + k * ((m - k : ℕ) : ℤ) - k * r)
            = ((r * r + m * m - r * m + (r - k) * (m - k) : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hle, Nat.cast_sub h1, Nat.cast_sub hkm]; ring
        rw [e1, e2, zpow_natCast, zpow_natCast, pow_add]; ring
      · rw [qbinom_of_lt (show r < m - k by omega)]; simp
    · rw [qbinom_of_lt (show r < k by omega)]; simp
  show ∑ n1 ∈ range (r + 1), ∑ n2 ∈ range (r + 1), F n1 n2 = _
  rw [hRHS, ← Finset.sum_product', Finset.sum_sigma']
  apply Finset.sum_bij_ne_zero (fun x _ _ => (⟨x.1 + x.2, x.1⟩ : (_ : ℕ) × ℕ))
  · intro x hx _
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · intro x _ _ y _ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    ext <;> omega
  · intro b hb hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hb
    have h1 : b.2 ≤ r := by
      by_contra hc
      apply hne; simp only [hF]; rw [qbinom_of_lt (show r < b.2 by omega)]; simp
    have h2 : b.1 - b.2 ≤ r := by
      by_contra hc
      apply hne; simp only [hF]; rw [qbinom_of_lt (show r < b.1 - b.2 by omega)]; simp
    refine ⟨(b.2, b.1 - b.2), ?_, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]; omega
    · simpa using hne
    · obtain ⟨m, k⟩ := b
      simp only at hb ⊢
      congr 1; omega
  · intro x _ _
    simp only [Nat.add_sub_cancel_left]
