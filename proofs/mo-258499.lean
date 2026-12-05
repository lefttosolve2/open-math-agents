import OMAStatements.S_mo_258499
import Mathlib
open OMA.S_mo_258499 in
theorem OMA.solution : type_of% @OMA.S_mo_258499.main := by
  have B0 : ∀ (m : ℕ) (p : ℝ), ∑ j ∈ Finset.range (m + 1), binomialMass m j p = 1 := by
    intro m p
    have h := (add_pow p (1 - p) m).symm
    rw [show p + (1 - p) = 1 by ring, one_pow] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    unfold binomialMass; ring
  have B1 : ∀ (m : ℕ) (p : ℝ),
      ∑ j ∈ Finset.range (m + 1), (j : ℝ) * binomialMass m j p = m * p := by
    intro m p
    rcases m with _ | m
    · simp
    · rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have h : ∀ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) * binomialMass (m + 1) (j + 1) p =
          ((m + 1 : ℕ) : ℝ) * p * binomialMass m j p := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        unfold binomialMass
        have hc : ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
          have hn : (j + 1) * (m + 1).choose (j + 1) = (m + 1) * m.choose j := by
            rw [mul_comm]; exact (Nat.add_one_mul_choose_eq m j).symm
          exact_mod_cast hn
        rw [show m + 1 - (j + 1) = m - j by omega, pow_succ]
        linear_combination (p ^ j * p * (1 - p) ^ (m - j)) * hc
      rw [Finset.sum_congr rfl h, ← Finset.mul_sum, B0]
      push_cast; ring
  have hloss : ∀ r x : ℝ, 0 ≤ x → x ≤ 1 → coinLoss r x = r + x * (1 - 2 * r) := by
    intro r x h0 h1
    unfold coinLoss
    rw [abs_of_nonpos (by linarith), abs_of_nonneg h0]; ring
  -- expectations of linear functions
  have hE : ∀ (n k : ℕ) (p q : ℝ) (c a b : ℝ), k ≤ n →
      trainingExpectation n k p q (fun j l => c + a * j + b * l) =
        c + a * (k * p) + b * ((n - k : ℕ) * q) := by
    intro n k p q c a b _
    unfold trainingExpectation
    have e : ∀ j l, binomialMass k j p * binomialMass (n - k) l q * (c + a * j + b * l) =
        c * (binomialMass k j p * binomialMass (n - k) l q) +
        a * ((j * binomialMass k j p) * binomialMass (n - k) l q) +
        b * (binomialMass k j p * (l * binomialMass (n - k) l q)) := by intro j l; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, B0, B1]
    ring
  have hpool : ∀ (n k : ℕ) (p q z : ℝ), 0 < k → k < n →
      pooledRisk n k p q z = (z * p + (1 - z) * q) +
        ((k * p + (n - k : ℕ) * q) / n) * (1 - 2 * (z * p + (1 - z) * q)) := by
    intro n k p q z hk hkn
    have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    unfold pooledRisk
    have : trainingExpectation n k p q (fun j l =>
        coinLoss (z * p + (1 - z) * q) (((j + l : ℕ) : ℝ) / n)) =
        trainingExpectation n k p q (fun j l => (z * p + (1 - z) * q) +
          ((1 - 2 * (z * p + (1 - z) * q)) / n) * j +
          ((1 - 2 * (z * p + (1 - z) * q)) / n) * l) := by
      unfold trainingExpectation
      apply Finset.sum_congr rfl; intro j hj
      apply Finset.sum_congr rfl; intro l hl
      have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hl' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      have hjl : ((j + l : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega)
      have hx : ((j + l : ℕ) : ℝ) / n ≤ 1 := by rw [div_le_one hn]; exact hjl
      beta_reduce
      rw [hloss _ _ (by positivity) hx]
      push_cast
      field_simp
      ring
    rw [this, hE n k p q _ _ _ hkn.le]
    field_simp
    ring
  have hsel : ∀ (n k : ℕ) (p q z : ℝ), 0 < k → k < n →
      selectorRisk n k p q z = z * (p + p * (1 - 2 * p)) + (1 - z) * (q + q * (1 - 2 * q)) := by
    intro n k p q z hk hkn
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
    unfold selectorRisk
    have : trainingExpectation n k p q (fun j l =>
        z * coinLoss p ((j : ℝ) / k) + (1 - z) * coinLoss q ((l : ℝ) / (n - k : ℕ))) =
        trainingExpectation n k p q (fun j l => (z * p + (1 - z) * q) +
          (z * (1 - 2 * p) / k) * j + ((1 - z) * (1 - 2 * q) / (n - k : ℕ)) * l) := by
      unfold trainingExpectation
      apply Finset.sum_congr rfl; intro j hj
      apply Finset.sum_congr rfl; intro l hl
      have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hl' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      have hj2 : (j : ℝ) ≤ k := by exact_mod_cast hj'
      have hl2 : (l : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hl'
      have hx1 : (j : ℝ) / k ≤ 1 := by rw [div_le_one hk']; exact hj2
      have hx2 : (l : ℝ) / ((n - k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one hnk]; exact hl2
      beta_reduce
      rw [hloss _ _ (by positivity) hx1, hloss _ _ (by positivity) hx2]
      field_simp
      ring
    rw [this, hE n k p q _ _ _ hkn.le]
    field_simp
    ring
  have hdiff : ∀ (n k : ℕ) (p q z : ℝ), 0 < k → k < n →
      pooledRisk n k p q z - selectorRisk n k p q z =
        2 * z * (1 - z) * (p - q) ^ 2 +
          ((k : ℝ) / n - z) * (p - q) * (1 - 2 * (z * p + (1 - z) * q)) := by
    intro n k p q z hk hkn
    have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hkn.le]
    rw [hpool n k p q z hk hkn, hsel n k p q z hk hkn, hcast]
    field_simp
    ring
  refine ⟨fun n k hk hkn p q z _ _ _ => hdiff n k p q z hk hkn, fun n k hk hkn => ⟨?_, ?_⟩⟩
  · have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
    constructor
    · rintro ⟨p, _, q, _, hlt⟩ h2
      have hd := hdiff n k p q (1 / 2) hk hkn
      have hc : (k : ℝ) / n - 1 / 2 = 0 := by
        have : (2 * k : ℝ) = n := by exact_mod_cast h2
        field_simp; linarith
      rw [hc] at hd
      nlinarith [sq_nonneg (p - q)]
    · intro h2
      set c := (k : ℝ) / n - 1 / 2 with hcdef
      have hc0 : c ≠ 0 := by
        intro h0
        apply h2
        have : (2 * k : ℝ) = n := by
          rw [hcdef] at h0; field_simp at h0; linarith
        exact_mod_cast this
      have hcl : c < 1 / 2 := by
        rw [hcdef]; have : (k : ℝ) / n < 1 := (div_lt_one hn).2 hkn'; linarith
      have hcg : -1 / 2 < c := by
        rw [hcdef]; have : 0 < (k : ℝ) / n := div_pos hkr hn; linarith
      rcases lt_or_gt_of_ne hc0 with hneg | hpos
      · refine ⟨-c, ⟨by linarith, by linarith⟩, 0, ⟨le_rfl, by norm_num⟩, ?_⟩
        have hd := hdiff n k (-c) 0 (1 / 2) hk hkn
        rw [← hcdef] at hd
        have e : pooledRisk n k (-c) 0 (1 / 2) - selectorRisk n k (-c) 0 (1 / 2) =
            -(c ^ 2 * (1 / 2 + c)) := by rw [hd]; ring
        have : 0 < c ^ 2 * (1 / 2 + c) := mul_pos (by positivity) (by linarith)
        linarith
      · refine ⟨1, ⟨by norm_num, le_rfl⟩, 1 - c, ⟨by linarith, by linarith⟩, ?_⟩
        have hd := hdiff n k 1 (1 - c) (1 / 2) hk hkn
        rw [← hcdef] at hd
        have e : pooledRisk n k 1 (1 - c) (1 / 2) - selectorRisk n k 1 (1 - c) (1 / 2) =
            -(c ^ 2 * (1 / 2 - c)) := by rw [hd]; ring
        have : 0 < c ^ 2 * (1 / 2 - c) := mul_pos (by positivity) (by linarith)
        linarith
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, 0, ⟨le_rfl, by norm_num⟩, ?_⟩
    have hd := hdiff n k 1 0 (1 / 2) hk hkn
    nlinarith
