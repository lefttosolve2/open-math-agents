import OMAStatements.S_oeis_a355585

open scoped BigOperators
open OMA.S_oeis_a355585

namespace OeisA355585Proof

/-! ### Part 1: Three-term Legendre recurrence for `legendre7` via Zeilberger telescoping -/

private lemma choose_pair_rat (a j : ℕ) (h : j ≤ a) :
    ((Nat.choose (2 * j) j : ℚ) * (Nat.choose (a + j) (a - j) : ℚ)) =
      ((a + j).factorial : ℚ) / (((a - j).factorial : ℚ) * (j.factorial : ℚ) ^ 2) := by
  have h1 : Nat.choose (2 * j) j * j.factorial * j.factorial = (2 * j).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    have hsub : 2 * j - j = j := by omega
    rw [hsub] at this
    exact this
  have h2 : Nat.choose (a + j) (a - j) * (a - j).factorial * (2 * j).factorial =
      (a + j).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show a - j ≤ a + j by omega)
    have hsub : a + j - (a - j) = 2 * j := by omega
    rw [hsub] at this
    exact this
  have h1Q : (Nat.choose (2 * j) j : ℚ) * (j.factorial : ℚ) * (j.factorial : ℚ) =
      ((2 * j).factorial : ℚ) := by exact_mod_cast h1
  have h2Q : (Nat.choose (a + j) (a - j) : ℚ) * ((a - j).factorial : ℚ) * ((2 * j).factorial : ℚ) =
      ((a + j).factorial : ℚ) := by exact_mod_cast h2
  have hne1 : ((a - j).factorial : ℚ) ≠ 0 := by positivity
  have hne2 : (j.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hne1, hne2]
  calc (Nat.choose (2 * j) j : ℚ) * (Nat.choose (a + j) (a - j) : ℚ) *
        ((a - j).factorial : ℚ) * (j.factorial : ℚ) ^ 2
      = (Nat.choose (a + j) (a - j) : ℚ) * ((a - j).factorial : ℚ) *
        ((Nat.choose (2 * j) j : ℚ) * (j.factorial : ℚ) * (j.factorial : ℚ)) := by ring
    _ = (Nat.choose (a + j) (a - j) : ℚ) * ((a - j).factorial : ℚ) * ((2 * j).factorial : ℚ) := by
        rw [h1Q]
    _ = ((a + j).factorial : ℚ) := h2Q

private def LTerm (m k : ℕ) : ℤ :=
  if k ≤ m then
    (-1) ^ m * (-4) ^ k * (Nat.choose (2 * k) k : ℤ) * (Nat.choose (m + k) (m - k) : ℤ)
  else 0

private def LCert (m k : ℕ) : ℤ :=
  if 1 ≤ k ∧ k ≤ m + 1 then
    (-1) ^ m * (2 * (2 * (m : ℤ) + 1)) * (-4) ^ k *
      (Nat.choose (2 * (k - 1)) (k - 1) : ℤ) * (Nat.choose (m + k - 1) (m + 1 - k) : ℤ)
  else 0

private lemma legendre7_eq_sum_LTerm (m : ℕ) :
    legendre7 m = ∑ k ∈ Finset.range (m + 1), LTerm m k := by
  unfold legendre7
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [LTerm, hkm, mul_assoc]

private lemma LTerm_telescopes (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : k ≤ m + 1) :
    ((m : ℤ) + 1) * LTerm (m + 1) k - 7 * (2 * (m : ℤ) + 1) * LTerm m k +
      (m : ℤ) * LTerm (m - 1) k = LCert m (k + 1) - LCert m k := by
  suffices hQ : ((m : ℚ) + 1) * (LTerm (m + 1) k : ℚ) -
      7 * (2 * (m : ℚ) + 1) * (LTerm m k : ℚ) + (m : ℚ) * (LTerm (m - 1) k : ℚ) =
      (LCert m (k + 1) : ℚ) - (LCert m k : ℚ) by
    exact_mod_cast hQ
  have hfac : ∀ n : ℕ, ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := fun n => by
    exact_mod_cast Nat.factorial_succ n
  by_cases hk0 : k = 0
  · subst hk0
    have hc0 : ¬ (1 ≤ 0 ∧ 0 ≤ m + 1) := by omega
    have hc1 : 1 ≤ 1 ∧ 1 ≤ m + 1 := by omega
    simp only [LTerm, LCert, Nat.zero_le, hc0, hc1, true_and, false_and, and_self, ↓reduceIte,
      pow_zero, mul_one, Nat.add_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one, zero_add, Nat.sub_self, Nat.add_sub_cancel, pow_one, Nat.cast_zero, sub_zero]
    push_cast
    have hpow : (-1 : ℚ) ^ (m - 1) = -(-1 : ℚ) ^ m := by
      have hm' : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm', pow_succ]
      ring
    simp only [false_and, ↓reduceIte, sub_zero]
    rw [pow_succ, hpow]
    ring
  · have hk1 : 1 ≤ k := by omega
    by_cases hkm1 : k = m + 1
    · subst hkm1
      have hc1 : ¬ (m + 1 ≤ m) := by omega
      have hc2 : ¬ (m + 1 ≤ m - 1) := by omega
      have hc3 : ¬ (1 ≤ m + 2 ∧ m + 2 ≤ m + 1) := by omega
      have hc4 : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := by omega
      simp only [LTerm, LCert, le_refl, hc1, hc2, hc3, hc4, true_and, false_and, and_self,
        ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_sub, Nat.add_sub_cancel,
        Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hpair1 : (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) *
          (Nat.choose (m + 1 + (m + 1)) 0 : ℚ) =
          (((m + 1) + (m + 1)).factorial : ℚ) /
            (((0 : ℕ).factorial : ℚ) * ((m + 1).factorial : ℚ) ^ 2) := by
        simpa [Nat.sub_self] using choose_pair_rat (m + 1) (m + 1) le_rfl
      have hpair2 : (Nat.choose (2 * m) m : ℚ) * (Nat.choose (m + m) 0 : ℚ) =
          ((m + m).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * (m.factorial : ℚ) ^ 2) := by
        simpa [Nat.sub_self] using choose_pair_rat m m le_rfl
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.factorial_zero,
        one_mul] at hpair1 hpair2
      have h2m2 : ((m + 1 + (m + 1)).factorial : ℚ) =
          (2 * (m : ℚ) + 2) * (2 * (m : ℚ) + 1) * ((m + m).factorial : ℚ) := by
        have h1 := hfac (m + m + 1)
        have h2 := hfac (m + m)
        rw [show m + 1 + (m + 1) = (m + m + 1) + 1 by omega, h1, h2]
        push_cast; ring
      have hm1f := hfac m
      have hne : (m.factorial : ℚ) ≠ 0 := by positivity
      have hne1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      rw [hpair1, hpair2, h2m2, hm1f, pow_succ (-1 : ℚ) m]
      field_simp [hne, hne1]
      ring
    · by_cases hkm : k = m
      · subst hkm
        have hc1 : k ≤ k + 1 := by omega
        have hc2 : ¬ (k ≤ k - 1) := by omega
        have hc3 : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 := by omega
        have hc4 : 1 ≤ k ∧ k ≤ k + 1 := by omega
        simp only [LTerm, LCert, hc1, le_refl, hc2, hc3, hc4, true_and, false_and, and_self,
          ↓reduceIte, Nat.cast_zero, mul_zero, add_zero]
        have hp1 := choose_pair_rat (k + 1) k (by omega)
        have hp2 := choose_pair_rat k k le_rfl
        have hp3 : (Nat.choose (2 * k) k : ℚ) * (Nat.choose (k + k) 0 : ℚ) =
            ((k + k).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * (k.factorial : ℚ) ^ 2) := by
          simpa [Nat.sub_self] using choose_pair_rat k k le_rfl
        have hp4 : (Nat.choose (2 * (k - 1)) (k - 1) : ℚ) *
            (Nat.choose (k + (k - 1)) (k - (k - 1)) : ℚ) =
            ((k + (k - 1)).factorial : ℚ) /
              (((k - (k - 1)).factorial : ℚ) * ((k - 1).factorial : ℚ) ^ 2) :=
          choose_pair_rat k (k - 1) (by omega)
        rw [show k + 1 - k = 1 by omega] at hp1
        rw [show k - k = 0 by omega] at hp2
        rw [show k - (k - 1) = 1 by omega] at hp4
        push_cast
        rw [show k + 1 - k = 1 by omega, show k - k = 0 by omega,
          show k + (k + 1) - 1 = k + k by omega, show k + k - 1 = k + (k - 1) by omega,
          mul_zero, add_zero]
        calc ((k : ℚ) + 1) * ((-1 : ℚ) ^ (k + 1) * (-4 : ℚ) ^ k *
              (Nat.choose (2 * k) k : ℚ) * (Nat.choose (k + 1 + k) 1 : ℚ)) -
            7 * (2 * (k : ℚ) + 1) * ((-1 : ℚ) ^ k * (-4 : ℚ) ^ k *
              (Nat.choose (2 * k) k : ℚ) * (Nat.choose (k + k) 0 : ℚ))
            = ((k : ℚ) + 1) * ((-1 : ℚ) ^ (k + 1) * (-4 : ℚ) ^ k *
                ((Nat.choose (2 * k) k : ℚ) * (Nat.choose (k + 1 + k) 1 : ℚ))) -
              7 * (2 * (k : ℚ) + 1) * ((-1 : ℚ) ^ k * (-4 : ℚ) ^ k *
                ((Nat.choose (2 * k) k : ℚ) * (Nat.choose (k + k) 0 : ℚ))) := by ring
          _ = ((k : ℚ) + 1) * ((-1 : ℚ) ^ (k + 1) * (-4 : ℚ) ^ k *
                (((k + 1 + k).factorial : ℚ) / (((1 : ℕ).factorial : ℚ) * (k.factorial : ℚ) ^ 2))) -
              7 * (2 * (k : ℚ) + 1) * ((-1 : ℚ) ^ k * (-4 : ℚ) ^ k *
                (((k + k).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * (k.factorial : ℚ) ^ 2))) := by
              rw [hp1, hp2]
          _ = (-1 : ℚ) ^ k * (2 * (2 * (k : ℚ) + 1)) * (-4 : ℚ) ^ (k + 1) *
                (((k + k).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * (k.factorial : ℚ) ^ 2)) -
              (-1 : ℚ) ^ k * (2 * (2 * (k : ℚ) + 1)) * (-4 : ℚ) ^ k *
                (((k + (k - 1)).factorial : ℚ) / (((1 : ℕ).factorial : ℚ) * ((k - 1).factorial : ℚ) ^ 2)) := by
              have hfA : ((k + 1 + k).factorial : ℚ) = (2 * (k : ℚ) + 1) * ((k + k).factorial : ℚ) := by
                rw [show k + 1 + k = (k + k) + 1 by omega, hfac]; push_cast; ring
              have hfB : ((k + k).factorial : ℚ) = (2 * (k : ℚ)) * ((k + (k - 1)).factorial : ℚ) := by
                rw [show k + k = (k + (k - 1)) + 1 by omega, hfac]
                have : ((k + (k - 1) : ℕ) : ℚ) + 1 = 2 * (k : ℚ) := by
                  rw [Nat.cast_add, Nat.cast_sub hk1]; push_cast; ring
                rw [this]
              have hfC : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, hfac]
                rw [Nat.cast_sub hk1]; push_cast; ring
              have hne1 : ((k - 1).factorial : ℚ) ≠ 0 := by positivity
              have hne2 : (k : ℚ) ≠ 0 := by positivity
              rw [hfA, hfB, hfC, pow_succ (-1 : ℚ) k, pow_succ (-4 : ℚ) k]
              simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul]
              field_simp [hne1, hne2]
              ring
          _ = (-1 : ℚ) ^ k * (2 * (2 * (k : ℚ) + 1)) * (-4 : ℚ) ^ (k + 1) *
                (Nat.choose (2 * k) k : ℚ) * (Nat.choose (k + k) 0 : ℚ) -
              (-1 : ℚ) ^ k * (2 * (2 * (k : ℚ) + 1)) * (-4 : ℚ) ^ k *
                (Nat.choose (2 * (k - 1)) (k - 1) : ℚ) * (Nat.choose (k + (k - 1)) 1 : ℚ) := by
              rw [← hp3, ← hp4]; ring
      · -- Generic case: 1 ≤ k ≤ m - 1
        have hkm_le : k ≤ m - 1 := by omega
        have hc1 : k ≤ m + 1 := by omega
        have hc2 : k ≤ m := by omega
        have hc3 : 1 ≤ k + 1 ∧ k + 1 ≤ m + 1 := by omega
        have hc4 : 1 ≤ k ∧ k ≤ m + 1 := by omega
        simp only [LTerm, LCert, hc1, hc2, hkm_le, hc3, hc4, true_and, false_and, and_self,
          ↓reduceIte]
        have hp1 := choose_pair_rat (m + 1) k hc1
        have hp2 := choose_pair_rat m k hc2
        have hp3 := choose_pair_rat (m - 1) k hkm_le
        have hp4 : (Nat.choose (2 * k) k : ℚ) * (Nat.choose (m + k) (m - k) : ℚ) =
            ((m + k).factorial : ℚ) / (((m - k).factorial : ℚ) * (k.factorial : ℚ) ^ 2) := hp2
        have hp5 : (Nat.choose (2 * (k - 1)) (k - 1) : ℚ) *
            (Nat.choose (m + (k - 1)) (m - (k - 1)) : ℚ) =
            ((m + (k - 1)).factorial : ℚ) /
              (((m - (k - 1)).factorial : ℚ) * ((k - 1).factorial : ℚ) ^ 2) :=
          choose_pair_rat m (k - 1) (by omega)
        push_cast
        rw [show m + (k + 1) - 1 = m + k by omega, show m + k - 1 = m + (k - 1) by omega]
        conv_rhs => rw [show m + 1 - k = m - (k - 1) by omega]
        have hf_mk_plus : ((m + 1 + k).factorial : ℚ) =
            ((m : ℚ) + (k : ℚ) + 1) * ((m + k).factorial : ℚ) := by
          rw [show m + 1 + k = (m + k) + 1 by omega, hfac]; push_cast; ring
        have hf_mk : ((m + k).factorial : ℚ) =
            ((m : ℚ) + (k : ℚ)) * ((m + (k - 1)).factorial : ℚ) := by
          rw [show m + k = (m + (k - 1)) + 1 by omega, hfac]
          rw [Nat.cast_add, Nat.cast_sub hk1]; push_cast; ring
        have hf_m1k : ((m - 1 + k).factorial : ℚ) = ((m + (k - 1)).factorial : ℚ) := by
          congr 2; omega
        have hf_sub1 : ((m + 1 - k).factorial : ℚ) =
            ((m : ℚ) + 1 - (k : ℚ)) * ((m - k).factorial : ℚ) := by
          rw [show m + 1 - k = (m - k) + 1 by omega, hfac, Nat.cast_sub hc2]; ring
        have hf_sub2 : ((m - k).factorial : ℚ) =
            ((m : ℚ) - (k : ℚ)) * ((m - 1 - k).factorial : ℚ) := by
          rw [show m - k = (m - 1 - k) + 1 by omega, hfac, Nat.cast_sub (by omega : k ≤ m - 1),
            Nat.cast_sub hm]; push_cast; ring
        have hf_sub3 : ((m - (k - 1)).factorial : ℚ) = ((m + 1 - k).factorial : ℚ) := by
          congr 2; omega
        have hf_k : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, hfac]
          rw [Nat.cast_sub hk1]; push_cast; ring
        have hpow_m1 : (-1 : ℚ) ^ (m - 1) = -(-1 : ℚ) ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          ring
        have hne1 : ((m - 1 - k).factorial : ℚ) ≠ 0 := by positivity
        have hne2 : ((k - 1).factorial : ℚ) ≠ 0 := by positivity
        have hne3 : (k : ℚ) ≠ 0 := by positivity
        have hne4 : ((m : ℚ) - (k : ℚ)) ≠ 0 := by
          have : (k : ℚ) < (m : ℚ) := by exact_mod_cast (show k < m by omega)
          linarith
        have hne5 : ((m : ℚ) + 1 - (k : ℚ)) ≠ 0 := by
          have : (k : ℚ) < (m : ℚ) := by exact_mod_cast (show k < m by omega)
          linarith
        have hLHS : ((m : ℚ) + 1) * ((-1 : ℚ) ^ (m + 1) * (-4 : ℚ) ^ k *
              (Nat.choose (2 * k) k : ℚ) * (Nat.choose (m + 1 + k) (m + 1 - k) : ℚ)) -
            7 * (2 * (m : ℚ) + 1) * ((-1 : ℚ) ^ m * (-4 : ℚ) ^ k *
              (Nat.choose (2 * k) k : ℚ) * (Nat.choose (m + k) (m - k) : ℚ)) +
            (m : ℚ) * ((-1 : ℚ) ^ (m - 1) * (-4 : ℚ) ^ k *
              (Nat.choose (2 * k) k : ℚ) * (Nat.choose (m - 1 + k) (m - 1 - k) : ℚ)) =
            ((m : ℚ) + 1) * ((-1 : ℚ) ^ (m + 1) * (-4 : ℚ) ^ k *
              (((m + 1 + k).factorial : ℚ) / (((m + 1 - k).factorial : ℚ) * (k.factorial : ℚ) ^ 2))) -
            7 * (2 * (m : ℚ) + 1) * ((-1 : ℚ) ^ m * (-4 : ℚ) ^ k *
              (((m + k).factorial : ℚ) / (((m - k).factorial : ℚ) * (k.factorial : ℚ) ^ 2))) +
            (m : ℚ) * ((-1 : ℚ) ^ (m - 1) * (-4 : ℚ) ^ k *
              (((m - 1 + k).factorial : ℚ) / (((m - 1 - k).factorial : ℚ) * (k.factorial : ℚ) ^ 2))) := by
          rw [← hp1, ← hp2, ← hp3]; ring
        have hRHS : (-1 : ℚ) ^ m * (2 * (2 * (m : ℚ) + 1)) * (-4 : ℚ) ^ (k + 1) *
              (Nat.choose (2 * k) k : ℚ) * (Nat.choose (m + k) (m - k) : ℚ) -
            (-1 : ℚ) ^ m * (2 * (2 * (m : ℚ) + 1)) * (-4 : ℚ) ^ k *
              (Nat.choose (2 * (k - 1)) (k - 1) : ℚ) * (Nat.choose (m + (k - 1)) (m - (k - 1)) : ℚ) =
            (-1 : ℚ) ^ m * (2 * (2 * (m : ℚ) + 1)) * (-4 : ℚ) ^ (k + 1) *
              (((m + k).factorial : ℚ) / (((m - k).factorial : ℚ) * (k.factorial : ℚ) ^ 2)) -
            (-1 : ℚ) ^ m * (2 * (2 * (m : ℚ) + 1)) * (-4 : ℚ) ^ k *
              (((m + (k - 1)).factorial : ℚ) /
                (((m - (k - 1)).factorial : ℚ) * ((k - 1).factorial : ℚ) ^ 2)) := by
          rw [← hp4, ← hp5]; ring
        rw [hLHS, hRHS, hf_mk_plus, hf_mk, hf_m1k, hf_sub3, hf_sub1, hf_sub2, hf_k,
          pow_succ (-1 : ℚ) m, hpow_m1, pow_succ (-4 : ℚ) k]
        field_simp [hne1, hne2, hne3, hne4, hne5]
        ring

lemma legendre7_zero : legendre7 0 = 1 := by decide
lemma legendre7_one : legendre7 1 = 7 := by decide

lemma legendre7_rec (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℤ) + 1) * legendre7 (m + 1) - 7 * (2 * (m : ℤ) + 1) * legendre7 m +
      (m : ℤ) * legendre7 (m - 1) = 0 := by
  rw [legendre7_eq_sum_LTerm (m + 1), legendre7_eq_sum_LTerm m, legendre7_eq_sum_LTerm (m - 1)]
  have hpad_m : ∑ k ∈ Finset.range (m + 1), LTerm m k =
      ∑ k ∈ Finset.range (m + 2), LTerm m k := by
    conv_rhs => rw [Finset.sum_range_succ]
    simp [LTerm]
  have hpad_m1 : ∑ k ∈ Finset.range (m - 1 + 1), LTerm (m - 1) k =
      ∑ k ∈ Finset.range (m + 2), LTerm (m - 1) k := by
    have h1 : m - 1 + 1 = m := by omega
    rw [h1]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [LTerm, show ¬ (m ≤ m - 1) by omega, show ¬ (m + 1 ≤ m - 1) by omega]
  rw [hpad_m, hpad_m1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hsum : ∑ k ∈ Finset.range (m + 2),
      (((m : ℤ) + 1) * LTerm (m + 1) k - 7 * (2 * (m : ℤ) + 1) * LTerm m k +
        (m : ℤ) * LTerm (m - 1) k) =
      ∑ k ∈ Finset.range (m + 2), (LCert m (k + 1) - LCert m k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact LTerm_telescopes m hm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [hsum, Finset.sum_range_sub (LCert m) (m + 2)]
  simp [LCert]

/-! ### Part 2: Smooth complex parametrization of the resistance integrand on `[0, π/2]` -/

noncomputable def r (y : ℝ) : ℝ := Real.sqrt (3 + Real.sin y ^ 2)

noncomputable def denomZ (y : ℝ) : ℝ := 1 + Real.sin y ^ 2 + Real.sin y * r y

noncomputable def z (y : ℝ) : ℂ :=
  ((Real.cos y / denomZ y : ℝ) : ℂ) * ((Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I)

noncomputable def g (m : ℕ) (y : ℝ) : ℝ :=
  (z y ^ m * (((2 * Real.sin y + r y) / denomZ y : ℝ) : ℂ) +
   z y ^ m * (((-Real.cos y / denomZ y : ℝ) : ℂ) * Complex.I)).re / r y

noncomputable def denomA (y : ℝ) : ℝ :=
  r y * (1 + Real.cos y ^ 2) + Real.sin y * (2 + Real.cos y ^ 2)

noncomputable def A (y : ℝ) : ℂ :=
  ((2 * Real.cos y * (7 + 5 * Real.cos y ^ 2) / denomA y : ℝ) : ℂ) +
  ((2 * Real.sin y * (r y - Real.sin y) : ℝ) : ℂ) * Complex.I

noncomputable def F (m : ℕ) (y : ℝ) : ℝ := (z y ^ m * A y).re

lemma r_pos (y : ℝ) : 0 < r y := Real.sqrt_pos.mpr (by positivity)

lemma r_sq (y : ℝ) : r y ^ 2 = 3 + Real.sin y ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma sin_nonneg_Icc {y : ℝ} (hy : y ∈ Set.Icc 0 (Real.pi / 2)) : 0 ≤ Real.sin y :=
  Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [hy.2, Real.pi_pos])

lemma cos_nonneg_Icc {y : ℝ} (hy : y ∈ Set.Icc 0 (Real.pi / 2)) : 0 ≤ Real.cos y :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩

lemma sin_pos_Ioo {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.sin y :=
  Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, Real.pi_pos])

lemma cos_pos_Ioo {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.cos y :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩

lemma denomZ_pos {y : ℝ} (hy : y ∈ Set.Icc 0 (Real.pi / 2)) : 0 < denomZ y := by
  unfold denomZ
  have hs := sin_nonneg_Icc hy
  have hr := r_pos y
  nlinarith [sq_nonneg (Real.sin y)]

lemma denomA_pos {y : ℝ} (hy : y ∈ Set.Icc 0 (Real.pi / 2)) : 0 < denomA y := by
  unfold denomA
  have hs := sin_nonneg_Icc hy
  have hr := r_pos y
  nlinarith [sq_nonneg (Real.cos y)]

lemma continuousOn_r : ContinuousOn r (Set.Icc 0 (Real.pi / 2)) :=
  (continuous_const.add (Real.continuous_sin.pow 2)).sqrt.continuousOn

lemma continuousOn_denomZ : ContinuousOn denomZ (Set.Icc 0 (Real.pi / 2)) := by
  unfold denomZ
  exact ((continuous_const.add (Real.continuous_sin.pow 2)).continuousOn).add
    (Real.continuous_sin.continuousOn.mul continuousOn_r)

lemma continuousOn_denomA : ContinuousOn denomA (Set.Icc 0 (Real.pi / 2)) := by
  unfold denomA
  exact (continuousOn_r.mul (continuous_const.add (Real.continuous_cos.pow 2)).continuousOn).add
    (Real.continuous_sin.continuousOn.mul
      (continuous_const.add (Real.continuous_cos.pow 2)).continuousOn)

lemma continuousOn_z : ContinuousOn z (Set.Icc 0 (Real.pi / 2)) := by
  unfold z
  have h1 : ContinuousOn (fun y => Real.cos y / denomZ y) (Set.Icc 0 (Real.pi / 2)) :=
    Real.continuous_cos.continuousOn.div continuousOn_denomZ fun y hy => (denomZ_pos hy).ne'
  have h2 : ContinuousOn (fun y => ((Real.cos y / denomZ y : ℝ) : ℂ)) (Set.Icc 0 (Real.pi / 2)) :=
    Complex.continuous_ofReal.comp_continuousOn h1
  have h3 : ContinuousOn (fun y => (Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I)
      (Set.Icc 0 (Real.pi / 2)) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).continuousOn.add
      ((Complex.continuous_ofReal.comp Real.continuous_sin).continuousOn.mul continuousOn_const)
  exact h2.mul h3

lemma continuousOn_A : ContinuousOn A (Set.Icc 0 (Real.pi / 2)) := by
  unfold A
  have hre : ContinuousOn (fun y => 2 * Real.cos y * (7 + 5 * Real.cos y ^ 2) / denomA y)
      (Set.Icc 0 (Real.pi / 2)) :=
    ((continuous_const.mul Real.continuous_cos).mul
      (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2)))).continuousOn.div
      continuousOn_denomA fun y hy => (denomA_pos hy).ne'
  have him : ContinuousOn (fun y => 2 * Real.sin y * (r y - Real.sin y))
      (Set.Icc 0 (Real.pi / 2)) :=
    (continuous_const.mul Real.continuous_sin).continuousOn.mul
      (continuousOn_r.sub Real.continuous_sin.continuousOn)
  exact (Complex.continuous_ofReal.comp_continuousOn hre).add
    ((Complex.continuous_ofReal.comp_continuousOn him).mul continuousOn_const)

lemma continuousOn_F (m : ℕ) : ContinuousOn (F m) (Set.Icc 0 (Real.pi / 2)) :=
  Complex.continuous_re.comp_continuousOn ((continuousOn_z.pow m).mul continuousOn_A)

lemma continuousOn_g (m : ℕ) : ContinuousOn (g m) (Set.Icc 0 (Real.pi / 2)) := by
  unfold g
  have h1 : ContinuousOn (fun y => (2 * Real.sin y + r y) / denomZ y) (Set.Icc 0 (Real.pi / 2)) :=
    ((continuous_const.mul Real.continuous_sin).continuousOn.add continuousOn_r).div
      continuousOn_denomZ fun y hy => (denomZ_pos hy).ne'
  have h2 : ContinuousOn (fun y => -Real.cos y / denomZ y) (Set.Icc 0 (Real.pi / 2)) :=
    Real.continuous_cos.neg.continuousOn.div continuousOn_denomZ fun y hy => (denomZ_pos hy).ne'
  have hnum : ContinuousOn (fun y =>
      (z y ^ m * (((2 * Real.sin y + r y) / denomZ y : ℝ) : ℂ) +
       z y ^ m * (((-Real.cos y / denomZ y : ℝ) : ℂ) * Complex.I)).re)
      (Set.Icc 0 (Real.pi / 2)) :=
    Complex.continuous_re.comp_continuousOn
      (((continuousOn_z.pow m).mul (Complex.continuous_ofReal.comp_continuousOn h1)).add
        ((continuousOn_z.pow m).mul
          ((Complex.continuous_ofReal.comp_continuousOn h2).mul continuousOn_const)))
  exact hnum.div continuousOn_r fun y _ => (r_pos y).ne'

lemma intervalIntegrable_g (m : ℕ) :
    IntervalIntegrable (g m) MeasureTheory.volume 0 (Real.pi / 2) :=
  (continuousOn_g m).intervalIntegrable_of_Icc (by positivity)

/-! ### Part 3: Linking `R n 0` to `∑ m < n, D m` -/

lemma cosh_xv {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.cosh (xv y) = (1 + Real.sin y ^ 2) / Real.cos y := by
  have hc : 0 < Real.cos y := cos_pos_Ioo hy
  have h1 : 1 ≤ 2 / Real.cos y - Real.cos y := by
    have hcle : Real.cos y ≤ 1 := Real.cos_le_one y
    rw [le_sub_iff_add_le, le_div_iff₀ hc]
    nlinarith
  rw [xv, Real.cosh_arcosh h1]
  have hsc := Real.sin_sq_add_cos_sq y
  field_simp [hc.ne']
  linarith

lemma sinh_xv {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sinh (xv y) = Real.sin y * r y / Real.cos y := by
  have hc : 0 < Real.cos y := cos_pos_Ioo hy
  have hs : 0 < Real.sin y := sin_pos_Ioo hy
  have hr : 0 < r y := r_pos y
  have h1 : 1 ≤ 2 / Real.cos y - Real.cos y := by
    have hcle : Real.cos y ≤ 1 := Real.cos_le_one y
    rw [le_sub_iff_add_le, le_div_iff₀ hc]
    nlinarith
  have hx_nonneg : 0 ≤ xv y := by
    unfold xv Real.arcosh
    apply Real.log_nonneg
    nlinarith [Real.sqrt_nonneg ((2 / Real.cos y - Real.cos y) ^ 2 - 1)]
  have hsh_nonneg : 0 ≤ Real.sinh (xv y) := Real.sinh_nonneg_iff.mpr hx_nonneg
  have hsq : Real.sinh (xv y) ^ 2 = (Real.sin y * r y / Real.cos y) ^ 2 := by
    have hch := cosh_xv hy
    have hid := Real.cosh_sq_sub_sinh_sq (xv y)
    have hsc := Real.sin_sq_add_cos_sq y
    have hrsq := r_sq y
    have h1' : Real.sinh (xv y) ^ 2 = Real.cosh (xv y) ^ 2 - 1 := by linarith
    rw [h1', hch]
    field_simp [hc.ne']
    nlinarith [hsc, hrsq]
  have hpos_rhs : 0 ≤ Real.sin y * r y / Real.cos y := by positivity
  nlinarith [sq_nonneg (Real.sinh (xv y) - Real.sin y * r y / Real.cos y)]

lemma exp_neg_xv {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.exp (-xv y) = Real.cos y / denomZ y := by
  have hc : 0 < Real.cos y := cos_pos_Ioo hy
  have hdz : 0 < denomZ y := denomZ_pos ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  have hexp : Real.exp (-xv y) = Real.cosh (xv y) - Real.sinh (xv y) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [hexp, cosh_xv hy, sinh_xv hy]
  unfold denomZ at hdz ⊢
  have hsc := Real.sin_sq_add_cos_sq y
  have hrsq := r_sq y
  field_simp [hc.ne', hdz.ne']
  nlinarith [hsc, hrsq]

lemma exp_neg_xv_alt {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.cos y / denomZ y = (1 + Real.sin y ^ 2 - Real.sin y * r y) / Real.cos y := by
  have hc : 0 < Real.cos y := cos_pos_Ioo hy
  have hdz : 0 < denomZ y := denomZ_pos ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  unfold denomZ at hdz ⊢
  have hsc := Real.sin_sq_add_cos_sq y
  have hrsq := r_sq y
  field_simp [hc.ne', hdz.ne']
  nlinarith [hsc, hrsq]

lemma cis_pow (y : ℝ) (n : ℕ) :
    ((Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I) ^ n =
      (Real.cos (n * y) : ℂ) + (Real.sin (n * y) : ℂ) * Complex.I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    have harg : ((n + 1 : ℕ) : ℝ) * y = (n : ℝ) * y + y := by push_cast; ring
    rw [harg, Real.cos_add, Real.sin_add]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im, mul_zero, sub_zero,
        zero_mul, add_zero, mul_one]
      ring
    · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_re, Complex.add_re, mul_zero, sub_zero,
        zero_mul, add_zero, mul_one]
      ring

lemma z_pow_re {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / 2)) (n : ℕ) :
    (z y ^ n).re = Real.exp (-(n : ℝ) * xv y) * Real.cos ((n : ℝ) * y) := by
  unfold z
  rw [mul_pow, ← exp_neg_xv hy, cis_pow]
  have hpow : ((Real.exp (-xv y) : ℝ) : ℂ) ^ n = ((Real.exp (-(n : ℝ) * xv y) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2; ring
  rw [hpow, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im]
  ring

lemma one_sub_z {y : ℝ} (hy : y ∈ Set.Icc 0 (Real.pi / 2)) :
    (1 : ℂ) - z y =
      ((Real.sin y : ℝ) : ℂ) *
        ((((2 * Real.sin y + r y) / denomZ y : ℝ) : ℂ) +
         (((-Real.cos y / denomZ y : ℝ) : ℂ) * Complex.I)) := by
  have hdz : 0 < denomZ y := denomZ_pos hy
  have hsc := Real.sin_sq_add_cos_sq y
  unfold z denomZ
  unfold denomZ at hdz
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      zero_mul, add_zero, Complex.add_im, Complex.mul_im, mul_one]
    field_simp [hdz.ne']
    linarith [hsc]
  · simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      zero_mul, add_zero, Complex.add_re, Complex.mul_re, mul_one]
    field_simp [hdz.ne']
    ring

lemma g_eq_on_Ioo {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / 2)) (m : ℕ) :
    g m y = (z y ^ m * (1 - z y)).re / (Real.sin y * r y) := by
  have hs : 0 < Real.sin y := sin_pos_Ioo hy
  have hr : 0 < r y := r_pos y
  rw [one_sub_z ⟨le_of_lt hy.1, le_of_lt hy.2⟩]
  have hmul : z y ^ m * (((Real.sin y : ℝ) : ℂ) *
        ((((2 * Real.sin y + r y) / denomZ y : ℝ) : ℂ) +
         (((-Real.cos y / denomZ y : ℝ) : ℂ) * Complex.I))) =
      ((Real.sin y : ℝ) : ℂ) *
        (z y ^ m * (((2 * Real.sin y + r y) / denomZ y : ℝ) : ℂ) +
         z y ^ m * (((-Real.cos y / denomZ y : ℝ) : ℂ) * Complex.I)) := by ring
  rw [hmul, Complex.re_ofReal_mul]
  unfold g
  field_simp [hs.ne', hr.ne']

noncomputable def D (m : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ y in (0 : ℝ)..(Real.pi / 2), g m y

lemma R_eq_sum_D (n : ℕ) : R n 0 = ∑ m ∈ Finset.range n, D m := by
  unfold R D
  rw [← Finset.mul_sum]
  congr 1
  rw [← intervalIntegral.integral_finset_sum fun m _ => intervalIntegrable_g m]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ y ∂MeasureTheory.volume, y ≠ Real.pi / 2 := by
    rw [MeasureTheory.ae_iff]
    simp
  filter_upwards [hne] with y hy_ne hy_mem
  rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hy_mem
  have hy : y ∈ Set.Ioo 0 (Real.pi / 2) := ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy_ne⟩
  have hsh : Real.sinh (xv y) * Real.cos y = Real.sin y * r y := by
    rw [sinh_xv hy]
    have hc : 0 < Real.cos y := cos_pos_Ioo hy
    field_simp [hc.ne']
  rw [hsh]
  have hsum : ∑ m ∈ Finset.range n, g m y =
      (∑ m ∈ Finset.range n, (z y ^ m * (1 - z y)).re) / (Real.sin y * r y) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => g_eq_on_Ioo hy m
  rw [hsum]
  congr 1
  have htel : ∑ m ∈ Finset.range n, (z y ^ m * (1 - z y)).re = (1 - z y ^ n).re := by
    have h1 : ∀ m, (z y ^ m * (1 - z y)).re = (z y ^ m).re - (z y ^ (m + 1)).re := fun m => by
      have : z y ^ m * (1 - z y) = z y ^ m - z y ^ (m + 1) := by rw [pow_succ]; ring
      rw [this, Complex.sub_re]
    simp_rw [h1]
    rw [Finset.sum_range_sub' (fun m => (z y ^ m).re) n]
    simp
  rw [htel, Complex.sub_re, Complex.one_re, z_pow_re hy n]
  have habs : |(n : ℝ) - (0 : ℕ)| = (n : ℝ) := by simp [abs_of_nonneg]
  simp [habs]

/-! ### Part 4: Evaluating `D 0 = 1 / 3` -/

lemma g_zero_eq {y : ℝ} (hy : y ∈ Set.Icc 0 (Real.pi / 2)) :
    g 0 y = 1 - Real.sin y / r y := by
  have hdz : 0 < denomZ y := denomZ_pos hy
  have hr : 0 < r y := r_pos y
  have hrsq := r_sq y
  unfold g denomZ
  unfold denomZ at hdz
  simp only [pow_zero, one_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero]
  field_simp [hdz.ne', hr.ne']
  nlinarith [hrsq]

lemma D_zero : D 0 = 1 / 3 := by
  unfold D
  have hEq : ∫ y in (0 : ℝ)..(Real.pi / 2), g 0 y =
      ∫ y in (0 : ℝ)..(Real.pi / 2), (1 - Real.sin y / r y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hy
    exact g_zero_eq hy
  rw [hEq]
  have hderiv : ∀ y ∈ Set.Icc 0 (Real.pi / 2),
      HasDerivAt (fun t => t + Real.arcsin (Real.cos t / 2)) (1 - Real.sin y / r y) y := by
    intro y _
    have hcos : HasDerivAt (fun t => Real.cos t / 2) (-Real.sin y / 2) y :=
      (Real.hasDerivAt_cos y).div_const 2
    have hne1 : Real.cos y / 2 ≠ -1 := by linarith [Real.neg_one_le_cos y]
    have hne2 : Real.cos y / 2 ≠ 1 := by linarith [Real.cos_le_one y]
    have harc := (Real.hasDerivAt_arcsin hne1 hne2).comp y hcos
    have hadd := (hasDerivAt_id y).add harc
    have hval : 1 + 1 / Real.sqrt (1 - (Real.cos y / 2) ^ 2) * (-Real.sin y / 2) =
        1 - Real.sin y / r y := by
      have hsc := Real.sin_sq_add_cos_sq y
      have hrsq := r_sq y
      have hr : 0 < r y := r_pos y
      have hsq : Real.sqrt (1 - (Real.cos y / 2) ^ 2) = r y / 2 := by
        have harg : 1 - (Real.cos y / 2) ^ 2 = (r y / 2) ^ 2 := by nlinarith [hsc, hrsq]
        rw [harg, Real.sqrt_sq (by positivity)]
      rw [hsq]
      field_simp [hr.ne']
      ring
    rwa [hval] at hadd
  have hint : IntervalIntegrable (fun y => 1 - Real.sin y / r y)
      MeasureTheory.volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by positivity) ?_
    exact continuousOn_const.sub
      (Real.continuous_sin.continuousOn.div continuousOn_r fun y _ => (r_pos y).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hderiv y (by rwa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hy))
    hint
  rw [hftc]
  have harc0 : Real.arcsin (Real.cos (Real.pi / 2) / 2) = 0 := by simp
  have harc1 : Real.arcsin (Real.cos 0 / 2) = Real.pi / 6 := by
    rw [Real.cos_zero, ← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [harc0, harc1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-! ### Part 5: Exact derivative of `F m` on `(0, π/2)` and the 3-term recurrence for `D m` -/

lemma hasDerivAt_r (y : ℝ) : HasDerivAt r (Real.sin y * Real.cos y / r y) y := by
  have h1 : HasDerivAt (fun t => 3 + Real.sin t ^ 2) (2 * Real.sin y * Real.cos y) y := by
    have hs : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin y * Real.cos y) y := by
      have h := (Real.hasDerivAt_sin y).mul (Real.hasDerivAt_sin y)
      simp_rw [← sq] at h
      have hval : Real.cos y * Real.sin y + Real.sin y * Real.cos y =
          2 * Real.sin y * Real.cos y := by ring
      rwa [hval] at h
    exact hs.const_add 3
  have h2 := h1.sqrt (by positivity : 3 + Real.sin y ^ 2 ≠ 0)
  have hval : 2 * Real.sin y * Real.cos y / (2 * Real.sqrt (3 + Real.sin y ^ 2)) =
      Real.sin y * Real.cos y / r y := by
    have hr : 0 < r y := r_pos y
    unfold r at hr ⊢
    field_simp [hr.ne']
  rwa [hval] at h2

lemma z_eq_alt {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / 2)) :
    z y = ((1 + Real.sin y ^ 2 - Real.sin y * r y : ℝ) : ℂ) +
      (((1 + Real.sin y ^ 2 - Real.sin y * r y) * Real.sin y / Real.cos y : ℝ) : ℂ) * Complex.I := by
  have hc : 0 < Real.cos y := cos_pos_Ioo hy
  unfold z
  rw [exp_neg_xv_alt hy]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.add_im,
      Complex.mul_im, mul_one]
    field_simp [hc.ne']
  · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.add_re,
      Complex.mul_re, mul_one]
    field_simp [hc.ne']
    ring

lemma A_eq_alt {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / 2)) :
    A y = ((2 * (r y * (1 + Real.cos y ^ 2) - Real.sin y * (2 + Real.cos y ^ 2)) / Real.cos y : ℝ) : ℂ) +
      ((2 * Real.sin y * (r y - Real.sin y) : ℝ) : ℂ) * Complex.I := by
  have hc : 0 < Real.cos y := cos_pos_Ioo hy
  have hda : 0 < denomA y := denomA_pos ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  have hsc := Real.sin_sq_add_cos_sq y
  have hrsq := r_sq y
  unfold A denomA
  unfold denomA at hda
  congr 1
  congr 1
  have hc2 : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [hsc]
  have hc4 : Real.cos y ^ 4 = (1 - Real.sin y ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2]
  field_simp [hc.ne', hda.ne']
  ring_nf
  simp only [hrsq, hc2, hc4]
  ring

lemma hasDerivAt_z {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt z ((((-(2 + Real.cos y ^ 2) / (Real.cos y * r y) : ℝ) : ℂ) + Complex.I) * z y) y := by
  have hc : 0 < Real.cos y := cos_pos_Ioo hy
  have hr : 0 < r y := r_pos y
  have hsc := Real.sin_sq_add_cos_sq y
  have hrsq := r_sq y
  set u : ℝ → ℝ := fun t => 1 + Real.sin t ^ 2 - Real.sin t * r t
  set u' : ℝ := 2 * Real.sin y * Real.cos y - (Real.cos y * r y + Real.sin y * (Real.sin y * Real.cos y / r y))
  have hu : HasDerivAt u u' y := by
    have h1 : HasDerivAt (fun t => 1 + Real.sin t ^ 2) (2 * Real.sin y * Real.cos y) y := by
      have hs : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin y * Real.cos y) y := by
        have h := (Real.hasDerivAt_sin y).mul (Real.hasDerivAt_sin y)
        simp_rw [← sq] at h
        have hval : Real.cos y * Real.sin y + Real.sin y * Real.cos y =
            2 * Real.sin y * Real.cos y := by ring
        rwa [hval] at h
      exact hs.const_add 1
    have h2 : HasDerivAt (fun t => Real.sin t * r t)
        (Real.cos y * r y + Real.sin y * (Real.sin y * Real.cos y / r y)) y :=
      (Real.hasDerivAt_sin y).mul (hasDerivAt_r y)
    exact h1.sub h2
  have hre : HasDerivAt (fun t => ((u t : ℝ) : ℂ)) ((u' : ℝ) : ℂ) y := hu.ofReal_comp
  have him_r : HasDerivAt (fun t => u t * Real.sin t / Real.cos t)
      (((u' * Real.sin y + u y * Real.cos y) * Real.cos y - u y * Real.sin y * (-Real.sin y)) /
        Real.cos y ^ 2) y :=
    (hu.mul (Real.hasDerivAt_sin y)).div (Real.hasDerivAt_cos y) hc.ne'
  have him : HasDerivAt (fun t => ((u t * Real.sin t / Real.cos t : ℝ) : ℂ) * Complex.I)
      (((((u' * Real.sin y + u y * Real.cos y) * Real.cos y - u y * Real.sin y * (-Real.sin y)) /
        Real.cos y ^ 2 : ℝ) : ℂ) * Complex.I) y :=
    him_r.ofReal_comp.mul_const Complex.I
  have hsum := hre.add him
  have hev : z =ᶠ[nhds y] fun t =>
      ((u t : ℝ) : ℂ) + ((u t * Real.sin t / Real.cos t : ℝ) : ℂ) * Complex.I := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact z_eq_alt ht
  have hz' := hsum.congr_of_eventuallyEq hev
  suffices hval :
      ((u' : ℝ) : ℂ) +
        (((((u' * Real.sin y + u y * Real.cos y) * Real.cos y - u y * Real.sin y * (-Real.sin y)) /
          Real.cos y ^ 2 : ℝ) : ℂ) * Complex.I) =
      ((((-(2 + Real.cos y ^ 2) / (Real.cos y * r y) : ℝ) : ℂ) + Complex.I) * z y) by
    rwa [hval] at hz'
  rw [z_eq_alt hy]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.add_im,
      Complex.mul_im, mul_one]
    dsimp [u, u']
    field_simp [hc.ne', hr.ne']
    have hr2 : r y ^ 2 = 3 + Real.sin y ^ 2 := r_sq y
    have hr3 : r y ^ 3 = r y * (3 + Real.sin y ^ 2) := by rw [pow_succ, hr2]; ring
    have hc2 : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
    have hc3 : Real.cos y ^ 3 = Real.cos y * (1 - Real.sin y ^ 2) := by rw [pow_succ, hc2]; ring
    have hc4 : Real.cos y ^ 4 = (1 - Real.sin y ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2]
    ring_nf
    simp only [hr2, hr3, hc2, hc3, hc4]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.add_re,
      Complex.mul_re, mul_one]
    dsimp [u, u']
    field_simp [hc.ne', hr.ne']
    have hr2 : r y ^ 2 = 3 + Real.sin y ^ 2 := r_sq y
    have hr3 : r y ^ 3 = r y * (3 + Real.sin y ^ 2) := by rw [pow_succ, hr2]; ring
    have hc2 : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
    have hc3 : Real.cos y ^ 3 = Real.cos y * (1 - Real.sin y ^ 2) := by rw [pow_succ, hc2]; ring
    have hc4 : Real.cos y ^ 4 = (1 - Real.sin y ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2]
    ring_nf
    simp only [hr2, hr3, hc2, hc3, hc4]
    ring

lemma hasDerivAt_A {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt A (((1 - z y) * (z y - 7)) / ((Real.sin y * r y : ℝ) : ℂ)) y := by
  have hc : 0 < Real.cos y := cos_pos_Ioo hy
  have hs : 0 < Real.sin y := sin_pos_Ioo hy
  have hr : 0 < r y := r_pos y
  have hsc := Real.sin_sq_add_cos_sq y
  have hrsq := r_sq y
  set p : ℝ → ℝ := fun t => 2 * (r t * (1 + Real.cos t ^ 2) - Real.sin t * (2 + Real.cos t ^ 2))
  set p' : ℝ := 2 * (((Real.sin y * Real.cos y / r y) * (1 + Real.cos y ^ 2) +
      r y * (2 * Real.cos y * (-Real.sin y))) -
    (Real.cos y * (2 + Real.cos y ^ 2) + Real.sin y * (2 * Real.cos y * (-Real.sin y))))
  have hp : HasDerivAt p p' y := by
    have hc2 : HasDerivAt (fun t => Real.cos t ^ 2) (2 * Real.cos y * (-Real.sin y)) y := by
      have h := (Real.hasDerivAt_cos y).mul (Real.hasDerivAt_cos y)
      simp_rw [← sq] at h
      have hval : -Real.sin y * Real.cos y + Real.cos y * -Real.sin y =
          2 * Real.cos y * (-Real.sin y) := by ring
      rwa [hval] at h
    have h1 : HasDerivAt (fun t => r t * (1 + Real.cos t ^ 2))
        ((Real.sin y * Real.cos y / r y) * (1 + Real.cos y ^ 2) +
          r y * (2 * Real.cos y * (-Real.sin y))) y :=
      (hasDerivAt_r y).mul (hc2.const_add 1)
    have h2 : HasDerivAt (fun t => Real.sin t * (2 + Real.cos t ^ 2))
        (Real.cos y * (2 + Real.cos y ^ 2) + Real.sin y * (2 * Real.cos y * (-Real.sin y))) y :=
      (Real.hasDerivAt_sin y).mul (hc2.const_add 2)
    exact (h1.sub h2).const_mul 2
  have hre_r : HasDerivAt (fun t => p t / Real.cos t)
      ((p' * Real.cos y - p y * (-Real.sin y)) / Real.cos y ^ 2) y :=
    hp.div (Real.hasDerivAt_cos y) hc.ne'
  have him_r : HasDerivAt (fun t => 2 * Real.sin t * (r t - Real.sin t))
      (2 * Real.cos y * (r y - Real.sin y) +
        2 * Real.sin y * (Real.sin y * Real.cos y / r y - Real.cos y)) y := by
    have h1 : HasDerivAt (fun t => 2 * Real.sin t) (2 * Real.cos y) y :=
      (Real.hasDerivAt_sin y).const_mul 2
    have h2 : HasDerivAt (fun t => r t - Real.sin t)
        (Real.sin y * Real.cos y / r y - Real.cos y) y :=
      (hasDerivAt_r y).sub (Real.hasDerivAt_sin y)
    exact h1.mul h2
  have hsum := hre_r.ofReal_comp.add (him_r.ofReal_comp.mul_const Complex.I)
  have hev : A =ᶠ[nhds y] fun t =>
      ((p t / Real.cos t : ℝ) : ℂ) + ((2 * Real.sin t * (r t - Real.sin t) : ℝ) : ℂ) * Complex.I := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact A_eq_alt ht
  have hA' := hsum.congr_of_eventuallyEq hev
  suffices hval :
      (((p' * Real.cos y - p y * (-Real.sin y)) / Real.cos y ^ 2 : ℝ) : ℂ) +
        (((2 * Real.cos y * (r y - Real.sin y) +
          2 * Real.sin y * (Real.sin y * Real.cos y / r y - Real.cos y) : ℝ) : ℂ) * Complex.I) =
      ((1 - z y) * (z y - 7)) / ((Real.sin y * r y : ℝ) : ℂ) by
    rwa [hval] at hA'
  rw [z_eq_alt hy]
  have hsr : ((Real.sin y * r y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hs hr).ne'
  rw [eq_div_iff hsr]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, mul_one,
      Complex.re_ofNat, Complex.im_ofNat]
    dsimp [p, p']
    field_simp [hc.ne', hs.ne', hr.ne']
    have hr2 : r y ^ 2 = 3 + Real.sin y ^ 2 := r_sq y
    have hr3 : r y ^ 3 = r y * (3 + Real.sin y ^ 2) := by rw [pow_succ, hr2]; ring
    have hc2 : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
    have hc3 : Real.cos y ^ 3 = Real.cos y * (1 - Real.sin y ^ 2) := by rw [pow_succ, hc2]; ring
    have hc4 : Real.cos y ^ 4 = (1 - Real.sin y ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2]
    ring_nf
    simp only [hr2, hr3, hc2, hc3, hc4]
    ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, mul_one,
      Complex.re_ofNat, Complex.im_ofNat]
    field_simp [hc.ne', hs.ne', hr.ne']
    have hr2 : r y ^ 2 = 3 + Real.sin y ^ 2 := r_sq y
    have hr3 : r y ^ 3 = r y * (3 + Real.sin y ^ 2) := by rw [pow_succ, hr2]; ring
    have hc2 : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
    have hc3 : Real.cos y ^ 3 = Real.cos y * (1 - Real.sin y ^ 2) := by rw [pow_succ, hc2]; ring
    have hc4 : Real.cos y ^ 4 = (1 - Real.sin y ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2]
    ring_nf
    simp only [hr2, hr3, hc2, hc3, hc4]
    ring

lemma dz_mul_A {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / 2)) :
    ((((-(2 + Real.cos y ^ 2) / (Real.cos y * r y) : ℝ) : ℂ) + Complex.I) * z y) * A y =
      ((1 - z y) * (z y ^ 2 - 14 * z y + 1)) / ((Real.sin y * r y : ℝ) : ℂ) := by
  have hc : 0 < Real.cos y := cos_pos_Ioo hy
  have hs : 0 < Real.sin y := sin_pos_Ioo hy
  have hr : 0 < r y := r_pos y
  have hsc := Real.sin_sq_add_cos_sq y
  have hrsq := r_sq y
  have hsr : ((Real.sin y * r y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hs hr).ne'
  rw [eq_div_iff hsr, z_eq_alt hy, A_eq_alt hy]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, mul_one, sq,
      Complex.re_ofNat, Complex.im_ofNat]
    field_simp [hc.ne', hs.ne', hr.ne']
    have hr2 : r y ^ 2 = 3 + Real.sin y ^ 2 := r_sq y
    have hr3 : r y ^ 3 = r y * (3 + Real.sin y ^ 2) := by rw [pow_succ, hr2]; ring
    have hc2 : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
    have hc3 : Real.cos y ^ 3 = Real.cos y * (1 - Real.sin y ^ 2) := by rw [pow_succ, hc2]; ring
    have hc4 : Real.cos y ^ 4 = (1 - Real.sin y ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2]
    ring_nf
    simp only [hr2, hr3, hc2, hc3, hc4]
    ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, mul_one, sq,
      Complex.re_ofNat, Complex.im_ofNat]
    field_simp [hc.ne', hs.ne', hr.ne']
    have hr2 : r y ^ 2 = 3 + Real.sin y ^ 2 := r_sq y
    have hr3 : r y ^ 3 = r y * (3 + Real.sin y ^ 2) := by rw [pow_succ, hr2]; ring
    have hc2 : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
    have hc3 : Real.cos y ^ 3 = Real.cos y * (1 - Real.sin y ^ 2) := by rw [pow_succ, hc2]; ring
    have hc4 : Real.cos y ^ 4 = (1 - Real.sin y ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2]
    ring_nf
    simp only [hr2, hr3, hc2, hc3, hc4]
    ring

lemma F_endpoints (m : ℕ) : F m (Real.pi / 2) - F m 0 = -4 * Real.sqrt 3 := by
  have hA0 : A 0 = ((4 * Real.sqrt 3 : ℝ) : ℂ) := by
    unfold A denomA r
    simp only [Real.sin_zero, Real.cos_zero, sq, mul_zero, zero_mul, add_zero, mul_one,
      Complex.ofReal_zero]
    have hval : (2 * (7 + 5) / (Real.sqrt 3 * (1 + 1)) : ℝ) = 4 * Real.sqrt 3 := by
      have h3 : Real.sqrt 3 ≠ 0 := by positivity
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp [h3]
      nlinarith [hsq]
    rw [hval]
  have hz0 : z 0 = 1 := by
    unfold z denomZ r
    simp
  have hApi : A (Real.pi / 2) = (2 : ℂ) * Complex.I := by
    unfold A denomA r
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, sq, mul_zero, zero_mul, add_zero,
      mul_one, one_mul, zero_div, Complex.ofReal_zero, zero_add]
    have h4 : Real.sqrt (3 + 1) = 2 := by
      rw [show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; norm_num
  have hzpi : z (Real.pi / 2) = 0 := by
    unfold z denomZ r
    simp
  unfold F
  rw [hz0, hA0, one_pow, one_mul, Complex.ofReal_re, hzpi, hApi]
  cases m with
  | zero =>
    simp
  | succ m =>
    simp [zero_pow (Nat.succ_ne_zero m)]

lemma D_one : D 1 = 7 * D 0 - 4 * Real.sqrt 3 / Real.pi := by
  have hderiv : ∀ y ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt (F 0) (g 1 y - 7 * g 0 y) y := by
    intro y hy
    have hA := hasDerivAt_A hy
    have hF : HasDerivAt (fun t => (A t).re)
        ((((1 - z y) * (z y - 7)) / ((Real.sin y * r y : ℝ) : ℂ)).re) y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hA
    have hF0 : F 0 = fun t => (A t).re := by
      ext t; unfold F; simp
    rw [hF0]
    convert hF using 1
    rw [g_eq_on_Ioo hy 1, g_eq_on_Ioo hy 0]
    have hs : 0 < Real.sin y := sin_pos_Ioo hy
    have hr : 0 < r y := r_pos y
    have halg : (1 - z y) * (z y - 7) = z y * (1 - z y) - 7 * (1 - z y) := by ring
    rw [halg, Complex.div_ofReal_re, Complex.sub_re, pow_one, pow_zero, one_mul]
    have h7 : (7 * (1 - z y)).re = 7 * (1 - z y).re := by simp
    rw [h7]
    field_simp [hs.ne', hr.ne']
  have hint : IntervalIntegrable (fun y => g 1 y - 7 * g 0 y)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (intervalIntegrable_g 1).sub ((intervalIntegrable_g 0).const_mul 7)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by positivity : (0 : ℝ) ≤ Real.pi / 2) (continuousOn_F 0) hderiv hint
  rw [F_endpoints 0, intervalIntegral.integral_sub (intervalIntegrable_g 1)
    ((intervalIntegrable_g 0).const_mul 7), intervalIntegral.integral_const_mul] at hftc
  unfold D
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at hftc ⊢
  linarith

lemma D_rec (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) + 1) * D (m + 1) - 7 * (2 * (m : ℝ) + 1) * D m + (m : ℝ) * D (m - 1) =
      -4 * Real.sqrt 3 / Real.pi := by
  have hderiv : ∀ y ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivAt (F m)
        (((m : ℝ) + 1) * g (m + 1) y - 7 * (2 * (m : ℝ) + 1) * g m y + (m : ℝ) * g (m - 1) y) y := by
    intro y hy
    have hz := hasDerivAt_z hy
    have hA := hasDerivAt_A hy
    have hzm : HasDerivAt (fun t => z t ^ m)
        ((m : ℂ) * z y ^ (m - 1) *
          ((((-(2 + Real.cos y ^ 2) / (Real.cos y * r y) : ℝ) : ℂ) + Complex.I) * z y)) y :=
      hz.pow m
    have hmul := hzm.mul hA
    have hF : HasDerivAt (F m)
        (((m : ℂ) * z y ^ (m - 1) *
            ((((-(2 + Real.cos y ^ 2) / (Real.cos y * r y) : ℝ) : ℂ) + Complex.I) * z y) * A y +
          z y ^ m * (((1 - z y) * (z y - 7)) / ((Real.sin y * r y : ℝ) : ℂ))).re) y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hmul
    convert hF using 1
    rw [g_eq_on_Ioo hy (m + 1), g_eq_on_Ioo hy m, g_eq_on_Ioo hy (m - 1)]
    have h1 : (m : ℂ) * z y ^ (m - 1) *
        ((((-(2 + Real.cos y ^ 2) / (Real.cos y * r y) : ℝ) : ℂ) + Complex.I) * z y) * A y =
        (m : ℂ) * z y ^ (m - 1) *
          ((((-(2 + Real.cos y ^ 2) / (Real.cos y * r y) : ℝ) : ℂ) + Complex.I) * z y * A y) := by
      ring
    rw [h1, dz_mul_A hy]
    have hpow_m : z y ^ m = z y ^ (m - 1) * z y := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    have hpow_m1 : z y ^ (m + 1) = z y ^ (m - 1) * z y ^ 2 := by
      conv_lhs => rw [show m + 1 = (m - 1) + 2 by omega, pow_add]
    have hcomb : (m : ℂ) * z y ^ (m - 1) *
          (((1 - z y) * (z y ^ 2 - 14 * z y + 1)) / ((Real.sin y * r y : ℝ) : ℂ)) +
        z y ^ m * (((1 - z y) * (z y - 7)) / ((Real.sin y * r y : ℝ) : ℂ)) =
        ((((m : ℝ) + 1 : ℝ) : ℂ) * (z y ^ (m + 1) * (1 - z y)) -
         (((7 * (2 * (m : ℝ) + 1) : ℝ) : ℂ) * (z y ^ m * (1 - z y))) +
         ((m : ℝ) : ℂ) * (z y ^ (m - 1) * (1 - z y))) / ((Real.sin y * r y : ℝ) : ℂ) := by
      rw [hpow_m, hpow_m1]
      push_cast
      ring
    rw [hcomb, Complex.div_ofReal_re, Complex.add_re, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hs : 0 < Real.sin y := sin_pos_Ioo hy
    have hr : 0 < r y := r_pos y
    field_simp [hs.ne', hr.ne']
  have hint : IntervalIntegrable
      (fun y => ((m : ℝ) + 1) * g (m + 1) y - 7 * (2 * (m : ℝ) + 1) * g m y +
        (m : ℝ) * g (m - 1) y) MeasureTheory.volume 0 (Real.pi / 2) :=
    (((intervalIntegrable_g (m + 1)).const_mul _).sub
      ((intervalIntegrable_g m).const_mul _)).add ((intervalIntegrable_g (m - 1)).const_mul _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by positivity : (0 : ℝ) ≤ Real.pi / 2) (continuousOn_F m) hderiv hint
  rw [F_endpoints m,
    intervalIntegral.integral_add
      (((intervalIntegrable_g (m + 1)).const_mul _).sub ((intervalIntegrable_g m).const_mul _))
      ((intervalIntegrable_g (m - 1)).const_mul _),
    intervalIntegral.integral_sub
      ((intervalIntegrable_g (m + 1)).const_mul _) ((intervalIntegrable_g m).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  unfold D
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at hftc ⊢
  linarith

/-! ### Part 6: Constructing `s` and `u` and closing `main` -/

def du : ℕ → ℚ
  | 0 => 0
  | 1 => -2
  | m + 2 => (7 * (2 * (m + 1 : ℚ) + 1) * du (m + 1) - (m + 1 : ℚ) * du m - 2) / (m + 2 : ℚ)

lemma D_eq_formula (m : ℕ) :
    D m = (legendre7 m : ℝ) / 3 + 2 * Real.sqrt 3 / Real.pi * (du m : ℝ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      rw [D_zero, legendre7_zero, du]
      norm_num
    | 1 =>
      rw [D_one, D_zero, legendre7_one, du]
      push_cast; ring
    | m' + 2 =>
      have hD := D_rec (m' + 1) (by omega)
      have hP := legendre7_rec (m' + 1) (by omega)
      have hPR : ((m' : ℝ) + 2) * (legendre7 (m' + 2) : ℝ) -
          7 * (2 * (m' : ℝ) + 3) * (legendre7 (m' + 1) : ℝ) +
          ((m' : ℝ) + 1) * (legendre7 m' : ℝ) = 0 := by
        have : (((m' + 1 : ℕ) : ℝ) + 1) * (legendre7 (m' + 1 + 1) : ℝ) -
            7 * (2 * ((m' + 1 : ℕ) : ℝ) + 1) * (legendre7 (m' + 1) : ℝ) +
            ((m' + 1 : ℕ) : ℝ) * (legendre7 (m' + 1 - 1) : ℝ) = 0 := by
          exact_mod_cast hP
        rw [show m' + 1 - 1 = m' by omega] at this
        push_cast at this
        linarith
      have hduR : ((m' : ℝ) + 2) * (du (m' + 2) : ℝ) =
          7 * (2 * (m' : ℝ) + 3) * (du (m' + 1) : ℝ) - ((m' : ℝ) + 1) * (du m' : ℝ) - 2 := by
        have hdef : du (m' + 2) =
            (7 * (2 * ((m' : ℚ) + 1) + 1) * du (m' + 1) - ((m' : ℚ) + 1) * du m' - 2) /
              ((m' : ℚ) + 2) := by
          simp [du]
        have hneQ : ((m' : ℚ) + 2) ≠ 0 := by positivity
        have hmulQ : ((m' : ℚ) + 2) * du (m' + 2) =
            7 * (2 * ((m' : ℚ) + 1) + 1) * du (m' + 1) - ((m' : ℚ) + 1) * du m' - 2 := by
          rw [hdef]; field_simp [hneQ]
        have hmulR : (((m' : ℚ) + 2) * du (m' + 2) : ℚ) =
            (7 * (2 * ((m' : ℚ) + 1) + 1) * du (m' + 1) - ((m' : ℚ) + 1) * du m' - 2 : ℚ) := hmulQ
        have := congrArg (fun q : ℚ => (q : ℝ)) hmulR
        push_cast at this
        linarith
      have ih1 := ih (m' + 1) (by omega)
      have ih0 := ih m' (by omega)
      rw [show m' + 1 - 1 = m' by omega] at hD
      rw [ih1, ih0] at hD
      have hne : ((m' : ℝ) + 2) ≠ 0 := by positivity
      have hD' : ((m' : ℝ) + 2) * D (m' + 2) =
          ((m' : ℝ) + 2) * ((legendre7 (m' + 2) : ℝ) / 3 +
            2 * Real.sqrt 3 / Real.pi * (du (m' + 2) : ℝ)) := by
        push_cast at hD
        linear_combination hD - hPR / 3 - (2 * Real.sqrt 3 / Real.pi) * hduR
      exact mul_left_cancel₀ hne hD'

def sSeq (n : ℕ) : ℚ := ∑ m ∈ Finset.range n, (legendre7 m : ℚ) / 3
def uSeq (n : ℕ) : ℚ := ∑ m ∈ Finset.range n, du m

lemma main_proof :
    ∃ s u : ℕ → ℚ,
      (∀ n : ℕ, R n 0 = (s n : ℝ) + 2 * Real.sqrt 3 / Real.pi * (u n : ℝ)) ∧
      s 0 = 0 ∧
      ∀ n : ℕ, 1 ≤ n → s n = s (n - 1) + (legendre7 (n - 1) : ℚ) / 3 := by
  refine ⟨sSeq, uSeq, ?_, ?_, ?_⟩
  · intro n
    rw [R_eq_sum_D]
    have hsum : ∑ m ∈ Finset.range n, D m =
        ∑ m ∈ Finset.range n, ((legendre7 m : ℝ) / 3 + 2 * Real.sqrt 3 / Real.pi * (du m : ℝ)) :=
      Finset.sum_congr rfl fun m _ => D_eq_formula m
    rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold sSeq uSeq
    push_cast
    rfl
  · simp [sSeq]
  · intro n hn
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [sSeq, Finset.sum_range_succ]

end OeisA355585Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a355585.main :=
  OeisA355585Proof.main_proof
