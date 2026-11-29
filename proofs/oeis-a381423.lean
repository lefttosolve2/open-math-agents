import OMAStatements.S_oeis_a381423
import Mathlib

/-!
# Proof of A381423: first differences of maximal Hermite coefficient exponents

We prove that for every `n : ℕ`, there exists a smallest exponent `j ≤ n` attaining the maximal
(signed) coefficient of the physicists' Hermite polynomial `H_n`, and that consecutive such
exponents satisfy `j' - j ∈ {1, -3}`.
-/

namespace OMA.A381423Proof

open Finset OMA.S_oeis_a381423

private def hermitePos (n m : ℕ) : ℚ :=
  (n.factorial : ℚ) * 2 ^ (n - 4 * m) /
    (((2 * m).factorial : ℚ) * ((n - 4 * m).factorial : ℚ))

private def P (n m : ℕ) : ℕ :=
  (n - 4 * m) * (n - 4 * m - 1) * (n - 4 * m - 2) * (n - 4 * m - 3)

private def Q (m : ℕ) : ℕ :=
  16 * (2 * m + 1) * (2 * m + 2)

private lemma coeff_physicistsHermite_of_eq (n r : ℕ) (hr : 2 * r ≤ n) :
    (physicistsHermite n).coeff (n - 2 * r) =
      (-1 : ℚ) ^ r * n.factorial * 2 ^ (n - 2 * r) /
        (r.factorial * (n - 2 * r).factorial) := by
  unfold physicistsHermite
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
  · simp
  · intro k hk hkr
    simp only [Polynomial.coeff_monomial]
    rw [if_neg]
    have hk' : 2 * k ≤ n := by
      rw [Finset.mem_range] at hk
      omega
    omega
  · intro hr'
    exfalso
    apply hr'
    rw [Finset.mem_range]
    omega

private lemma coeff_eq_hermitePos (n m : ℕ) (hm : 4 * m ≤ n) :
    (physicistsHermite n).coeff (n - 4 * m) = hermitePos n m := by
  have h := coeff_physicistsHermite_of_eq n (2 * m) (by omega)
  have h4 : 2 * (2 * m) = 4 * m := by omega
  rw [h4] at h
  rw [h]
  unfold hermitePos
  have hneg : (-1 : ℚ) ^ (2 * m) = 1 := by
    rw [pow_mul]
    norm_num
  rw [hneg, one_mul]

private lemma hermitePos_pos (n m : ℕ) : 0 < hermitePos n m := by
  unfold hermitePos
  positivity

private lemma exists_four_mul_of_coeff_pos (n j : ℕ)
    (hpos : 0 < (physicistsHermite n).coeff j) :
    ∃ m : ℕ, 4 * m ≤ n ∧ j = n - 4 * m := by
  have hne : (physicistsHermite n).coeff j ≠ 0 := ne_of_gt hpos
  unfold physicistsHermite at hne
  rw [Polynomial.finsetSum_coeff] at hne
  obtain ⟨r, hr, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hr_le : 2 * r ≤ n := by
    rw [Finset.mem_range] at hr
    omega
  simp only [Polynomial.coeff_monomial] at hterm
  by_cases hj : n - 2 * r = j
  · subst hj
    rw [coeff_physicistsHermite_of_eq n r hr_le] at hpos
    rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨m, by omega, by omega⟩
    · exfalso
      rw [hm] at hpos
      have hneg : (-1 : ℚ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [hneg] at hpos
      have hpos' : (0 : ℚ) <
          (n.factorial : ℚ) * 2 ^ (n - 2 * (2 * m + 1)) /
            (((2 * m + 1).factorial : ℚ) * ((n - 2 * (2 * m + 1)).factorial : ℚ)) := by
        positivity
      have heq : (-1 : ℚ) * (n.factorial : ℚ) * 2 ^ (n - 2 * (2 * m + 1)) /
            (((2 * m + 1).factorial : ℚ) * ((n - 2 * (2 * m + 1)).factorial : ℚ)) =
          -((n.factorial : ℚ) * 2 ^ (n - 2 * (2 * m + 1)) /
            (((2 * m + 1).factorial : ℚ) * ((n - 2 * (2 * m + 1)).factorial : ℚ))) := by
        ring
      linarith
  · simp [hj] at hterm

private lemma hermitePos_ratio (n m : ℕ) (hm : 4 * (m + 1) ≤ n) :
    hermitePos n (m + 1) * (Q m : ℚ) = hermitePos n m * (P n m : ℚ) := by
  set d := n - 4 * (m + 1) with hd_def
  have hd4 : n - 4 * m = d + 4 := by omega
  have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
  unfold hermitePos P Q
  rw [← hd_def, hd4, h2m]
  have hs3 : d + 4 - 1 = d + 3 := by omega
  have hs2 : d + 4 - 2 = d + 2 := by omega
  have hs1 : d + 4 - 3 = d + 1 := by omega
  rw [hs3, hs2, hs1]
  have hfac1 : ((d + 4).factorial : ℚ) =
      ((d + 4 : ℕ) : ℚ) * ((d + 3 : ℕ) : ℚ) * ((d + 2 : ℕ) : ℚ) * ((d + 1 : ℕ) : ℚ) *
        (d.factorial : ℚ) := by
    simp only [Nat.factorial_succ, Nat.cast_mul]
    ring
  have hfac2 : ((2 * m + 2).factorial : ℚ) =
      ((2 * m + 2 : ℕ) : ℚ) * ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).factorial : ℚ) := by
    simp only [Nat.factorial_succ, Nat.cast_mul]
    ring
  have hpow : (2 : ℚ) ^ (d + 4) = 16 * (2 : ℚ) ^ d := by
    rw [pow_add]
    norm_num
    ring
  rw [hfac1, hfac2, hpow]
  have hne1 : ((2 * m).factorial : ℚ) ≠ 0 := by positivity
  have hne2 : (d.factorial : ℚ) ≠ 0 := by positivity
  have hne3 : ((2 * m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne4 : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne5 : ((d + 4 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne6 : ((d + 3 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne7 : ((d + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne8 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma P_mono {n₁ m₁ n₂ m₂ : ℕ} (h : n₁ - 4 * m₁ ≤ n₂ - 4 * m₂) :
    P n₁ m₁ ≤ P n₂ m₂ := by
  unfold P
  gcongr

private lemma Q_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : Q m₁ ≤ Q m₂ := by
  unfold Q
  gcongr

private lemma exists_isSmallestMax (n : ℕ) : ∃ j : ℕ, IsSmallestMax n j := by
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun k => (physicistsHermite n).coeff k) hne
  let S := (Finset.range (n + 1)).filter
    (fun k => (physicistsHermite n).coeff k = (physicistsHermite n).coeff j₀)
  have hSne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, rfl⟩⟩
  refine ⟨S.min' hSne, ?_, ?_, ?_⟩
  · have hmem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
  · intro k hk
    have hmem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    rw [hmem.2]
    exact hmax k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · intro k hk heq
    have hmem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    rw [hmem.2] at heq
    exact Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), heq⟩)

private lemma isSmallestMax_pos_form {n j : ℕ} (hj : IsSmallestMax n j) :
    ∃ m : ℕ, 4 * m ≤ n ∧ j = n - 4 * m := by
  have h0 : (physicistsHermite n).coeff n ≤ (physicistsHermite n).coeff j :=
    hj.2.1 n le_rfl
  have hpos_n : 0 < (physicistsHermite n).coeff n := by
    have := coeff_eq_hermitePos n 0 (by omega)
    simp only [Nat.mul_zero, Nat.sub_zero] at this
    rw [this]
    exact hermitePos_pos n 0
  exact exists_four_mul_of_coeff_pos n j (lt_of_lt_of_le hpos_n h0)

private lemma Q_le_P_pred_of_isSmallestMax {n m : ℕ} (hm : 4 * m ≤ n) (hm0 : 0 < m)
    (hj : IsSmallestMax n (n - 4 * m)) : Q (m - 1) ≤ P n (m - 1) := by
  have hle : (physicistsHermite n).coeff (n - 4 * (m - 1)) ≤
      (physicistsHermite n).coeff (n - 4 * m) :=
    hj.2.1 (n - 4 * (m - 1)) (Nat.sub_le _ _)
  rw [coeff_eq_hermitePos n (m - 1) (by omega), coeff_eq_hermitePos n m hm] at hle
  have hrat := hermitePos_ratio n (m - 1) (by omega)
  have hm1 : m - 1 + 1 = m := by omega
  rw [hm1] at hrat
  have hpos : 0 < hermitePos n (m - 1) := hermitePos_pos n (m - 1)
  have hQ_pos : (0 : ℚ) ≤ (Q (m - 1) : ℚ) := by positivity
  have hmul : hermitePos n (m - 1) * (Q (m - 1) : ℚ) ≤ hermitePos n (m - 1) * (P n (m - 1) : ℚ) := by
    rw [← hrat]
    exact mul_le_mul_of_nonneg_right hle hQ_pos
  have hq : (Q (m - 1) : ℚ) ≤ (P n (m - 1) : ℚ) := le_of_mul_le_mul_left hmul hpos
  exact_mod_cast hq

private lemma P_lt_Q_of_isSmallestMax {n m : ℕ} (hm : 4 * (m + 1) ≤ n)
    (hj : IsSmallestMax n (n - 4 * m)) : P n m < Q m := by
  have hle : (physicistsHermite n).coeff (n - 4 * (m + 1)) ≤
      (physicistsHermite n).coeff (n - 4 * m) :=
    hj.2.1 (n - 4 * (m + 1)) (Nat.sub_le _ _)
  have hne : (physicistsHermite n).coeff (n - 4 * (m + 1)) ≠
      (physicistsHermite n).coeff (n - 4 * m) := by
    intro heq
    have hmin := hj.2.2 (n - 4 * (m + 1)) (Nat.sub_le _ _) heq
    omega
  have hlt : hermitePos n (m + 1) < hermitePos n m := by
    rw [← coeff_eq_hermitePos n (m + 1) hm, ← coeff_eq_hermitePos n m (by omega)]
    exact lt_of_le_of_ne hle hne
  have hrat := hermitePos_ratio n m hm
  have hpos : 0 < hermitePos n m := hermitePos_pos n m
  have hQ_pos : (0 : ℚ) < (Q m : ℚ) := by
    unfold Q
    positivity
  have hmul : hermitePos n m * (P n m : ℚ) < hermitePos n m * (Q m : ℚ) := by
    rw [← hrat]
    exact mul_lt_mul_of_pos_right hlt hQ_pos
  have hq : (P n m : ℚ) < (Q m : ℚ) := lt_of_mul_lt_mul_left hmul (le_of_lt hpos)
  exact_mod_cast hq

theorem proof_main : (∀ n : ℕ, ∃ j : ℕ, IsSmallestMax n j) ∧
    ∀ n j j' : ℕ, IsSmallestMax n j → IsSmallestMax (n + 1) j' →
      (j' : ℤ) - (j : ℤ) = 1 ∨ (j' : ℤ) - (j : ℤ) = -3 := by
  refine ⟨exists_isSmallestMax, ?_⟩
  intro n j j' hj hj'
  obtain ⟨m, hm, rfl⟩ := isSmallestMax_pos_form hj
  obtain ⟨m', hm', rfl⟩ := isSmallestMax_pos_form hj'
  have hm_le : m ≤ m' := by
    by_contra hlt
    have hlt' : m' < m := Nat.lt_of_not_ge hlt
    have hA : Q (m - 1) ≤ P n (m - 1) := Q_le_P_pred_of_isSmallestMax hm (by omega) hj
    have hB : P (n + 1) m' < Q m' := P_lt_Q_of_isSmallestMax (by omega) hj'
    have hP : P n (m - 1) ≤ P (n + 1) m' := P_mono (by omega)
    have hQ : Q m' ≤ Q (m - 1) := Q_mono (by omega)
    omega
  have hm'_le : m' ≤ m + 1 := by
    by_contra hlt
    have hlt' : m + 1 < m' := Nat.lt_of_not_ge hlt
    have hB : P n m < Q m := P_lt_Q_of_isSmallestMax (by omega) hj
    have hA : Q (m' - 1) ≤ P (n + 1) (m' - 1) := Q_le_P_pred_of_isSmallestMax hm' (by omega) hj'
    have hP : P (n + 1) (m' - 1) ≤ P n m := P_mono (by omega)
    have hQ : Q m ≤ Q (m' - 1) := Q_mono (by omega)
    omega
  have hcases : m' = m ∨ m' = m + 1 := by omega
  rcases hcases with rfl | rfl
  · left
    omega
  · right
    omega

end OMA.A381423Proof

open OMA.A381423Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a381423.main :=
  proof_main
