import OMAStatements.S_arxiv_1805_02126
import Mathlib

open OMA.S_arxiv_1805_02126

namespace OMA.P_arxiv_1805_02126

lemma sum_choose_le (m : ℕ) (S : Finset ℕ) : ∑ k ∈ S, m.choose k ≤ 2 ^ m := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k => k ≤ m)]
  have h0 : ∑ k ∈ S.filter (fun k => ¬ k ≤ m), m.choose k = 0 :=
    Finset.sum_eq_zero (fun k hk => Nat.choose_eq_zero_of_lt (by
      simp only [Finset.mem_filter] at hk
      omega))
  rw [h0, add_zero, ← Nat.sum_range_choose m]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_filter] at hk
    simp only [Finset.mem_range]
    omega
  · intros
    positivity

lemma sumA (m n : ℕ) : ∑ I ∈ Finset.range n, m.choose (2 * (I + 1)) + 1 ≤ 2 ^ m := by
  have hinj : Set.InjOn (fun I => 2 * (I + 1)) (Finset.range n : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  have h0 : 0 ∉ (Finset.range n).image (fun I => 2 * (I + 1)) := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro I _ h
    omega
  have := sum_choose_le m (insert 0 ((Finset.range n).image (fun I => 2 * (I + 1))))
  rw [Finset.sum_insert h0, Finset.sum_image hinj, Nat.choose_zero_right] at this
  omega

lemma sumB (m n N : ℕ) (hN : 2 * n + 4 ≤ N) (hNe : Even N) :
    ∑ I ∈ Finset.range n, m.choose (N - 2 - 2 * (I + 1)) + m.choose 1 ≤ 2 ^ m := by
  obtain ⟨r, hr⟩ := hNe
  have hinj : Set.InjOn (fun I => N - 2 - 2 * (I + 1)) (Finset.range n : Set ℕ) := by
    intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only at h
    omega
  have h1 : 1 ∉ (Finset.range n).image (fun I => N - 2 - 2 * (I + 1)) := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro I hI h
    omega
  have := sum_choose_le m (insert 1 ((Finset.range n).image (fun I => N - 2 - 2 * (I + 1))))
  rw [Finset.sum_insert h1, Finset.sum_image hinj] at this
  omega

end OMA.P_arxiv_1805_02126

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_02126.main := by
  intro N hNe hN6
  have hcol : ∀ j : Fin (N / 2 - 2), ∑ i ∈ Finset.univ.erase j, |M N i j| < |M N j j| := by
    intro j
    have hjn : j.val < N / 2 - 2 := j.isLt
    have hoff : ∀ i ∈ Finset.univ.erase j, |M N i j| ≤
        ((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℝ)
          + ((2 * (j.val + 1)).choose (N - 2 - 2 * (i.val + 1)) : ℝ) := by
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hne : ¬ (2 * (i.val + 1) = 2 * (j.val + 1)) := by
        intro h
        apply hij
        ext
        omega
      simp only [M, Matrix.of_apply, hne, if_false, add_zero]
      have ha : (0 : ℝ) ≤ ((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℝ) := Nat.cast_nonneg _
      have hb : (0 : ℝ) ≤ ((2 * (j.val + 1)).choose (N - 2 - 2 * (i.val + 1)) : ℝ) :=
        Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
    have hsum := Finset.sum_le_sum hoff
    have herase := Finset.sum_erase_add (Finset.univ : Finset (Fin (N / 2 - 2)))
      (fun i : Fin (N / 2 - 2) => ((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℝ)
          + ((2 * (j.val + 1)).choose (N - 2 - 2 * (i.val + 1)) : ℝ)) (Finset.mem_univ j)
    have hsplit : ∑ i : Fin (N / 2 - 2), (((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℝ)
          + ((2 * (j.val + 1)).choose (N - 2 - 2 * (i.val + 1)) : ℝ))
        = ∑ i : Fin (N / 2 - 2), ((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℝ)
          + ∑ i : Fin (N / 2 - 2), ((2 * (j.val + 1)).choose (N - 2 - 2 * (i.val + 1)) : ℝ) :=
      Finset.sum_add_distrib
    have e1 : ∑ i : Fin (N / 2 - 2), ((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℝ)
        = ((∑ I ∈ Finset.range (N / 2 - 2), (2 * (j.val + 1)).choose (2 * (I + 1)) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Fin.sum_univ_eq_sum_range
        (fun I => ((2 * (j.val + 1)).choose (2 * (I + 1)) : ℝ)) (N / 2 - 2)
    have e2 : ∑ i : Fin (N / 2 - 2), ((2 * (j.val + 1)).choose (N - 2 - 2 * (i.val + 1)) : ℝ)
        = ((∑ I ∈ Finset.range (N / 2 - 2),
            (2 * (j.val + 1)).choose (N - 2 - 2 * (I + 1)) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Fin.sum_univ_eq_sum_range
        (fun I => ((2 * (j.val + 1)).choose (N - 2 - 2 * (I + 1)) : ℝ)) (N / 2 - 2)
    have hA := OMA.P_arxiv_1805_02126.sumA (2 * (j.val + 1)) (N / 2 - 2)
    have hB := OMA.P_arxiv_1805_02126.sumB (2 * (j.val + 1)) (N / 2 - 2) N (by omega) hNe
    rw [Nat.choose_one_right] at hB
    have hA' : ((∑ I ∈ Finset.range (N / 2 - 2), (2 * (j.val + 1)).choose (2 * (I + 1)) : ℕ) : ℝ)
        + 1 ≤ (2 : ℝ) ^ (2 * (j.val + 1)) := by exact_mod_cast hA
    have hB' : ((∑ I ∈ Finset.range (N / 2 - 2),
        (2 * (j.val + 1)).choose (N - 2 - 2 * (I + 1)) : ℕ) : ℝ)
        + 2 * ((j.val : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * (j.val + 1)) := by exact_mod_cast hB
    rw [hsplit, e1, e2] at herase
    have hdiag : M N j j = 1 - ((2 * (j.val + 1)).choose (N - 2 - 2 * (j.val + 1)) : ℝ)
        + (1 - 2 * (2 : ℝ) ^ (2 * (j.val + 1))) := by
      simp only [M, Matrix.of_apply, if_true, Nat.choose_self, Nat.cast_one]
      ring
    have hβ : (0 : ℝ) ≤ ((2 * (j.val + 1)).choose (N - 2 - 2 * (j.val + 1)) : ℝ) :=
      Nat.cast_nonneg _
    have hP : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (j.val + 1)) := one_le_pow₀ (by norm_num)
    rw [hdiag, abs_of_nonpos (by linarith)]
    simp only [Nat.choose_self, Nat.cast_one] at herase
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨hcol, ?_⟩
  apply det_ne_zero_of_sum_col_lt_diag
  intro k
  simp only [Real.norm_eq_abs]
  exact hcol k
