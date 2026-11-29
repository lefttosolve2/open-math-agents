import OMAReductions.R_Erdos839_erdos_839_parts_i_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ENNReal.Operations
import Mathlib.Order.LiminfLimsup

open Filter
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_i_R1.H1 := by
  intro h a ha hmono hfree
  let S (n : ℕ) := ∑ i ∈ Finset.range n, a i
  have hstep (n : ℕ) : S (n + 1) - S n = a n := by
    simp [S, Finset.sum_range_succ]
  have hblock (j k : ℕ) (hjk : j ≤ k) :
      S (k + 1) - S j = ∑ i ∈ Finset.Icc j k, a i := by
    have hadd : S j + (∑ i ∈ Finset.Icc j k, a i) = S (k + 1) := by
      simpa only [S, Finset.Ico_add_one_right_eq_Icc] using
        (Finset.sum_range_add_sum_Ico a (show j ≤ k + 1 by omega))
    omega
  have hinc (n : ℕ) : S (n + 1) - S n < S (n + 2) - S (n + 1) := by
    change S (n + 1) - S n < S ((n + 1) + 1) - S (n + 1)
    rw [hstep n, hstep (n + 1)]
    exact hmono (Nat.lt_succ_self n)
  have havoid (i j k : ℕ) (hjk : j ≤ k) (hki : k < i) :
      S (i + 1) - S i ≠ S (k + 1) - S j := by
    rw [hstep, hblock j k hjk]
    exact hfree i j k hjk hki
  have hunbounded := h S (by simp [S]) (by simpa [S] using ha 0) hinc havoid
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun M => Filter.le_limsup_of_frequently_le' (Filter.frequently_atTop.mpr ?_)
  intro N
  obtain ⟨n, hn, hlarge⟩ := hunbounded M N
  rw [hstep] at hlarge
  refine ⟨n, hn, le_of_lt ((ENNReal.lt_div_iff_mul_lt
    (Or.inr (ENNReal.natCast_ne_top M)) (Or.inl (ENNReal.natCast_ne_top n))).mpr ?_)⟩
  exact_mod_cast hlarge
