import OMAStatements.S_arxiv_2502_07031
import Mathlib

/-!
Key identity: d2 (j + 1) = s j * d2 j, since s (j + 1) - 1 = s j * (s j - 1). By induction
every s i with i < n divides d2 n, and S n = sum over i < n of d2 n / s i satisfies
S (n + 1) = s n * S n + d2 n, whence S n + 1 = d2 n. The weight sums and divisibilities follow,
using d1 (m + 2) = 2 * d2 (m + 1). The index values are computed by rfl.
-/

open OMA.S_arxiv_2502_07031 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_07031.main := by
  have F0 : ∀ j, 2 ≤ sylvester j := by
    intro j
    induction j with
    | zero => exact le_refl 2
    | succ j ih =>
      show 2 ≤ sylvester j * (sylvester j - 1) + 1
      have h1 : 1 ≤ sylvester j - 1 := by omega
      have h2 : 2 * 1 ≤ sylvester j * (sylvester j - 1) := Nat.mul_le_mul ih h1
      omega
  have hd2 : ∀ j, d2 (j + 1) = sylvester j * d2 j := by
    intro j
    show sylvester j * (sylvester j - 1) + 1 - 1 = sylvester j * (sylvester j - 1)
    omega
  have hdvd : ∀ n, ∀ i < n, sylvester i ∣ d2 n := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rw [hd2]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact Dvd.dvd.mul_left (ih i h) _
      · rw [h]
        exact dvd_mul_right _ _
  have hS : ∀ k, (∑ i ∈ range (k + 1), d2 (k + 1) / sylvester i) + 1 = d2 (k + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hpos : 0 < sylvester (k + 1) := by have := F0 (k + 1); omega
      rw [sum_range_succ, hd2 (k + 1), Nat.mul_div_cancel_left _ hpos]
      have hsum : ∑ i ∈ range (k + 1), sylvester (k + 1) * d2 (k + 1) / sylvester i =
          sylvester (k + 1) * ∑ i ∈ range (k + 1), d2 (k + 1) / sylvester i := by
        rw [mul_sum]
        refine sum_congr rfl (fun i hi => ?_)
        exact Nat.mul_div_assoc _ (hdvd (k + 1) i (by simpa using hi))
      rw [hsum]
      set A := ∑ i ∈ range (k + 1), d2 (k + 1) / sylvester i with hA
      have e1 : d2 (k + 1) = A + 1 := ih.symm
      have e2 : sylvester (k + 1) = A + 2 := by
        have := F0 (k + 1)
        have e3 : sylvester (k + 1) - 1 = A + 1 := e1
        omega
      rw [e1, e2]
      ring
  have hd1 : ∀ m, d1 (m + 2) = 2 * d2 (m + 1) := by
    intro m
    have := F0 (m + 1)
    show 2 * sylvester (m + 1) - 2 = 2 * (sylvester (m + 1) - 1)
    omega
  refine ⟨fun n hn => ?_, rfl, rfl, rfl, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hw2 : ∑ i ∈ range (k + 1 + 1), w2 (k + 1) i = d2 (k + 1) := by
    rw [sum_range_succ]
    have hl : w2 (k + 1) (k + 1) = 1 := if_neg (lt_irrefl _)
    have hc : ∑ i ∈ range (k + 1), w2 (k + 1) i =
        ∑ i ∈ range (k + 1), d2 (k + 1) / sylvester i :=
      sum_congr rfl (fun i hi => if_pos (by simpa using hi))
    rw [hl, hc, hS k]
  have hw1 : ∑ i ∈ range (k + 1 + 1), w1 (k + 1) i = d1 (k + 1) := by
    rcases k with _ | m
    · decide
    · rw [sum_range_succ, sum_range_succ]
      have hl1 : w1 (m + 1 + 1) (m + 1) = 1 := if_neg (by omega)
      have hl2 : w1 (m + 1 + 1) (m + 1 + 1) = 1 := if_neg (by omega)
      have hc : ∑ i ∈ range (m + 1), w1 (m + 1 + 1) i =
          2 * ∑ i ∈ range (m + 1), d2 (m + 1) / sylvester i := by
        rw [mul_sum]
        refine sum_congr rfl (fun i hi => ?_)
        have hi' : i < m + 1 := by simpa using hi
        rw [show w1 (m + 1 + 1) i = d1 (m + 1 + 1) / sylvester i from if_pos (by omega),
          hd1 m]
        exact Nat.mul_div_assoc _ (hdvd (m + 1) i hi')
      rw [hl1, hl2, hc, hd1 m]
      have := hS m
      omega
  refine ⟨fun i hi => hdvd _ i hi, ?_, hw1, ?_, hw2, ?_⟩
  · have := hS k
    omega
  · intro i _
    unfold w1
    split_ifs with h
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hd1 m]
      exact Nat.div_dvd_of_dvd (Dvd.dvd.mul_left (hdvd (m + 1) i (by omega)) 2)
    · exact one_dvd _
  · intro i _
    unfold w2
    split_ifs with h
    · exact Nat.div_dvd_of_dvd (hdvd _ i h)
    · exact one_dvd _
