import OMAStatements.S_arxiv_2308_06563
import Mathlib

/-!
Key identity: h39 (j + 1) = s j * h39 j, since s (j + 1) - 1 = s j * (s j - 1). Hence s n is the
product of the earlier terms plus one, every s i with i < n divides h39 n, and the sum S n of the
quotients h39 n / s i (i < n) satisfies S n + 1 = h39 n. A common divisor of the remaining weights
divides two numbers differing by one, so the gcds are 1. For Theorem 3.2 write s (n - 1) = e + 3:
then h32 n = (e + 2) * (2 e + 3), the first weights are (2 e + 3) * (h39 (n - 1) / s i) and sum to
(2 e + 3) * (e + 1); the last two weights are e + 2 and e + 1.
-/

open OMA.S_arxiv_2308_06563 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_06563.main := by
  have F0 : ∀ j, 2 ≤ sylvester j := by
    intro j
    induction j with
    | zero => exact le_refl 2
    | succ j ih =>
      show 2 ≤ sylvester j * (sylvester j - 1) + 1
      have h1 : 1 ≤ sylvester j - 1 := by omega
      have h2 : 2 * 1 ≤ sylvester j * (sylvester j - 1) := Nat.mul_le_mul ih h1
      omega
  have F3 : ∀ j, 3 ≤ sylvester (j + 1) := by
    intro j
    show 3 ≤ sylvester j * (sylvester j - 1) + 1
    have ih := F0 j
    have h1 : 1 ≤ sylvester j - 1 := by omega
    have h2 : 2 * 1 ≤ sylvester j * (sylvester j - 1) := Nat.mul_le_mul ih h1
    omega
  have hd2 : ∀ j, h39 (j + 1) = sylvester j * h39 j := by
    intro j
    show sylvester j * (sylvester j - 1) + 1 - 1 = sylvester j * (sylvester j - 1)
    omega
  have hdvd : ∀ n, ∀ i < n, sylvester i ∣ h39 n := by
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
  have hS : ∀ k, (∑ i ∈ range (k + 1), h39 (k + 1) / sylvester i) + 1 = h39 (k + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hpos : 0 < sylvester (k + 1) := by have := F0 (k + 1); omega
      rw [sum_range_succ, hd2 (k + 1), Nat.mul_div_cancel_left _ hpos]
      have hsum : ∑ i ∈ range (k + 1), sylvester (k + 1) * h39 (k + 1) / sylvester i =
          sylvester (k + 1) * ∑ i ∈ range (k + 1), h39 (k + 1) / sylvester i := by
        rw [mul_sum]
        refine sum_congr rfl (fun i hi => ?_)
        exact Nat.mul_div_assoc _ (hdvd (k + 1) i (by simpa using hi))
      rw [hsum]
      set A := ∑ i ∈ range (k + 1), h39 (k + 1) / sylvester i with hA
      have e1 : h39 (k + 1) = A + 1 := ih.symm
      have e2 : sylvester (k + 1) = A + 2 := by
        have := F0 (k + 1)
        have e3 : sylvester (k + 1) - 1 = A + 1 := e1
        omega
      rw [e1, e2]
      ring
  have key : ∀ g x y : ℕ, g ∣ x → g ∣ x * y + 1 → g = 1 := fun g x y h1 h2 =>
    Nat.dvd_one.mp ((Nat.dvd_add_right (Dvd.dvd.mul_right h1 y)).mp h2)
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [prod_range_succ]
      show sylvester n * (sylvester n - 1) + 1 = _
      rw [ih, Nat.add_sub_cancel]
      ring
  · intro n
    induction n with
    | zero => norm_num [sylvester]
    | succ n ih =>
      rw [sum_range_succ, ih]
      have h1 : 1 ≤ sylvester n := by have := F0 n; omega
      have hc : ((sylvester (n + 1) : ℕ) : ℚ) =
          (sylvester n : ℚ) * ((sylvester n : ℚ) - 1) + 1 := by
        show ((sylvester n * (sylvester n - 1) + 1 : ℕ) : ℚ) = _
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
      have ha : (2 : ℚ) ≤ sylvester n := by exact_mod_cast F0 n
      have ha1 : (sylvester n : ℚ) - 1 ≠ 0 := by linarith
      have ha2 : (sylvester n : ℚ) ≠ 0 := by linarith
      rw [hc, add_sub_cancel_right]
      field_simp
      ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hl : w39 (k + 1) (k + 1) = 1 := if_neg (lt_irrefl _)
    have hc : ∑ i ∈ range (k + 1), w39 (k + 1) i =
        ∑ i ∈ range (k + 1), h39 (k + 1) / sylvester i :=
      sum_congr rfl (fun i hi => if_pos (by simpa using hi))
    refine ⟨fun i hi => hdvd _ i hi, ?_, ?_, ?_⟩
    · intro i _
      unfold w39
      split_ifs with h
      · exact Nat.div_dvd_of_dvd (hdvd _ i h)
      · exact one_dvd _
    · rw [sum_range_succ, hl, hc, hS k]
    · intro j hj
      have hg : ∀ i, i ≠ j → i ≤ k + 1 →
          ((range (k + 1 + 1)).erase j).gcd (w39 (k + 1)) ∣ w39 (k + 1) i :=
        fun i h1 h2 => gcd_dvd (mem_erase.mpr ⟨h1, mem_range.mpr (by omega)⟩)
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · have := hg (k + 1) (by omega) le_rfl
        rw [hl] at this
        exact Nat.dvd_one.mp this
      · have hS1 : ((range (k + 1 + 1)).erase j).gcd (w39 (k + 1)) ∣
            ∑ i ∈ range (k + 1), h39 (k + 1) / sylvester i := by
          rw [← hc]
          exact dvd_sum (fun i hi => hg i (by simp at hi; omega) (by simp at hi; omega))
        have h0 : ((range (k + 1 + 1)).erase j).gcd (w39 (k + 1)) ∣ h39 (k + 1) := by
          refine (hg 0 (by omega) (by omega)).trans ?_
          unfold w39
          rw [if_pos (Nat.succ_pos k)]
          exact Nat.div_dvd_of_dvd (hdvd _ 0 (Nat.succ_pos k))
        rw [← hS k] at h0
        exact Nat.dvd_one.mp ((Nat.dvd_add_right hS1).mp h0)
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    obtain ⟨e, he⟩ : ∃ e, sylvester (k + 1) = e + 3 :=
      ⟨sylvester (k + 1) - 3, by have := F3 k; omega⟩
    have hh39 : h39 (k + 1) = e + 2 := by
      show sylvester (k + 1) - 1 = e + 2
      omega
    have hh32 : h32 (k + 2) = (e + 2) * (2 * e + 3) := by
      show (sylvester (k + 1) - 1) * (2 * sylvester (k + 1) - 3) = _
      rw [he, show e + 3 - 1 = e + 2 by omega, show 2 * (e + 3) - 3 = 2 * e + 3 by omega]
    have hsi : ∀ i, i ≤ k → sylvester i ∣ e + 2 := by
      intro i hi
      rw [← hh39]
      exact hdvd (k + 1) i (by omega)
    have hwA : ∀ i, i ≤ k → w32 (k + 2) i = h32 (k + 2) / sylvester i := by
      intro i hi
      unfold w32
      rw [if_pos (show i + 2 ≤ k + 2 by omega)]
    have hwB : w32 (k + 2) (k + 1) = e + 2 := by
      unfold w32
      rw [if_neg (show ¬ (k + 1 + 2 ≤ k + 2) by omega), if_pos (show k + 1 + 1 = k + 2 by rfl)]
      show sylvester (k + 1) - 1 = e + 2
      omega
    have hwC : w32 (k + 2) (k + 2) = e + 1 := by
      unfold w32
      rw [if_neg (show ¬ (k + 2 + 2 ≤ k + 2) by omega),
        if_neg (show ¬ (k + 2 + 1 = k + 2) by omega)]
      show sylvester (k + 1) - 2 = e + 1
      omega
    have hA : ∀ i, i + 2 ≤ k + 2 → sylvester i ∣ h32 (k + 2) := by
      intro i hi
      rw [hh32]
      exact Dvd.dvd.mul_right (hsi i (by omega)) _
    have hsumA : ∑ i ∈ range (k + 1), w32 (k + 2) i = (2 * e + 3) * (e + 1) := by
      have h1 : ∑ i ∈ range (k + 1), w32 (k + 2) i =
          (2 * e + 3) * ∑ i ∈ range (k + 1), h39 (k + 1) / sylvester i := by
        rw [mul_sum]
        refine sum_congr rfl (fun i hi => ?_)
        have hi' : i ≤ k := by simp at hi; omega
        rw [hwA i hi', hh32, hh39, mul_comm (e + 2), Nat.mul_div_assoc _ (hsi i hi')]
      have hSv : ∑ i ∈ range (k + 1), h39 (k + 1) / sylvester i = e + 1 := by
        have := hS k
        omega
      rw [h1, hSv]
    refine ⟨hA, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · rw [hwA i (by omega)]
        exact Nat.div_dvd_of_dvd (hA i (by omega))
      · obtain rfl : i = k + 1 := by omega
        rw [hwB, hh32]
        exact dvd_mul_right _ _
    · rw [sum_range_succ, sum_range_succ, hsumA, hwB, hwC, hh32]
      ring
    · show ∑ i ∈ range (k + 1), w32 (k + 2) i =
        (2 * sylvester (k + 1) - 3) * (sylvester (k + 1) - 2)
      rw [hsumA, he, show 2 * (e + 3) - 3 = 2 * e + 3 by omega, show e + 3 - 2 = e + 1 by omega]
    · intro j hj
      have hg : ∀ i, i ≠ j → i ≤ k + 2 →
          ((range (k + 2 + 1)).erase j).gcd (w32 (k + 2)) ∣ w32 (k + 2) i :=
        fun i h1 h2 => gcd_dvd (mem_erase.mpr ⟨h1, mem_range.mpr (by omega)⟩)
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · have h1 := hg (k + 2) (by omega) le_rfl
        have h2 := hg (k + 1) (by omega) (by omega)
        rw [hwC] at h1
        rw [hwB, show e + 2 = (e + 1) * 1 + 1 by ring] at h2
        exact key _ _ _ h1 h2
      · rcases Nat.lt_or_ge j (k + 2) with h3 | h3
        · have h1 := hg (k + 2) (by omega) le_rfl
          rw [hwC] at h1
          have h2 := (hg 0 (by omega) (by omega)).trans
            (show w32 (k + 2) 0 ∣ h32 (k + 2) by
              rw [hwA 0 (Nat.zero_le k)]
              exact Nat.div_dvd_of_dvd (hA 0 (by omega)))
          rw [hh32, show (e + 2) * (2 * e + 3) = (e + 1) * (2 * e + 5) + 1 by ring] at h2
          exact key _ _ _ h1 h2
        · have h1 := hg (k + 1) (by omega) (by omega)
          rw [hwB] at h1
          have h2 : ((range (k + 2 + 1)).erase j).gcd (w32 (k + 2)) ∣
              ∑ i ∈ range (k + 1), w32 (k + 2) i :=
            dvd_sum (fun i hi => hg i (by simp at hi; omega) (by simp at hi; omega))
          rw [hsumA, show (2 * e + 3) * (e + 1) = (e + 2) * (2 * e + 1) + 1 by ring] at h2
          exact key _ _ _ h1 h2
