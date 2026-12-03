import OMAReductions.R_Erdos396_erdos_396_R28
import Mathlib

-- READY step Erdos396.erdos_396.R28.H1 | PR 123292 | by LB1 (claude-code, claude-opus-5-5)

theorem lb1s1_A_aux (b m : ℕ) :
    (2 * b + 1).ascFactorial (2 * m) =
      2 ^ m * (b + m).descFactorial m * ∏ i ∈ Finset.range m, (2 * (b + m - i) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [e, Nat.ascFactorial_succ, Nat.ascFactorial_succ, ih, Finset.prod_range_succ']
    have h1 : 2 * (b + (m + 1) - 0) - 1 = 2 * b + 2 * m + 1 := by omega
    have h2 : ∏ i ∈ Finset.range m, (2 * (b + (m + 1) - (i + 1)) - 1)
        = ∏ i ∈ Finset.range m, (2 * (b + m - i) - 1) := by
      apply Finset.prod_congr rfl
      intro i _
      congr 2
      omega
    rw [h1, h2, show b + (m + 1) = (b + m).succ from rfl, Nat.succ_descFactorial_succ]
    ring

theorem lb1s1_A (a m : ℕ) (h : m ≤ a) :
    (2 * (a - m) + 1).ascFactorial (2 * m) =
      2 ^ m * a.descFactorial m * ∏ i ∈ Finset.range m, (2 * (a - i) - 1) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' h
  have : b + m - m = b := by omega
  rw [this]
  exact lb1s1_A_aux b m

theorem lb1s1_B (k n : ℕ) (h : 2 * (k + 1) ≤ n) :
    2 ^ (k + 1) * (n + 1).ascFactorial (n - 2 * (k + 1)) *
        (∏ i ∈ Finset.range (k + 1), (2 * (n - i) - 1)) =
      (n - (k + 1)).factorial * n.centralBinom := by
  have hK : k + 1 ≤ n := by omega
  have hA := lb1s1_A n (k + 1) hK
  have hsplit := Nat.ascFactorial_mul_ascFactorial (n + 1) (n - 2 * (k + 1)) (2 * (k + 1))
  have e1 : n + 1 + (n - 2 * (k + 1)) = 2 * (n - (k + 1)) + 1 := by omega
  have e2 : n - 2 * (k + 1) + 2 * (k + 1) = n := by omega
  rw [e1, e2] at hsplit
  rw [hA] at hsplit
  have hf := Nat.factorial_mul_ascFactorial n n
  rw [← hsplit] at hf
  have hd := Nat.factorial_mul_descFactorial hK
  have hc : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    exact this
  have hpos : 0 < n.descFactorial (k + 1) := Nat.descFactorial_pos.mpr hK
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hn : 0 < n.factorial := Nat.factorial_pos n
  apply Nat.eq_of_mul_eq_mul_left hn
  rw [show n + n = 2 * n by ring] at hf
  calc n.factorial * ((2 ^ (k + 1) * (n + 1).ascFactorial (n - 2 * (k + 1)) *
          ∏ i ∈ Finset.range (k + 1), (2 * (n - i) - 1)) * n.descFactorial (k + 1))
      = n.factorial * ((n + 1).ascFactorial (n - 2 * (k + 1)) *
          (2 ^ (k + 1) * n.descFactorial (k + 1) * ∏ i ∈ Finset.range (k + 1), (2 * (n - i) - 1))) := by
        ring
    _ = (2 * n).factorial := hf
    _ = n.centralBinom * n.factorial * n.factorial := hc.symm
    _ = n.factorial * n.centralBinom * ((n - (k + 1)).factorial * n.descFactorial (k + 1)) := by
        rw [hd]; ring
    _ = n.factorial * ((n - (k + 1)).factorial * n.centralBinom * n.descFactorial (k + 1)) := by
        ring

theorem lb1s1_C (k n : ℕ) (h : 2 * (k + 1) ≤ n) :
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      n.factorial ∣
        2 ^ (k + 1) * (n + 1).ascFactorial (n - 2 * (k + 1)) *
          ∏ i ∈ Finset.range (k + 1), (2 * (n - i) - 1)) := by
  have hK : k + 1 ≤ n := by omega
  have hd := Nat.factorial_mul_descFactorial hK
  have hB := lb1s1_B k n h
  have hpos : 0 < (n - (k + 1)).factorial := Nat.factorial_pos _
  rw [hB, ← hd]
  exact (Nat.mul_dvd_mul_iff_left hpos).symm

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R28.H1 := by
  refine ⟨lb1s1_A, fun k n h => ⟨lb1s1_B k n h, lb1s1_C k n h⟩⟩
