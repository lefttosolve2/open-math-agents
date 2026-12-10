import OMAStatements.S_arxiv_2401_00066
import Mathlib

theorem lemA (e : ℕ) : ∀ b, ∑ j ∈ Finset.range (b + 1), e ^ j * Nat.stirlingFirst b j = e.ascFactorial b := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    set G := ∑ j ∈ Finset.range (b + 1), e ^ (j + 1) * Nat.stirlingFirst b (j + 1) with hG
    have hG2 : G + Nat.stirlingFirst b 0 = e.ascFactorial b := by
      rw [← ih]
      have := Finset.sum_range_succ' (fun j => e ^ j * Nat.stirlingFirst b j) (b + 1)
      rw [Finset.sum_range_succ (fun j => e ^ j * Nat.stirlingFirst b j) (b + 1),
        Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self b)] at this
      simp at this
      rw [hG]; omega
    have hb0 : b * Nat.stirlingFirst b 0 = 0 := by
      cases b <;> simp
    rw [Finset.sum_range_succ', Nat.ascFactorial_succ]
    simp only [Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_succ_zero, mul_zero, add_zero, mul_add]
    rw [Finset.sum_add_distrib]
    have e1 : ∑ i ∈ Finset.range (b + 1), e ^ (i + 1) * (b * Nat.stirlingFirst b (i + 1)) = b * G := by
      rw [hG, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    have e2 : ∑ i ∈ Finset.range (b + 1), e ^ (i + 1) * Nat.stirlingFirst b i = e * e.ascFactorial b := by
      rw [← ih, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [e1, e2, ← hG2]
    nlinarith [hb0]

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_00066.main := by
  intro b e hb he
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  have hA := lemA (n + 1) (m + 1)
  rw [Finset.sum_range_succ', Nat.stirlingFirst_succ_zero, mul_zero, add_zero] at hA
  have hA' : (n + 1) * ∑ k ∈ Finset.range (m + 1), (n + 1) ^ k * Nat.stirlingFirst (m + 1) (k + 1)
      = (n + 1).ascFactorial (m + 1) := by
    rw [← hA, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hF := Nat.factorial_mul_ascFactorial n (m + 1)
  have hC := Nat.choose_mul_factorial_mul_factorial (n := m + 1 + (n + 1) - 1) (k := n + 1) (by omega)
  have e3 : m + 1 + (n + 1) - 1 - (n + 1) = m := by omega
  have e4 : m + 1 + (n + 1) - 1 = n + (m + 1) := by omega
  rw [e3, e4] at hC
  simp only [Nat.add_sub_cancel]
  rw [show m + 1 + (n + 1) - 1 = n + (m + 1) by omega]
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n)
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  have h5 : n.succ * (n.factorial * ∑ k ∈ Finset.range (m + 1), (n + 1) ^ k * (m + 1).stirlingFirst (k + 1))
      = n.factorial * ((n + 1) * ∑ k ∈ Finset.range (m + 1), (n + 1) ^ k * (m + 1).stirlingFirst (k + 1)) := by
    simp only [Nat.succ_eq_add_one]; ring
  rw [h5, hA', hF, ← hC, Nat.factorial_succ]; simp only [Nat.succ_eq_add_one]; ring
