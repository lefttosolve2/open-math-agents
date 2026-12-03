import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R3

theorem L1 : ∀ n m : ℕ, Nat.descFactorial n (m + 1) = Nat.descFactorial n m * (n - m) := by
  intro n m
  rw [Nat.descFactorial_succ] <;> ac_rfl

theorem L2 : ∀ n m : ℕ, m ≤ n → Nat.descFactorial n m ≠ 0 := by
  intro n m
  induction m with
  | zero =>
      simp [Nat.descFactorial_zero]
  | succ m ih =>
      intro h
      rw [L1 n m]
      exact mul_ne_zero (ih (by omega)) (by omega)

theorem L3 : ∀ a p : ℕ, p.Prime → a.factorization p = padicValNat p a := by
  intro a p hp
  first
  | exact Nat.factorization_def a hp
  | solve | simp [Nat.factorization_def, hp]
  | exact?

theorem L4 : ∀ n m p : ℕ, p.Prime → m < n → (Nat.descFactorial n (m + 1)).factorization p = (Nat.descFactorial n m).factorization p + padicValNat p (n - m) := by
  intro n m p hp hmn
  have ha : Nat.descFactorial n m ≠ 0 := L2 n m (Nat.le_of_lt hmn)
  have hb : n - m ≠ 0 := by omega
  rw [L1 n m, Nat.factorization_mul ha hb, Finsupp.add_apply, L3 (n - m) p hp]

theorem L5 : ∀ n m p : ℕ, p.Prime → m ≤ n → (Nat.descFactorial n m).factorization p = Finset.sum (Finset.range m) (fun i : ℕ => padicValNat p (n - i)) := by
  intro n m p hp
  induction m with
  | zero =>
    intro _
    simp [Nat.descFactorial_zero]
  | succ m ih =>
    intro hm
    have h : m < n := by omega
    rw [L4 n m p hp h, ih (Nat.le_of_lt h), Finset.sum_range_succ]

theorem L6 : ∀ n k p : ℕ, p.Prime → k < n → (Nat.descFactorial n (k + 1)).factorization p = Finset.sum (Finset.range (k + 1)) (fun i : ℕ => padicValNat p (n - i)) := by
  intro n k p hp hk
  exact L5 n (k + 1) p hp (Nat.succ_le_of_lt hk)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R3.H1 := by
  intro n k p hp hk
  exact L6 n k p hp hk
