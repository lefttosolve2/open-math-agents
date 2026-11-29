import OMAStatements.S_oeis_a260040

-- Problem: A260040, Mathar's conjectures T(n,n-2) = n(n+2) and
-- T(n,n-3) = (n+1) n (5n^2+7n+6)/12.
-- Upstream: statements/oeis-a260040.lean (declaration OMA.S_oeis_a260040.main)
--
-- Proof outline. Mullin's numbers at u = 0, 1, 2 are b(k,0) = 1, b(k,1) = (k+1)(k+4)/2 and
-- b(k,2) = (k+1)(k+4)(k+5)(k+6)/12. With n = k + 2 the convolution has two terms and gives
-- T = n * 2 b(k,1) / (k+1) = n (k+4); with n = k + 3 it has three terms and gives
-- T = n * (2 b(k,2) + b(k,1)^2) / (k+1).

namespace OMA.P260040

open OMA.S_oeis_a260040

lemma q1 (k : ℕ) : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
  rw [Nat.factorial_succ]
  push_cast
  ring

lemma q2 (k : ℕ) : ((k + 2).factorial : ℚ) = ((k : ℚ) + 2) * ((k + 1).factorial : ℚ) := by
  rw [show k + 2 = (k + 1) + 1 from rfl, Nat.factorial_succ]
  push_cast
  ring

lemma q3 (k : ℕ) : ((k + 3).factorial : ℚ) = ((k : ℚ) + 3) * ((k + 2).factorial : ℚ) := by
  rw [show k + 3 = (k + 2) + 1 from rfl, Nat.factorial_succ]
  push_cast
  ring

lemma q4 (k : ℕ) : ((k + 4).factorial : ℚ) = ((k : ℚ) + 4) * ((k + 3).factorial : ℚ) := by
  rw [show k + 4 = (k + 3) + 1 from rfl, Nat.factorial_succ]
  push_cast
  ring

lemma q5 (k : ℕ) : ((k + 5).factorial : ℚ) = ((k : ℚ) + 5) * ((k + 4).factorial : ℚ) := by
  rw [show k + 5 = (k + 4) + 1 from rfl, Nat.factorial_succ]
  push_cast
  ring

lemma q6 (k : ℕ) : ((k + 6).factorial : ℚ) = ((k : ℚ) + 6) * ((k + 5).factorial : ℚ) := by
  rw [show k + 6 = (k + 5) + 1 from rfl, Nat.factorial_succ]
  push_cast
  ring

lemma b0 (k : ℕ) : b k 0 = 1 := by
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  unfold b
  rw [show 2 * 0 + k = k by ring,
    show 0 + 1 = 1 from rfl]
  rw [q2, q1]
  simp only [Nat.factorial_zero, Nat.factorial_one]
  push_cast
  field_simp

lemma b1 (k : ℕ) : b k 1 = ((k : ℚ) + 1) * ((k : ℚ) + 4) / 2 := by
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  have h3 : ((k : ℚ) + 3) ≠ 0 := by positivity
  unfold b
  rw [show 2 * 1 + k = k + 2 by ring, show k + 2 + 2 = k + 4 from rfl, show 1 + k + 2 = k + 3 by ring,
    show 1 + k + 1 = k + 2 by ring, show 1 + 1 = 2 from rfl]
  rw [q4, q3, q2, q1]
  simp only [Nat.factorial_one, Nat.factorial_two]
  push_cast
  field_simp

lemma b2 (k : ℕ) :
    b k 2 = ((k : ℚ) + 1) * ((k : ℚ) + 4) * ((k : ℚ) + 5) * ((k : ℚ) + 6) / 12 := by
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  have h3 : ((k : ℚ) + 3) ≠ 0 := by positivity
  have h4 : ((k : ℚ) + 4) ≠ 0 := by positivity
  unfold b
  rw [show 2 * 2 + k = k + 4 by ring, show k + 4 + 2 = k + 6 from rfl, show 2 + k + 2 = k + 4 by ring,
    show 2 + k + 1 = k + 3 by ring, show 2 + 1 = 3 from rfl]
  rw [q6, q5, q4, q3, q2, q1]
  simp only [Nat.factorial_two, show Nat.factorial 3 = 6 from rfl]
  push_cast
  field_simp
  ring

end OMA.P260040

open OMA.S_oeis_a260040 OMA.P260040 in
theorem OMA.solution : type_of% @OMA.S_oeis_a260040.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    have e : k + 2 - k = 2 := by omega
    rw [Nat.add_sub_cancel]
    unfold T A260039
    rw [e, Finset.sum_range_succ, Finset.sum_range_one]
    rw [show 2 - 1 - 0 = 1 from rfl, show 2 - 1 - 1 = 0 from rfl, b0, b1]
    push_cast
    field_simp
    ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    have e : k + 3 - k = 3 := by omega
    rw [Nat.add_sub_cancel]
    unfold T A260039
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [show 3 - 1 - 0 = 2 from rfl, show 3 - 1 - 1 = 1 from rfl, show 3 - 1 - 2 = 0 from rfl,
      b0, b1, b2]
    push_cast
    field_simp
    ring
