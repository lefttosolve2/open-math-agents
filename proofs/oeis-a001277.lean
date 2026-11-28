import OMAStatements.S_oeis_a001277

namespace OMA.P001277

open OMA.S_oeis_a001277

private abbrev D (n : ℕ) : ℤ := avoid n n

private theorem insert_label (n b : ℕ) (hb : b ≤ n) :
    avoid (n+1) b = ((n:ℤ)+1-(b:ℤ)) * avoid n b + (b:ℤ)*avoid n (b-1) := by
  induction b generalizing n with
  | zero => simp [avoid, Nat.factorial_succ]
  | succ b ih =>
    obtain ⟨p, rfl⟩ : ∃ p, n = p+1 := ⟨n-1, by omega⟩
    have ht := ih (n := p+1) (by omega)
    have hs := ih (n := p) (by omega)
    have hd : (b:ℤ)*(avoid (p+1) (b-1) - avoid (p+1) b - avoid p (b-1)) = 0 := by
      cases b with
      | zero => simp
      | succ b =>
        change ((b+1:ℕ):ℤ)*(avoid (p+1) b - (avoid (p+1) b - avoid p b) - avoid p b) = 0
        ring
    change avoid (p+2) b - avoid (p+1) b =
      (((p+1:ℕ):ℤ) + 1 - ((b+1:ℕ):ℤ)) * (avoid (p+1) b - avoid p b) +
      ((b+1:ℕ):ℤ) * avoid (p+1) b
    push_cast at ht hs ⊢
    linear_combination ht - hs + hd

private theorem derange_avoid (n : ℕ) : D (n+1) = (n:ℤ)*avoid n (n-1) := by
  change avoid (n+1) n - avoid n n = _
  linear_combination insert_label n n le_rfl

private theorem derange_two (n : ℕ) : D (n+2) = ((n:ℤ)+1)*(D (n+1) + D n) := by
  rw [derange_avoid (n+1)]
  change ((n+1:ℕ):ℤ)*avoid (n+1) n = ((n:ℤ)+1)*(avoid (n+1) n - avoid n n + avoid n n)
  push_cast
  ring

private theorem derange_sign (n : ℕ) : D (n+1) = ((n:ℤ)+1)*D n + (-1:ℤ)^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ (-1:ℤ) (n+1)]
    push_cast
    linear_combination derange_two n - ih

private theorem a_sum (n : ℕ) : a n = ∑ r ∈ Finset.range n, D (r+1) := by
  cases n with
  | zero => rfl
  | succ m =>
    let f : ℕ → ℤ := fun r => (r:ℤ)*avoid r (r-1)
    have href := Finset.sum_Ico_reflect f 1 (m := m+1) (n := m+1) (by omega)
    have hadd := Finset.sum_range_add_sum_Ico f (show 1 ≤ m+1 by omega)
    calc
      a (m+1) = ∑ j ∈ Finset.Ico 1 (m+1), f (m+1-j) := by
        simp [a, f]
      _ = ∑ j ∈ Finset.Ico 1 (m+1), f j := by simpa using href
      _ = ∑ j ∈ Finset.range (m+1), f j := by simpa [f] using hadd
      _ = ∑ j ∈ Finset.range (m+1), D (j+1) := by
        apply Finset.sum_congr rfl
        intro j _
        exact (derange_avoid j).symm

private theorem a_step (n : ℕ) : a (n+1) = a n + D (n+1) := by
  rw [a_sum (n+1), a_sum n, Finset.sum_range_succ]

private theorem fixed_step (n : ℕ) : fixedBlock (n+1) = fixedBlock n + ((n:ℤ)+1)*D n := by
  simp [fixedBlock, Finset.sum_range_succ, D]

private theorem parity_gap (n : ℕ) : 2*(fixedBlock n - a n) = 1-(-1:ℤ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fixed_step, a_step, derange_sign, pow_succ]
    linear_combination ih

private theorem controls :
    [a 2,a 3,a 4,a 5,a 6,a 7] = [1,3,12,56,321,2175] ∧
    [fixedBlock 2,fixedBlock 3,fixedBlock 4,fixedBlock 5,fixedBlock 6,fixedBlock 7] =
      [1,4,12,57,321,2176] := by decide

theorem solution : type_of% @OMA.S_oeis_a001277.main := by
  constructor
  · intro n _
    have h := parity_gap n
    by_cases he : Even n
    · rw [if_pos he]
      rw [he.neg_one_pow] at h
      omega
    · rw [if_neg he]
      have ho := Nat.not_even_iff_odd.mp he
      rw [ho.neg_one_pow] at h
      omega
  · intro n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = t+3 := ⟨n-3, by omega⟩
    rw [show t+3-1 = t+2 by omega, show t+3-3 = t by omega,
      a_step (t+2), a_step (t+1), a_step t, derange_two (t+1)]
    push_cast
    ring

end OMA.P001277

theorem OMA.solution : type_of% @OMA.S_oeis_a001277.main := OMA.P001277.solution
