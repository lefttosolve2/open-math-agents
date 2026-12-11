import OMAReductions.R_oeis_a001277_R1

-- Step oeis-a001277.R1.H2: hypothesis H2 of reduction oeis-a001277.R1
-- Credit: @ehsanmok

namespace OMA.A001277Aux
open OMA.S_oeis_a001277

theorem avoid_succ (r b : ℕ) : avoid r (b+1) = avoid r b - avoid (r-1) b := by
  rw [avoid]

theorem avoid_zero (r : ℕ) : avoid r 0 = (r.factorial : ℤ) := by
  rw [avoid]

theorem key : ∀ b r : ℕ, b ≤ r →
    avoid (r+1) (b+1) = (r:ℤ) * avoid r b + (b:ℤ) * avoid (r-1) (b-1) := by
  intro b
  induction b with
  | zero =>
    intro r _
    rw [avoid_succ]
    simp only [avoid_zero, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast; ring
  | succ b ih =>
    intro r hr
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have h1 := ih (s+1) (by omega)
    have h2 := ih s (by omega)
    have e1 : avoid (s+1+1) (b+1+1) = avoid (s+1+1) (b+1) - avoid (s+1) (b+1) := avoid_succ _ _
    have e2 : avoid (s+1) (b+1) = avoid (s+1) b - avoid s b := avoid_succ _ _
    simp only [Nat.add_sub_cancel] at h1 h2 ⊢
    rcases b with _ | c
    · simp only [Nat.cast_zero, zero_mul, add_zero, Nat.zero_add, Nat.cast_one] at h1 h2 e1 e2 ⊢
      push_cast at h1 h2 ⊢
      linear_combination e1 + h1 - ((s:ℤ)+1) * e2 - h2
    · have e3 : avoid s (c+1) = avoid s c - avoid (s-1) c := avoid_succ _ _
      simp only [Nat.add_sub_cancel] at h1 h2 ⊢
      push_cast at h1 h2 ⊢
      linear_combination e1 + h1 - ((s:ℤ)+1) * e2 - h2 - ((c:ℤ)+1) * e3

theorem diag (r : ℕ) : avoid r r = (numDerangements r : ℤ) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 => rw [avoid_zero]; simp
    | 1 => rw [avoid_succ, avoid_zero, avoid_zero]; simp
    | s+2 =>
      have h : avoid (s+2) (s+2) = ((s+1:ℕ):ℤ) * avoid (s+1) (s+1)
          + ((s+1:ℕ):ℤ) * avoid s s := key (s+1) (s+1) le_rfl
      rw [h, ih (s+1) (by omega), ih s (by omega), numDerangements_add_two]
      push_cast; ring

theorem offdiag (r : ℕ) :
    avoid (r+1) r = (numDerangements (r+1) : ℤ) + (numDerangements r : ℤ) := by
  have h : avoid (r+1) (r+1) = avoid (r+1) r - avoid r r := avoid_succ _ _
  rw [diag, diag] at h
  linarith

theorem a_eq (n : ℕ) : a n = ∑ j ∈ Finset.Ico 1 n, (j:ℤ) * avoid j (j-1) := by
  unfold a
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h := Finset.sum_Ico_reflect (fun j : ℕ => (j:ℤ) * avoid j (j-1)) 1
    (show n ≤ n + 1 by omega)
  rw [show n + 1 - n = 1 by omega, show n + 1 - 1 = n by omega] at h
  exact h

theorem a_closed (n : ℕ) :
    a n = ∑ r ∈ Finset.range (n+1), (numDerangements r : ℤ) - 1 := by
  induction n with
  | zero => rw [a_eq]; simp
  | succ n ih =>
    rcases n with _ | m
    · rw [a_eq]; simp [Finset.sum_range_succ]
    · rw [a_eq, Finset.sum_Ico_succ_top (by omega), ← a_eq, ih, Finset.sum_range_succ _ (m+2)]
      have h : avoid (m+1) (m+1-1) = (numDerangements (m+1) : ℤ) + (numDerangements m : ℤ) :=
        offdiag m
      rw [h, numDerangements_add_two]
      push_cast; ring

theorem a_succ (n : ℕ) : a (n+1) = a n + (numDerangements (n+1) : ℤ) := by
  rw [a_closed, a_closed, Finset.sum_range_succ _ (n+1)]; ring

theorem fb_eq (n : ℕ) :
    fixedBlock n = ∑ r ∈ Finset.range n, ((r:ℤ)+1) * (numDerangements r : ℤ) := by
  unfold fixedBlock
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, diag]
  push_cast; rfl

theorem h1_aux (n : ℕ) (hn : 1 ≤ n) :
    a n = if Even n then fixedBlock n else fixedBlock n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => rw [a_eq, fb_eq]; simp
  | succ n hn ih =>
    rw [a_succ, fb_eq, Finset.sum_range_succ, ← fb_eq]
    have hd := numDerangements_succ n
    rcases Nat.even_or_odd n with he | ho
    · have hne : ¬ Even (n+1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      rw [if_pos he] at ih
      rw [if_neg hne, ih, hd, he.neg_one_pow]
      ring
    · have hne : Even (n+1) := by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr ho
      rw [if_neg (Nat.not_even_iff_odd.mpr ho)] at ih
      rw [if_pos hne, ih, hd, ho.neg_one_pow]
      ring

theorem stepH1 : ∀ n : ℕ, 2 ≤ n → a n = if Even n then fixedBlock n else fixedBlock n - 1 :=
  fun n hn => h1_aux n (by omega)

theorem stepH2 : ∀ n : ℕ, 5 ≤ n → a n - n*a (n-1) + ((n:ℤ)-1)*a (n-3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  show a (m+3) - ((m+3:ℕ):ℤ) * a (m+2) + (((m+3:ℕ):ℤ) - 1) * a m = 0
  have e1 := a_succ (m+2)
  have e2 := a_succ (m+1)
  have e3 := a_succ m
  have hd := numDerangements_add_two (m+1)
  have hd' : (numDerangements (m+3) : ℤ) =
      ((m:ℤ)+2) * ((numDerangements (m+1) : ℤ) + (numDerangements (m+2) : ℤ)) := by
    rw [hd]; push_cast; ring
  push_cast
  linear_combination e1 - ((m:ℤ)+2) * e2 - ((m:ℤ)+2) * e3 + hd'

end OMA.A001277Aux

theorem OMA.solution : OMA.R_oeis_a001277_R1.H2 := OMA.A001277Aux.stepH2
