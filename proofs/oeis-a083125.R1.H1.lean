import OMAReductions.R_oeis_a083125_R1

open OMA.S_oeis_a083125

theorem OMA.aux_pal_not_ten (N : ℕ) (hN : 0 < N) (hp : IsPalindrome N) : ¬ 10 ∣ N := by
  intro hd
  unfold IsPalindrome at hp
  have hne : Nat.digits 10 N ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast := Nat.getLast_digit_ne_zero 10 (by omega : N ≠ 0)
  have hdef : Nat.digits 10 N = (N % 10) :: Nat.digits 10 (N / 10) :=
    Nat.digits_def' (by norm_num) hN
  have hmod : N % 10 = 0 := Nat.mod_eq_zero_of_dvd hd
  have hhead : (Nat.digits 10 N).head? = some 0 := by rw [hdef, hmod]; rfl
  have hrev : (Nat.digits 10 N).getLast? = some 0 := by
    rw [← List.head?_reverse, hp]; exact hhead
  rw [List.getLast?_eq_some_getLast hne] at hrev
  exact hlast (Option.some.inj hrev)

theorem OMA.aux_main : ∀ a : ℕ → ℕ, IsA083125 a → ∀ n : ℕ, 0 < a n ∧ ¬ 10 ∣ a n := by
  intro a ⟨h0, hs⟩ n
  induction n with
  | zero => rw [h0]; exact ⟨by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨hpos, _, hpal⟩ := (hs n).1
    refine ⟨hpos, fun hd => ?_⟩
    exact OMA.aux_pal_not_ten (a n * a (n + 1)) (Nat.mul_pos ih.1 hpos) hpal (Dvd.dvd.mul_left hd _)

theorem OMA.solution : OMA.R_oeis_a083125_R1.H1 := OMA.aux_main
