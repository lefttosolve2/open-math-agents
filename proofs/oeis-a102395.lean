import OMAStatements.S_oeis_a102395

/- OEIS A102395, Paul Barry's Jacobsthal observation.
   Credit: @vavo and @ShoQo for the residue recurrences in
   https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a102395.lean
   Pad both rows to the same even length. A single Lucas step then works
   for either low bit d, including the zero weight on odd indices if d = 0. -/

open OMA.S_oeis_a102395 Finset

private def B (r n : ℕ) :=
  ∑ j ∈ range (n+1), if (n+j) % 3 = r then n.choose j % 2 else 0

private lemma pairs (f : ℕ → ℕ) (m : ℕ) :
    ∑ j ∈ range (2*m), f j = ∑ j ∈ range m, (f (2*j) + f (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

private lemma step (r n d : ℕ) (hr : r < 3) (hd : d < 2) :
    B r (2*n+d) = B ((2*r+d)%3) n + d * B ((2*r+2)%3) n := by
  unfold B
  rw [sum_subset (range_subset_range.mpr (by omega : 2*n+d+1 ≤ 2*(n+1))) ?_]
  · rw [pairs, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have lucas (s t : ℕ) :
        s.choose t % 2 = (s%2).choose (t%2) * (s/2).choose (t/2) % 2 :=
      @Choose.choose_modEq_choose_mod_mul_choose_div_nat s t 2 ⟨Nat.prime_two⟩
    rw [lucas (2*n+d) (2*j), lucas (2*n+d) (2*j+1)]
    interval_cases d <;>
      norm_num [Nat.mul_add_div (by decide : 2 > 0), Nat.mul_div_cancel_left _ (by decide : 0 < 2)] <;>
      split_ifs <;> omega
  · intro j _ hj
    simp only [mem_range] at hj
    simp [Nat.choose_eq_zero_of_lt (by omega : 2*n+d < j)]

theorem OMA.solution : type_of% @OMA.S_oeis_a102395.main := by
  suffices ∀ n : ℕ, ∃ s, B 0 n = A078008 s ∧ B 1 n = B 2 n ∧
      B 1 n + B 2 n = A078008 (s+1) by
    intro n
    obtain ⟨s, hs, _⟩ := this n
    exact ⟨s, hs⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by simp [B, A078008]⟩
    obtain ⟨s, h₀, h₁, h₂⟩ := ih (n/2) (by omega)
    have h (r : ℕ) (hr : r < 3) := step r (n/2) (n%2) hr (by omega)
    rw [show 2*(n/2) + n%2 = n by omega] at h
    have x := h 0 (by decide)
    have y := h 1 (by decide)
    have z := h 2 (by decide)
    have hs : A078008 (s+1+1) = A078008 (s+1) + 2*A078008 s := rfl
    refine ⟨s + n%2, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one n with e | e <;>
      norm_num [e] at x y z ⊢ <;> omega
