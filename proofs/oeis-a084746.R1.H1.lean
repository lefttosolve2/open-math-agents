import OMAReductions.R_oeis_a084746_R1

-- Credit: @IgorShishkin12

namespace OMA.A084746

private def allUpTo (n : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => if n < d * d then true else f d && allUpTo n f k (d + 1)

private theorem allUpTo_iff (n : ℕ) (f : ℕ → Bool) (k d : ℕ) :
    allUpTo n f k d = true ↔ ∀ j, d ≤ j → j < d + k → n < j * j ∨ f j = true := by
  induction k generalizing d with
  | zero =>
    simp only [allUpTo, true_iff]
    intro j h1 h2
    omega
  | succ k ih =>
    simp only [allUpTo]
    split_ifs with hlt
    · simp only [true_iff]
      intro j hj1 _
      exact Or.inl (lt_of_lt_of_le hlt (le_trans (Nat.mul_le_mul_left d hj1)
        (Nat.mul_le_mul_right j hj1)))
    · simp only [Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ j hj1 hj2
        rcases eq_or_lt_of_le hj1 with rfl | hlt'
        · exact Or.inr h1
        · exact h2 j (by omega) (by omega)
      · intro h
        refine ⟨?_, fun j hj1 hj2 => h j (by omega) (by omega)⟩
        rcases h d le_rfl (by omega) with h1 | h1
        · exact absurd h1 hlt
        · exact h1

/-- Trial-division primality test starting at 2 (`Nat.Prime` itself is not kernel-reducible). -/
private def P (n : ℕ) : Bool :=
  decide (2 ≤ n) && allUpTo n (fun d => decide (¬ d ∣ n)) (n + 1) 2

private theorem P_iff (n : ℕ) : P n = true ↔ Nat.Prime n := by
  simp only [P, Bool.and_eq_true, decide_eq_true_eq, allUpTo_iff]
  constructor
  · rintro ⟨h2, h⟩
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2, fun m hm hle hdv => ?_⟩
    have hsq : m * m ≤ n := Nat.le_sqrt.1 hle
    have hmm : m ≤ m * m := Nat.le_mul_of_pos_left m (by omega)
    have hmn : m ≤ n := le_trans hmm hsq
    rcases h m hm (by omega) with hlt | hnd
    · nlinarith
    · exact hnd hdv
  · intro hp
    refine ⟨hp.two_le, fun d hd1 hd2 => ?_⟩
    rcases lt_or_ge n (d * d) with h | h
    · exact Or.inl h
    · refine Or.inr fun hdv => ?_
      have h1 := (Nat.prime_def.mp hp).2 d hdv
      have h2 := hp.two_le
      rcases h1 with rfl | rfl <;> nlinarith

/-- For every `n` with `2 ≤ n ≤ 10` the least `k > 0` with `n^k - k` prime (found by search).
The table is packed into one constant: the entry for `n` is the base-`2^b` digit at position `n`. -/
private def CK : ℕ :=
  3440824619520

private def K (n : ℕ) : ℕ := (CK / 16 ^ n) % 16


private theorem witness_spec (n : Fin 11) (h : 2 ≤ n.val) :
    0 < K n.val ∧ P (n.val ^ K n.val - K n.val) = true := by
  revert n h
  decide +kernel

end OMA.A084746

open OMA.A084746

theorem OMA.solution : OMA.R_oeis_a084746_R1.H1 := by
  intro n h2 h10
  obtain ⟨h1, h3⟩ := witness_spec ⟨n, by omega⟩ h2
  dsimp only at h1 h3
  exact ⟨K n, h1, (P_iff _).1 h3⟩
