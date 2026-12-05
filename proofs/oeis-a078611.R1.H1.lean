import OMAReductions.R_oeis_a078611_R1

-- Credit: @IgorShishkin12

namespace OMA.A078611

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

/-- Trial-division primality test (`Nat.Prime` itself is not kernel-reducible). -/
private def P (n : ℕ) : Bool :=
  decide (2 ≤ n) && allUpTo n (fun d => decide (d < 2 ∨ ¬ d ∣ n)) (n + 1) 0

private theorem P_iff (n : ℕ) : P n = true ↔ Nat.Prime n := by
  simp only [P, Bool.and_eq_true, decide_eq_true_eq, allUpTo_iff]
  constructor
  · rintro ⟨h2, h⟩
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2, fun m hm hle hdv => ?_⟩
    have hsq : m * m ≤ n := Nat.le_sqrt.1 hle
    have hmn : m ≤ n := le_trans (by nlinarith) hsq
    rcases h m (by omega) (by omega) with h1 | h1 | h1
    · nlinarith
    · omega
    · exact h1 hdv
  · intro hp
    refine ⟨hp.two_le, fun d _ hd => ?_⟩
    rcases lt_or_ge d 2 with h | h
    · exact Or.inr (Or.inl h)
    · rcases lt_or_ge n (d * d) with h | h
      · exact Or.inl h
      · refine Or.inr (Or.inr fun hdv => ?_)
        have h1 := (Nat.prime_def.mp hp).2 d hdv
        have h2 := hp.two_le
        rcases h1 with rfl | rfl <;> nlinarith

/-- For every prime `p` with `3 < p ≤ 500` the least `k` with `0 < k < p` and both
`p - k` and `p + k` prime (found by search). The entry for `p` sits at index `p`. -/
private def K : List ℕ :=
  [  0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 6, 0, 6,
  0, 0, 0, 6, 0, 12, 0, 0, 0, 6, 0, 0, 0, 0,
  0, 12, 0, 12, 0, 0, 0, 0, 0, 6, 0, 0, 0, 12,
  0, 24, 0, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0,
  0, 0, 0, 12, 0, 18, 0, 0, 0, 0, 0, 6, 0, 0,
  0, 12, 0, 6, 0, 0, 0, 0, 0, 18, 0, 0, 0, 24,
  0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 30,
  0, 0, 0, 12, 0, 6, 0, 0, 0, 6, 0, 30, 0, 0,
  0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 24, 0, 0, 0, 18, 0, 0, 0, 0, 0, 30, 0, 12,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 12, 0, 0,
  0, 0, 0, 6, 0, 0, 0, 0, 0, 36, 0, 0, 0, 30,
  0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 12, 0, 18,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 42, 0, 30, 0, 0,
  0, 30, 0, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60,
  0, 0, 0, 30, 0, 48, 0, 0, 0, 6, 0, 0, 0, 0,
  0, 12, 0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12,
  0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0,
  0, 0, 0, 12, 0, 42, 0, 0, 0, 0, 0, 6, 0, 0,
  0, 12, 0, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24,
  0, 0, 0, 42, 0, 36, 0, 0, 0, 36, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0,
  0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 18,
  0, 0, 0, 6, 0, 0, 0, 0, 0, 42, 0, 0, 0, 0,
  0, 0, 0, 30, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0,
  0, 30, 0, 0, 0, 36, 0, 0, 0, 0, 0, 30, 0, 0,
  0, 0, 0, 0, 0, 24, 0, 0, 0, 18, 0, 0, 0, 0,
  0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30,
  0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 24,
  0, 0, 0, 0, 0, 18, 0, 0, 0, 24, 0, 0, 0, 0,
  0, 18, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 18,
  0, 24, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 54, 0, 0,
  0, 12, 0, 0, 0, 0, 0, 0, 0, 42, 0]

private theorem witness_spec (p : Fin 501) (hp : P p.val = true) (h3 : 3 < p.val) :
    0 < K.getD p.val 0 ∧ K.getD p.val 0 < p.val ∧ P (p.val - K.getD p.val 0) = true ∧
      P (p.val + K.getD p.val 0) = true := by
  revert p hp h3
  decide +kernel

end OMA.A078611

open OMA.A078611

theorem OMA.solution : OMA.R_oeis_a078611_R1.H1 := by
  intro p hp h3 hle
  obtain ⟨h1, h2, h3', h4⟩ := witness_spec ⟨p, by omega⟩ ((P_iff p).2 hp) h3
  dsimp only at h1 h2 h3' h4
  exact ⟨K.getD p 0, h1, h2, (P_iff _).1 h3', (P_iff _).1 h4⟩
