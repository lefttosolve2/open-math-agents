import OMAReductions.R_Green14_W_3_16_R2_H1_R1

-- Step Green14.W_3_16.R2.H1.R1.H1: hypothesis H1 of reduction Green14.W_3_16.R2.H1.R1.
-- Written with Claude Code (AI-assisted).
-- An explicit reflection-symmetric 2-coloring of {0, ..., 230} (found with a SAT solver): the
-- `true` positions contain no 3-term progression and the `false` positions no 16-term one.
-- The coloring is the bit pattern of the number `M`; it is checked by a Boolean checker, with a
-- soundness lemma, evaluated by the kernel.


def M : Nat := 105415954105051622863246535537913902584431136677165610424602738688

def q1 (i : Nat) : Bool := M.testBit i

def q2 : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && q2 k f

def q3 : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, f => f k || q3 k f

theorem q4 : ∀ (n : Nat) (f : Nat → Bool), q2 n f = true → ∀ k < n, f k = true
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, f, h, k, hk => by
    simp only [q2, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact q4 n f h.2 k hk
    · exact h.1

theorem q5 : ∀ (n : Nat) (f : Nat → Bool), q3 n f = true → ∃ k < n, f k = true
  | 0, _, h => by simp [q3] at h
  | n + 1, f, h => by
    simp only [q3, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨n, Nat.lt_succ_self n, h⟩
    · obtain ⟨k, hk, hf⟩ := q5 n f h
      exact ⟨k, Nat.lt_succ_of_lt hk, hf⟩

def q6 (b : Bool) : Nat := if b then 16 else 3

def q7 (b : Bool) (a d : Nat) : Bool :=
  d == 0 || decide (231 ≤ a + (q6 b - 1) * d) || q3 (q6 b) (fun t => q1 (a + t * d) == b)

theorem q8 : q2 231 (fun x => q1 (231 - 1 - x) == q1 x) = true := by decide +kernel

theorem q9 : q2 231 (fun a => q2 231 (fun d => q7 false a d)) = true := by
  decide +kernel

theorem q10 : q2 231 (fun a => q2 231 (fun d => q7 true a d)) = true := by
  decide +kernel

theorem q11 : (∀ x < 231, q1 (231 - 1 - x) = q1 x) ∧
    ∀ (b : Bool) (a d : Nat), 0 < d →
      a + ((if b then 16 else 3) - 1) * d < 231 →
      ∃ t < (if b then 16 else 3), q1 (a + t * d) = b := by
  refine ⟨fun x hx => ?_, fun b a d hd hfit => ?_⟩
  · have := q4 _ _ q8 x hx
    simpa using this
  · have hd' : d < 231 := by
      have : d ≤ ((if b then 16 else 3) - 1) * d := by
        apply Nat.le_mul_of_pos_left; split <;> decide
      omega
    have ha : a < 231 := by omega
    have hall : q2 231 (fun a => q2 231 (fun d => q7 b a d)) = true := by
      cases b
      · exact q9
      · exact q10
    have h1 := q4 _ _ (q4 _ _ hall a ha) d hd'
    simp only [q7, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    have hlen : q6 b = (if b then 16 else 3) := rfl
    rcases h1 with (h1 | h1) | h1
    · omega
    · rw [hlen] at h1; omega
    · obtain ⟨t, ht, hc⟩ := q5 _ _ h1
      exact ⟨t, hlen ▸ ht, by simpa using hc⟩


theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H1_R1.H1 := ⟨q1, q11⟩
