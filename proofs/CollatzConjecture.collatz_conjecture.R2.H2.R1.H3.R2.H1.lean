import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2

open CollatzConjecture

def OMA.affineEvenLower : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, a, b =>
      if a % 2 = 0 then
        if b % 2 = 0 then affineEvenLower m (a/2) (b/2) + 1
        else affineEvenLower m (3*a) (3*b+1)
      else 0

def OMA.evenVisits (m n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, if collatzStep^[i] n % 2 = 0 then 1 else 0

lemma OMA.evenVisits_succ (m n : ℕ) :
    evenVisits (m+1) n = evenVisits m (collatzStep n) + (if n % 2 = 0 then 1 else 0) := by
  unfold evenVisits
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rfl

lemma OMA.affineEvenLower_le (m a b q : ℕ) :
    affineEvenLower m a b ≤ evenVisits m (a*q+b) := by
  induction m generalizing a b with
  | zero => simp [affineEvenLower, evenVisits]
  | succ m ih =>
    rw [affineEvenLower, evenVisits_succ]
    by_cases ha : a % 2 = 0
    · rw [if_pos ha]
      have hmod : (a*q+b) % 2 = b % 2 := by simp [Nat.add_mod, Nat.mul_mod, ha]
      rw [hmod]
      by_cases hb : b % 2 = 0
      · rw [if_pos hb, if_pos hb]
        have eqa : a = 2*(a/2) := by omega
        have eqb : b = 2*(b/2) := by omega
        have hn : a*q+b = 2*((a/2)*q+b/2) := calc
          _ = (2*(a/2))*q+2*(b/2) := congrArg₂ (· + ·) (congrArg (· * q) eqa) eqb
          _ = _ := by ring
        have hstep : collatzStep (a*q+b) = (a/2)*q+b/2 := by
          rw [hn, collatzStep, if_pos (by simp)]
          omega
        rw [hstep]
        exact Nat.add_le_add_right (ih (a/2) (b/2)) 1
      · rw [if_neg hb, if_neg hb, Nat.add_zero]
        have hstep : collatzStep (a*q+b) = (3*a)*q+(3*b+1) := by
          rw [collatzStep, if_neg (by simpa [Nat.even_iff, hmod] using hb)]
          ring
        rw [hstep]
        exact ih (3*a) (3*b+1)
    · rw [if_neg ha]
      exact Nat.zero_le _

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2.H1 := by
  intro n hr
  have table : ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063] : List ℕ).all
      (fun r => decide (12 ≤ OMA.affineEvenLower 19 4096 r)) = true := by decide
  have hcomp : 12 ≤ OMA.affineEvenLower 19 4096 (n % 4096) :=
    of_decide_eq_true ((List.all_eq_true.mp table) _ hr)
  have hlow := OMA.affineEvenLower_le 19 4096 (n % 4096) (n / 4096)
  rw [show 4096 * (n / 4096) + n % 4096 = n by omega] at hlow
  have hcount : 12 ≤ ((Finset.range 19).filter
      (fun i => collatzStep^[i] n % 2 = 0)).card := by
    simpa [OMA.evenVisits] using hcomp.trans hlow
  exact ⟨19, by decide, le_rfl, by omega⟩
