import OMAReductions.R_oeis_a399998_R1_H1_R2

-- Step oeis-a399998.R1.H1.R2.H1, a barrier for Rok Cestnik's recurrence
-- Source: https://oeis.org/A399998
-- Credit: @DoyeonKim3604

open OMA.R_oeis_a399998_R1.NestedSquare

theorem OMA.solution : OMA.R_oeis_a399998_R1_H1_R2.H1 := by
  intro a B c N P h K step src M A j Q m r inner conditions
  let b := 1+m^2
  let D := 1+r^2
  change B ≤ N ∧ N ≤ M ∧ c ≤ h ∧ K ≤ Q ∧ P ≤ A ∧ P+D ≤ N+1 ∧
      M+b*K ≤ N+b*Q ∧ (h = j ∨ (N < A ∧ D*(j-1)+N < D*h+A)) at conditions
  obtain ⟨base, _, h73, kq, pa, cover, rise, gain⟩ := conditions
  have dn : 1 ≤ D := by dsimp [D]; omega
  have bn : 1 ≤ b := by dsimp [b]; omega
  have core : ∀ u, N < u → u ≤ M →
      D*h+u ≤ D*a u+N ∧ b*a u+N+1 ≤ b*(K+1)+u ∧ h ≤ a u ∧ a u ≤ Q ∧
      a (a u)^2 ≤ u := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro hu um
      cases u with
      | zero => omega
      | succ t =>
        have prev : h ≤ a t ∧ a t ≤ Q := by
          by_cases ht : t ≤ N
          · have q := src t ht
            exact ⟨q.2.2.1 (by omega), q.2.1.trans kq⟩
          · have q := ih t (by omega) (by omega) (by omega)
            exact ⟨q.2.2.1, q.2.2.2.1⟩
        have p := inner (a t) prev.1 prev.2
        have sx := Nat.pow_le_pow_left p.1 2
        have sy := Nat.pow_le_pow_left p.2 2
        let z := t-a (a t)^2
        have jump : P ≤ z ∧ z+b ≤ t+1 ∧ t+1 ≤ z+D := by
          dsimp [z,b,D] at *
          omega
        have rel : a (t+1) = a z + 1 := step t
        have localBounds : D*h+(t+1) ≤ D*a (t+1)+N ∧
            b*a (t+1)+N+1 ≤ b*(K+1)+(t+1) ∧ h ≤ a (t+1) := by
          rw [rel, Nat.mul_add D, Nat.mul_one, Nat.mul_add b, Nat.mul_one]
          by_cases hz : z ≤ N
          · have pz := src z hz
            have lo := Nat.mul_le_mul_left D (pz.2.2.1 jump.1)
            have up := Nat.mul_le_mul_left b pz.2.1
            have lo' := pz.2.2.1 jump.1
            rw [Nat.mul_add b K, Nat.mul_one]
            omega
          · have old := ih z (by omega) (by omega) (by omega)
            omega
        have maxQ : a (t+1) ≤ Q := by
          by_contra! high
          have worse := Nat.mul_le_mul_left b (show Q+1 ≤ a (t+1) by omega)
          rw [Nat.mul_add, Nat.mul_one] at worse
          rw [Nat.mul_add b K, Nat.mul_one] at localBounds
          omega
        have last := Nat.pow_le_pow_left (inner (a (t+1)) localBounds.2.2 maxQ).2 2
        refine ⟨localBounds.1, localBounds.2.1, localBounds.2.2, maxQ, ?_⟩
        dsimp [D] at cover
        omega
  intro t tm
  by_cases ht : t ≤ N
  · obtain ⟨safe, cap, lo, late⟩ := src t ht
    refine ⟨safe, cap.trans kq, ?_, late⟩
    intro ha
    have ht' := lo (pa.trans ha)
    omega
  · obtain ⟨aff, _, hlo, cap, safe⟩ := core t (by omega) tm
    refine ⟨safe, cap, ?_, fun _ => h73.trans hlo⟩
    intro ha
    by_contra! low
    have clash := Nat.mul_le_mul_left D (show a t ≤ j-1 by omega)
    omega

