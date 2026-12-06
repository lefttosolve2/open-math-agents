import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro A B C p _ _ _ hp hpp hab hC16 heq
  rcases hpp.odd_of_ne_two (by omega) with ⟨_ | k, rfl⟩
  · omega
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] at heq
  have hZ := congrArg (Nat.cast (R := ZMod 16)) heq
  simp only [Nat.cast_add, Nat.cast_pow] at hZ
  set c : ZMod 16 := ↑C
  have hL : c ^ (2 * k + 3) = 1 ∨ c ^ (2 * k + 3) = 2 := by
    rw [← hZ]
    refine (by decide : ∀ x y : ZMod 16, x.val % 2 = 1 ∨ y.val % 2 = 1 →
      x ^ 4 + y ^ 4 = 1 ∨ x ^ 4 + y ^ 4 = 2) ↑A ↑B ?_
    rw [ZMod.val_natCast, ZMod.val_natCast]
    by_contra h
    exact (by decide : ¬ 2 ∣ 1) (hab.gcd_eq_one ▸ Nat.dvd_gcd
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
  have hS : ∀ n, c ^ (2 * n + 3) = c ^ 3 ∨ c ^ (2 * n + 3) = c ^ 5 := fun n => by
    induction n with
    | zero => left; rfl
    | succ n ih =>
      rw [show 2 * (n + 1) + 3 = 2 * n + 3 + 2 by omega, pow_add]
      rcases ih with h | h <;> rw [h]
      · right; ring
      · exact (by decide : ∀ t : ZMod 16, t ^ 5 * t ^ 2 = t ^ 3 ∨ t ^ 5 * t ^ 2 = t ^ 5) c
  have hc1 : (C : ZMod 16) = 1 :=
    (by decide : ∀ x : ZMod 16, (x ^ 3 = 1 ∨ x ^ 3 = 2) ∨ (x ^ 5 = 1 ∨ x ^ 5 = 2) → x = 1) c
      ((hS k).elim (fun h => Or.inl (h ▸ hL)) (fun h => Or.inr (h ▸ hL)))
  have hv := congrArg ZMod.val hc1
  rw [ZMod.val_natCast] at hv
  exact hC16 hv
