import Research.BoundedBaseObstruction

namespace BoundedBaseObstruction

/-- The first simultaneously obstructed exponent is at most two plus this
bound on the common Euler period. -/
theorem period_upper_bound (B : ℕ) :
    period B ≤ (4*B^4)^(B-1) := by
  have hb a (h : a ∈ Finset.Icc 2 B) : divisor a ≤ 2*B^2 := by
    have ⟨ha,haB⟩ := Finset.mem_Icc.mp h
    have hpos : 1 ≤ a^2 := Nat.pow_pos (by omega)
    have hle := Nat.pow_le_pow_left haB 2
    unfold divisor
    omega
  have h := Finset.prod_le_pow_card (Finset.Icc 2 B)
    (fun a => divisor a * (divisor a).totient) (4*B^4) (fun a ha => calc
      _ ≤ (2*B^2)*(2*B^2) := Nat.mul_le_mul (hb a ha) ((Nat.totient_le _).trans (hb a ha))
      _ = _ := by ring)
  simpa only [period, Nat.card_Icc, show B+1-2 = B-1 by omega] using h

theorem early_obstruction (B : ℕ) :
    ∃ n : ℕ, 2 < n ∧ n ≤ 2+(4*B^4)^(B-1) ∧
      ∀ p : ℕ, p.Prime → (n*(p^n-1)+1).Prime → B < p := by
  refine ⟨2+period B, by have := period_pos B; omega,
    Nat.add_le_add_left (period_upper_bound B) 2, ?_⟩
  intro p hp
  simpa only [one_mul] using prime_witness_above B 1 p (by decide) hp

end BoundedBaseObstruction
