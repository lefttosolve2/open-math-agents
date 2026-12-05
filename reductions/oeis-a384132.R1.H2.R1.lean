import OMAReductions.R_oeis_a384132_R1

-- Reduction oeis-a384132.R1.H2.R1 of step oeis-a384132.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a384132_R1_H2_R1

open OMA.S_oeis_a384132

/-- The conic construction gives four distinct positive cubes for each sector norm. -/
def H1 : Prop := ∀ a b : ℤ, 0 < a*b → 3*b^2 - 3*a*b < a^2 → a^2 < 3*a*b + 3*b^2 →
  a ≠ b → a ≠ 3*b → IsSumOfFourDistinctCubes (a^2 + 3*a*b + 3*b^2).toNat

/-- The residual integers have no divisor represented by the conic construction. -/
def H2 : Prop := ∀ k : ℕ, 121 < k →
  (∀ a b : ℤ, 0 < a*b → 3*b^2 - 3*a*b < a^2 → a^2 < 3*a*b + 3*b^2 →
    a ≠ b → a ≠ 3*b → ¬ (a^2 + 3*a*b + 3*b^2).toNat ∣ k) → IsSumOfFourDistinctCubes k

theorem main : H1 → H2 → OMA.R_oeis_a384132_R1.H2 := by
  intro h₁ h₂ k hk
  by_contra hbad
  apply hbad
  apply h₂ k hk
  intro a b hp hl hh h₁' h₃
  rintro ⟨d, rfl⟩
  apply hbad
  obtain ⟨x,y,z,w,hx,hy,hz,hw,he⟩ := h₁ a b hp hl hh h₁' h₃
  have hd : 0 < d := Nat.pos_of_mul_pos_left (by omega : 0 < (a^2 + 3*a*b + 3*b^2).toNat * d)
  refine ⟨x*d,y*d,z*d,w*d,Nat.mul_pos hx hd,Nat.mul_lt_mul_of_pos_right hy hd,
    Nat.mul_lt_mul_of_pos_right hz hd,Nat.mul_lt_mul_of_pos_right hw hd,?_⟩
  simpa only [mul_pow, ← Nat.add_mul] using congrArg (fun t => t*d^3) he

end OMA.R_oeis_a384132_R1_H2_R1
