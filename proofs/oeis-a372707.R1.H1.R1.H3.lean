import OMAReductions.R_oeis_a372707_R1_H1_R1

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

namespace OMA.PowModA372707

/-- Binary modular exponentiation with fuel (the number of exponent bits). -/
def pm (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else (pm b m fuel (e / 2) * pm b m fuel (e / 2) % m * (if e % 2 = 1 then b else 1)) % m

theorem pm_eq (b m : ℕ) : ∀ fuel e, e < 2 ^ fuel → pm b m fuel e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero => intro e he; simp at he; subst he; simp [pm]
  | succ f ih =>
    intro e he
    by_cases h0 : e = 0
    · subst h0; simp [pm]
    · have hlt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      simp only [pm, h0, if_false, ih (e / 2) hlt]
      have hsplit : b ^ e = b ^ (e / 2) * b ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hsplit, Nat.mul_mod, Nat.mul_mod (b ^ (e / 2) * b ^ (e / 2)), Nat.mul_mod (b ^ (e / 2))]
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · simp [h, Nat.mul_mod]
      · simp [h, Nat.mul_mod]

end OMA.PowModA372707

theorem OMA.solution : OMA.R_oeis_a372707_R1_H1_R1.H3 := by
  refine ⟨4700063497, rfl, ?_⟩
  rw [← OMA.PowModA372707.pm_eq 2 4700063497 33 4700063497 (by norm_num)]
  decide +kernel
