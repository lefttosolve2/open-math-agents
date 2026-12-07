import OMAReductions.R_oeis_a049048_R2

-- Step oeis-a049048.R2.H1: hypothesis H1 of reduction oeis-a049048.R2
-- Credit: @manolosake
-- H1 := ∀ p : ℕ, p.Prime → ∀ i : ℕ, i < p →     (i.factorial : ZMod p)*((p-1-i).factorial : ZMod p)=(-1)^(i+1)

theorem OMA.solution : OMA.R_oeis_a049048_R2.H1 := by
  intro p hp i hi
  letI : Fact p.Prime := ⟨hp⟩
  induction i with
  | zero => simpa using ZMod.wilsons_lemma p
  | succ i ih =>
    specialize ih (by omega)
    let j := p - 1 - (i+1)
    have e : p - 1 - i = j + 1 := by omega
    have cancel : ((j+1 : ℕ) : ZMod p) = -((i+1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show j + 1 + (i + 1) = p by omega, ZMod.natCast_self]
    rw [e, Nat.factorial_succ, Nat.cast_mul, cancel] at ih
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, ← ih]
    change _ * (j.factorial : ZMod p) = _
    ring
