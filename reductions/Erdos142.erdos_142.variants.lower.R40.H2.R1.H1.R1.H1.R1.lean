import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R1_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1_H1_R1_H1_R1

open Filter Erdos142

/-- Fifth logarithmic moment bound for the interval extremal function,
a consequence of the quasipolynomial bound for four-term progressions. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ᶠ N : ℕ in atTop, (Nat.log 4 N) ^ 5 * r 4 N ≤ C * N

/-- Representatives in the interval from one to the modulus preserve
cardinality, and any positive step of a four-term progression there
reduces to a nonzero modular step. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ B : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + i • d ∈ B) →
    B.card ≤ r 4 p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1_H1_R1.H1 := by
  rintro ⟨C, hC⟩ hrep
  filter_upwards [hC, eventually_ge_atTop (4 ^ (C + 1))] with p hp hlarge
  intro hprime B hfree
  have hlog : C < Nat.log 4 p := Nat.le_log_of_pow_le (by decide) hlarge
  by_contra! h
  have hbad := calc
    Nat.log 4 p * p ≤ Nat.log 4 p * ((Nat.log 4 p) ^ 4 * B.card) :=
      Nat.mul_le_mul_left _ h
    _ = (Nat.log 4 p) ^ 5 * B.card := by ring
    _ ≤ (Nat.log 4 p) ^ 5 * r 4 p := Nat.mul_le_mul_left _ (hrep p hprime B hfree)
    _ ≤ C * p := hp
  exact (Nat.mul_lt_mul_of_pos_right hlog hprime.pos).not_ge hbad

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1_H1_R1_H1_R1
