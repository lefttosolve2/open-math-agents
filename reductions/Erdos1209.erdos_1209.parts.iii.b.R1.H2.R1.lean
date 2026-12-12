import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_b_R1

namespace OMA.R_Erdos1209_erdos_1209_parts_iii_b_R1_H2_R1

/-- Elementary order bound. The order divides both the given power of two
and Euler's totient p * (p - 1), so the odd factor p can be cancelled. -/
def H1 : Prop :=
  ∀ p j : ℕ, p.Prime → 2 < p → ∀ a : ZMod (p ^ 2),
    a ^ (2 ^ j : ℕ) = 1 → a ^ (p - 1) = 1

/-- Open arithmetic step. For every base-2 Wieferich prime above 3,
the order of 2 modulo p has a nontrivial odd part, equivalently
no iterated squaring of 2 reaches 1 modulo p. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 →
    ∀ j : ℕ, (2 : ZMod p) ^ (2 ^ j : ℕ) ≠ 1

theorem main : H1 → H2 → OMA.R_Erdos1209_erdos_1209_parts_iii_b_R1.H2 := by
  intro bound obstruction
  refine ⟨0, by decide, by decide, by decide, ?_⟩
  intro k p hp hlarge hd
  change p ^ 2 ∣ 1 + 2 ^ (2 ^ k) at hd
  have root : ∀ d : ℕ, d ∣ 1 + 2 ^ (2 ^ k) →
      (2 : ZMod d) ^ (2 ^ (k + 1) : ℕ) = 1 := by
    intro d h
    have hz := (ZMod.natCast_eq_zero_iff _ d).mpr h
    push_cast at hz
    have hn : (2 : ZMod d) ^ (2 ^ k : ℕ) = -1 :=
      eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
    rw [pow_succ, pow_mul, hn, neg_one_sq]
  exact obstruction p hp hlarge (bound p (k + 1) hp (by omega) 2 (root _ hd))
    (k + 1) (root p (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd))

end OMA.R_Erdos1209_erdos_1209_parts_iii_b_R1_H2_R1
