import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R2_H3_R1

open scoped BigOperators

/-- Uniform bound on the number of odd primes in a multi-donor balance. -/
def H1 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    ∃ B : ℕ, ∀ (m' : ℕ) (S' : Finset ℕ),
      (3 ≤ m' ∧ Odd m' ∧ ¬ q ∣ m' ∧ Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) ∧
      let a := a₀ * m'
      k₀ ≤ a ∧ 5 ≤ a ∧ (2 ^ a + 1).factorization q = v₀ ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      2 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∃ p₁ ∈ S', ∃ p₂ ∈ S', p₁ < p₂ ∧ q ∣ 1 + p₁ ∧ q ∣ 1 + p₂) ∧
        q ^ j' ∣ ∏ p ∈ S', (1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
          2 ^ (a + 1 - k₀) * q ^ j' * ∏ p ∈ S', p) → S'.card ≤ B

/-- Bounded-length products of the factors (1+p)/p cannot approach a fixed
positive rational strictly from below along unbounded exponents. -/
def H2 : Prop :=
  ∀ C k B : ℕ, 0 < C →
    {a : ℕ | k ≤ a ∧ ∃ S : Finset ℕ, S.card ≤ B ∧ (∀ p ∈ S, 0 < p) ∧
      (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1 - k) * C * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R2.H3 := by
  intro hb hf q k v j d hq hodd hk hv hj hw hd hqd hval
  obtain ⟨B, hB⟩ := hb q k v j d hq hodd hk hv hj hw hd hqd hval
  have fin := hf (q ^ v * q ^ j) k B (Nat.mul_pos (pow_pos hq.pos _) (pow_pos hq.pos _))
  have inj : Function.Injective (fun m : ℕ => d * m) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hd he
  apply Set.Finite.of_finite_image _ inj.injOn
  apply fin.subset
  rintro _ ⟨m, ⟨hm, ho, hn, hc, hka, h5, he, hgt, hsq, S, h2, hcard, hp, donors,
    hjd, hdiv, balance⟩, rfl⟩
  have bound := hB m S ⟨hm, ho, hn, hc, hka, h5, he, hgt, hsq, h2, hcard, hp,
    donors, hjd, hdiv, balance⟩
  have proj : q ^ v * ordCompl[q] (2 ^ (d * m) + 1) = 2 ^ (d * m) + 1 := by
    rw [← he]
    exact Nat.ordProj_mul_ordCompl_eq_self _ _
  refine ⟨hka, S, bound, fun p h => (hp p h).1.pos, ?_⟩
  dsimp only at balance ⊢
  rw [← proj, mul_assoc, balance]
  ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R2_H3_R1
