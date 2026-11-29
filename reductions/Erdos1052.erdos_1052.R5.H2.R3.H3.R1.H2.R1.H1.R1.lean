import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1_H2_R1

/-! Divisor parametrization of completions by two prime powers. -/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1_H2_R1_H1_R1

-- In a completion with x + 1 = k y, the cofactor k divides v.
-- The complementary divisor determines y through the positive deficit.
def H1 : Prop :=
  ∀ v t x y k : ℕ, 0 < v → 0 < y → 0 < k → 1 + x = k * y →
    t * (1 + x) * (1 + y) = v * x * y →
    ∃ j : ℕ, v = k * j ∧ t < v ∧ (v - t) * (1 + y) = v + j

-- Sieve the two-prime-power completions of a punctured factorization.
def H2 : Prop :=
  ∃ A : ℕ, ∀ m p q e k j : ℕ, 0 < m → A < padicValNat 2 m →
    p ∈ m.primeFactors → q.Prime → 5 ≤ q → m.Coprime q →
    3 ≤ e → Odd e →
    let x := p ^ m.factorization p
    let v := 2 * (∏ r ∈ m.primeFactors.erase p, r ^ m.factorization r)
    let t := ∏ r ∈ m.primeFactors.erase p, (1 + r ^ m.factorization r)
    v = k * j → t < v → v - t ∣ v + j → (v + j) / (v - t) = 1 + q ^ e →
    k * q ^ e = 1 + x → q ≤ 2 * padicValNat 2 m

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1_H2_R1.H1 := by
  rintro hrec ⟨A, hsieve⟩
  refine ⟨A, ?_⟩
  intro m q e hm ha hq h5 hc he ho hbal p hp hd
  obtain ⟨k, hk⟩ := hd
  let x := p ^ m.factorization p
  let y := q ^ e
  let n := ∏ r ∈ m.primeFactors.erase p, r ^ m.factorization r
  let t := ∏ r ∈ m.primeFactors.erase p, (1 + r ^ m.factorization r)
  have hprod : m = x * n := by
    exact (Nat.prod_factorization_pow_eq_self hm.ne').symm.trans
      (Finset.mul_prod_erase m.primeFactors (fun r => r ^ m.factorization r) hp).symm
  have hsplit := Finset.mul_prod_erase m.primeFactors
    (fun r => 1 + r ^ m.factorization r) hp
  rw [← hsplit] at hbal
  change ((1 + x) * t) * (1 + y) = 2 * m * y at hbal
  have hbal' : t * (1 + x) * (1 + y) = (2 * n) * x * y := by
    rw [mul_comm t, hbal, hprod]
    ring
  have hk' : 1 + x = k * y := hk.trans (Nat.mul_comm ..)
  have hpos : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hk'
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    simp [this] at hprod
    omega
  obtain ⟨j, hj, ht, hdiv⟩ := hrec (2 * n) t x y k (by omega)
    (pow_pos (by omega : 0 < q) _) hpos hk' hbal'
  apply hsieve m p q e k j hm ha hp hq h5 hc he ho hj ht ⟨_, hdiv.symm⟩ _ hk'.symm
  change (2 * n + j) / (2 * n - t) = 1 + y
  rw [← hdiv, Nat.mul_div_cancel_left _ (by omega)]

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1_H2_R1_H1_R1
