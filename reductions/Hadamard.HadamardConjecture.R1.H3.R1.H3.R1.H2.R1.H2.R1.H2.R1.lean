import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-!
# Spence's prime-index family and the remaining balanced block systems

Spence's cubic-extension relative difference sets lead to Hadamard matrices
of order `4(q²+q+1)` for odd prime powers `q` whenever `q²+q+1` is prime.
Reference: Edward Spence, *Skew-Hadamard matrices of the Goethals–Seidel type*, Canadian Journal of
Mathematics 27 (1975), https://doi.org/10.4153/CJM-1975-066-9.
The prime-index restriction makes the projective multiplicative group splitting
available for the construction. The second hypothesis asks for the parent
balanced designs only outside this family.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-- Spence's cubic-extension construction at prime projective indices. -/
def H1 : Prop :=
  ∀ q : ℕ, IsPrimePow q → Odd q → Nat.Prime (q^2+q+1) →
    ∃ M, Hadamard.IsHadamard' (n := 4*(q^2+q+1)) M

/-- Balanced block systems outside the prime-index Spence family. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 2 ≤ k → k ≠ 23 → k ≠ 29 →
    ¬ IsPrimePow (4*k-1) → ¬ IsPrimePow (2*k-1) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k = q^t*(q+1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ Nat.Prime (q^2+q+1) ∧ k = q^2+q+1) →
    ∃ B : Fin (4*k-5) → Finset (Fin (4*k)),
      (∀ i, (B i).card = 2*k) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k)

/-- Add a common point and retain 4k−5 blocks of a symmetric design. -/
theorem balanced_of_hadamard (k : ℕ) (hk : 2 ≤ k)
    (M : Matrix (Fin (4*k)) (Fin (4*k)) ℝ) (hM : Hadamard.IsHadamard' M) :
    ∃ B : Fin (4*k-5) → Finset (Fin (4*k)),
      (∀ i, (B i).card = 2*k) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k) := by
  classical
  obtain ⟨D, hs, hi⟩ :=
    OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1.exists_hadamard_symmetric_design
      k (by omega) M hM
  have hc : Fintype.card (Option (Fin (4*k-1))) = 4*k := by simp; omega
  let e : Option (Fin (4*k-1)) ≃ Fin (4*k) := Fintype.equivFinOfCardEq hc
  let emb : Fin (4*k-5) ↪ Fin (4*k-1) := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  let C (i : Fin (4*k-5)) : Finset (Option (Fin (4*k-1))) :=
    insert none ((D (emb i)).map ⟨some, Option.some_injective _⟩)
  refine ⟨fun i => (C i).map e.toEmbedding, ?_, ?_⟩
  · intro i
    simp [C, hs]
    omega
  · intro i j hij
    have he : emb i ≠ emb j := fun h => hij (emb.injective h)
    simp only [← Finset.map_inter, Finset.card_map]
    have hinter : C i ∩ C j = insert none (((D (emb i)) ∩ (D (emb j))).map
        ⟨some, Option.some_injective _⟩) := by
      ext x
      cases x <;> simp [C]
    rw [hinter]
    simp [hi _ _ he]
    omega

theorem prime_index_tower_overlap {k q t : ℕ} (prime : Nat.Prime k)
    (qmod : q % 4 = 3) (ht : t ≠ 0) (order : 4*k = q^t*(q+1)) : k = 3 := by
  have h2 : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have h4 : Nat.Coprime q 4 := (h2.pow_left 2).symm
  have hq : q ∣ 4*k := by
    rw [order]
    exact dvd_mul_of_dvd_left (dvd_pow_self q ht) (q+1)
  rcases (Nat.dvd_prime prime).mp (h4.dvd_of_dvd_mul_left hq) with h | h
  · omega
  · subst q
    have hnext : k+1 ∣ 4*k := by
      rw [order]
      exact dvd_mul_of_dvd_right dvd_rfl _
    have hcop : Nat.Coprime (k+1) k := by simp [Nat.coprime_self_add_left]
    have hle := Nat.le_of_dvd (by decide : 0 < 4) (hcop.dvd_of_dvd_mul_right hnext)
    omega

private theorem not_prime_power_of_two_primes {n p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (hpn : p ∣ n) (hrn : r ∣ n) :
    ¬ IsPrimePow n := by
  intro h
  obtain ⟨base, _, huniq⟩ := isPrimePow_iff_unique_prime_dvd.mp h
  exact hne ((huniq p ⟨hp, hpn⟩).trans (huniq r ⟨hr, hrn⟩).symm)

theorem order6892_parameters : Nat.Prime 1723 ∧ 1723 % 4 = 3 ∧
    ¬ IsPrimePow (4*1723-1) ∧ ¬ IsPrimePow (2*1723-1) ∧
    ¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*1723 = q^t*(q+1) := by
  have hp : Nat.Prime 1723 := by norm_num
  have h4 : ¬ IsPrimePow (4*1723-1) :=
    not_prime_power_of_two_primes (p := 3) (r := 2297)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h2 : ¬ IsPrimePow (2*1723-1) :=
    not_prime_power_of_two_primes (p := 5) (r := 13)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  refine ⟨hp, by decide, h4, h2, ?_⟩
  rintro ⟨q,t,hq,hmod,horder⟩
  by_cases ht : t = 0
  · subst t
    simp at horder
    have hq' : q = 4*1723-1 := by omega
    exact h4 (hq' ▸ hq)
  · have h := prime_index_tower_overlap hp hmod ht horder
    omega

/-- The removed family contains an index to which the parent obligation applies. -/
theorem witness_1723 : Odd 1723 ∧ 2 ≤ 1723 ∧ 1723 ≠ 23 ∧ 1723 ≠ 29 ∧
    ¬ IsPrimePow (4*1723-1) ∧ ¬ IsPrimePow (2*1723-1) ∧
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*1723 = q^t*(q+1)) ∧
    (∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ Nat.Prime (q^2+q+1) ∧
      1723 = q^2+q+1) := by
  obtain ⟨_, _, h4, h2, ht⟩ := order6892_parameters
  refine ⟨by decide, by decide, by decide, by decide, h4, h2, ht, ?_⟩
  exact ⟨41, (by decide : Nat.Prime 41).isPrimePow, by decide, by norm_num, by norm_num⟩

theorem main : H1 → H2 →
    OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro spence rest k odd hk h23 h29 h4 h2 ht
  by_cases h : ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ Nat.Prime (q^2+q+1) ∧ k = q^2+q+1
  · obtain ⟨q, hp, ho, prime, rfl⟩ := h
    obtain ⟨M, hM⟩ := spence q hp ho prime
    exact balanced_of_hadamard _ hk M hM
  · exact rest k odd hk h23 h29 h4 h2 ht h

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
