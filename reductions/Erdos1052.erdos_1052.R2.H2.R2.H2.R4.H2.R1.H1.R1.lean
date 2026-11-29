import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H2_R1_H1_R1

-- Exclude simultaneous growth of the support and both children of a triple shift.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, ∀ p r w : ℕ, p ∈ S → r ∈ S → w.Prime → w ≠ 2 →
      p ≠ r → w ≠ p → w ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      (w ∣ c ∨ w ∈ S) → p * r * w ∣ 1 + q →
      min S.card (min p r) ≤ B

-- Fixed-length multiplicative Egyptian fractions have bounded coordinates:
-- including the power of two gives one extra coordinate in the balanced product.
def H2 : Prop :=
  ∀ c K : ℕ, Odd c → ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
    0 < a → S.card ≤ K → (∀ s ∈ S, 0 < s) →
    u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
    ∀ s ∈ S, s ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H2_R1.H1 := by
  intro hescape hfixed c hc hpow
  obtain ⟨K, hK⟩ := hescape c hc hpow
  obtain ⟨L, hL⟩ := hfixed c K hc
  refine ⟨max K L, ?_⟩
  intro a S b u ha hcard hsub hs heq q hq p r w hp hr hw hw2 hpr hwp hwr
    hpq hrq hps hrs huniq hloc hdvd
  have htriple := hK a S ha hcard hsub hs heq q hq p r w hp hr hw hw2 hpr hwp hwr
    hpq hrq hps hrs huniq hloc hdvd
  have hsmall : min p r ≤ max K L := by
    by_cases hsize : S.card ≤ K
    · have hpl := hL a S (by omega) hsize (fun s h => (hs s h).1.pos) heq p hp
      omega
    · omega
  let T := (S.erase p).erase r
  let A := u * ∏ s ∈ T, (1 + s)
  let D := (2 * b) * ∏ s ∈ T, s
  change A ≤ max K L * (D - A)
  have hr' : r ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpr, hr⟩
  have factor (f : ℕ → ℕ) : (∏ s ∈ S, f s) = f p * (f r * ∏ s ∈ T, f s) := by
    rw [← Finset.mul_prod_erase S f hp, ← Finset.mul_prod_erase (S.erase p) f hr']
  have hbal : A * (1 + p) * (1 + r) = D * p * r := by
    rw [factor (fun s => 1 + s), factor (fun s => s)] at heq
    simpa only [A, D, id_eq, mul_comm, mul_left_comm, mul_assoc] using heq
  have pp := (hs p hp).1.pos
  have rr := (hs r hr).1.pos
  have haD : A ≤ D := by
    apply Nat.le_of_mul_le_mul_right _ pp
    apply Nat.le_of_mul_le_mul_right _ rr
    rw [← hbal]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left A (by omega)) (by omega)
  let d := D - A
  have hsplit : d + A = D := Nat.sub_add_cancel haD
  have hgap : d * p * r = A * (p + r + 1) := by
    rw [← hsplit] at hbal
    nlinarith only [hbal]
  have hmin : A ≤ min p r * d := by
    rcases le_total p r with h | h
    · rw [min_eq_left h]
      apply Nat.le_of_mul_le_mul_right _ rr
      calc
        A * r ≤ A * (p + r + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = p * d * r := by rw [← hgap, mul_comm d p]
    · rw [min_eq_right h]
      apply Nat.le_of_mul_le_mul_right _ pp
      calc
        A * p ≤ A * (p + r + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = r * d * p := by rw [← hgap]; ring
  exact hmin.trans (Nat.mul_le_mul_right _ hsmall)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H2_R1_H1_R1
