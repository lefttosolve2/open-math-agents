import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R2_H2_R1

-- Uniform bound on the number of primes in the canonical closure.
def H1 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 → ¬ 3 ∣ d → 2 ^ (k + 1) < 3 * d →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ B : ℕ, ∀ a : ℕ, let u := 2^a+1
      let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
      let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
      let T := step^[a] (P u)
      max 5 k ≤ a ∧ (a % 2 = 1 → a % 6 = 1) ∧ a % 8 ≠ 4 ∧ a % 32 ≠ 16 ∧
      (a % 16 = 8 → 11 ∣ d ∨ 43 ∣ d) ∧ (a % 64 = 32 → 107 ∣ d) ∧
      (a % 4 = 2 → 2 ^ (k + 2) < 5 * d) ∧ (a % 12 = 6 → 7 ∣ d ∨ 2 ^ (k + 6) < 65 * d) ∧
      (∀ b ∈ ({42, 72, 74, 78} : Finset ℕ), ¬ (b ∣ a ∧ Odd (a / b))) ∧
      3 ∈ T ∧ (T.filter (fun z => z % 3 = 2)).card = (a + 1) % 2 ∧
      u.Coprime d ∧ Squarefree u ∧
      u*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T, z) → T.card ≤ B

-- For bounded tuple length, Dickson's lemma gives a coordinatewise
-- increasing pair of sorted tuples along any infinite sequence.
-- Their products of (1+1/z) decrease weakly, whereas balance requires
-- these products to increase strictly with the exponent.
def H2 : Prop :=
  ∀ d k B : ℕ, 0 < d →
    {a : ℕ | k ≤ a ∧ ∃ T : Finset ℕ, T.card ≤ B ∧ (∀ z ∈ T, 0 < z) ∧
      (2^a+1)*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T, z)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R2.H2 := by
  intro hcard hfinite d k hd hgt hlo hhi hone hthree hratio hres
  obtain ⟨B, hB⟩ := hcard d k hd hgt hlo hhi hone hthree hratio hres
  apply (hfinite d k B (by omega)).subset
  intro a ha
  have hc := hB a ha
  obtain ⟨hmin, _, _, _, _, _, _, _, _, _, _, _, _, hbal⟩ := ha
  refine ⟨(le_max_right 5 k).trans hmin, _, hc, ?_, hbal⟩
  intro z hz
  exact ((OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R2.iter_spec
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R2.filter_spec d) (2^a+1) a z hz).1).pos

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R2_H2_R1
