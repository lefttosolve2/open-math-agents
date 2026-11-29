import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1
-- Credit: @zangetsu787
--
-- The exit set X = {q in E : d q not in E} splits into three classes by residues mod 3:
--   A: q = 2 mod 3,  B: d q = 2 mod 3,  C: q = 1 mod 3 and d q = 1 mod 3.
-- For q in X we have 2^h * d q = 1+q (h = v2(1+q)), q prime, 32 | 1+q (so q > 3,
-- hence q % 3 != 0), and d q % 3 != 0 (else 3 | 1+q and q = 2 mod 3).  Thus every
-- exit lies in A, B or C, and the three hypotheses below bound each class uniformly.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1

def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    let d := fun q : ℕ => ordCompl[2] (1+q)
    let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
    let X := E.filter (fun q => d q ∉ E)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    (X.filter (fun q => q % 3 = 2)).card ≤ K

def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    let d := fun q : ℕ => ordCompl[2] (1+q)
    let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
    let X := E.filter (fun q => d q ∉ E)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    (X.filter (fun q => d q % 3 = 2)).card ≤ K

def H3 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    let d := fun q : ℕ => ordCompl[2] (1+q)
    let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
    let X := E.filter (fun q => d q ∉ E)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    (X.filter (fun q => q % 3 = 1 ∧ d q % 3 = 1)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.H1 := by
  intro h1 h2 h3 c hc hf
  obtain ⟨K₁, hK₁⟩ := h1 c hc hf
  obtain ⟨K₂, hK₂⟩ := h2 c hc hf
  obtain ⟨K₃, hK₃⟩ := h3 c hc hf
  refine ⟨K₁ + K₂ + K₃, ?_⟩
  intro a S
  dsimp only
  intro ha hScard hSsub hSprime hbal
  let b : ℕ := 2^a*c
  let u : ℕ := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
  let d : ℕ → ℕ := fun q => ordCompl[2] (1+q)
  let E : Finset ℕ := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
  let X : Finset ℕ := E.filter (fun q => d q ∉ E)
  have b1 : (X.filter (fun q => q % 3 = 2)).card ≤ K₁ := by
    simpa [b, u, d, E, X] using hK₁ a S ha hScard hSsub hSprime hbal
  have b2 : (X.filter (fun q => d q % 3 = 2)).card ≤ K₂ := by
    simpa [b, u, d, E, X] using hK₂ a S ha hScard hSsub hSprime hbal
  have b3 : (X.filter (fun q => q % 3 = 1 ∧ d q % 3 = 1)).card ≤ K₃ := by
    simpa [b, u, d, E, X] using hK₃ a S ha hScard hSsub hSprime hbal
  let A : Finset ℕ := X.filter (fun q => q % 3 = 2)
  let B : Finset ℕ := X.filter (fun q => d q % 3 = 2)
  let C : Finset ℕ := X.filter (fun q => q % 3 = 1 ∧ d q % 3 = 1)
  have hcover : X ⊆ A ∪ (B ∪ C) := by
    intro q hq
    have hqE : q ∈ E := (Finset.mem_filter.mp hq).1
    have hqS : q ∈ S := (Finset.mem_filter.mp hqE).1
    have hqprime : q.Prime := (hSprime q hqS).1
    have hq32 : 32 ∣ 1+q := (Finset.mem_filter.mp hqE).2.2
    have hqge : 31 ≤ q := by
      have hpos : 0 < 1+q := by omega
      have hle := Nat.le_of_dvd hpos hq32
      omega
    have hqmod3ne : q % 3 ≠ 0 := by
      intro h
      have h3dvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
      have hqeq3 : q = 3 := by
        have hh := (Nat.dvd_prime hqprime).mp h3dvd
        omega
      omega
    have heq : 2 ^ ((1+q).factorization 2) * d q = 1 + q := by
      simpa [d] using (Nat.ordProj_mul_ordCompl_eq_self (1+q) 2)
    by_cases hq2 : q % 3 = 2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hq, hq2⟩))
    · have hq1 : q % 3 = 1 := by omega
      have hdne : d q % 3 ≠ 0 := by
        intro hd0
        have h3dd : 3 ∣ d q := Nat.dvd_of_mod_eq_zero hd0
        have h3dvd : 3 ∣ 1 + q := by
          rw [← heq]
          exact dvd_mul_of_dvd_right h3dd _
        have hm : (1+q) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
        omega
      by_cases hd2 : d q % 3 = 2
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hq, hd2⟩))))
      · have hd1 : d q % 3 = 1 := by omega
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hq, hq1, hd1⟩))))
  have hc₁ : X.card ≤ (A ∪ (B ∪ C)).card := Finset.card_le_card hcover
  have hc₂ : (A ∪ (B ∪ C)).card ≤ A.card + (B.card + C.card) := by
    calc
      (A ∪ (B ∪ C)).card ≤ A.card + (B ∪ C).card := Finset.card_union_le _ _
      _ ≤ A.card + (B.card + C.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
  have hA : A.card ≤ K₁ := by simpa [A] using b1
  have hB : B.card ≤ K₂ := by simpa [B] using b2
  have hC : C.card ≤ K₃ := by simpa [C] using b3
  change X.card ≤ K₁ + K₂ + K₃
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1
