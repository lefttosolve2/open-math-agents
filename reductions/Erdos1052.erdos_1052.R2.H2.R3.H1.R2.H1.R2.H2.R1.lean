import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2

/-!
# Splitting the unary Mersenne-supplier bound by dyadic depth

The unary odd-valuation shifts `ordCompl[2] (1+p) = q` above a simple Mersenne prime
`q > 3` of `S` split into two structurally disjoint shapes, already separated by the
residue facts of the parent reduction (its `H1`, proved):

* Cunningham links `1 + p = 2 * q`: here `p = 2 * q - 1 = 2 ^ (m+1) - 3` is
  `5 (mod 8)`, eligible to divide the seed `2 ^ a + 1` only for even `a`. These are the
  only unary suppliers that can be seed roots.
* deep dyadic shifts `8 ∣ 1 + p`: here `p ≡ 7 (mod 8)` never divides `2 ^ a + 1`
  (parent `H1`, second clause), so the balance equation forces the supplier into an
  interior chain vertex: some strictly larger `t ∈ S` with `p ∣ 1 + t`.

The two hypotheses bound each shape separately, with its own finite odd-prime sieve;
`main` merges the two sieves and sums the two bounds.
-/

-- Credit: @theopavlove
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R1

/-- Uniformly bound the Cunningham-link unary suppliers `1 + p = 2 * q` above a simple
Mersenne prime `q > 3` of `S`, outside a finite odd-prime sieve. -/ 
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ (T : Finset ℕ) (B : ℕ), (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p =>
        Odd ((1+p).factorization 2) ∧ p % 3 = 1 ∧
        (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ ordCompl[2] (1+p) = q ∧
          (1+p = 2*q ∧ p % 8 = 5 ∧ (p ∣ 2^a+1 → Even a))) ∧
        ∀ r ∈ T, ¬ r ∣ 1+p)).card ≤ B

/-- Uniformly bound the deep-dyadic unary suppliers `8 ∣ 1 + p` above a simple Mersenne
prime `q > 3` of `S`, outside a finite odd-prime sieve. -/ 
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ (T : Finset ℕ) (B : ℕ), (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p =>
        Odd ((1+p).factorization 2) ∧ p % 3 = 1 ∧
        (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ ordCompl[2] (1+p) = q ∧
          (8 ∣ 1+p ∧ p % 8 = 7 ∧ ¬ p ∣ 2^a+1 ∧ ∃ t ∈ S, p < t ∧ p ∣ 1+t)) ∧
        ∀ r ∈ T, ¬ r ∣ 1+p)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2.H2 := by
  intro hA hB c hc hpower
  obtain ⟨T₁, B₁, hT₁, hB₁⟩ := hA c hc hpower
  obtain ⟨T₂, B₂, hT₂, hB₂⟩ := hB c hc hpower
  refine ⟨T₁ ∪ T₂, B₁ + B₂, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_union.mp hr with hr₁ | hr₂
    · exact hT₁ r hr₁
    · exact hT₂ r hr₂
  intro a S b u ha hsize hint hp hbal
  have hA₁ : (S.filter (fun p =>
      Odd ((1+p).factorization 2) ∧ p % 3 = 1 ∧
      (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ ordCompl[2] (1+p) = q ∧
        (1+p = 2*q ∧ p % 8 = 5 ∧ (p ∣ 2^a+1 → Even a))) ∧
      ∀ r ∈ T₁, ¬ r ∣ 1+p)).card ≤ B₁ := hB₁ a S ha hsize hint hp hbal
  have hA₂ : (S.filter (fun p =>
      Odd ((1+p).factorization 2) ∧ p % 3 = 1 ∧
      (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ ordCompl[2] (1+p) = q ∧
        (8 ∣ 1+p ∧ p % 8 = 7 ∧ ¬ p ∣ 2^a+1 ∧ ∃ t ∈ S, p < t ∧ p ∣ 1+t)) ∧
      ∀ r ∈ T₂, ¬ r ∣ 1+p)).card ≤ B₂ := hB₂ a S ha hsize hint hp hbal
  have hcover : S.filter (fun p =>
      Odd ((1+p).factorization 2) ∧ p % 3 = 1 ∧
      (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ ordCompl[2] (1+p) = q ∧
        ((1+p = 2*q ∧ p % 8 = 5 ∧ (p ∣ 2^a+1 → Even a)) ∨
         (8 ∣ 1+p ∧ p % 8 = 7 ∧ ¬ p ∣ 2^a+1 ∧ ∃ t ∈ S, p < t ∧ p ∣ 1+t))) ∧
      ∀ r ∈ T₁ ∪ T₂, ¬ r ∣ 1+p) ⊆
      (S.filter (fun p =>
        Odd ((1+p).factorization 2) ∧ p % 3 = 1 ∧
        (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ ordCompl[2] (1+p) = q ∧
          (1+p = 2*q ∧ p % 8 = 5 ∧ (p ∣ 2^a+1 → Even a))) ∧
        ∀ r ∈ T₁, ¬ r ∣ 1+p)) ∪
      (S.filter (fun p =>
        Odd ((1+p).factorization 2) ∧ p % 3 = 1 ∧
        (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ ordCompl[2] (1+p) = q ∧
          (8 ∣ 1+p ∧ p % 8 = 7 ∧ ¬ p ∣ 2^a+1 ∧ ∃ t ∈ S, p < t ∧ p ∣ 1+t)) ∧
        ∀ r ∈ T₂, ¬ r ∣ 1+p)) := by
    intro p hpF
    obtain ⟨hpS, hodd, hmod, ⟨q, hqS, hq3, hqm, hqp, hdisj⟩, hsieve⟩ := Finset.mem_filter.mp hpF
    have hs₁ : ∀ r ∈ T₁, ¬ r ∣ 1+p := fun r hr => hsieve r (Finset.mem_union_left _ hr)
    have hs₂ : ∀ r ∈ T₂, ¬ r ∣ 1+p := fun r hr => hsieve r (Finset.mem_union_right _ hr)
    rcases hdisj with hcase | hcase
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hpS, hodd, hmod, ⟨q, hqS, hq3, hqm, hqp, hcase⟩, hs₁⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hpS, hodd, hmod, ⟨q, hqS, hq3, hqm, hqp, hcase⟩, hs₂⟩)
  exact ((Finset.card_le_card hcover).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add hA₁ hA₂)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R1
