import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1
-- Credit: @zangetsu787
--
-- Split by p mod 3.  For a prime p >= 3151 we have p != 3, so p % 3 is 1 or 2.
-- The forced partner in the S.card = 3 special branch is 2*p-1 when p % 3 = 1
-- and 4*p-1 otherwise.  H1 treats the first residue, H2 the other one.  Each
-- keeps only the p-relevant antecedents; main feeds the full family into it by
-- projection and takes the very same witness A in both branches.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p ∈ (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089),
    p % 3 = 1 →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    padicValNat 2 n % 128 = 64 →
    3 ≤ S.card → S.card ≤ 18 →
    p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
    (274177 ^ 8 ∣ n ∧ 8 ∣ n.factorization 274177) →
    (S.card = 3 → 3188 ≤ p ∧ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) ∧
      (let q := if p % 3 = 1 then 2 * p - 1 else 4 * p - 1
       q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ q + 1 < 24073)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ p ∈ (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089),
    p % 3 ≠ 1 →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    padicValNat 2 n % 128 = 64 →
    3 ≤ S.card → S.card ≤ 18 →
    p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
    (274177 ^ 8 ∣ n ∧ 8 ∣ n.factorization 274177) →
    (S.card = 3 → 3188 ≤ p ∧ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) ∧
      (let q := if p % 3 = 1 then 2 * p - 1 else 4 * p - 1
       q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ q + 1 < 24073)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2
  intro p hp
  by_cases hmod : p % 3 = 1
  · rcases h1 p hp hmod with ⟨A, hA⟩
    refine ⟨A, ?_⟩
    intro n hn S hS hzz hprodS hN hl hcore hY ha hcop hcmin hcmax hnot7927 hpS hpmin hQ h274 hspecial
    have hspecial' : S.card = 3 → 3188 ≤ p ∧ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) ∧
        (let q := if p % 3 = 1 then 2 * p - 1 else 4 * p - 1
         q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ q + 1 < 24073) := by
      intro hs3
      rcases hspecial hs3 with ⟨_, _, _, h3188, h7927, hq⟩
      exact ⟨h3188, h7927, hq⟩
    exact hA n hn S hS hzz hN hcore hY ha hcmin hcmax hpS hpmin hQ h274 hspecial'
  · rcases h2 p hp hmod with ⟨A, hA⟩
    refine ⟨A, ?_⟩
    intro n hn S hS hzz hprodS hN hl hcore hY ha hcop hcmin hcmax hnot7927 hpS hpmin hQ h274 hspecial
    have hspecial' : S.card = 3 → 3188 ≤ p ∧ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) ∧
        (let q := if p % 3 = 1 then 2 * p - 1 else 4 * p - 1
         q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ q + 1 < 24073) := by
      intro hs3
      rcases hspecial hs3 with ⟨_, _, _, h3188, h7927, hq⟩
      exact ⟨h3188, h7927, hq⟩
    exact hA n hn S hS hzz hN hcore hY ha hcmin hcmax hpS hpmin hQ h274 hspecial'

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
