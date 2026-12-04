import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H2_R1

/-! For a fixed core, cover the eligible Mersenne primes by the divisor sets of
branching shifts. The size of the cover and the size of each divisor set
give a product bound. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H2_R1_H2_R1

open scoped Classical

/-- Bound the number of shifts containing a large Mersenne prime and a distinct
simple prime from the completion. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p =>
        ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p ∧
          ∃ r ∈ S, r ≠ q ∧ r ∣ 1 + p)).card ≤ K

/-- A single shift can absorb only boundedly many large simple Mersenne primes
in a completion of the fixed core. This includes shifts with a single divisor of this kind. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ S, (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H2_R1.H2 := by
  classical
  intro hparents hlocal c hc hpow
  obtain ⟨B, hB⟩ := hparents c hc hpow
  obtain ⟨D, hD⟩ := hlocal c hc hpow
  refine ⟨B * D, ?_⟩
  intro a S b u ha hsize hrange hprimes hbal
  let P := S.filter (fun p =>
        ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p ∧
          ∃ r ∈ S, r ≠ q ∧ r ∣ 1 + p)
  let F := fun p : ℕ => S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
  have hP : P.card ≤ B := hB a S ha hsize hrange hprimes hbal
  have hF (p) (hp : p ∈ P) : (F p).card ≤ D :=
    hD a S ha hsize hrange hprimes hbal p (Finset.mem_filter.mp hp).1
  apply le_trans (Finset.card_le_card (t := P.biUnion F) ?_)
  · calc
      (P.biUnion F).card ≤ ∑ p ∈ P, (F p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, D := Finset.sum_le_sum hF
      _ = P.card * D := by simp
      _ ≤ B * D := Nat.mul_le_mul_right D hP
  · intro q hq
    obtain ⟨hqS, hlarge, _, _, hm, p, hp, r, hr, hne, hd⟩ := Finset.mem_filter.mp hq
    have hqdiv : q ∣ 1 + p := (dvd_mul_right q r).trans hd
    have hrdiv : r ∣ 1 + p := (dvd_mul_left r q).trans hd
    exact Finset.mem_biUnion.mpr ⟨p,
      Finset.mem_filter.mpr ⟨hp, q, hqS, hlarge, hm, hqdiv, r, hr, hne, hrdiv⟩,
      Finset.mem_filter.mpr ⟨hqS, hlarge, hm, hqdiv⟩⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H2_R1_H2_R1
