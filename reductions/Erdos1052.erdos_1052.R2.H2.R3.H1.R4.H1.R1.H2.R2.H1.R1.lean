import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H2_R2_H1_R1

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (let p := ordCompl[2] (1 + r)
        p ∈ S ∧ ¬ p ∣ 2 ^ a + 1 ∧ (let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)))).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun r => (¬ r ∣ 2 ^ a + 1 ∧ ∃ s ∈ S, r ∣ 1 + s) ∧ (let p := ordCompl[2] (1 + r)
        p ∈ S ∧ ¬ p ∣ 2 ^ a + 1 ∧ (let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H2_R2.H1 := by
  classical
  intro hseed hshift c hc hpow
  obtain ⟨A, hA⟩ := hseed c hc hpow
  obtain ⟨B, hB⟩ := hshift c hc hpow
  let d := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  refine ⟨A + B + d.primeFactors.card, ?_⟩
  intro a S b u ha hcard hsub hS heq
  let U := S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (let p := ordCompl[2] (1 + r)
        p ∈ S ∧ ¬ p ∣ 2 ^ a + 1 ∧ (let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)))
  let V := S.filter (fun r => (¬ r ∣ 2 ^ a + 1 ∧ ∃ s ∈ S, r ∣ 1 + s) ∧ (let p := ordCompl[2] (1 + r)
        p ∈ S ∧ ¬ p ∣ 2 ^ a + 1 ∧ (let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)))
  have hU : U.card ≤ A := hA a S ha hcard hsub hS heq
  have hV : V.card ≤ B := hB a S ha hcard hsub hS heq
  apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add hU hV) d.primeFactors.card)
  apply le_trans _ ((Finset.card_union_le (U ∪ V) d.primeFactors).trans
    (Nat.add_le_add_right (Finset.card_union_le U V) _))
  apply Finset.card_le_card
  intro r hr
  obtain ⟨hrS, hchain⟩ := Finset.mem_filter.mp hr
  have hrP := (hS r hrS).1
  by_cases h : r ∣ 2 ^ a + 1
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrS, h, hchain⟩ : r ∈ U))
  by_cases hcore : r ∣ d
  · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hrP, hcore, hd⟩)
  have hu : ¬ r ∣ u := by
    change ¬ r ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)
    rw [sigma_power_two_times (by omega : 0 < a) hc]
    exact fun hh => (hrP.dvd_mul.mp hh).elim h hcore
  have hdiv : r ∣ u * (∏ s ∈ S, (1 + s)) := by
    rw [heq]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x) hrS) _
  have hparent := (hrP.prime.dvd_finsetProd_iff (fun s : ℕ => 1 + s)).mp
    ((hrP.dvd_mul.mp hdiv).resolve_left hu)
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨hrS, ⟨h, hparent⟩, hchain⟩ : r ∈ V))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H2_R2_H1_R1
