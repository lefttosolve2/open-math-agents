import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4

/-! Trace each unary parent back through the balance equation. For divisors of the
variable seed, quadratic residuosity restricts the shift to exactly twice its odd part. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R2

open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p =>
        (p ∣ 2 ^ a + 1 ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p =>
        (¬ p ∣ 2 ^ a + 1 ∧ ∃ r ∈ S, p ∣ 1 + r) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)).card ≤ K

/-- For a seed divisor, an even shift exponent would force divisibility by three.
An exponent at least three would give a prime congruent to seven modulo eight,
for which two is a square and minus one is a nonsquare. -/
def H3 : Prop :=
  ∀ p a : ℕ, p.Prime → 3 < p → p ∣ 2 ^ a + 1 →
    (ordCompl[2] (1 + p)) % 3 = 1 → 1 + p = 2 * ordCompl[2] (1 + p)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4.H1 := by
  intro hseed hshift harith c hc hpower
  classical
  obtain ⟨A, hA⟩ := hseed c hc hpower
  obtain ⟨B, hB⟩ := hshift c hc hpower
  let d := ∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r)
  have hd : 0 < d := Finset.prod_pos fun _ _ => by positivity
  refine ⟨d.primeFactors.card + A + B, ?_⟩
  intro a S b u ha hcard hsub hS heq
  let P := fun p : ℕ =>
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1
  let T := S.filter P
  let U := S.filter (fun p => (p ∣ 2 ^ a + 1 ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧ P p)
  let V := S.filter (fun p => (¬ p ∣ 2 ^ a + 1 ∧ ∃ r ∈ S, p ∣ 1 + r) ∧ P p)
  have hu : u = (2 ^ a + 1) * d := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4.sigma_power_two_times (by omega) hc
  have cover : T ⊆ d.primeFactors ∪ U ∪ V := by
    intro p hp
    obtain ⟨hpS, hP⟩ := Finset.mem_filter.mp hp
    have prime := (hS p hpS).1
    by_cases hpd : p ∣ d
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨prime, hpd, hd.ne'⟩))
    by_cases hs : p ∣ 2 ^ a + 1
    · have hp3 : 3 < p := by
        have hbound := Nat.le_of_dvd (by omega : 0 < 1 + p) (Nat.ordCompl_dvd (1 + p) 2)
        have hmod := hP.2.2.1
        omega
      have hform := harith p a prime hp3 hs hP.2.2.2.1
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hpS, ⟨hs, hform⟩, hP⟩))
    have hdiv : p ∣ u * ∏ r ∈ S, (1 + r) := by
      rw [heq]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hpS) _
    rw [hu] at hdiv
    have hprod := (prime.dvd_mul.mp hdiv).resolve_left
      (fun h => (prime.dvd_mul.mp h).elim hs hpd)
    have hr := (prime.prime.dvd_finsetProd_iff (fun r : ℕ => 1 + r)).mp hprod
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpS, ⟨hs, hr⟩, hP⟩)
  have hU : U.card ≤ A := hA a S ha hcard hsub hS heq
  have hV : V.card ≤ B := hB a S ha hcard hsub hS heq
  calc
    T.card ≤ (d.primeFactors ∪ U ∪ V).card := Finset.card_le_card cover
    _ ≤ (d.primeFactors ∪ U).card + V.card := Finset.card_union_le ..
    _ ≤ d.primeFactors.card + A + B := by
      have := Finset.card_union_le d.primeFactors U
      omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R2
