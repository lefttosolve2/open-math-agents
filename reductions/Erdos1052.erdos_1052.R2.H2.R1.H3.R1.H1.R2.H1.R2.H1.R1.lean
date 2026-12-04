import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R2

/-! Finiteness via bounds on the two residue classes of closure primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R2_H1_R1

/- Bound the part of a balanced prime set outside the residue class already
controlled by the exponent of three. -/
def H1 : Prop :=
  ∀ e k : ℕ, 2 ≤ e → 3^e < 2^k → 2^k < 2*3^e → ∃ B : ℕ,
    ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a → a % 2 = 0 →
      Squarefree (2^a+1) → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ 3^e) →
      (2^a+1)*(∏ p ∈ T, (1+p)) = 2^(a+1-k)*3^e*(∏ p ∈ T, p) →
      (T.filter (fun p => p % 3 ≠ 2)).card ≤ B

/- Bounded-length products of factors (1+1/p) have only finitely many
representations after adjoining the factor (1+1/2^a) and fixing the ratio.
Sorting the denominators turns distinct exponent solutions into an antichain
under coordinatewise comparison. -/
def H2 : Prop :=
  ∀ C D N : ℕ, 0 < C → 0 < D →
    {a : ℕ | ∃ T : Finset ℕ, T.card ≤ N ∧ (∀ p ∈ T, 0 < p) ∧
      C*(2^a+1)*(∏ p ∈ T, (1+p)) = D*2^a*(∏ p ∈ T, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R2.H1 := by
  intro bound finite e k he hlow hhigh
  obtain ⟨B, hb⟩ := bound e k he hlow hhigh
  apply (finite (2^k) (2*3^e) (e+B) (by positivity) (by positivity)).subset
  intro a ha
  obtain ⟨ha5, _, heven, _, _, _, _, hcount, _, hsq, hbal⟩ := ha
  let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ 3^e)
  let T := (fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z)))^[a] (P (2^a+1))
  have ht := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R2.iter_spec (OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R2.filter_spec (3^e)) (2^a+1) a
  have hc := hb a T ha5 heven hsq ht hbal
  refine ⟨T, ?_, fun p hp => (ht p hp).1.pos, ?_⟩
  · have hsum := Finset.card_filter_add_card_filter_not (s := T) (fun p => p % 3 = 2)
    change (T.filter (fun p => p % 3 = 2)).card ≤ e at hcount
    rw [← hsum]
    apply Nat.add_le_add hcount
    simpa only [ne_eq] using hc
  · have hk := (le_max_right 5 k).trans ha5
    have hpow : 2^k * 2^(a+1-k) = 2^a*2 := by
      rw [← pow_add, show k+(a+1-k) = a+1 by omega, pow_succ]
    change (2^a+1)*(∏ p ∈ T, (1+p)) = _ at hbal
    calc
      _ = 2^k*((2^a+1)*(∏ p ∈ T, (1+p))) := by ring
      _ = _ := by rw [hbal]; change 2^k*(2^(a+1-k)*3^e*(∏ p ∈ T, p)) = _; nlinarith only [congrArg (fun x : ℕ => x * 3^e * (∏ p ∈ T, p)) hpow]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R2_H1_R1
