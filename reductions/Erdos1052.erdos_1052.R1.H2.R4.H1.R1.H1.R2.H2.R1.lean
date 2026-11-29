import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2_H2_R1

/-- Each selected simple prime contributes a multiple of q to the
product formula for the unitary divisor sum of n. -/
def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ n.factorization q →
    ∀ T : Finset ℕ, (∀ p ∈ T, p ∈ n.primeFactors ∧ n.factorization p = 1 ∧ q ∣ 1 + p) →
    T.card ≤ n.factorization q + 1

/-- At a fixed level, bound the exponent of a repeated prime that occurs
as the least factor of an odd cofactor of a simple prime divisor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
    (1 + p).factorization 2 = k →
    let q := ((1 + p) / 2 ^ k).minFac
    2 ≤ n.factorization q → n.factorization q ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2.H2 := by
  intro budget cap k
  obtain ⟨E, hE⟩ := cap k
  refine ⟨E + 1, fun n hn hns q hq => ?_⟩
  let T := ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
    (fun p => (1 + p).factorization 2 = k)).filter (fun p => ((1 + p) / 2 ^ k).minFac = q)
  change T.card ≤ E + 1
  by_cases ht : T.Nonempty
  · obtain ⟨r, hr⟩ := ht
    obtain ⟨⟨⟨hrn, hro, hrs⟩, hrk⟩, hrq⟩ := Finset.mem_filter.mp hr |>.imp_left
      (fun h => (Finset.mem_filter.mp h).imp_left Finset.mem_filter.mp)
    have he := hE n hn hns r hrn hro hrs hrk
    dsimp only at he
    rw [hrq] at he
    apply (budget n q hn hq T ?_).trans (Nat.add_le_add_right (he hq) 1)
    intro p hp
    obtain ⟨hpk, hlabel⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn, hk⟩ := Finset.mem_filter.mp hpk
    obtain ⟨hmem, _, hs⟩ := Finset.mem_filter.mp hpn
    refine ⟨hmem, hs, ?_⟩
    rw [← hlabel]
    exact (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (hk ▸ Nat.ordProj_dvd _ _))
  · simp [Finset.not_nonempty_iff_eq_empty.mp ht]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2_H2_R1
