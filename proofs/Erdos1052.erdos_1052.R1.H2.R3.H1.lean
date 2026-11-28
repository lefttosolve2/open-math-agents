import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3

/-!
# Subbarao-Warren finiteness for fixed odd prime-factor count

We prove `Erdos1052.erdos_1052.R1.H2.R3.H1` using
`OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors`: any even unitary perfect number `n`
has `n.primeFactors.card = (n.primeFactors.erase 2).card + 1`, so `n` is bounded by the supremum
of the finite set `{m | IsUnitaryPerfect m ∧ m.primeFactors.card = k + 1}`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H1 := by
  classical
  have hfin (m : ℕ) : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = m + 1}.Finite :=
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors (m + 1)
  refine ⟨fun m => (hfin m).toFinset.sup id, ?_⟩
  intro n hn hv2
  have hn0 : n ≠ 0 := hn.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ n := by
    simpa using (padicValNat_dvd_iff_le hn0).mpr hv2
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hcard : n.primeFactors.card = (n.primeFactors.erase 2).card + 1 :=
    (Finset.card_erase_add_one h2mem).symm
  have hmem : n ∈ (hfin (n.primeFactors.erase 2).card).toFinset :=
    (hfin (n.primeFactors.erase 2).card).mem_toFinset.mpr ⟨hn, hcard⟩
  exact Finset.le_sup (f := id) hmem
