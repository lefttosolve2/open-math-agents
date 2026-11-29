import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4.H2 := by
  intro n p hn S hS hS2 hbad hpS hmin
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨z, hzS, _, hzle⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.exists_prime_le_of_nonadmissible S hS2 (fun z hz => ((hS z).mp hz).1) hbad
  have hpbd : p ≤ 526 * S.card * (S.card + 3) := (hmin z hzS).trans hzle
  have hsrc : ∀ z ∈ S, 2 ≤ n.factorization z ∧
      ((n.primeFactors.erase 2).filter (fun q => z ∣ 1 + q ^ n.factorization q)).card ≤ n.factorization z := by
    intro z hz
    obtain ⟨hzp, hz2, hz2n⟩ := (hS z).mp hz
    have hze : 2 ≤ n.factorization z := (hzp.pow_dvd_iff_le_factorization hn0).mp hz2n
    refine ⟨hze, ?_⟩
    have h := congrArg (fun t : ℕ => t.factorization z) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
        Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply] at h
    have htwo : (2 : ℕ).factorization z = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd => hz2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hzp.two_le))
    rw [htwo, zero_add] at h
    set V := (n.primeFactors.erase 2).filter (fun q => z ∣ 1 + q ^ n.factorization q)
    calc V.card = ∑ _q ∈ V, 1 := by simp
      _ ≤ ∑ q ∈ V, (1 + q ^ n.factorization q).factorization z :=
        Finset.sum_le_sum fun q hq =>
          (hzp.dvd_iff_one_le_factorization (by positivity)).mp (Finset.mem_filter.mp hq).2
      _ ≤ ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization z :=
        Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.erase_subset 2 _))
      _ = n.factorization z := h
  have hpsrc := (hsrc p hpS).2
  have hsimp : ∀ q ∈ (n.primeFactors \ S).erase 2, n.factorization q = 1 := by
    intro q hq
    obtain ⟨hq2, hqs⟩ := Finset.mem_erase.mp hq
    obtain ⟨hqn, hqnS⟩ := Finset.mem_sdiff.mp hqs
    have hqp := Nat.prime_of_mem_primeFactors hqn
    have hqd := Nat.dvd_of_mem_primeFactors hqn
    have h1 : 1 ≤ n.factorization q := (hqp.dvd_iff_one_le_factorization hn0).mp hqd
    have hlt2 : n.factorization q < 2 := by
      by_contra hge
      push Not at hge
      have hq2n : q ^ 2 ∣ n := (hqp.pow_dvd_iff_le_factorization hn0).mpr hge
      exact hqnS ((hS q).mpr ⟨hqp, hq2, hq2n⟩)
    omega
  exact ⟨hpbd, hpsrc, hsimp⟩
