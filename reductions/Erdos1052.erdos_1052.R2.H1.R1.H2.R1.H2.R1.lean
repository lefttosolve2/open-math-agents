import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2
-- Credit: @tctx
-- The exact transfer product gives a two-sided estimate. If m internal sources feed
-- the repeated core and each sends at most K, then 3^m ≤ gcd ≤ max(1,K)^m.
-- For Wall's example only p = 109 contributes, via 109 + 1 = 2 * 5 * 11.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1

-- Count shifts feeding both a simple odd prime and a repeated odd prime.
def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      ((S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)).filter
        (fun p => ∃ q ∈ R, q ∣ p + 1)).card ≤ L

-- Bound the repeated-prime part of just one such shift, independently of their number.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      ∀ p ∈ S, (∃ r ∈ S, r ∣ p + 1) → (∃ q ∈ R, q ∣ p + 1) →
        (∏ q ∈ R, q ^ (p + 1).factorization q) ≤ K

-- The unitary balance ensures no repeated-prime valuation is truncated by the gcd.
-- This holds for every subcollection of simple shifts.
theorem transfer_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (T : Finset ℕ)
    (hT : T ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    Nat.gcd (∏ q ∈ R, q ^ n.factorization q) (∏ p ∈ T, ordCompl[2] (p + 1)) =
      ∏ p ∈ T, ∏ q ∈ R, q ^ (p + 1).factorization q := by
  classical
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let D := ∏ p ∈ T, (p + 1)
  let c := ∏ q ∈ R, q ^ n.factorization q
  have hR : R ⊆ n.primeFactors := Finset.filter_subset _ _
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  obtain ⟨hnpos, hbalance⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hbalance
  have hd : D ∣ 2 * n := by
    rw [← hbalance]
    have he : D = ∏ p ∈ T, (1 + p ^ n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp (hT hp)).2.2, pow_one, add_comm]
    rw [he]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (hT.trans (Finset.filter_subset _ _))
  have hvals (q) (hq : q ∈ R) : D.factorization q ≤ n.factorization q := by
    have h := (Nat.factorization_le_iff_dvd hD (mul_ne_zero two_ne_zero hnpos.ne')).mpr hd q
    have hne := (Finset.mem_filter.mp hq).2.1
    simpa [Nat.factorization_mul two_ne_zero hnpos.ne', Nat.Prime.factorization_self,
      Nat.prime_two.factorization, Finsupp.single_apply, Ne.symm hne, hne] using h
  have hc : c ≠ 0 := ppart_ne_zero hR
  have hproj : Nat.gcd c D = ∏ q ∈ R, q ^ D.factorization q := by
    apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)).ne'
      (Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hR hq)).ne_zero)
    intro q
    rw [Nat.factorization_gcd hc hD, Finsupp.inf_apply]
    change min (c.factorization q) (D.factorization q) = _
    have hcq := factorization_ppart hR q
    change c.factorization q = _ at hcq
    rw [hcq, Nat.factorization_prod_apply (fun r hr => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hR hr)).ne_zero)]
    rw [Finset.sum_congr rfl (fun r hr => by
      rw [(Nat.prime_of_mem_primeFactors (hR hr)).factorization_pow, Finsupp.single_apply])]
    rw [Finset.sum_ite_eq']
    split_ifs with hq
    · exact min_eq_right (hvals q hq)
    · exact Nat.zero_min _
  change Nat.gcd c _ = _
  rw [← gcd_core_shifts_eq_ordCompl (n := n) (S := T)]
  change Nat.gcd c D = _
  rw [hproj, Finset.prod_comm (s := T) (t := R)]
  apply Finset.prod_congr rfl
  intro q _
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)

-- Every donor counted in H1 contributes at least one odd prime, hence at least three.
-- Thus this counting problem is necessary as well as sufficient alongside the local bound.
theorem branching_lower_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (T : Finset ℕ)
    (hT : T ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    3 ^ (T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)).card ≤
      Nat.gcd (∏ q ∈ R, q ^ n.factorization q) (∏ p ∈ T, ordCompl[2] (p + 1)) := by
  classical
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
  let f := fun (p : ℕ) => ∏ q ∈ R, q ^ (p + 1).factorization q
  change 3 ^ A.card ≤ _
  rw [transfer_product hn T hT]
  change 3 ^ A.card ≤ ∏ p ∈ T, f p
  have hpos (p : ℕ) : 0 < f p :=
    Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors
      (Finset.mem_filter.mp hq).1).pos _
  calc
    _ = ∏ _p ∈ A, 3 := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ A, f p := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      obtain ⟨_, q, hq, hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqf, hq2, _⟩ := Finset.mem_filter.mp hq
      have hprime := Nat.prime_of_mem_primeFactors hqf
      have hv := (hprime.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp hd
      have hg : q ∣ f p := (dvd_pow_self q (Nat.ne_of_gt hv)).trans
        (Finset.dvd_prod_of_mem (fun r => r ^ (p+1).factorization r) hq)
      have htwo := hprime.two_le
      have hbound := Nat.le_of_dvd (hpos p) hg
      omega
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      (fun _ _ => Nat.zero_le _) (fun p _ _ => hpos p)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨L,hL⟩ ⟨K,hK⟩
  refine ⟨(max 1 K)^L, ?_⟩
  intro n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
  let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
  let f := fun (p : ℕ) => ∏ q ∈ R, q ^ (p + 1).factorization q
  change 4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    Nat.gcd (∏ q ∈ R, q ^ n.factorization q) (∏ p ∈ T, ordCompl[2] (p + 1)) ≤ _
  intro hs hr ha
  rw [transfer_product hn T (Finset.filter_subset _ _)]
  change ∏ p ∈ T, f p ≤ _
  have haT : A ⊆ T := Finset.filter_subset _ _
  have hprod : ∏ p ∈ A, f p = ∏ p ∈ T, f p := by
    apply Finset.prod_subset haT
    intro p hp hnot
    apply Finset.prod_eq_one
    intro q hq
    have hd : ¬ q ∣ p + 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hp,q,hq,h⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]
  rw [← hprod]
  calc
    _ ≤ ∏ _p ∈ A, max 1 K := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      obtain ⟨ht,hq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpS, hrS⟩ := Finset.mem_filter.mp ht
      exact (hK n hn hs hr ha p hpS hrS hq).trans (le_max_right _ _)
    _ = (max 1 K)^A.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (hL n hn hs hr ha)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1
