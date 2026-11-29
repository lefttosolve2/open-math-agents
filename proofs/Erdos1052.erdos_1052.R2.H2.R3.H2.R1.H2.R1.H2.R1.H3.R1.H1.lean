import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1_H3_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R1.H3.R1
-- Credit: @heftystepon123-bit

namespace Erdos1052BranchingMultiplicity

open ArithmeticFunction

private lemma cardFactors_prod {α : Type*} (S : Finset α) (f : α → ℕ) (h : ∀ x ∈ S, f x ≠ 0) :
    cardFactors (∏ x ∈ S, f x) = ∑ x ∈ S, cardFactors (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha : f a ≠ 0 := h a (Finset.mem_insert_self a s)
    have hs : ∀ x ∈ s, f x ≠ 0 := fun x hx => h x (Finset.mem_insert_of_mem hx)
    have hprod0 : ∏ x ∈ s, f x ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
    rw [Finset.prod_insert has, Finset.sum_insert has, cardFactors_mul ha hprod0, ih hs]

private lemma cardFactors_le_of_dvd {x y : ℕ} (hd : x ∣ y) (hy : y ≠ 0) :
    cardFactors x ≤ cardFactors y := by
  obtain ⟨k, rfl⟩ := hd
  have hx : x ≠ 0 := fun h0 => hy (by simp [h0])
  have hk : k ≠ 0 := fun h0 => hy (by simp [h0])
  rw [cardFactors_mul hx hk]
  omega

end Erdos1052BranchingMultiplicity

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  intro c a S hc ha
  dsimp only
  intro hSprime hbal
  set b := 2 ^ a * c
  set u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  let d : ℕ → ℕ := fun s => ordCompl[2] (1 + s)
  have hc0 : c ≠ 0 := by
    obtain ⟨k, hk⟩ := hc
    omega
  have hc_ndvd2 : ¬ 2 ∣ c := by
    obtain ⟨k, hk⟩ := hc
    omega
  have hb0 : b ≠ 0 := mul_ne_zero (pow_ne_zero a (by decide)) hc0
  have h2mem : 2 ∈ b.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hb0⟩
    exact (dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ _)
  have hbfac2 : b.factorization 2 = a := by
    dsimp only [b]
    rw [Nat.factorization_mul (pow_ne_zero a (by decide)) hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hc_ndvd2, add_zero]
  have h2a1_dvd_u : 2 ^ a + 1 ∣ u := by
    have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ b.factorization p) h2mem
    simpa only [hbfac2, add_comm] using hd
  have hd_dvd : (∏ s ∈ S, d s) ∣ ∏ s ∈ S, (1 + s) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun s _ => Nat.ordCompl_dvd (1 + s) 2
  have hprod_dvd : (2 ^ a + 1) * (∏ s ∈ S, d s) ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have h1 := mul_dvd_mul h2a1_dvd_u hd_dvd
    rw [hbal] at h1
    have h2 : 2 * b * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      dsimp only [b]
      rw [pow_succ']
      ring
    exact h2 ▸ h1
  have hcop : Nat.Coprime ((2 ^ a + 1) * ∏ s ∈ S, d s) (2 ^ (a + 1)) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.mul_left
    · have h2d : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
        have : 2 ∣ 1 := (Nat.dvd_add_right h2d).mp hd
        omega).symm
    · apply Nat.Coprime.prod_left
      intro s _
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_two (by omega))).symm
  have hdiv_odd : (2 ^ a + 1) * (∏ s ∈ S, d s) ∣ c * ∏ p ∈ S, p :=
    hcop.dvd_of_dvd_mul_left hprod_dvd
  have hprodS0 : ∏ p ∈ S, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hSprime p hp).ne_zero
  have hrhs0 : c * ∏ p ∈ S, p ≠ 0 := mul_ne_zero hc0 hprodS0
  have hd_ne0 : ∀ s ∈ S, d s ≠ 0 := fun s _ =>
    Nat.ordCompl_pos 2 (by omega : 1 + s ≠ 0) |>.ne'
  have hcf_le := Erdos1052BranchingMultiplicity.cardFactors_le_of_dvd hdiv_odd hrhs0
  rw [ArithmeticFunction.cardFactors_mul (show 2 ^ a + 1 ≠ 0 from Nat.succ_ne_zero _) (Finset.prod_ne_zero_iff.mpr hd_ne0),
    ArithmeticFunction.cardFactors_mul hc0 hprodS0,
    Erdos1052BranchingMultiplicity.cardFactors_prod S d hd_ne0,
    Erdos1052BranchingMultiplicity.cardFactors_prod S (fun p => p) (fun p hp => (hSprime p hp).ne_zero)] at hcf_le
  have hsumS : ∑ p ∈ S, ArithmeticFunction.cardFactors p = S.card := by
    have : ∑ p ∈ S, ArithmeticFunction.cardFactors p = ∑ _p ∈ S, 1 :=
      Finset.sum_congr rfl fun p hp => ArithmeticFunction.cardFactors_apply_prime (hSprime p hp)
    simpa using this
  rw [hsumS] at hcf_le
  -- Now bound Q.card using multi-prime shifts
  let Q := S.filter (fun q => ∃ s ∈ S, ∃ w ∈ S, w ≠ q ∧ q * w ∣ d s)
  let m : ℕ → Finset ℕ := fun s => S.filter (fun q => q ∣ d s)
  let S1 := S.filter (fun s => d s = 1)
  let Smulti := S.filter (fun s => 2 ≤ (m s).card)
  let Srest := S.filter (fun s => d s ≠ 1 ∧ ¬ 2 ≤ (m s).card)
  have hQsub : Q ⊆ Smulti.biUnion m := by
    intro q hq
    obtain ⟨hqS, s, hsS, w, hwS, hwq, hqwd⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, ?_⟩,
      Finset.mem_filter.mpr ⟨hqS, (dvd_mul_right q w).trans hqwd⟩⟩
    have hpair : ({q, w} : Finset ℕ) ⊆ m s := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxq | hxw
      · rw [hxq]
        exact Finset.mem_filter.mpr ⟨hqS, (dvd_mul_right q w).trans hqwd⟩
      · rw [Finset.mem_singleton.mp hxw]
        exact Finset.mem_filter.mpr ⟨hwS, (dvd_mul_left w q).trans hqwd⟩
    have h2 : ({q, w} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hwq)
    exact h2 ▸ Finset.card_le_card hpair
  have hQcard : Q.card ≤ ∑ s ∈ Smulti, (m s).card :=
    (Finset.card_le_card hQsub).trans Finset.card_biUnion_le
  have hm_le_cf : ∀ s ∈ S, (m s).card ≤ ArithmeticFunction.cardFactors (d s) := by
    intro s hs
    have hpm_dvd : (∏ q ∈ m s, q) ∣ d s := by
      have aux : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ q ∣ d s) → (∏ q ∈ T, q) ∣ d s := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert p t hpt ih =>
          intro hT
          rw [Finset.prod_insert hpt]
          have hp := hT p (Finset.mem_insert_self p t)
          have ht := ih fun q hq => hT q (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hp.1 (hT q (Finset.mem_insert_of_mem hq)).1).mpr
                (fun h => hpt (h ▸ hq))
          exact hcop.mul_dvd_of_dvd_of_dvd hp.2 ht
      exact aux (m s) fun q hq =>
        ⟨hSprime q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
    have hcf_m := Erdos1052BranchingMultiplicity.cardFactors_le_of_dvd hpm_dvd (hd_ne0 s hs)
    rw [Erdos1052BranchingMultiplicity.cardFactors_prod (m s) (fun q => q)
      (fun q hq => (hSprime q (Finset.mem_filter.mp hq).1).ne_zero)] at hcf_m
    have hsm : ∑ q ∈ m s, ArithmeticFunction.cardFactors q = (m s).card := by
      have : ∑ q ∈ m s, ArithmeticFunction.cardFactors q = ∑ _q ∈ m s, 1 :=
        Finset.sum_congr rfl fun q hq =>
          ArithmeticFunction.cardFactors_apply_prime (hSprime q (Finset.mem_filter.mp hq).1)
      simpa using this
    rwa [hsm] at hcf_m
  -- Disjointness of S1, Smulti, Srest and partition of S
  have hSmulti_ne1 : ∀ s ∈ Smulti, d s ≠ 1 := by
    intro s hs h1
    have h2 := (Finset.mem_filter.mp hs).2
    have hcf := hm_le_cf s (Finset.mem_filter.mp hs).1
    rw [h1, ArithmeticFunction.cardFactors_one] at hcf
    omega
  have hS_part : ∀ s ∈ S, (if d s = 1 then 0 else if 2 ≤ (m s).card then (m s).card + 2 else 2) ≤
      2 * ArithmeticFunction.cardFactors (d s) := by
    intro s hs
    split_ifs with h1 h2
    · omega
    · have hcf := hm_le_cf s hs
      omega
    · have hgt1 : 1 < d s := by have := hd_ne0 s hs; omega
      have hpos : 1 ≤ ArithmeticFunction.cardFactors (d s) := by
        have hp := Nat.minFac_prime (by omega : d s ≠ 1)
        have hle := Erdos1052BranchingMultiplicity.cardFactors_le_of_dvd (Nat.minFac_dvd (d s)) (hd_ne0 s hs)
        rw [ArithmeticFunction.cardFactors_apply_prime hp] at hle
        exact hle
      omega
  have hsum_bound : Q.card + 2 * S.card ≤ 2 * S1.card + 2 * ∑ s ∈ S, ArithmeticFunction.cardFactors (d s) := by
    have h1 := Finset.sum_le_sum hS_part
    rw [← Finset.mul_sum] at h1
    have hsplit_lhs : ∑ s ∈ S, (if d s = 1 then 0 else if 2 ≤ (m s).card then (m s).card + 2 else 2) =
        (∑ s ∈ Smulti, (m s).card) + 2 * (S.card - S1.card) := by
      have hterm : ∀ s ∈ S,
          (if d s = 1 then 0 else if 2 ≤ (m s).card then (m s).card + 2 else 2) =
          (if 2 ≤ (m s).card then (m s).card else 0) + (if d s = 1 then 0 else 2) := by
        intro s hs
        by_cases hd1 : d s = 1
        · have hnot2 : ¬ 2 ≤ (m s).card := fun h2 =>
            hSmulti_ne1 s (Finset.mem_filter.mpr ⟨hs, h2⟩) hd1
          simp [hd1, hnot2]
        · by_cases h2 : 2 ≤ (m s).card <;> simp [hd1, h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_filter]
      · have hpart2 := Finset.sum_filter_add_sum_filter_not S (fun s => d s = 1) (fun _ => 2)
        have hsum2 : ∑ s ∈ S, (if d s = 1 then 0 else 2) =
            ∑ s ∈ S.filter (fun s => ¬ d s = 1), 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hd1 : d s = 1 <;> simp [hd1]
        rw [hsum2]
        have hcard_le : S1.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
        simp only [Finset.sum_const, smul_eq_mul, mul_comm] at hpart2 ⊢
        change 2 * (S.filter (fun s => ¬ d s = 1)).card = 2 * (S.card - S1.card)
        have hS1c : 2 * S1.card + 2 * (S.filter (fun s => ¬ d s = 1)).card = 2 * S.card := by
          simpa only [S1, mul_comm] using hpart2
        omega
    have hS1_le : S1.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [hsplit_lhs] at h1
    omega
  change Q.card + 2 * ArithmeticFunction.cardFactors (2 ^ a + 1) ≤
    2 * (ArithmeticFunction.cardFactors c + S1.card)
  omega
