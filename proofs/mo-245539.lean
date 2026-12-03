import OMAStatements.S_mo_245539

open scoped BigOperators
open OMA.S_mo_245539

theorem OMA.solution : type_of% @OMA.S_mo_245539.main := by
  intro P Q l f g weights hP hQ hdiv hprime _ _ hfg hg hw
  have hfactor (d : ℕ) (hd : d ∈ Q.divisors) (q : ℕ) (hq : q ∈ d.primeFactors) :
      0 < g (l q) - 1 ∧ g (l q) - 1 ≤ f q - 1 := by
    have hld : l d ∈ P.divisors := hdiv.mapsTo hd
    have hlq : l q ∈ (l d).primeFactors := (hprime d hd).mapsTo hq
    refine ⟨sub_pos.mpr (hg _ (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hld) hP.ne_zero hlq)), ?_⟩
    exact sub_le_sub_right (hfg q (Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_primeFactors hq).trans (Nat.dvd_of_mem_divisors hd), hQ.ne_zero⟩)) _
  constructor
  · apply Finset.sum_le_sum
    intro d hd
    by_cases hone : l d = 1
    · have hempty : d.primeFactors = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        have hlq : l q ∈ (l d).primeFactors := (hprime d hd).mapsTo hq
        simp [hone] at hlq
      simp [hempty]
    · have hsum : (∑ n ∈ (l d).divisors, (ArithmeticFunction.moebius n : ℝ)) = 0 := by
        have hz : (∑ n ∈ (l d).divisors, ArithmeticFunction.moebius n) = (0 : ℤ) := by
          rw [← ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius),
            ArithmeticFunction.moebius_mul_coe_zeta]
          simp [ArithmeticFunction.one_apply, hone]
        exact_mod_cast hz
      have hnonpos : divisorWeight weights (l d) ≤ 0 := hsum ▸ hw _ (hdiv.mapsTo hd)
      have hpos : 0 < ∏ q ∈ d.primeFactors, (g (l q) - 1) :=
        Finset.prod_pos fun q hq => (hfactor d hd q hq).1
      have hcmp : (∏ q ∈ d.primeFactors, (g (l q) - 1)) ≤
          ∏ q ∈ d.primeFactors, (f q - 1) :=
        Finset.prod_le_prod (fun q hq => (hfactor d hd q hq).1.le)
          (fun q hq => (hfactor d hd q hq).2)
      have h := div_le_div_of_nonneg_left (neg_nonneg.mpr hnonpos) hpos hcmp
      simpa only [neg_div, neg_le_neg_iff] using h
  · refine Finset.sum_bij (fun d _ => l d) (fun _ hd => hdiv.mapsTo hd)
      (fun _ ha _ hb hab => hdiv.injOn ha hb hab)
      (fun _ hb => by
        obtain ⟨a, ha, hab⟩ := hdiv.surjOn hb
        exact ⟨a, ha, hab⟩) ?_
    intro d hd
    congr 1
    have hp := hprime d hd
    exact Finset.prod_bij (fun q _ => l q) (fun _ hq => hp.mapsTo hq)
      (fun _ ha _ hb hab => hp.injOn ha hb hab)
      (fun _ hb => by
        obtain ⟨a, ha, hab⟩ := hp.surjOn hb
        exact ⟨a, ha, hab⟩) (fun _ _ => rfl)
