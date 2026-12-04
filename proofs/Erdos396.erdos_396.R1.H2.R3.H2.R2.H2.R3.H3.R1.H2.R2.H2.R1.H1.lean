import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1

/-! The factorial-square progression supplies the carry bound for primes `p ≤ 2 * k`. -/

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H3.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H3.R1.H2.R2.H2.R1
-- Credit: @asieke
-- H1 := ∀ p k n : ℕ, p.Prime → p ≤ 2 * k → k < n → (2 * k).factorial ^ 2 ∣ n + 1 →     ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤       ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1.H1 := by
  intro p k n hp hpk hkn hdiv
  let : Fact p.Prime := ⟨hp⟩
  have hk : k + 1 ≤ 2 * k := by
    have := hp.two_le
    omega
  let e := padicValNat p (2 * k).factorial
  have hfact : (2 * k).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hepos : 0 < e :=
    one_le_padicValNat_of_dvd hfact (Nat.dvd_factorial hp.pos hpk)
  have hdvd : p ^ (e + 1) ∣ n + 1 := by
    refine dvd_trans ?_ hdiv
    apply (padicValNat_dvd_iff_le (pow_ne_zero _ hfact)).2
    rw [padicValNat.pow]
    change e + 1 ≤ 2 * e
    omega
  have hval (i : ℕ) (hi : i ≤ k) : padicValNat p (n - i) = padicValNat p (i + 1) := by
    have hnzero : n - i ≠ 0 := by omega
    have hv : padicValNat p (i + 1) ≤ e :=
      (padicValNat_dvd_iff_le hfact).1
        (dvd_trans pow_padicValNat_dvd (Nat.dvd_factorial (Nat.succ_pos _) (by omega)))
    have htotal : p ^ (e + 1) ∣ (n - i) + (i + 1) := by
      rwa [← Nat.add_assoc, Nat.sub_add_cancel (by omega : i ≤ n)]
    apply le_antisymm
    · by_contra! hlt
      have hpower : p ^ (padicValNat p (i + 1) + 1) ∣ n - i :=
        (padicValNat_dvd_iff_le hnzero).2 hlt
      exact pow_succ_padicValNat_not_dvd (Nat.succ_ne_zero i)
        ((Nat.dvd_add_right hpower).1
          ((pow_dvd_pow p (Nat.succ_le_succ hv)).trans htotal))
    · apply (padicValNat_dvd_iff_le hnzero).1
      exact (Nat.dvd_add_left pow_padicValNat_dvd).1
        ((pow_dvd_pow p (hv.trans (Nat.le_succ e))).trans htotal)
  have hsum : ∑ i ∈ range (k + 1), padicValNat p (i + 1) = padicValNat p (k + 1).factorial := by
    simp only [← Nat.factorization_def _ hp]
    rw [Nat.factorial_eq_prod_range_add_one,
      Nat.factorization_prod_apply (fun i _ => Nat.succ_ne_zero i)]
  have he : e ≤ 2 * k := padicValNat_factorial_le p (2 * k)
  calc
    ∑ i ∈ range (k + 1), padicValNat p (n - i) =
        ∑ i ∈ range (k + 1), padicValNat p (i + 1) :=
      sum_congr rfl fun i hi => hval i (Nat.lt_succ_iff.mp (mem_range.mp hi))
    _ = padicValNat p (k + 1).factorial := hsum
    _ ≤ e := (padicValNat_dvd_iff_le hfact).1
      (dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial hk))
    _ = (Ico 1 (e + 1)).card := by simp
    _ ≤ _ := by
      apply card_le_card
      intro j hj
      obtain ⟨hjpos, hjlt⟩ := mem_Ico.mp hj
      have hjdiv : p ^ j ∣ n + 1 :=
        (pow_dvd_pow p (Nat.le_of_lt hjlt)).trans hdvd
      have hpow : j < p ^ j := Nat.lt_pow_self hp.one_lt
      have hmod := Nat.mod_eq_zero_of_dvd hjdiv
      rw [Nat.add_mod_eq_ite, Nat.mod_eq_of_lt (show 1 < p ^ j by omega)] at hmod
      have hrem : n % p ^ j + 1 = p ^ j := by
        split at hmod
        · rename_i hle
          exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hmod) hle
        · exact (Nat.succ_ne_zero _ hmod).elim
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hjpos, by omega⟩, by omega⟩
