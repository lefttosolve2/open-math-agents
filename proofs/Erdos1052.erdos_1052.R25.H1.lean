import OMAReductions.R_Erdos1052_erdos_1052_R25

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R25.H1 := by
  intro n hpos hprod
  have hn0 : n ≠ 0 := hpos.ne'
  have hfac_all : ∀ r : ℕ, r.Prime → r ≠ 2 →
      n.factorization r = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
    intro r hr hr2
    have h2r : (2 : ℕ).factorization r = 0 := by
      rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg hr2.symm]
    have h1' := congrArg (fun x => x.factorization r) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply, h2r, zero_add] at h1'
    exact h1'.symm
  have hself_zero : ∀ r : ℕ, r.Prime → r ∈ n.primeFactors →
      (1 + r ^ n.factorization r).factorization r = 0 := by
    intro r hr hrmem
    have hfp : 0 < n.factorization r :=
      hr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hrmem)
    have hrdvd : r ∣ r ^ n.factorization r := dvd_pow_self r (by omega)
    have hndvd : ¬ r ∣ 1 + r ^ n.factorization r := by
      intro hd
      have h1 : r ∣ 1 := (Nat.dvd_add_iff_left hrdvd).mpr hd
      exact hr.not_dvd_one h1
    exact Nat.factorization_eq_zero_of_not_dvd hndvd
  constructor
  · intro r hr hr2
    have hsum_all := hfac_all r hr hr2
    have hsum_erase :
        n.factorization r = ∑ p ∈ n.primeFactors.erase r, (1 + p ^ n.factorization p).factorization r := by
      rw [hsum_all]
      by_cases hrmem : r ∈ n.primeFactors
      · rw [← Finset.add_sum_erase _ _ hrmem, hself_zero r hr hrmem, zero_add]
      · rw [Finset.erase_eq_of_notMem hrmem]
    refine ⟨hsum_erase, ?_, ?_⟩
    · calc
        (n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p)).card
            = ∑ _p ∈ n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p), 1 := by simp
        _ ≤ ∑ p ∈ n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p),
              (1 + p ^ n.factorization p).factorization r := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hdvd : r ∣ 1 + p ^ n.factorization p := (Finset.mem_filter.mp hp).2
            exact (hr.dvd_iff_one_le_factorization (by positivity)).mp hdvd
        _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = n.factorization r := hsum_all.symm
    · constructor
      · intro hndvd p hp hmod
        have hr_dvd_sum : r ∣ 1 + p ^ n.factorization p := by
          have hrpos : 0 < r := hr.pos
          have hdiv := Nat.div_add_mod (p ^ n.factorization p) r
          refine ⟨p ^ n.factorization p / r + 1, ?_⟩
          rw [mul_add_one]
          omega
        have hpos_v : 1 ≤ (1 + p ^ n.factorization p).factorization r :=
          (hr.dvd_iff_one_le_factorization (by positivity)).mp hr_dvd_sum
        have hle : (1 + p ^ n.factorization p).factorization r ≤ n.factorization r := by
          rw [hsum_all]
          exact Finset.single_le_sum (f := fun q => (1 + q ^ n.factorization q).factorization r)
            (fun _ _ => Nat.zero_le _) hp
        have hzero : n.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
        omega
      · intro hall hdvd
        have hpos_n : 1 ≤ n.factorization r := (hr.dvd_iff_one_le_factorization hn0).mp hdvd
        rw [hsum_all] at hpos_n
        have hne_zero : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r ≠ 0 := by omega
        obtain ⟨p, hp, hvp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_zero
        have hrdvd : r ∣ 1 + p ^ n.factorization p :=
          (hr.dvd_iff_one_le_factorization (by positivity)).mpr (by omega)
        obtain ⟨q, hq⟩ := hrdvd
        have hrpos : 1 ≤ r := hr.one_le
        have hmod : (p ^ n.factorization p) % r = r - 1 := by
          have hq1 : 1 ≤ q := by
            by_contra hq0
            have : q = 0 := by omega
            subst this; omega
          have hrew : p ^ n.factorization p = r * (q - 1) + (r - 1) := by
            have : r * q = r * (q - 1) + r := by
              rw [← mul_add_one, Nat.sub_add_cancel hq1]
            omega
          rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        exact hall p hp hmod
  · calc
      ∑ r ∈ n.primeFactors.erase 2, n.factorization r
          = ∑ r ∈ n.primeFactors.erase 2,
              ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hne2 : r ≠ 2 := (Finset.mem_erase.mp hr).1
            have hpr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
            exact hfac_all r hpr hne2
      _ = ∑ p ∈ n.primeFactors, ∑ r ∈ n.primeFactors.erase 2,
            (1 + p ^ n.factorization p).factorization r := Finset.sum_comm
