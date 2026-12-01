import OMAReductions.R_Erdos1052_erdos_1052_R25
import Mathlib

/-!
Proof of step `Erdos1052.erdos_1052.R25.H1`:
universal odd-prime r-adic donor flow conservation, in-degree bound,
forbidden `-1 (mod r)` exclusion criterion, and global odd-valuation sum identity.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R25.H1 := by
  intro n hn hprod
  have hn0 : n ≠ 0 := hn.ne'
  have hfull : ∀ r : ℕ, r.Prime → r ≠ 2 →
      n.factorization r =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
    intro r hr hr2
    have hr_ge2 : 2 ≤ r := hr.two_le
    have hnot2 : ¬ r ∣ 2 := by
      intro hd
      have hle := Nat.le_of_dvd (by decide) hd
      omega
    have h2_fac0 : (2 : ℕ).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hnot2
    have hcongr := congrArg (fun m : ℕ => m.factorization r) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn0, Finsupp.add_apply, h2_fac0, zero_add] at hcongr
    exact hcongr.symm
  refine ⟨?_, ?_⟩
  · intro r hr hr2
    have hr_ge2 : 2 ≤ r := hr.two_le
    refine ⟨?_, ?_, ?_⟩
    · by_cases hrm : r ∈ n.primeFactors
      · have hsplit :=
          (Finset.add_sum_erase n.primeFactors
            (fun p => (1 + p ^ n.factorization p).factorization r) hrm).symm
        have hr_exp_pos : 0 < n.factorization r :=
          hr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hrm)
        have hr_pow : r ∣ r ^ n.factorization r := dvd_pow_self r hr_exp_pos.ne'
        have hnot_self : ¬ r ∣ 1 + r ^ n.factorization r := by
          intro hd
          have h1 : r ∣ 1 := (Nat.dvd_add_iff_left hr_pow).mpr hd
          have hle := Nat.le_of_dvd (by decide) h1
          omega
        have hself0 : (1 + r ^ n.factorization r).factorization r = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hnot_self
        rw [hfull r hr hr2, hsplit, hself0, zero_add]
      · have her : n.primeFactors.erase r = n.primeFactors := by
          ext x
          simp only [Finset.mem_erase, ne_eq]
          exact ⟨fun h => h.2, fun hx => ⟨fun hxr => hrm (hxr ▸ hx), hx⟩⟩
        rw [her, hfull r hr hr2]
    · calc
        (n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p)).card
          = ∑ _p ∈ n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p), 1 :=
            Finset.card_eq_sum_ones _
        _ ≤ ∑ p ∈ n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p),
              (1 + p ^ n.factorization p).factorization r :=
            Finset.sum_le_sum fun p hp =>
              (hr.dvd_iff_one_le_factorization (by positivity)).mp (Finset.mem_filter.mp hp).2
        _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = n.factorization r := (hfull r hr hr2).symm
    · have hdvd_iff_mod : ∀ x : ℕ, r ∣ 1 + x ↔ x % r = r - 1 := by
        intro x
        have hmod_lt : x % r < r := Nat.mod_lt x (by omega)
        have hdiv : r * (x / r) + x % r = x := Nat.div_add_mod x r
        constructor
        · intro hd
          have hrew : 1 + x = (1 + x % r) + r * (x / r) := by omega
          rw [hrew] at hd
          have hd_rem : r ∣ 1 + x % r :=
            (Nat.dvd_add_iff_left (dvd_mul_right r (x / r))).mpr hd
          have hle : r ≤ 1 + x % r := Nat.le_of_dvd (by omega) hd_rem
          omega
        · intro hrem
          refine ⟨x / r + 1, ?_⟩
          have hlin : r * (x / r + 1) = r * (x / r) + r := by ring
          omega
      constructor
      · intro hnot_rn p hp
        have hn_fac0 : n.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_rn
        have hp_le : (1 + p ^ n.factorization p).factorization r ≤ n.factorization r := by
          rw [hfull r hr hr2]
          exact Finset.single_le_sum
            (f := fun q => (1 + q ^ n.factorization q).factorization r)
            (fun _ _ => Nat.zero_le _) hp
        have hp_fac0 : (1 + p ^ n.factorization p).factorization r = 0 := by omega
        intro hrem
        have hd : r ∣ 1 + p ^ n.factorization p := (hdvd_iff_mod _).mpr hrem
        have h1le := (hr.dvd_iff_one_le_factorization (by positivity)).mp hd
        omega
      · intro hall hrn
        have hn_ge1 : 1 ≤ n.factorization r := (hr.dvd_iff_one_le_factorization hn0).mp hrn
        have hsum0 : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hd
          exact hall p hp ((hdvd_iff_mod _).mp hd)
        have hfull_eq := hfull r hr hr2
        omega
  · calc
      ∑ r ∈ n.primeFactors.erase 2, n.factorization r
        = ∑ r ∈ n.primeFactors.erase 2,
            ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
          refine Finset.sum_congr rfl fun r hr_mem => ?_
          obtain ⟨hr2, hr_pf⟩ := Finset.mem_erase.mp hr_mem
          exact hfull r (Nat.prime_of_mem_primeFactors hr_pf) hr2
      _ = ∑ p ∈ n.primeFactors,
            ∑ r ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization r :=
          Finset.sum_comm
