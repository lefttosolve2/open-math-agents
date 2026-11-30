import OMAReductions.R_Erdos396_erdos_396_R9_H2_R2
import Mathlib

open Finset

private lemma centralBinom_factorization_eq_carries (p m : ℕ) (hp : p.Prime) :
    (Nat.centralBinom m).factorization p =
      ((Finset.Icc 1 (Nat.log p (2 * m))).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [Nat.centralBinom, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (m + m)))]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, ← two_mul]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9_H2_R2.H3 := by
  intro k n p hp _ hkn h2kp hbig hmed
  by_cases hlt : 2 * n < p ^ 2
  · have hndvd : ¬ p ∣ Nat.descFactorial n (k + 1) := by
      intro hpdvd
      rw [Nat.descFactorial_eq_prod_range] at hpdvd
      obtain ⟨i, hi, hidvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpdvd
      exact hbig hlt i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hidvd
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
    exact Nat.zero_le _
  · have hsq : p ^ 2 ≤ 2 * n := by omega
    have hkp : k + 1 < p := by have := hp.two_le; omega
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (fun i hi => by
        have := Finset.mem_range.mp hi; omega)]
    by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
    · obtain ⟨i, hi, hidvd⟩ := hex
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hzero : ∀ j ∈ Finset.range (k + 1), j ≠ i → (n - j).factorization p = 0 := by
        intro j hj hji
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hjdvd
        rcases lt_or_gt_of_ne hji with hlt' | hgt'
        · have hdiff : (n - j) - (n - i) = i - j := by omega
          have hd : p ∣ i - j := by rw [← hdiff]; exact Nat.dvd_sub hjdvd hidvd
          have hle' := Nat.le_of_dvd (by omega : 0 < i - j) hd
          omega
        · have hdiff : (n - i) - (n - j) = j - i := by omega
          have hd : p ∣ j - i := by rw [← hdiff]; exact Nat.dvd_sub hidvd hjdvd
          have hle' := Nat.le_of_dvd (by omega : 0 < j - i) hd
          omega
      rw [Finset.sum_eq_single i hzero (fun h => (h hi).elim)]
      set v := (n - i).factorization p
      set u := (n - i) / p ^ v
      have hni_ne : n - i ≠ 0 := by omega
      have hv_pos : 1 ≤ v := hp.factorization_pos_of_dvd hni_ne hidvd
      have hpv_dvd : p ^ v ∣ n - i := Nat.ordProj_dvd (n - i) p
      have hn_eq : n = p ^ v * u + i := by
        have h1 : p ^ v * u = n - i := Nat.mul_div_cancel' hpv_dvd
        omega
      have h2i_lt_p : 2 * i < p := by omega
      have hp_le_pv : p ≤ p ^ v := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ v := Nat.pow_le_pow_right hp.pos hv_pos
      have h2i_lt_pv : 2 * i < p ^ v := lt_of_lt_of_le h2i_lt_p hp_le_pv
      have hi_lt_pv : i < p ^ v := by omega
      have hmod_shift : ∀ r : ℕ, n % p ^ (v + r) = p ^ v * (u % p ^ r) + i := by
        intro r
        have hdm := Nat.div_add_mod u (p ^ r)
        have hrem_u : u % p ^ r < p ^ r := Nat.mod_lt u (pow_pos hp.pos r)
        have hsum : n = p ^ (v + r) * (u / p ^ r) + (p ^ v * (u % p ^ r) + i) := by
          calc
            n = p ^ v * u + i := hn_eq
            _ = p ^ v * (p ^ r * (u / p ^ r) + u % p ^ r) + i := by rw [hdm]
            _ = p ^ (v + r) * (u / p ^ r) + (p ^ v * (u % p ^ r) + i) := by rw [pow_add]; ring
        have hbound : p ^ v * (u % p ^ r) + i < p ^ (v + r) := by
          have h1 : p ^ v * (u % p ^ r) + p ^ v = p ^ v * (u % p ^ r + 1) := by ring
          have h2 : p ^ v * (u % p ^ r + 1) ≤ p ^ v * p ^ r :=
            Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hrem_u)
          rw [pow_add]; omega
        rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hbound]
      have hcarry_iff : ∀ r : ℕ,
          p ^ (v + r) ≤ 2 * (n % p ^ (v + r)) ↔ p ^ r ≤ 2 * (u % p ^ r) := by
        intro r
        rw [hmod_shift r, pow_add]
        constructor
        · intro h
          by_contra hlt'
          push Not at hlt'
          have h1 : 2 * (u % p ^ r) + 1 ≤ p ^ r := Nat.succ_le_of_lt hlt'
          have h2 : p ^ v * (2 * (u % p ^ r) + 1) ≤ p ^ v * p ^ r := Nat.mul_le_mul_left _ h1
          have h3 : 2 * (p ^ v * (u % p ^ r) + i) = p ^ v * (2 * (u % p ^ r)) + 2 * i := by ring
          have h4 : p ^ v * (2 * (u % p ^ r) + 1) = p ^ v * (2 * (u % p ^ r)) + p ^ v := by ring
          omega
        · intro h
          have h1 : p ^ v * p ^ r ≤ p ^ v * (2 * (u % p ^ r)) := Nat.mul_le_mul_left _ h
          have h2 : 2 * (p ^ v * (u % p ^ r) + i) = p ^ v * (2 * (u % p ^ r)) + 2 * i := by ring
          omega
      have htrans : (Nat.centralBinom n).factorization p = (Nat.centralBinom u).factorization p := by
        rw [centralBinom_factorization_eq_carries p n hp, centralBinom_factorization_eq_carries p u hp]
        symm
        refine Finset.card_bij (fun r _ => v + r) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
          obtain ⟨⟨hr1, _⟩, hrc⟩ := hr
          have hnc : p ^ (v + r) ≤ 2 * (n % p ^ (v + r)) := (hcarry_iff r).mpr hrc
          have hle2n : p ^ (v + r) ≤ 2 * n := hnc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
          exact ⟨⟨Nat.succ_pos _, Nat.le_log_of_pow_le hp.one_lt hle2n⟩, hnc⟩
        · intro a _ b _ h; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj
          obtain ⟨⟨hj1, _⟩, hjc⟩ := hj
          have hgt : v < j := by
            by_contra hle
            push Not at hle
            have hpj_dvd : p ^ j ∣ p ^ v * u :=
              (Nat.pow_dvd_pow p hle).trans (dvd_mul_right (p ^ v) u)
            obtain ⟨q, hq⟩ := hpj_dvd
            have hp_le_pj : p ≤ p ^ j := by
              calc p = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
            have hmod_j : n % p ^ j = i := by
              have hsum : n = p ^ j * q + i := by rw [hn_eq, hq]
              rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hmod_j] at hjc
            omega
          refine ⟨j - v, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have hj_eq : v + (j - v) = j := by omega
          rw [← hj_eq] at hjc
          have hrc : p ^ (j - v) ≤ 2 * (u % p ^ (j - v)) := (hcarry_iff (j - v)).mp hjc
          have hle2u : p ^ (j - v) ≤ 2 * u := hrc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le u _))
          exact ⟨⟨Nat.succ_pos _, Nat.le_log_of_pow_le hp.one_lt hle2u⟩, hrc⟩
      rw [htrans]
      exact hmed hsq i hik hidvd
    · push Not at hex
      have hsum0 : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p = 0 :=
        Finset.sum_eq_zero fun i hi => Nat.factorization_eq_zero_of_not_dvd (hex i hi)
      omega
