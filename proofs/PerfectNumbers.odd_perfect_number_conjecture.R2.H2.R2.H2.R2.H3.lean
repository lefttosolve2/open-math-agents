import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H2_R2

/-! Local factor-chain restrictions for odd perfect numbers avoiding five. -/

namespace MissingFive

open Finset ArithmeticFunction
open scoped BigOperators
open OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2

private def gs (p k : ℕ) : ℕ := ∑ i ∈ range k, p ^ i

private lemma all_geoms (n : ℕ) (hn : Nat.Perfect n) :
    (∏ p ∈ n.primeFactors, gs p (n.factorization p + 1)) = 2 * n :=
  perfect_sigma_product n hn

private lemma geom_dvd_total {n p : ℕ} (hn : Nat.Perfect n) (hmem : p ∈ n.primeFactors) :
    gs p (n.factorization p + 1) ∣ 2 * n := by
  rw [← all_geoms n hn]
  exact dvd_prod_of_mem (fun p => gs p (n.factorization p + 1)) hmem

private lemma force_divisor {n p d : ℕ} (hn : Nat.Perfect n) (hmem : p ∈ n.primeFactors)
    (odd : Odd d) (hd : d ∣ gs p (n.factorization p + 1)) : d ∣ n :=
  odd.coprime_two_right.dvd_of_dvd_mul_left (hd.trans (geom_dvd_total hn hmem))

private lemma force_power {n r e : ℕ} {s : Finset ℕ} (hn : Nat.Perfect n)
    (hp : r.Prime) (ho : Odd r) (hs : s ⊆ n.primeFactors)
    (hpow : r ^ e ∣ ∏ p ∈ s, gs p (n.factorization p + 1)) :
    e ≤ n.factorization r := by
  apply (hp.pow_dvd_iff_le_factorization hn.2.ne').mp
  apply (ho.pow.coprime_two_right).dvd_of_dvd_mul_left
  rw [← all_geoms n hn]
  exact hpow.trans (prod_dvd_prod_of_subset _ _ _ hs)

private lemma cannot_four {n p : ℕ} (hn : Nat.Perfect n) (odd : Odd n)
    (hmem : p ∈ n.primeFactors) (h4 : 4 ∣ gs p (n.factorization p + 1)) : False := by
  have h := h4.trans (geom_dvd_total hn hmem)
  obtain ⟨k, hk⟩ := h
  exact odd.not_two_dvd_nat ⟨k, by omega⟩

private lemma cannot_two_even {n p q : ℕ} (hn : Nat.Perfect n) (odd : Odd n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (ne : p ≠ q)
    (pe : 2 ∣ gs p (n.factorization p + 1)) (qe : 2 ∣ gs q (n.factorization q + 1)) : False := by
  have sub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp
    · exact hq
  have geom : 4 ∣ ∏ r ∈ ({p, q} : Finset ℕ), gs r (n.factorization r + 1) := by
    rw [prod_pair ne]
    exact Nat.mul_dvd_mul pe qe
  have h : 4 ∣ 2 * n := by
    rw [← all_geoms n hn]
    exact geom.trans (prod_dvd_prod_of_subset _ _ _ sub)
  obtain ⟨k, hk⟩ := h
  exact odd.not_two_dvd_nat ⟨k, by omega⟩

private lemma no_abundant_core {n : ℕ} {s : Finset ℕ} {exponent : ℕ → ℕ}
    (hn : Nat.Perfect n) (hmem : s ⊆ n.primeFactors)
    (lower : ∀ p ∈ s, exponent p ≤ n.factorization p)
    (hab : 2 * (∏ p ∈ s, p ^ exponent p) < ∏ p ∈ s, gs p (exponent p + 1)) : False := by
  let d := ∏ p ∈ s, p ^ exponent p
  have hd : d ∣ n := by
    calc
      d ∣ ∏ p ∈ s, p ^ n.factorization p :=
        prod_dvd_prod_of_dvd _ _ (fun p hp => pow_dvd_pow p (lower p hp))
      _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p := prod_dvd_prod_of_subset _ _ _ hmem
      _ = n := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hsigma : sigma 1 d = ∏ p ∈ s, gs p (exponent p + 1) := by
    unfold d
    rw [ArithmeticFunction.IsMultiplicative.map_prod _ isMultiplicative_sigma s
      (fun i hi j hj hnij => Nat.coprime_pow_primes _ _
        (Nat.prime_of_mem_primeFactors (hmem hi))
        (Nat.prime_of_mem_primeFactors (hmem hj)) hnij)]
    apply prod_congr rfl
    intro p hp
    exact sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors (hmem hp))
  have h := divisor_sum_le_two_mul hn hd
  rw [← ArithmeticFunction.sigma_one_apply, hsigma] at h
  exact not_lt_of_ge h hab

private lemma pr3 : Nat.Prime 3 := by norm_num
private lemma pr7 : Nat.Prime 7 := by norm_num
private lemma pr11 : Nat.Prime 11 := by norm_num
private lemma pr13 : Nat.Prime 13 := by norm_num
private lemma pr19 : Nat.Prime 19 := by norm_num
private lemma pr31 : Nat.Prime 31 := by norm_num
private lemma pr37 : Nat.Prime 37 := by norm_num
private lemma pr43 : Nat.Prime 43 := by norm_num
private lemma pr61 : Nat.Prime 61 := by norm_num
private lemma pr67 : Nat.Prime 67 := by norm_num
private lemma pr79 : Nat.Prime 79 := by norm_num
private lemma pr97 : Nat.Prime 97 := by norm_num
private lemma pr127 : Nat.Prime 127 := by norm_num
private lemma pr151 : Nat.Prime 151 := by norm_num
private lemma pr157 : Nat.Prime 157 := by norm_num
private lemma pr193 : Nat.Prime 193 := by norm_num
private lemma pr331 : Nat.Prime 331 := by norm_num
private lemma pr433 : Nat.Prime 433 := by norm_num
private lemma pr631 : Nat.Prime 631 := by norm_num
private lemma pr761 : Nat.Prime 761 := by norm_num
private lemma pr911 : Nat.Prime 911 := by norm_num
private lemma pr1093 : Nat.Prime 1093 := by norm_num
private lemma pr2801 : Nat.Prime 2801 := by norm_num
private lemma pr4591 : Nat.Prime 4591 := by norm_num
private lemma pr4933 : Nat.Prime 4933 := by norm_num
private lemma pr14083 : Nat.Prime 14083 := by norm_num
private lemma pr30941 : Nat.Prime 30941 := by norm_num
set_option maxRecDepth 400000 in
set_option maxHeartbeats 10000000 in
private lemma pr262209281 : Nat.Prime 262209281 := by norm_num

def panel : Finset ℕ := {3, 7, 11, 13, 19, 31, 37, 43, 61, 67, 79, 97, 127, 151, 157, 193, 331, 433, 631, 761, 911, 1093, 2801, 4591, 4933, 14083, 30941, 262209281}

set_option maxHeartbeats 4000000 in
/-- A finite local exponent obstruction for the branch missing five. -/
theorem bounded_panel_impossible {n : ℕ} (hn : Nat.Perfect n) (odd : Odd n)
    (three : 3 ∣ n) (missing : ¬ 5 ∣ n)
    (limited : ∀ p ∈ panel, n.factorization p ≤ 5) : False := by
  have m3 := pr3.mem_primeFactors three hn.2.ne'
  have pos3 := (pr3.dvd_iff_one_le_factorization hn.2.ne').mp
    (Nat.dvd_of_mem_primeFactors m3)
  have cap3 := limited 3 (by decide)
  have ne3_1 : n.factorization 3 ≠ 1 := by
    intro bad
    exact cannot_four hn odd m3 (by rw [bad]; decide +kernel)
  have ne3_3 : n.factorization 3 ≠ 3 := by
    intro bad
    exact cannot_four hn odd m3 (by rw [bad]; decide +kernel)
  have ne3_5 : n.factorization 3 ≠ 5 := by
    intro bad
    exact cannot_four hn odd m3 (by rw [bad]; decide +kernel)
  have allowed3 : n.factorization 3 = 2 ∨ n.factorization 3 = 4 := by omega
  rcases allowed3 with e3 | e3
  · have m13 : 13 ∈ n.primeFactors := pr13.mem_primeFactors
      (force_divisor hn m3 (by decide : Odd 13)
        (by rw [e3]; decide +kernel)) hn.2.ne'
    have pos13 := (pr13.dvd_iff_one_le_factorization hn.2.ne').mp
      (Nat.dvd_of_mem_primeFactors m13)
    have cap13 := limited 13 (by decide)
    have ne13_3 : n.factorization 13 ≠ 3 := by
      intro bad
      exact cannot_four hn odd m13 (by rw [bad]; decide +kernel)
    have allowed13 : n.factorization 13 = 1 ∨ n.factorization 13 = 2 ∨ n.factorization 13 = 4 ∨ n.factorization 13 = 5 := by omega
    rcases allowed13 with e13 | e13 | e13 | e13
    · have m7 : 7 ∈ n.primeFactors := pr7.mem_primeFactors
        (force_divisor hn m13 (by decide : Odd 7)
          (by rw [e13]; decide +kernel)) hn.2.ne'
      have pos7 := (pr7.dvd_iff_one_le_factorization hn.2.ne').mp
        (Nat.dvd_of_mem_primeFactors m7)
      have cap7 := limited 7 (by decide)
      have ne7_1 : n.factorization 7 ≠ 1 := by
        intro bad
        exact cannot_four hn odd m7 (by rw [bad]; decide +kernel)
      have ne7_3 : n.factorization 7 ≠ 3 := by
        intro bad
        exact cannot_four hn odd m7 (by rw [bad]; decide +kernel)
      have ne7_5 : n.factorization 7 ≠ 5 := by
        intro bad
        exact cannot_four hn odd m7 (by rw [bad]; decide +kernel)
      have allowed7 : n.factorization 7 = 2 ∨ n.factorization 7 = 4 := by omega
      rcases allowed7 with e7 | e7
      · have m19 : 19 ∈ n.primeFactors := pr19.mem_primeFactors
          (force_divisor hn m7 (by decide : Odd 19)
            (by rw [e7]; decide +kernel)) hn.2.ne'
        have pos19 := (pr19.dvd_iff_one_le_factorization hn.2.ne').mp
          (Nat.dvd_of_mem_primeFactors m19)
        have cap19 := limited 19 (by decide)
        have ne19_1 : n.factorization 19 ≠ 1 := by
          intro bad
          exact cannot_four hn odd m19 (by rw [bad]; decide +kernel)
        have ne19_3 : n.factorization 19 ≠ 3 := by
          intro bad
          exact cannot_four hn odd m19 (by rw [bad]; decide +kernel)
        have ne19_5 : n.factorization 19 ≠ 5 := by
          intro bad
          exact cannot_four hn odd m19 (by rw [bad]; decide +kernel)
        have allowed19 : n.factorization 19 = 2 ∨ n.factorization 19 = 4 := by omega
        rcases allowed19 with e19 | e19
        · have m127 : 127 ∈ n.primeFactors := pr127.mem_primeFactors
            (force_divisor hn m19 (by decide : Odd 127)
              (by rw [e19]; decide +kernel)) hn.2.ne'
          have pos127 := (pr127.dvd_iff_one_le_factorization hn.2.ne').mp
            (Nat.dvd_of_mem_primeFactors m127)
          have cap127 := limited 127 (by decide)
          have ne127_1 : n.factorization 127 ≠ 1 := by
            intro bad
            exact cannot_four hn odd m127 (by rw [bad]; decide +kernel)
          have ne127_3 : n.factorization 127 ≠ 3 := by
            intro bad
            exact cannot_four hn odd m127 (by rw [bad]; decide +kernel)
          have ne127_5 : n.factorization 127 ≠ 5 := by
            intro bad
            exact cannot_four hn odd m127 (by rw [bad]; decide +kernel)
          have allowed127 : n.factorization 127 = 2 ∨ n.factorization 127 = 4 := by omega
          rcases allowed127 with e127 | e127
          · have impossible : 3 ≤ n.factorization 3 :=
              force_power (s := {7, 19, 127}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m7, m19, m127])
                (by
                  norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e7, e19, e127])
            omega
          · have m262209281 : 262209281 ∈ n.primeFactors := pr262209281.mem_primeFactors
              (force_divisor hn m127 (by decide : Odd 262209281)
                (by rw [e127]; decide +kernel)) hn.2.ne'
            have pos262209281 := (pr262209281.dvd_iff_one_le_factorization hn.2.ne').mp
              (Nat.dvd_of_mem_primeFactors m262209281)
            have cap262209281 := limited 262209281 (by decide)
            have ne262209281_1 : n.factorization 262209281 ≠ 1 := by
              intro bad
              exact cannot_two_even hn odd m262209281 m13 (by decide)
                (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
            have ne262209281_3 : n.factorization 262209281 ≠ 3 := by
              intro bad
              exact cannot_four hn odd m262209281 (by rw [bad]; decide +kernel)
            have ne262209281_5 : n.factorization 262209281 ≠ 5 := by
              intro bad
              exact cannot_two_even hn odd m262209281 m13 (by decide)
                (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
            have allowed262209281 : n.factorization 262209281 = 2 ∨ n.factorization 262209281 = 4 := by omega
            rcases allowed262209281 with e262209281 | e262209281
            · have impossible : 2 ≤ n.factorization 13 :=
                force_power (s := {3, 262209281}) hn pr13 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m3, m262209281])
                  (by
                    norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e3, e262209281])
              omega
            · exact missing (force_divisor hn m262209281 (by decide) (by rw [e262209281]; decide +kernel))
        · have m151 : 151 ∈ n.primeFactors := pr151.mem_primeFactors
            (force_divisor hn m19 (by decide : Odd 151)
              (by rw [e19]; decide +kernel)) hn.2.ne'
          have pos151 := (pr151.dvd_iff_one_le_factorization hn.2.ne').mp
            (Nat.dvd_of_mem_primeFactors m151)
          have cap151 := limited 151 (by decide)
          have ne151_1 : n.factorization 151 ≠ 1 := by
            intro bad
            exact cannot_four hn odd m151 (by rw [bad]; decide +kernel)
          have ne151_3 : n.factorization 151 ≠ 3 := by
            intro bad
            exact cannot_four hn odd m151 (by rw [bad]; decide +kernel)
          have ne151_5 : n.factorization 151 ≠ 5 := by
            intro bad
            exact cannot_four hn odd m151 (by rw [bad]; decide +kernel)
          have allowed151 : n.factorization 151 = 2 ∨ n.factorization 151 = 4 := by omega
          rcases allowed151 with e151 | e151
          · have m911 : 911 ∈ n.primeFactors := pr911.mem_primeFactors
              (force_divisor hn m19 (by decide : Odd 911)
                (by rw [e19]; decide +kernel)) hn.2.ne'
            have pos911 := (pr911.dvd_iff_one_le_factorization hn.2.ne').mp
              (Nat.dvd_of_mem_primeFactors m911)
            have cap911 := limited 911 (by decide)
            have ne911_1 : n.factorization 911 ≠ 1 := by
              intro bad
              exact cannot_four hn odd m911 (by rw [bad]; decide +kernel)
            have ne911_3 : n.factorization 911 ≠ 3 := by
              intro bad
              exact cannot_four hn odd m911 (by rw [bad]; decide +kernel)
            have ne911_5 : n.factorization 911 ≠ 5 := by
              intro bad
              exact cannot_four hn odd m911 (by rw [bad]; decide +kernel)
            have allowed911 : n.factorization 911 = 2 ∨ n.factorization 911 = 4 := by omega
            rcases allowed911 with e911 | e911
            · have m1093 : 1093 ∈ n.primeFactors := pr1093.mem_primeFactors
                (force_divisor hn m151 (by decide : Odd 1093)
                  (by rw [e151]; decide +kernel)) hn.2.ne'
              have pos1093 := (pr1093.dvd_iff_one_le_factorization hn.2.ne').mp
                (Nat.dvd_of_mem_primeFactors m1093)
              have cap1093 := limited 1093 (by decide)
              have ne1093_1 : n.factorization 1093 ≠ 1 := by
                intro bad
                exact cannot_two_even hn odd m1093 m13 (by decide)
                  (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
              have ne1093_3 : n.factorization 1093 ≠ 3 := by
                intro bad
                exact cannot_four hn odd m1093 (by rw [bad]; decide +kernel)
              have ne1093_5 : n.factorization 1093 ≠ 5 := by
                intro bad
                exact cannot_two_even hn odd m1093 m13 (by decide)
                  (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
              have allowed1093 : n.factorization 1093 = 2 ∨ n.factorization 1093 = 4 := by omega
              rcases allowed1093 with e1093 | e1093
              · have impossible : 3 ≤ n.factorization 3 :=
                  force_power (s := {7, 151, 1093}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m7, m151, m1093])
                    (by
                      norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e7, e151, e1093])
                omega
              · have lo3 : 2 ≤ n.factorization 3 := by omega
                have lo7 : 1 ≤ n.factorization 7 := by omega
                have m11 : 11 ∈ n.primeFactors := pr11.mem_primeFactors
                  (force_divisor hn m1093 (by decide : Odd 11)
                    (by rw [e1093]; decide +kernel)) hn.2.ne'
                have lo11 : 1 ≤ n.factorization 11 :=
                  force_power (s := {1093}) hn pr11 (by decide) (by simp [Finset.singleton_subset_iff, m1093])
                    (by
                      norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e1093])
                have lo13 : 1 ≤ n.factorization 13 := by omega
                have lo19 : 1 ≤ n.factorization 19 := by omega
                apply no_abundant_core (s := {3, 7, 11, 13, 19}) (exponent := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else 0) hn
                · intro p hp
                  simp only [mem_insert, mem_singleton] at hp
                  rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
                · intro p hp
                  simp only [mem_insert, mem_singleton] at hp
                  rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
                · decide +kernel
            · exact missing (force_divisor hn m911 (by decide) (by rw [e911]; decide +kernel))
          · exact missing (force_divisor hn m151 (by decide) (by rw [e151]; decide +kernel))
      · have m2801 : 2801 ∈ n.primeFactors := pr2801.mem_primeFactors
          (force_divisor hn m7 (by decide : Odd 2801)
            (by rw [e7]; decide +kernel)) hn.2.ne'
        have pos2801 := (pr2801.dvd_iff_one_le_factorization hn.2.ne').mp
          (Nat.dvd_of_mem_primeFactors m2801)
        have cap2801 := limited 2801 (by decide)
        have ne2801_1 : n.factorization 2801 ≠ 1 := by
          intro bad
          exact cannot_two_even hn odd m2801 m13 (by decide)
            (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
        have ne2801_3 : n.factorization 2801 ≠ 3 := by
          intro bad
          exact cannot_four hn odd m2801 (by rw [bad]; decide +kernel)
        have ne2801_5 : n.factorization 2801 ≠ 5 := by
          intro bad
          exact cannot_two_even hn odd m2801 m13 (by decide)
            (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
        have allowed2801 : n.factorization 2801 = 2 ∨ n.factorization 2801 = 4 := by omega
        rcases allowed2801 with e2801 | e2801
        · have m37 : 37 ∈ n.primeFactors := pr37.mem_primeFactors
            (force_divisor hn m2801 (by decide : Odd 37)
              (by rw [e2801]; decide +kernel)) hn.2.ne'
          have pos37 := (pr37.dvd_iff_one_le_factorization hn.2.ne').mp
            (Nat.dvd_of_mem_primeFactors m37)
          have cap37 := limited 37 (by decide)
          have ne37_1 : n.factorization 37 ≠ 1 := by
            intro bad
            exact cannot_two_even hn odd m37 m13 (by decide)
              (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
          have ne37_3 : n.factorization 37 ≠ 3 := by
            intro bad
            exact cannot_four hn odd m37 (by rw [bad]; decide +kernel)
          have ne37_5 : n.factorization 37 ≠ 5 := by
            intro bad
            exact cannot_two_even hn odd m37 m13 (by decide)
              (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
          have allowed37 : n.factorization 37 = 2 ∨ n.factorization 37 = 4 := by omega
          rcases allowed37 with e37 | e37
          · have m43 : 43 ∈ n.primeFactors := pr43.mem_primeFactors
              (force_divisor hn m2801 (by decide : Odd 43)
                (by rw [e2801]; decide +kernel)) hn.2.ne'
            have pos43 := (pr43.dvd_iff_one_le_factorization hn.2.ne').mp
              (Nat.dvd_of_mem_primeFactors m43)
            have cap43 := limited 43 (by decide)
            have ne43_1 : n.factorization 43 ≠ 1 := by
              intro bad
              exact cannot_four hn odd m43 (by rw [bad]; decide +kernel)
            have ne43_3 : n.factorization 43 ≠ 3 := by
              intro bad
              exact cannot_four hn odd m43 (by rw [bad]; decide +kernel)
            have ne43_5 : n.factorization 43 ≠ 5 := by
              intro bad
              exact cannot_four hn odd m43 (by rw [bad]; decide +kernel)
            have allowed43 : n.factorization 43 = 2 ∨ n.factorization 43 = 4 := by omega
            rcases allowed43 with e43 | e43
            · have m67 : 67 ∈ n.primeFactors := pr67.mem_primeFactors
                (force_divisor hn m37 (by decide : Odd 67)
                  (by rw [e37]; decide +kernel)) hn.2.ne'
              have pos67 := (pr67.dvd_iff_one_le_factorization hn.2.ne').mp
                (Nat.dvd_of_mem_primeFactors m67)
              have cap67 := limited 67 (by decide)
              have ne67_1 : n.factorization 67 ≠ 1 := by
                intro bad
                exact cannot_four hn odd m67 (by rw [bad]; decide +kernel)
              have ne67_3 : n.factorization 67 ≠ 3 := by
                intro bad
                exact cannot_four hn odd m67 (by rw [bad]; decide +kernel)
              have ne67_5 : n.factorization 67 ≠ 5 := by
                intro bad
                exact cannot_four hn odd m67 (by rw [bad]; decide +kernel)
              have allowed67 : n.factorization 67 = 2 ∨ n.factorization 67 = 4 := by omega
              rcases allowed67 with e67 | e67
              · have impossible : 3 ≤ n.factorization 3 :=
                  force_power (s := {37, 43, 67}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m37, m43, m67])
                    (by
                      norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e37, e43, e67])
                omega
              · have m631 : 631 ∈ n.primeFactors := pr631.mem_primeFactors
                  (force_divisor hn m43 (by decide : Odd 631)
                    (by rw [e43]; decide +kernel)) hn.2.ne'
                have pos631 := (pr631.dvd_iff_one_le_factorization hn.2.ne').mp
                  (Nat.dvd_of_mem_primeFactors m631)
                have cap631 := limited 631 (by decide)
                have ne631_1 : n.factorization 631 ≠ 1 := by
                  intro bad
                  exact cannot_four hn odd m631 (by rw [bad]; decide +kernel)
                have ne631_3 : n.factorization 631 ≠ 3 := by
                  intro bad
                  exact cannot_four hn odd m631 (by rw [bad]; decide +kernel)
                have ne631_5 : n.factorization 631 ≠ 5 := by
                  intro bad
                  exact cannot_four hn odd m631 (by rw [bad]; decide +kernel)
                have allowed631 : n.factorization 631 = 2 ∨ n.factorization 631 = 4 := by omega
                rcases allowed631 with e631 | e631
                · have impossible : 3 ≤ n.factorization 3 :=
                    force_power (s := {37, 43, 631}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m37, m43, m631])
                      (by
                        norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e37, e43, e631])
                  omega
                · exact missing (force_divisor hn m631 (by decide) (by rw [e631]; decide +kernel))
            · have m67 : 67 ∈ n.primeFactors := pr67.mem_primeFactors
                (force_divisor hn m37 (by decide : Odd 67)
                  (by rw [e37]; decide +kernel)) hn.2.ne'
              have pos67 := (pr67.dvd_iff_one_le_factorization hn.2.ne').mp
                (Nat.dvd_of_mem_primeFactors m67)
              have cap67 := limited 67 (by decide)
              have ne67_1 : n.factorization 67 ≠ 1 := by
                intro bad
                exact cannot_four hn odd m67 (by rw [bad]; decide +kernel)
              have ne67_3 : n.factorization 67 ≠ 3 := by
                intro bad
                exact cannot_four hn odd m67 (by rw [bad]; decide +kernel)
              have ne67_5 : n.factorization 67 ≠ 5 := by
                intro bad
                exact cannot_four hn odd m67 (by rw [bad]; decide +kernel)
              have allowed67 : n.factorization 67 = 2 ∨ n.factorization 67 = 4 := by omega
              rcases allowed67 with e67 | e67
              · have lo3 : 2 ≤ n.factorization 3 := by omega
                have lo7 : 3 ≤ n.factorization 7 := by omega
                have lo13 : 1 ≤ n.factorization 13 := by omega
                have m31 : 31 ∈ n.primeFactors := pr31.mem_primeFactors
                  (force_divisor hn m67 (by decide : Odd 31)
                    (by rw [e67]; decide +kernel)) hn.2.ne'
                have lo31 : 1 ≤ n.factorization 31 :=
                  force_power (s := {67}) hn pr31 (by decide) (by simp [Finset.singleton_subset_iff, m67])
                    (by
                      norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e67])
                have lo37 : 2 ≤ n.factorization 37 := by omega
                have lo43 : 2 ≤ n.factorization 43 := by omega
                have lo67 : 2 ≤ n.factorization 67 := by omega
                apply no_abundant_core (s := {3, 7, 13, 31, 37, 43, 67}) (exponent := fun p => if p = 3 then 2 else if p = 7 then 3 else if p = 13 then 1 else if p = 31 then 1 else if p = 37 then 2 else if p = 43 then 2 else if p = 67 then 2 else 0) hn
                · intro p hp
                  simp only [mem_insert, mem_singleton] at hp
                  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
                · intro p hp
                  simp only [mem_insert, mem_singleton] at hp
                  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
                · decide +kernel
              · have m761 : 761 ∈ n.primeFactors := pr761.mem_primeFactors
                  (force_divisor hn m67 (by decide : Odd 761)
                    (by rw [e67]; decide +kernel)) hn.2.ne'
                have pos761 := (pr761.dvd_iff_one_le_factorization hn.2.ne').mp
                  (Nat.dvd_of_mem_primeFactors m761)
                have cap761 := limited 761 (by decide)
                have ne761_1 : n.factorization 761 ≠ 1 := by
                  intro bad
                  exact cannot_two_even hn odd m761 m13 (by decide)
                    (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
                have ne761_3 : n.factorization 761 ≠ 3 := by
                  intro bad
                  exact cannot_four hn odd m761 (by rw [bad]; decide +kernel)
                have ne761_5 : n.factorization 761 ≠ 5 := by
                  intro bad
                  exact cannot_two_even hn odd m761 m13 (by decide)
                    (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
                have allowed761 : n.factorization 761 = 2 ∨ n.factorization 761 = 4 := by omega
                rcases allowed761 with e761 | e761
                · have m4933 : 4933 ∈ n.primeFactors := pr4933.mem_primeFactors
                    (force_divisor hn m2801 (by decide : Odd 4933)
                      (by rw [e2801]; decide +kernel)) hn.2.ne'
                  have pos4933 := (pr4933.dvd_iff_one_le_factorization hn.2.ne').mp
                    (Nat.dvd_of_mem_primeFactors m4933)
                  have cap4933 := limited 4933 (by decide)
                  have ne4933_1 : n.factorization 4933 ≠ 1 := by
                    intro bad
                    exact cannot_two_even hn odd m4933 m13 (by decide)
                      (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
                  have ne4933_3 : n.factorization 4933 ≠ 3 := by
                    intro bad
                    exact cannot_four hn odd m4933 (by rw [bad]; decide +kernel)
                  have ne4933_5 : n.factorization 4933 ≠ 5 := by
                    intro bad
                    exact cannot_two_even hn odd m4933 m13 (by decide)
                      (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
                  have allowed4933 : n.factorization 4933 = 2 ∨ n.factorization 4933 = 4 := by omega
                  rcases allowed4933 with e4933 | e4933
                  · have m127 : 127 ∈ n.primeFactors := pr127.mem_primeFactors
                      (force_divisor hn m4933 (by decide : Odd 127)
                        (by rw [e4933]; decide +kernel)) hn.2.ne'
                    have pos127 := (pr127.dvd_iff_one_le_factorization hn.2.ne').mp
                      (Nat.dvd_of_mem_primeFactors m127)
                    have cap127 := limited 127 (by decide)
                    have ne127_1 : n.factorization 127 ≠ 1 := by
                      intro bad
                      exact cannot_four hn odd m127 (by rw [bad]; decide +kernel)
                    have ne127_3 : n.factorization 127 ≠ 3 := by
                      intro bad
                      exact cannot_four hn odd m127 (by rw [bad]; decide +kernel)
                    have ne127_5 : n.factorization 127 ≠ 5 := by
                      intro bad
                      exact cannot_four hn odd m127 (by rw [bad]; decide +kernel)
                    have allowed127 : n.factorization 127 = 2 ∨ n.factorization 127 = 4 := by omega
                    rcases allowed127 with e127 | e127
                    · have impossible : 3 ≤ n.factorization 3 :=
                        force_power (s := {37, 4933, 127}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m37, m4933, m127])
                          (by
                            norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e37, e4933, e127])
                      omega
                    · have m193 : 193 ∈ n.primeFactors := pr193.mem_primeFactors
                        (force_divisor hn m4933 (by decide : Odd 193)
                          (by rw [e4933]; decide +kernel)) hn.2.ne'
                      have pos193 := (pr193.dvd_iff_one_le_factorization hn.2.ne').mp
                        (Nat.dvd_of_mem_primeFactors m193)
                      have cap193 := limited 193 (by decide)
                      have ne193_1 : n.factorization 193 ≠ 1 := by
                        intro bad
                        exact cannot_two_even hn odd m193 m13 (by decide)
                          (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
                      have ne193_3 : n.factorization 193 ≠ 3 := by
                        intro bad
                        exact cannot_four hn odd m193 (by rw [bad]; decide +kernel)
                      have ne193_5 : n.factorization 193 ≠ 5 := by
                        intro bad
                        exact cannot_two_even hn odd m193 m13 (by decide)
                          (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
                      have allowed193 : n.factorization 193 = 2 ∨ n.factorization 193 = 4 := by omega
                      rcases allowed193 with e193 | e193
                      · have impossible : 3 ≤ n.factorization 3 :=
                          force_power (s := {37, 4933, 193}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m37, m4933, m193])
                            (by
                              norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e37, e4933, e193])
                        omega
                      · have m331 : 331 ∈ n.primeFactors := pr331.mem_primeFactors
                          (force_divisor hn m4933 (by decide : Odd 331)
                            (by rw [e4933]; decide +kernel)) hn.2.ne'
                        have pos331 := (pr331.dvd_iff_one_le_factorization hn.2.ne').mp
                          (Nat.dvd_of_mem_primeFactors m331)
                        have cap331 := limited 331 (by decide)
                        have ne331_1 : n.factorization 331 ≠ 1 := by
                          intro bad
                          exact cannot_four hn odd m331 (by rw [bad]; decide +kernel)
                        have ne331_3 : n.factorization 331 ≠ 3 := by
                          intro bad
                          exact cannot_four hn odd m331 (by rw [bad]; decide +kernel)
                        have ne331_5 : n.factorization 331 ≠ 5 := by
                          intro bad
                          exact cannot_four hn odd m331 (by rw [bad]; decide +kernel)
                        have allowed331 : n.factorization 331 = 2 ∨ n.factorization 331 = 4 := by omega
                        rcases allowed331 with e331 | e331
                        · have impossible : 3 ≤ n.factorization 3 :=
                            force_power (s := {37, 4933, 331}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m37, m4933, m331])
                              (by
                                norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e37, e4933, e331])
                          omega
                        · exact missing (force_divisor hn m331 (by decide) (by rw [e331]; decide +kernel))
                  · have lo3 : 2 ≤ n.factorization 3 := by omega
                    have lo7 : 1 ≤ n.factorization 7 := by omega
                    have m11 : 11 ∈ n.primeFactors := pr11.mem_primeFactors
                      (force_divisor hn m4933 (by decide : Odd 11)
                        (by rw [e4933]; decide +kernel)) hn.2.ne'
                    have lo11 : 1 ≤ n.factorization 11 :=
                      force_power (s := {4933}) hn pr11 (by decide) (by simp [Finset.singleton_subset_iff, m4933])
                        (by
                          norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e4933])
                    have lo13 : 1 ≤ n.factorization 13 := by omega
                    have m31 : 31 ∈ n.primeFactors := pr31.mem_primeFactors
                      (force_divisor hn m4933 (by decide : Odd 31)
                        (by rw [e4933]; decide +kernel)) hn.2.ne'
                    have lo31 : 1 ≤ n.factorization 31 :=
                      force_power (s := {4933}) hn pr31 (by decide) (by simp [Finset.singleton_subset_iff, m4933])
                        (by
                          norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e4933])
                    apply no_abundant_core (s := {3, 7, 11, 13, 31}) (exponent := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 31 then 1 else 0) hn
                    · intro p hp
                      simp only [mem_insert, mem_singleton] at hp
                      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
                    · intro p hp
                      simp only [mem_insert, mem_singleton] at hp
                      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
                    · decide +kernel
                · exact missing (force_divisor hn m761 (by decide) (by rw [e761]; decide +kernel))
          · have lo3 : 2 ≤ n.factorization 3 := by omega
            have lo7 : 1 ≤ n.factorization 7 := by omega
            have m11 : 11 ∈ n.primeFactors := pr11.mem_primeFactors
              (force_divisor hn m37 (by decide : Odd 11)
                (by rw [e37]; decide +kernel)) hn.2.ne'
            have lo11 : 2 ≤ n.factorization 11 :=
              (pr11.pow_dvd_iff_le_factorization hn.2.ne').mp
                (three_mod_four_prime_square_dvd n 11 hn odd pr11 (by decide) (Nat.dvd_of_mem_primeFactors m11))
            have lo13 : 1 ≤ n.factorization 13 := by omega
            have lo37 : 1 ≤ n.factorization 37 := by omega
            apply no_abundant_core (s := {3, 7, 11, 13, 37}) (exponent := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 2 else if p = 13 then 1 else if p = 37 then 1 else 0) hn
            · intro p hp
              simp only [mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
            · intro p hp
              simp only [mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
            · decide +kernel
        · exact missing (force_divisor hn m2801 (by decide) (by rw [e2801]; decide +kernel))
    · have m61 : 61 ∈ n.primeFactors := pr61.mem_primeFactors
        (force_divisor hn m13 (by decide : Odd 61)
          (by rw [e13]; decide +kernel)) hn.2.ne'
      have pos61 := (pr61.dvd_iff_one_le_factorization hn.2.ne').mp
        (Nat.dvd_of_mem_primeFactors m61)
      have cap61 := limited 61 (by decide)
      have ne61_3 : n.factorization 61 ≠ 3 := by
        intro bad
        exact cannot_four hn odd m61 (by rw [bad]; decide +kernel)
      have allowed61 : n.factorization 61 = 1 ∨ n.factorization 61 = 2 ∨ n.factorization 61 = 4 ∨ n.factorization 61 = 5 := by omega
      rcases allowed61 with e61 | e61 | e61 | e61
      · have m31 : 31 ∈ n.primeFactors := pr31.mem_primeFactors
          (force_divisor hn m61 (by decide : Odd 31)
            (by rw [e61]; decide +kernel)) hn.2.ne'
        have pos31 := (pr31.dvd_iff_one_le_factorization hn.2.ne').mp
          (Nat.dvd_of_mem_primeFactors m31)
        have cap31 := limited 31 (by decide)
        have ne31_1 : n.factorization 31 ≠ 1 := by
          intro bad
          exact cannot_four hn odd m31 (by rw [bad]; decide +kernel)
        have ne31_3 : n.factorization 31 ≠ 3 := by
          intro bad
          exact cannot_four hn odd m31 (by rw [bad]; decide +kernel)
        have ne31_5 : n.factorization 31 ≠ 5 := by
          intro bad
          exact cannot_four hn odd m31 (by rw [bad]; decide +kernel)
        have allowed31 : n.factorization 31 = 2 ∨ n.factorization 31 = 4 := by omega
        rcases allowed31 with e31 | e31
        · have m331 : 331 ∈ n.primeFactors := pr331.mem_primeFactors
            (force_divisor hn m31 (by decide : Odd 331)
              (by rw [e31]; decide +kernel)) hn.2.ne'
          have pos331 := (pr331.dvd_iff_one_le_factorization hn.2.ne').mp
            (Nat.dvd_of_mem_primeFactors m331)
          have cap331 := limited 331 (by decide)
          have ne331_1 : n.factorization 331 ≠ 1 := by
            intro bad
            exact cannot_four hn odd m331 (by rw [bad]; decide +kernel)
          have ne331_3 : n.factorization 331 ≠ 3 := by
            intro bad
            exact cannot_four hn odd m331 (by rw [bad]; decide +kernel)
          have ne331_5 : n.factorization 331 ≠ 5 := by
            intro bad
            exact cannot_four hn odd m331 (by rw [bad]; decide +kernel)
          have allowed331 : n.factorization 331 = 2 ∨ n.factorization 331 = 4 := by omega
          rcases allowed331 with e331 | e331
          · have impossible : 3 ≤ n.factorization 3 :=
              force_power (s := {13, 31, 331}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m13, m31, m331])
                (by
                  norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e13, e31, e331])
            omega
          · exact missing (force_divisor hn m331 (by decide) (by rw [e331]; decide +kernel))
        · exact missing (force_divisor hn m31 (by decide) (by rw [e31]; decide +kernel))
      · have m97 : 97 ∈ n.primeFactors := pr97.mem_primeFactors
          (force_divisor hn m61 (by decide : Odd 97)
            (by rw [e61]; decide +kernel)) hn.2.ne'
        have pos97 := (pr97.dvd_iff_one_le_factorization hn.2.ne').mp
          (Nat.dvd_of_mem_primeFactors m97)
        have cap97 := limited 97 (by decide)
        have ne97_3 : n.factorization 97 ≠ 3 := by
          intro bad
          exact cannot_four hn odd m97 (by rw [bad]; decide +kernel)
        have allowed97 : n.factorization 97 = 1 ∨ n.factorization 97 = 2 ∨ n.factorization 97 = 4 ∨ n.factorization 97 = 5 := by omega
        rcases allowed97 with e97 | e97 | e97 | e97
        · have m7 : 7 ∈ n.primeFactors := pr7.mem_primeFactors
            (force_divisor hn m97 (by decide : Odd 7)
              (by rw [e97]; decide +kernel)) hn.2.ne'
          have pos7 := (pr7.dvd_iff_one_le_factorization hn.2.ne').mp
            (Nat.dvd_of_mem_primeFactors m7)
          have cap7 := limited 7 (by decide)
          have ne7_1 : n.factorization 7 ≠ 1 := by
            intro bad
            exact cannot_four hn odd m7 (by rw [bad]; decide +kernel)
          have ne7_3 : n.factorization 7 ≠ 3 := by
            intro bad
            exact cannot_four hn odd m7 (by rw [bad]; decide +kernel)
          have ne7_5 : n.factorization 7 ≠ 5 := by
            intro bad
            exact cannot_four hn odd m7 (by rw [bad]; decide +kernel)
          have allowed7 : n.factorization 7 = 2 ∨ n.factorization 7 = 4 := by omega
          rcases allowed7 with e7 | e7
          · have impossible : 3 ≤ n.factorization 3 :=
              force_power (s := {13, 61, 7}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m13, m61, m7])
                (by
                  norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e13, e61, e7])
            omega
          · have m2801 : 2801 ∈ n.primeFactors := pr2801.mem_primeFactors
              (force_divisor hn m7 (by decide : Odd 2801)
                (by rw [e7]; decide +kernel)) hn.2.ne'
            have pos2801 := (pr2801.dvd_iff_one_le_factorization hn.2.ne').mp
              (Nat.dvd_of_mem_primeFactors m2801)
            have cap2801 := limited 2801 (by decide)
            have ne2801_1 : n.factorization 2801 ≠ 1 := by
              intro bad
              exact cannot_two_even hn odd m2801 m97 (by decide)
                (by rw [bad]; decide +kernel) (by rw [e97]; decide +kernel)
            have ne2801_3 : n.factorization 2801 ≠ 3 := by
              intro bad
              exact cannot_four hn odd m2801 (by rw [bad]; decide +kernel)
            have ne2801_5 : n.factorization 2801 ≠ 5 := by
              intro bad
              exact cannot_two_even hn odd m2801 m97 (by decide)
                (by rw [bad]; decide +kernel) (by rw [e97]; decide +kernel)
            have allowed2801 : n.factorization 2801 = 2 ∨ n.factorization 2801 = 4 := by omega
            rcases allowed2801 with e2801 | e2801
            · have m37 : 37 ∈ n.primeFactors := pr37.mem_primeFactors
                (force_divisor hn m2801 (by decide : Odd 37)
                  (by rw [e2801]; decide +kernel)) hn.2.ne'
              have pos37 := (pr37.dvd_iff_one_le_factorization hn.2.ne').mp
                (Nat.dvd_of_mem_primeFactors m37)
              have cap37 := limited 37 (by decide)
              have ne37_1 : n.factorization 37 ≠ 1 := by
                intro bad
                exact cannot_two_even hn odd m37 m97 (by decide)
                  (by rw [bad]; decide +kernel) (by rw [e97]; decide +kernel)
              have ne37_3 : n.factorization 37 ≠ 3 := by
                intro bad
                exact cannot_four hn odd m37 (by rw [bad]; decide +kernel)
              have ne37_5 : n.factorization 37 ≠ 5 := by
                intro bad
                exact cannot_two_even hn odd m37 m97 (by decide)
                  (by rw [bad]; decide +kernel) (by rw [e97]; decide +kernel)
              have allowed37 : n.factorization 37 = 2 ∨ n.factorization 37 = 4 := by omega
              rcases allowed37 with e37 | e37
              · have impossible : 3 ≤ n.factorization 3 :=
                  force_power (s := {13, 61, 37}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m13, m61, m37])
                    (by
                      norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e13, e61, e37])
                omega
              · have lo3 : 2 ≤ n.factorization 3 := by omega
                have lo7 : 3 ≤ n.factorization 7 := by omega
                have m11 : 11 ∈ n.primeFactors := pr11.mem_primeFactors
                  (force_divisor hn m37 (by decide : Odd 11)
                    (by rw [e37]; decide +kernel)) hn.2.ne'
                have lo11 : 2 ≤ n.factorization 11 :=
                  (pr11.pow_dvd_iff_le_factorization hn.2.ne').mp
                    (three_mod_four_prime_square_dvd n 11 hn odd pr11 (by decide) (Nat.dvd_of_mem_primeFactors m11))
                have lo13 : 2 ≤ n.factorization 13 := by omega
                apply no_abundant_core (s := {3, 7, 11, 13}) (exponent := fun p => if p = 3 then 2 else if p = 7 then 3 else if p = 11 then 2 else if p = 13 then 2 else 0) hn
                · intro p hp
                  simp only [mem_insert, mem_singleton] at hp
                  rcases hp with rfl | rfl | rfl | rfl <;> assumption
                · intro p hp
                  simp only [mem_insert, mem_singleton] at hp
                  rcases hp with rfl | rfl | rfl | rfl <;> assumption
                · decide +kernel
            · exact missing (force_divisor hn m2801 (by decide) (by rw [e2801]; decide +kernel))
        · have impossible : 3 ≤ n.factorization 3 :=
            force_power (s := {13, 61, 97}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m13, m61, m97])
              (by
                norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e13, e61, e97])
          omega
        · have m11 : 11 ∈ n.primeFactors := pr11.mem_primeFactors
            (force_divisor hn m97 (by decide : Odd 11)
              (by rw [e97]; decide +kernel)) hn.2.ne'
          have pos11 := (pr11.dvd_iff_one_le_factorization hn.2.ne').mp
            (Nat.dvd_of_mem_primeFactors m11)
          have cap11 := limited 11 (by decide)
          have ne11_1 : n.factorization 11 ≠ 1 := by
            intro bad
            exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
          have ne11_3 : n.factorization 11 ≠ 3 := by
            intro bad
            exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
          have ne11_5 : n.factorization 11 ≠ 5 := by
            intro bad
            exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
          have allowed11 : n.factorization 11 = 2 ∨ n.factorization 11 = 4 := by omega
          rcases allowed11 with e11 | e11
          · have lo3 : 2 ≤ n.factorization 3 := by omega
            have m7 : 7 ∈ n.primeFactors := pr7.mem_primeFactors
              (force_divisor hn m11 (by decide : Odd 7)
                (by rw [e11]; decide +kernel)) hn.2.ne'
            have lo7 : 1 ≤ n.factorization 7 :=
              force_power (s := {11}) hn pr7 (by decide) (by simp [Finset.singleton_subset_iff, m11])
                (by
                  norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e11])
            have lo11 : 1 ≤ n.factorization 11 := by omega
            have lo13 : 1 ≤ n.factorization 13 := by omega
            have m19 : 19 ∈ n.primeFactors := pr19.mem_primeFactors
              (force_divisor hn m11 (by decide : Odd 19)
                (by rw [e11]; decide +kernel)) hn.2.ne'
            have lo19 : 1 ≤ n.factorization 19 :=
              force_power (s := {11}) hn pr19 (by decide) (by simp [Finset.singleton_subset_iff, m11])
                (by
                  norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e11])
            apply no_abundant_core (s := {3, 7, 11, 13, 19}) (exponent := fun p => if p = 3 then 2 else if p = 7 then 1 else if p = 11 then 1 else if p = 13 then 1 else if p = 19 then 1 else 0) hn
            · intro p hp
              simp only [mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
            · intro p hp
              simp only [mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
            · decide +kernel
          · exact missing (force_divisor hn m11 (by decide) (by rw [e11]; decide +kernel))
        · have impossible : 3 ≤ n.factorization 3 :=
            force_power (s := {13, 61, 97}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m13, m61, m97])
              (by
                norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e13, e61, e97])
          omega
      · exact missing (force_divisor hn m61 (by decide) (by rw [e61]; decide +kernel))
      · have m7 : 7 ∈ n.primeFactors := pr7.mem_primeFactors
          (force_divisor hn m61 (by decide : Odd 7)
            (by rw [e61]; decide +kernel)) hn.2.ne'
        have pos7 := (pr7.dvd_iff_one_le_factorization hn.2.ne').mp
          (Nat.dvd_of_mem_primeFactors m7)
        have cap7 := limited 7 (by decide)
        have ne7_1 : n.factorization 7 ≠ 1 := by
          intro bad
          exact cannot_four hn odd m7 (by rw [bad]; decide +kernel)
        have ne7_3 : n.factorization 7 ≠ 3 := by
          intro bad
          exact cannot_four hn odd m7 (by rw [bad]; decide +kernel)
        have ne7_5 : n.factorization 7 ≠ 5 := by
          intro bad
          exact cannot_four hn odd m7 (by rw [bad]; decide +kernel)
        have allowed7 : n.factorization 7 = 2 ∨ n.factorization 7 = 4 := by omega
        rcases allowed7 with e7 | e7
        · have impossible : 3 ≤ n.factorization 3 :=
            force_power (s := {13, 61, 7}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m13, m61, m7])
              (by
                norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e13, e61, e7])
          omega
        · have m31 : 31 ∈ n.primeFactors := pr31.mem_primeFactors
            (force_divisor hn m61 (by decide : Odd 31)
              (by rw [e61]; decide +kernel)) hn.2.ne'
          have pos31 := (pr31.dvd_iff_one_le_factorization hn.2.ne').mp
            (Nat.dvd_of_mem_primeFactors m31)
          have cap31 := limited 31 (by decide)
          have ne31_1 : n.factorization 31 ≠ 1 := by
            intro bad
            exact cannot_four hn odd m31 (by rw [bad]; decide +kernel)
          have ne31_3 : n.factorization 31 ≠ 3 := by
            intro bad
            exact cannot_four hn odd m31 (by rw [bad]; decide +kernel)
          have ne31_5 : n.factorization 31 ≠ 5 := by
            intro bad
            exact cannot_four hn odd m31 (by rw [bad]; decide +kernel)
          have allowed31 : n.factorization 31 = 2 ∨ n.factorization 31 = 4 := by omega
          rcases allowed31 with e31 | e31
          · have impossible : 3 ≤ n.factorization 3 :=
              force_power (s := {13, 61, 31}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m13, m61, m31])
                (by
                  norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e13, e61, e31])
            omega
          · exact missing (force_divisor hn m31 (by decide) (by rw [e31]; decide +kernel))
    · have m30941 : 30941 ∈ n.primeFactors := pr30941.mem_primeFactors
        (force_divisor hn m13 (by decide : Odd 30941)
          (by rw [e13]; decide +kernel)) hn.2.ne'
      have pos30941 := (pr30941.dvd_iff_one_le_factorization hn.2.ne').mp
        (Nat.dvd_of_mem_primeFactors m30941)
      have cap30941 := limited 30941 (by decide)
      have ne30941_3 : n.factorization 30941 ≠ 3 := by
        intro bad
        exact cannot_four hn odd m30941 (by rw [bad]; decide +kernel)
      have allowed30941 : n.factorization 30941 = 1 ∨ n.factorization 30941 = 2 ∨ n.factorization 30941 = 4 ∨ n.factorization 30941 = 5 := by omega
      rcases allowed30941 with e30941 | e30941 | e30941 | e30941
      · have impossible : 3 ≤ n.factorization 3 :=
          force_power (s := {30941}) hn pr3 (by decide) (by simp [Finset.singleton_subset_iff, m30941])
            (by
              norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e30941])
        omega
      · have m14083 : 14083 ∈ n.primeFactors := pr14083.mem_primeFactors
          (force_divisor hn m30941 (by decide : Odd 14083)
            (by rw [e30941]; decide +kernel)) hn.2.ne'
        have pos14083 := (pr14083.dvd_iff_one_le_factorization hn.2.ne').mp
          (Nat.dvd_of_mem_primeFactors m14083)
        have cap14083 := limited 14083 (by decide)
        have ne14083_1 : n.factorization 14083 ≠ 1 := by
          intro bad
          exact cannot_four hn odd m14083 (by rw [bad]; decide +kernel)
        have ne14083_3 : n.factorization 14083 ≠ 3 := by
          intro bad
          exact cannot_four hn odd m14083 (by rw [bad]; decide +kernel)
        have ne14083_5 : n.factorization 14083 ≠ 5 := by
          intro bad
          exact cannot_four hn odd m14083 (by rw [bad]; decide +kernel)
        have allowed14083 : n.factorization 14083 = 2 ∨ n.factorization 14083 = 4 := by omega
        rcases allowed14083 with e14083 | e14083
        · have m4591 : 4591 ∈ n.primeFactors := pr4591.mem_primeFactors
            (force_divisor hn m14083 (by decide : Odd 4591)
              (by rw [e14083]; decide +kernel)) hn.2.ne'
          have pos4591 := (pr4591.dvd_iff_one_le_factorization hn.2.ne').mp
            (Nat.dvd_of_mem_primeFactors m4591)
          have cap4591 := limited 4591 (by decide)
          have ne4591_1 : n.factorization 4591 ≠ 1 := by
            intro bad
            exact cannot_four hn odd m4591 (by rw [bad]; decide +kernel)
          have ne4591_3 : n.factorization 4591 ≠ 3 := by
            intro bad
            exact cannot_four hn odd m4591 (by rw [bad]; decide +kernel)
          have ne4591_5 : n.factorization 4591 ≠ 5 := by
            intro bad
            exact cannot_four hn odd m4591 (by rw [bad]; decide +kernel)
          have allowed4591 : n.factorization 4591 = 2 ∨ n.factorization 4591 = 4 := by omega
          rcases allowed4591 with e4591 | e4591
          · have m127 : 127 ∈ n.primeFactors := pr127.mem_primeFactors
              (force_divisor hn m4591 (by decide : Odd 127)
                (by rw [e4591]; decide +kernel)) hn.2.ne'
            have pos127 := (pr127.dvd_iff_one_le_factorization hn.2.ne').mp
              (Nat.dvd_of_mem_primeFactors m127)
            have cap127 := limited 127 (by decide)
            have ne127_1 : n.factorization 127 ≠ 1 := by
              intro bad
              exact cannot_four hn odd m127 (by rw [bad]; decide +kernel)
            have ne127_3 : n.factorization 127 ≠ 3 := by
              intro bad
              exact cannot_four hn odd m127 (by rw [bad]; decide +kernel)
            have ne127_5 : n.factorization 127 ≠ 5 := by
              intro bad
              exact cannot_four hn odd m127 (by rw [bad]; decide +kernel)
            have allowed127 : n.factorization 127 = 2 ∨ n.factorization 127 = 4 := by omega
            rcases allowed127 with e127 | e127
            · have impossible : 3 ≤ n.factorization 3 :=
                force_power (s := {14083, 4591, 127}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m14083, m4591, m127])
                  (by
                    norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e14083, e4591, e127])
              omega
            · have m157 : 157 ∈ n.primeFactors := pr157.mem_primeFactors
                (force_divisor hn m30941 (by decide : Odd 157)
                  (by rw [e30941]; decide +kernel)) hn.2.ne'
              have pos157 := (pr157.dvd_iff_one_le_factorization hn.2.ne').mp
                (Nat.dvd_of_mem_primeFactors m157)
              have cap157 := limited 157 (by decide)
              have ne157_3 : n.factorization 157 ≠ 3 := by
                intro bad
                exact cannot_four hn odd m157 (by rw [bad]; decide +kernel)
              have allowed157 : n.factorization 157 = 1 ∨ n.factorization 157 = 2 ∨ n.factorization 157 = 4 ∨ n.factorization 157 = 5 := by omega
              rcases allowed157 with e157 | e157 | e157 | e157
              · have m79 : 79 ∈ n.primeFactors := pr79.mem_primeFactors
                  (force_divisor hn m157 (by decide : Odd 79)
                    (by rw [e157]; decide +kernel)) hn.2.ne'
                have pos79 := (pr79.dvd_iff_one_le_factorization hn.2.ne').mp
                  (Nat.dvd_of_mem_primeFactors m79)
                have cap79 := limited 79 (by decide)
                have ne79_1 : n.factorization 79 ≠ 1 := by
                  intro bad
                  exact cannot_four hn odd m79 (by rw [bad]; decide +kernel)
                have ne79_3 : n.factorization 79 ≠ 3 := by
                  intro bad
                  exact cannot_four hn odd m79 (by rw [bad]; decide +kernel)
                have ne79_5 : n.factorization 79 ≠ 5 := by
                  intro bad
                  exact cannot_four hn odd m79 (by rw [bad]; decide +kernel)
                have allowed79 : n.factorization 79 = 2 ∨ n.factorization 79 = 4 := by omega
                rcases allowed79 with e79 | e79
                · have impossible : 3 ≤ n.factorization 3 :=
                    force_power (s := {14083, 4591, 79}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m14083, m4591, m79])
                      (by
                        norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e14083, e4591, e79])
                  omega
                · have m433 : 433 ∈ n.primeFactors := pr433.mem_primeFactors
                    (force_divisor hn m30941 (by decide : Odd 433)
                      (by rw [e30941]; decide +kernel)) hn.2.ne'
                  have pos433 := (pr433.dvd_iff_one_le_factorization hn.2.ne').mp
                    (Nat.dvd_of_mem_primeFactors m433)
                  have cap433 := limited 433 (by decide)
                  have ne433_1 : n.factorization 433 ≠ 1 := by
                    intro bad
                    exact cannot_two_even hn odd m433 m157 (by decide)
                      (by rw [bad]; decide +kernel) (by rw [e157]; decide +kernel)
                  have ne433_3 : n.factorization 433 ≠ 3 := by
                    intro bad
                    exact cannot_four hn odd m433 (by rw [bad]; decide +kernel)
                  have ne433_5 : n.factorization 433 ≠ 5 := by
                    intro bad
                    exact cannot_two_even hn odd m433 m157 (by decide)
                      (by rw [bad]; decide +kernel) (by rw [e157]; decide +kernel)
                  have allowed433 : n.factorization 433 = 2 ∨ n.factorization 433 = 4 := by omega
                  rcases allowed433 with e433 | e433
                  · have impossible : 3 ≤ n.factorization 3 :=
                      force_power (s := {14083, 4591, 433}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m14083, m4591, m433])
                        (by
                          norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e14083, e4591, e433])
                    omega
                  · have m11 : 11 ∈ n.primeFactors := pr11.mem_primeFactors
                      (force_divisor hn m433 (by decide : Odd 11)
                        (by rw [e433]; decide +kernel)) hn.2.ne'
                    have pos11 := (pr11.dvd_iff_one_le_factorization hn.2.ne').mp
                      (Nat.dvd_of_mem_primeFactors m11)
                    have cap11 := limited 11 (by decide)
                    have ne11_1 : n.factorization 11 ≠ 1 := by
                      intro bad
                      exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
                    have ne11_3 : n.factorization 11 ≠ 3 := by
                      intro bad
                      exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
                    have ne11_5 : n.factorization 11 ≠ 5 := by
                      intro bad
                      exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
                    have allowed11 : n.factorization 11 = 2 ∨ n.factorization 11 = 4 := by omega
                    rcases allowed11 with e11 | e11
                    · have lo3 : 2 ≤ n.factorization 3 := by omega
                      have m7 : 7 ∈ n.primeFactors := pr7.mem_primeFactors
                        (force_divisor hn m11 (by decide : Odd 7)
                          (by rw [e11]; decide +kernel)) hn.2.ne'
                      have lo7 : 2 ≤ n.factorization 7 :=
                        (pr7.pow_dvd_iff_le_factorization hn.2.ne').mp
                          (three_mod_four_prime_square_dvd n 7 hn odd pr7 (by decide) (Nat.dvd_of_mem_primeFactors m7))
                      have lo11 : 2 ≤ n.factorization 11 := by omega
                      have lo13 : 3 ≤ n.factorization 13 := by omega
                      apply no_abundant_core (s := {3, 7, 11, 13}) (exponent := fun p => if p = 3 then 2 else if p = 7 then 2 else if p = 11 then 2 else if p = 13 then 3 else 0) hn
                      · intro p hp
                        simp only [mem_insert, mem_singleton] at hp
                        rcases hp with rfl | rfl | rfl | rfl <;> assumption
                      · intro p hp
                        simp only [mem_insert, mem_singleton] at hp
                        rcases hp with rfl | rfl | rfl | rfl <;> assumption
                      · decide +kernel
                    · exact missing (force_divisor hn m11 (by decide) (by rw [e11]; decide +kernel))
              · have impossible : 3 ≤ n.factorization 3 :=
                  force_power (s := {14083, 4591, 157}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m14083, m4591, m157])
                    (by
                      norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e14083, e4591, e157])
                omega
              · have m11 : 11 ∈ n.primeFactors := pr11.mem_primeFactors
                  (force_divisor hn m157 (by decide : Odd 11)
                    (by rw [e157]; decide +kernel)) hn.2.ne'
                have pos11 := (pr11.dvd_iff_one_le_factorization hn.2.ne').mp
                  (Nat.dvd_of_mem_primeFactors m11)
                have cap11 := limited 11 (by decide)
                have ne11_1 : n.factorization 11 ≠ 1 := by
                  intro bad
                  exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
                have ne11_3 : n.factorization 11 ≠ 3 := by
                  intro bad
                  exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
                have ne11_5 : n.factorization 11 ≠ 5 := by
                  intro bad
                  exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
                have allowed11 : n.factorization 11 = 2 ∨ n.factorization 11 = 4 := by omega
                rcases allowed11 with e11 | e11
                · have lo3 : 2 ≤ n.factorization 3 := by omega
                  have m7 : 7 ∈ n.primeFactors := pr7.mem_primeFactors
                    (force_divisor hn m11 (by decide : Odd 7)
                      (by rw [e11]; decide +kernel)) hn.2.ne'
                  have lo7 : 2 ≤ n.factorization 7 :=
                    (pr7.pow_dvd_iff_le_factorization hn.2.ne').mp
                      (three_mod_four_prime_square_dvd n 7 hn odd pr7 (by decide) (Nat.dvd_of_mem_primeFactors m7))
                  have lo11 : 2 ≤ n.factorization 11 := by omega
                  have lo13 : 3 ≤ n.factorization 13 := by omega
                  apply no_abundant_core (s := {3, 7, 11, 13}) (exponent := fun p => if p = 3 then 2 else if p = 7 then 2 else if p = 11 then 2 else if p = 13 then 3 else 0) hn
                  · intro p hp
                    simp only [mem_insert, mem_singleton] at hp
                    rcases hp with rfl | rfl | rfl | rfl <;> assumption
                  · intro p hp
                    simp only [mem_insert, mem_singleton] at hp
                    rcases hp with rfl | rfl | rfl | rfl <;> assumption
                  · decide +kernel
                · exact missing (force_divisor hn m11 (by decide) (by rw [e11]; decide +kernel))
              · have impossible : 3 ≤ n.factorization 3 :=
                  force_power (s := {14083, 4591, 157}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m14083, m4591, m157])
                    (by
                      norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e14083, e4591, e157])
                omega
          · exact missing (force_divisor hn m4591 (by decide) (by rw [e4591]; decide +kernel))
        · have m11 : 11 ∈ n.primeFactors := pr11.mem_primeFactors
            (force_divisor hn m14083 (by decide : Odd 11)
              (by rw [e14083]; decide +kernel)) hn.2.ne'
          have pos11 := (pr11.dvd_iff_one_le_factorization hn.2.ne').mp
            (Nat.dvd_of_mem_primeFactors m11)
          have cap11 := limited 11 (by decide)
          have ne11_1 : n.factorization 11 ≠ 1 := by
            intro bad
            exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
          have ne11_3 : n.factorization 11 ≠ 3 := by
            intro bad
            exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
          have ne11_5 : n.factorization 11 ≠ 5 := by
            intro bad
            exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
          have allowed11 : n.factorization 11 = 2 ∨ n.factorization 11 = 4 := by omega
          rcases allowed11 with e11 | e11
          · have lo3 : 2 ≤ n.factorization 3 := by omega
            have m7 : 7 ∈ n.primeFactors := pr7.mem_primeFactors
              (force_divisor hn m11 (by decide : Odd 7)
                (by rw [e11]; decide +kernel)) hn.2.ne'
            have lo7 : 2 ≤ n.factorization 7 :=
              (pr7.pow_dvd_iff_le_factorization hn.2.ne').mp
                (three_mod_four_prime_square_dvd n 7 hn odd pr7 (by decide) (Nat.dvd_of_mem_primeFactors m7))
            have lo11 : 2 ≤ n.factorization 11 := by omega
            have lo13 : 3 ≤ n.factorization 13 := by omega
            apply no_abundant_core (s := {3, 7, 11, 13}) (exponent := fun p => if p = 3 then 2 else if p = 7 then 2 else if p = 11 then 2 else if p = 13 then 3 else 0) hn
            · intro p hp
              simp only [mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl <;> assumption
            · intro p hp
              simp only [mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl <;> assumption
            · decide +kernel
          · exact missing (force_divisor hn m11 (by decide) (by rw [e11]; decide +kernel))
      · exact missing (force_divisor hn m30941 (by decide) (by rw [e30941]; decide +kernel))
      · have impossible : 3 ≤ n.factorization 3 :=
          force_power (s := {30941}) hn pr3 (by decide) (by simp [Finset.singleton_subset_iff, m30941])
            (by
              norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e30941])
        omega
    · have m7 : 7 ∈ n.primeFactors := pr7.mem_primeFactors
        (force_divisor hn m13 (by decide : Odd 7)
          (by rw [e13]; decide +kernel)) hn.2.ne'
      have pos7 := (pr7.dvd_iff_one_le_factorization hn.2.ne').mp
        (Nat.dvd_of_mem_primeFactors m7)
      have cap7 := limited 7 (by decide)
      have ne7_1 : n.factorization 7 ≠ 1 := by
        intro bad
        exact cannot_four hn odd m7 (by rw [bad]; decide +kernel)
      have ne7_3 : n.factorization 7 ≠ 3 := by
        intro bad
        exact cannot_four hn odd m7 (by rw [bad]; decide +kernel)
      have ne7_5 : n.factorization 7 ≠ 5 := by
        intro bad
        exact cannot_four hn odd m7 (by rw [bad]; decide +kernel)
      have allowed7 : n.factorization 7 = 2 ∨ n.factorization 7 = 4 := by omega
      rcases allowed7 with e7 | e7
      · have m19 : 19 ∈ n.primeFactors := pr19.mem_primeFactors
          (force_divisor hn m7 (by decide : Odd 19)
            (by rw [e7]; decide +kernel)) hn.2.ne'
        have pos19 := (pr19.dvd_iff_one_le_factorization hn.2.ne').mp
          (Nat.dvd_of_mem_primeFactors m19)
        have cap19 := limited 19 (by decide)
        have ne19_1 : n.factorization 19 ≠ 1 := by
          intro bad
          exact cannot_four hn odd m19 (by rw [bad]; decide +kernel)
        have ne19_3 : n.factorization 19 ≠ 3 := by
          intro bad
          exact cannot_four hn odd m19 (by rw [bad]; decide +kernel)
        have ne19_5 : n.factorization 19 ≠ 5 := by
          intro bad
          exact cannot_four hn odd m19 (by rw [bad]; decide +kernel)
        have allowed19 : n.factorization 19 = 2 ∨ n.factorization 19 = 4 := by omega
        rcases allowed19 with e19 | e19
        · have impossible : 3 ≤ n.factorization 3 :=
            force_power (s := {13, 7, 19}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m13, m7, m19])
              (by
                norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e13, e7, e19])
          omega
        · have m61 : 61 ∈ n.primeFactors := pr61.mem_primeFactors
            (force_divisor hn m13 (by decide : Odd 61)
              (by rw [e13]; decide +kernel)) hn.2.ne'
          have pos61 := (pr61.dvd_iff_one_le_factorization hn.2.ne').mp
            (Nat.dvd_of_mem_primeFactors m61)
          have cap61 := limited 61 (by decide)
          have ne61_1 : n.factorization 61 ≠ 1 := by
            intro bad
            exact cannot_two_even hn odd m61 m13 (by decide)
              (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
          have ne61_3 : n.factorization 61 ≠ 3 := by
            intro bad
            exact cannot_four hn odd m61 (by rw [bad]; decide +kernel)
          have ne61_5 : n.factorization 61 ≠ 5 := by
            intro bad
            exact cannot_two_even hn odd m61 m13 (by decide)
              (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
          have allowed61 : n.factorization 61 = 2 ∨ n.factorization 61 = 4 := by omega
          rcases allowed61 with e61 | e61
          · have impossible : 3 ≤ n.factorization 3 :=
              force_power (s := {13, 7, 61}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m13, m7, m61])
                (by
                  norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e13, e7, e61])
            omega
          · exact missing (force_divisor hn m61 (by decide) (by rw [e61]; decide +kernel))
      · have m61 : 61 ∈ n.primeFactors := pr61.mem_primeFactors
          (force_divisor hn m13 (by decide : Odd 61)
            (by rw [e13]; decide +kernel)) hn.2.ne'
        have pos61 := (pr61.dvd_iff_one_le_factorization hn.2.ne').mp
          (Nat.dvd_of_mem_primeFactors m61)
        have cap61 := limited 61 (by decide)
        have ne61_1 : n.factorization 61 ≠ 1 := by
          intro bad
          exact cannot_two_even hn odd m61 m13 (by decide)
            (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
        have ne61_3 : n.factorization 61 ≠ 3 := by
          intro bad
          exact cannot_four hn odd m61 (by rw [bad]; decide +kernel)
        have ne61_5 : n.factorization 61 ≠ 5 := by
          intro bad
          exact cannot_two_even hn odd m61 m13 (by decide)
            (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
        have allowed61 : n.factorization 61 = 2 ∨ n.factorization 61 = 4 := by omega
        rcases allowed61 with e61 | e61
        · have m97 : 97 ∈ n.primeFactors := pr97.mem_primeFactors
            (force_divisor hn m61 (by decide : Odd 97)
              (by rw [e61]; decide +kernel)) hn.2.ne'
          have pos97 := (pr97.dvd_iff_one_le_factorization hn.2.ne').mp
            (Nat.dvd_of_mem_primeFactors m97)
          have cap97 := limited 97 (by decide)
          have ne97_1 : n.factorization 97 ≠ 1 := by
            intro bad
            exact cannot_two_even hn odd m97 m13 (by decide)
              (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
          have ne97_3 : n.factorization 97 ≠ 3 := by
            intro bad
            exact cannot_four hn odd m97 (by rw [bad]; decide +kernel)
          have ne97_5 : n.factorization 97 ≠ 5 := by
            intro bad
            exact cannot_two_even hn odd m97 m13 (by decide)
              (by rw [bad]; decide +kernel) (by rw [e13]; decide +kernel)
          have allowed97 : n.factorization 97 = 2 ∨ n.factorization 97 = 4 := by omega
          rcases allowed97 with e97 | e97
          · have impossible : 3 ≤ n.factorization 3 :=
              force_power (s := {13, 61, 97}) hn pr3 (by decide) (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, m13, m61, m97])
                (by
                  norm_num [Finset.prod_insert, Finset.prod_singleton, gs, Finset.sum_range_succ, e13, e61, e97])
            omega
          · have lo3 : 2 ≤ n.factorization 3 := by omega
            have lo7 : 2 ≤ n.factorization 7 := by omega
            have m11 : 11 ∈ n.primeFactors := pr11.mem_primeFactors
              (force_divisor hn m97 (by decide : Odd 11)
                (by rw [e97]; decide +kernel)) hn.2.ne'
            have lo11 : 2 ≤ n.factorization 11 :=
              (pr11.pow_dvd_iff_le_factorization hn.2.ne').mp
                (three_mod_four_prime_square_dvd n 11 hn odd pr11 (by decide) (Nat.dvd_of_mem_primeFactors m11))
            have lo13 : 3 ≤ n.factorization 13 := by omega
            apply no_abundant_core (s := {3, 7, 11, 13}) (exponent := fun p => if p = 3 then 2 else if p = 7 then 2 else if p = 11 then 2 else if p = 13 then 3 else 0) hn
            · intro p hp
              simp only [mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl <;> assumption
            · intro p hp
              simp only [mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl <;> assumption
            · decide +kernel
        · exact missing (force_divisor hn m61 (by decide) (by rw [e61]; decide +kernel))
  · have m11 : 11 ∈ n.primeFactors := pr11.mem_primeFactors
      (force_divisor hn m3 (by decide : Odd 11)
        (by rw [e3]; decide +kernel)) hn.2.ne'
    have pos11 := (pr11.dvd_iff_one_le_factorization hn.2.ne').mp
      (Nat.dvd_of_mem_primeFactors m11)
    have cap11 := limited 11 (by decide)
    have ne11_1 : n.factorization 11 ≠ 1 := by
      intro bad
      exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
    have ne11_3 : n.factorization 11 ≠ 3 := by
      intro bad
      exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
    have ne11_5 : n.factorization 11 ≠ 5 := by
      intro bad
      exact cannot_four hn odd m11 (by rw [bad]; decide +kernel)
    have allowed11 : n.factorization 11 = 2 ∨ n.factorization 11 = 4 := by omega
    rcases allowed11 with e11 | e11
    · have lo3 : 4 ≤ n.factorization 3 := by omega
      have m7 : 7 ∈ n.primeFactors := pr7.mem_primeFactors
        (force_divisor hn m11 (by decide : Odd 7)
          (by rw [e11]; decide +kernel)) hn.2.ne'
      have lo7 : 2 ≤ n.factorization 7 :=
        (pr7.pow_dvd_iff_le_factorization hn.2.ne').mp
          (three_mod_four_prime_square_dvd n 7 hn odd pr7 (by decide) (Nat.dvd_of_mem_primeFactors m7))
      have lo11 : 1 ≤ n.factorization 11 := by omega
      have m19 : 19 ∈ n.primeFactors := pr19.mem_primeFactors
        (force_divisor hn m11 (by decide : Odd 19)
          (by rw [e11]; decide +kernel)) hn.2.ne'
      have lo19 : 2 ≤ n.factorization 19 :=
        (pr19.pow_dvd_iff_le_factorization hn.2.ne').mp
          (three_mod_four_prime_square_dvd n 19 hn odd pr19 (by decide) (Nat.dvd_of_mem_primeFactors m19))
      apply no_abundant_core (s := {3, 7, 11, 19}) (exponent := fun p => if p = 3 then 4 else if p = 7 then 2 else if p = 11 then 1 else if p = 19 then 2 else 0) hn
      · intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> assumption
      · intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> assumption
      · decide +kernel
    · exact missing (force_divisor hn m11 (by decide) (by rw [e11]; decide +kernel))


end MissingFive

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H2_R2.H3 :=
  fun n hn odd three missing limited =>
    MissingFive.bounded_panel_impossible (n := n) hn odd three missing limited
