import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1
-- Credit: @diesimones
-- H2 := ∀ v d : ℕ, 0 < v → Odd v → Odd d → d ∣ 3^v-1 →     (∀ p : ℕ, p.Prime → p ∣ d → p ≤ 13) →     ∃ i j : ℕ, d = 11^i * 13^j ∧ d ∣ 1573*v

lemma oma_pmod (a m o v : ℕ) (hm : 2 ≤ m) (h : a ^ o % m = 1) :
    a ^ v % m = a ^ (v % o) % m := by
  conv_lhs => rw [← Nat.div_add_mod v o, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h, one_pow]
  rw [Nat.one_mod_eq_one.mpr (by omega), one_mul, Nat.mod_mod]

lemma oma_lte_bound (q o e v : ℕ) [Fact q.Prime] (hq : Odd q) (hv : v ≠ 0) (ho : o ∣ v)
    (ho0 : 0 < o) (hc : padicValNat q (3 ^ o - 1) = e) (h3 : ¬ q ∣ 3 ^ o)
    (hqd : q ∣ 3 ^ o - 1) : padicValNat q (3 ^ v - 1) ≤ e + padicValNat q v := by
  obtain ⟨w, rfl⟩ := ho
  have hw : w ≠ 0 := by rintro rfl; simp at hv
  have h1 : 1 < 3 ^ o := Nat.one_lt_pow ho0.ne' (by norm_num)
  have hl := padicValNat.pow_sub_pow (y := 1) (x := 3 ^ o) hq h1 hqd h3 hw
  rw [one_pow, ← pow_mul] at hl
  rw [hl, hc]
  have hwv : padicValNat q w ≤ padicValNat q (o * w) := by
    apply (padicValNat_dvd_iff_le (by positivity)).mp
    exact (pow_padicValNat_dvd).trans (Dvd.intro_left o rfl)
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro v d hv hvo hdo hdvd hsmall
  have h3v : 1 ≤ 3 ^ v := Nat.one_le_pow _ _ (by norm_num)
  have hv1 : 3 ^ v - 1 ≠ 0 := by
    have := Nat.one_lt_pow hv.ne' (by norm_num : 1 < 3)
    omega
  have hvo' : v % 2 = 1 := Nat.odd_iff.mp hvo
  have hd0 : d ≠ 0 := by rintro rfl; simp at hdo
  have hnot : ∀ p, p ∣ d → p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 := by
    intro p hp
    have hpd : p ∣ 3 ^ v - 1 := hp.trans hdvd
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact (Nat.not_even_iff_odd.mpr hdo) (even_iff_two_dvd.mpr hp)
    · have h3 : 3 ∣ 3 ^ v := dvd_pow_self 3 hv.ne'
      have := Nat.dvd_sub h3 hpd
      rw [show 3 ^ v - (3 ^ v - 1) = 1 by omega] at this
      norm_num at this
    · have h1 : 3 ^ v % 5 = 1 := by omega
      rw [oma_pmod 3 5 4 v (by norm_num) (by norm_num)] at h1
      have : v % 4 = 1 ∨ v % 4 = 3 := by omega
      rcases this with h | h <;> rw [h] at h1 <;> norm_num at h1
    · have h1 : 3 ^ v % 7 = 1 := by omega
      rw [oma_pmod 3 7 6 v (by norm_num) (by norm_num)] at h1
      have : v % 6 = 1 ∨ v % 6 = 3 ∨ v % 6 = 5 := by omega
      rcases this with h | h | h <;> rw [h] at h1 <;> norm_num at h1
  have hpf : d.primeFactors ⊆ {11, 13} := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hle := hsmall p hpp hpd
    obtain ⟨h2, h3, h5, h7⟩ := hnot p hpd
    interval_cases p <;> simp_all <;> norm_num at hpp
  have hdeq : d = 11 ^ d.factorization 11 * 13 ^ d.factorization 13 := by
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hd0]
    rw [Finsupp.prod, Nat.support_factorization]
    rw [Finset.prod_subset hpf (fun x _ hx => by
      have : d.factorization x = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      simp [this])]
    rw [Finset.prod_pair (by norm_num)]
  refine ⟨_, _, hdeq, ?_⟩
  have h11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hi : 11 ^ d.factorization 11 ∣ 121 * v := by
    rcases Nat.eq_zero_or_pos (d.factorization 11) with h0 | hpos
    · rw [h0, pow_zero]; exact one_dvd _
    · have h11d : 11 ∣ 3 ^ v - 1 :=
        (dvd_pow_self 11 hpos.ne').trans ((Nat.ordProj_dvd d 11).trans hdvd)
      have h1 : 3 ^ v % 11 = 1 := by omega
      rw [oma_pmod 3 11 5 v (by norm_num) (by norm_num)] at h1
      have h5 : 5 ∣ v := by
        have : v % 5 = 0 ∨ v % 5 = 1 ∨ v % 5 = 2 ∨ v % 5 = 3 ∨ v % 5 = 4 := by omega
        rcases this with h | h | h | h | h <;> rw [h] at h1 <;> norm_num at h1
        omega
      have hb := oma_lte_bound 11 5 2 v (by decide) hv.ne' h5 (by norm_num)
        (by
          rw [show (3 ^ 5 - 1 : ℕ) = 11 ^ 2 * 2 by norm_num,
            padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
            padicValNat.eq_zero_of_not_dvd (by norm_num)])
        (by norm_num) (by norm_num)
      have hle : d.factorization 11 ≤ padicValNat 11 (3 ^ v - 1) :=
        (padicValNat_dvd_iff_le hv1).mp ((Nat.ordProj_dvd d 11).trans hdvd)
      calc 11 ^ d.factorization 11 ∣ 11 ^ (2 + padicValNat 11 v) := pow_dvd_pow 11 (by omega)
        _ = 121 * 11 ^ padicValNat 11 v := by rw [pow_add]; norm_num
        _ ∣ 121 * v := Nat.mul_dvd_mul_left 121 pow_padicValNat_dvd
  have hj : 13 ^ d.factorization 13 ∣ 13 * v := by
    rcases Nat.eq_zero_or_pos (d.factorization 13) with h0 | hpos
    · rw [h0, pow_zero]; exact one_dvd _
    · have h13d : 13 ∣ 3 ^ v - 1 :=
        (dvd_pow_self 13 hpos.ne').trans ((Nat.ordProj_dvd d 13).trans hdvd)
      have h1 : 3 ^ v % 13 = 1 := by omega
      rw [oma_pmod 3 13 3 v (by norm_num) (by norm_num)] at h1
      have h3' : 3 ∣ v := by
        have : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
        rcases this with h | h | h <;> rw [h] at h1 <;> norm_num at h1
        omega
      have hb := oma_lte_bound 13 3 1 v (by decide) hv.ne' h3' (by norm_num)
        (by
          rw [show (3 ^ 3 - 1 : ℕ) = 13 ^ 1 * 2 by norm_num,
            padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
            padicValNat.eq_zero_of_not_dvd (by norm_num)])
        (by norm_num) (by norm_num)
      have hle : d.factorization 13 ≤ padicValNat 13 (3 ^ v - 1) :=
        (padicValNat_dvd_iff_le hv1).mp ((Nat.ordProj_dvd d 13).trans hdvd)
      calc 13 ^ d.factorization 13 ∣ 13 ^ (1 + padicValNat 13 v) := pow_dvd_pow 13 (by omega)
        _ = 13 * 13 ^ padicValNat 13 v := by rw [pow_add]; norm_num
        _ ∣ 13 * v := Nat.mul_dvd_mul_left 13 pow_padicValNat_dvd
  have hcop : Nat.Coprime (11 ^ d.factorization 11) (13 ^ d.factorization 13) :=
    Nat.Coprime.pow _ _ (by norm_num)
  conv_lhs => rw [hdeq]
  exact hcop.mul_dvd_of_dvd_of_dvd
    (hi.trans (Dvd.intro 13 (by ring : 121 * v * 13 = 1573 * v)))
    (hj.trans (Dvd.intro 121 (by ring : 13 * v * 121 = 1573 * v)))
