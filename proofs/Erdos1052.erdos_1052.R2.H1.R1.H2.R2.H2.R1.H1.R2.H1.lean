import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H1.R2.H1
-- Credit: @BobAlex1234

namespace UnitaryBalance

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

end UnitaryBalance

open UnitaryBalance

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R2.H1 := by
  intro n h
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  by_cases ha0 : padicValNat 2 n = 0
  · exfalso
    have h2not : 2 ∉ n.primeFactors := by
      intro h2
      have hd : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2
      have : 0 < padicValNat 2 n := (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hn0).mp
        (by simpa [Nat.pow_one] using hd)
      omega
    have hterms : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := by
      intro p hp; omega
    have hsum := Nat.factorization_prod_apply (p := 2) hterms
    rw [hprod] at hsum
    have hright : (2 * n).factorization 2 = 1 := by
      have hmul := Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0
      have happ : (2 * n).factorization 2 = Nat.factorization 2 2 + n.factorization 2 := by
        simpa [Finsupp.add_apply] using congrArg (fun f : ℕ →₀ ℕ => f 2) hmul
      rw [happ, Nat.Prime.factorization_self Nat.prime_two, hfac, ha0]
    rw [hright] at hsum
    have hge : ∀ p ∈ n.primeFactors, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := by
        intro heq
        exact h2not (heq ▸ hp)
      have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hne2).pow
      have heven : Even (1 + p ^ n.factorization p) := Odd.add_odd odd_one hodd
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (even_iff_two_dvd.mp heven)
    by_cases h1 : n = 1
    · simp [h1] at hprod
    · have hcard : 2 ≤ n.primeFactors.card ∨ n.primeFactors.card = 1 := by
        have hne := Nat.nonempty_primeFactors.mpr (by omega)
        have : 0 < n.primeFactors.card := Finset.card_pos.mpr hne
        omega
      rcases hcard with htwo | hone
      · have hle : n.primeFactors.card ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum hge
        rw [hsum] at hle
        omega
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hone
        have hn_pow : n = p ^ n.factorization p := by
          have hself := eq_ppart_of_mem_udiv (self_mem_udiv hn0)
          simpa [hp] using hself
        rw [hp, Finset.prod_singleton, ← hn_pow] at hprod
        omega
  · have ha : 0 < padicValNat 2 n := Nat.pos_of_ne_zero ha0
    let a := padicValNat 2 n
    let s := n / 2 ^ a
    have h2mem : 2 ∈ n.primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn0⟩
      have : 2 ^ 1 ∣ n := (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hn0).mpr (by simpa [a] using ha)
      simpa [Nat.pow_one] using this
    have hsplit := Finset.mul_prod_erase (fun p => 1 + p ^ n.factorization p) h2mem
    have h2fac : 1 + 2 ^ n.factorization 2 = 1 + 2 ^ a := by simp [a, hfac]
    have hs0 : s ≠ 0 := by
      intro h0
      have : n = 0 := by
        have hmul := Nat.ordProj_mul_ordCompl_eq_self n 2
        simp [Nat.ordProj, Nat.ordCompl, hfac, a, s, h0] at hmul
        exact hmul
      omega
    have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) := by
      have hodd : ¬ 2 ∣ 1 + 2 ^ a := by
        intro hd
        have hpow : 2 ∣ 2 ^ a := Nat.dvd_pow_self 2 (by omega : a ≠ 0)
        have : 2 ∣ 1 := by
          have hsub : 2 ∣ (1 + 2 ^ a) - 2 ^ a := Nat.dvd_sub hd hpow
          simpa [Nat.add_sub_cancel] using hsub
        exact Nat.prime_two.not_dvd_one this
      exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left (a + 1)).symm
    have hdvd : 1 + 2 ^ a ∣ 2 ^ (a + 1) * s := by
      have hmuln : 2 ^ a * s = n := by
        have hself := Nat.ordProj_mul_ordCompl_eq_self n 2
        simpa [Nat.ordProj, Nat.ordCompl, hfac, a, s] using hself
      have : (1 + 2 ^ a) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 ^ (a + 1) * s := by
        calc
          (1 + 2 ^ a) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
              = (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
                rw [hfac]
          _ = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
                simpa [h2fac] using hsplit.symm
          _ = 2 * n := hprod
          _ = 2 * (2 ^ a * s) := by rw [hmuln]
          _ = 2 ^ (a + 1) * s := by rw [Nat.pow_succ, Nat.mul_assoc]
      exact ⟨_, this⟩
    have hdiv : 1 + 2 ^ a ∣ s := hcop.dvd_mul_left.mp hdvd
    exact ⟨ha, hdiv⟩
