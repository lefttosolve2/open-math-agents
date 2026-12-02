import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1_H2_R2.H3 := by
  intro n hn ha1
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha1, hn0⟩
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  set a := n.factorization 2
  set E := n.primeFactors.erase 2
  have hbal : (1 + 2 ^ a) * ∏ p ∈ E, (1 + p ^ n.factorization p) =
      2 ^ (a + 1) * ∏ p ∈ E, p ^ n.factorization p := by
    have hL : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        (1 + 2 ^ a) * ∏ p ∈ E, (1 + p ^ n.factorization p) :=
      (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem).symm
    have hR : n = 2 ^ a * ∏ p ∈ E, p ^ n.factorization p :=
      hself.symm.trans (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem).symm
    calc (1 + 2 ^ a) * ∏ p ∈ E, (1 + p ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := hL.symm
      _ = 2 * n := hprod
      _ = 2 * (2 ^ a * ∏ p ∈ E, p ^ n.factorization p) := congrArg (2 * ·) hR
      _ = 2 ^ (a + 1) * ∏ p ∈ E, p ^ n.factorization p := by rw [pow_succ]; ring
  have hE_odd : ∀ p ∈ E, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), (Finset.mem_erase.mp hp).1⟩
  have h1a : 1 + 2 ^ a ≠ 0 := by positivity
  have hL0 : (∏ p ∈ E, (1 + p ^ n.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have h2a0 : 2 ^ (a + 1) ≠ 0 := pow_ne_zero _ (by decide)
  have hR0 : (∏ p ∈ E, p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hE_odd p hp).1.ne_zero
  have hferm : ∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ a →
      2 ^ (a.factorization 2 + 1) ∣ q - 1 ∧ q ∈ E := by
    intro q hq hqd
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      have h21 : 2 ∣ 1 := (Nat.dvd_add_left h2pow).mp hqd
      omega
    have hqE : q ∈ E := by
      have hprod' : q ∣ 2 ^ (a + 1) * ∏ p ∈ E, p ^ n.factorization p := by
        rw [← hbal]; exact dvd_mul_of_dvd_left hqd _
      have hcop : Nat.Coprime q (2 ^ (a + 1)) :=
        ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_right (a + 1)
      obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp (hcop.dvd_of_dvd_mul_left hprod')
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq (hE_odd p hp).1).mp (hq.dvd_of_dvd_pow hqp)
      exact heq ▸ hp
    have hord_dvd_q : 2 ^ (a.factorization 2 + 1) ∣ q - 1 := by
      haveI : Fact q.Prime := ⟨hq⟩
      set s := a.factorization 2
      set u := ordCompl[2] a
      have hau : 2 ^ s * u = a := Nat.ordProj_mul_ordCompl_eq_self a 2
      have h2a_zero : (1 : ZMod q) + (2 : ZMod q) ^ a = 0 := by
        have h0 : ((1 + 2 ^ a : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
        push_cast at h0; exact h0
      have h2a_neg : (2 : ZMod q) ^ a = -1 := by linear_combination h2a_zero
      set x : ZMod q := (2 : ZMod q) ^ u
      have hx_neg : x ^ (2 ^ s) = -1 := by
        dsimp [x]; rw [← pow_mul, mul_comm u (2 ^ s), hau]; exact h2a_neg
      have hx_one : x ^ (2 ^ (s + 1)) = 1 := by
        rw [pow_succ, pow_mul, hx_neg]; norm_num
      have h2ne0 : (2 : ZMod q) ≠ 0 := by
        intro h2z
        have hq_2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
        exact hq2 (le_antisymm (Nat.le_of_dvd (by decide) hq_2) hq.two_le)
      have hneg_ne : (-1 : ZMod q) ≠ 1 := fun h => h2ne0 (by linear_combination -h)
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hx_one)
      have hk_eq_s1 : k = s + 1 := by
        by_contra hne
        have hdvds : orderOf x ∣ 2 ^ s := hk_eq ▸ Nat.pow_dvd_pow 2 (by omega)
        exact hneg_ne (hx_neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hdvds))
      have hord_q : orderOf x ∣ q - 1 :=
        orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (pow_ne_zero u h2ne0))
      rw [hk_eq, hk_eq_s1] at hord_q
      exact hord_q
    exact ⟨hord_dvd_q, hqE⟩
  have hmod3 : (E.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card +
      (1 + 2 ^ a).factorization 3 ≤ n.factorization 3 := by
    have hfac := congrArg (fun x => x.factorization 3) hbal
    rw [Nat.factorization_mul h1a hL0, Nat.factorization_mul h2a0 hR0,
        Finsupp.add_apply, Finsupp.add_apply] at hfac
    have hv2a : (2 ^ (a + 1)).factorization 3 = 0 := by
      rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply, if_neg (by decide)]
    have hvL : (∏ p ∈ E, (1 + p ^ n.factorization p)).factorization 3 =
        ∑ p ∈ E, (1 + p ^ n.factorization p).factorization 3 := by
      rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
    have hvR : (∏ p ∈ E, p ^ n.factorization p).factorization 3 = n.factorization 3 := by
      rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hE_odd p hp).1.ne_zero),
          Finsupp.finsetSum_apply]
      have hcong : ∑ p ∈ E, (p ^ n.factorization p).factorization 3 =
          ∑ p ∈ E, if p = 3 then n.factorization p else 0 :=
        Finset.sum_congr rfl fun p hp => by rw [(hE_odd p hp).1.factorization_pow, Finsupp.single_apply]
      rw [hcong, Finset.sum_ite_eq']
      split_ifs with h3E
      · rfl
      · symm
        apply Nat.factorization_eq_zero_of_not_dvd
        intro h3n
        exact h3E (Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩⟩)
    rw [hv2a, hvL, hvR, zero_add] at hfac
    set S3 := E.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    have hsum_ge : S3.card ≤ ∑ p ∈ E, (1 + p ^ n.factorization p).factorization 3 := by
      calc S3.card = ∑ _p ∈ S3, 1 := by simp
        _ ≤ ∑ p ∈ S3, (1 + p ^ n.factorization p).factorization 3 := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨_, hp3, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hp
          have hmod_all : ∀ t : ℕ, p ^ (2 * t + 1) % 3 = 2 := by
            intro t
            induction t with
            | zero => simp [hp3]
            | succ m ih =>
              rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
              have hp2 : p ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp3]
              rw [hp2]
          have hmod := hmod_all k
          have h3d : 3 ∣ 1 + p ^ n.factorization p := by rw [hk]; exact Nat.dvd_of_mod_eq_zero (by omega)
          exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp h3d
        _ ≤ ∑ p ∈ E, (1 + p ^ n.factorization p).factorization 3 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  exact ⟨hferm, hmod3⟩
