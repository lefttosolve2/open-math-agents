import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R2
-- Unitary divisor product formula copied from the merged reduction Erdos1052.erdos_1052.R1.H2.R1 (by @adammcarter).

namespace OMA.FastOneUPN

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

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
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

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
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

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

end OMA.FastOneUPN


namespace OMA.PF3

private theorem zmod_ne_one {p c : ℕ} (h1 : 1 < c) (h2 : c < p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro heq
  have hdvd : p ∣ c - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), Nat.cast_one, heq, sub_self]
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem zmod_sq_step {q a b : ℕ} (h : (a * a) % q = b) :
    (((a : ℕ) : ZMod q) ^ 2) = ((b : ℕ) : ZMod q) := by
  rw [sq, ← Nat.cast_mul, ← ZMod.natCast_mod, h]

private theorem dvd_two_pow_add_one {d q : ℕ} (hq : 1 < q)
    (h : (2 : ZMod q) ^ d = ((q - 1 : ℕ) : ZMod q)) : q ∣ 2 ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, h]
  have h1 : (((q - 1 : ℕ) : ZMod q) + ((1 : ℕ) : ZMod q)) = ((q : ℕ) : ZMod q) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  simpa using h1.trans (ZMod.natCast_self q)

private theorem pow_add_dvd_of_mod {a d : ℕ} (hmod : a % (2 * d) = d) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  set m := a / (2 * d)
  have ha : a = d * (2 * m + 1) := by
    have hdm := Nat.div_add_mod a (2 * d)
    rw [hmod] at hdm
    change 2 * d * m + d = a at hdm
    linarith
  rw [ha, pow_mul]
  have h1 : 2 ^ d + 1 ∣ (2 ^ d) ^ (2 * m + 1) + 1 ^ (2 * m + 1) :=
    Odd.nat_add_dvd_pow_add_pow (2 ^ d) 1 ⟨m, rfl⟩
  simpa using h1

private theorem seed_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpos : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hprod := OMA.FastOneUPN.prod_eq_two_mul hn
  have h2dvd : 2 ∣ n := by
    have : 1 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; exact hpos
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr this
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  rw [Nat.factorization_def n Nat.prime_two, add_comm] at hd
  have heven : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 hpos.ne'
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 => by
      have := (Nat.dvd_add_right heven).mp h2; omega)).symm
  exact hcop.dvd_of_dvd_mul_left hd

private theorem simple_info {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hdvd : q ∣ n) :
    q ∈ n.primeFactors ∧ n.factorization q = 1 ∧ q + 1 ∣ 2 * n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdvd, hn0⟩
  have hpos : 0 < n.factorization q := hq.factorization_pos_of_dvd hn0 hdvd
  have hnsq : ¬ q ^ 2 ∣ n := fun hsq => hq3 ((hiff q).mp ⟨hq, hq2, hsq⟩)
  have hle1 : ¬ 2 ≤ n.factorization q := fun h => hnsq ((hq.pow_dvd_iff_le_factorization hn0).mpr h)
  have hfac1 : n.factorization q = 1 := by omega
  have hprod := OMA.FastOneUPN.prod_eq_two_mul hn
  have hd : q + 1 ∣ 2 * n := by
    rw [← hprod]
    have h1 := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
    rw [hfac1, pow_one, add_comm] at h1
    exact h1
  exact ⟨hmem, hfac1, hd⟩

private theorem step_dvd {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hqn : q ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ∣ q + 1) : r ∣ n := by
  have hq1 := (simple_info hn hiff hq hq2 hq3 hqn).2.2
  have hcop : Nat.Coprime r 2 := hr.coprime_iff_not_dvd.mpr
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  exact hcop.dvd_of_dvd_mul_left (hrq.trans hq1)

private theorem contra_sq {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hqn : q ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hsq : r ^ 2 ∣ q + 1) : False := by
  have hq1 := (simple_info hn hiff hq hq2 hq3 hqn).2.2
  have hcop : Nat.Coprime (r ^ 2) 2 := Nat.Coprime.pow_left 2
    (hr.coprime_iff_not_dvd.mpr (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)))
  have hr2n : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left (hsq.trans hq1)
  exact hr3 ((hiff r).mp ⟨hr, hr2, hr2n⟩)

private theorem contra_dup {n q1 q2 r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hq1 : q1.Prime) (hq1_2 : q1 ≠ 2) (hq1_3 : q1 ≠ 3) (hq1n : q1 ∣ n)
    (hq2 : q2.Prime) (hq2_2 : q2 ≠ 2) (hq2_3 : q2 ≠ 3) (hq2n : q2 ∣ n)
    (hne : q1 ≠ q2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd1 : r ∣ q1 + 1) (hd2 : r ∣ q2 + 1) : False := by
  have hi1 := simple_info hn hiff hq1 hq1_2 hq1_3 hq1n
  have hi2 := simple_info hn hiff hq2 hq2_2 hq2_3 hq2n
  have hprod := OMA.FastOneUPN.prod_eq_two_mul hn
  have hsub : ({q1, q2} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi1.1
    · exact hi2.1
  have hpdvd : (q1 + 1) * (q2 + 1) ∣ 2 * n := by
    rw [← hprod]
    have h1 := Finset.prod_dvd_prod_of_subset ({q1, q2} : Finset ℕ) n.primeFactors
      (fun p => 1 + p ^ n.factorization p) hsub
    rw [Finset.prod_pair hne, hi1.2.1, hi2.2.1, pow_one, pow_one, add_comm 1 q1, add_comm 1 q2] at h1
    exact h1
  have hr2_2n : r ^ 2 ∣ 2 * n := by
    have hsq : r ^ 2 ∣ (q1 + 1) * (q2 + 1) := by rw [sq]; exact mul_dvd_mul hd1 hd2
    exact hsq.trans hpdvd
  have hcop : Nat.Coprime (r ^ 2) 2 := Nat.Coprime.pow_left 2
    (hr.coprime_iff_not_dvd.mpr (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)))
  exact hr3 ((hiff r).mp ⟨hr, hr2, hcop.dvd_of_dvd_mul_left hr2_2n⟩)

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_263 : Nat.Prime 263 := by norm_num

private theorem prime_46179488366593 : Nat.Prime 46179488366593 := by
  refine lucas_primality 46179488366593 (11 : ZMod 46179488366593) ?_ (fun q hq hd => ?_)
  · rw [show 46179488366593 - 1 = 46179488366592 from by norm_num]
    reduce_mod_char
  · have e : 46179488366593 - 1 = [2 ^ 41, 3 ^ 1, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 2 = 23089744183296 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 23089744183296 = ((46179488366592 : ℕ) : ZMod 46179488366593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 3 = 15393162788864 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 15393162788864 = ((14020222384135 : ℕ) : ZMod 46179488366593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 7 = 6597069766656 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 6597069766656 = ((31432408609832 : ℕ) : ZMod 46179488366593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

private theorem dvd_F39 : 46179488366593 ∣ 2 ^ 2 ^ 39 + 1 := by
  apply dvd_two_pow_add_one (by norm_num)
  have s0 : (2 : ZMod 46179488366593) ^ 2 ^ 0 = ((2 : ℕ) : ZMod 46179488366593) := by norm_num
  have s1 : (2 : ZMod 46179488366593) ^ 2 ^ 1 = ((4 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s0]
    exact zmod_sq_step (by norm_num)
  have s2 : (2 : ZMod 46179488366593) ^ 2 ^ 2 = ((16 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s1]
    exact zmod_sq_step (by norm_num)
  have s3 : (2 : ZMod 46179488366593) ^ 2 ^ 3 = ((256 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s2]
    exact zmod_sq_step (by norm_num)
  have s4 : (2 : ZMod 46179488366593) ^ 2 ^ 4 = ((65536 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s3]
    exact zmod_sq_step (by norm_num)
  have s5 : (2 : ZMod 46179488366593) ^ 2 ^ 5 = ((4294967296 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s4]
    exact zmod_sq_step (by norm_num)
  have s6 : (2 : ZMod 46179488366593) ^ 2 ^ 6 = ((24189255411615 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s5]
    exact zmod_sq_step (by norm_num)
  have s7 : (2 : ZMod 46179488366593) ^ 2 ^ 7 = ((16076306067800 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s6]
    exact zmod_sq_step (by norm_num)
  have s8 : (2 : ZMod 46179488366593) ^ 2 ^ 8 = ((33922102573782 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s7]
    exact zmod_sq_step (by norm_num)
  have s9 : (2 : ZMod 46179488366593) ^ 2 ^ 9 = ((12407247998604 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s8]
    exact zmod_sq_step (by norm_num)
  have s10 : (2 : ZMod 46179488366593) ^ 2 ^ 10 = ((43643020783623 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s9]
    exact zmod_sq_step (by norm_num)
  have s11 : (2 : ZMod 46179488366593) ^ 2 ^ 11 = ((26082429835325 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s10]
    exact zmod_sq_step (by norm_num)
  have s12 : (2 : ZMod 46179488366593) ^ 2 ^ 12 = ((33920043846503 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s11]
    exact zmod_sq_step (by norm_num)
  have s13 : (2 : ZMod 46179488366593) ^ 2 ^ 13 = ((14420268820240 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s12]
    exact zmod_sq_step (by norm_num)
  have s14 : (2 : ZMod 46179488366593) ^ 2 ^ 14 = ((29759709845312 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s13]
    exact zmod_sq_step (by norm_num)
  have s15 : (2 : ZMod 46179488366593) ^ 2 ^ 15 = ((18584939129939 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s14]
    exact zmod_sq_step (by norm_num)
  have s16 : (2 : ZMod 46179488366593) ^ 2 ^ 16 = ((43003483782906 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s15]
    exact zmod_sq_step (by norm_num)
  have s17 : (2 : ZMod 46179488366593) ^ 2 ^ 17 = ((12296445842333 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s16]
    exact zmod_sq_step (by norm_num)
  have s18 : (2 : ZMod 46179488366593) ^ 2 ^ 18 = ((4083526170261 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s17]
    exact zmod_sq_step (by norm_num)
  have s19 : (2 : ZMod 46179488366593) ^ 2 ^ 19 = ((8964053667787 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s18]
    exact zmod_sq_step (by norm_num)
  have s20 : (2 : ZMod 46179488366593) ^ 2 ^ 20 = ((45840580781774 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s19]
    exact zmod_sq_step (by norm_num)
  have s21 : (2 : ZMod 46179488366593) ^ 2 ^ 21 = ((24618353990046 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s20]
    exact zmod_sq_step (by norm_num)
  have s22 : (2 : ZMod 46179488366593) ^ 2 ^ 22 = ((26394528855115 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s21]
    exact zmod_sq_step (by norm_num)
  have s23 : (2 : ZMod 46179488366593) ^ 2 ^ 23 = ((15974775408033 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s22]
    exact zmod_sq_step (by norm_num)
  have s24 : (2 : ZMod 46179488366593) ^ 2 ^ 24 = ((4268762501562 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s23]
    exact zmod_sq_step (by norm_num)
  have s25 : (2 : ZMod 46179488366593) ^ 2 ^ 25 = ((6370128346161 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s24]
    exact zmod_sq_step (by norm_num)
  have s26 : (2 : ZMod 46179488366593) ^ 2 ^ 26 = ((3959354400238 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s25]
    exact zmod_sq_step (by norm_num)
  have s27 : (2 : ZMod 46179488366593) ^ 2 ^ 27 = ((19323171221951 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s26]
    exact zmod_sq_step (by norm_num)
  have s28 : (2 : ZMod 46179488366593) ^ 2 ^ 28 = ((38353574019963 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s27]
    exact zmod_sq_step (by norm_num)
  have s29 : (2 : ZMod 46179488366593) ^ 2 ^ 29 = ((6694621938276 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s28]
    exact zmod_sq_step (by norm_num)
  have s30 : (2 : ZMod 46179488366593) ^ 2 ^ 30 = ((35969968943266 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s29]
    exact zmod_sq_step (by norm_num)
  have s31 : (2 : ZMod 46179488366593) ^ 2 ^ 31 = ((29623620067852 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s30]
    exact zmod_sq_step (by norm_num)
  have s32 : (2 : ZMod 46179488366593) ^ 2 ^ 32 = ((6361985867857 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s31]
    exact zmod_sq_step (by norm_num)
  have s33 : (2 : ZMod 46179488366593) ^ 2 ^ 33 = ((23910275205453 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s32]
    exact zmod_sq_step (by norm_num)
  have s34 : (2 : ZMod 46179488366593) ^ 2 ^ 34 = ((25433927423930 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s33]
    exact zmod_sq_step (by norm_num)
  have s35 : (2 : ZMod 46179488366593) ^ 2 ^ 35 = ((31057378126373 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s34]
    exact zmod_sq_step (by norm_num)
  have s36 : (2 : ZMod 46179488366593) ^ 2 ^ 36 = ((24689038998232 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s35]
    exact zmod_sq_step (by norm_num)
  have s37 : (2 : ZMod 46179488366593) ^ 2 ^ 37 = ((30041667640666 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s36]
    exact zmod_sq_step (by norm_num)
  have s38 : (2 : ZMod 46179488366593) ^ 2 ^ 38 = ((33713464306378 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s37]
    exact zmod_sq_step (by norm_num)
  have s39 : (2 : ZMod 46179488366593) ^ 2 ^ 39 = ((46179488366592 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s38]
    exact zmod_sq_step (by norm_num)
  exact s39

theorem kill_F39 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 2 ^ 40 = 2 ^ 39) : False := by
  have hpos : 0 < padicValNat 2 n := by omega
  have hmod' : padicValNat 2 n % (2 * 2 ^ 39) = 2 ^ 39 := by
    simpa [show 2 * 2 ^ 39 = 2 ^ 40 from by norm_num] using hmod
  have hseed : 2 ^ 2 ^ 39 + 1 ∣ n := (pow_add_dvd_of_mod hmod').trans (seed_dvd hn hpos)
  have hd_F : 46179488366593 ∣ n := dvd_F39.trans hseed
  have hd_263 : 263 ∣ n := step_dvd hn hiff prime_46179488366593 (by norm_num) (by norm_num) hd_F prime_263 (by norm_num) (by norm_num)
  exact contra_dup hn hiff prime_46179488366593 (by norm_num) (by norm_num) hd_F prime_263 (by norm_num) (by norm_num) hd_263 (by norm_num) prime_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end OMA.PF3


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2.H1 :=
  fun n hn hiff _ hmod => OMA.PF3.kill_F39 hn hiff hmod
