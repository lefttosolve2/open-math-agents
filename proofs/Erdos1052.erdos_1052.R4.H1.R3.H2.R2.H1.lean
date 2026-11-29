import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2
import Mathlib

-- The odd-prime valuation and largest-prime-factor lemmas are adapted from
-- the R5.H1 proof by @Hankyone, following @JamesSlash and @sebastianbachmaier.
open Polynomial

namespace OMA.ThreePrimitive

/-- The largest prime factor of `n` (`0` when there is none). -/
def maxPF (n : ℕ) : ℕ := n.primeFactors.sup id

lemma maxPF_mem {n : ℕ} (h : 1 < n) : maxPF n ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 h
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  rw [maxPF, hx']
  exact hx

lemma prime_maxPF (n : ℕ) (h : 1 < n) : (maxPF n).Prime :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).1

lemma maxPF_dvd {n : ℕ} (h : 1 < n) : maxPF n ∣ n :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).2.1

lemma le_maxPF {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) : p ≤ maxPF n :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)

lemma dvd_sub_one_of_orderOf {q d : ℕ} [Fact q.Prime] (h : orderOf (3 : ZMod q) = d)
    (hd : 0 < d) : d ∣ q - 1 := by
  have h1 : (3 : ZMod q) ^ d = 1 := by rw [← h]; exact pow_orderOf_eq_one 3
  rw [← h]
  apply ZMod.orderOf_dvd_card_sub_one
  intro h0
  rw [h0, zero_pow hd.ne'] at h1
  exact zero_ne_one h1

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  have := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  have : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ (maxPF n) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := by
    intro d hd hdN
    obtain ⟨hdn, hdmax, _⟩ := h d hd hdN
    exact le_antisymm (hqmax _ hd hdn) (hdmax _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]
    simp [hq.factorization_pow]
  rw [hNe, ← hf]
  calc q ^ N.factorization q ≤ q ^ e := Nat.pow_le_pow_right hq.pos hqe
    _ ≤ _ := Nat.pow_le_pow_left (le_maxPF hn.ne' hq hqn) e


lemma two_exception (n : ℕ) (hn : 3 ≤ n)
    (hd : (2 : ℤ) ∣ eval 3 (cyclotomic n ℤ)) :
    (∀ t, t.Prime → t ∣ n → t ≤ 2) ∧ ¬ ((2 : ℤ)^2 ∣ eval 3 (cyclotomic n ℤ)) := by
  obtain ⟨s, m, hm, hs⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 2 (by decide)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hs; omega
  have : NeZero (m : ZMod 2) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm⟩
  have hroot : IsRoot (cyclotomic (2^s*m) (ZMod 2)) (3 : ZMod 2) := by
    rw [← hs, IsRoot.def]
    have h := cyclotomic.eval_apply (3:ℤ) n (Int.castRingHom (ZMod 2))
    simp only [eq_intCast, Int.cast_ofNat] at h
    rwa [h, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hprim : IsPrimitiveRoot (3 : ZMod 2) m :=
    isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hroot
  have hm1 := hprim.eq_orderOf
  rw [show (3 : ZMod 2) = 1 by decide, orderOf_one] at hm1
  subst m
  simp only [mul_one] at hs
  subst n
  constructor
  · intro t ht htdiv
    exact (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two |>.mp (ht.dvd_of_dvd_pow htdiv)).le
  · cases s with
    | zero => norm_num at hn
    | succ k =>
      cases k with
      | zero => norm_num at hn
      | succ j =>
        rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          pow_one, eval_add, eval_one, eval_pow, eval_X]
        intro h
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (show (4:ℤ) ∣ _ from h)
        push_cast at hz
        rw [pow_succ' 2 j, pow_mul, show (3 : ZMod 4)^2 = 1 by decide, one_pow] at hz
        exact (by decide : (1 + 1 : ZMod 4) ≠ 0) hz

lemma zsigmondy (n : ℕ) (hn : 3 ≤ n) : ∃ q, q.Prime ∧ orderOf (3 : ZMod q) = n := by
  have hN1 : 1 < (eval (3:ℤ) (cyclotomic n ℤ)).natAbs := by
    have := sub_one_lt_natAbs_cyclotomic_eval (n := n) (q := 3) (by omega) (by norm_num)
    norm_num at this ⊢
    omega
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ (eval (3:ℤ) (cyclotomic n ℤ)).natAbs → q ∣ n := by
    intro q hq hqN
    by_contra hqn
    apply hcon q hq
    have := Fact.mk hq
    have : NeZero (n : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (3 : ZMod q) := by
      rw [IsRoot.def]
      have := cyclotomic.eval_apply (3:ℤ) n (Int.castRingHom (ZMod q))
      simp only [eq_intCast, Int.cast_ofNat] at this
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hqN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ q, q.Prime → q ∣ (eval (3:ℤ) (cyclotomic n ℤ)).natAbs →
      q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
        (eval (3:ℤ) (cyclotomic n ℤ)).natAbs.factorization q ≤ 1 := by
    intro q hq hqN
    have hqn := hall q hq hqN
    have hqΦ : (q:ℤ) ∣ eval (3:ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hqN
    obtain ⟨h1, h2⟩ : (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
        ¬ ((q:ℤ)^2 ∣ eval 3 (cyclotomic n ℤ)) := by
      by_cases h : q = 2
      · subst q
        exact two_exception n hn hqΦ
      · exact P_lemma 3 (by norm_num) n q (by omega) hq h hqn hqΦ
    refine ⟨hqn, h1, ?_⟩
    by_contra hf
    push Not at hf
    apply h2
    have : q ^ 2 ∣ (eval (3:ℤ) (cyclotomic n ℤ)).natAbs :=
      (hq.pow_dvd_iff_le_factorization (by omega)).2 hf
    exact Int.natCast_dvd.2 (by exact_mod_cast this)
  have hle := le_of_prime_factors _ n 1 hN1 (by omega) hP
  rw [pow_one] at hle
  have hr := prime_maxPF n (by omega)
  have ht := Nat.totient_dvd_of_dvd (maxPF_dvd (n := n) (by omega))
  rw [Nat.totient_prime hr] at ht
  have hφ := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < n)) ht
  have hp : maxPF n ≤ 2 ^ Nat.totient n := by
    have : Nat.totient n < 2 ^ Nat.totient n := Nat.lt_two_pow_self
    omega
  have hb := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n := n) (q := 3) (by omega) (by decide)
  exact (not_lt_of_ge (hp.trans' hle)) hb

lemma dvd_three_pow_add_one {q d k m : ℕ} (hq : q.Prime) (hd : 0 < d)
    (hord : orderOf (3 : ZMod q) = 2 * d) (hkm : k = d * m) (hm : Odd m) :
    q ∣ 3 ^ k + 1 := by
  have := Fact.mk hq
  have h1 : (3 : ZMod q) ^ d * (3 : ZMod q) ^ d = 1 := by
    rw [← pow_add, ← two_mul, ← hord]
    exact pow_orderOf_eq_one _
  have h2 : (3 : ZMod q) ^ d ≠ 1 := by
    intro h
    have h3 := orderOf_dvd_of_pow_eq_one h
    rw [hord] at h3
    have h4 := Nat.le_of_dvd hd h3
    omega
  have h3 : (3 : ZMod q) ^ d = -1 := by
    rcases mul_self_eq_one_iff.1 h1 with h | h
    · exact absurd h h2
    · exact h
  have h4 : (3 : ZMod q) ^ k = -1 := by
    rw [hkm, pow_mul, h3]
    exact hm.neg_one_pow
  have h5 : ((3 ^ k + 1 : ℕ) : ZMod q) = 0 := by
    push_cast
    rw [h4]
    exact neg_add_cancel 1
  exact (ZMod.natCast_eq_zero_iff _ _).1 h5

end OMA.ThreePrimitive

open OMA.ThreePrimitive in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2.H1 := by
  intro e he
  obtain ⟨q, hq, hord⟩ := zsigmondy (2 * e) (by omega)
  have := Fact.mk hq
  have hd := dvd_sub_one_of_orderOf hord (by omega)
  have := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q - 1) hd
  exact ⟨q, hq, by omega, dvd_three_pow_add_one hq (by omega) hord (mul_one e).symm odd_one⟩
