import OMAReductions.R_oeis_a242345_R1
import Mathlib

namespace OeisA242345R1H1
private def maskB : ℕ := 585619824295159980
private def primB : ℕ := 1922760350154212639070

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 59 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma isPrime_small_le : (List.range 60).all (fun n => isPrime_small n == decide n.Prime) = true := by
  decide +kernel

private lemma primB_eq : primB = ∏ p ∈ (Finset.range 60).filter Nat.Prime, p := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 59) : p ∣ primB := by
  rw [primB_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrime_small_iff (n : ℕ) (hn : n ≤ 3720) : isPrime_small n = true ↔ n.Prime := by
  by_cases hle : n ≤ 59
  · have h := List.all_eq_true.mp isPrime_small_le n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at h
    rw [h, decide_eq_true_eq]
  · simp only [isPrime_small, hle, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmp : n.minFac.Prime := Nat.minFac_prime hne1
      have hmd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmle : n.minFac ≤ 59 := by
        by_contra hgt
        have hnext : 61 ≤ n.minFac := by
          have hgap : (List.range 1).all (fun k => !decide (60 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 60) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 60 + (n.minFac - 60) = n.minFac by omega] at hk
          exact hk hmp
        nlinarith
      have hdp : n.minFac ∣ primB := primB_dvd_of_prime _ hmp hmle
      have hdg : n.minFac ∣ Nat.gcd n primB := Nat.dvd_gcd hmd hdp
      rw [hgcd] at hdg
      exact hmp.ne_one (Nat.eq_one_of_dvd_one hdg)
    · intro hp
      rw [primB_eq]
      exact Nat.Coprime.prod_right fun q hq => by
        have hq' := Finset.mem_filter.mp hq
        have hql : q < 60 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)

private def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, a, e, m =>
    if e == 0 then 1
    else
      let h := powMod fuel a (e / 2) m
      let sq := (h * h) % m
      if e % 2 == 0 then sq else (sq * a) % m

private lemma powMod_spec : ∀ fuel a e m, e < 2 ^ fuel → 1 < m → powMod fuel a e m = a ^ e % m
  | 0, a, e, m, he, hm => by
    have : e = 0 := by omega
    subst this; simp [powMod, Nat.mod_eq_of_lt hm]
  | fuel + 1, a, e, m, he, hm => by
    unfold powMod
    split_ifs with he0 hev
    · simp only [beq_iff_eq] at he0; subst he0; simp [Nat.mod_eq_of_lt hm]
    · simp only [beq_iff_eq] at hev
      have h2p : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hsub := powMod_spec fuel a (e / 2) m (by omega) hm
      rw [hsub]; dsimp only
      rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
    · simp only [beq_iff_eq] at hev
      have h2p : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hsub := powMod_spec fuel a (e / 2) m (by omega) hm
      rw [hsub]; dsimp only
      have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (e / 2 + e / 2) % m := by
        rw [← Nat.mul_mod, ← pow_add]
      rw [hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

private def checkPFs : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | _ + 1, _, _, 0 => true
  | _ + 1, _, _, 1 => true
  | fuel + 1, g, p, m =>
    let r := m.minFac
    (powMod 12 g ((p - 1) / r) p != 1) && checkPFs fuel g p (m / r)

private lemma checkPFs_spec : ∀ fuel g p m, 0 < m → m < 2 ^ fuel → 1 < p → p - 1 < 2 ^ 12 →
    checkPFs fuel g p m = true →
    ∀ r, r.Prime → r ∣ m → g ^ ((p - 1) / r) % p ≠ 1
  | 0, _, _, m, hpos, hm, _, _, _, _, _, _ => by simp at hm; omega
  | _ + 1, _, _, 0, hpos, _, _, _, _, _, _, _ => by omega
  | _ + 1, _, _, 1, _, _, _, _, _, r, hr, hd => absurd (Nat.eq_one_of_dvd_one hd) hr.ne_one
  | fuel + 1, g, p, m + 2, _, hm, hp, hlt, hc, r, hr, hd => by
    simp only [checkPFs, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    set n := m + 2
    set q := n.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ n := Nat.minFac_dvd n
    have hnq : q * (n / q) = n := Nat.mul_div_cancel' hqd
    have hqpos : 0 < n / q := by
      match h0 : n / q with
      | 0 => rw [h0, mul_zero] at hnq; omega
      | _ + 1 => exact Nat.succ_pos _
    by_cases hrq : r = q
    · subst hrq
      have hpm := powMod_spec 12 g ((p - 1) / q) p (lt_of_le_of_lt (Nat.div_le_self _ _) hlt) hp
      rw [← hpm]; exact hc.1
    · have hnd : ¬ r ∣ q := fun h => hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)
      have hcop : Nat.Coprime r q := hr.coprime_iff_not_dvd.mpr hnd
      have hrd : r ∣ n / q := hcop.dvd_of_dvd_mul_left (by rwa [hnq])
      have hqlt : n / q < 2 ^ fuel := by
        have hq2 : 2 ≤ q := hq.two_le
        have : 2 * (n / q) ≤ q * (n / q) := Nat.mul_le_mul_right _ hq2
        have h2p : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      exact checkPFs_spec fuel g p (n / q) hqpos hqlt hp hlt hc.2 r hr hrd

private lemma orderOf_eq_sub_one (g p : ℕ) (hp : p.Prime) (hp_lt : p - 1 < 2 ^ 12)
    (hgnz : g % p ≠ 0) (hc : checkPFs 12 g p (p - 1) = true) :
    orderOf (g : ZMod p) = p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hg0 : (g : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ g := (ZMod.natCast_eq_zero_iff g p).mp h0
    exact hgnz (Nat.mod_eq_zero_of_dvd hd)
  have hflt : ((g : ZMod p)) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hg0
  have hdvd : orderOf (g : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hflt
  by_contra hne
  have hp2 : 2 ≤ p := hp.two_le
  have hle : orderOf (g : ZMod p) ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  set d := (p - 1) / orderOf (g : ZMod p)
  have hd_mul : orderOf (g : ZMod p) * d = p - 1 := Nat.mul_div_cancel' hdvd
  have hd1 : 1 < d := by
    match hd0 : d with
    | 0 => rw [mul_zero] at hd_mul; omega
    | 1 => rw [mul_one] at hd_mul; exact absurd hd_mul hne
    | _ + 2 => omega
  set r := d.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ d := Nat.minFac_dvd d
  have hrp : r ∣ p - 1 := dvd_trans hrd ⟨orderOf (g : ZMod p), by rw [mul_comm]; exact hd_mul.symm⟩
  have hord_div : orderOf (g : ZMod p) ∣ (p - 1) / r := by
    obtain ⟨t, ht⟩ := hrd
    have hmul : p - 1 = r * (orderOf (g : ZMod p) * t) := by rw [← hd_mul, ht]; ring
    have heq : (p - 1) / r = orderOf (g : ZMod p) * t := by rw [hmul, Nat.mul_div_cancel_left _ hr.pos]
    exact ⟨t, heq⟩
  have hpow1 : ((g : ZMod p)) ^ ((p - 1) / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_div
  have hcast : ((g ^ ((p - 1) / r) : ℕ) : ZMod p) = (1 : ℕ) := by simpa [Nat.cast_pow] using hpow1
  have hmod1 : g ^ ((p - 1) / r) % p = 1 := by
    by_cases hz : g ^ ((p - 1) / r) = 0
    · rw [hz] at hcast; simp at hcast
    · have hsub : ((g ^ ((p - 1) / r) - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub (by omega), hcast]; simp
      have hpd := (ZMod.natCast_eq_zero_iff _ p).mp hsub
      obtain ⟨k, hk⟩ := hpd
      have hge1 : 1 ≤ g ^ ((p - 1) / r) := by omega
      have hge : g ^ ((p - 1) / r) = p * k + 1 := by omega
      rw [hge, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt]
  exact checkPFs_spec 12 g p (p - 1) (by omega) hp_lt hp.one_lt hp_lt hc r hr hrp hmod1


private def qArr : Array ℕ := #[0, 0, 0, 2, 0, 2, 0, 3, 0, 0, 0, 2, 0, 2, 0, 0, 0, 3, 0, 2, 0, 0, 0, 19, 0, 0, 0, 0, 0, 2, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 0, 11, 0, 3, 0, 0, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 67, 0, 31, 0, 0, 0, 0, 0, 59, 0, 0, 0, 2, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 71, 0, 0, 0, 2, 0, 53, 0, 0, 0, 2, 0, 47, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 71, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 2, 0, 0, 0, 13, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 41, 0, 0, 0, 2, 0, 97, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 29, 0, 0, 0, 3, 0, 0, 0, 0, 0, 13, 0, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 2, 0, 43, 0, 0, 0, 0, 0, 11, 0, 0, 0, 13, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 17, 0, 17, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 19, 0, 0, 0, 0, 0, 23, 0, 0, 0, 2, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 61, 0, 0, 0, 2, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 29, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 19, 0, 17, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 23, 0, 41, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53, 0, 19, 0, 0, 0, 19, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 2, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 19, 0, 0, 0, 59, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 2, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 101, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 2, 0, 0, 0, 83, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 23, 0, 2, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 59, 0, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 103, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 101, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 73, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 103, 0, 0, 0, 0, 0, 0, 0, 0, 0, 71, 0, 11, 0, 0, 0, 0, 0, 53, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 31, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 2, 0, 19, 0, 0, 0, 3, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 2, 0, 223, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 29, 0, 0, 0, 2, 0, 0, 0, 0, 0, 13, 0, 2, 0, 0, 0, 0, 0, 113, 0, 0, 0, 2, 0, 107, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 151, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 2, 0, 29, 0, 0, 0, 3, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 67, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 2, 0, 0, 0, 19, 0, 29, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 89, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 101, 0, 0, 0, 0, 0, 19, 0, 29, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 151, 0, 0, 0, 0, 0, 139, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 101, 0, 0, 0, 2, 0, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 41, 0, 41, 0, 0, 0, 2, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 53, 0, 0, 0, 2, 0, 17, 0]

private def okP (p : ℕ) : Bool :=
  if p ≤ 2 || !isPrime_small p then true
  else
    let q := qArr[p]!
    let g2 := (powMod 12 2 q p + p - q % p) % p
    decide (q < p) && isPrime_small q && (q % p != 0) &&
    checkPFs 12 q p (p - 1) &&
    (g2 % p != 0) && checkPFs 12 g2 p (p - 1)

private lemma c0 : (List.range 1000).all okP = true := by decide +kernel
private lemma c1 : (List.range 1001).all (fun j => okP (1000 + j)) = true := by decide +kernel

private lemma okAll (p : ℕ) (hp : p ≤ 2000) : okP p = true := by
  by_cases h0 : p < 1000
  · exact List.all_eq_true.mp c0 p (List.mem_range.mpr h0)
  · have := List.all_eq_true.mp c1 (p - 1000) (List.mem_range.mpr (by omega))
    rwa [show 1000 + (p - 1000) = p by omega] at this

private lemma cast_two_pow_sub (q p : ℕ) (hp : 1 < p) (hq : q < 2 ^ 12) :
    (((2 ^ q - q : ℕ) : ZMod p)) = (((powMod 12 2 q p + p - q % p) % p : ℕ) : ZMod p) := by
  have hle : q ≤ 2 ^ q := Nat.le_of_lt Nat.lt_two_pow_self
  have hpm : powMod 12 2 q p = 2 ^ q % p := powMod_spec 12 2 q p hq hp
  rw [hpm]
  have hqmod : q % p < p := Nat.mod_lt q (by omega)
  rw [ZMod.natCast_mod]
  rw [Nat.cast_sub hle, Nat.cast_sub (by omega)]
  rw [Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self, add_zero]

end OeisA242345R1H1

theorem OMA.solution : OMA.R_oeis_a242345_R1.H1 := by
  intro p hp hp2 hle
  have h := OeisA242345R1H1.okAll p hle
  unfold OeisA242345R1H1.okP at h
  have c1 : decide (p ≤ 2) = false := decide_eq_false (by omega)
  have c2 : OeisA242345R1H1.isPrime_small p = true := (OeisA242345R1H1.isPrime_small_iff p (by omega)).mpr hp
  simp only [c1, c2, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hqp, hqpr⟩, hqnz⟩, hc1⟩, hg2nz⟩, hc2⟩
  set q := OeisA242345R1H1.qArr[p]!
  refine ⟨q, (OeisA242345R1H1.isPrime_small_iff q (by omega)).mp hqpr, hqp, ?_, ?_⟩
  · exact OeisA242345R1H1.orderOf_eq_sub_one q p hp (by omega) hqnz hc1
  · unfold OMA.S_oeis_a242345.IsPrimitiveRootMod
    rw [OeisA242345R1H1.cast_two_pow_sub q p hp.one_lt (by omega)]
    exact OeisA242345R1H1.orderOf_eq_sub_one _ p hp (by omega) hg2nz hc2
