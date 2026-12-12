import OMAReductions.R_oeis_a064708_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace OMA.A064708ExponentClassification

open Finset

private lemma factors_lt {z q : ℕ} (hz : 1 < z) (hq : q.Prime) (hqo : Odd q) :
    (z - 1).primeFactors.card < (z ^ q - 1).primeFactors.card := by
  set S := ∑ i ∈ range q, z ^ i
  have hfac : S * (z - 1) = z ^ q - 1 := geom_sum_mul_of_one_le hz.le q
  have hS : q < S := by
    calc q = ∑ _ ∈ range q, 1 := by simp
      _ < S := sum_lt_sum (fun _ _ => Nat.pow_pos (by omega)) ⟨1, mem_range.mpr hq.one_lt, by simpa using hz⟩
  have hS0 : S ≠ 0 := by omega
  have hbase0 : z - 1 ≠ 0 := by omega
  have hout0 : z ^ q - 1 ≠ 0 := hfac ▸ mul_ne_zero hS0 hbase0
  have hnew : ∃ r, r.Prime ∧ r ∣ S ∧ ¬ r ∣ z - 1 := by
    by_contra! h
    have only_q {r : ℕ} (hr : r.Prime) (hrS : r ∣ S) : r = q := by
      have hsub : (r : ℤ) ∣ (z : ℤ) - 1 := by
        simpa [Int.natCast_sub hz.le] using Int.natCast_dvd_natCast.mpr (h r hr hrS)
      have hsum : (r : ℤ) ∣ ∑ i ∈ range q, (z : ℤ) ^ i * 1 ^ (q - 1 - i) := by
        simpa [S, Nat.cast_sum] using Int.natCast_dvd_natCast.mpr hrS
      exact (Nat.prime_dvd_prime_iff_eq hr hq).mp <| Int.natCast_dvd_natCast.mp <| by
        simpa using (dvd_geom_sum₂_iff_of_dvd_sub (n := q) hsub).mp hsum
    obtain ⟨r, hr, hrS⟩ := Nat.exists_prime_and_dvd (show S ≠ 1 by have := hq.one_lt; omega)
    have hqz : q ∣ z - 1 := only_q hr hrS ▸ h r hr hrS
    have hqnz : ¬ q ∣ z := fun hd => hq.not_dvd_one <| by
      simpa [show z - (z - 1) = 1 by omega] using Nat.dvd_sub hd hqz
    let _ : Fact q.Prime := ⟨hq⟩
    have hval := padicValNat.pow_sub_pow hqo (y := 1) hz hqz hqnz hq.ne_zero
    rw [one_pow, padicValNat.self hq.one_lt, ← hfac, padicValNat.mul hS0 hbase0] at hval
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hS0 (p := q) only_q
    have hexp : 2 ≤ S.primeFactorsList.length := by
      by_contra! he
      have hle := Nat.pow_le_pow_right hq.pos (show S.primeFactorsList.length ≤ 1 by omega)
      rw [← hpow, pow_one] at hle; omega
    have hdq2 : q ^ 2 ∣ S := hpow ▸ Nat.pow_dvd_pow q hexp
    have := (padicValNat_dvd_iff_le hS0).mp hdq2
    omega
  obtain ⟨r, hr, hrS, hrnew⟩ := hnew
  have hcard := card_le_card (insert_subset (hr.mem_primeFactors (hfac ▸ dvd_mul_of_dvd_left hrS _) hout0)
    (Nat.primeFactors_mono (hfac ▸ Nat.dvd_mul_left _ _) hout0))
  rw [card_insert_of_notMem fun h => hrnew (Nat.dvd_of_mem_primeFactors h)] at hcard
  omega

private lemma five_pow_eq_six {u v s : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : 5 ^ s + 1 = 2 ^ u * 3 ^ v) : 2 ^ u * 3 ^ v = 6 := by
  have hu1 : u = 1 := by
    by_contra hne
    have h4 : 4 ∣ 5 ^ s + 1 := h ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 2 ≤ u by omega)) _
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod] at h4; norm_num at h4
  have h3 : 3 ∣ 5 ^ s + 1 := h ▸ dvd_mul_of_dvd_right (by simpa using Nat.pow_dvd_pow 3 hv) _
  have hs : Odd s := by
    by_contra hnot
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hnot
    have hz : ((5 ^ (k + k) + 1 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h3
    push_cast at hz
    rw [← two_mul, pow_mul, show (5 : ZMod 3) ^ 2 = 1 by decide, one_pow] at hz
    exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hz
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hlift := padicValNat.pow_add_pow (p := 3) (x := 5) (y := 1) (by decide) (by decide) (by decide) hs
  have hval2 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hval6 : padicValNat 3 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, padicValNat.mul (by decide) (by decide),
      padicValNat.self (by decide), hval2, add_zero]
  rw [one_pow, h, padicValNat.mul (by simp) (by simp),
    padicValNat.pow, hval2, mul_zero, zero_add, padicValNat.pow,
    padicValNat.self (by decide : 1 < 3), mul_one, show 5 + 1 = 6 by rfl, hval6] at hlift
  have hbound : 5 ^ s + 1 ≤ 6 * s := by
    have := Nat.le_of_dvd hs.pos (pow_padicValNat_dvd (p := 3) (n := s))
    rw [h, hu1, pow_one, hlift, pow_add, pow_one]; omega
  have hgrowth : ∀ j, 6 * (j + 2) < 5 ^ (j + 2) + 1 := fun j => by
    induction j with
    | zero => decide
    | succ j ih => rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ]; omega
  have hs1 : s = 1 := by
    by_contra hne
    exact absurd (hgrowth (s - 2)) (by have := hs.pos; rw [show s - 2 + 2 = s by omega]; omega)
  simpa [hs1] using h.symm

theorem classify : ∀ a b : ℕ, 13 ≤ a → 13 ≤ b → a % 12 = 1 → b % 12 = 1 →
    (∀ i < 9, (2 ^ a * 3 ^ b - 5 + i).primeFactors.card = 2) →
    Nat.gcd a b = 1 ∨ (a = b ∧ a.Prime) := by
  intro a b ha hb ha12 hb12 hall
  set d := Nat.gcd a b
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  right
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hda : d ∣ a := Nat.gcd_dvd_left _ _
  have ho_of_dvd {t : ℕ} (ht : t ∣ a) : Odd t := by
    by_contra hnot
    have := Nat.dvd_iff_mod_eq_zero.mp ((even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)).trans ht)
    omega
  obtain ⟨u, hu⟩ : d ∣ a := Nat.gcd_dvd_left a b
  obtain ⟨v, hv⟩ : d ∣ b := Nat.gcd_dvd_right a b
  have hu0 : 0 < u := by rcases Nat.eq_zero_or_pos u with rfl | h <;> omega
  have hv0 : 0 < v := by rcases Nat.eq_zero_or_pos v with rfl | h <;> omega
  have huv : u % 4 = v % 4 := by
    have ha4 : (d * u) % 4 = 1 := by omega
    have hb4 : (d * v) % 4 = 1 := by omega
    have hdo := Nat.odd_iff.mp (ho_of_dvd hda)
    rw [Nat.mul_mod] at ha4 hb4
    rcases (show d % 4 = 1 ∨ d % 4 = 3 by omega) with h | h <;> rw [h] at ha4 hb4 <;> omega
  set z := 2 ^ u * 3 ^ v
  have h2 : 2 ≤ 2 ^ u := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hu0
  have h3 : 3 ≤ 3 ^ v := by simpa using Nat.pow_le_pow_right (by omega : 0 < 3) hv0
  have hz : 6 ≤ z := Nat.mul_le_mul h2 h3
  have hrepr : 2 ^ a * 3 ^ b = z ^ d := by
    rw [hu, hv, mul_comm d u, mul_comm d v, pow_mul, pow_mul, ← mul_pow]
  have hzd : z ≤ z ^ d := by simpa using Nat.pow_le_pow_right (by omega : 0 < z) hd0
  have hout0 : z ^ d - 1 ≠ 0 := by omega
  have htop : (z ^ d - 1).primeFactors.card = 2 := by
    have h := hall 4 (by decide)
    rwa [hrepr, show z ^ d - 5 + 4 = z ^ d - 1 by omega] at h
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
  have hlt := factors_lt (by omega : 1 < z) hq (ho_of_dvd (hqd.trans hda))
  have hstep := card_le_card (Nat.primeFactors_mono (Nat.pow_sub_one_dvd_pow_sub_one z hqd) hout0)
  have h5 : 5 ∈ (z - 1).primeFactors := by
    refine (by decide : Nat.Prime 5).mem_primeFactors ?_ (by omega)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [Nat.cast_sub (by omega : 1 ≤ z), z]
    have mp (x : ZMod 5) (hx : x ^ 4 = 1) (j : ℕ) : x ^ j = x ^ (j % 4) := by
      conv_lhs => rw [← Nat.mod_add_div j 4, pow_add, pow_mul, hx, one_pow, mul_one]
    rw [mp 2 (by decide), mp 3 (by decide), huv, ← mul_pow, show (2 : ZMod 5) * 3 = 1 by decide, one_pow, sub_self]
  have heq6 : z = 6 := by
    have honly {p : ℕ} (hp : p.Prime) (hpd : p ∣ z - 1) : p = 5 :=
      card_le_one.mp (by omega) _ (hp.mem_primeFactors hpd (by omega)) _ h5
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) honly
    exact five_pow_eq_six hu0 hv0 (show 5 ^ (z - 1).primeFactorsList.length + 1 = z by omega)
  have hbase : 1 ≤ (z - 1).primeFactors.card := card_pos.mpr ⟨5, h5⟩
  have hdprime : d.Prime := by
    obtain ⟨e, he⟩ := hqd
    have he1 : e = 1 := by
      by_contra hne
      obtain ⟨r, hr, hre⟩ := Nat.exists_prime_and_dvd hne
      have hqrd : q * r ∣ d := he ▸ Nat.mul_dvd_mul_left q hre
      have hqz : 1 < z ^ q := lt_of_lt_of_le (by omega : 1 < z) (by simpa using Nat.pow_le_pow_right (by omega : 0 < z) hq.one_lt.le)
      have hnext := factors_lt hqz hr (ho_of_dvd ((Nat.dvd_mul_left r q).trans (hqrd.trans hda)))
      have hnextle := card_le_card (Nat.primeFactors_mono (Nat.pow_sub_one_dvd_pow_sub_one z hqrd) hout0)
      rw [pow_mul] at hnextle; omega
    simpa [he, he1] using hq
  have hu1 : u = 1 := by
    by_contra hne
    have := Nat.mul_le_mul (show 4 ≤ 2 ^ u by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (show 2 ≤ u by omega)) h3
    omega
  have hv1 : v = 1 := by
    by_contra hne
    have := Nat.mul_le_mul h2 (show 9 ≤ 3 ^ v by simpa using Nat.pow_le_pow_right (by omega : 0 < 3) (show 2 ≤ v by omega))
    omega
  have haeq : a = d := by simpa [hu1] using hu
  have hbeq : b = d := by simpa [hv1] using hv
  exact ⟨haeq.trans hbeq.symm, haeq.symm ▸ hdprime⟩

end OMA.A064708ExponentClassification

theorem OMA.solution : OMA.R_oeis_a064708_R1_H1_R1.H1 :=
  OMA.A064708ExponentClassification.classify
