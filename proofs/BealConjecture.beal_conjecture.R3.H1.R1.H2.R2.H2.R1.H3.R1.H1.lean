import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1
import Mathlib

/-! Prime support of the output when both powered inputs share an odd root. -/

namespace BealLayers

open OMA.R_BealConjecture_beal_conjecture_R3

/-- When both inputs have an odd root of the same degree, one prime of the
output divides the sum of their roots and another prime does not. -/
theorem two_primes_on_odd_sum {x y c n r : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hcop : x.Coprime y) (hn : Odd n) (hsize : 3 ≤ n) (hr : 2 < r)
    (he : x ^ n + y ^ n = c ^ r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ c ∧ q ∣ c ∧ p ∣ x + y ∧ ¬ q ∣ x + y ∧ p ≠ q := by
  obtain ⟨q, hq, hqc, hnew⟩ := exists_new_prime hx hy hcop hn hsize hr he
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : x + y ≠ 1)
  have hpc := hp.dvd_of_dvd_pow (he ▸ hpd.trans (hn.nat_add_dvd_pow_add_pow x y) : p ∣ c ^ r)
  exact ⟨p, q, hp, hq, hpc, hqc, hpd, hnew, fun e => hnew (e ▸ hpd)⟩

/-- This also excludes mixed-signature inputs whenever their marked powers
admit a common odd root degree and the output base is a prime power. -/
theorem no_prime_power_output_on_odd_marks {a b c i j r n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hn : Odd n) (hn3 : 3 ≤ n) (hr : 2 < r)
    (hA : ∃ x : ℕ, a ^ i = x ^ n) (hB : ∃ y : ℕ, b ^ j = y ^ n)
    (hC : ∃ p k : ℕ, p.Prime ∧ c = p ^ k) : a ^ i + b ^ j ≠ c ^ r := by
  intro he
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  obtain ⟨p, k, hp, rfl⟩ := hC
  have hxy : (x ^ n).Coprime (y ^ n) := hx ▸ hy ▸ ((hab.pow_left i).pow_right j)
  have hcop : x.Coprime y := by
    simpa only [Nat.coprime_pow_left_iff hn.pos, Nat.coprime_pow_right_iff hn.pos] using hxy
  have xpos : 0 < x := by
    by_contra! h
    have hzero := Nat.eq_zero_of_le_zero h
    have nz := Nat.pow_pos ha (n := i)
    simp [hzero, hn.pos.ne'] at hx
    omega
  have ypos : 0 < y := by
    by_contra! h
    have hzero := Nat.eq_zero_of_le_zero h
    have nz := Nat.pow_pos hb (n := j)
    simp [hzero, hn.pos.ne'] at hy
    omega
  rw [hx, hy] at he
  obtain ⟨q, s, hq, hs, hqc, hsc, _, _, apart⟩ := two_primes_on_odd_sum xpos ypos hcop hn hn3 hr he
  exact apart (((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqc)).trans
    ((Nat.prime_dvd_prime_iff_eq hs hp).mp (hs.dvd_of_dvd_pow hsc)).symm)

private theorem odd_chain_dvd {x y p i j : ℕ} (hp : Odd p) (h : i ≤ j) :
    x ^ (p ^ i) + y ^ (p ^ i) ∣ x ^ (p ^ j) + y ^ (p ^ j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [pow_add p i k, pow_mul] using
    (hp.pow (n := k)).nat_add_dvd_pow_add_pow (x ^ (p ^ i)) (y ^ (p ^ i))

private theorem odd_sum_growth {x y n : ℕ} (hxy : x ≤ y) (hy : 3 ≤ y) (hn : 3 ≤ n) :
    (x + y) * n < x ^ n + y ^ n := by
  have grow : 2 * y * n < y ^ n := by
    induction n, hn using Nat.le_induction with
    | base => nlinarith [Nat.pow_le_pow_left hy 2]
    | succ n h ih =>
      rw [pow_succ]
      have hle : 2 * y * (n+1) ≤ 2 * y * n * 2 := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2 * y) (show n+1 ≤ n*2 by omega)
      exact hle.trans_lt ((Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2)).trans_le
        (Nat.mul_le_mul_left _ (show 2 ≤ y by omega)))
  have le := Nat.mul_le_mul_right n (show x + y ≤ 2*y by omega)
  omega

/-- Along successive levels x^(p^k)+y^(p^k), each new odd prime depth forces
a different divisor of the output, of residue 1 modulo twice that prime power.
The initial linear factor contributes a further independent prime. -/
private theorem odd_sum_layer_primes_ordered {x y c p t r : ℕ} (hx : 0 < x)
    (hxy : x ≤ y) (hy : 3 ≤ y) (hc : x.Coprime y) (hp : p.Prime) (ho : Odd p)
    (eqn : x ^ (p ^ t) + y ^ (p ^ t) = c ^ r) :
    ∃ l : ℕ, l.Prime ∧ l ∣ x+y ∧ l ∣ c ∧ ∃ P : Fin t → ℕ, Function.Injective P ∧
      ∀ h : Fin t, (P h).Prime ∧ P h ∣ c ∧ P h ≠ l ∧
        2 * p ^ (h.val+1) ∣ P h - 1 ∧
        P h ∣ x ^ (p ^ (h.val+1)) + y ^ (p ^ (h.val+1)) ∧
        ¬ P h ∣ x ^ (p ^ h.val) + y ^ (p ^ h.val) := by
  classical
  have p3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp ho; omega
  have lift {q h : ℕ} (hq : q.Prime) (ht : h ≤ t)
      (hd : q ∣ x ^ (p ^ h) + y ^ (p ^ h)) : q ∣ c :=
    hq.dvd_of_dvd_pow (eqn ▸ hd.trans (odd_chain_dvd ho ht) : q ∣ c ^ r)
  obtain ⟨l, hl, hls⟩ := Nat.exists_prime_and_dvd (by omega : x+y ≠ 1)
  have hls0 : l ∣ x ^ (p ^ 0) + y ^ (p ^ 0) := by simpa using hls
  refine ⟨l, hl, hls, lift hl (Nat.zero_le t) hls0, ?_⟩
  have each (h : Fin t) : ∃ q : ℕ, q.Prime ∧
      q ∣ x ^ (p ^ (h.val+1)) + y ^ (p ^ (h.val+1)) ∧
      ¬ q ∣ x ^ (p ^ h.val) + y ^ (p ^ h.val) := by
    by_contra! hnone
    let u := x ^ (p ^ h.val)
    let v := y ^ (p ^ h.val)
    have hu : 0 < u := Nat.pow_pos hx
    have hv : 3 ≤ v := hy.trans (by
      dsimp [v]
      simpa using Nat.pow_le_pow_right (by omega : 0 < y)
        (show 1 ≤ p ^ h.val by exact Nat.pow_pos hp.pos))
    have hcop : u.Coprime v := (hc.pow_left _).pow_right _
    have dvd := sum_dvd_of_no_new_prime hu hcop ho (by
      intro q hq hd
      apply hnone q hq
      simpa only [pow_succ p h.val, pow_mul, u, v] using hd)
    have hle := Nat.le_of_dvd (by positivity : 0 < (u+v)*p) dvd
    exact (odd_sum_growth (Nat.pow_le_pow_left hxy _) hv p3).not_ge hle
  choose P prime level outside using each
  have apart (h k : Fin t) (le : h.val < k.val) : P h ≠ P k := by
    intro e
    exact outside k (e ▸ (level h).trans (odd_chain_dvd ho le))
  refine ⟨P, ?_, fun h => ⟨prime h, lift (prime h) h.isLt (level h), ?_,
    new_prime_congruence hp ho (prime h) hc (level h) (outside h), level h, outside h⟩⟩
  · intro i j he
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact apart i j lt he
    · exact apart j i gt he.symm
  · intro e
    exact outside h (e ▸ hls0.trans (odd_chain_dvd ho (Nat.zero_le h.val)))

end BealLayers

namespace BealLayers

private theorem odd_geometric_factor {c r : ℕ} (hc : Odd c) (hr : Odd r) :
    Odd (∑ i ∈ Finset.range r, c ^ i) := by
  rw [Finset.odd_sum_iff_odd_card_odd]
  simpa [hc.pow] using hr

private theorem odd_power_beyond_binary_summand {c r m : ℕ} (hc : 1 < c) (hr : 1 < r)
    (hco : Odd c) (hro : Odd r) : 1 + 2 ^ m ≠ c ^ r := by
  intro he
  let S := ∑ i ∈ Finset.range r, c ^ i
  have fac : S * (c - 1) = 2 ^ m := by
    change (∑ i ∈ Finset.range r, c ^ i) * (c - 1) = 2 ^ m
    rw [geom_sum_mul_of_one_le hc.le r, ← he, Nat.add_sub_cancel_left]
  have div : S ∣ 2 ^ m := fac ▸ dvd_mul_right S (c - 1)
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  have oddS : Odd S := odd_geometric_factor hco hro
  have h1 : S = 1 := by
    cases k with
    | zero => simpa using hk
    | succ k => exact False.elim (oddS.not_two_dvd_nat (hk ▸ dvd_pow_self 2 (by omega)))
  have low : r ≤ S := by
    calc
      r = ∑ _i ∈ Finset.range r, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => Nat.pow_pos (by omega : 0 < c))
  omega

private theorem quartic_beyond_binary_summand {c m : ℕ} (hc : 1 < c) :
    1 + 2 ^ m ≠ c ^ 4 := by
  intro he
  have fac : (c^2+1) * (c^2-1) = 2^m := by
    have h := Nat.sub_add_cancel (show 1 ≤ c^2 from Nat.pow_pos (by omega : 0 < c))
    nlinarith [h, congrArg (fun v : ℕ => v * (c^2+1)) h]
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (fac ▸ dvd_mul_right (c^2+1) (c^2-1) : c^2+1 ∣ 2^m)
  have gt : 2 < c^2+1 := by nlinarith
  have k2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at hk <;> omega
  have hd : 4 ∣ c^2+1 := hk ▸ pow_dvd_pow 2 k2
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod] at hd
  have hm := Nat.mod_lt c (by decide : 0 < 4)
  interval_cases h : c % 4 <;> norm_num at hd

/-- The binary edge has no nontrivial higher perfect output, including the
small-endpoint exception in the growth estimate for odd layers. -/
theorem one_add_binary_power_ne_high_power {m c r : ℕ} (hm : 0 < m) (hr : 2 < r) :
    1 + 2 ^ m ≠ c ^ r := by
  intro he
  have c2 : 1 < c := by
    by_contra! h
    have gt := Nat.pow_pos (by decide : 0 < 2) (n := m)
    interval_cases c <;> simp_all [Nat.ne_of_gt (show 0 < r by omega)]
  have co : Odd c := by
    by_contra h
    have hd : 2 ∣ c ^ r := dvd_pow (Nat.even_iff.mp (Nat.not_odd_iff_even.mp h) |> Nat.dvd_of_mod_eq_zero) (by omega)
    have hm2 := dvd_pow_self 2 hm.ne'
    have hbad : 2 ∣ 1 := (Nat.dvd_add_left hm2).mp (he ▸ hd)
    omega
  rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hr with h4 | ⟨p,hp,hdiv,ho⟩
  · obtain ⟨k, hk⟩ := h4
    rw [hk, pow_mul'] at he
    have hk0 : 0 < k := by omega
    exact quartic_beyond_binary_summand (Nat.one_lt_pow hk0.ne' c2) he
  · obtain ⟨k, hk⟩ := hdiv
    rw [hk, pow_mul'] at he
    have hk0 : 0 < k := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hk
      omega
    exact odd_power_beyond_binary_summand (Nat.one_lt_pow hk0.ne' c2) hp.one_lt co.pow ho he

private theorem large_odd_sum_base {x y c n r : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (hn : 0 < n) (hr : 2 < r) (hcop : x.Coprime y) (he : x^n + y^n = c^r) :
    3 ≤ y := by
  by_contra! h
  have hs : y = 1 ∨ y = 2 := by omega
  rcases hs with rfl | rfl
  · have x1 : x = 1 := by omega
    simp [x1] at he
    by_cases hc : 2 ≤ c
    · have le : 8 ≤ c^r := (Nat.pow_le_pow_left hc 3).trans
        (Nat.pow_le_pow_right (by omega) (show 3 ≤ r by omega))
      omega
    · have c1 : c ≤ 1 := by omega
      interval_cases c <;> simp_all [Nat.ne_of_gt (show 0 < r by omega)]
  · have x1 : x = 1 := by interval_cases x <;> simp_all
    simp only [x1, one_pow] at he
    exact one_add_binary_power_ne_high_power hn hr he

/-- All positive primitive endpoints of an odd prime-power depth generating
a higher power have one output prime on the linear factor and one distinct
new output prime of the specified congruence class at each level. -/
theorem distinct_odd_sum_layer_primes {x y c p t r : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hc : x.Coprime y) (hp : p.Prime) (ho : Odd p) (hr : 2 < r)
    (eqn : x ^ (p ^ t) + y ^ (p ^ t) = c ^ r) :
    ∃ l : ℕ, l.Prime ∧ l ∣ x+y ∧ l ∣ c ∧ ∃ P : Fin t → ℕ, Function.Injective P ∧
      ∀ h : Fin t, (P h).Prime ∧ P h ∣ c ∧ P h ≠ l ∧
        2 * p ^ (h.val+1) ∣ P h - 1 ∧
        P h ∣ x ^ (p ^ (h.val+1)) + y ^ (p ^ (h.val+1)) ∧
        ¬ P h ∣ x ^ (p ^ h.val) + y ^ (p ^ h.val) := by
  rcases le_total x y with le | le
  · exact odd_sum_layer_primes_ordered hx le
      (large_odd_sum_base hx le (Nat.pow_pos hp.pos) hr hc eqn) hc hp ho eqn
  · have e : y ^ (p ^ t) + x ^ (p ^ t) = c ^ r := (add_comm ..).trans eqn
    simpa only [add_comm y x, add_comm (y ^ _) (x ^ _)] using
      odd_sum_layer_primes_ordered hy le
        (large_odd_sum_base hy le (Nat.pow_pos hp.pos) hr hc.symm e) hc.symm hp ho e

/-- Multiplying the distinct divisors gives an explicit height bound
for a primitive output at an odd prime-power input depth. -/
theorem height_of_odd_sum_layers {x y c p t r : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hc : x.Coprime y) (hp : p.Prime) (ho : Odd p) (hr : 2 < r)
    (eqn : x ^ (p ^ t) + y ^ (p ^ t) = c ^ r) :
    2 * (∏ h : Fin t, (2 * p ^ (h.val+1) + 1)) ≤ c := by
  classical
  obtain ⟨l,hl,_,hlc,P,inj,H⟩ := distinct_odd_sum_layer_primes hx hy hc hp ho hr eqn
  have cpos : 0 < c := by
    by_contra! hz
    have z := Nat.eq_zero_of_le_zero hz
    have xp := Nat.pow_pos hx (n := p^t)
    simp [z, Nat.ne_of_gt (show 0 < r by omega)] at eqn
    omega
  have div : (∏ h, P h) ∣ c := by
    apply Fintype.prod_dvd_of_isRelPrime
    · intro h k hne
      apply Nat.coprime_iff_isRelPrime.mp
      apply ((H h).1.coprime_iff_not_dvd).mpr
      intro hd
      exact hne (inj ((Nat.prime_dvd_prime_iff_eq (H h).1 (H k).1).mp hd))
    · exact fun h => (H h).2.1
  have cons : l.Coprime (∏ h, P h) := by
    apply Nat.Coprime.prod_right
    intro h _
    exact hl.coprime_iff_not_dvd.mpr (fun hd =>
      (H h).2.2.1 ((Nat.prime_dvd_prime_iff_eq hl (H h).1).mp hd).symm)
  have lower (h : Fin t) : 2 * p ^ (h.val+1) + 1 ≤ P h := by
    have h1 := (H h).1.two_le
    have h2 := Nat.le_of_dvd (by omega : 0 < P h-1) (H h).2.2.2.1
    omega
  exact (Nat.mul_le_mul hl.two_le (Finset.prod_le_prod' (fun h _ => lower h))).trans
    (Nat.le_of_dvd cpos (cons.mul_dvd_of_dvd_of_dvd hlc div))

/-- A common cubic or quartic root on all three terms rules out the ray,
even when the original mixed exponents have no common divisor. -/
theorem no_common_cubic_or_quartic_marks {a b c i j r n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : n = 3 ∨ n = 4)
    (hA : ∃ x : ℕ, a^i = x^n) (hB : ∃ y : ℕ, b^j = y^n)
    (hC : ∃ z : ℕ, c^r = z^n) : a^i + b^j ≠ c^r := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  obtain ⟨z, hz⟩ := hC
  have nonzero {v w k : ℕ} (hv : 0 < v) (h : v^k = w^n) : w ≠ 0 := by
    rintro rfl
    have hn0 : n ≠ 0 := by omega
    exact (pow_ne_zero k hv.ne') (h.trans (zero_pow hn0))
  have flt : FermatLastTheoremFor n := hn.elim
    (fun e => e ▸ fermatLastTheoremThree) (fun e => e ▸ fermatLastTheoremFour)
  rw [hx, hy, hz]
  exact flt x y z (nonzero ha hx) (nonzero hb hy) (nonzero hc hz)

end BealLayers

namespace BealLayers

open Finset

private theorem odd_chord_new_prime {x z p : ℕ}
    (hx : 0 < x) (hxz : x < z) (hc : x.Coprime z) (hp : p.Prime) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ z ^ p - x ^ p ∧ ¬ q ∣ z - x := by
  let S := ∑ i ∈ range p, z ^ i * x ^ (p - 1 - i)
  have hz : 0 < z := by omega
  have hp2 := hp.two_le
  have sf : S * (z - x) = z ^ p - x ^ p := geom_sum₂_mul_of_ge hxz.le p
  have hS : p < S := by
    calc
      p = ∑ _i ∈ range p, (1 : ℕ) := by simp
      _ < S := by
        apply Finset.sum_lt_sum
        · intro i _
          have : 0 < z ^ i * x ^ (p - 1 - i) := by positivity
          omega
        · refine ⟨1, mem_range.mpr hp.one_lt, ?_⟩
          simp only [pow_one]
          have hpow : 0 < x ^ (p - 1 - 1) := by positivity
          nlinarith
  have to_int : (S : ℤ) = ∑ i ∈ range p, (z : ℤ) ^ i * (x : ℤ) ^ (p-1-i) := by
    dsimp [S]
    push_cast
    rfl
  have no_common (q : ℕ) (hq : q.Prime) (hgap : q ∣ z - x) : ¬ q ∣ z := by
    intro hqz
    have hqx : q ∣ x := (Nat.dvd_sub_iff_right hxz.le hqz).mp hgap
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqx hqz) hc
  have collision (q : ℕ) (hq : q.Prime) (hqs : q ∣ S) (hgap : q ∣ z-x) : q = p := by
    have gapZ : (q : ℤ) ∣ (z : ℤ) - x := Nat.modEq_iff_dvd.mp ((Nat.modEq_iff_dvd' hxz.le).mpr hgap)
    have divZ : (q : ℤ) ∣ (S : ℤ) := by exact_mod_cast hqs
    rw [to_int] at divZ
    have nZ : ¬ (q : ℤ) ∣ (z : ℤ) := by exact_mod_cast no_common q hq hgap
    have hqp : (q : ℤ) ∣ (p : ℤ) := by
      by_contra h
      exact (not_dvd_geom_sum₂ (Nat.prime_iff_prime_int.mp hq) gapZ nZ h) divZ
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (by exact_mod_cast hqp)
  by_contra! h
  have only (q : ℕ) (hq : q.Prime) (hqs : q ∣ S) : q = p :=
    collision q hq hqs (h q hq (sf ▸ dvd_mul_of_dvd_left hqs _))
  obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd (by omega : S ≠ 1)
  obtain rfl := only q hq hqs
  have hgap := h q hq (sf ▸ dvd_mul_of_dvd_left hqs _)
  have gapZ : (q : ℤ) ∣ (z : ℤ) - x := Nat.modEq_iff_dvd.mp ((Nat.modEq_iff_dvd' hxz.le).mpr hgap)
  have nzZ : ¬ (q : ℤ) ∣ (z : ℤ) := by exact_mod_cast no_common q hq hgap
  have valZ := emultiplicity_geom_sum₂_eq_one (Nat.prime_iff_prime_int.mp hq) ho gapZ nzZ
  rw [← to_int, ← Nat.cast_one] at valZ
  have no_sq := (emultiplicity_eq_coe.mp valZ).2
  obtain ⟨k,hk⟩ := hqs
  have kbig : k ≠ 1 := by rintro rfl; simp_all
  obtain ⟨r,hr,hrk⟩ := Nat.exists_prime_and_dvd kbig
  obtain rfl := only r hr (hk ▸ dvd_mul_of_dvd_right hrk _)
  have hsquare : r ^ 2 ∣ S := by
    rw [hk, pow_two]
    exact Nat.mul_dvd_mul_left _ hrk
  apply no_sq
  norm_num
  exact_mod_cast hsquare

private theorem odd_chord_cast {q x z n : ℕ} (h : x ≤ z) :
    q ∣ z ^ n - x ^ n ↔ (x : ZMod q) ^ n = (z : ZMod q) ^ n := by
  rw [← Nat.modEq_iff_dvd' (Nat.pow_le_pow_left h n), ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rfl

/-- Every odd prime-power level of a coprime difference supplies a prime divisor
of the remaining base which was absent at the preceding level. -/
theorem prime_on_odd_divisor {x z b j p h N : ℕ} (hx : 0 < x) (hxz : x < z)
    (cop : x.Coprime z) (hp : p.Prime) (ho : Odd p) (hdiv : p ^ (h+1) ∣ N)
    (eqn : x ^ N + b ^ j = z ^ N) :
    ∃ q : ℕ, q.Prime ∧ q ∣ b ∧ q ∣ z ^ (p ^ (h+1)) - x ^ (p ^ (h+1)) ∧
      ¬ q ∣ z ^ (p ^ h) - x ^ (p ^ h) ∧ 2 * p ^ (h+1) ∣ q - 1 := by
  have ph : 0 < p ^ h := pow_pos hp.pos _
  obtain ⟨q,hq,hd,hnd⟩ := odd_chord_new_prime (Nat.pow_pos hx)
    (Nat.pow_lt_pow_left hxz ph.ne') ((cop.pow_left _).pow_right _) hp ho
  simp only [← pow_mul, ← pow_succ] at hd
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨hp⟩
  have hs := (odd_chord_cast hxz.le).mp hd
  have hns := mt (odd_chord_cast hxz.le).mpr hnd
  have hn₀ : p ^ (h+1) ≠ 0 := (pow_pos hp.pos _).ne'
  have hz₀ : (z : ZMod q) ≠ 0 := by
    intro hz₀
    have hx₀ : (x : ZMod q) = 0 := by
      by_contra hn
      rw [hz₀, zero_pow hn₀] at hs
      exact pow_ne_zero _ hn hs
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt
      ((ZMod.natCast_eq_zero_iff _ _).mp hx₀) ((ZMod.natCast_eq_zero_iff _ _).mp hz₀)) cop
  have hx₀ : (x : ZMod q) ≠ 0 := by
    intro he
    rw [he, zero_pow hn₀] at hs
    exact pow_ne_zero _ hz₀ hs.symm
  let u := (x : ZMod q) / (z : ZMod q)
  have query (n : ℕ) : u ^ n = 1 ↔ (x : ZMod q) ^ n = (z : ZMod q) ^ n := by
    rw [show u = _ from rfl, div_pow, div_eq_iff (pow_ne_zero _ hz₀), one_mul]
  have ord : orderOf u = p ^ (h+1) := orderOf_eq_prime_pow (mt (query _).mp hns) ((query _).mpr hs)
  have modq : p ^ (h+1) ∣ q - 1 :=
    ord ▸ ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx₀ hz₀)
  have hq₂ : q ≠ 2 := by
    intro he
    have hh := (dvd_pow_self p (Nat.succ_ne_zero h)).trans modq
    simp [he, hp.not_dvd_one] at hh
  have qodd := hq.eq_two_or_odd.resolve_left hq₂
  have modq' := (Nat.prime_two.coprime_iff_not_dvd.mpr ho.pow.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (show 2 ∣ q - 1 by omega) modq
  obtain ⟨m, hm⟩ := hdiv
  have ht : (x : ZMod q) ^ N = (z : ZMod q) ^ N := by
    rw [hm, pow_mul, pow_mul, hs]
  have he := congrArg (fun n : ℕ => (n : ZMod q)) eqn
  push_cast at he
  have hb : (b : ZMod q) ^ j = 0 := by linear_combination he - ht
  exact ⟨q,hq,(ZMod.natCast_eq_zero_iff _ _).mp (by
    by_contra hn; exact pow_ne_zero _ hn hb),hd,hnd,modq'⟩

/-- Distinct odd-prime levels give distinct primes of the same remaining base. -/
theorem distinct_odd_chord_primes {x z b j p t : ℕ} (hx : 0 < x) (hxz : x < z)
    (cop : x.Coprime z) (hp : p.Prime) (ho : Odd p)
    (eqn : x ^ (p ^ t) + b ^ j = z ^ (p ^ t)) :
    ∃ Q : Fin t → ℕ, Function.Injective Q ∧ ∀ h : Fin t,
      (Q h).Prime ∧ Q h ∣ b ∧ 2 * p ^ (h.val + 1) ∣ Q h - 1 := by
  classical
  have each (h : Fin t) := prime_on_odd_divisor hx hxz cop hp ho
    (pow_dvd_pow p (Nat.succ_le_of_lt h.isLt)) eqn
  choose Q prime divides yes no class_mod using each
  have apart (h k : Fin t) (hlt : h.val < k.val) : Q h ≠ Q k := by
    intro hh
    have first := (odd_chord_cast hxz.le).mp (hh ▸ yes h)
    apply no k
    apply (odd_chord_cast hxz.le).mpr
    obtain ⟨m,hm⟩ := pow_dvd_pow p (Nat.succ_le_of_lt hlt)
    rw [hm, pow_mul, pow_mul, first]
  refine ⟨Q, ?_, fun h => ⟨prime h, divides h, class_mod h⟩⟩
  intro h k eqn
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact apart h k hlt eqn
  · exact apart k h hgt eqn.symm

/-- The bound is a product over all levels, with one new prime at each. -/
theorem height_of_odd_chords {x z b j p t : ℕ} (hx : 0 < x) (hxz : x < z)
    (hb : 0 < b) (cop : x.Coprime z) (hp : p.Prime) (ho : Odd p)
    (eqn : x ^ (p ^ t) + b ^ j = z ^ (p ^ t)) :
    (∏ h : Fin t, (2 * p ^ (h.val + 1) + 1)) ≤ b := by
  classical
  obtain ⟨Q,inj,hQ⟩ := distinct_odd_chord_primes hx hxz cop hp ho eqn
  have divides : (∏ h, Q h) ∣ b := by
    apply Fintype.prod_dvd_of_isRelPrime
    · intro h k hk
      apply Nat.coprime_iff_isRelPrime.mp ((hQ h).1.coprime_iff_not_dvd.mpr ?_)
      intro hd
      exact hk (inj ((Nat.prime_dvd_prime_iff_eq (hQ h).1 (hQ k).1).mp hd))
    · exact fun h => (hQ h).2.1
  refine (Finset.prod_le_prod' (g := Q) (fun h _ => ?_)).trans (Nat.le_of_dvd hb divides)
  have hl := (hQ h).1.two_le
  have bound := Nat.le_of_dvd (show 0 < Q h - 1 by omega) (hQ h).2.2
  omega

/-- Direct form for a marked conic. Any odd prime common to the two
perfect-power marks forces a prime in the class 1 modulo twice that prime
on the remaining base. -/
theorem odd_common_marks_force_prime {a b c i j r p : ℕ}
    (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime c) (hp : p.Prime) (ho : Odd p)
    (hA : ∃ x : ℕ, a ^ i = x ^ p) (hC : ∃ z : ℕ, c ^ r = z ^ p)
    (eqn : a ^ i + b ^ j = c ^ r) :
    ∃ q : ℕ, q.Prime ∧ q ∣ b ∧ 2 * p ∣ q - 1 := by
  obtain ⟨x,hx⟩ := hA
  obtain ⟨z,hz⟩ := hC
  have hpos : 0 < x := by
    have hh := pow_pos ha i
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz, hp.ne_zero] at hx
    omega
  have hcop : x.Coprime z := by
    by_contra h
    obtain ⟨l,hl,hlx,hlz⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hla := hl.dvd_of_dvd_pow (hx ▸ dvd_pow hlx hp.ne_zero)
    have hlc := hl.dvd_of_dvd_pow (hz ▸ dvd_pow hlz hp.ne_zero)
    exact (Nat.not_coprime_of_dvd_of_dvd hl.one_lt hla hlc) cop
  rw [hx, hz] at eqn
  have hlt : x < z := by
    by_contra! h
    have := Nat.pow_le_pow_left h p
    have hbpos := pow_pos hb j
    omega
  obtain ⟨q,hq,hqb,_,_,hmod⟩ := prime_on_odd_divisor (h := 0) hpos hlt hcop hp ho (by simp) eqn
  exact ⟨q,hq,hqb,by simpa using hmod⟩

end BealLayers

namespace BealLayers

/-- An order invariant using the same two endpoints at every prime-power level. -/
noncomputable def endpointOrder (x z q : ℕ) : ℕ :=
  orderOf ((x : ZMod q) * (z : ZMod q)⁻¹)

private theorem exact_order_on_odd_divisor {x z p q k : ℕ} (hxz : x ≤ z)
    (hc : x.Coprime z) (hp : p.Prime) (hq : q.Prime)
    (hyes : q ∣ z ^ (p ^ (k+1)) - x ^ (p ^ (k+1)))
    (hno : ¬ q ∣ z ^ (p ^ k) - x ^ (p ^ k)) :
    endpointOrder x z q = p ^ (k+1) := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨hp⟩
  have cast (n : ℕ) : q ∣ z ^ n - x ^ n ↔ (x : ZMod q) ^ n = (z : ZMod q) ^ n := by
    rw [← Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hxz n), ← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  have hs := (cast _).mp hyes
  have hz : (z : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_pos hp.pos _).ne'] at hs
    have hx : (x : ZMod q) = 0 := by by_contra hn; exact pow_ne_zero _ hn hs
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt
      ((ZMod.natCast_eq_zero_iff _ _).mp hx) ((ZMod.natCast_eq_zero_iff _ _).mp hz)) hc
  have ratio (n : ℕ) : ((x : ZMod q) / (z : ZMod q)) ^ n = 1 ↔
      q ∣ z ^ n - x ^ n := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hz), one_mul, cast]
  simpa [endpointOrder, div_eq_mul_inv] using
    (orderOf_eq_prime_pow (mt (ratio _).mp hno) ((ratio _).mpr hyes))

/-- Every distinct odd prime-power divisor of a common exponent forces
a distinct prime of the intervening base, across all primes and all levels. -/
theorem odd_prime_power_divisor_spectrum {x z b j N : ℕ}
    (hx : 0 < x) (hxz : x < z) (hc : x.Coprime z) (eqn : x ^ N + b ^ j = z ^ N)
    (D : Finset ℕ) (levels : ∀ d ∈ D, Odd d ∧ IsPrimePow d ∧ d ∣ N) :
    ∃ Q : D → ℕ, Function.Injective Q ∧ ∀ d : D,
      (Q d).Prime ∧ Q d ∣ b ∧ 2 * d.val ∣ Q d - 1 ∧ endpointOrder x z (Q d) = d.val := by
  classical
  have each (d : D) : ∃ q : ℕ, q.Prime ∧ q ∣ b ∧ 2 * d.val ∣ q - 1 ∧
      endpointOrder x z q = d.val := by
    obtain ⟨hodd,hpp,hd⟩ := levels d d.property
    obtain ⟨p,k,hpp,hpow⟩ := (isPrimePow_iff_pow_succ d.val).mp hpp
    have hp := Nat.prime_iff.mpr hpp
    have ho : Odd p := by
      by_contra hn
      obtain rfl := hp.eq_two_or_odd.resolve_right (fun h => hn (Nat.odd_iff.mpr h))
      rw [← hpow] at hodd
      exact hodd.not_two_dvd_nat (dvd_pow_self _ (Nat.succ_ne_zero _))
    obtain ⟨q,hq,hqb,hyes,hno,hmod⟩ := prime_on_odd_divisor hx hxz hc hp ho (hpow ▸ hd) eqn
    exact ⟨q,hq,hqb,hpow ▸ hmod,(exact_order_on_odd_divisor hxz.le hc hp hq hyes hno).trans hpow⟩
  choose Q prime hqb hmod horder using each
  refine ⟨Q, ?_, fun d => ⟨prime d,hqb d,hmod d,horder d⟩⟩
  intro d e h
  exact Subtype.ext ((horder d).symm.trans ((congrArg (endpointOrder x z) h).trans (horder e)))

/-- Simultaneous count and multiplicative height lower bounds for any
collection of odd prime-power divisors of a common exponent. -/
theorem odd_prime_power_divisor_bounds {x z b j N : ℕ}
    (hx : 0 < x) (hxz : x < z) (hb : 0 < b) (hc : x.Coprime z)
    (eqn : x ^ N + b ^ j = z ^ N) (D : Finset ℕ)
    (levels : ∀ d ∈ D, Odd d ∧ IsPrimePow d ∧ d ∣ N) :
    D.card ≤ b.primeFactors.card ∧ (∏ d ∈ D, (2 * d + 1)) ≤ b := by
  classical
  obtain ⟨Q,inj,hQ⟩ := odd_prime_power_divisor_spectrum hx hxz hc eqn D levels
  let F (d : D) : b.primeFactors :=
    ⟨Q d, Nat.mem_primeFactors.mpr ⟨(hQ d).1,(hQ d).2.1,hb.ne'⟩⟩
  have finj : Function.Injective F := fun d e he => inj (congrArg Subtype.val he)
  constructor
  · simpa using Fintype.card_le_of_injective F finj
  have divides : (∏ d, Q d) ∣ b := by
    apply Fintype.prod_dvd_of_isRelPrime
    · intro d e hde
      apply Nat.coprime_iff_isRelPrime.mp ((hQ d).1.coprime_iff_not_dvd.mpr ?_)
      intro hd
      exact hde (inj ((Nat.prime_dvd_prime_iff_eq (hQ d).1 (hQ e).1).mp hd))
    · exact fun d => (hQ d).2.1
  rw [← Finset.prod_attach D]
  simp only [Finset.attach_eq_univ]
  refine (Finset.prod_le_prod' (g := Q) (fun d _ => ?_)).trans (Nat.le_of_dvd hb divides)
  have hl := (hQ d).1.two_le
  have bound := Nat.le_of_dvd (show 0 < Q d - 1 by omega) (hQ d).2.2.1
  omega

end BealLayers

/-! A quartic descent for the positive mixed signature A³+B⁴=C³.
The fourth-power condition forces two explicit factorizations at the only
possible common prime, 3. -/

namespace BealLayers

private theorem shared_cubic_gap_prime {a s q : ℕ} (hcop : a.Coprime s)
    (hq : q.Prime) (hs : q ∣ s) (hf : q ∣ 3*a^2+3*a*s+s^2) : q = 3 := by
  have rem : q ∣ 3*a*s + s^2 := dvd_add (dvd_mul_of_dvd_right hs _) (dvd_pow hs (by decide))
  have hd := (Nat.dvd_add_left rem).mp (by simpa only [add_assoc] using hf)
  rcases hq.dvd_mul.mp hd with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
  · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, hq, hq.dvd_of_dvd_pow h, hs⟩) hcop)

private theorem fourth_roots_of_product {s f b : ℕ} (hcop : s.Coprime f) (he : s*f=b^4) :
    ∃ u v : ℕ, s=u^4 ∧ f=v^4 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) he
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans he)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (4:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow, ← hu, ← hv, he]

/-- The two quartic factorizations, with exactly one 3 in the quadratic
factor in the ramified branch. The signs in the difference of cubes make
the statement apply directly to a mixed (3,4,3) Beal signature. -/
theorem cube_gap_quartic_descent {a b c : ℕ} (hb : 0 < b) (hcop : a.Coprime c)
    (eqn : a^3 + b^4 = c^3) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧
      ((¬ 3 ∣ c-a ∧ c-a = u^4 ∧ c^2+c*a+a^2 = v^4 ∧ b=u*v) ∨
       (3 ∣ c-a ∧ c-a = 27*u^4 ∧ c^2+c*a+a^2 = 3*v^4 ∧ b=3*u*v ∧ ¬ 3 ∣ v)) := by
  have hac : a < c := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 3
    have pos := Nat.pow_pos hb (n := 4)
    omega
  let s := c-a
  have hs : 0 < s := Nat.sub_pos_of_lt hac
  have cform : c = a+s := by dsimp [s]; omega
  let F := 3*a^2+3*a*s+s^2
  have hf : F = c^2+c*a+a^2 := by rw [cform]; dsimp [F]; ring
  have fac : s*F=b^4 := by
    dsimp [F]
    rw [cform] at eqn
    nlinarith
  have hcop' : a.Coprime s := by
    by_contra h
    obtain ⟨q,hq,hqa,hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqa,cform ▸ dvd_add hqa hqs⟩) hcop
  by_cases h3 : 3 ∣ s
  · obtain ⟨k,hk⟩ := h3
    have h3 : 3 ∣ s := ⟨k,hk⟩
    let G := a^2+3*a*k+3*k^2
    have hg : F=3*G := by dsimp [F,G]; rw [hk]; ring
    have h3a : ¬ 3 ∣ a := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h h3) hcop'
    have h3g : ¬ 3 ∣ G := by
      intro h
      have rem : 3 ∣ 3*a*k+3*k^2 := by use a*k+k^2; ring
      have hd := (Nat.dvd_add_left rem).mp (by simpa [G, add_assoc] using h)
      exact h3a ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
    have cg : (3*s).Coprime G := by
      by_contra h
      obtain ⟨q,hq,hq3s,hqg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      apply h3g
      have eq : q=3 := by
        rcases hq.dvd_mul.mp hq3s with hd | hd
        · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd
        · have hqF : q ∣ F := hg ▸ dvd_mul_of_dvd_right hqg 3
          exact shared_cubic_gap_prime hcop' hq hd hqF
      exact eq ▸ hqg
    have fac' : (3*s)*G=b^4 := by rw [← fac,hg]; ring
    obtain ⟨U,v,hs4,hv,hb'⟩ := fourth_roots_of_product cg fac'
    have h3U : 3 ∣ U := (by decide : Nat.Prime 3).dvd_of_dvd_pow (hs4 ▸ dvd_mul_right 3 s)
    obtain ⟨u,hu⟩ := h3U
    have hs' : s=27*u^4 := by rw [hu] at hs4; nlinarith
    have hF' : F = 3*v^4 := hg.trans (congrArg (fun z => 3*z) hv)
    have cop : u.Coprime v := by
      by_contra h
      obtain ⟨q,hq,hqu,hqv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hqU : q ∣ U := hu ▸ dvd_mul_of_dvd_right hqu 3
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq, hs4 ▸ dvd_pow hqU (by decide),
        hv ▸ dvd_pow hqv (by decide)⟩) cg
    have hb'' : b=3*u*v := by rw [hb',hu]
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨u,v,pos.1,pos.2,cop,Or.inr ⟨h3,hs',hf.symm.trans hF',hb'',
      fun h => h3g (hv ▸ dvd_pow h (by decide))⟩⟩
  · have cg : s.Coprime F := by
      by_contra h
      obtain ⟨q,hq,hqs,hqf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact h3 (shared_cubic_gap_prime hcop' hq hqs hqf ▸ hqs)
    obtain ⟨u,v,hu,hv,hb'⟩ := fourth_roots_of_product cg fac
    have cop : u.Coprime v := by
      rw [hu,hv] at cg
      simpa only [Nat.coprime_pow_left_iff (by decide : 0 < 4),
        Nat.coprime_pow_right_iff (by decide : 0 < 4)] using cg
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨u,v,pos.1,pos.2,cop,Or.inl ⟨h3,hu,hf.symm.trans hv,hb'⟩⟩

private theorem no_even_unramified_quartic_cover {k v t : ℕ} (ht : 0 < t)
    (hcop : k.Coprime v) (hvo : Odd v) (hk3 : ¬ 3 ∣ k) :
    v^4 ≠ (8*k^4)^2 + 3*t^2 := by
  intro eqn
  let M := 8*k^4
  have lt : M < v^2 := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    dsimp [M] at h
    nlinarith
  let f := v^2-M
  let g := v^2+M
  have sub : f+M=v^2 := Nat.sub_add_cancel lt.le
  have sum : f+g=2*v^2 := by dsimp [g]; omega
  have diff : f+2*M=g := by dsimp [g]; omega
  have prod : f*g=3*t^2 := by
    change f*(v^2+M)=_
    change v^4=M^2+3*t^2 at eqn
    nlinarith [congrArg (fun x : ℕ => x*(v^2+M)) sub]
  have copfg : f.Coprime g := by
    by_contra h
    obtain ⟨q,hq,hf,hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have dsum : q ∣ 2*v^2 := sum ▸ dvd_add hf hg
    have ddiff : q ∣ 2*M := (Nat.dvd_add_iff_right hf).mpr (diff ▸ hg)
    by_cases q2 : q ∣ 2
    · have qeq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp q2
      subst q
      have em : 2 ∣ M := ⟨4*k^4, by dsimp [M]; ring⟩
      exact (hvo.pow (n := 2)).not_two_dvd_nat ((Nat.dvd_add_left em).mp hg)
    · have hqv := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp dsum).resolve_left q2)
      have hqm : q ∣ M := (hq.dvd_mul.mp ddiff).resolve_left q2
      have hq8 : ¬ q ∣ 8 := fun h => q2 (hq.dvd_of_dvd_pow (n := 3) h)
      have hqk := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hqm).resolve_left hq8)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqk,hqv⟩) hcop
  have kunit : (k : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff k 3).mp hk3
  have sq_unit : ∀ w : ZMod 3, w ≠ 0 → w^2=1 := by decide
  have km4 : (k : ZMod 3)^4=1 := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul, sq_unit _ kunit, one_pow]
  have hM : (M : ZMod 3)=2 := by dsimp [M]; push_cast; rw [km4]; decide
  have zz := congrArg (fun n : ℕ => (n : ZMod 3)) eqn
  push_cast at zz
  rw [km4] at zz
  have vv : (v : ZMod 3) ≠ 0 := by
    intro hv
    rw [hv] at zz
    norm_num at zz
    revert zz
    generalize (t : ZMod 3) = z
    decide +revert
  have hfg := congrArg (fun n : ℕ => (n : ZMod 3)) sub
  push_cast at hfg
  rw [hM, sq_unit _ vv] at hfg
  have f2 : (f : ZMod 3) = 2 :=
    (by decide : ∀ z : ZMod 3, z+2=1 → z=2) _ hfg
  have g3 : 3 ∣ g := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (((v^2+M : ℕ) : ZMod 3)) = 0
    push_cast
    rw [hM, sq_unit _ vv]
    decide
  obtain ⟨G,hG⟩ := g3
  have cop' : f.Coprime G := copfg.coprime_dvd_right (hG ▸ dvd_mul_left _ _)
  have he : f*G=t^2 := by rw [hG] at prod; nlinarith
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop'.gcd_eq_one) he
  rw [hw] at f2
  push_cast at f2
  exact (by decide : ∀ z : ZMod 3, z^2 ≠ 2) _ f2

/-- If the primitive endpoints have even difference, the ramified branch
is compulsory. This follows by factoring the unramified quartic cover
over the integers and using the impossible square class 2 modulo 3. -/
theorem even_cube_gap_forces_three {a b c : ℕ} (hb : 0 < b) (hcop : a.Coprime c)
    (eqn : a^3 + b^4 = c^3) (heven : 2 ∣ c-a) : 3 ∣ c-a := by
  obtain ⟨u,v,hu,hv,hcopuv,h | h⟩ := cube_gap_quartic_descent hb hcop eqn
  · obtain ⟨hn,hs,hf,_⟩ := h
    have eu := Nat.prime_two.dvd_of_dvd_pow (hs ▸ heven : 2 ∣ u^4)
    obtain ⟨k,hk⟩ := eu
    have he' : 2 ∣ u := ⟨k,hk⟩
    have vo : Odd v := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) he' (even_iff_two_dvd.mp he)) hcopuv
    have k3 : ¬ 3 ∣ k := fun hd => hn (hs ▸ dvd_pow (hk ▸ dvd_mul_of_dvd_right hd 2) (by decide))
    have ac : a < c := by
      by_contra! hh
      have hle := Nat.pow_le_pow_left hh 3
      have pos := Nat.pow_pos hb (n := 4)
      omega
    have cf : c=a+u^4 := by omega
    have pos : 0 < a+8*k^4 := by
      have kk : 0 < k := by omega
      positivity
    apply False.elim
    apply no_even_unramified_quartic_cover pos
      (hcopuv.coprime_dvd_left (hk ▸ dvd_mul_left _ _)) vo k3
    rw [cf, hk] at hf
    nlinarith
  · exact h.1

/-- Exact descent to two binary quartic covers. The auxiliary integer
c+a must have the displayed square, so a point on a cover retains the
original scale and recovers the candidate equation in the reverse direction. -/
theorem cube_gap_quartic_covers_iff {a b c : ℕ} (hb : 0 < b) (hac : a < c)
    (hcop : a.Coprime c) : a^3+b^4=c^3 ↔
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧
    ((Odd u ∧ ¬ 3 ∣ u ∧ c-a=u^4 ∧ 4*v^4=u^8+3*(c+a)^2 ∧ b=u*v) ∨
     (¬ 3 ∣ v ∧ c-a=27*u^4 ∧ 4*v^4=(c+a)^2+243*u^8 ∧ b=3*u*v)) := by
  constructor
  · intro he
    obtain ⟨u,v,hu,hv,cop,branches⟩ := cube_gap_quartic_descent hb hcop he
    refine ⟨u,v,hu,hv,cop,?_⟩
    rcases branches with ⟨h3,hs,hf,hm⟩ | ⟨_,hs,hf,hm,h3⟩
    · have hodd : Odd u := by
        apply Nat.not_even_iff_odd.mp
        intro e
        exact h3 (even_cube_gap_forces_three hb hcop he
          (hs ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide)))
      have cf : c=a+u^4 := by omega
      exact Or.inl ⟨hodd,fun h => h3 (hs ▸ dvd_pow h (by decide)),hs,by
        rw [cf] at hf ⊢; nlinarith,hm⟩
    · have cf : c=a+27*u^4 := by omega
      exact Or.inr ⟨h3,hs,by rw [cf] at hf ⊢; nlinarith,hm⟩
  · rintro ⟨u,v,_,_,_,(⟨_,_,hs,hf,hb'⟩ | ⟨_,hs,hf,hb'⟩)⟩
    · have cf : c=a+u^4 := by omega
      rw [cf] at hf ⊢
      rw [hb']
      nlinarith [congrArg (fun w : ℕ => w*u^4) hf]
    · have cf : c=a+27*u^4 := by omega
      rw [cf] at hf ⊢
      rw [hb']
      nlinarith [congrArg (fun w : ℕ => w*u^4) hf]

private theorem separate_coprime_octics {s f b : ℕ} (hcop : s.Coprime f) (he : s*f=b^8) :
    ∃ u v : ℕ, s=u^8 ∧ f=v^8 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) he
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans he)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (8:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow, ← hu, ← hv, he]

private theorem three_twisted_octics {x y u : ℕ} (hcop : x.Coprime y) (h3 : ¬ 3 ∣ x)
    (he : x*y = 243*u^8) :
    ∃ s t : ℕ, x=s^8 ∧ y=243*t^8 ∧ u=s*t ∧ s.Coprime t := by
  have cop3 : x.Coprime 3 := Nat.Coprime.symm ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3)
  have cop' : x.Coprime (27*y) := (cop3.pow_right 3).mul_right hcop
  have adj : x*(27*y)=(3*u)^8 := by nlinarith [congrArg (fun n : ℕ => 27*n) he]
  obtain ⟨s,T,hx,hy,hu⟩ := separate_coprime_octics cop' adj
  have dd : 3 ∣ T := (by decide : Nat.Prime 3).dvd_of_dvd_pow
    (hy ▸ show 3 ∣ 27*y from ⟨9*y,by ring⟩)
  obtain ⟨t, ht⟩ := dd
  rw [ht] at hy hu
  have hy' : y=243*t^8 := by nlinarith
  refine ⟨s,t,hx,hy',by nlinarith,?_⟩
  by_contra bad
  obtain ⟨q,hq,hqs,hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hx ▸ dvd_pow hqs (by decide),
    hy' ▸ dvd_mul_of_dvd_right (dvd_pow hqt (by decide)) 243⟩) hcop

/-- On the odd ramified branch, coprime factorization of the quartic
produces a binary octic, including the square class of its scale. -/
theorem odd_ramified_cube_gap_octic {d u v : ℕ} (hu : 0<u) (huo : Odd u)
    (h3 : ¬ 3 ∣ v) (hc : u.Coprime v)
    (eqn : 4*v^4=d^2+243*u^8) :
    ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=s*t ∧ (2*v)^2=s^8+243*t^8 ∧
      ((2*v^2-d=s^8 ∧ 2*v^2+d=243*t^8) ∨ (2*v^2+d=s^8 ∧ 2*v^2-d=243*t^8)) := by
  have lt : d<2*v^2 := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    have pos := Nat.pow_pos hu (n := 8)
    nlinarith
  let L := 2*v^2-d
  let R := 2*v^2+d
  have sub : L+d=2*v^2 := Nat.sub_add_cancel lt.le
  have sum : L+R=4*v^2 := by dsimp [R]; omega
  have prod : L*R=243*u^8 := by
    change L*(2*v^2+d)=_
    nlinarith [congrArg (fun n : ℕ => n*(2*v^2+d)) sub]
  have copLR : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hL,hR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hd := sum ▸ dvd_add hL hR
    have hd' : q ∣ 243*u^8 := prod ▸ dvd_mul_of_dvd_left hL R
    rcases hq.dvd_mul.mp hd with h4 | hv
    · have h2 : q ∣ 2 := hq.dvd_of_dvd_pow (n := 2) h4
      have qe := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
      subst q
      exact ((by decide : Odd 243).mul (huo.pow (n:=8))).not_two_dvd_nat hd'
    · have hqv := hq.dvd_of_dvd_pow hv
      rcases hq.dvd_mul.mp hd' with h243 | hqu
      · have h3' : q ∣ 3 := hq.dvd_of_dvd_pow (n:=5) h243
        exact h3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h3' ▸ hqv)
      · exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨q,hq,hq.dvd_of_dvd_pow hqu,hqv⟩) hc
  have build {x y : ℕ} (co : x.Coprime y) (hx3 : ¬ 3 ∣ x)
      (fac : x*y=243*u^8) (su : x+y=4*v^2) :
      ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=s*t ∧ (2*v)^2=s^8+243*t^8 ∧
        x=s^8 ∧ y=243*t^8 := by
    obtain ⟨s,t,hs,ht,hu',cst⟩ := three_twisted_octics co hx3 fac
    have pos : 0<s ∧ 0<t := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨s,t,pos.1,pos.2,cst,hu',by rw [← hs,← ht,su]; ring,hs,ht⟩
  by_cases hL : 3 ∣ L
  · have hR : ¬ 3 ∣ R := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) hL h) copLR
    obtain ⟨s,t,hs,ht,cst,eq,he,hR',hL'⟩ := build copLR.symm hR
      ((mul_comm ..).trans prod) ((add_comm ..).trans sum)
    exact ⟨s,t,hs,ht,cst,eq,he,Or.inr ⟨hR',hL'⟩⟩
  · obtain ⟨s,t,hs,ht,cst,eq,he,hL',hR'⟩ := build copLR hL prod sum
    exact ⟨s,t,hs,ht,cst,eq,he,Or.inl ⟨hL',hR'⟩⟩

/-- At the odd ramified primitive gaps the rational square X=(s/t)² lies
on the explicit genus-two quotient Y²=X⁵+243X of a binary octic. Both
coordinates are reconstructed from the integer factors. -/
theorem odd_ramified_gap_genus_two {a b c : ℕ} (hb : 0<b) (hcop : a.Coprime c)
    (he : a^3+b^4=c^3) (h3 : 3 ∣ c-a) (ho : Odd (c-a)) :
    ∃ s t v : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ c-a=27*(s*t)^4 ∧ b=3*(s*t)*v ∧
      (2*v)^2=s^8+243*t^8 ∧
      let X := ((s:ℚ)/t)^2
      let Y := ((s:ℚ)/t)*(2*(v:ℚ)/t^4)
      Y^2=X^5+243*X := by
  have ac : a<c := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 3
    have pos := Nat.pow_pos hb (n:=4)
    omega
  obtain ⟨u,v,hu,_,cop,h | ⟨hv3,hs,curve,bval⟩⟩ := (cube_gap_quartic_covers_iff hb ac hcop).mp he
  · exact False.elim (h.2.1 ((by decide : Nat.Prime 3).dvd_of_dvd_pow (h.2.2.1 ▸ h3)))
  have uodd : Odd u := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact ho.not_two_dvd_nat (hs ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 27)
  obtain ⟨s,t,hs0,ht0,cst,hu',octic,_⟩ := odd_ramified_cube_gap_octic hu uodd hv3 cop curve
  refine ⟨s,t,v,hs0,ht0,cst,hu' ▸ hs,hu' ▸ bval,octic,?_⟩
  have hq : (2*(v:ℚ))^2=(s:ℚ)^8+243*(t:ℚ)^8 := by exact_mod_cast octic
  have t0 : (t:ℚ) ≠ 0 := by exact_mod_cast ht0.ne'
  dsimp only
  field_simp [t0]
  linear_combination hq

end BealLayers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1.H1 := by
  intro a b c i j r ha hb hc hab hac hbc hr eqn
  refine ⟨?_, ?_, ?_⟩
  · intro n hn hn3 hA hB hC
    exact BealLayers.no_prime_power_output_on_odd_marks ha hb hab hn hn3 hr hA hB hC eqn
  · intro p hp ho hC
    exact ⟨fun hA => BealLayers.odd_common_marks_force_prime ha hb hac hp ho hA hC eqn,
      fun hB => BealLayers.odd_common_marks_force_prime hb ha hbc hp ho hB hC (by rwa [add_comm])⟩
  · intro n hn hA hB hC
    exact BealLayers.no_common_cubic_or_quartic_marks ha hb hc hn hA hB hC eqn
