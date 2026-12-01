import OMAStatements.S_mo_136742
import Mathlib

namespace PPHelp
open OMA.S_mo_136742
open Finset

def T (m : ℕ) : ℕ := ∑ i ∈ m.properDivisors, i

def PRep (m y : ℕ) : Prop := ∃ t ⊆ m.properDivisors, ∑ i ∈ t, i = y

def Good (m : ℕ) : Prop := ∀ y, 3 ≤ y → y + 3 ≤ T m → PRep m y

lemma prep_zero (m : ℕ) : PRep m 0 := ⟨∅, empty_subset _, sum_empty⟩

lemma prep_one {m : ℕ} (h : 1 < m) : PRep m 1 :=
  ⟨{1}, by simpa [Nat.mem_properDivisors] using h, by simp⟩

lemma prep_compl {n z : ℕ} (h : PRep n z) : PRep n (T n - z) := by
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨n.properDivisors \ t, sdiff_subset, ?_⟩
  have h := sum_sdiff (f := fun i : ℕ => i) ht
  beta_reduce at h
  simp only [T]
  omega

lemma prep_le {n z : ℕ} (h : PRep n z) : z ≤ T n := by
  obtain ⟨t, ht, rfl⟩ := h
  unfold T
  exact sum_le_sum_of_subset ht

lemma T_add (m : ℕ) : ∑ i ∈ m.divisors, i = T m + m :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self

lemma T_mul {m q : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) :
    T (m * q) = m + (q + 1) * T m := by
  have hc : Nat.Coprime m q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqm).symm
  have h1 : ∑ d ∈ (m * q).divisors, d = (∑ d ∈ m.divisors, d) * ∑ d ∈ q.divisors, d := by
    exact Nat.Coprime.sum_divisors_mul hc
  have h2 : ∑ i ∈ q.divisors, i = q + 1 := by
    rw [hq.divisors, sum_pair hq.one_lt.ne]; omega
  rw [T_add, T_add, h2] at h1
  have h3 : (T m + m) * (q + 1) = m + (q + 1) * T m + m * q := by ring
  omega

lemma comb {m q : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) {A B : Finset ℕ}
    (hA : A ⊆ m.divisors) (hB : B ⊆ m.properDivisors) :
    PRep (m * q) (∑ i ∈ A, i + q * ∑ i ∈ B, i) := by
  have hq2 := hq.two_le
  have hdisj : Disjoint A (B.image (fun d => q * d)) := by
    rw [disjoint_left]
    intro d hd hd2
    obtain ⟨e, he, rfl⟩ := mem_image.mp hd2
    have h1 := Nat.mem_divisors.mp (hA hd)
    exact hqm (dvd_trans (dvd_mul_right q e) h1.1)
  refine ⟨A ∪ B.image (fun d => q * d), ?_, ?_⟩
  · intro d hd
    rw [mem_union, mem_image] at hd
    rw [Nat.mem_properDivisors]
    rcases hd with hd | ⟨e, he, rfl⟩
    · have h1 := Nat.mem_divisors.mp (hA hd)
      refine ⟨Dvd.dvd.mul_right h1.1 q, ?_⟩
      have h2 := Nat.le_of_dvd hm h1.1
      have h3 := Nat.mul_le_mul_left m hq2
      omega
    · have h1 := Nat.mem_properDivisors.mp (hB he)
      refine ⟨?_, ?_⟩
      · rw [mul_comm m q]; exact Nat.mul_dvd_mul_left q h1.1
      · nlinarith [h1.2, hq.pos]
  · rw [sum_union hdisj,
      sum_image (by intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left hq.pos h), mul_sum]

lemma comb1 {m q a b : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m)
    (ha : PRep m a) (hb : PRep m b) :
    PRep (m * q) (a + q * b) ∧ PRep (m * q) (m + a + q * b) := by
  obtain ⟨ta, hta, rfl⟩ := ha
  obtain ⟨tb, htb, rfl⟩ := hb
  have hsub : ta ⊆ m.divisors := fun x hx => Nat.properDivisors_subset_divisors (hta hx)
  refine ⟨comb hq hqm hm hsub htb, ?_⟩
  have hnot : m ∉ ta := fun h => lt_irrefl _ (Nat.mem_properDivisors.mp (hta h)).2
  have hA : insert m ta ⊆ m.divisors := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · rw [h]; exact Nat.mem_divisors_self _ hm.ne'
    · exact hsub h
  have := comb hq hqm hm hA htb
  rwa [sum_insert hnot] at this

lemma arith_mid (q t z : ℕ) (hq : 2 ≤ q) (hT : 2 * q + 5 ≤ t) (hz : 3 ≤ z)
    (hz2 : z ≤ (q + 1) * (t - 3)) :
    ∃ a b, 3 ≤ a ∧ a + 3 ≤ t ∧ (b = 0 ∨ b = 1 ∨ (3 ≤ b ∧ b + 3 ≤ t)) ∧ z = a + q * b := by
  obtain ⟨d, e, hde, he⟩ : ∃ d e, q * d + e = z - 3 ∧ e < q :=
    ⟨_, _, Nat.div_add_mod _ _, Nat.mod_lt _ (by omega)⟩
  by_cases h : d ≤ t - 3
  · by_cases h2 : d = 2
    · subst h2
      exact ⟨3 + e + q, 1, by omega, by omega, by omega, by omega⟩
    · exact ⟨3 + e, d, by omega, by omega, by omega, by omega⟩
  · have h1 : q * (t - 3) + q ≤ q * d := by
      have h3 : (t - 3) + 1 ≤ d := by omega
      calc q * (t - 3) + q = q * ((t - 3) + 1) := by ring
        _ ≤ q * d := Nat.mul_le_mul_left q h3
    have h2 : (q + 1) * (t - 3) = q * (t - 3) + (t - 3) := by ring
    rw [h2] at hz2
    exact ⟨z - q * (t - 3), t - 3, by omega, by omega, by omega, by omega⟩

lemma good_mul {m q : ℕ} (hG : Good m) (hm : 1 < m) (hq : q.Prime) (hqm : ¬ q ∣ m)
    (hT : 2 * q + 5 ≤ T m) (h3 : m + 12 ≤ 3 * T m) : Good (m * q) := by
  have hq2 := hq.two_le
  have key : ∀ z, 3 ≤ z → z ≤ (q + 1) * (T m - 3) →
      PRep (m * q) z ∧ PRep (m * q) (m + z) := by
    intro z hz hz2
    obtain ⟨a, b, ha1, ha2, hb, hzab⟩ := arith_mid q (T m) z hq2 hT hz hz2
    have hpa : PRep m a := hG a ha1 ha2
    have hpb : PRep m b := by
      rcases hb with hb | hb | ⟨hb1, hb2⟩
      · rw [hb]; exact prep_zero m
      · rw [hb]; exact prep_one hm
      · exact hG b hb1 hb2
    have h := comb1 hq hqm (by omega) hpa hpb
    rw [add_assoc, ← hzab] at h
    exact h
  intro y hy3 hyT
  rw [T_mul hq hqm] at hyT
  have e1 : (q + 1) * T m = (q + 1) * (T m - 3) + 3 * (q + 1) := by
    have h : T m = (T m - 3) + 3 := by omega
    conv_lhs => rw [h]
    ring
  have e2 : 3 * (T m - 3) ≤ (q + 1) * (T m - 3) := Nat.mul_le_mul_right _ (by omega)
  have e3 : (q + 1) * 3 ≤ (q + 1) * (T m - 3) := Nat.mul_le_mul_left _ (by omega)
  by_cases c1 : y ≤ (q + 1) * (T m - 3)
  · exact (key y hy3 c1).1
  by_cases c2 : y ≤ m + (q + 1) * (T m - 3)
  · have h := (key (y - m) (by omega) (by omega)).2
    rwa [show m + (y - m) = y by omega] at h
  · have h1 := (key (m + (q + 1) * T m - y) (by omega) (by omega)).1
    have h2 := prep_compl h1
    rw [T_mul hq hqm] at h2
    rwa [show m + (q + 1) * T m - (m + (q + 1) * T m - y) = y by omega] at h2

lemma arith_fin (m t δ r : ℕ) (hm : m = t + δ) (hr : 2 ≤ r) (h1 : r * δ < m + 3)
    (h10 : 10 * r ≤ m + t) (h3 : 2 * m + 25 ≤ 3 * t) :
    ∃ c, 3 ≤ c ∧ c + 3 ≤ t ∧ m + 3 ≤ r * δ + r * c ∧ r * δ + r * c + 3 ≤ m + t := by
  obtain ⟨k, e, hke, he⟩ : ∃ k e, r * k + e = (m + 3 - r * δ) + r - 1 ∧ e < r :=
    ⟨_, _, Nat.div_add_mod _ _, Nat.mod_lt _ (by omega)⟩
  by_cases hk : k ≤ 3
  · have h5 := Nat.mul_le_mul_left r hk
    exact ⟨3, by omega, by omega, by omega, by omega⟩
  · have h5 := Nat.mul_le_mul_right k hr
    exact ⟨k, by omega, by omega, by omega, by omega⟩

lemma finish {m r : ℕ} (hG : Good m) (hm : 1 < m) (hr : r.Prime) (hrm : ¬ r ∣ m)
    (hd : T m < m) (h1 : r * (m - T m) ≤ m + T m) (h3 : 2 * m + 25 ≤ 3 * T m)
    (h10 : 10 ∣ m - T m) (hs10 : 10 ∣ m + T m) : (m * r).Pseudoperfect := by
  have hr2 := hr.two_le
  unfold Nat.Pseudoperfect
  refine ⟨Nat.mul_pos (by omega) (by omega), ?_⟩
  change PRep (m * r) (m * r)
  obtain ⟨δ, hδ⟩ : ∃ δ, m = T m + δ := ⟨m - T m, by omega⟩
  have hδ' : m - T m = δ := by omega
  rw [hδ'] at h1 h10
  have em : m * r = r * T m + r * δ := by
    rw [mul_comm, ← Nat.mul_add, ← hδ]
  have hd10 : 10 ≤ δ := Nat.le_of_dvd (by omega) h10
  have h10r : 10 * r ≤ r * δ := by rw [mul_comm]; exact Nat.mul_le_mul_left r hd10
  have hmod : 10 ∣ r * δ := Dvd.dvd.mul_left h10 r
  by_cases c0 : r * δ = m + T m
  · have h := comb hr hrm (by omega) (Subset.refl m.divisors) (Subset.refl m.properDivisors)
    rw [T_add] at h
    have e : T m + m + r * ∑ i ∈ m.properDivisors, i = m * r := by
      change T m + m + r * T m = m * r
      omega
    rwa [e] at h
  have hlt : r * δ + 3 ≤ m + T m := by omega
  obtain ⟨c, hc, hc1, hc2⟩ :
      ∃ c, PRep m c ∧ m + 3 ≤ r * δ + r * c ∧ r * δ + r * c + 3 ≤ m + T m := by
    by_cases c1 : m + 3 ≤ r * δ
    · exact ⟨0, prep_zero m, by omega, by omega⟩
    · obtain ⟨c, k1, k2, k3, k4⟩ :=
        arith_fin m (T m) δ r hδ hr2 (by omega) (by omega) h3
      exact ⟨c, hG c k1 k2, k3, k4⟩
  have hpa : PRep m (r * δ + r * c - m) := hG _ (by omega) (by omega)
  have hpb := prep_compl hc
  have hcle := prep_le hc
  have h := (comb1 hr hrm (by omega) hpa hpb).2
  have e2 : r * (T m - c) + r * c = r * T m := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hcle]
  rwa [show m + (r * δ + r * c - m) + r * (T m - c) = m * r by omega] at h

lemma not_pp_of_dvd {m d : ℕ} (hd : d ∣ m) (hm : 0 < m) (hT : T m < m) :
    ¬ d.Pseudoperfect := by
  rintro ⟨hd0, t, ht, hs⟩
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hsub : t.image (fun e => e * k) ⊆ (d * k).properDivisors := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    have h1 := Nat.mem_properDivisors.mp (ht he)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right h1.1 k, by nlinarith [h1.2]⟩
  have hsum : ∑ i ∈ t.image (fun e => e * k), i = d * k := by
    rw [sum_image (by intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_right hk h), ← sum_mul, hs]
  have h := sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  beta_reduce at h
  unfold T at hT
  rw [hsum] at h
  omega

lemma exists_prim : ∀ n : ℕ, n.Pseudoperfect → ∃ d, d ∣ n ∧ IsPrimitivePseudoperfect d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : ∀ d ∈ n.properDivisors, ¬ d.Pseudoperfect
    · exact ⟨n, dvd_rfl, hn, h⟩
    · push Not at h
      obtain ⟨d, hd, hdp⟩ := h
      have hd' := Nat.mem_properDivisors.mp hd
      obtain ⟨e, he, hep⟩ := ih d hd'.2 hdp
      exact ⟨e, dvd_trans he hd'.1, hep⟩

def reach : List ℕ → ℕ
  | [] => 1
  | d :: l => reach l ||| (reach l <<< d)

theorem reach_spec : ∀ (l : List ℕ) (y : ℕ), (reach l).testBit y = true →
    ∃ l' : List ℕ, l'.Sublist l ∧ l'.sum = y
  | [], y, h => by
    simp only [reach] at h
    have hy := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact ⟨[], List.Sublist.refl _, by rw [hy]; rfl⟩
  | d :: l, y, h => by
    simp only [reach, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hd, h⟩
    · obtain ⟨l', hl, hs⟩ := reach_spec l y h
      exact ⟨l', List.Sublist.cons d hl, hs⟩
    · obtain ⟨l', hl, hs⟩ := reach_spec l (y - d) h
      exact ⟨d :: l', List.Sublist.cons_cons d hl, by rw [List.sum_cons, hs]; omega⟩

lemma T315 : T 315 = 309 := by
  simp only [T, Nat.properDivisors_ofNat]
  rfl

def L315 : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105]

lemma good315 : Good 315 := by
  intro y h3 hT
  rw [T315] at hT
  have hmask : (reach L315 >>> 3) % 2 ^ 304 = 2 ^ 304 - 1 := by decide
  have hb : (reach L315).testBit y = true := by
    have h1 : ((reach L315 >>> 3) % 2 ^ 304).testBit (y - 3) = true := by
      rw [hmask, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true] at h1
    rw [show 3 + (y - 3) = y by omega] at h1
    exact h1.2
  obtain ⟨l', hl, hs⟩ := reach_spec L315 y hb
  refine ⟨l'.toFinset, ?_, ?_⟩
  · intro d hd
    have hd' : d ∈ L315 := hl.subset (List.mem_toFinset.mp hd)
    simp only [L315, List.mem_cons, List.not_mem_nil, or_false] at hd'
    rw [Nat.mem_properDivisors]
    rcases hd' with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  · have hnd : l'.Nodup := List.Nodup.sublist hl (by decide)
    rw [List.sum_toFinset (fun i => i) hnd]
    simpa using hs

structure Inv (m K : ℕ) : Prop where
  big : 315 ≤ K
  one_lt : 1 < m
  odd : Odd m
  five : 5 ∣ m
  ten : 10 ∣ m + T m
  defi : T m < m
  ratio : 2 * m + 25 ≤ 3 * T m
  good : Good m
  primes : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ K
  small : ∀ p : ℕ, p.Prime → p ≤ K → p * (m - T m) ≤ m + T m

lemma inv_mod {m K : ℕ} (hI : Inv m K) : 10 ∣ m - T m := by
  obtain ⟨k, hk⟩ := hI.odd
  have h1 := hI.five
  have h2 := hI.ten
  have h3 := hI.defi
  omega

lemma T_base : T (315 * 109) = 34305 := by
  have h := T_mul (m := 315) (q := 109) (by norm_num) (by norm_num)
  rw [T315] at h
  exact h.trans (by norm_num)

lemma inv_base : Inv (315 * 109) 315 := by
  have hT := T_base
  refine ⟨le_refl _, by norm_num, ⟨17167, by norm_num⟩, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT]; norm_num
  · rw [hT]; norm_num
  · rw [hT]; norm_num
  · exact good_mul good315 (by norm_num) (by norm_num) (by norm_num)
      (by rw [T315]; norm_num) (by rw [T315]; norm_num)
  · intro p hp hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · exact Nat.le_of_dvd (by norm_num) h
    · have := Nat.le_of_dvd (by norm_num) h
      omega
  · intro p hp hpK
    have h30 : 315 * 109 - 34305 = 30 := by norm_num
    rw [hT, h30]
    omega

lemma goodP {m K r : ℕ} (hI : Inv m K) (hr : r.Prime) (hK : K < r)
    (h1 : r * (m - T m) ≤ m + T m) :
    ∃ d, Odd d ∧ IsPrimitivePseudoperfect d ∧ r ≤ d := by
  have hbig := hI.big
  have hm1 := hI.one_lt
  have hrm : ¬ r ∣ m := fun h => by
    have := hI.primes r hr h
    omega
  have hpp := finish hI.good hI.one_lt hr hrm hI.defi h1 hI.ratio (inv_mod hI) hI.ten
  obtain ⟨d, hd, hdp⟩ := exists_prim _ hpp
  have hrodd : Odd r := hr.odd_of_ne_two (by omega)
  have hodd : Odd (m * r) := hI.odd.mul hrodd
  have hrd : r ∣ d := by
    by_contra h
    have hc : Nat.Coprime d r := ((Nat.Prime.coprime_iff_not_dvd hr).mpr h).symm
    have hdm : d ∣ m := (Nat.Coprime.dvd_mul_right hc).mp hd
    exact not_pp_of_dvd hdm (by omega) hI.defi hdp.1
  have hdpos : 0 < d := hdp.1.1
  exact ⟨d, Odd.of_dvd_nat hodd hd, hdp, Nat.le_of_dvd hdpos hrd⟩

lemma inv_step {m K r : ℕ} (hI : Inv m K) (hrK : r = K + 1) (hr : r.Prime)
    (hs : m + T m < r * (m - T m)) : Inv (m * r) r := by
  have hbig := hI.big
  have hm1 := hI.one_lt
  have hdef := hI.defi
  have hrat := hI.ratio
  have hrm : ¬ r ∣ m := fun h => by
    have := hI.primes r hr h
    omega
  have hmod := inv_mod hI
  have hrodd : Odd r := hr.odd_of_ne_two (by omega)
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (r / 2) (by omega)
  obtain ⟨j, hj⟩ := hrodd
  have hpK : p ≤ K := by omega
  have hps := hI.small p hp hpK
  obtain ⟨δ, hδ⟩ : ∃ δ, m = T m + δ := ⟨m - T m, by omega⟩
  have hδ' : m - T m = δ := by omega
  rw [hδ'] at hs hps hmod
  have hd10 : 10 ≤ δ := Nat.le_of_dvd (by omega) hmod
  have hrp : r * δ ≤ 2 * (p * δ) := by
    have h : r ≤ 2 * p := by omega
    calc r * δ ≤ 2 * p * δ := Nat.mul_le_mul_right δ h
      _ = 2 * (p * δ) := by ring
  have h10r : 10 * r ≤ r * δ := by rw [mul_comm]; exact Nat.mul_le_mul_left r hd10
  have em : m * r = r * T m + r * δ := by
    rw [mul_comm, ← Nat.mul_add, ← hδ]
  have hTm : T (m * r) = m + (r + 1) * T m := T_mul hr hrm
  have e1 : (r + 1) * T m = r * T m + T m := by ring
  have hT2 : 2 * r + 5 ≤ T m := by omega
  have hr3 : 2 * (m * r) + 25 * r ≤ 3 * (r * T m) := by
    have h := Nat.mul_le_mul_left r hrat
    linarith
  rw [em] at hr3
  have hX : m * r - T (m * r) ≤ m + T m := by
    rw [hTm, e1, em]; omega
  have hY : r * (m + T m) ≤ m * r + T (m * r) := by
    rw [hTm]; nlinarith
  refine ⟨by omega, ?_, hI.odd.mul ⟨j, hj⟩, Dvd.dvd.mul_right hI.five r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [em]; omega
  · have h : m * r + T (m * r) = (r + 1) * (m + T m) := by rw [hTm]; ring
    rw [h]; exact Dvd.dvd.mul_left hI.ten _
  · rw [hTm, e1, em]; omega
  · rw [hTm, e1, em]; omega
  · exact good_mul hI.good hm1 hr hrm hT2 (by omega)
  · intro q hq hqd
    rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
    · have := hI.primes q hq h
      omega
    · exact Nat.le_of_dvd hr.pos h
  · intro q hq hqr
    calc q * (m * r - T (m * r)) ≤ r * (m + T m) := Nat.mul_le_mul hqr hX
      _ ≤ _ := hY

lemma real_step (a t r : ℝ) (ha : 0 < a) (hr : 0 < r) (ht : 0 ≤ t) :
    (a + t) / a + 1 / r ≤ (a * r + (a + (r + 1) * t)) / (a * r) := by
  rw [div_add_div _ _ ha.ne' hr.ne', div_le_div_iff₀ (mul_pos ha hr) (mul_pos ha hr)]
  nlinarith [mul_nonneg (mul_pos ha hr).le ht]

lemma chain (N : ℕ) (hN : 315 ≤ N)
    (H : ∀ d, Odd d → IsPrimitivePseudoperfect d → d ≤ N) (K : ℕ) (hK : 315 ≤ K) :
    ∃ m, Inv m K ∧
      ∑ i ∈ range (K + 1), (if i.Prime ∧ N < i then (1 : ℝ) / (i : ℝ) else 0)
        ≤ ((m + T m : ℕ) : ℝ) / (m : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base =>
    refine ⟨315 * 109, inv_base, ?_⟩
    rw [sum_eq_zero]
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · intro i hi
      have hi' := mem_range.mp hi
      exact if_neg (fun h => by have := h.2; omega)
  | succ K hK ih =>
    obtain ⟨m, hI, hsum⟩ := ih
    have hbig := hI.big
    rw [sum_range_succ]
    by_cases hp : (K + 1).Prime
    · by_cases hs : (K + 1) * (m - T m) ≤ m + T m
      · have hNK : ¬ N < K + 1 := by
          intro hlt
          obtain ⟨d, hd1, hd2, hd3⟩ := goodP hI hp (Nat.lt_succ_self K) hs
          have := H d hd1 hd2
          omega
        refine ⟨m, ⟨by omega, hI.one_lt, hI.odd, hI.five, hI.ten, hI.defi, hI.ratio, hI.good,
          fun p hp' hd => by have := hI.primes p hp' hd; omega, ?_⟩, ?_⟩
        · intro p hp' hpK
          rcases Nat.lt_or_ge p (K + 1) with h | h
          · exact hI.small p hp' (by omega)
          · have hpe : p = K + 1 := by omega
            rw [hpe]; exact hs
        · rw [if_neg (fun h => hNK h.2), add_zero]; exact hsum
      · have hI' := inv_step hI rfl hp (by omega)
        refine ⟨m * (K + 1), hI', ?_⟩
        have hTm : T (m * (K + 1)) = m + (K + 1 + 1) * T m :=
          T_mul hp (fun h => by have := hI.primes _ hp h; omega)
        have hg : (if (K + 1).Prime ∧ N < K + 1 then (1 : ℝ) / ((K + 1 : ℕ) : ℝ) else 0)
            ≤ 1 / ((K + 1 : ℕ) : ℝ) := by
          split_ifs
          · exact le_refl _
          · positivity
        have hm0 : (0 : ℝ) < (m : ℝ) := by
          have := hI.one_lt
          exact_mod_cast (by omega : 0 < m)
        have hr0 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
        have hmain : ((m + T m : ℕ) : ℝ) / (m : ℝ) + 1 / ((K + 1 : ℕ) : ℝ)
            ≤ ((m * (K + 1) + T (m * (K + 1)) : ℕ) : ℝ) / ((m * (K + 1) : ℕ) : ℝ) := by
          have h := real_step (m : ℝ) (T m : ℝ) ((K + 1 : ℕ) : ℝ) hm0 hr0 (by positivity)
          rw [hTm]
          push_cast
          push_cast at h
          linarith
        linarith
    · refine ⟨m, ⟨by omega, hI.one_lt, hI.odd, hI.five, hI.ten, hI.defi, hI.ratio, hI.good,
        fun p hp' hd => by have := hI.primes p hp' hd; omega, ?_⟩, ?_⟩
      · intro p hp' hpK
        rcases Nat.lt_or_ge p (K + 1) with h | h
        · exact hI.small p hp' (by omega)
        · have hpe : p = K + 1 := by omega
          rw [hpe] at hp'
          exact absurd hp' hp
      · rw [if_neg (fun h => hp h.1), add_zero]; exact hsum

theorem main' : {n : ℕ | Odd n ∧ IsPrimitivePseudoperfect n}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N0, hN0⟩ := hfin.bddAbove
  obtain ⟨N, hN, H⟩ : ∃ N, 315 ≤ N ∧ ∀ d, Odd d → IsPrimitivePseudoperfect d → d ≤ N :=
    ⟨N0 + 315, by omega, fun d h1 h2 => by
      have := hN0 ⟨h1, h2⟩
      omega⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ,
      ∀ i, g i = if i.Prime ∧ N < i then (1 : ℝ) / (i : ℝ) else 0 := ⟨_, fun _ => rfl⟩
  have hg0 : ∀ i, 0 ≤ g i := by
    intro i
    rw [hg]
    split_ifs <;> positivity
  have hbound : ∀ n, ∑ i ∈ range n, g i ≤ 2 := by
    intro n
    obtain ⟨m, hI, hsum⟩ := chain N hN H (n + 315) (by omega)
    have h1 : ∑ i ∈ range n, g i ≤ ∑ i ∈ range (n + 315 + 1), g i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => hg0 i)
    have h2 : ((m + T m : ℕ) : ℝ) / (m : ℝ) ≤ 2 := by
      have hm0 : (0 : ℝ) < (m : ℝ) := by
        have := hI.one_lt
        exact_mod_cast (by omega : 0 < m)
      rw [div_le_iff₀ hm0]
      have h3 := hI.defi
      have h4 : m + T m ≤ 2 * m := by omega
      exact_mod_cast h4
    have hsum' : ∑ i ∈ range (n + 315 + 1), g i ≤ ((m + T m : ℕ) : ℝ) / (m : ℝ) := by
      simp only [hg]
      exact hsum
    exact le_trans h1 (le_trans hsum' h2)
  have hsg : Summable g := summable_of_sum_range_le hg0 hbound
  apply not_summable_one_div_on_primes
  have hfs : Summable (fun i =>
      Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / (n : ℝ)) i - g i) := by
    apply summable_of_ne_finset_zero (s := range (N + 1))
    intro i hi
    have hi' : N < i := by
      have := mem_range.not.mp hi
      omega
    rw [hg]
    by_cases hp : i.Prime
    · simp [hp, hi']
    · simp [hp]
  exact (hsg.add hfs).congr (fun i => by simp)

end PPHelp

theorem OMA.solution : type_of% @OMA.S_mo_136742.main := PPHelp.main'
