import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1

Splits step `H2` of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1`
(`223 ∣ n`, `991 ∣ n`, `1783 ∣ n`, thick kernel `2501 / 2500 < ∏ (1 + 5 / z)`, `2 ≤ S.card`,
`padicValNat 2 n % 128 = 64`, `274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n`) into three strictly stronger
subcases `H1`, `H2`, `H3`.

Unconditionally across all three branches, we prove:
1. `67280421310721 ^ 8 ∣ n` with `e % 32 ≠ 16` (`449`) and `e % 128 ≠ 64` (`257`),
2. `3 ≤ S.card` and `S.card ≤ 20`,
3. `∀ z ∈ S, 3151 ≤ z` (from `3 ≤ S.card` and admissibility `≤ 2101 / 2097`), which in turn rules
   out `2617 ∣ n` (since `2617 < 3151` and `11 ∣ 2618`).

Splitting on `n.factorization 274177`:
- `H1` (`n.factorization 274177 % 2 = 1`): forces `137089 ^ 8 ∣ n` (with `e % 32 ≠ 16` and
  `e % 256 ≠ 128`) and a third kernel prime `z ∈ S` with `z ≤ 247683`.
- `H2` (`n.factorization 274177 % 16 = 8`): forces `274177 ^ 8 ∣ n` and a third kernel prime
  `z ∈ S` with `z ≤ 235846`.
- `H3` (`128 ∣ n.factorization 274177`): lifts `274177` through `5`, `2617`, `97`, `193`, `257`
  to `274177 ^ 128 ∣ n` and forces a third kernel prime `z ∈ S` with `z ≤ 235846`.

The Lucas primality certificate for `67280421310721` and the valuation-lifting helpers are adapted
from `@jaredsaintaubin` (PR #39881) and `@adammcarter`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

namespace Erdos1052C23

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

-- Elementary product bounds for kernel cardinality and element bounds.

theorem one_add_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ x ∈ s, 0 ≤ a x) :
    1 + ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 + a x) := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt, Finset.prod_insert hxt]
    have hx : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have ht : 0 ≤ ∑ y ∈ t, a y := Finset.sum_nonneg fun y hy => ha y (Finset.mem_insert_of_mem hy)
    have iht := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy))
    nlinarith

theorem prod_one_add_le_inv_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hs : ∑ x ∈ s, a x < 1) :
    ∏ x ∈ s, (1 + a x) ≤ 1 / (1 - ∑ x ∈ s, a x) := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt] at hs ⊢
    rw [Finset.prod_insert hxt]
    have hx : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have ht : 0 ≤ ∑ y ∈ t, a y := Finset.sum_nonneg fun y hy => ha y (Finset.mem_insert_of_mem hy)
    have hts : ∑ y ∈ t, a y < 1 := by linarith
    have iht := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy)) hts
    have h1 : (1 + a x) * ∏ y ∈ t, (1 + a y) ≤ (1 + a x) * (1 / (1 - ∑ y ∈ t, a y)) :=
      mul_le_mul_of_nonneg_left iht (by linarith)
    refine h1.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem sum_inv_le_of_adm {N : Finset ℕ}
    (hadm1 : ∀ z ∈ N, 128 ≤ z ∧ N.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) ≤ 4 / 2097 := by
  have hle : ∏ z ∈ N, (1 + ((N.card : ℚ) + 3) / (z : ℚ)) ≤
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hz1 : (128 : ℚ) ≤ z := by exact_mod_cast (hadm1 z hz).1
    have hzk : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hk0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (N.card : ℚ) := by linarith
    have hzpos : (0 : ℚ) < z := by linarith
    rw [show 1 + ((N.card : ℚ) + 3) / (z : ℚ) = ((z : ℚ) + (N.card : ℚ) + 3) / (z : ℚ) by
      field_simp; ring]
    rw [div_le_div_iff₀ hzpos hden]
    nlinarith
  have h1 := one_add_sum_le_prod N (fun z => ((N.card : ℚ) + 3) / (z : ℚ))
    (fun z _ => by positivity)
  have h2 : ∑ z ∈ N, (((N.card : ℚ) + 3) / (z : ℚ)) =
      ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  linarith

theorem sum_inv_gt_12505 {S : Finset ℕ}
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    1 / 12505 < ∑ z ∈ S, (1 / (z : ℚ)) := by
  have h5sum : ∑ z ∈ S, (5 / (z : ℚ)) = 5 * ∑ z ∈ S, (1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  by_cases h1 : ∑ z ∈ S, (5 / (z : ℚ)) < 1
  · have hup := prod_one_add_le_inv_one_sub S (fun z => 5 / (z : ℚ)) (fun z _ => by positivity) h1
    have hlt : (2501 / 2500 : ℚ) < 1 / (1 - ∑ z ∈ S, (5 / (z : ℚ))) := lt_of_lt_of_le hthick hup
    rw [lt_div_iff₀ (by linarith)] at hlt
    linarith
  · linarith

theorem card_le_20 {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hs : 1 / 12505 < ∑ z ∈ S, (1 / (z : ℚ))) :
    S.card ≤ 20 := by
  have hadm := sum_inv_le_of_adm hadm1 hadm2
  by_contra hgt
  have h24 : (24 : ℚ) ≤ (S.card : ℚ) + 3 := by exact_mod_cast (by omega : 24 ≤ S.card + 3)
  have hpos : (0 : ℚ) < (S.card : ℚ) + 3 := by linarith
  have h1 : (24 : ℚ) * (1 / 12505) ≤ ((S.card : ℚ) + 3) * (1 / 12505) :=
    mul_le_mul_of_nonneg_right h24 (by norm_num)
  have h2 : ((S.card : ℚ) + 3) * (1 / 12505) < ((S.card : ℚ) + 3) * ∑ z ∈ S, (1 / (z : ℚ)) :=
    mul_lt_mul_of_pos_left hs hpos
  linarith

theorem card_ge_3_of_two_big {S : Finset ℕ} {w : ℕ}
    (hQ : 67280421310721 ∈ S) (hw : w ∈ S) (hne : 67280421310721 ≠ w)
    (hwlo : 137089 ≤ w) (hs : 1 / 12505 < ∑ z ∈ S, (1 / (z : ℚ))) :
    3 ≤ S.card := by
  have hsub : ({67280421310721, w} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hQ
    · exact hw
  have hcard2 : ({67280421310721, w} : Finset ℕ).card = 2 := Finset.card_pair hne
  by_contra hlt
  have hle : S.card ≤ ({67280421310721, w} : Finset ℕ).card := by omega
  have heq : ({67280421310721, w} : Finset ℕ) = S := Finset.eq_of_subset_of_card_le hsub hle
  rw [← heq, Finset.sum_pair hne] at hs
  have hwq : (137089 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hwlo
  have hinv : 1 / (w : ℚ) ≤ 1 / 137089 := one_div_le_one_div_of_le (by norm_num) hwq
  linarith

theorem all_ge_3151 {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hc3 : 3 ≤ S.card) :
    ∀ z ∈ S, 3151 ≤ z := by
  intro z hz
  have h1 : ∏ w ∈ ({z} : Finset ℕ), (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_le_prod_of_subset_of_one_le
      (f := fun w : ℕ => ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)))
      (Finset.singleton_subset_iff.mpr hz)
      (fun w hw => by
        have hwS : w ∈ S := (Finset.mem_singleton.mp hw) ▸ hz
        have hw1 : (128 : ℚ) ≤ w := by exact_mod_cast (hadm1 w hwS).1
        have hwk : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm1 w hwS).2
        exact div_nonneg (by linarith) (by linarith))
      (fun w hw _ => by
        have hwk : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm1 w hw).2
        have hk0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
        rw [one_le_div (by linarith)]
        linarith)
  rw [Finset.prod_singleton] at h1
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := h1.trans hadm2
  have hzk : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
  have hc3q : (3 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hc3
  rw [div_le_iff₀ (by linarith)] at hle
  have h3150 : (3150 : ℚ) < (z : ℚ) := by linarith
  have h3150n : 3150 < z := by exact_mod_cast h3150
  omega

theorem partner_bound {S : Finset ℕ} {w M : ℕ}
    (hQ : 67280421310721 ∈ S) (hw : w ∈ S) (hne : 67280421310721 ≠ w)
    (hcard : S.card ≤ 20) (hs : 1 / 12505 < ∑ z ∈ S, (1 / (z : ℚ)))
    (hM : 18 / ((M + 1 : ℕ) : ℚ) ≤ 1 / 12505 - 1 / 67280421310721 - 1 / (w : ℚ)) :
    ∃ z ∈ S, z ≠ 67280421310721 ∧ z ≠ w ∧ z ≤ M := by
  set S1 := S.erase 67280421310721
  have hw1 : w ∈ S1 := Finset.mem_erase.mpr ⟨hne.symm, hw⟩
  set T := S1.erase w
  have hsum1 : 1 / (67280421310721 : ℚ) + ∑ z ∈ S1, (1 / (z : ℚ)) = ∑ z ∈ S, (1 / (z : ℚ)) :=
    Finset.add_sum_erase S (fun z : ℕ => 1 / (z : ℚ)) hQ
  have hsum2 : 1 / (w : ℚ) + ∑ z ∈ T, (1 / (z : ℚ)) = ∑ z ∈ S1, (1 / (z : ℚ)) :=
    Finset.add_sum_erase S1 (fun z : ℕ => 1 / (z : ℚ)) hw1
  have hTcard : T.card ≤ 18 := by
    have h1 : S1.card = S.card - 1 := Finset.card_erase_of_mem hQ
    have h2 : T.card = S1.card - 1 := Finset.card_erase_of_mem hw1
    omega
  by_contra hall
  push Not at hall
  have hle : ∑ z ∈ T, (1 / (z : ℚ)) ≤ ∑ _z ∈ T, (1 / ((M + 1 : ℕ) : ℚ)) := by
    refine Finset.sum_le_sum fun z hz => ?_
    obtain ⟨hzw, hzS1⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzQ, hzS⟩ := Finset.mem_erase.mp hzS1
    have hzg : ((M + 1 : ℕ) : ℚ) ≤ (z : ℚ) := by
      exact_mod_cast Nat.succ_le_of_lt (hall z hzS hzQ hzw)
    exact one_div_le_one_div_of_le (by positivity) hzg
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have hTcardq : (T.card : ℚ) ≤ 18 := by exact_mod_cast hTcard
  have hmul : (T.card : ℚ) * (1 / ((M + 1 : ℕ) : ℚ)) ≤ 18 * (1 / ((M + 1 : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_right hTcardq (by positivity)
  have h18 : (18 : ℚ) * (1 / ((M + 1 : ℕ) : ℚ)) = 18 / ((M + 1 : ℕ) : ℚ) := by ring
  linarith

-- Unitary-perfect divisor forcing helpers.

lemma odd_multiple_factor {b d m : ℕ} (hd : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have he : m = d * (2 * (m / (2 * d)) + 1) := by
    have hr := Nat.div_add_mod m (2 * d)
    rw [hd] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (show Odd (2 * (m / (2 * d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

lemma component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

lemma required_divisor {n p d q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (he : n.factorization p % (2 * d) = d) : q ∣ n :=
  component_divisor hn hp hpn hq (hqd.trans (odd_multiple_factor he))

lemma excluded_residue {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (hqn : ¬ q ∣ n) : n.factorization p % (2 * d) ≠ d :=
  fun he => hqn (required_divisor hn hp hpn hq hqd he)

lemma excluded_residue_pair {n p r q d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 3151 ≤ z)
    (hp : p.Prime) (hpn : p ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrlt : r < 3151) (hpr : p ≠ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 3151)
    (hqr : q ∣ r + 1) (hqp : q ∣ p ^ d + 1) :
    n.factorization p % (2 * d) ≠ d := by
  intro he
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  have hpM : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩
  have hrM : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩
  have hrnsq : ¬ r ^ 2 ∣ n := fun hsq => by
    have := hge r ((hS r).mpr ⟨hr, hr2, hsq⟩)
    omega
  have hrfac : n.factorization r = 1 := by
    have h1 : 1 ≤ n.factorization r := hr.factorization_pos_of_dvd hpos.ne' hrn
    have hlt2 : n.factorization r < 2 := by
      by_contra hge2
      exact hrnsq ((Nat.pow_dvd_pow r (by omega)).trans (Nat.ordProj_dvd n r))
    omega
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hpM
    · exact hrM
  have hprod_dvd : (1 + p ^ n.factorization p) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    have h1 := Finset.prod_dvd_prod_of_subset ({p, r} : Finset ℕ) n.primeFactors
      (fun x => 1 + x ^ n.factorization x) hsub
    rw [Finset.prod_pair hpr, hs] at h1
    exact h1
  have hdp : q ∣ 1 + p ^ n.factorization p := by
    rw [add_comm]
    exact hqp.trans (odd_multiple_factor he)
  have hdr : q ∣ 1 + r ^ n.factorization r := by
    rw [hrfac, pow_one, add_comm]
    exact hqr
  have hq2dvd : q ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul hdp hdr).trans hprod_dvd
  have hcop : (q ^ 2).Coprime 2 :=
    (hq.coprime_iff_not_dvd.mpr fun hd =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)).pow_left 2
  have hqn2 : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hq2dvd
  have := hge q ((hS q).mpr ⟨hq, hq2, hqn2⟩)
  omega

lemma lift_power_of_two {e d : ℕ} (hd : 0 < d) (h : d ∣ e) (hhalf : e % (2 * d) ≠ d) :
    2 * d ∣ e := by
  obtain ⟨u, hu⟩ := h
  rcases Nat.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨v, by rw [hu, hv]; ring⟩
  · exfalso
    apply hhalf
    have he : e = d + 2 * d * v := by rw [hu, hv]; ring
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma power_divides {n p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hk : k ∣ n.factorization p) : p ^ k ∣ n :=
  Nat.pow_dvd_of_le_of_pow_dvd
    (Nat.le_of_dvd (hp.factorization_pos_of_dvd (sum_udiv_of_isUnitaryPerfect hn).1.ne' hpn) hk)
    (Nat.ordProj_dvd n p)

lemma dvd_pow_add_one_of_eq {q b k : ℕ} (hq : 1 ≤ q)
    (h : (b : ZMod q) ^ k = ((q - 1 : ℕ) : ZMod q)) : q ∣ b ^ k + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h]
  have e : (((q - 1 : ℕ) : ZMod q) + 1) = (((q - 1 + 1 : ℕ) : ZMod q)) := by push_cast; rfl
  rw [e, Nat.sub_add_cancel hq, ZMod.natCast_self]

lemma dvd_pow_add_one_mod {q b r k : ℕ} (hq : 1 ≤ q) (hr : b % q = r)
    (h : (r : ZMod q) ^ k = ((q - 1 : ℕ) : ZMod q)) : q ∣ b ^ k + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← ZMod.natCast_mod b q, hr, h]
  have e : (((q - 1 : ℕ) : ZMod q) + 1) = (((q - 1 + 1 : ℕ) : ZMod q)) := by push_cast; rfl
  rw [e, Nat.sub_add_cancel hq, ZMod.natCast_self]

lemma natCast_ne_one_zmod {P R : ℕ} (hR1 : 1 < R) (hRP : R < P) :
    ((R : ℕ) : ZMod P) ≠ 1 := by
  intro h
  have h1 : R % P = 1 % P := (ZMod.natCast_eq_natCast_iff' R 1 P).mp (by simpa using h)
  rw [Nat.mod_eq_of_lt hRP, Nat.mod_eq_of_lt (by omega)] at h1
  omega

-- Lucas certificate for 67280421310721 (adapted from @jaredsaintaubin PR #39881 / @adammcarter).
theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]; reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem fermat6_Q_powers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (ha : padicValNat 2 n % 128 = 64)
    (hforb : ∀ q : ℕ, q.Prime → q < 1899 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 991, 1783] : List ℕ) → ¬ q ∣ n) :
    67280421310721 ^ 8 ∣ n ∧
    n.factorization 67280421310721 % 32 ≠ 16 ∧
    n.factorization 67280421310721 % 128 ≠ 64 := by
  have he : n.factorization 2 % (2 * 64) = 64 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hQ_dvd : 67280421310721 ∣ 2 ^ 64 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hQn : 67280421310721 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hQ_dvd he
  have h1_109 : n.factorization 67280421310721 % (2 * 1) ≠ 1 :=
    excluded_residue hn prime_67280421310721 hQn (by norm_num)
      (dvd_pow_add_one_mod (r := 108) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 109 (by norm_num) (by norm_num) (by decide))
  have h2_13 : n.factorization 67280421310721 % (2 * 2) ≠ 2 :=
    excluded_residue hn prime_67280421310721 hQn (by norm_num)
      (dvd_pow_add_one_mod (r := 8) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 13 (by norm_num) (by norm_num) (by decide))
  have h4_17 : n.factorization 67280421310721 % (2 * 4) ≠ 4 :=
    excluded_residue hn prime_67280421310721 hQn (by norm_num)
      (dvd_pow_add_one_mod (r := 2) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 17 (by norm_num) (by norm_num) (by decide))
  have h16_449 : n.factorization 67280421310721 % (2 * 16) ≠ 16 :=
    excluded_residue hn prime_67280421310721 hQn (by norm_num)
      (dvd_pow_add_one_mod (r := 347) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 449 (by norm_num) (by norm_num) (by decide))
  have h64_257 : n.factorization 67280421310721 % (2 * 64) ≠ 64 :=
    excluded_residue hn prime_67280421310721 hQn (by norm_num)
      (dvd_pow_add_one_mod (r := 208) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 257 (by norm_num) (by norm_num) (by decide))
  have hx2 := lift_power_of_two (by decide) (one_dvd _) h1_109
  have hx4 := lift_power_of_two (by decide) hx2 h2_13
  have hx8 := lift_power_of_two (by decide) hx4 h4_17
  exact ⟨power_divides hn prime_67280421310721 hQn hx8, h16_449, h64_257⟩

theorem not_dvd_2617 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 3151 ≤ z) (hn11 : ¬ 11 ∣ n) : ¬ 2617 ∣ n := by
  intro hd
  have h2617p : Nat.Prime 2617 := by norm_num
  have hnsq : ¬ 2617 ^ 2 ∣ n := fun hsq => by
    have := hge 2617 ((hS 2617).mpr ⟨h2617p, by norm_num, hsq⟩)
    omega
  have hpos := (sum_udiv_of_isUnitaryPerfect hn).1
  have hfac : n.factorization 2617 = 1 := by
    have h1 : 1 ≤ n.factorization 2617 := h2617p.factorization_pos_of_dvd hpos.ne' hd
    have hlt2 : n.factorization 2617 < 2 := by
      by_contra hge2
      exact hnsq ((Nat.pow_dvd_pow 2617 (by omega)).trans (Nat.ordProj_dvd n 2617))
    omega
  exact hn11 (required_divisor hn h2617p hd (d := 1) (by norm_num) (by norm_num) (by omega))

-- Master 3-way classification for H3.R1.H2.
theorem h3_h2_split {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h19 : 19 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (ha : padicValNat 2 n % 128 = 64)
    (hAB : 274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n)
    (hforb : ∀ q : ℕ, q.Prime → q < 1899 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 991, 1783] : List ℕ) → ¬ q ∣ n) :
    3 ≤ S.card ∧ S.card ≤ 20 ∧ (∀ z ∈ S, 3151 ≤ z) ∧
    67280421310721 ^ 8 ∣ n ∧
    n.factorization 67280421310721 % 32 ≠ 16 ∧
    n.factorization 67280421310721 % 128 ≠ 64 ∧
    ((137089 ^ 8 ∣ n ∧ n.factorization 137089 % 32 ≠ 16 ∧ n.factorization 137089 % 256 ≠ 128 ∧
        ∃ z ∈ S, z ≠ 67280421310721 ∧ z ≠ 137089 ∧ z ≤ 247683) ∨
      (274177 ^ 8 ∣ n ∧ n.factorization 274177 % 16 = 8 ∧
        ∃ z ∈ S, z ≠ 67280421310721 ∧ z ≠ 274177 ∧ z ≤ 235846) ∨
      (274177 ^ 128 ∣ n ∧
        ∃ z ∈ S, z ≠ 67280421310721 ∧ z ≠ 274177 ∧ z ≤ 235846)) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hs := sum_inv_gt_12505 hthick
  have hc20 := card_le_20 hadm1 hadm2 hs
  obtain ⟨hQ8, hQm1, hQm2⟩ := fermat6_Q_powers hn h2 ha hforb
  have hQS : 67280421310721 ∈ S := (hS 67280421310721).mpr
    ⟨prime_67280421310721, by norm_num, (Nat.pow_dvd_pow _ (by norm_num : 2 ≤ 8)).trans hQ8⟩
  have hc3 : 3 ≤ S.card := by
    rcases hAB with hA2 | hB2
    · exact card_ge_3_of_two_big hQS ((hS 274177).mpr ⟨by norm_num, by norm_num, hA2⟩)
        (by norm_num) (by norm_num) hs
    · exact card_ge_3_of_two_big hQS ((hS 137089).mpr ⟨by norm_num, by norm_num, hB2⟩)
        (by norm_num) (by norm_num) hs
  have hge3151 := all_ge_3151 hadm1 hadm2 hc3
  have hn2617 : ¬ 2617 ∣ n := not_dvd_2617 hn hS hge3151 (hforb 11 (by norm_num) (by norm_num) (by decide))
  refine ⟨hc3, hc20, hge3151, hQ8, hQm1, hQm2, ?_⟩
  have he : n.factorization 2 % (2 * 64) = 64 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hA_dvd : 274177 ∣ 2 ^ 64 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hAn : 274177 ∣ n := required_divisor hn Nat.prime_two h2 (by norm_num) hA_dvd he
  have hAp : Nat.Prime 274177 := by norm_num
  have hBp : Nat.Prime 137089 := by norm_num
  by_cases hodd : n.factorization 274177 % 2 = 1
  · left
    have hBn : 137089 ∣ n :=
      required_divisor hn hAp hAn (d := 1) (by norm_num) (by norm_num) hodd
    have hB1 : n.factorization 137089 % (2 * 1) ≠ 1 :=
      excluded_residue_pair hn hS hge3151 hBp hBn
        (r := 19) (q := 5) (by norm_num) (by norm_num) h19 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (dvd_pow_add_one_mod (r := 4) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
    have hB2 : n.factorization 137089 % (2 * 2) ≠ 2 :=
      excluded_residue hn hBp hBn (by norm_num)
        (dvd_pow_add_one_mod (r := 76) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
        (hforb 109 (by norm_num) (by norm_num) (by decide))
    have hB4 : n.factorization 137089 % (2 * 4) ≠ 4 :=
      excluded_residue hn hBp hBn (by norm_num)
        (dvd_pow_add_one_mod (r := 308) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
        (hforb 313 (by norm_num) (by norm_num) (by decide))
    have hB16 : n.factorization 137089 % (2 * 16) ≠ 16 :=
      excluded_residue hn hBp hBn (by norm_num)
        (dvd_pow_add_one_mod (r := 28) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
        (hforb 97 (by norm_num) (by norm_num) (by decide))
    have hB128 : n.factorization 137089 % (2 * 128) ≠ 128 :=
      excluded_residue hn hBp hBn (by norm_num)
        (dvd_pow_add_one_mod (r := 108) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
        (hforb 257 (by norm_num) (by norm_num) (by decide))
    have hx2 := lift_power_of_two (by decide) (one_dvd _) hB1
    have hx4 := lift_power_of_two (by decide) hx2 hB2
    have hx8 := lift_power_of_two (by decide) hx4 hB4
    have hB8 : 137089 ^ 8 ∣ n := power_divides hn hBp hBn hx8
    have hBS : 137089 ∈ S := (hS 137089).mpr
      ⟨hBp, by norm_num, (Nat.pow_dvd_pow _ (by norm_num : 2 ≤ 8)).trans hB8⟩
    have hpart := partner_bound (w := 137089) (M := 247683) hQS hBS (by norm_num) hc20 hs (by norm_num)
    exact ⟨hB8, hB16, hB128, hpart⟩
  · have hA2 : n.factorization 274177 % (2 * 2) ≠ 2 :=
      excluded_residue_pair hn hS hge3151 hAp hAn
        (r := 19) (q := 5) (by norm_num) (by norm_num) h19 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (dvd_pow_add_one_mod (r := 2) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
    have hA4 : n.factorization 274177 % (2 * 4) ≠ 4 :=
      excluded_residue hn hAp hAn (by norm_num)
        (dvd_pow_add_one_mod (r := 2009) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
        hn2617
    have hA16 : n.factorization 274177 % (2 * 16) ≠ 16 :=
      excluded_residue hn hAp hAn (by norm_num)
        (dvd_pow_add_one_mod (r := 55) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
        (hforb 97 (by norm_num) (by norm_num) (by decide))
    have hA32 : n.factorization 274177 % (2 * 32) ≠ 32 :=
      excluded_residue hn hAp hAn (by norm_num)
        (dvd_pow_add_one_mod (r := 117) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
        (hforb 193 (by norm_num) (by norm_num) (by decide))
    have hA64 : n.factorization 274177 % (2 * 64) ≠ 64 :=
      excluded_residue hn hAp hAn (by norm_num)
        (dvd_pow_add_one_mod (r := 215) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
        (hforb 257 (by norm_num) (by norm_num) (by decide))
    have hx2 := lift_power_of_two (by decide) (one_dvd _) hodd
    have hx4 := lift_power_of_two (by decide) hx2 hA2
    have hx8 := lift_power_of_two (by decide) hx4 hA4
    have hA8 : 274177 ^ 8 ∣ n := power_divides hn hAp hAn hx8
    have hAS : 274177 ∈ S := (hS 274177).mpr
      ⟨hAp, by norm_num, (Nat.pow_dvd_pow _ (by norm_num : 2 ≤ 8)).trans hA8⟩
    have hpart := partner_bound (w := 274177) (M := 235846) hQS hAS (by norm_num) hc20 hs (by norm_num)
    by_cases h8 : n.factorization 274177 % 16 = 8
    · right; left
      exact ⟨hA8, h8, hpart⟩
    · right; right
      have hx16 := lift_power_of_two (by decide) hx8 h8
      have hx32 := lift_power_of_two (by decide) hx16 hA16
      have hx64 := lift_power_of_two (by decide) hx32 hA32
      have hx128 := lift_power_of_two (by decide) hx64 hA64
      exact ⟨power_divides hn hAp hAn hx128, hpart⟩

end Erdos1052C23

-- Case H1: 137089^8 | n and 67280421310721^8 | n with 3 <= |S| <= 20, all z >= 3151, partner <= 247683.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 20 → (∀ z ∈ S, 3151 ≤ z) →
    padicValNat 2 n % 128 = 64 →
    67280421310721 ^ 8 ∣ n →
    n.factorization 67280421310721 % 32 ≠ 16 →
    n.factorization 67280421310721 % 128 ≠ 64 →
    137089 ^ 8 ∣ n →
    n.factorization 137089 % 32 ≠ 16 →
    n.factorization 137089 % 256 ≠ 128 →
    (∃ z ∈ S, z ≠ 67280421310721 ∧ z ≠ 137089 ∧ z ≤ 247683) →
    padicValNat 2 n ≤ A

-- Case H2: 274177^8 | n (e % 16 = 8) and 67280421310721^8 | n with partner <= 235846.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 20 → (∀ z ∈ S, 3151 ≤ z) →
    padicValNat 2 n % 128 = 64 →
    67280421310721 ^ 8 ∣ n →
    n.factorization 67280421310721 % 32 ≠ 16 →
    n.factorization 67280421310721 % 128 ≠ 64 →
    274177 ^ 8 ∣ n →
    n.factorization 274177 % 16 = 8 →
    (∃ z ∈ S, z ≠ 67280421310721 ∧ z ≠ 274177 ∧ z ≤ 235846) →
    padicValNat 2 n ≤ A

-- Case H3: 274177^128 | n and 67280421310721^8 | n with partner <= 235846.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 20 → (∀ z ∈ S, 3151 ≤ z) →
    padicValNat 2 n % 128 = 64 →
    67280421310721 ^ 8 ∣ n →
    n.factorization 67280421310721 % 32 ≠ 16 →
    n.factorization 67280421310721 % 128 ≠ 64 →
    274177 ^ 128 ∣ n →
    (∃ z ∈ S, z ≠ 67280421310721 ∧ z ≠ 274177 ∧ z ≤ 235846) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
    h223 h991 h1783 h48 hthick _ ha hAB => ?_⟩
  have hforb : ∀ q : ℕ, q.Prime → q < 1899 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 991, 1783] : List ℕ) → ¬ q ∣ n := by
    intro q hqp hqlt hqout hqn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqout
    exact hqout (hl q hqp hqn hqlt)
  obtain ⟨hc3, hc20, hge, hQ8, hQm1, hQm2, hcases⟩ :=
    Erdos1052C23.h3_h2_split h hS hadm1 hadm2 h19 h48 hthick ha hAB hforb
  rcases hcases with ⟨hB8, hBm1, hBm2, hp1⟩ | ⟨hA8, hA16, hp2⟩ | ⟨hA128, hp3⟩
  · exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h991 h1783 h48
      hthick hc3 hc20 hge ha hQ8 hQm1 hQm2 hB8 hBm1 hBm2 hp1).trans (le_max_left _ _)
  · exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h991 h1783 h48
      hthick hc3 hc20 hge ha hQ8 hQm1 hQm2 hA8 hA16 hp2).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (hA3 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h991 h1783 h48
      hthick hc3 hc20 hge ha hQ8 hQm1 hQm2 hA128 hp3).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
