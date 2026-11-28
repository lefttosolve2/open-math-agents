import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1

Splits step `H1` of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1`
(`223 ∣ n`, `991 ∣ n`, `1783 ∣ n`, thick kernel `2501 / 2500 < ∏ (1 + 5 / z)`, `2 ≤ S.card`,
`padicValNat 2 n % 32 = 16`, `65537 ^ 2 ∣ n`) into three strictly stronger subcases `H1`, `H2`, `H3`.

Unconditionally across all three branches, we prove:
1. `S.card ≤ 20` and `∀ z ∈ S, 2626 ≤ z`,
2. `65537 ^ 16 ∣ n` (lifting `65537` through `11`, `5` via `19 + 1`, `17`, and `257`), with
   `n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537` (via `1409` and `641`).

Splitting on `S.card = 2` vs `3 ≤ S.card` and on `n.factorization 65537`:
- `H1`: `S.card = 2`, `65537 ^ 16 ∣ n` (with `e % 32 = 16 ∨ 128 ∣ e`), and the unique partner
  `z ∈ S` satisfies `z ≠ 65537 ∧ 2626 ≤ z ∧ z ≤ 15453`.
- `H2`: `3 ≤ S.card ≤ 20`, `∀ z ∈ S, 3151 ≤ z`, `65537 ^ 16 ∣ n` with `e % 32 = 16`, and a partner
  `z ∈ S` with `z ≠ 65537 ∧ z ≤ 293620`.
- `H3`: `3 ≤ S.card ≤ 20`, `∀ z ∈ S, 3151 ≤ z`, `65537 ^ 128 ∣ n`, and a partner
  `z ∈ S` with `z ≠ 65537 ∧ z ≤ 293620`.

Valuation-lifting helpers adapted from `@jaredsaintaubin` (PR #39881).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

namespace Erdos1052C24

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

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

theorem all_ge_of_card {S : Finset ℕ} {c L : ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hc : c ≤ S.card)
    (hL : 4 * ((L - 1 : ℕ) : ℚ) < 2101 * (c : ℚ) + 6299) :
    ∀ z ∈ S, L ≤ z := by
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
  have hcq : (c : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hc
  rw [div_le_iff₀ (by linarith)] at hle
  have hlt : ((L - 1 : ℕ) : ℚ) < (z : ℚ) := by linarith
  have hltn : L - 1 < z := by exact_mod_cast hlt
  omega

theorem partner_bound_single {S : Finset ℕ} {K M : ℕ}
    (hF : 65537 ∈ S) (hcard : S.card ≤ K)
    (hs : 1 / 12505 < ∑ z ∈ S, (1 / (z : ℚ)))
    (hM : ((K - 1 : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) ≤ 1 / 12505 - 1 / 65537) :
    ∃ z ∈ S, z ≠ 65537 ∧ z ≤ M := by
  set T := S.erase 65537
  have hsum : 1 / (65537 : ℚ) + ∑ z ∈ T, (1 / (z : ℚ)) = ∑ z ∈ S, (1 / (z : ℚ)) :=
    Finset.add_sum_erase S (fun z : ℕ => 1 / (z : ℚ)) hF
  have hTcard : T.card ≤ K - 1 := by
    have h1 : T.card = S.card - 1 := Finset.card_erase_of_mem hF
    omega
  by_contra hall
  push Not at hall
  have hle : ∑ z ∈ T, (1 / (z : ℚ)) ≤ ∑ _z ∈ T, (1 / ((M + 1 : ℕ) : ℚ)) := by
    refine Finset.sum_le_sum fun z hz => ?_
    obtain ⟨hzF, hzS⟩ := Finset.mem_erase.mp hz
    have hzg : ((M + 1 : ℕ) : ℚ) ≤ (z : ℚ) := by
      exact_mod_cast Nat.succ_le_of_lt (hall z hzS hzF)
    exact one_div_le_one_div_of_le (by positivity) hzg
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have hTcardq : (T.card : ℚ) ≤ ((K - 1 : ℕ) : ℚ) := by exact_mod_cast hTcard
  have hmul : (T.card : ℚ) * (1 / ((M + 1 : ℕ) : ℚ)) ≤
      ((K - 1 : ℕ) : ℚ) * (1 / ((M + 1 : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_right hTcardq (by positivity)
  have hKeq : ((K - 1 : ℕ) : ℚ) * (1 / ((M + 1 : ℕ) : ℚ)) = ((K - 1 : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) := by
    ring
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
    (hge : ∀ z ∈ S, 2626 ≤ z)
    (hp : p.Prime) (hpn : p ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrlt : r < 2626) (hpr : p ≠ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 2626)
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

lemma dvd_pow_add_one_mod {q b r k : ℕ} (hq : 1 ≤ q) (hr : b % q = r)
    (h : (r : ZMod q) ^ k = ((q - 1 : ℕ) : ZMod q)) : q ∣ b ^ k + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← ZMod.natCast_mod b q, hr, h]
  have e : (((q - 1 : ℕ) : ZMod q) + 1) = (((q - 1 + 1 : ℕ) : ZMod q)) := by push_cast; rfl
  rw [e, Nat.sub_add_cancel hq, ZMod.natCast_self]

theorem fermat4_65537_powers {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2626 ≤ z) (h19 : 19 ∣ n) (h65537 : 65537 ^ 2 ∣ n)
    (hforb : ∀ q : ℕ, q.Prime → q < 1899 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 991, 1783] : List ℕ) → ¬ q ∣ n) :
    65537 ^ 16 ∣ n ∧
    (n.factorization 65537 % 32 = 16 ∨ 65537 ^ 128 ∣ n) := by
  have hFp : Nat.Prime 65537 := by norm_num
  have hFn : 65537 ∣ n := by
    have h1 : 65537 ^ 1 ∣ 65537 ^ 2 := Nat.pow_dvd_pow 65537 (by norm_num)
    rw [pow_one] at h1
    exact h1.trans h65537
  have h1 : n.factorization 65537 % (2 * 1) ≠ 1 :=
    excluded_residue hn hFp hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 10) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 11 (by norm_num) (by norm_num) (by decide))
  have h2 : n.factorization 65537 % (2 * 2) ≠ 2 :=
    excluded_residue_pair hn hS hge hFp hFn
      (r := 19) (q := 5) (by norm_num) (by norm_num) h19 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_mod (r := 2) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
  have h4 : n.factorization 65537 % (2 * 4) ≠ 4 :=
    excluded_residue hn hFp hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 2) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 17 (by norm_num) (by norm_num) (by decide))
  have h8 : n.factorization 65537 % (2 * 8) ≠ 8 :=
    excluded_residue hn hFp hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 2) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 257 (by norm_num) (by norm_num) (by decide))
  have h32 : n.factorization 65537 % (2 * 32) ≠ 32 :=
    excluded_residue hn hFp hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 723) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 1409 (by norm_num) (by norm_num) (by decide))
  have h64 : n.factorization 65537 % (2 * 64) ≠ 64 :=
    excluded_residue hn hFp hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 155) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 641 (by norm_num) (by norm_num) (by decide))
  have hx2 := lift_power_of_two (by decide) (one_dvd _) h1
  have hx4 := lift_power_of_two (by decide) hx2 h2
  have hx8 := lift_power_of_two (by decide) hx4 h4
  have hx16 := lift_power_of_two (by decide) hx8 h8
  refine ⟨power_divides hn hFp hFn hx16, ?_⟩
  by_cases h16 : n.factorization 65537 % 32 = 16
  · exact Or.inl h16
  · have hx32 := lift_power_of_two (by decide) hx16 h16
    have hx64 := lift_power_of_two (by decide) hx32 h32
    have hx128 := lift_power_of_two (by decide) hx64 h64
    exact Or.inr (power_divides hn hFp hFn hx128)

theorem h3_h1_split {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h19 : 19 ∣ n) (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hc2 : 2 ≤ S.card) (h65537 : 65537 ^ 2 ∣ n)
    (hforb : ∀ q : ℕ, q.Prime → q < 1899 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 991, 1783] : List ℕ) → ¬ q ∣ n) :
    (S.card = 2 ∧ (∀ z ∈ S, 2626 ≤ z) ∧ 65537 ^ 16 ∣ n ∧
      (n.factorization 65537 % 32 = 16 ∨ 65537 ^ 128 ∣ n) ∧
      ∃ z ∈ S, z ≠ 65537 ∧ z ≤ 15453) ∨
    (3 ≤ S.card ∧ S.card ≤ 20 ∧ (∀ z ∈ S, 3151 ≤ z) ∧ 65537 ^ 16 ∣ n ∧
      n.factorization 65537 % 32 = 16 ∧ ∃ z ∈ S, z ≠ 65537 ∧ z ≤ 293620) ∨
    (3 ≤ S.card ∧ S.card ≤ 20 ∧ (∀ z ∈ S, 3151 ≤ z) ∧ 65537 ^ 128 ∣ n ∧
      ∃ z ∈ S, z ≠ 65537 ∧ z ≤ 293620) := by
  have hs := sum_inv_gt_12505 hthick
  have hc20 := card_le_20 hadm1 hadm2 hs
  have hge2626 := all_ge_of_card (c := 2) (L := 2626) hadm1 hadm2 hc2 (by norm_num)
  have hFS : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num, by norm_num, h65537⟩
  obtain ⟨hF16, hFcase⟩ := fermat4_65537_powers hn hS hge2626 h19 h65537 hforb
  by_cases hceq2 : S.card = 2
  · left
    have hp2 := partner_bound_single (K := 2) (M := 15453) hFS (by omega) hs (by norm_num)
    exact ⟨hceq2, hge2626, hF16, hFcase, hp2⟩
  · have hc3 : 3 ≤ S.card := by omega
    have hge3151 := all_ge_of_card (c := 3) (L := 3151) hadm1 hadm2 hc3 (by norm_num)
    have hp20 := partner_bound_single (K := 20) (M := 293620) hFS hc20 hs (by norm_num)
    rcases hFcase with h16 | h128
    · right; left
      exact ⟨hc3, hc20, hge3151, hF16, h16, hp20⟩
    · right; right
      exact ⟨hc3, hc20, hge3151, h128, hp20⟩

end Erdos1052C24

-- Case H1: |S| = 2, 65537^16 | n, and unique partner z in [2626, 15453].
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
    S.card = 2 → (∀ z ∈ S, 2626 ≤ z) → padicValNat 2 n % 32 = 16 →
    65537 ^ 16 ∣ n → (n.factorization 65537 % 32 = 16 ∨ 65537 ^ 128 ∣ n) →
    (∃ z ∈ S, z ≠ 65537 ∧ z ≤ 15453) →
    padicValNat 2 n ≤ A

-- Case H2: 3 <= |S| <= 20, all z >= 3151, 65537^16 | n with e % 32 = 16, partner <= 293620.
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
    3 ≤ S.card → S.card ≤ 20 → (∀ z ∈ S, 3151 ≤ z) → padicValNat 2 n % 32 = 16 →
    65537 ^ 16 ∣ n → n.factorization 65537 % 32 = 16 →
    (∃ z ∈ S, z ≠ 65537 ∧ z ≤ 293620) →
    padicValNat 2 n ≤ A

-- Case H3: 3 <= |S| <= 20, all z >= 3151, 65537^128 | n, partner <= 293620.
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
    3 ≤ S.card → S.card ≤ 20 → (∀ z ∈ S, 3151 ≤ z) → padicValNat 2 n % 32 = 16 →
    65537 ^ 128 ∣ n →
    (∃ z ∈ S, z ≠ 65537 ∧ z ≤ 293620) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
    h223 h991 h1783 h48 hthick hc2 ha h65537 => ?_⟩
  have hforb : ∀ q : ℕ, q.Prime → q < 1899 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 991, 1783] : List ℕ) → ¬ q ∣ n := by
    intro q hqp hqlt hqout hqn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqout
    exact hqout (hl q hqp hqn hqlt)
  rcases Erdos1052C24.h3_h1_split h hS hadm1 hadm2 h19 hthick hc2 h65537 hforb with
    ⟨hc, hge, hF16, hFc, hp⟩ | ⟨hc3, hc20, hge, hF16, h16m, hp⟩ | ⟨hc3, hc20, hge, hF128, hp⟩
  · exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h991 h1783 h48
      hthick hc hge ha hF16 hFc hp).trans (le_max_left _ _)
  · exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h991 h1783 h48
      hthick hc3 hc20 hge ha hF16 h16m hp).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (hA3 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h991 h1783 h48
      hthick hc3 hc20 hge ha hF128 hp).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
