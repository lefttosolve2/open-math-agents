import OMAStatements.S_oeis_a306759
import Mathlib

/-! Proof.
* A prime `p` that is Brazilian in base `b` is a repunit `repunit b m` with `m ≥ 3`: its base-`b`
  digits are all equal to some `d`, so `p = d · repunit b m` with `m ≥ 2` digits (as `p > b`);
  primality forces `d = 1` (as `repunit b m ≥ b + 1 > 1`), and `m = 2` would give `p = b + 1`.
* So a prime Brazilian in two bases `b ≠ c` gives `repunit b m = repunit c n` with `m, n ≥ 3`, and
  Goormaghtigh's conjecture (larger base first) leaves `p = repunit 5 3 = 31` or
  `p = repunit 90 3 = 8191`. Conversely `31 = 111₅ = 11111₂` and `8191 = 111₉₀ = 1111111111111₂`.
* The reciprocal sum converges: sending a Brazilian prime `p = repunit b m` to `(b, m)` (and other
  `p` to `(0, p)`) is injective, and `1 / repunit b m ≤ 8 / (b² 2^m)` is summable over `ℕ × ℕ`.
  Splitting off the two terms `p = 31`, `p = 8191` gives the stated identity. -/

namespace OMA.P_a306759
open OMA.S_oeis_a306759

lemma repunit_succ (b m : ℕ) : repunit b (m + 1) = 1 + b * repunit b m := by
  unfold repunit
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp only [pow_zero]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma ofDigits_replicate (b L d : ℕ) : Nat.ofDigits b (List.replicate L d) = d * repunit b L := by
  induction L with
  | zero => simp [repunit]
  | succ L ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih, repunit_succ]; ring

lemma repunit_two (b : ℕ) : repunit b 2 = 1 + b := by simp [repunit, Finset.sum_range_succ]

lemma repunit_ge (b m : ℕ) (hm : 2 ≤ m) : 1 + b ≤ repunit b m := by
  rw [← repunit_two]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hm)

lemma brazilian_prime {p b : ℕ} (hp : p.Prime) (h : IsBrazilianInBase p b) :
    ∃ m, 2 < m ∧ p = repunit b m := by
  obtain ⟨hb, hbp, heq⟩ := h
  have hne : Nat.digits b p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero
  have hrep : Nat.digits b p = List.replicate (Nat.digits b p).length ((Nat.digits b p).head hne) :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx => heq x hx _ (List.head_mem hne)⟩
  set d := (Nat.digits b p).head hne with hd
  set m := (Nat.digits b p).length with hm
  have hpR : p = d * repunit b m := by
    have h1 := Nat.ofDigits_digits b p
    rw [hrep, ofDigits_replicate] at h1
    exact h1.symm
  have hm2 : 2 ≤ m := by
    rw [hm, Nat.digits_len b p hb hp.ne_zero]
    have := Nat.log_pos hb (by omega : b ≤ p)
    omega
  have hR := repunit_ge b m hm2
  have hd1 : d = 1 := by
    rcases hp.eq_one_or_self_of_dvd d ⟨_, hpR⟩ with h1 | h1
    · exact h1
    · exfalso
      have hp0 := hp.pos
      have : p * 1 = p * repunit b m := by rw [mul_one]; nth_rewrite 1 [hpR, h1]; rfl
      have := Nat.eq_of_mul_eq_mul_left hp0 this
      omega
  rw [hd1, one_mul] at hpR
  refine ⟨m, ?_, hpR⟩
  by_contra hcon
  have hm2' : m = 2 := by omega
  rw [hm2', repunit_two] at hpR
  omega

lemma braz_of_digits {n b L d : ℕ} (hb : 1 < b) (hbn : b + 1 < n)
    (hdig : Nat.digits b n = List.replicate L d) : IsBrazilianInBase n b := by
  refine ⟨hb, hbn, ?_⟩
  rw [hdig]
  intro i hi j hj
  rw [List.eq_of_mem_replicate hi, List.eq_of_mem_replicate hj]

lemma d531 : Nat.digits 5 31 = List.replicate 3 1 := by norm_num [List.replicate]
lemma d231 : Nat.digits 2 31 = List.replicate 5 1 := by norm_num [List.replicate]
lemma d908191 : Nat.digits 90 8191 = List.replicate 3 1 := by norm_num [List.replicate]
lemma d28191 : Nat.digits 2 8191 = List.replicate 13 1 := by norm_num [List.replicate]

lemma classify (hG : GoormaghtighConjecture) (p : ℕ) :
    (p.Prime ∧ IsTwiceBrazilian p) ↔ p = 31 ∨ p = 8191 := by
  constructor
  · rintro ⟨hp, b, c, hbc, hb, hc⟩
    obtain ⟨m, hm, hpm⟩ := brazilian_prime hp hb
    obtain ⟨n, hn, hpn⟩ := brazilian_prime hp hc
    rcases lt_or_gt_of_ne hbc with h | h
    · rcases hG c b n m hb.1 h hn hm (hpn.symm.trans hpm) with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · left; rw [hpn]; norm_num [repunit, Finset.sum_range_succ]
      · right; rw [hpn]; norm_num [repunit, Finset.sum_range_succ]
    · rcases hG b c m n hc.1 h hm hn (hpm.symm.trans hpn) with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · left; rw [hpm]; norm_num [repunit, Finset.sum_range_succ]
      · right; rw [hpm]; norm_num [repunit, Finset.sum_range_succ]
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, 5, 2, by norm_num, braz_of_digits (by norm_num) (by norm_num) d531,
        braz_of_digits (by norm_num) (by norm_num) d231⟩
    · exact ⟨by norm_num, 90, 2, by norm_num, braz_of_digits (by norm_num) (by norm_num) d908191,
        braz_of_digits (by norm_num) (by norm_num) d28191⟩

/-! ### Summability of the reciprocal sum -/

open Classical in
/-- An injective coding of the naturals by pairs, sending a Brazilian prime to a representation. -/
noncomputable def code (p : ℕ) : ℕ × ℕ :=
  if h : IsBrazilianPrime p then (Classical.choose h.2, Classical.choose (Classical.choose_spec h.2))
  else (0, p)

lemma code_spec {p : ℕ} (h : IsBrazilianPrime p) :
    1 < (code p).1 ∧ 2 < (code p).2 ∧ p = repunit (code p).1 (code p).2 := by
  unfold code
  rw [dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec h.2)

lemma code_not {p : ℕ} (h : ¬ IsBrazilianPrime p) : code p = (0, p) := by
  unfold code; rw [dif_neg h]

lemma code_injective : Function.Injective code := by
  intro p q hpq
  by_cases hp : IsBrazilianPrime p <;> by_cases hq : IsBrazilianPrime q
  · rw [(code_spec hp).2.2, (code_spec hq).2.2, hpq]
  · have h1 := (code_spec hp).1
    rw [hpq, code_not hq] at h1
    exact absurd h1 (by norm_num)
  · have h1 := (code_spec hq).1
    rw [← hpq, code_not hp] at h1
    exact absurd h1 (by norm_num)
  · rw [code_not hp, code_not hq] at hpq
    exact (Prod.mk.inj hpq).2

/-- The comparison function on pairs. -/
noncomputable def G (x : ℕ × ℕ) : ℝ := if 1 < x.1 ∧ 2 < x.2 then 1 / (repunit x.1 x.2 : ℝ) else 0

lemma term_eq (p : ℕ) : reciprocalTerm p = G (code p) := by
  unfold reciprocalTerm G
  by_cases h : IsBrazilianPrime p
  · obtain ⟨h1, h2, h3⟩ := code_spec h
    rw [if_pos h, if_pos ⟨h1, h2⟩, ← h3]
  · rw [if_neg h, code_not h, if_neg (by simp)]

lemma G_nonneg (x : ℕ × ℕ) : 0 ≤ G x := by
  unfold G; split_ifs <;> positivity

lemma G_le (x : ℕ × ℕ) : G x ≤ 8 * ((1 / (x.1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ x.2) := by
  unfold G
  split_ifs with h
  · obtain ⟨hb, hm⟩ := h
    obtain ⟨k, hk⟩ : ∃ k, x.2 = k + 3 := ⟨x.2 - 3, by omega⟩
    set b := x.1
    have hR : b ^ 2 * 2 ^ k ≤ repunit b x.2 := by
      have h1 : b ^ (k + 2) ≤ repunit b x.2 := by
        unfold repunit
        exact Finset.single_le_sum (f := fun i => b ^ i) (fun i _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      calc b ^ 2 * 2 ^ k ≤ b ^ 2 * b ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
        _ = b ^ (k + 2) := by ring
        _ ≤ _ := h1
    have hpos : (0 : ℝ) < (b : ℝ) ^ 2 * 2 ^ k := by
      have : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      positivity
    have hRr : (b : ℝ) ^ 2 * 2 ^ k ≤ (repunit b x.2 : ℝ) := by exact_mod_cast hR
    calc 1 / (repunit b x.2 : ℝ) ≤ 1 / ((b : ℝ) ^ 2 * 2 ^ k) := one_div_le_one_div_of_le hpos hRr
      _ = 8 * ((1 / (b : ℝ) ^ 2) * (1 / 2 : ℝ) ^ x.2) := by
        rw [hk, div_pow, one_pow]; field_simp; ring
  · positivity

lemma summable_term : Summable reciprocalTerm := by
  have hH : Summable fun x : ℕ × ℕ => 8 * ((1 / (x.1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ x.2) := by
    have h1 : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 := Real.summable_one_div_nat_pow.mpr one_lt_two
    have h2 : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (h1.mul_of_nonneg h2 (fun n => by positivity) (fun n => by positivity)).mul_left 8
  have hGs : Summable G := hH.of_nonneg_of_le G_nonneg G_le
  exact (hGs.comp_injective code_injective).congr fun p => (term_eq p).symm

lemma term_nonneg (p : ℕ) : 0 ≤ reciprocalTerm p := by
  rw [term_eq]; exact G_nonneg _

lemma term31 : reciprocalTerm 31 = 1 / 31 := by
  unfold reciprocalTerm
  rw [if_pos ⟨by norm_num, 5, 3, by norm_num, by norm_num, by norm_num [repunit, Finset.sum_range_succ]⟩]
  norm_num

lemma term8191 : reciprocalTerm 8191 = 1 / 8191 := by
  unfold reciprocalTerm
  rw [if_pos ⟨by norm_num, 90, 3, by norm_num, by norm_num, by norm_num [repunit, Finset.sum_range_succ]⟩]
  norm_num

theorem result : type_of% @OMA.S_oeis_a306759.main := by
  refine ⟨fun hG => ⟨classify hG, d531, d231, d908191, d28191⟩, ?_⟩
  have hs := summable_term
  unfold brazilianPrimeConstant
  rw [hs.tsum_eq_add_tsum_ite 31]
  have hs2 : Summable fun n => if n = 31 then (0 : ℝ) else reciprocalTerm n :=
    hs.of_nonneg_of_le (fun n => by split_ifs <;> simp [term_nonneg]) (fun n => by
      split_ifs <;> simp [term_nonneg])
  rw [hs2.tsum_eq_add_tsum_ite 8191, if_neg (by norm_num), term31, term8191]
  have hc : (∑' n, if n = 8191 then (0 : ℝ) else if n = 31 then 0 else reciprocalTerm n) =
      ∑' p, if p = 31 ∨ p = 8191 then 0 else reciprocalTerm p := by
    refine tsum_congr fun n => ?_
    by_cases h1 : n = 31
    · subst h1; simp
    · by_cases h2 : n = 8191
      · subst h2; simp
      · simp [h1, h2]
  rw [hc]; ring

end OMA.P_a306759

theorem OMA.solution : type_of% @OMA.S_oeis_a306759.main := OMA.P_a306759.result
