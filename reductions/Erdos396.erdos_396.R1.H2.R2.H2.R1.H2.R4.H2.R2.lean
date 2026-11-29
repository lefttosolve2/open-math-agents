import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4

-- Reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H2.R2
-- Credit: @drdedge

/-!
# Unconditional Small/Medium-Prime Discharge and Square-Free Quotient Sieve (`R1.H2.R2.H2.R1.H2.R4.H2.R2`)

Previously we needed a witness `n ≥ k + 1` satisfying three coupled clauses simultaneously:
(1) small-prime Kummer carry bounds for `p ≤ k + 1`,
(2) medium-prime carry bounds for `k + 1 < p ≤ 2 * k`, and
(3) the quotient valuation bound `((n - i) / p).factorization p + 1 ≤ carries_p((n - i) / p)`
for all primes `p > 2 * k` dividing `n - i`.

This file proves unconditionally inside `main` (via `small_prime_legendre`, `pow_dvd_succ_carries`,
and `carry_of_digit`) that on a factorial-power progression `n = B! ^ (k + 1) * (t + 1) - 1`
with `B ≥ 2 * k + 2`:
1. Clause (1) (`p ≤ k + 1`) holds unconditionally for every `t`: `p ^ (k + 1) ∣ n + 1` forces
   `(k + 1)!.factorization p + (n.choose (k + 1)).factorization p ≤ k + 1` by Legendre's formula
   and produces at least `k + 1` base-`p` carries in `n + n`;
2. Clause (2) (`k + 1 < p ≤ 2 * k`, and in fact all `k + 1 < p ≤ B`) holds unconditionally for
   every `t` because `p ∣ B! ∣ n + 1` and `i + 1 < p` force `¬ p ∣ n - i`;
3. Removing prime squares `p ^ 2 ∣ n - i` (`p > B`) via the unconditional progression square-sieve
   bound `H1` forces `¬ p ∣ (n - i) / p`, collapsing `((n - i) / p).factorization p` to `0` so a
   single upper-half base-`p` digit in `(n - i) / p` discharges Clause (3).

It now suffices to prove `H2` (alongside the unconditional progression square-sieve bound `H1`):
single upper-half digit windows on `n = B! ^ (k + 1) * (t + 1) - 1` outnumber
`(k + 1) * (T / B + Nat.sqrt (M * T) + 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2

open Finset
open scoped Classical

lemma val_le_succ {p k n i : ℕ} (hp : p.Prime) (_hkn : k < n)
    (hdvd : p ^ (k + 1) ∣ n + 1) (hi : i ≤ k) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  haveI := Fact.mk hp
  have hv : padicValNat p (i + 1) < i + 1 := by
    have h1 : p ^ padicValNat p (i + 1) ∣ i + 1 := pow_padicValNat_dvd
    have h2 := Nat.le_of_dvd (by omega) h1
    have h3 : padicValNat p (i + 1) < p ^ padicValNat p (i + 1) := Nat.lt_pow_self hp.one_lt
    omega
  have hd : p ^ (min (padicValNat p (n - i)) (k + 1)) ∣ n - i :=
    (pow_dvd_pow p (min_le_left _ _)).trans pow_padicValNat_dvd
  have hd2 : p ^ (min (padicValNat p (n - i)) (k + 1)) ∣ n + 1 :=
    (pow_dvd_pow p (min_le_right _ _)).trans hdvd
  have hd3 : p ^ (min (padicValNat p (n - i)) (k + 1)) ∣ i + 1 := by
    have h := Nat.dvd_sub hd2 hd
    rwa [show n + 1 - (n - i) = i + 1 by omega] at h
  have h4 : min (padicValNat p (n - i)) (k + 1) ≤ padicValNat p (i + 1) :=
    (padicValNat_dvd_iff_le (by omega)).mp hd3
  omega

lemma sum_succ_val (p : ℕ) [Fact p.Prime] (L : ℕ) :
    ∑ i ∈ range L, padicValNat p (i + 1) = padicValNat p L.factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero L)]
    omega

lemma fact_val_le (p : ℕ) [Fact p.Prime] (L : ℕ) : padicValNat p L.factorial ≤ L := by
  have h := sub_one_mul_padicValNat_factorial (p := p) L
  have hp2 := (Fact.out : p.Prime).two_le
  have h1 : 1 * padicValNat p L.factorial ≤ (p - 1) * padicValNat p L.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  omega

lemma small_prime_legendre {p k n : ℕ} (hp : p.Prime) (hkn : k + 1 ≤ n)
    (hdvd : p ^ (k + 1) ∣ n + 1) :
    (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ k + 1 := by
  haveI := Fact.mk hp
  have hmul : (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p
      = (n.descFactorial (k + 1)).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hkn).ne', Finsupp.add_apply]
  have key1 : (n.descFactorial (k + 1)).factorization p
      = ∑ i ∈ range (k + 1), padicValNat p (n - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
      have := mem_range.mp hi
      omega), Finsupp.finsetSum_apply]
    exact sum_congr rfl fun i _ => Nat.factorization_def _ hp
  rw [hmul, key1]
  calc ∑ i ∈ range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) :=
        sum_le_sum (fun i hi => val_le_succ hp (by omega) hdvd (by
          have := mem_range.mp hi
          omega))
    _ = padicValNat p (k + 1).factorial := sum_succ_val p (k + 1)
    _ ≤ k + 1 := fact_val_le p (k + 1)

lemma pow_dvd_succ_carries {p n L : ℕ} (hp : p.Prime) (_hn : 0 < n) (hdvd : p ^ L ∣ n + 1) :
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have hsub : Icc 1 L ⊆
      (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    obtain ⟨hj1, hjL⟩ := mem_Icc.mp hj
    obtain ⟨m, hm⟩ := dvd_trans (Nat.pow_dvd_pow p hjL) hdvd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm
      · exact hpos
    have hpj_ge2 : 2 ≤ p ^ j :=
      hp.two_le.trans (Nat.le_self_pow (by omega : j ≠ 0) p)
    have hdecomp : n = (p ^ j - 1) + p ^ j * (m - 1) := by
      have hmul : p ^ j * m = p ^ j * (m - 1) + p ^ j := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        ring
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hcarry : p ^ j ≤ 2 * (n % p ^ j) := by
      rw [hmod]
      omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, ?_⟩, hcarry⟩
    exact Nat.le_log_of_pow_le hp.one_lt
      (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))))
  calc
    L = (Icc 1 L).card := by simp
    _ ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
      Finset.card_le_card hsub

lemma carry_of_digit {q p r : ℕ} (hp : p.Prime) (hd : p ≤ 2 * ((q / p ^ r) % p)) :
    1 ≤ ((Icc 1 (Nat.log p (2 * q))).filter (fun j => p ^ j ≤ 2 * (q % p ^ j))).card := by
  have hquot := Nat.div_mul_le_self (q % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ 2 * (q % p ^ (r + 1)) := by
    rw [pow_succ]
    calc
      p ^ r * p ≤ p ^ r * (2 * ((q / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
      _ = 2 * (((q / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (q % (p ^ r * p)) := Nat.mul_le_mul_left _ hquot
  apply Finset.card_pos.mpr
  refine ⟨r + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, hcarry⟩⟩
  exact Nat.le_log_of_pow_le hp.one_lt
    (hcarry.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)))

/-- Unconditional progression square-sieve bound for prime squares above `B` dividing `n - i`. -/
def H1 : Prop :=
  ∀ k B T : ℕ, 2 * k + 2 ≤ B →
    let M := B.factorial ^ (k + 1)
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1)

/-- Remaining core: single upper-half cofactor digit windows outnumber the square-sieve loss. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ B T : ℕ, 2 * k + 2 ≤ B ∧
    let M := B.factorial ^ (k + 1)
    (k + 1) * (T / B + Nat.sqrt (M * T) + 1) <
      ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ (M * (t + 1) - 1) - i →
          ∃ r : ℕ, p ≤ 2 * (((((M * (t + 1) - 1) - i) / p) / p ^ r) % p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4.H2 := by
  intro h1 h2 k hk5
  obtain ⟨B, T, hB, hmany⟩ := h2 k hk5
  obtain ⟨t, hgood, hclean⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (h1 k B T hB) hmany)
  obtain ⟨ht, hwindow⟩ := mem_filter.mp hgood
  let M := B.factorial ^ (k + 1)
  let n := M * (t + 1) - 1
  have hbase : B ≤ M := (Nat.self_le_factorial B).trans
    (Nat.le_self_pow (by omega : k + 1 ≠ 0) _)
  have hm : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
  have hkn : k + 1 ≤ n := by dsimp [n]; omega
  have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
  have halign (p : ℕ) (hp : p.Prime) (hpB : p ≤ B) : p ^ (k + 1) ∣ n + 1 := by
    rw [hn1]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpB) _) _
  have hnotdvd_leB (p i : ℕ) (hp : p.Prime) (hkp : k + 1 < p) (hpB : p ≤ B) (hi : i ≤ k) :
      ¬ p ∣ n - i := by
    intro hd
    have hp1 : p ∣ n + 1 := (dvd_pow_self p (by omega : k + 1 ≠ 0)).trans (halign p hp hpB)
    have hoff : p ∣ i + 1 := by
      have hsub := Nat.dvd_sub hp1 hd
      rwa [show n + 1 - (n - i) = i + 1 by omega] at hsub
    have hle := Nat.le_of_dvd (by omega : 0 < i + 1) hoff
    omega
  refine ⟨n, hkn, ?_, ?_, ?_⟩
  · intro p hp hpk
    have hdvd := halign p hp (by omega)
    exact (small_prime_legendre hp hkn hdvd).trans (pow_dvd_succ_carries hp (by omega) hdvd)
  · intro p hp hkp _hp2k i hi
    rw [Nat.factorization_eq_zero_of_not_dvd (hnotdvd_leB p i hp hkp (by omega) hi)]
    exact Nat.zero_le _
  · intro p hp _hp2k i hi hd
    have hpB : B < p := by
      by_contra! hle
      exact hnotdvd_leB p i hp (by omega) hle hi hd
    have hsq : ¬ p ^ 2 ∣ n - i := by
      intro hs
      exact hclean (mem_filter.mpr ⟨ht, p, hp, hpB, i, hi, hs⟩)
    have hndiv_q : ¬ p ∣ (n - i) / p := by
      intro hq
      apply hsq
      rw [sq, ← Nat.mul_div_cancel' hd]
      exact mul_dvd_mul_left p hq
    obtain ⟨r, hr⟩ := hwindow p hp hpB i hi hd
    rw [Nat.factorization_eq_zero_of_not_dvd hndiv_q, zero_add]
    exact carry_of_digit hp hr

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2
