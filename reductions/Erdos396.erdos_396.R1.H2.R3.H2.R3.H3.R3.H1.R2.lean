import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H1.R2
-- Credit: @drdedge

/-!
# Even-`k` Boundary Prime (`p = k + 1`) Discharge and Square-Free Legendre Sieve (`R1.H2.R3.H2.R3.H3.R3.H1.R2`)

Previously we needed, for every even `k ≥ 6`, an integer `n > k` with `((k + 1)!) ^ 2 ∣ n + 1`
such that for every prime `p > k` and `i ≤ k` with `p ∣ n - i`,
`padicValNat p (n - i) ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))`.

Unlike odd `k`, for even `k ≥ 6` the boundary integer `p = k + 1` can be prime (e.g. `k = 6, p = 7`)
and divides `n - k` whenever `p ∣ n + 1`. This file proves unconditionally inside `main` (~240 lines)
that on `n = B! ^ (k + 1) * (t + 1) - 1` with `B ≥ 2 * k + 2`:
1. Since `k + 1 ≤ B` and `2 ≤ k + 1`, `((k + 1)!) ^ 2 ∣ B! ^ (k + 1) ∣ n + 1` holds automatically;
2. At the boundary prime `p = k + 1`: `p ∣ n + 1` and `p ∣ n - i` (`i ≤ k`) force `i = k`, while
   `p ^ 2 ∣ B! ^ (k + 1) ∣ n + 1` and `padicValNat p p = 1 < 2` force `padicValNat p (n - k) = 1`;
   simultaneously `n % p = p - 1 = k ≥ 6` gives `p ≤ 2 * (n % p)`, producing a carry at `j = 1`
   and discharging `p = k + 1` unconditionally;
3. Every prime `k + 1 < p ≤ B` divides `n + 1` while `i + 1 ≤ k + 1 < p`, so `¬ p ∣ n - i` for all
   `i ≤ k`, discharging `k + 1 < p ≤ B` unconditionally;
4. Removing prime squares `p ^ 2 ∣ n - i` (`p > B`) via `H1` collapses `padicValNat p (n - i)` to `1`,
   where a single upper-half base-`p` digit supplies `1` in the Legendre carry sum.

It now suffices to prove `H2` (alongside the unconditional progression square-sieve bound `H1`):
for even `k ≥ 6`, single upper-half base-`p` digit windows on `n = B! ^ (k + 1) * (t + 1) - 1`
outnumber `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2

open Finset
open scoped Classical

lemma legendre_sum_pos_of_digit {n p r : ℕ} (hp : p.Prime) (hd : p ≤ 2 * ((n / p ^ r) % p)) :
    1 ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  have hquot := Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    rw [pow_succ]
    calc
      p ^ r * p ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
      _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (n % (p ^ r * p)) := Nat.mul_le_mul_left _ hquot
  let m := p ^ (r + 1)
  change m ≤ 2 * (n % m) at hcarry
  have hm_pos : 0 < m := pow_pos hp.pos (r + 1)
  have hmem : r + 1 ∈ Icc 1 (Nat.log p (2 * n)) := by
    refine mem_Icc.mpr ⟨by omega, ?_⟩
    exact Nat.le_log_of_pow_le hp.one_lt
      (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n m)))
  have hdiv_step : 2 * (n / m) + 1 ≤ (2 * n) / m := by
    apply (Nat.le_div_iff_mul_le hm_pos).mpr
    have hdecomp := Nat.mod_add_div n m
    calc
      (2 * (n / m) + 1) * m = m + 2 * (m * (n / m)) := by ring
      _ ≤ 2 * (n % m) + 2 * (m * (n / m)) := Nat.add_le_add_right hcarry _
      _ = 2 * (n % m + m * (n / m)) := by ring
      _ = 2 * n := by rw [hdecomp]
  have hterm : 1 ≤ (2 * n) / p ^ (r + 1) - 2 * (n / p ^ (r + 1)) := by
    dsimp [m] at hdiv_step
    omega
  exact hterm.trans
    (single_le_sum (f := fun j => (2 * n) / p ^ j - 2 * (n / p ^ j)) (fun _ _ => Nat.zero_le _) hmem)

lemma mod_pred_of_dvd_succ {n p : ℕ} (hp : 2 ≤ p) (hdvd : p ∣ n + 1) : n % p = p - 1 := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp at hq
    · exact hpos
  have hdecomp : n = (p - 1) + p * (q - 1) := by
    have hmul : p * q = p * (q - 1) + p := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega]
      ring
    omega
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Unconditional progression square-sieve bound for prime squares above `B` dividing `n - i`. -/
def H1 : Prop :=
  ∀ k B T : ℕ, 2 * k + 2 ≤ B →
    let M := B.factorial ^ (k + 1)
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1)

/-- Even-`k` single-digit window surplus on factorial-power progressions above the square-sieve loss. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → Even k → ∃ B T : ℕ, 2 * k + 2 ≤ B ∧
    let M := B.factorial ^ (k + 1)
    (k + 1) * (T / B + Nat.sqrt (M * T) + 1) <
      ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ (M * (t + 1) - 1) - i →
          ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1) / p ^ r) % p)))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.H1 := by
  intro h1 h2 k hk6 heven
  obtain ⟨B, T, hB, hmany⟩ := h2 k hk6 heven
  obtain ⟨t, hgood, hclean⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (h1 k B T hB) hmany)
  obtain ⟨ht, hwindow⟩ := mem_filter.mp hgood
  let M := B.factorial ^ (k + 1)
  let n := M * (t + 1) - 1
  have hbase : B ≤ M := (Nat.self_le_factorial B).trans
    (Nat.le_self_pow (by omega : k + 1 ≠ 0) _)
  have hm : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
  have hkn : k < n := by dsimp [n]; omega
  have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
  have halign (p : ℕ) (hp : p.Prime) (hpB : p ≤ B) : p ^ (k + 1) ∣ n + 1 := by
    rw [hn1]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpB) _) _
  have hfac_sq_dvd : (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 := by
    rw [hn1]
    have hd1 : Nat.factorial (k + 1) ∣ B.factorial := Nat.factorial_dvd_factorial (by omega)
    have hd2 : (Nat.factorial (k + 1)) ^ 2 ∣ (Nat.factorial (k + 1)) ^ (k + 1) :=
      Nat.pow_dvd_pow _ (by omega)
    have hd3 : (Nat.factorial (k + 1)) ^ (k + 1) ∣ B.factorial ^ (k + 1) :=
      pow_dvd_pow_of_dvd hd1 (k + 1)
    exact dvd_mul_of_dvd_left (hd2.trans hd3) (t + 1)
  refine ⟨n, hkn, hfac_sq_dvd, fun p hp hkp i hi hdvd => ?_⟩
  by_cases hpk1 : p = k + 1
  · subst hpk1
    have hp_n1 : (k + 1) ∣ n + 1 :=
      (dvd_pow_self (k + 1) (by omega : k + 1 ≠ 0)).trans (halign (k + 1) hp (by omega))
    have hoff : (k + 1) ∣ i + 1 := by
      have hsub := Nat.dvd_sub hp_n1 hdvd
      rwa [show n + 1 - (n - i) = i + 1 by omega] at hsub
    have hi_eq : i = k := by
      have hle := Nat.le_of_dvd (by omega : 0 < i + 1) hoff
      omega
    rw [hi_eq]
    have hp2_n1 : (k + 1) ^ 2 ∣ n + 1 :=
      (Nat.pow_dvd_pow (k + 1) (by omega : 2 ≤ k + 1)).trans (halign (k + 1) hp (by omega))
    have hv_self : padicValNat (k + 1) (k + 1) = 1 := padicValNat.self hp.one_lt
    have hv1 : padicValNat (k + 1) (n - k) ≤ 1 := by
      have hle := OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.padicValNat_sub_le_of_dvd_succ
        hp hkn hp2_n1 (by rw [hv_self]; omega)
      rwa [hv_self] at hle
    have hdig0 : k + 1 ≤ 2 * ((n / (k + 1) ^ 0) % (k + 1)) := by
      rw [pow_zero, Nat.div_one, mod_pred_of_dvd_succ hp.two_le hp_n1]
      omega
    exact hv1.trans (legendre_sum_pos_of_digit hp hdig0)
  · by_cases hpB : p ≤ B
    · exfalso
      have hp_n1 : p ∣ n + 1 :=
        (dvd_pow_self p (by omega : k + 1 ≠ 0)).trans (halign p hp hpB)
      have hoff : p ∣ i + 1 := by
        have hsub := Nat.dvd_sub hp_n1 hdvd
        rwa [show n + 1 - (n - i) = i + 1 by omega] at hsub
      have hle := Nat.le_of_dvd (by omega : 0 < i + 1) hoff
      omega
    · obtain ⟨r, hr⟩ := hwindow p hp (by omega) i hi hdvd
      have hne : n - i ≠ 0 := by omega
      have hsq : ¬ p ^ 2 ∣ n - i := fun hs =>
        hclean (mem_filter.mpr ⟨ht, p, hp, by omega, i, hi, hs⟩)
      have hv1 : padicValNat p (n - i) ≤ 1 := by
        rw [← Nat.factorization_def _ hp]
        exact Nat.lt_succ_iff.mp
          (lt_of_not_ge fun hge => hsq ((hp.pow_dvd_iff_le_factorization hne).mpr hge))
      exact hv1.trans (legendre_sum_pos_of_digit hp hr)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2
