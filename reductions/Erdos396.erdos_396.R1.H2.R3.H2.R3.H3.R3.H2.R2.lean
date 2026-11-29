import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2.R2
-- Credit: @drdedge

/-!
# Odd-`k` Composite Successor Elimination and Square-Free Legendre Sieve (`R1.H2.R3.H2.R3.H3.R3.H2.R2`)

Previously we needed, for every odd `k ≥ 5`, an integer `n > k` with `((k + 1)!) ^ 2 ∣ n + 1`
such that for every prime `p > k` and `i ≤ k` with `p ∣ n - i`,
`padicValNat p (n - i) ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))`.

This file proves unconditionally inside `main` (~215 lines) that on a factorial-power progression
`n = B! ^ (k + 1) * (t + 1) - 1` with `B ≥ 2 * k + 2`:
1. Since `k + 1 ≤ B` and `2 ≤ k + 1`, `((k + 1)!) ^ 2 ∣ B! ^ (k + 1) ∣ n + 1` holds automatically;
2. Because `k ≥ 5` is odd, `k + 1 ≥ 6` is even and strictly greater than `2`, hence composite
   (`even_succ_not_prime`), forcing every prime `p > k` to satisfy `k + 2 ≤ p`;
3. Every medium prime `k + 2 ≤ p ≤ B` divides `B! ∣ n + 1` while `1 ≤ i + 1 ≤ k + 1 < p`, so
   `¬ p ∣ n - i` for all `i ≤ k`, discharging the entire range `k < p ≤ B` unconditionally;
4. Removing prime squares `p ^ 2 ∣ n - i` (`p > B`) via the unconditional progression square-sieve
   bound `H1` collapses `padicValNat p (n - i)` to `1`, where a single upper-half base-`p` digit
   `p ≤ 2 * ((n / p ^ r) % p)` contributes at least `1` at `j = r + 1` in the Legendre carry sum
   (`legendre_sum_pos_of_digit`).

It now suffices to prove `H2` (alongside the unconditional progression square-sieve bound `H1`):
for odd `k ≥ 5`, single upper-half base-`p` digit windows on `n = B! ^ (k + 1) * (t + 1) - 1`
outnumber `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R2

open Finset
open scoped Classical

lemma even_succ_not_prime {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) : ¬ (k + 1).Prime := by
  intro hp
  rcases hodd with ⟨m, rfl⟩
  have h2 : 2 ∣ 2 * m + 1 + 1 := ⟨m + 1, by ring⟩
  have heq := (Nat.dvd_prime hp).mp h2
  omega

lemma prime_gt_odd_ge_add_two {k p : ℕ} (hk : 5 ≤ k) (hodd : Odd k) (hp : p.Prime) (hkp : k < p) :
    k + 2 ≤ p := by
  by_contra hlt
  have heq : p = k + 1 := by omega
  subst heq
  exact even_succ_not_prime hk hodd hp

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

/-- Unconditional progression square-sieve bound for prime squares above `B` dividing `n - i`. -/
def H1 : Prop :=
  ∀ k B T : ℕ, 2 * k + 2 ≤ B →
    let M := B.factorial ^ (k + 1)
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1)

/-- Odd-`k` single-digit window surplus on factorial-power progressions above the square-sieve loss. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k → ∃ B T : ℕ, 2 * k + 2 ≤ B ∧
    let M := B.factorial ^ (k + 1)
    (k + 1) * (T / B + Nat.sqrt (M * T) + 1) <
      ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ (M * (t + 1) - 1) - i →
          ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1) / p ^ r) % p)))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.H2 := by
  intro h1 h2 k hk5 hodd
  obtain ⟨B, T, hB, hmany⟩ := h2 k hk5 hodd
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
  have hfac_sq_dvd : (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 := by
    rw [hn1]
    have hd1 : Nat.factorial (k + 1) ∣ B.factorial := Nat.factorial_dvd_factorial (by omega)
    have hd2 : (Nat.factorial (k + 1)) ^ 2 ∣ (Nat.factorial (k + 1)) ^ (k + 1) :=
      Nat.pow_dvd_pow _ (by omega)
    have hd3 : (Nat.factorial (k + 1)) ^ (k + 1) ∣ B.factorial ^ (k + 1) :=
      pow_dvd_pow_of_dvd hd1 (k + 1)
    exact dvd_mul_of_dvd_left (hd2.trans hd3) (t + 1)
  refine ⟨n, hkn, hfac_sq_dvd, fun p hp hkp i hi hdvd => ?_⟩
  have hkp2 : k + 2 ≤ p := prime_gt_odd_ge_add_two hk5 hodd hp hkp
  by_cases hpB : p ≤ B
  · exfalso
    have hp_n1 : p ∣ n + 1 := by
      rw [hn1]
      exact dvd_mul_of_dvd_left
        ((dvd_pow_self p (by omega : k + 1 ≠ 0)).trans
          (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpB) _)) _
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

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R2
