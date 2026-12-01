import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H4_R3


-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H4.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H4.R3
-- Statement: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H4.R3 (merged parent chain)
--
-- H1: for p prime, K := k+1 <= n, p <= K, p^K | n+1:  v_p(K!) + v_p(C(n,K)) <= K.
--
-- Route (Mathlib-only, no extra axioms):
--  * `Nat.factorization_factorial` (Legendre): v_p(m!) = sum_{i} m / p^i over Ico 1 b, b > log p m.
--  * `div_add_div`: if d | n+1 then n / d = (n-K) / d + K / d  (the p^i <= K summands).
--  * `div_eq_div_tail`: if i > K and p^K | n+1, the interval (n-K, n] has no multiple of p^i,
--    so n / p^i = (n-K) / p^i  (the p^i > K summands).
--  Hence v_p(n!) - v_p((n-K)!) = sum_i K / p^i = v_p(K!).
--  * `Nat.choose_mul_factorial_mul_factorial` gives v_p(n!) = v_p(C(n,K)) + v_p(K!) + v_p((n-K)!),
--    so v_p(K!) + v_p(C(n,K)) = v_p(K!) <= K/(p-1) <= K (`Nat.factorization_factorial_le_div_pred`).

/-! Kummer/Legendre valuation step for Erdős 396. -/

open Finset

namespace Kummer396

/-- If `d ∣ n + 1` then `n = d * (q - 1) + (d - 1)` for some `q ≥ 1`. -/
lemma dec_of_dvd {n d : ℕ} (hd : 0 < d) (h : d ∣ n + 1) :
    ∃ q, 1 ≤ q ∧ n = d * (q - 1) + (d - 1) := by
  obtain ⟨q, hq⟩ := h
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with hq0 | hqp
    · subst hq0; rw [Nat.mul_zero] at hq; omega
    · exact hqp
  refine ⟨q, hq0, ?_⟩
  have hB : d ≤ d * q := Nat.le_mul_of_pos_right d hq0
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

/-- Division on the shape produced by `dec_of_dvd`. -/
lemma div_of_dec {d q : ℕ} (hd : 0 < d) :
    (d * (q - 1) + (d - 1)) / d = q - 1 := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by omega)]
  omega

/-- Subtracting `d * a + r` from the shape produced by `dec_of_dvd`, then dividing. -/
lemma div_sub_dec {d q a r : ℕ} (hd : 0 < d) (hr : r < d) (ha : a ≤ q - 1) :
    (d * (q - 1) + (d - 1) - (d * a + r)) / d = q - 1 - a := by
  have hB : d * a ≤ d * (q - 1) := Nat.mul_le_mul_left d ha
  have hm : d * (q - 1) + (d - 1) - (d * a + r) = (d - 1 - r) + (d * (q - 1) - d * a) := by
    omega
  rw [← Nat.mul_sub_left_distrib] at hm
  rw [hm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by omega)]
  omega

/-- **Floor identity**: if `d ∣ n + 1` then `n / d = (n - K) / d + K / d`. -/
lemma div_add_div {n K d : ℕ} (hd : 0 < d) (hdvd : d ∣ n + 1) (hKn : K ≤ n) :
    n / d = (n - K) / d + K / d := by
  obtain ⟨q, hq0, hq⟩ := dec_of_dvd hd hdvd
  have hr : K % d < d := Nat.mod_lt _ hd
  have hK : d * (K / d) + K % d = K := Nat.div_add_mod K d
  have hA : d * (q - 1) = d * q - d := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hBd : d ≤ d * q := Nat.le_mul_of_pos_right d hq0
  have ha : K / d ≤ q - 1 := by
    have hlt : K < d * q := by omega
    have hstep : K / d < q := by
      rw [← Nat.mul_lt_mul_left hd]
      calc d * (K / d) ≤ K := by omega
        _ < d * q := hlt
    omega
  have hsecond : (d * (q - 1) + (d - 1) - K) / d = q - 1 - K / d := by
    conv_lhs => rw [← hK]
    exact div_sub_dec hd hr ha
  rw [hq, div_of_dec hd, hsecond]
  omega

/-- For `p ^ K ∣ n + 1` and `i > K`, the interval `(n - K, n]` contains no multiple of `p ^ i`. -/
lemma div_eq_div_tail {p n K i : ℕ} (hp : p.Prime) (hKn : K ≤ n) (hdvd : p ^ K ∣ n + 1)
    (hKi : K < i) : n / p ^ i = (n - K) / p ^ i := by
  have hd : 0 < p ^ i := Nat.pow_pos hp.pos
  have hpKpi : p ^ K ∣ p ^ i := pow_dvd_pow p (le_of_lt hKi)
  obtain ⟨A, r, hA, hr, h2⟩ : ∃ A r : ℕ, A = (n / p ^ i) * p ^ i ∧ r = n % p ^ i ∧ A + r = n := by
    refine ⟨(n / p ^ i) * p ^ i, n % p ^ i, rfl, rfl, ?_⟩
    rw [Nat.mul_comm]
    exact Nat.div_add_mod n (p ^ i)
  have hmod : p ^ K ∣ r + 1 := by
    have h1 : r + 1 = n + 1 - A := by omega
    rw [h1]
    exact Nat.dvd_sub hdvd (hA ▸ Dvd.dvd.mul_left hpKpi (n / p ^ i))
  have hge : p ^ K ≤ r + 1 := Nat.le_of_dvd (by omega) hmod
  have hKpi : K < p ^ K := Nat.lt_pow_self hp.one_lt
  have hrK : K ≤ r := by omega
  have hrlt : r < p ^ i := by rw [hr]; exact Nat.mod_lt _ hd
  symm
  refine Nat.div_eq_of_lt_le (k := n / p ^ i) (n := p ^ i) (m := n - K) ?_ ?_
  · rw [← hA]; omega
  · rw [Nat.add_one_mul, ← hA]; omega

/-- Each Legendre summand for `n ! - (n - K)!` equals the one for `K !`. -/
lemma summand {p n K i : ℕ} (hp : p.Prime) (hKn : K ≤ n) (hdvd : p ^ K ∣ n + 1) :
    (n - K) / p ^ i + K / p ^ i = n / p ^ i := by
  by_cases hcase : i ≤ K
  · exact (div_add_div (Nat.pow_pos hp.pos) (Nat.dvd_trans (pow_dvd_pow p hcase) hdvd) hKn).symm
  · have hcase' : K < i := Nat.lt_of_not_le hcase
    rw [div_eq_div_tail hp hKn hdvd hcase',
      Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt)
        (Nat.pow_le_pow_right hp.pos (le_of_lt hcase'))),
      Nat.add_zero]

/-- Legendre's formula cancels: `v_p(K!) + v_p((n-K)!) = v_p(n!)`. -/
lemma factorization_eq {p n K : ℕ} (hp : p.Prime) (hKn : K ≤ n) (hdvd : p ^ K ∣ n + 1) :
    (K.factorial).factorization p + ((n - K).factorial).factorization p
      = (n.factorial).factorization p := by
  have hb : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
  have h1 := Nat.factorization_factorial (p := p) hp (n := n) (b := Nat.log p n + 1) hb
  have h2 := Nat.factorization_factorial (p := p) hp (n := n - K) (b := Nat.log p n + 1)
    (lt_of_le_of_lt (Nat.log_mono_right (b := p) (Nat.sub_le n K)) hb)
  have h3 := Nat.factorization_factorial (p := p) hp (n := K) (b := Nat.log p n + 1)
    (lt_of_le_of_lt (Nat.log_mono_right (b := p) hKn) hb)
  have h4 : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i
      = ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), ((n - K) / p ^ i + K / p ^ i) :=
    Finset.sum_congr rfl fun i _ => (summand hp hKn hdvd).symm
  rw [Finset.sum_add_distrib] at h4
  omega

/-- **The step**: `v_p(K!) + v_p(C(n, K)) ≤ K` when `p ^ K ∣ n + 1`. -/
lemma solution_aux {p n K : ℕ} (hp : p.Prime) (hKn : K ≤ n) (hdvd : p ^ K ∣ n + 1) :
    (K.factorial).factorization p + (n.choose K).factorization p ≤ K := by
  have hfac : n.choose K * K.factorial * (n - K).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hKn
  have hC : n.choose K ≠ 0 := (Nat.choose_pos hKn).ne'
  have hKf : K.factorial ≠ 0 := (Nat.factorial_pos K).ne'
  have hFf : (n - K).factorial ≠ 0 := (Nat.factorial_pos (n - K)).ne'
  have hval : (n.factorial).factorization p
      = (n.choose K).factorization p + (K.factorial).factorization p
        + ((n - K).factorial).factorization p := by
    rw [← hfac, Nat.factorization_mul (Nat.mul_ne_zero hC hKf) hFf,
      Nat.factorization_mul hC hKf]
    simp only [Finsupp.add_apply]
  have hsum := factorization_eq hp hKn hdvd
  have hle : (K.factorial).factorization p ≤ K :=
    le_trans (Nat.factorization_factorial_le_div_pred hp K) (Nat.div_le_self K (p - 1))
  omega

end Kummer396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H4_R3.H1 := by
  intro k n p hp hkn hpk hdvd
  exact Kummer396.solution_aux (p := p) (n := n) (K := k + 1) hp hkn hdvd
