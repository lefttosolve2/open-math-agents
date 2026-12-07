import OMAReductions.R_mo_501319_R1

/-!
# Reduction of `mo-501319.R1.H1`

We reduce the zero characterization of `OMA.S_mo_501319.oddColumnSum` to two independent,
classical `PowerSeries ℤ` identities (neither of which mentions `triangle`, `oddColumnSum`,
or `represented`):

1. `H1`: Lovejoy's overpartition-rank / Appell-Lerch identity
   $$\theta_4(q) \left(1 + 2 \sum_{j \ge 1} \frac{q^{j(j+1)/2}}{(-q; q)_j (1 + q^j)}\right)
     = 1 + 8 \sum_{n \ge 1} \frac{(-1)^n q^{n^2 + n}}{(1 + q^n)^2}.$$
2. `H2`: Bringmann-Lovejoy / Andrews-Kronecker's indefinite-theta identity
   $$\theta_4(q) \left(1 + \sum_{n \ge 1} \bigl(4\,O_{\mathrm{target}}(n) - 2\,d(n)\bigr) q^n\right)
     = 1 + 8 \sum_{n \ge 1} \frac{(-1)^n q^{n^2 + n}}{(1 + q^n)^2},$$
   where $O_{\mathrm{target}}(n)$ counts $(x, y, z)$ with $x \ge 0$, $y, z \ge 1$,
   $y \equiv z \pmod 2$, $xy + yz + zx = n$, weighted by $(-1)^{y-1}$.

Inside `main`, we prove in full:
- the difference recurrence for `triangle n k`,
- the generating-function functional equation $(1 - v X^{m+1}) g_m(v) + v X^{m+1} g_{m+1}(v)
  = v X^{m+1} / (1 - v X^{m+1})$ at $v = 1$ and $v = -1$,
- Kluyver's divisor-sum identity $\sum_{k=1}^n T(n, k) = d(n)$ (from $v = 1$),
- Lovejoy's iterated series for $g_0(-1)$ (from $v = -1$),
- cancellation of the unit $\theta_4(q) \in \mathbb{Z}[[q]]$ to conclude
  `oddColumnSum n = O_target n` for all $n \ge 1$,
- and the parity / representability equivalence
  `O_target n = 0 ↔ n % 4 = 2 ∧ ¬ represented n` for all $n > 0$.
-/

namespace OMA.R_mo_501319_R1_H1_R1

open OMA.S_mo_501319 Finset PowerSeries

/-! ### Part 1: Difference recurrence for `triangle` -/

private lemma triangle_zero_right (n : ℕ) : triangle n 0 = 0 := by
  rw [triangle]; simp

private lemma triangle_one_right (n : ℕ) : triangle n 1 = if n = 1 then 1 else 0 := by
  rw [triangle]; simp

private lemma triangle_eq_zero_of_lt {n k : ℕ} (h : n < k) : triangle n k = 0 := by
  rw [triangle]
  split_ifs <;> omega

private lemma triangle_zero_left (k : ℕ) : triangle 0 k = 0 := by
  cases k with
  | zero => exact triangle_zero_right 0
  | succ k => exact triangle_eq_zero_of_lt (Nat.succ_pos k)

private def colSum (n k : ℕ) : ℤ :=
  ∑ j ∈ range n, triangle (j + 1) k

private lemma colSum_succ (n k : ℕ) :
    colSum (n + 1) k = colSum n k + triangle (n + 1) k := by
  unfold colSum
  rw [sum_range_succ]

private lemma colSum_eq_of_ge {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    colSum n k = 1 + ∑ i ∈ range (k - 1), triangle (n - (i + 1)) (k - 1) := by
  have hn1 : n = (n - 1) + 1 := by omega
  have htri : triangle n k =
      1 + (∑ i : Fin (k - 1), triangle (n - (i.val + 1)) (k - 1)) -
      (∑ i : Fin (n - 1), triangle (i.val + 1) k) := by
    conv_lhs => rw [triangle]
    simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, hkn, ↓reduceIte]
  have hcol : colSum n k = colSum (n - 1) k + triangle n k := by
    conv_lhs => rw [hn1, colSum_succ]
    rw [← hn1]
  have hsum1 : (∑ i : Fin (k - 1), triangle (n - (i.val + 1)) (k - 1)) =
      ∑ i ∈ range (k - 1), triangle (n - (i + 1)) (k - 1) :=
    Fin.sum_univ_eq_sum_range (fun i => triangle (n - (i + 1)) (k - 1)) (k - 1)
  have hsum2 : (∑ i : Fin (n - 1), triangle (i.val + 1) k) = colSum (n - 1) k :=
    Fin.sum_univ_eq_sum_range (fun i => triangle (i + 1) k) (n - 1)
  rw [hcol, htri, hsum1, hsum2]
  ring

private lemma colSum_eq_zero_of_lt {n k : ℕ} (h : n < k) : colSum n k = 0 := by
  unfold colSum
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjlt : j < n := mem_range.mp hj
  exact triangle_eq_zero_of_lt (by omega)

private lemma triangle_diag (k : ℕ) (hk : 1 ≤ k) : triangle k k = k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [triangle_one_right]; simp
    | succ k =>
      have hge2 : 2 ≤ k + 2 := by omega
      have hcol := colSum_eq_of_ge hge2 (le_refl (k + 2))
      have hcol_prev : colSum (k + 1) (k + 2) = 0 := colSum_eq_zero_of_lt (by omega)
      have htri : triangle (k + 2) (k + 2) = colSum (k + 2) (k + 2) - colSum (k + 1) (k + 2) := by
        rw [colSum_succ]; ring
      rw [htri, hcol, hcol_prev, sub_zero]
      have hsum : ∑ i ∈ range (k + 2 - 1), triangle (k + 2 - (i + 1)) (k + 2 - 1) =
          triangle (k + 1) (k + 1) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi0
          exact triangle_eq_zero_of_lt (by omega)
        · intro h0
          have : 0 ∈ range (k + 2 - 1) := mem_range.mpr (by omega)
          exact absurd this h0
      rw [hsum, ih (by omega)]
      push_cast
      ring

private lemma triangle_rec_gt {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    triangle n k = triangle (n - 1) (k - 1) - triangle (n - k) (k - 1) := by
  have hn1 : n = (n - 1) + 1 := by omega
  have hdiff : triangle n k = colSum n k - colSum (n - 1) k := by
    conv_rhs => rw [hn1, colSum_succ]
    rw [← hn1]; ring
  rw [hdiff, colSum_eq_of_ge hk (by omega), colSum_eq_of_ge hk (by omega)]
  set m := k - 1
  have hm1 : 1 ≤ m := by omega
  have hrm : range m = range ((m - 1) + 1) := by congr 1; omega
  have h1 : ∑ i ∈ range m, triangle (n - (i + 1)) m =
      triangle (n - 1) m + ∑ i ∈ range (m - 1), triangle (n - (i + 2)) m := by
    rw [hrm, sum_range_succ', zero_add, add_comm]
  have h2 : ∑ i ∈ range m, triangle (n - 1 - (i + 1)) m =
      (∑ i ∈ range (m - 1), triangle (n - (i + 2)) m) + triangle (n - k) m := by
    rw [hrm, sum_range_succ]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      congr 1; omega
    · congr 1; omega
  rw [h1, h2]
  ring

private lemma triangle_rec (n k : ℕ) (hk : 2 ≤ k) :
    triangle n k = (if n = k then 1 else 0) + triangle (n - 1) (k - 1) - triangle (n - k) (k - 1) := by
  by_cases hlt : n < k
  · have h1 : triangle n k = 0 := triangle_eq_zero_of_lt hlt
    have h2 : triangle (n - 1) (k - 1) = 0 := triangle_eq_zero_of_lt (by omega)
    have h3 : triangle (n - k) (k - 1) = 0 := by
      have : n - k = 0 := by omega
      rw [this]; exact triangle_zero_left _
    simp [h1, h2, h3, show n ≠ k by omega]
  · by_cases heq : n = k
    · subst heq
      have h1 : triangle n n = n := triangle_diag n (by omega)
      have h2 : triangle (n - 1) (n - 1) = (n - 1 : ℕ) := triangle_diag (n - 1) (by omega)
      have h3 : triangle (n - n) (n - 1) = 0 := by rw [Nat.sub_self]; exact triangle_zero_left _
      simp only [↓reduceIte, h1, h2, h3, sub_zero]
      have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      linarith
    · simp only [heq, ↓reduceIte, zero_add]
      exact triangle_rec_gt hk (by omega)

/-! ### Part 2: PowerSeries helpers and universal functional equation -/

private noncomputable def invOneSub (v : ℤ) (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if d ∣ n then v ^ (n / d) else 0

private lemma coeff_invOneSub (v : ℤ) (d n : ℕ) :
    PowerSeries.coeff n (invOneSub v d) = if d ∣ n then v ^ (n / d) else 0 := by
  simp [invOneSub]

private lemma one_sub_mul_invOneSub (v : ℤ) (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ d) * invOneSub v d = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    coeff_invOneSub, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ d ≤ 0 := by omega
    simp [hnot]
  · simp only [hn0, ↓reduceIte]
    by_cases hle : d ≤ n
    · simp only [hle, ↓reduceIte, coeff_invOneSub]
      by_cases hdvd : d ∣ n
      · obtain ⟨q, hq⟩ := hdvd
        have hqpos : 1 ≤ q := by
          rcases q with _ | q
          · simp at hq; omega
          · omega
        have hsub : n - d = d * (q - 1) := by
          rw [hq, Nat.mul_sub_left_distrib, mul_one]
        have hdvd' : d ∣ n - d := ⟨q - 1, hsub⟩
        have hdiv1 : n / d = q := by rw [hq, Nat.mul_div_right q hd]
        have hdiv2 : (n - d) / d = q - 1 := by rw [hsub, Nat.mul_div_right (q - 1) hd]
        simp only [show d ∣ n from ⟨q, hq⟩, hdvd', ↓reduceIte, hdiv1, hdiv2]
        have hpow : v ^ q = v * v ^ (q - 1) := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow, sub_self]
      · have hndvd : ¬ d ∣ n - d := by
          intro ⟨q, hq⟩
          apply hdvd
          exact ⟨q + 1, by rw [Nat.mul_add, mul_one]; omega⟩
        simp [hdvd, hndvd]
    · have hndvd : ¬ d ∣ n := by
        intro h
        have := Nat.le_of_dvd (by omega) h
        omega
      simp [hle, hndvd]

private lemma coeff_mul_eq_zero_of_vanish {p q : PowerSeries ℤ} {d : ℕ}
    (hp : ∀ t < d, PowerSeries.coeff t p = 0) {n : ℕ} (hn : n < d) :
    PowerSeries.coeff n (p * q) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [hp ab.1 (by omega), zero_mul]

private lemma coeff_mul_eq_zero_of_vanish_right {p q : PowerSeries ℤ} {d : ℕ}
    (hq : ∀ t < d, PowerSeries.coeff t q = 0) {n : ℕ} (hn : n < d) :
    PowerSeries.coeff n (p * q) = 0 := by
  rw [mul_comm]
  exact coeff_mul_eq_zero_of_vanish hq hn

private lemma coeff_mul_eq_zero_of_vanish_both {p q : PowerSeries ℤ} {d1 d2 : ℕ}
    (hp : ∀ t < d1, PowerSeries.coeff t p = 0)
    (hq : ∀ t < d2, PowerSeries.coeff t q = 0) {n : ℕ} (hn : n < d1 + d2) :
    PowerSeries.coeff n (p * q) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases h1 : ab.1 < d1
  · rw [hp ab.1 h1, zero_mul]
  · rw [hq ab.2 (by omega), mul_zero]

private noncomputable def colPS (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => triangle n k

private lemma colPS_one : colPS 1 = PowerSeries.X := by
  ext n
  simp [colPS, triangle_one_right, PowerSeries.coeff_X]

private lemma colPS_vanish (k n : ℕ) (h : n < k) : PowerSeries.coeff n (colPS k) = 0 := by
  simp [colPS, triangle_eq_zero_of_lt h]

private lemma colPS_rec (k : ℕ) (hk : 1 ≤ k) :
    colPS (k + 1) = (PowerSeries.X : PowerSeries ℤ) ^ (k + 1) +
      ((PowerSeries.X : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * colPS k := by
  ext n
  rw [sub_mul, map_add, map_sub, PowerSeries.coeff_X_pow]
  have hX1 : PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) * colPS k) =
      if 1 ≤ n then triangle (n - 1) k else 0 := by
    simpa [pow_one, colPS] using
      PowerSeries.coeff_X_pow_mul' (R := ℤ) (p := colPS k) (n := 1) (d := n)
  have hXk : PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ (k + 1) * colPS k) =
      if k + 1 ≤ n then triangle (n - (k + 1)) k else 0 := by
    simpa [colPS] using
      PowerSeries.coeff_X_pow_mul' (R := ℤ) (p := colPS k) (n := k + 1) (d := n)
  rw [hX1, hXk]
  simp only [colPS, PowerSeries.coeff_mk]
  have hrec := triangle_rec n (k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hrec
  rw [hrec]
  by_cases hn0 : n = 0
  · subst hn0
    simp [triangle_zero_left]
  · have h1le : 1 ≤ n := by omega
    simp only [h1le, ↓reduceIte]
    by_cases hle : k + 1 ≤ n
    · simp [hle]; ring
    · have hsub0 : n - (k + 1) = 0 := by omega
      simp [hle, hsub0, triangle_zero_left]

private noncomputable def gSum (v : ℤ) (m K : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ range K, (PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ m) ^ (k + 1) * colPS (k + 1)

private lemma coeff_gSum_term_vanish (v : ℤ) (m k n : ℕ) (hn : n < (m + 1) * (k + 1)) :
    PowerSeries.coeff n
      ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ m) ^ (k + 1) * colPS (k + 1)) = 0 := by
  rw [mul_pow, ← pow_mul, ← map_pow, mul_assoc]
  rw [PowerSeries.coeff_C_mul]
  have h0 : PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ (m * (k + 1)) * colPS (k + 1)) = 0 := by
    apply coeff_mul_eq_zero_of_vanish_both (d1 := m * (k + 1)) (d2 := k + 1)
    · intro t ht
      rw [PowerSeries.coeff_X_pow]
      simp [show t ≠ m * (k + 1) by omega]
    · intro t ht
      exact colPS_vanish (k + 1) t ht
    · nlinarith
  rw [h0, mul_zero]

private lemma gSum_func_eq (v : ℤ) (m K : ℕ) :
    (1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gSum v m (K + 1) +
      (PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gSum v (m + 1) K =
      (∑ k ∈ range (K + 1), (PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) ^ (k + 1)) -
        (PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) *
          ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ m) ^ (K + 1) * colPS (K + 1)) := by
  set u := PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ m
  set w := PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)
  have hwu : w = u * PowerSeries.X := by
    simp only [u, w, pow_succ]
    ring
  have hg_split : gSum v m (K + 1) = gSum v m K + u ^ (K + 1) * colPS (K + 1) := by
    unfold gSum
    rw [sum_range_succ]
  have hfirst : gSum v m (K + 1) = w + ∑ k ∈ range K, u ^ (k + 2) * colPS (k + 2) := by
    unfold gSum
    rw [sum_range_succ', pow_one, colPS_one, add_comm]
    congr 1
    rw [hwu]
  have hmain : gSum v m (K + 1) - w * gSum v m K + w * gSum v (m + 1) K =
      ∑ k ∈ range (K + 1), w ^ (k + 1) := by
    rw [hfirst]
    unfold gSum
    change w + (∑ k ∈ range K, u ^ (k + 2) * colPS (k + 2)) -
        w * (∑ k ∈ range K, u ^ (k + 1) * colPS (k + 1)) +
        w * (∑ k ∈ range K, w ^ (k + 1) * colPS (k + 1)) =
      ∑ k ∈ range (K + 1), w ^ (k + 1)
    rw [Finset.mul_sum, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib, add_assoc,
      ← Finset.sum_add_distrib]
    conv_rhs => rw [sum_range_succ', pow_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [colPS_rec (k + 1) (by omega)]
    have hp1 : w * (u ^ (k + 1) * colPS (k + 1)) = u ^ (k + 2) * (PowerSeries.X * colPS (k + 1)) := by
      rw [hwu, pow_succ]; ring
    have hp2 : w * (w ^ (k + 1) * colPS (k + 1)) =
        u ^ (k + 2) * ((PowerSeries.X : PowerSeries ℤ) ^ (k + 2) * colPS (k + 1)) := by
      rw [hwu, mul_pow, pow_succ, pow_succ]; ring
    have hp3 : u ^ (k + 2) * (PowerSeries.X : PowerSeries ℤ) ^ (k + 2) = w ^ (k + 2) := by
      rw [hwu, ← mul_pow]
    rw [hp1, hp2, ← hp3]
    ring
  calc
    (1 - w) * gSum v m (K + 1) + w * gSum v (m + 1) K
        = gSum v m (K + 1) - w * (gSum v m K + u ^ (K + 1) * colPS (K + 1)) + w * gSum v (m + 1) K := by
          conv_lhs => rw [sub_mul, one_mul, hg_split]
          rw [← hg_split]
    _ = (gSum v m (K + 1) - w * gSum v m K + w * gSum v (m + 1) K) - w * (u ^ (K + 1) * colPS (K + 1)) := by
          ring
    _ = (∑ k ∈ range (K + 1), w ^ (k + 1)) - w * (u ^ (K + 1) * colPS (K + 1)) := by
          rw [hmain]

private lemma coeff_gSum_stable (v : ℤ) (m K n : ℕ) (hK : n ≤ K) :
    PowerSeries.coeff n (gSum v m K) = PowerSeries.coeff n (gSum v m n) := by
  induction K with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ K ih =>
    by_cases hEq : n = K + 1
    · subst hEq; rfl
    · have hle : n ≤ K := by omega
      unfold gSum
      rw [sum_range_succ, map_add]
      have hz : PowerSeries.coeff n
          ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ m) ^ (K + 1) * colPS (K + 1)) = 0 :=
        coeff_gSum_term_vanish v m K n (by nlinarith)
      rw [hz, add_zero]
      exact ih hle

private noncomputable def gPS (v : ℤ) (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (gSum v m n)

private lemma coeff_gPS_eq_gSum (v : ℤ) (m K n : ℕ) (hK : n ≤ K) :
    PowerSeries.coeff n (gPS v m) = PowerSeries.coeff n (gSum v m K) := by
  simp only [gPS, PowerSeries.coeff_mk]
  exact (coeff_gSum_stable v m K n hK).symm

private lemma gPS_vanish (v : ℤ) (m n : ℕ) (hn : n ≤ m) :
    PowerSeries.coeff n (gPS v m) = 0 := by
  rw [coeff_gPS_eq_gSum v m n n (le_refl n)]
  unfold gSum
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  exact coeff_gSum_term_vanish v m k n (by nlinarith)

private lemma coeff_geom_partial (v : ℤ) (d K n : ℕ) (hd : 0 < d) (hK : n ≤ K) :
    PowerSeries.coeff n (∑ k ∈ range K, (PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ d) ^ (k + 1)) =
      PowerSeries.coeff n (PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ d * invOneSub v d) := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rw [map_sum]
  have hterm (k : ℕ) :
      PowerSeries.coeff n ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ d) ^ (k + 1)) =
        if n = d * (k + 1) then v ^ (k + 1) else 0 := by
    rw [mul_pow, ← pow_mul, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hle : d ≤ n
  · simp only [hle, ↓reduceIte, coeff_invOneSub]
    by_cases hdvd : d ∣ n - d
    · obtain ⟨q, hq⟩ := hdvd
      have hn : n = d * (q + 1) := by rw [Nat.mul_add, mul_one]; omega
      have hdiv : (n - d) / d = q := by rw [hq, Nat.mul_div_right q hd]
      have hqlt : q < K := by nlinarith
      simp only [show d ∣ n - d from ⟨q, hq⟩, ↓reduceIte, hdiv]
      rw [Finset.sum_eq_single q]
      · simp [hn, pow_succ, mul_comm]
      · intro k _ hkq
        have : n ≠ d * (k + 1) := by
          intro heq
          have : q + 1 = k + 1 := Nat.eq_of_mul_eq_mul_left hd (hn.symm.trans heq)
          omega
        simp [this]
      · intro hqmem
        exact absurd (mem_range.mpr hqlt) hqmem
    · simp only [hdvd, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : n ≠ d * (k + 1) := by
        intro heq
        apply hdvd
        exact ⟨k, by rw [heq, Nat.mul_add, mul_one, Nat.add_sub_cancel]⟩
      simp [this]
  · simp only [hle, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : n ≠ d * (k + 1) := by nlinarith
    simp [this]

private lemma gPS_func_eq (v : ℤ) (m : ℕ) :
    (1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gPS v m +
      PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * gPS v (m + 1) =
      PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub v (m + 1) := by
  ext n
  have hfe := congr_arg (PowerSeries.coeff n) (gSum_func_eq v m n)
  have hl1 : PowerSeries.coeff n
      ((1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gPS v m) =
      PowerSeries.coeff n
        ((1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gSum v m (n + 1)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [coeff_gPS_eq_gSum v m (n + 1) ab.2 (by omega)]
  have hl2 : PowerSeries.coeff n
      ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gPS v (m + 1)) =
      PowerSeries.coeff n
        ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gSum v (m + 1) n) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [coeff_gPS_eq_gSum v (m + 1) n ab.2 (by omega)]
  have hrem : PowerSeries.coeff n
      ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) *
        ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ m) ^ (n + 1) * colPS (n + 1))) = 0 := by
    apply coeff_mul_eq_zero_of_vanish_right (d := n + 1)
    · intro t ht
      exact coeff_gSum_term_vanish v m n t (by nlinarith)
    · omega
  rw [map_add, hl1, hl2, ← map_add, hfe, map_sub, hrem, sub_zero]
  exact coeff_geom_partial v (m + 1) (n + 1) n (by omega) (by omega)

/-! ### Part 3: Uniqueness of solutions to the functional equation -/

private lemma func_eq_unique (v : ℤ) (F G : ℕ → PowerSeries ℤ)
    (hF : ∀ m, (1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * F m +
      PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * F (m + 1) =
      PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub v (m + 1))
    (hG : ∀ m, (1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * G m +
      PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * G (m + 1) =
      PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub v (m + 1))
    (hFv : ∀ m n, n ≤ m → PowerSeries.coeff n (F m) = 0)
    (hGv : ∀ m n, n ≤ m → PowerSeries.coeff n (G m) = 0) :
    ∀ n m, PowerSeries.coeff n (F m) = PowerSeries.coeff n (G m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m
    by_cases hle : n ≤ m
    · rw [hFv m n hle, hGv m n hle]
    · have hsub : F m - G m =
          PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) *
            ((F m - G m) - (F (m + 1) - G (m + 1))) := by
        have h1 := hF m
        have h2 := hG m
        have h3 : (1 - PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * (F m - G m) +
            PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * (F (m + 1) - G (m + 1)) = 0 := by
          linear_combination h1 - h2
        linear_combination h3
      have hc := congr_arg (PowerSeries.coeff n) hsub
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at hc
      have hmle : m + 1 ≤ n := by omega
      simp only [hmle, ↓reduceIte, map_sub] at hc
      have h1 := ih (n - (m + 1)) (by omega) m
      have h2 := ih (n - (m + 1)) (by omega) (m + 1)
      rw [h1, h2] at hc
      simp at hc
      linarith

/-! ### Part 4: Kluyver's divisor-sum identity at `v = 1` -/

private noncomputable def pochQ : ℕ → PowerSeries ℤ
  | 0 => 1
  | k + 1 => pochQ k * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1))

private noncomputable def invPoch1 (m : ℕ) : ℕ → PowerSeries ℤ
  | 0 => 1
  | k + 1 => invPoch1 m k * invOneSub 1 (m + 1 + k)

private lemma invPoch1_shift (m k : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * invPoch1 m (k + 1) = invPoch1 (m + 1) k := by
  induction k with
  | zero =>
    simp only [invPoch1, one_mul, add_zero]
    have h := one_sub_mul_invOneSub 1 (m + 1) (by omega)
    simpa using h
  | succ k ih =>
    conv_lhs => rw [invPoch1]
    rw [← mul_assoc, ih]
    conv_rhs => rw [invPoch1]
    congr 2; omega

private noncomputable def err1 (m k : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * pochQ k * invPoch1 m (k + 1)

private lemma err1_telescope (m k : ℕ) :
    err1 m k - err1 m (k + 1) =
      (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * pochQ k * invPoch1 (m + 1) (k + 1) := by
  unfold err1
  have hmul : invPoch1 m (k + 1) =
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1 + (k + 1))) * invPoch1 m (k + 2) := by
    conv_rhs => rw [invPoch1]
    rw [mul_left_comm (1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1 + (k + 1))) (invPoch1 m (k + 1))]
    have h := one_sub_mul_invOneSub 1 (m + 1 + (k + 1)) (by omega)
    simp only [map_one, one_mul] at h
    rw [h, mul_one]
  have hcancel : (1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1 + (k + 1))) -
      (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) =
      1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) := by
    rw [pow_add]; ring
  have hpow : (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * (k + 1)) =
      (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) := by
    rw [mul_add, mul_one, pow_add]
  calc
    (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * pochQ k * invPoch1 m (k + 1) -
        (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * (k + 1)) * pochQ (k + 1) * invPoch1 m (k + 2)
        = (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * pochQ k *
            ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1 + (k + 1))) * invPoch1 m (k + 2)) -
          (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) *
            (pochQ k * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1))) * invPoch1 m (k + 2) := by
          conv_lhs => rw [hmul]
          rw [hpow, pochQ]
    _ = (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * pochQ k *
          (((1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1 + (k + 1))) -
            (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) *
              (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1))) * invPoch1 m (k + 2)) := by
          ring
    _ = (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * pochQ k *
          ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * invPoch1 m (k + 2)) := by
          rw [hcancel]
    _ = (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) * pochQ k * invPoch1 (m + 1) (k + 1) := by
          rw [invPoch1_shift]

private noncomputable def rSum (m K : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ range K, (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * (k + 1)) * pochQ k * invPoch1 m (k + 1)

private lemma rSum_func_eq (m K : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * rSum m (K + 1) +
      (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * rSum (m + 1) K =
      (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub 1 (m + 1) -
        (PowerSeries.X : PowerSeries ℤ) ^ (2 * (m + 1)) * err1 m K := by
  set u := (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)
  have hr1 : (1 - u) * rSum m (K + 1) =
      u + ∑ k ∈ range K, u ^ (k + 2) * pochQ (k + 1) * invPoch1 (m + 1) (k + 1) := by
    unfold rSum
    rw [sum_range_succ', mul_add, Finset.mul_sum]
    have h0 : (1 - u) * ((PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * (0 + 1)) * pochQ 0 * invPoch1 m 1) = u := by
      simp only [zero_add, mul_one, pochQ, invPoch1, one_mul, add_zero]
      rw [mul_left_comm (1 - u) u (invOneSub 1 (m + 1))]
      have h := one_sub_mul_invOneSub 1 (m + 1) (by omega)
      simp only [map_one, one_mul] at h
      rw [h, mul_one]
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * (k + 1 + 1)) = u ^ (k + 2) := by
      rw [← pow_mul]
    rw [hp]
    calc
      (1 - u) * (u ^ (k + 2) * pochQ (k + 1) * invPoch1 m (k + 2))
          = u ^ (k + 2) * pochQ (k + 1) * ((1 - u) * invPoch1 m (k + 2)) := by ring
      _ = u ^ (k + 2) * pochQ (k + 1) * invPoch1 (m + 1) (k + 1) := by
          rw [invPoch1_shift]
  have hr2 : u * rSum (m + 1) K =
      ∑ k ∈ range K, u ^ (k + 2) * (PowerSeries.X : PowerSeries ℤ) ^ (k + 1) * pochQ k *
        invPoch1 (m + 1) (k + 1) := by
    unfold rSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : u * (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1 + 1) * (k + 1)) =
        u ^ (k + 2) * (PowerSeries.X : PowerSeries ℤ) ^ (k + 1) := by
      simp only [u, ← pow_mul, ← pow_add]
      congr 1; ring
    calc
      u * ((PowerSeries.X : PowerSeries ℤ) ^ ((m + 1 + 1) * (k + 1)) * pochQ k * invPoch1 (m + 1) (k + 1))
          = (u * (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1 + 1) * (k + 1))) * pochQ k * invPoch1 (m + 1) (k + 1) := by
            ring
      _ = u ^ (k + 2) * (PowerSeries.X : PowerSeries ℤ) ^ (k + 1) * pochQ k * invPoch1 (m + 1) (k + 1) := by
            rw [hp]
  have hcombine :
      (∑ k ∈ range K, u ^ (k + 2) * pochQ (k + 1) * invPoch1 (m + 1) (k + 1)) +
      (∑ k ∈ range K, u ^ (k + 2) * (PowerSeries.X : PowerSeries ℤ) ^ (k + 1) * pochQ k * invPoch1 (m + 1) (k + 1)) =
      u ^ 2 * ∑ k ∈ range K, (err1 m k - err1 m (k + 1)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [err1_telescope]
    have hp1 : u ^ (k + 2) = u ^ 2 * (PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * k) := by
      simp only [u, ← pow_mul, ← pow_add]
      congr 1; ring
    rw [hp1, pochQ]
    ring
  have htele : ∀ N, ∑ k ∈ range N, (err1 m k - err1 m (k + 1)) = err1 m 0 - err1 m N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]; ring
  have herr0 : err1 m 0 = invOneSub 1 (m + 1) := by
    simp [err1, pochQ, invPoch1]
  have hu2 : u + u ^ 2 * invOneSub 1 (m + 1) = u * invOneSub 1 (m + 1) := by
    have h := one_sub_mul_invOneSub 1 (m + 1) (by omega)
    simp only [map_one, one_mul] at h
    calc
      u + u ^ 2 * invOneSub 1 (m + 1) = u * ((1 - u) * invOneSub 1 (m + 1)) + u ^ 2 * invOneSub 1 (m + 1) := by
        rw [h, mul_one]
      _ = u * invOneSub 1 (m + 1) := by ring
  have hu2pow : u ^ 2 = (PowerSeries.X : PowerSeries ℤ) ^ (2 * (m + 1)) := by
    simp only [u, ← pow_mul]
    congr 1; ring
  rw [hr1, hr2, add_assoc, hcombine, htele K, herr0, mul_sub, ← add_sub_assoc, hu2, hu2pow]

private lemma coeff_rSum_stable (m K n : ℕ) (hK : n ≤ K) :
    PowerSeries.coeff n (rSum m K) = PowerSeries.coeff n (rSum m n) := by
  induction K with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ K ih =>
    by_cases hEq : n = K + 1
    · subst hEq; rfl
    · have hle : n ≤ K := by omega
      unfold rSum
      rw [sum_range_succ, map_add]
      have hz : PowerSeries.coeff n
          ((PowerSeries.X : PowerSeries ℤ) ^ ((m + 1) * (K + 1)) * pochQ K * invPoch1 m (K + 1)) = 0 := by
        rw [mul_assoc]
        apply coeff_mul_eq_zero_of_vanish (d := (m + 1) * (K + 1))
        · intro t ht
          rw [PowerSeries.coeff_X_pow]
          simp [show t ≠ (m + 1) * (K + 1) by omega]
        · nlinarith
      rw [hz, add_zero]
      exact ih hle

private noncomputable def rPS (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (rSum m n)

private lemma coeff_rPS_eq_rSum (m K n : ℕ) (hK : n ≤ K) :
    PowerSeries.coeff n (rPS m) = PowerSeries.coeff n (rSum m K) := by
  simp only [rPS, PowerSeries.coeff_mk]
  exact (coeff_rSum_stable m K n hK).symm

private lemma rPS_vanish (m n : ℕ) (hn : n ≤ m) :
    PowerSeries.coeff n (rPS m) = 0 := by
  rw [coeff_rPS_eq_rSum m n n (le_refl n)]
  unfold rSum
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [mul_assoc]
  apply coeff_mul_eq_zero_of_vanish (d := (m + 1) * (k + 1))
  · intro t ht
    rw [PowerSeries.coeff_X_pow]
    simp [show t ≠ (m + 1) * (k + 1) by omega]
  · nlinarith

private lemma rPS_func_eq (m : ℕ) :
    (1 - PowerSeries.C (1 : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * rPS m +
      PowerSeries.C (1 : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * rPS (m + 1) =
      PowerSeries.C (1 : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub 1 (m + 1) := by
  simp only [map_one, one_mul]
  ext n
  have hfe := congr_arg (PowerSeries.coeff n) (rSum_func_eq m n)
  have hl1 : PowerSeries.coeff n ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * rPS m) =
      PowerSeries.coeff n ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * rSum m (n + 1)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [coeff_rPS_eq_rSum m (n + 1) ab.2 (by omega)]
  have hl2 : PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * rPS (m + 1)) =
      PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * rSum (m + 1) n) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [coeff_rPS_eq_rSum (m + 1) n ab.2 (by omega)]
  have hrem : PowerSeries.coeff n
      ((PowerSeries.X : PowerSeries ℤ) ^ (2 * (m + 1)) * err1 m n) = 0 := by
    unfold err1
    rw [← mul_assoc, ← mul_assoc, ← pow_add, mul_assoc]
    apply coeff_mul_eq_zero_of_vanish (d := 2 * (m + 1) + (m + 1) * n)
    · intro t ht
      rw [PowerSeries.coeff_X_pow]
      simp [show t ≠ 2 * (m + 1) + (m + 1) * n by omega]
    · nlinarith
  rw [map_add, hl1, hl2, ← map_add, hfe, map_sub, hrem, sub_zero]

private lemma pochQ_mul_invPoch1_zero (k : ℕ) :
    pochQ k * invPoch1 0 (k + 1) = invOneSub 1 (k + 1) := by
  induction k with
  | zero => simp [pochQ, invPoch1]
  | succ k ih =>
    rw [pochQ, invPoch1]
    have hcancel : (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * invOneSub 1 (k + 1) = 1 := by
      have h := one_sub_mul_invOneSub 1 (k + 1) (by omega)
      simpa using h
    calc
      pochQ k * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) *
          (invPoch1 0 (k + 1) * invOneSub 1 (0 + 1 + (k + 1)))
          = (pochQ k * invPoch1 0 (k + 1)) *
              (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * invOneSub 1 (k + 2) := by
            have : 0 + 1 + (k + 1) = k + 2 := by omega
            rw [this]; ring
      _ = invOneSub 1 (k + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * invOneSub 1 (k + 2) := by
            rw [ih]
      _ = ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * invOneSub 1 (k + 1)) * invOneSub 1 (k + 2) := by
            ring
      _ = invOneSub 1 (k + 2) := by rw [hcancel, one_mul]

private lemma coeff_gPS_one_zero (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff n (gPS 1 0) = (n.divisors.card : ℤ) := by
  have heq := func_eq_unique 1 (gPS 1) rPS (gPS_func_eq 1) rPS_func_eq (gPS_vanish 1) rPS_vanish n 0
  rw [heq, coeff_rPS_eq_rSum 0 n n (le_refl n)]
  unfold rSum
  rw [map_sum]
  have hterm (k : ℕ) (hk : k ∈ range n) :
      PowerSeries.coeff n
        ((PowerSeries.X : PowerSeries ℤ) ^ ((0 + 1) * (k + 1)) * pochQ k * invPoch1 0 (k + 1)) =
      if (k + 1) ∣ n then 1 else 0 := by
    have hklt : k < n := mem_range.mp hk
    rw [zero_add, one_mul, mul_assoc, pochQ_mul_invPoch1_zero, PowerSeries.coeff_X_pow_mul']
    have hle : k + 1 ≤ n := by omega
    simp only [hle, ↓reduceIte, coeff_invOneSub, one_pow]
    by_cases h : (k + 1) ∣ n
    · have h' : (k + 1) ∣ n - (k + 1) := by
        obtain ⟨q, hq⟩ := h
        exact ⟨q - 1, by rw [Nat.mul_sub_left_distrib, mul_one]; omega⟩
      simp [h, h']
    · have h' : ¬ (k + 1) ∣ n - (k + 1) := by
        intro ⟨q, hq⟩
        apply h
        exact ⟨q + 1, by rw [Nat.mul_add, mul_one]; omega⟩
      simp [h, h']
  rw [Finset.sum_congr rfl hterm]
  have hcard : (∑ k ∈ range n, (if (k + 1) ∣ n then (1 : ℤ) else 0)) =
      ((Finset.Icc 1 n).filter (fun d => d ∣ n)).card := by
    rw [Finset.sum_boole]
    norm_cast
    refine Finset.card_bij (fun k _ => k + 1) ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_range, mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, hk.2⟩
    · intro a _ b _ h; omega
    · intro d hd
      simp only [mem_filter, mem_Icc] at hd
      refine ⟨d - 1, ?_, by omega⟩
      simp only [mem_filter, mem_range]
      exact ⟨by omega, by simpa [show d - 1 + 1 = d by omega] using hd.2⟩
  have hdiv : (Finset.Icc 1 n).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hd⟩; exact ⟨hd, hn.ne'⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩, hd⟩
  rw [hcard, hdiv]

/-! ### Part 5: Iterated Lovejoy series for `gPS (-1) 0` -/

private lemma gPS_neg_one_step (m : ℕ) :
    gPS (-1) m =
      - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub (-1) (m + 1) * invOneSub (-1) (m + 1) +
        (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub (-1) (m + 1) * gPS (-1) (m + 1) := by
  have hfe := gPS_func_eq (-1) m
  have hinv := one_sub_mul_invOneSub (-1) (m + 1) (by omega)
  have h1 : (1 - PowerSeries.C (-1 : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) * gPS (-1) m =
      PowerSeries.C (-1 : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * invOneSub (-1) (m + 1) -
        PowerSeries.C (-1 : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) * gPS (-1) (m + 1) := by
    linear_combination hfe
  have h2 := congr_arg (fun p => invOneSub (-1) (m + 1) * p) h1
  rw [← mul_assoc, mul_comm (invOneSub (-1) (m + 1)), hinv, one_mul] at h2
  rw [h2]
  simp only [map_neg, map_one]
  ring

private lemma gPS_neg_one_iter (K : ℕ) :
    gPS (-1) 0 =
      - (∑ j ∈ Finset.Icc 1 K,
          (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
          (∏ i ∈ Finset.Icc 1 j, invOneSub (-1) i) * invOneSub (-1) j) +
      (PowerSeries.X : PowerSeries ℤ) ^ (K * (K + 1) / 2) *
        (∏ i ∈ Finset.Icc 1 K, invOneSub (-1) i) * gPS (-1) K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih, gPS_neg_one_step K]
    have htri : K * (K + 1) / 2 + (K + 1) = (K + 1) * (K + 1 + 1) / 2 := by
      obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self K).two_dvd
      have ht2 : (K + 1) * (K + 1 + 1) = 2 * (t + (K + 1)) := by linarith
      rw [ht, ht2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : K + 1 ∉ Finset.Icc 1 K := by simp
    have hsum : ∑ j ∈ Finset.Icc 1 (K + 1),
          (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
          (∏ i ∈ Finset.Icc 1 j, invOneSub (-1) i) * invOneSub (-1) j =
        (∑ j ∈ Finset.Icc 1 K,
          (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
          (∏ i ∈ Finset.Icc 1 j, invOneSub (-1) i) * invOneSub (-1) j) +
        (PowerSeries.X : PowerSeries ℤ) ^ ((K + 1) * (K + 1 + 1) / 2) *
          (∏ i ∈ Finset.Icc 1 (K + 1), invOneSub (-1) i) * invOneSub (-1) (K + 1) := by
      conv_lhs => rw [hIcc, Finset.sum_insert hnotmem, add_comm]
    have hprod : ∏ i ∈ Finset.Icc 1 (K + 1), invOneSub (-1) i =
        (∏ i ∈ Finset.Icc 1 K, invOneSub (-1) i) * invOneSub (-1) (K + 1) := by
      conv_lhs => rw [hIcc, Finset.prod_insert hnotmem, mul_comm]
    have hpow : (PowerSeries.X : PowerSeries ℤ) ^ (K * (K + 1) / 2) *
        (PowerSeries.X : PowerSeries ℤ) ^ (K + 1) =
        (PowerSeries.X : PowerSeries ℤ) ^ ((K + 1) * (K + 1 + 1) / 2) := by
      rw [← pow_add, htri]
    rw [hsum, hprod]
    calc
      - (∑ j ∈ Finset.Icc 1 K,
            (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
            (∏ i ∈ Finset.Icc 1 j, invOneSub (-1) i) * invOneSub (-1) j) +
          (PowerSeries.X : PowerSeries ℤ) ^ (K * (K + 1) / 2) *
            (∏ i ∈ Finset.Icc 1 K, invOneSub (-1) i) *
            (- (PowerSeries.X : PowerSeries ℤ) ^ (K + 1) * invOneSub (-1) (K + 1) * invOneSub (-1) (K + 1) +
              (PowerSeries.X : PowerSeries ℤ) ^ (K + 1) * invOneSub (-1) (K + 1) * gPS (-1) (K + 1))
          = - (∑ j ∈ Finset.Icc 1 K,
              (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
              (∏ i ∈ Finset.Icc 1 j, invOneSub (-1) i) * invOneSub (-1) j) -
            ((PowerSeries.X : PowerSeries ℤ) ^ (K * (K + 1) / 2) * (PowerSeries.X : PowerSeries ℤ) ^ (K + 1)) *
              ((∏ i ∈ Finset.Icc 1 K, invOneSub (-1) i) * invOneSub (-1) (K + 1)) * invOneSub (-1) (K + 1) +
            ((PowerSeries.X : PowerSeries ℤ) ^ (K * (K + 1) / 2) * (PowerSeries.X : PowerSeries ℤ) ^ (K + 1)) *
              ((∏ i ∈ Finset.Icc 1 K, invOneSub (-1) i) * invOneSub (-1) (K + 1)) * gPS (-1) (K + 1) := by
            ring
      _ = _ := by rw [hpow]; ring

private lemma coeff_gPS_neg_one_zero (n : ℕ) (_hn : 0 < n) :
    PowerSeries.coeff n (gPS (-1) 0) =
      - PowerSeries.coeff n (∑ j ∈ Finset.Icc 1 n,
          (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
          (∏ i ∈ Finset.Icc 1 j, invOneSub (-1) i) * invOneSub (-1) j) := by
  have hiter := congr_arg (PowerSeries.coeff n) (gPS_neg_one_iter n)
  rw [map_add, map_neg] at hiter
  have hrem : PowerSeries.coeff n
      ((PowerSeries.X : PowerSeries ℤ) ^ (n * (n + 1) / 2) *
        (∏ i ∈ Finset.Icc 1 n, invOneSub (-1) i) * gPS (-1) n) = 0 := by
    apply coeff_mul_eq_zero_of_vanish_right (d := n + 1)
    · intro t ht
      exact gPS_vanish (-1) n t (by omega)
    · omega
  rw [hrem, add_zero] at hiter
  exact hiter

/-! ### Part 6: Relating `oddColumnSum` to `gPS 1 0` and `gPS (-1) 0` -/

private lemma coeff_gPS_zero (v : ℤ) (n : ℕ) (_hn : 0 < n) :
    PowerSeries.coeff n (gPS v 0) = ∑ k ∈ Finset.Icc 1 n, v ^ k * triangle n k := by
  rw [coeff_gPS_eq_gSum v 0 n n (le_refl n)]
  unfold gSum
  rw [map_sum]
  have hterm (k : ℕ) :
      PowerSeries.coeff n ((PowerSeries.C v * (PowerSeries.X : PowerSeries ℤ) ^ 0) ^ (k + 1) * colPS (k + 1)) =
        v ^ (k + 1) * triangle n (k + 1) := by
    rw [pow_zero, mul_one, ← map_pow, PowerSeries.coeff_C_mul]
    simp [colPS]
  simp_rw [hterm]
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
  · intro a _ b _ h; omega
  · intro k hk
    simp only [mem_Icc] at hk
    exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
  · intro k _; rfl

private lemma two_mul_oddColumnSum (n : ℕ) (hn : 0 < n) :
    2 * oddColumnSum n = (n.divisors.card : ℤ) - PowerSeries.coeff n (gPS (-1) 0) := by
  have h1 : (n.divisors.card : ℤ) = ∑ k ∈ Finset.Icc 1 n, triangle n k := by
    rw [← coeff_gPS_one_zero n hn, coeff_gPS_zero 1 n hn]
    simp
  have h2 := coeff_gPS_zero (-1) n hn
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hodd : oddColumnSum n = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % 2 = 1), triangle n k := by
    unfold oddColumnSum
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [hodd, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hp : k % 2 = 1
  · have hpow : (-1 : ℤ) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hp)
    simp [hp, hpow]; ring
  · have hpow : (-1 : ℤ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
    simp [hp, hpow]

/-! ### Part 7: Cancellation of `θ₄` and parity characterization of `targetCount` -/

private lemma cancel_of_coeff_zero_eq_one {A P : PowerSeries ℤ}
    (hA : PowerSeries.coeff 0 A = 1) (hAP : A * P = 0) : P = 0 := by
  ext n
  simp only [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := congr_arg (PowerSeries.coeff n) hAP
    rw [PowerSeries.coeff_mul, map_zero] at hc
    rw [Finset.sum_eq_single (0, n)] at hc
    · rw [hA, one_mul] at hc
      exact hc
    · intro x hx hne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hx2 : x.2 < n := by
        rcases x with ⟨a, b⟩
        dsimp at hsum hne ⊢
        have ha0 : a ≠ 0 := by
          intro ha
          apply hne
          exact Prod.ext ha (by omega)
        omega
      rw [ih x.2 hx2, mul_zero]
    · intro hmem
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)) hmem

private lemma sum_le_single_of_nonpos {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → ℤ} (hf : ∀ x ∈ s, f x ≤ 0) {a : α} (ha : a ∈ s) :
    ∑ x ∈ s, f x ≤ f a := by
  have h := Finset.single_le_sum (f := fun x => -f x) (fun x hx => by linarith [hf x hx]) ha
  rw [Finset.sum_neg_distrib] at h
  linarith

private def targetCount (n : ℕ) : ℤ :=
  ∑ y ∈ Finset.Icc 1 n, ∑ z ∈ Finset.Icc 1 n,
    if y % 2 = z % 2 ∧ y * z ≤ n ∧ (y + z) ∣ (n - y * z) then (-1 : ℤ) ^ (y - 1) else 0

private lemma targetCount_eq_zero_iff (n : ℕ) (hn : 0 < n) :
    targetCount n = 0 ↔ n % 4 = 2 ∧ ¬ represented n := by
  by_cases hnodd : n % 2 = 1
  · have hge : 1 ≤ targetCount n := by
      unfold targetCount
      have hnonneg : ∀ y ∈ Finset.Icc 1 n,
          0 ≤ ∑ z ∈ Finset.Icc 1 n,
            if y % 2 = z % 2 ∧ y * z ≤ n ∧ (y + z) ∣ (n - y * z) then (-1 : ℤ) ^ (y - 1) else 0 := by
        intro y _
        refine Finset.sum_nonneg fun z _ => ?_
        split_ifs with h
        · rcases h with ⟨hpar, hle, q, hq⟩
          have hyodd : y % 2 = 1 := by
            by_contra hy
            have hy0 : y % 2 = 0 := by omega
            have hz0 : z % 2 = 0 := by omega
            have h2yz : 2 ∣ y * z := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hy0) z
            have h2s : 2 ∣ y + z := by omega
            have h2n : 2 ∣ n := by
              have : n = y * z + (y + z) * q := by omega
              rw [this]
              exact dvd_add h2yz (dvd_mul_of_dvd_left h2s q)
            omega
          have hpow : (-1 : ℤ) ^ (y - 1) = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
          rw [hpow]; omega
        · omega
      have h1mem : 1 ∈ Finset.Icc 1 n := mem_Icc.mpr ⟨le_refl 1, hn⟩
      have h1term : (1 : ℤ) ≤ ∑ z ∈ Finset.Icc 1 n,
          if 1 % 2 = z % 2 ∧ 1 * z ≤ n ∧ (1 + z) ∣ (n - 1 * z) then (-1 : ℤ) ^ (1 - 1) else 0 := by
        have hzn : n ∈ Finset.Icc 1 n := mem_Icc.mpr ⟨hn, le_refl n⟩
        have hsingle : (1 : ℤ) =
            (if 1 % 2 = n % 2 ∧ 1 * n ≤ n ∧ (1 + n) ∣ (n - 1 * n) then (-1 : ℤ) ^ (1 - 1) else 0) := by
          simp [hnodd]
        calc
          (1 : ℤ) = if 1 % 2 = n % 2 ∧ 1 * n ≤ n ∧ (1 + n) ∣ (n - 1 * n) then (-1 : ℤ) ^ (1 - 1) else 0 := hsingle
          _ ≤ ∑ z ∈ Finset.Icc 1 n,
                if 1 % 2 = z % 2 ∧ 1 * z ≤ n ∧ (1 + z) ∣ (n - 1 * z) then (-1 : ℤ) ^ (1 - 1) else 0 := by
            refine Finset.single_le_sum (f := fun z =>
                if 1 % 2 = z % 2 ∧ 1 * z ≤ n ∧ (1 + z) ∣ (n - 1 * z) then (-1 : ℤ) ^ (1 - 1) else 0) ?_ hzn
            intro z _
            split_ifs <;> simp
      exact h1term.trans (Finset.single_le_sum hnonneg h1mem)
    constructor
    · intro hz; omega
    · intro h; omega
  · have hneven : n % 2 = 0 := by omega
    have hnonpos_inner : ∀ y ∈ Finset.Icc 1 n, ∀ z ∈ Finset.Icc 1 n,
        (if y % 2 = z % 2 ∧ y * z ≤ n ∧ (y + z) ∣ (n - y * z) then (-1 : ℤ) ^ (y - 1) else 0) ≤ 0 := by
      intro y hy z _
      have hy1 : 1 ≤ y := (mem_Icc.mp hy).1
      split_ifs with h
      · rcases h with ⟨hpar, hle, q, hq⟩
        have hyeven : y % 2 = 0 := by
          by_contra hyo
          have hy1' : y % 2 = 1 := by omega
          have hz1' : z % 2 = 1 := by omega
          have hyz : (y * z) % 2 = 1 := by rw [Nat.mul_mod, hy1', hz1']
          have hsum2 : (y + z) % 2 = 0 := by omega
          have hnq : n = y * z + (y + z) * q := by omega
          have : n % 2 = 1 := by
            rw [hnq, Nat.add_mod, hyz, Nat.mul_mod, hsum2]; simp
          omega
        have hpow : (-1 : ℤ) ^ (y - 1) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        rw [hpow]; omega
      · omega
    have hnonpos_outer : ∀ y ∈ Finset.Icc 1 n,
        (∑ z ∈ Finset.Icc 1 n,
          if y % 2 = z % 2 ∧ y * z ≤ n ∧ (y + z) ∣ (n - y * z) then (-1 : ℤ) ^ (y - 1) else 0) ≤ 0 := by
      intro y hy
      exact Finset.sum_nonpos fun z hz => hnonpos_inner y hy z hz
    by_cases h4 : n % 4 = 0
    · have hle : targetCount n ≤ -1 := by
        unfold targetCount
        have h2mem : 2 ∈ Finset.Icc 1 n := mem_Icc.mpr ⟨by omega, by omega⟩
        have hhalfmem : n / 2 ∈ Finset.Icc 1 n := mem_Icc.mpr ⟨by omega, by omega⟩
        have h2le : (∑ z ∈ Finset.Icc 1 n,
            if 2 % 2 = z % 2 ∧ 2 * z ≤ n ∧ (2 + z) ∣ (n - 2 * z) then (-1 : ℤ) ^ (2 - 1) else 0) ≤ -1 := by
          have hsingle : (-1 : ℤ) =
              (if 2 % 2 = (n / 2) % 2 ∧ 2 * (n / 2) ≤ n ∧ (2 + n / 2) ∣ (n - 2 * (n / 2))
               then (-1 : ℤ) ^ (2 - 1) else 0) := by
            have hcond : 2 % 2 = (n / 2) % 2 ∧ 2 * (n / 2) ≤ n ∧ (2 + n / 2) ∣ (n - 2 * (n / 2)) := by
              refine ⟨by omega, by omega, ?_⟩
              have : n - 2 * (n / 2) = 0 := by omega
              rw [this]; exact dvd_zero _
            simp [hcond]
          calc
            (∑ z ∈ Finset.Icc 1 n,
                if 2 % 2 = z % 2 ∧ 2 * z ≤ n ∧ (2 + z) ∣ (n - 2 * z) then (-1 : ℤ) ^ (2 - 1) else 0)
                ≤ (if 2 % 2 = (n / 2) % 2 ∧ 2 * (n / 2) ≤ n ∧ (2 + n / 2) ∣ (n - 2 * (n / 2))
                   then (-1 : ℤ) ^ (2 - 1) else 0) :=
              sum_le_single_of_nonpos (fun z hz => hnonpos_inner 2 h2mem z hz) hhalfmem
            _ = -1 := hsingle.symm
        exact (sum_le_single_of_nonpos hnonpos_outer h2mem).trans h2le
      constructor
      · intro hz; omega
      · intro h; omega
    · have hmod4 : n % 4 = 2 := by omega
      have hzero_iff_all : targetCount n = 0 ↔
          ∀ y ∈ Finset.Icc 1 n, ∀ z ∈ Finset.Icc 1 n,
            ¬ (y % 2 = z % 2 ∧ y * z ≤ n ∧ (y + z) ∣ (n - y * z)) := by
        unfold targetCount
        rw [Finset.sum_eq_zero_iff_of_nonpos hnonpos_outer]
        constructor
        · intro hall y hy z hz hcond
          have hy0 := hall y hy
          rw [Finset.sum_eq_zero_iff_of_nonpos (fun z' hz' => hnonpos_inner y hy z' hz')] at hy0
          have hz0 := hy0 z hz
          simp only [hcond] at hz0
          rcases neg_one_pow_eq_or ℤ (y - 1) with hpow | hpow <;> rw [hpow] at hz0 <;> norm_num at hz0
        · intro hall y hy
          refine Finset.sum_eq_zero fun z hz => ?_
          simp [hall y hy z hz]
      rw [hzero_iff_all]
      simp only [hmod4, true_and]
      constructor
      · intro hall ⟨x, y, z, hx, hy, hz, hxyz⟩
        have hpar : (x % 2 = 0 ∧ y % 2 = 0) ∨ (y % 2 = 0 ∧ z % 2 = 0) ∨ (z % 2 = 0 ∧ x % 2 = 0) := by
          have hmod2 : (x * y + y * z + z * x) % 2 = 0 := by omega
          by_cases hx2 : x % 2 = 0 <;> by_cases hy2 : y % 2 = 0 <;> by_cases hz2 : z % 2 = 0
          · exact Or.inl ⟨hx2, hy2⟩
          · exact Or.inl ⟨hx2, hy2⟩
          · exact Or.inr (Or.inr ⟨hz2, hx2⟩)
          · have hy1 : y % 2 = 1 := by omega
            have hz1 : z % 2 = 1 := by omega
            have h1 : (y * z) % 2 = 1 := by rw [Nat.mul_mod, hy1, hz1]
            have h2 : (x * y) % 2 = 0 := by rw [Nat.mul_mod, hx2]; simp
            have h3 : (z * x) % 2 = 0 := by rw [Nat.mul_mod, hx2]; simp
            omega
          · exact Or.inr (Or.inl ⟨hy2, hz2⟩)
          · have hx1 : x % 2 = 1 := by omega
            have hz1 : z % 2 = 1 := by omega
            have h1 : (z * x) % 2 = 1 := by rw [Nat.mul_mod, hz1, hx1]
            have h2 : (x * y) % 2 = 0 := by rw [Nat.mul_mod, hy2]; simp
            have h3 : (y * z) % 2 = 0 := by rw [Nat.mul_mod, hy2]; simp
            omega
          · have hx1 : x % 2 = 1 := by omega
            have hy1 : y % 2 = 1 := by omega
            have h1 : (x * y) % 2 = 1 := by rw [Nat.mul_mod, hx1, hy1]
            have h2 : (y * z) % 2 = 0 := by rw [Nat.mul_mod, hz2]; simp
            have h3 : (z * x) % 2 = 0 := by rw [Nat.mul_mod, hz2]; simp
            omega
          · have hx1 : x % 2 = 1 := by omega
            have hy1 : y % 2 = 1 := by omega
            have hz1 : z % 2 = 1 := by omega
            have h1 : (x * y) % 2 = 1 := by rw [Nat.mul_mod, hx1, hy1]
            have h2 : (y * z) % 2 = 1 := by rw [Nat.mul_mod, hy1, hz1]
            have h3 : (z * x) % 2 = 1 := by rw [Nat.mul_mod, hz1, hx1]
            omega
        rcases hpar with ⟨hx2, hy2⟩ | ⟨hy2, hz2⟩ | ⟨hz2, hx2⟩
        · refine hall x (mem_Icc.mpr ⟨hx, by nlinarith⟩) y (mem_Icc.mpr ⟨hy, by nlinarith⟩)
            ⟨by omega, by nlinarith, ⟨z, ?_⟩⟩
          have hsub : n - x * y = y * z + z * x := by omega
          rw [hsub]; ring
        · refine hall y (mem_Icc.mpr ⟨hy, by nlinarith⟩) z (mem_Icc.mpr ⟨hz, by nlinarith⟩)
            ⟨by omega, by nlinarith, ⟨x, ?_⟩⟩
          have hsub : n - y * z = x * y + z * x := by omega
          rw [hsub]; ring
        · refine hall z (mem_Icc.mpr ⟨hz, by nlinarith⟩) x (mem_Icc.mpr ⟨hx, by nlinarith⟩)
            ⟨by omega, by nlinarith, ⟨y, ?_⟩⟩
          have hsub : n - z * x = x * y + y * z := by omega
          rw [hsub]; ring
      · intro hnot y hy z hz ⟨hpar, hle, q, hq⟩
        have hy1 : 1 ≤ y := (mem_Icc.mp hy).1
        have hz1 : 1 ≤ z := (mem_Icc.mp hz).1
        have hyeven : y % 2 = 0 := by
          by_contra hyo
          have hy1' : y % 2 = 1 := by omega
          have hz1' : z % 2 = 1 := by omega
          have hyz : (y * z) % 2 = 1 := by rw [Nat.mul_mod, hy1', hz1']
          have hsum2 : (y + z) % 2 = 0 := by omega
          have hnq : n = y * z + (y + z) * q := by omega
          have : n % 2 = 1 := by rw [hnq, Nat.add_mod, hyz, Nat.mul_mod, hsum2]; simp
          omega
        have hzeven : z % 2 = 0 := by omega
        have h4yz : 4 ∣ y * z := by
          obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hyeven
          obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero hzeven
          exact ⟨a * b, by rw [ha, hb]; ring⟩
        have hqpos : 0 < q := by
          by_contra hq0
          have hqeq : q = 0 := by omega
          have hneq : n = y * z := by rw [hqeq, mul_zero] at hq; omega
          obtain ⟨c, hc⟩ := h4yz
          omega
        refine hnot ⟨q, y, z, hqpos, hy1, hz1, ?_⟩
        have hnq : n = y * z + (y + z) * q := by omega
        rw [hnq]; ring

/-! ### Hypotheses and main reduction theorem -/

/-- Lovejoy's overpartition-rank / Appell-Lerch identity in `PowerSeries ℤ`:
`θ₄(q) · (1 + 2 ∑_{j ≥ 1} q^{j(j+1)/2} / ((-q; q)_j (1 + q^j))) = 1 + 8 ∑_{n ≥ 1} (-1)^n q^{n^2+n} / (1 + q^n)^2`. -/
def H1 : Prop :=
  (PowerSeries.mk fun n : ℕ =>
    if n = 0 then (1 : ℤ) else if (Nat.sqrt n) ^ 2 = n then 2 * (-1 : ℤ) ^ Nat.sqrt n else 0) *
  (PowerSeries.mk fun n : ℕ =>
    if n = 0 then (1 : ℤ)
    else 2 * PowerSeries.coeff n (∑ j ∈ Finset.Icc 1 n,
      (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
      (∏ i ∈ Finset.Icc 1 j, PowerSeries.mk fun m : ℕ => if i ∣ m then (-1 : ℤ) ^ (m / i) else 0) *
      (PowerSeries.mk fun m : ℕ => if j ∣ m then (-1 : ℤ) ^ (m / j) else 0))) =
  PowerSeries.mk fun n : ℕ =>
    if n = 0 then (1 : ℤ)
    else -8 * ∑ d ∈ n.divisors.filter (fun d => d * d < n),
      (-1 : ℤ) ^ (n / d) * ((n / d : ℤ) - (d : ℤ))

/-- Bringmann-Lovejoy / Andrews-Kronecker indefinite-theta identity in `PowerSeries ℤ`:
`θ₄(q) · (1 + ∑_{n ≥ 1} (4 O_target(n) - 2 d(n)) q^n) = 1 + 8 ∑_{n ≥ 1} (-1)^n q^{n^2+n} / (1 + q^n)^2`. -/
def H2 : Prop :=
  (PowerSeries.mk fun n : ℕ =>
    if n = 0 then (1 : ℤ) else if (Nat.sqrt n) ^ 2 = n then 2 * (-1 : ℤ) ^ Nat.sqrt n else 0) *
  (PowerSeries.mk fun n : ℕ =>
    if n = 0 then (1 : ℤ)
    else 4 * (∑ y ∈ Finset.Icc 1 n, ∑ z ∈ Finset.Icc 1 n,
      if y % 2 = z % 2 ∧ y * z ≤ n ∧ (y + z) ∣ (n - y * z) then (-1 : ℤ) ^ (y - 1) else 0) -
      2 * (n.divisors.card : ℤ)) =
  PowerSeries.mk fun n : ℕ =>
    if n = 0 then (1 : ℤ)
    else -8 * ∑ d ∈ n.divisors.filter (fun d => d * d < n),
      (-1 : ℤ) ^ (n / d) * ((n / d : ℤ) - (d : ℤ))

theorem main : H1 → H2 → OMA.R_mo_501319_R1.H1 := by
  intro h1 h2 n hn
  have hdiff :
      (PowerSeries.mk fun m : ℕ =>
        if m = 0 then (1 : ℤ) else if (Nat.sqrt m) ^ 2 = m then 2 * (-1 : ℤ) ^ Nat.sqrt m else 0) *
      ((PowerSeries.mk fun m : ℕ =>
        if m = 0 then (1 : ℤ)
        else 2 * PowerSeries.coeff m (∑ j ∈ Finset.Icc 1 m,
          (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
          (∏ i ∈ Finset.Icc 1 j, PowerSeries.mk fun r : ℕ => if i ∣ r then (-1 : ℤ) ^ (r / i) else 0) *
          (PowerSeries.mk fun r : ℕ => if j ∣ r then (-1 : ℤ) ^ (r / j) else 0))) -
       (PowerSeries.mk fun m : ℕ =>
        if m = 0 then (1 : ℤ)
        else 4 * (∑ y ∈ Finset.Icc 1 m, ∑ z ∈ Finset.Icc 1 m,
          if y % 2 = z % 2 ∧ y * z ≤ m ∧ (y + z) ∣ (m - y * z) then (-1 : ℤ) ^ (y - 1) else 0) -
          2 * (m.divisors.card : ℤ))) = 0 := by
    rw [mul_sub, h1, h2, sub_self]
  have hcancel := cancel_of_coeff_zero_eq_one (by simp) hdiff
  have hcoeff := congr_arg (PowerSeries.coeff n) hcancel
  simp only [map_sub, map_zero, PowerSeries.coeff_mk, show n ≠ 0 by omega, ↓reduceIte] at hcoeff
  have hneg := coeff_gPS_neg_one_zero n hn
  have hodd := two_mul_oddColumnSum n hn
  have hmatch : oddColumnSum n = targetCount n := by
    unfold targetCount
    change 2 * PowerSeries.coeff n (∑ j ∈ Finset.Icc 1 n,
      (PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1) / 2) *
      (∏ i ∈ Finset.Icc 1 j, invOneSub (-1) i) * invOneSub (-1) j) -
      (4 * (∑ y ∈ Finset.Icc 1 n, ∑ z ∈ Finset.Icc 1 n,
        if y % 2 = z % 2 ∧ y * z ≤ n ∧ (y + z) ∣ (n - y * z) then (-1 : ℤ) ^ (y - 1) else 0) -
        2 * (n.divisors.card : ℤ)) = 0 at hcoeff
    linarith
  rw [hmatch]
  exact targetCount_eq_zero_iff n hn

end OMA.R_mo_501319_R1_H1_R1
