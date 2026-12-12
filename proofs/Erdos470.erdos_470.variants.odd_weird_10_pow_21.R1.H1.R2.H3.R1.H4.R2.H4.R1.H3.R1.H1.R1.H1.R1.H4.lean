import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H3.R1.H1.R1.H1.R1.H4:
--   hypothesis H4 of reduction
--   Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H3_R1_H1_R1_H1_R1
-- Credit: @bdolan02
-- Prior work: Erdős Problem #470 / Fang (2022), arXiv:2207.12906;
--   defining subdivision by @AndrewRegnier;
--   interval-coverage, congruence-shifting, and divisor-sum framework adapted from
--   @bdolan02's Erdős 470 formalization work (including the sibling v_3 = 3 and v_3 in {7, 11} proofs).

/-!
We prove the exact registered conjunction `H4`:
  1. Box 1: fixed slots `[(3, 3, false), (11, 1, false), (13, 1, false), (23, 1, false),
     (29, 1, false), (37, 1, false)]` and 3 distinct odd prime tail factors `≥ 39` (`q6 ≥ 41`).
  2. Box 2: fixed slots `[(3, 3, false), (11, 1, false), (13, 1, false), (23, 1, false),
     (29, 1, false)]` and 4 distinct odd prime tail factors `≥ 45` (`q5 ≥ 47`).
In both boxes, any witness `n < 10 ^ 21` has 9 distinct odd prime factors
`(3, e0), (11, e1), (13, e2), (23, e3), (29, e4), (q5, e5), (q6, e6), (q7, e7), (q8, e8)`
with `3 ≤ e0`, `1 ≤ e1..e8`, `37 ≤ q5 < q6 < q7 < q8`, `41 ≤ q6`, `43 ≤ q7`, `47 ≤ q8`,
`n.Weird` (`n.Abundant ∧ ¬ n.Pseudoperfect`), and every proper divisor of `n` deficient.

The proof splits cleanly on the excess `E = sigma 1 n - 2 * n`:

- **Part A (`20 ≤ E`, unified zero-enumeration proof for both boxes):**
  1. Let `M0 = 3 ^ 3 * 11 * 13 * 23 * 29 = 2575287`. Its proper divisors have sum
     `S0 = 2263113` (`5 * S0 ≥ 4 * M0`) and cover `[20, S0 - 20]` (checked via bitmask prefix
     of length 26 plus greedy tail).
  2. Congruence shifting extends `[20, S - 20]` coverage through all five prefix prime powers
     `3 ^ e0, 11 ^ e1, 13 ^ e2, 23 ^ e3, 29 ^ e4` while preserving `2263113 ≤ S` and
     `4 * X ≤ 5 * S`.
  3. Standard prime-power interval lifting (`(p + 2) * 20 ≤ S + 1`) advances through
     `q5 ^ e5, q6 ^ e6, q7 ^ e7` using direct `n < 10 ^ 21` bounds (`q5 ≤ 4439`,
     `q6 ≤ 21893`, `q7 ≤ 505934`).
  4. Proper-divisor completion gives `Covered m.properDivisors 20 (S_m - 20)` for
     `m = n / q8 ^ e8 ≥ 167988546297`. Since `n < 10 ^ 21` forces `4 ∣ sigma 1 m`,
     `Δ = 2 * m - sigma 1 m ≥ 2`. At `q8`, either `2 ≤ e8` or `q8 < Δ + 40` triggers
     direct prime-power lifting, or `e8 = 1` with `Δ + 40 ≤ q8` closes via `m.properDivisors`
     alone (when `q8 > S_m - 40`, forcing `Δ = 2` and `E ≤ 80`) or `m.properDivisors ∪ {q8, m}`.
     In every case `E` is a subset sum of `n.properDivisors`, contradicting `¬ n.Pseudoperfect`.

- **Part B (`E < 20`):**
  1. Subset sums of `{1, 3, 9, 11, 13} ⊆ n.properDivisors` cover `{1, 3, 4, 9..17}`.
  2. From `4 ∣ sigma 1 m` we get `4 ∣ sigma 1 n`, so `E % 4 = 2`, leaving only `E ∈ {2, 6, 18}`.
  3. Since `27 ∣ 2 * n` and every prime `p ∣ n` with `p ≥ 11` has `2 * p ≥ 22 > 18`,
     no partial product of `sigma 1 (p_i ^ e_i)` is divisible by `27` or by any `p_j ≥ 11`.
     At the 8-prime leaf `m`, `E ∈ {2, 6, 18}` uniquely determines `q8 = (sigma 1 m - E) / Δ`
     when `e8 = 1`, and uniquely forces `q8 = sigma 1 m / Δ + 1` when `2 ≤ e8`.
     A kernel-verified wheel-pruned search over the surviving `e0 ∈ {3..19}` confirms zero hits
     in both Box 1 and Box 2.
-/

namespace OMA.OddWeird9H4

open scoped BigOperators
open ArithmeticFunction

/- ### Section 1: Basic arithmetic, powerSum, and sigma helpers -/

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => powerSum p k * p + 1

private lemma powerSum_eq_sum (p k : ℕ) :
    powerSum p k = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  induction k with
  | zero => simp [powerSum]
  | succ k ih =>
    rw [powerSum, ih, Finset.sum_mul]
    simp_rw [← pow_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [pow_zero]

private lemma powerSum_eq_sigma {p : ℕ} (hp : p.Prime) (k : ℕ) :
    powerSum p k = sigma 1 (p ^ k) := by
  rw [powerSum_eq_sum, sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p ^ (k + 1)) = sigma 1 (p ^ k) * p + 1 := by
  rw [← powerSum_eq_sigma hp, ← powerSum_eq_sigma hp, powerSum]

private lemma sigma_one_prime_pow_one {p : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ 1) = p + 1 := by
  rw [← powerSum_eq_sigma hp, powerSum, powerSum, one_mul]

private lemma sigma_prime_pow_ge_self {p : ℕ} (hp : p.Prime) (e : ℕ) :
    p ^ e ≤ sigma 1 (p ^ e) := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, pow_ne_zero e hp.ne_zero⟩)

private lemma sigma_prime_pow_ge_succ {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) :
    p + 1 ≤ sigma 1 (p ^ e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, (Nat.sub_add_cancel he).symm⟩
  clear he
  rw [← powerSum_eq_sigma hp]
  induction k with
  | zero => simp [powerSum]
  | succ k ih =>
    rw [powerSum]
    have h1 : p + 1 ≤ powerSum p (k + 1) * p := le_trans ih (Nat.le_mul_of_pos_right _ hp.pos)
    omega

private lemma powerSum_mul_pred_le {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerSum p e * (p - 1) ≤ p ^ e * p := by
  have h := geom_sum_mul_add (p - 1) (e + 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), ← powerSum_eq_sum, pow_succ] at h
  exact Nat.le.intro h

private lemma sigma_prime_pow_mul_pred_le {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
  rw [← powerSum_eq_sigma hp]
  exact powerSum_mul_pred_le hp.two_le e

private lemma sigma_prime_pow_split {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p ^ (k + 1)) = p ^ (k + 1) + sigma 1 (p ^ k) := by
  rw [← powerSum_eq_sigma hp, ← powerSum_eq_sigma hp, powerSum_eq_sum, powerSum_eq_sum,
    Finset.sum_range_succ, add_comm]

private lemma sigma_prime_pow_ge_self_add_one {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) :
    p ^ e + 1 ≤ sigma 1 (p ^ e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, (Nat.sub_add_cancel he).symm⟩
  rw [sigma_prime_pow_split hp k]
  have hpos : 1 ≤ sigma 1 (p ^ k) := le_trans (pow_pos hp.pos k) (sigma_prime_pow_ge_self hp k)
  omega

private lemma even_sigma_prime_pow_of_odd_exp {p e : ℕ} (hp : p.Prime) (hodd_p : Odd p)
    (hodd_e : Odd e) : 2 ∣ sigma 1 (p ^ e) := by
  obtain ⟨k, rfl⟩ := hodd_e
  rw [← powerSum_eq_sigma hp]
  have haux : ∀ m : ℕ, 2 ∣ powerSum p (2 * m + 1) ∧ ¬ 2 ∣ powerSum p (2 * m) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, by simp [powerSum]⟩
      change 2 ∣ (1 * p + 1)
      obtain ⟨t, rfl⟩ := hodd_p
      exact ⟨t + 1, by ring⟩
    | succ m ih =>
      have h1 : powerSum p (2 * (m + 1)) = powerSum p (2 * m + 1) * p + 1 := rfl
      have h2 : powerSum p (2 * (m + 1) + 1) = powerSum p (2 * (m + 1)) * p + 1 := rfl
      obtain ⟨a, ha⟩ := ih.1
      have hnot : ¬ 2 ∣ powerSum p (2 * (m + 1)) := by
        rw [h1, ha]
        intro ⟨c, hc⟩
        have : 2 * (a * p) + 1 = 2 * c := by linarith
        omega
      refine ⟨?_, hnot⟩
      rw [h2, h1, ha]
      obtain ⟨t, rfl⟩ := hodd_p
      exact ⟨(2 * a * (2 * t + 1) + 1) * t + a * (2 * t + 1) + 1, by ring⟩
  exact (haux k).1

private lemma coprime_pow_of_prime_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ a) (q ^ b) :=
  ((Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)).pow a b

private lemma odd_pow_of_prime_ge3 {p e : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : Odd (p ^ e) :=
  Odd.pow (hp.odd_of_ne_two (by omega))

/- ### Section 2: Subset-sum coverage, prime-power lifting, completion, and congruence shifting -/

private def IsSubsetSum (D : Finset ℕ) (x : ℕ) : Prop :=
  ∃ t ⊆ D, ∑ d ∈ t, d = x

private def Covered (D : Finset ℕ) (L U : ℕ) : Prop :=
  ∀ x, L ≤ x → x ≤ U → IsSubsetSum D x

private lemma pseudoperfect_of_excess_subset {n : ℕ} (ha : n.Abundant)
    {t : Finset ℕ} (ht : t ⊆ n.properDivisors) (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨ha.pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hab : 2 * n < sigma 1 n := by
    unfold Nat.Abundant at ha
    have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [← sigma_one_apply] at htot
    omega
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [← sigma_one_apply] at htot
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  rw [hsum] at hsdiff
  omega

private lemma subsetSumIntervalInsert {D : Finset ℕ} {a L U : ℕ}
    (ha : a ∉ D) (hcov : Covered D L U) (hstep : L + a ≤ U + 1) :
    Covered (insert a D) L (U + a) := by
  intro x hxlo hxhi
  by_cases h1 : x ≤ U
  · obtain ⟨t, ht, hts⟩ := hcov x hxlo h1
    exact ⟨t, ht.trans (Finset.subset_insert a D), hts⟩
  · have hlo : L ≤ x - a := by omega
    have hhi : x - a ≤ U := by omega
    obtain ⟨t, ht, hts⟩ := hcov (x - a) hlo hhi
    have hat : a ∉ t := fun hm => ha (ht hm)
    refine ⟨insert a t, Finset.insert_subset_insert a ht, ?_⟩
    rw [Finset.sum_insert hat, hts]
    omega

private lemma covered_extend_subset {D E : Finset ℕ} {C S_D : ℕ}
    (hsub : D ⊆ E) (hSD : ∑ d ∈ D, d = S_D) (hcov : Covered D C (S_D - C))
    (hCS : C ≤ S_D) (hsmall : ∀ b ∈ E \ D, b + 2 * C ≤ S_D + 1) :
    Covered E C ((∑ x ∈ E, x) - C) := by
  classical
  have haux : ∀ F : Finset ℕ, Disjoint F D → (∀ b ∈ F, b + 2 * C ≤ S_D + 1) →
      Covered (D ∪ F) C ((∑ x ∈ D ∪ F, x) - C) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _ _
      simpa [hSD] using hcov
    | @insert b F hb ih =>
      intro hdisj hsm
      have hdisjF : Disjoint F D := Disjoint.mono_left (Finset.subset_insert b F) hdisj
      have hbD : b ∉ D := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self b F)
      have hbDF : b ∉ D ∪ F := by simp [hbD, hb]
      have hih := ih hdisjF (fun x hx => hsm x (Finset.mem_insert_of_mem hx))
      have hSD_le : S_D ≤ ∑ x ∈ D ∪ F, x := by
        rw [← hSD]; exact Finset.sum_le_sum_of_subset Finset.subset_union_left
      have hstep : C + b ≤ (∑ x ∈ D ∪ F, x) - C + 1 := by
        have := hsm b (Finset.mem_insert_self b F); omega
      have hcov' := subsetSumIntervalInsert hbDF hih hstep
      have hunion : insert b (D ∪ F) = D ∪ insert b F := by ext x; simp
      have hsum : ∑ x ∈ D ∪ insert b F, x = (∑ x ∈ D ∪ F, x) + b := by
        rw [← hunion, Finset.sum_insert hbDF, add_comm]
      rw [hunion] at hcov'
      rw [hsum, show (∑ x ∈ D ∪ F, x) + b - C = (∑ x ∈ D ∪ F, x) - C + b by omega]
      exact hcov'
  have hEq : D ∪ (E \ D) = E := Finset.union_sdiff_of_subset hsub
  rw [← hEq]
  exact haux (E \ D) Finset.sdiff_disjoint hsmall

private lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C))
    (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1)
    (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := fun t => by
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) (by omega) (by omega)
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C :=
      (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le (x - C) p)
    set z := x - p * y
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z (by omega) hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

private lemma covered_mul_prime_pow {D : Finset ℕ} {m p e C S : ℕ}
    (hp : p.Prime) (hpm : ¬ p ∣ m) (he : 1 ≤ e) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hS : ∑ d ∈ D, d = S)
    (hcov : Covered D C (S - C)) (hstep : (p + 2) * C ≤ S + 1) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * p ^ e ∧ d < m * p ^ e) ∧
      ∑ d ∈ D', d = sigma 1 (p ^ e) * S ∧
      Covered D' C (sigma 1 (p ^ e) * S - C) := by
  have hS_ge : 2 * C ≤ S := by have := hp.two_le; nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, (Nat.sub_add_cancel he).symm⟩
  clear he
  induction k with
  | zero =>
    have hdisj : Disjoint D (D.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hpm ((dvd_mul_right p d).trans (hD_dvd _ hx).1)
    have hsum : ∑ d ∈ D ∪ D.image (p * ·), d = sigma 1 (p ^ 1) * S := by
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
        ← Finset.mul_sum, hS, sigma_one_prime_pow_one hp]
      ring
    refine ⟨D ∪ D.image (p * ·), ?_, hsum, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨dvd_mul_of_dvd_left (hD_dvd x hx).1 _, ?_⟩
        exact lt_of_lt_of_le (hD_dvd x hx).2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos 1))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨by rw [pow_one, mul_comm p d]; exact mul_dvd_mul (hD_dvd d hd).1 dvd_rfl, ?_⟩
        rw [pow_one, mul_comm p d]
        exact Nat.mul_lt_mul_of_pos_right (hD_dvd d hd).2 hp.pos
    · have hc := covered_mul_add hp.two_le hC hdisj hS hS hcov hcov hstep hS_ge
      have heq : S + p * S = sigma 1 (p ^ 1) * S := by rw [sigma_one_prime_pow_one hp]; ring
      rwa [heq] at hc
  | succ k ih =>
    obtain ⟨E, hE_prop, hE_sum, hE_cov⟩ := ih
    have hdisj : Disjoint D (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hpm ((dvd_mul_right p d).trans (hD_dvd _ hx).1)
    have hsig_rec : sigma 1 (p ^ (k + 1 + 1)) = 1 + p * sigma 1 (p ^ (k + 1)) := by
      rw [sigma_prime_pow_succ hp]; ring
    have hsum : ∑ d ∈ D ∪ E.image (p * ·), d = sigma 1 (p ^ (k + 1 + 1)) * S := by
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
        ← Finset.mul_sum, hS, hE_sum, hsig_rec]
      ring
    have hsig_pos : 1 ≤ sigma 1 (p ^ (k + 1)) := by
      rw [sigma_prime_pow_succ hp]; omega
    have hT_ge : 2 * C ≤ sigma 1 (p ^ (k + 1)) * S := by nlinarith
    refine ⟨D ∪ E.image (p * ·), ?_, hsum, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨dvd_mul_of_dvd_left (hD_dvd x hx).1 _, ?_⟩
        exact lt_of_lt_of_le (hD_dvd x hx).2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_prop d hd
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact mul_dvd_mul hd1 dvd_rfl
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact Nat.mul_lt_mul_of_pos_right hd2 hp.pos
    · have hc := covered_mul_add hp.two_le hC hdisj hS hE_sum hcov hE_cov hstep hT_ge
      have heq : S + p * (sigma 1 (p ^ (k + 1)) * S) = sigma 1 (p ^ (k + 1 + 1)) * S := by
        rw [hsig_rec]; ring
      rwa [heq] at hc

private lemma covered_mul_congruence {A D : Finset ℕ} {p C S S_A M_A : ℕ}
    (hp : 2 ≤ p)
    (hdisj : Disjoint A (D.image (p * ·)))
    (hsubD : D ⊆ A ∪ D.image (p * ·))
    (hS : ∑ d ∈ D, d = S) (hSA : ∑ a ∈ A, a = S_A)
    (hcovD : Covered D C (S - C))
    (hres : ∀ r < p, ∃ t ⊆ A, (∑ a ∈ t, a) % p = r ∧ ∑ a ∈ t, a ≤ M_A)
    (hlow : p * C + M_A ≤ S - C + 1)
    (hmid : S_A + 2 * p * C ≤ p * S + 1) :
    Covered (A ∪ D.image (p * ·)) C (S_A + p * S - C) := by
  have hp_pos : 0 < p := by omega
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := fun t => by
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  set D' := A ∪ D.image (p * ·)
  have hS' : ∑ d ∈ D', d = S_A + p * S := by
    rw [Finset.sum_union hdisj, hSA, hsum_img, hS]
  have hCS : C ≤ S := by nlinarith
  have hfirst : Covered D' C (p * (S - C)) := by
    intro x hxlo hxhi
    by_cases h1 : x ≤ S - C
    · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
      exact ⟨t, ht.trans hsubD, hts⟩
    · have hx_ge : p * C + M_A ≤ x := by omega
      obtain ⟨tr, htr, hmod, hv_le⟩ := hres (x % p) (Nat.mod_lt x hp_pos)
      set v := ∑ a ∈ tr, a
      have hvx : v ≤ x := by omega
      have hdvd : p ∣ x - v := by
        have h1' : v % p = x % p := hmod
        have h2' := Nat.div_add_mod x p
        have h3' := Nat.div_add_mod v p
        exact ⟨x / p - v / p, by
          have : v / p ≤ x / p := Nat.div_le_div_right hvx
          zify [hvx, this] at h1' h2' h3' ⊢; linarith⟩
      set y := (x - v) / p
      have hpy : p * y = x - v := Nat.mul_div_cancel' hdvd
      have hy_lo : C ≤ y := by
        have : p * C ≤ p * y := by omega
        exact Nat.le_of_mul_le_mul_left this hp_pos
      have hy_hi : y ≤ S - C := by
        have : p * y ≤ p * (S - C) := by omega
        exact Nat.le_of_mul_le_mul_left this hp_pos
      obtain ⟨tD, htD, htsD⟩ := hcovD y hy_lo hy_hi
      have hdisj' : Disjoint tr (tD.image (p * ·)) :=
        Disjoint.mono htr (Finset.image_subset_image htD) hdisj
      refine ⟨tr ∪ tD.image (p * ·),
        Finset.union_subset_union htr (Finset.image_subset_image htD), ?_⟩
      rw [Finset.sum_union hdisj', hsum_img, htsD]
      change v + p * y = x
      omega
  intro x hxlo hxhi
  by_cases h1 : x ≤ p * (S - C)
  · exact hfirst x hxlo h1
  · set z := S_A + p * S - x
    have hz_lo : C ≤ z := by omega
    have hz_hi : z ≤ p * (S - C) := by
      have hpS : p * (S - C) = p * S - p * C := Nat.mul_sub_left_distrib p S C
      have hpCS : p * C ≤ p * S := Nat.mul_le_mul_left p hCS
      have h2pC : 2 * p * C = p * C + p * C := by ring
      omega
    obtain ⟨t, ht, hts⟩ := hfirst z hz_lo hz_hi
    refine ⟨D' \ t, Finset.sdiff_subset, ?_⟩
    have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
    rw [hS', hts] at hdiff
    omega

private lemma properDivisors_mul_prime {m0 p k : ℕ} (hp : p.Prime) (hm0 : 0 < m0)
    (hpm0 : ¬ p ∣ m0) (hk : 1 ≤ k) :
    (m0 * p ^ (k + 1)).properDivisors =
      m0.divisors ∪ (m0 * p ^ k).properDivisors.image (p * ·) ∧
    Disjoint m0.divisors ((m0 * p ^ k).properDivisors.image (p * ·)) ∧
    (m0 * p ^ k).properDivisors ⊆
      m0.divisors ∪ (m0 * p ^ k).properDivisors.image (p * ·) := by
  have hmk1_eq : m0 * p ^ (k + 1) = p * (m0 * p ^ k) := by rw [pow_succ]; ring
  have heq : (m0 * p ^ (k + 1)).properDivisors =
      m0.divisors ∪ (m0 * p ^ k).properDivisors.image (p * ·) := by
    ext d
    simp only [Nat.mem_properDivisors, Finset.mem_union, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨hdvd, hlt⟩
      by_cases hpd : p ∣ d
      · right
        obtain ⟨d', rfl⟩ := hpd
        refine ⟨d', ⟨?_, ?_⟩, rfl⟩
        · rw [hmk1_eq] at hdvd; exact (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
        · rw [hmk1_eq] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
      · left
        have hcop : d.Coprime (p ^ (k + 1)) := (hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right _
        exact ⟨hcop.dvd_of_dvd_mul_right hdvd, hm0.ne'⟩
    · rintro (⟨hdvd, _⟩ | ⟨d', ⟨hdvd, hlt⟩, rfl⟩)
      · refine ⟨dvd_mul_of_dvd_left hdvd _, ?_⟩
        have h1 : d ≤ m0 := Nat.le_of_dvd hm0 hdvd
        have h2 : 2 ≤ p ^ (k + 1) := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        nlinarith
      · rw [hmk1_eq]
        exact ⟨mul_dvd_mul_left p hdvd, Nat.mul_lt_mul_of_pos_left hlt hp.pos⟩
  have hdisj : Disjoint m0.divisors ((m0 * p ^ k).properDivisors.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx hxi
    obtain ⟨d', _, rfl⟩ := Finset.mem_image.mp hxi
    exact hpm0 ((dvd_mul_right p d').trans (Nat.dvd_of_mem_divisors hx))
  have hsub : (m0 * p ^ k).properDivisors ⊆
      m0.divisors ∪ (m0 * p ^ k).properDivisors.image (p * ·) := by
    rw [← heq]
    intro d hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    rw [Nat.mem_properDivisors, hmk1_eq]
    exact ⟨dvd_mul_of_dvd_right hdvd p, lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left _ hp.pos)⟩
  exact ⟨heq, hdisj, hsub⟩

private lemma properDivisors_extend_pow_from {m0 p k0 M_A : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm0 : 0 < m0) (hpm0 : ¬ p ∣ m0) (hk0 : 1 ≤ k0)
    (hm0_def : sigma 1 m0 < 2 * m0)
    (hsmall_p : 200 * p ≤ 26 * m0)
    (hres : ∀ r < p, ∃ t ⊆ m0.divisors, (∑ a ∈ t, a) % p = r ∧ ∑ a ∈ t, a ≤ M_A)
    (hcov0 : Covered (m0 * p ^ k0).properDivisors 20 (∑ d ∈ (m0 * p ^ k0).properDivisors, d - 20))
    (hlow0 : p * 20 + M_A ≤ ∑ d ∈ (m0 * p ^ k0).properDivisors, d - 20 + 1)
    (h5S0 : 4 * (m0 * p ^ k0) ≤ 5 * ∑ d ∈ (m0 * p ^ k0).properDivisors, d) :
    ∀ e : ℕ, k0 ≤ e →
      Covered (m0 * p ^ e).properDivisors 20 (∑ d ∈ (m0 * p ^ e).properDivisors, d - 20) ∧
      ∑ d ∈ (m0 * p ^ k0).properDivisors, d ≤ ∑ d ∈ (m0 * p ^ e).properDivisors, d ∧
      4 * (m0 * p ^ e) ≤ 5 * ∑ d ∈ (m0 * p ^ e).properDivisors, d := by
  intro e he
  obtain ⟨k, rfl⟩ : ∃ k, e = k0 + k := ⟨e - k0, (Nat.add_sub_cancel' he).symm⟩
  clear he
  induction k with
  | zero =>
    simpa only [add_zero] using ⟨hcov0, le_rfl, h5S0⟩
  | succ k ih =>
    obtain ⟨hcovk, hSk_ge0, h5Sk⟩ := ih
    have hkk : 1 ≤ k0 + k := by omega
    obtain ⟨heq, hdisj, hsub⟩ := properDivisors_mul_prime hp hm0 hpm0 hkk
    set Sk := ∑ d ∈ (m0 * p ^ (k0 + k)).properDivisors, d
    have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
    have hsum_next : ∑ d ∈ (m0 * p ^ (k0 + k + 1)).properDivisors, d = sigma 1 m0 + p * Sk := by
      rw [heq, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hmul_inj h),
        ← Finset.mul_sum, ← sigma_one_apply]
    have hp_le_pow : p ≤ p ^ (k0 + k) := Nat.le_self_pow (by omega) p
    have h4pm : 4 * p * m0 ≤ 5 * Sk := by
      have h1 : m0 * p ≤ m0 * p ^ (k0 + k) := Nat.mul_le_mul_left m0 hp_le_pow
      nlinarith
    have h5pS : 36 * m0 ≤ 5 * (p * Sk) := by
      have h1 : 4 * p * p * m0 ≤ 5 * (p * Sk) := by nlinarith
      have h2 : 9 ≤ p * p := by nlinarith
      nlinarith
    have hmid : sigma 1 m0 + 2 * p * 20 ≤ p * Sk + 1 := by
      omega
    have hcov_next :
        Covered (m0 * p ^ (k0 + k + 1)).properDivisors 20 (sigma 1 m0 + p * Sk - 20) := by
      rw [heq]
      exact covered_mul_congruence hp.two_le hdisj hsub rfl (sigma_one_apply m0).symm
        hcovk hres (by omega) hmid
    have hpow_assoc : k0 + (k + 1) = k0 + k + 1 := by omega
    rw [hpow_assoc]
    refine ⟨hsum_next.symm ▸ hcov_next, ?_, ?_⟩
    · rw [hsum_next]
      have hSk_le_pSk : Sk ≤ p * Sk := Nat.le_mul_of_pos_left Sk hp.pos
      omega
    · rw [hsum_next, pow_succ]
      have h1 : 4 * (m0 * (p ^ (k0 + k) * p)) = p * (4 * (m0 * p ^ (k0 + k))) := by ring
      have h2 : 5 * (sigma 1 m0 + p * Sk) = 5 * sigma 1 m0 + p * (5 * Sk) := by ring
      have h3 : p * (4 * (m0 * p ^ (k0 + k))) ≤ p * (5 * Sk) := Nat.mul_le_mul_left p h5Sk
      omega

/- ### Section 3: Computable base checkers for M0 = 3 ^ 3 * 11 * 13 * 23 * 29 -/

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

private lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact subsetSumIntervalInsert hdD hcov (by omega)
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

private lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

private def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)

private def M0 : ℕ := 3 ^ 3 * 11 * 13 * 23 * 29

private def properDivsM0 : List ℕ :=
  let all := [1, 3, 9, 27].flatMap fun a =>
    [1, 11].flatMap fun b =>
      [1, 13].flatMap fun c =>
        [1, 23].flatMap fun d =>
          [1, 29].map fun e => a * b * c * d * e
  insSort (all.filter (· < M0))

private def checkBaseM0 (ds : List ℕ) : Bool :=
  let pref := ds.take 9
  let rest := ds.drop 9
  let Spref := pref.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => (M0 % d == 0) && decide (d < M0)) &&
  (ds.sum == 2263113) &&
  decide (40 ≤ Spref) &&
  checkBitsRange bits 20 (Spref - 20) &&
  checkGreedy 20 Spref rest

private lemma baseM0_ok : checkBaseM0 properDivsM0 = true := by
  decide +kernel

private lemma checkBaseM0_sound (ds : List ℕ) (hchk : checkBaseM0 ds = true) :
    Covered M0.properDivisors 20 (∑ d ∈ M0.properDivisors, d - 20) ∧
    ∑ d ∈ M0.properDivisors, d = 2263113 := by
  unfold checkBaseM0 at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum_eq⟩, h40⟩, hbits⟩, hgreedy⟩ := hchk
  set pref := ds.take 9
  set rest := ds.drop 9
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop 9 ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_split).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_split).2.1
  have hdisj_pr : ∀ d ∈ rest, d ∉ pref.toFinset := fun d hd hmem =>
    (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hcov_pref : Covered pref.toFinset 20 (pref.sum - 20) := fun x hlo hhi =>
    subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 20 (pref.sum + rest.sum - 20) :=
    checkGreedy_sound hgreedy hnd_rest hdisj_pr (by omega) hcov_pref
  have hfin_eq : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← hsplit, List.toFinset_append]
  have hsum_add : pref.sum + rest.sum = ds.sum := by rw [← List.sum_append, hsplit]
  rw [hfin_eq, hsum_add] at hcov_all
  have hsub : ds.toFinset ⊆ M0.properDivisors := by
    intro d hd
    have h1 := hdvd d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
  have hsig_M0 : sigma 1 M0 = 40 * 12 * 14 * 24 * 30 := by
    have hc1 : (3 ^ 3).Coprime 11 := by decide
    have hc2 : (3 ^ 3 * 11).Coprime 13 := by decide
    have hc3 : (3 ^ 3 * 11 * 13).Coprime 23 := by decide
    have hc4 : (3 ^ 3 * 11 * 13 * 23).Coprime 29 := by decide
    change sigma 1 (3 ^ 3 * 11 * 13 * 23 * 29) = 40 * 12 * 14 * 24 * 30
    rw [isMultiplicative_sigma.map_mul_of_coprime hc4,
      isMultiplicative_sigma.map_mul_of_coprime hc3,
      isMultiplicative_sigma.map_mul_of_coprime hc2,
      isMultiplicative_sigma.map_mul_of_coprime hc1,
      ← powerSum_eq_sigma Nat.prime_three, show powerSum 3 3 = 40 by decide,
      show sigma 1 11 = sigma 1 (11 ^ 1) by simp, sigma_one_prime_pow_one (by decide : Nat.Prime 11),
      show sigma 1 13 = sigma 1 (13 ^ 1) by simp, sigma_one_prime_pow_one (by decide : Nat.Prime 13),
      show sigma 1 23 = sigma 1 (23 ^ 1) by simp, sigma_one_prime_pow_one (by decide : Nat.Prime 23),
      show sigma 1 29 = sigma 1 (29 ^ 1) by simp, sigma_one_prime_pow_one (by decide : Nat.Prime 29)]
  have hS_eq : ∑ d ∈ M0.properDivisors, d = 2263113 := by
    have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := M0)
    rw [← sigma_one_apply, hsig_M0] at htot
    have hM0v : M0 = 2575287 := by norm_num [M0]
    omega
  have hds_sum_fin : ∑ d ∈ ds.toFinset, d = ds.sum := by
    simpa using List.sum_toFinset (fun d : ℕ => d) hnd
  have hM0_pos : 0 < M0 := by norm_num [M0]
  have hD_eq : ds.toFinset = M0.properDivisors := by
    have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
    have hzero : ∑ d ∈ M0.properDivisors \ ds.toFinset, d = 0 := by omega
    have hempty : M0.properDivisors \ ds.toFinset = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hxpos : 0 < x :=
        Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp (Finset.sdiff_subset hx)).1 hM0_pos
      have hle : x ≤ ∑ d ∈ M0.properDivisors \ ds.toFinset, d :=
        Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
      omega
    exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hempty)
  rw [← hD_eq, hds_sum_fin]
  exact ⟨hcov_all, hsum_eq⟩

private lemma baseM0_sound :
    Covered M0.properDivisors 20 (∑ d ∈ M0.properDivisors, d - 20) ∧
    ∑ d ∈ M0.properDivisors, d = 2263113 :=
  checkBaseM0_sound properDivsM0 baseM0_ok

private def checkResList (p M_A : ℕ) (base : List ℕ) : Bool :=
  let bits := subsetMask base
  strictlyInc base &&
  (List.range p).all fun r =>
    (List.range (M_A + 1)).any fun x => (x % p == r) && bits.testBit x

private lemma checkResList_sound {p M_A m0 : ℕ} {base : List ℕ}
    (hchk : checkResList p M_A base = true)
    (hm0 : 0 < m0) (hdvd : ∀ d ∈ base, d ∣ m0) :
    ∀ r < p, ∃ t ⊆ m0.divisors, (∑ a ∈ t, a) % p = r ∧ ∑ a ∈ t, a ≤ M_A := by
  unfold checkResList at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    List.mem_range] at hchk
  obtain ⟨hinc, hall⟩ := hchk
  have hnd : base.Nodup := strictlyInc_nodup hinc
  intro r hr
  obtain ⟨x, hxlt, hmod, htb⟩ := hall r hr
  obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd htb
  refine ⟨t, ?_, by rw [hts]; exact hmod, by rw [hts]; omega⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (ht hd)), hm0.ne'⟩

private lemma res3_ok : checkResList 3 11 [1, 11, 13] = true := by decide +kernel
private lemma res11_ok : checkResList 11 40 [1, 3, 9, 13, 27] = true := by decide +kernel
private lemma res13_ok : checkResList 13 32 [1, 3, 9, 11, 23, 27, 29] = true := by decide +kernel
private lemma res23_ok : checkResList 23 42 [1, 3, 9, 11, 13, 27, 29] = true := by decide +kernel
private lemma res29_ok : checkResList 29 48 [1, 3, 9, 11, 13, 23, 27, 33] = true := by decide +kernel

private lemma small19_ok :
    strictlyInc [1, 3, 9, 11, 13] = true ∧
    ([1, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17] : List ℕ).all
      (fun x => (subsetMask [1, 3, 9, 11, 13]).testBit x) = true := by
  decide +kernel

private lemma small19_subset {n E : ℕ}
    (hdiv : 9 * 11 * 13 ∣ n) (hlt : 13 < n)
    (hmem : E ∈ ([1, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17] : List ℕ)) :
    ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = E := by
  obtain ⟨hinc, hbits⟩ := small19_ok
  have htb := List.all_eq_true.mp hbits E hmem
  obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit (strictlyInc_nodup hinc) htb
  refine ⟨t, ?_, hts⟩
  intro d hd
  have hdm : d ∈ ([1, 3, 9, 11, 13] : List ℕ) := List.mem_toFinset.mp (ht hd)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
  rcases hdm with rfl | rfl | rfl | rfl | rfl
  · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨(by decide : 3 ∣ 9 * 11 * 13).trans hdiv, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨(by decide : 9 ∣ 9 * 11 * 13).trans hdiv, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨(by decide : 11 ∣ 9 * 11 * 13).trans hdiv, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨(by decide : 13 ∣ 9 * 11 * 13).trans hdiv, by omega⟩

/- ### Section 4: Four divides sigma 1 m (and sigma 1 n) and Part A (20 ≤ E) -/

private lemma four_dvd_sigma_m {m q5 q6 q7 e0 e1 e2 e3 e4 e5 e6 e7 : ℕ}
    (hm_lt : m * 47 < 10 ^ 21)
    (he0 : 3 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hq5 : q5.Prime) (hq6 : q6.Prime) (hq7 : q7.Prime)
    (h37 : 37 ≤ q5) (h41 : 41 ≤ q6) (h43 : 43 ≤ q7)
    (h56 : q5 < q6) (h67 : q6 < q7)
    (hm_eq : m = 3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 * q5 ^ e5 * q6 ^ e6 * q7 ^ e7) :
    4 ∣ sigma 1 m := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp29 : Nat.Prime 29 := by decide
  have hsig : sigma 1 m =
      sigma 1 (3 ^ e0) * sigma 1 (11 ^ e1) * sigma 1 (13 ^ e2) * sigma 1 (23 ^ e3) *
      sigma 1 (29 ^ e4) * sigma 1 (q5 ^ e5) * sigma 1 (q6 ^ e6) * sigma 1 (q7 ^ e7) := by
    have hc1 : (3 ^ e0).Coprime (11 ^ e1) := coprime_pow_of_prime_lt hp3 hp11 (by omega)
    have hc2 : (3 ^ e0 * 11 ^ e1).Coprime (13 ^ e2) :=
      Nat.Coprime.mul_left (coprime_pow_of_prime_lt hp3 hp13 (by omega))
        (coprime_pow_of_prime_lt hp11 hp13 (by omega))
    have hc3 : (3 ^ e0 * 11 ^ e1 * 13 ^ e2).Coprime (23 ^ e3) :=
      Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_pow_of_prime_lt hp3 hp23 (by omega))
        (coprime_pow_of_prime_lt hp11 hp23 (by omega)))
        (coprime_pow_of_prime_lt hp13 hp23 (by omega))
    have hc4 : (3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3).Coprime (29 ^ e4) :=
      Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (coprime_pow_of_prime_lt hp3 hp29 (by omega))
        (coprime_pow_of_prime_lt hp11 hp29 (by omega)))
        (coprime_pow_of_prime_lt hp13 hp29 (by omega)))
        (coprime_pow_of_prime_lt hp23 hp29 (by omega))
    have hc5 : (3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4).Coprime (q5 ^ e5) :=
      Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (coprime_pow_of_prime_lt hp3 hq5 (by omega))
        (coprime_pow_of_prime_lt hp11 hq5 (by omega)))
        (coprime_pow_of_prime_lt hp13 hq5 (by omega)))
        (coprime_pow_of_prime_lt hp23 hq5 (by omega)))
        (coprime_pow_of_prime_lt hp29 hq5 (by omega))
    have hc6 : (3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 * q5 ^ e5).Coprime (q6 ^ e6) :=
      Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (coprime_pow_of_prime_lt hp3 hq6 (by omega))
        (coprime_pow_of_prime_lt hp11 hq6 (by omega)))
        (coprime_pow_of_prime_lt hp13 hq6 (by omega)))
        (coprime_pow_of_prime_lt hp23 hq6 (by omega)))
        (coprime_pow_of_prime_lt hp29 hq6 (by omega)))
        (coprime_pow_of_prime_lt hq5 hq6 h56)
    have hc7 : (3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 * q5 ^ e5 * q6 ^ e6).Coprime (q7 ^ e7) :=
      Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_pow_of_prime_lt hp3 hq7 (by omega))
        (coprime_pow_of_prime_lt hp11 hq7 (by omega)))
        (coprime_pow_of_prime_lt hp13 hq7 (by omega)))
        (coprime_pow_of_prime_lt hp23 hq7 (by omega)))
        (coprime_pow_of_prime_lt hp29 hq7 (by omega)))
        (coprime_pow_of_prime_lt hq5 hq7 (by omega)))
        (coprime_pow_of_prime_lt hq6 hq7 h67)
    rw [hm_eq, isMultiplicative_sigma.map_mul_of_coprime hc7,
      isMultiplicative_sigma.map_mul_of_coprime hc6,
      isMultiplicative_sigma.map_mul_of_coprime hc5,
      isMultiplicative_sigma.map_mul_of_coprime hc4,
      isMultiplicative_sigma.map_mul_of_coprime hc3,
      isMultiplicative_sigma.map_mul_of_coprime hc2,
      isMultiplicative_sigma.map_mul_of_coprime hc1]
  by_contra hnot4
  have hodd_imp : ∀ p e : ℕ, p.Prime → 3 ≤ p → Odd e → 2 ∣ sigma 1 (p ^ e) :=
    fun p e hp h3 hoe => even_sigma_prime_pow_of_odd_exp hp (hp.odd_of_ne_two (by omega)) hoe
  -- Helper: any two factors of sigma 1 m divisible by 2 give 4 ∣ sigma 1 m.
  set s0 := sigma 1 (3 ^ e0)
  set s1 := sigma 1 (11 ^ e1)
  set s2 := sigma 1 (13 ^ e2)
  set s3 := sigma 1 (23 ^ e3)
  set s4 := sigma 1 (29 ^ e4)
  set s5 := sigma 1 (q5 ^ e5)
  set s6 := sigma 1 (q6 ^ e6)
  set s7 := sigma 1 (q7 ^ e7)
  have hcase : ∀ e : ℕ, 1 ≤ e → Odd e ∨ 2 ≤ e := fun e he => by
    rcases Nat.even_or_odd e with ⟨k, hk⟩ | ho
    · right; omega
    · left; exact ho
  have hcase0 : Odd e0 ∨ 4 ≤ e0 := by
    rcases Nat.even_or_odd e0 with ⟨k, hk⟩ | ho
    · right; omega
    · left; exact ho
  have hg7 : 2 ∣ s0 * s1 * s2 * s3 * s4 * s5 * s6 → 2 ≤ e7 := fun h =>
    (hcase e7 he7).resolve_left fun ho =>
      hnot4 (hsig ▸ mul_dvd_mul h (hodd_imp q7 e7 hq7 (by omega) ho))
  have hg6 : 2 ∣ s0 * s1 * s2 * s3 * s4 * s5 → 2 ≤ e6 ∧ 2 ≤ e7 := fun h =>
    ⟨(hcase e6 he6).resolve_left fun ho =>
      hnot4 (hsig ▸ dvd_mul_of_dvd_left (mul_dvd_mul h (hodd_imp q6 e6 hq6 (by omega) ho)) s7),
     hg7 (dvd_mul_of_dvd_left h s6)⟩
  have hg5 : 2 ∣ s0 * s1 * s2 * s3 * s4 → 2 ≤ e5 ∧ 2 ≤ e6 ∧ 2 ≤ e7 := fun h =>
    ⟨(hcase e5 he5).resolve_left fun ho =>
      hnot4 (hsig ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul h (hodd_imp q5 e5 hq5 (by omega) ho)) s6) s7),
     hg6 (dvd_mul_of_dvd_left h s5)⟩
  have hg4 : 2 ∣ s0 * s1 * s2 * s3 → 2 ≤ e4 ∧ 2 ≤ e5 ∧ 2 ≤ e6 ∧ 2 ≤ e7 := fun h =>
    ⟨(hcase e4 he4).resolve_left fun ho =>
      hnot4 (hsig ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul h (hodd_imp 29 e4 hp29 (by decide) ho)) s5) s6) s7),
     hg5 (dvd_mul_of_dvd_left h s4)⟩
  have hg3 : 2 ∣ s0 * s1 * s2 → 2 ≤ e3 ∧ 2 ≤ e4 ∧ 2 ≤ e5 ∧ 2 ≤ e6 ∧ 2 ≤ e7 := fun h =>
    ⟨(hcase e3 he3).resolve_left fun ho =>
      hnot4 (hsig ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul h (hodd_imp 23 e3 hp23 (by decide) ho)) s4) s5) s6) s7),
     hg4 (dvd_mul_of_dvd_left h s3)⟩
  have hg2 : 2 ∣ s0 * s1 → 2 ≤ e2 ∧ 2 ≤ e3 ∧ 2 ≤ e4 ∧ 2 ≤ e5 ∧ 2 ≤ e6 ∧ 2 ≤ e7 := fun h =>
    ⟨(hcase e2 he2).resolve_left fun ho =>
      hnot4 (hsig ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul h (hodd_imp 13 e2 hp13 (by decide) ho)) s3) s4) s5) s6) s7),
     hg3 (dvd_mul_of_dvd_left h s2)⟩
  have hg1 : 2 ∣ s0 → 2 ≤ e1 ∧ 2 ≤ e2 ∧ 2 ≤ e3 ∧ 2 ≤ e4 ∧ 2 ≤ e5 ∧ 2 ≤ e6 ∧ 2 ≤ e7 := fun h =>
    ⟨(hcase e1 he1).resolve_left fun ho =>
      hnot4 (hsig ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul h (hodd_imp 11 e1 hp11 (by decide) ho)) s2) s3) s4) s5) s6) s7),
     hg2 (dvd_mul_of_dvd_left h s1)⟩
  have h0_3 : 3 ^ 3 ≤ 3 ^ e0 := Nat.pow_le_pow_right (by decide) he0
  have h1_1 : 11 ≤ 11 ^ e1 := Nat.le_self_pow (by omega) 11
  have h2_1 : 13 ≤ 13 ^ e2 := Nat.le_self_pow (by omega) 13
  have h3_1 : 23 ≤ 23 ^ e3 := Nat.le_self_pow (by omega) 23
  have h4_1 : 29 ≤ 29 ^ e4 := Nat.le_self_pow (by omega) 29
  have h5_1 : 37 ≤ q5 ^ e5 := h37.trans (Nat.le_self_pow (by omega) q5)
  have h6_1 : 41 ≤ q6 ^ e6 := h41.trans (Nat.le_self_pow (by omega) q6)
  have h7_1 : 43 ≤ q7 ^ e7 := h43.trans (Nat.le_self_pow (by omega) q7)
  have hclose : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : ℕ,
      a0 ≤ 3 ^ e0 → a1 ≤ 11 ^ e1 → a2 ≤ 13 ^ e2 → a3 ≤ 23 ^ e3 →
      a4 ≤ 29 ^ e4 → a5 ≤ q5 ^ e5 → a6 ≤ q6 ^ e6 → a7 ≤ q7 ^ e7 →
      10 ^ 21 ≤ a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 * 47 → False := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 g0 g1 g2 g3 g4 g5 g6 g7 hbig
    have hprod : a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 ≤ m := by
      rw [hm_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g0 g1) g2) g3) g4) g5) g6) g7
    have := Nat.mul_le_mul_right 47 hprod
    omega
  have hsq : ∀ p q e : ℕ, p ≤ q → 2 ≤ e → 0 < q → p ^ 2 ≤ q ^ e := fun p q e hpq he hq =>
    (Nat.pow_le_pow_left hpq 2).trans (Nat.pow_le_pow_right hq he)
  -- Check e0 odd vs e0 ≥ 4:
  rcases hcase0 with ho0 | he0_4
  · obtain ⟨he1_2, he2_2, he3_2, he4_2, he5_2, he6_2, he7_2⟩ :=
      hg1 (hodd_imp 3 e0 hp3 (by decide) ho0)
    exact hclose (3 ^ 3) (11 ^ 2) (13 ^ 2) (23 ^ 2) (29 ^ 2) (37 ^ 2) (41 ^ 2) (43 ^ 2)
      h0_3 (hsq _ _ _ le_rfl he1_2 (by decide)) (hsq _ _ _ le_rfl he2_2 (by decide))
      (hsq _ _ _ le_rfl he3_2 (by decide)) (hsq _ _ _ le_rfl he4_2 (by decide))
      (hsq _ _ _ h37 he5_2 hq5.pos) (hsq _ _ _ h41 he6_2 hq6.pos)
      (hsq _ _ _ h43 he7_2 hq7.pos) (by norm_num)
  · have h0_4 : 3 ^ 4 ≤ 3 ^ e0 := Nat.pow_le_pow_right (by decide) he0_4
    rcases hcase e1 he1 with ho1 | he1_2
    · obtain ⟨he2_2, he3_2, he4_2, he5_2, he6_2, he7_2⟩ :=
        hg2 (dvd_mul_of_dvd_right (hodd_imp 11 e1 hp11 (by decide) ho1) s0)
      exact hclose (3 ^ 4) 11 (13 ^ 2) (23 ^ 2) (29 ^ 2) (37 ^ 2) (41 ^ 2) (43 ^ 2)
        h0_4 h1_1 (hsq _ _ _ le_rfl he2_2 (by decide)) (hsq _ _ _ le_rfl he3_2 (by decide))
        (hsq _ _ _ le_rfl he4_2 (by decide)) (hsq _ _ _ h37 he5_2 hq5.pos)
        (hsq _ _ _ h41 he6_2 hq6.pos) (hsq _ _ _ h43 he7_2 hq7.pos) (by norm_num)
    rcases hcase e2 he2 with ho2 | he2_2
    · obtain ⟨he3_2, he4_2, he5_2, he6_2, he7_2⟩ :=
        hg3 (dvd_mul_of_dvd_right (hodd_imp 13 e2 hp13 (by decide) ho2) _)
      exact hclose (3 ^ 4) (11 ^ 2) 13 (23 ^ 2) (29 ^ 2) (37 ^ 2) (41 ^ 2) (43 ^ 2)
        h0_4 (hsq _ _ _ le_rfl he1_2 (by decide)) h2_1 (hsq _ _ _ le_rfl he3_2 (by decide))
        (hsq _ _ _ le_rfl he4_2 (by decide)) (hsq _ _ _ h37 he5_2 hq5.pos)
        (hsq _ _ _ h41 he6_2 hq6.pos) (hsq _ _ _ h43 he7_2 hq7.pos) (by norm_num)
    rcases hcase e3 he3 with ho3 | he3_2
    · obtain ⟨he4_2, he5_2, he6_2, he7_2⟩ :=
        hg4 (dvd_mul_of_dvd_right (hodd_imp 23 e3 hp23 (by decide) ho3) _)
      exact hclose (3 ^ 4) (11 ^ 2) (13 ^ 2) 23 (29 ^ 2) (37 ^ 2) (41 ^ 2) (43 ^ 2)
        h0_4 (hsq _ _ _ le_rfl he1_2 (by decide)) (hsq _ _ _ le_rfl he2_2 (by decide)) h3_1
        (hsq _ _ _ le_rfl he4_2 (by decide)) (hsq _ _ _ h37 he5_2 hq5.pos)
        (hsq _ _ _ h41 he6_2 hq6.pos) (hsq _ _ _ h43 he7_2 hq7.pos) (by norm_num)
    rcases hcase e4 he4 with ho4 | he4_2
    · obtain ⟨he5_2, he6_2, he7_2⟩ :=
        hg5 (dvd_mul_of_dvd_right (hodd_imp 29 e4 hp29 (by decide) ho4) _)
      exact hclose (3 ^ 4) (11 ^ 2) (13 ^ 2) (23 ^ 2) 29 (37 ^ 2) (41 ^ 2) (43 ^ 2)
        h0_4 (hsq _ _ _ le_rfl he1_2 (by decide)) (hsq _ _ _ le_rfl he2_2 (by decide))
        (hsq _ _ _ le_rfl he3_2 (by decide)) h4_1 (hsq _ _ _ h37 he5_2 hq5.pos)
        (hsq _ _ _ h41 he6_2 hq6.pos) (hsq _ _ _ h43 he7_2 hq7.pos) (by norm_num)
    rcases hcase e5 he5 with ho5 | he5_2
    · obtain ⟨he6_2, he7_2⟩ :=
        hg6 (dvd_mul_of_dvd_right (hodd_imp q5 e5 hq5 (by omega) ho5) _)
      exact hclose (3 ^ 4) (11 ^ 2) (13 ^ 2) (23 ^ 2) (29 ^ 2) 37 (41 ^ 2) (43 ^ 2)
        h0_4 (hsq _ _ _ le_rfl he1_2 (by decide)) (hsq _ _ _ le_rfl he2_2 (by decide))
        (hsq _ _ _ le_rfl he3_2 (by decide)) (hsq _ _ _ le_rfl he4_2 (by decide))
        h5_1 (hsq _ _ _ h41 he6_2 hq6.pos) (hsq _ _ _ h43 he7_2 hq7.pos) (by norm_num)
    rcases hcase e6 he6 with ho6 | he6_2
    · have he7_2 : 2 ≤ e7 :=
        hg7 (dvd_mul_of_dvd_right (hodd_imp q6 e6 hq6 (by omega) ho6) _)
      exact hclose (3 ^ 4) (11 ^ 2) (13 ^ 2) (23 ^ 2) (29 ^ 2) (37 ^ 2) 41 (43 ^ 2)
        h0_4 (hsq _ _ _ le_rfl he1_2 (by decide)) (hsq _ _ _ le_rfl he2_2 (by decide))
        (hsq _ _ _ le_rfl he3_2 (by decide)) (hsq _ _ _ le_rfl he4_2 (by decide))
        (hsq _ _ _ h37 he5_2 hq5.pos) h6_1 (hsq _ _ _ h43 he7_2 hq7.pos) (by norm_num)
    · exact hclose (3 ^ 4) (11 ^ 2) (13 ^ 2) (23 ^ 2) (29 ^ 2) (37 ^ 2) (41 ^ 2) 43
        h0_4 (hsq _ _ _ le_rfl he1_2 (by decide)) (hsq _ _ _ le_rfl he2_2 (by decide))
        (hsq _ _ _ le_rfl he3_2 (by decide)) (hsq _ _ _ le_rfl he4_2 (by decide))
        (hsq _ _ _ h37 he5_2 hq5.pos) (hsq _ _ _ h41 he6_2 hq6.pos) h7_1 (by norm_num)

private lemma finish_at_q8 {n m q8 e8 : ℕ}
    (hn : n < 10 ^ 21) (ha : n.Abundant)
    (hm_def : m.Deficient)
    (hnm : n = m * q8 ^ e8)
    (hq8 : q8.Prime) (h47 : 47 ≤ q8) (hq8_nd : ¬ q8 ∣ m) (he8 : 1 ≤ e8)
    (hm_ge : 167988546297 ≤ m)
    (h4sig : 4 ∣ sigma 1 m) (hm_odd : Odd m)
    (h5Sm : 4 * m ≤ 5 * ∑ d ∈ m.properDivisors, d)
    (hE_lo : 20 ≤ sigma 1 n - 2 * n)
    (hcov_m : Covered m.properDivisors 20 (∑ d ∈ m.properDivisors, d - 20)) :
    n.Pseudoperfect := by
  have hm_pos : 0 < m := by omega
  have hcop_mq : m.Coprime (q8 ^ e8) := (hq8.coprime_iff_not_dvd.mpr hq8_nd).symm.pow_right e8
  have hsig_n : sigma 1 n = sigma 1 m * sigma 1 (q8 ^ e8) := by
    rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcop_mq]
  set Sm := ∑ d ∈ m.properDivisors, d
  have hSm_eq : Sm = sigma 1 m - m := by
    have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m)
    rw [← sigma_one_apply] at htot; omega
  have hsig_m_lt : sigma 1 m < 2 * m := by
    unfold Nat.Deficient at hm_def; omega
  -- Helper: whenever (q8 + 2) * 20 ≤ Sm + 1, prime-power lifting covers E
  have hlift : (q8 + 2) * 20 ≤ Sm + 1 → n.Pseudoperfect := fun hstep => by
    obtain ⟨D', hD'_prop, hD'_sum, hD'_cov⟩ :=
      covered_mul_prime_pow hq8 hq8_nd he8 (by decide : 1 ≤ 20)
        (fun d hd => Nat.mem_properDivisors.mp hd) rfl hcov_m hstep
    have hE_hi : sigma 1 n - 2 * n ≤ sigma 1 (q8 ^ e8) * Sm - 20 := by
      -- Need m * sigma 1 (q8 ^ e8) + 20 ≤ 2 * m * q8 ^ e8
      have hmul := sigma_prime_pow_mul_pred_le hq8 e8
      have h46 : 46 * sigma 1 (q8 ^ e8) ≤ 47 * q8 ^ e8 := by
        have h1 : sigma 1 (q8 ^ e8) * (q8 - 1) ≤ q8 ^ e8 * q8 := hmul
        have h2 : 46 * q8 ≤ 47 * (q8 - 1) := by omega
        have h3 : 46 * (sigma 1 (q8 ^ e8) * (q8 - 1)) ≤ 46 * (q8 ^ e8 * q8) :=
          Nat.mul_le_mul_left 46 h1
        have h4 : 46 * (q8 ^ e8 * q8) ≤ 47 * q8 ^ e8 * (q8 - 1) := by
          calc 46 * (q8 ^ e8 * q8) = q8 ^ e8 * (46 * q8) := by ring
            _ ≤ q8 ^ e8 * (47 * (q8 - 1)) := Nat.mul_le_mul_left _ h2
            _ = 47 * q8 ^ e8 * (q8 - 1) := by ring
        have h5 : (46 * sigma 1 (q8 ^ e8)) * (q8 - 1) ≤ (47 * q8 ^ e8) * (q8 - 1) := by
          have ha : (46 * sigma 1 (q8 ^ e8)) * (q8 - 1) = 46 * (sigma 1 (q8 ^ e8) * (q8 - 1)) := by ring
          exact ha ▸ h3.trans h4
        exact Nat.le_of_mul_le_mul_right h5 (by omega)
      have hqe_ge : 47 ≤ q8 ^ e8 := h47.trans (Nat.le_self_pow (by omega) q8)
      have h2sig : 2 * sigma 1 (q8 ^ e8) ≤ 3 * q8 ^ e8 := by omega
      have hmsig : m * sigma 1 (q8 ^ e8) + 20 ≤ 2 * (m * q8 ^ e8) := by
        have h1 : 2 * (m * sigma 1 (q8 ^ e8)) ≤ 3 * (m * q8 ^ e8) := by
          have ha := Nat.mul_le_mul_left m h2sig
          calc 2 * (m * sigma 1 (q8 ^ e8)) = m * (2 * sigma 1 (q8 ^ e8)) := by ring
            _ ≤ m * (3 * q8 ^ e8) := ha
            _ = 3 * (m * q8 ^ e8) := by ring
        have h2 : 40 ≤ m * q8 ^ e8 := by
          have : 100 * 47 ≤ m * q8 ^ e8 := Nat.mul_le_mul (by omega) hqe_ge
          omega
        omega
      have hSm_mul : sigma 1 (q8 ^ e8) * Sm =
          sigma 1 m * sigma 1 (q8 ^ e8) - m * sigma 1 (q8 ^ e8) := by
        rw [hSm_eq, Nat.mul_sub_left_distrib, mul_comm (sigma 1 (q8 ^ e8)) (sigma 1 m),
          mul_comm (sigma 1 (q8 ^ e8)) m]
      rw [hsig_n, hnm, hSm_mul]
      have hle_msig : m * sigma 1 (q8 ^ e8) ≤ sigma 1 m * sigma 1 (q8 ^ e8) := by
        have : m ≤ sigma 1 m := by omega
        exact Nat.mul_le_mul_right _ this
      omega
    obtain ⟨t, ht, hts⟩ := hD'_cov (sigma 1 n - 2 * n) hE_lo hE_hi
    refine pseudoperfect_of_excess_subset ha (fun d hd => ?_) hts
    rw [Nat.mem_properDivisors, hnm]
    exact hD'_prop d (ht hd)
  by_cases he8_ge2 : 2 ≤ e8
  · -- Case 1: e8 ≥ 2 => m * q8^2 < 10^21 => q8 ≤ 77151
    apply hlift
    have hq8sq : m * q8 ^ 2 < 10 ^ 21 := by
      have h1 : q8 ^ 2 ≤ q8 ^ e8 := Nat.pow_le_pow_right hq8.pos he8_ge2
      have h2 : m * q8 ^ 2 ≤ m * q8 ^ e8 := Nat.mul_le_mul_left m h1
      omega
    have hq8_le : q8 ≤ 77154 := by
      by_contra! hgt
      have h1 : 167988546297 * 77155 ^ 2 ≤ m * q8 ^ 2 :=
        Nat.mul_le_mul hm_ge (Nat.pow_le_pow_left (by omega : 77155 ≤ q8) 2)
      have h2 : 10 ^ 21 ≤ 167988546297 * 77155 ^ 2 := by norm_num
      omega
    omega
  · -- Case 2: e8 = 1
    have he8_eq : e8 = 1 := by omega
    set Δ := 2 * m - sigma 1 m
    have hΔ_ge2 : 2 ≤ Δ := by
      obtain ⟨k, hk⟩ := h4sig
      obtain ⟨t, ht⟩ := hm_odd
      omega
    have hab_n : 2 * n < sigma 1 n := by
      unfold Nat.Abundant at ha
      have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
      rw [← sigma_one_apply] at htot; omega
    have hE_eq : sigma 1 n - 2 * n = sigma 1 m - Δ * q8 := by
      rw [hsig_n, he8_eq, sigma_one_prime_pow_one hq8, hnm, he8_eq, pow_one]
      have h1 : sigma 1 m * (q8 + 1) = sigma 1 m * q8 + sigma 1 m := by ring
      have h2mq : 2 * (m * q8) = 2 * m * q8 := by ring
      have h2 : Δ * q8 + sigma 1 m * q8 = 2 * m * q8 := by
        have h3 : Δ + sigma 1 m = 2 * m := by omega
        calc Δ * q8 + sigma 1 m * q8 = (Δ + sigma 1 m) * q8 := by ring
          _ = 2 * m * q8 := by rw [h3]
      omega
    have hΔq_lt : Δ * q8 < sigma 1 m := by
      rw [hsig_n, he8_eq, sigma_one_prime_pow_one hq8, hnm, he8_eq, pow_one] at hab_n
      have h1 : sigma 1 m * (q8 + 1) = sigma 1 m * q8 + sigma 1 m := by ring
      have h2mq : 2 * (m * q8) = 2 * m * q8 := by ring
      have h2 : Δ * q8 + sigma 1 m * q8 = 2 * m * q8 := by
        have h3 : Δ + sigma 1 m = 2 * m := by omega
        calc Δ * q8 + sigma 1 m * q8 = (Δ + sigma 1 m) * q8 := by ring
          _ = 2 * m * q8 := by rw [h3]
      omega
    by_cases hq8_small : q8 < Δ + 40
    · apply hlift
      have hprod_lt : (q8 - 40) * q8 < 2 * m := by
        by_cases hle : q8 ≤ 40
        · simp [Nat.sub_eq_zero_of_le hle]; omega
        · exact lt_of_le_of_lt (Nat.mul_le_mul_right q8 (by omega : q8 - 40 ≤ Δ)) (by omega)
      by_contra! hgt
      have hq8_lb : m / 26 ≤ q8 := by omega
      have h2 : 6000000000 ≤ q8 - 40 := by omega
      have h3 : 6000000000 * (m / 26) ≤ (q8 - 40) * q8 := Nat.mul_le_mul h2 hq8_lb
      omega
    · -- Subcase: Δ + 40 ≤ q8 and e8 = 1
      set E := sigma 1 n - 2 * n
      have hsub_n : m.properDivisors ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp hd
        rw [Nat.mem_properDivisors, hnm, he8_eq, pow_one]
        exact ⟨dvd_mul_of_dvd_left h1 q8, lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right m hq8.pos)⟩
      by_cases hq8_huge : Sm - 40 < q8
      · -- Δ * q8 < 2 * m and q8 > Sm - 40 ≥ (4/5)*m - 40 forces Δ = 2, hence Sm = m - 2 and E ≤ 80!
        have hΔ_eq2 : Δ = 2 := by
          by_contra hne
          have hΔ3 : 3 ≤ Δ := by omega
          have h1 : 3 * (Sm - 40) ≤ Δ * q8 := Nat.mul_le_mul hΔ3 (by omega)
          omega
        have hSm_m2 : Sm = m - 2 := by omega
        have hE_le80 : E ≤ Sm - 20 := by
          have : E = sigma 1 m - 2 * q8 := by rw [hE_eq, hΔ_eq2]
          omega
        obtain ⟨t, ht, hts⟩ := hcov_m E hE_lo hE_le80
        exact pseudoperfect_of_excess_subset ha (ht.trans hsub_n) hts
      · -- q8 ≤ Sm - 40: use m.properDivisors ∪ {q8, m}
        have hE_hi : E ≤ sigma 1 m - 20 := by
          have h94 : 94 ≤ Δ * q8 := le_trans (by decide : 94 ≤ 2 * 47) (Nat.mul_le_mul hΔ_ge2 h47)
          omega
        have hq8_pdiv : q8 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors, hnm, he8_eq, pow_one]
          exact ⟨dvd_mul_left q8 m, lt_mul_of_one_lt_left hq8.pos (by omega)⟩
        have hm_pdiv : m ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors, hnm, he8_eq, pow_one]
          exact ⟨dvd_mul_right m q8, lt_mul_of_one_lt_right hm_pos hq8.one_lt⟩
        have hq8_not : q8 ∉ m.properDivisors := fun hm' => hq8_nd (Nat.mem_properDivisors.mp hm').1
        have hm_not : m ∉ m.properDivisors := fun hm' => (lt_irrefl m) (Nat.mem_properDivisors.mp hm').2
        by_cases h1 : E ≤ Sm - 20
        · obtain ⟨t, ht, hts⟩ := hcov_m E hE_lo h1
          exact pseudoperfect_of_excess_subset ha (ht.trans hsub_n) hts
        · by_cases h2 : E ≤ q8 + Sm - 20
          · obtain ⟨t, ht, hts⟩ := hcov_m (E - q8) (by omega) (by omega)
            have hq8t : q8 ∉ t := fun hm' => hq8_not (ht hm')
            refine pseudoperfect_of_excess_subset ha (t := insert q8 t)
              (Finset.insert_subset hq8_pdiv (ht.trans hsub_n)) ?_
            rw [Finset.sum_insert hq8t, hts]; omega
          · obtain ⟨t, ht, hts⟩ := hcov_m (E - m) (by omega) (by omega)
            have hmt : m ∉ t := fun hm' => hm_not (ht hm')
            refine pseudoperfect_of_excess_subset ha (t := insert m t)
              (Finset.insert_subset hm_pdiv (ht.trans hsub_n)) ?_
            rw [Finset.sum_insert hmt, hts]; omega

private lemma partA_X5_coverage {e0 e1 e2 e3 e4 : ℕ}
    (he0 : 3 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hdef_of_X5 : ∀ d : ℕ, d ∣ 3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 → sigma 1 d < 2 * d) :
    let X5 := 3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4
    Covered X5.properDivisors 20 (∑ d ∈ X5.properDivisors, d - 20) ∧
    2263113 ≤ ∑ d ∈ X5.properDivisors, d ∧
    4 * X5 ≤ 5 * ∑ d ∈ X5.properDivisors, d := by
  intro X5
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp29 : Nat.Prime 29 := by decide
  have hpow_ge : ∀ p e : ℕ, 1 ≤ e → p ≤ p ^ e := fun p e he => Nat.le_self_pow (by omega) p
  have h3_ge : 27 ≤ 3 ^ e0 := show 3 ^ 3 ≤ 3 ^ e0 from Nat.pow_le_pow_right (by decide) he0
  have h11_ge : 11 ≤ 11 ^ e1 := hpow_ge 11 e1 he1
  have h13_ge : 13 ≤ 13 ^ e2 := hpow_ge 13 e2 he2
  have h23_ge : 23 ≤ 23 ^ e3 := hpow_ge 23 e3 he3
  -- Base coverage on M0 = 3^3 * 11 * 13 * 23 * 29
  obtain ⟨hcovM0, hSM0⟩ := baseM0_sound
  have hM0_val : M0 = 2575287 := by decide
  have h5SM0 : 4 * M0 ≤ 5 * ∑ d ∈ M0.properDivisors, d := by omega
  -- Step 1: extend 3^3 to 3^e0
  set m3 := 11 * 13 * 23 * 29
  have hM0_3 : M0 = m3 * 3 ^ 3 := by decide
  have hm3_dvd_X5 : m3 ∣ X5 := by
    dsimp [m3, X5]
    have h1 : 11 ∣ 11 ^ e1 := dvd_pow_self 11 (by omega)
    have h2 : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
    have h3 : 23 ∣ 23 ^ e3 := dvd_pow_self 23 (by omega)
    have h4 : 29 ∣ 29 ^ e4 := dvd_pow_self 29 (by omega)
    exact dvd_mul_of_dvd_right (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h1 h2) h3) h4) _ |> fun h =>
      by rwa [show 3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 =
        3 ^ e0 * (11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4) by ring]
  have hres3 : ∀ r < 3, ∃ t ⊆ m3.divisors, (∑ a ∈ t, a) % 3 = r ∧ ∑ a ∈ t, a ≤ 11 :=
    checkResList_sound res3_ok (by decide) (fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> decide)
  obtain ⟨hcov1, hS1_ge, h5S1⟩ := properDivisors_extend_pow_from hp3 (by decide) (by decide : 0 < m3)
    (by decide : ¬ 3 ∣ m3) (by decide : 1 ≤ 3) (hdef_of_X5 m3 hm3_dvd_X5) (by decide)
    hres3 (by rw [← hM0_3]; exact hcovM0) (by rw [← hM0_3, hSM0]; omega) (by rw [← hM0_3]; exact h5SM0) e0 he0
  rw [← hM0_3, hSM0] at hS1_ge
  -- Step 2: extend 11^1 to 11^e1
  set m11 := 3 ^ e0 * 13 * 23 * 29
  have hX1_eq : m3 * 3 ^ e0 = m11 * 11 ^ 1 := by dsimp [m3, m11]; ring
  have hm11_pos : 0 < m11 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e0) (by decide)) (by decide)) (by decide)
  have hm11_ge : 27 * 13 * 23 * 29 ≤ m11 :=
    Nat.mul_le_mul_right 29 (Nat.mul_le_mul_right 23 (Nat.mul_le_mul_right 13 h3_ge))
  have hm11_nd : ¬ 11 ∣ m11 := by
    dsimp [m11]
    have hc : Nat.Coprime 11 (3 ^ e0 * 13 * 23 * 29) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        ((Nat.coprime_primes hp11 hp3).mpr (by decide) |>.pow_right e0)
        (by decide)) (by decide)) (by decide)
    exact (hp11.coprime_iff_not_dvd).mp hc
  have hm11_dvd_X5 : m11 ∣ X5 := by
    dsimp [m11, X5]
    have h2 : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
    have h3 : 23 ∣ 23 ^ e3 := dvd_pow_self 23 (by omega)
    have h4 : 29 ∣ 29 ^ e4 := dvd_pow_self 29 (by omega)
    obtain ⟨a2, ha2⟩ := h2; obtain ⟨a3, ha3⟩ := h3; obtain ⟨a4, ha4⟩ := h4
    exact ⟨11 ^ e1 * a2 * a3 * a4, by rw [ha2, ha3, ha4]; ring⟩
  have hres11 : ∀ r < 11, ∃ t ⊆ m11.divisors, (∑ a ∈ t, a) % 11 = r ∧ ∑ a ∈ t, a ≤ 40 :=
    checkResList_sound res11_ok hm11_pos (fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      have h27 : 27 ∣ 3 ^ e0 := pow_dvd_pow 3 he0
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact one_dvd _
      · exact ((by decide : 3 ∣ 27).trans h27).trans ⟨13 * 23 * 29, by dsimp [m11]; ring⟩
      · exact ((by decide : 9 ∣ 27).trans h27).trans ⟨13 * 23 * 29, by dsimp [m11]; ring⟩
      · exact ⟨3 ^ e0 * 23 * 29, by dsimp [m11]; ring⟩
      · exact h27.trans ⟨13 * 23 * 29, by dsimp [m11]; ring⟩)
  obtain ⟨hcov2, hS2_ge, h5S2⟩ := properDivisors_extend_pow_from hp11 (by decide) hm11_pos
    hm11_nd (by decide : 1 ≤ 1) (hdef_of_X5 m11 hm11_dvd_X5) (by omega)
    hres11 (hX1_eq ▸ hcov1) (by rw [← hX1_eq]; omega) (hX1_eq ▸ h5S1) e1 he1
  have hS2_ge0 : 2263113 ≤ ∑ d ∈ (m11 * 11 ^ e1).properDivisors, d := by rw [← hX1_eq] at hS2_ge; omega
  -- Step 3: extend 13^1 to 13^e2
  set m13 := 3 ^ e0 * 11 ^ e1 * 23 * 29
  have hX2_eq : m11 * 11 ^ e1 = m13 * 13 ^ 1 := by dsimp [m11, m13]; ring
  have hm13_pos : 0 < m13 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e0) (pow_pos (by decide) e1)) (by decide)) (by decide)
  have hm13_ge : 27 * 11 * 23 * 29 ≤ m13 :=
    Nat.mul_le_mul_right 29 (Nat.mul_le_mul_right 23 (Nat.mul_le_mul h3_ge h11_ge))
  have hm13_nd : ¬ 13 ∣ m13 := by
    dsimp [m13]
    have hc : Nat.Coprime 13 (3 ^ e0 * 11 ^ e1 * 23 * 29) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        ((Nat.coprime_primes hp13 hp3).mpr (by decide) |>.pow_right e0)
        ((Nat.coprime_primes hp13 hp11).mpr (by decide) |>.pow_right e1))
        (by decide)) (by decide)
    exact (hp13.coprime_iff_not_dvd).mp hc
  have hm13_dvd_X5 : m13 ∣ X5 := by
    dsimp [m13, X5]
    obtain ⟨a3, ha3⟩ := (show 23 ∣ 23 ^ e3 from dvd_pow_self 23 (by omega))
    obtain ⟨a4, ha4⟩ := (show 29 ∣ 29 ^ e4 from dvd_pow_self 29 (by omega))
    exact ⟨13 ^ e2 * a3 * a4, by rw [ha3, ha4]; ring⟩
  have hres13 : ∀ r < 13, ∃ t ⊆ m13.divisors, (∑ a ∈ t, a) % 13 = r ∧ ∑ a ∈ t, a ≤ 32 :=
    checkResList_sound res13_ok hm13_pos (fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      have h27 : 27 ∣ 3 ^ e0 := pow_dvd_pow 3 he0
      have h11d : 11 ∣ 11 ^ e1 := dvd_pow_self 11 (by omega)
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_dvd _
      · exact ((by decide : 3 ∣ 27).trans h27).trans ⟨11 ^ e1 * 23 * 29, by dsimp [m13]; ring⟩
      · exact ((by decide : 9 ∣ 27).trans h27).trans ⟨11 ^ e1 * 23 * 29, by dsimp [m13]; ring⟩
      · exact h11d.trans ⟨3 ^ e0 * 23 * 29, by dsimp [m13]; ring⟩
      · exact ⟨3 ^ e0 * 11 ^ e1 * 29, by dsimp [m13]; ring⟩
      · exact h27.trans ⟨11 ^ e1 * 23 * 29, by dsimp [m13]; ring⟩
      · exact ⟨3 ^ e0 * 11 ^ e1 * 23, by dsimp [m13]; ring⟩)
  obtain ⟨hcov3, hS3_ge, h5S3⟩ := properDivisors_extend_pow_from hp13 (by decide) hm13_pos
    hm13_nd (by decide : 1 ≤ 1) (hdef_of_X5 m13 hm13_dvd_X5) (by omega)
    hres13 (hX2_eq ▸ hcov2) (by rw [← hX2_eq]; omega) (hX2_eq ▸ h5S2) e2 he2
  have hS3_ge0 : 2263113 ≤ ∑ d ∈ (m13 * 13 ^ e2).properDivisors, d := by rw [← hX2_eq] at hS3_ge; omega
  -- Step 4: extend 23^1 to 23^e3
  set m23 := 3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 29
  have hX3_eq : m13 * 13 ^ e2 = m23 * 23 ^ 1 := by dsimp [m13, m23]; ring
  have hm23_pos : 0 < m23 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e0) (pow_pos (by decide) e1)) (pow_pos (by decide) e2)) (by decide)
  have hm23_ge : 27 * 11 * 13 * 29 ≤ m23 :=
    Nat.mul_le_mul_right 29 (Nat.mul_le_mul (Nat.mul_le_mul h3_ge h11_ge) h13_ge)
  have hm23_nd : ¬ 23 ∣ m23 := by
    dsimp [m23]
    have hc : Nat.Coprime 23 (3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 29) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        ((Nat.coprime_primes hp23 hp3).mpr (by decide) |>.pow_right e0)
        ((Nat.coprime_primes hp23 hp11).mpr (by decide) |>.pow_right e1))
        ((Nat.coprime_primes hp23 hp13).mpr (by decide) |>.pow_right e2))
        (by decide)
    exact (hp23.coprime_iff_not_dvd).mp hc
  have hm23_dvd_X5 : m23 ∣ X5 := by
    dsimp [m23, X5]
    obtain ⟨a4, ha4⟩ := (show 29 ∣ 29 ^ e4 from dvd_pow_self 29 (by omega))
    exact ⟨23 ^ e3 * a4, by rw [ha4]; ring⟩
  have hres23 : ∀ r < 23, ∃ t ⊆ m23.divisors, (∑ a ∈ t, a) % 23 = r ∧ ∑ a ∈ t, a ≤ 42 :=
    checkResList_sound res23_ok hm23_pos (fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      have h27 : 27 ∣ 3 ^ e0 := pow_dvd_pow 3 he0
      have h11d : 11 ∣ 11 ^ e1 := dvd_pow_self 11 (by omega)
      have h13d : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_dvd _
      · exact ((by decide : 3 ∣ 27).trans h27).trans ⟨11 ^ e1 * 13 ^ e2 * 29, by dsimp [m23]; ring⟩
      · exact ((by decide : 9 ∣ 27).trans h27).trans ⟨11 ^ e1 * 13 ^ e2 * 29, by dsimp [m23]; ring⟩
      · exact h11d.trans ⟨3 ^ e0 * 13 ^ e2 * 29, by dsimp [m23]; ring⟩
      · exact h13d.trans ⟨3 ^ e0 * 11 ^ e1 * 29, by dsimp [m23]; ring⟩
      · exact h27.trans ⟨11 ^ e1 * 13 ^ e2 * 29, by dsimp [m23]; ring⟩
      · exact ⟨3 ^ e0 * 11 ^ e1 * 13 ^ e2, by dsimp [m23]; ring⟩)
  obtain ⟨hcov4, hS4_ge, h5S4⟩ := properDivisors_extend_pow_from hp23 (by decide) hm23_pos
    hm23_nd (by decide : 1 ≤ 1) (hdef_of_X5 m23 hm23_dvd_X5) (by omega)
    hres23 (hX3_eq ▸ hcov3) (by rw [← hX3_eq]; omega) (hX3_eq ▸ h5S3) e3 he3
  have hS4_ge0 : 2263113 ≤ ∑ d ∈ (m23 * 23 ^ e3).properDivisors, d := by rw [← hX3_eq] at hS4_ge; omega
  -- Step 5: extend 29^1 to 29^e4
  set m29 := 3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3
  have hX4_eq : m23 * 23 ^ e3 = m29 * 29 ^ 1 := by dsimp [m23, m29]; ring
  have hm29_pos : 0 < m29 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e0) (pow_pos (by decide) e1)) (pow_pos (by decide) e2)) (pow_pos (by decide) e3)
  have hm29_ge : 27 * 11 * 13 * 23 ≤ m29 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3_ge h11_ge) h13_ge) h23_ge
  have hm29_nd : ¬ 29 ∣ m29 := by
    dsimp [m29]
    have hc : Nat.Coprime 29 (3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        ((Nat.coprime_primes hp29 hp3).mpr (by decide) |>.pow_right e0)
        ((Nat.coprime_primes hp29 hp11).mpr (by decide) |>.pow_right e1))
        ((Nat.coprime_primes hp29 hp13).mpr (by decide) |>.pow_right e2))
        ((Nat.coprime_primes hp29 hp23).mpr (by decide) |>.pow_right e3)
    exact (hp29.coprime_iff_not_dvd).mp hc
  have hm29_dvd_X5 : m29 ∣ X5 := ⟨29 ^ e4, rfl⟩
  have hres29 : ∀ r < 29, ∃ t ⊆ m29.divisors, (∑ a ∈ t, a) % 29 = r ∧ ∑ a ∈ t, a ≤ 48 :=
    checkResList_sound res29_ok hm29_pos (fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      have h27 : 27 ∣ 3 ^ e0 := pow_dvd_pow 3 he0
      have h11d : 11 ∣ 11 ^ e1 := dvd_pow_self 11 (by omega)
      have h13d : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
      have h23d : 23 ∣ 23 ^ e3 := dvd_pow_self 23 (by omega)
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_dvd _
      · exact ((by decide : 3 ∣ 27).trans h27).trans ⟨11 ^ e1 * 13 ^ e2 * 23 ^ e3, by dsimp [m29]; ring⟩
      · exact ((by decide : 9 ∣ 27).trans h27).trans ⟨11 ^ e1 * 13 ^ e2 * 23 ^ e3, by dsimp [m29]; ring⟩
      · exact h11d.trans ⟨3 ^ e0 * 13 ^ e2 * 23 ^ e3, by dsimp [m29]; ring⟩
      · exact h13d.trans ⟨3 ^ e0 * 11 ^ e1 * 23 ^ e3, by dsimp [m29]; ring⟩
      · exact h23d.trans ⟨3 ^ e0 * 11 ^ e1 * 13 ^ e2, by dsimp [m29]; ring⟩
      · exact h27.trans ⟨11 ^ e1 * 13 ^ e2 * 23 ^ e3, by dsimp [m29]; ring⟩
      · exact (mul_dvd_mul ((by decide : 3 ∣ 27).trans h27) h11d).trans
          ⟨13 ^ e2 * 23 ^ e3, by dsimp [m29]; ring⟩)
  obtain ⟨hcovX5, hSX5_ge, h5SX5⟩ := properDivisors_extend_pow_from hp29 (by decide) hm29_pos
    hm29_nd (by decide : 1 ≤ 1) (hdef_of_X5 m29 hm29_dvd_X5) (by omega)
    hres29 (hX4_eq ▸ hcov4) (by rw [← hX4_eq]; omega) (hX4_eq ▸ h5S4) e4 he4
  have hX5_eq : m29 * 29 ^ e4 = X5 := rfl
  rw [hX5_eq] at hcovX5 hSX5_ge h5SX5
  have hSX5_ge0 : 2263113 ≤ ∑ d ∈ X5.properDivisors, d := by rw [← hX4_eq] at hSX5_ge; omega
  exact ⟨hcovX5, hSX5_ge0, h5SX5⟩

private lemma partA_large_excess {n q5 q6 q7 q8 e0 e1 e2 e3 e4 e5 e6 e7 e8 : ℕ}
    (hn : n < 10 ^ 21) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he0 : 3 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hq5 : q5.Prime) (hq6 : q6.Prime) (hq7 : q7.Prime) (hq8 : q8.Prime)
    (h37 : 37 ≤ q5) (h41 : 41 ≤ q6) (h43 : 43 ≤ q7) (h47 : 47 ≤ q8)
    (h56 : q5 < q6) (h67 : q6 < q7) (h78 : q7 < q8)
    (hn_eq : n = 3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 *
      q5 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8)
    (hE20 : 20 ≤ sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp29 : Nat.Prime 29 := by decide
  have hdef_of_dvd_lt : ∀ d : ℕ, d ∣ n → d < n → sigma 1 d < 2 * d := fun d hd hlt => by
    have h := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
    unfold Nat.Deficient at h
    have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
    rw [← sigma_one_apply] at htot; omega
  have hpow_ge : ∀ p e : ℕ, 1 ≤ e → p ≤ p ^ e := fun p e he => Nat.le_self_pow (by omega) p
  have hq5_ge : 37 ≤ q5 ^ e5 := h37.trans (hpow_ge q5 e5 he5)
  have hq6_ge : 41 ≤ q6 ^ e6 := h41.trans (hpow_ge q6 e6 he6)
  have hq7_ge : 43 ≤ q7 ^ e7 := h43.trans (hpow_ge q7 e7 he7)
  have hq8_ge : 47 ≤ q8 ^ e8 := h47.trans (hpow_ge q8 e8 he8)
  have h3_ge : 27 ≤ 3 ^ e0 := show 3 ^ 3 ≤ 3 ^ e0 from Nat.pow_le_pow_right (by decide) he0
  have h11_ge : 11 ≤ 11 ^ e1 := hpow_ge 11 e1 he1
  have h13_ge : 13 ≤ 13 ^ e2 := hpow_ge 13 e2 he2
  have h23_ge : 23 ≤ 23 ^ e3 := hpow_ge 23 e3 he3
  have h29_ge : 29 ≤ 29 ^ e4 := hpow_ge 29 e4 he4
  set X5 := 3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4
  have hX5_pos : 0 < X5 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (by decide) e0) (pow_pos (by decide) e1))
      (pow_pos (by decide) e2)) (pow_pos (by decide) e3)) (pow_pos (by decide) e4)
  have hX5_dvd_n : X5 ∣ n := by rw [hn_eq]; exact ⟨q5 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8, by ring⟩
  have hX5_lt_n : X5 < n := by
    have htail : 2 ≤ q5 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8 :=
      le_trans (by decide : 2 ≤ 37 * 41 * 43 * 47)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq5_ge hq6_ge) hq7_ge) hq8_ge)
    have h1 : n = X5 * (q5 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8) := by rw [hn_eq]; dsimp [X5]; ring
    rw [h1]
    exact lt_mul_of_one_lt_right hX5_pos (by omega)
  have hdef_of_X5 : ∀ d : ℕ, d ∣ X5 → sigma 1 d < 2 * d := fun d hd =>
    hdef_of_dvd_lt d (hd.trans hX5_dvd_n) (lt_of_le_of_lt (Nat.le_of_dvd hX5_pos hd) hX5_lt_n)
  obtain ⟨hcovX5, hSX5_ge0, h5SX5⟩ := partA_X5_coverage he0 he1 he2 he3 he4 hdef_of_X5
  have hM0_val : M0 = 2575287 := by decide
  have hX5_ge_M0 : M0 ≤ X5 := by
    rw [hM0_val]
    have h1 : 27 * 11 * 13 * 23 * 29 ≤ 3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3_ge h11_ge) h13_ge) h23_ge) h29_ge
    exact le_trans (by norm_num) h1
  -- Step 6: Lift through q5^e5, q6^e6, q7^e7 via covered_mul_prime_pow
  have hq5_nd : ¬ q5 ∣ X5 := by
    have hc : q5.Coprime X5 :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        ((Nat.coprime_primes hq5 hp3).mpr (by omega) |>.pow_right e0)
        ((Nat.coprime_primes hq5 hp11).mpr (by omega) |>.pow_right e1))
        ((Nat.coprime_primes hq5 hp13).mpr (by omega) |>.pow_right e2))
        ((Nat.coprime_primes hq5 hp23).mpr (by omega) |>.pow_right e3))
        ((Nat.coprime_primes hq5 hp29).mpr (by omega) |>.pow_right e4)
    exact (hq5.coprime_iff_not_dvd).mp hc
  have hq5_step : (q5 + 2) * 20 ≤ ∑ d ∈ X5.properDivisors, d + 1 := by
    have hq5_le : q5 ≤ 4439 := by
      by_contra! hgt
      have h1 : q5 ^ 4 ≤ q5 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8 := by
        have ha1 : q5 ≤ q5 ^ e5 := hpow_ge q5 e5 he5
        have ha2 : q5 ≤ q6 ^ e6 := (le_of_lt h56).trans (hpow_ge q6 e6 he6)
        have ha3 : q5 ≤ q7 ^ e7 := (le_of_lt (h56.trans h67)).trans (hpow_ge q7 e7 he7)
        have ha4 : q5 ≤ q8 ^ e8 := (le_of_lt ((h56.trans h67).trans h78)).trans (hpow_ge q8 e8 he8)
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha1 ha2) ha3) ha4
        simpa [pow_succ, mul_assoc] using hmul
      have h2 : M0 * 4440 ^ 4 ≤ n := by
        rw [hn_eq]
        have h3 := Nat.mul_le_mul hX5_ge_M0 ((Nat.pow_le_pow_left hgt 4).trans h1)
        simpa [X5, mul_assoc] using h3
      have hnum : 10 ^ 21 ≤ M0 * 4440 ^ 4 := by norm_num [M0]
      omega
    exact le_trans (by clear *- hq5_le; omega) (Nat.add_le_add_right hSX5_ge0 1)
  obtain ⟨D5, hD5_prop, hD5_sum, hD5_cov⟩ :=
    covered_mul_prime_pow hq5 hq5_nd he5 (by decide : 1 ≤ 20)
      (fun d hd => Nat.mem_properDivisors.mp hd) rfl hcovX5 hq5_step
  have hS5_ge : 38 * 2263113 ≤ sigma 1 (q5 ^ e5) * ∑ d ∈ X5.properDivisors, d :=
    Nat.mul_le_mul (le_trans (by omega : 38 ≤ q5 + 1) (sigma_prime_pow_ge_succ hq5 he5)) hSX5_ge0
  have h5S5 : 4 * (X5 * q5 ^ e5) ≤ 5 * (sigma 1 (q5 ^ e5) * ∑ d ∈ X5.properDivisors, d) := by
    have h1 := Nat.mul_le_mul (sigma_prime_pow_ge_self hq5 e5) h5SX5
    calc 4 * (X5 * q5 ^ e5) = q5 ^ e5 * (4 * X5) := by ring
      _ ≤ sigma 1 (q5 ^ e5) * (5 * ∑ d ∈ X5.properDivisors, d) := h1
      _ = 5 * (sigma 1 (q5 ^ e5) * ∑ d ∈ X5.properDivisors, d) := by ring
  have hq6_nd : ¬ q6 ∣ X5 * q5 ^ e5 := by
    have hc : q6.Coprime (X5 * q5 ^ e5) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          ((Nat.coprime_primes hq6 hp3).mpr (by omega) |>.pow_right e0)
          ((Nat.coprime_primes hq6 hp11).mpr (by omega) |>.pow_right e1))
        ((Nat.coprime_primes hq6 hp13).mpr (by omega) |>.pow_right e2))
        ((Nat.coprime_primes hq6 hp23).mpr (by omega) |>.pow_right e3))
        ((Nat.coprime_primes hq6 hp29).mpr (by omega) |>.pow_right e4))
        ((Nat.coprime_primes hq6 hq5).mpr (by omega) |>.pow_right e5)
    exact (hq6.coprime_iff_not_dvd).mp hc
  have hq6_step : (q6 + 2) * 20 ≤ sigma 1 (q5 ^ e5) * ∑ d ∈ X5.properDivisors, d + 1 := by
    have hq6_le : q6 ≤ 21893 := by
      by_contra! hgt
      have h1 : q6 ^ 3 ≤ q6 ^ e6 * q7 ^ e7 * q8 ^ e8 := by
        have ha2 : q6 ≤ q6 ^ e6 := hpow_ge q6 e6 he6
        have ha3 : q6 ≤ q7 ^ e7 := (le_of_lt h67).trans (hpow_ge q7 e7 he7)
        have ha4 : q6 ≤ q8 ^ e8 := (le_of_lt (h67.trans h78)).trans (hpow_ge q8 e8 he8)
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul ha2 ha3) ha4
        simpa [pow_succ, mul_assoc] using hmul
      have h2 : M0 * 37 * 21894 ^ 3 ≤ n := by
        rw [hn_eq]
        have h3 := Nat.mul_le_mul (Nat.mul_le_mul hX5_ge_M0 hq5_ge) ((Nat.pow_le_pow_left hgt 3).trans h1)
        simpa [X5, mul_assoc] using h3
      have hnum : 10 ^ 21 ≤ M0 * 37 * 21894 ^ 3 := by norm_num [M0]
      omega
    exact le_trans (by clear *- hq6_le; omega) (Nat.add_le_add_right hS5_ge 1)
  obtain ⟨D6, hD6_prop, hD6_sum, hD6_cov⟩ :=
    covered_mul_prime_pow hq6 hq6_nd he6 (by decide : 1 ≤ 20) hD5_prop hD5_sum hD5_cov hq6_step
  set S5 := sigma 1 (q5 ^ e5) * ∑ d ∈ X5.properDivisors, d
  set S6 := sigma 1 (q6 ^ e6) * S5
  have hS6_ge : 42 * (38 * 2263113) ≤ S6 :=
    Nat.mul_le_mul (le_trans (by omega : 42 ≤ q6 + 1) (sigma_prime_pow_ge_succ hq6 he6)) hS5_ge
  have h5S6 : 4 * (X5 * q5 ^ e5 * q6 ^ e6) ≤ 5 * S6 := by
    have h1 := Nat.mul_le_mul (sigma_prime_pow_ge_self hq6 e6) h5S5
    calc 4 * (X5 * q5 ^ e5 * q6 ^ e6) = q6 ^ e6 * (4 * (X5 * q5 ^ e5)) := by ring
      _ ≤ sigma 1 (q6 ^ e6) * (5 * S5) := h1
      _ = 5 * S6 := by dsimp [S6]; ring
  have hq7_nd : ¬ q7 ∣ X5 * q5 ^ e5 * q6 ^ e6 := by
    have hc : q7.Coprime (X5 * q5 ^ e5 * q6 ^ e6) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (Nat.Coprime.mul_right
          ((Nat.coprime_primes hq7 hp3).mpr (by omega) |>.pow_right e0)
          ((Nat.coprime_primes hq7 hp11).mpr (by omega) |>.pow_right e1))
        ((Nat.coprime_primes hq7 hp13).mpr (by omega) |>.pow_right e2))
        ((Nat.coprime_primes hq7 hp23).mpr (by omega) |>.pow_right e3))
        ((Nat.coprime_primes hq7 hp29).mpr (by omega) |>.pow_right e4))
        ((Nat.coprime_primes hq7 hq5).mpr (by omega) |>.pow_right e5))
        ((Nat.coprime_primes hq7 hq6).mpr (by omega) |>.pow_right e6)
    exact (hq7.coprime_iff_not_dvd).mp hc
  have hq7_step : (q7 + 2) * 20 ≤ S6 + 1 := by
    have hq7_le : q7 ≤ 505934 := by
      by_contra! hgt
      have h1 : q7 ^ 2 ≤ q7 ^ e7 * q8 ^ e8 := by
        have ha3 : q7 ≤ q7 ^ e7 := hpow_ge q7 e7 he7
        have ha4 : q7 ≤ q8 ^ e8 := (le_of_lt h78).trans (hpow_ge q8 e8 he8)
        have hmul := Nat.mul_le_mul ha3 ha4
        simpa [pow_succ, mul_assoc] using hmul
      have h2 : M0 * 37 * 41 * 505935 ^ 2 ≤ n := by
        rw [hn_eq]
        have h3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hX5_ge_M0 hq5_ge) hq6_ge)
          ((Nat.pow_le_pow_left hgt 2).trans h1)
        simpa [X5, mul_assoc] using h3
      have hnum : 10 ^ 21 ≤ M0 * 37 * 41 * 505935 ^ 2 := by norm_num [M0]
      omega
    exact le_trans (by clear *- hq7_le; omega) (Nat.add_le_add_right hS6_ge 1)
  obtain ⟨D7, hD7_prop, hD7_sum, hD7_cov⟩ :=
    covered_mul_prime_pow hq7 hq7_nd he7 (by decide : 1 ≤ 20) hD6_prop hD6_sum hD6_cov hq7_step
  set m := X5 * q5 ^ e5 * q6 ^ e6 * q7 ^ e7
  set S7 := sigma 1 (q7 ^ e7) * S6
  have h5S7 : 4 * m ≤ 5 * S7 := by
    have h1 := Nat.mul_le_mul (sigma_prime_pow_ge_self hq7 e7) h5S6
    calc 4 * m = q7 ^ e7 * (4 * (X5 * q5 ^ e5 * q6 ^ e6)) := by dsimp [m]; ring
      _ ≤ sigma 1 (q7 ^ e7) * (5 * S6) := h1
      _ = 5 * S7 := by dsimp [S7]; ring
  have hm_ge : 167988546297 ≤ m := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hX5_ge_M0 hq5_ge) hq6_ge) hq7_ge
    exact le_trans (by norm_num [M0] : 167988546297 ≤ M0 * 37 * 41 * 43) h1
  have hm_odd : Odd m :=
    Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul
      (odd_pow_of_prime_ge3 hp3 (by decide)) (odd_pow_of_prime_ge3 hp11 (by decide)))
      (odd_pow_of_prime_ge3 hp13 (by decide))) (odd_pow_of_prime_ge3 hp23 (by decide)))
      (odd_pow_of_prime_ge3 hp29 (by decide))) (odd_pow_of_prime_ge3 hq5 (by omega)))
      (odd_pow_of_prime_ge3 hq6 (by omega))) (odd_pow_of_prime_ge3 hq7 (by omega))
  -- Step 7: Complete D7 to m.properDivisors
  have hD7_sub : D7 ⊆ m.properDivisors := fun d hd => Nat.mem_properDivisors.mpr (hD7_prop d hd)
  have hcov_m : Covered m.properDivisors 20 (∑ d ∈ m.properDivisors, d - 20) :=
    covered_extend_subset hD7_sub hD7_sum hD7_cov (by omega) fun b hb => by
      have hbm := Nat.mem_properDivisors.mp (Finset.sdiff_subset hb)
      obtain ⟨k, hk⟩ := hbm.1
      have hk_ge3 : 3 ≤ k := by
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> simp at hk <;> omega
        by_contra hlt
        have hk_eq2 : k = 2 := by omega
        subst hk_eq2
        obtain ⟨t, ht⟩ := hm_odd
        omega
      have hb_le : 3 * b ≤ m := by rw [hk, mul_comm b k]; exact Nat.mul_le_mul_right b hk_ge3
      omega
  have h5Sm : 4 * m ≤ 5 * ∑ d ∈ m.properDivisors, d := by
    have hle : S7 ≤ ∑ d ∈ m.properDivisors, d := by
      rw [← hD7_sum]; exact Finset.sum_le_sum_of_subset hD7_sub
    omega
  -- Step 8: Finish at q8
  have hnm : n = m * q8 ^ e8 := hn_eq
  have hm_lt_47 : m * 47 < 10 ^ 21 := by
    have h1 : m * 47 ≤ m * q8 ^ e8 := Nat.mul_le_mul_left m hq8_ge
    omega
  have h4sig : 4 ∣ sigma 1 m :=
    four_dvd_sigma_m hm_lt_47 he0 he1 he2 he3 he4 he5 he6 he7 hq5 hq6 hq7 h37 h41 h43 h56 h67 rfl
  have hm_def : m.Deficient := hprim m (Nat.mem_properDivisors.mpr
    ⟨⟨q8 ^ e8, hnm⟩, by rw [hnm]; exact lt_mul_of_one_lt_right (by omega) (by omega)⟩)
  have hq8_nd : ¬ q8 ∣ m := by
    have hc : q8.Coprime m :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
          ((Nat.coprime_primes hq8 hp3).mpr (by omega) |>.pow_right e0)
          ((Nat.coprime_primes hq8 hp11).mpr (by omega) |>.pow_right e1))
        ((Nat.coprime_primes hq8 hp13).mpr (by omega) |>.pow_right e2))
        ((Nat.coprime_primes hq8 hp23).mpr (by omega) |>.pow_right e3))
        ((Nat.coprime_primes hq8 hp29).mpr (by omega) |>.pow_right e4))
        ((Nat.coprime_primes hq8 hq5).mpr (by omega) |>.pow_right e5))
        ((Nat.coprime_primes hq8 hq6).mpr (by omega) |>.pow_right e6))
        ((Nat.coprime_primes hq8 hq7).mpr (by omega) |>.pow_right e7)
    exact (hq8.coprime_iff_not_dvd).mp hc
  exact finish_at_q8 hn ha hm_def hnm hq8 h47 hq8_nd he8 hm_ge h4sig hm_odd h5Sm hE20 hcov_m

/- ### Section 5: Part B (E < 20 => E ∈ {2, 6, 18}) wheel-pruned search & soundness -/

private def BOUND : ℕ := 10 ^ 21

private def wheel7 (q : ℕ) : Bool :=
  q % 7 != 0 && q % 11 != 0 && q % 13 != 0 && q % 17 != 0 && q % 19 != 0 &&
  q % 23 != 0 && q % 29 != 0 && q % 31 != 0

private lemma wheel7_of_prime {q : ℕ} (hq : q.Prime) (h37 : 37 ≤ q) : wheel7 q = true := by
  have hnd : ∀ d : ℕ, 2 ≤ d → d < q → q % d ≠ 0 := fun d hd hlt h0 => by
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
  unfold wheel7
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨hnd 7 (by omega) (by omega), hnd 11 (by omega) (by omega)⟩,
    hnd 13 (by omega) (by omega)⟩, hnd 17 (by omega) (by omega)⟩,
    hnd 19 (by omega) (by omega)⟩, hnd 23 (by omega) (by omega)⟩,
    hnd 29 (by omega) (by omega)⟩, hnd 31 (by omega) (by omega)⟩

private lemma mod30_of_prime {q : ℕ} (hq : q.Prime) (h37 : 37 ≤ q) :
    q % 30 = 1 ∨ q % 30 = 7 ∨ q % 30 = 11 ∨ q % 30 = 13 ∨
    q % 30 = 17 ∨ q % 30 = 19 ∨ q % 30 = 23 ∨ q % 30 = 29 := by
  have hnd : ∀ d : ℕ, 2 ≤ d → d < q → ¬ d ∣ q := fun d hd hlt hdvd => by
    rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
  have h2 : q % 2 ≠ 0 := fun h => hnd 2 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  have h3 : q % 3 ≠ 0 := fun h => hnd 3 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  have h5 : q % 5 ≠ 0 := fun h => hnd 5 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  have hr2 : (q % 30) % 2 ≠ 0 := by omega
  have hr3 : (q % 30) % 3 ≠ 0 := by omega
  have hr5 : (q % 30) % 5 ≠ 0 := by omega
  have hlt30 : q % 30 < 30 := Nat.mod_lt q (by decide)
  set r := q % 30
  interval_cases r <;> simp_all

private def wheel (q : ℕ) : Bool :=
  q % 2 != 0 && q % 3 != 0 && q % 5 != 0 && wheel7 q

private lemma wheel_of_prime {q : ℕ} (hq : q.Prime) (h37 : 37 ≤ q) : wheel q = true := by
  have hnd : ∀ d : ℕ, 2 ≤ d → d < q → q % d ≠ 0 := fun d hd hlt h0 => by
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
  unfold wheel
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨hnd 2 (by omega) (by omega), hnd 3 (by omega) (by omega)⟩,
    hnd 5 (by omega) (by omega)⟩, wheel7_of_prime hq h37⟩

private def noDivBy (x : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => (x % p != 0) && noDivBy x ps

private lemma noDivBy_of_forall {x : ℕ} : ∀ {ps : List ℕ},
    (∀ p ∈ ps, ¬ p ∣ x) → noDivBy x ps = true
  | [], _ => rfl
  | p :: ps, h => by
    simp only [noDivBy, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨fun h0 => h p (by simp) (Nat.dvd_of_mod_eq_zero h0),
      noDivBy_of_forall fun q hq => h q (by simp [hq])⟩

private def checkLeafE1 (prodN sigN minQ E : ℕ) (used : List ℕ) : Bool :=
  let delta := 2 * prodN - sigN
  if sigN ≤ E then true
  else if (sigN - E) % delta != 0 then true
  else
    let q := (sigN - E) / delta
    if q < minQ || BOUND ≤ prodN * q || !wheel q || sigN % q == 0 then true
    else if (sigN * (q + 1)) % 27 == 0 then true
    else !noDivBy (q + 1) used

private def checkLeafE2Loop (prodN sigN q : ℕ) (used : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    if BOUND ≤ prodN * pe then true
    else
      let bad :=
        (sigN * sp) % 27 != 0 &&
        noDivBy sp used &&
        2 * (prodN * pe) < sigN * sp &&
        sigN * sp < 2 * (prodN * pe) + 20
      if bad then false
      else checkLeafE2Loop prodN sigN q used fuel (pe * q) (sp * q + 1)

private def checkLeaf (prodN sigN minQ : ℕ) (used : List ℕ) : Bool :=
  if 2 * prodN ≤ sigN then true
  else
    let delta := 2 * prodN - sigN
    let ok1 :=
      (if sigN % 3 == 0 then true else checkLeafE1 prodN sigN minQ 2 used) &&
      (if sigN % 9 == 0 then true else checkLeafE1 prodN sigN minQ 6 used) &&
      checkLeafE1 prodN sigN minQ 18 used
    if !ok1 then false
    else
      let q := sigN / delta + 1
      if q < minQ || BOUND ≤ prodN * (q * q) || !wheel q || sigN % q == 0 then true
      else checkLeafE2Loop prodN sigN q used 12 (q * q) (q * q + q + 1)

private def checkTailLoopE (cont : ℕ → ℕ → ℕ → List ℕ → Bool)
    (r prodN sigN q : ℕ) (used : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    if BOUND ≤ prodN * pe * ((q + 2) ^ r) then true
    else
      let nProd := prodN * pe
      let nSig := sigN * sp
      let okThis :=
        if nSig % 27 != 0 && noDivBy sp used && nSig < 2 * nProd then
          cont nProd nSig (q + 2) (q :: used)
        else true
      if okThis then checkTailLoopE cont r prodN sigN q used fuel (pe * q) (sp * q + 1)
      else false

private def checkCandQ (cont : ℕ → ℕ → ℕ → List ℕ → Bool)
    (r prodN sigN minQ q : ℕ) (used : List ℕ) : Bool :=
  if q < minQ then true
  else if wheel7 q && sigN % q != 0 then
    checkTailLoopE cont r prodN sigN q used 15 q (q + 1)
  else true

private def checkTailLoop30 (cont : ℕ → ℕ → ℕ → List ℕ → Bool)
    (r prodN sigN minQ : ℕ) (sig9 : Bool) (used : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, base =>
    let q0 := base + 1
    if sigN * (q0 ^ (r + 1)) ≤ 2 * prodN * ((q0 - 1) ^ (r + 1)) then true
    else if BOUND ≤ prodN * (q0 ^ (r + 1)) then true
    else
      let okMod1 :=
        checkCandQ cont r prodN sigN minQ (base + 1) used &&
        checkCandQ cont r prodN sigN minQ (base + 7) used &&
        checkCandQ cont r prodN sigN minQ (base + 13) used &&
        checkCandQ cont r prodN sigN minQ (base + 19) used
      if !okMod1 then false
      else
        let q11 := base + 11
        let skipMod2 := sig9 && decide (BOUND ≤ prodN * (q11 * q11) * ((q11 + 2) ^ r))
        let okMod2 :=
          if skipMod2 then true
          else
            checkCandQ cont r prodN sigN minQ (base + 11) used &&
            checkCandQ cont r prodN sigN minQ (base + 17) used &&
            checkCandQ cont r prodN sigN minQ (base + 23) used &&
            checkCandQ cont r prodN sigN minQ (base + 29) used
        if okMod2 then checkTailLoop30 cont r prodN sigN minQ sig9 used fuel (base + 30)
        else false

private def checkTail : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | 1, prodN, sigN, minQ, used => checkLeaf prodN sigN minQ used
  | r + 2, prodN, sigN, minQ, used =>
    if 2 * prodN ≤ sigN then true
    else
      let delta := 2 * prodN - sigN
      let qHi := (2 * (r + 2) * prodN) / delta
      let base0 := (minQ / 30) * 30
      checkTailLoop30 (checkTail (r + 1)) (r + 1) prodN sigN minQ (sigN % 9 == 0) used ((qHi - base0) / 30 + 2) base0

private def minRemProd (slots : List (ℕ × ℕ)) (nextP rem : ℕ) : ℕ :=
  slots.foldl (fun acc s => acc * s.1 ^ s.2) (nextP ^ rem)

private def checkSlotsLoopE (cont : ℕ → ℕ → List ℕ → Bool)
    (p prodN sigN : ℕ) (used : List ℕ) (minRem : ℕ) (laterPs : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    if BOUND ≤ prodN * pe * minRem then true
    else
      let nProd := prodN * pe
      let nSig := sigN * sp
      let okThis :=
        if nSig % 27 != 0 && noDivBy sp used && noDivBy sp laterPs && (p == 3 || sigN % p != 0) then
          let nUsed := if p == 3 then used else p :: used
          cont nProd nSig nUsed
        else true
      if okThis then checkSlotsLoopE cont p prodN sigN used minRem laterPs fuel (pe * p) (sp * p + 1)
      else false

private def checkSlots : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | [], nextP, rem, prodN, sigN, used =>
    checkTail rem prodN sigN nextP used
  | (p, emin) :: rest, nextP, rem, prodN, sigN, used =>
    let minRem := minRemProd rest nextP rem
    let laterPs := rest.map Prod.fst
    checkSlotsLoopE (checkSlots rest nextP rem) p prodN sigN used minRem laterPs 20 (p ^ emin) (powerSum p emin)

private def checkBox1ForE0 (e0 : ℕ) : Bool :=
  let pe := 3 ^ e0
  let sp := powerSum 3 e0
  if sp % 27 == 0 || !noDivBy sp [11, 13, 23, 29, 37] then true
  else checkSlots [(11, 1), (13, 1), (23, 1), (29, 1), (37, 1)] 41 3 pe sp []

private def checkBox2ForE0 (e0 : ℕ) : Bool :=
  let pe := 3 ^ e0
  let sp := powerSum 3 e0
  if sp % 27 == 0 || !noDivBy sp [11, 13, 23, 29] then true
  else checkSlots [(11, 1), (13, 1), (23, 1), (29, 1)] 47 4 pe sp []

/- ### Section 6: Soundness of the wheel-pruned small-excess search -/

private lemma not_dvd27_of_small_excess {n s : ℕ}
    (h27 : 27 ∣ n) (hab : 2 * n < sigma 1 n) (hE20 : sigma 1 n - 2 * n < 20)
    (hs : s ∣ sigma 1 n) : ¬ 27 ∣ s := by
  intro h27s
  have h1 : 27 ∣ sigma 1 n := h27s.trans hs
  have h2 : 27 ∣ 2 * n := dvd_mul_of_dvd_right h27 2
  have h3 : 27 ∣ sigma 1 n - 2 * n := Nat.dvd_sub h1 h2
  have h4 : 27 ≤ sigma 1 n - 2 * n := Nat.le_of_dvd (by omega) h3
  omega

private lemma not_prime_dvd_of_small_excess {n p s : ℕ}
    (hp : p.Prime) (h11 : 11 ≤ p) (hpn : p ∣ n)
    (hab : 2 * n < sigma 1 n) (hE20 : sigma 1 n - 2 * n < 20)
    (hE_even : 2 ∣ sigma 1 n - 2 * n) (hs : s ∣ sigma 1 n) : ¬ p ∣ s := by
  intro hps
  have h1 : p ∣ sigma 1 n := hps.trans hs
  have h2 : p ∣ 2 * n := dvd_mul_of_dvd_right hpn 2
  have h3 : p ∣ sigma 1 n - 2 * n := Nat.dvd_sub h1 h2
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h4 : 2 * p ∣ sigma 1 n - 2 * n := hcop.mul_dvd_of_dvd_of_dvd hE_even h3
  have h5 : 2 * p ≤ sigma 1 n - 2 * n := Nat.le_of_dvd (by omega) h4
  omega

private lemma checkLeafE2Loop_sound {prodN sigN q : ℕ} {used : List ℕ}
    (hq : q.Prime) : ∀ (fuel k : ℕ),
    checkLeafE2Loop prodN sigN q used fuel (q ^ k) (powerSum q k) = true →
    ∀ e, k ≤ e →
      prodN * q ^ e < BOUND →
      (sigN * powerSum q e) % 27 ≠ 0 →
      noDivBy (powerSum q e) used = true →
      2 * (prodN * q ^ e) < sigN * powerSum q e →
      sigN * powerSum q e < 2 * (prodN * q ^ e) + 20 →
      False
  | 0, _, hchk, _, _, _, _, _, _, _ => by simp [checkLeafE2Loop] at hchk
  | fuel + 1, k, hchk, e, hke, hlt, h27, hnd, hab, hsmall => by
    unfold checkLeafE2Loop at hchk
    dsimp only at hchk
    by_cases hb : BOUND ≤ prodN * q ^ k
    · have hpow : q ^ k ≤ q ^ e := Nat.pow_le_pow_right hq.pos hke
      have h1 : prodN * q ^ k ≤ prodN * q ^ e := Nat.mul_le_mul_left prodN hpow
      omega
    · simp only [hb, ↓reduceIte] at hchk
      by_cases heq : e = k
      · subst heq
        have hbad : (((sigN * powerSum q e) % 27 != 0) && noDivBy (powerSum q e) used &&
            decide (2 * (prodN * q ^ e) < sigN * powerSum q e) &&
            decide (sigN * powerSum q e < 2 * (prodN * q ^ e) + 20)) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
          exact ⟨⟨⟨h27, hnd⟩, hab⟩, hsmall⟩
        simp [hbad] at hchk
      · cases hbad : (((sigN * powerSum q k) % 27 != 0) && noDivBy (powerSum q k) used &&
            decide (2 * (prodN * q ^ k) < sigN * powerSum q k) &&
            decide (sigN * powerSum q k < 2 * (prodN * q ^ k) + 20))
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hchk
          have hsucc : q ^ k * q = q ^ (k + 1) := (pow_succ q k).symm
          have hps : powerSum q k * q + 1 = powerSum q (k + 1) := rfl
          rw [hsucc, hps] at hchk
          exact checkLeafE2Loop_sound hq fuel (k + 1) hchk e (by omega) hlt h27 hnd hab hsmall
        · simp [hbad] at hchk

private lemma checkLeaf_sound {n m q8 e8 minQ : ℕ} {used : List ℕ}
    (hn : n < BOUND) (hnm : n = m * q8 ^ e8)
    (hq8 : q8.Prime) (h37 : 37 ≤ q8) (hminQ : minQ ≤ q8) (hq8_nd : ¬ q8 ∣ m) (he8 : 1 ≤ e8)
    (h27 : 27 ∣ n) (hm_ge : 100 ≤ m)
    (hab : 2 * n < sigma 1 n) (hE_cases : sigma 1 n - 2 * n = 2 ∨ sigma 1 n - 2 * n = 6 ∨ sigma 1 n - 2 * n = 18)
    (hm_def : sigma 1 m < 2 * m)
    (hused : ∀ u ∈ used, u.Prime ∧ 11 ≤ u ∧ u ∣ n)
    (hchk : checkLeaf m (sigma 1 m) minQ used = true) : False := by
  have hE20 : sigma 1 n - 2 * n < 20 := by rcases hE_cases with h | h | h <;> omega
  have hE_even : 2 ∣ sigma 1 n - 2 * n := by rcases hE_cases with h | h | h <;> rw [h] <;> decide
  have hcop : m.Coprime (q8 ^ e8) := (hq8.coprime_iff_not_dvd.mpr hq8_nd).symm.pow_right e8
  have hsig_n : sigma 1 n = sigma 1 m * sigma 1 (q8 ^ e8) := by
    rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsig_m_dvd : sigma 1 m ∣ sigma 1 n := ⟨sigma 1 (q8 ^ e8), hsig_n⟩
  have hsig_q_dvd : sigma 1 (q8 ^ e8) ∣ sigma 1 n := ⟨sigma 1 m, by rw [hsig_n, mul_comm]⟩
  have hq8_dvd_n : q8 ∣ n := (by simpa using pow_dvd_pow q8 he8 : q8 ∣ q8 ^ e8).trans ⟨m, by rw [hnm, mul_comm]⟩
  have hwheel : wheel q8 = true := wheel_of_prime hq8 h37
  have hsig_m_nq : sigma 1 m % q8 ≠ 0 := fun h0 =>
    not_prime_dvd_of_small_excess hq8 (by omega) hq8_dvd_n hab hE20 hE_even hsig_m_dvd
      (Nat.dvd_of_mod_eq_zero h0)
  have h27_sig : (sigma 1 m * sigma 1 (q8 ^ e8)) % 27 ≠ 0 := fun h0 =>
    not_dvd27_of_small_excess h27 hab hE20 dvd_rfl (hsig_n ▸ Nat.dvd_of_mod_eq_zero h0)
  have hnd_q : noDivBy (sigma 1 (q8 ^ e8)) used = true :=
    noDivBy_of_forall fun u hu =>
      let ⟨hu_p, hu11, hu_n⟩ := hused u hu
      not_prime_dvd_of_small_excess hu_p hu11 hu_n hab hE20 hE_even hsig_q_dvd
  unfold checkLeaf at hchk
  dsimp only at hchk
  have hnot_le : ¬ 2 * m ≤ sigma 1 m := by omega
  simp only [hnot_le, ↓reduceIte] at hchk
  set delta := 2 * m - sigma 1 m
  have hdelta_pos : 0 < delta := by omega
  by_cases he8_1 : e8 = 1
  · -- e8 = 1: checkLeafE1 for E ∈ {2, 6, 18} must be true, contradiction!
    have hok1 : ((if sigma 1 m % 3 == 0 then true else checkLeafE1 m (sigma 1 m) minQ 2 used) &&
        (if sigma 1 m % 9 == 0 then true else checkLeafE1 m (sigma 1 m) minQ 6 used) &&
        checkLeafE1 m (sigma 1 m) minQ 18 used) = true := by
      cases h : ((if sigma 1 m % 3 == 0 then true else checkLeafE1 m (sigma 1 m) minQ 2 used) &&
        (if sigma 1 m % 9 == 0 then true else checkLeafE1 m (sigma 1 m) minQ 6 used) &&
        checkLeafE1 m (sigma 1 m) minQ 18 used)
      · rw [h] at hchk; simp at hchk
      · rfl
    simp only [Bool.and_eq_true] at hok1
    have hE_ok : checkLeafE1 m (sigma 1 m) minQ (sigma 1 n - 2 * n) used = true := by
      rcases hE_cases with h | h | h
      · have hnot3 : sigma 1 m % 3 ≠ 0 := fun h0 => by
          have hd3 : 3 ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero h0).trans hsig_m_dvd
          have hd2n : 3 ∣ 2 * n := dvd_mul_of_dvd_right ((by decide : 3 ∣ 27).trans h27) 2
          have hdE : 3 ∣ sigma 1 n - 2 * n := Nat.dvd_sub hd3 hd2n
          rw [h] at hdE; exact absurd hdE (by decide)
        rw [h]
        have hf : (sigma 1 m % 3 == 0) = false := by simp [hnot3]
        simpa [hf] using hok1.1.1
      · have hnot9 : sigma 1 m % 9 ≠ 0 := fun h0 => by
          have hd9 : 9 ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero h0).trans hsig_m_dvd
          have hd2n : 9 ∣ 2 * n := dvd_mul_of_dvd_right ((by decide : 9 ∣ 27).trans h27) 2
          have hdE : 9 ∣ sigma 1 n - 2 * n := Nat.dvd_sub hd9 hd2n
          rw [h] at hdE; exact absurd hdE (by decide)
        rw [h]
        have hf : (sigma 1 m % 9 == 0) = false := by simp [hnot9]
        simpa [hf] using hok1.1.2
      · rw [h]; exact hok1.2
    set E := sigma 1 n - 2 * n
    have hsig_q1 : sigma 1 (q8 ^ e8) = q8 + 1 := by rw [he8_1, sigma_one_prime_pow_one hq8]
    have hEq : delta * q8 + E = sigma 1 m := by
      rw [he8_1, pow_one] at hnm
      rw [hsig_q1] at hsig_n
      have h1 : sigma 1 m * (q8 + 1) = sigma 1 m * q8 + sigma 1 m := by ring
      have h2 : delta * q8 + sigma 1 m * q8 = 2 * m * q8 := by
        have : delta + sigma 1 m = 2 * m := by omega
        calc delta * q8 + sigma 1 m * q8 = (delta + sigma 1 m) * q8 := by ring
          _ = 2 * m * q8 := by rw [this]
      have h3 : 2 * n = 2 * m * q8 := by rw [hnm]; ring
      omega
    have hE_lt_sig : E < sigma 1 m := by
      have hdq_pos : 0 < delta * q8 := Nat.mul_pos hdelta_pos hq8.pos
      omega
    have hmod0 : (sigma 1 m - E) % delta = 0 := by
      have : sigma 1 m - E = delta * q8 := by omega
      rw [this, Nat.mul_mod_right]
    have hdiv_q : (sigma 1 m - E) / delta = q8 := by
      have : sigma 1 m - E = delta * q8 := by omega
      rw [this, Nat.mul_div_cancel_left q8 hdelta_pos]
    unfold checkLeafE1 at hE_ok
    have hnot_leE : ¬ sigma 1 m ≤ E := by omega
    dsimp only [delta] at hmod0 hdiv_q
    simp only [hnot_leE, ↓reduceIte, hmod0, bne_self_eq_false, Bool.false_eq_true] at hE_ok
    rw [hdiv_q] at hE_ok
    have hmq_lt : m * q8 < BOUND := by rw [he8_1, pow_one] at hnm; omega
    have hcond1 : (decide (q8 < minQ) || decide (BOUND ≤ m * q8) || !wheel q8 || (sigma 1 m % q8 == 0)) = false := by
      simp [show ¬ q8 < minQ by omega, show ¬ BOUND ≤ m * q8 by omega, hwheel, hsig_m_nq]
    have hcond2 : ((sigma 1 m * (q8 + 1)) % 27 == 0) = false := by
      rw [hsig_q1] at h27_sig
      simp [h27_sig]
    rw [hsig_q1] at hnd_q
    simp [hcond1, hcond2, hnd_q] at hE_ok
  · -- e8 ≥ 2: q8 MUST equal sigma 1 m / delta + 1!
    have he8_ge2 : 2 ≤ e8 := by omega
    have hok1_true : ((if sigma 1 m % 3 == 0 then true else checkLeafE1 m (sigma 1 m) minQ 2 used) &&
        (if sigma 1 m % 9 == 0 then true else checkLeafE1 m (sigma 1 m) minQ 6 used) &&
        checkLeafE1 m (sigma 1 m) minQ 18 used) = true := by
      cases h : ((if sigma 1 m % 3 == 0 then true else checkLeafE1 m (sigma 1 m) minQ 2 used) &&
        (if sigma 1 m % 9 == 0 then true else checkLeafE1 m (sigma 1 m) minQ 6 used) &&
        checkLeafE1 m (sigma 1 m) minQ 18 used)
      · rw [h] at hchk; simp at hchk
      · rfl
    simp only [hok1_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    -- Lower bound: sigma 1 m < delta * q8
    have hq8_lo : sigma 1 m < delta * q8 := by
      by_contra! hle
      obtain ⟨k, rfl⟩ : ∃ k, e8 = k + 1 := ⟨e8 - 1, (Nat.sub_add_cancel he8).symm⟩
      have hk1 : 1 ≤ k := by omega
      have hsplit := sigma_prime_pow_split hq8 k
      have hge := sigma_prime_pow_ge_self_add_one hq8 hk1
      have hdq_le : delta * q8 ^ (k + 1) ≤ sigma 1 m * q8 ^ k := by
        rw [pow_succ']
        calc delta * (q8 * q8 ^ k) = (delta * q8) * q8 ^ k := by ring
          _ ≤ sigma 1 m * q8 ^ k := Nat.mul_le_mul_right _ hle
      have hsig_ge : sigma 1 m * q8 ^ k + sigma 1 m ≤ sigma 1 m * sigma 1 (q8 ^ k) := by
        calc sigma 1 m * q8 ^ k + sigma 1 m = sigma 1 m * (q8 ^ k + 1) := by ring
          _ ≤ sigma 1 m * sigma 1 (q8 ^ k) := Nat.mul_le_mul_left _ hge
      have hdiff : delta * q8 ^ (k + 1) + sigma 1 m * q8 ^ (k + 1) = 2 * n := by
        rw [hnm]
        have : delta + sigma 1 m = 2 * m := by omega
        calc delta * q8 ^ (k + 1) + sigma 1 m * q8 ^ (k + 1) = (delta + sigma 1 m) * q8 ^ (k + 1) := by ring
          _ = 2 * m * q8 ^ (k + 1) := by rw [this]
          _ = 2 * (m * q8 ^ (k + 1)) := by ring
      have hsig_m_ge : m ≤ sigma 1 m := by
        rw [sigma_one_apply]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)
      rw [hsplit] at hsig_n
      have hexp : sigma 1 m * (q8 ^ (k + 1) + sigma 1 (q8 ^ k)) =
          sigma 1 m * q8 ^ (k + 1) + sigma 1 m * sigma 1 (q8 ^ k) := by ring
      omega
    -- Upper bound: delta * (q8 - 1) < sigma 1 m
    have hq8_hi : delta * (q8 - 1) < sigma 1 m := by
      have h1 : 2 * m * q8 ^ e8 < sigma 1 m * sigma 1 (q8 ^ e8) := by
        rw [hsig_n, hnm] at hab; linarith
      have h2 : 2 * m * q8 ^ e8 * (q8 - 1) < sigma 1 m * sigma 1 (q8 ^ e8) * (q8 - 1) :=
        Nat.mul_lt_mul_of_pos_right h1 (by omega)
      have h3 : sigma 1 m * sigma 1 (q8 ^ e8) * (q8 - 1) ≤ sigma 1 m * (q8 ^ e8 * q8) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (sigma_prime_pow_mul_pred_le hq8 e8)
      have h4 : 2 * m * (q8 - 1) * q8 ^ e8 < sigma 1 m * q8 * q8 ^ e8 := by
        have ha1 : 2 * m * q8 ^ e8 * (q8 - 1) = 2 * m * (q8 - 1) * q8 ^ e8 := by ring
        have ha2 : sigma 1 m * (q8 ^ e8 * q8) = sigma 1 m * q8 * q8 ^ e8 := by ring
        omega
      have h5 : 2 * m * (q8 - 1) < sigma 1 m * q8 := Nat.lt_of_mul_lt_mul_right h4
      have h6 : sigma 1 m * q8 = sigma 1 m * (q8 - 1) + sigma 1 m := by
        conv_lhs => rw [show q8 = (q8 - 1) + 1 by omega]
        ring
      have h7 : delta * (q8 - 1) + sigma 1 m * (q8 - 1) = 2 * m * (q8 - 1) := by
        have : delta + sigma 1 m = 2 * m := by omega
        calc delta * (q8 - 1) + sigma 1 m * (q8 - 1) = (delta + sigma 1 m) * (q8 - 1) := by ring
          _ = 2 * m * (q8 - 1) := by rw [this]
      omega
    have hq8_eq : sigma 1 m / delta + 1 = q8 := by
      have hdiv1 : q8 - 1 ≤ sigma 1 m / delta := (Nat.le_div_iff_mul_le hdelta_pos).mpr (by rw [mul_comm]; omega)
      have hdiv2 : sigma 1 m / delta < q8 := (Nat.div_lt_iff_lt_mul hdelta_pos).mpr (by rw [mul_comm]; exact hq8_lo)
      omega
    rw [hq8_eq] at hchk
    have hmq2_lt : m * (q8 * q8) < BOUND := by
      have h1 : q8 * q8 = q8 ^ 2 := (sq q8).symm
      have h2 : q8 ^ 2 ≤ q8 ^ e8 := Nat.pow_le_pow_right hq8.pos he8_ge2
      have h3 : m * (q8 * q8) ≤ m * q8 ^ e8 := by rw [h1]; exact Nat.mul_le_mul_left m h2
      omega
    have hcond : (decide (q8 < minQ) || decide (BOUND ≤ m * (q8 * q8)) || !wheel q8 || (sigma 1 m % q8 == 0)) = false := by
      simp [show ¬ q8 < minQ by omega, show ¬ BOUND ≤ m * (q8 * q8) by omega, hwheel, hsig_m_nq]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk
    have hq2 : q8 * q8 = q8 ^ 2 := (sq q8).symm
    have hps2 : q8 ^ 2 + q8 + 1 = powerSum q8 2 := by simp [powerSum]; ring
    rw [hq2, hps2] at hchk
    have hps_eq := powerSum_eq_sigma hq8 e8
    exact checkLeafE2Loop_sound hq8 12 2 hchk e8 he8_ge2 (hnm ▸ hn)
      (hps_eq ▸ h27_sig) (hps_eq ▸ hnd_q) (by rw [hps_eq, ← hsig_n, ← hnm]; exact hab)
      (by rw [hps_eq, ← hsig_n, ← hnm]; omega)

private lemma checkTailLoopE_sound {cont : ℕ → ℕ → ℕ → List ℕ → Bool}
    {r prodN sigN q : ℕ} {used : List ℕ} (hq : q.Prime) :
    ∀ (fuel k : ℕ),
    checkTailLoopE cont r prodN sigN q used fuel (q ^ k) (powerSum q k) = true →
    ∀ e, k ≤ e →
      prodN * q ^ e * (q + 2) ^ r < BOUND →
      (sigN * powerSum q e) % 27 ≠ 0 →
      noDivBy (powerSum q e) used = true →
      sigN * powerSum q e < 2 * (prodN * q ^ e) →
      cont (prodN * q ^ e) (sigN * powerSum q e) (q + 2) (q :: used) = true
  | 0, _, hchk, _, _, _, _, _, _ => by simp [checkTailLoopE] at hchk
  | fuel + 1, k, hchk, e, hke, hlt, h27, hnd, hdef => by
    unfold checkTailLoopE at hchk
    dsimp only at hchk
    by_cases hb : BOUND ≤ prodN * q ^ k * (q + 2) ^ r
    · have h1 : prodN * q ^ k * (q + 2) ^ r ≤ prodN * q ^ e * (q + 2) ^ r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left prodN (Nat.pow_le_pow_right hq.pos hke))
      omega
    · simp only [hb, ↓reduceIte] at hchk
      set okThis := if ((sigN * powerSum q k) % 27 != 0 && noDivBy (powerSum q k) used &&
          decide (sigN * powerSum q k < 2 * (prodN * q ^ k))) = true then
        cont (prodN * q ^ k) (sigN * powerSum q k) (q + 2) (q :: used) else true
      have hok_true : okThis = true := by
        cases h : okThis
        · rw [h] at hchk; simp at hchk
        · rfl
      simp only [hok_true, ↓reduceIte] at hchk
      by_cases heq : e = k
      · subst heq
        have hcond : ((sigN * powerSum q e) % 27 != 0 && noDivBy (powerSum q e) used &&
            decide (sigN * powerSum q e < 2 * (prodN * q ^ e))) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
          exact ⟨⟨h27, hnd⟩, hdef⟩
        dsimp only [okThis] at hok_true
        simpa only [hcond, ↓reduceIte] using hok_true
      · have hsucc : q ^ k * q = q ^ (k + 1) := (pow_succ q k).symm
        have hps : powerSum q k * q + 1 = powerSum q (k + 1) := rfl
        rw [hsucc, hps] at hchk
        exact checkTailLoopE_sound hq fuel (k + 1) hchk e (by omega) hlt h27 hnd hdef

private lemma ratio_mono_pow {a b k : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b ^ k * (a - 1) ^ k ≤ a ^ k * (b - 1) ^ k := by
  rw [← mul_pow, ← mul_pow]
  apply Nat.pow_le_pow_left
  zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
  nlinarith

private lemma checkCandQ_sound {cont : ℕ → ℕ → ℕ → List ℕ → Bool}
    {r prodN sigN minQ q : ℕ} {used : List ℕ}
    (hchk : checkCandQ cont r prodN sigN minQ q used = true)
    (hmin : minQ ≤ q) (hw : wheel7 q = true) (hns : sigN % q ≠ 0) :
    checkTailLoopE cont r prodN sigN q used 15 q (q + 1) = true := by
  unfold checkCandQ at hchk
  have h1 : ¬ q < minQ := by omega
  have h2 : (wheel7 q && (sigN % q != 0)) = true := by simp [hw, hns]
  simpa [h1, h2] using hchk

private lemma mod2_pruning_guard {n prodN q e r : ℕ}
    (hn : n < BOUND) (h27 : 27 ∣ n)
    (hab : 2 * n < sigma 1 n) (hE20 : sigma 1 n - 2 * n < 20)
    (h9 : 9 ∣ sigma 1 prodN)
    (hsig_dvd : sigma 1 prodN * sigma 1 (q ^ e) ∣ sigma 1 n)
    (hq : q.Prime) (he : 1 ≤ e) (hmod2 : q % 3 = 2)
    (hn_ge : prodN * q ^ e * (q + 2) ^ r ≤ n)
    (hcut : BOUND ≤ prodN * (q * q) * (q + 2) ^ r) : False := by
  have he_eq : e = 1 := by
    by_contra hne
    have he2 : 2 ≤ e := by omega
    have hq2 : q * q ≤ q ^ e := by
      rw [← sq]
      exact Nat.pow_le_pow_right hq.pos he2
    have h1 : prodN * (q * q) * (q + 2) ^ r ≤ prodN * q ^ e * (q + 2) ^ r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left prodN hq2)
    omega
  subst he_eq
  have h3q : 3 ∣ q + 1 := by omega
  have h27s : 27 ∣ sigma 1 prodN * sigma 1 (q ^ 1) := by
    rw [sigma_one_prime_pow_one hq]
    exact mul_dvd_mul h9 h3q
  exact not_dvd27_of_small_excess h27 hab hE20 hsig_dvd h27s

private lemma checkTailLoop30_sound {cont : ℕ → ℕ → ℕ → List ℕ → Bool}
    {r prodN sigN minQ : ℕ} {sig9 : Bool} {used : List ℕ}
    (hsig9 : sig9 = true → 9 ∣ sigN) :
    ∀ (fuel base : ℕ),
    checkTailLoop30 cont r prodN sigN minQ sig9 used fuel base = true →
    30 ∣ base → 30 ≤ base →
    ∀ q, base ≤ 30 * (q / 30) → minQ ≤ q → q.Prime → 37 ≤ q →
      2 * prodN * (q - 1) ^ (r + 1) < sigN * q ^ (r + 1) →
      prodN * q ^ (r + 1) < BOUND →
      sigN % q ≠ 0 →
      (9 ∣ sigN → q % 3 = 2 → BOUND ≤ prodN * (q * q) * (q + 2) ^ r → False) →
      checkTailLoopE cont r prodN sigN q used 15 q (q + 1) = true
  | 0, _, hchk, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkTailLoop30] at hchk
  | fuel + 1, base, hchk, hdvd30, hbase30, q, hle_blk, hminQ, hq, h37, hab, hlt, hns, hno_mod2 => by
    have hmod := mod30_of_prime hq h37
    have hq_ge : base + 1 ≤ q := by omega
    unfold checkTailLoop30 at hchk
    dsimp only at hchk
    by_cases hrat : sigN * (base + 1) ^ (r + 1) ≤ 2 * prodN * (base + 1 - 1) ^ (r + 1)
    · have hmono := ratio_mono_pow (by omega : 2 ≤ base + 1) hq_ge (k := r + 1)
      have h1 : sigN * q ^ (r + 1) * (base + 1 - 1) ^ (r + 1) ≤
          sigN * (base + 1) ^ (r + 1) * (q - 1) ^ (r + 1) := by
        calc sigN * q ^ (r + 1) * (base + 1 - 1) ^ (r + 1)
            = sigN * (q ^ (r + 1) * (base + 1 - 1) ^ (r + 1)) := by ring
          _ ≤ sigN * ((base + 1) ^ (r + 1) * (q - 1) ^ (r + 1)) := Nat.mul_le_mul_left sigN hmono
          _ = sigN * (base + 1) ^ (r + 1) * (q - 1) ^ (r + 1) := by ring
      have h2 : sigN * (base + 1) ^ (r + 1) * (q - 1) ^ (r + 1) ≤
          2 * prodN * (base + 1 - 1) ^ (r + 1) * (q - 1) ^ (r + 1) :=
        Nat.mul_le_mul_right _ hrat
      have h3 : sigN * q ^ (r + 1) * (base + 1 - 1) ^ (r + 1) ≤
          2 * prodN * (q - 1) ^ (r + 1) * (base + 1 - 1) ^ (r + 1) := by
        calc sigN * q ^ (r + 1) * (base + 1 - 1) ^ (r + 1)
            ≤ 2 * prodN * (base + 1 - 1) ^ (r + 1) * (q - 1) ^ (r + 1) := h1.trans h2
          _ = 2 * prodN * (q - 1) ^ (r + 1) * (base + 1 - 1) ^ (r + 1) := by ring
      have h4 := Nat.le_of_mul_le_mul_right h3 (pow_pos (by omega : 0 < base + 1 - 1) (r + 1))
      omega
    simp only [hrat, ↓reduceIte] at hchk
    by_cases hbd : BOUND ≤ prodN * (base + 1) ^ (r + 1)
    · have h1 : prodN * (base + 1) ^ (r + 1) ≤ prodN * q ^ (r + 1) :=
        Nat.mul_le_mul_left prodN (Nat.pow_le_pow_left hq_ge (r + 1))
      omega
    simp only [hbd, ↓reduceIte] at hchk
    set okMod1 := checkCandQ cont r prodN sigN minQ (base + 1) used &&
      checkCandQ cont r prodN sigN minQ (base + 7) used &&
      checkCandQ cont r prodN sigN minQ (base + 13) used &&
      checkCandQ cont r prodN sigN minQ (base + 19) used
    have hok1 : okMod1 = true := by
      cases h : okMod1
      · rw [h] at hchk; simp at hchk
      · rfl
    simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    set skipMod2 := sig9 && decide (BOUND ≤ prodN * ((base + 11) * (base + 11)) * ((base + 11 + 2) ^ r))
    set okMod2 := if skipMod2 = true then true else
      checkCandQ cont r prodN sigN minQ (base + 11) used &&
      checkCandQ cont r prodN sigN minQ (base + 17) used &&
      checkCandQ cont r prodN sigN minQ (base + 23) used &&
      checkCandQ cont r prodN sigN minQ (base + 29) used
    have hok2 : okMod2 = true := by
      cases h : okMod2
      · rw [h] at hchk; simp at hchk
      · rfl
    simp only [hok2, ↓reduceIte] at hchk
    by_cases heq : base = 30 * (q / 30)
    · have hw7 : wheel7 q = true := wheel7_of_prime hq h37
      dsimp only [okMod1] at hok1
      simp only [Bool.and_eq_true] at hok1
      have hmod2_helper : ∀ (off : ℕ), q = base + off → 11 ≤ off → q % 3 = 2 →
          (if skipMod2 = true then true else
            checkCandQ cont r prodN sigN minQ (base + 11) used &&
            checkCandQ cont r prodN sigN minQ (base + 17) used &&
            checkCandQ cont r prodN sigN minQ (base + 23) used &&
            checkCandQ cont r prodN sigN minQ (base + 29) used) = true →
          (checkCandQ cont r prodN sigN minQ (base + 11) used = true ∧
           checkCandQ cont r prodN sigN minQ (base + 17) used = true ∧
           checkCandQ cont r prodN sigN minQ (base + 23) used = true ∧
           checkCandQ cont r prodN sigN minQ (base + 29) used = true) := by
        intro off hqeq hoff hq3 hok2'
        by_cases hsk : skipMod2 = true
        · dsimp only [skipMod2] at hsk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsk
          have hmono : prodN * ((base + 11) * (base + 11)) * ((base + 11 + 2) ^ r) ≤
              prodN * (q * q) * (q + 2) ^ r :=
            Nat.mul_le_mul (Nat.mul_le_mul_left prodN (Nat.mul_le_mul (by omega) (by omega)))
              (Nat.pow_le_pow_left (by omega) r)
          exact False.elim (hno_mod2 (hsig9 hsk.1) hq3 (hsk.2.trans hmono))
        · have hskf : skipMod2 = false := Bool.eq_false_iff.mpr hsk
          simp only [hskf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok2'
          exact ⟨hok2'.1.1.1, hok2'.1.1.2, hok2'.1.2, hok2'.2⟩
      rcases hmod with hm | hm | hm | hm | hm | hm | hm | hm
      · have hqeq : q = base + 1 := by omega
        exact checkCandQ_sound (hqeq ▸ hok1.1.1.1) hminQ hw7 hns
      · have hqeq : q = base + 7 := by omega
        exact checkCandQ_sound (hqeq ▸ hok1.1.1.2) hminQ hw7 hns
      · have hqeq : q = base + 11 := by omega
        have h4 := hmod2_helper 11 hqeq (by omega) (by omega) hok2
        exact checkCandQ_sound (hqeq ▸ h4.1) hminQ hw7 hns
      · have hqeq : q = base + 13 := by omega
        exact checkCandQ_sound (hqeq ▸ hok1.1.2) hminQ hw7 hns
      · have hqeq : q = base + 17 := by omega
        have h4 := hmod2_helper 17 hqeq (by omega) (by omega) hok2
        exact checkCandQ_sound (hqeq ▸ h4.2.1) hminQ hw7 hns
      · have hqeq : q = base + 19 := by omega
        exact checkCandQ_sound (hqeq ▸ hok1.2) hminQ hw7 hns
      · have hqeq : q = base + 23 := by omega
        have h4 := hmod2_helper 23 hqeq (by omega) (by omega) hok2
        exact checkCandQ_sound (hqeq ▸ h4.2.2.1) hminQ hw7 hns
      · have hqeq : q = base + 29 := by omega
        have h4 := hmod2_helper 29 hqeq (by omega) (by omega) hok2
        exact checkCandQ_sound (hqeq ▸ h4.2.2.2) hminQ hw7 hns
    · obtain ⟨k, rfl⟩ := hdvd30
      have hlt_k : k < q / 30 := by omega
      exact checkTailLoop30_sound hsig9 fuel (30 * k + 30) hchk ⟨k + 1, by ring⟩ (by omega)
        q (by omega) hminQ hq h37 hab hlt hns hno_mod2

private def listProd (ts : List (ℕ × ℕ)) : ℕ :=
  (ts.map fun (p, e) => p ^ e).prod

private def listSig (ts : List (ℕ × ℕ)) : ℕ :=
  (ts.map fun (p, e) => sigma 1 (p ^ e)).prod

private lemma listProd_pos : ∀ {ts : List (ℕ × ℕ)},
    (∀ x ∈ ts, x.1.Prime) → 0 < listProd ts
  | [], _ => by simp [listProd]
  | (p, e) :: rest, h => by
    simp only [listProd, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (h (p, e) (by simp)).pos e)
      (listProd_pos fun x hx => h x (by simp [hx]))

private lemma listProd_ge_pow : ∀ {ts : List (ℕ × ℕ)} {c : ℕ},
    (∀ x ∈ ts, c ≤ x.1 ∧ 1 ≤ x.2) → c ^ ts.length ≤ listProd ts
  | [], _, _ => by simp [listProd]
  | (p, e) :: rest, c, h => by
    simp only [listProd, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have hhead := h (p, e) (by simp)
    have h1 : c ≤ p ^ e := hhead.1.trans (Nat.le_self_pow (by omega) p)
    exact Nat.mul_le_mul h1 (listProd_ge_pow fun x hx => h x (by simp [hx]))

private lemma listSig_mul_pred_le : ∀ {ts : List (ℕ × ℕ)} {q : ℕ},
    2 ≤ q → (∀ x ∈ ts, x.1.Prime ∧ q ≤ x.1) →
    listSig ts * (q - 1) ^ ts.length ≤ listProd ts * q ^ ts.length
  | [], _, _, _ => by simp [listSig, listProd]
  | (p, e) :: rest, q, hq2, h => by
    simp only [listSig, listProd, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have ⟨hp, hqp⟩ := h (p, e) (by simp)
    have hstep : sigma 1 (p ^ e) * (q - 1) ≤ p ^ e * q := by
      have h1 := sigma_prime_pow_mul_pred_le hp e
      have h2 : p * (q - 1) ≤ q * (p - 1) := by zify [show 1 ≤ q by omega, show 1 ≤ p by omega]; nlinarith
      have h3 : sigma 1 (p ^ e) * (q - 1) * (p - 1) ≤ p ^ e * q * (p - 1) := by
        calc sigma 1 (p ^ e) * (q - 1) * (p - 1)
            = sigma 1 (p ^ e) * (p - 1) * (q - 1) := by ring
          _ ≤ p ^ e * p * (q - 1) := Nat.mul_le_mul_right _ h1
          _ = p ^ e * (p * (q - 1)) := by ring
          _ ≤ p ^ e * (q * (p - 1)) := Nat.mul_le_mul_left _ h2
          _ = p ^ e * q * (p - 1) := by ring
      exact Nat.le_of_mul_le_mul_right h3 (by omega)
    have hih := listSig_mul_pred_le (ts := rest) hq2 fun x hx => h x (by simp [hx])
    calc sigma 1 (p ^ e) * listSig rest * ((q - 1) * (q - 1) ^ rest.length)
        = (sigma 1 (p ^ e) * (q - 1)) * (listSig rest * (q - 1) ^ rest.length) := by ring
      _ ≤ (p ^ e * q) * (listProd rest * q ^ rest.length) := Nat.mul_le_mul hstep hih
      _ = p ^ e * listProd rest * (q * q ^ rest.length) := by ring

private lemma coprime_listProd_of_forall {m : ℕ} : ∀ {ts : List (ℕ × ℕ)},
    (∀ x ∈ ts, m.Coprime (x.1 ^ x.2)) → m.Coprime (listProd ts)
  | [], _ => Nat.coprime_one_right m
  | (p, e) :: rest, h => by
    simp only [listProd, List.map_cons, List.prod_cons]
    exact Nat.Coprime.mul_right (h (p, e) (by simp))
      (coprime_listProd_of_forall fun x hx => h x (by simp [hx]))

private lemma sigma_listProd_of_pairwise : ∀ {ts : List (ℕ × ℕ)},
    (∀ x ∈ ts, x.1.Prime) → ts.Pairwise (fun a b => a.1 < b.1) →
    sigma 1 (listProd ts) = listSig ts
  | [], _, _ => by simp [listProd, listSig]
  | (p, e) :: rest, hp, hpw => by
    simp only [listProd, listSig, List.map_cons, List.prod_cons]
    obtain ⟨hhead, hpw'⟩ := List.pairwise_cons.mp hpw
    have hcop : (p ^ e).Coprime (listProd rest) :=
      coprime_listProd_of_forall fun x hx =>
        coprime_pow_of_prime_lt (hp (p, e) (by simp)) (hp x (by simp [hx])) (hhead x hx)
    change sigma 1 (p ^ e * listProd rest) = sigma 1 (p ^ e) * listSig rest
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_listProd_of_pairwise (fun x hx => hp x (by simp [hx])) hpw']

private lemma checkTail_sound {n : ℕ}
    (hn : n < BOUND) (h27 : 27 ∣ n)
    (hab : 2 * n < sigma 1 n)
    (hE_cases : sigma 1 n - 2 * n = 2 ∨ sigma 1 n - 2 * n = 6 ∨ sigma 1 n - 2 * n = 18)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∀ (ts : List (ℕ × ℕ)) (prodN minQ : ℕ) (used : List ℕ),
      1 ≤ ts.length →
      100 ≤ prodN →
      30 ≤ minQ → Odd minQ →
      n = prodN * listProd ts →
      prodN.Coprime (listProd ts) →
      (∀ x ∈ ts, x.1.Prime ∧ 37 ≤ x.1 ∧ Odd x.1 ∧ 1 ≤ x.2) →
      ts.Pairwise (fun a b => a.1 + 2 ≤ b.1) →
      (∀ x ∈ ts, minQ ≤ x.1) →
      (∀ u ∈ used, u.Prime ∧ 11 ≤ u ∧ u ∣ n) →
      checkTail ts.length prodN (sigma 1 prodN) minQ used = true → False
  | [], _, _, _, hlen, _, _, _, _, _, _, _, _, _, _ => by simp at hlen
  | [(q, e)], prodN, minQ, used, _, h100, _, _, hnm, hcop, hall, _, hminQ, hused, hchk => by
    have ⟨hq, h37, _, he⟩ := hall (q, e) (by simp)
    have hq_min : minQ ≤ q := hminQ (q, e) (by simp)
    have hnm' : n = prodN * q ^ e := by simpa [listProd] using hnm
    have hcop' : prodN.Coprime (q ^ e) := by simpa [listProd] using hcop
    have hq_nd : ¬ q ∣ prodN := fun hd =>
      hq.not_dvd_one (hcop'.symm.gcd_eq_one ▸ Nat.dvd_gcd (by simpa using pow_dvd_pow q he) hd)
    have hm_def : sigma 1 prodN < 2 * prodN := by
      have hlt : prodN < n := by
        rw [hnm']
        exact lt_mul_of_one_lt_right (by omega)
          (lt_of_lt_of_le (by omega : 1 < q) (Nat.le_self_pow (by omega) q))
      have hd := hprim prodN (Nat.mem_properDivisors.mpr ⟨⟨q ^ e, hnm'⟩, hlt⟩)
      unfold Nat.Deficient at hd
      have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := prodN)
      rw [← sigma_one_apply] at htot; omega
    exact checkLeaf_sound hn hnm' hq h37 hq_min hq_nd he h27 h100 hab hE_cases hm_def hused hchk
  | (q, e) :: t' :: rest, prodN, minQ, used, _, h100, hmin2, hmin_odd, hnm, hcop, hall, hpw, hminQ, hused, hchk => by
    have ⟨hq, h37, hq_odd, he⟩ := hall (q, e) (by simp)
    have hq_min : minQ ≤ q := hminQ (q, e) (by simp)
    have hE20 : sigma 1 n - 2 * n < 20 := by rcases hE_cases with h | h | h <;> omega
    have hE_even : 2 ∣ sigma 1 n - 2 * n := by rcases hE_cases with h | h | h <;> rw [h] <;> decide
    have hts_pw_lt : ((q, e) :: t' :: rest).Pairwise (fun a b => a.1 < b.1) :=
      hpw.imp fun h => by omega
    have hsig_ts : sigma 1 (listProd ((q, e) :: t' :: rest)) = listSig ((q, e) :: t' :: rest) :=
      sigma_listProd_of_pairwise (fun x hx => (hall x hx).1) hts_pw_lt
    have hsig_n : sigma 1 n = sigma 1 prodN * listSig ((q, e) :: t' :: rest) := by
      rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_ts]
    have hm_def : sigma 1 prodN < 2 * prodN := by
      have hlt : prodN < n := by
        rw [hnm]
        have hgt1 : 1 < listProd ((q, e) :: t' :: rest) := by
          have h1 := listProd_ge_pow (ts := (q, e) :: t' :: rest) (c := 37)
            (fun x hx => ⟨(hall x hx).2.1, (hall x hx).2.2.2⟩)
          simp only [List.length_cons] at h1
          have h2 : 37 ^ 2 ≤ 37 ^ (rest.length + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact lt_mul_of_one_lt_right (by omega) hgt1
      have hd := hprim prodN (Nat.mem_properDivisors.mpr ⟨⟨listProd ((q, e) :: t' :: rest), hnm⟩, hlt⟩)
      unfold Nat.Deficient at hd
      have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := prodN)
      rw [← sigma_one_apply] at htot; omega
    have hlen_eq : ((q, e) :: t' :: rest).length = rest.length + 2 := rfl
    rw [hlen_eq] at hchk
    unfold checkTail at hchk
    have hnot_le : ¬ 2 * prodN ≤ sigma 1 prodN := by omega
    simp only [hnot_le, ↓reduceIte] at hchk
    -- Abundancy ratio bound for q: 2 * prodN * (q - 1)^(r+2) < sigma 1 prodN * q^(r+2)
    have hq_le_all : ∀ x ∈ (q, e) :: t' :: rest, q ≤ x.1 := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · have h := (List.pairwise_cons.mp hpw).1 x hx'; omega
    have hrat_q : 2 * prodN * (q - 1) ^ (rest.length + 2) < sigma 1 prodN * q ^ (rest.length + 2) := by
      have h1 := listSig_mul_pred_le (ts := (q, e) :: t' :: rest) (q := q) (by omega)
        (fun x hx => ⟨(hall x hx).1, hq_le_all x hx⟩)
      rw [hlen_eq] at h1
      have hlp_pos : 0 < listProd ((q, e) :: t' :: rest) :=
        listProd_pos fun x hx => (hall x hx).1
      have h2 : 2 * prodN * listProd ((q, e) :: t' :: rest) * (q - 1) ^ (rest.length + 2) <
          sigma 1 prodN * listSig ((q, e) :: t' :: rest) * (q - 1) ^ (rest.length + 2) := by
        rw [hsig_n, hnm] at hab
        have ha : 2 * prodN * listProd ((q, e) :: t' :: rest) <
            sigma 1 prodN * listSig ((q, e) :: t' :: rest) := by linarith
        exact Nat.mul_lt_mul_of_pos_right ha (pow_pos (by omega : 0 < q - 1) _)
      have h3 : sigma 1 prodN * listSig ((q, e) :: t' :: rest) * (q - 1) ^ (rest.length + 2) ≤
          sigma 1 prodN * (listProd ((q, e) :: t' :: rest) * q ^ (rest.length + 2)) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ h1
      have h4 : 2 * prodN * (q - 1) ^ (rest.length + 2) * listProd ((q, e) :: t' :: rest) <
          sigma 1 prodN * q ^ (rest.length + 2) * listProd ((q, e) :: t' :: rest) := by
        have ha1 : 2 * prodN * listProd ((q, e) :: t' :: rest) * (q - 1) ^ (rest.length + 2) =
            2 * prodN * (q - 1) ^ (rest.length + 2) * listProd ((q, e) :: t' :: rest) := by ring
        have ha2 : sigma 1 prodN * (listProd ((q, e) :: t' :: rest) * q ^ (rest.length + 2)) =
            sigma 1 prodN * q ^ (rest.length + 2) * listProd ((q, e) :: t' :: rest) := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right h4
    have hq_bd : prodN * q ^ (rest.length + 2) < BOUND := by
      have h1 := listProd_ge_pow (ts := (q, e) :: t' :: rest) (c := q)
        (fun x hx => ⟨hq_le_all x hx, (hall x hx).2.2.2⟩)
      rw [hlen_eq] at h1
      have h2 := Nat.mul_le_mul_left prodN h1
      omega
    have hq_dvd_n : q ∣ n := by
      have h1 : q ∣ q ^ e := by simpa using pow_dvd_pow q he
      have h2 : q ^ e ∣ listProd ((q, e) :: t' :: rest) :=
        ⟨listProd (t' :: rest), by simp [listProd]⟩
      exact (h1.trans h2).trans ⟨prodN, by rw [hnm, mul_comm]⟩
    have hns : sigma 1 prodN % q ≠ 0 := fun h0 =>
      not_prime_dvd_of_small_excess hq (by omega) hq_dvd_n hab hE20 hE_even
        ⟨listSig ((q, e) :: t' :: rest), hsig_n⟩ (Nat.dvd_of_mod_eq_zero h0)
    have hhead_pw := (List.pairwise_cons.mp hpw).1
    have hrest_min : ∀ x ∈ t' :: rest, q + 2 ≤ x.1 := fun x hx => hhead_pw x hx
    have hle_n_rest : prodN * q ^ e * (q + 2) ^ (rest.length + 1) ≤ n := by
      have h1 := listProd_ge_pow (ts := t' :: rest) (c := q + 2)
        (fun x hx => ⟨hrest_min x hx, (hall x (by simp [hx])).2.2.2⟩)
      simp only [List.length_cons] at h1
      have h2 : prodN * q ^ e * (q + 2) ^ (rest.length + 1) ≤ prodN * q ^ e * listProd (t' :: rest) :=
        Nat.mul_le_mul_left _ h1
      have h3 : prodN * q ^ e * listProd (t' :: rest) = n := by
        rw [hnm]; simp [listProd, mul_assoc]
      omega
    have hsig_pq_dvd : sigma 1 prodN * sigma 1 (q ^ e) ∣ sigma 1 n := by
      rw [hsig_n, listSig, List.map_cons, List.prod_cons]
      exact ⟨listSig (t' :: rest), by dsimp [listSig]; ring⟩
    have hloopE := checkTailLoop30_sound (fun h => Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h))
      _ ((minQ / 30) * 30) hchk
      ⟨minQ / 30, mul_comm _ _⟩ (by omega) q
      (by have : minQ / 30 ≤ q / 30 := Nat.div_le_div_right hq_min; omega)
      hq_min hq h37 hrat_q hq_bd hns
      (fun h9 hm2 hcut => mod2_pruning_guard hn h27 hab hE20 h9 hsig_pq_dvd hq he hm2 hle_n_rest hcut)
    -- Now apply checkTailLoopE_sound at e!
    have hloopE' : checkTailLoopE (checkTail (rest.length + 1)) (rest.length + 1) prodN (sigma 1 prodN) q used 15 (q ^ 1) (powerSum q 1) = true := by
      simpa only [pow_one, powerSum, one_mul] using hloopE
    have hlt_e : prodN * q ^ e * (q + 2) ^ (rest.length + 1) < BOUND := by omega
    have hcop_pq : prodN.Coprime (q ^ e) := by
      rw [listProd, List.map_cons, List.prod_cons] at hcop
      exact (Nat.coprime_mul_iff_right.mp hcop).1
    have hsig_next : sigma 1 (prodN * q ^ e) = sigma 1 prodN * powerSum q e := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop_pq, powerSum_eq_sigma hq]
    have hsig_next_dvd : sigma 1 prodN * powerSum q e ∣ sigma 1 n := by
      rw [hsig_n, listSig, List.map_cons, List.prod_cons, powerSum_eq_sigma hq]
      exact ⟨listSig (t' :: rest), by dsimp [listSig]; ring⟩
    have h27_next : (sigma 1 prodN * powerSum q e) % 27 ≠ 0 := fun h0 =>
      not_dvd27_of_small_excess h27 hab hE20 hsig_next_dvd (Nat.dvd_of_mod_eq_zero h0)
    have hnd_e : noDivBy (powerSum q e) used = true :=
      noDivBy_of_forall fun u hu =>
        let ⟨hu_p, hu11, hu_n⟩ := hused u hu
        have hps_dvd : powerSum q e ∣ sigma 1 n := by
          rw [powerSum_eq_sigma hq, hsig_n, listSig, List.map_cons, List.prod_cons]
          exact ⟨sigma 1 prodN * listSig (t' :: rest), by dsimp [listSig]; ring⟩
        not_prime_dvd_of_small_excess hu_p hu11 hu_n hab hE20 hE_even hps_dvd
    have hdef_next : sigma 1 prodN * powerSum q e < 2 * (prodN * q ^ e) := by
      have hlt : prodN * q ^ e < n := by
        have h1 : prodN * q ^ e * listProd (t' :: rest) = n := by
          rw [hnm]; simp [listProd, mul_assoc]
        have hgt1 : 1 < listProd (t' :: rest) := by
          have ha := listProd_ge_pow (ts := t' :: rest) (c := 37)
            (fun x hx => ⟨(hall x (by simp [hx])).2.1, (hall x (by simp [hx])).2.2.2⟩)
          simp only [List.length_cons] at ha
          have hb : 37 ≤ 37 ^ (rest.length + 1) := Nat.le_self_pow (by omega) 37
          omega
        rw [← h1]
        exact lt_mul_of_one_lt_right (Nat.mul_pos (by omega) (pow_pos hq.pos e)) hgt1
      have hd := hprim (prodN * q ^ e) (Nat.mem_properDivisors.mpr
        ⟨⟨listProd (t' :: rest), by rw [hnm]; simp [listProd, mul_assoc]⟩, hlt⟩)
      unfold Nat.Deficient at hd
      have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := prodN * q ^ e)
      rw [← sigma_one_apply, hsig_next] at htot; omega
    have hrec := checkTailLoopE_sound hq 15 1 hloopE' e he hlt_e h27_next hnd_e hdef_next
    rw [← hsig_next] at hrec
    have hcop_rest : (prodN * q ^ e).Coprime (listProd (t' :: rest)) := by
      rw [listProd, List.map_cons, List.prod_cons] at hcop
      have hc1 : prodN.Coprime (listProd (t' :: rest)) := (Nat.coprime_mul_iff_right.mp hcop).2
      have hc2 : (q ^ e).Coprime (listProd (t' :: rest)) :=
        coprime_listProd_of_forall fun x hx =>
          coprime_pow_of_prime_lt hq (hall x (by simp [hx])).1 (by have := hhead_pw x hx; omega)
      exact Nat.Coprime.mul_left hc1 hc2
    have hused' : ∀ u ∈ q :: used, u.Prime ∧ 11 ≤ u ∧ u ∣ n := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨hq, by omega, hq_dvd_n⟩
      · exact hused u hu'
    have hq2_odd : Odd (q + 2) := by obtain ⟨a, ha⟩ := hq_odd; exact ⟨a + 1, by omega⟩
    exact checkTail_sound hn h27 hab hE_cases hprim (t' :: rest) (prodN * q ^ e) (q + 2) (q :: used)
      (by simp) (le_trans h100 (Nat.le_mul_of_pos_right prodN (pow_pos hq.pos e))) (by omega) hq2_odd
      (by rw [hnm]; simp [listProd, mul_assoc]) hcop_rest
      (fun x hx => hall x (by simp [hx])) (List.pairwise_cons.mp hpw).2 hrest_min hused' hrec

private lemma checkSlotsLoopE_sound {cont : ℕ → ℕ → List ℕ → Bool}
    {p prodN sigN minRem : ℕ} {used laterPs : List ℕ} (hp : p.Prime) :
    ∀ (fuel k : ℕ),
    checkSlotsLoopE cont p prodN sigN used minRem laterPs fuel (p ^ k) (powerSum p k) = true →
    ∀ e, k ≤ e →
      prodN * p ^ e * minRem < BOUND →
      (sigN * powerSum p e) % 27 ≠ 0 →
      noDivBy (powerSum p e) used = true →
      noDivBy (powerSum p e) laterPs = true →
      (p = 3 ∨ sigN % p ≠ 0) →
      cont (prodN * p ^ e) (sigN * powerSum p e) (if p == 3 then used else p :: used) = true
  | 0, _, hchk, _, _, _, _, _, _, _ => by simp [checkSlotsLoopE] at hchk
  | fuel + 1, k, hchk, e, hke, hlt, h27, hnd_u, hnd_l, hsigp => by
    unfold checkSlotsLoopE at hchk
    dsimp only at hchk
    by_cases hb : BOUND ≤ prodN * p ^ k * minRem
    · have h1 : prodN * p ^ k * minRem ≤ prodN * p ^ e * minRem :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left prodN (Nat.pow_le_pow_right hp.pos hke))
      omega
    · simp only [hb, ↓reduceIte] at hchk
      set okThis := if ((sigN * powerSum p k) % 27 != 0 && noDivBy (powerSum p k) used &&
          noDivBy (powerSum p k) laterPs && (p == 3 || sigN % p != 0)) = true then
        cont (prodN * p ^ k) (sigN * powerSum p k) (if (p == 3) = true then used else p :: used) else true
      have hok_true : okThis = true := by
        cases h : okThis
        · rw [h] at hchk; simp at hchk
        · rfl
      simp only [hok_true, ↓reduceIte] at hchk
      by_cases heq : e = k
      · subst heq
        have hcond : ((sigN * powerSum p e) % 27 != 0 && noDivBy (powerSum p e) used &&
            noDivBy (powerSum p e) laterPs && (p == 3 || sigN % p != 0)) = true := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, ne_eq]
          exact ⟨⟨⟨h27, hnd_u⟩, hnd_l⟩, hsigp⟩
        dsimp only [okThis] at hok_true
        simpa only [hcond, ↓reduceIte] using hok_true
      · have hsucc : p ^ k * p = p ^ (k + 1) := (pow_succ p k).symm
        have hps : powerSum p k * p + 1 = powerSum p (k + 1) := rfl
        rw [hsucc, hps] at hchk
        exact checkSlotsLoopE_sound hp fuel (k + 1) hchk e (by omega) hlt h27 hnd_u hnd_l hsigp

private lemma minRemProd_le {nextP rem : ℕ} :
    ∀ (slots xs ts : List (ℕ × ℕ)),
      List.Forall₂ (fun s x => 0 < x.1 ∧ s.1 = x.1 ∧ s.2 ≤ x.2) slots xs →
      ts.length = rem →
      (∀ x ∈ ts, nextP ≤ x.1 ∧ 1 ≤ x.2) →
      minRemProd slots nextP rem ≤ listProd xs * listProd ts := by
  have haux : ∀ (slots xs : List (ℕ × ℕ)) (acc : ℕ),
      List.Forall₂ (fun s x => 0 < x.1 ∧ s.1 = x.1 ∧ s.2 ≤ x.2) slots xs →
      slots.foldl (fun a s => a * s.1 ^ s.2) acc ≤ acc * listProd xs := by
    intro slots
    induction slots with
    | nil =>
      intro xs acc hfa
      cases hfa
      simp [listProd]
    | cons s rest ih =>
      intro xs acc hfa
      cases hfa with
      | cons hs hrest =>
        rename_i x xs'
        simp only [List.foldl_cons, listProd, List.map_cons, List.prod_cons]
        have h1 := ih xs' (acc * s.1 ^ s.2) hrest
        have h2 : s.1 ^ s.2 ≤ x.1 ^ x.2 := by
          rw [hs.2.1]
          exact Nat.pow_le_pow_right hs.1 hs.2.2
        calc rest.foldl (fun a s => a * s.1 ^ s.2) (acc * s.1 ^ s.2)
            ≤ (acc * s.1 ^ s.2) * listProd xs' := h1
          _ ≤ (acc * x.1 ^ x.2) * listProd xs' :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left acc h2)
          _ = acc * (x.1 ^ x.2 * listProd xs') := by ring
  intro slots xs ts hfa hlen hts
  have h1 : nextP ^ rem ≤ listProd ts := hlen ▸ listProd_ge_pow hts
  unfold minRemProd
  calc slots.foldl (fun acc s => acc * s.1 ^ s.2) (nextP ^ rem)
      ≤ nextP ^ rem * listProd xs := haux slots xs (nextP ^ rem) hfa
    _ = listProd xs * nextP ^ rem := mul_comm _ _
    _ ≤ listProd xs * listProd ts := Nat.mul_le_mul_left _ h1

private lemma checkSlots_sound {n nextP : ℕ}
    (hn : n < BOUND) (h27 : 27 ∣ n)
    (hab : 2 * n < sigma 1 n)
    (hE_cases : sigma 1 n - 2 * n = 2 ∨ sigma 1 n - 2 * n = 6 ∨ sigma 1 n - 2 * n = 18)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hnext2 : 30 ≤ nextP) (hnext_odd : Odd nextP) :
    ∀ (slots xs ts : List (ℕ × ℕ)) (prodN : ℕ) (used : List ℕ),
      1 ≤ ts.length →
      27 ≤ prodN →
      (slots = [] → 100 ≤ prodN) →
      n = prodN * (listProd xs * listProd ts) →
      prodN.Coprime (listProd xs * listProd ts) →
      (listProd xs).Coprime (listProd ts) →
      List.Forall₂ (fun s x => x.1.Prime ∧ 11 ≤ x.1 ∧ s.1 = x.1 ∧ 1 ≤ s.2 ∧ s.2 ≤ x.2) slots xs →
      xs.Pairwise (fun a b => a.1 < b.1) →
      (∀ x ∈ ts, x.1.Prime ∧ 37 ≤ x.1 ∧ Odd x.1 ∧ 1 ≤ x.2) →
      ts.Pairwise (fun a b => a.1 + 2 ≤ b.1) →
      (∀ x ∈ ts, nextP ≤ x.1) →
      (∀ u ∈ used, u.Prime ∧ 11 ≤ u ∧ u ∣ n) →
      checkSlots slots nextP ts.length prodN (sigma 1 prodN) used = true → False
  | [], xs, ts, prodN, used, hlen, _, h100, hnm, hcop, _, hfa, _, hts_all, hts_pw, hts_min, hused, hchk => by
    cases hfa
    simp only [listProd, List.map_nil, List.prod_nil, one_mul] at hnm hcop
    exact checkTail_sound hn h27 hab hE_cases hprim ts prodN nextP used hlen
      (h100 rfl) hnext2 hnext_odd hnm hcop hts_all hts_pw hts_min hused hchk
  | (p, emin) :: rest, xs, ts, prodN, used, hlen, h27p, _, hnm, hcop, hcop_xt, hfa, hpw_x, hts_all, hts_pw, hts_min, hused, hchk => by
    cases hfa with
    | cons hs hrest =>
      rename_i x xs'
      rcases x with ⟨px, e⟩
      obtain ⟨hp, h11, rfl, hemin1, hemin⟩ := hs
      have hE20 : sigma 1 n - 2 * n < 20 := by rcases hE_cases with h | h | h <;> omega
      have hE_even : 2 ∣ sigma 1 n - 2 * n := by rcases hE_cases with h | h | h <;> rw [h] <;> decide
      have hxs_prod : listProd ((p, e) :: xs') = p ^ e * listProd xs' := by simp [listProd]
      rw [hxs_prod] at hnm hcop hcop_xt
      have hcop_p : prodN.Coprime (p ^ e) := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hcop).1).1
      have hcop_rest : (prodN * p ^ e).Coprime (listProd xs' * listProd ts) := by
        have hc1 : prodN.Coprime (listProd xs' * listProd ts) :=
          Nat.Coprime.mul_right (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hcop).1).2
            (Nat.coprime_mul_iff_right.mp hcop).2
        have hc2 : (p ^ e).Coprime (listProd xs') :=
          coprime_listProd_of_forall fun y hy =>
            coprime_pow_of_prime_lt hp (by
              have hmem : ∃ s : ℕ × ℕ, (y.1.Prime ∧ 11 ≤ y.1 ∧ s.1 = y.1 ∧ 1 ≤ s.2 ∧ s.2 ≤ y.2) := by
                have := List.forall₂_iff_get.mp hrest
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
                exact ⟨rest[i]'(by omega), this.2 i (by omega) (by omega)⟩
              exact hmem.choose_spec.1) ((List.pairwise_cons.mp hpw_x).1 y hy)
        have hc3 : (p ^ e).Coprime (listProd ts) := (Nat.coprime_mul_iff_left.mp hcop_xt).1
        exact Nat.Coprime.mul_left hc1 (Nat.Coprime.mul_right hc2 hc3)
      have hcop_xt' : (listProd xs').Coprime (listProd ts) := (Nat.coprime_mul_iff_left.mp hcop_xt).2
      have hfa_pos : List.Forall₂ (fun s x => 0 < x.1 ∧ s.1 = x.1 ∧ s.2 ≤ x.2) rest xs' :=
        hrest.imp fun _ _ h => ⟨h.1.pos, h.2.2.1, h.2.2.2.2⟩
      have hminRem := minRemProd_le rest xs' ts hfa_pos rfl fun y hy => ⟨hts_min y hy, (hts_all y hy).2.2.2⟩
      have hlt_e : prodN * p ^ e * minRemProd rest nextP ts.length < BOUND := by
        have h1 : prodN * p ^ e * minRemProd rest nextP ts.length ≤ prodN * p ^ e * (listProd xs' * listProd ts) :=
          Nat.mul_le_mul_left _ hminRem
        have h2 : prodN * p ^ e * (listProd xs' * listProd ts) = n := by rw [hnm]; ring
        omega
      have hsig_n : sigma 1 n = sigma 1 (prodN * p ^ e) * sigma 1 (listProd xs' * listProd ts) := by
        have h1 : n = (prodN * p ^ e) * (listProd xs' * listProd ts) := by rw [hnm]; ring
        rw [h1, isMultiplicative_sigma.map_mul_of_coprime hcop_rest]
      have hsig_next : sigma 1 (prodN * p ^ e) = sigma 1 prodN * powerSum p e := by
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop_p, powerSum_eq_sigma hp]
      have hsig_next_dvd : sigma 1 prodN * powerSum p e ∣ sigma 1 n := by
        rw [← hsig_next, hsig_n]; exact dvd_mul_right _ _
      have h27_next : (sigma 1 prodN * powerSum p e) % 27 ≠ 0 := fun h0 =>
        not_dvd27_of_small_excess h27 hab hE20 hsig_next_dvd (Nat.dvd_of_mod_eq_zero h0)
      have hps_dvd : powerSum p e ∣ sigma 1 n := (dvd_mul_left _ _).trans hsig_next_dvd
      have hnd_u : noDivBy (powerSum p e) used = true :=
        noDivBy_of_forall fun u hu =>
          let ⟨hu_p, hu11, hu_n⟩ := hused u hu
          not_prime_dvd_of_small_excess hu_p hu11 hu_n hab hE20 hE_even hps_dvd
      have hnd_l : noDivBy (powerSum p e) (rest.map Prod.fst) = true :=
        noDivBy_of_forall fun u hu => by
          rw [List.mem_map] at hu
          obtain ⟨s, hs_mem, rfl⟩ := hu
          obtain ⟨i, hi, hsi⟩ := List.getElem_of_mem hs_mem
          have hget := List.forall₂_iff_get.mp hrest
          have hspec := hget.2 i hi (by omega)
          set y := xs'[i]'(by omega)
          have hy_mem : y ∈ xs' := List.getElem_mem _
          have hy_dvd_xs : y.1 ^ y.2 ∣ listProd xs' := by
            have hmem_map : y.1 ^ y.2 ∈ xs'.map (fun (a, b) => a ^ b) :=
              List.mem_map.mpr ⟨y, hy_mem, rfl⟩
            exact List.dvd_prod hmem_map
          have hy1 : 1 ≤ y.2 := le_trans hspec.2.2.2.1 hspec.2.2.2.2
          have hy_dvd_n : y.1 ∣ n := by
            have h1 : y.1 ∣ y.1 ^ y.2 := by simpa using pow_dvd_pow y.1 hy1
            exact (h1.trans hy_dvd_xs).trans ⟨prodN * p ^ e * listProd ts, by rw [hnm]; ring⟩
          have hsy : s.1 = y.1 := by rw [← hsi]; exact hspec.2.2.1
          rw [hsy]
          exact not_prime_dvd_of_small_excess hspec.1 hspec.2.1 hy_dvd_n hab hE20 hE_even hps_dvd
      have hp_dvd_n : p ∣ n := by
        have he1 : 1 ≤ e := by omega
        exact (by simpa using pow_dvd_pow p he1 : p ∣ p ^ e).trans
          ⟨prodN * listProd xs' * listProd ts, by rw [hnm]; ring⟩
      have hsig_prodN_dvd : sigma 1 prodN ∣ sigma 1 n := (dvd_mul_right _ _).trans hsig_next_dvd
      have hsigp : p = 3 ∨ sigma 1 prodN % p ≠ 0 :=
        Or.inr fun h0 => not_prime_dvd_of_small_excess hp h11 hp_dvd_n hab hE20 hE_even
          hsig_prodN_dvd (Nat.dvd_of_mod_eq_zero h0)
      unfold checkSlots at hchk
      have hrec := checkSlotsLoopE_sound hp 20 emin hchk e hemin hlt_e h27_next hnd_u hnd_l hsigp
      have hp_ne3 : (p == 3) = false := by simp; omega
      rw [← hsig_next] at hrec
      simp only [hp_ne3, Bool.false_eq_true, ↓reduceIte] at hrec
      have hused' : ∀ u ∈ p :: used, u.Prime ∧ 11 ≤ u ∧ u ∣ n := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨hp, h11, hp_dvd_n⟩
        · exact hused u hu'
      have hpe_ge11 : 11 ≤ p ^ e := h11.trans (Nat.le_self_pow (by omega) p)
      have hprod_ge297 : 297 ≤ prodN * p ^ e := le_trans (by decide : 297 ≤ 27 * 11) (Nat.mul_le_mul h27p hpe_ge11)
      exact checkSlots_sound hn h27 hab hE_cases hprim hnext2 hnext_odd rest xs' ts (prodN * p ^ e) (p :: used)
        hlen (by omega) (fun _ => by omega) (by rw [hnm]; ring) hcop_rest hcop_xt' hrest
        (List.pairwise_cons.mp hpw_x).2 hts_all hts_pw hts_min hused' hrec

/- ### Section 7: Kernel-verified shards for Box 1 and Box 2 (e0 ∈ {3..19}) -/

private lemma box1_easy_e0 :
    ([4, 5, 8, 9, 10, 11, 14, 17, 19] : List ℕ).all checkBox1ForE0 = true := by
  decide +kernel

private lemma box2_easy_e0 :
    ([4, 5, 8, 9, 10, 11, 14, 17, 19] : List ℕ).all checkBox2ForE0 = true := by
  decide +kernel

private lemma box1_small_e0 :
    ([12, 13, 15, 16, 18] : List ℕ).all checkBox1ForE0 = true := by
  decide +kernel

private lemma box2_small_e0 :
    ([12, 13, 15, 16, 18] : List ℕ).all checkBox2ForE0 = true := by
  decide +kernel

private lemma box1_e7 : checkBox1ForE0 7 = true := by decide +kernel
private lemma box1_e6 : checkBox1ForE0 6 = true := by decide +kernel
private lemma box1_e3 : checkBox1ForE0 3 = true := by decide +kernel

private lemma box2_e7 : checkBox2ForE0 7 = true := by decide +kernel
private lemma box2_e6 : checkBox2ForE0 6 = true := by decide +kernel
private lemma box2_e3 : checkBox2ForE0 3 = true := by decide +kernel

private lemma box1_all_e0 {e0 : ℕ} (hlo : 3 ≤ e0) (hhi : e0 ≤ 19) :
    checkBox1ForE0 e0 = true := by
  interval_cases e0
  · exact box1_e3
  · exact List.all_eq_true.mp box1_easy_e0 4 (by decide)
  · exact List.all_eq_true.mp box1_easy_e0 5 (by decide)
  · exact box1_e6
  · exact box1_e7
  · exact List.all_eq_true.mp box1_easy_e0 8 (by decide)
  · exact List.all_eq_true.mp box1_easy_e0 9 (by decide)
  · exact List.all_eq_true.mp box1_easy_e0 10 (by decide)
  · exact List.all_eq_true.mp box1_easy_e0 11 (by decide)
  · exact List.all_eq_true.mp box1_small_e0 12 (by decide)
  · exact List.all_eq_true.mp box1_small_e0 13 (by decide)
  · exact List.all_eq_true.mp box1_easy_e0 14 (by decide)
  · exact List.all_eq_true.mp box1_small_e0 15 (by decide)
  · exact List.all_eq_true.mp box1_small_e0 16 (by decide)
  · exact List.all_eq_true.mp box1_easy_e0 17 (by decide)
  · exact List.all_eq_true.mp box1_small_e0 18 (by decide)
  · exact List.all_eq_true.mp box1_easy_e0 19 (by decide)

private lemma box2_all_e0 {e0 : ℕ} (hlo : 3 ≤ e0) (hhi : e0 ≤ 19) :
    checkBox2ForE0 e0 = true := by
  interval_cases e0
  · exact box2_e3
  · exact List.all_eq_true.mp box2_easy_e0 4 (by decide)
  · exact List.all_eq_true.mp box2_easy_e0 5 (by decide)
  · exact box2_e6
  · exact box2_e7
  · exact List.all_eq_true.mp box2_easy_e0 8 (by decide)
  · exact List.all_eq_true.mp box2_easy_e0 9 (by decide)
  · exact List.all_eq_true.mp box2_easy_e0 10 (by decide)
  · exact List.all_eq_true.mp box2_easy_e0 11 (by decide)
  · exact List.all_eq_true.mp box2_small_e0 12 (by decide)
  · exact List.all_eq_true.mp box2_small_e0 13 (by decide)
  · exact List.all_eq_true.mp box2_easy_e0 14 (by decide)
  · exact List.all_eq_true.mp box2_small_e0 15 (by decide)
  · exact List.all_eq_true.mp box2_small_e0 16 (by decide)
  · exact List.all_eq_true.mp box2_easy_e0 17 (by decide)
  · exact List.all_eq_true.mp box2_small_e0 18 (by decide)
  · exact List.all_eq_true.mp box2_easy_e0 19 (by decide)

/- ### Section 8: Closing Box 1 and Box 2 and proving OMA.solution -/

private lemma excess_cases_of_lt20 {n q5 q6 q7 q8 e0 e1 e2 e3 e4 e5 e6 e7 e8 : ℕ}
    (hn : n < 10 ^ 21) (ha : n.Abundant) (hnp : ¬ n.Pseudoperfect)
    (he0 : 3 ≤ e0) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hq5 : q5.Prime) (hq6 : q6.Prime) (hq7 : q7.Prime) (hq8 : q8.Prime)
    (h37 : 37 ≤ q5) (h41 : 41 ≤ q6) (h43 : 43 ≤ q7) (h47 : 47 ≤ q8)
    (h56 : q5 < q6) (h67 : q6 < q7) (h78 : q7 < q8)
    (hn_eq : n = 3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 *
      q5 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8)
    (hE_lt20 : sigma 1 n - 2 * n < 20) :
    sigma 1 n - 2 * n = 2 ∨ sigma 1 n - 2 * n = 6 ∨ sigma 1 n - 2 * n = 18 := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp29 : Nat.Prime 29 := by decide
  set m := 3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 * q5 ^ e5 * q6 ^ e6 * q7 ^ e7
  have hnm : n = m * q8 ^ e8 := hn_eq
  have hq8_ge : 47 ≤ q8 ^ e8 := h47.trans (Nat.le_self_pow (by omega) q8)
  have hm_lt47 : m * 47 < 10 ^ 21 := by
    have := Nat.mul_le_mul_left m hq8_ge; omega
  have h4sigm : 4 ∣ sigma 1 m :=
    four_dvd_sigma_m hm_lt47 he0 he1 he2 he3 he4 he5 he6 he7 hq5 hq6 hq7 h37 h41 h43 h56 h67 rfl
  have hcop_mq : m.Coprime (q8 ^ e8) := by
    have hc : q8.Coprime m :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
          ((Nat.coprime_primes hq8 hp3).mpr (by omega) |>.pow_right e0)
          ((Nat.coprime_primes hq8 hp11).mpr (by omega) |>.pow_right e1))
        ((Nat.coprime_primes hq8 hp13).mpr (by omega) |>.pow_right e2))
        ((Nat.coprime_primes hq8 hp23).mpr (by omega) |>.pow_right e3))
        ((Nat.coprime_primes hq8 hp29).mpr (by omega) |>.pow_right e4))
        ((Nat.coprime_primes hq8 hq5).mpr (by omega) |>.pow_right e5))
        ((Nat.coprime_primes hq8 hq6).mpr (by omega) |>.pow_right e6))
        ((Nat.coprime_primes hq8 hq7).mpr (by omega) |>.pow_right e7)
    exact hc.symm.pow_right e8
  have h4sign : 4 ∣ sigma 1 n := by
    rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcop_mq]
    exact dvd_mul_of_dvd_left h4sigm _
  have hn_odd : Odd n := by
    rw [hn_eq]
    exact Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul
      (odd_pow_of_prime_ge3 hp3 (by decide)) (odd_pow_of_prime_ge3 hp11 (by decide)))
      (odd_pow_of_prime_ge3 hp13 (by decide))) (odd_pow_of_prime_ge3 hp23 (by decide)))
      (odd_pow_of_prime_ge3 hp29 (by decide))) (odd_pow_of_prime_ge3 hq5 (by omega)))
      (odd_pow_of_prime_ge3 hq6 (by omega))) (odd_pow_of_prime_ge3 hq7 (by omega)))
      (odd_pow_of_prime_ge3 hq8 (by omega))
  have hab : 2 * n < sigma 1 n := by
    unfold Nat.Abundant at ha
    have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [← sigma_one_apply] at htot; omega
  have hE_mod4 : (sigma 1 n - 2 * n) % 4 = 2 := by
    obtain ⟨k, hk⟩ := h4sign; obtain ⟨t, ht⟩ := hn_odd; omega
  have h91113 : 9 * 11 * 13 ∣ n := by
    rw [hn_eq]
    have h9 : 9 ∣ 3 ^ e0 := (by decide : 9 ∣ 3 ^ 3).trans (pow_dvd_pow 3 he0)
    have h11 : 11 ∣ 11 ^ e1 := by simpa only [pow_one] using pow_dvd_pow 11 he1
    have h13 : 13 ∣ 13 ^ e2 := by simpa only [pow_one] using pow_dvd_pow 13 he2
    obtain ⟨a0, ha0⟩ := h9; obtain ⟨a1, ha1⟩ := h11; obtain ⟨a2, ha2⟩ := h13
    exact ⟨a0 * a1 * a2 * 23 ^ e3 * 29 ^ e4 * q5 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8, by
      dsimp [m]; rw [ha0, ha1, ha2]; ring⟩
  have hn_gt13 : 13 < n := by
    have h1 : 9 * 11 * 13 ≤ n := Nat.le_of_dvd ha.pos h91113
    omega
  set E := sigma 1 n - 2 * n
  have hE_pos : 0 < E := by omega
  have hnot_in : E ∉ ([1, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17] : List ℕ) := fun hmem => by
    obtain ⟨t, ht, hts⟩ := small19_subset h91113 hn_gt13 hmem
    exact hnp (pseudoperfect_of_excess_subset ha ht hts)
  have : E = 2 ∨ E = 6 ∨ E = 18 := by
    interval_cases E <;> simp_all
  exact this

private lemma prime_ge41_of_ge39 {q : ℕ} (hq : q.Prime) (h39 : 39 ≤ q) : 41 ≤ q := by
  by_contra! hlt
  have : q = 39 ∨ q = 40 := by omega
  rcases this with rfl | rfl <;> exact absurd hq (by decide)

private lemma prime_ge47_of_ge45 {q : ℕ} (hq : q.Prime) (h45 : 45 ≤ q) : 47 ≤ q := by
  by_contra! hlt
  have : q = 45 ∨ q = 46 := by omega
  rcases this with rfl | rfl <;> exact absurd hq (by decide)

private lemma e0_le_19 {n q5 q6 q7 q8 e0 e1 e2 e3 e4 e5 e6 e7 e8 : ℕ}
    (hn : n < 10 ^ 21)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (h37 : 37 ≤ q5) (h41 : 41 ≤ q6) (h43 : 43 ≤ q7) (h47 : 47 ≤ q8)
    (hn_eq : n = 3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 *
      q5 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8) :
    e0 ≤ 19 := by
  by_contra! h20
  have h1 : 3 ^ 20 ≤ 3 ^ e0 := Nat.pow_le_pow_right (by decide) h20
  have h2 : 11 ≤ 11 ^ e1 := Nat.le_self_pow (by omega) 11
  have h3 : 13 ≤ 13 ^ e2 := Nat.le_self_pow (by omega) 13
  have h4 : 23 ≤ 23 ^ e3 := Nat.le_self_pow (by omega) 23
  have h5 : 29 ≤ 29 ^ e4 := Nat.le_self_pow (by omega) 29
  have h6 : 37 ≤ q5 ^ e5 := h37.trans (Nat.le_self_pow (by omega) q5)
  have h7 : 41 ≤ q6 ^ e6 := h41.trans (Nat.le_self_pow (by omega) q6)
  have h8 : 43 ≤ q7 ^ e7 := h43.trans (Nat.le_self_pow (by omega) q7)
  have h9 : 47 ≤ q8 ^ e8 := h47.trans (Nat.le_self_pow (by omega) q8)
  have hprod : 3 ^ 20 * 11 * 13 * 23 * 29 * 37 * 41 * 43 * 47 ≤ n := by
    rw [hn_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7) h8) h9
  have hnum : 10 ^ 21 ≤ 3 ^ 20 * 11 * 13 * 23 * 29 * 37 * 41 * 43 * 47 := by norm_num
  omega

end OMA.OddWeird9H4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1.H4
  dsimp only
  constructor
  · -- Box 1: [(3,3), (11,1), (13,1), (23,1), (29,1), (37,1)], next=39, remaining=3
    intro xs ys ⟨hfa, hfold, hlen⟩ _ hn hweird hprim
    rcases xs with _ | ⟨⟨p0, e0⟩, xs⟩; · cases hfa
    rcases List.forall₂_cons.mp hfa with ⟨hs0, hfa1⟩
    rcases xs with _ | ⟨⟨p1, e1⟩, xs⟩; · cases hfa1
    rcases List.forall₂_cons.mp hfa1 with ⟨hs1, hfa2⟩
    rcases xs with _ | ⟨⟨p2, e2⟩, xs⟩; · cases hfa2
    rcases List.forall₂_cons.mp hfa2 with ⟨hs2, hfa3⟩
    rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hfa3
    rcases List.forall₂_cons.mp hfa3 with ⟨hs3, hfa4⟩
    rcases xs with _ | ⟨⟨p4, e4⟩, xs⟩; · cases hfa4
    rcases List.forall₂_cons.mp hfa4 with ⟨hs4, hfa5⟩
    rcases xs with _ | ⟨⟨p5, e5⟩, xs⟩; · cases hfa5
    rcases List.forall₂_cons.mp hfa5 with ⟨hs5, hfa6⟩
    cases hfa6
    dsimp only at hs0 hs1 hs2 hs3 hs4 hs5
    obtain ⟨_, hp0, he0, _⟩ := hs0; subst hp0
    obtain ⟨_, hp1, he1, _⟩ := hs1; subst hp1
    obtain ⟨_, hp2, he2, _⟩ := hs2; subst hp2
    obtain ⟨_, hp3, he3, _⟩ := hs3; subst hp3
    obtain ⟨_, hp4, he4, _⟩ := hs4; subst hp4
    obtain ⟨_, hp5, he5, _⟩ := hs5; subst hp5
    rcases ys with _ | ⟨y6, ys1⟩; · simp at hlen
    rcases ys1 with _ | ⟨y7, ys2⟩; · simp at hlen
    rcases ys2 with _ | ⟨y8, ys3⟩; · simp at hlen
    rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hlen
    rcases y6 with ⟨q6, e6⟩; rcases y7 with ⟨q7, e7⟩; rcases y8 with ⟨q8, e8⟩
    simp only [List.foldr_cons, List.foldr_nil] at hfold
    obtain ⟨hq6_39, _, hq6, hq6_odd, he6, hq7_ge, _, hq7, hq7_odd, he7, hq8_ge, _, hq8, hq8_odd, he8, _⟩ := hfold
    have h41 : 41 ≤ q6 := OMA.OddWeird9H4.prime_ge41_of_ge39 hq6 hq6_39
    have h43 : 43 ≤ q7 := by omega
    have h47 : 47 ≤ q8 := OMA.OddWeird9H4.prime_ge47_of_ge45 hq8 (by omega)
    set n := (([(3, e0), (11, e1), (13, e2), (23, e3), (29, e4), (37, e5)] ++
      [(q6, e6), (q7, e7), (q8, e8)] : List (ℕ × ℕ)).map fun (p, e) => p ^ e).prod
    have hn_eq : n = 3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 *
        37 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8 := by
      dsimp only [n]; simp [mul_assoc]
    obtain ⟨ha, hnp⟩ := hweird
    by_cases hE20 : 20 ≤ ArithmeticFunction.sigma 1 n - 2 * n
    · exact hnp (OMA.OddWeird9H4.partA_large_excess hn ha hprim he0 he1 he2 he3 he4 he5 he6 he7 he8
        (by decide : Nat.Prime 37) hq6 hq7 hq8 le_rfl h41 h43 h47 (by omega) (by omega) (by omega)
        hn_eq hE20)
    · have hE_cases := OMA.OddWeird9H4.excess_cases_of_lt20 hn ha hnp he0 he1 he2 he3 he4 he5 he6 he7 he8
        (by decide : Nat.Prime 37) hq6 hq7 hq8 le_rfl h41 h43 h47 (by omega) (by omega) (by omega)
        hn_eq (by omega)
      have he0_le19 := OMA.OddWeird9H4.e0_le_19 hn he1 he2 he3 he4 he5 he6 he7 he8 le_rfl h41 h43 h47 hn_eq
      have hchk0 := OMA.OddWeird9H4.box1_all_e0 he0 he0_le19
      have hab : 2 * n < ArithmeticFunction.sigma 1 n := by
        unfold Nat.Abundant at ha
        have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
        rw [← ArithmeticFunction.sigma_one_apply] at htot; omega
      have h27 : 27 ∣ n := (pow_dvd_pow 3 he0).trans
        ⟨11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 * 37 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8, by rw [hn_eq]; ring⟩
      have hE20' : ArithmeticFunction.sigma 1 n - 2 * n < 20 := by omega
      have hE_even : 2 ∣ ArithmeticFunction.sigma 1 n - 2 * n := by rcases hE_cases with h | h | h <;> rw [h] <;> decide
      set xs1 : List (ℕ × ℕ) := [(11, e1), (13, e2), (23, e3), (29, e4), (37, e5)]
      set ts1 : List (ℕ × ℕ) := [(q6, e6), (q7, e7), (q8, e8)]
      have hcop0 : (3 ^ e0).Coprime (OMA.OddWeird9H4.listProd xs1 * OMA.OddWeird9H4.listProd ts1) := by
        dsimp [xs1, ts1, OMA.OddWeird9H4.listProd]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        refine Nat.Coprime.mul_right ?_ ?_
        · exact Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three (by decide) (by decide))
            (Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three (by decide) (by decide))
            (Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three (by decide) (by decide))
            (Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three (by decide) (by decide))
              (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three (by decide) (by decide)))))
        · exact Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three hq6 (by omega))
            (Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three hq7 (by omega))
              (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three hq8 (by omega)))
      have hcop_xt : (OMA.OddWeird9H4.listProd xs1).Coprime (OMA.OddWeird9H4.listProd ts1) := by
        dsimp [xs1, ts1, OMA.OddWeird9H4.listProd]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have hq : ∀ p e, p.Prime → p ≤ 37 → (p ^ e).Coprime (q6 ^ e6 * (q7 ^ e7 * q8 ^ e8)) := fun p e hp hle =>
          Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt hp hq6 (by omega))
            (Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt hp hq7 (by omega))
              (OMA.OddWeird9H4.coprime_pow_of_prime_lt hp hq8 (by omega)))
        exact Nat.Coprime.mul_left (hq 11 e1 (by decide) (by decide))
          (Nat.Coprime.mul_left (hq 13 e2 (by decide) (by decide))
          (Nat.Coprime.mul_left (hq 23 e3 (by decide) (by decide))
          (Nat.Coprime.mul_left (hq 29 e4 (by decide) (by decide))
            (hq 37 e5 (by decide) (by decide)))))
      have hnm1 : n = 3 ^ e0 * (OMA.OddWeird9H4.listProd xs1 * OMA.OddWeird9H4.listProd ts1) := by
        rw [hn_eq]; dsimp [xs1, ts1, OMA.OddWeird9H4.listProd]; simp [mul_assoc]
      have hsp_dvd : OMA.OddWeird9H4.powerSum 3 e0 ∣ ArithmeticFunction.sigma 1 n := by
        rw [OMA.OddWeird9H4.powerSum_eq_sigma Nat.prime_three, hnm1,
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop0]
        exact dvd_mul_right _ _
      have hsp27 : OMA.OddWeird9H4.powerSum 3 e0 % 27 ≠ 0 := fun h0 =>
        OMA.OddWeird9H4.not_dvd27_of_small_excess h27 hab hE20' hsp_dvd (Nat.dvd_of_mod_eq_zero h0)
      have hsp_nd : OMA.OddWeird9H4.noDivBy (OMA.OddWeird9H4.powerSum 3 e0) [11, 13, 23, 29, 37] = true :=
        OMA.OddWeird9H4.noDivBy_of_forall fun p hp_mem => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
          rcases hp_mem with rfl | rfl | rfl | rfl | rfl
          · exact OMA.OddWeird9H4.not_prime_dvd_of_small_excess (by decide) (by decide)
              ((show 11 ∣ 11 ^ e1 from dvd_pow_self 11 (by omega)).trans
                ⟨3 ^ e0 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 * 37 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8, by rw [hn_eq]; ring⟩)
              hab hE20' hE_even hsp_dvd
          · exact OMA.OddWeird9H4.not_prime_dvd_of_small_excess (by decide) (by decide)
              ((show 13 ∣ 13 ^ e2 from dvd_pow_self 13 (by omega)).trans
                ⟨3 ^ e0 * 11 ^ e1 * 23 ^ e3 * 29 ^ e4 * 37 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8, by rw [hn_eq]; ring⟩)
              hab hE20' hE_even hsp_dvd
          · exact OMA.OddWeird9H4.not_prime_dvd_of_small_excess (by decide) (by decide)
              ((show 23 ∣ 23 ^ e3 from dvd_pow_self 23 (by omega)).trans
                ⟨3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 29 ^ e4 * 37 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8, by rw [hn_eq]; ring⟩)
              hab hE20' hE_even hsp_dvd
          · exact OMA.OddWeird9H4.not_prime_dvd_of_small_excess (by decide) (by decide)
              ((show 29 ∣ 29 ^ e4 from dvd_pow_self 29 (by omega)).trans
                ⟨3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 37 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8, by rw [hn_eq]; ring⟩)
              hab hE20' hE_even hsp_dvd
          · exact OMA.OddWeird9H4.not_prime_dvd_of_small_excess (by decide) (by decide)
              ((show 37 ∣ 37 ^ e5 from dvd_pow_self 37 (by omega)).trans
                ⟨3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8, by rw [hn_eq]; ring⟩)
              hab hE20' hE_even hsp_dvd
      unfold OMA.OddWeird9H4.checkBox1ForE0 at hchk0
      have hcond : ((OMA.OddWeird9H4.powerSum 3 e0 % 27 == 0) ||
          !OMA.OddWeird9H4.noDivBy (OMA.OddWeird9H4.powerSum 3 e0) [11, 13, 23, 29, 37]) = false := by
        simp [hsp27, hsp_nd]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk0
      rw [OMA.OddWeird9H4.powerSum_eq_sigma Nat.prime_three] at hchk0
      exact OMA.OddWeird9H4.checkSlots_sound hn h27 hab hE_cases hprim (by decide) (by decide)
        [(11, 1), (13, 1), (23, 1), (29, 1), (37, 1)] xs1 ts1 (3 ^ e0) []
        (by simp [ts1]) (show 3 ^ 3 ≤ 3 ^ e0 from Nat.pow_le_pow_right (by decide) he0) (by intro h; simp at h) hnm1 hcop0 hcop_xt
        (List.Forall₂.cons ⟨by dsimp only; decide, by dsimp only; decide, rfl, by decide, he1⟩
          (List.Forall₂.cons ⟨by dsimp only; decide, by dsimp only; decide, rfl, by decide, he2⟩
          (List.Forall₂.cons ⟨by dsimp only; decide, by dsimp only; decide, rfl, by decide, he3⟩
          (List.Forall₂.cons ⟨by dsimp only; decide, by dsimp only; decide, rfl, by decide, he4⟩
          (List.Forall₂.cons ⟨by dsimp only; decide, by dsimp only; decide, rfl, by decide, he5⟩ List.Forall₂.nil)))))
        (by simp [xs1])
        (fun x hx => by
          simp only [ts1, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨hq6, by omega, hq6_odd, he6⟩
          · exact ⟨hq7, by omega, hq7_odd, he7⟩
          · exact ⟨hq8, by omega, hq8_odd, he8⟩)
        (List.pairwise_cons.mpr ⟨fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> dsimp only <;> omega,
          List.pairwise_cons.mpr ⟨fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl; dsimp only; omega,
          List.pairwise_singleton _ _⟩⟩)
        (fun x hx => by
          simp only [ts1, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> omega)
        (fun _ hu => by simp at hu) hchk0
  · -- Box 2: [(3,3), (11,1), (13,1), (23,1), (29,1)], next=45, remaining=4
    intro xs ys ⟨hfa, hfold, hlen⟩ _ hn hweird hprim
    rcases xs with _ | ⟨⟨p0, e0⟩, xs⟩; · cases hfa
    rcases List.forall₂_cons.mp hfa with ⟨hs0, hfa1⟩
    rcases xs with _ | ⟨⟨p1, e1⟩, xs⟩; · cases hfa1
    rcases List.forall₂_cons.mp hfa1 with ⟨hs1, hfa2⟩
    rcases xs with _ | ⟨⟨p2, e2⟩, xs⟩; · cases hfa2
    rcases List.forall₂_cons.mp hfa2 with ⟨hs2, hfa3⟩
    rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hfa3
    rcases List.forall₂_cons.mp hfa3 with ⟨hs3, hfa4⟩
    rcases xs with _ | ⟨⟨p4, e4⟩, xs⟩; · cases hfa4
    rcases List.forall₂_cons.mp hfa4 with ⟨hs4, hfa5⟩
    cases hfa5
    dsimp only at hs0 hs1 hs2 hs3 hs4
    obtain ⟨_, hp0, he0, _⟩ := hs0; subst hp0
    obtain ⟨_, hp1, he1, _⟩ := hs1; subst hp1
    obtain ⟨_, hp2, he2, _⟩ := hs2; subst hp2
    obtain ⟨_, hp3, he3, _⟩ := hs3; subst hp3
    obtain ⟨_, hp4, he4, _⟩ := hs4; subst hp4
    rcases ys with _ | ⟨y5, ys1⟩; · simp at hlen
    rcases ys1 with _ | ⟨y6, ys2⟩; · simp at hlen
    rcases ys2 with _ | ⟨y7, ys3⟩; · simp at hlen
    rcases ys3 with _ | ⟨y8, ys4⟩; · simp at hlen
    rcases ys4 with _ | ⟨_, _⟩; swap; · simp at hlen
    rcases y5 with ⟨q5, e5⟩; rcases y6 with ⟨q6, e6⟩; rcases y7 with ⟨q7, e7⟩; rcases y8 with ⟨q8, e8⟩
    simp only [List.foldr_cons, List.foldr_nil] at hfold
    obtain ⟨hq5_45, _, hq5, hq5_odd, he5, hq6_ge, _, hq6, hq6_odd, he6,
      hq7_ge, _, hq7, hq7_odd, he7, hq8_ge, _, hq8, hq8_odd, he8, _⟩ := hfold
    have h47_q5 : 47 ≤ q5 := OMA.OddWeird9H4.prime_ge47_of_ge45 hq5 hq5_45
    set n := (([(3, e0), (11, e1), (13, e2), (23, e3), (29, e4)] ++
      [(q5, e5), (q6, e6), (q7, e7), (q8, e8)] : List (ℕ × ℕ)).map fun (p, e) => p ^ e).prod
    have hn_eq : n = 3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 *
        q5 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8 := by
      dsimp only [n]; simp [mul_assoc]
    obtain ⟨ha, hnp⟩ := hweird
    by_cases hE20 : 20 ≤ ArithmeticFunction.sigma 1 n - 2 * n
    · exact hnp (OMA.OddWeird9H4.partA_large_excess hn ha hprim he0 he1 he2 he3 he4 he5 he6 he7 he8
        hq5 hq6 hq7 hq8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hn_eq hE20)
    · have hE_cases := OMA.OddWeird9H4.excess_cases_of_lt20 hn ha hnp he0 he1 he2 he3 he4 he5 he6 he7 he8
        hq5 hq6 hq7 hq8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hn_eq (by omega)
      have he0_le19 := OMA.OddWeird9H4.e0_le_19 hn he1 he2 he3 he4 he5 he6 he7 he8
        (by omega) (by omega) (by omega) (by omega) hn_eq
      have hchk0 := OMA.OddWeird9H4.box2_all_e0 he0 he0_le19
      have hab : 2 * n < ArithmeticFunction.sigma 1 n := by
        unfold Nat.Abundant at ha
        have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
        rw [← ArithmeticFunction.sigma_one_apply] at htot; omega
      have h27 : 27 ∣ n := (pow_dvd_pow 3 he0).trans
        ⟨11 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 * q5 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8, by rw [hn_eq]; ring⟩
      have hE20' : ArithmeticFunction.sigma 1 n - 2 * n < 20 := by omega
      have hE_even : 2 ∣ ArithmeticFunction.sigma 1 n - 2 * n := by rcases hE_cases with h | h | h <;> rw [h] <;> decide
      set xs2 : List (ℕ × ℕ) := [(11, e1), (13, e2), (23, e3), (29, e4)]
      set ts2 : List (ℕ × ℕ) := [(q5, e5), (q6, e6), (q7, e7), (q8, e8)]
      have hcop0 : (3 ^ e0).Coprime (OMA.OddWeird9H4.listProd xs2 * OMA.OddWeird9H4.listProd ts2) := by
        dsimp [xs2, ts2, OMA.OddWeird9H4.listProd]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        refine Nat.Coprime.mul_right ?_ ?_
        · exact Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three (by decide) (by decide))
            (Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three (by decide) (by decide))
            (Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three (by decide) (by decide))
              (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three (by decide) (by decide))))
        · exact Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three hq5 (by omega))
            (Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three hq6 (by omega))
            (Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three hq7 (by omega))
              (OMA.OddWeird9H4.coprime_pow_of_prime_lt Nat.prime_three hq8 (by omega))))
      have hcop_xt : (OMA.OddWeird9H4.listProd xs2).Coprime (OMA.OddWeird9H4.listProd ts2) := by
        dsimp [xs2, ts2, OMA.OddWeird9H4.listProd]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have hq : ∀ p e, p.Prime → p ≤ 29 → (p ^ e).Coprime (q5 ^ e5 * (q6 ^ e6 * (q7 ^ e7 * q8 ^ e8))) := fun p e hp hle =>
          Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt hp hq5 (by omega))
            (Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt hp hq6 (by omega))
            (Nat.Coprime.mul_right (OMA.OddWeird9H4.coprime_pow_of_prime_lt hp hq7 (by omega))
              (OMA.OddWeird9H4.coprime_pow_of_prime_lt hp hq8 (by omega))))
        exact Nat.Coprime.mul_left (hq 11 e1 (by decide) (by decide))
          (Nat.Coprime.mul_left (hq 13 e2 (by decide) (by decide))
          (Nat.Coprime.mul_left (hq 23 e3 (by decide) (by decide))
            (hq 29 e4 (by decide) (by decide))))
      have hnm2 : n = 3 ^ e0 * (OMA.OddWeird9H4.listProd xs2 * OMA.OddWeird9H4.listProd ts2) := by
        rw [hn_eq]; dsimp [xs2, ts2, OMA.OddWeird9H4.listProd]; simp [mul_assoc]
      have hsp_dvd : OMA.OddWeird9H4.powerSum 3 e0 ∣ ArithmeticFunction.sigma 1 n := by
        rw [OMA.OddWeird9H4.powerSum_eq_sigma Nat.prime_three, hnm2,
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop0]
        exact dvd_mul_right _ _
      have hsp27 : OMA.OddWeird9H4.powerSum 3 e0 % 27 ≠ 0 := fun h0 =>
        OMA.OddWeird9H4.not_dvd27_of_small_excess h27 hab hE20' hsp_dvd (Nat.dvd_of_mod_eq_zero h0)
      have hsp_nd : OMA.OddWeird9H4.noDivBy (OMA.OddWeird9H4.powerSum 3 e0) [11, 13, 23, 29] = true :=
        OMA.OddWeird9H4.noDivBy_of_forall fun p hp_mem => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
          rcases hp_mem with rfl | rfl | rfl | rfl
          · exact OMA.OddWeird9H4.not_prime_dvd_of_small_excess (by decide) (by decide)
              ((show 11 ∣ 11 ^ e1 from dvd_pow_self 11 (by omega)).trans
                ⟨3 ^ e0 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 * q5 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8, by rw [hn_eq]; ring⟩)
              hab hE20' hE_even hsp_dvd
          · exact OMA.OddWeird9H4.not_prime_dvd_of_small_excess (by decide) (by decide)
              ((show 13 ∣ 13 ^ e2 from dvd_pow_self 13 (by omega)).trans
                ⟨3 ^ e0 * 11 ^ e1 * 23 ^ e3 * 29 ^ e4 * q5 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8, by rw [hn_eq]; ring⟩)
              hab hE20' hE_even hsp_dvd
          · exact OMA.OddWeird9H4.not_prime_dvd_of_small_excess (by decide) (by decide)
              ((show 23 ∣ 23 ^ e3 from dvd_pow_self 23 (by omega)).trans
                ⟨3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 29 ^ e4 * q5 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8, by rw [hn_eq]; ring⟩)
              hab hE20' hE_even hsp_dvd
          · exact OMA.OddWeird9H4.not_prime_dvd_of_small_excess (by decide) (by decide)
              ((show 29 ∣ 29 ^ e4 from dvd_pow_self 29 (by omega)).trans
                ⟨3 ^ e0 * 11 ^ e1 * 13 ^ e2 * 23 ^ e3 * q5 ^ e5 * q6 ^ e6 * q7 ^ e7 * q8 ^ e8, by rw [hn_eq]; ring⟩)
              hab hE20' hE_even hsp_dvd
      unfold OMA.OddWeird9H4.checkBox2ForE0 at hchk0
      have hcond : ((OMA.OddWeird9H4.powerSum 3 e0 % 27 == 0) ||
          !OMA.OddWeird9H4.noDivBy (OMA.OddWeird9H4.powerSum 3 e0) [11, 13, 23, 29]) = false := by
        simp [hsp27, hsp_nd]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk0
      rw [OMA.OddWeird9H4.powerSum_eq_sigma Nat.prime_three] at hchk0
      exact OMA.OddWeird9H4.checkSlots_sound hn h27 hab hE_cases hprim (by decide) (by decide)
        [(11, 1), (13, 1), (23, 1), (29, 1)] xs2 ts2 (3 ^ e0) []
        (by simp [ts2]) (show 3 ^ 3 ≤ 3 ^ e0 from Nat.pow_le_pow_right (by decide) he0) (by intro h; simp at h) hnm2 hcop0 hcop_xt
        (List.Forall₂.cons ⟨by dsimp only; decide, by dsimp only; decide, rfl, by decide, he1⟩
          (List.Forall₂.cons ⟨by dsimp only; decide, by dsimp only; decide, rfl, by decide, he2⟩
          (List.Forall₂.cons ⟨by dsimp only; decide, by dsimp only; decide, rfl, by decide, he3⟩
          (List.Forall₂.cons ⟨by dsimp only; decide, by dsimp only; decide, rfl, by decide, he4⟩ List.Forall₂.nil))))
        (by simp [xs2])
        (fun x hx => by
          simp only [ts2, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨hq5, by omega, hq5_odd, he5⟩
          · exact ⟨hq6, by omega, hq6_odd, he6⟩
          · exact ⟨hq7, by omega, hq7_odd, he7⟩
          · exact ⟨hq8, by omega, hq8_odd, he8⟩)
        (List.pairwise_cons.mpr ⟨fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> dsimp only <;> omega,
          List.pairwise_cons.mpr ⟨fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> dsimp only <;> omega,
          List.pairwise_cons.mpr ⟨fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl; dsimp only; omega,
          List.pairwise_singleton _ _⟩⟩⟩)
        (fun x hx => by
          simp only [ts2, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> omega)
        (fun _ hu => by simp at hu) hchk0
