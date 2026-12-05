/-
Erdős Problem #677 — Lower-Half Multi-Scale Prime-Free Window & Semiprime Transfer
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1


-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1

/-!
Erdos Problem 677: Lower-Half Scaled Prime-Free Window and Semiprime Transfer in Pure Nat

Completely elementary, unconditional, pure-`ℕ` formalization in Lean 4.33.1
(zero `Real`, zero `log`, zero prime lists):

1. `scaled_window_iff_div`:
   For `1 ≤ r`, `(m < r * p ∧ r * p ≤ m + k) ↔ (m / r < p ∧ p ≤ (m + k) / r)`.
2. `scaled_prime_in_window_ne_lcmInterval` and `scaled_prime_in_window_ne_lcmInterval_div`:
   For any `1 ≤ k`, `n + k ≤ m`, `1 ≤ r`, and prime `p > (m - n) + k - 1`,
   if `m < r * p ≤ m + k` (equivalently `m / r < p ≤ (m + k) / r`), then
   `Finset.lcmInterval m k ≠ Finset.lcmInterval n k`.
3. `scaled_prime_in_full_window_ne_lcmInterval` and `semiprime_in_interval_ne_lcmInterval`:
   When `r * ((m - n) + k - 1) ≤ m`, every prime in `(m / r, (m + k) / r]` automatically
   exceeds `(m - n) + k - 1` and kills the collision; in particular, any semiprime
   `q * p ∈ Ioc m (m + k)` with `p > (m - n) + k - 1` kills the collision.
4. `double_prime_window_ne_lcmInterval`, `double_prime_window_full_ne_lcmInterval`,
   `triple_prime_window_ne_lcmInterval`, `triple_prime_window_full_ne_lcmInterval`:
   Explicit `r = 2` (lower-half) and `r = 3` (lower-third) specializations together with
   exact linear regime equivalences (`double_window_active_iff`, `double_window_full_iff`,
   `triple_window_active_iff`, `triple_window_full_iff`).
5. `multi_scale_prime_free_product_bound`, `multi_scale_prime_free_filter_empty`, and
   `multi_scale_window_composite`:
   Packages all simultaneously prime-free scaled windows `(m / r, (m + k) / r]` over
   `1 ≤ r` with `r * ((m - n) + k - 1) ≤ m` into `multiScaleWindowUnion m n k`, proving
   zero primes in the union, compositeness of every member, LCM divisibility into
   `Finset.lcmInterval m k`, `((m - n) + k - 1)`-smoothness of the union product, and
   product divisibility into `(Finset.lcmInterval m k) ^ (multiScaleWindowUnion m n k).card`.
-/

namespace Erdos677LowerHalfSemiprimeTransfer

open Finset Nat

-- =============================================================================
-- SECTION 1: CORE INTERVAL, LCM, AND DIVISIBILITY HELPERS
-- =============================================================================

private lemma mem_Ioc_pos {s k x : ℕ} (hx : x ∈ Ioc s (s + k)) : 0 < x := by
  simp only [mem_Ioc] at hx; omega

private lemma lcm_pos (s k : ℕ) : 0 < Finset.lcmInterval s k := by
  unfold Finset.lcmInterval
  refine pos_of_ne_zero fun h0 => ?_
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨a, ha, ha0⟩
  have := mem_Ioc_pos ha; simp at ha0; omega

private lemma fac_lcm (s k p : ℕ) :
    (Finset.lcmInterval s k).factorization p =
      (Ioc s (s + k)).sup (fun a => a.factorization p) :=
  factorization_lcm (fun _ ha => Nat.ne_of_gt (mem_Ioc_pos ha)) p

private lemma lcm_ach {s k p : ℕ} (hk : 1 ≤ k) :
    ∃ a ∈ Ioc s (s + k), a.factorization p = (Finset.lcmInterval s k).factorization p := by
  obtain ⟨a, ha, hs⟩ := exists_mem_eq_sup (Ioc s (s + k))
    ⟨s + 1, mem_Ioc.mpr ⟨by omega, by omega⟩⟩ (fun a => a.factorization p)
  exact ⟨a, ha, by rw [← hs, fac_lcm]⟩

/-- A prime `p` divides `Finset.lcmInterval s k` (`1 ≤ k`) if and only if
`p` divides some integer in `Ioc s (s + k)`. -/
private theorem prime_dvd_lcmInterval_iff {s k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    p ∣ Finset.lcmInterval s k ↔ ∃ x ∈ Ioc s (s + k), p ∣ x := by
  constructor
  · intro hdvd
    have hfac : 1 ≤ (Finset.lcmInterval s k).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcm_pos s k))).mp (by simpa using hdvd)
    obtain ⟨x, hx_mem, hx_fac⟩ := lcm_ach (s := s) (k := k) (p := p) hk
    have hx_dvd : p ∣ x := by
      have h1 := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hx_mem))).mpr
        (show 1 ≤ x.factorization p by rw [hx_fac]; exact hfac)
      simpa using h1
    exact ⟨x, hx_mem, hx_dvd⟩
  · rintro ⟨x, hx_mem, hx_dvd⟩
    exact dvd_trans hx_dvd (dvd_lcm (f := id) hx_mem)

/-- Exact pure-`ℕ` equivalence between scaled multiplication bounds `m < r * p ≤ m + k`
and Euclidean division window bounds `m / r < p ≤ (m + k) / r` for any `1 ≤ r`. -/
private theorem scaled_window_iff_div {m k r p : ℕ} (hr : 1 ≤ r) :
    (m < r * p ∧ r * p ≤ m + k) ↔ (m / r < p ∧ p ≤ (m + k) / r) := by
  have hr0 : 0 < r := by omega
  have h1 := Nat.div_add_mod m r
  have h2 := Nat.mod_lt m hr0
  have h3 := Nat.div_add_mod (m + k) r
  have h4 := Nat.mod_lt (m + k) hr0
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · by_contra hle
      have hmul : r * p ≤ r * (m / r) := Nat.mul_le_mul_left r (by omega)
      omega
    · by_contra hgt
      have hmul : r * ((m + k) / r + 1) ≤ r * p := Nat.mul_le_mul_left r (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · have hmul : r * (m / r + 1) ≤ r * p := Nat.mul_le_mul_left r (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · have hmul : r * p ≤ r * ((m + k) / r) := Nat.mul_le_mul_left r hhi
      omega

private lemma prod_dvd_pow_card {s : Finset ℕ} {M : ℕ} (h : ∀ x ∈ s, x ∣ M) :
    ∏ x ∈ s, x ∣ M ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcard : (insert a s).card = s.card + 1 := by simp [ha]
    rw [Finset.prod_insert ha, hcard, pow_succ']
    exact mul_dvd_mul (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private lemma prime_dvd_finset_prod {p : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hdvd : p ∣ ∏ x ∈ s, x) : ∃ x ∈ s, p ∣ x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, by simp, hpa⟩
    · obtain ⟨x, hx, hpx⟩ := ih hps
      exact ⟨x, by simp [hx], hpx⟩

-- =============================================================================
-- SECTION 2: GENERAL SCALED PRIME-FREE WINDOW THEOREM
-- =============================================================================

/-- Theorem 1 (Lower-Half Scaled Prime-Free Window Theorem):
For any `1 ≤ k`, `n + k ≤ m`, and multiplier `1 ≤ r`, if there exists a prime
`p > (m - n) + k - 1` with `m < r * p ≤ m + k`, then
`Finset.lcmInterval m k ≠ Finset.lcmInterval n k`. -/
private theorem scaled_prime_in_window_ne_lcmInterval {m n k r p : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m) (_hr : 1 ≤ r)
    (hp : p.Prime) (hp_gt : (m - n) + k - 1 < p)
    (hlo : m < r * p) (hhi : r * p ≤ m + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hrp_mem : r * p ∈ Ioc m (m + k) := mem_Ioc.mpr ⟨hlo, hhi⟩
  have hp_dvd_m : p ∣ Finset.lcmInterval m k :=
    dvd_trans (dvd_mul_left p r) (dvd_lcm (f := id) hrp_mem)
  rw [heq] at hp_dvd_m
  obtain ⟨x, hx_mem, hx_dvd⟩ := (prime_dvd_lcmInterval_iff hk hp).mp hp_dvd_m
  have hx_b := mem_Ioc.mp hx_mem
  obtain ⟨s, hs⟩ := hx_dvd
  have hx_eq : x = s * p := by rw [hs, Nat.mul_comm]
  by_cases hsr : s < r
  · have hsub : (r - s) * p = r * p - s * p := Nat.sub_mul r s p
    have hp_le : p ≤ (r - s) * p := Nat.le_mul_of_pos_left p (by omega)
    have hp_le_diff : p ≤ r * p - x := by
      rw [hx_eq, ← hsub]
      exact hp_le
    omega
  · have hle : r * p ≤ s * p := Nat.mul_le_mul_right p (by omega)
    rw [← hx_eq] at hle
    omega

/-- Division-window form of Theorem 1:
For any `1 ≤ k`, `n + k ≤ m`, and `1 ≤ r`, any prime `p > (m - n) + k - 1`
in `(m / r, (m + k) / r]` forces `Finset.lcmInterval m k ≠ Finset.lcmInterval n k`. -/
private theorem scaled_prime_in_window_ne_lcmInterval_div {m n k r p : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m) (hr : 1 ≤ r)
    (hp : p.Prime) (hp_gt : (m - n) + k - 1 < p)
    (hlo : m / r < p) (hhi : p ≤ (m + k) / r) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  obtain ⟨hlo', hhi'⟩ := (scaled_window_iff_div hr).mpr ⟨hlo, hhi⟩
  exact scaled_prime_in_window_ne_lcmInterval hk hdisj hr hp hp_gt hlo' hhi'

/-- Full-window form of Theorem 1:
Whenever `r * ((m - n) + k - 1) ≤ m`, every `p` with `m / r < p` automatically satisfies
`(m - n) + k - 1 < p`, so ANY prime in `(m / r, (m + k) / r]` kills the collision. -/
private theorem scaled_prime_in_full_window_ne_lcmInterval {m n k r p : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m) (hr : 1 ≤ r)
    (hscale : r * ((m - n) + k - 1) ≤ m)
    (hp : p.Prime) (hlo : m / r < p) (hhi : p ≤ (m + k) / r) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  obtain ⟨hlo', hhi'⟩ := (scaled_window_iff_div hr).mpr ⟨hlo, hhi⟩
  have hp_gt : (m - n) + k - 1 < p := by
    by_contra hle
    have hmul : r * p ≤ r * ((m - n) + k - 1) := Nat.mul_le_mul_left r (by omega)
    omega
  exact scaled_prime_in_window_ne_lcmInterval hk hdisj hr hp hp_gt hlo' hhi'

/-- Semiprime transfer corollary:
If a semiprime `q * p` lies in `Ioc m (m + k)` with `q.Prime`, `p.Prime`, and
`(m - n) + k - 1 < p`, then `Finset.lcmInterval m k ≠ Finset.lcmInterval n k`. -/
private theorem semiprime_in_interval_ne_lcmInterval {m n k q p : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m)
    (hq : q.Prime) (hp : p.Prime) (hp_gt : (m - n) + k - 1 < p)
    (hmem : q * p ∈ Ioc m (m + k)) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  have hq1 : 1 ≤ q := by have := hq.two_le; omega
  have hb := mem_Ioc.mp hmem
  exact scaled_prime_in_window_ne_lcmInterval hk hdisj hq1 hp hp_gt hb.1 hb.2

/-- Every prime dividing a disjoint equal-LCM collision satisfies `p ≤ (m - n) + k - 1`. -/
private theorem prime_factor_of_lcmInterval_le_gap {m n k p : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hp : p.Prime) (hdvd : p ∣ Finset.lcmInterval m k) :
    p ≤ (m - n) + k - 1 := by
  obtain ⟨x, hx_mem, hx_dvd⟩ := (prime_dvd_lcmInterval_iff hk hp).mp hdvd
  obtain ⟨r, hr_eq⟩ := hx_dvd
  have hx_pos := mem_Ioc_pos hx_mem
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    simp at hr_eq
    omega
  have hx_b := mem_Ioc.mp hx_mem
  have hlo : m < r * p := by rw [Nat.mul_comm, ← hr_eq]; exact hx_b.1
  have hhi : r * p ≤ m + k := by rw [Nat.mul_comm, ← hr_eq]; exact hx_b.2
  by_contra hgt
  exact scaled_prime_in_window_ne_lcmInterval hk hdisj hr1 hp (by omega) hlo hhi heq

-- =============================================================================
-- SECTION 3: SPECIALIZATIONS FOR r = 2 (LOWER-HALF) AND r = 3 (LOWER-THIRD)
-- =============================================================================

/-- Active lower-half window equivalence:
`2 * ((m - n) + k - 1) < m + k ↔ m + k < 2 * n + 2` (equivalently `m < 2 * n - k + 2`). -/
private theorem double_window_active_iff {m n k : ℕ} (hk : 1 ≤ k) (hdisj : n + k ≤ m) :
    2 * ((m - n) + k - 1) < m + k ↔ m + k < 2 * n + 2 := by
  omega

/-- Full lower-half window equivalence:
`2 * ((m - n) + k - 1) ≤ m ↔ m + 2 * k ≤ 2 * n + 2`. -/
private theorem double_window_full_iff {m n k : ℕ} (hk : 1 ≤ k) (hdisj : n + k ≤ m) :
    2 * ((m - n) + k - 1) ≤ m ↔ m + 2 * k ≤ 2 * n + 2 := by
  omega

/-- Theorem 2a (`r = 2` specialization):
Any prime `p ∈ (m / 2, (m + k) / 2]` with `p > (m - n) + k - 1` kills the collision
`Finset.lcmInterval m k = Finset.lcmInterval n k`. -/
private theorem double_prime_window_ne_lcmInterval {m n k p : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m)
    (hp : p.Prime) (hp_gt : (m - n) + k - 1 < p)
    (hlo : m / 2 < p) (hhi : p ≤ (m + k) / 2) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  scaled_prime_in_window_ne_lcmInterval_div hk hdisj (by omega : 1 ≤ 2) hp hp_gt hlo hhi

/-- Full-window `r = 2` specialization:
When `m + 2 * k ≤ 2 * n + 2`, any prime `p ∈ (m / 2, (m + k) / 2]` kills the collision. -/
private theorem double_prime_window_full_ne_lcmInterval {m n k p : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m)
    (hreg : m + 2 * k ≤ 2 * n + 2)
    (hp : p.Prime) (hlo : m / 2 < p) (hhi : p ≤ (m + k) / 2) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  scaled_prime_in_full_window_ne_lcmInterval hk hdisj (by omega : 1 ≤ 2)
    ((double_window_full_iff hk hdisj).mpr hreg) hp hlo hhi

/-- Active lower-third window equivalence:
`3 * ((m - n) + k - 1) < m + k ↔ 2 * m + 2 * k < 3 * n + 3`. -/
private theorem triple_window_active_iff {m n k : ℕ} (hk : 1 ≤ k) (hdisj : n + k ≤ m) :
    3 * ((m - n) + k - 1) < m + k ↔ 2 * m + 2 * k < 3 * n + 3 := by
  omega

/-- Full lower-third window equivalence:
`3 * ((m - n) + k - 1) ≤ m ↔ 2 * m + 3 * k ≤ 3 * n + 3`. -/
private theorem triple_window_full_iff {m n k : ℕ} (hk : 1 ≤ k) (hdisj : n + k ≤ m) :
    3 * ((m - n) + k - 1) ≤ m ↔ 2 * m + 3 * k ≤ 3 * n + 3 := by
  omega

/-- Theorem 2b (`r = 3` specialization):
Any prime `p ∈ (m / 3, (m + k) / 3]` with `p > (m - n) + k - 1` kills the collision
`Finset.lcmInterval m k = Finset.lcmInterval n k`. -/
private theorem triple_prime_window_ne_lcmInterval {m n k p : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m)
    (hp : p.Prime) (hp_gt : (m - n) + k - 1 < p)
    (hlo : m / 3 < p) (hhi : p ≤ (m + k) / 3) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  scaled_prime_in_window_ne_lcmInterval_div hk hdisj (by omega : 1 ≤ 3) hp hp_gt hlo hhi

/-- Full-window `r = 3` specialization:
When `2 * m + 3 * k ≤ 3 * n + 3`, any prime `p ∈ (m / 3, (m + k) / 3]` kills the collision. -/
private theorem triple_prime_window_full_ne_lcmInterval {m n k p : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m)
    (hreg : 2 * m + 3 * k ≤ 3 * n + 3)
    (hp : p.Prime) (hlo : m / 3 < p) (hhi : p ≤ (m + k) / 3) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  scaled_prime_in_full_window_ne_lcmInterval hk hdisj (by omega : 1 ≤ 3)
    ((triple_window_full_iff hk hdisj).mpr hreg) hp hlo hhi

-- =============================================================================
-- SECTION 4: MULTI-SCALE SIMULTANEOUS PRIME-FREE WINDOWS AND PRODUCT BOUND
-- =============================================================================

/-- Maximal multiplier `r` such that `r * ((m - n) + k - 1) ≤ m`. -/
private def maxAdmissibleScale (m n k : ℕ) : ℕ := m / ((m - n) + k - 1)

/-- Union of all scaled windows `(m / r, (m + k) / r]` over all admissible multipliers
`1 ≤ r ≤ maxAdmissibleScale m n k`. -/
private def multiScaleWindowUnion (m n k : ℕ) : Finset ℕ :=
  (Icc 1 (maxAdmissibleScale m n k)).biUnion (fun r => Ioc (m / r) ((m + k) / r))

/-- Characterization of admissible scales `1 ≤ r` with `r * ((m - n) + k - 1) ≤ m`. -/
private theorem mem_admissibleScale_iff {m n k r : ℕ} (hk : 1 ≤ k) (hdisj : n + k ≤ m) :
    r ∈ Icc 1 (maxAdmissibleScale m n k) ↔ 1 ≤ r ∧ r * ((m - n) + k - 1) ≤ m := by
  unfold maxAdmissibleScale
  set D := (m - n) + k - 1
  have hD : 0 < D := by omega
  have hdm := Nat.div_add_mod m D
  have hml := Nat.mod_lt m hD
  rw [mem_Icc]
  constructor
  · rintro ⟨hr1, hr_le⟩
    refine ⟨hr1, ?_⟩
    have hmul : r * D ≤ (m / D) * D := Nat.mul_le_mul_right D hr_le
    rw [Nat.mul_comm (m / D) D] at hmul
    omega
  · rintro ⟨hr1, hr_mul⟩
    refine ⟨hr1, ?_⟩
    by_contra hgt
    have hmul : (m / D + 1) * D ≤ r * D := Nat.mul_le_mul_right D (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m / D) D] at hmul
    omega

/-- Explicit membership characterization of `multiScaleWindowUnion m n k`. -/
private theorem mem_multiScaleWindowUnion_iff {m n k x : ℕ} (hk : 1 ≤ k) (hdisj : n + k ≤ m) :
    x ∈ multiScaleWindowUnion m n k ↔
      ∃ r, 1 ≤ r ∧ r * ((m - n) + k - 1) ≤ m ∧ m / r < x ∧ x ≤ (m + k) / r := by
  unfold multiScaleWindowUnion
  simp only [mem_biUnion, mem_Ioc, mem_admissibleScale_iff hk hdisj]
  constructor
  · rintro ⟨r, ⟨hr1, hr2⟩, hx1, hx2⟩
    exact ⟨r, hr1, hr2, hx1, hx2⟩
  · rintro ⟨r, hr1, hr2, hx1, hx2⟩
    exact ⟨r, ⟨hr1, hr2⟩, hx1, hx2⟩

/-- Every element of `multiScaleWindowUnion m n k` divides `Finset.lcmInterval m k`. -/
private theorem multiScaleWindowUnion_dvd_lcmInterval {m n k x : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m) (hx : x ∈ multiScaleWindowUnion m n k) :
    x ∣ Finset.lcmInterval m k := by
  obtain ⟨r, hr1, _, hlo, hhi⟩ := (mem_multiScaleWindowUnion_iff hk hdisj).mp hx
  obtain ⟨hlo', hhi'⟩ := (scaled_window_iff_div hr1).mpr ⟨hlo, hhi⟩
  exact dvd_trans (dvd_mul_left x r) (dvd_lcm (f := id) (mem_Ioc.mpr ⟨hlo', hhi'⟩))

/-- Every element of `multiScaleWindowUnion m n k` strictly exceeds `(m - n) + k - 1`. -/
private theorem multiScaleWindowUnion_gt_gap {m n k x : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m) (hx : x ∈ multiScaleWindowUnion m n k) :
    (m - n) + k - 1 < x := by
  obtain ⟨r, hr1, hrD, hlo, hhi⟩ := (mem_multiScaleWindowUnion_iff hk hdisj).mp hx
  obtain ⟨hlo', _⟩ := (scaled_window_iff_div hr1).mpr ⟨hlo, hhi⟩
  by_contra hle
  have hmul : r * x ≤ r * ((m - n) + k - 1) := Nat.mul_le_mul_left r (by omega)
  omega

/-- Theorem 3 (Multi-Scale Simultaneous Prime-Free Window and Product Bound):
Under `Finset.lcmInterval m k = Finset.lcmInterval n k` with `1 ≤ k` and `n + k ≤ m`:
1. Every scaled window `(m / r, (m + k) / r]` with `1 ≤ r` and `r * ((m - n) + k - 1) ≤ m`
   is completely prime-free.
2. Their union `multiScaleWindowUnion m n k` contains no primes.
3. The LCM of `multiScaleWindowUnion m n k` divides `Finset.lcmInterval m k`.
4. Every prime factor of the product `∏ x ∈ multiScaleWindowUnion m n k, x` is at most
   `(m - n) + k - 1` (i.e., the entire union product is `((m - n) + k - 1)`-smooth).
5. The union product divides `(Finset.lcmInterval m k) ^ (multiScaleWindowUnion m n k).card`. -/
private theorem multi_scale_prime_free_product_bound {m n k : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    (∀ r, 1 ≤ r → r * ((m - n) + k - 1) ≤ m →
      ∀ p ∈ Ioc (m / r) ((m + k) / r), ¬ p.Prime) ∧
    (∀ p ∈ multiScaleWindowUnion m n k, ¬ p.Prime) ∧
    (multiScaleWindowUnion m n k).lcm id ∣ Finset.lcmInterval m k ∧
    (∀ q, q.Prime → q ∣ ∏ x ∈ multiScaleWindowUnion m n k, x →
      q ≤ (m - n) + k - 1) ∧
    (∏ x ∈ multiScaleWindowUnion m n k, x) ∣
      (Finset.lcmInterval m k) ^ (multiScaleWindowUnion m n k).card := by
  have hwin : ∀ r, 1 ≤ r → r * ((m - n) + k - 1) ≤ m →
      ∀ p ∈ Ioc (m / r) ((m + k) / r), ¬ p.Prime := by
    intro r hr1 hrD p hp_mem hp_prime
    have hb := mem_Ioc.mp hp_mem
    exact scaled_prime_in_full_window_ne_lcmInterval hk hdisj hr1 hrD hp_prime hb.1 hb.2 heq
  have hunion : ∀ p ∈ multiScaleWindowUnion m n k, ¬ p.Prime := by
    intro p hp_mem hp_prime
    obtain ⟨r, hr1, hrD, hlo, hhi⟩ := (mem_multiScaleWindowUnion_iff hk hdisj).mp hp_mem
    exact hwin r hr1 hrD p (mem_Ioc.mpr ⟨hlo, hhi⟩) hp_prime
  have hlcm : (multiScaleWindowUnion m n k).lcm id ∣ Finset.lcmInterval m k :=
    lcm_dvd fun x hx => multiScaleWindowUnion_dvd_lcmInterval hk hdisj hx
  have hsmooth : ∀ q, q.Prime → q ∣ ∏ x ∈ multiScaleWindowUnion m n k, x →
      q ≤ (m - n) + k - 1 := by
    intro q hq hqdvd
    obtain ⟨x, hx_mem, hqx⟩ := prime_dvd_finset_prod hq hqdvd
    have hxm := multiScaleWindowUnion_dvd_lcmInterval hk hdisj hx_mem
    exact prime_factor_of_lcmInterval_le_gap hk hdisj heq hq (dvd_trans hqx hxm)
  have hprod : (∏ x ∈ multiScaleWindowUnion m n k, x) ∣
      (Finset.lcmInterval m k) ^ (multiScaleWindowUnion m n k).card :=
    prod_dvd_pow_card fun x hx => multiScaleWindowUnion_dvd_lcmInterval hk hdisj hx
  exact ⟨hwin, hunion, hlcm, hsmooth, hprod⟩

/-- Corollary: The prime-filtered multi-scale window union is empty. -/
private theorem multi_scale_prime_free_filter_empty {m n k : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    (multiScaleWindowUnion m n k).filter Nat.Prime = ∅ := by
  ext p
  simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hp_mem hp_prime
  exact (multi_scale_prime_free_product_bound hk hdisj heq).2.1 p hp_mem hp_prime

/-- Corollary: Every integer in `multiScaleWindowUnion m n k` is strictly composite (`2 ≤ x` and `¬ x.Prime`). -/
private theorem multi_scale_window_composite {m n k x : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hx : x ∈ multiScaleWindowUnion m n k) :
    2 ≤ x ∧ ¬ x.Prime := by
  have hgt := multiScaleWindowUnion_gt_gap hk hdisj hx
  exact ⟨by omega, (multi_scale_prime_free_product_bound hk hdisj heq).2.1 x hx⟩

end Erdos677LowerHalfSemiprimeTransfer

def H1 : Prop :=
  ∀ k m n : ℕ, 131072 ≤ k → n + k ≤ m → 2 ^ 220 ≤ m → m < 30 * k →
    m - n ≤ 5 * k + 1 →
    (∀ r : ℕ, 1 ≤ r → r * ((m - n) + k - 1) ≤ m →
      ∀ p ∈ Finset.Ioc (m / r) ((m + k) / r), ¬ p.Prime) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ k m n : ℕ, 131072 ≤ k → n + k ≤ m → 2 ^ 220 ≤ m → m < 30 * k →
    5 * k + 1 < m - n →
    (∀ r : ℕ, 1 ≤ r → r * ((m - n) + k - 1) ≤ m →
      ∀ p ∈ Finset.Ioc (m / r) ((m + k) / r), ¬ p.Prime) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 k m n hk hmn hm220 hm30 heq
  have hwin : ∀ r : ℕ, 1 ≤ r → r * ((m - n) + k - 1) ≤ m →
      ∀ p ∈ Finset.Ioc (m / r) ((m + k) / r), ¬ p.Prime :=
    (Erdos677LowerHalfSemiprimeTransfer.multi_scale_prime_free_product_bound
      (by omega) hmn heq).1
  by_cases hgap : m - n ≤ 5 * k + 1
  · exact h1 k m n hk hmn hm220 hm30 hgap hwin heq
  · exact h2 k m n hk hmn hm220 hm30 (by omega) hwin heq

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
