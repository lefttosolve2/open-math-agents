import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1
import Mathlib

-- Open Frontier Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1.H1
-- FormalConjectures commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Child Reduction (5 <= k <= 28):
Unconditional pure-kernel small-k collision eliminations and 3-branch reduction
of OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1.H1.

Proved unconditional barriers injected into all three public hypotheses:
1. Universal 2-adic strict gap: n + k + 1 <= m (eliminates all adjacent intervals m = n + k).
2. Universal factorial-defect linear ceiling: prodInterval m k | (k - 1)! * prodInterval n k,
   yielding sharp range-specific ceilings:
   - 5 <= k <= 6:   m + 1 < 3 * (n + k)
   - 7 <= k <= 16:  m + 1 < 6 * (n + k)
   - 17 <= k <= 28: m + 1 < 11 * (n + k)
3. Pure-kernel prime-power ladder plus two-prime-power and three-prime-power witness
   eliminations (all chunks <= 60 elements, balanced binary dispatch):
   - 5 <= k <= 6:   eliminates all m < 500  (upgrading to 500 <= m and 162 <= n)
   - 7 <= k <= 16:  eliminates all m < 1000 (upgrading to 1000 <= m and 151 <= n)
   - 17 <= k <= 28: eliminates all m < 5000 (upgrading to 5000 <= m and 427 <= n)
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1

open Finset Nat

-- =============================================================================
-- SECTION 1: BASIC INTERVAL LCM, 2-ADIC STRICT GAP, AND LINEAR CEILING
-- =============================================================================

private lemma mem_Ioc_pos {s k x : ℕ} (hx : x ∈ Finset.Ioc s (s + k)) : 0 < x := by
  simp only [Finset.mem_Ioc] at hx
  omega

private lemma lcmInterval_pos (s k : ℕ) : 0 < Finset.lcmInterval s k := by
  unfold Finset.lcmInterval
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hx0⟩ := (Finset.lcm_eq_zero_iff (s := Finset.Ioc s (s + k)) (f := id)).mp h0
  exact Nat.ne_of_gt (mem_Ioc_pos hx) (by simpa using hx0)

private lemma factorization_lcmInterval (s k p : ℕ) :
    (Finset.lcmInterval s k).factorization p =
      (Finset.Ioc s (s + k)).sup (fun a => a.factorization p) := by
  unfold Finset.lcmInterval
  exact Finset.factorization_lcm (fun a ha => Nat.ne_of_gt (mem_Ioc_pos ha)) p

private lemma nat_dvd_sub {q a b : ℕ} (h1 : q ∣ a) (h2 : q ∣ b) : q ∣ a - b := by
  rcases h1 with ⟨x, rfl⟩
  rcases h2 with ⟨y, rfl⟩
  exact ⟨x - y, by rw [Nat.mul_sub_left_distrib]⟩

private lemma prime_pow_dvd_lcmInterval_iff {s k p e : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    p ^ e ∣ Finset.lcmInterval s k ↔ ∃ y ∈ Finset.Ioc s (s + k), p ^ e ∣ y := by
  have hLpos : 0 < Finset.lcmInterval s k := lcmInterval_pos s k
  constructor
  · intro hdvd
    have he_le : e ≤ (Finset.lcmInterval s k).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hLpos)).mp hdvd
    rw [factorization_lcmInterval s k p] at he_le
    have hne : (Finset.Ioc s (s + k)).Nonempty :=
      ⟨s + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioc s (s + k)) hne
      (fun a => a.factorization p)
    have hy_pos : 0 < y := mem_Ioc_pos hy_mem
    refine ⟨y, hy_mem, (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy_pos)).mpr ?_⟩
    rw [← hy_eq]
    exact he_le
  · rintro ⟨y, hy_mem, hpy⟩
    exact dvd_trans hpy (by unfold Finset.lcmInterval; exact Finset.dvd_lcm hy_mem)

private lemma lcmInterval_ne_of_prime_pow_in_Ioc {m n k p e : ℕ}
    (hk : 1 ≤ k) (hp : p.Prime) (hmem : p ^ e ∈ Finset.Ioc m (m + k)) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hpe_m : p ^ e ∣ Finset.lcmInterval m k := by
    unfold Finset.lcmInterval
    exact Finset.dvd_lcm hmem
  rw [heq] at hpe_m
  obtain ⟨y, hy_mem, hpe_y⟩ := (prime_pow_dvd_lcmInterval_iff hk hp).mp hpe_m
  have hy_pos : 0 < y := mem_Ioc_pos hy_mem
  have hle : p ^ e ≤ y := Nat.le_of_dvd hy_pos hpe_y
  have hmem_b := Finset.mem_Ioc.mp hmem
  have hy_b := Finset.mem_Ioc.mp hy_mem
  omega

private lemma lcmInterval_ne_of_prime_in_Ioc {m n k p : ℕ}
    (hk : 1 ≤ k) (hp : p.Prime) (hmem : p ∈ Finset.Ioc m (m + k)) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  lcmInterval_ne_of_prime_pow_in_Ioc hk hp (by rwa [pow_one] : p ^ 1 ∈ Finset.Ioc m (m + k)) hnm

-- 2-adic strict gap: adjacent intervals (n, n + k] and (n + k, n + 2 * k] never share the same LCM.
private lemma strict_gap_of_eq_lcmInterval {m n k : ℕ}
    (hk : 1 ≤ k) (hnm : n + k ≤ m) (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    n + k + 1 ≤ m := by
  by_contra hlt
  have hm_eq : m = n + k := by omega
  subst hm_eq
  set e : ℕ := (Finset.lcmInterval n k).factorization 2
  have hne_n : (Finset.Ioc n (n + k)).Nonempty :=
    ⟨n + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  have hne_m : (Finset.Ioc (n + k) (n + k + k)).Nonempty :=
    ⟨n + k + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha_mem, ha_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioc n (n + k)) hne_n
    (fun x => x.factorization 2)
  obtain ⟨b, hb_mem, hb_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioc (n + k) (n + k + k)) hne_m
    (fun x => x.factorization 2)
  have ha_val : a.factorization 2 = e := by
    rw [← ha_eq, ← factorization_lcmInterval n k 2]
  have hb_val : b.factorization 2 = e := by
    rw [← hb_eq, ← factorization_lcmInterval (n + k) k 2, heq]
  have ha_pos : 0 < a := mem_Ioc_pos ha_mem
  have hb_pos : 0 < b := mem_Ioc_pos hb_mem
  have ha_dvd : 2 ^ e ∣ a :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt ha_pos)).mpr (le_of_eq ha_val.symm)
  have hb_dvd : 2 ^ e ∣ b :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hb_pos)).mpr (le_of_eq hb_val.symm)
  set u : ℕ := a / 2 ^ e
  set v : ℕ := b / 2 ^ e
  have ha_mul : 2 ^ e * u = a := Nat.mul_div_cancel' ha_dvd
  have hb_mul : 2 ^ e * v = b := Nat.mul_div_cancel' hb_dvd
  have hu_odd : u % 2 = 1 := by
    by_contra hne
    have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2u with ⟨t, ht⟩
    have h2e1 : 2 ^ (e + 1) ∣ a := by
      refine ⟨t, ?_⟩
      rw [← ha_mul, ht, pow_succ]
      ring
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt ha_pos)).mp h2e1
    omega
  have hv_odd : v % 2 = 1 := by
    by_contra hne
    have h2v : 2 ∣ v := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2v with ⟨t, ht⟩
    have h2e1 : 2 ^ (e + 1) ∣ b := by
      refine ⟨t, ?_⟩
      rw [← hb_mul, ht, pow_succ]
      ring
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hb_pos)).mp h2e1
    omega
  have ha_b := Finset.mem_Ioc.mp ha_mem
  have hb_b := Finset.mem_Ioc.mp hb_mem
  have hpow_pos : 0 < 2 ^ e := pow_pos (by omega) e
  have huv : u < v := by
    by_contra hle
    have hvu : v ≤ u := Nat.le_of_not_lt hle
    have hba : b ≤ a := by
      rw [← ha_mul, ← hb_mul]
      exact Nat.mul_le_mul_left (2 ^ e) hvu
    omega
  have hu1_lt_v : u + 1 < v := by omega
  set z : ℕ := 2 ^ e * (u + 1)
  have ha_lt_z : a < z := by
    rw [← ha_mul]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpow_pos
  have hz_lt_b : z < b := by
    rw [← hb_mul]
    exact Nat.mul_lt_mul_of_pos_left hu1_lt_v hpow_pos
  have hz_dvd : 2 ^ (e + 1) ∣ z := by
    have h2u1 : 2 ∣ u + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2u1 with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    change 2 ^ e * (u + 1) = 2 ^ (e + 1) * t
    rw [ht, pow_succ]
    ring
  have hLn_pos : 0 < Finset.lcmInterval n k := lcmInterval_pos n k
  by_cases hz_le : z ≤ n + k
  · have hz_mem : z ∈ Finset.Ioc n (n + k) := Finset.mem_Ioc.mpr ⟨by omega, hz_le⟩
    have hdvd_L : 2 ^ (e + 1) ∣ Finset.lcmInterval n k :=
      dvd_trans hz_dvd (by unfold Finset.lcmInterval; exact Finset.dvd_lcm hz_mem)
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hLn_pos)).mp hdvd_L
    omega
  · have hz_mem : z ∈ Finset.Ioc (n + k) (n + k + k) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hdvd_L : 2 ^ (e + 1) ∣ Finset.lcmInterval n k := by
      rw [← heq]
      exact dvd_trans hz_dvd (by unfold Finset.lcmInterval; exact Finset.dvd_lcm hz_mem)
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hLn_pos)).mp hdvd_L
    omega

-- Product of (s, s + k] and factorial-defect linear ceiling.
private def prodInterval (s k : ℕ) : ℕ :=
  (Finset.Ioc s (s + k)).prod id

private lemma prodInterval_pos (s k : ℕ) : 0 < prodInterval s k := by
  unfold prodInterval
  exact Finset.prod_pos (fun x hx => mem_Ioc_pos hx)

private lemma lcmInterval_dvd_prodInterval (s k : ℕ) :
    Finset.lcmInterval s k ∣ prodInterval s k := by
  unfold Finset.lcmInterval prodInterval
  exact Finset.lcm_dvd (fun a ha => Finset.dvd_prod_of_mem id ha)

private lemma factorization_prod_pos (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) (p : ℕ) :
    (S.prod id).factorization p = ∑ x ∈ S, x.factorization p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_pos : 0 < a := hpos a (Finset.mem_insert_self a s)
      have hs_pos : ∀ x ∈ s, 0 < x := fun x hx => hpos x (Finset.mem_insert_of_mem hx)
      have hs_prod_pos : 0 < s.prod id := Finset.prod_pos hs_pos
      rw [Finset.prod_insert ha, Finset.sum_insert ha, id_eq,
          Nat.factorization_mul (Nat.ne_of_gt ha_pos) (Nat.ne_of_gt hs_prod_pos),
          Finsupp.add_apply, ih hs_pos]

private lemma sum_Icc_factorization_eq_factorial (N p : ℕ) :
    ∑ y ∈ Finset.Icc 1 N, y.factorization p = N.factorial.factorization p := by
  induction N with
  | zero => simp
  | succ n ih =>
      have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_insert hnot, ih, Nat.factorial_succ,
          Nat.factorization_mul (by omega) (Nat.factorial_ne_zero n), Finsupp.add_apply]

private lemma prodInterval_dvd_factorial_mul_lcmInterval (m k : ℕ) (hk : 1 ≤ k) :
    prodInterval m k ∣ (k - 1).factorial * Finset.lcmInterval m k := by
  have hPpos : 0 < prodInterval m k := prodInterval_pos m k
  have hRpos : 0 < (k - 1).factorial * Finset.lcmInterval m k :=
    Nat.mul_pos (Nat.factorial_pos (k - 1)) (lcmInterval_pos m k)
  refine (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hPpos) (Nat.ne_of_gt hRpos)).mp ?_
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (Nat.factorial_ne_zero (k - 1)) (Nat.ne_of_gt (lcmInterval_pos m k)),
        Finsupp.add_apply]
    unfold prodInterval
    rw [factorization_prod_pos _ (fun x hx => mem_Ioc_pos hx) p]
    have hne : (Finset.Ioc m (m + k)).Nonempty :=
      ⟨m + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨x0, hx0_mem, hx0_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioc m (m + k)) hne
      (fun a => a.factorization p)
    have hL_eq : (Finset.lcmInterval m k).factorization p = x0.factorization p := by
      rw [factorization_lcmInterval m k p, hx0_eq]
    rw [hL_eq]
    have hsplit : Finset.Ioc m (m + k) = insert x0 (Finset.Ioo m x0 ∪ Finset.Ioc x0 (m + k)) := by
      ext x
      have hx0_b := Finset.mem_Ioc.mp hx0_mem
      simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
      omega
    have hx0_not : x0 ∉ Finset.Ioo m x0 ∪ Finset.Ioc x0 (m + k) := by
      simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Ioo m x0) (Finset.Ioc x0 (m + k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ioo, Finset.mem_Ioc] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_insert hx0_not, Finset.sum_union hdisj]
    have hleft : ∑ x ∈ Finset.Ioo m x0, x.factorization p ≤
        (x0 - m - 1).factorial.factorization p := by
      calc ∑ x ∈ Finset.Ioo m x0, x.factorization p
          ≤ ∑ x ∈ Finset.Ioo m x0, (x0 - x).factorization p := by
            refine Finset.sum_le_sum ?_
            intro x hx
            have hx_b := Finset.mem_Ioo.mp hx
            have hx0_b := Finset.mem_Ioc.mp hx0_mem
            have hx_mem : x ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨hx_b.1, by omega⟩
            have hle_sup : x.factorization p ≤ x0.factorization p := by
              rw [← hx0_eq]
              exact Finset.le_sup (f := fun a => a.factorization p) hx_mem
            have hd1 : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
            have hd2 : p ^ x.factorization p ∣ x0 :=
              dvd_trans (Nat.pow_dvd_pow p hle_sup) (Nat.ordProj_dvd x0 p)
            have hdsub : p ^ x.factorization p ∣ x0 - x := nat_dvd_sub hd2 hd1
            exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hdsub
        _ = ∑ y ∈ Finset.Icc 1 (x0 - m - 1), y.factorization p := by
            refine Finset.sum_bij (fun x _ => x0 - x) ?_ ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_Ioo, Finset.mem_Icc] at hx ⊢
              omega
            · intro a ha b hb hab
              simp only [Finset.mem_Ioo] at ha hb
              omega
            · intro y hy
              simp only [Finset.mem_Icc] at hy
              refine ⟨x0 - y, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro x _; rfl
        _ = (x0 - m - 1).factorial.factorization p :=
            sum_Icc_factorization_eq_factorial (x0 - m - 1) p
    have hright : ∑ x ∈ Finset.Ioc x0 (m + k), x.factorization p ≤
        (m + k - x0).factorial.factorization p := by
      calc ∑ x ∈ Finset.Ioc x0 (m + k), x.factorization p
          ≤ ∑ x ∈ Finset.Ioc x0 (m + k), (x - x0).factorization p := by
            refine Finset.sum_le_sum ?_
            intro x hx
            have hx_b := Finset.mem_Ioc.mp hx
            have hx0_b := Finset.mem_Ioc.mp hx0_mem
            have hx_mem : x ∈ Finset.Ioc m (m + k) := Finset.mem_Ioc.mpr ⟨by omega, hx_b.2⟩
            have hle_sup : x.factorization p ≤ x0.factorization p := by
              rw [← hx0_eq]
              exact Finset.le_sup (f := fun a => a.factorization p) hx_mem
            have hd1 : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
            have hd2 : p ^ x.factorization p ∣ x0 :=
              dvd_trans (Nat.pow_dvd_pow p hle_sup) (Nat.ordProj_dvd x0 p)
            have hdsub : p ^ x.factorization p ∣ x - x0 := nat_dvd_sub hd1 hd2
            exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hdsub
        _ = ∑ y ∈ Finset.Icc 1 (m + k - x0), y.factorization p := by
            refine Finset.sum_bij (fun x _ => x - x0) ?_ ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_Ioc, Finset.mem_Icc] at hx ⊢
              omega
            · intro a ha b hb hab
              simp only [Finset.mem_Ioc] at ha hb
              omega
            · intro y hy
              simp only [Finset.mem_Icc] at hy
              refine ⟨x0 + y, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro x _; rfl
        _ = (m + k - x0).factorial.factorization p :=
            sum_Icc_factorization_eq_factorial (m + k - x0) p
    have hfac_sum : (x0 - m - 1).factorial.factorization p + (m + k - x0).factorial.factorization p ≤
        (k - 1).factorial.factorization p := by
      have hdvd : (x0 - m - 1).factorial * (m + k - x0).factorial ∣ (k - 1).factorial := by
        have hadd : (x0 - m - 1) + (m + k - x0) = k - 1 := by
          have hx0_b := Finset.mem_Ioc.mp hx0_mem
          omega
        rw [← hadd]
        exact Nat.factorial_mul_factorial_dvd_factorial_add (x0 - m - 1) (m + k - x0)
      have hmul := Nat.factorization_mul (Nat.factorial_ne_zero (x0 - m - 1))
        (Nat.factorial_ne_zero (m + k - x0))
      have hle := (Nat.factorization_le_iff_dvd
        (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _)).mpr hdvd p
      rw [hmul, Finsupp.add_apply] at hle
      exact hle
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

private lemma pow_succ_le_prodInterval (m k : ℕ) : (m + 1) ^ k ≤ prodInterval m k := by
  unfold prodInterval
  have hle : (Finset.Ioc m (m + k)).prod (fun _ => m + 1) ≤ (Finset.Ioc m (m + k)).prod id := by
    refine Finset.prod_le_prod' ?_
    intro x hx
    simp only [Finset.mem_Ioc, id_eq] at hx ⊢
    omega
  simpa using hle

private lemma prodInterval_le_pow_add (n k : ℕ) : prodInterval n k ≤ (n + k) ^ k := by
  unfold prodInterval
  have hle : (Finset.Ioc n (n + k)).prod id ≤ (Finset.Ioc n (n + k)).prod (fun _ => n + k) := by
    refine Finset.prod_le_prod' ?_
    intro x hx
    simp only [Finset.mem_Ioc, id_eq] at hx ⊢
    omega
  simpa using hle

private lemma linear_ceiling_of_factorial_lt {m n k C : ℕ}
    (hk : 1 ≤ k) (hfac : (k - 1).factorial < C ^ k)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    m + 1 < C * (n + k) := by
  have h1 : prodInterval m k ∣ (k - 1).factorial * Finset.lcmInterval n k := by
    rw [← heq]
    exact prodInterval_dvd_factorial_mul_lcmInterval m k hk
  have h2 : prodInterval m k ∣ (k - 1).factorial * prodInterval n k :=
    dvd_trans h1 (Nat.mul_dvd_mul_left _ (lcmInterval_dvd_prodInterval n k))
  have hPm_le : prodInterval m k ≤ (k - 1).factorial * prodInterval n k :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (prodInterval_pos n k)) h2
  have hPn_pos : 0 < (n + k) ^ k := pow_pos (by omega) k
  have hpow_lt : (m + 1) ^ k < (C * (n + k)) ^ k := by
    rw [mul_pow]
    calc (m + 1) ^ k
        ≤ prodInterval m k := pow_succ_le_prodInterval m k
      _ ≤ (k - 1).factorial * prodInterval n k := hPm_le
      _ ≤ (k - 1).factorial * (n + k) ^ k := Nat.mul_le_mul_left _ (prodInterval_le_pow_add n k)
      _ < C ^ k * (n + k) ^ k := Nat.mul_lt_mul_of_pos_right hfac hPn_pos
  by_contra hge
  have hge' : C * (n + k) ≤ m + 1 := Nat.le_of_not_lt hge
  have hpow_ge : (C * (n + k)) ^ k ≤ (m + 1) ^ k := Nat.pow_le_pow_left hge' k
  omega

private lemma factorial_lt_pow_5_6 {k : ℕ} (hlo : 5 ≤ k) (hhi : k ≤ 6) :
    (k - 1).factorial < 3 ^ k := by
  interval_cases k <;> decide

private lemma factorial_lt_pow_7_16 {k : ℕ} (hlo : 7 ≤ k) (hhi : k ≤ 16) :
    (k - 1).factorial < 6 ^ k := by
  interval_cases k <;> decide

private lemma factorial_lt_pow_17_28 {k : ℕ} (hlo : 17 ≤ k) (hhi : k ≤ 28) :
    (k - 1).factorial < 11 ^ k := by
  interval_cases k <;> decide

-- =============================================================================
-- SECTION 2: FAST PURE-KERNEL PRIMALITY CERTIFIER UP TO 5040 = 71 ^ 2 - 1
-- =============================================================================

private def primorialA : ℕ := 6469693230
private def primorialB : ℕ := 1214635883296783

private def isFastPrime (p : ℕ) : Bool :=
  if p < 71 then
    2 ≤ p && (p == 2 || p == 3 || p == 5 || p == 7 ||
      (p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0))
  else if p < 5041 then
    Nat.gcd p primorialA == 1 && Nat.gcd p primorialB == 1
  else
    false

private lemma prime_lt_11_cases {d : ℕ} (hd : d.Prime) (hlt : d < 11) :
    d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by
  have h2 : 2 ≤ d := hd.two_le
  interval_cases d
  · left; rfl
  · right; left; rfl
  · exfalso; exact (by decide : ¬ Nat.Prime 4) hd
  · right; right; left; rfl
  · exfalso; exact (by decide : ¬ Nat.Prime 6) hd
  · right; right; right; rfl
  · exfalso; exact (by decide : ¬ Nat.Prime 8) hd
  · exfalso; exact (by decide : ¬ Nat.Prime 9) hd
  · exfalso; exact (by decide : ¬ Nat.Prime 10) hd

private def checkDvdPrimorial : ℕ → Bool
  | 0 => true
  | d + 1 =>
      (if 7 < d + 1 && (d + 1) % 2 != 0 && (d + 1) % 3 != 0 &&
          (d + 1) % 5 != 0 && (d + 1) % 7 != 0 then
        (primorialA % (d + 1) == 0 || primorialB % (d + 1) == 0)
       else true) && checkDvdPrimorial d

private lemma checkDvdPrimorial_70 : checkDvdPrimorial 70 = true := by
  decide

private lemma checkDvdPrimorial_sound :
    ∀ N, checkDvdPrimorial N = true →
      ∀ d, 1 ≤ d → d ≤ N →
        7 < d → d % 2 ≠ 0 → d % 3 ≠ 0 → d % 5 ≠ 0 → d % 7 ≠ 0 →
        d ∣ primorialA ∨ d ∣ primorialB := by
  intro N
  induction N with
  | zero =>
      intro _ d h1 h0
      omega
  | succ n ih =>
      intro h d h1 hle h7 h2 h3 h5 h7m
      simp only [checkDvdPrimorial, Bool.and_eq_true] at h
      by_cases hEq : d = n + 1
      · subst hEq
        have hcond : (7 < n + 1 && (n + 1) % 2 != 0 && (n + 1) % 3 != 0 &&
            (n + 1) % 5 != 0 && (n + 1) % 7 != 0) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, and_assoc]
          exact ⟨h7, h2, h3, h5, h7m⟩
        have h1' := h.1
        simp only [h7, h2, h3, h5, h7m, decide_true, bne_iff_ne, ne_eq, not_false_eq_true,
          and_self, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h1'
        rcases h1' with hA | hB
        · exact Or.inl (Nat.dvd_of_mod_eq_zero hA)
        · exact Or.inr (Nat.dvd_of_mod_eq_zero hB)
      · exact ih h.2 d h1 (by omega) h7 h2 h3 h5 h7m

private lemma prime_lt_71_dvd_primorial {d : ℕ} (hd : d.Prime) (hlt : d < 71) :
    d ∣ primorialA ∨ d ∣ primorialB := by
  by_cases h7 : d ≤ 7
  · rcases prime_lt_11_cases hd (by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  · have hnd2 : d % 2 ≠ 0 := by
      intro h0
      rcases hd.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hnd3 : d % 3 ≠ 0 := by
      intro h0
      rcases hd.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hnd5 : d % 5 ≠ 0 := by
      intro h0
      rcases hd.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hnd7 : d % 7 ≠ 0 := by
      intro h0
      rcases hd.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    exact checkDvdPrimorial_sound 70 checkDvdPrimorial_70 d (by omega) (by omega) (by omega)
      hnd2 hnd3 hnd5 hnd7

private lemma isFastPrime_sound {p : ℕ} (hp : isFastPrime p = true) : p.Prime := by
  unfold isFastPrime at hp
  split_ifs at hp with h71 h5041
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      bne_iff_ne, and_assoc, or_assoc] at hp
    rcases hp with ⟨hp2, rfl | rfl | rfl | rfl | ⟨h2, h3, h5, h7⟩⟩
    · exact Nat.prime_two
    · exact Nat.prime_three
    · decide
    · decide
    · by_contra hnp
      have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
      have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
      have hq_lt11 : p.minFac < 11 := by nlinarith
      rcases prime_lt_11_cases hq_prime hq_lt11 with hq | hq | hq | hq
      · rw [hq] at hq_dvd; exact h2 (Nat.mod_eq_zero_of_dvd hq_dvd)
      · rw [hq] at hq_dvd; exact h3 (Nat.mod_eq_zero_of_dvd hq_dvd)
      · rw [hq] at hq_dvd; exact h5 (Nat.mod_eq_zero_of_dvd hq_dvd)
      · rw [hq] at hq_dvd; exact h7 (Nat.mod_eq_zero_of_dvd hq_dvd)
  · simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨hg1, hg2⟩
    by_contra hnp
    have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hq_lt71 : p.minFac < 71 := by nlinarith
    rcases prime_lt_71_dvd_primorial hq_prime hq_lt71 with hA | hB
    · exact hq_prime.not_dvd_one (hg1 ▸ Nat.dvd_gcd hq_dvd hA)
    · exact hq_prime.not_dvd_one (hg2 ▸ Nat.dvd_gcd hq_dvd hB)

-- =============================================================================
-- SECTION 3: TWO-PRIME-POWER AND THREE-PRIME-POWER WITNESS ENGINE
-- =============================================================================

private lemma not_close_of_mod_bounds {n k effKhi q2 y1 y2 : ℕ}
    (hkHi : k ≤ effKhi) (hy1 : y1 ∈ Finset.Ioc n (n + k)) (hy2 : y2 ∈ Finset.Ioc n (n + k))
    (hdvd2 : q2 ∣ y2) (hlo : effKhi ≤ y1 % q2) (hhi : y1 % q2 + effKhi ≤ q2) : False := by
  have hy1_b := Finset.mem_Ioc.mp hy1
  have hy2_b := Finset.mem_Ioc.mp hy2
  rcases hdvd2 with ⟨b, rfl⟩
  set t : ℕ := y1 / q2
  set r : ℕ := y1 % q2
  have hdiv : q2 * t + r = y1 := Nat.div_add_mod y1 q2
  by_cases hbt : b ≤ t
  · have hmul : q2 * b ≤ q2 * t := Nat.mul_le_mul_left q2 hbt
    omega
  · have htb : t + 1 ≤ b := by omega
    have hmul : q2 * (t + 1) ≤ q2 * b := Nat.mul_le_mul_left q2 htb
    have hmul' : q2 * t + q2 ≤ q2 * b := by
      have : q2 * (t + 1) = q2 * t + q2 := by ring
      omega
    omega

private def checkNoClose2 (effKhi q1 q2 : ℕ) : ℕ → Bool
  | 0 => true
  | a + 1 =>
      let r := ((a + 1) * q1) % q2
      (effKhi ≤ r && r + effKhi ≤ q2) && checkNoClose2 effKhi q1 q2 a

private lemma checkNoClose2_sound (effKhi q1 q2 : ℕ) :
    ∀ N, checkNoClose2 effKhi q1 q2 N = true →
      ∀ a, 1 ≤ a → a ≤ N →
        effKhi ≤ (a * q1) % q2 ∧ (a * q1) % q2 + effKhi ≤ q2 := by
  intro N
  induction N with
  | zero =>
      intro _ a h1 h0
      omega
  | succ n ih =>
      intro h a h1 hle
      simp only [checkNoClose2, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hEq : a = n + 1
      · subst hEq
        exact h.1
      · exact ih h.2 a h1 (by omega)

private def checkNoClose3 (effKhi q1 q2 q3 : ℕ) : ℕ → Bool
  | 0 => true
  | a + 1 =>
      let r2 := ((a + 1) * q1) % q2
      let r3 := ((a + 1) * q1) % q3
      ((effKhi ≤ r2 && r2 + effKhi ≤ q2) || (effKhi ≤ r3 && r3 + effKhi ≤ q3)) &&
        checkNoClose3 effKhi q1 q2 q3 a

private lemma checkNoClose3_sound (effKhi q1 q2 q3 : ℕ) :
    ∀ N, checkNoClose3 effKhi q1 q2 q3 N = true →
      ∀ a, 1 ≤ a → a ≤ N →
        (effKhi ≤ (a * q1) % q2 ∧ (a * q1) % q2 + effKhi ≤ q2) ∨
        (effKhi ≤ (a * q1) % q3 ∧ (a * q1) % q3 + effKhi ≤ q3) := by
  intro N
  induction N with
  | zero =>
      intro _ a h1 h0
      omega
  | succ n ih =>
      intro h a h1 hle
      simp only [checkNoClose3, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      by_cases hEq : a = n + 1
      · subst hEq
        exact h.1
      · exact ih h.2 a h1 (by omega)

private lemma exists_mult_in_Ioc_of_div {m k kLo q : ℕ}
    (hq : 0 < q) (hkLo : kLo ≤ k) (hdiv : (m / q + 1) * q ≤ m + kLo) :
    ∃ x ∈ Finset.Ioc m (m + k), q ∣ x := by
  refine ⟨(m / q + 1) * q, Finset.mem_Ioc.mpr ⟨?_, by omega⟩, ⟨m / q + 1, by ring⟩⟩
  have hmod : m % q < q := Nat.mod_lt m hq
  have hdm : q * (m / q) + m % q = m := Nat.div_add_mod m q
  have hmul : (m / q + 1) * q = q * (m / q) + q := by ring
  omega

private lemma lcmInterval_ne_of_two_pp_witness {m n k kLo effKhi p1 e1 p2 e2 : ℕ}
    (hk : 1 ≤ k) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hkLo : kLo ≤ k) (hkHi : k ≤ effKhi)
    (hdiv1 : (m / (p1 ^ e1) + 1) * (p1 ^ e1) ≤ m + kLo)
    (hdiv2 : (m / (p2 ^ e2) + 1) * (p2 ^ e2) ≤ m + kLo)
    (hnc : checkNoClose2 effKhi (p1 ^ e1) (p2 ^ e2) (m / (p1 ^ e1)) = true)
    (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  set q1 : ℕ := p1 ^ e1
  set q2 : ℕ := p2 ^ e2
  have hq1_pos : 0 < q1 := pow_pos hp1.pos e1
  have hq2_pos : 0 < q2 := pow_pos hp2.pos e2
  obtain ⟨x1, hx1_mem, hx1_dvd⟩ := exists_mult_in_Ioc_of_div hq1_pos hkLo hdiv1
  obtain ⟨x2, hx2_mem, hx2_dvd⟩ := exists_mult_in_Ioc_of_div hq2_pos hkLo hdiv2
  have hq1_n : p1 ^ e1 ∣ Finset.lcmInterval n k := by
    rw [← heq]
    exact dvd_trans hx1_dvd (by unfold Finset.lcmInterval; exact Finset.dvd_lcm hx1_mem)
  have hq2_n : p2 ^ e2 ∣ Finset.lcmInterval n k := by
    rw [← heq]
    exact dvd_trans hx2_dvd (by unfold Finset.lcmInterval; exact Finset.dvd_lcm hx2_mem)
  obtain ⟨y1, hy1_mem, hy1_dvd⟩ := (prime_pow_dvd_lcmInterval_iff hk hp1).mp hq1_n
  obtain ⟨y2, hy2_mem, hy2_dvd⟩ := (prime_pow_dvd_lcmInterval_iff hk hp2).mp hq2_n
  rcases hy1_dvd with ⟨a, ha_eq⟩
  have hy1_pos : 0 < y1 := mem_Ioc_pos hy1_mem
  have hy1_b := Finset.mem_Ioc.mp hy1_mem
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, mul_zero] at ha_eq
    omega
  have ha_le : a ≤ m / q1 := by
    rw [Nat.le_div_iff_mul_le hq1_pos]
    have : a * q1 = y1 := by rw [ha_eq, mul_comm]
    omega
  have ⟨hlo, hhi⟩ := checkNoClose2_sound effKhi q1 q2 (m / q1) hnc a ha1 ha_le
  have hy1_eq : a * q1 = y1 := by rw [ha_eq, mul_comm]
  rw [hy1_eq] at hlo hhi
  exact not_close_of_mod_bounds hkHi hy1_mem hy2_mem hy2_dvd hlo hhi

private lemma lcmInterval_ne_of_three_pp_witness {m n k kLo effKhi p1 e1 p2 e2 p3 e3 : ℕ}
    (hk : 1 ≤ k) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hkLo : kLo ≤ k) (hkHi : k ≤ effKhi)
    (hdiv1 : (m / (p1 ^ e1) + 1) * (p1 ^ e1) ≤ m + kLo)
    (hdiv2 : (m / (p2 ^ e2) + 1) * (p2 ^ e2) ≤ m + kLo)
    (hdiv3 : (m / (p3 ^ e3) + 1) * (p3 ^ e3) ≤ m + kLo)
    (hnc : checkNoClose3 effKhi (p1 ^ e1) (p2 ^ e2) (p3 ^ e3) (m / (p1 ^ e1)) = true)
    (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  set q1 : ℕ := p1 ^ e1
  set q2 : ℕ := p2 ^ e2
  set q3 : ℕ := p3 ^ e3
  have hq1_pos : 0 < q1 := pow_pos hp1.pos e1
  have hq2_pos : 0 < q2 := pow_pos hp2.pos e2
  have hq3_pos : 0 < q3 := pow_pos hp3.pos e3
  obtain ⟨x1, hx1_mem, hx1_dvd⟩ := exists_mult_in_Ioc_of_div hq1_pos hkLo hdiv1
  obtain ⟨x2, hx2_mem, hx2_dvd⟩ := exists_mult_in_Ioc_of_div hq2_pos hkLo hdiv2
  obtain ⟨x3, hx3_mem, hx3_dvd⟩ := exists_mult_in_Ioc_of_div hq3_pos hkLo hdiv3
  have hq1_n : p1 ^ e1 ∣ Finset.lcmInterval n k := by
    rw [← heq]
    exact dvd_trans hx1_dvd (by unfold Finset.lcmInterval; exact Finset.dvd_lcm hx1_mem)
  have hq2_n : p2 ^ e2 ∣ Finset.lcmInterval n k := by
    rw [← heq]
    exact dvd_trans hx2_dvd (by unfold Finset.lcmInterval; exact Finset.dvd_lcm hx2_mem)
  have hq3_n : p3 ^ e3 ∣ Finset.lcmInterval n k := by
    rw [← heq]
    exact dvd_trans hx3_dvd (by unfold Finset.lcmInterval; exact Finset.dvd_lcm hx3_mem)
  obtain ⟨y1, hy1_mem, hy1_dvd⟩ := (prime_pow_dvd_lcmInterval_iff hk hp1).mp hq1_n
  obtain ⟨y2, hy2_mem, hy2_dvd⟩ := (prime_pow_dvd_lcmInterval_iff hk hp2).mp hq2_n
  obtain ⟨y3, hy3_mem, hy3_dvd⟩ := (prime_pow_dvd_lcmInterval_iff hk hp3).mp hq3_n
  rcases hy1_dvd with ⟨a, ha_eq⟩
  have hy1_pos : 0 < y1 := mem_Ioc_pos hy1_mem
  have hy1_b := Finset.mem_Ioc.mp hy1_mem
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, mul_zero] at ha_eq
    omega
  have ha_le : a ≤ m / q1 := by
    rw [Nat.le_div_iff_mul_le hq1_pos]
    have : a * q1 = y1 := by rw [ha_eq, mul_comm]
    omega
  have hdisj := checkNoClose3_sound effKhi q1 q2 q3 (m / q1) hnc a ha1 ha_le
  have hy1_eq : a * q1 = y1 := by rw [ha_eq, mul_comm]
  rw [hy1_eq] at hdisj
  rcases hdisj with ⟨hlo2, hhi2⟩ | ⟨hlo3, hhi3⟩
  · exact not_close_of_mod_bounds hkHi hy1_mem hy2_mem hy2_dvd hlo2 hhi2
  · exact not_close_of_mod_bounds hkHi hy1_mem hy3_mem hy3_dvd hlo3 hhi3

-- =============================================================================
-- SECTION 4: CHUNKED PRIME-POWER LADDER + WITNESS CHECKER
-- =============================================================================

private def firstVal : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, e) :: _ => p ^ e

private def lastVal : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [(p, e)] => p ^ e
  | _ :: t => lastVal t

private def checkW2Entry (kLo : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (m, effKhi, p1, e1, p2, e2) := t
  let q1 := p1 ^ e1
  let q2 := p2 ^ e2
  isFastPrime p1 && isFastPrime p2 && 1 ≤ e1 && 1 ≤ e2 &&
    (m / q1 + 1) * q1 ≤ m + kLo &&
    (m / q2 + 1) * q2 ≤ m + kLo &&
    checkNoClose2 effKhi q1 q2 (m / q1)

private def checkW2List (kLo : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | h :: t => checkW2Entry kLo h && checkW2List kLo t

private def checkW3Entry (kLo : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (m, effKhi, p1, e1, p2, e2, p3, e3) := t
  let q1 := p1 ^ e1
  let q2 := p2 ^ e2
  let q3 := p3 ^ e3
  isFastPrime p1 && isFastPrime p2 && isFastPrime p3 &&
    1 ≤ e1 && 1 ≤ e2 && 1 ≤ e3 &&
    (m / q1 + 1) * q1 ≤ m + kLo &&
    (m / q2 + 1) * q2 ≤ m + kLo &&
    (m / q3 + 1) * q3 ≤ m + kLo &&
    checkNoClose3 effKhi q1 q2 q3 (m / q1)

private def checkW3List (kLo : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | h :: t => checkW3Entry kLo h && checkW3List kLo t

private def hasW2 (m need : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | (m', effKhi, _, _, _, _) :: t =>
      (m' == m && need ≤ effKhi) || hasW2 m need t

private def hasW3 (m need : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | (m', effKhi, _, _, _, _, _, _) :: t =>
      (m' == m && need ≤ effKhi) || hasW3 m need t

private def checkGapRange (kHi vNext : ℕ)
    (w2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (w3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
      let m := lo + len
      let need := min kHi (vNext - m - 1)
      (hasW2 m need w2 || hasW3 m need w3) &&
        checkGapRange kHi vNext w2 w3 lo len

private def checkLadder (kLo kHi : ℕ)
    (w2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (w3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ) → Bool
  | [] => false
  | [(p, e)] => isFastPrime p && 1 ≤ e
  | (p1, e1) :: (p2, e2) :: rest =>
      let v1 := p1 ^ e1
      let v2 := p2 ^ e2
      isFastPrime p1 && 1 ≤ e1 && v1 < v2 &&
      (if v2 ≤ v1 + kLo then true
       else checkGapRange kHi v2 w2 w3 v1 (v2 - v1 - kLo)) &&
      checkLadder kLo kHi w2 w3 ((p2, e2) :: rest)

private def checkChunk (kLo kHi : ℕ)
    (lad : List (ℕ × ℕ))
    (w2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (w3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  checkW2List kLo w2 && checkW3List kLo w3 && checkLadder kLo kHi w2 w3 lad

private lemma checkW2_elim {kLo k m n need : ℕ}
    (hk : 1 ≤ k) (hkLo : kLo ≤ k) (hneed : k ≤ need) (hnm : n + k ≤ m) :
    ∀ {w2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)},
      checkW2List kLo w2 = true → hasW2 m need w2 = true →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro w2
  induction w2 with
  | nil =>
      intro _ hh
      simp [hasW2] at hh
  | cons hd tl ih =>
      rcases hd with ⟨m', effKhi, p1, e1, p2, e2⟩
      intro hok hh
      simp only [checkW2List, Bool.and_eq_true] at hok
      simp only [hasW2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
      rcases hh with ⟨rfl, hle⟩ | htl
      · have he := hok.1
        simp only [checkW2Entry, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at he
        rcases he with ⟨hp1, hp2, _he1, _he2, hdiv1, hdiv2, hnc⟩
        exact lcmInterval_ne_of_two_pp_witness hk
          (isFastPrime_sound hp1) (isFastPrime_sound hp2)
          hkLo (le_trans hneed hle) hdiv1 hdiv2 hnc hnm
      · exact ih hok.2 htl

private lemma checkW3_elim {kLo k m n need : ℕ}
    (hk : 1 ≤ k) (hkLo : kLo ≤ k) (hneed : k ≤ need) (hnm : n + k ≤ m) :
    ∀ {w3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)},
      checkW3List kLo w3 = true → hasW3 m need w3 = true →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro w3
  induction w3 with
  | nil =>
      intro _ hh
      simp [hasW3] at hh
  | cons hd tl ih =>
      rcases hd with ⟨m', effKhi, p1, e1, p2, e2, p3, e3⟩
      intro hok hh
      simp only [checkW3List, Bool.and_eq_true] at hok
      simp only [hasW3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
      rcases hh with ⟨rfl, hle⟩ | htl
      · have he := hok.1
        simp only [checkW3Entry, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at he
        rcases he with ⟨hp1, hp2, hp3, _he1, _he2, _he3, hdiv1, hdiv2, hdiv3, hnc⟩
        exact lcmInterval_ne_of_three_pp_witness hk
          (isFastPrime_sound hp1) (isFastPrime_sound hp2) (isFastPrime_sound hp3)
          hkLo (le_trans hneed hle) hdiv1 hdiv2 hdiv3 hnc hnm
      · exact ih hok.2 htl

private lemma checkGapRange_sound (kHi vNext : ℕ)
    (w2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (w3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (lo : ℕ) :
    ∀ len, checkGapRange kHi vNext w2 w3 lo len = true →
      ∀ m, lo ≤ m → m < lo + len →
        hasW2 m (min kHi (vNext - m - 1)) w2 = true ∨
        hasW3 m (min kHi (vNext - m - 1)) w3 = true := by
  intro len
  induction len with
  | zero =>
      intro _ m hlo hhi
      omega
  | succ l ih =>
      intro h m hlo hhi
      simp only [checkGapRange, Bool.and_eq_true, Bool.or_eq_true] at h
      by_cases hEq : m = lo + l
      · subst hEq
        exact h.1
      · exact ih h.2 m hlo (by omega)

private lemma checkLadder_head_prime {kLo kHi p e : ℕ}
    {w2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    {w3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    {rest : List (ℕ × ℕ)}
    (h : checkLadder kLo kHi w2 w3 ((p, e) :: rest) = true) :
    p.Prime := by
  cases rest with
  | nil =>
      simp only [checkLadder, Bool.and_eq_true] at h
      exact isFastPrime_sound h.1
  | cons hd tl =>
      rcases hd with ⟨p2, e2⟩
      simp only [checkLadder, Bool.and_eq_true, and_assoc] at h
      exact isFastPrime_sound h.1

private lemma checkLadder_sound {kLo kHi k m n : ℕ}
    {w2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    {w3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hk : 1 ≤ k) (hw2 : checkW2List kLo w2 = true) (hw3 : checkW3List kLo w3 = true)
    (hkLo : kLo ≤ k) (hkHi : k ≤ kHi) (hnm : n + k ≤ m) :
    ∀ {lad : List (ℕ × ℕ)},
      checkLadder kLo kHi w2 w3 lad = true →
      firstVal lad ≤ m → m < lastVal lad →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro lad
  induction lad with
  | nil =>
      intro h
      simp [checkLadder] at h
  | cons hd tl ih =>
      cases tl with
      | nil =>
          rcases hd with ⟨p, e⟩
          intro _ hlo hhi
          simp only [firstVal, lastVal] at hlo hhi
          omega
      | cons hd2 rest =>
          rcases hd with ⟨p1, e1⟩
          rcases hd2 with ⟨p2, e2⟩
          intro h hlo hhi
          simp only [firstVal] at hlo
          change m < lastVal ((p2, e2) :: rest) at hhi
          simp only [checkLadder, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
          rcases h with ⟨_hp1, _he1, hv12, hgap_if, htail⟩
          by_cases hm_ge : p2 ^ e2 ≤ m
          · exact ih htail hm_ge hhi
          · by_cases hpp : p2 ^ e2 ≤ m + k
            · have hp2 : p2.Prime := checkLadder_head_prime htail
              exact lcmInterval_ne_of_prime_pow_in_Ioc hk hp2
                (Finset.mem_Ioc.mpr ⟨by omega, hpp⟩) hnm
            · have hgap_not : ¬ (p2 ^ e2 ≤ p1 ^ e1 + kLo) := by omega
              rw [if_neg hgap_not] at hgap_if
              have hcov := checkGapRange_sound kHi (p2 ^ e2) w2 w3 (p1 ^ e1)
                (p2 ^ e2 - p1 ^ e1 - kLo) hgap_if m hlo (by omega)
              have hneed : k ≤ min kHi (p2 ^ e2 - m - 1) := by omega
              rcases hcov with h2 | h3
              · exact checkW2_elim hk hkLo hneed hnm hw2 h2
              · exact checkW3_elim hk hkLo hneed hnm hw3 h3

private lemma checkChunk_sound {kLo kHi k m n : ℕ}
    {lad : List (ℕ × ℕ)}
    {w2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    {w3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hk : 1 ≤ k)
    (hok : checkChunk kLo kHi lad w2 w3 = true)
    (hkLo : kLo ≤ k) (hkHi : k ≤ kHi)
    (hlo : firstVal lad ≤ m) (hhi : m < lastVal lad) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  simp only [checkChunk, Bool.and_eq_true, and_assoc] at hok
  rcases hok with ⟨hw2, hw3, hlad⟩
  exact checkLadder_sound hk hw2 hw3 hkLo hkHi hnm hlad hlo hhi

-- =============================================================================
-- SECTION 5: CERTIFIED CHUNKS FOR 5 <= k <= 6 (m < 500)
-- =============================================================================
private def c5_6_lad_0 : List (ℕ × ℕ) :=
[
  (2, 1), (7, 1), (11, 1), (2, 4), (19, 1), (23, 1), (3, 3), (2, 5),
  (37, 1), (41, 1), (43, 1), (47, 1), (7, 2), (53, 1), (59, 1), (2, 6),
  (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1),
  (103, 1), (107, 1), (109, 1), (113, 1), (11, 2), (5, 3), (2, 7), (131, 1),
  (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (13, 2),
  (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1),
  (223, 1), (227, 1), (229, 1), (233, 1), (239, 1), (3, 5), (251, 1), (2, 8),
  (257, 1), (263, 1), (269, 1), (271, 1)
]

private def c5_6_w2_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (53, 5, 29, 1, 19, 1), (73, 5, 37, 1, 5, 2), (83, 5, 43, 1, 29, 1),
  (89, 6, 47, 1, 31, 1), (90, 6, 47, 1, 31, 1), (91, 5, 47, 1, 2, 5),
  (113, 6, 59, 1, 23, 1), (114, 6, 59, 1, 23, 1), (115, 5, 59, 1, 17, 1),
  (131, 5, 67, 1, 3, 3), (139, 6, 71, 1, 47, 1), (140, 6, 71, 1, 47, 1),
  (141, 6, 73, 1, 29, 1), (142, 6, 73, 1, 7, 2), (143, 5, 73, 1, 7, 2),
  (157, 5, 3, 4, 53, 1), (173, 5, 89, 1, 59, 1), (181, 6, 61, 1, 37, 1),
  (182, 6, 61, 1, 37, 1), (183, 6, 47, 1, 37, 1), (184, 6, 47, 1, 37, 1),
  (185, 5, 47, 1, 3, 3), (199, 6, 101, 1, 67, 1), (200, 6, 101, 1, 67, 1),
  (201, 6, 103, 1, 41, 1), (202, 6, 103, 1, 41, 1), (203, 6, 103, 1, 41, 1),
  (204, 6, 103, 1, 41, 1), (205, 5, 103, 1, 23, 1), (211, 6, 107, 1, 71, 1),
  (212, 6, 107, 1, 71, 1), (213, 6, 109, 1, 43, 1), (214, 6, 109, 1, 73, 1),
  (215, 6, 109, 1, 73, 1), (216, 6, 109, 1, 73, 1), (217, 5, 109, 1, 73, 1),
  (233, 5, 79, 1, 59, 1), (243, 6, 61, 1, 7, 2), (244, 6, 83, 1, 7, 2),
  (245, 5, 5, 3, 83, 1), (257, 5, 131, 1, 37, 1), (263, 5, 89, 1, 67, 1)
]

private def c5_6_w3_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (151, 5, 31, 1, 19, 1, 17, 1)
]

private lemma c5_6_ok_0 :
    checkChunk 5 6 c5_6_lad_0 c5_6_w2_0 c5_6_w3_0 = true := by
  decide

private lemma c5_6_0 (k m n : ℕ)
    (hkLo : 5 ≤ k) (hkHi : k ≤ 6)
    (hlo : 2 ≤ m) (hhi : m < 271) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c5_6_ok_0 hkLo hkHi
    (by rw [show firstVal c5_6_lad_0 = 2 by decide]; exact hlo)
    (by rw [show lastVal c5_6_lad_0 = 271 by decide]; exact hhi)
    hnm

private def c5_6_lad_1 : List (ℕ × ℕ) :=
[
  (271, 1), (277, 1), (281, 1), (283, 1), (17, 2), (293, 1), (307, 1), (311, 1),
  (313, 1), (317, 1), (331, 1), (337, 1), (7, 3), (347, 1), (349, 1), (353, 1),
  (359, 1), (19, 2), (367, 1), (373, 1), (379, 1), (383, 1), (389, 1), (397, 1),
  (401, 1), (409, 1), (419, 1), (421, 1), (431, 1), (433, 1), (439, 1), (443, 1),
  (449, 1), (457, 1), (461, 1), (463, 1), (467, 1), (479, 1)
]

private def c5_6_w2_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (271, 5, 137, 1, 5, 2), (283, 5, 71, 1, 41, 1), (293, 6, 149, 1, 59, 1),
  (294, 6, 149, 1, 59, 1), (295, 6, 149, 1, 3, 3), (296, 6, 149, 1, 43, 1),
  (297, 6, 151, 1, 43, 1), (298, 6, 151, 1, 101, 1), (299, 6, 151, 1, 101, 1),
  (300, 6, 151, 1, 101, 1), (301, 5, 151, 1, 101, 1), (317, 6, 107, 1, 2, 6),
  (318, 6, 107, 1, 2, 6), (319, 6, 107, 1, 3, 4), (320, 6, 107, 1, 3, 4),
  (321, 6, 163, 1, 5, 2), (322, 6, 163, 1, 109, 1), (323, 6, 163, 1, 109, 1),
  (324, 6, 163, 1, 109, 1), (325, 5, 163, 1, 109, 1), (331, 5, 167, 1, 67, 1),
  (337, 5, 13, 2, 113, 1), (353, 5, 179, 1, 71, 1), (361, 5, 181, 1, 11, 2),
  (367, 5, 53, 1, 41, 1), (373, 5, 5, 3, 47, 1), (383, 5, 193, 1, 2, 7),
  (389, 6, 197, 1, 131, 1), (390, 6, 197, 1, 131, 1), (391, 5, 197, 1, 131, 1),
  (401, 6, 101, 1, 3, 4), (402, 6, 101, 1, 3, 4), (403, 5, 101, 1, 3, 4),
  (409, 6, 137, 1, 103, 1), (410, 6, 137, 1, 103, 1), (411, 6, 103, 1, 83, 1),
  (412, 6, 139, 1, 83, 1), (413, 5, 139, 1, 83, 1), (421, 6, 211, 1, 47, 1),
  (422, 6, 71, 1, 61, 1), (423, 6, 107, 1, 61, 1), (424, 6, 107, 1, 61, 1),
  (425, 5, 107, 1, 61, 1), (433, 5, 109, 1, 29, 1), (443, 5, 223, 1, 149, 1),
  (449, 6, 227, 1, 151, 1), (450, 6, 227, 1, 151, 1), (451, 5, 227, 1, 151, 1),
  (467, 6, 157, 1, 67, 1), (468, 6, 157, 1, 67, 1), (469, 6, 157, 1, 59, 1),
  (470, 6, 157, 1, 59, 1), (471, 6, 79, 1, 43, 1), (472, 6, 79, 1, 43, 1),
  (473, 5, 239, 1, 53, 1)
]

private def c5_6_w3_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[]

private lemma c5_6_ok_1 :
    checkChunk 5 6 c5_6_lad_1 c5_6_w2_1 c5_6_w3_1 = true := by
  decide

private lemma c5_6_1 (k m n : ℕ)
    (hkLo : 5 ≤ k) (hkHi : k ≤ 6)
    (hlo : 271 ≤ m) (hhi : m < 479) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c5_6_ok_1 hkLo hkHi
    (by rw [show firstVal c5_6_lad_1 = 271 by decide]; exact hlo)
    (by rw [show lastVal c5_6_lad_1 = 479 by decide]; exact hhi)
    hnm

private def c5_6_lad_2 : List (ℕ × ℕ) :=
[
  (479, 1), (487, 1), (491, 1), (499, 1), (503, 1)
]

private def c5_6_w2_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (479, 6, 241, 1, 37, 1), (480, 6, 241, 1, 97, 1), (481, 5, 3, 5, 97, 1),
  (493, 5, 83, 1, 71, 1)
]

private def c5_6_w3_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (491, 6, 41, 1, 31, 1, 29, 1), (492, 6, 71, 1, 31, 1, 29, 1)
]

private lemma c5_6_ok_2 :
    checkChunk 5 6 c5_6_lad_2 c5_6_w2_2 c5_6_w3_2 = true := by
  decide

private lemma c5_6_2 (k m n : ℕ)
    (hkLo : 5 ≤ k) (hkHi : k ≤ 6)
    (hlo : 479 ≤ m) (hhi : m < 503) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c5_6_ok_2 hkLo hkHi
    (by rw [show firstVal c5_6_lad_2 = 479 by decide]; exact hlo)
    (by rw [show lastVal c5_6_lad_2 = 503 by decide]; exact hhi)
    hnm

private theorem elim_k5_6_lt_500 (k m n : ℕ)
    (hkLo : 5 ≤ k) (hkHi : k ≤ 6) (hm : m < 500) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hm2 : m < 2
  · exact lcmInterval_ne_of_prime_in_Ioc (by omega) Nat.prime_two
      (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩) hnm
  ·
    by_cases hm_0_3 : m < 271
    ·
      exact c5_6_0 k m n hkLo hkHi (by omega) (by omega) hnm
    ·
      by_cases hm_1_3 : m < 479
      ·
        exact c5_6_1 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        exact c5_6_2 k m n hkLo hkHi (by omega) (by omega) hnm

-- =============================================================================
-- SECTION 6: CERTIFIED CHUNKS FOR 7 <= k <= 16 (m < 1000)
-- =============================================================================
private def c7_16_lad_0 : List (ℕ × ℕ) :=
[
  (2, 1), (3, 2), (2, 4), (23, 1), (29, 1), (2, 5), (37, 1), (43, 1),
  (7, 2), (53, 1), (59, 1), (2, 6), (71, 1), (73, 1), (79, 1), (83, 1),
  (89, 1), (97, 1), (103, 1), (109, 1), (113, 1), (11, 2), (2, 7), (131, 1),
  (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (13, 2), (173, 1),
  (179, 1), (181, 1), (191, 1), (197, 1), (199, 1), (211, 1), (223, 1), (229, 1),
  (233, 1), (239, 1), (3, 5), (251, 1), (257, 1), (263, 1), (269, 1), (271, 1),
  (277, 1), (283, 1), (17, 2), (293, 1), (307, 1), (313, 1), (317, 1), (331, 1),
  (337, 1), (7, 3), (349, 1), (353, 1)
]

private def c7_16_w2_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (89, 7, 47, 1, 2, 5), (113, 7, 59, 1, 23, 1), (139, 9, 73, 1, 47, 1),
  (140, 8, 73, 1, 7, 2), (141, 7, 73, 1, 7, 2), (181, 9, 61, 1, 47, 1),
  (182, 8, 61, 1, 47, 1), (183, 7, 47, 1, 37, 1), (199, 11, 103, 1, 67, 1),
  (200, 10, 103, 1, 67, 1), (201, 9, 103, 1, 41, 1), (202, 8, 103, 1, 41, 1),
  (203, 7, 103, 1, 41, 1), (211, 11, 109, 1, 71, 1), (212, 10, 109, 1, 73, 1),
  (213, 9, 109, 1, 73, 1), (214, 8, 109, 1, 73, 1), (215, 7, 109, 1, 73, 1),
  (243, 7, 5, 3, 83, 1), (293, 13, 149, 1, 59, 1), (294, 12, 149, 1, 59, 1),
  (295, 11, 151, 1, 43, 1), (296, 10, 151, 1, 101, 1), (297, 9, 151, 1, 101, 1),
  (298, 8, 151, 1, 101, 1), (299, 7, 151, 1, 101, 1), (317, 13, 107, 1, 3, 4),
  (318, 12, 107, 1, 3, 4), (319, 11, 163, 1, 107, 1), (320, 10, 163, 1, 109, 1),
  (321, 9, 163, 1, 109, 1), (322, 8, 163, 1, 109, 1), (323, 7, 163, 1, 109, 1)
]

private def c7_16_w3_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[]

private lemma c7_16_ok_0 :
    checkChunk 7 16 c7_16_lad_0 c7_16_w2_0 c7_16_w3_0 = true := by
  decide

private lemma c7_16_0 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 16)
    (hlo : 2 ≤ m) (hhi : m < 353) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_16_ok_0 hkLo hkHi
    (by rw [show firstVal c7_16_lad_0 = 2 by decide]; exact hlo)
    (by rw [show lastVal c7_16_lad_0 = 353 by decide]; exact hhi)
    hnm

private def c7_16_lad_1 : List (ℕ × ℕ) :=
[
  (353, 1), (359, 1), (19, 2), (367, 1), (373, 1), (379, 1), (383, 1), (389, 1),
  (397, 1), (401, 1), (409, 1), (419, 1), (421, 1), (431, 1), (433, 1), (439, 1),
  (443, 1), (449, 1), (457, 1), (463, 1), (467, 1), (479, 1), (487, 1), (491, 1),
  (499, 1), (503, 1), (509, 1), (2, 9), (521, 1), (523, 1), (23, 2), (541, 1),
  (547, 1), (557, 1), (563, 1), (569, 1), (571, 1), (577, 1), (587, 1), (593, 1),
  (599, 1), (601, 1), (607, 1), (613, 1), (619, 1), (5, 4), (631, 1), (641, 1),
  (647, 1), (653, 1), (659, 1), (661, 1), (673, 1), (677, 1), (683, 1), (691, 1),
  (701, 1), (709, 1), (719, 1), (727, 1)
]

private def c7_16_w2_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (389, 7, 197, 1, 131, 1), (401, 7, 101, 1, 3, 4), (409, 9, 137, 1, 103, 1),
  (410, 8, 139, 1, 103, 1), (411, 7, 139, 1, 103, 1), (421, 9, 211, 1, 61, 1),
  (422, 8, 107, 1, 61, 1), (423, 7, 107, 1, 61, 1), (449, 7, 227, 1, 151, 1),
  (467, 11, 157, 1, 67, 1), (468, 10, 157, 1, 67, 1), (469, 9, 157, 1, 59, 1),
  (470, 8, 157, 1, 59, 1), (471, 7, 239, 1, 53, 1), (479, 7, 3, 5, 97, 1),
  (491, 7, 83, 1, 71, 1), (512, 8, 257, 1, 173, 1), (513, 7, 257, 1, 173, 1),
  (529, 11, 107, 1, 89, 1), (530, 10, 179, 1, 107, 1), (531, 9, 269, 1, 179, 1),
  (532, 8, 269, 1, 179, 1), (533, 7, 269, 1, 179, 1), (547, 9, 277, 1, 79, 1),
  (548, 8, 277, 1, 79, 1), (549, 7, 277, 1, 79, 1), (577, 9, 17, 2, 193, 1),
  (578, 8, 193, 1, 83, 1), (579, 7, 293, 1, 83, 1), (631, 9, 317, 1, 211, 1),
  (632, 8, 317, 1, 211, 1), (633, 7, 317, 1, 2, 7), (661, 11, 331, 1, 29, 1),
  (662, 10, 223, 1, 167, 1), (663, 9, 223, 1, 167, 1), (664, 8, 223, 1, 167, 1),
  (665, 7, 223, 1, 167, 1), (683, 7, 7, 3, 229, 1), (691, 9, 349, 1, 139, 1),
  (692, 8, 349, 1, 233, 1), (693, 7, 349, 1, 233, 1), (701, 7, 353, 1, 101, 1),
  (709, 9, 179, 1, 79, 1), (710, 8, 239, 1, 179, 1), (711, 7, 359, 1, 239, 1),
  (719, 7, 19, 2, 241, 1)
]

private def c7_16_w3_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[]

private lemma c7_16_ok_1 :
    checkChunk 7 16 c7_16_lad_1 c7_16_w2_1 c7_16_w3_1 = true := by
  decide

private lemma c7_16_1 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 16)
    (hlo : 353 ≤ m) (hhi : m < 727) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_16_ok_1 hkLo hkHi
    (by rw [show firstVal c7_16_lad_1 = 353 by decide]; exact hlo)
    (by rw [show lastVal c7_16_lad_1 = 727 by decide]; exact hhi)
    hnm

private def c7_16_lad_2 : List (ℕ × ℕ) :=
[
  (727, 1), (733, 1), (739, 1), (743, 1), (751, 1), (757, 1), (761, 1), (769, 1),
  (773, 1), (787, 1), (797, 1), (809, 1), (811, 1), (821, 1), (827, 1), (829, 1),
  (839, 1), (29, 2), (853, 1), (859, 1), (863, 1), (877, 1), (883, 1), (887, 1),
  (907, 1), (911, 1), (919, 1), (929, 1), (937, 1), (941, 1), (947, 1), (953, 1),
  (31, 2), (967, 1), (971, 1), (977, 1), (983, 1), (991, 1), (997, 1)
]

private def c7_16_w2_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (743, 7, 373, 1, 149, 1), (761, 7, 383, 1, 2, 8), (773, 13, 389, 1, 41, 1),
  (774, 12, 389, 1, 71, 1), (775, 11, 389, 1, 71, 1), (776, 10, 389, 1, 71, 1),
  (777, 9, 389, 1, 71, 1), (778, 8, 157, 1, 71, 1), (779, 7, 157, 1, 131, 1),
  (787, 9, 397, 1, 263, 1), (788, 8, 397, 1, 263, 1), (789, 7, 397, 1, 113, 1),
  (797, 11, 401, 1, 89, 1), (798, 10, 401, 1, 89, 1), (799, 9, 401, 1, 89, 1),
  (800, 8, 401, 1, 269, 1), (801, 7, 401, 1, 269, 1), (811, 9, 409, 1, 271, 1),
  (812, 8, 409, 1, 271, 1), (813, 7, 409, 1, 163, 1), (829, 9, 277, 1, 167, 1),
  (830, 8, 277, 1, 167, 1), (831, 7, 419, 1, 167, 1), (841, 11, 421, 1, 281, 1),
  (842, 10, 283, 1, 211, 1), (843, 9, 283, 1, 211, 1), (844, 8, 283, 1, 13, 2),
  (845, 7, 283, 1, 11, 2), (863, 13, 433, 1, 17, 2), (864, 12, 433, 1, 17, 2),
  (865, 11, 433, 1, 17, 2), (866, 10, 17, 2, 109, 1), (867, 9, 109, 1, 97, 1),
  (868, 8, 5, 3, 109, 1), (869, 7, 5, 3, 109, 1), (887, 16, 223, 1, 127, 1),
  (888, 16, 223, 1, 179, 1), (889, 16, 223, 1, 179, 1), (890, 16, 223, 1, 179, 1),
  (891, 15, 449, 1, 179, 1), (892, 14, 449, 1, 179, 1), (893, 13, 449, 1, 179, 1),
  (894, 12, 449, 1, 179, 1), (895, 11, 449, 1, 2, 7), (896, 10, 449, 1, 53, 1),
  (897, 9, 449, 1, 53, 1), (898, 8, 181, 1, 113, 1), (899, 7, 181, 1, 151, 1),
  (911, 7, 457, 1, 131, 1), (919, 9, 463, 1, 307, 1), (920, 8, 463, 1, 307, 1),
  (921, 7, 463, 1, 103, 1), (929, 7, 467, 1, 311, 1), (953, 7, 479, 1, 191, 1),
  (983, 7, 197, 1, 47, 1)
]

private def c7_16_w3_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[]

private lemma c7_16_ok_2 :
    checkChunk 7 16 c7_16_lad_2 c7_16_w2_2 c7_16_w3_2 = true := by
  decide

private lemma c7_16_2 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 16)
    (hlo : 727 ≤ m) (hhi : m < 997) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_16_ok_2 hkLo hkHi
    (by rw [show firstVal c7_16_lad_2 = 727 by decide]; exact hlo)
    (by rw [show lastVal c7_16_lad_2 = 997 by decide]; exact hhi)
    hnm

private def c7_16_lad_3 : List (ℕ × ℕ) :=
[
  (997, 1), (1009, 1)
]

private def c7_16_w2_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (997, 11, 499, 1, 59, 1), (998, 10, 251, 1, 67, 1), (999, 9, 503, 1, 67, 1),
  (1000, 8, 503, 1, 67, 1), (1001, 7, 503, 1, 67, 1)
]

private def c7_16_w3_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[]

private lemma c7_16_ok_3 :
    checkChunk 7 16 c7_16_lad_3 c7_16_w2_3 c7_16_w3_3 = true := by
  decide

private lemma c7_16_3 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 16)
    (hlo : 997 ≤ m) (hhi : m < 1009) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_16_ok_3 hkLo hkHi
    (by rw [show firstVal c7_16_lad_3 = 997 by decide]; exact hlo)
    (by rw [show lastVal c7_16_lad_3 = 1009 by decide]; exact hhi)
    hnm

private theorem elim_k7_16_lt_1000 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 16) (hm : m < 1000) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hm2 : m < 2
  · exact lcmInterval_ne_of_prime_in_Ioc (by omega) Nat.prime_two
      (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩) hnm
  ·
    by_cases hm_0_4 : m < 727
    ·
      by_cases hm_0_2 : m < 353
      ·
        exact c7_16_0 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        exact c7_16_1 k m n hkLo hkHi (by omega) (by omega) hnm
    ·
      by_cases hm_2_4 : m < 997
      ·
        exact c7_16_2 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        exact c7_16_3 k m n hkLo hkHi (by omega) (by omega) hnm

-- =============================================================================
-- SECTION 7: CERTIFIED CHUNKS FOR 17 <= k <= 28 (m < 5000)
-- =============================================================================
private def c17_28_lad_0 : List (ℕ × ℕ) :=
[
  (2, 1), (19, 1), (2, 5), (7, 2), (2, 6), (3, 4), (97, 1), (113, 1),
  (2, 7), (139, 1), (151, 1), (167, 1), (181, 1), (197, 1), (211, 1), (227, 1),
  (3, 5), (257, 1), (271, 1), (283, 1), (293, 1), (307, 1), (317, 1), (331, 1),
  (347, 1), (19, 2), (373, 1), (389, 1), (401, 1), (409, 1), (421, 1), (433, 1),
  (449, 1), (463, 1), (479, 1), (491, 1), (503, 1), (2, 9), (23, 2), (541, 1),
  (557, 1), (571, 1), (587, 1), (601, 1), (617, 1), (631, 1), (647, 1), (661, 1),
  (677, 1), (691, 1), (701, 1), (709, 1), (719, 1), (733, 1), (743, 1), (757, 1),
  (773, 1), (787, 1), (797, 1), (811, 1)
]

private def c17_28_w2_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[]

private def c17_28_w3_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[]

private lemma c17_28_ok_0 :
    checkChunk 17 28 c17_28_lad_0 c17_28_w2_0 c17_28_w3_0 = true := by
  decide

private lemma c17_28_0 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 2 ≤ m) (hhi : m < 811) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_0 hkLo hkHi
    (by rw [show firstVal c17_28_lad_0 = 2 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_0 = 811 by decide]; exact hhi)
    hnm

private def c17_28_lad_1 : List (ℕ × ℕ) :=
[
  (811, 1), (827, 1), (29, 2), (857, 1), (863, 1), (877, 1), (887, 1), (907, 1),
  (919, 1), (929, 1), (941, 1), (953, 1), (967, 1), (983, 1), (997, 1), (1013, 1),
  (2, 10), (1039, 1), (1051, 1), (1063, 1), (1069, 1), (1087, 1), (1103, 1), (1117, 1),
  (1129, 1), (1151, 1), (1163, 1), (1171, 1), (1187, 1), (1201, 1), (1217, 1), (1231, 1),
  (1237, 1), (1249, 1), (1259, 1), (1277, 1), (1291, 1), (1307, 1), (1321, 1), (11, 3),
  (1361, 1), (1373, 1), (1381, 1), (1399, 1), (1409, 1), (1423, 1), (1439, 1), (1453, 1),
  (1459, 1), (1471, 1), (1487, 1), (1499, 1), (1511, 1), (1523, 1), (1531, 1), (1543, 1),
  (1559, 1), (1571, 1), (1583, 1), (1597, 1)
]

private def c17_28_w2_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (887, 19, 449, 1, 179, 1), (888, 18, 449, 1, 181, 1), (889, 17, 449, 1, 181, 1),
  (1069, 17, 541, 1, 19, 2), (1129, 21, 571, 1, 379, 1), (1130, 20, 571, 1, 379, 1),
  (1131, 19, 571, 1, 379, 1), (1132, 18, 571, 1, 383, 1), (1133, 17, 571, 1, 383, 1),
  (1259, 17, 631, 1, 421, 1), (1331, 28, 673, 1, 449, 1), (1332, 28, 673, 1, 449, 1),
  (1333, 27, 673, 1, 449, 1), (1334, 26, 673, 1, 449, 1), (1335, 25, 673, 1, 449, 1),
  (1336, 24, 673, 1, 449, 1), (1337, 23, 677, 1, 449, 1), (1338, 22, 677, 1, 449, 1),
  (1339, 21, 677, 1, 449, 1), (1340, 20, 677, 1, 449, 1), (1341, 19, 677, 1, 449, 1),
  (1342, 18, 677, 1, 449, 1), (1343, 17, 677, 1, 449, 1), (1381, 17, 691, 1, 463, 1)
]

private def c17_28_w3_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[]

private lemma c17_28_ok_1 :
    checkChunk 17 28 c17_28_lad_1 c17_28_w2_1 c17_28_w3_1 = true := by
  decide

private lemma c17_28_1 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 811 ≤ m) (hhi : m < 1597) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_1 hkLo hkHi
    (by rw [show firstVal c17_28_lad_1 = 811 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_1 = 1597 by decide]; exact hhi)
    hnm

private def c17_28_lad_2 : List (ℕ × ℕ) :=
[
  (1597, 1), (1613, 1), (1627, 1), (1637, 1), (1657, 1), (1669, 1), (41, 2), (1697, 1),
  (1709, 1), (1723, 1), (1733, 1), (1747, 1), (1759, 1), (1777, 1), (1789, 1), (1801, 1),
  (1811, 1), (1823, 1), (1831, 1), (1847, 1), (1861, 1), (1877, 1), (1889, 1), (1901, 1),
  (1913, 1), (1931, 1), (1933, 1), (1949, 1), (1951, 1), (1973, 1), (1987, 1), (2003, 1),
  (2017, 1), (2029, 1), (2039, 1), (2053, 1), (2069, 1), (2083, 1), (2099, 1), (2113, 1),
  (2129, 1), (2143, 1), (2153, 1), (2161, 1), (2179, 1), (3, 7), (2203, 1), (2213, 1),
  (2221, 1), (2237, 1), (2251, 1), (2267, 1), (2281, 1), (2297, 1), (2311, 1), (2333, 1),
  (2347, 1), (2357, 1), (2371, 1), (2383, 1)
]

private def c17_28_w2_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (1637, 19, 827, 1, 547, 1), (1638, 18, 827, 1, 547, 1), (1639, 17, 827, 1, 547, 1),
  (1759, 17, 887, 1, 587, 1), (1913, 17, 31, 2, 643, 1), (1951, 21, 983, 1, 653, 1),
  (1952, 20, 983, 1, 653, 1), (1953, 19, 983, 1, 653, 1), (1954, 18, 983, 1, 653, 1),
  (1955, 17, 983, 1, 653, 1), (2161, 17, 1087, 1, 433, 1), (2311, 21, 1163, 1, 773, 1),
  (2312, 20, 1163, 1, 773, 1), (2313, 19, 1163, 1, 773, 1), (2314, 18, 1163, 1, 773, 1),
  (2315, 17, 1163, 1, 773, 1)
]

private def c17_28_w3_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[]

private lemma c17_28_ok_2 :
    checkChunk 17 28 c17_28_lad_2 c17_28_w2_2 c17_28_w3_2 = true := by
  decide

private lemma c17_28_2 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 1597 ≤ m) (hhi : m < 2383) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_2 hkLo hkHi
    (by rw [show firstVal c17_28_lad_2 = 1597 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_2 = 2383 by decide]; exact hhi)
    hnm

private def c17_28_lad_3 : List (ℕ × ℕ) :=
[
  (2383, 1), (2399, 1), (2411, 1), (2423, 1), (2437, 1), (2447, 1), (2459, 1), (2473, 1),
  (2477, 1), (2503, 1), (2521, 1), (2531, 1), (2543, 1), (2557, 1), (2579, 1), (2593, 1),
  (2609, 1), (2621, 1), (2633, 1), (2647, 1), (2663, 1), (2677, 1), (2693, 1), (2707, 1),
  (2719, 1), (2731, 1), (2741, 1), (2753, 1), (2767, 1), (2777, 1), (2791, 1), (2803, 1),
  (2819, 1), (2833, 1), (2843, 1), (2857, 1), (2861, 1), (2879, 1), (2887, 1), (2903, 1),
  (2917, 1), (2927, 1), (2939, 1), (2953, 1), (2969, 1), (2971, 1), (2999, 1), (3011, 1),
  (3023, 1), (3037, 1), (3049, 1), (3061, 1), (3067, 1), (3083, 1), (3089, 1), (3109, 1),
  (5, 5), (3137, 1), (3163, 1), (3169, 1)
]

private def c17_28_w2_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (2477, 25, 829, 1, 311, 1), (2478, 24, 829, 1, 499, 1), (2479, 23, 829, 1, 499, 1),
  (2480, 22, 829, 1, 499, 1), (2481, 21, 1249, 1, 829, 1), (2482, 20, 1249, 1, 829, 1),
  (2483, 19, 1249, 1, 829, 1), (2484, 18, 1249, 1, 829, 1), (2485, 17, 1249, 1, 829, 1),
  (2503, 17, 1259, 1, 839, 1), (2557, 21, 1283, 1, 857, 1), (2558, 20, 1283, 1, 857, 1),
  (2559, 19, 1283, 1, 857, 1), (2560, 18, 1283, 1, 859, 1), (2561, 17, 1289, 1, 859, 1),
  (2861, 17, 1439, 1, 409, 1), (2971, 27, 1493, 1, 991, 1), (2972, 26, 1493, 1, 991, 1),
  (2973, 25, 1493, 1, 331, 1), (2974, 24, 1493, 1, 997, 1), (2975, 23, 1493, 1, 997, 1),
  (2976, 22, 1493, 1, 997, 1), (2977, 21, 1493, 1, 997, 1), (2978, 20, 1493, 1, 997, 1),
  (2979, 19, 1493, 1, 997, 1), (2980, 18, 1493, 1, 997, 1), (2981, 17, 1499, 1, 997, 1),
  (3089, 19, 1553, 1, 1033, 1), (3090, 18, 1553, 1, 1033, 1), (3091, 17, 1553, 1, 1033, 1),
  (3137, 25, 1571, 1, 1051, 1), (3138, 24, 1571, 1, 1051, 1), (3139, 23, 1571, 1, 1051, 1),
  (3140, 22, 1571, 1, 1051, 1), (3141, 21, 1579, 1, 1051, 1), (3142, 20, 1579, 1, 1051, 1),
  (3143, 19, 1579, 1, 1051, 1), (3144, 18, 1579, 1, 1051, 1), (3145, 17, 1579, 1, 1051, 1)
]

private def c17_28_w3_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[]

private lemma c17_28_ok_3 :
    checkChunk 17 28 c17_28_lad_3 c17_28_w2_3 c17_28_w3_3 = true := by
  decide

private lemma c17_28_3 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 2383 ≤ m) (hhi : m < 3169) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_3 hkLo hkHi
    (by rw [show firstVal c17_28_lad_3 = 2383 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_3 = 3169 by decide]; exact hhi)
    hnm

private def c17_28_lad_4 : List (ℕ × ℕ) :=
[
  (3169, 1), (3181, 1), (3191, 1), (3203, 1), (3217, 1), (3229, 1), (3251, 1), (3259, 1),
  (3271, 1), (3299, 1), (3313, 1), (3329, 1), (3343, 1), (3359, 1), (3373, 1), (3389, 1),
  (3391, 1), (3407, 1), (3413, 1), (3433, 1), (3449, 1), (3463, 1), (3469, 1), (59, 2),
  (3491, 1), (3499, 1), (3511, 1), (3527, 1), (3541, 1), (3557, 1), (3571, 1), (3583, 1),
  (3593, 1), (3607, 1), (3623, 1), (3637, 1), (3643, 1), (3659, 1), (3673, 1), (3677, 1),
  (3691, 1), (3701, 1), (3709, 1), (61, 2), (3733, 1), (3739, 1), (3761, 1), (3769, 1),
  (3779, 1), (3793, 1), (3803, 1), (3821, 1), (3833, 1), (3847, 1), (3863, 1), (3877, 1),
  (3889, 1), (3907, 1), (3923, 1), (3931, 1)
]

private def c17_28_w2_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (3229, 21, 1621, 1, 647, 1), (3230, 20, 1621, 1, 647, 1), (3231, 19, 1621, 1, 647, 1),
  (3232, 18, 1621, 1, 647, 1), (3233, 17, 1621, 1, 647, 1), (3271, 27, 1637, 1, 1093, 1),
  (3272, 26, 1637, 1, 1093, 1), (3273, 25, 1637, 1, 1093, 1), (3274, 24, 1097, 1, 821, 1),
  (3275, 23, 1097, 1, 823, 1), (3276, 22, 1097, 1, 823, 1), (3277, 21, 1097, 1, 823, 1),
  (3278, 20, 1097, 1, 823, 1), (3279, 19, 1097, 1, 823, 1), (3280, 18, 1097, 1, 823, 1),
  (3281, 17, 1097, 1, 823, 1), (3413, 19, 1709, 1, 683, 1), (3414, 18, 1709, 1, 683, 1),
  (3415, 17, 1709, 1, 311, 1), (3739, 21, 1877, 1, 1249, 1), (3740, 20, 1877, 1, 1249, 1),
  (3741, 19, 1879, 1, 1249, 1), (3742, 18, 1879, 1, 1249, 1), (3743, 17, 1879, 1, 1249, 1),
  (3803, 17, 1907, 1, 761, 1), (3889, 17, 1951, 1, 1301, 1)
]

private def c17_28_w3_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[]

private lemma c17_28_ok_4 :
    checkChunk 17 28 c17_28_lad_4 c17_28_w2_4 c17_28_w3_4 = true := by
  decide

private lemma c17_28_4 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 3169 ≤ m) (hhi : m < 3931) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_4 hkLo hkHi
    (by rw [show firstVal c17_28_lad_4 = 3169 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_4 = 3931 by decide]; exact hhi)
    hnm

private def c17_28_lad_5 : List (ℕ × ℕ) :=
[
  (3931, 1), (3947, 1), (3967, 1), (3989, 1), (4003, 1), (4019, 1), (4027, 1), (4049, 1),
  (4057, 1), (4073, 1), (4079, 1), (2, 12), (4111, 1), (4127, 1), (4139, 1), (4153, 1),
  (4159, 1), (4177, 1), (4201, 1), (4217, 1), (4231, 1), (4243, 1), (4259, 1), (4273, 1),
  (4289, 1), (4297, 1), (4327, 1), (4339, 1), (4349, 1), (4363, 1), (4373, 1), (4391, 1),
  (4397, 1), (4409, 1), (4423, 1), (4441, 1), (4457, 1), (4463, 1), (4481, 1), (4493, 1),
  (4507, 1), (4523, 1), (4547, 1), (4561, 1), (4567, 1), (4583, 1), (4597, 1), (4603, 1),
  (4621, 1), (4637, 1), (4651, 1), (4663, 1), (4679, 1), (4691, 1), (4703, 1), (4721, 1),
  (4733, 1), (4751, 1), (4759, 1), (4783, 1)
]

private def c17_28_w2_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (3947, 19, 1979, 1, 1321, 1), (3948, 18, 1979, 1, 1321, 1), (3949, 17, 1979, 1, 1321, 1),
  (3967, 21, 1987, 1, 1327, 1), (3968, 20, 1987, 1, 1327, 1), (3969, 19, 1993, 1, 1327, 1),
  (3970, 18, 1993, 1, 1327, 1), (3971, 17, 1993, 1, 1327, 1), (4027, 21, 2017, 1, 577, 1),
  (4028, 20, 2017, 1, 809, 1), (4029, 19, 2017, 1, 809, 1), (4030, 18, 2017, 1, 809, 1),
  (4031, 17, 2017, 1, 809, 1), (4159, 17, 2087, 1, 463, 1), (4177, 23, 2089, 1, 599, 1),
  (4178, 22, 839, 1, 599, 1), (4179, 21, 1049, 1, 839, 1), (4180, 20, 1399, 1, 1049, 1),
  (4181, 19, 2099, 1, 1399, 1), (4182, 18, 2099, 1, 1399, 1), (4183, 17, 2099, 1, 1399, 1),
  (4297, 28, 2153, 1, 1433, 1), (4298, 28, 2153, 1, 1433, 1), (4299, 27, 2153, 1, 863, 1),
  (4300, 26, 2153, 1, 1439, 1), (4301, 25, 2153, 1, 1439, 1), (4302, 24, 2153, 1, 1439, 1),
  (4303, 23, 2153, 1, 1439, 1), (4304, 22, 2153, 1, 1439, 1), (4305, 21, 2161, 1, 1439, 1),
  (4306, 20, 2161, 1, 1439, 1), (4307, 19, 2161, 1, 1439, 1), (4308, 18, 2161, 1, 1439, 1),
  (4309, 17, 2161, 1, 1439, 1), (4373, 17, 3, 7, 1459, 1), (4423, 17, 2213, 1, 887, 1),
  (4463, 17, 2239, 1, 1493, 1), (4523, 23, 2269, 1, 1511, 1), (4524, 22, 2269, 1, 1511, 1),
  (4525, 21, 2269, 1, 1511, 1), (4526, 20, 2269, 1, 1511, 1), (4527, 19, 2269, 1, 1511, 1),
  (4528, 18, 2269, 1, 1511, 1), (4529, 17, 2273, 1, 1511, 1), (4603, 17, 2309, 1, 659, 1),
  (4703, 17, 2357, 1, 1571, 1), (4733, 17, 2371, 1, 1583, 1), (4759, 23, 2383, 1, 953, 1),
  (4760, 22, 2383, 1, 953, 1), (4761, 21, 2389, 1, 953, 1), (4762, 20, 2389, 1, 953, 1),
  (4763, 19, 2389, 1, 953, 1), (4764, 18, 2389, 1, 953, 1), (4765, 17, 2389, 1, 683, 1)
]

private def c17_28_w3_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[]

private lemma c17_28_ok_5 :
    checkChunk 17 28 c17_28_lad_5 c17_28_w2_5 c17_28_w3_5 = true := by
  decide

private lemma c17_28_5 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 3931 ≤ m) (hhi : m < 4783) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_5 hkLo hkHi
    (by rw [show firstVal c17_28_lad_5 = 3931 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_5 = 4783 by decide]; exact hhi)
    hnm

private def c17_28_lad_6 : List (ℕ × ℕ) :=
[
  (4783, 1), (4799, 1), (4813, 1), (4817, 1), (4831, 1), (4861, 1), (4877, 1), (4889, 1),
  (4903, 1), (4919, 1), (4933, 1), (4943, 1), (4957, 1), (4973, 1), (4987, 1), (5003, 1)
]

private def c17_28_w2_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (4831, 28, 2423, 1, 1613, 1), (4832, 28, 2423, 1, 1613, 1), (4833, 27, 2423, 1, 1613, 1),
  (4834, 26, 2423, 1, 1613, 1), (4835, 25, 2423, 1, 1613, 1), (4836, 24, 2423, 1, 1613, 1),
  (4837, 23, 2423, 1, 1613, 1), (4838, 22, 2423, 1, 1613, 1), (4839, 21, 2423, 1, 971, 1),
  (4840, 20, 2423, 1, 1619, 1), (4841, 19, 2423, 1, 1619, 1), (4842, 18, 2423, 1, 1619, 1),
  (4843, 17, 2423, 1, 1619, 1)
]

private def c17_28_w3_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[]

private lemma c17_28_ok_6 :
    checkChunk 17 28 c17_28_lad_6 c17_28_w2_6 c17_28_w3_6 = true := by
  decide

private lemma c17_28_6 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 4783 ≤ m) (hhi : m < 5003) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_6 hkLo hkHi
    (by rw [show firstVal c17_28_lad_6 = 4783 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_6 = 5003 by decide]; exact hhi)
    hnm

private theorem elim_k17_28_lt_5000 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28) (hm : m < 5000) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hm2 : m < 2
  · exact lcmInterval_ne_of_prime_in_Ioc (by omega) Nat.prime_two
      (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩) hnm
  ·
    by_cases hm_0_7 : m < 2383
    ·
      by_cases hm_0_3 : m < 811
      ·
        exact c17_28_0 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_1_3 : m < 1597
        ·
          exact c17_28_1 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          exact c17_28_2 k m n hkLo hkHi (by omega) (by omega) hnm
    ·
      by_cases hm_3_7 : m < 3931
      ·
        by_cases hm_3_5 : m < 3169
        ·
          exact c17_28_3 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          exact c17_28_4 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_5_7 : m < 4783
        ·
          exact c17_28_5 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          exact c17_28_6 k m n hkLo hkHi (by omega) (by omega) hnm

-- =============================================================================
-- SECTION 8: PUBLIC HYPOTHESES H1, H2, H3 AND MAIN REDUCTION THEOREM
-- =============================================================================

/-- Small-k residual branch `5 <= k <= 6` with proved bounds `500 <= m`, `162 <= n`,
    strict gap `n + k + 1 <= m`, and linear ceiling `m + 1 < 3 * (n + k)`. -/
def H1 : Prop :=
  ∀ k m n : ℕ,
    5 ≤ k → k ≤ 6 →
    500 ≤ m → 162 ≤ n →
    n + k + 1 ≤ m →
    m + 1 < 3 * (n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Mid-k residual branch `7 <= k <= 16` with proved bounds `1000 <= m`, `151 <= n`,
    strict gap `n + k + 1 <= m`, and linear ceiling `m + 1 < 6 * (n + k)`. -/
def H2 : Prop :=
  ∀ k m n : ℕ,
    7 ≤ k → k ≤ 16 →
    1000 ≤ m → 151 ≤ n →
    n + k + 1 ≤ m →
    m + 1 < 6 * (n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Upper small-k residual branch `17 <= k <= 28` with proved bounds `5000 <= m`, `427 <= n`,
    strict gap `n + k + 1 <= m`, and linear ceiling `m + 1 < 11 * (n + k)`. -/
def H3 : Prop :=
  ∀ k m n : ℕ,
    17 ≤ k → k ≤ 28 →
    5000 ≤ m → 427 ≤ n →
    n + k + 1 ≤ m →
    m + 1 < 11 * (n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1.H1
  intro k m n hk5 hk28 hnm heq
  have hgap : n + k + 1 ≤ m := strict_gap_of_eq_lcmInterval (by omega) hnm heq
  by_cases hk6 : k ≤ 6
  · have hm500 : 500 ≤ m := by
      by_contra hlt
      exact elim_k5_6_lt_500 k m n hk5 hk6 (by omega) hnm heq
    have hlin : m + 1 < 3 * (n + k) :=
      linear_ceiling_of_factorial_lt (by omega) (factorial_lt_pow_5_6 hk5 hk6) heq
    have hn162 : 162 ≤ n := by omega
    exact h1 k m n hk5 hk6 hm500 hn162 hgap hlin heq
  · by_cases hk16 : k ≤ 16
    · have hk7 : 7 ≤ k := by omega
      have hm1000 : 1000 ≤ m := by
        by_contra hlt
        exact elim_k7_16_lt_1000 k m n hk7 hk16 (by omega) hnm heq
      have hlin : m + 1 < 6 * (n + k) :=
        linear_ceiling_of_factorial_lt (by omega) (factorial_lt_pow_7_16 hk7 hk16) heq
      have hn151 : 151 ≤ n := by omega
      exact h2 k m n hk7 hk16 hm1000 hn151 hgap hlin heq
    · have hk17 : 17 ≤ k := by omega
      have hm5000 : 5000 ≤ m := by
        by_contra hlt
        exact elim_k17_28_lt_5000 k m n hk17 hk28 (by omega) hnm heq
      have hlin : m + 1 < 11 * (n + k) :=
        linear_ceiling_of_factorial_lt (by omega) (factorial_lt_pow_17_28 hk17 hk28) heq
      have hn427 : 427 ≤ n := by omega
      exact h3 k m n hk17 hk28 hm5000 hn427 hgap hlin heq

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1
