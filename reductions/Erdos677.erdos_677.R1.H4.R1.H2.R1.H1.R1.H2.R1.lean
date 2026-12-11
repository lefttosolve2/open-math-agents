import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Open Frontier Layer-2 Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H2.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1.H2
-- FormalConjectures commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Layer-2 Child Reduction (7 <= k <= 16):
Unconditional pure-kernel small-m / small-n collision eliminations, range-sharpened
factorial-defect linear ceilings, and 3-branch split of OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1.H2.

Proved unconditional upgrades injected into the three public hypotheses:
1. Range-sharpened factorial-defect linear ceilings (`prodInterval m k | (k - 1)! * prodInterval n k`):
   - `7 <= k <= 8`:   `m + 1 < 3 * (n + k)` (sharpened from `6 * (n + k)`)
   - `9 <= k <= 11`:  `m + 1 < 4 * (n + k)` (sharpened from `6 * (n + k)`)
   - `12 <= k <= 16`: `m + 1 < 6 * (n + k)` (inherited from parent `H2`)
2. Pure-kernel prime-power ladder plus two-prime-power and three-prime-power witness
   eliminations (primality certified up to `10200 = 101 ^ 2 - 1` via three primorial GCDs,
   all chunks `<= 60` elements, balanced binary dispatch, max witness recursion depth `<= 23`):
   - `7 <= k <= 8`:   eliminates all `1000 <= m < 3000` (upgrading to `3000 <= m` and `993 <= n`)
   - `9 <= k <= 11`:  eliminates all `1000 <= m < 5000` (upgrading to `5000 <= m` and `1240 <= n`)
   - `12 <= k <= 16`: eliminates all `1000 <= m < 10000` (upgrading to `10000 <= m` and `1651 <= n`)
   In every branch `10 * k < m` holds with massive margin (`m >= 375 * k`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1

open Finset Nat

-- =============================================================================
-- SECTION 1: BASIC INTERVAL LCM AND RANGE-SHARPENED LINEAR CEILING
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

private lemma factorial_lt_pow_7_8 {k : ℕ} (hlo : 7 ≤ k) (hhi : k ≤ 8) :
    (k - 1).factorial < 3 ^ k := by
  interval_cases k <;> decide

private lemma factorial_lt_pow_9_11 {k : ℕ} (hlo : 9 ≤ k) (hhi : k ≤ 11) :
    (k - 1).factorial < 4 ^ k := by
  interval_cases k <;> decide

-- =============================================================================
-- SECTION 2: FAST PURE-KERNEL PRIMALITY CERTIFIER UP TO 10200 = 101 ^ 2 - 1
-- =============================================================================

private def primorialA : ℕ := 6469693230
private def primorialB : ℕ := 1214635883296783
private def primorialC : ℕ := 293391909323

private def isFastPrime (p : ℕ) : Bool :=
  if p < 101 then
    2 ≤ p && (p == 2 || p == 3 || p == 5 || p == 7 ||
      (p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0))
  else if p < 10201 then
    Nat.gcd p primorialA == 1 && Nat.gcd p primorialB == 1 && Nat.gcd p primorialC == 1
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

private def checkDvdPrimorialRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
      let d := lo + len
      (if 7 < d && d % 2 != 0 && d % 3 != 0 && d % 5 != 0 && d % 7 != 0 then
        (primorialA % d == 0 || primorialB % d == 0 || primorialC % d == 0)
       else true) && checkDvdPrimorialRange lo len

private lemma checkDvdPrimorial_lo : checkDvdPrimorialRange 8 50 = true := by
  decide

private lemma checkDvdPrimorial_hi : checkDvdPrimorialRange 58 43 = true := by
  decide

private lemma checkDvdPrimorialRange_sound (lo : ℕ) :
    ∀ len, checkDvdPrimorialRange lo len = true →
      ∀ d, lo ≤ d → d < lo + len →
        7 < d → d % 2 ≠ 0 → d % 3 ≠ 0 → d % 5 ≠ 0 → d % 7 ≠ 0 →
        d ∣ primorialA ∨ d ∣ primorialB ∨ d ∣ primorialC := by
  intro len
  induction len with
  | zero =>
      intro _ d hlo hhi
      omega
  | succ l ih =>
      intro h d hlo hhi h7 h2 h3 h5 h7m
      simp only [checkDvdPrimorialRange, Bool.and_eq_true] at h
      by_cases hEq : d = lo + l
      · subst hEq
        have hcond : (7 < lo + l && (lo + l) % 2 != 0 && (lo + l) % 3 != 0 &&
            (lo + l) % 5 != 0 && (lo + l) % 7 != 0) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, and_assoc]
          exact ⟨h7, h2, h3, h5, h7m⟩
        have h1' := h.1
        simp only [h7, h2, h3, h5, h7m, decide_true, bne_iff_ne, ne_eq, not_false_eq_true,
          and_self, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, or_assoc] at h1'
        rcases h1' with hA | hB | hC
        · exact Or.inl (Nat.dvd_of_mod_eq_zero hA)
        · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero hB))
        · exact Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero hC))
      · exact ih h.2 d hlo (by omega) h7 h2 h3 h5 h7m

private lemma prime_lt_101_dvd_primorial {d : ℕ} (hd : d.Prime) (hlt : d < 101) :
    d ∣ primorialA ∨ d ∣ primorialB ∨ d ∣ primorialC := by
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
    by_cases h58 : d < 58
    · exact checkDvdPrimorialRange_sound 8 50 checkDvdPrimorial_lo d (by omega) (by omega)
        (by omega) hnd2 hnd3 hnd5 hnd7
    · exact checkDvdPrimorialRange_sound 58 43 checkDvdPrimorial_hi d (by omega) (by omega)
        (by omega) hnd2 hnd3 hnd5 hnd7

private lemma isFastPrime_sound {p : ℕ} (hp : isFastPrime p = true) : p.Prime := by
  unfold isFastPrime at hp
  split_ifs at hp with h101 h10201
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
  · simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hp
    rcases hp with ⟨hg1, hg2, hg3⟩
    by_contra hnp
    have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hq_lt101 : p.minFac < 101 := by nlinarith
    rcases prime_lt_101_dvd_primorial hq_prime hq_lt101 with hA | hB | hC
    · exact hq_prime.not_dvd_one (hg1 ▸ Nat.dvd_gcd hq_dvd hA)
    · exact hq_prime.not_dvd_one (hg2 ▸ Nat.dvd_gcd hq_dvd hB)
    · exact hq_prime.not_dvd_one (hg3 ▸ Nat.dvd_gcd hq_dvd hC)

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
-- SECTION 5: CERTIFIED CHUNKS FOR 7 <= k <= 8 (1000 <= m < 3000)
-- =============================================================================

private def c7_8_lad_0 : List (ℕ × ℕ) :=
[
  (997,1), (1009,1), (1013,1), (1019,1), (2,10), (1031,1), (1033,1), (1039,1), (1049,1), (1051,1),
  (1061,1), (1063,1), (1069,1), (1087,1), (1093,1), (1097,1), (1103,1), (1109,1), (1117,1), (1123,1),
  (1129,1), (1151,1), (1153,1), (1163,1), (1171,1), (1181,1), (1187,1), (1193,1), (1201,1), (1213,1),
  (1217,1), (1223,1), (1229,1), (1231,1), (1237,1)
]

private def c7_8_w2_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (997,8,499,1,59,1), (998,8,251,1,67,1), (999,8,503,1,67,1), (1000,8,503,1,67,1),
  (1001,7,503,1,67,1), (1039,8,523,1,347,1), (1040,8,523,1,349,1), (1041,7,523,1,349,1),
  (1051,8,23,2,211,1), (1052,8,23,2,353,1), (1053,7,23,2,353,1), (1069,8,269,1,43,1),
  (1070,8,359,1,269,1), (1071,8,359,1,269,1), (1072,8,359,1,269,1), (1073,8,359,1,269,1),
  (1074,8,359,1,269,1), (1075,8,541,1,359,1), (1076,8,541,1,19,2), (1077,8,541,1,19,2),
  (1078,8,541,1,19,2), (1079,7,541,1,19,2), (1109,7,557,1,223,1), (1129,8,283,1,227,1),
  (1130,8,379,1,283,1), (1131,8,569,1,379,1), (1132,8,569,1,379,1), (1133,8,569,1,379,1),
  (1134,8,569,1,379,1), (1135,8,571,1,379,1), (1136,8,571,1,379,1), (1137,8,571,1,163,1),
  (1138,8,571,1,229,1), (1139,8,571,1,229,1), (1140,8,571,1,229,1), (1141,8,571,1,229,1),
  (1142,8,383,1,229,1), (1143,7,383,1,229,1), (1153,8,577,1,89,1), (1154,8,17,2,89,1),
  (1155,7,17,2,89,1), (1163,7,389,1,233,1), (1171,8,587,1,107,1), (1172,8,587,1,131,1),
  (1173,7,587,1,131,1), (1193,7,599,1,239,1), (1201,8,601,1,401,1), (1202,8,401,1,241,1),
  (1203,8,241,1,151,1), (1204,8,241,1,173,1), (1205,7,173,1,151,1)
]

private lemma c7_8_ok_0 :
    checkChunk 7 8 c7_8_lad_0 c7_8_w2_0 [] = true := by
  decide

private lemma c7_8_0 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 8)
    (hlo : 997 ≤ m) (hhi : m < 1237) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_8_ok_0 hkLo hkHi hlo hhi hnm

private def c7_8_lad_1 : List (ℕ × ℕ) :=
[
  (1237,1), (1249,1), (1259,1), (1277,1), (1283,1), (1289,1), (1291,1), (1297,1), (1303,1), (1307,1),
  (1319,1), (1321,1), (1327,1), (11,3), (1361,1), (1367,1), (1373,1), (1381,1)
]

private def c7_8_w2_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (1237,8,619,1,113,1), (1238,8,311,1,113,1), (1239,8,311,1,113,1), (1240,8,311,1,113,1),
  (1241,7,311,1,113,1), (1249,8,5,4,251,1), (1250,8,419,1,313,1), (1251,7,419,1,313,1),
  (1259,8,631,1,421,1), (1260,8,631,1,421,1), (1261,8,631,1,421,1), (1262,8,421,1,317,1),
  (1263,8,317,1,181,1), (1264,8,317,1,181,1), (1265,8,317,1,181,1), (1266,8,317,1,181,1),
  (1267,8,317,1,67,1), (1307,8,131,1,101,1), (1308,8,263,1,101,1), (1309,8,263,1,101,1),
  (1310,8,439,1,263,1), (1311,7,659,1,439,1), (1331,8,223,1,191,1), (1332,8,223,1,191,1),
  (1333,8,223,1,191,1), (1334,8,223,1,191,1), (1335,8,223,1,191,1), (1336,8,223,1,191,1),
  (1337,8,223,1,103,1), (1338,8,269,1,149,1), (1339,8,673,1,269,1), (1340,8,673,1,449,1),
  (1341,8,673,1,449,1), (1342,8,673,1,449,1), (1343,8,673,1,449,1), (1344,8,673,1,449,1),
  (1345,8,673,1,449,1), (1346,8,449,1,337,1), (1347,8,677,1,193,1), (1348,8,677,1,271,1),
  (1349,8,677,1,271,1), (1350,8,677,1,271,1), (1351,8,677,1,271,1), (1352,8,677,1,271,1),
  (1353,7,677,1,271,1), (1373,7,229,1,197,1)
]

private def c7_8_w3_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (1268,8,127,1,67,1,53,1), (1269,7,127,1,67,1,53,1)
]

private lemma c7_8_ok_1 :
    checkChunk 7 8 c7_8_lad_1 c7_8_w2_1 c7_8_w3_1 = true := by
  decide

private lemma c7_8_1 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 8)
    (hlo : 1237 ≤ m) (hhi : m < 1381) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_8_ok_1 hkLo hkHi hlo hhi hnm

private def c7_8_lad_2 : List (ℕ × ℕ) :=
[
  (1381,1), (1399,1), (1409,1), (1423,1), (1429,1), (1433,1), (1439,1), (1447,1), (1453,1), (1459,1),
  (1471,1), (1481,1), (1487,1), (1493,1), (1499,1), (1511,1), (1523,1), (1531,1), (1543,1), (1549,1),
  (1553,1), (1559,1), (1567,1), (1571,1), (1579,1), (1583,1), (1597,1), (1601,1), (1607,1), (1613,1),
  (1619,1), (1621,1), (1627,1)
]

private def c7_8_w2_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (1381,8,691,1,461,1), (1382,8,463,1,347,1), (1383,8,463,1,347,1), (1384,8,463,1,347,1),
  (1385,8,463,1,347,1), (1386,8,463,1,347,1), (1387,8,463,1,347,1), (1388,8,463,1,199,1),
  (1389,8,349,1,199,1), (1390,8,349,1,199,1), (1391,7,349,1,199,1), (1399,8,701,1,467,1),
  (1400,8,701,1,467,1), (1401,7,701,1,281,1), (1409,8,353,1,283,1), (1410,8,353,1,283,1),
  (1411,8,709,1,283,1), (1412,8,709,1,283,1), (1413,8,709,1,283,1), (1414,8,709,1,283,1),
  (1415,7,709,1,109,1), (1439,7,19,2,17,2), (1459,8,733,1,487,1), (1460,8,733,1,487,1),
  (1461,8,733,1,293,1), (1462,8,733,1,293,1), (1463,7,733,1,293,1), (1471,8,739,1,491,1),
  (1472,8,739,1,491,1), (1473,7,739,1,211,1), (1499,8,751,1,167,1), (1500,8,751,1,167,1),
  (1501,8,751,1,167,1), (1502,8,503,1,137,1), (1503,7,503,1,151,1), (1511,8,757,1,101,1),
  (1512,8,757,1,101,1), (1513,8,757,1,101,1), (1514,8,379,1,13,2), (1515,7,761,1,13,2),
  (1523,7,509,1,191,1), (1531,8,769,1,2,9), (1532,8,769,1,2,9), (1533,8,769,1,2,9),
  (1534,8,769,1,2,9), (1535,7,769,1,2,9), (1559,7,521,1,313,1), (1571,7,787,1,11,2),
  (1583,8,23,2,397,1), (1584,8,23,2,397,1), (1585,8,23,2,397,1), (1586,8,23,2,397,1),
  (1587,8,797,1,227,1), (1588,8,797,1,227,1), (1589,7,797,1,59,1)
]

private lemma c7_8_ok_2 :
    checkChunk 7 8 c7_8_lad_2 c7_8_w2_2 [] = true := by
  decide

private lemma c7_8_2 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 8)
    (hlo : 1381 ≤ m) (hhi : m < 1627) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_8_ok_2 hkLo hkHi hlo hhi hnm

private def c7_8_lad_3 : List (ℕ × ℕ) :=
[
  (1627,1), (1637,1), (1657,1), (1663,1), (1669,1), (41,2), (1693,1), (1699,1), (1709,1), (1721,1),
  (1723,1), (1733,1), (1741,1), (1747,1), (1753,1), (1759,1), (1777,1), (1783,1), (1789,1), (1801,1)
]

private def c7_8_w2_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (1627,8,233,1,181,1), (1628,8,233,1,181,1), (1629,7,409,1,233,1), (1637,8,821,1,547,1),
  (1638,8,821,1,547,1), (1639,8,823,1,547,1), (1640,8,823,1,547,1), (1641,8,823,1,61,1),
  (1642,8,823,1,97,1), (1643,8,823,1,97,1), (1644,8,823,1,127,1), (1645,8,823,1,127,1),
  (1647,8,827,1,127,1), (1648,8,827,1,331,1), (1649,7,827,1,331,1), (1669,8,557,1,419,1),
  (1670,8,557,1,419,1), (1671,8,839,1,239,1), (1672,8,839,1,239,1), (1673,7,839,1,73,1),
  (1681,8,29,2,337,1), (1682,8,563,1,421,1), (1683,8,563,1,421,1), (1684,8,563,1,337,1),
  (1685,7,563,1,241,1), (1699,8,853,1,3,5), (1700,8,853,1,569,1), (1701,7,853,1,569,1),
  (1709,8,857,1,571,1), (1710,8,857,1,571,1), (1711,8,859,1,571,1), (1712,8,859,1,571,1),
  (1713,7,859,1,7,3), (1723,8,863,1,157,1), (1724,8,863,1,577,1), (1725,7,863,1,577,1),
  (1733,7,347,1,17,2), (1759,8,883,1,587,1), (1760,8,883,1,587,1), (1761,8,883,1,353,1),
  (1762,8,883,1,353,1), (1763,8,883,1,353,1), (1764,8,883,1,353,1), (1765,8,883,1,61,1),
  (1766,8,443,1,197,1), (1767,8,887,1,197,1), (1768,8,887,1,197,1), (1769,7,887,1,197,1),
  (1789,8,449,1,359,1), (1790,8,599,1,449,1), (1791,8,599,1,449,1), (1792,8,599,1,449,1),
  (1793,7,599,1,449,1)
]

private def c7_8_w3_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (1646,8,127,1,103,1,97,1)
]

private lemma c7_8_ok_3 :
    checkChunk 7 8 c7_8_lad_3 c7_8_w2_3 c7_8_w3_3 = true := by
  decide

private lemma c7_8_3 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 8)
    (hlo : 1627 ≤ m) (hhi : m < 1801) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_8_ok_3 hkLo hkHi hlo hhi hnm

private def c7_8_lad_4 : List (ℕ × ℕ) :=
[
  (1801,1), (1811,1), (1823,1), (1831,1), (1847,1), (43,2), (1861,1), (1867,1), (1873,1), (1879,1),
  (1889,1), (1901,1), (1907,1), (1913,1), (1931,1), (1933,1), (1949,1), (1951,1)
]

private def c7_8_w2_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (1801,8,601,1,19,2), (1802,8,601,1,19,2), (1803,7,19,2,139,1), (1811,8,907,1,11,2),
  (1812,8,907,1,11,2), (1813,8,907,1,11,2), (1814,8,607,1,227,1), (1815,7,911,1,607,1),
  (1823,7,457,1,73,1), (1831,8,919,1,367,1), (1832,8,919,1,613,1), (1833,8,919,1,613,1),
  (1834,8,919,1,613,1), (1835,8,919,1,613,1), (1836,8,919,1,613,1), (1837,8,919,1,613,1),
  (1838,8,613,1,461,1), (1839,7,461,1,263,1), (1849,8,617,1,463,1), (1850,8,619,1,463,1),
  (1851,8,929,1,619,1), (1852,8,929,1,619,1), (1853,7,929,1,619,1), (1879,8,941,1,269,1),
  (1880,8,941,1,269,1), (1881,7,941,1,269,1), (1889,8,947,1,631,1), (1890,8,947,1,631,1),
  (1891,8,947,1,631,1), (1892,8,947,1,631,1), (1893,7,947,1,379,1), (1913,8,479,1,383,1),
  (1914,8,479,1,383,1), (1915,8,31,2,2,7), (1916,8,31,2,641,1), (1917,8,31,2,641,1),
  (1918,8,31,2,641,1), (1919,8,31,2,641,1), (1920,8,31,2,641,1), (1921,8,31,2,641,1),
  (1922,8,643,1,241,1), (1923,7,643,1,241,1), (1933,8,967,1,277,1), (1934,8,647,1,277,1),
  (1935,8,971,1,647,1), (1936,8,971,1,647,1), (1937,8,971,1,647,1), (1938,8,971,1,647,1),
  (1939,8,971,1,647,1), (1940,8,971,1,647,1), (1941,7,971,1,389,1)
]

private lemma c7_8_ok_4 :
    checkChunk 7 8 c7_8_lad_4 c7_8_w2_4 [] = true := by
  decide

private lemma c7_8_4 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 8)
    (hlo : 1801 ≤ m) (hhi : m < 1951) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_8_ok_4 hkLo hkHi hlo hhi hnm

private def c7_8_lad_5 : List (ℕ × ℕ) :=
[
  (1951,1), (1973,1), (1979,1), (1987,1), (1993,1), (1999,1), (2003,1), (2011,1), (2017,1), (2027,1),
  (2029,1), (2039,1), (2,11), (2053,1), (2063,1), (2069,1), (2081,1), (2087,1), (2089,1), (2099,1),
  (2111,1), (2113,1), (2129,1), (2131,1), (2137,1), (2143,1), (2153,1), (2161,1)
]

private def c7_8_w2_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (1951,8,977,1,103,1), (1952,8,977,1,653,1), (1953,8,977,1,653,1), (1954,8,653,1,103,1),
  (1955,8,653,1,103,1), (1956,8,653,1,151,1), (1957,8,653,1,491,1), (1958,8,653,1,491,1),
  (1959,8,983,1,151,1), (1960,8,983,1,281,1), (1961,8,983,1,281,1), (1962,8,983,1,281,1),
  (1963,8,983,1,281,1), (1964,8,983,1,281,1), (1965,7,983,1,281,1), (1979,7,991,1,661,1),
  (2003,7,401,1,251,1), (2017,8,1009,1,673,1), (2018,8,673,1,17,2), (2019,7,1013,1,17,2),
  (2029,8,677,1,509,1), (2030,8,677,1,509,1), (2031,7,1019,1,107,1), (2039,8,1021,1,409,1),
  (2040,7,1021,1,409,1), (2053,8,7,3,11,2), (2054,8,7,3,11,2), (2055,7,1031,1,229,1),
  (2069,8,691,1,109,1), (2070,8,691,1,109,1), (2071,8,1039,1,691,1), (2072,8,1039,1,691,1),
  (2073,7,1039,1,83,1), (2089,8,523,1,419,1), (2090,8,523,1,419,1), (2091,7,1049,1,419,1),
  (2099,8,1051,1,701,1), (2100,8,1051,1,701,1), (2101,8,1051,1,701,1), (2102,8,701,1,421,1),
  (2103,7,421,1,263,1), (2113,8,23,2,163,1), (2114,8,23,2,163,1), (2115,8,1061,1,163,1),
  (2116,8,1061,1,193,1), (2117,8,1061,1,193,1), (2118,8,1061,1,193,1), (2119,8,1063,1,193,1),
  (2120,8,1063,1,709,1), (2121,7,1063,1,709,1), (2143,8,307,1,179,1), (2144,8,307,1,239,1),
  (2145,7,307,1,269,1), (2153,7,719,1,431,1)
]

private lemma c7_8_ok_5 :
    checkChunk 7 8 c7_8_lad_5 c7_8_w2_5 [] = true := by
  decide

private lemma c7_8_5 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 8)
    (hlo : 1951 ≤ m) (hhi : m < 2161) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_8_ok_5 hkLo hkHi hlo hhi hnm

private def c7_8_lad_6 : List (ℕ × ℕ) :=
[
  (2161,1), (2179,1), (3,7), (13,3), (2203,1), (47,2), (2213,1), (2221,1), (2237,1), (2243,1),
  (2251,1), (2267,1), (2273,1), (2281,1), (2287,1), (2293,1), (2297,1), (2309,1), (2311,1)
]

private def c7_8_w2_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (2161,8,541,1,433,1), (2162,8,541,1,433,1), (2163,8,541,1,433,1), (2164,8,433,1,19,2),
  (2165,8,19,2,197,1), (2166,8,271,1,241,1), (2167,8,1087,1,241,1), (2168,8,1087,1,241,1),
  (2169,8,1087,1,167,1), (2170,8,1087,1,311,1), (2171,7,1087,1,311,1), (2179,7,1093,1,727,1),
  (2187,8,1097,1,313,1), (2188,8,1097,1,439,1), (2189,7,1097,1,439,1), (2213,7,1109,1,739,1),
  (2221,8,557,1,131,1), (2222,8,743,1,557,1), (2223,8,743,1,557,1), (2224,8,743,1,557,1),
  (2225,8,743,1,557,1), (2226,8,743,1,557,1), (2227,8,1117,1,743,1), (2228,8,1117,1,743,1),
  (2229,7,1117,1,149,1), (2243,7,1123,1,449,1), (2251,8,1129,1,751,1), (2252,8,1129,1,751,1),
  (2253,8,1129,1,251,1), (2254,8,1129,1,251,1), (2255,8,1129,1,251,1), (2256,8,1129,1,251,1),
  (2257,8,1129,1,251,1), (2258,8,283,1,251,1), (2259,7,283,1,151,1), (2273,7,569,1,53,1),
  (2297,8,1151,1,2,8), (2298,8,1151,1,461,1), (2299,8,1153,1,461,1), (2300,8,1153,1,769,1),
  (2301,7,1153,1,769,1)
]

private lemma c7_8_ok_6 :
    checkChunk 7 8 c7_8_lad_6 c7_8_w2_6 [] = true := by
  decide

private lemma c7_8_6 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 8)
    (hlo : 2161 ≤ m) (hhi : m < 2311) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_8_ok_6 hkLo hkHi hlo hhi hnm

private def c7_8_lad_7 : List (ℕ × ℕ) :=
[
  (2311,1), (2333,1), (2339,1), (2341,1), (2347,1), (2351,1), (2357,1), (2371,1), (2377,1), (2383,1),
  (2389,1), (2393,1), (2399,1), (7,4), (2411,1), (2417,1), (2423,1), (2437,1), (2441,1), (2447,1),
  (2459,1), (2467,1), (2473,1), (2477,1)
]

private def c7_8_w2_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (2311,8,463,1,331,1), (2312,8,773,1,463,1), (2313,8,773,1,463,1), (2314,8,773,1,463,1),
  (2315,8,773,1,331,1), (2316,8,773,1,331,1), (2317,8,773,1,211,1), (2318,8,773,1,211,1),
  (2319,8,1163,1,211,1), (2320,8,1163,1,211,1), (2321,8,1163,1,179,1), (2322,8,1163,1,179,1),
  (2323,8,1163,1,179,1), (2324,8,1163,1,179,1), (2325,7,1163,1,179,1), (2357,8,1181,1,787,1),
  (2358,8,1181,1,787,1), (2359,8,1181,1,787,1), (2360,8,1181,1,787,1), (2361,8,1181,1,263,1),
  (2362,8,263,1,13,2), (2363,7,263,1,13,2), (2401,8,1201,1,89,1), (2402,8,601,1,89,1),
  (2403,7,601,1,83,1), (2423,8,1213,1,809,1), (2424,8,1213,1,809,1), (2425,8,1213,1,809,1),
  (2426,8,811,1,607,1), (2427,8,1217,1,811,1), (2428,8,1217,1,811,1), (2429,7,1217,1,811,1),
  (2447,8,613,1,223,1), (2448,8,613,1,491,1), (2449,8,613,1,491,1), (2450,8,613,1,491,1),
  (2451,7,1229,1,491,1), (2459,7,1231,1,821,1)
]

private lemma c7_8_ok_7 :
    checkChunk 7 8 c7_8_lad_7 c7_8_w2_7 [] = true := by
  decide

private lemma c7_8_7 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 8)
    (hlo : 2311 ≤ m) (hhi : m < 2477) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_8_ok_7 hkLo hkHi hlo hhi hnm

private def c7_8_lad_8 : List (ℕ × ℕ) :=
[
  (2477,1), (2503,1), (2521,1), (2531,1), (2539,1), (2543,1), (2549,1), (2551,1), (2557,1), (2579,1),
  (2591,1), (2593,1)
]

private def c7_8_w2_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (2477,8,827,1,191,1), (2478,8,827,1,191,1), (2479,8,827,1,191,1), (2480,8,829,1,191,1),
  (2481,8,829,1,311,1), (2482,8,829,1,311,1), (2483,8,829,1,311,1), (2484,8,829,1,311,1),
  (2485,8,829,1,311,1), (2486,8,829,1,311,1), (2487,8,311,1,277,1), (2488,8,499,1,277,1),
  (2489,8,499,1,277,1), (2490,8,499,1,277,1), (2491,8,1249,1,499,1), (2492,8,1249,1,499,1),
  (2493,8,1249,1,499,1), (2494,8,1249,1,499,1), (2495,7,1249,1,227,1), (2503,8,313,1,193,1),
  (2504,8,251,1,193,1), (2505,8,251,1,193,1), (2506,8,359,1,251,1), (2507,8,419,1,359,1),
  (2508,8,503,1,419,1), (2509,8,503,1,419,1), (2510,8,839,1,503,1), (2511,8,1259,1,839,1),
  (2512,8,1259,1,839,1), (2513,7,1259,1,839,1), (2521,8,29,2,631,1), (2522,8,29,2,631,1),
  (2523,7,631,1,19,2), (2531,7,317,1,13,2), (2557,8,1279,1,853,1), (2558,8,853,1,641,1),
  (2559,8,1283,1,2,9), (2560,8,1283,1,233,1), (2561,8,1283,1,233,1), (2562,8,1283,1,367,1),
  (2563,8,1283,1,367,1), (2564,8,1283,1,857,1), (2565,8,1283,1,857,1), (2566,8,857,1,643,1),
  (2567,8,857,1,643,1), (2568,8,857,1,643,1), (2569,8,857,1,643,1), (2570,8,859,1,643,1),
  (2571,7,1289,1,859,1), (2579,8,1291,1,89,1), (2580,8,1291,1,199,1), (2581,8,1291,1,199,1),
  (2582,8,863,1,647,1), (2583,7,863,1,647,1)
]

private lemma c7_8_ok_8 :
    checkChunk 7 8 c7_8_lad_8 c7_8_w2_8 [] = true := by
  decide

private lemma c7_8_8 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 8)
    (hlo : 2477 ≤ m) (hhi : m < 2593) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_8_ok_8 hkLo hkHi hlo hhi hnm

private def c7_8_lad_9 : List (ℕ × ℕ) :=
[
  (2593,1), (2609,1), (2617,1), (2621,1), (2633,1), (2647,1), (2657,1), (2663,1), (2671,1), (2677,1),
  (2683,1), (2689,1), (2693,1), (2699,1), (2707,1), (2713,1), (2719,1), (2729,1), (2731,1), (2741,1),
  (2749,1), (2753,1), (2767,1), (2777,1), (2789,1), (2791,1), (2797,1), (2803,1), (53,2), (2819,1)
]

private def c7_8_w2_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (2593,8,1297,1,173,1), (2594,8,433,1,113,1), (2595,8,1301,1,17,2), (2596,8,1301,1,17,2),
  (2597,8,1301,1,17,2), (2598,8,1301,1,521,1), (2599,8,1303,1,521,1), (2600,8,1303,1,521,1),
  (2601,7,1303,1,521,1), (2609,7,1307,1,523,1), (2622,8,239,1,5,3), (2623,8,263,1,239,1),
  (2624,8,877,1,263,1), (2625,7,877,1,263,1), (2633,8,1319,1,293,1), (2634,8,1319,1,293,1),
  (2635,8,1321,1,293,1), (2636,8,1321,1,881,1), (2637,8,1321,1,881,1), (2638,8,1321,1,881,1),
  (2639,7,1321,1,881,1), (2647,8,1327,1,883,1), (2648,8,1327,1,883,1), (2649,7,1327,1,379,1),
  (2663,7,157,1,127,1), (2699,7,541,1,193,1), (2719,8,1361,1,907,1), (2720,8,1361,1,907,1),
  (2721,7,1361,1,389,1), (2731,8,37,2,911,1), (2732,8,37,2,911,1), (2733,7,37,2,547,1),
  (2741,7,1373,1,211,1), (2753,8,919,1,197,1), (2754,8,919,1,251,1), (2755,8,1381,1,919,1),
  (2756,8,1381,1,919,1), (2757,8,1381,1,307,1), (2758,8,1381,1,307,1), (2759,7,1381,1,307,1),
  (2767,8,277,1,163,1), (2768,8,277,1,163,1), (2769,7,347,1,163,1), (2777,8,463,1,397,1),
  (2778,8,557,1,397,1), (2779,8,557,1,199,1), (2780,8,929,1,557,1), (2781,7,929,1,557,1),
  (2809,8,937,1,563,1), (2810,8,937,1,563,1), (2811,7,1409,1,563,1)
]

private def c7_8_w3_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (2621,8,5,3,101,1,73,1)
]

private lemma c7_8_ok_9 :
    checkChunk 7 8 c7_8_lad_9 c7_8_w2_9 c7_8_w3_9 = true := by
  decide

private lemma c7_8_9 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 8)
    (hlo : 2593 ≤ m) (hhi : m < 2819) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_8_ok_9 hkLo hkHi hlo hhi hnm

private def c7_8_lad_10 : List (ℕ × ℕ) :=
[
  (2819,1), (2833,1), (2837,1), (2843,1), (2851,1), (2857,1), (2861,1), (2879,1), (2887,1), (2897,1),
  (2903,1), (2909,1), (2917,1), (2927,1), (2939,1), (2953,1), (2957,1), (2963,1), (2969,1), (2971,1)
]

private def c7_8_w2_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (2819,8,941,1,353,1), (2820,8,941,1,353,1), (2821,8,941,1,353,1), (2822,8,941,1,353,1),
  (2823,8,353,1,257,1), (2824,8,283,1,257,1), (2825,7,283,1,257,1), (2843,7,1423,1,569,1),
  (2861,8,1433,1,409,1), (2862,8,1433,1,409,1), (2863,8,1433,1,191,1), (2864,8,1433,1,191,1),
  (2865,8,1433,1,151,1), (2866,8,359,1,13,2), (2867,8,479,1,13,2), (2868,8,479,1,13,2),
  (2869,8,719,1,13,2), (2870,8,719,1,13,2), (2871,7,1439,1,13,2), (2879,7,31,2,577,1),
  (2887,8,1447,1,263,1), (2888,8,1447,1,263,1), (2889,7,1447,1,263,1), (2909,7,971,1,3,6),
  (2917,8,1459,1,139,1), (2918,8,487,1,127,1), (2919,7,487,1,127,1), (2927,8,977,1,733,1),
  (2928,8,977,1,733,1), (2929,8,977,1,733,1), (2930,8,977,1,733,1), (2931,7,733,1,587,1),
  (2939,8,1471,1,173,1), (2940,8,1471,1,421,1), (2941,8,1471,1,421,1), (2942,8,983,1,421,1),
  (2943,8,983,1,421,1), (2944,8,983,1,421,1), (2945,7,983,1,421,1)
]

private lemma c7_8_ok_10 :
    checkChunk 7 8 c7_8_lad_10 c7_8_w2_10 [] = true := by
  decide

private lemma c7_8_10 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 8)
    (hlo : 2819 ≤ m) (hhi : m < 2971) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_8_ok_10 hkLo hkHi hlo hhi hnm

private def c7_8_lad_11 : List (ℕ × ℕ) :=
[
  (2971,1), (2999,1), (3001,1)
]

private def c7_8_w2_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (2971,8,1489,1,991,1), (2972,8,1489,1,991,1), (2973,8,1489,1,331,1), (2974,8,1489,1,331,1),
  (2975,8,1489,1,331,1), (2976,8,1489,1,331,1), (2977,8,1489,1,331,1), (2978,8,373,1,331,1),
  (2979,8,1493,1,271,1), (2980,8,1493,1,271,1), (2981,8,1493,1,199,1), (2982,8,1493,1,199,1),
  (2983,8,1493,1,199,1), (2984,8,1493,1,997,1), (2985,8,1493,1,997,1), (2986,8,997,1,103,1),
  (2987,8,997,1,73,1), (2988,8,997,1,599,1), (2989,8,997,1,599,1), (2990,8,997,1,599,1),
  (2991,7,1499,1,599,1)
]

private lemma c7_8_ok_11 :
    checkChunk 7 8 c7_8_lad_11 c7_8_w2_11 [] = true := by
  decide

private lemma c7_8_11 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 8)
    (hlo : 2971 ≤ m) (hhi : m < 3001) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c7_8_ok_11 hkLo hkHi hlo hhi hnm

private theorem elim_c7_8_lt_3000 (k m n : ℕ)
    (hkLo : 7 ≤ k) (hkHi : k ≤ 8)
    (hmLo : 1000 ≤ m) (hmHi : m < 3000) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hm_0_12 : m < 2161
  ·
    by_cases hm_0_6 : m < 1627
    ·
      by_cases hm_0_3 : m < 1237
      ·
        exact c7_8_0 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_1_3 : m < 1381
        ·
          exact c7_8_1 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          exact c7_8_2 k m n hkLo hkHi (by omega) (by omega) hnm
    ·
      by_cases hm_3_6 : m < 1801
      ·
        exact c7_8_3 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_4_6 : m < 1951
        ·
          exact c7_8_4 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          exact c7_8_5 k m n hkLo hkHi (by omega) (by omega) hnm
  ·
    by_cases hm_6_12 : m < 2593
    ·
      by_cases hm_6_9 : m < 2311
      ·
        exact c7_8_6 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_7_9 : m < 2477
        ·
          exact c7_8_7 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          exact c7_8_8 k m n hkLo hkHi (by omega) (by omega) hnm
    ·
      by_cases hm_9_12 : m < 2819
      ·
        exact c7_8_9 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_10_12 : m < 2971
        ·
          exact c7_8_10 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          exact c7_8_11 k m n hkLo hkHi (by omega) (by omega) hnm

-- =============================================================================
-- SECTION 6: CERTIFIED CHUNKS FOR 9 <= k <= 11 (1000 <= m < 5000)
-- =============================================================================

private def c9_11_lad_0 : List (ℕ × ℕ) :=
[
  (997,1), (1009,1), (1013,1), (1021,1), (2,10), (1033,1), (1039,1), (1049,1), (1051,1), (1061,1),
  (1069,1), (1087,1), (1093,1), (1097,1), (1103,1), (1109,1), (1117,1), (1123,1), (1129,1), (1151,1),
  (1153,1), (1163,1), (1171,1), (1181,1), (1187,1), (1193,1), (1201,1), (1213,1), (1217,1), (1223,1),
  (1231,1), (1237,1), (1249,1), (1259,1), (1277,1), (1283,1), (1291,1), (1297,1), (1303,1), (1307,1),
  (1319,1), (1327,1), (11,3)
]

private def c9_11_w2_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (997,11,503,1,67,1), (998,10,503,1,67,1), (999,9,503,1,67,1), (1039,9,523,1,349,1),
  (1051,9,23,2,353,1), (1069,11,359,1,269,1), (1070,11,359,1,269,1), (1071,11,359,1,269,1),
  (1072,11,359,1,269,1), (1073,11,541,1,359,1), (1074,11,541,1,19,2), (1075,11,541,1,19,2),
  (1076,10,541,1,19,2), (1077,9,541,1,19,2), (1129,11,569,1,379,1), (1130,11,569,1,379,1),
  (1131,11,569,1,379,1), (1132,11,569,1,379,1), (1133,11,571,1,379,1), (1134,11,571,1,379,1),
  (1135,11,571,1,379,1), (1136,11,571,1,379,1), (1137,11,571,1,229,1), (1138,11,571,1,229,1),
  (1139,11,571,1,229,1), (1140,10,571,1,383,1), (1141,9,571,1,383,1), (1153,9,577,1,89,1),
  (1171,9,587,1,131,1), (1201,11,601,1,401,1), (1202,10,401,1,241,1), (1203,9,241,1,173,1),
  (1237,11,619,1,113,1), (1238,10,311,1,113,1), (1239,9,311,1,113,1), (1249,9,5,4,419,1),
  (1259,11,631,1,421,1), (1260,11,631,1,421,1), (1261,11,631,1,421,1), (1262,11,421,1,317,1),
  (1263,11,317,1,181,1), (1264,11,317,1,181,1), (1265,11,317,1,181,1), (1266,10,317,1,181,1),
  (1267,9,317,1,67,1), (1307,11,263,1,109,1), (1308,10,439,1,263,1), (1309,9,659,1,439,1)
]

private lemma c9_11_ok_0 :
    checkChunk 9 11 c9_11_lad_0 c9_11_w2_0 [] = true := by
  decide

private lemma c9_11_0 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 997 ≤ m) (hhi : m < 1331) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_0 hkLo hkHi hlo hhi hnm

private def c9_11_lad_1 : List (ℕ × ℕ) :=
[
  (11,3), (1361,1), (37,2), (1373,1), (1381,1), (1399,1), (1409,1), (1423,1), (1429,1), (1433,1),
  (1439,1), (1447,1), (1453,1), (1459,1), (1471,1), (1481,1), (1489,1), (1493,1), (1499,1), (1511,1),
  (1523,1), (1531,1), (1543,1), (1549,1), (1553,1), (1559,1), (1567,1), (1571,1), (1579,1), (1583,1),
  (1597,1), (1601,1), (1609,1), (1613,1), (1621,1), (1627,1), (1637,1)
]

private def c9_11_w2_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (1331,11,223,1,191,1), (1332,11,223,1,191,1), (1333,11,223,1,191,1), (1334,11,223,1,191,1),
  (1335,11,223,1,191,1), (1336,11,269,1,223,1), (1337,11,673,1,269,1), (1338,11,673,1,449,1),
  (1339,11,673,1,449,1), (1340,11,673,1,449,1), (1341,11,673,1,449,1), (1342,11,673,1,449,1),
  (1343,11,673,1,449,1), (1344,11,673,1,449,1), (1345,11,677,1,449,1), (1346,11,677,1,449,1),
  (1347,11,677,1,271,1), (1348,11,677,1,271,1), (1349,11,677,1,271,1), (1350,10,677,1,271,1),
  (1351,9,677,1,271,1), (1381,11,691,1,463,1), (1382,11,463,1,347,1), (1383,11,463,1,347,1),
  (1384,11,463,1,347,1), (1385,11,463,1,347,1), (1386,11,463,1,347,1), (1387,11,463,1,349,1),
  (1388,10,463,1,349,1), (1389,9,349,1,199,1), (1399,9,701,1,467,1), (1409,11,709,1,283,1),
  (1410,11,709,1,283,1), (1411,11,709,1,283,1), (1412,10,709,1,283,1), (1413,9,709,1,283,1),
  (1459,11,733,1,487,1), (1460,10,733,1,487,1), (1461,9,733,1,293,1), (1471,9,739,1,491,1),
  (1499,11,751,1,167,1), (1500,10,751,1,503,1), (1501,9,751,1,503,1), (1511,11,757,1,101,1),
  (1512,10,757,1,13,2), (1513,9,761,1,13,2), (1531,11,769,1,2,9), (1532,10,769,1,2,9),
  (1533,9,769,1,2,9), (1583,11,23,2,397,1), (1584,11,23,2,397,1), (1585,11,797,1,23,2),
  (1586,10,797,1,23,2), (1587,9,797,1,227,1), (1627,9,409,1,233,1)
]

private lemma c9_11_ok_1 :
    checkChunk 9 11 c9_11_lad_1 c9_11_w2_1 [] = true := by
  decide

private lemma c9_11_1 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 1331 ≤ m) (hhi : m < 1637) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_1 hkLo hkHi hlo hhi hnm

private def c9_11_lad_2 : List (ℕ × ℕ) :=
[
  (1637,1), (1657,1), (1663,1), (1669,1), (41,2), (1693,1), (1699,1), (1709,1), (1721,1), (1723,1),
  (1733,1), (1741,1), (1747,1), (1753,1), (1759,1), (1777,1), (1783,1), (1789,1), (1801,1), (1811,1),
  (1823,1), (1831,1), (1847,1), (43,2), (1861,1), (1867,1), (1873,1), (1879,1), (1889,1), (1901,1),
  (1907,1), (1913,1)
]

private def c9_11_w2_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (1637,11,823,1,547,1), (1638,11,823,1,547,1), (1639,11,823,1,547,1), (1640,11,823,1,547,1),
  (1641,11,823,1,97,1), (1642,11,823,1,127,1), (1643,11,823,1,127,1), (1644,11,823,1,127,1),
  (1645,11,827,1,127,1), (1646,10,827,1,331,1), (1647,9,827,1,331,1), (1669,11,839,1,557,1),
  (1670,10,839,1,557,1), (1671,9,839,1,239,1), (1681,11,29,2,563,1), (1682,10,563,1,421,1),
  (1683,9,563,1,421,1), (1699,9,853,1,569,1), (1709,11,859,1,571,1), (1710,10,859,1,571,1),
  (1711,9,859,1,571,1), (1723,9,863,1,577,1), (1759,11,883,1,587,1), (1760,11,883,1,587,1),
  (1761,11,883,1,353,1), (1762,11,883,1,353,1), (1763,11,883,1,353,1), (1764,11,883,1,353,1),
  (1765,11,887,1,197,1), (1766,10,887,1,197,1), (1767,9,887,1,197,1), (1789,11,599,1,449,1),
  (1790,10,599,1,449,1), (1791,9,599,1,449,1), (1801,9,601,1,19,2), (1811,11,907,1,11,2),
  (1812,10,907,1,607,1), (1813,9,911,1,607,1), (1831,11,919,1,613,1), (1832,11,919,1,613,1),
  (1833,11,919,1,613,1), (1834,11,919,1,613,1), (1835,11,919,1,613,1), (1836,10,919,1,613,1),
  (1837,9,919,1,613,1), (1849,11,929,1,619,1), (1850,10,929,1,619,1), (1851,9,929,1,619,1),
  (1879,9,941,1,269,1), (1889,11,947,1,631,1), (1890,10,947,1,631,1), (1891,9,947,1,631,1)
]

private lemma c9_11_ok_2 :
    checkChunk 9 11 c9_11_lad_2 c9_11_w2_2 [] = true := by
  decide

private lemma c9_11_2 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 1637 ≤ m) (hhi : m < 1913) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_2 hkLo hkHi hlo hhi hnm

private def c9_11_lad_3 : List (ℕ × ℕ) :=
[
  (1913,1), (1931,1), (1933,1), (1949,1), (1951,1), (1973,1), (1979,1), (1987,1), (1993,1), (1999,1),
  (2003,1), (2011,1), (2017,1), (2027,1), (2029,1), (2039,1), (2,11), (2053,1), (2063,1), (2069,1),
  (2081,1), (2089,1), (2099,1), (2111,1), (2113,1), (2129,1), (2137,1), (2143,1), (2153,1), (2161,1)
]

private def c9_11_w2_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (1913,11,31,2,383,1), (1914,11,31,2,641,1), (1915,11,31,2,641,1), (1916,11,31,2,641,1),
  (1917,11,31,2,641,1), (1918,11,31,2,641,1), (1919,11,31,2,641,1), (1920,10,31,2,643,1),
  (1921,9,31,2,643,1), (1933,11,971,1,647,1), (1934,11,971,1,647,1), (1935,11,971,1,647,1),
  (1936,11,971,1,647,1), (1937,11,971,1,647,1), (1938,10,971,1,647,1), (1939,9,971,1,647,1),
  (1951,11,977,1,653,1), (1952,11,977,1,653,1), (1953,11,977,1,653,1), (1954,11,653,1,151,1),
  (1955,11,653,1,491,1), (1956,11,653,1,491,1), (1957,11,983,1,653,1), (1958,11,983,1,653,1),
  (1959,11,983,1,281,1), (1960,11,983,1,281,1), (1961,11,983,1,281,1), (1962,10,983,1,281,1),
  (1963,9,983,1,281,1), (2017,9,1013,1,673,1), (2029,9,1019,1,677,1), (2053,9,1031,1,229,1),
  (2069,11,1039,1,691,1), (2070,10,1039,1,691,1), (2071,9,1039,1,691,1), (2089,9,1049,1,419,1),
  (2099,11,1051,1,701,1), (2100,10,1051,1,701,1), (2101,9,1051,1,701,1), (2113,11,1061,1,163,1),
  (2114,11,1061,1,193,1), (2115,11,1061,1,193,1), (2116,11,1061,1,193,1), (2117,11,1063,1,193,1),
  (2118,10,1063,1,709,1), (2119,9,1063,1,709,1), (2143,9,307,1,269,1)
]

private lemma c9_11_ok_3 :
    checkChunk 9 11 c9_11_lad_3 c9_11_w2_3 [] = true := by
  decide

private lemma c9_11_3 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 1913 ≤ m) (hhi : m < 2161) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_3 hkLo hkHi hlo hhi hnm

private def c9_11_lad_4 : List (ℕ × ℕ) :=
[
  (2161,1), (2179,1), (3,7), (13,3), (2203,1), (47,2), (2213,1), (2221,1), (2237,1), (2243,1),
  (2251,1), (2267,1), (2273,1), (2281,1), (2287,1), (2293,1), (2297,1), (2309,1), (2311,1), (2333,1),
  (2341,1), (2347,1), (2351,1), (2357,1), (2371,1), (2377,1), (2383,1), (2389,1), (2393,1), (7,4),
  (2411,1), (2417,1), (2423,1), (2437,1), (2441,1), (2447,1), (2459,1), (2467,1), (2473,1), (2477,1)
]

private def c9_11_w2_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (2161,11,541,1,433,1), (2162,11,541,1,433,1), (2163,11,541,1,433,1), (2164,11,433,1,19,2),
  (2165,11,1087,1,241,1), (2166,11,1087,1,241,1), (2167,11,1087,1,241,1), (2168,10,1087,1,311,1),
  (2169,9,1087,1,311,1), (2187,9,1097,1,439,1), (2221,11,743,1,557,1), (2222,11,743,1,557,1),
  (2223,11,743,1,557,1), (2224,11,743,1,557,1), (2225,11,1117,1,743,1), (2226,10,1117,1,743,1),
  (2227,9,1117,1,743,1), (2251,11,1129,1,751,1), (2252,11,1129,1,751,1), (2253,11,1129,1,251,1),
  (2254,11,1129,1,251,1), (2255,11,1129,1,251,1), (2256,10,1129,1,251,1), (2257,9,1129,1,251,1),
  (2297,11,1153,1,461,1), (2298,10,1153,1,769,1), (2299,9,1153,1,769,1), (2311,11,773,1,463,1),
  (2312,11,773,1,463,1), (2313,11,773,1,463,1), (2314,11,773,1,463,1), (2315,11,773,1,331,1),
  (2316,11,773,1,331,1), (2317,11,1163,1,773,1), (2318,11,1163,1,773,1), (2319,11,1163,1,211,1),
  (2320,11,1163,1,211,1), (2321,11,1163,1,179,1), (2322,10,1163,1,179,1), (2323,9,1163,1,179,1),
  (2357,11,1181,1,787,1), (2358,11,1181,1,787,1), (2359,11,1181,1,787,1), (2360,10,1181,1,787,1),
  (2361,9,1181,1,263,1), (2401,9,1201,1,89,1), (2423,11,1213,1,809,1), (2424,11,1213,1,811,1),
  (2425,11,1217,1,811,1), (2426,10,1217,1,811,1), (2427,9,1217,1,811,1), (2447,11,613,1,491,1),
  (2448,10,613,1,491,1), (2449,9,1229,1,491,1)
]

private lemma c9_11_ok_4 :
    checkChunk 9 11 c9_11_lad_4 c9_11_w2_4 [] = true := by
  decide

private lemma c9_11_4 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 2161 ≤ m) (hhi : m < 2477) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_4 hkLo hkHi hlo hhi hnm

private def c9_11_lad_5 : List (ℕ × ℕ) :=
[
  (2477,1), (2503,1), (2521,1), (2531,1), (2539,1), (2543,1), (2551,1), (2557,1), (2579,1), (2591,1),
  (2593,1), (2609,1), (2617,1), (2621,1), (2633,1)
]

private def c9_11_w2_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (2477,11,827,1,191,1), (2478,11,829,1,191,1), (2479,11,829,1,311,1), (2480,11,829,1,311,1),
  (2481,11,829,1,311,1), (2482,11,829,1,311,1), (2483,11,829,1,311,1), (2484,11,829,1,311,1),
  (2485,11,829,1,311,1), (2486,11,829,1,499,1), (2487,11,499,1,311,1), (2488,11,499,1,277,1),
  (2489,11,1249,1,499,1), (2490,11,1249,1,499,1), (2491,11,1249,1,499,1), (2492,10,1249,1,499,1),
  (2493,9,1249,1,499,1), (2503,11,313,1,193,1), (2504,11,359,1,251,1), (2505,11,419,1,359,1),
  (2506,11,503,1,419,1), (2507,11,503,1,419,1), (2508,11,839,1,503,1), (2509,11,1259,1,839,1),
  (2510,10,1259,1,839,1), (2511,9,1259,1,839,1), (2521,9,29,2,631,1), (2557,11,1283,1,853,1),
  (2558,11,1283,1,853,1), (2559,11,1283,1,2,9), (2560,11,1283,1,367,1), (2561,11,1283,1,367,1),
  (2562,11,1283,1,857,1), (2563,11,1283,1,857,1), (2564,11,1283,1,857,1), (2565,11,1283,1,857,1),
  (2566,11,857,1,643,1), (2567,11,857,1,643,1), (2568,10,859,1,643,1), (2569,9,1289,1,859,1),
  (2579,11,1291,1,199,1), (2580,10,1291,1,863,1), (2581,9,1291,1,863,1), (2593,11,1301,1,17,2),
  (2594,11,1301,1,17,2), (2595,11,1301,1,17,2), (2596,11,1301,1,521,1), (2597,11,1303,1,521,1),
  (2598,10,1303,1,521,1), (2599,9,1303,1,521,1), (2621,11,263,1,239,1), (2622,10,877,1,263,1),
  (2623,9,877,1,263,1)
]

private lemma c9_11_ok_5 :
    checkChunk 9 11 c9_11_lad_5 c9_11_w2_5 [] = true := by
  decide

private lemma c9_11_5 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 2477 ≤ m) (hhi : m < 2633) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_5 hkLo hkHi hlo hhi hnm

private def c9_11_lad_6 : List (ℕ × ℕ) :=
[
  (2633,1), (2647,1), (2657,1), (2663,1), (2671,1), (2677,1), (2683,1), (2689,1), (2693,1), (2699,1),
  (2707,1), (2713,1), (2719,1), (2729,1), (2731,1), (2741,1), (2749,1), (2753,1), (2767,1), (2777,1),
  (2789,1), (2797,1), (2803,1), (53,2), (2819,1), (2833,1), (2837,1), (2843,1), (2851,1), (2857,1),
  (2861,1), (2879,1), (2887,1), (2897,1), (2903,1), (2909,1), (2917,1), (2927,1), (2939,1), (2953,1),
  (2957,1), (2963,1), (2971,1)
]

private def c9_11_w2_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (2633,11,1321,1,293,1), (2634,11,1321,1,881,1), (2635,11,1321,1,881,1), (2636,10,1321,1,881,1),
  (2637,9,1321,1,881,1), (2647,9,1327,1,883,1), (2719,9,1361,1,907,1), (2731,9,37,2,911,1),
  (2753,11,1381,1,919,1), (2754,11,1381,1,919,1), (2755,11,1381,1,919,1), (2756,10,1381,1,919,1),
  (2757,9,1381,1,307,1), (2767,9,347,1,163,1), (2777,11,557,1,463,1), (2778,10,929,1,557,1),
  (2779,9,929,1,557,1), (2809,9,1409,1,937,1), (2819,11,941,1,353,1), (2820,11,941,1,353,1),
  (2821,11,941,1,353,1), (2822,10,941,1,353,1), (2823,9,353,1,257,1), (2861,11,1433,1,409,1),
  (2862,11,1433,1,409,1), (2863,11,1433,1,191,1), (2864,11,1433,1,191,1), (2865,11,1433,1,13,2),
  (2866,11,479,1,13,2), (2867,11,719,1,13,2), (2868,10,719,1,13,2), (2869,9,1439,1,13,2),
  (2887,9,1447,1,263,1), (2917,9,1459,1,139,1), (2927,11,977,1,733,1), (2928,10,977,1,733,1),
  (2929,9,977,1,733,1), (2939,11,1471,1,421,1), (2940,11,1471,1,983,1), (2941,11,1471,1,983,1),
  (2942,10,983,1,421,1), (2943,9,983,1,421,1)
]

private lemma c9_11_ok_6 :
    checkChunk 9 11 c9_11_lad_6 c9_11_w2_6 [] = true := by
  decide

private lemma c9_11_6 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 2633 ≤ m) (hhi : m < 2971) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_6 hkLo hkHi hlo hhi hnm

private def c9_11_lad_7 : List (ℕ × ℕ) :=
[
  (2971,1), (2999,1), (3001,1), (3011,1), (3019,1), (3023,1), (3037,1), (3041,1), (3049,1), (3061,1),
  (3067,1), (3079,1), (3083,1), (3089,1), (3109,1), (3119,1), (5,5), (3137,1)
]

private def c9_11_w2_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (2971,11,1489,1,991,1), (2972,11,1489,1,991,1), (2973,11,1489,1,331,1), (2974,11,1489,1,331,1),
  (2975,11,1489,1,331,1), (2976,11,1489,1,331,1), (2977,11,1493,1,331,1), (2978,11,1493,1,331,1),
  (2979,11,1493,1,271,1), (2980,11,1493,1,271,1), (2981,11,1493,1,199,1), (2982,11,1493,1,997,1),
  (2983,11,1493,1,997,1), (2984,11,1493,1,997,1), (2985,11,1493,1,997,1), (2986,11,997,1,599,1),
  (2987,11,997,1,599,1), (2988,10,997,1,599,1), (2989,9,1499,1,997,1), (3001,9,751,1,601,1),
  (3023,11,1009,1,757,1), (3024,11,1009,1,757,1), (3025,11,1009,1,757,1), (3026,10,1009,1,757,1),
  (3027,9,757,1,607,1), (3049,11,1019,1,191,1), (3050,10,1019,1,191,1), (3051,9,1019,1,191,1),
  (3067,11,2,10,769,1), (3068,10,2,10,769,1), (3069,9,2,10,769,1), (3089,11,1549,1,1031,1),
  (3090,11,1549,1,1033,1), (3091,11,1549,1,1033,1), (3092,11,1549,1,1033,1), (3093,11,1549,1,1033,1),
  (3094,11,1549,1,1033,1), (3095,11,1549,1,1033,1), (3096,11,1549,1,1033,1), (3097,11,1553,1,1033,1),
  (3098,10,1553,1,1033,1), (3099,9,1553,1,443,1), (3109,9,1559,1,1039,1), (3125,11,1567,1,241,1),
  (3126,10,1567,1,241,1), (3127,9,1567,1,241,1)
]

private lemma c9_11_ok_7 :
    checkChunk 9 11 c9_11_lad_7 c9_11_w2_7 [] = true := by
  decide

private lemma c9_11_7 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 2971 ≤ m) (hhi : m < 3137) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_7 hkLo hkHi hlo hhi hnm

private def c9_11_lad_8 : List (ℕ × ℕ) :=
[
  (3137,1), (3163,1), (3169,1), (3181,1), (3187,1), (3191,1), (3203,1), (3209,1), (3217,1), (3221,1),
  (3229,1), (3251,1), (3259,1), (3271,1)
]

private def c9_11_w2_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (3137,11,1571,1,449,1), (3138,11,1571,1,1049,1), (3139,11,1571,1,1049,1), (3140,11,1571,1,1049,1),
  (3141,11,1571,1,1049,1), (3142,11,1049,1,787,1), (3143,11,1049,1,787,1), (3144,11,1051,1,787,1),
  (3145,11,1051,1,787,1), (3146,11,1051,1,787,1), (3147,11,1051,1,787,1), (3148,11,1051,1,631,1),
  (3149,11,1579,1,1051,1), (3150,11,1579,1,1051,1), (3151,11,1579,1,1051,1), (3152,10,1579,1,1051,1),
  (3153,9,1579,1,631,1), (3169,11,23,2,167,1), (3170,10,23,2,17,2), (3171,9,23,2,17,2),
  (3191,11,1597,1,457,1), (3192,10,1597,1,457,1), (3193,9,1601,1,457,1), (3229,11,1619,1,647,1),
  (3230,11,1619,1,647,1), (3231,11,1619,1,647,1), (3232,11,1619,1,647,1), (3233,11,1621,1,647,1),
  (3234,11,1621,1,647,1), (3235,11,1621,1,463,1), (3236,11,1621,1,463,1), (3237,11,1621,1,463,1),
  (3238,11,1621,1,463,1), (3239,11,1621,1,463,1), (3240,10,1621,1,463,1), (3241,9,1621,1,19,2),
  (3259,11,1087,1,653,1), (3260,10,1087,1,653,1), (3261,9,653,1,467,1)
]

private lemma c9_11_ok_8 :
    checkChunk 9 11 c9_11_lad_8 c9_11_w2_8 [] = true := by
  decide

private lemma c9_11_8 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 3137 ≤ m) (hhi : m < 3271) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_8 hkLo hkHi hlo hhi hnm

private def c9_11_lad_9 : List (ℕ × ℕ) :=
[
  (3271,1), (3299,1), (3307,1), (3313,1), (3319,1), (3323,1), (3331,1), (3343,1), (3347,1), (3359,1),
  (3361,1), (3371,1), (3373,1), (3389,1), (3391,1), (3407,1), (3413,1), (3433,1)
]

private def c9_11_w2_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (3271,11,1637,1,1093,1), (3272,11,1637,1,1093,1), (3273,11,1637,1,1093,1), (3274,11,1093,1,193,1),
  (3275,11,1093,1,821,1), (3276,11,1093,1,821,1), (3277,11,1093,1,821,1), (3278,11,1093,1,821,1),
  (3279,11,821,1,193,1), (3280,11,821,1,193,1), (3281,11,821,1,173,1), (3282,11,1097,1,821,1),
  (3283,11,1097,1,823,1), (3284,11,1097,1,823,1), (3285,11,1097,1,823,1), (3286,11,1097,1,823,1),
  (3287,11,1097,1,823,1), (3288,10,1097,1,823,1), (3289,9,1097,1,823,1), (3331,11,1669,1,101,1),
  (3332,10,1669,1,257,1), (3333,9,1669,1,257,1), (3347,11,1117,1,839,1), (3348,10,1117,1,839,1),
  (3349,9,1117,1,839,1), (3361,9,41,2,1123,1), (3373,11,563,1,307,1), (3374,11,563,1,307,1),
  (3375,11,563,1,307,1), (3376,11,677,1,563,1), (3377,11,1693,1,677,1), (3378,10,1693,1,1129,1),
  (3379,9,1693,1,1129,1), (3391,11,1699,1,103,1), (3392,11,1699,1,179,1), (3393,11,1699,1,179,1),
  (3394,11,1699,1,179,1), (3395,11,1699,1,179,1), (3396,10,1699,1,227,1), (3397,9,1699,1,227,1),
  (3413,11,1709,1,683,1), (3414,11,1709,1,683,1), (3415,11,1709,1,311,1), (3416,11,1709,1,311,1),
  (3417,11,1709,1,311,1), (3418,11,571,1,311,1), (3419,11,857,1,311,1), (3420,11,857,1,311,1),
  (3421,11,857,1,163,1), (3422,10,857,1,163,1), (3423,9,857,1,149,1)
]

private lemma c9_11_ok_9 :
    checkChunk 9 11 c9_11_lad_9 c9_11_w2_9 [] = true := by
  decide

private lemma c9_11_9 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 3271 ≤ m) (hhi : m < 3433) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_9 hkLo hkHi hlo hhi hnm

private def c9_11_lad_10 : List (ℕ × ℕ) :=
[
  (3433,1), (3449,1), (3457,1), (3463,1), (3469,1), (59,2), (3491,1), (3499,1), (3511,1), (3517,1),
  (3527,1), (3533,1), (3541,1), (3547,1), (3557,1), (3559,1), (3571,1), (3581,1), (3583,1), (3593,1),
  (3607,1), (3613,1), (3617,1), (3623,1), (3631,1), (3637,1), (3643,1), (3659,1), (3671,1), (3677,1),
  (3691,1), (3697,1), (3701,1), (3709,1), (3719,1), (3727,1), (3733,1), (3739,1), (3761,1), (3769,1),
  (3779,1)
]

private def c9_11_w2_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (3433,11,1721,1,491,1), (3434,11,1721,1,491,1), (3435,11,1721,1,491,1), (3436,11,1721,1,491,1),
  (3437,11,1723,1,313,1), (3438,10,1723,1,383,1), (3439,9,1723,1,383,1), (3469,11,347,1,151,1),
  (3481,9,1741,1,1163,1), (3499,11,1753,1,701,1), (3500,10,1753,1,701,1), (3501,9,1753,1,701,1),
  (3517,9,1759,1,503,1), (3547,9,1777,1,13,2), (3559,11,1783,1,1187,1), (3560,10,1783,1,1187,1),
  (3561,9,1783,1,509,1), (3571,9,1789,1,1193,1), (3583,9,2,9,449,1), (3593,11,1801,1,719,1),
  (3594,11,1801,1,1201,1), (3595,11,1801,1,1201,1), (3596,10,1801,1,1201,1), (3597,9,1801,1,1201,1),
  (3643,11,1823,1,1217,1), (3644,11,1823,1,1217,1), (3645,11,1823,1,1217,1), (3646,11,1217,1,521,1),
  (3647,11,1217,1,457,1), (3648,10,1217,1,457,1), (3649,9,1217,1,457,1), (3659,11,1831,1,733,1),
  (3660,10,1831,1,1223,1), (3661,9,1831,1,1223,1), (3677,11,613,1,283,1), (3678,11,1229,1,283,1),
  (3679,11,1229,1,461,1), (3680,10,1229,1,461,1), (3681,9,1229,1,461,1), (3709,9,1237,1,929,1),
  (3739,11,1873,1,1249,1), (3740,11,1873,1,1249,1), (3741,11,1873,1,1249,1), (3742,11,1873,1,1249,1),
  (3743,11,1873,1,1249,1), (3744,11,1873,1,1249,1), (3745,11,1877,1,1249,1), (3746,11,1877,1,1249,1),
  (3747,11,1877,1,751,1), (3748,11,1877,1,751,1), (3749,11,1879,1,751,1), (3750,10,1879,1,751,1),
  (3751,9,1879,1,751,1), (3769,9,1889,1,1259,1)
]

private def c9_11_w3_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (3470,10,193,1,151,1,139,1), (3471,9,193,1,151,1,139,1)
]

private lemma c9_11_ok_10 :
    checkChunk 9 11 c9_11_lad_10 c9_11_w2_10 c9_11_w3_10 = true := by
  decide

private lemma c9_11_10 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 3433 ≤ m) (hhi : m < 3779) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_10 hkLo hkHi hlo hhi hnm

private def c9_11_lad_11 : List (ℕ × ℕ) :=
[
  (3779,1), (3793,1), (3797,1), (3803,1), (3821,1), (3823,1), (3833,1), (3847,1), (3853,1), (3863,1),
  (3877,1), (3881,1), (3889,1), (3907,1), (3911,1), (3919,1), (3923,1), (3931,1), (3943,1), (3947,1),
  (3967,1)
]

private def c9_11_w2_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (3779,11,947,1,757,1), (3780,11,947,1,757,1), (3781,11,947,1,757,1), (3782,10,947,1,757,1),
  (3783,9,947,1,757,1), (3803,11,953,1,761,1), (3804,11,953,1,761,1), (3805,11,1907,1,293,1),
  (3806,11,1907,1,293,1), (3807,11,1907,1,293,1), (3808,11,1907,1,347,1), (3809,11,1907,1,347,1),
  (3810,10,1907,1,347,1), (3811,9,1907,1,347,1), (3823,9,1913,1,1277,1), (3833,11,1279,1,349,1),
  (3834,11,1279,1,349,1), (3835,11,1279,1,31,2), (3836,10,1279,1,31,2), (3837,9,31,2,769,1),
  (3853,9,1931,1,257,1), (3863,11,1933,1,1289,1), (3864,11,1933,1,1291,1), (3865,11,1933,1,1291,1),
  (3866,10,1291,1,967,1), (3867,9,1291,1,967,1), (3889,11,1949,1,1297,1), (3890,11,1949,1,1297,1),
  (3891,11,1949,1,557,1), (3892,11,1949,1,557,1), (3893,11,1951,1,557,1), (3894,11,1951,1,1301,1),
  (3895,11,1951,1,1301,1), (3896,10,1951,1,1301,1), (3897,9,1951,1,1301,1), (3931,11,983,1,787,1),
  (3932,10,787,1,563,1), (3933,9,787,1,563,1), (3947,11,659,1,359,1), (3948,11,1319,1,359,1),
  (3949,11,1979,1,1319,1), (3950,11,1979,1,1319,1), (3951,11,1979,1,1319,1), (3952,11,1979,1,1319,1),
  (3953,11,1979,1,1319,1), (3954,11,1979,1,1321,1), (3955,11,1979,1,1321,1), (3956,10,1979,1,1321,1),
  (3957,9,1979,1,1321,1)
]

private lemma c9_11_ok_11 :
    checkChunk 9 11 c9_11_lad_11 c9_11_w2_11 [] = true := by
  decide

private lemma c9_11_11 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 3779 ≤ m) (hhi : m < 3967) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_11 hkLo hkHi hlo hhi hnm

private def c9_11_lad_12 : List (ℕ × ℕ) :=
[
  (3967,1), (3989,1), (4001,1), (4007,1), (4013,1), (4021,1), (4027,1), (4049,1), (4057,1), (4073,1),
  (4079,1), (4091,1), (4099,1), (4111,1), (4127,1), (4133,1), (4139,1), (4153,1), (4159,1)
]

private def c9_11_w2_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (3967,11,1987,1,19,2), (3968,11,1987,1,19,2), (3969,11,1987,1,19,2), (3970,11,1987,1,19,2),
  (3971,11,1987,1,173,1), (3972,11,1987,1,1327,1), (3973,11,1987,1,1327,1), (3974,11,1327,1,569,1),
  (3975,11,1327,1,569,1), (3976,11,1327,1,797,1), (3977,11,1993,1,1327,1), (3978,10,1993,1,1327,1),
  (3979,9,1993,1,1327,1), (3989,11,1999,1,11,3), (3990,10,1999,1,11,3), (3991,9,1999,1,11,3),
  (4027,11,2017,1,269,1), (4028,11,2017,1,367,1), (4029,11,2017,1,367,1), (4030,11,2017,1,577,1),
  (4031,11,2017,1,577,1), (4032,11,2017,1,577,1), (4033,11,2017,1,577,1), (4034,11,1009,1,577,1),
  (4035,11,1009,1,577,1), (4036,11,809,1,673,1), (4037,11,809,1,673,1), (4038,10,809,1,577,1),
  (4039,9,809,1,449,1), (4057,11,2029,1,271,1), (4058,11,677,1,239,1), (4059,11,677,1,239,1),
  (4060,11,677,1,313,1), (4061,11,677,1,313,1), (4062,10,313,1,271,1), (4063,9,509,1,313,1),
  (4079,11,1361,1,1021,1), (4080,10,1361,1,1021,1), (4081,9,1361,1,1021,1), (4099,11,2053,1,37,2),
  (4100,10,2053,1,37,2), (4101,9,2053,1,37,2), (4111,11,1373,1,823,1), (4112,11,1373,1,823,1),
  (4113,11,1373,1,823,1), (4114,11,1373,1,823,1), (4115,11,1373,1,1031,1), (4116,10,1373,1,1031,1),
  (4117,9,2063,1,1373,1), (4139,11,1381,1,829,1), (4140,11,1381,1,829,1), (4141,11,1381,1,829,1),
  (4142,10,1381,1,829,1), (4143,9,829,1,691,1)
]

private lemma c9_11_ok_12 :
    checkChunk 9 11 c9_11_lad_12 c9_11_w2_12 [] = true := by
  decide

private lemma c9_11_12 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 3967 ≤ m) (hhi : m < 4159) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_12 hkLo hkHi hlo hhi hnm

private def c9_11_lad_13 : List (ℕ × ℕ) :=
[
  (4159,1), (4177,1), (4201,1), (4211,1), (4219,1), (4229,1), (4231,1), (4241,1), (4243,1), (4253,1),
  (4261,1), (4271,1), (4273,1), (4283,1), (4289,1), (4297,1), (4327,1), (4337,1), (4339,1), (4349,1),
  (4357,1), (4363,1), (4373,1)
]

private def c9_11_w2_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (4159,11,2083,1,463,1), (4160,11,2083,1,463,1), (4161,11,2083,1,463,1), (4162,11,2083,1,463,1),
  (4163,11,2083,1,463,1), (4164,11,2083,1,463,1), (4165,11,2087,1,463,1), (4166,10,2087,1,463,1),
  (4167,9,2087,1,379,1), (4177,11,2089,1,199,1), (4178,11,523,1,199,1), (4179,11,523,1,113,1),
  (4180,11,523,1,113,1), (4181,11,523,1,89,1), (4182,11,523,1,127,1), (4183,11,523,1,127,1),
  (4184,11,599,1,419,1), (4185,11,599,1,419,1), (4186,11,839,1,599,1), (4187,11,1049,1,839,1),
  (4188,11,1399,1,1049,1), (4189,11,2099,1,1399,1), (4190,10,2099,1,1399,1), (4191,9,2099,1,1399,1),
  (4201,9,1051,1,29,2), (4219,9,2113,1,1409,1), (4231,9,23,2,223,1), (4243,9,1063,1,607,1),
  (4261,9,2131,1,1423,1), (4273,9,2141,1,1427,1), (4297,11,2153,1,1433,1), (4298,11,2153,1,1433,1),
  (4299,11,2153,1,331,1), (4300,11,2153,1,331,1), (4301,11,2153,1,331,1), (4302,11,2153,1,479,1),
  (4303,11,2153,1,479,1), (4304,11,2153,1,479,1), (4305,11,2153,1,479,1), (4306,11,863,1,719,1),
  (4307,11,863,1,719,1), (4308,11,1439,1,863,1), (4309,11,1439,1,863,1), (4310,11,1439,1,863,1),
  (4311,11,1439,1,863,1), (4312,11,1439,1,863,1), (4313,11,2161,1,1439,1), (4314,11,2161,1,1439,1),
  (4315,11,2161,1,1439,1), (4316,10,2161,1,1439,1), (4317,9,2161,1,617,1), (4327,9,619,1,541,1),
  (4339,9,1447,1,1087,1), (4363,9,1093,1,397,1)
]

private lemma c9_11_ok_13 :
    checkChunk 9 11 c9_11_lad_13 c9_11_w2_13 [] = true := by
  decide

private lemma c9_11_13 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 4159 ≤ m) (hhi : m < 4373) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_13 hkLo hkHi hlo hhi hnm

private def c9_11_lad_14 : List (ℕ × ℕ) :=
[
  (4373,1), (4391,1), (4397,1), (4409,1), (4421,1), (4423,1), (4441,1), (4447,1), (4451,1), (4457,1),
  (4463,1), (4481,1), (67,2), (4493,1), (4507,1), (4513,1), (4519,1), (4523,1), (4547,1), (4549,1)
]

private def c9_11_w2_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (4373,11,3,7,1459,1), (4374,11,1459,1,5,4), (4375,11,1459,1,547,1), (4376,11,1459,1,877,1),
  (4377,11,877,1,487,1), (4378,11,877,1,487,1), (4379,11,1097,1,877,1), (4380,10,1097,1,877,1),
  (4381,9,1097,1,877,1), (4397,11,2203,1,881,1), (4398,10,2203,1,881,1), (4399,9,2203,1,881,1),
  (4409,11,47,2,1471,1), (4410,10,47,2,1471,1), (4411,9,47,2,1471,1), (4423,11,2213,1,233,1),
  (4424,11,2213,1,233,1), (4425,11,2213,1,233,1), (4426,11,887,1,739,1), (4427,11,1109,1,887,1),
  (4428,11,1109,1,887,1), (4429,11,1109,1,887,1), (4430,10,1109,1,887,1), (4431,9,1109,1,887,1),
  (4463,11,1489,1,1117,1), (4464,11,1489,1,1117,1), (4465,11,2237,1,1489,1), (4466,11,2237,1,1489,1),
  (4467,11,2237,1,263,1), (4468,11,2237,1,263,1), (4469,11,2239,1,263,1), (4470,10,2239,1,1493,1),
  (4471,9,2239,1,1493,1), (4493,11,2251,1,1499,1), (4494,11,2251,1,1499,1), (4495,11,2251,1,1499,1),
  (4496,10,2251,1,1499,1), (4497,9,2251,1,643,1), (4523,11,647,1,503,1), (4524,11,1511,1,647,1),
  (4525,11,2267,1,1511,1), (4526,11,2267,1,1511,1), (4527,11,2267,1,1511,1), (4528,11,2267,1,1511,1),
  (4529,11,2269,1,1511,1), (4530,11,2269,1,1511,1), (4531,11,2269,1,1511,1), (4532,11,2269,1,1511,1),
  (4533,11,2269,1,907,1), (4534,11,2269,1,907,1), (4535,11,2269,1,349,1), (4536,10,2269,1,349,1),
  (4537,9,2273,1,239,1)
]

private lemma c9_11_ok_14 :
    checkChunk 9 11 c9_11_lad_14 c9_11_w2_14 [] = true := by
  decide

private lemma c9_11_14 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 4373 ≤ m) (hhi : m < 4549) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_14 hkLo hkHi hlo hhi hnm

private def c9_11_lad_15 : List (ℕ × ℕ) :=
[
  (4549,1), (4561,1), (4567,1), (4583,1), (4591,1), (4597,1), (4603,1), (4621,1), (4637,1), (4643,1),
  (4651,1), (4657,1), (4663,1), (4673,1), (4679,1), (4691,1), (4703,1), (4721,1), (4729,1), (4733,1),
  (4751,1), (4759,1)
]

private def c9_11_w2_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (4549,11,911,1,569,1), (4550,10,911,1,569,1), (4551,9,911,1,569,1), (4567,11,2287,1,1523,1),
  (4568,11,2287,1,1523,1), (4569,11,2287,1,653,1), (4570,11,2287,1,653,1), (4571,11,2287,1,269,1),
  (4572,10,2287,1,509,1), (4573,9,2287,1,509,1), (4603,11,1153,1,2,9), (4604,11,1153,1,659,1),
  (4605,11,1153,1,659,1), (4606,11,1153,1,659,1), (4607,11,1153,1,659,1), (4608,11,1153,1,659,1),
  (4609,11,2309,1,659,1), (4610,10,2309,1,659,1), (4611,9,2309,1,659,1), (4621,11,2311,1,1543,1),
  (4622,11,1543,1,661,1), (4623,11,1543,1,661,1), (4624,11,1543,1,661,1), (4625,11,1543,1,661,1),
  (4626,10,1543,1,661,1), (4627,9,1543,1,463,1), (4663,9,2333,1,359,1), (4679,11,2341,1,937,1),
  (4680,10,2341,1,937,1), (4681,9,2341,1,937,1), (4691,11,2347,1,19,2), (4692,10,2347,1,1567,1),
  (4693,9,2351,1,1567,1), (4703,11,941,1,673,1), (4704,11,1571,1,941,1), (4705,11,2357,1,1571,1),
  (4706,11,2357,1,1571,1), (4707,11,2357,1,1571,1), (4708,11,2357,1,1571,1), (4709,11,2357,1,1571,1),
  (4710,10,2357,1,1571,1), (4711,9,2357,1,1571,1), (4733,11,2371,1,1579,1), (4734,11,2371,1,1579,1),
  (4735,11,2371,1,1579,1), (4736,11,2371,1,1579,1), (4737,11,2371,1,677,1), (4738,11,2371,1,677,1),
  (4739,11,2371,1,431,1), (4740,10,2371,1,1583,1), (4741,9,2371,1,1583,1)
]

private lemma c9_11_ok_15 :
    checkChunk 9 11 c9_11_lad_15 c9_11_w2_15 [] = true := by
  decide

private lemma c9_11_15 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 4549 ≤ m) (hhi : m < 4759) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_15 hkLo hkHi hlo hhi hnm

private def c9_11_lad_16 : List (ℕ × ℕ) :=
[
  (4759,1), (4783,1), (4789,1), (4793,1), (4801,1), (4813,1), (4817,1), (4831,1), (4861,1), (4871,1),
  (4877,1), (4889,1), (4903,1), (4909,1), (17,3), (4919,1)
]

private def c9_11_w2_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (4759,11,2383,1,953,1), (4760,11,2383,1,953,1), (4761,11,2383,1,953,1), (4762,11,2383,1,953,1),
  (4763,11,2383,1,953,1), (4764,11,2383,1,953,1), (4765,11,2383,1,367,1), (4766,11,1193,1,367,1),
  (4767,11,1193,1,367,1), (4768,11,1193,1,367,1), (4769,11,2389,1,367,1), (4770,11,2389,1,367,1),
  (4771,11,2389,1,281,1), (4772,10,2389,1,683,1), (4773,9,2389,1,683,1), (4801,11,7,4,1601,1),
  (4802,10,1601,1,1201,1), (4803,9,1201,1,31,2), (4817,11,2411,1,1607,1), (4818,11,2411,1,1609,1),
  (4819,11,2411,1,1609,1), (4820,10,2411,1,1609,1), (4821,9,2411,1,1609,1), (4831,11,2417,1,1613,1),
  (4832,11,2417,1,1613,1), (4833,11,2417,1,1613,1), (4834,11,1613,1,967,1), (4835,11,1613,1,691,1),
  (4836,11,1613,1,691,1), (4837,11,2423,1,1613,1), (4838,11,2423,1,1613,1), (4839,11,2423,1,167,1),
  (4840,11,2423,1,373,1), (4841,11,2423,1,373,1), (4842,11,2423,1,373,1), (4843,11,2423,1,373,1),
  (4844,11,2423,1,373,1), (4845,11,2423,1,373,1), (4846,11,1213,1,971,1), (4847,11,1213,1,971,1),
  (4848,11,1619,1,1213,1), (4849,11,1619,1,1213,1), (4850,10,1619,1,1213,1), (4851,9,1619,1,1213,1),
  (4861,9,1621,1,1217,1), (4877,11,2441,1,1627,1), (4878,10,2441,1,1627,1), (4879,9,2441,1,1627,1),
  (4889,11,2447,1,233,1), (4890,11,2447,1,233,1), (4891,11,2447,1,233,1), (4892,10,2447,1,233,1),
  (4893,9,2447,1,13,2)
]

private lemma c9_11_ok_16 :
    checkChunk 9 11 c9_11_lad_16 c9_11_w2_16 [] = true := by
  decide

private lemma c9_11_16 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 4759 ≤ m) (hhi : m < 4919) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_16 hkLo hkHi hlo hhi hnm

private def c9_11_lad_17 : List (ℕ × ℕ) :=
[
  (4919,1), (4931,1), (4937,1), (4943,1), (4951,1), (4957,1), (4967,1), (4973,1), (4987,1), (4993,1),
  (4999,1), (5003,1)
]

private def c9_11_w2_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (4919,11,1231,1,547,1), (4920,10,1231,1,547,1), (4921,9,1231,1,547,1), (4957,9,827,1,709,1),
  (4973,11,829,1,383,1), (4974,11,383,1,311,1), (4975,11,383,1,311,1), (4976,10,997,1,383,1),
  (4977,9,997,1,383,1)
]

private lemma c9_11_ok_17 :
    checkChunk 9 11 c9_11_lad_17 c9_11_w2_17 [] = true := by
  decide

private lemma c9_11_17 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hlo : 4919 ≤ m) (hhi : m < 5003) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c9_11_ok_17 hkLo hkHi hlo hhi hnm

private theorem elim_c9_11_lt_5000 (k m n : ℕ)
    (hkLo : 9 ≤ k) (hkHi : k ≤ 11)
    (hmLo : 1000 ≤ m) (hmHi : m < 5000) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hm_0_18 : m < 3271
  ·
    by_cases hm_0_9 : m < 2161
    ·
      by_cases hm_0_4 : m < 1637
      ·
        by_cases hm_0_2 : m < 1331
        ·
          exact c9_11_0 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          exact c9_11_1 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_2_4 : m < 1913
        ·
          exact c9_11_2 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          exact c9_11_3 k m n hkLo hkHi (by omega) (by omega) hnm
    ·
      by_cases hm_4_9 : m < 2633
      ·
        by_cases hm_4_6 : m < 2477
        ·
          exact c9_11_4 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          exact c9_11_5 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_6_9 : m < 2971
        ·
          exact c9_11_6 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_7_9 : m < 3137
          ·
            exact c9_11_7 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c9_11_8 k m n hkLo hkHi (by omega) (by omega) hnm
  ·
    by_cases hm_9_18 : m < 4159
    ·
      by_cases hm_9_13 : m < 3779
      ·
        by_cases hm_9_11 : m < 3433
        ·
          exact c9_11_9 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          exact c9_11_10 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_11_13 : m < 3967
        ·
          exact c9_11_11 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          exact c9_11_12 k m n hkLo hkHi (by omega) (by omega) hnm
    ·
      by_cases hm_13_18 : m < 4549
      ·
        by_cases hm_13_15 : m < 4373
        ·
          exact c9_11_13 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          exact c9_11_14 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_15_18 : m < 4759
        ·
          exact c9_11_15 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_16_18 : m < 4919
          ·
            exact c9_11_16 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c9_11_17 k m n hkLo hkHi (by omega) (by omega) hnm

-- =============================================================================
-- SECTION 7: CERTIFIED CHUNKS FOR 12 <= k <= 16 (1000 <= m < 10000)
-- =============================================================================

private def c12_16_lad_0 : List (ℕ × ℕ) :=
[
  (997,1), (1009,1), (1021,1), (1033,1), (1039,1), (1051,1), (1063,1), (1069,1), (1087,1), (1097,1),
  (1109,1), (1117,1), (1129,1), (1151,1), (1163,1), (1171,1), (1181,1), (1193,1), (1201,1), (1213,1),
  (1223,1), (1231,1), (1237,1), (1249,1), (1259,1), (1277,1), (1289,1), (1301,1), (1307,1), (1319,1),
  (11,3), (1361,1), (1373,1), (1381,1), (1399,1), (1409,1), (1423,1), (1433,1), (1439,1), (1451,1),
  (1459,1), (1471,1), (1483,1), (1493,1), (1499,1), (1511,1), (1523,1), (1531,1), (1543,1), (1553,1),
  (1559,1), (1571,1), (1583,1), (1597,1), (1609,1), (1621,1), (1627,1), (1637,1)
]

private def c12_16_w2_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (1069,16,359,1,269,1), (1070,16,541,1,359,1), (1071,15,541,1,19,2), (1072,14,541,1,19,2),
  (1073,13,541,1,19,2), (1074,12,541,1,19,2), (1129,16,569,1,379,1), (1130,16,571,1,379,1),
  (1131,16,571,1,379,1), (1132,16,571,1,379,1), (1133,16,571,1,379,1), (1134,16,571,1,379,1),
  (1135,15,571,1,379,1), (1136,14,571,1,379,1), (1137,13,571,1,383,1), (1138,12,571,1,383,1),
  (1259,16,631,1,421,1), (1260,16,631,1,421,1), (1261,15,631,1,421,1), (1262,14,421,1,317,1),
  (1263,13,317,1,181,1), (1264,12,317,1,181,1), (1331,16,223,1,191,1), (1332,16,223,1,191,1),
  (1333,16,269,1,223,1), (1334,16,673,1,269,1), (1335,16,673,1,449,1), (1336,16,673,1,449,1),
  (1337,16,673,1,449,1), (1338,16,673,1,449,1), (1339,16,673,1,449,1), (1340,16,673,1,449,1),
  (1341,16,673,1,449,1), (1342,16,677,1,449,1), (1343,16,677,1,449,1), (1344,16,677,1,449,1),
  (1345,15,677,1,449,1), (1346,14,677,1,449,1), (1347,13,677,1,271,1), (1348,12,677,1,271,1),
  (1381,16,691,1,463,1), (1382,16,463,1,347,1), (1383,15,463,1,347,1), (1384,14,463,1,349,1),
  (1385,13,463,1,349,1), (1386,12,463,1,349,1), (1409,13,709,1,283,1), (1410,12,709,1,283,1),
  (1583,13,797,1,23,2), (1584,12,797,1,23,2)
]

private lemma c12_16_ok_0 :
    checkChunk 12 16 c12_16_lad_0 c12_16_w2_0 [] = true := by
  decide

private lemma c12_16_0 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 997 ≤ m) (hhi : m < 1637) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_0 hkLo hkHi hlo hhi hnm

private def c12_16_lad_1 : List (ℕ × ℕ) :=
[
  (1637,1), (1657,1), (1669,1), (41,2), (1693,1), (1699,1), (1709,1), (1721,1), (1733,1), (1741,1),
  (1753,1), (1759,1), (1777,1), (1789,1), (1801,1), (1811,1), (1823,1), (1831,1), (1847,1), (43,2),
  (1861,1), (1873,1), (1879,1), (1889,1), (1901,1), (1913,1), (1931,1), (1933,1), (1949,1), (1951,1),
  (1973,1), (1979,1), (1987,1), (1999,1), (2011,1), (2017,1), (2029,1), (2039,1), (2,11), (2053,1),
  (2063,1), (2069,1), (2081,1), (2089,1), (2099,1), (2111,1), (2113,1), (2129,1), (2141,1), (2153,1),
  (2161,1), (2179,1), (3,7), (13,3), (47,2), (2221,1), (2237,1), (2243,1), (2251,1)
]

private def c12_16_w2_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (1637,16,823,1,547,1), (1638,16,823,1,547,1), (1639,16,823,1,547,1), (1640,16,823,1,547,1),
  (1641,15,823,1,127,1), (1642,14,827,1,127,1), (1643,13,827,1,331,1), (1644,12,827,1,331,1),
  (1759,16,883,1,587,1), (1760,16,883,1,587,1), (1761,15,883,1,353,1), (1762,14,887,1,353,1),
  (1763,13,887,1,353,1), (1764,12,887,1,353,1), (1831,15,919,1,613,1), (1832,14,919,1,613,1),
  (1833,13,919,1,613,1), (1834,12,919,1,613,1), (1913,16,31,2,641,1), (1914,16,31,2,641,1),
  (1915,15,31,2,641,1), (1916,14,31,2,641,1), (1917,13,31,2,643,1), (1918,12,31,2,643,1),
  (1933,15,971,1,647,1), (1934,14,971,1,647,1), (1935,13,971,1,647,1), (1936,12,971,1,647,1),
  (1951,16,977,1,653,1), (1952,16,977,1,653,1), (1953,16,977,1,653,1), (1954,16,983,1,653,1),
  (1955,16,983,1,653,1), (1956,16,983,1,653,1), (1957,15,983,1,653,1), (1958,14,983,1,653,1),
  (1959,13,983,1,281,1), (1960,12,983,1,281,1), (2113,15,1061,1,193,1), (2114,14,1063,1,193,1),
  (2115,13,1063,1,709,1), (2116,12,1063,1,709,1), (2161,16,541,1,433,1), (2162,16,1087,1,433,1),
  (2163,15,1087,1,433,1), (2164,14,1087,1,433,1), (2165,13,1087,1,311,1), (2166,12,1087,1,311,1),
  (2221,15,743,1,557,1), (2222,14,1117,1,743,1), (2223,13,1117,1,743,1), (2224,12,1117,1,743,1)
]

private lemma c12_16_ok_1 :
    checkChunk 12 16 c12_16_lad_1 c12_16_w2_1 [] = true := by
  decide

private lemma c12_16_1 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 1637 ≤ m) (hhi : m < 2251) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_1 hkLo hkHi hlo hhi hnm

private def c12_16_lad_2 : List (ℕ × ℕ) :=
[
  (2251,1), (2267,1), (2273,1), (2281,1), (2293,1), (2297,1), (2309,1), (2311,1), (2333,1), (2341,1),
  (2351,1), (2357,1), (2371,1), (2383,1), (2393,1), (7,4), (2411,1), (2423,1), (2437,1), (2447,1),
  (2459,1), (2467,1), (2477,1), (2503,1), (2521,1), (2531,1), (2543,1), (2551,1), (2557,1), (2579,1),
  (2591,1), (2593,1), (2609,1), (2621,1), (2633,1), (2647,1), (2659,1), (2671,1), (2683,1), (2693,1),
  (2699,1), (2711,1), (2719,1), (2731,1), (2741,1), (2753,1)
]

private def c12_16_w2_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (2251,15,1129,1,751,1), (2252,14,1129,1,751,1), (2253,13,1129,1,251,1), (2254,12,1129,1,251,1),
  (2311,16,773,1,463,1), (2312,16,773,1,463,1), (2313,16,773,1,463,1), (2314,16,1163,1,773,1),
  (2315,16,1163,1,773,1), (2316,16,1163,1,773,1), (2317,15,1163,1,773,1), (2318,14,1163,1,773,1),
  (2319,13,1163,1,211,1), (2320,12,1163,1,211,1), (2357,13,1181,1,787,1), (2358,12,1181,1,787,1),
  (2423,13,1217,1,811,1), (2424,12,1217,1,811,1), (2477,16,829,1,311,1), (2478,16,829,1,311,1),
  (2479,16,829,1,311,1), (2480,16,829,1,311,1), (2481,16,829,1,311,1), (2482,16,829,1,311,1),
  (2483,16,829,1,499,1), (2484,16,829,1,499,1), (2485,16,829,1,499,1), (2486,16,1249,1,829,1),
  (2487,15,1249,1,499,1), (2488,14,1249,1,499,1), (2489,13,1249,1,499,1), (2490,12,1249,1,499,1),
  (2503,16,503,1,419,1), (2504,16,503,1,419,1), (2505,15,839,1,503,1), (2506,14,1259,1,839,1),
  (2507,13,1259,1,839,1), (2508,12,1259,1,839,1), (2557,16,1283,1,853,1), (2558,16,1283,1,853,1),
  (2559,16,1283,1,857,1), (2560,16,1283,1,857,1), (2561,16,1283,1,857,1), (2562,16,1283,1,857,1),
  (2563,15,1283,1,857,1), (2564,14,1283,1,857,1), (2565,13,1283,1,859,1), (2566,12,1289,1,859,1),
  (2593,15,1301,1,521,1), (2594,14,1303,1,521,1), (2595,13,1303,1,521,1), (2596,12,1303,1,521,1),
  (2633,13,1321,1,881,1), (2634,12,1321,1,881,1)
]

private lemma c12_16_ok_2 :
    checkChunk 12 16 c12_16_lad_2 c12_16_w2_2 [] = true := by
  decide

private lemma c12_16_2 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 2251 ≤ m) (hhi : m < 2753) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_2 hkLo hkHi hlo hhi hnm

private def c12_16_lad_3 : List (ℕ × ℕ) :=
[
  (2753,1), (2767,1), (2777,1), (2789,1), (2801,1), (53,2), (2819,1), (2833,1), (2843,1), (2851,1),
  (2861,1), (2879,1), (2887,1), (2897,1), (2909,1), (2917,1), (2927,1), (2939,1), (2953,1), (2963,1),
  (2971,1), (2999,1), (3011,1), (3023,1), (3037,1), (3049,1), (3061,1), (3067,1), (3079,1), (3089,1),
  (3109,1), (3121,1), (5,5), (3137,1), (3163,1), (3169,1), (3181,1), (3191,1), (3203,1), (3209,1),
  (3221,1), (3229,1)
]

private def c12_16_w2_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (2753,13,1381,1,919,1), (2754,12,1381,1,919,1), (2819,13,941,1,353,1), (2820,12,941,1,353,1),
  (2861,16,1433,1,409,1), (2862,16,1433,1,409,1), (2863,15,1433,1,191,1), (2864,14,1433,1,191,1),
  (2865,13,1433,1,13,2), (2866,12,1439,1,13,2), (2939,13,1471,1,983,1), (2940,12,1471,1,983,1),
  (2971,16,1489,1,991,1), (2972,16,1489,1,991,1), (2973,16,1489,1,331,1), (2974,16,1493,1,331,1),
  (2975,16,1493,1,331,1), (2976,16,1493,1,331,1), (2977,16,1493,1,331,1), (2978,16,1493,1,331,1),
  (2979,16,1493,1,997,1), (2980,16,1493,1,997,1), (2981,16,1493,1,997,1), (2982,16,1493,1,997,1),
  (2983,15,1493,1,997,1), (2984,14,1493,1,997,1), (2985,13,1493,1,997,1), (2986,12,1499,1,997,1),
  (3023,13,1009,1,757,1), (3024,12,1009,1,757,1), (3089,16,1549,1,1033,1), (3090,16,1549,1,1033,1),
  (3091,16,1549,1,1033,1), (3092,16,1549,1,1033,1), (3093,15,1549,1,1033,1), (3094,14,1553,1,1033,1),
  (3095,13,1553,1,1033,1), (3096,12,1553,1,1033,1), (3137,16,1571,1,1049,1), (3138,16,1571,1,1049,1),
  (3139,16,1571,1,1049,1), (3140,16,1571,1,1049,1), (3141,16,1571,1,1051,1), (3142,16,1051,1,787,1),
  (3143,16,1051,1,787,1), (3144,16,1051,1,787,1), (3145,16,1051,1,787,1), (3146,16,1579,1,1051,1),
  (3147,15,1579,1,1051,1), (3148,14,1579,1,1051,1), (3149,13,1579,1,1051,1), (3150,12,1579,1,1051,1)
]

private lemma c12_16_ok_3 :
    checkChunk 12 16 c12_16_lad_3 c12_16_w2_3 [] = true := by
  decide

private lemma c12_16_3 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 2753 ≤ m) (hhi : m < 3229) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_3 hkLo hkHi hlo hhi hnm

private def c12_16_lad_4 : List (ℕ × ℕ) :=
[
  (3229,1), (3251,1), (3259,1), (3271,1), (3299,1), (3307,1), (3319,1), (3331,1), (3343,1), (3347,1),
  (3359,1), (3371,1), (3373,1), (3389,1), (3391,1), (3407,1), (3413,1), (3433,1), (3449,1), (3461,1),
  (3469,1), (59,2), (3491,1), (3499,1), (3511,1), (3517,1), (3529,1), (3541,1), (3547,1), (3559,1),
  (3571,1), (3583,1), (3593,1), (3607,1), (3617,1), (3623,1), (3631,1), (3643,1), (3659,1), (3671,1),
  (3677,1), (3691,1), (3701,1), (3709,1), (61,2), (3733,1), (3739,1)
]

private def c12_16_w2_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (3229,16,1619,1,647,1), (3230,16,1621,1,647,1), (3231,16,1621,1,647,1), (3232,16,1621,1,647,1),
  (3233,16,1621,1,647,1), (3234,16,1621,1,647,1), (3235,15,1621,1,463,1), (3236,14,1621,1,463,1),
  (3237,13,1621,1,463,1), (3238,12,1621,1,463,1), (3271,16,1637,1,1093,1), (3272,16,1637,1,1093,1),
  (3273,16,1637,1,1093,1), (3274,16,1093,1,821,1), (3275,16,1093,1,821,1), (3276,16,1093,1,821,1),
  (3277,16,1093,1,821,1), (3278,16,1093,1,821,1), (3279,16,1097,1,821,1), (3280,16,1097,1,823,1),
  (3281,16,1097,1,823,1), (3282,16,1097,1,823,1), (3283,15,1097,1,823,1), (3284,14,1097,1,823,1),
  (3285,13,1097,1,823,1), (3286,12,1097,1,823,1), (3373,15,677,1,563,1), (3374,14,1693,1,677,1),
  (3375,13,1693,1,1129,1), (3376,12,1693,1,1129,1), (3391,15,1699,1,179,1), (3392,14,1699,1,179,1),
  (3393,13,1699,1,227,1), (3394,12,1699,1,227,1), (3413,16,1709,1,683,1), (3414,16,1709,1,683,1),
  (3415,16,1709,1,311,1), (3416,16,1709,1,311,1), (3417,15,1709,1,311,1), (3418,14,857,1,311,1),
  (3419,13,857,1,311,1), (3420,12,857,1,311,1), (3433,15,1721,1,491,1), (3434,14,1723,1,491,1),
  (3435,13,1723,1,491,1), (3436,12,1723,1,491,1), (3593,13,1801,1,1201,1), (3594,12,1801,1,1201,1),
  (3643,15,1823,1,1217,1), (3644,14,1823,1,1217,1), (3645,13,1823,1,1217,1), (3646,12,1217,1,521,1),
  (3677,13,1229,1,461,1), (3678,12,1229,1,461,1)
]

private lemma c12_16_ok_4 :
    checkChunk 12 16 c12_16_lad_4 c12_16_w2_4 [] = true := by
  decide

private lemma c12_16_4 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 3229 ≤ m) (hhi : m < 3739) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_4 hkLo hkHi hlo hhi hnm

private def c12_16_lad_5 : List (ℕ × ℕ) :=
[
  (3739,1), (3761,1), (3769,1), (3779,1), (3793,1), (3803,1), (3821,1), (3833,1), (3847,1), (3853,1),
  (3863,1), (3877,1), (3889,1), (3907,1), (3919,1), (3931,1), (3943,1), (3947,1), (3967,1), (3989,1),
  (4001,1), (4013,1), (4021,1), (4027,1)
]

private def c12_16_w2_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (3739,16,1873,1,1249,1), (3740,16,1873,1,1249,1), (3741,16,1873,1,1249,1), (3742,16,1877,1,1249,1),
  (3743,16,1877,1,1249,1), (3744,16,1877,1,1249,1), (3745,15,1877,1,1249,1), (3746,14,1879,1,1249,1),
  (3747,13,1879,1,751,1), (3748,12,1879,1,751,1), (3779,13,947,1,757,1), (3780,12,947,1,757,1),
  (3803,16,1907,1,761,1), (3804,16,1907,1,761,1), (3805,15,1907,1,347,1), (3806,14,1907,1,347,1),
  (3807,13,1907,1,347,1), (3808,12,1907,1,347,1), (3833,13,1279,1,31,2), (3834,12,1279,1,31,2),
  (3863,13,1933,1,1291,1), (3864,12,1933,1,1291,1), (3889,16,1949,1,1297,1), (3890,16,1951,1,1297,1),
  (3891,15,1951,1,1301,1), (3892,14,1951,1,1301,1), (3893,13,1951,1,1301,1), (3894,12,1951,1,1301,1),
  (3947,16,1979,1,1319,1), (3948,16,1979,1,1319,1), (3949,16,1979,1,1319,1), (3950,16,1979,1,1319,1),
  (3951,15,1979,1,1321,1), (3952,14,1979,1,1321,1), (3953,13,1979,1,1321,1), (3954,12,1979,1,1321,1),
  (3967,16,1987,1,19,2), (3968,16,1987,1,19,2), (3969,16,1987,1,1327,1), (3970,16,1987,1,1327,1),
  (3971,16,1987,1,1327,1), (3972,16,1987,1,1327,1), (3973,15,1987,1,1327,1), (3974,14,1993,1,1327,1),
  (3975,13,1993,1,1327,1), (3976,12,1993,1,1327,1)
]

private lemma c12_16_ok_5 :
    checkChunk 12 16 c12_16_lad_5 c12_16_w2_5 [] = true := by
  decide

private lemma c12_16_5 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 3739 ≤ m) (hhi : m < 4027) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_5 hkLo hkHi hlo hhi hnm

private def c12_16_lad_6 : List (ℕ × ℕ) :=
[
  (4027,1), (4049,1), (4057,1), (4073,1), (4079,1), (4091,1), (4099,1), (4111,1), (4127,1), (4139,1),
  (4153,1), (4159,1), (4177,1), (4201,1), (4211,1), (4219,1), (4231,1), (4243,1), (4253,1), (4261,1),
  (4273,1), (4283,1), (4289,1), (4297,1), (4327,1), (4339,1), (4349,1), (4357,1), (4363,1), (4373,1)
]

private def c12_16_w2_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (4027,16,2017,1,577,1), (4028,16,2017,1,577,1), (4029,16,2017,1,577,1), (4030,16,2017,1,577,1),
  (4031,16,2017,1,577,1), (4032,16,2017,1,577,1), (4033,15,2017,1,809,1), (4034,14,1009,1,809,1),
  (4035,13,1009,1,809,1), (4036,12,809,1,673,1), (4057,15,2029,1,313,1), (4058,14,677,1,313,1),
  (4059,13,677,1,313,1), (4060,12,677,1,313,1), (4111,15,1373,1,823,1), (4112,14,1373,1,1031,1),
  (4113,13,1373,1,1031,1), (4114,12,2063,1,1373,1), (4139,13,1381,1,829,1), (4140,12,1381,1,829,1),
  (4159,16,2083,1,463,1), (4160,16,2083,1,463,1), (4161,15,2083,1,463,1), (4162,14,2087,1,463,1),
  (4163,13,2087,1,463,1), (4164,12,2087,1,463,1), (4177,16,2089,1,199,1), (4178,16,523,1,199,1),
  (4181,16,599,1,523,1), (4182,16,599,1,523,1), (4183,16,839,1,599,1), (4184,16,1049,1,839,1),
  (4185,15,1399,1,1049,1), (4186,14,2099,1,1399,1), (4187,13,2099,1,1399,1), (4188,12,2099,1,1399,1),
  (4297,16,2153,1,1433,1), (4298,16,2153,1,1433,1), (4299,16,2153,1,479,1), (4300,16,2153,1,479,1),
  (4301,16,2153,1,479,1), (4302,16,2153,1,479,1), (4303,16,2153,1,863,1), (4304,16,2153,1,863,1),
  (4305,16,2153,1,1439,1), (4306,16,1439,1,863,1), (4307,16,1439,1,863,1), (4308,16,1439,1,863,1),
  (4309,16,1439,1,863,1), (4310,16,2161,1,1439,1), (4311,15,2161,1,1439,1), (4312,14,2161,1,1439,1),
  (4313,13,2161,1,1439,1), (4314,12,2161,1,1439,1)
]

private def c12_16_w3_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (4179,16,523,1,419,1,127,1), (4180,16,523,1,419,1,127,1)
]

private lemma c12_16_ok_6 :
    checkChunk 12 16 c12_16_lad_6 c12_16_w2_6 c12_16_w3_6 = true := by
  decide

private lemma c12_16_6 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 4027 ≤ m) (hhi : m < 4373) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_6 hkLo hkHi hlo hhi hnm

private def c12_16_lad_7 : List (ℕ × ℕ) :=
[
  (4373,1), (4391,1), (4397,1), (4409,1), (4421,1), (4423,1), (4441,1), (4451,1), (4463,1), (4481,1),
  (4493,1), (4507,1), (4519,1), (4523,1), (4547,1), (4549,1), (4561,1), (4567,1), (4583,1), (4591,1),
  (4603,1), (4621,1), (4637,1), (4649,1), (4657,1), (4663,1), (4673,1), (4679,1), (4691,1), (4703,1),
  (4721,1), (4733,1)
]

private def c12_16_w2_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (4373,16,3,7,1459,1), (4374,16,1459,1,877,1), (4375,15,1459,1,877,1), (4376,14,1459,1,1097,1),
  (4377,13,1097,1,877,1), (4378,12,1097,1,877,1), (4423,16,2213,1,887,1), (4424,16,2213,1,887,1),
  (4425,15,2213,1,887,1), (4426,14,1109,1,887,1), (4427,13,1109,1,887,1), (4428,12,1109,1,887,1),
  (4463,16,2237,1,1489,1), (4464,16,2237,1,1489,1), (4465,15,2237,1,1489,1), (4466,14,2239,1,1489,1),
  (4467,13,2239,1,1493,1), (4468,12,2239,1,1493,1), (4493,13,2251,1,1499,1), (4494,12,2251,1,1499,1),
  (4523,16,2267,1,1511,1), (4524,16,2267,1,1511,1), (4525,16,2267,1,1511,1), (4526,16,2269,1,1511,1),
  (4527,16,2269,1,1511,1), (4528,16,2269,1,1511,1), (4529,16,2269,1,1511,1), (4530,16,2269,1,1511,1),
  (4531,15,2269,1,1511,1), (4532,14,2269,1,1511,1), (4533,13,2269,1,907,1), (4534,12,2273,1,907,1),
  (4567,15,2287,1,1523,1), (4568,14,2287,1,1523,1), (4569,13,2287,1,653,1), (4570,12,2287,1,653,1),
  (4603,16,1153,1,659,1), (4604,16,1153,1,659,1), (4605,15,1153,1,659,1), (4606,14,2309,1,659,1),
  (4607,13,2309,1,659,1), (4608,12,2309,1,659,1), (4621,15,2311,1,1543,1), (4622,14,1543,1,661,1),
  (4623,13,1543,1,661,1), (4624,12,1543,1,661,1), (4703,16,2357,1,1571,1), (4704,16,2357,1,1571,1),
  (4705,15,2357,1,1571,1), (4706,14,2357,1,1571,1), (4707,13,2357,1,1571,1), (4708,12,2357,1,1571,1)
]

private lemma c12_16_ok_7 :
    checkChunk 12 16 c12_16_lad_7 c12_16_w2_7 [] = true := by
  decide

private lemma c12_16_7 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 4373 ≤ m) (hhi : m < 4733) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_7 hkLo hkHi hlo hhi hnm

private def c12_16_lad_8 : List (ℕ × ℕ) :=
[
  (4733,1), (4751,1), (4759,1), (4783,1), (4793,1), (4801,1), (4813,1), (4817,1), (4831,1), (4861,1),
  (4871,1), (4877,1), (4889,1), (4903,1), (17,3), (4919,1), (4931,1), (4943,1), (4951,1), (4957,1),
  (4969,1), (4973,1), (4987,1), (4999,1), (5011,1), (5023,1), (5039,1), (5051,1), (5059,1), (5077,1),
  (5087,1), (5099,1), (5107,1), (5119,1)
]

private def c12_16_w2_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (4733,16,2371,1,1579,1), (4734,16,2371,1,1579,1), (4735,15,2371,1,1579,1), (4736,14,2371,1,1579,1),
  (4737,13,2371,1,1583,1), (4738,12,2371,1,1583,1), (4759,16,2383,1,953,1), (4760,16,2383,1,953,1),
  (4761,16,2383,1,953,1), (4762,16,2383,1,953,1), (4763,16,2383,1,953,1), (4764,16,2383,1,953,1),
  (4765,16,2383,1,367,1), (4766,16,2389,1,367,1), (4767,15,2389,1,367,1), (4768,14,2389,1,367,1),
  (4769,13,2389,1,683,1), (4770,12,2389,1,683,1), (4817,13,2411,1,1609,1), (4818,12,2411,1,1609,1),
  (4831,16,2417,1,1613,1), (4832,16,2417,1,1613,1), (4833,16,2417,1,1613,1), (4834,16,2423,1,1613,1),
  (4835,16,2423,1,1613,1), (4836,16,2423,1,1613,1), (4837,16,2423,1,1613,1), (4838,16,2423,1,1613,1),
  (4839,16,2423,1,373,1), (4840,16,2423,1,373,1), (4841,16,2423,1,373,1), (4842,16,2423,1,373,1),
  (4843,16,2423,1,971,1), (4844,16,2423,1,971,1), (4845,15,2423,1,1619,1), (4846,14,1619,1,1213,1),
  (4847,13,1619,1,1213,1), (4848,12,1619,1,1213,1), (4889,13,2447,1,233,1), (4890,12,2447,1,233,1),
  (4973,13,997,1,829,1), (4974,12,997,1,383,1), (5023,15,839,1,719,1), (5024,14,1259,1,719,1),
  (5025,13,1259,1,719,1), (5026,12,1259,1,719,1), (5059,16,2531,1,1013,1), (5060,16,2531,1,1013,1),
  (5061,15,2531,1,1013,1), (5062,14,1013,1,563,1), (5063,13,1013,1,563,1), (5064,12,1013,1,563,1)
]

private lemma c12_16_ok_8 :
    checkChunk 12 16 c12_16_lad_8 c12_16_w2_8 [] = true := by
  decide

private lemma c12_16_8 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 4733 ≤ m) (hhi : m < 5119) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_8 hkLo hkHi hlo hhi hnm

private def c12_16_lad_9 : List (ℕ × ℕ) :=
[
  (5119,1), (5147,1), (5153,1), (5167,1), (5179,1), (5189,1), (5197,1), (5209,1), (5227,1), (5237,1),
  (5261,1), (5273,1), (5281,1), (5297,1), (5309,1), (5323,1), (5333,1), (5347,1), (5351,1)
]

private def c12_16_w2_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (5119,16,1709,1,2,10), (5120,16,1709,1,1283,1), (5121,16,1709,1,1283,1), (5122,16,1709,1,1283,1),
  (5123,16,1709,1,1283,1), (5124,16,1709,1,1283,1), (5125,16,1709,1,1283,1), (5126,16,1709,1,1283,1),
  (5127,16,1283,1,733,1), (5128,16,1283,1,733,1), (5129,16,1283,1,733,1), (5130,16,1283,1,733,1),
  (5131,15,1283,1,571,1), (5132,14,857,1,467,1), (5133,13,857,1,467,1), (5134,12,857,1,467,1),
  (5153,13,2579,1,1721,1), (5154,12,2579,1,1721,1), (5209,16,2609,1,401,1), (5210,16,2609,1,401,1),
  (5211,15,2609,1,1741,1), (5212,14,2609,1,1741,1), (5213,13,2609,1,1741,1), (5214,12,2609,1,1741,1),
  (5237,16,2621,1,1747,1), (5238,16,2621,1,1747,1), (5239,16,2621,1,1747,1), (5240,16,2621,1,1747,1),
  (5241,16,2621,1,1049,1), (5242,16,1049,1,181,1), (5243,16,1051,1,181,1), (5244,16,1051,1,181,1),
  (5245,15,1051,1,751,1), (5246,14,1051,1,751,1), (5247,13,1753,1,1051,1), (5248,12,1753,1,1051,1),
  (5281,15,1321,1,587,1), (5282,14,2647,1,587,1), (5283,13,2647,1,353,1), (5284,12,2647,1,353,1),
  (5309,13,2659,1,1063,1), (5310,12,2659,1,1063,1), (5333,13,2671,1,1069,1), (5334,12,2671,1,1069,1)
]

private lemma c12_16_ok_9 :
    checkChunk 12 16 c12_16_lad_9 c12_16_w2_9 [] = true := by
  decide

private lemma c12_16_9 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 5119 ≤ m) (hhi : m < 5351) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_9 hkLo hkHi hlo hhi hnm

private def c12_16_lad_10 : List (ℕ × ℕ) :=
[
  (5351,1), (5381,1), (5393,1), (5399,1), (5407,1), (5419,1), (5431,1), (5443,1), (5449,1), (5471,1),
  (5483,1), (5501,1), (5507,1), (5519,1), (5531,1), (5557,1), (5569,1), (5581,1), (5591,1)
]

private def c12_16_w2_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (5351,16,2677,1,1787,1), (5352,16,2677,1,1787,1), (5353,16,2677,1,1787,1), (5354,16,2683,1,1787,1),
  (5355,16,2683,1,1789,1), (5356,16,2683,1,1789,1), (5357,16,2683,1,1789,1), (5358,16,2683,1,1789,1),
  (5359,16,2683,1,1789,1), (5360,16,2683,1,1789,1), (5361,16,2683,1,1789,1), (5362,16,2687,1,1789,1),
  (5363,16,2687,1,1789,1), (5364,16,2687,1,1789,1), (5365,15,2687,1,1789,1), (5366,14,2689,1,1789,1),
  (5367,13,2689,1,283,1), (5368,12,2689,1,283,1), (5449,16,2729,1,1091,1), (5450,16,2731,1,1091,1),
  (5451,16,2731,1,1091,1), (5452,16,2731,1,1091,1), (5453,16,2731,1,1093,1), (5454,16,2731,1,1093,1),
  (5455,15,2731,1,1093,1), (5456,14,2731,1,1093,1), (5457,13,2731,1,1823,1), (5458,12,2731,1,1823,1),
  (5483,16,1831,1,1373,1), (5484,16,1831,1,1373,1), (5485,15,1831,1,1373,1), (5486,14,2749,1,1831,1),
  (5487,13,2749,1,1831,1), (5488,12,2749,1,1831,1), (5531,16,2767,1,1847,1), (5532,16,2767,1,1847,1),
  (5533,16,2767,1,1847,1), (5534,16,1847,1,1109,1), (5535,16,43,2,1109,1), (5536,16,43,2,1109,1),
  (5537,16,43,2,1109,1), (5538,16,43,2,1109,1), (5539,16,43,2,1109,1), (5540,16,43,2,1109,1),
  (5541,15,43,2,1109,1), (5542,14,2777,1,43,2), (5543,13,2777,1,43,2), (5544,12,2777,1,43,2)
]

private lemma c12_16_ok_10 :
    checkChunk 12 16 c12_16_lad_10 c12_16_w2_10 [] = true := by
  decide

private lemma c12_16_10 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 5351 ≤ m) (hhi : m < 5591) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_10 hkLo hkHi hlo hhi hnm

private def c12_16_lad_11 : List (ℕ × ℕ) :=
[
  (5591,1), (5623,1), (5639,1), (5651,1), (5659,1), (5669,1), (5683,1), (5693,1), (5701,1), (5711,1),
  (5717,1), (5737,1), (5749,1), (5779,1), (5791,1), (5801,1), (5813,1), (5821,1), (5827,1), (5839,1),
  (5851,1), (5861,1), (5869,1), (5881,1)
]

private def c12_16_w2_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (5591,16,2801,1,1867,1), (5592,16,2801,1,1867,1), (5593,16,2801,1,1867,1), (5594,16,2803,1,1867,1),
  (5595,16,2803,1,1867,1), (5596,16,2803,1,1867,1), (5597,16,2803,1,1867,1), (5598,16,2803,1,1867,1),
  (5599,16,2803,1,1867,1), (5600,16,2803,1,1867,1), (5601,16,2803,1,1871,1), (5602,16,2803,1,1871,1),
  (5603,16,2803,1,1871,1), (5604,16,2803,1,1871,1), (5605,16,2803,1,1871,1), (5606,16,53,2,1871,1),
  (5607,15,53,2,1873,1), (5608,14,53,2,1873,1), (5609,13,53,2,1873,1), (5610,12,53,2,1873,1),
  (5623,15,1877,1,563,1), (5624,14,1877,1,1409,1), (5625,13,1879,1,1409,1), (5626,12,2819,1,1879,1),
  (5669,13,2837,1,811,1), (5670,12,2837,1,811,1), (5717,16,2861,1,1907,1), (5718,16,2861,1,1907,1),
  (5719,16,2861,1,1907,1), (5720,16,2861,1,1907,1), (5721,15,2861,1,521,1), (5722,14,1433,1,521,1),
  (5723,13,1433,1,521,1), (5724,12,1433,1,521,1), (5749,16,2879,1,1151,1), (5750,16,2879,1,1151,1),
  (5751,16,2879,1,1151,1), (5752,16,2879,1,1151,1), (5753,16,2879,1,1153,1), (5754,16,2879,1,1153,1),
  (5755,16,2879,1,1153,1), (5756,16,2879,1,1153,1), (5757,16,2879,1,1153,1), (5758,16,1153,1,31,2),
  (5759,16,1153,1,31,2), (5760,16,1153,1,31,2), (5761,16,1153,1,31,2), (5762,16,2887,1,1153,1),
  (5763,15,2887,1,1153,1), (5764,14,2887,1,1153,1), (5765,13,2887,1,641,1), (5766,12,2887,1,641,1)
]

private lemma c12_16_ok_11 :
    checkChunk 12 16 c12_16_lad_11 c12_16_w2_11 [] = true := by
  decide

private lemma c12_16_11 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 5591 ≤ m) (hhi : m < 5881) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_11 hkLo hkHi hlo hhi hnm

private def c12_16_lad_12 : List (ℕ × ℕ) :=
[
  (5881,1), (5897,1), (5903,1), (5923,1), (5927,1), (5939,1), (5953,1), (5981,1), (5987,1), (6007,1),
  (6011,1), (6029,1), (6037,1), (6047,1), (6053,1), (6067,1), (6079,1), (6091,1), (6101,1), (6113,1),
  (6121,1), (6133,1), (6143,1), (6151,1), (6163,1), (6173,1)
]

private def c12_16_w2_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (5881,15,1471,1,29,2), (5882,14,1471,1,29,2), (5883,13,1471,1,29,2), (5884,12,29,2,491,1),
  (5903,16,2957,1,1181,1), (5904,16,2957,1,1181,1), (5905,16,2957,1,311,1), (5906,16,2957,1,311,1),
  (5907,15,2957,1,1973,1), (5908,14,2957,1,1973,1), (5909,13,2957,1,1973,1), (5910,12,2957,1,1973,1),
  (5939,13,2971,1,661,1), (5940,12,2971,1,661,1), (5953,16,1987,1,1489,1), (5954,16,1987,1,1489,1),
  (5955,16,1987,1,1489,1), (5956,16,1987,1,1193,1), (5957,16,1987,1,1193,1), (5958,16,1987,1,1193,1),
  (5959,16,1987,1,1193,1), (5960,16,1987,1,1493,1), (5961,16,1493,1,1193,1), (5962,16,1493,1,1193,1),
  (5963,16,1493,1,1193,1), (5964,16,1493,1,1193,1), (5965,15,1493,1,853,1), (5966,14,1493,1,853,1),
  (5967,13,1993,1,1493,1), (5968,12,1993,1,1493,1), (5987,16,2999,1,1999,1), (5988,16,2999,1,1999,1),
  (5989,16,2999,1,1999,1), (5990,16,3001,1,1999,1), (5991,15,3001,1,1999,1), (5992,14,3001,1,1999,1),
  (5993,13,3001,1,1999,1), (5994,12,3001,1,1999,1), (6011,16,3011,1,859,1), (6012,16,3011,1,859,1),
  (6013,15,3011,1,547,1), (6014,14,3011,1,547,1), (6015,13,3011,1,547,1), (6016,12,3011,1,547,1),
  (6053,13,1213,1,1009,1), (6054,12,1213,1,757,1)
]

private lemma c12_16_ok_12 :
    checkChunk 12 16 c12_16_lad_12 c12_16_w2_12 [] = true := by
  decide

private lemma c12_16_12 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 5881 ≤ m) (hhi : m < 6173) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_12 hkLo hkHi hlo hhi hnm

private def c12_16_lad_13 : List (ℕ × ℕ) :=
[
  (6173,1), (6197,1), (6203,1), (6211,1), (6221,1), (6229,1), (79,2), (6247,1), (6257,1), (6269,1),
  (6277,1), (6287,1), (6299,1), (6311,1), (6323,1), (6329,1), (6337,1), (6343,1), (6353,1), (6361,1),
  (6373,1), (6379,1), (6389,1), (6397,1), (6421,1), (6427,1), (6449,1), (6451,1), (6469,1), (6481,1),
  (6491,1)
]

private def c12_16_w2_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (6173,16,3089,1,1237,1), (6174,16,3089,1,1237,1), (6175,16,3089,1,1237,1), (6176,16,3089,1,1237,1),
  (6177,16,3089,1,2063,1), (6178,16,2063,1,1237,1), (6179,16,2063,1,1237,1), (6180,16,2063,1,1237,1),
  (6181,15,2063,1,1237,1), (6182,14,2063,1,1237,1), (6183,13,2063,1,1237,1), (6184,12,2063,1,1549,1),
  (6397,16,3203,1,337,1), (6398,16,3203,1,337,1), (6399,16,3203,1,2137,1), (6400,16,3203,1,2137,1),
  (6401,16,3203,1,2137,1), (6402,16,3203,1,2137,1), (6403,16,3203,1,2137,1), (6404,16,3203,1,2137,1),
  (6405,15,3203,1,2137,1), (6406,14,3209,1,2137,1), (6407,13,3209,1,2137,1), (6408,12,3209,1,2137,1),
  (6427,16,3217,1,2143,1), (6428,16,3217,1,2143,1), (6429,16,3217,1,919,1), (6430,16,3221,1,919,1),
  (6431,16,3221,1,919,1), (6432,16,3221,1,919,1), (6433,15,3221,1,1289,1), (6434,14,3221,1,1289,1),
  (6435,13,3221,1,1289,1), (6436,12,3221,1,1289,1), (6451,16,3229,1,2153,1), (6452,16,3229,1,2153,1),
  (6453,15,3229,1,2153,1), (6454,14,3229,1,2153,1), (6455,13,3229,1,2153,1), (6456,12,3229,1,2153,1)
]

private lemma c12_16_ok_13 :
    checkChunk 12 16 c12_16_lad_13 c12_16_w2_13 [] = true := by
  decide

private lemma c12_16_13 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 6173 ≤ m) (hhi : m < 6491) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_13 hkLo hkHi hlo hhi hnm

private def c12_16_lad_14 : List (ℕ × ℕ) :=
[
  (6491,1), (6521,1), (6529,1), (6547,1), (6553,1), (6563,1), (6571,1), (6581,1), (6599,1), (6607,1),
  (6619,1), (6637,1), (6653,1), (6661,1), (6673,1), (6679,1), (6691,1), (6703,1), (6709,1), (6719,1),
  (6733,1), (6737,1), (6761,1), (6763,1)
]

private def c12_16_w2_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (6491,16,3251,1,929,1), (6492,16,3251,1,929,1), (6493,16,3251,1,1301,1), (6494,16,3253,1,1301,1),
  (6495,16,3253,1,1301,1), (6496,16,3253,1,1301,1), (6497,16,3253,1,1301,1), (6498,16,3253,1,1301,1),
  (6499,16,3253,1,1301,1), (6500,16,3253,1,1301,1), (6501,16,3253,1,1301,1), (6502,16,3257,1,1301,1),
  (6503,16,3257,1,1303,1), (6504,16,3257,1,1303,1), (6505,15,3257,1,1303,1), (6506,14,3259,1,1303,1),
  (6507,13,3259,1,1303,1), (6508,12,3259,1,1303,1), (6529,16,2179,1,1307,1), (6530,16,3271,1,2179,1),
  (6531,15,3271,1,2179,1), (6532,14,3271,1,2179,1), (6533,13,3271,1,2179,1), (6534,12,3271,1,2179,1),
  (6581,16,13,3,941,1), (6582,16,13,3,941,1), (6583,15,13,3,1319,1), (6584,14,13,3,1319,1),
  (6585,13,13,3,1319,1), (6586,12,3299,1,13,3), (6619,16,3313,1,47,2), (6620,16,3313,1,47,2),
  (6621,15,3313,1,47,2), (6622,14,3313,1,47,2), (6623,13,3313,1,47,2), (6624,12,3313,1,47,2),
  (6637,15,3323,1,2213,1), (6638,14,3323,1,2213,1), (6639,13,3323,1,739,1), (6640,12,3323,1,739,1),
  (6719,13,3361,1,2243,1), (6720,12,3361,1,2243,1), (6737,16,3373,1,613,1), (6738,16,3373,1,613,1),
  (6739,16,3373,1,613,1), (6740,16,3373,1,613,1), (6741,16,3373,1,2251,1), (6742,16,3373,1,2251,1),
  (6743,16,3373,1,2251,1), (6744,16,3373,1,2251,1), (6745,15,3373,1,2251,1), (6746,14,2251,1,397,1),
  (6747,13,2251,1,397,1), (6748,12,2251,1,397,1)
]

private lemma c12_16_ok_14 :
    checkChunk 12 16 c12_16_lad_14 c12_16_w2_14 [] = true := by
  decide

private lemma c12_16_14 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 6491 ≤ m) (hhi : m < 6763) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_14 hkLo hkHi hlo hhi hnm

private def c12_16_lad_15 : List (ℕ × ℕ) :=
[
  (6763,1), (6779,1), (6791,1), (6803,1), (6823,1), (6833,1), (6841,1), (6857,1), (6869,1), (6871,1),
  (6883,1), (83,2), (6899,1), (6911,1), (6917,1), (6947,1), (6959,1), (6971,1), (6983,1), (6991,1),
  (7001,1), (7013,1), (7019,1), (7027,1), (7039,1), (7043,1), (7057,1), (7069,1), (7079,1), (7103,1),
  (7109,1), (7121,1), (7129,1)
]

private def c12_16_w2_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (6763,15,1693,1,967,1), (6764,14,1693,1,967,1), (6765,13,1693,1,967,1), (6766,12,3389,1,967,1),
  (6803,16,3407,1,2269,1), (6804,16,3407,1,2269,1), (6805,16,3407,1,2269,1), (6806,16,3407,1,2269,1),
  (6807,15,3407,1,2273,1), (6808,14,3407,1,2273,1), (6809,13,3407,1,2273,1), (6810,12,3407,1,2273,1),
  (6841,15,2281,1,37,2), (6842,14,2281,1,37,2), (6843,13,37,2,761,1), (6844,12,37,2,857,1),
  (6917,16,3463,1,2309,1), (6918,16,3463,1,2309,1), (6919,16,3463,1,2309,1), (6920,16,3463,1,2309,1),
  (6921,16,3463,1,2311,1), (6922,16,3467,1,2311,1), (6923,16,3467,1,2311,1), (6924,16,3467,1,2311,1),
  (6925,16,3467,1,2311,1), (6926,16,3469,1,2311,1), (6927,16,3469,1,2311,1), (6928,16,3469,1,2311,1),
  (6929,16,3469,1,2311,1), (6930,16,3469,1,2311,1), (6931,15,3469,1,2311,1), (6932,14,3469,1,2311,1),
  (6933,13,3469,1,991,1), (6934,12,3469,1,991,1), (7043,13,3527,1,2351,1), (7044,12,3527,1,2351,1),
  (7079,16,3541,1,1013,1), (7080,16,3541,1,1013,1), (7081,16,3541,1,1013,1), (7082,16,3547,1,1013,1),
  (7083,16,3547,1,1013,1), (7084,16,3547,1,1013,1), (7085,16,3547,1,1013,1), (7086,16,3547,1,1013,1),
  (7087,15,3547,1,1013,1), (7088,14,3547,1,1013,1), (7089,13,3547,1,1013,1), (7090,12,3547,1,1013,1)
]

private lemma c12_16_ok_15 :
    checkChunk 12 16 c12_16_lad_15 c12_16_w2_15 [] = true := by
  decide

private lemma c12_16_15 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 6763 ≤ m) (hhi : m < 7129) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_15 hkLo hkHi hlo hhi hnm

private def c12_16_lad_16 : List (ℕ × ℕ) :=
[
  (7129,1), (7151,1), (7159,1), (7177,1), (7187,1), (7193,1), (7207,1), (7219,1), (7229,1), (7237,1),
  (7247,1), (7253,1), (7283,1), (7297,1), (7309,1), (7321,1), (7333,1), (7349,1), (7351,1), (7369,1)
]

private def c12_16_w2_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (7129,16,2377,1,1783,1), (7130,16,3571,1,2377,1), (7131,16,3571,1,2381,1), (7132,16,3571,1,2381,1),
  (7133,16,3571,1,2381,1), (7134,16,3571,1,2381,1), (7135,15,3571,1,2381,1), (7136,14,3571,1,2381,1),
  (7137,13,3571,1,2383,1), (7138,12,3571,1,2383,1), (7159,16,3583,1,2389,1), (7160,16,3583,1,2389,1),
  (7161,15,3583,1,2389,1), (7162,14,3583,1,2389,1), (7163,13,3583,1,2389,1), (7164,12,3583,1,2389,1),
  (7193,13,7,4,1801,1), (7194,12,7,4,1801,1), (7253,16,3631,1,1453,1), (7254,16,3631,1,1453,1),
  (7255,16,3631,1,1453,1), (7256,16,3631,1,1453,1), (7257,16,3631,1,2423,1), (7258,16,3631,1,2423,1),
  (7259,16,3631,1,2423,1), (7260,16,3631,1,2423,1), (7261,16,3631,1,2423,1), (7262,16,3637,1,2423,1),
  (7263,16,3637,1,2423,1), (7264,16,3637,1,2423,1), (7265,16,3637,1,2423,1), (7266,16,3637,1,2423,1),
  (7267,15,3637,1,2423,1), (7268,14,3637,1,2423,1), (7269,13,3637,1,1039,1), (7270,12,3637,1,1039,1),
  (7283,13,3643,1,1459,1), (7284,12,3643,1,1459,1), (7333,15,3671,1,2447,1), (7334,14,3673,1,2447,1),
  (7335,13,3673,1,2447,1), (7336,12,3673,1,2447,1), (7351,16,3677,1,1471,1), (7352,16,3677,1,1471,1),
  (7353,15,3677,1,1471,1), (7354,14,1471,1,1051,1), (7355,13,1051,1,613,1), (7356,12,1051,1,491,1)
]

private lemma c12_16_ok_16 :
    checkChunk 12 16 c12_16_lad_16 c12_16_w2_16 [] = true := by
  decide

private lemma c12_16_16 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 7129 ≤ m) (hhi : m < 7369) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_16 hkLo hkHi hlo hhi hnm

private def c12_16_lad_17 : List (ℕ × ℕ) :=
[
  (7369,1), (7393,1), (7411,1), (7417,1), (7433,1), (7451,1), (7459,1), (7477,1), (7489,1), (7499,1),
  (7507,1), (7517,1), (7529,1), (7541,1), (7549,1), (7561,1), (7573,1), (7583,1), (7591,1), (7603,1),
  (7607,1), (7621,1), (7639,1), (7649,1), (7669,1), (7681,1), (7691,1), (7703,1), (7717,1), (7727,1),
  (7741,1), (7753,1), (7759,1)
]

private def c12_16_w2_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (7369,16,2459,1,461,1), (7370,16,3691,1,2459,1), (7371,16,3691,1,2459,1), (7372,16,3691,1,2459,1),
  (7373,16,3691,1,2459,1), (7374,16,3691,1,2459,1), (7375,16,3691,1,2459,1), (7376,16,3691,1,2459,1),
  (7377,15,3691,1,821,1), (7378,14,3691,1,821,1), (7379,13,3691,1,821,1), (7380,12,3691,1,821,1),
  (7393,16,3701,1,2467,1), (7394,16,3701,1,2467,1), (7395,15,3701,1,2467,1), (7396,14,3701,1,2467,1),
  (7397,13,3701,1,2467,1), (7398,12,3701,1,2467,1), (7417,15,3709,1,2473,1), (7418,14,2473,1,1061,1),
  (7419,13,2477,1,1061,1), (7420,12,2477,1,1061,1), (7433,16,61,2,1489,1), (7434,16,61,2,1489,1),
  (7435,15,61,2,1489,1), (7436,14,61,2,1489,1), (7437,13,61,2,1489,1), (7438,12,61,2,1489,1),
  (7459,16,3733,1,1493,1), (7460,16,3733,1,1493,1), (7461,15,3733,1,1493,1), (7462,14,3733,1,1493,1),
  (7463,13,3733,1,1493,1), (7464,12,3733,1,1493,1), (7607,13,2539,1,1523,1), (7608,12,2539,1,1523,1),
  (7621,16,2543,1,1907,1), (7622,16,2543,1,1907,1), (7623,15,2543,1,1907,1), (7624,14,2543,1,1907,1),
  (7625,13,2543,1,1907,1), (7626,12,2543,1,1907,1), (7649,16,2551,1,1913,1), (7650,16,2551,1,1913,1),
  (7651,16,2551,1,1913,1), (7652,16,2551,1,1531,1), (7653,15,1531,1,1277,1), (7654,14,3833,1,1531,1),
  (7655,13,3833,1,163,1), (7656,12,3833,1,163,1), (7703,13,3853,1,1543,1), (7704,12,3853,1,1543,1),
  (7727,13,2579,1,1933,1), (7728,12,2579,1,1933,1)
]

private lemma c12_16_ok_17 :
    checkChunk 12 16 c12_16_lad_17 c12_16_w2_17 [] = true := by
  decide

private lemma c12_16_17 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 7369 ≤ m) (hhi : m < 7759) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_17 hkLo hkHi hlo hhi hnm

private def c12_16_lad_18 : List (ℕ × ℕ) :=
[
  (7759,1), (7789,1), (7793,1), (7817,1), (7829,1), (7841,1), (7853,1), (7867,1), (7879,1), (7883,1),
  (7901,1), (7907,1), (7919,1), (7927,1), (7937,1), (7949,1), (7951,1), (7963,1)
]

private def c12_16_w2_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (7759,16,3881,1,1553,1), (7760,16,3881,1,1553,1), (7761,16,3881,1,2591,1), (7762,16,2591,1,1553,1),
  (7763,16,2591,1,1553,1), (7764,16,2591,1,1553,1), (7765,16,2591,1,971,1), (7766,16,3889,1,2591,1),
  (7767,16,3889,1,2593,1), (7768,16,3889,1,2593,1), (7769,16,3889,1,2593,1), (7770,16,3889,1,2593,1),
  (7771,16,3889,1,2593,1), (7772,16,3889,1,2593,1), (7773,15,3889,1,2593,1), (7774,14,3889,1,2593,1),
  (7775,13,3889,1,2593,1), (7776,12,3889,1,2593,1), (7793,16,1951,1,1559,1), (7794,16,1951,1,1559,1),
  (7795,16,1951,1,709,1), (7796,16,1951,1,709,1), (7797,16,1951,1,709,1), (7798,16,1951,1,709,1),
  (7799,16,1951,1,17,2), (7800,16,1951,1,17,2), (7801,15,1951,1,601,1), (7802,14,3907,1,601,1),
  (7803,13,3907,1,601,1), (7804,12,3907,1,601,1), (7853,13,3931,1,2621,1), (7854,12,3931,1,2621,1),
  (7883,16,3947,1,1579,1), (7884,16,3947,1,1579,1), (7885,15,3947,1,1579,1), (7886,14,3947,1,1579,1),
  (7887,13,3947,1,2633,1), (7888,12,3947,1,2633,1)
]

private lemma c12_16_ok_18 :
    checkChunk 12 16 c12_16_lad_18 c12_16_w2_18 [] = true := by
  decide

private lemma c12_16_18 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 7759 ≤ m) (hhi : m < 7963) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_18 hkLo hkHi hlo hhi hnm

private def c12_16_lad_19 : List (ℕ × ℕ) :=
[
  (7963,1), (7993,1), (8009,1), (8017,1), (8039,1), (8053,1), (8059,1), (8069,1), (8081,1), (8093,1),
  (8101,1), (8111,1), (8123,1), (8147,1), (8161,1), (8171,1), (8179,1), (8191,1), (2,13), (8209,1),
  (8221,1), (8233,1), (8243,1)
]

private def c12_16_w2_19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (7963,16,2657,1,1993,1), (7964,16,2657,1,1993,1), (7965,16,2659,1,1993,1), (7966,16,3989,1,2659,1),
  (7967,16,3989,1,2659,1), (7968,16,3989,1,2659,1), (7969,16,3989,1,2659,1), (7970,16,3989,1,2659,1),
  (7971,16,3989,1,2659,1), (7972,16,3989,1,2659,1), (7973,16,3989,1,2659,1), (7974,16,3989,1,2659,1),
  (7975,16,3989,1,2659,1), (7976,16,3989,1,2659,1), (7977,15,3989,1,2663,1), (7978,14,2663,1,1997,1),
  (7979,13,2663,1,1997,1), (7980,12,2663,1,1997,1), (7993,15,4001,1,1601,1), (7994,14,4003,1,1601,1),
  (7995,13,4003,1,1601,1), (7996,12,4003,1,1601,1), (8017,16,4013,1,3,6), (8018,16,4013,1,3,6),
  (8019,16,4013,1,2677,1), (8020,16,4013,1,2677,1), (8021,16,4013,1,2677,1), (8022,16,4013,1,2677,1),
  (8023,15,4013,1,2677,1), (8024,14,4013,1,2677,1), (8025,13,4013,1,2677,1), (8026,12,4019,1,2677,1),
  (8039,13,4021,1,2683,1), (8040,12,4021,1,2683,1), (8123,16,2711,1,1627,1), (8124,16,2711,1,1627,1),
  (8125,16,2711,1,1627,1), (8126,16,2711,1,1627,1), (8127,16,2713,1,1627,1), (8128,16,2713,1,1627,1),
  (8129,16,2713,1,1627,1), (8130,16,2713,1,1627,1), (8131,15,2713,1,1627,1), (8132,14,2713,1,1627,1),
  (8133,13,2713,1,1627,1), (8134,12,4073,1,2713,1), (8147,13,4079,1,2719,1), (8148,12,4079,1,2719,1),
  (8192,16,4099,1,2731,1), (8193,15,4099,1,1171,1), (8194,14,4099,1,1171,1), (8195,13,4099,1,1171,1),
  (8196,12,4099,1,1171,1)
]

private lemma c12_16_ok_19 :
    checkChunk 12 16 c12_16_lad_19 c12_16_w2_19 [] = true := by
  decide

private lemma c12_16_19 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 7963 ≤ m) (hhi : m < 8243) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_19 hkLo hkHi hlo hhi hnm

private def c12_16_lad_20 : List (ℕ × ℕ) :=
[
  (8243,1), (8263,1), (8273,1), (8287,1), (8297,1), (8311,1), (8317,1), (8329,1), (8353,1), (8363,1),
  (8369,1), (8377,1), (8389,1), (8419,1), (8431,1), (8443,1), (8447,1), (8461,1), (8467,1)
]

private def c12_16_w2_20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (8243,16,4127,1,2749,1), (8244,16,4127,1,2749,1), (8245,16,4127,1,2749,1), (8246,16,4129,1,2749,1),
  (8247,15,4129,1,2753,1), (8248,14,4129,1,2753,1), (8249,13,4129,1,2753,1), (8250,12,4129,1,2753,1),
  (8273,13,4139,1,1657,1), (8274,12,4139,1,1657,1), (8297,13,4153,1,2767,1), (8298,12,4153,1,2767,1),
  (8329,16,2777,1,2083,1), (8330,16,2777,1,2083,1), (8331,16,2083,1,1667,1), (8332,16,1667,1,641,1),
  (8333,16,1669,1,521,1), (8334,16,1669,1,521,1), (8335,16,1669,1,521,1), (8336,16,2087,1,1669,1),
  (8337,15,2087,1,1669,1), (8338,14,2087,1,1669,1), (8339,13,2087,1,1669,1), (8340,12,2087,1,1669,1),
  (8389,16,2797,1,2099,1), (8390,16,4201,1,2797,1), (8391,16,4201,1,2801,1), (8392,16,4201,1,2801,1),
  (8393,16,4201,1,2801,1), (8394,16,4201,1,2801,1), (8395,16,4201,1,2801,1), (8396,16,4201,1,2801,1),
  (8397,16,4201,1,2803,1), (8398,16,4201,1,2803,1), (8399,16,4201,1,2803,1), (8400,16,4201,1,2803,1),
  (8401,16,4201,1,2803,1), (8402,16,2803,1,41,2), (8403,15,2803,1,41,2), (8404,14,2803,1,41,2),
  (8405,13,2803,1,1201,1), (8406,12,2803,1,1201,1), (8447,13,4229,1,2819,1), (8448,12,4229,1,2819,1)
]

private lemma c12_16_ok_20 :
    checkChunk 12 16 c12_16_lad_20 c12_16_w2_20 [] = true := by
  decide

private lemma c12_16_20 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 8243 ≤ m) (hhi : m < 8467) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_20 hkLo hkHi hlo hhi hnm

private def c12_16_lad_21 : List (ℕ × ℕ) :=
[
  (8467,1), (8501,1), (8513,1), (8521,1), (8527,1), (8539,1), (8543,1), (8563,1), (8573,1), (8581,1),
  (8597,1), (8609,1), (8623,1), (8629,1), (8641,1), (8647,1), (8663,1), (8669,1), (8681,1), (8693,1),
  (8699,1), (8707,1), (8719,1), (8731,1), (8741,1), (8753,1), (8761,1), (8779,1), (8783,1), (8803,1),
  (8807,1), (8819,1), (8831,1), (8839,1), (8849,1), (8861,1), (8867,1)
]

private def c12_16_w2_21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (8467,16,941,1,229,1), (8468,16,941,1,229,1), (8470,16,4241,1,257,1), (8471,16,4241,1,499,1),
  (8472,16,4241,1,499,1), (8473,16,4241,1,1697,1), (8474,16,4243,1,1697,1), (8475,16,4243,1,1697,1),
  (8476,16,4243,1,1697,1), (8477,16,4243,1,1697,1), (8478,16,4243,1,1697,1), (8479,16,4243,1,1697,1),
  (8480,16,4243,1,1697,1), (8481,16,4243,1,1697,1), (8482,16,4243,1,1697,1), (8483,16,4243,1,1699,1),
  (8484,16,4243,1,1699,1), (8485,15,4243,1,1699,1), (8486,14,1699,1,1213,1), (8487,13,2833,1,1699,1),
  (8488,12,2833,1,1699,1), (8543,16,4273,1,2851,1), (8544,16,4273,1,2851,1), (8545,16,4273,1,2851,1),
  (8546,16,2851,1,2137,1), (8547,15,2851,1,2137,1), (8548,14,2851,1,1069,1), (8549,13,2851,1,1223,1),
  (8550,12,2851,1,1223,1), (8581,15,2861,1,859,1), (8582,14,4297,1,2861,1), (8583,13,4297,1,661,1),
  (8584,12,4297,1,661,1), (8609,13,2153,1,1723,1), (8610,12,2153,1,1723,1), (8647,15,4327,1,1237,1),
  (8648,14,4327,1,1237,1), (8649,13,4327,1,2887,1), (8650,12,4327,1,2887,1), (8761,16,1753,1,797,1),
  (8762,16,1753,1,797,1), (8763,15,1753,1,797,1), (8764,14,1753,1,1097,1), (8765,13,1097,1,797,1),
  (8766,12,1097,1,797,1), (8783,16,4397,1,1759,1), (8784,16,4397,1,1759,1), (8785,16,4397,1,1759,1),
  (8786,16,4397,1,1759,1), (8787,15,4397,1,1759,1), (8788,14,4397,1,1759,1), (8789,13,4397,1,1759,1),
  (8790,12,4397,1,1759,1)
]

private def c12_16_w3_21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (8469,16,353,1,257,1,229,1)
]

private lemma c12_16_ok_21 :
    checkChunk 12 16 c12_16_lad_21 c12_16_w2_21 c12_16_w3_21 = true := by
  decide

private lemma c12_16_21 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 8467 ≤ m) (hhi : m < 8867) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_21 hkLo hkHi hlo hhi hnm

private def c12_16_lad_22 : List (ℕ × ℕ) :=
[
  (8867,1), (8887,1), (8893,1), (8923,1), (8933,1), (8941,1), (8951,1), (8963,1), (8971,1), (8999,1),
  (9011,1), (9013,1), (9029,1), (9041,1), (9049,1), (9059,1), (9067,1)
]

private def c12_16_w2_22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (8867,16,2957,1,1109,1), (8868,16,2957,1,1109,1), (8869,16,2957,1,1109,1), (8870,16,4441,1,2957,1),
  (8871,15,4441,1,683,1), (8872,14,4441,1,683,1), (8873,13,4441,1,1777,1), (8874,12,4441,1,1777,1),
  (8893,16,4451,1,809,1), (8894,16,4451,1,809,1), (8895,16,4451,1,2969,1), (8896,16,4451,1,2969,1),
  (8897,16,4451,1,2969,1), (8898,16,4451,1,2969,1), (8899,16,4451,1,2969,1), (8900,16,4451,1,2969,1),
  (8901,16,4451,1,2971,1), (8902,16,4457,1,2971,1), (8903,16,4457,1,2971,1), (8904,16,4457,1,2971,1),
  (8905,16,4457,1,2971,1), (8906,16,4457,1,2971,1), (8907,15,4457,1,2971,1), (8908,14,4457,1,2971,1),
  (8909,13,4457,1,2971,1), (8910,12,4457,1,2971,1), (8971,16,67,2,1283,1), (8972,16,67,2,1283,1),
  (8973,16,67,2,1283,1), (8974,16,4493,1,1283,1), (8975,16,4493,1,1283,1), (8976,16,4493,1,1283,1),
  (8977,16,4493,1,1283,1), (8978,16,4493,1,1283,1), (8979,16,4493,1,1283,1), (8980,16,4493,1,1283,1),
  (8981,16,4493,1,691,1), (8982,16,4493,1,691,1), (8983,15,4493,1,599,1), (8984,14,4493,1,599,1),
  (8985,13,4493,1,2999,1), (8986,12,2999,1,23,2), (9013,15,4507,1,1289,1), (9014,14,4513,1,1289,1),
  (9015,13,4513,1,1289,1), (9016,12,4513,1,1289,1)
]

private lemma c12_16_ok_22 :
    checkChunk 12 16 c12_16_lad_22 c12_16_w2_22 [] = true := by
  decide

private lemma c12_16_22 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 8867 ≤ m) (hhi : m < 9067) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_22 hkLo hkHi hlo hhi hnm

private def c12_16_lad_23 : List (ℕ × ℕ) :=
[
  (9067,1), (9091,1), (9103,1), (9109,1), (9127,1), (9137,1), (9151,1), (9161,1), (9173,1), (9181,1),
  (9187,1), (9199,1), (9209,1), (9221,1), (9227,1), (9239,1), (9241,1), (9257,1), (9277,1), (9283,1),
  (9293,1), (9311,1), (9323,1), (9337,1), (9349,1), (9371,1), (9377,1), (9391,1), (9403,1), (9413,1),
  (9421,1), (9433,1), (9439,1)
]

private def c12_16_w2_23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (9067,16,3023,1,2269,1), (9068,16,3023,1,2269,1), (9069,16,2269,1,1297,1), (9070,16,2269,1,1297,1),
  (9071,16,2269,1,1297,1), (9072,16,2269,1,1297,1), (9073,16,2269,1,1297,1), (9074,16,2269,1,1297,1),
  (9075,15,2269,1,1297,1), (9076,14,1297,1,1009,1), (9077,13,1297,1,1009,1), (9078,12,1297,1,1009,1),
  (9109,16,3037,1,1823,1), (9110,16,4561,1,3037,1), (9111,15,4561,1,3041,1), (9112,14,4561,1,3041,1),
  (9113,13,4561,1,3041,1), (9114,12,4561,1,3041,1), (9137,13,3049,1,2287,1), (9138,12,3049,1,2287,1),
  (9241,15,4621,1,3083,1), (9242,14,3083,1,2311,1), (9243,13,3083,1,2311,1), (9244,12,3083,1,43,2),
  (9257,16,3089,1,463,1), (9258,16,3089,1,463,1), (9259,16,3089,1,463,1), (9260,16,3089,1,421,1),
  (9261,15,3089,1,421,1), (9262,14,4637,1,3089,1), (9263,13,4637,1,3089,1), (9264,12,4637,1,3089,1),
  (9293,16,4651,1,1861,1), (9294,16,4651,1,1861,1), (9295,15,4651,1,1861,1), (9296,14,4651,1,1861,1),
  (9297,13,4651,1,1861,1), (9298,12,4651,1,1861,1), (9323,13,4663,1,3109,1), (9324,12,4663,1,3109,1),
  (9349,16,4679,1,3119,1), (9350,16,4679,1,3119,1), (9351,16,4679,1,3121,1), (9352,16,4679,1,3121,1),
  (9353,16,4679,1,3121,1), (9354,16,4679,1,3121,1), (9355,15,4679,1,3121,1), (9356,14,4679,1,3121,1),
  (9357,13,4679,1,3121,1), (9358,12,3121,1,2341,1), (9377,13,4691,1,1877,1), (9378,12,4691,1,1877,1)
]

private lemma c12_16_ok_23 :
    checkChunk 12 16 c12_16_lad_23 c12_16_w2_23 [] = true := by
  decide

private lemma c12_16_23 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 9067 ≤ m) (hhi : m < 9439) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_23 hkLo hkHi hlo hhi hnm

private def c12_16_lad_24 : List (ℕ × ℕ) :=
[
  (9439,1), (9461,1), (9473,1), (9479,1), (9491,1), (9497,1), (9511,1), (9521,1), (9533,1), (9539,1),
  (9551,1), (9587,1), (9601,1), (9613,1), (9623,1), (9631,1), (9643,1), (9649,1), (9661,1), (9677,1),
  (9689,1), (9697,1), (9719,1), (9721,1), (9733,1), (9743,1), (9749,1)
]

private def c12_16_w2_24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (9439,16,4723,1,1889,1), (9440,16,4723,1,1889,1), (9441,16,4723,1,1889,1), (9442,16,4723,1,1889,1),
  (9443,16,4723,1,1889,1), (9444,16,4723,1,1889,1), (9445,15,4723,1,859,1), (9446,14,4729,1,859,1),
  (9447,13,4729,1,1051,1), (9448,12,4729,1,1051,1), (9497,13,4751,1,3169,1), (9498,12,4751,1,3169,1),
  (9551,16,3187,1,2389,1), (9552,16,3187,1,2389,1), (9553,16,3187,1,2389,1), (9554,16,4783,1,3187,1),
  (9555,16,4783,1,3187,1), (9556,16,4783,1,3187,1), (9557,16,4783,1,3187,1), (9558,16,4783,1,3187,1),
  (9559,16,4783,1,3187,1), (9560,16,4783,1,3187,1), (9561,16,4783,1,3191,1), (9562,16,4787,1,3191,1),
  (9563,16,4787,1,3191,1), (9564,16,4787,1,3191,1), (9565,16,4787,1,3191,1), (9566,16,4789,1,3191,1),
  (9567,16,4789,1,3191,1), (9568,16,4789,1,3191,1), (9569,16,4789,1,3191,1), (9570,16,4789,1,3191,1),
  (9571,15,4789,1,3191,1), (9572,14,4789,1,3191,1), (9573,13,4789,1,37,2), (9574,12,4793,1,37,2),
  (9587,13,4799,1,457,1), (9588,12,4799,1,457,1), (9661,15,4831,1,3221,1), (9662,14,3221,1,2417,1),
  (9663,13,2417,1,1933,1), (9664,12,2417,1,1933,1), (9697,16,1213,1,647,1), (9698,16,1213,1,647,1),
  (9699,16,1213,1,647,1), (9700,16,1213,1,647,1), (9701,16,1213,1,883,1), (9702,16,1619,1,883,1),
  (9703,15,1619,1,883,1), (9704,14,1619,1,883,1), (9705,13,1619,1,883,1), (9706,12,1619,1,883,1)
]

private lemma c12_16_ok_24 :
    checkChunk 12 16 c12_16_lad_24 c12_16_w2_24 [] = true := by
  decide

private lemma c12_16_24 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 9439 ≤ m) (hhi : m < 9749) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_24 hkLo hkHi hlo hhi hnm

private def c12_16_lad_25 : List (ℕ × ℕ) :=
[
  (9749,1), (9767,1), (9769,1), (9781,1), (9791,1), (9803,1), (9811,1), (9817,1), (9829,1), (9839,1),
  (9851,1), (9859,1), (9871,1), (9883,1), (9887,1), (9901,1), (9907,1), (9923,1), (9931,1), (9941,1),
  (9949,1), (9967,1), (9973,1), (10007,1)
]

private def c12_16_w2_25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (9749,16,4877,1,3253,1), (9750,16,4877,1,3253,1), (9751,15,4877,1,3253,1), (9752,14,4877,1,3253,1),
  (9753,13,4877,1,3253,1), (9754,12,3253,1,2441,1), (9887,13,3299,1,2473,1), (9888,12,3299,1,2473,1),
  (9907,15,4957,1,661,1), (9908,14,4957,1,661,1), (9909,13,4957,1,3307,1), (9910,12,4957,1,3307,1),
  (9949,16,3319,1,1423,1), (9950,16,3319,1,1423,1), (9951,15,3319,1,1423,1), (9952,14,3319,1,1423,1),
  (9953,13,3319,1,1993,1), (9954,12,3319,1,1993,1), (9973,16,4987,1,1997,1), (9974,16,4993,1,1997,1),
  (9975,16,4993,1,3329,1), (9976,16,4993,1,3329,1), (9977,16,4993,1,3329,1), (9978,16,4993,1,3329,1),
  (9979,16,4993,1,3329,1), (9980,16,4993,1,3329,1), (9981,16,4993,1,3331,1), (9982,16,4993,1,3331,1),
  (9983,16,4993,1,3331,1), (9984,16,4993,1,3331,1), (9985,16,4993,1,3331,1), (9986,16,4999,1,3331,1),
  (9987,16,4999,1,3331,1), (9988,16,4999,1,3331,1), (9989,16,4999,1,3331,1), (9990,16,4999,1,3331,1),
  (9991,15,4999,1,3331,1), (9992,14,4999,1,3331,1), (9993,13,4999,1,1999,1), (9994,12,5003,1,1999,1)
]

private lemma c12_16_ok_25 :
    checkChunk 12 16 c12_16_lad_25 c12_16_w2_25 [] = true := by
  decide

private lemma c12_16_25 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hlo : 9749 ≤ m) (hhi : m < 10007) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c12_16_ok_25 hkLo hkHi hlo hhi hnm

private theorem elim_c12_16_lt_10000 (k m n : ℕ)
    (hkLo : 12 ≤ k) (hkHi : k ≤ 16)
    (hmLo : 1000 ≤ m) (hmHi : m < 10000) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hm_0_26 : m < 6173
  ·
    by_cases hm_0_13 : m < 4027
    ·
      by_cases hm_0_6 : m < 2753
      ·
        by_cases hm_0_3 : m < 1637
        ·
          exact c12_16_0 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_1_3 : m < 2251
          ·
            exact c12_16_1 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c12_16_2 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_3_6 : m < 3229
        ·
          exact c12_16_3 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_4_6 : m < 3739
          ·
            exact c12_16_4 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c12_16_5 k m n hkLo hkHi (by omega) (by omega) hnm
    ·
      by_cases hm_6_13 : m < 5119
      ·
        by_cases hm_6_9 : m < 4373
        ·
          exact c12_16_6 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_7_9 : m < 4733
          ·
            exact c12_16_7 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c12_16_8 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_9_13 : m < 5591
        ·
          by_cases hm_9_11 : m < 5351
          ·
            exact c12_16_9 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c12_16_10 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_11_13 : m < 5881
          ·
            exact c12_16_11 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c12_16_12 k m n hkLo hkHi (by omega) (by omega) hnm
  ·
    by_cases hm_13_26 : m < 7963
    ·
      by_cases hm_13_19 : m < 7129
      ·
        by_cases hm_13_16 : m < 6491
        ·
          exact c12_16_13 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_14_16 : m < 6763
          ·
            exact c12_16_14 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c12_16_15 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_16_19 : m < 7369
        ·
          exact c12_16_16 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_17_19 : m < 7759
          ·
            exact c12_16_17 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c12_16_18 k m n hkLo hkHi (by omega) (by omega) hnm
    ·
      by_cases hm_19_26 : m < 8867
      ·
        by_cases hm_19_22 : m < 8243
        ·
          exact c12_16_19 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_20_22 : m < 8467
          ·
            exact c12_16_20 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c12_16_21 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_22_26 : m < 9439
        ·
          by_cases hm_22_24 : m < 9067
          ·
            exact c12_16_22 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c12_16_23 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_24_26 : m < 9749
          ·
            exact c12_16_24 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c12_16_25 k m n hkLo hkHi (by omega) (by omega) hnm

-- =============================================================================
-- SECTION 8: PUBLIC HYPOTHESES H1, H2, H3 AND MAIN REDUCTION THEOREM
-- =============================================================================

/-- Lower mid-k residual branch `7 <= k <= 8` with proved bounds `3000 <= m`, `993 <= n`,
    strict gap `n + k + 1 <= m`, and sharpened linear ceiling `m + 1 < 3 * (n + k)`. -/
def H1 : Prop :=
  ∀ k m n : ℕ,
    7 ≤ k → k ≤ 8 →
    3000 ≤ m → 993 ≤ n →
    n + k + 1 ≤ m →
    m + 1 < 3 * (n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Middle mid-k residual branch `9 <= k <= 11` with proved bounds `5000 <= m`, `1240 <= n`,
    strict gap `n + k + 1 <= m`, and sharpened linear ceiling `m + 1 < 4 * (n + k)`. -/
def H2 : Prop :=
  ∀ k m n : ℕ,
    9 ≤ k → k ≤ 11 →
    5000 ≤ m → 1240 ≤ n →
    n + k + 1 ≤ m →
    m + 1 < 4 * (n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Upper mid-k residual branch `12 <= k <= 16` with proved bounds `10000 <= m`, `1651 <= n`,
    strict gap `n + k + 1 <= m`, and linear ceiling `m + 1 < 6 * (n + k)`. -/
def H3 : Prop :=
  ∀ k m n : ℕ,
    12 ≤ k → k ≤ 16 →
    10000 ≤ m → 1651 ≤ n →
    n + k + 1 ≤ m →
    m + 1 < 6 * (n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1.H2
  intro k m n hk7 hk16 hm1000 _hn151 hgap hlin6 heq
  have hnm : n + k ≤ m := by omega
  by_cases hk8 : k ≤ 8
  · have hm3000 : 3000 ≤ m := by
      by_contra hlt
      exact elim_c7_8_lt_3000 k m n hk7 hk8 hm1000 (by omega) hnm heq
    have hlin3 : m + 1 < 3 * (n + k) :=
      linear_ceiling_of_factorial_lt (by omega) (factorial_lt_pow_7_8 hk7 hk8) heq
    have hn993 : 993 ≤ n := by omega
    exact h1 k m n hk7 hk8 hm3000 hn993 hgap hlin3 heq
  · by_cases hk11 : k ≤ 11
    · have hk9 : 9 ≤ k := by omega
      have hm5000 : 5000 ≤ m := by
        by_contra hlt
        exact elim_c9_11_lt_5000 k m n hk9 hk11 hm1000 (by omega) hnm heq
      have hlin4 : m + 1 < 4 * (n + k) :=
        linear_ceiling_of_factorial_lt (by omega) (factorial_lt_pow_9_11 hk9 hk11) heq
      have hn1240 : 1240 ≤ n := by omega
      exact h2 k m n hk9 hk11 hm5000 hn1240 hgap hlin4 heq
    · have hk12 : 12 ≤ k := by omega
      have hm10000 : 10000 ≤ m := by
        by_contra hlt
        exact elim_c12_16_lt_10000 k m n hk12 hk16 hm1000 (by omega) hnm heq
      have hn1651 : 1651 ≤ n := by omega
      exact h3 k m n hk12 hk16 hm10000 hn1651 hgap hlin6 heq

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1
