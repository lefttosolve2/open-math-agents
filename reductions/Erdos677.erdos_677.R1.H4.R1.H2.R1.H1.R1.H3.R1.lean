import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Open Frontier Layer-2 Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H3.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1.H3
-- FormalConjectures commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Layer-2 Child Reduction (17 <= k <= 28, small-m and m < 324 * k closure):
Unconditional pure-kernel elimination of all `5000 <= m < 25000` collisions for ALL
`17 <= k <= 28`, strictly closing every `m < 324 * k` finite cell (since `324 * 28 = 9072 < 25000`)
and pushing the uniform lower bound from `5000 <= m` to `25000 <= m`.

The reduction splits `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1.H3` into three crisp residual branches
with sharpened factorial-defect linear ceilings and upgraded lower bounds on `m` and `n`:
1. `H1`: `17 <= k <= 20` with `25000 <= m`, `3106 <= n`, `n + k + 1 <= m`, `m + 1 < 8 * (n + k)`.
2. `H2`: `21 <= k <= 24` with `25000 <= m`, `2754 <= n`, `n + k + 1 <= m`, `m + 1 < 9 * (n + k)`.
3. `H3`: `25 <= k <= 28` with `25000 <= m`, `2245 <= n`, `n + k + 1 <= m`, `m + 1 < 11 * (n + k)`.

Proof architecture (all helpers private, pure-kernel `decide` verification, chunks <= 60):
1. Factorial-defect linear ceiling engine sharpening `m + 1 < 11 * (n + k)` to `8 * (n + k)`
   for `17 <= k <= 20` and `9 * (n + k)` for `21 <= k <= 24`.
2. Fast 5-primorial pure-kernel primality certifier valid up to `32040 = 179 ^ 2 - 1`.
3. Two-prime-power non-closeness witness engine (`checkNoClose2`) with chunked prime-power
   ladder verification (`checkChunk`) and balanced binary dispatch across `[4999, 25013)`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1

open Finset Nat

-- =============================================================================
-- SECTION 1: INTERVAL LCM FACTORIZATION AND SHARPENED LINEAR CEILINGS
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

private lemma factorial_lt_pow_17_20 {k : ℕ} (hlo : 17 ≤ k) (hhi : k ≤ 20) :
    (k - 1).factorial < 8 ^ k := by
  interval_cases k <;> decide

private lemma factorial_lt_pow_21_24 {k : ℕ} (hlo : 21 ≤ k) (hhi : k ≤ 24) :
    (k - 1).factorial < 9 ^ k := by
  interval_cases k <;> decide

-- =============================================================================
-- SECTION 2: FAST PURE-KERNEL PRIMALITY CERTIFIER UP TO 32040 = 179 ^ 2 - 1
-- =============================================================================

private def primorialA : ℕ := 6469693230
private def primorialB : ℕ := 1214635883296783
private def primorialC : ℕ := 293391909323
private def primorialD : ℕ := 228098450046409
private def primorialE : ℕ := 316773187163046517

private def isFastPrime (p : ℕ) : Bool :=
  if p < 179 then
    2 ≤ p && (p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 ||
      (p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 && p % 13 != 0))
  else if p < 32041 then
    Nat.gcd p primorialA == 1 && Nat.gcd p primorialB == 1 &&
    Nat.gcd p primorialC == 1 && Nat.gcd p primorialD == 1 &&
    Nat.gcd p primorialE == 1
  else
    false

private lemma prime_lt_14_cases {d : ℕ} (hd : d.Prime) (hlt : d < 14) :
    d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 := by
  have h2 : 2 ≤ d := hd.two_le
  interval_cases d
  · left; rfl
  · right; left; rfl
  · exfalso; exact (by decide : ¬ Nat.Prime 4) hd
  · right; right; left; rfl
  · exfalso; exact (by decide : ¬ Nat.Prime 6) hd
  · right; right; right; left; rfl
  · exfalso; exact (by decide : ¬ Nat.Prime 8) hd
  · exfalso; exact (by decide : ¬ Nat.Prime 9) hd
  · exfalso; exact (by decide : ¬ Nat.Prime 10) hd
  · right; right; right; right; left; rfl
  · exfalso; exact (by decide : ¬ Nat.Prime 12) hd
  · right; right; right; right; right; rfl

private def checkDvdPrimorial : ℕ → Bool
  | 0 => true
  | d + 1 =>
      (if 13 < d + 1 && (d + 1) % 2 != 0 && (d + 1) % 3 != 0 &&
          (d + 1) % 5 != 0 && (d + 1) % 7 != 0 &&
          (d + 1) % 11 != 0 && (d + 1) % 13 != 0 then
        (primorialA % (d + 1) == 0 || primorialB % (d + 1) == 0 ||
         primorialC % (d + 1) == 0 || primorialD % (d + 1) == 0 ||
         primorialE % (d + 1) == 0)
       else true) && checkDvdPrimorial d

private lemma checkDvdPrimorial_178 : checkDvdPrimorial 178 = true := by
  decide

private lemma checkDvdPrimorial_sound :
    ∀ N, checkDvdPrimorial N = true →
      ∀ d, 1 ≤ d → d ≤ N →
        13 < d → d % 2 ≠ 0 → d % 3 ≠ 0 → d % 5 ≠ 0 →
        d % 7 ≠ 0 → d % 11 ≠ 0 → d % 13 ≠ 0 →
        d ∣ primorialA ∨ d ∣ primorialB ∨ d ∣ primorialC ∨
        d ∣ primorialD ∨ d ∣ primorialE := by
  intro N
  induction N with
  | zero =>
      intro _ d h1 h0
      omega
  | succ n ih =>
      intro h d h1 hle h13 h2 h3 h5 h7 h11 h13m
      simp only [checkDvdPrimorial, Bool.and_eq_true] at h
      by_cases hEq : d = n + 1
      · subst hEq
        have hcond : (13 < n + 1 && (n + 1) % 2 != 0 && (n + 1) % 3 != 0 &&
            (n + 1) % 5 != 0 && (n + 1) % 7 != 0 &&
            (n + 1) % 11 != 0 && (n + 1) % 13 != 0) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, and_assoc]
          exact ⟨h13, h2, h3, h5, h7, h11, h13m⟩
        have h1' := h.1
        simp only [h13, h2, h3, h5, h7, h11, h13m, decide_true, bne_iff_ne, ne_eq, not_false_eq_true,
          and_self, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, or_assoc] at h1'
        rcases h1' with hA | hB | hC | hD | hE
        · exact Or.inl (Nat.dvd_of_mod_eq_zero hA)
        · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero hB))
        · exact Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero hC)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero hD))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero hE))))
      · exact ih h.2 d h1 (by omega) h13 h2 h3 h5 h7 h11 h13m

private lemma prime_lt_179_dvd_primorial {d : ℕ} (hd : d.Prime) (hlt : d < 179) :
    d ∣ primorialA ∨ d ∣ primorialB ∨ d ∣ primorialC ∨
    d ∣ primorialD ∨ d ∣ primorialE := by
  by_cases h13 : d ≤ 13
  · rcases prime_lt_14_cases hd (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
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
    have hnd11 : d % 11 ≠ 0 := by
      intro h0
      rcases hd.eq_one_or_self_of_dvd 11 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hnd13 : d % 13 ≠ 0 := by
      intro h0
      rcases hd.eq_one_or_self_of_dvd 13 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    exact checkDvdPrimorial_sound 178 checkDvdPrimorial_178 d (by omega) (by omega) (by omega)
      hnd2 hnd3 hnd5 hnd7 hnd11 hnd13

private lemma isFastPrime_sound {p : ℕ} (hp : isFastPrime p = true) : p.Prime := by
  unfold isFastPrime at hp
  split_ifs at hp with h179 h32041
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      bne_iff_ne, and_assoc, or_assoc] at hp
    rcases hp with ⟨hp2, rfl | rfl | rfl | rfl | rfl | rfl | ⟨h2, h3, h5, h7, h11, h13⟩⟩
    · exact Nat.prime_two
    · exact Nat.prime_three
    · decide
    · decide
    · decide
    · decide
    · by_contra hnp
      have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
      have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
      have hq_lt14 : p.minFac < 14 := by nlinarith
      rcases prime_lt_14_cases hq_prime hq_lt14 with hq | hq | hq | hq | hq | hq
      · rw [hq] at hq_dvd; exact h2 (Nat.mod_eq_zero_of_dvd hq_dvd)
      · rw [hq] at hq_dvd; exact h3 (Nat.mod_eq_zero_of_dvd hq_dvd)
      · rw [hq] at hq_dvd; exact h5 (Nat.mod_eq_zero_of_dvd hq_dvd)
      · rw [hq] at hq_dvd; exact h7 (Nat.mod_eq_zero_of_dvd hq_dvd)
      · rw [hq] at hq_dvd; exact h11 (Nat.mod_eq_zero_of_dvd hq_dvd)
      · rw [hq] at hq_dvd; exact h13 (Nat.mod_eq_zero_of_dvd hq_dvd)
  · simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hp
    rcases hp with ⟨hg1, hg2, hg3, hg4, hg5⟩
    by_contra hnp
    have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hq_lt179 : p.minFac < 179 := by nlinarith
    rcases prime_lt_179_dvd_primorial hq_prime hq_lt179 with hA | hB | hC | hD | hE
    · exact hq_prime.not_dvd_one (hg1 ▸ Nat.dvd_gcd hq_dvd hA)
    · exact hq_prime.not_dvd_one (hg2 ▸ Nat.dvd_gcd hq_dvd hB)
    · exact hq_prime.not_dvd_one (hg3 ▸ Nat.dvd_gcd hq_dvd hC)
    · exact hq_prime.not_dvd_one (hg4 ▸ Nat.dvd_gcd hq_dvd hD)
    · exact hq_prime.not_dvd_one (hg5 ▸ Nat.dvd_gcd hq_dvd hE)

-- =============================================================================
-- SECTION 3: TWO-PRIME-POWER WITNESS ENGINE AND CHUNKED LADDER CHECKER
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

private def hasW2 (m need : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | (m', effKhi, _, _, _, _) :: t =>
      (m' == m && need ≤ effKhi) || hasW2 m need t

private def checkGapRange (kHi vNext : ℕ)
    (w2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
      let m := lo + len
      let need := min kHi (vNext - m - 1)
      hasW2 m need w2 && checkGapRange kHi vNext w2 lo len

private def checkLadder (kLo kHi : ℕ)
    (w2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ) → Bool
  | [] => false
  | [(p, e)] => isFastPrime p && 1 ≤ e
  | (p1, e1) :: (p2, e2) :: rest =>
      let v1 := p1 ^ e1
      let v2 := p2 ^ e2
      isFastPrime p1 && 1 ≤ e1 && v1 < v2 &&
      (if v2 ≤ v1 + kLo then true
       else checkGapRange kHi v2 w2 v1 (v2 - v1 - kLo)) &&
      checkLadder kLo kHi w2 ((p2, e2) :: rest)

private def checkChunk (kLo kHi : ℕ)
    (lad : List (ℕ × ℕ))
    (w2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  checkW2List kLo w2 && checkLadder kLo kHi w2 lad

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

private lemma checkGapRange_sound (kHi vNext : ℕ)
    (w2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (lo : ℕ) :
    ∀ len, checkGapRange kHi vNext w2 lo len = true →
      ∀ m, lo ≤ m → m < lo + len →
        hasW2 m (min kHi (vNext - m - 1)) w2 = true := by
  intro len
  induction len with
  | zero =>
      intro _ m hlo hhi
      omega
  | succ l ih =>
      intro h m hlo hhi
      simp only [checkGapRange, Bool.and_eq_true] at h
      by_cases hEq : m = lo + l
      · subst hEq
        exact h.1
      · exact ih h.2 m hlo (by omega)

private lemma checkLadder_head_prime {kLo kHi p e : ℕ}
    {w2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    {rest : List (ℕ × ℕ)}
    (h : checkLadder kLo kHi w2 ((p, e) :: rest) = true) :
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
    (hk : 1 ≤ k) (hw2 : checkW2List kLo w2 = true)
    (hkLo : kLo ≤ k) (hkHi : k ≤ kHi) (hnm : n + k ≤ m) :
    ∀ {lad : List (ℕ × ℕ)},
      checkLadder kLo kHi w2 lad = true →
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
              have hcov := checkGapRange_sound kHi (p2 ^ e2) w2 (p1 ^ e1)
                (p2 ^ e2 - p1 ^ e1 - kLo) hgap_if m hlo (by omega)
              have hneed : k ≤ min kHi (p2 ^ e2 - m - 1) := by omega
              exact checkW2_elim hk hkLo hneed hnm hw2 hcov

private lemma checkChunk_sound {kLo kHi k m n : ℕ}
    {lad : List (ℕ × ℕ)}
    {w2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hk : 1 ≤ k)
    (hok : checkChunk kLo kHi lad w2 = true)
    (hkLo : kLo ≤ k) (hkHi : k ≤ kHi)
    (hlo : firstVal lad ≤ m) (hhi : m < lastVal lad) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  simp only [checkChunk, Bool.and_eq_true] at hok
  exact checkLadder_sound hk hok.1 hkLo hkHi hnm hok.2 hlo hhi

-- =============================================================================
-- SECTION 4: CERTIFIED CHUNKS FOR 17 <= k <= 28 (5000 <= m < 25000)
-- =============================================================================

private def c17_28_lad_0 : List (ℕ × ℕ) :=
[
  (4999, 1), (5003, 1), (5009, 1), (5011, 1), (5021, 1), (5023, 1), (5039, 1), (71, 2),
  (5051, 1), (5059, 1), (5077, 1), (5081, 1), (5087, 1), (5099, 1), (5101, 1), (5107, 1),
  (5113, 1), (5119, 1), (5147, 1), (5153, 1), (5167, 1), (5171, 1), (5179, 1), (5189, 1),
  (5197, 1), (5209, 1), (5227, 1), (5231, 1), (5233, 1), (5237, 1), (5261, 1), (5273, 1),
  (5279, 1), (5281, 1), (5297, 1), (5303, 1), (5309, 1), (5323, 1), (73, 2), (5333, 1),
  (5347, 1), (5351, 1), (5381, 1), (5387, 1), (5393, 1), (5399, 1), (5407, 1), (5413, 1),
  (5417, 1), (5419, 1), (5431, 1), (5437, 1), (5441, 1), (5443, 1), (5449, 1), (5471, 1),
  (5477, 1), (5479, 1), (5483, 1), (5501, 1)
]

private def c17_28_w2_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (5059, 17, 2531, 1, 1013, 1), (5119, 27, 1709, 1, 1283, 1), (5120, 26, 1709, 1, 1283, 1),
  (5121, 25, 1709, 1, 1283, 1), (5122, 24, 1709, 1, 1283, 1), (5123, 23, 1709, 1, 1283, 1),
  (5124, 22, 1709, 1, 1283, 1), (5125, 21, 1709, 1, 1283, 1), (5126, 20, 1709, 1, 1283, 1),
  (5127, 19, 1283, 1, 733, 1), (5128, 18, 1283, 1, 733, 1), (5129, 17, 1283, 1, 733, 1),
  (5209, 17, 2609, 1, 1741, 1), (5237, 23, 2621, 1, 1747, 1), (5238, 22, 2621, 1, 1747, 1),
  (5239, 21, 2621, 1, 1747, 1), (5240, 20, 2621, 1, 1747, 1), (5241, 19, 2621, 1, 1051, 1),
  (5242, 18, 1753, 1, 1051, 1), (5243, 17, 1753, 1, 1051, 1), (5351, 28, 2683, 1, 1789, 1),
  (5352, 28, 2683, 1, 1789, 1), (5353, 27, 2683, 1, 1789, 1), (5354, 26, 2683, 1, 1789, 1),
  (5355, 25, 2683, 1, 1789, 1), (5356, 24, 2683, 1, 1789, 1), (5357, 23, 2687, 1, 1789, 1),
  (5358, 22, 2687, 1, 1789, 1), (5359, 21, 2687, 1, 1789, 1), (5360, 20, 2687, 1, 1789, 1),
  (5361, 19, 2689, 1, 1789, 1), (5362, 18, 2689, 1, 1789, 1), (5363, 17, 2689, 1, 1789, 1),
  (5449, 21, 2731, 1, 1093, 1), (5450, 20, 2731, 1, 1093, 1), (5451, 19, 2731, 1, 1093, 1),
  (5452, 18, 2731, 1, 1823, 1), (5453, 17, 2731, 1, 1823, 1), (5483, 17, 2749, 1, 1831, 1)
]

private lemma c17_28_ok_0 :
    checkChunk 17 28 c17_28_lad_0 c17_28_w2_0 = true := by
  decide

private lemma c17_28_0 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 4999 ≤ m) (hhi : m < 5501) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_0 hkLo hkHi
    (by rw [show firstVal c17_28_lad_0 = 4999 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_0 = 5501 by decide]; exact hhi)
    hnm

private def c17_28_lad_1 : List (ℕ × ℕ) :=
[
  (5501, 1), (5503, 1), (5507, 1), (5519, 1), (5521, 1), (5527, 1), (5531, 1), (5557, 1),
  (5563, 1), (5569, 1), (5573, 1), (5581, 1), (5591, 1), (5623, 1), (5639, 1), (5641, 1),
  (5647, 1), (5651, 1), (5653, 1), (5657, 1), (5659, 1), (5669, 1), (5683, 1), (5689, 1),
  (5693, 1), (5701, 1), (5711, 1), (5717, 1), (5737, 1), (5741, 1), (5743, 1), (5749, 1),
  (5779, 1), (5783, 1), (5791, 1), (5801, 1), (5807, 1), (5813, 1), (5821, 1), (5827, 1),
  (5839, 1), (5843, 1), (5849, 1), (5851, 1), (5857, 1), (5861, 1), (5867, 1), (5869, 1),
  (5879, 1), (5881, 1), (5897, 1), (5903, 1), (5923, 1), (5927, 1), (5939, 1), (5953, 1),
  (5981, 1), (5987, 1), (6007, 1), (6011, 1)
]

private def c17_28_w2_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (5531, 25, 2767, 1, 43, 2), (5532, 24, 2767, 1, 43, 2), (5533, 23, 2767, 1, 43, 2),
  (5534, 22, 43, 2, 1109, 1), (5535, 21, 43, 2, 1109, 1), (5536, 20, 43, 2, 1109, 1),
  (5537, 19, 2777, 1, 43, 2), (5538, 18, 2777, 1, 43, 2), (5539, 17, 2777, 1, 43, 2),
  (5591, 28, 2803, 1, 1867, 1), (5592, 28, 2803, 1, 1867, 1), (5593, 28, 2803, 1, 1867, 1),
  (5594, 28, 2803, 1, 1867, 1), (5595, 27, 2803, 1, 1867, 1), (5596, 26, 2803, 1, 1871, 1),
  (5597, 25, 2803, 1, 1871, 1), (5598, 24, 2803, 1, 1871, 1), (5599, 23, 2803, 1, 1871, 1),
  (5600, 22, 2803, 1, 1871, 1), (5601, 21, 53, 2, 1871, 1), (5602, 20, 53, 2, 1873, 1),
  (5603, 19, 53, 2, 1873, 1), (5604, 18, 53, 2, 1873, 1), (5605, 17, 53, 2, 1873, 1),
  (5717, 19, 2861, 1, 1907, 1), (5718, 18, 2861, 1, 1907, 1), (5719, 17, 2861, 1, 1907, 1),
  (5749, 28, 2879, 1, 1153, 1), (5750, 28, 2879, 1, 1153, 1), (5751, 27, 2879, 1, 1153, 1),
  (5752, 26, 2879, 1, 1153, 1), (5753, 25, 2879, 1, 1153, 1), (5754, 24, 2879, 1, 1153, 1),
  (5755, 23, 2879, 1, 1153, 1), (5756, 22, 2879, 1, 1153, 1), (5757, 21, 2887, 1, 1153, 1),
  (5758, 20, 2887, 1, 1153, 1), (5759, 19, 2887, 1, 1153, 1), (5760, 18, 2887, 1, 1153, 1),
  (5761, 17, 2887, 1, 1153, 1), (5903, 19, 2957, 1, 1973, 1), (5904, 18, 2957, 1, 1973, 1),
  (5905, 17, 2957, 1, 1973, 1), (5953, 27, 1987, 1, 1489, 1), (5954, 26, 1987, 1, 1489, 1),
  (5955, 25, 1987, 1, 1493, 1), (5956, 24, 1987, 1, 1493, 1), (5957, 23, 1987, 1, 1493, 1),
  (5958, 22, 1987, 1, 1493, 1), (5959, 21, 1987, 1, 1493, 1), (5960, 20, 1987, 1, 1493, 1),
  (5961, 19, 1493, 1, 1193, 1), (5962, 18, 1993, 1, 1493, 1), (5963, 17, 1993, 1, 1493, 1),
  (5987, 19, 3001, 1, 1999, 1), (5988, 18, 3001, 1, 1999, 1), (5989, 17, 3001, 1, 1999, 1)
]

private lemma c17_28_ok_1 :
    checkChunk 17 28 c17_28_lad_1 c17_28_w2_1 = true := by
  decide

private lemma c17_28_1 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 5501 ≤ m) (hhi : m < 6011) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_1 hkLo hkHi
    (by rw [show firstVal c17_28_lad_1 = 5501 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_1 = 6011 by decide]; exact hhi)
    hnm

private def c17_28_lad_2 : List (ℕ × ℕ) :=
[
  (6011, 1), (6029, 1), (6037, 1), (6043, 1), (6047, 1), (6053, 1), (6067, 1), (6073, 1),
  (6079, 1), (6089, 1), (6091, 1), (6101, 1), (6113, 1), (6121, 1), (6131, 1), (6133, 1),
  (6143, 1), (6151, 1), (6163, 1), (6173, 1), (6197, 1), (6199, 1), (6203, 1), (6211, 1),
  (6217, 1), (6221, 1), (6229, 1), (79, 2), (6247, 1), (6257, 1), (6263, 1), (6269, 1),
  (6271, 1), (6277, 1), (6287, 1), (6299, 1), (6301, 1), (6311, 1), (6317, 1), (6323, 1),
  (6329, 1), (6337, 1), (6343, 1), (6353, 1), (6359, 1), (6361, 1), (6367, 1), (6373, 1),
  (6379, 1), (6389, 1), (6397, 1), (6421, 1), (6427, 1), (6449, 1), (6451, 1), (6469, 1),
  (6473, 1), (6481, 1), (6491, 1), (6521, 1)
]

private def c17_28_w2_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (6011, 17, 3011, 1, 859, 1), (6173, 23, 3089, 1, 2063, 1), (6174, 22, 3089, 1, 2063, 1),
  (6175, 21, 3089, 1, 2063, 1), (6176, 20, 3089, 1, 2063, 1), (6177, 19, 3089, 1, 2063, 1),
  (6178, 18, 2063, 1, 1237, 1), (6179, 17, 2063, 1, 1549, 1), (6397, 23, 3203, 1, 2137, 1),
  (6398, 22, 3203, 1, 2137, 1), (6399, 21, 3203, 1, 2137, 1), (6400, 20, 3203, 1, 2137, 1),
  (6401, 19, 3209, 1, 2137, 1), (6402, 18, 3209, 1, 2137, 1), (6403, 17, 3209, 1, 2137, 1),
  (6427, 21, 3221, 1, 2143, 1), (6428, 20, 3221, 1, 2143, 1), (6429, 19, 3221, 1, 1289, 1),
  (6430, 18, 3221, 1, 1289, 1), (6431, 17, 3221, 1, 1289, 1), (6451, 17, 3229, 1, 2153, 1),
  (6491, 28, 3253, 1, 1301, 1), (6492, 28, 3253, 1, 1301, 1), (6493, 27, 3253, 1, 1301, 1),
  (6494, 26, 3253, 1, 1301, 1), (6495, 25, 3253, 1, 1301, 1), (6496, 24, 3253, 1, 1301, 1),
  (6497, 23, 3257, 1, 1301, 1), (6498, 22, 3257, 1, 1303, 1), (6499, 21, 3257, 1, 1303, 1),
  (6500, 20, 3257, 1, 1303, 1), (6501, 19, 3259, 1, 1303, 1), (6502, 18, 3259, 1, 1303, 1),
  (6503, 17, 3259, 1, 1303, 1)
]

private lemma c17_28_ok_2 :
    checkChunk 17 28 c17_28_lad_2 c17_28_w2_2 = true := by
  decide

private lemma c17_28_2 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 6011 ≤ m) (hhi : m < 6521) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_2 hkLo hkHi
    (by rw [show firstVal c17_28_lad_2 = 6011 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_2 = 6521 by decide]; exact hhi)
    hnm

private def c17_28_lad_3 : List (ℕ × ℕ) :=
[
  (6521, 1), (6529, 1), (6547, 1), (6551, 1), (6553, 1), (3, 8), (6563, 1), (6569, 1),
  (6571, 1), (6577, 1), (6581, 1), (6599, 1), (6607, 1), (6619, 1), (6637, 1), (6653, 1),
  (6659, 1), (6661, 1), (6673, 1), (6679, 1), (6689, 1), (6691, 1), (6701, 1), (6703, 1),
  (6709, 1), (6719, 1), (6733, 1), (6737, 1), (6761, 1), (6763, 1), (6779, 1), (6781, 1),
  (6791, 1), (6793, 1), (6803, 1), (6823, 1), (6827, 1), (6829, 1), (6833, 1), (6841, 1),
  (6857, 1), (19, 3), (6863, 1), (6869, 1), (6871, 1), (6883, 1), (83, 2), (6899, 1),
  (6907, 1), (6911, 1), (6917, 1), (6947, 1), (6949, 1), (6959, 1), (6961, 1), (6967, 1),
  (6971, 1), (6977, 1), (6983, 1), (6991, 1)
]

private def c17_28_w2_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (6529, 17, 3271, 1, 2179, 1), (6581, 17, 3299, 1, 13, 3), (6619, 17, 3313, 1, 47, 2),
  (6737, 23, 3373, 1, 2251, 1), (6738, 22, 3373, 1, 2251, 1), (6739, 21, 3373, 1, 2251, 1),
  (6740, 20, 3373, 1, 2251, 1), (6741, 19, 3373, 1, 2251, 1), (6742, 18, 3373, 1, 2251, 1),
  (6743, 17, 3373, 1, 2251, 1), (6803, 19, 3407, 1, 2273, 1), (6804, 18, 3407, 1, 2273, 1),
  (6805, 17, 3407, 1, 2273, 1), (6917, 28, 3467, 1, 2311, 1), (6918, 28, 3467, 1, 2311, 1),
  (6919, 27, 3467, 1, 2311, 1), (6920, 26, 3467, 1, 2311, 1), (6921, 25, 3469, 1, 2311, 1),
  (6922, 24, 3469, 1, 2311, 1), (6923, 23, 3469, 1, 2311, 1), (6924, 22, 3469, 1, 2311, 1),
  (6925, 21, 3469, 1, 2311, 1), (6926, 20, 3469, 1, 2311, 1), (6927, 19, 3469, 1, 2311, 1),
  (6928, 18, 3469, 1, 2311, 1), (6929, 17, 3469, 1, 2311, 1)
]

private lemma c17_28_ok_3 :
    checkChunk 17 28 c17_28_lad_3 c17_28_w2_3 = true := by
  decide

private lemma c17_28_3 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 6521 ≤ m) (hhi : m < 6991) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_3 hkLo hkHi
    (by rw [show firstVal c17_28_lad_3 = 6521 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_3 = 6991 by decide]; exact hhi)
    hnm

private def c17_28_lad_4 : List (ℕ × ℕ) :=
[
  (6991, 1), (6997, 1), (7001, 1), (7013, 1), (7019, 1), (7027, 1), (7039, 1), (7043, 1),
  (7057, 1), (7069, 1), (7079, 1), (7103, 1), (7109, 1), (7121, 1), (7127, 1), (7129, 1),
  (7151, 1), (7159, 1), (7177, 1), (7187, 1), (7193, 1), (7207, 1), (7211, 1), (7213, 1),
  (7219, 1), (7229, 1), (7237, 1), (7243, 1), (7247, 1), (7253, 1), (7283, 1), (7297, 1),
  (7307, 1), (7309, 1), (7321, 1), (7331, 1), (7333, 1), (7349, 1), (7351, 1), (7369, 1),
  (7393, 1), (7411, 1), (7417, 1), (7433, 1), (7451, 1), (7457, 1), (7459, 1), (7477, 1),
  (7481, 1), (7487, 1), (7489, 1), (7499, 1), (7507, 1), (7517, 1), (7523, 1), (7529, 1),
  (7537, 1), (7541, 1), (7547, 1), (7549, 1)
]

private def c17_28_w2_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (7079, 23, 3547, 1, 1013, 1), (7080, 22, 3547, 1, 1013, 1), (7081, 21, 3547, 1, 1013, 1),
  (7082, 20, 3547, 1, 1013, 1), (7083, 19, 3547, 1, 1013, 1), (7084, 18, 3547, 1, 1013, 1),
  (7085, 17, 3547, 1, 1013, 1), (7129, 21, 3571, 1, 2381, 1), (7130, 20, 3571, 1, 2381, 1),
  (7131, 19, 3571, 1, 2381, 1), (7132, 18, 3571, 1, 2383, 1), (7133, 17, 3571, 1, 2383, 1),
  (7159, 17, 3583, 1, 2389, 1), (7253, 28, 3631, 1, 2423, 1), (7254, 28, 3631, 1, 2423, 1),
  (7255, 27, 3631, 1, 2423, 1), (7256, 26, 3631, 1, 2423, 1), (7257, 25, 3637, 1, 2423, 1),
  (7258, 24, 3637, 1, 2423, 1), (7259, 23, 3637, 1, 2423, 1), (7260, 22, 3637, 1, 2423, 1),
  (7261, 21, 3637, 1, 2423, 1), (7262, 20, 3637, 1, 2423, 1), (7263, 19, 3637, 1, 2423, 1),
  (7264, 18, 3637, 1, 2423, 1), (7265, 17, 3637, 1, 2423, 1), (7351, 17, 3677, 1, 1471, 1),
  (7369, 23, 3691, 1, 2459, 1), (7370, 22, 3691, 1, 2459, 1), (7371, 21, 3691, 1, 2459, 1),
  (7372, 20, 3691, 1, 2459, 1), (7373, 19, 3691, 1, 2459, 1), (7374, 18, 3691, 1, 2459, 1),
  (7375, 17, 3691, 1, 2459, 1), (7393, 17, 3701, 1, 2467, 1), (7433, 17, 61, 2, 1489, 1),
  (7459, 17, 3733, 1, 1493, 1)
]

private lemma c17_28_ok_4 :
    checkChunk 17 28 c17_28_lad_4 c17_28_w2_4 = true := by
  decide

private lemma c17_28_4 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 6991 ≤ m) (hhi : m < 7549) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_4 hkLo hkHi
    (by rw [show firstVal c17_28_lad_4 = 6991 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_4 = 7549 by decide]; exact hhi)
    hnm

private def c17_28_lad_5 : List (ℕ × ℕ) :=
[
  (7549, 1), (7559, 1), (7561, 1), (7573, 1), (7577, 1), (7583, 1), (7589, 1), (7591, 1),
  (7603, 1), (7607, 1), (7621, 1), (7639, 1), (7643, 1), (7649, 1), (7669, 1), (7673, 1),
  (7681, 1), (7687, 1), (7691, 1), (7699, 1), (7703, 1), (7717, 1), (7723, 1), (7727, 1),
  (7741, 1), (7753, 1), (7757, 1), (7759, 1), (7789, 1), (7793, 1), (7817, 1), (7823, 1),
  (7829, 1), (7841, 1), (7853, 1), (7867, 1), (7873, 1), (7877, 1), (7879, 1), (7883, 1),
  (7901, 1), (7907, 1), (7919, 1), (89, 2), (7927, 1), (7933, 1), (7937, 1), (7949, 1),
  (7951, 1), (7963, 1), (7993, 1), (8009, 1), (8011, 1), (8017, 1), (8039, 1), (8053, 1),
  (8059, 1), (8069, 1), (8081, 1), (8087, 1)
]

private def c17_28_w2_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (7621, 17, 2543, 1, 1907, 1), (7649, 19, 3833, 1, 2551, 1), (7650, 18, 3833, 1, 2551, 1),
  (7651, 17, 3833, 1, 2551, 1), (7759, 28, 3881, 1, 2591, 1), (7760, 28, 3881, 1, 2591, 1),
  (7761, 27, 3889, 1, 2591, 1), (7762, 26, 3889, 1, 2593, 1), (7763, 25, 3889, 1, 2593, 1),
  (7764, 24, 3889, 1, 2593, 1), (7765, 23, 3889, 1, 2593, 1), (7766, 22, 3889, 1, 2593, 1),
  (7767, 21, 3889, 1, 2593, 1), (7768, 20, 3889, 1, 2593, 1), (7769, 19, 3889, 1, 2593, 1),
  (7770, 18, 3889, 1, 2593, 1), (7771, 17, 3889, 1, 2593, 1), (7793, 23, 1951, 1, 1559, 1),
  (7794, 22, 1951, 1, 1559, 1), (7795, 21, 1951, 1, 709, 1), (7796, 20, 1951, 1, 709, 1),
  (7797, 19, 3907, 1, 709, 1), (7798, 18, 3907, 1, 709, 1), (7799, 17, 3907, 1, 601, 1),
  (7883, 17, 3947, 1, 2633, 1), (7963, 28, 3989, 1, 2659, 1), (7964, 28, 3989, 1, 2659, 1),
  (7965, 27, 3989, 1, 2659, 1), (7966, 26, 3989, 1, 2659, 1), (7967, 25, 3989, 1, 2659, 1),
  (7968, 24, 3989, 1, 2659, 1), (7969, 23, 3989, 1, 2659, 1), (7970, 22, 3989, 1, 2659, 1),
  (7971, 21, 3989, 1, 2659, 1), (7972, 20, 3989, 1, 2663, 1), (7973, 19, 3989, 1, 2663, 1),
  (7974, 18, 3989, 1, 2663, 1), (7975, 17, 3989, 1, 2663, 1), (8017, 21, 4013, 1, 2677, 1),
  (8018, 20, 4013, 1, 2677, 1), (8019, 19, 4013, 1, 2677, 1), (8020, 18, 4013, 1, 2677, 1),
  (8021, 17, 4019, 1, 2677, 1)
]

private lemma c17_28_ok_5 :
    checkChunk 17 28 c17_28_lad_5 c17_28_w2_5 = true := by
  decide

private lemma c17_28_5 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 7549 ≤ m) (hhi : m < 8087) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_5 hkLo hkHi
    (by rw [show firstVal c17_28_lad_5 = 7549 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_5 = 8087 by decide]; exact hhi)
    hnm

private def c17_28_lad_6 : List (ℕ × ℕ) :=
[
  (8087, 1), (8089, 1), (8093, 1), (8101, 1), (8111, 1), (8117, 1), (8123, 1), (8147, 1),
  (8161, 1), (8167, 1), (8171, 1), (8179, 1), (8191, 1), (2, 13), (8209, 1), (8219, 1),
  (8221, 1), (8231, 1), (8233, 1), (8237, 1), (8243, 1), (8263, 1), (8269, 1), (8273, 1),
  (8287, 1), (8291, 1), (8293, 1), (8297, 1), (8311, 1), (8317, 1), (8329, 1), (8353, 1),
  (8363, 1), (8369, 1), (8377, 1), (8387, 1), (8389, 1), (8419, 1), (8423, 1), (8429, 1),
  (8431, 1), (8443, 1), (8447, 1), (8461, 1), (8467, 1), (8501, 1), (8513, 1), (8521, 1),
  (8527, 1), (8537, 1), (8539, 1), (8543, 1), (8563, 1), (8573, 1), (8581, 1), (8597, 1),
  (8599, 1), (8609, 1), (8623, 1), (8627, 1)
]

private def c17_28_w2_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (8123, 23, 2713, 1, 1627, 1), (8124, 22, 2713, 1, 1627, 1), (8125, 21, 2713, 1, 1627, 1),
  (8126, 20, 2713, 1, 1627, 1), (8127, 19, 2713, 1, 1627, 1), (8128, 18, 2713, 1, 1627, 1),
  (8129, 17, 4073, 1, 2713, 1), (8243, 19, 4129, 1, 2753, 1), (8244, 18, 4129, 1, 2753, 1),
  (8245, 17, 4129, 1, 2753, 1), (8329, 23, 2777, 1, 2083, 1), (8330, 22, 2777, 1, 2083, 1),
  (8331, 21, 2087, 1, 1669, 1), (8332, 20, 2087, 1, 1669, 1), (8333, 19, 2087, 1, 1669, 1),
  (8334, 18, 2087, 1, 1669, 1), (8335, 17, 2087, 1, 1669, 1), (8389, 28, 4201, 1, 2801, 1),
  (8390, 28, 4201, 1, 2801, 1), (8391, 27, 4201, 1, 2801, 1), (8392, 26, 4201, 1, 2803, 1),
  (8393, 25, 4201, 1, 2803, 1), (8394, 24, 4201, 1, 2803, 1), (8395, 23, 4201, 1, 2803, 1),
  (8396, 22, 4201, 1, 2803, 1), (8397, 21, 4201, 1, 2803, 1), (8398, 20, 4201, 1, 2803, 1),
  (8399, 19, 4201, 1, 2803, 1), (8400, 18, 4201, 1, 2803, 1), (8401, 17, 4201, 1, 2803, 1),
  (8467, 28, 4241, 1, 941, 1), (8468, 28, 4241, 1, 1697, 1), (8469, 28, 4243, 1, 1697, 1),
  (8470, 28, 4243, 1, 1697, 1), (8471, 28, 4243, 1, 1697, 1), (8472, 28, 4243, 1, 1697, 1),
  (8473, 27, 4243, 1, 1697, 1), (8474, 26, 4243, 1, 1697, 1), (8475, 25, 4243, 1, 1697, 1),
  (8476, 24, 4243, 1, 1697, 1), (8477, 23, 4243, 1, 1697, 1), (8478, 22, 4243, 1, 1699, 1),
  (8479, 21, 4243, 1, 1699, 1), (8480, 20, 4243, 1, 1699, 1), (8481, 19, 4243, 1, 1699, 1),
  (8482, 18, 4243, 1, 2833, 1), (8483, 17, 4243, 1, 2833, 1), (8543, 19, 4273, 1, 2851, 1),
  (8544, 18, 4273, 1, 2851, 1), (8545, 17, 4273, 1, 2851, 1)
]

private lemma c17_28_ok_6 :
    checkChunk 17 28 c17_28_lad_6 c17_28_w2_6 = true := by
  decide

private lemma c17_28_6 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 8087 ≤ m) (hhi : m < 8627) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_6 hkLo hkHi
    (by rw [show firstVal c17_28_lad_6 = 8087 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_6 = 8627 by decide]; exact hhi)
    hnm

private def c17_28_lad_7 : List (ℕ × ℕ) :=
[
  (8627, 1), (8629, 1), (8641, 1), (8647, 1), (8663, 1), (8669, 1), (8677, 1), (8681, 1),
  (8689, 1), (8693, 1), (8699, 1), (8707, 1), (8713, 1), (8719, 1), (8731, 1), (8737, 1),
  (8741, 1), (8747, 1), (8753, 1), (8761, 1), (8779, 1), (8783, 1), (8803, 1), (8807, 1),
  (8819, 1), (8821, 1), (8831, 1), (8837, 1), (8839, 1), (8849, 1), (8861, 1), (8863, 1),
  (8867, 1), (8887, 1), (8893, 1), (8923, 1), (8929, 1), (8933, 1), (8941, 1), (8951, 1),
  (8963, 1), (8969, 1), (8971, 1), (8999, 1), (9001, 1), (9007, 1), (9011, 1), (9013, 1),
  (9029, 1), (9041, 1), (9043, 1), (9049, 1), (9059, 1), (9067, 1), (9091, 1), (9103, 1),
  (9109, 1), (9127, 1), (9133, 1), (9137, 1)
]

private def c17_28_w2_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (8761, 17, 1753, 1, 1097, 1), (8783, 19, 4397, 1, 1759, 1), (8784, 18, 4397, 1, 1759, 1),
  (8785, 17, 4397, 1, 1759, 1), (8867, 19, 4441, 1, 2957, 1), (8868, 18, 4441, 1, 2957, 1),
  (8869, 17, 4441, 1, 2957, 1), (8893, 28, 4451, 1, 2969, 1), (8894, 28, 4451, 1, 2969, 1),
  (8895, 27, 4451, 1, 2969, 1), (8896, 26, 4451, 1, 2971, 1), (8897, 25, 4457, 1, 2971, 1),
  (8898, 24, 4457, 1, 2971, 1), (8899, 23, 4457, 1, 2971, 1), (8900, 22, 4457, 1, 2971, 1),
  (8901, 21, 4457, 1, 2971, 1), (8902, 20, 4457, 1, 2971, 1), (8903, 19, 4457, 1, 2971, 1),
  (8904, 18, 4457, 1, 2971, 1), (8905, 17, 4457, 1, 2971, 1), (8971, 27, 4493, 1, 1283, 1),
  (8972, 26, 4493, 1, 1283, 1), (8973, 25, 4493, 1, 1283, 1), (8974, 24, 4493, 1, 1283, 1),
  (8975, 23, 4493, 1, 1283, 1), (8976, 22, 4493, 1, 1283, 1), (8977, 21, 4493, 1, 1283, 1),
  (8978, 20, 4493, 1, 1283, 1), (8979, 19, 4493, 1, 1283, 1), (8980, 18, 4493, 1, 2999, 1),
  (8981, 17, 4493, 1, 2999, 1), (9067, 23, 3023, 1, 2269, 1), (9068, 22, 3023, 1, 2269, 1),
  (9069, 21, 2269, 1, 1297, 1), (9070, 20, 2269, 1, 1297, 1), (9071, 19, 2269, 1, 1297, 1),
  (9072, 18, 2269, 1, 1297, 1), (9073, 17, 2269, 1, 1297, 1), (9109, 17, 4561, 1, 3041, 1)
]

private lemma c17_28_ok_7 :
    checkChunk 17 28 c17_28_lad_7 c17_28_w2_7 = true := by
  decide

private lemma c17_28_7 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 8627 ≤ m) (hhi : m < 9137) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_7 hkLo hkHi
    (by rw [show firstVal c17_28_lad_7 = 8627 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_7 = 9137 by decide]; exact hhi)
    hnm

private def c17_28_lad_8 : List (ℕ × ℕ) :=
[
  (9137, 1), (9151, 1), (9157, 1), (9161, 1), (9173, 1), (9181, 1), (9187, 1), (9199, 1),
  (9203, 1), (9209, 1), (9221, 1), (9227, 1), (9239, 1), (9241, 1), (9257, 1), (9277, 1),
  (9281, 1), (9283, 1), (9293, 1), (9311, 1), (9319, 1), (9323, 1), (9337, 1), (9341, 1),
  (9343, 1), (9349, 1), (9371, 1), (9377, 1), (9391, 1), (9397, 1), (9403, 1), (97, 2),
  (9413, 1), (9419, 1), (9421, 1), (9431, 1), (9433, 1), (9437, 1), (9439, 1), (9461, 1),
  (9463, 1), (9467, 1), (9473, 1), (9479, 1), (9491, 1), (9497, 1), (9511, 1), (9521, 1),
  (9533, 1), (9539, 1), (9547, 1), (9551, 1), (9587, 1), (9601, 1), (9613, 1), (9619, 1),
  (9623, 1), (9629, 1), (9631, 1), (9643, 1)
]

private def c17_28_w2_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (9257, 19, 4637, 1, 3089, 1), (9258, 18, 4637, 1, 3089, 1), (9259, 17, 4637, 1, 3089, 1),
  (9293, 17, 4651, 1, 1861, 1), (9349, 21, 4679, 1, 3121, 1), (9350, 20, 4679, 1, 3121, 1),
  (9351, 19, 4679, 1, 3121, 1), (9352, 18, 4679, 1, 3121, 1), (9353, 17, 4679, 1, 3121, 1),
  (9439, 21, 4723, 1, 1889, 1), (9440, 20, 4723, 1, 1889, 1), (9441, 19, 4729, 1, 1889, 1),
  (9442, 18, 4729, 1, 1889, 1), (9443, 17, 4729, 1, 1889, 1), (9551, 28, 4783, 1, 3187, 1),
  (9552, 28, 4783, 1, 3187, 1), (9553, 28, 4783, 1, 3187, 1), (9554, 28, 4783, 1, 3187, 1),
  (9555, 28, 4783, 1, 3187, 1), (9556, 28, 4783, 1, 3191, 1), (9557, 28, 4787, 1, 3191, 1),
  (9558, 28, 4787, 1, 3191, 1), (9559, 27, 4787, 1, 3191, 1), (9560, 26, 4787, 1, 3191, 1),
  (9561, 25, 4789, 1, 3191, 1), (9562, 24, 4789, 1, 3191, 1), (9563, 23, 4789, 1, 3191, 1),
  (9564, 22, 4789, 1, 3191, 1), (9565, 21, 4789, 1, 3191, 1), (9566, 20, 4789, 1, 3191, 1),
  (9567, 19, 4789, 1, 3191, 1), (9568, 18, 4789, 1, 3191, 1), (9569, 17, 4793, 1, 3191, 1)
]

private lemma c17_28_ok_8 :
    checkChunk 17 28 c17_28_lad_8 c17_28_w2_8 = true := by
  decide

private lemma c17_28_8 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 9137 ≤ m) (hhi : m < 9643) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_8 hkLo hkHi
    (by rw [show firstVal c17_28_lad_8 = 9137 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_8 = 9643 by decide]; exact hhi)
    hnm

private def c17_28_lad_9 : List (ℕ × ℕ) :=
[
  (9643, 1), (9649, 1), (9661, 1), (9677, 1), (9679, 1), (9689, 1), (9697, 1), (9719, 1),
  (9721, 1), (9733, 1), (9739, 1), (9743, 1), (9749, 1), (9767, 1), (9769, 1), (9781, 1),
  (9787, 1), (9791, 1), (9803, 1), (9811, 1), (9817, 1), (9829, 1), (9833, 1), (9839, 1),
  (9851, 1), (9857, 1), (9859, 1), (9871, 1), (9883, 1), (9887, 1), (9901, 1), (9907, 1),
  (9923, 1), (9929, 1), (9931, 1), (9941, 1), (9949, 1), (9967, 1), (9973, 1), (10007, 1),
  (10009, 1), (10037, 1), (10039, 1), (10061, 1), (10067, 1), (10069, 1), (10079, 1), (10091, 1),
  (10093, 1), (10099, 1), (10103, 1), (10111, 1), (10133, 1), (10139, 1), (10141, 1), (10151, 1),
  (10159, 1), (10163, 1), (10169, 1), (10177, 1)
]

private def c17_28_w2_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (9697, 21, 1619, 1, 883, 1), (9698, 20, 1619, 1, 883, 1), (9699, 19, 1619, 1, 883, 1),
  (9700, 18, 1619, 1, 883, 1), (9701, 17, 1619, 1, 883, 1), (9749, 17, 4877, 1, 3253, 1),
  (9949, 17, 3319, 1, 1993, 1), (9973, 28, 4993, 1, 3329, 1), (9974, 28, 4993, 1, 3329, 1),
  (9975, 28, 4993, 1, 3329, 1), (9976, 28, 4993, 1, 3331, 1), (9977, 28, 4993, 1, 3331, 1),
  (9978, 28, 4993, 1, 3331, 1), (9979, 27, 4993, 1, 3331, 1), (9980, 26, 4993, 1, 3331, 1),
  (9981, 25, 4999, 1, 3331, 1), (9982, 24, 4999, 1, 3331, 1), (9983, 23, 4999, 1, 3331, 1),
  (9984, 22, 4999, 1, 3331, 1), (9985, 21, 4999, 1, 3331, 1), (9986, 20, 4999, 1, 3331, 1),
  (9987, 19, 4999, 1, 3331, 1), (9988, 18, 4999, 1, 3331, 1), (9989, 17, 5003, 1, 3331, 1),
  (10009, 27, 5011, 1, 2003, 1), (10010, 26, 5011, 1, 2003, 1), (10011, 25, 5011, 1, 2003, 1),
  (10012, 24, 5011, 1, 3343, 1), (10013, 23, 5011, 1, 3343, 1), (10014, 22, 5011, 1, 3343, 1),
  (10015, 21, 5011, 1, 3343, 1), (10016, 20, 5011, 1, 3343, 1), (10017, 19, 5011, 1, 3343, 1),
  (10018, 18, 5011, 1, 3343, 1), (10019, 17, 5011, 1, 3343, 1), (10039, 21, 5023, 1, 3347, 1),
  (10040, 20, 5023, 1, 3347, 1), (10041, 19, 5023, 1, 2011, 1), (10042, 18, 5023, 1, 2011, 1),
  (10043, 17, 5023, 1, 2011, 1), (10111, 21, 5059, 1, 3373, 1), (10112, 20, 5059, 1, 3373, 1),
  (10113, 19, 5059, 1, 3373, 1), (10114, 18, 5059, 1, 3373, 1), (10115, 17, 5059, 1, 3373, 1)
]

private lemma c17_28_ok_9 :
    checkChunk 17 28 c17_28_lad_9 c17_28_w2_9 = true := by
  decide

private lemma c17_28_9 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 9643 ≤ m) (hhi : m < 10177) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_9 hkLo hkHi
    (by rw [show firstVal c17_28_lad_9 = 9643 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_9 = 10177 by decide]; exact hhi)
    hnm

private def c17_28_lad_10 : List (ℕ × ℕ) :=
[
  (10177, 1), (10181, 1), (10193, 1), (101, 2), (10211, 1), (10223, 1), (10243, 1), (10247, 1),
  (10253, 1), (10259, 1), (10267, 1), (10271, 1), (10273, 1), (10289, 1), (10301, 1), (10303, 1),
  (10313, 1), (10321, 1), (10331, 1), (10333, 1), (10337, 1), (10343, 1), (10357, 1), (10369, 1),
  (10391, 1), (10399, 1), (10427, 1), (10429, 1), (10433, 1), (10453, 1), (10457, 1), (10459, 1),
  (10463, 1), (10477, 1), (10487, 1), (10499, 1), (10501, 1), (10513, 1), (10529, 1), (10531, 1),
  (10559, 1), (10567, 1), (10589, 1), (10597, 1), (10601, 1), (10607, 1), (103, 2), (10613, 1),
  (10627, 1), (10631, 1), (10639, 1), (10651, 1), (10657, 1), (10663, 1), (10667, 1), (10687, 1),
  (10691, 1), (10709, 1), (10711, 1), (10723, 1)
]

private def c17_28_w2_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (10223, 19, 5119, 1, 3413, 1), (10224, 18, 5119, 1, 3413, 1), (10225, 17, 5119, 1, 3413, 1),
  (10369, 21, 5189, 1, 3461, 1), (10370, 20, 5189, 1, 3461, 1), (10371, 19, 5189, 1, 3461, 1),
  (10372, 18, 5189, 1, 3463, 1), (10373, 17, 5189, 1, 3463, 1), (10399, 27, 3469, 1, 2083, 1),
  (10400, 26, 3469, 1, 2083, 1), (10401, 25, 5209, 1, 3469, 1), (10402, 24, 5209, 1, 3469, 1),
  (10403, 23, 5209, 1, 3469, 1), (10404, 22, 5209, 1, 3469, 1), (10405, 21, 5209, 1, 3469, 1),
  (10406, 20, 5209, 1, 3469, 1), (10407, 19, 5209, 1, 2083, 1), (10408, 18, 5209, 1, 2083, 1),
  (10409, 17, 5209, 1, 2083, 1), (10433, 19, 59, 2, 2609, 1), (10434, 18, 59, 2, 2609, 1),
  (10435, 17, 59, 2, 2609, 1), (10531, 27, 5273, 1, 3511, 1), (10532, 26, 5273, 1, 3511, 1),
  (10533, 25, 5273, 1, 1171, 1), (10534, 24, 5273, 1, 3517, 1), (10535, 23, 5273, 1, 3517, 1),
  (10536, 22, 5273, 1, 3517, 1), (10537, 21, 5273, 1, 3517, 1), (10538, 20, 5273, 1, 3517, 1),
  (10539, 19, 5273, 1, 3517, 1), (10540, 18, 5273, 1, 3517, 1), (10541, 17, 5279, 1, 3517, 1),
  (10567, 21, 3527, 1, 1511, 1), (10568, 20, 3527, 1, 1511, 1), (10569, 19, 3527, 1, 1511, 1),
  (10570, 18, 3529, 1, 1511, 1), (10571, 17, 3529, 1, 2647, 1), (10667, 19, 3559, 1, 2671, 1),
  (10668, 18, 3559, 1, 2671, 1), (10669, 17, 3559, 1, 2671, 1), (10691, 17, 5351, 1, 2141, 1)
]

private lemma c17_28_ok_10 :
    checkChunk 17 28 c17_28_lad_10 c17_28_w2_10 = true := by
  decide

private lemma c17_28_10 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 10177 ≤ m) (hhi : m < 10723) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_10 hkLo hkHi
    (by rw [show firstVal c17_28_lad_10 = 10177 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_10 = 10723 by decide]; exact hhi)
    hnm

private def c17_28_lad_11 : List (ℕ × ℕ) :=
[
  (10723, 1), (10729, 1), (10733, 1), (10739, 1), (10753, 1), (10771, 1), (10781, 1), (10789, 1),
  (10799, 1), (10831, 1), (10837, 1), (10847, 1), (10853, 1), (10859, 1), (10861, 1), (10867, 1),
  (10883, 1), (10889, 1), (10891, 1), (10903, 1), (10909, 1), (10937, 1), (10939, 1), (10949, 1),
  (10957, 1), (10973, 1), (10979, 1), (10987, 1), (10993, 1), (11003, 1), (11027, 1), (11047, 1),
  (11057, 1), (11059, 1), (11069, 1), (11071, 1), (11083, 1), (11087, 1), (11093, 1), (11113, 1),
  (11117, 1), (11119, 1), (11131, 1), (11149, 1), (11159, 1), (11161, 1), (11171, 1), (11173, 1),
  (11177, 1), (11197, 1), (11213, 1), (11239, 1), (11243, 1), (11251, 1), (11257, 1), (11261, 1),
  (11273, 1), (11279, 1), (11287, 1), (11299, 1)
]

private def c17_28_w2_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (10753, 17, 5381, 1, 2153, 1), (10799, 28, 5407, 1, 2161, 1), (10800, 28, 5407, 1, 2161, 1),
  (10801, 28, 5407, 1, 2161, 1), (10802, 28, 5407, 1, 2161, 1), (10803, 27, 5407, 1, 2161, 1),
  (10804, 26, 5407, 1, 3607, 1), (10805, 25, 5407, 1, 3607, 1), (10806, 24, 5407, 1, 3607, 1),
  (10807, 23, 5407, 1, 3607, 1), (10808, 22, 5407, 1, 3607, 1), (10809, 21, 5413, 1, 3607, 1),
  (10810, 20, 5413, 1, 3607, 1), (10811, 19, 5413, 1, 3607, 1), (10812, 18, 5413, 1, 3607, 1),
  (10813, 17, 5413, 1, 3607, 1), (10909, 27, 3637, 1, 2731, 1), (10910, 26, 3637, 1, 2731, 1),
  (10911, 25, 2731, 1, 1559, 1), (10912, 24, 3643, 1, 2731, 1), (10913, 23, 3643, 1, 2731, 1),
  (10914, 22, 3643, 1, 2731, 1), (10915, 21, 3643, 1, 2731, 1), (10916, 20, 3643, 1, 2731, 1),
  (10917, 19, 3643, 1, 2731, 1), (10918, 18, 3643, 1, 2731, 1), (10919, 17, 3643, 1, 2731, 1),
  (11003, 23, 5507, 1, 3673, 1), (11004, 22, 5507, 1, 3673, 1), (11005, 21, 5507, 1, 3673, 1),
  (11006, 20, 5507, 1, 3673, 1), (11007, 19, 5507, 1, 3673, 1), (11008, 18, 5507, 1, 3673, 1),
  (11009, 17, 5507, 1, 3673, 1), (11027, 19, 5521, 1, 3677, 1), (11028, 18, 5521, 1, 3677, 1),
  (11029, 17, 5521, 1, 3677, 1), (11093, 19, 3701, 1, 2777, 1), (11094, 18, 3701, 1, 2777, 1),
  (11095, 17, 3701, 1, 2777, 1), (11131, 17, 5573, 1, 1237, 1), (11177, 19, 5591, 1, 3727, 1),
  (11178, 18, 5591, 1, 3727, 1), (11179, 17, 5591, 1, 3727, 1), (11213, 25, 3739, 1, 2243, 1),
  (11214, 24, 3739, 1, 2243, 1), (11215, 23, 3739, 1, 1123, 1), (11216, 22, 3739, 1, 1123, 1),
  (11217, 21, 1871, 1, 1021, 1), (11218, 20, 1871, 1, 1021, 1), (11219, 19, 53, 2, 1021, 1),
  (11220, 18, 53, 2, 1021, 1), (11221, 17, 53, 2, 1021, 1)
]

private lemma c17_28_ok_11 :
    checkChunk 17 28 c17_28_lad_11 c17_28_w2_11 = true := by
  decide

private lemma c17_28_11 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 10723 ≤ m) (hhi : m < 11299) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_11 hkLo hkHi
    (by rw [show firstVal c17_28_lad_11 = 10723 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_11 = 11299 by decide]; exact hhi)
    hnm

private def c17_28_lad_12 : List (ℕ × ℕ) :=
[
  (11299, 1), (11311, 1), (11317, 1), (11321, 1), (11329, 1), (11351, 1), (11353, 1), (11369, 1),
  (11383, 1), (11393, 1), (11399, 1), (11411, 1), (11423, 1), (11437, 1), (11443, 1), (11447, 1),
  (107, 2), (11467, 1), (11471, 1), (11483, 1), (11489, 1), (11491, 1), (11497, 1), (11503, 1),
  (11519, 1), (11527, 1), (11549, 1), (11551, 1), (11579, 1), (11587, 1), (11593, 1), (11597, 1),
  (11617, 1), (11621, 1), (11633, 1), (11657, 1), (11677, 1), (11681, 1), (11689, 1), (11699, 1),
  (11701, 1), (11717, 1), (11719, 1), (11731, 1), (11743, 1), (11777, 1), (11779, 1), (11783, 1),
  (11789, 1), (11801, 1), (11807, 1), (11813, 1), (11821, 1), (11827, 1), (11831, 1), (11833, 1),
  (11839, 1), (11863, 1), (11867, 1), (109, 2)
]

private def c17_28_w2_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (11329, 21, 5669, 1, 3779, 1), (11330, 20, 5669, 1, 3779, 1), (11331, 19, 5669, 1, 3779, 1),
  (11332, 18, 5669, 1, 3779, 1), (11333, 17, 5669, 1, 3779, 1), (11449, 17, 3821, 1, 2293, 1),
  (11527, 21, 3847, 1, 1153, 1), (11528, 20, 3847, 1, 2309, 1), (11529, 19, 3847, 1, 2309, 1),
  (11530, 18, 3847, 1, 2309, 1), (11531, 17, 3847, 1, 2887, 1), (11551, 27, 5783, 1, 3853, 1),
  (11552, 26, 5783, 1, 3853, 1), (11553, 25, 5783, 1, 3853, 1), (11554, 24, 5783, 1, 3853, 1),
  (11555, 23, 5783, 1, 3853, 1), (11556, 22, 5783, 1, 3853, 1), (11557, 21, 5783, 1, 3853, 1),
  (11558, 20, 5783, 1, 3853, 1), (11559, 19, 5783, 1, 1051, 1), (11560, 18, 5783, 1, 1051, 1),
  (11561, 17, 5783, 1, 503, 1), (11597, 19, 5807, 1, 1657, 1), (11598, 18, 5807, 1, 1657, 1),
  (11599, 17, 5807, 1, 1289, 1), (11633, 23, 5821, 1, 3881, 1), (11634, 22, 5821, 1, 3881, 1),
  (11635, 21, 5821, 1, 3881, 1), (11636, 20, 5821, 1, 3881, 1), (11637, 19, 5827, 1, 3881, 1),
  (11638, 18, 5827, 1, 3881, 1), (11639, 17, 5827, 1, 3881, 1), (11657, 19, 3889, 1, 2917, 1),
  (11658, 18, 3889, 1, 2917, 1), (11659, 17, 3889, 1, 2917, 1), (11743, 28, 5879, 1, 3919, 1),
  (11744, 28, 5879, 1, 3919, 1), (11745, 28, 5881, 1, 3919, 1), (11746, 28, 5881, 1, 3919, 1),
  (11747, 28, 5881, 1, 3919, 1), (11748, 28, 5881, 1, 3919, 1), (11749, 27, 5881, 1, 3919, 1),
  (11750, 26, 5881, 1, 3919, 1), (11751, 25, 5881, 1, 3919, 1), (11752, 24, 5881, 1, 3923, 1),
  (11753, 23, 5881, 1, 3923, 1), (11754, 22, 5881, 1, 3923, 1), (11755, 21, 5881, 1, 3923, 1),
  (11756, 20, 5881, 1, 3923, 1), (11757, 19, 5881, 1, 3923, 1), (11758, 18, 5881, 1, 3923, 1),
  (11759, 17, 5881, 1, 3923, 1), (11839, 23, 5927, 1, 3947, 1), (11840, 22, 5927, 1, 3947, 1),
  (11841, 21, 5927, 1, 2371, 1), (11842, 20, 5927, 1, 2371, 1), (11843, 19, 5927, 1, 2371, 1),
  (11844, 18, 5927, 1, 2371, 1), (11845, 17, 5927, 1, 2371, 1)
]

private lemma c17_28_ok_12 :
    checkChunk 17 28 c17_28_lad_12 c17_28_w2_12 = true := by
  decide

private lemma c17_28_12 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 11299 ≤ m) (hhi : m < 11881) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_12 hkLo hkHi
    (by rw [show firstVal c17_28_lad_12 = 11299 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_12 = 11881 by decide]; exact hhi)
    hnm

private def c17_28_lad_13 : List (ℕ × ℕ) :=
[
  (109, 2), (11887, 1), (11897, 1), (11903, 1), (11909, 1), (11923, 1), (11927, 1), (11933, 1),
  (11939, 1), (11941, 1), (11953, 1), (11959, 1), (11969, 1), (11971, 1), (11981, 1), (11987, 1),
  (12007, 1), (12011, 1), (12037, 1), (12041, 1), (12043, 1), (12049, 1), (12071, 1), (12073, 1),
  (12097, 1), (12101, 1), (12107, 1), (12109, 1), (12113, 1), (12119, 1), (12143, 1), (12149, 1),
  (12157, 1), (12161, 1), (12163, 1), (23, 3), (12197, 1), (12203, 1), (12211, 1), (12227, 1),
  (12239, 1), (12241, 1), (12251, 1), (12253, 1), (12263, 1), (12269, 1), (12277, 1), (12281, 1),
  (12289, 1), (12301, 1), (12323, 1), (12329, 1), (12343, 1), (12347, 1), (12373, 1), (12377, 1),
  (12379, 1), (12391, 1), (12401, 1), (12409, 1)
]

private def c17_28_w2_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (11987, 19, 4001, 1, 3001, 1), (11988, 18, 4001, 1, 3001, 1), (11989, 17, 4001, 1, 3001, 1),
  (12011, 25, 6011, 1, 4007, 1), (12012, 24, 6011, 1, 4007, 1), (12013, 23, 6011, 1, 4007, 1),
  (12014, 22, 6011, 1, 4007, 1), (12015, 21, 6011, 1, 4007, 1), (12016, 20, 6011, 1, 4007, 1),
  (12017, 19, 6011, 1, 4007, 1), (12018, 18, 6011, 1, 4007, 1), (12019, 17, 6011, 1, 4007, 1),
  (12049, 21, 6029, 1, 4021, 1), (12050, 20, 6029, 1, 4021, 1), (12051, 19, 6029, 1, 4021, 1),
  (12052, 18, 6029, 1, 4021, 1), (12053, 17, 6029, 1, 4021, 1), (12073, 23, 6043, 1, 4027, 1),
  (12074, 22, 6043, 1, 4027, 1), (12075, 21, 6043, 1, 4027, 1), (12076, 20, 6043, 1, 4027, 1),
  (12077, 19, 6047, 1, 4027, 1), (12078, 18, 6047, 1, 4027, 1), (12079, 17, 6047, 1, 4027, 1),
  (12119, 23, 6067, 1, 1733, 1), (12120, 22, 6067, 1, 1733, 1), (12121, 21, 6067, 1, 1733, 1),
  (12122, 20, 6067, 1, 1733, 1), (12123, 19, 6067, 1, 1733, 1), (12124, 18, 6067, 1, 1733, 1),
  (12125, 17, 6067, 1, 1733, 1), (12167, 28, 6091, 1, 4057, 1), (12168, 28, 6091, 1, 4057, 1),
  (12169, 27, 6091, 1, 4057, 1), (12170, 26, 6091, 1, 4057, 1), (12171, 25, 6091, 1, 2437, 1),
  (12172, 24, 6091, 1, 2437, 1), (12173, 23, 6091, 1, 2437, 1), (12174, 22, 6091, 1, 2437, 1),
  (12175, 21, 6091, 1, 2437, 1), (12176, 20, 6091, 1, 2437, 1), (12177, 19, 6091, 1, 2437, 1),
  (12178, 18, 6091, 1, 2437, 1), (12179, 17, 6091, 1, 2437, 1), (12301, 21, 6151, 1, 1759, 1),
  (12302, 20, 3079, 1, 1759, 1), (12303, 19, 3079, 1, 1759, 1), (12304, 18, 3079, 1, 1759, 1),
  (12305, 17, 3079, 1, 1759, 1), (12347, 25, 3089, 1, 1373, 1), (12348, 24, 3089, 1, 2473, 1),
  (12349, 23, 3089, 1, 2473, 1), (12350, 22, 3089, 1, 2473, 1), (12351, 21, 3089, 1, 2473, 1),
  (12352, 20, 3089, 1, 2473, 1), (12353, 19, 3089, 1, 2473, 1), (12354, 18, 3089, 1, 2473, 1),
  (12355, 17, 3089, 1, 2473, 1)
]

private lemma c17_28_ok_13 :
    checkChunk 17 28 c17_28_lad_13 c17_28_w2_13 = true := by
  decide

private lemma c17_28_13 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 11881 ≤ m) (hhi : m < 12409) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_13 hkLo hkHi
    (by rw [show firstVal c17_28_lad_13 = 11881 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_13 = 12409 by decide]; exact hhi)
    hnm

private def c17_28_lad_14 : List (ℕ × ℕ) :=
[
  (12409, 1), (12413, 1), (12421, 1), (12433, 1), (12437, 1), (12451, 1), (12457, 1), (12473, 1),
  (12479, 1), (12487, 1), (12491, 1), (12497, 1), (12503, 1), (12511, 1), (12517, 1), (12527, 1),
  (12539, 1), (12541, 1), (12547, 1), (12553, 1), (12569, 1), (12577, 1), (12583, 1), (12589, 1),
  (12601, 1), (12611, 1), (12613, 1), (12619, 1), (12637, 1), (12641, 1), (12647, 1), (12653, 1),
  (12659, 1), (12671, 1), (12689, 1), (12697, 1), (12703, 1), (12713, 1), (12721, 1), (12739, 1),
  (12743, 1), (12757, 1), (12763, 1), (113, 2), (12781, 1), (12791, 1), (12799, 1), (12809, 1),
  (12821, 1), (12823, 1), (12829, 1), (12841, 1), (12853, 1), (12889, 1), (12893, 1), (12899, 1),
  (12907, 1), (12911, 1), (12917, 1), (12919, 1)
]

private def c17_28_w2_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (12619, 17, 6317, 1, 4211, 1), (12671, 17, 6343, 1, 4229, 1), (12721, 17, 6367, 1, 4243, 1),
  (12853, 28, 6427, 1, 4289, 1), (12854, 28, 4289, 1, 3217, 1), (12855, 28, 4289, 1, 3217, 1),
  (12856, 28, 4289, 1, 3217, 1), (12857, 28, 4289, 1, 3217, 1), (12858, 28, 4289, 1, 3217, 1),
  (12859, 28, 4289, 1, 3217, 1), (12860, 28, 4289, 1, 3217, 1), (12861, 27, 4289, 1, 3217, 1),
  (12862, 26, 4289, 1, 3217, 1), (12863, 25, 4289, 1, 3217, 1), (12864, 24, 4289, 1, 3217, 1),
  (12865, 23, 4289, 1, 3217, 1), (12866, 22, 4289, 1, 3217, 1), (12867, 21, 3221, 1, 1171, 1),
  (12868, 20, 3221, 1, 1171, 1), (12869, 19, 3221, 1, 1171, 1), (12870, 18, 3221, 1, 1171, 1),
  (12871, 17, 3221, 1, 1171, 1)
]

private lemma c17_28_ok_14 :
    checkChunk 17 28 c17_28_lad_14 c17_28_w2_14 = true := by
  decide

private lemma c17_28_14 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 12409 ≤ m) (hhi : m < 12919) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_14 hkLo hkHi
    (by rw [show firstVal c17_28_lad_14 = 12409 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_14 = 12919 by decide]; exact hhi)
    hnm

private def c17_28_lad_15 : List (ℕ × ℕ) :=
[
  (12919, 1), (12923, 1), (12941, 1), (12953, 1), (12959, 1), (12967, 1), (12973, 1), (12979, 1),
  (12983, 1), (13001, 1), (13003, 1), (13007, 1), (13009, 1), (13033, 1), (13037, 1), (13043, 1),
  (13049, 1), (13063, 1), (13093, 1), (13099, 1), (13103, 1), (13109, 1), (13121, 1), (13127, 1),
  (13147, 1), (13151, 1), (13159, 1), (13163, 1), (13171, 1), (13177, 1), (13183, 1), (13187, 1),
  (13217, 1), (13219, 1), (13229, 1), (13241, 1), (13249, 1), (13259, 1), (13267, 1), (13291, 1),
  (13297, 1), (13309, 1), (13313, 1), (13327, 1), (13331, 1), (13337, 1), (13339, 1), (13367, 1),
  (13381, 1), (13397, 1), (13399, 1), (13411, 1), (13417, 1), (13421, 1), (13441, 1), (13451, 1),
  (13457, 1), (13463, 1), (13469, 1), (13477, 1)
]

private def c17_28_w2_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (12923, 17, 6469, 1, 1847, 1), (12983, 17, 1181, 1, 619, 1), (13009, 23, 4339, 1, 3253, 1),
  (13010, 22, 4339, 1, 3253, 1), (13011, 21, 4339, 1, 3257, 1), (13012, 20, 4339, 1, 3257, 1),
  (13013, 19, 4339, 1, 3257, 1), (13014, 18, 4339, 1, 3257, 1), (13015, 17, 4339, 1, 3257, 1),
  (13063, 28, 4357, 1, 1867, 1), (13064, 28, 4357, 1, 1867, 1), (13065, 27, 4357, 1, 1867, 1),
  (13066, 26, 4357, 1, 1867, 1), (13067, 25, 4357, 1, 3271, 1), (13068, 24, 4357, 1, 3271, 1),
  (13069, 23, 4357, 1, 3271, 1), (13070, 22, 4357, 1, 3271, 1), (13071, 21, 3271, 1, 2617, 1),
  (13072, 20, 4363, 1, 3271, 1), (13073, 19, 4363, 1, 3271, 1), (13074, 18, 4363, 1, 3271, 1),
  (13075, 17, 4363, 1, 3271, 1), (13127, 19, 6571, 1, 1877, 1), (13128, 18, 6571, 1, 1877, 1),
  (13129, 17, 6571, 1, 1877, 1), (13187, 28, 6599, 1, 4397, 1), (13188, 28, 6599, 1, 4397, 1),
  (13189, 27, 6599, 1, 4397, 1), (13190, 26, 6599, 1, 4397, 1), (13191, 25, 6599, 1, 307, 1),
  (13192, 24, 6599, 1, 307, 1), (13193, 23, 6599, 1, 307, 1), (13194, 22, 6599, 1, 1201, 1),
  (13195, 21, 6599, 1, 1201, 1), (13196, 20, 6599, 1, 1201, 1), (13197, 19, 6607, 1, 1201, 1),
  (13198, 18, 6607, 1, 1201, 1), (13199, 17, 6607, 1, 1201, 1), (13267, 23, 6637, 1, 4423, 1),
  (13268, 22, 6637, 1, 4423, 1), (13269, 21, 6637, 1, 2657, 1), (13270, 20, 6637, 1, 2657, 1),
  (13271, 19, 6637, 1, 2657, 1), (13272, 18, 6637, 1, 2657, 1), (13273, 17, 6637, 1, 2657, 1),
  (13339, 27, 6673, 1, 4451, 1), (13340, 26, 6673, 1, 4451, 1), (13341, 25, 6679, 1, 4451, 1),
  (13342, 24, 6679, 1, 4451, 1), (13343, 23, 6679, 1, 4451, 1), (13344, 22, 6679, 1, 4451, 1),
  (13345, 21, 6679, 1, 4451, 1), (13346, 20, 6679, 1, 4451, 1), (13347, 19, 6679, 1, 4451, 1),
  (13348, 18, 6679, 1, 4451, 1), (13349, 17, 6679, 1, 4451, 1), (13421, 19, 6719, 1, 2687, 1),
  (13422, 18, 6719, 1, 2687, 1), (13423, 17, 6719, 1, 2687, 1)
]

private lemma c17_28_ok_15 :
    checkChunk 17 28 c17_28_lad_15 c17_28_w2_15 = true := by
  decide

private lemma c17_28_15 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 12919 ≤ m) (hhi : m < 13477) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_15 hkLo hkHi
    (by rw [show firstVal c17_28_lad_15 = 12919 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_15 = 13477 by decide]; exact hhi)
    hnm

private def c17_28_lad_16 : List (ℕ × ℕ) :=
[
  (13477, 1), (13487, 1), (13499, 1), (13513, 1), (13523, 1), (13537, 1), (13553, 1), (13567, 1),
  (13577, 1), (13591, 1), (13597, 1), (13613, 1), (13619, 1), (13627, 1), (13633, 1), (13649, 1),
  (13669, 1), (13679, 1), (13681, 1), (13687, 1), (13691, 1), (13693, 1), (13697, 1), (13709, 1),
  (13711, 1), (13721, 1), (13723, 1), (13729, 1), (13751, 1), (13757, 1), (13759, 1), (13763, 1),
  (13781, 1), (13789, 1), (13799, 1), (13807, 1), (13829, 1), (13831, 1), (13841, 1), (13859, 1),
  (13873, 1), (13877, 1), (13879, 1), (13883, 1), (13901, 1), (13903, 1), (13907, 1), (13913, 1),
  (13921, 1), (13931, 1), (13933, 1), (13963, 1), (13967, 1), (13997, 1), (13999, 1), (14009, 1),
  (14011, 1), (14029, 1), (14033, 1), (14051, 1)
]

private def c17_28_w2_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (13649, 19, 6833, 1, 2731, 1), (13650, 18, 6833, 1, 2731, 1), (13651, 17, 6833, 1, 2731, 1),
  (13729, 21, 6871, 1, 2749, 1), (13730, 20, 6871, 1, 2749, 1), (13731, 19, 6871, 1, 2749, 1),
  (13732, 18, 6871, 1, 4583, 1), (13733, 17, 6871, 1, 4583, 1), (13763, 17, 83, 2, 4591, 1),
  (13807, 21, 6911, 1, 4603, 1), (13808, 20, 6911, 1, 4603, 1), (13809, 19, 6911, 1, 1973, 1),
  (13810, 18, 6911, 1, 1973, 1), (13811, 17, 6911, 1, 1063, 1), (13841, 17, 3463, 1, 1979, 1),
  (13883, 17, 6949, 1, 2777, 1), (13933, 28, 6971, 1, 4649, 1), (13934, 28, 6971, 1, 4649, 1),
  (13935, 27, 6971, 1, 4649, 1), (13936, 26, 6971, 1, 4651, 1), (13937, 25, 6977, 1, 4651, 1),
  (13938, 24, 6977, 1, 4651, 1), (13939, 23, 6977, 1, 4651, 1), (13940, 22, 6977, 1, 4651, 1),
  (13941, 21, 6977, 1, 4651, 1), (13942, 20, 6977, 1, 4651, 1), (13943, 19, 6977, 1, 4651, 1),
  (13944, 18, 6977, 1, 4651, 1), (13945, 17, 6977, 1, 4651, 1), (13967, 28, 6991, 1, 4657, 1),
  (13968, 28, 6991, 1, 4657, 1), (13969, 27, 6991, 1, 4657, 1), (13970, 26, 6991, 1, 4657, 1),
  (13971, 25, 6991, 1, 2797, 1), (13972, 24, 6991, 1, 4663, 1), (13973, 23, 6991, 1, 4663, 1),
  (13974, 22, 6991, 1, 4663, 1), (13975, 21, 6991, 1, 4663, 1), (13976, 20, 6991, 1, 4663, 1),
  (13977, 19, 6997, 1, 4663, 1), (13978, 18, 6997, 1, 4663, 1), (13979, 17, 6997, 1, 4663, 1),
  (14011, 17, 7013, 1, 4673, 1), (14033, 17, 7019, 1, 4679, 1)
]

private lemma c17_28_ok_16 :
    checkChunk 17 28 c17_28_lad_16 c17_28_w2_16 = true := by
  decide

private lemma c17_28_16 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 13477 ≤ m) (hhi : m < 14051) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_16 hkLo hkHi
    (by rw [show firstVal c17_28_lad_16 = 13477 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_16 = 14051 by decide]; exact hhi)
    hnm

private def c17_28_lad_17 : List (ℕ × ℕ) :=
[
  (14051, 1), (14057, 1), (14071, 1), (14081, 1), (14083, 1), (14087, 1), (14107, 1), (14143, 1),
  (14149, 1), (14153, 1), (14159, 1), (14173, 1), (14177, 1), (14197, 1), (14207, 1), (14221, 1),
  (14243, 1), (14249, 1), (14251, 1), (14281, 1), (14293, 1), (14303, 1), (14321, 1), (14323, 1),
  (14327, 1), (14341, 1), (14347, 1), (14369, 1), (14387, 1), (14389, 1), (14401, 1), (14407, 1),
  (14411, 1), (14419, 1), (14423, 1), (14431, 1), (14437, 1), (14447, 1), (14449, 1), (14461, 1),
  (14479, 1), (14489, 1), (14503, 1), (14519, 1), (14533, 1), (14537, 1), (14543, 1), (14549, 1),
  (14551, 1), (14557, 1), (14561, 1), (14563, 1)
]

private def c17_28_w2_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (14087, 19, 2819, 1, 1567, 1), (14088, 18, 2819, 1, 1567, 1), (14089, 17, 2819, 1, 2351, 1),
  (14107, 28, 7057, 1, 4703, 1), (14108, 28, 7057, 1, 4703, 1), (14109, 28, 7057, 1, 2017, 1),
  (14110, 28, 7057, 1, 2017, 1), (14111, 28, 7057, 1, 2017, 1), (14112, 28, 7057, 1, 2017, 1),
  (14113, 28, 7057, 1, 2017, 1), (14114, 28, 3529, 1, 2017, 1), (14115, 27, 3533, 1, 2017, 1),
  (14116, 26, 3533, 1, 2017, 1), (14117, 25, 3533, 1, 2017, 1), (14118, 24, 3533, 1, 2017, 1),
  (14119, 23, 3533, 1, 1087, 1), (14120, 22, 3533, 1, 1087, 1), (14121, 21, 7069, 1, 1087, 1),
  (14122, 20, 7069, 1, 1571, 1), (14123, 19, 7069, 1, 1571, 1), (14124, 18, 7069, 1, 1571, 1),
  (14125, 17, 7069, 1, 1571, 1), (14177, 19, 4729, 1, 3547, 1), (14178, 18, 4729, 1, 3547, 1),
  (14179, 17, 4729, 1, 3547, 1), (14221, 21, 3559, 1, 619, 1), (14222, 20, 3559, 1, 619, 1),
  (14223, 19, 3559, 1, 619, 1), (14224, 18, 3559, 1, 619, 1), (14225, 17, 7121, 1, 619, 1),
  (14251, 28, 7129, 1, 4751, 1), (14252, 28, 7129, 1, 4751, 1), (14253, 27, 7129, 1, 2851, 1),
  (14254, 26, 7129, 1, 2851, 1), (14255, 25, 7129, 1, 1297, 1), (14256, 24, 7129, 1, 2039, 1),
  (14257, 23, 7129, 1, 2039, 1), (14258, 22, 2377, 1, 2039, 1), (14259, 21, 2377, 1, 2039, 1),
  (14260, 20, 4759, 1, 2039, 1), (14261, 19, 4759, 1, 2039, 1), (14262, 18, 4759, 1, 2039, 1),
  (14263, 17, 4759, 1, 2039, 1), (14303, 17, 7159, 1, 2861, 1), (14347, 21, 7177, 1, 4787, 1),
  (14348, 20, 7177, 1, 4787, 1), (14349, 19, 7177, 1, 4787, 1), (14350, 18, 7177, 1, 4789, 1),
  (14351, 17, 7177, 1, 4789, 1), (14369, 17, 7193, 1, 4793, 1), (14461, 17, 7237, 1, 1607, 1)
]

private lemma c17_28_ok_17 :
    checkChunk 17 28 c17_28_lad_17 c17_28_w2_17 = true := by
  decide

private lemma c17_28_17 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 14051 ≤ m) (hhi : m < 14563) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_17 hkLo hkHi
    (by rw [show firstVal c17_28_lad_17 = 14051 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_17 = 14563 by decide]; exact hhi)
    hnm

private def c17_28_lad_18 : List (ℕ × ℕ) :=
[
  (14563, 1), (14591, 1), (14593, 1), (14621, 1), (14627, 1), (14629, 1), (14633, 1), (14639, 1),
  (11, 4), (14653, 1), (14657, 1), (14669, 1), (14683, 1), (14699, 1), (14713, 1), (14717, 1),
  (14723, 1), (14731, 1), (14737, 1), (14741, 1), (14747, 1), (14753, 1), (14759, 1), (14767, 1),
  (14771, 1), (14779, 1), (14783, 1), (14797, 1), (14813, 1), (14821, 1), (14827, 1), (14831, 1),
  (14843, 1), (14851, 1), (14867, 1), (14869, 1), (14879, 1), (14887, 1), (14891, 1), (14897, 1),
  (14923, 1), (14929, 1), (14939, 1), (14947, 1), (14951, 1), (14957, 1), (14969, 1), (14983, 1),
  (15013, 1), (15017, 1), (15031, 1), (15053, 1), (15061, 1), (15073, 1), (15077, 1), (15083, 1),
  (15091, 1), (15101, 1), (15107, 1), (15121, 1)
]

private def c17_28_w2_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (14563, 27, 7283, 1, 2081, 1), (14564, 26, 7283, 1, 2083, 1), (14565, 25, 7283, 1, 2083, 1),
  (14566, 24, 4861, 1, 3643, 1), (14567, 23, 4861, 1, 3643, 1), (14568, 22, 4861, 1, 3643, 1),
  (14569, 21, 4861, 1, 3643, 1), (14570, 20, 4861, 1, 3643, 1), (14571, 19, 4861, 1, 3643, 1),
  (14572, 18, 4861, 1, 2917, 1), (14573, 17, 4861, 1, 2917, 1), (14593, 27, 7297, 1, 2087, 1),
  (14594, 26, 2087, 1, 1327, 1), (14595, 25, 2087, 1, 1327, 1), (14596, 24, 4871, 1, 2087, 1),
  (14597, 23, 7307, 1, 4871, 1), (14598, 22, 7307, 1, 4871, 1), (14599, 21, 7307, 1, 4871, 1),
  (14600, 20, 7307, 1, 4871, 1), (14601, 19, 7309, 1, 4871, 1), (14602, 18, 7309, 1, 4871, 1),
  (14603, 17, 7309, 1, 4871, 1), (14897, 25, 7457, 1, 4969, 1), (14898, 24, 7457, 1, 4969, 1),
  (14899, 23, 7457, 1, 4969, 1), (14900, 22, 7457, 1, 4969, 1), (14901, 21, 7459, 1, 4969, 1),
  (14902, 20, 7459, 1, 4973, 1), (14903, 19, 7459, 1, 4973, 1), (14904, 18, 7459, 1, 4973, 1),
  (14905, 17, 7459, 1, 4973, 1), (14983, 28, 7499, 1, 4999, 1), (14984, 28, 7499, 1, 4999, 1),
  (14985, 27, 7499, 1, 4999, 1), (14986, 26, 7499, 1, 4999, 1), (14987, 25, 7499, 1, 4999, 1),
  (14988, 24, 7499, 1, 4999, 1), (14989, 23, 7499, 1, 4999, 1), (14990, 22, 7499, 1, 4999, 1),
  (14991, 21, 7499, 1, 4999, 1), (14992, 20, 7499, 1, 5003, 1), (14993, 19, 7499, 1, 5003, 1),
  (14994, 18, 7499, 1, 5003, 1), (14995, 17, 7499, 1, 5003, 1), (15031, 21, 7523, 1, 5011, 1),
  (15032, 20, 7523, 1, 5011, 1), (15033, 19, 7523, 1, 1367, 1), (15034, 18, 7523, 1, 1367, 1),
  (15035, 17, 7523, 1, 1367, 1)
]

private lemma c17_28_ok_18 :
    checkChunk 17 28 c17_28_lad_18 c17_28_w2_18 = true := by
  decide

private lemma c17_28_18 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 14563 ≤ m) (hhi : m < 15121) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_18 hkLo hkHi
    (by rw [show firstVal c17_28_lad_18 = 14563 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_18 = 15121 by decide]; exact hhi)
    hnm

private def c17_28_lad_19 : List (ℕ × ℕ) :=
[
  (15121, 1), (15131, 1), (15137, 1), (15139, 1), (15149, 1), (15161, 1), (15173, 1), (15187, 1),
  (15193, 1), (15199, 1), (15217, 1), (15227, 1), (15233, 1), (15241, 1), (15259, 1), (15263, 1),
  (15269, 1), (15271, 1), (15277, 1), (15287, 1), (15289, 1), (15299, 1), (15307, 1), (15313, 1),
  (15319, 1), (15329, 1), (15331, 1), (15349, 1), (15359, 1), (15361, 1), (15373, 1), (15377, 1),
  (15383, 1), (15391, 1), (15401, 1), (15413, 1), (15427, 1), (15439, 1), (15443, 1), (15451, 1),
  (15461, 1), (15467, 1), (15473, 1), (15493, 1), (15497, 1), (15511, 1), (15527, 1), (15541, 1),
  (15551, 1), (15559, 1), (15569, 1), (15581, 1), (15583, 1), (15601, 1), (15607, 1), (15619, 1),
  (5, 6), (15629, 1), (15641, 1), (15643, 1)
]

private def c17_28_w2_19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (15199, 17, 7607, 1, 3041, 1), (15241, 17, 7621, 1, 5081, 1), (15331, 17, 7673, 1, 5113, 1),
  (15473, 19, 7741, 1, 1721, 1), (15474, 18, 7741, 1, 2213, 1), (15475, 17, 7741, 1, 2213, 1),
  (15583, 17, 7793, 1, 5197, 1)
]

private lemma c17_28_ok_19 :
    checkChunk 17 28 c17_28_lad_19 c17_28_w2_19 = true := by
  decide

private lemma c17_28_19 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 15121 ≤ m) (hhi : m < 15643) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_19 hkLo hkHi
    (by rw [show firstVal c17_28_lad_19 = 15121 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_19 = 15643 by decide]; exact hhi)
    hnm

private def c17_28_lad_20 : List (ℕ × ℕ) :=
[
  (15643, 1), (15647, 1), (15649, 1), (15661, 1), (15667, 1), (15671, 1), (15679, 1), (15683, 1),
  (15727, 1), (15731, 1), (15733, 1), (15737, 1), (15739, 1), (15749, 1), (15761, 1), (15767, 1),
  (15773, 1), (15787, 1), (15791, 1), (15797, 1), (15803, 1), (15809, 1), (15817, 1), (15823, 1),
  (15859, 1), (15877, 1), (15881, 1), (15887, 1), (15889, 1), (15901, 1), (15907, 1), (15913, 1),
  (15919, 1), (15923, 1), (15937, 1), (15959, 1), (15971, 1), (15973, 1), (15991, 1), (16001, 1),
  (16007, 1)
]

private def c17_28_w2_20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (15683, 28, 5233, 1, 3923, 1), (15684, 28, 5233, 1, 3923, 1), (15685, 28, 5233, 1, 3923, 1),
  (15686, 28, 5233, 1, 3923, 1), (15687, 28, 5233, 1, 3923, 1), (15688, 28, 5233, 1, 3923, 1),
  (15689, 28, 7853, 1, 5233, 1), (15690, 28, 7853, 1, 5233, 1), (15691, 28, 7853, 1, 5233, 1),
  (15692, 28, 7853, 1, 5233, 1), (15693, 28, 7853, 1, 5233, 1), (15694, 28, 7853, 1, 5237, 1),
  (15695, 28, 7853, 1, 5237, 1), (15696, 28, 7853, 1, 5237, 1), (15697, 28, 7853, 1, 5237, 1),
  (15698, 28, 7853, 1, 5237, 1), (15699, 27, 7853, 1, 5237, 1), (15700, 26, 7853, 1, 5237, 1),
  (15701, 25, 7853, 1, 5237, 1), (15702, 24, 7853, 1, 5237, 1), (15703, 23, 7853, 1, 5237, 1),
  (15704, 22, 7853, 1, 5237, 1), (15705, 21, 7853, 1, 5237, 1), (15706, 20, 5237, 1, 3929, 1),
  (15707, 19, 5237, 1, 3931, 1), (15708, 18, 5237, 1, 3931, 1), (15709, 17, 5237, 1, 3931, 1),
  (15823, 28, 7919, 1, 5279, 1), (15824, 28, 7919, 1, 5279, 1), (15825, 28, 89, 2, 5279, 1),
  (15826, 28, 89, 2, 5281, 1), (15827, 28, 89, 2, 5281, 1), (15828, 28, 89, 2, 5281, 1),
  (15829, 28, 89, 2, 5281, 1), (15830, 28, 89, 2, 5281, 1), (15831, 27, 89, 2, 5281, 1),
  (15832, 26, 89, 2, 5281, 1), (15833, 25, 89, 2, 5281, 1), (15834, 24, 89, 2, 5281, 1),
  (15835, 23, 89, 2, 5281, 1), (15836, 22, 89, 2, 5281, 1), (15837, 21, 7927, 1, 5281, 1),
  (15838, 20, 7927, 1, 5281, 1), (15839, 19, 7927, 1, 5281, 1), (15840, 18, 7927, 1, 5281, 1),
  (15841, 17, 7927, 1, 5281, 1), (15859, 17, 7937, 1, 2267, 1), (15937, 21, 2659, 1, 839, 1),
  (15938, 20, 3191, 1, 2659, 1), (15939, 19, 3989, 1, 3191, 1), (15940, 18, 3989, 1, 3191, 1),
  (15941, 17, 3989, 1, 3191, 1), (15973, 17, 7993, 1, 73, 2)
]

private lemma c17_28_ok_20 :
    checkChunk 17 28 c17_28_lad_20 c17_28_w2_20 = true := by
  decide

private lemma c17_28_20 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 15643 ≤ m) (hhi : m < 16007) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_20 hkLo hkHi
    (by rw [show firstVal c17_28_lad_20 = 15643 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_20 = 16007 by decide]; exact hhi)
    hnm

private def c17_28_lad_21 : List (ℕ × ℕ) :=
[
  (16007, 1), (16033, 1), (16057, 1), (16061, 1), (16063, 1), (16067, 1), (16069, 1), (16073, 1),
  (16087, 1), (16091, 1), (16097, 1), (16103, 1), (16111, 1), (16127, 1), (127, 2), (16139, 1),
  (16141, 1), (16183, 1), (16187, 1), (16189, 1), (16193, 1), (16217, 1), (16223, 1), (16229, 1),
  (16231, 1), (16249, 1), (16253, 1), (16267, 1), (16273, 1), (16301, 1)
]

private def c17_28_w2_21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (16007, 25, 8011, 1, 3203, 1), (16008, 24, 8011, 1, 3203, 1), (16009, 23, 8011, 1, 3203, 1),
  (16010, 22, 8011, 1, 3203, 1), (16011, 21, 8011, 1, 3203, 1), (16012, 20, 8011, 1, 3203, 1),
  (16013, 19, 8011, 1, 3203, 1), (16014, 18, 8011, 1, 3203, 1), (16015, 17, 8011, 1, 641, 1),
  (16033, 23, 8017, 1, 5347, 1), (16034, 22, 5347, 1, 3209, 1), (16035, 21, 5347, 1, 4013, 1),
  (16036, 20, 5351, 1, 4013, 1), (16037, 19, 5351, 1, 4013, 1), (16038, 18, 5351, 1, 4013, 1),
  (16039, 17, 5351, 1, 4013, 1), (16141, 28, 5381, 1, 3229, 1), (16142, 28, 5381, 1, 3229, 1),
  (16143, 28, 3229, 1, 2693, 1), (16144, 28, 5387, 1, 3229, 1), (16145, 28, 8081, 1, 5387, 1),
  (16146, 28, 8081, 1, 5387, 1), (16147, 28, 8081, 1, 5387, 1), (16148, 28, 8081, 1, 5387, 1),
  (16149, 28, 8081, 1, 5387, 1), (16150, 28, 8081, 1, 5387, 1), (16151, 28, 8081, 1, 5387, 1),
  (16152, 28, 8081, 1, 5387, 1), (16153, 28, 8081, 1, 5387, 1), (16154, 28, 8081, 1, 5387, 1),
  (16155, 27, 8081, 1, 5387, 1), (16156, 26, 8081, 1, 5387, 1), (16157, 25, 8087, 1, 5387, 1),
  (16158, 24, 8087, 1, 5387, 1), (16159, 23, 8087, 1, 5387, 1), (16160, 22, 8087, 1, 5387, 1),
  (16161, 21, 8089, 1, 2311, 1), (16162, 20, 8089, 1, 5393, 1), (16163, 19, 8089, 1, 5393, 1),
  (16164, 18, 8089, 1, 5393, 1), (16165, 17, 8089, 1, 5393, 1), (16193, 23, 8101, 1, 5399, 1),
  (16194, 22, 8101, 1, 5399, 1), (16195, 21, 8101, 1, 5399, 1), (16196, 20, 8101, 1, 5399, 1),
  (16197, 19, 8101, 1, 1801, 1), (16198, 18, 8101, 1, 1801, 1), (16199, 17, 8101, 1, 1801, 1),
  (16231, 17, 8123, 1, 5413, 1), (16273, 27, 3257, 1, 2713, 1), (16274, 26, 3257, 1, 2713, 1),
  (16275, 25, 4073, 1, 3257, 1), (16276, 24, 5431, 1, 4073, 1), (16277, 23, 8147, 1, 5431, 1),
  (16278, 22, 8147, 1, 5431, 1), (16279, 21, 8147, 1, 5431, 1), (16280, 20, 8147, 1, 5431, 1),
  (16281, 19, 8147, 1, 5431, 1), (16282, 18, 8147, 1, 5431, 1), (16283, 17, 8147, 1, 5431, 1)
]

private lemma c17_28_ok_21 :
    checkChunk 17 28 c17_28_lad_21 c17_28_w2_21 = true := by
  decide

private lemma c17_28_21 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 16007 ≤ m) (hhi : m < 16301) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_21 hkLo hkHi
    (by rw [show firstVal c17_28_lad_21 = 16007 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_21 = 16301 by decide]; exact hhi)
    hnm

private def c17_28_lad_22 : List (ℕ × ℕ) :=
[
  (16301, 1), (16319, 1), (16333, 1), (16339, 1), (16349, 1), (16361, 1), (16363, 1), (16369, 1),
  (16381, 1), (2, 14), (16411, 1), (16417, 1), (16421, 1), (16427, 1), (16433, 1), (16447, 1),
  (16451, 1), (16453, 1), (16477, 1), (16481, 1), (16487, 1), (16493, 1), (16519, 1), (16529, 1),
  (16547, 1), (16553, 1), (16561, 1), (16567, 1), (16573, 1), (16603, 1), (16607, 1), (16619, 1),
  (16631, 1), (16633, 1), (16649, 1), (16651, 1), (16657, 1), (16661, 1), (16673, 1), (16691, 1),
  (16693, 1), (16699, 1), (16703, 1), (16729, 1), (16741, 1), (16747, 1), (16759, 1), (16763, 1),
  (16787, 1)
]

private def c17_28_w2_22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (16301, 17, 5437, 1, 4079, 1), (16384, 26, 4099, 1, 2341, 1), (16385, 25, 4099, 1, 2341, 1),
  (16386, 24, 4099, 1, 2341, 1), (16387, 23, 4099, 1, 1093, 1), (16388, 22, 4099, 1, 1093, 1),
  (16389, 21, 4099, 1, 1093, 1), (16390, 20, 4099, 1, 1823, 1), (16391, 19, 4099, 1, 1823, 1),
  (16392, 18, 4099, 1, 1823, 1), (16393, 17, 4099, 1, 1823, 1), (16453, 23, 8233, 1, 2351, 1),
  (16454, 22, 8233, 1, 2351, 1), (16455, 21, 8233, 1, 2351, 1), (16456, 20, 8233, 1, 2351, 1),
  (16457, 19, 8237, 1, 499, 1), (16458, 18, 8237, 1, 659, 1), (16459, 17, 8237, 1, 659, 1),
  (16493, 25, 5503, 1, 4127, 1), (16494, 24, 5503, 1, 4127, 1), (16495, 23, 5503, 1, 4127, 1),
  (16496, 22, 5503, 1, 4127, 1), (16497, 21, 5503, 1, 4127, 1), (16498, 20, 5503, 1, 4127, 1),
  (16499, 19, 5503, 1, 4129, 1), (16500, 18, 5503, 1, 4129, 1), (16501, 17, 5503, 1, 4129, 1),
  (16529, 17, 8273, 1, 3307, 1), (16573, 28, 8293, 1, 5527, 1), (16574, 28, 8293, 1, 5527, 1),
  (16575, 27, 8293, 1, 5527, 1), (16576, 26, 8293, 1, 5531, 1), (16577, 25, 8297, 1, 5531, 1),
  (16578, 24, 8297, 1, 5531, 1), (16579, 23, 8297, 1, 5531, 1), (16580, 22, 8297, 1, 5531, 1),
  (16581, 21, 8297, 1, 5531, 1), (16582, 20, 8297, 1, 5531, 1), (16583, 19, 8297, 1, 5531, 1),
  (16584, 18, 8297, 1, 5531, 1), (16585, 17, 8297, 1, 5531, 1), (16673, 17, 5563, 1, 2383, 1),
  (16703, 25, 8353, 1, 5573, 1), (16704, 24, 8353, 1, 5573, 1), (16705, 23, 8353, 1, 5573, 1),
  (16706, 22, 5573, 1, 4177, 1), (16707, 21, 5573, 1, 4177, 1), (16708, 20, 5573, 1, 3343, 1),
  (16709, 19, 8363, 1, 5573, 1), (16710, 18, 8363, 1, 5573, 1), (16711, 17, 8363, 1, 5573, 1),
  (16763, 23, 8389, 1, 5591, 1), (16764, 22, 8389, 1, 5591, 1), (16765, 21, 8389, 1, 5591, 1),
  (16766, 20, 8389, 1, 5591, 1), (16767, 19, 8389, 1, 5591, 1), (16768, 18, 8389, 1, 5591, 1),
  (16769, 17, 8389, 1, 5591, 1)
]

private lemma c17_28_ok_22 :
    checkChunk 17 28 c17_28_lad_22 c17_28_w2_22 = true := by
  decide

private lemma c17_28_22 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 16301 ≤ m) (hhi : m < 16787) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_22 hkLo hkHi
    (by rw [show firstVal c17_28_lad_22 = 16301 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_22 = 16787 by decide]; exact hhi)
    hnm

private def c17_28_lad_23 : List (ℕ × ℕ) :=
[
  (16787, 1), (7, 5), (16811, 1), (16823, 1), (16829, 1), (16831, 1), (16843, 1), (16871, 1),
  (16879, 1), (16883, 1), (16889, 1), (16901, 1), (16903, 1), (16921, 1), (16927, 1), (16931, 1),
  (16937, 1), (16943, 1), (16963, 1), (16979, 1), (16981, 1), (16987, 1), (16993, 1), (17011, 1),
  (17021, 1), (17027, 1), (17029, 1), (17033, 1), (17041, 1), (17047, 1), (17053, 1), (17077, 1),
  (17093, 1), (17099, 1), (17107, 1), (17117, 1), (17123, 1), (17137, 1), (17159, 1), (131, 2),
  (17167, 1), (17183, 1), (17189, 1), (17191, 1), (17203, 1), (17207, 1), (17209, 1), (17231, 1),
  (17239, 1), (17257, 1), (17291, 1), (17293, 1), (17299, 1), (17317, 1), (17321, 1), (17327, 1),
  (17333, 1), (17341, 1), (17351, 1), (17359, 1)
]

private def c17_28_w2_23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (16787, 19, 4201, 1, 3359, 1), (16788, 18, 4201, 1, 3361, 1), (16789, 17, 4201, 1, 3361, 1),
  (16843, 27, 8429, 1, 3371, 1), (16844, 26, 8429, 1, 3371, 1), (16845, 25, 8431, 1, 3371, 1),
  (16846, 24, 8431, 1, 3371, 1), (16847, 23, 8431, 1, 3371, 1), (16848, 22, 8431, 1, 3373, 1),
  (16849, 21, 8431, 1, 3373, 1), (16850, 20, 8431, 1, 3373, 1), (16851, 19, 8431, 1, 3373, 1),
  (16852, 18, 8431, 1, 5623, 1), (16853, 17, 8431, 1, 5623, 1), (16903, 17, 5639, 1, 4229, 1),
  (16943, 19, 5653, 1, 3391, 1), (16944, 18, 5653, 1, 3391, 1), (16945, 17, 5653, 1, 3391, 1),
  (16993, 17, 8501, 1, 5669, 1), (17053, 23, 8527, 1, 5689, 1), (17054, 22, 5689, 1, 3413, 1),
  (17055, 21, 5689, 1, 3413, 1), (17056, 20, 5689, 1, 3413, 1), (17057, 19, 8537, 1, 5689, 1),
  (17058, 18, 8537, 1, 5689, 1), (17059, 17, 8537, 1, 5689, 1), (17137, 21, 8573, 1, 5717, 1),
  (17138, 20, 8573, 1, 5717, 1), (17139, 19, 8573, 1, 5717, 1), (17140, 18, 8573, 1, 5717, 1),
  (17141, 17, 8573, 1, 5717, 1), (17209, 21, 8609, 1, 5741, 1), (17210, 20, 8609, 1, 5741, 1),
  (17211, 19, 8609, 1, 5741, 1), (17212, 18, 8609, 1, 5743, 1), (17213, 17, 8609, 1, 5743, 1),
  (17239, 17, 8627, 1, 5749, 1), (17257, 28, 8629, 1, 2467, 1), (17258, 28, 2879, 1, 2467, 1),
  (17259, 28, 2879, 1, 2467, 1), (17260, 28, 2879, 1, 2467, 1), (17261, 28, 2879, 1, 2467, 1),
  (17262, 28, 2879, 1, 2467, 1), (17263, 27, 2879, 1, 2467, 1), (17264, 26, 2879, 1, 2467, 1),
  (17265, 25, 8641, 1, 2467, 1), (17266, 24, 8641, 1, 2467, 1), (17267, 23, 8641, 1, 2467, 1),
  (17268, 22, 8641, 1, 3457, 1), (17269, 21, 8641, 1, 3457, 1), (17270, 20, 8641, 1, 3457, 1),
  (17271, 19, 8641, 1, 3457, 1), (17272, 18, 8641, 1, 3457, 1), (17273, 17, 8641, 1, 3457, 1),
  (17299, 17, 4327, 1, 3463, 1)
]

private lemma c17_28_ok_23 :
    checkChunk 17 28 c17_28_lad_23 c17_28_w2_23 = true := by
  decide

private lemma c17_28_23 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 16787 ≤ m) (hhi : m < 17359) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_23 hkLo hkHi
    (by rw [show firstVal c17_28_lad_23 = 16787 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_23 = 17359 by decide]; exact hhi)
    hnm

private def c17_28_lad_24 : List (ℕ × ℕ) :=
[
  (17359, 1), (17377, 1), (17383, 1), (17387, 1), (17389, 1), (17393, 1), (17401, 1), (17417, 1),
  (17419, 1), (17431, 1), (17443, 1), (17449, 1), (17467, 1), (17471, 1), (17477, 1), (17483, 1),
  (17489, 1), (17491, 1), (17497, 1), (17509, 1), (17519, 1), (17539, 1), (17551, 1), (17569, 1),
  (17573, 1), (17579, 1), (17581, 1), (17597, 1), (17599, 1), (17609, 1), (17623, 1), (17627, 1),
  (17657, 1), (17659, 1), (17669, 1), (17681, 1), (17683, 1), (17707, 1), (17713, 1), (17729, 1),
  (17737, 1), (17747, 1), (17749, 1), (17761, 1), (17783, 1), (17789, 1), (17791, 1), (17807, 1),
  (17827, 1), (17837, 1), (17839, 1), (17851, 1), (17863, 1), (17881, 1), (17891, 1), (17903, 1),
  (17909, 1), (17911, 1), (17921, 1), (17923, 1)
]

private def c17_28_w2_24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (17359, 17, 8681, 1, 5791, 1), (17449, 17, 8731, 1, 5821, 1), (17519, 19, 8761, 1, 5843, 1),
  (17520, 18, 8761, 1, 5843, 1), (17521, 17, 8761, 1, 5843, 1), (17551, 17, 8783, 1, 5851, 1),
  (17627, 28, 8821, 1, 5881, 1), (17628, 28, 8821, 1, 5881, 1), (17629, 27, 8821, 1, 5881, 1),
  (17630, 26, 8821, 1, 5881, 1), (17631, 25, 8821, 1, 5881, 1), (17632, 24, 8821, 1, 5881, 1),
  (17633, 23, 8821, 1, 5881, 1), (17634, 22, 8821, 1, 5881, 1), (17635, 21, 8821, 1, 5881, 1),
  (17636, 20, 8821, 1, 5881, 1), (17637, 19, 8821, 1, 5881, 1), (17638, 18, 8821, 1, 5881, 1),
  (17639, 17, 8821, 1, 5881, 1), (17683, 23, 8849, 1, 5897, 1), (17684, 22, 8849, 1, 5897, 1),
  (17685, 21, 8849, 1, 5897, 1), (17686, 20, 8849, 1, 5897, 1), (17687, 19, 8849, 1, 5897, 1),
  (17688, 18, 8849, 1, 5897, 1), (17689, 17, 8849, 1, 5897, 1), (17761, 21, 8887, 1, 5923, 1),
  (17762, 20, 8887, 1, 5923, 1), (17763, 19, 8887, 1, 5923, 1), (17764, 18, 8887, 1, 5927, 1),
  (17765, 17, 8887, 1, 5927, 1), (17807, 19, 5939, 1, 1619, 1), (17808, 18, 5939, 1, 1619, 1),
  (17809, 17, 5939, 1, 557, 1), (17863, 17, 8933, 1, 1051, 1)
]

private lemma c17_28_ok_24 :
    checkChunk 17 28 c17_28_lad_24 c17_28_w2_24 = true := by
  decide

private lemma c17_28_24 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 17359 ≤ m) (hhi : m < 17923) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_24 hkLo hkHi
    (by rw [show firstVal c17_28_lad_24 = 17359 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_24 = 17923 by decide]; exact hhi)
    hnm

private def c17_28_lad_25 : List (ℕ × ℕ) :=
[
  (17923, 1), (17929, 1), (17939, 1), (17957, 1), (17959, 1), (17971, 1), (17977, 1), (17981, 1),
  (17987, 1), (17989, 1), (18013, 1), (18041, 1), (18043, 1), (18047, 1), (18049, 1), (18059, 1),
  (18061, 1), (18077, 1), (18089, 1), (18097, 1), (18119, 1), (18121, 1), (18127, 1), (18131, 1),
  (18133, 1), (18143, 1), (18149, 1), (18169, 1), (18181, 1), (18191, 1), (18199, 1), (18211, 1),
  (18217, 1), (18223, 1), (18229, 1), (18233, 1), (18251, 1), (18253, 1), (18257, 1), (18269, 1),
  (18287, 1), (18289, 1), (18301, 1), (18307, 1), (18311, 1), (18313, 1), (18329, 1), (18341, 1),
  (18353, 1), (18367, 1), (18371, 1), (18379, 1), (18397, 1), (18401, 1), (18413, 1), (18427, 1),
  (18433, 1), (18439, 1), (18443, 1), (18451, 1)
]

private def c17_28_w2_25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (17939, 17, 8971, 1, 5981, 1), (17989, 23, 9001, 1, 1999, 1), (17990, 22, 9001, 1, 1999, 1),
  (17991, 21, 9001, 1, 1637, 1), (17992, 20, 9001, 1, 1637, 1), (17993, 19, 9001, 1, 1637, 1),
  (17994, 18, 9001, 1, 1637, 1), (17995, 17, 9001, 1, 1637, 1), (18013, 27, 9013, 1, 6007, 1),
  (18014, 26, 9013, 1, 6007, 1), (18015, 25, 9013, 1, 6007, 1), (18016, 24, 9013, 1, 6011, 1),
  (18017, 23, 9013, 1, 6011, 1), (18018, 22, 9013, 1, 6011, 1), (18019, 21, 9013, 1, 6011, 1),
  (18020, 20, 9013, 1, 6011, 1), (18021, 19, 9013, 1, 6011, 1), (18022, 18, 9013, 1, 6011, 1),
  (18023, 17, 9013, 1, 6011, 1), (18097, 21, 9049, 1, 6037, 1), (18098, 20, 6037, 1, 3623, 1),
  (18099, 19, 6037, 1, 3623, 1), (18100, 18, 6037, 1, 3623, 1), (18101, 17, 9059, 1, 6037, 1),
  (18149, 19, 6053, 1, 3631, 1), (18150, 18, 6053, 1, 3631, 1), (18151, 17, 6053, 1, 3631, 1),
  (18233, 17, 6079, 1, 4561, 1), (18269, 17, 9137, 1, 6091, 1), (18379, 17, 6131, 1, 4597, 1)
]

private lemma c17_28_ok_25 :
    checkChunk 17 28 c17_28_lad_25 c17_28_w2_25 = true := by
  decide

private lemma c17_28_25 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 17923 ≤ m) (hhi : m < 18451) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_25 hkLo hkHi
    (by rw [show firstVal c17_28_lad_25 = 17923 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_25 = 18451 by decide]; exact hhi)
    hnm

private def c17_28_lad_26 : List (ℕ × ℕ) :=
[
  (18451, 1), (18457, 1), (18461, 1), (18481, 1), (18493, 1), (18503, 1), (18517, 1), (18521, 1),
  (18523, 1), (18539, 1), (18541, 1), (18553, 1), (18583, 1), (18587, 1), (18593, 1), (18617, 1),
  (18637, 1), (18661, 1), (18671, 1), (18679, 1), (18691, 1), (18701, 1), (18713, 1), (18719, 1),
  (18731, 1), (18743, 1), (18749, 1), (18757, 1), (137, 2), (18773, 1), (18787, 1), (18793, 1),
  (18797, 1), (18803, 1), (18839, 1), (18859, 1), (18869, 1)
]

private def c17_28_w2_26 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (18461, 19, 9239, 1, 2053, 1), (18462, 18, 9239, 1, 2053, 1), (18463, 17, 9239, 1, 2053, 1),
  (18553, 28, 9283, 1, 2063, 1), (18554, 28, 9283, 1, 2063, 1), (18555, 27, 9283, 1, 2063, 1),
  (18556, 26, 9283, 1, 2063, 1), (18557, 25, 9283, 1, 2063, 1), (18558, 24, 9283, 1, 2063, 1),
  (18559, 23, 9283, 1, 2063, 1), (18560, 22, 9283, 1, 2063, 1), (18561, 21, 9283, 1, 2063, 1),
  (18562, 20, 9283, 1, 2063, 1), (18563, 19, 9283, 1, 2063, 1), (18564, 18, 9283, 1, 2063, 1),
  (18565, 17, 9283, 1, 2063, 1), (18593, 23, 6203, 1, 4651, 1), (18594, 22, 6203, 1, 4651, 1),
  (18595, 21, 6203, 1, 4651, 1), (18596, 20, 6203, 1, 4651, 1), (18597, 19, 6203, 1, 4651, 1),
  (18598, 18, 6203, 1, 4651, 1), (18599, 17, 6203, 1, 4651, 1), (18617, 19, 9311, 1, 6211, 1),
  (18618, 18, 9311, 1, 6211, 1), (18619, 17, 9311, 1, 6211, 1), (18637, 23, 9323, 1, 6217, 1),
  (18638, 22, 9323, 1, 6217, 1), (18639, 21, 9323, 1, 6217, 1), (18640, 20, 9323, 1, 6217, 1),
  (18641, 19, 9323, 1, 6217, 1), (18642, 18, 9323, 1, 6217, 1), (18643, 17, 9323, 1, 6217, 1),
  (18803, 28, 97, 2, 6271, 1), (18804, 28, 97, 2, 6271, 1), (18805, 28, 97, 2, 6271, 1),
  (18806, 28, 97, 2, 6271, 1), (18807, 28, 97, 2, 6271, 1), (18808, 28, 97, 2, 6271, 1),
  (18809, 28, 9413, 1, 6271, 1), (18810, 28, 9413, 1, 6271, 1), (18811, 27, 9413, 1, 6271, 1),
  (18812, 26, 9413, 1, 6271, 1), (18813, 25, 9413, 1, 2689, 1), (18814, 24, 9413, 1, 6277, 1),
  (18815, 23, 9413, 1, 6277, 1), (18816, 22, 9413, 1, 6277, 1), (18817, 21, 9413, 1, 6277, 1),
  (18818, 20, 9413, 1, 6277, 1), (18819, 19, 9413, 1, 6277, 1), (18820, 18, 9413, 1, 6277, 1),
  (18821, 17, 9419, 1, 6277, 1), (18839, 19, 9421, 1, 3769, 1), (18840, 18, 9421, 1, 3769, 1),
  (18841, 17, 9421, 1, 3769, 1)
]

private lemma c17_28_ok_26 :
    checkChunk 17 28 c17_28_lad_26 c17_28_w2_26 = true := by
  decide

private lemma c17_28_26 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 18451 ≤ m) (hhi : m < 18869) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_26 hkLo hkHi
    (by rw [show firstVal c17_28_lad_26 = 18451 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_26 = 18869 by decide]; exact hhi)
    hnm

private def c17_28_lad_27 : List (ℕ × ℕ) :=
[
  (18869, 1), (18899, 1), (18911, 1), (18913, 1), (18917, 1), (18919, 1), (18947, 1), (18959, 1),
  (18973, 1), (18979, 1), (19001, 1), (19009, 1), (19013, 1), (19031, 1), (19037, 1), (19051, 1),
  (19069, 1), (19073, 1), (19079, 1), (19081, 1), (19087, 1), (19121, 1), (19139, 1), (19141, 1),
  (19157, 1), (19163, 1), (19181, 1), (19183, 1), (19207, 1), (19211, 1), (19213, 1), (19219, 1),
  (19231, 1), (19237, 1), (19249, 1), (19259, 1), (19267, 1), (19273, 1), (19289, 1), (19301, 1),
  (19309, 1), (19319, 1), (139, 2), (19333, 1)
]

private def c17_28_w2_27 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (18869, 28, 9439, 1, 1259, 1), (18870, 28, 9439, 1, 1259, 1), (18871, 27, 9439, 1, 1259, 1),
  (18872, 26, 9439, 1, 1453, 1), (18873, 25, 9439, 1, 1453, 1), (18874, 24, 9439, 1, 2099, 1),
  (18875, 23, 9439, 1, 2099, 1), (18876, 22, 9439, 1, 2699, 1), (18877, 21, 9439, 1, 2699, 1),
  (18878, 20, 4723, 1, 3779, 1), (18879, 19, 4723, 1, 3779, 1), (18880, 18, 6299, 1, 4723, 1),
  (18881, 17, 6299, 1, 4723, 1), (18919, 27, 9467, 1, 6311, 1), (18920, 26, 9467, 1, 6311, 1),
  (18921, 25, 9467, 1, 6311, 1), (18922, 24, 9467, 1, 6311, 1), (18923, 23, 9467, 1, 6311, 1),
  (18924, 22, 9467, 1, 6311, 1), (18925, 21, 9467, 1, 6311, 1), (18926, 20, 9467, 1, 6311, 1),
  (18927, 19, 9467, 1, 6311, 1), (18928, 18, 9467, 1, 6311, 1), (18929, 17, 9473, 1, 6311, 1),
  (18979, 21, 9497, 1, 6329, 1), (18980, 20, 9497, 1, 6329, 1), (18981, 19, 9497, 1, 6329, 1),
  (18982, 18, 9497, 1, 6329, 1), (18983, 17, 9497, 1, 6329, 1), (19013, 17, 9511, 1, 6343, 1),
  (19051, 17, 9533, 1, 6353, 1), (19087, 28, 9551, 1, 6367, 1), (19088, 28, 9551, 1, 6367, 1),
  (19089, 28, 9551, 1, 6367, 1), (19090, 28, 9551, 1, 6367, 1), (19091, 28, 9551, 1, 6367, 1),
  (19092, 28, 9551, 1, 6367, 1), (19093, 27, 9551, 1, 6367, 1), (19094, 26, 9551, 1, 6367, 1),
  (19095, 25, 9551, 1, 6367, 1), (19096, 24, 9551, 1, 6367, 1), (19097, 23, 9551, 1, 6367, 1),
  (19098, 22, 9551, 1, 6367, 1), (19099, 21, 9551, 1, 6367, 1), (19100, 20, 9551, 1, 6367, 1),
  (19101, 19, 9551, 1, 3823, 1), (19102, 18, 6373, 1, 3823, 1), (19103, 17, 6373, 1, 3823, 1),
  (19121, 17, 6379, 1, 4783, 1), (19163, 17, 9587, 1, 6389, 1), (19183, 23, 6397, 1, 4799, 1),
  (19184, 22, 6397, 1, 4799, 1), (19185, 21, 9601, 1, 6397, 1), (19186, 20, 9601, 1, 6397, 1),
  (19187, 19, 9601, 1, 6397, 1), (19188, 18, 9601, 1, 6397, 1), (19189, 17, 9601, 1, 6397, 1)
]

private lemma c17_28_ok_27 :
    checkChunk 17 28 c17_28_lad_27 c17_28_w2_27 = true := by
  decide

private lemma c17_28_27 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 18869 ≤ m) (hhi : m < 19333) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_27 hkLo hkHi
    (by rw [show firstVal c17_28_lad_27 = 18869 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_27 = 19333 by decide]; exact hhi)
    hnm

private def c17_28_lad_28 : List (ℕ × ℕ) :=
[
  (19333, 1), (19373, 1), (19379, 1), (19381, 1), (19387, 1), (19391, 1), (19403, 1), (19417, 1),
  (19421, 1), (19423, 1), (19427, 1), (19429, 1), (19433, 1), (19441, 1), (19447, 1), (19457, 1),
  (19463, 1), (19469, 1), (19471, 1), (19477, 1), (19483, 1), (19489, 1), (19501, 1), (19507, 1),
  (19531, 1), (19541, 1), (19543, 1), (19553, 1), (19559, 1), (19571, 1), (19577, 1), (19583, 1),
  (19597, 1), (19603, 1), (19609, 1)
]

private def c17_28_w2_28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (19333, 28, 6449, 1, 2417, 1), (19334, 28, 6449, 1, 2417, 1), (19335, 28, 6449, 1, 2417, 1),
  (19336, 28, 6451, 1, 1759, 1), (19337, 28, 9677, 1, 6451, 1), (19338, 28, 9677, 1, 6451, 1),
  (19339, 28, 9677, 1, 6451, 1), (19340, 28, 9677, 1, 6451, 1), (19341, 28, 9679, 1, 6451, 1),
  (19342, 28, 9679, 1, 6451, 1), (19343, 28, 9679, 1, 6451, 1), (19344, 28, 9679, 1, 6451, 1),
  (19345, 27, 9679, 1, 6451, 1), (19346, 26, 9679, 1, 6451, 1), (19347, 25, 9679, 1, 6451, 1),
  (19348, 24, 9679, 1, 6451, 1), (19349, 23, 9679, 1, 6451, 1), (19350, 22, 9679, 1, 6451, 1),
  (19351, 21, 9679, 1, 6451, 1), (19352, 20, 9679, 1, 6451, 1), (19353, 19, 9679, 1, 2767, 1),
  (19354, 18, 9679, 1, 2767, 1), (19355, 17, 9679, 1, 2767, 1), (19507, 23, 4877, 1, 2789, 1),
  (19508, 22, 3253, 1, 2789, 1), (19509, 21, 3253, 1, 2789, 1), (19510, 20, 3253, 1, 2789, 1),
  (19511, 19, 3253, 1, 2789, 1), (19512, 18, 3253, 1, 2789, 1), (19513, 17, 3253, 1, 2789, 1)
]

private lemma c17_28_ok_28 :
    checkChunk 17 28 c17_28_lad_28 c17_28_w2_28 = true := by
  decide

private lemma c17_28_28 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 19333 ≤ m) (hhi : m < 19609) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_28 hkLo hkHi
    (by rw [show firstVal c17_28_lad_28 = 19333 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_28 = 19609 by decide]; exact hhi)
    hnm

private def c17_28_lad_29 : List (ℕ × ℕ) :=
[
  (19609, 1), (19661, 1), (19681, 1), (3, 9), (19687, 1), (19697, 1), (19699, 1), (19709, 1),
  (19717, 1), (19727, 1), (19739, 1), (19751, 1), (19753, 1), (19759, 1), (19763, 1), (19777, 1),
  (19793, 1), (19801, 1), (19813, 1), (19819, 1), (19841, 1), (19843, 1), (19853, 1), (19861, 1),
  (19867, 1), (19889, 1), (19891, 1), (19913, 1), (19919, 1), (19927, 1), (19937, 1), (19949, 1),
  (19961, 1), (19963, 1), (19973, 1), (19979, 1), (19991, 1), (19993, 1), (19997, 1), (20011, 1),
  (20021, 1), (20023, 1), (20029, 1), (20047, 1), (20051, 1), (20063, 1), (20071, 1), (20089, 1),
  (20101, 1), (20107, 1), (20113, 1), (20117, 1), (20123, 1), (20129, 1), (20143, 1), (20147, 1),
  (20149, 1), (20161, 1), (20173, 1), (20177, 1)
]

private def c17_28_w2_29 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (19609, 28, 9811, 1, 3923, 1), (19610, 28, 9811, 1, 3923, 1), (19611, 28, 9811, 1, 3923, 1),
  (19612, 28, 9811, 1, 3923, 1), (19613, 28, 9811, 1, 3923, 1), (19614, 28, 9811, 1, 3923, 1),
  (19615, 28, 9811, 1, 2803, 1), (19616, 28, 9811, 1, 2803, 1), (19617, 28, 9817, 1, 2803, 1),
  (19618, 28, 9817, 1, 2803, 1), (19619, 28, 9817, 1, 2803, 1), (19620, 28, 9817, 1, 2803, 1),
  (19621, 28, 9817, 1, 1033, 1), (19622, 28, 9817, 1, 1033, 1), (19623, 28, 9817, 1, 1033, 1),
  (19624, 28, 9817, 1, 6547, 1), (19625, 28, 9817, 1, 6547, 1), (19626, 28, 9817, 1, 6547, 1),
  (19627, 28, 9817, 1, 6547, 1), (19628, 28, 9817, 1, 6547, 1), (19629, 28, 9817, 1, 6547, 1),
  (19630, 28, 9817, 1, 6547, 1), (19631, 28, 9817, 1, 6547, 1), (19632, 28, 9817, 1, 6547, 1),
  (19633, 27, 9817, 1, 6547, 1), (19634, 26, 6547, 1, 4909, 1), (19635, 25, 6547, 1, 17, 3),
  (19636, 24, 6551, 1, 17, 3), (19637, 23, 6551, 1, 17, 3), (19638, 22, 6551, 1, 17, 3),
  (19639, 21, 6551, 1, 17, 3), (19640, 20, 6551, 1, 17, 3), (19641, 19, 9829, 1, 6551, 1),
  (19642, 18, 9829, 1, 6553, 1), (19643, 17, 9829, 1, 6553, 1), (19661, 19, 9839, 1, 53, 2),
  (19662, 18, 9839, 1, 53, 2), (19663, 17, 9839, 1, 1789, 1), (19819, 21, 6607, 1, 4957, 1),
  (19820, 20, 6607, 1, 4957, 1), (19821, 19, 4957, 1, 3967, 1), (19822, 18, 4957, 1, 3967, 1),
  (19823, 17, 4957, 1, 3967, 1), (19867, 21, 9941, 1, 47, 2), (19868, 20, 9941, 1, 47, 2),
  (19869, 19, 9941, 1, 47, 2), (19870, 18, 9941, 1, 47, 2), (19871, 17, 9941, 1, 47, 2),
  (19891, 21, 9949, 1, 2843, 1), (19892, 20, 9949, 1, 2843, 1), (19893, 19, 9949, 1, 2843, 1),
  (19894, 18, 9949, 1, 6637, 1), (19895, 17, 9949, 1, 6637, 1), (20029, 17, 6679, 1, 5011, 1),
  (20071, 17, 10039, 1, 6691, 1)
]

private lemma c17_28_ok_29 :
    checkChunk 17 28 c17_28_lad_29 c17_28_w2_29 = true := by
  decide

private lemma c17_28_29 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 19609 ≤ m) (hhi : m < 20177) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_29 hkLo hkHi
    (by rw [show firstVal c17_28_lad_29 = 19609 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_29 = 20177 by decide]; exact hhi)
    hnm

private def c17_28_lad_30 : List (ℕ × ℕ) :=
[
  (20177, 1), (20183, 1), (20201, 1), (20219, 1), (20231, 1), (20233, 1), (20249, 1), (20261, 1),
  (20269, 1), (20287, 1), (20297, 1), (20323, 1), (20327, 1), (20333, 1), (20341, 1), (20347, 1),
  (20353, 1), (20357, 1), (20359, 1), (20369, 1), (20389, 1), (20393, 1), (20399, 1), (20407, 1),
  (20411, 1), (20431, 1), (20441, 1), (20443, 1), (20477, 1), (20479, 1), (20483, 1), (20507, 1),
  (20509, 1), (20521, 1), (20533, 1), (20543, 1), (20549, 1), (20551, 1), (20563, 1), (20593, 1),
  (20599, 1), (20611, 1), (20627, 1), (20639, 1), (20641, 1), (20663, 1)
]

private def c17_28_w2_30 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (20183, 17, 10099, 1, 6733, 1), (20201, 17, 10103, 1, 6737, 1), (20269, 17, 10141, 1, 6761, 1),
  (20297, 25, 10151, 1, 1069, 1), (20298, 24, 10151, 1, 1069, 1), (20299, 23, 10151, 1, 1069, 1),
  (20300, 22, 10151, 1, 1847, 1), (20301, 21, 10159, 1, 1847, 1), (20302, 20, 10159, 1, 1847, 1),
  (20303, 19, 10159, 1, 1847, 1), (20304, 18, 10159, 1, 2903, 1), (20305, 17, 10159, 1, 2903, 1),
  (20369, 19, 10193, 1, 6793, 1), (20370, 18, 10193, 1, 6793, 1), (20371, 17, 10193, 1, 6793, 1),
  (20411, 19, 10211, 1, 2917, 1), (20412, 18, 10211, 1, 2917, 1), (20413, 17, 10211, 1, 2917, 1),
  (20443, 28, 10223, 1, 4091, 1), (20444, 28, 10223, 1, 4091, 1), (20445, 28, 10223, 1, 4091, 1),
  (20446, 28, 5113, 1, 4091, 1), (20447, 28, 5113, 1, 4091, 1), (20448, 28, 5113, 1, 4093, 1),
  (20449, 27, 5113, 1, 4093, 1), (20450, 26, 5113, 1, 4093, 1), (20451, 25, 5113, 1, 4093, 1),
  (20452, 24, 6823, 1, 4093, 1), (20453, 23, 6823, 1, 4093, 1), (20454, 22, 6823, 1, 4093, 1),
  (20455, 21, 6823, 1, 4093, 1), (20456, 20, 6823, 1, 4093, 1), (20457, 19, 6823, 1, 4093, 1),
  (20458, 18, 6823, 1, 4093, 1), (20459, 17, 6823, 1, 5119, 1), (20483, 23, 10247, 1, 6833, 1),
  (20484, 22, 10247, 1, 6833, 1), (20485, 21, 10247, 1, 6833, 1), (20486, 20, 10247, 1, 6833, 1),
  (20487, 19, 10247, 1, 6833, 1), (20488, 18, 10247, 1, 6833, 1), (20489, 17, 10253, 1, 6833, 1),
  (20563, 28, 10289, 1, 19, 3), (20564, 28, 10289, 1, 19, 3), (20565, 27, 10289, 1, 19, 3),
  (20566, 26, 10289, 1, 19, 3), (20567, 25, 10289, 1, 19, 3), (20568, 24, 10289, 1, 19, 3),
  (20569, 23, 10289, 1, 19, 3), (20570, 22, 10289, 1, 19, 3), (20571, 21, 10289, 1, 19, 3),
  (20572, 20, 10289, 1, 6863, 1), (20573, 19, 10289, 1, 6863, 1), (20574, 18, 10289, 1, 6863, 1),
  (20575, 17, 10289, 1, 6863, 1), (20641, 21, 10321, 1, 6883, 1), (20642, 20, 6883, 1, 4129, 1),
  (20643, 19, 6883, 1, 4129, 1), (20644, 18, 6883, 1, 4129, 1), (20645, 17, 10331, 1, 6883, 1)
]

private lemma c17_28_ok_30 :
    checkChunk 17 28 c17_28_lad_30 c17_28_w2_30 = true := by
  decide

private lemma c17_28_30 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 20177 ≤ m) (hhi : m < 20663) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_30 hkLo hkHi
    (by rw [show firstVal c17_28_lad_30 = 20177 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_30 = 20663 by decide]; exact hhi)
    hnm

private def c17_28_lad_31 : List (ℕ × ℕ) :=
[
  (20663, 1), (20681, 1), (20693, 1), (20707, 1), (20717, 1), (20719, 1), (20731, 1), (20743, 1),
  (20747, 1), (20749, 1), (20753, 1), (20759, 1), (20771, 1), (20773, 1), (20789, 1), (20807, 1),
  (20809, 1), (20849, 1), (20857, 1), (20873, 1), (20879, 1), (20887, 1), (20897, 1), (20899, 1),
  (20903, 1), (20921, 1), (20929, 1), (20939, 1), (20947, 1), (20959, 1), (20963, 1), (20981, 1),
  (20983, 1), (21001, 1), (21011, 1), (21013, 1), (21017, 1), (21019, 1), (21023, 1), (21031, 1),
  (21059, 1), (21061, 1), (21067, 1), (21089, 1), (21101, 1), (21107, 1), (21121, 1), (21139, 1),
  (21143, 1), (21149, 1), (21157, 1), (21163, 1), (21169, 1), (21179, 1), (21187, 1), (21191, 1),
  (21193, 1), (21211, 1), (21221, 1), (21227, 1)
]

private def c17_28_w2_31 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (20663, 17, 10337, 1, 83, 2), (20789, 17, 10399, 1, 4159, 1), (20809, 28, 3469, 1, 1601, 1),
  (20810, 28, 3469, 1, 1601, 1), (20811, 28, 3469, 1, 1601, 1), (20812, 28, 3469, 1, 1601, 1),
  (20813, 28, 3469, 1, 443, 1), (20814, 28, 2083, 1, 631, 1), (20815, 28, 2083, 1, 631, 1),
  (20816, 28, 2083, 1, 631, 1), (20817, 28, 2083, 1, 631, 1), (20818, 28, 2083, 1, 631, 1),
  (20819, 28, 5209, 1, 631, 1), (20820, 28, 5209, 1, 631, 1), (20821, 27, 5209, 1, 631, 1),
  (20822, 26, 5209, 1, 631, 1), (20823, 25, 5209, 1, 563, 1), (20824, 24, 6947, 1, 5209, 1),
  (20825, 23, 6947, 1, 5209, 1), (20826, 22, 6947, 1, 5209, 1), (20827, 21, 6947, 1, 5209, 1),
  (20828, 20, 6947, 1, 5209, 1), (20829, 19, 6947, 1, 5209, 1), (20830, 18, 6949, 1, 5209, 1),
  (20831, 17, 6949, 1, 5209, 1), (20903, 17, 10459, 1, 6971, 1), (20963, 17, 10487, 1, 6991, 1),
  (20983, 17, 10499, 1, 6997, 1), (21031, 27, 7013, 1, 5261, 1), (21032, 26, 7013, 1, 5261, 1),
  (21033, 25, 7013, 1, 5261, 1), (21034, 24, 7013, 1, 5261, 1), (21035, 23, 7013, 1, 5261, 1),
  (21036, 22, 7013, 1, 5261, 1), (21037, 21, 7013, 1, 5261, 1), (21038, 20, 7013, 1, 5261, 1),
  (21039, 19, 5261, 1, 4211, 1), (21040, 18, 7019, 1, 5261, 1), (21041, 17, 10529, 1, 7019, 1),
  (21067, 21, 7027, 1, 3011, 1), (21068, 20, 7027, 1, 4217, 1), (21069, 19, 7027, 1, 4217, 1),
  (21070, 18, 7027, 1, 4217, 1), (21071, 17, 7027, 1, 4217, 1), (21121, 17, 10567, 1, 7043, 1),
  (21193, 17, 10601, 1, 7069, 1)
]

private lemma c17_28_ok_31 :
    checkChunk 17 28 c17_28_lad_31 c17_28_w2_31 = true := by
  decide

private lemma c17_28_31 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 20663 ≤ m) (hhi : m < 21227) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_31 hkLo hkHi
    (by rw [show firstVal c17_28_lad_31 = 20663 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_31 = 21227 by decide]; exact hhi)
    hnm

private def c17_28_lad_32 : List (ℕ × ℕ) :=
[
  (21227, 1), (21247, 1), (21269, 1), (21277, 1), (21283, 1), (21313, 1), (21317, 1), (21319, 1),
  (21323, 1), (21341, 1), (21347, 1), (21377, 1), (21379, 1), (21383, 1), (21391, 1), (21397, 1),
  (21401, 1), (21407, 1), (21419, 1), (21433, 1), (21467, 1), (21481, 1), (21487, 1), (21491, 1),
  (21493, 1), (21499, 1), (21503, 1), (21517, 1), (21521, 1), (21523, 1), (21529, 1)
]

private def c17_28_w2_32 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (21227, 19, 7079, 1, 5309, 1), (21228, 18, 7079, 1, 5309, 1), (21229, 17, 7079, 1, 5309, 1),
  (21247, 21, 10631, 1, 3037, 1), (21248, 20, 10631, 1, 4253, 1), (21249, 19, 10631, 1, 4253, 1),
  (21250, 18, 10631, 1, 4253, 1), (21251, 17, 10631, 1, 4253, 1), (21283, 28, 5323, 1, 4259, 1),
  (21284, 28, 5323, 1, 4259, 1), (21285, 27, 10651, 1, 4259, 1), (21286, 26, 10651, 1, 4259, 1),
  (21287, 25, 10651, 1, 4259, 1), (21288, 24, 10651, 1, 4261, 1), (21289, 23, 10651, 1, 4261, 1),
  (21290, 22, 10651, 1, 4261, 1), (21291, 21, 10651, 1, 4261, 1), (21292, 20, 10651, 1, 7103, 1),
  (21293, 19, 10651, 1, 7103, 1), (21294, 18, 10651, 1, 7103, 1), (21295, 17, 10651, 1, 7103, 1),
  (21323, 17, 10667, 1, 7109, 1), (21347, 28, 7121, 1, 4271, 1), (21348, 28, 7121, 1, 4273, 1),
  (21349, 27, 7121, 1, 4273, 1), (21350, 26, 7121, 1, 4273, 1), (21351, 25, 7121, 1, 4273, 1),
  (21352, 24, 7121, 1, 4273, 1), (21353, 23, 7121, 1, 4273, 1), (21354, 22, 7121, 1, 4273, 1),
  (21355, 21, 7121, 1, 4273, 1), (21356, 20, 7121, 1, 4273, 1), (21357, 19, 10687, 1, 7121, 1),
  (21358, 18, 10687, 1, 7121, 1), (21359, 17, 10687, 1, 7121, 1), (21433, 28, 10723, 1, 4289, 1),
  (21434, 28, 10723, 1, 4289, 1), (21435, 28, 10723, 1, 4289, 1), (21436, 28, 10723, 1, 7151, 1),
  (21437, 28, 10723, 1, 7151, 1), (21438, 28, 10723, 1, 7151, 1), (21439, 27, 10723, 1, 7151, 1),
  (21440, 26, 10723, 1, 7151, 1), (21441, 25, 10729, 1, 7151, 1), (21442, 24, 10729, 1, 7151, 1),
  (21443, 23, 10729, 1, 7151, 1), (21444, 22, 10729, 1, 7151, 1), (21445, 21, 10729, 1, 7151, 1),
  (21446, 20, 10729, 1, 7151, 1), (21447, 19, 10729, 1, 7151, 1), (21448, 18, 10729, 1, 7151, 1),
  (21449, 17, 10733, 1, 7151, 1)
]

private lemma c17_28_ok_32 :
    checkChunk 17 28 c17_28_lad_32 c17_28_w2_32 = true := by
  decide

private lemma c17_28_32 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 21227 ≤ m) (hhi : m < 21529) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_32 hkLo hkHi
    (by rw [show firstVal c17_28_lad_32 = 21227 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_32 = 21529 by decide]; exact hhi)
    hnm

private def c17_28_lad_33 : List (ℕ × ℕ) :=
[
  (21529, 1), (21557, 1), (21559, 1), (21563, 1), (21569, 1), (21577, 1), (21587, 1), (21589, 1),
  (21599, 1), (21601, 1), (21611, 1), (21613, 1), (21617, 1), (21647, 1), (21649, 1), (21661, 1),
  (21673, 1), (21683, 1), (21701, 1), (21713, 1), (21727, 1), (21737, 1), (21739, 1), (21751, 1),
  (21757, 1), (21767, 1), (21773, 1), (21787, 1), (21799, 1), (21803, 1), (21817, 1), (21821, 1),
  (21839, 1), (21841, 1), (21851, 1), (21859, 1), (21863, 1), (21871, 1), (21881, 1), (21893, 1),
  (21911, 1), (21929, 1), (21937, 1), (21943, 1), (21961, 1), (21977, 1), (21991, 1), (21997, 1),
  (22003, 1), (22013, 1), (22027, 1), (22031, 1), (22037, 1), (22039, 1), (22051, 1), (22063, 1),
  (22067, 1), (22073, 1), (22079, 1), (22091, 1)
]

private def c17_28_w2_33 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (21529, 27, 10771, 1, 7177, 1), (21530, 26, 10771, 1, 7177, 1), (21531, 25, 10771, 1, 2393, 1),
  (21532, 24, 10771, 1, 2393, 1), (21533, 23, 10771, 1, 2393, 1), (21534, 22, 10771, 1, 2393, 1),
  (21535, 21, 10771, 1, 2393, 1), (21536, 20, 10771, 1, 3079, 1), (21537, 19, 10771, 1, 3079, 1),
  (21538, 18, 10771, 1, 3079, 1), (21539, 17, 10771, 1, 3079, 1), (21617, 28, 7211, 1, 5407, 1),
  (21618, 28, 7211, 1, 5407, 1), (21619, 27, 7211, 1, 5407, 1), (21620, 26, 7211, 1, 5407, 1),
  (21621, 25, 7211, 1, 5407, 1), (21622, 24, 7213, 1, 5407, 1), (21623, 23, 7213, 1, 5407, 1),
  (21624, 22, 7213, 1, 5407, 1), (21625, 21, 7213, 1, 5407, 1), (21626, 20, 7213, 1, 5407, 1),
  (21627, 19, 7213, 1, 5407, 1), (21628, 18, 7213, 1, 4327, 1), (21629, 17, 7213, 1, 4327, 1),
  (21683, 17, 10847, 1, 7229, 1), (21821, 17, 3637, 1, 3119, 1), (21893, 17, 10949, 1, 1153, 1),
  (21911, 17, 10957, 1, 7309, 1), (21943, 17, 10979, 1, 4391, 1)
]

private lemma c17_28_ok_33 :
    checkChunk 17 28 c17_28_lad_33 c17_28_w2_33 = true := by
  decide

private lemma c17_28_33 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 21529 ≤ m) (hhi : m < 22091) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_33 hkLo hkHi
    (by rw [show firstVal c17_28_lad_33 = 21529 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_33 = 22091 by decide]; exact hhi)
    hnm

private def c17_28_lad_34 : List (ℕ × ℕ) :=
[
  (22091, 1), (22093, 1), (22109, 1), (22111, 1), (22123, 1), (22129, 1), (22133, 1), (22147, 1),
  (22153, 1), (22157, 1), (22159, 1), (22171, 1), (22189, 1), (22193, 1), (149, 2), (22229, 1),
  (22247, 1), (22259, 1), (22271, 1), (22273, 1), (22277, 1), (22279, 1), (22283, 1), (22291, 1),
  (22303, 1), (22307, 1), (22343, 1), (22349, 1), (22367, 1), (22369, 1), (22381, 1), (22391, 1),
  (22397, 1), (22409, 1), (22433, 1), (22441, 1), (22447, 1), (22453, 1), (22469, 1), (22481, 1),
  (22483, 1), (22501, 1), (22511, 1), (22531, 1), (22541, 1), (22543, 1), (22549, 1), (22567, 1),
  (22571, 1), (22573, 1)
]

private def c17_28_w2_34 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (22171, 17, 11093, 1, 7393, 1), (22201, 27, 4441, 1, 3701, 1), (22202, 26, 4441, 1, 3701, 1),
  (22203, 25, 4441, 1, 3701, 1), (22204, 24, 4441, 1, 3701, 1), (22205, 23, 3701, 1, 1709, 1),
  (22206, 22, 2777, 1, 1709, 1), (22207, 21, 2777, 1, 1709, 1), (22208, 20, 2777, 1, 1709, 1),
  (22209, 19, 11113, 1, 1709, 1), (22210, 18, 11113, 1, 1709, 1), (22211, 17, 11113, 1, 1709, 1),
  (22229, 17, 11119, 1, 7411, 1), (22307, 28, 11161, 1, 4463, 1), (22308, 28, 11161, 1, 4463, 1),
  (22309, 28, 11161, 1, 4463, 1), (22310, 28, 11161, 1, 4463, 1), (22311, 28, 11161, 1, 4463, 1),
  (22312, 28, 11161, 1, 4463, 1), (22313, 28, 11161, 1, 4463, 1), (22314, 28, 11161, 1, 4463, 1),
  (22315, 27, 11161, 1, 2029, 1), (22316, 26, 11161, 1, 2029, 1), (22317, 25, 11161, 1, 2029, 1),
  (22318, 24, 11161, 1, 2029, 1), (22319, 23, 11161, 1, 1489, 1), (22320, 22, 11161, 1, 3191, 1),
  (22321, 21, 11161, 1, 3191, 1), (22322, 20, 5581, 1, 3191, 1), (22323, 19, 5581, 1, 3191, 1),
  (22324, 18, 61, 2, 3191, 1), (22325, 17, 11171, 1, 3191, 1), (22349, 17, 11177, 1, 7451, 1),
  (22409, 23, 11213, 1, 4483, 1), (22410, 22, 11213, 1, 4483, 1), (22411, 21, 11213, 1, 4483, 1),
  (22412, 20, 11213, 1, 4483, 1), (22413, 19, 11213, 1, 4483, 1), (22414, 18, 11213, 1, 7477, 1),
  (22415, 17, 11213, 1, 7477, 1), (22483, 17, 11243, 1, 7499, 1), (22511, 19, 11261, 1, 7507, 1),
  (22512, 18, 11261, 1, 7507, 1), (22513, 17, 11261, 1, 7507, 1), (22549, 17, 11279, 1, 7517, 1)
]

private lemma c17_28_ok_34 :
    checkChunk 17 28 c17_28_lad_34 c17_28_w2_34 = true := by
  decide

private lemma c17_28_34 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 22091 ≤ m) (hhi : m < 22573) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_34 hkLo hkHi
    (by rw [show firstVal c17_28_lad_34 = 22091 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_34 = 22573 by decide]; exact hhi)
    hnm

private def c17_28_lad_35 : List (ℕ × ℕ) :=
[
  (22573, 1), (22613, 1), (22619, 1), (22621, 1), (22637, 1), (22639, 1), (22643, 1), (22651, 1),
  (22669, 1), (22679, 1), (22691, 1), (22697, 1), (22699, 1), (22709, 1), (22717, 1), (22721, 1),
  (22727, 1), (22739, 1), (22741, 1), (22751, 1), (22769, 1), (22777, 1), (22783, 1), (22787, 1),
  (151, 2), (22807, 1), (22811, 1), (22817, 1), (22853, 1), (22859, 1), (22861, 1), (22871, 1),
  (22877, 1), (22901, 1), (22907, 1), (22921, 1), (22937, 1), (22943, 1), (22961, 1), (22963, 1),
  (22973, 1), (22993, 1), (23003, 1), (23011, 1), (23017, 1), (23021, 1), (23027, 1), (23029, 1),
  (23039, 1), (23041, 1), (23053, 1), (23057, 1), (23059, 1), (23063, 1), (23071, 1), (23081, 1),
  (23087, 1), (23099, 1), (23117, 1), (23131, 1)
]

private def c17_28_w2_35 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (22573, 28, 11287, 1, 7529, 1), (22574, 28, 7529, 1, 5647, 1), (22575, 28, 7529, 1, 5647, 1),
  (22576, 28, 7529, 1, 5647, 1), (22577, 28, 7529, 1, 5647, 1), (22578, 28, 7529, 1, 5647, 1),
  (22579, 28, 7529, 1, 5647, 1), (22580, 28, 7529, 1, 5647, 1), (22581, 28, 11299, 1, 7529, 1),
  (22582, 28, 11299, 1, 7529, 1), (22583, 28, 11299, 1, 7529, 1), (22584, 28, 11299, 1, 7529, 1),
  (22585, 27, 11299, 1, 7529, 1), (22586, 26, 11299, 1, 7529, 1), (22587, 25, 11299, 1, 4519, 1),
  (22588, 24, 11299, 1, 4519, 1), (22589, 23, 11299, 1, 4519, 1), (22590, 22, 11299, 1, 4519, 1),
  (22591, 21, 11299, 1, 4519, 1), (22592, 20, 11299, 1, 4519, 1), (22593, 19, 11299, 1, 4519, 1),
  (22594, 18, 11299, 1, 7537, 1), (22595, 17, 11299, 1, 7537, 1), (22651, 17, 11329, 1, 1511, 1),
  (22751, 17, 11383, 1, 7589, 1), (22817, 28, 11411, 1, 7607, 1), (22818, 28, 11411, 1, 7607, 1),
  (22819, 28, 11411, 1, 7607, 1), (22820, 28, 11411, 1, 7607, 1), (22821, 28, 11411, 1, 4567, 1),
  (22822, 28, 4567, 1, 1427, 1), (22823, 28, 4567, 1, 1427, 1), (22824, 28, 4567, 1, 1427, 1),
  (22825, 27, 4567, 1, 1427, 1), (22826, 26, 4567, 1, 1427, 1), (22827, 25, 5711, 1, 4567, 1),
  (22828, 24, 5711, 1, 4567, 1), (22829, 23, 11423, 1, 4567, 1), (22830, 22, 11423, 1, 4567, 1),
  (22831, 21, 11423, 1, 4567, 1), (22832, 20, 11423, 1, 4567, 1), (22833, 19, 11423, 1, 4567, 1),
  (22834, 18, 11423, 1, 4567, 1), (22835, 17, 11423, 1, 2539, 1), (22877, 23, 11447, 1, 2543, 1),
  (22878, 22, 11447, 1, 2543, 1), (22879, 21, 11447, 1, 2543, 1), (22880, 20, 11447, 1, 3271, 1),
  (22881, 19, 107, 2, 3271, 1), (22882, 18, 107, 2, 3271, 1), (22883, 17, 107, 2, 3271, 1),
  (22943, 17, 7649, 1, 5737, 1), (22973, 19, 11491, 1, 4597, 1), (22974, 18, 11491, 1, 4597, 1),
  (22975, 17, 11491, 1, 4597, 1), (23099, 17, 11551, 1, 7703, 1)
]

private lemma c17_28_ok_35 :
    checkChunk 17 28 c17_28_lad_35 c17_28_w2_35 = true := by
  decide

private lemma c17_28_35 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 22573 ≤ m) (hhi : m < 23131) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_35 hkLo hkHi
    (by rw [show firstVal c17_28_lad_35 = 22573 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_35 = 23131 by decide]; exact hhi)
    hnm

private def c17_28_lad_36 : List (ℕ × ℕ) :=
[
  (23131, 1), (23143, 1), (23159, 1), (23167, 1), (23173, 1), (23189, 1), (23197, 1), (23201, 1),
  (23203, 1), (23209, 1), (23227, 1), (23251, 1), (23269, 1), (23279, 1), (23291, 1), (23293, 1),
  (23297, 1), (23311, 1), (23321, 1), (23327, 1), (23333, 1), (23339, 1), (23357, 1), (23369, 1),
  (23371, 1), (23399, 1), (23417, 1), (23431, 1), (23447, 1), (23459, 1), (23473, 1), (23497, 1),
  (23509, 1), (23531, 1), (23537, 1), (23539, 1), (23549, 1), (23557, 1), (23561, 1), (23563, 1),
  (23567, 1), (23581, 1), (23593, 1), (23599, 1), (23603, 1), (23609, 1), (23623, 1), (23627, 1),
  (23629, 1), (23633, 1), (23663, 1), (23669, 1), (23671, 1), (23677, 1), (23687, 1), (23689, 1),
  (23719, 1)
]

private def c17_28_w2_36 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (23209, 17, 7741, 1, 4643, 1), (23227, 23, 11621, 1, 3319, 1), (23228, 22, 11621, 1, 4649, 1),
  (23229, 21, 11621, 1, 4649, 1), (23230, 20, 11621, 1, 4649, 1), (23231, 19, 11621, 1, 4649, 1),
  (23232, 18, 11621, 1, 4649, 1), (23233, 17, 11621, 1, 4649, 1), (23251, 17, 11633, 1, 7753, 1),
  (23339, 17, 11677, 1, 1373, 1), (23371, 27, 11689, 1, 7793, 1), (23372, 26, 11689, 1, 7793, 1),
  (23373, 25, 11689, 1, 7793, 1), (23374, 24, 11689, 1, 7793, 1), (23375, 23, 11689, 1, 7793, 1),
  (23376, 22, 11689, 1, 7793, 1), (23377, 21, 11689, 1, 7793, 1), (23378, 20, 7793, 1, 4679, 1),
  (23379, 19, 5849, 1, 4679, 1), (23380, 18, 5849, 1, 4679, 1), (23381, 17, 11699, 1, 4679, 1),
  (23399, 17, 11701, 1, 3343, 1), (23473, 23, 11743, 1, 7829, 1), (23474, 22, 11743, 1, 7829, 1),
  (23475, 21, 11743, 1, 7829, 1), (23476, 20, 11743, 1, 7829, 1), (23477, 19, 11743, 1, 7829, 1),
  (23478, 18, 11743, 1, 7829, 1), (23479, 17, 11743, 1, 7829, 1), (23509, 21, 7841, 1, 5881, 1),
  (23510, 20, 7841, 1, 5881, 1), (23511, 19, 7841, 1, 5881, 1), (23512, 18, 7841, 1, 5881, 1),
  (23513, 17, 7841, 1, 5881, 1), (23633, 28, 11821, 1, 7883, 1), (23634, 28, 11821, 1, 7883, 1),
  (23635, 27, 11821, 1, 7883, 1), (23636, 26, 11821, 1, 7883, 1), (23637, 25, 11827, 1, 7883, 1),
  (23638, 24, 11827, 1, 7883, 1), (23639, 23, 11827, 1, 7883, 1), (23640, 22, 11827, 1, 7883, 1),
  (23641, 21, 11827, 1, 7883, 1), (23642, 20, 11827, 1, 7883, 1), (23643, 19, 11827, 1, 7883, 1),
  (23644, 18, 11827, 1, 7883, 1), (23645, 17, 11831, 1, 7883, 1), (23689, 28, 7901, 1, 5923, 1),
  (23690, 28, 7901, 1, 5923, 1), (23691, 27, 7901, 1, 5927, 1), (23692, 26, 7901, 1, 5927, 1),
  (23693, 25, 7901, 1, 5927, 1), (23694, 24, 7901, 1, 5927, 1), (23695, 23, 7901, 1, 5927, 1),
  (23696, 22, 7901, 1, 5927, 1), (23697, 21, 7901, 1, 5927, 1), (23698, 20, 7901, 1, 5927, 1),
  (23699, 19, 7901, 1, 5927, 1), (23700, 18, 7901, 1, 5927, 1), (23701, 17, 7901, 1, 5927, 1)
]

private lemma c17_28_ok_36 :
    checkChunk 17 28 c17_28_lad_36 c17_28_w2_36 = true := by
  decide

private lemma c17_28_36 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 23131 ≤ m) (hhi : m < 23719) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_36 hkLo hkHi
    (by rw [show firstVal c17_28_lad_36 = 23131 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_36 = 23719 by decide]; exact hhi)
    hnm

private def c17_28_lad_37 : List (ℕ × ℕ) :=
[
  (23719, 1), (23741, 1), (23743, 1), (23747, 1), (23753, 1), (23761, 1), (23767, 1), (23773, 1),
  (23789, 1), (23801, 1), (23813, 1), (23819, 1), (23827, 1), (23831, 1), (23833, 1), (23857, 1),
  (23869, 1), (23873, 1), (23879, 1), (23887, 1), (23893, 1), (23899, 1), (23909, 1), (23911, 1),
  (23917, 1), (23929, 1), (23957, 1), (23971, 1), (23977, 1), (23981, 1), (23993, 1), (24001, 1),
  (24007, 1), (24019, 1), (24023, 1), (24029, 1), (24043, 1), (24049, 1), (24061, 1), (24071, 1),
  (24077, 1), (24083, 1), (24091, 1), (24097, 1), (24103, 1), (24107, 1), (24109, 1), (24113, 1),
  (24121, 1), (24133, 1), (24137, 1), (24151, 1), (24169, 1), (24179, 1), (24181, 1), (24197, 1),
  (24203, 1), (24223, 1), (24229, 1), (24239, 1)
]

private def c17_28_w2_37 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (23719, 21, 11867, 1, 7907, 1), (23720, 20, 11867, 1, 7907, 1), (23721, 19, 11867, 1, 3391, 1),
  (23722, 18, 11867, 1, 3391, 1), (23723, 17, 11867, 1, 3391, 1), (23833, 23, 11923, 1, 7949, 1),
  (23834, 22, 11923, 1, 7949, 1), (23835, 21, 11923, 1, 7949, 1), (23836, 20, 11923, 1, 7951, 1),
  (23837, 19, 11927, 1, 7951, 1), (23838, 18, 11927, 1, 7951, 1), (23839, 17, 11927, 1, 7951, 1),
  (23929, 27, 11971, 1, 4789, 1), (23930, 26, 11971, 1, 4789, 1), (23931, 25, 11971, 1, 4789, 1),
  (23932, 24, 11971, 1, 4789, 1), (23933, 23, 11971, 1, 4789, 1), (23934, 22, 11971, 1, 4789, 1),
  (23935, 21, 11971, 1, 4789, 1), (23936, 20, 11971, 1, 4789, 1), (23937, 19, 11971, 1, 4789, 1),
  (23938, 18, 11971, 1, 4789, 1), (23939, 17, 11971, 1, 4789, 1), (24151, 17, 8053, 1, 4831, 1),
  (24203, 19, 12109, 1, 8069, 1), (24204, 18, 12109, 1, 8069, 1), (24205, 17, 12109, 1, 8069, 1)
]

private lemma c17_28_ok_37 :
    checkChunk 17 28 c17_28_lad_37 c17_28_w2_37 = true := by
  decide

private lemma c17_28_37 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 23719 ≤ m) (hhi : m < 24239) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_37 hkLo hkHi
    (by rw [show firstVal c17_28_lad_37 = 23719 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_37 = 24239 by decide]; exact hhi)
    hnm

private def c17_28_lad_38 : List (ℕ × ℕ) :=
[
  (24239, 1), (24247, 1), (24251, 1), (24281, 1), (24317, 1), (24329, 1), (24337, 1), (24359, 1),
  (24371, 1), (24373, 1), (24379, 1), (29, 3), (24391, 1), (24407, 1), (24413, 1), (24419, 1),
  (24421, 1), (24439, 1), (24443, 1), (24469, 1), (24473, 1), (24481, 1), (24499, 1), (24509, 1),
  (24517, 1), (24527, 1), (24533, 1), (24547, 1), (24551, 1), (24571, 1), (24593, 1), (24611, 1),
  (24623, 1), (24631, 1), (157, 2), (24659, 1), (24671, 1), (24677, 1), (24683, 1), (24691, 1),
  (24697, 1), (24709, 1)
]

private def c17_28_w2_38 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (24251, 28, 8089, 1, 6067, 1), (24252, 28, 8089, 1, 6067, 1), (24253, 27, 8089, 1, 6067, 1),
  (24254, 26, 8089, 1, 6067, 1), (24255, 25, 8089, 1, 6067, 1), (24256, 24, 8089, 1, 6067, 1),
  (24257, 23, 8089, 1, 6067, 1), (24258, 22, 8089, 1, 6067, 1), (24259, 21, 8089, 1, 6067, 1),
  (24260, 20, 8089, 1, 6067, 1), (24261, 19, 8089, 1, 6067, 1), (24262, 18, 8093, 1, 6067, 1),
  (24263, 17, 8093, 1, 6067, 1), (24281, 28, 12149, 1, 3469, 1), (24282, 28, 12149, 1, 3469, 1),
  (24283, 28, 12149, 1, 2699, 1), (24284, 28, 12149, 1, 2699, 1), (24285, 28, 12149, 1, 2699, 1),
  (24286, 28, 12149, 1, 8101, 1), (24287, 28, 12149, 1, 8101, 1), (24288, 28, 12149, 1, 8101, 1),
  (24289, 27, 12149, 1, 8101, 1), (24290, 26, 12149, 1, 8101, 1), (24291, 25, 12149, 1, 8101, 1),
  (24292, 24, 12149, 1, 8101, 1), (24293, 23, 12149, 1, 8101, 1), (24294, 22, 12149, 1, 8101, 1),
  (24295, 21, 12149, 1, 8101, 1), (24296, 20, 12149, 1, 8101, 1), (24297, 19, 12157, 1, 8101, 1),
  (24298, 18, 12157, 1, 8101, 1), (24299, 17, 12157, 1, 8101, 1), (24337, 21, 8117, 1, 2213, 1),
  (24338, 20, 8117, 1, 4871, 1), (24339, 19, 8117, 1, 6089, 1), (24340, 18, 8117, 1, 6089, 1),
  (24341, 17, 8117, 1, 6089, 1), (24421, 17, 12211, 1, 3491, 1), (24443, 25, 12227, 1, 4889, 1),
  (24444, 24, 12227, 1, 4889, 1), (24445, 23, 12227, 1, 1063, 1), (24446, 22, 12227, 1, 1439, 1),
  (24447, 21, 12227, 1, 1439, 1), (24448, 20, 12227, 1, 1439, 1), (24449, 19, 12227, 1, 1439, 1),
  (24450, 18, 12227, 1, 1439, 1), (24451, 17, 12227, 1, 1439, 1), (24481, 17, 12241, 1, 8161, 1),
  (24551, 19, 12281, 1, 17, 3), (24552, 18, 12281, 1, 17, 3), (24553, 17, 12281, 1, 17, 3),
  (24571, 21, 12289, 1, 2, 13), (24572, 20, 12289, 1, 2, 13), (24573, 19, 12289, 1, 2, 13),
  (24574, 18, 12289, 1, 2, 13), (24575, 17, 12289, 1, 2, 13), (24593, 17, 12301, 1, 4919, 1),
  (24631, 17, 12323, 1, 1297, 1)
]

private lemma c17_28_ok_38 :
    checkChunk 17 28 c17_28_lad_38 c17_28_w2_38 = true := by
  decide

private lemma c17_28_38 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 24239 ≤ m) (hhi : m < 24709) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_38 hkLo hkHi
    (by rw [show firstVal c17_28_lad_38 = 24239 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_38 = 24709 by decide]; exact hhi)
    hnm

private def c17_28_lad_39 : List (ℕ × ℕ) :=
[
  (24709, 1), (24733, 1), (24749, 1), (24763, 1), (24767, 1), (24781, 1), (24793, 1), (24799, 1),
  (24809, 1), (24821, 1), (24841, 1), (24847, 1), (24851, 1), (24859, 1), (24877, 1), (24889, 1),
  (24907, 1), (24917, 1), (24919, 1), (24923, 1), (24943, 1), (24953, 1), (24967, 1), (24971, 1),
  (24977, 1), (24979, 1), (24989, 1), (25013, 1)
]

private def c17_28_w2_39 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (24709, 23, 8237, 1, 4943, 1), (24710, 22, 8237, 1, 4943, 1), (24711, 21, 4943, 1, 3089, 1),
  (24712, 20, 8243, 1, 4943, 1), (24713, 19, 8243, 1, 4943, 1), (24714, 18, 8243, 1, 4943, 1),
  (24715, 17, 8243, 1, 3533, 1), (24821, 19, 12413, 1, 4967, 1), (24822, 18, 12413, 1, 4967, 1),
  (24823, 17, 12413, 1, 4967, 1), (24859, 17, 12437, 1, 8291, 1), (24889, 17, 12451, 1, 8297, 1),
  (24923, 19, 8311, 1, 4987, 1), (24924, 18, 8311, 1, 4987, 1), (24925, 17, 8311, 1, 4987, 1),
  (24989, 23, 12503, 1, 4999, 1), (24990, 22, 12503, 1, 4999, 1), (24991, 21, 12503, 1, 4999, 1),
  (24992, 20, 12503, 1, 4999, 1), (24993, 19, 12503, 1, 4999, 1), (24994, 18, 12503, 1, 4999, 1),
  (24995, 17, 12503, 1, 3571, 1)
]

private lemma c17_28_ok_39 :
    checkChunk 17 28 c17_28_lad_39 c17_28_w2_39 = true := by
  decide

private lemma c17_28_39 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 24709 ≤ m) (hhi : m < 25013) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  checkChunk_sound (by omega) c17_28_ok_39 hkLo hkHi
    (by rw [show firstVal c17_28_lad_39 = 24709 by decide]; exact hlo)
    (by rw [show lastVal c17_28_lad_39 = 25013 by decide]; exact hhi)
    hnm

private theorem elim_k17_28_5000_to_25000 (k m n : ℕ)
    (hkLo : 17 ≤ k) (hkHi : k ≤ 28)
    (hlo : 5000 ≤ m) (hhi : m < 25000) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hm_0_40 : m < 15643
  ·
    by_cases hm_0_20 : m < 10177
    ·
      by_cases hm_0_10 : m < 7549
      ·
        by_cases hm_0_5 : m < 6011
        ·
          by_cases hm_0_2 : m < 5501
          ·
            exact c17_28_0 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c17_28_1 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_2_5 : m < 6521
          ·
            exact c17_28_2 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            by_cases hm_3_5 : m < 6991
            ·
              exact c17_28_3 k m n hkLo hkHi (by omega) (by omega) hnm
            ·
              exact c17_28_4 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_5_10 : m < 8627
        ·
          by_cases hm_5_7 : m < 8087
          ·
            exact c17_28_5 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c17_28_6 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_7_10 : m < 9137
          ·
            exact c17_28_7 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            by_cases hm_8_10 : m < 9643
            ·
              exact c17_28_8 k m n hkLo hkHi (by omega) (by omega) hnm
            ·
              exact c17_28_9 k m n hkLo hkHi (by omega) (by omega) hnm
    ·
      by_cases hm_10_20 : m < 12919
      ·
        by_cases hm_10_15 : m < 11299
        ·
          by_cases hm_10_12 : m < 10723
          ·
            exact c17_28_10 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c17_28_11 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_12_15 : m < 11881
          ·
            exact c17_28_12 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            by_cases hm_13_15 : m < 12409
            ·
              exact c17_28_13 k m n hkLo hkHi (by omega) (by omega) hnm
            ·
              exact c17_28_14 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_15_20 : m < 14051
        ·
          by_cases hm_15_17 : m < 13477
          ·
            exact c17_28_15 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c17_28_16 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_17_20 : m < 14563
          ·
            exact c17_28_17 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            by_cases hm_18_20 : m < 15121
            ·
              exact c17_28_18 k m n hkLo hkHi (by omega) (by omega) hnm
            ·
              exact c17_28_19 k m n hkLo hkHi (by omega) (by omega) hnm
  ·
    by_cases hm_20_40 : m < 20177
    ·
      by_cases hm_20_30 : m < 17923
      ·
        by_cases hm_20_25 : m < 16301
        ·
          by_cases hm_20_22 : m < 16007
          ·
            exact c17_28_20 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c17_28_21 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_22_25 : m < 16787
          ·
            exact c17_28_22 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            by_cases hm_23_25 : m < 17359
            ·
              exact c17_28_23 k m n hkLo hkHi (by omega) (by omega) hnm
            ·
              exact c17_28_24 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_25_30 : m < 18869
        ·
          by_cases hm_25_27 : m < 18451
          ·
            exact c17_28_25 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c17_28_26 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_27_30 : m < 19333
          ·
            exact c17_28_27 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            by_cases hm_28_30 : m < 19609
            ·
              exact c17_28_28 k m n hkLo hkHi (by omega) (by omega) hnm
            ·
              exact c17_28_29 k m n hkLo hkHi (by omega) (by omega) hnm
    ·
      by_cases hm_30_40 : m < 22573
      ·
        by_cases hm_30_35 : m < 21227
        ·
          by_cases hm_30_32 : m < 20663
          ·
            exact c17_28_30 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c17_28_31 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_32_35 : m < 21529
          ·
            exact c17_28_32 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            by_cases hm_33_35 : m < 22091
            ·
              exact c17_28_33 k m n hkLo hkHi (by omega) (by omega) hnm
            ·
              exact c17_28_34 k m n hkLo hkHi (by omega) (by omega) hnm
      ·
        by_cases hm_35_40 : m < 23719
        ·
          by_cases hm_35_37 : m < 23131
          ·
            exact c17_28_35 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            exact c17_28_36 k m n hkLo hkHi (by omega) (by omega) hnm
        ·
          by_cases hm_37_40 : m < 24239
          ·
            exact c17_28_37 k m n hkLo hkHi (by omega) (by omega) hnm
          ·
            by_cases hm_38_40 : m < 24709
            ·
              exact c17_28_38 k m n hkLo hkHi (by omega) (by omega) hnm
            ·
              exact c17_28_39 k m n hkLo hkHi (by omega) (by omega) hnm

-- =============================================================================
-- SECTION 5: PUBLIC HYPOTHESES H1, H2, H3 AND MAIN REDUCTION THEOREM
-- =============================================================================

/-- Lower residual branch `17 <= k <= 20` above the `25000 <= m` frontier
    (strictly past `324 * k <= 6480`), with sharpened ceiling `m + 1 < 8 * (n + k)`
    and upgraded lower bound `3106 <= n`. -/
def H1 : Prop :=
  ∀ k m n : ℕ,
    17 ≤ k → k ≤ 20 →
    25000 ≤ m → 3106 ≤ n →
    n + k + 1 ≤ m →
    m + 1 < 8 * (n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Middle residual branch `21 <= k <= 24` above the `25000 <= m` frontier
    (strictly past `324 * k <= 7776`), with sharpened ceiling `m + 1 < 9 * (n + k)`
    and upgraded lower bound `2754 <= n`. -/
def H2 : Prop :=
  ∀ k m n : ℕ,
    21 ≤ k → k ≤ 24 →
    25000 ≤ m → 2754 ≤ n →
    n + k + 1 ≤ m →
    m + 1 < 9 * (n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Upper residual branch `25 <= k <= 28` above the `25000 <= m` frontier
    (strictly past `324 * k <= 9072`), with ceiling `m + 1 < 11 * (n + k)`
    and upgraded lower bound `2245 <= n`. -/
def H3 : Prop :=
  ∀ k m n : ℕ,
    25 ≤ k → k ≤ 28 →
    25000 ≤ m → 2245 ≤ n →
    n + k + 1 ≤ m →
    m + 1 < 11 * (n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1.H3
  intro k m n hk17 hk28 hm5000 _hn427 hgap hlin11 heq
  have hnm : n + k ≤ m := by omega
  have hm25000 : 25000 ≤ m := by
    by_contra hlt
    exact elim_k17_28_5000_to_25000 k m n hk17 hk28 hm5000 (by omega) hnm heq
  by_cases hk20 : k ≤ 20
  · have hlin8 : m + 1 < 8 * (n + k) :=
      linear_ceiling_of_factorial_lt (by omega) (factorial_lt_pow_17_20 hk17 hk20) heq
    have hn3106 : 3106 ≤ n := by omega
    exact h1 k m n hk17 hk20 hm25000 hn3106 hgap hlin8 heq
  · by_cases hk24 : k ≤ 24
    · have hk21 : 21 ≤ k := by omega
      have hlin9 : m + 1 < 9 * (n + k) :=
        linear_ceiling_of_factorial_lt (by omega) (factorial_lt_pow_21_24 hk21 hk24) heq
      have hn2754 : 2754 ≤ n := by omega
      exact h2 k m n hk21 hk24 hm25000 hn2754 hgap hlin9 heq
    · have hk25 : 25 ≤ k := by omega
      have hn2245 : 2245 ≤ n := by omega
      exact h3 k m n hk25 hk28 hm25000 hn2245 hgap hlin11 heq

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1
