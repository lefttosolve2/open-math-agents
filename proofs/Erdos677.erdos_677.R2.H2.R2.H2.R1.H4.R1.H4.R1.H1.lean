import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1_H4_R1
import Mathlib

namespace OMA677MultiScale
/-
Erdos Problem 677 -- Wall 2 Multi-Scale Prime-Free Windows & Pure-Nat Ratio Bound (< 2.83)
Author: Ethan Cheung (@Ethan-prog-netizen) | Lean 4.33.1 / Mathlib v4.33.1
FormalConjectures pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53
-/

open Finset

-- 1. CORE DEFINITIONS & LEGENDRE BRIDGES
private def lInt (s k : Nat) : Nat := (Finset.Ioc s (s + k)).lcm id
private def prodInterval (s k : Nat) : Nat := ∏ i ∈ Finset.Ioc s (s + k), i
private def L_nat (k : Nat) : Nat := (Finset.Icc 1 k).lcm id

private lemma L_eq0 (k : Nat) : L_nat k = lInt 0 k := by
  unfold L_nat lInt; congr 1; ext x; simp only [mem_Icc, mem_Ioc, zero_add]; omega
private lemma ioc_pos {s k x : Nat} (hx : x ∈ Ioc s (s + k)) : 0 < x := by have := mem_Ioc.mp hx; omega
private lemma lcm_dvd_prod (s k : Nat) : lInt s k ∣ prodInterval s k := Finset.lcm_dvd fun _ hx => Finset.dvd_prod_of_mem id hx
private lemma prod_pos (s k : Nat) : 0 < prodInterval s k := Finset.prod_pos fun _ hx => ioc_pos hx
private lemma lcm_pos (s k : Nat) : 0 < lInt s k := Nat.pos_of_dvd_of_pos (lcm_dvd_prod s k) (prod_pos s k)
private lemma L_pos (k : Nat) : 0 < L_nat k := by rw [L_eq0]; exact lcm_pos 0 k
private lemma def_pos (s k : Nat) : 0 < prodInterval s k / lInt s k := by
  have h := Nat.mul_div_cancel' (lcm_dvd_prod s k)
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h; exact Nat.ne_of_gt (prod_pos s k) h.symm
private lemma fac_mul {a b p : Nat} (ha : 0 < a) (hb : 0 < b) : (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul (Nat.ne_of_gt ha) (Nat.ne_of_gt hb), Finsupp.add_apply]
private lemma fac_pow (a k p : Nat) : (a ^ k).factorization p = k * a.factorization p := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
private lemma dvd_of_fac {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : ∀ p, p.Prime -> a.factorization p <= b.factorization p) : a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)]
  intro p; by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
private lemma le_of_pow_le {a b k : Nat} (hk : 0 < k) (h : a ^ k <= b ^ k) : a <= b := by
  by_contra hlt; exact Nat.not_lt.mpr h (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hlt) (by omega))
private lemma pdvd_lcm {s k p : Nat} (hp : p.Prime) : p ∣ lInt s k <-> ∃ x ∈ Ioc s (s + k), p ∣ x :=
  ⟨fun hd => hp.prime.exists_mem_finset_dvd (hd.trans (lcm_dvd_prod s k)), fun ⟨_, hx, hpx⟩ => hpx.trans (Finset.dvd_lcm hx)⟩
private lemma fac_lcm (s k p : Nat) : (lInt s k).factorization p = (Ioc s (s + k)).sup (fun a => a.factorization p) :=
  Finset.factorization_lcm (fun _ ha => Nat.ne_of_gt (ioc_pos ha)) p

private lemma fac_L {k p : Nat} (hp : p.Prime) : (L_nat k).factorization p = Nat.log p k := by
  rw [L_eq0, fac_lcm]; refine le_antisymm (Finset.sup_le fun a ha => ?_) ?_
  · have := mem_Ioc.mp ha
    exact Nat.le_log_of_pow_le hp.one_lt (le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a p)) (by omega))
  · by_cases hk : k = 0
    · subst hk; simp
    · have hm : p ^ Nat.log p k ∈ Ioc 0 (0 + k) := by rw [mem_Ioc, zero_add]; exact ⟨Nat.pow_pos hp.pos, Nat.pow_log_le_self p hk⟩
      have hf : (p ^ Nat.log p k).factorization p = Nat.log p k := by rw [fac_pow, hp.factorization_self, mul_one]
      rw [← hf]; exact Finset.le_sup (f := fun a => a.factorization p) hm

private lemma fac_lcm_sum {s k p B : Nat} (hp : p.Prime) (hB : Nat.log p (s + k) < B) :
    (lInt s k).factorization p = ∑ j ∈ Ico 1 B, if s / p ^ j < (s + k) / p ^ j then 1 else 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  suffices h : (Ico 1 B).filter (fun j => s / p ^ j < (s + k) / p ^ j) = Icc 1 ((lInt s k).factorization p) by
    rw [h, Nat.card_Icc]; omega
  ext j; simp only [mem_filter, mem_Ico, mem_Icc]
  have hiff : 1 <= j -> (s / p ^ j < (s + k) / p ^ j <-> j <= (lInt s k).factorization p) := fun hj1 => by
    have hpp : 0 < p ^ j := Nat.pow_pos hp.pos; constructor
    · intro hlt; set x := p ^ j * (s / p ^ j + 1)
      have hx : x ∈ Ioc s (s + k) := mem_Ioc.mpr ⟨Nat.lt_mul_div_succ s hpp, le_trans (Nat.mul_le_mul_left _ hlt) (Nat.mul_div_le _ _)⟩
      have hle : j <= x.factorization p := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (ioc_pos hx))).mp (dvd_mul_right _ _)
      rw [fac_lcm]; exact le_trans hle (Finset.le_sup (f := fun a => a.factorization p) hx)
    · intro hle
      have hex : ∃ x ∈ Ioc s (s + k), j <= x.factorization p := by
        by_contra hno
        have : (lInt s k).factorization p <= j - 1 := by
          rw [fac_lcm]; exact Finset.sup_le fun x hx => by have : ¬ j <= x.factorization p := fun h => hno ⟨x, hx, h⟩; omega
        omega
      obtain ⟨x, hx, hxj⟩ := hex; have hx' := mem_Ioc.mp hx
      obtain ⟨q, rfl⟩ := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (ioc_pos hx))).mpr hxj
      have hq1 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_div_le s (p ^ j)) hx'.1)
      have hq2 : q <= (s + k) / p ^ j := (Nat.le_div_iff_mul_le hpp).mpr (by rw [Nat.mul_comm q]; exact hx'.2)
      omega
  constructor
  · rintro ⟨⟨hj1, _⟩, hlt⟩; exact ⟨hj1, (hiff hj1).mp hlt⟩
  · rintro ⟨hj1, hle⟩; have hlt := (hiff hj1).mpr hle
    have h1 : 1 <= (s + k) / p ^ j := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt)
    have hle_sk : p ^ j <= s + k := by simpa using (Nat.le_div_iff_mul_le (Nat.pow_pos hp.pos (n := j))).mp h1
    exact ⟨⟨hj1, lt_of_le_of_lt (Nat.le_log_of_pow_le hp.one_lt hle_sk) hB⟩, hlt⟩

private lemma log_sum {p t B : Nat} (hp : p.Prime) (hB : Nat.log p t < B) :
    Nat.log p t = ∑ j ∈ Ico 1 B, if 1 <= t / p ^ j then 1 else 0 := by
  rw [← fac_L hp, L_eq0, fac_lcm_sum hp (by simpa using hB)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.zero_div, zero_add]; exact if_congr ⟨Nat.succ_le_of_lt, fun h => lt_of_lt_of_le Nat.zero_lt_one h⟩ rfl rfl

private lemma log_lt2 (p x n : Nat) (h : x <= n) : Nat.log p x < n + 2 := by
  by_cases h0 : x = 0
  · subst h0; simp
  · exact lt_of_lt_of_le (Nat.log_lt_self p h0) (by omega)

-- 2. TARGET A1: MULTI-SCALE PRIME-FREE WINDOWS & PULLBACK TRANSFER
private theorem largest_prime_factor_le_gap {m n k x p : Nat} (_hk : 1 <= k) (hsep : n + k <= m)
    (heq : lInt m k = lInt n k) (hx : x ∈ Ioc m (m + k)) (hp : p.Prime) (hpx : p ∣ x) :
    p <= m - n + k - 1 := by
  obtain ⟨y, hy, hpy⟩ := (pdvd_lcm hp).mp (heq ▸ (pdvd_lcm hp).mpr ⟨x, hx, hpx⟩)
  have := mem_Ioc.mp hx; have := mem_Ioc.mp hy; have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hpx hpy); omega

private theorem scaled_prime_in_window_ne_lcmInterval {m n k r : Nat} (hk : 1 <= k) (hsep : n + k <= m)
    (_hr : 1 <= r) (hex : ∃ p : Nat, p.Prime /\ m - n + k - 1 < p /\ m < r * p /\ r * p <= m + k) :
    lInt m k ≠ lInt n k := by
  intro heq; obtain ⟨p, hp, hgt, hlo, hhi⟩ := hex
  have := largest_prime_factor_le_gap hk hsep heq (mem_Ioc.mpr ⟨hlo, hhi⟩) hp (dvd_mul_left p r); omega

private theorem multi_scale_prime_free {m n k r : Nat} (hk : 1 <= k) (hsep : n + k <= m)
    (heq : lInt m k = lInt n k) (hr : 1 <= r) (hscale : r * (m - n + k - 1) <= m) :
    ¬ ∃ p : Nat, p.Prime /\ m / r < p /\ p <= (m + k) / r := by
  rintro ⟨p, hp, hlo, hhi⟩
  have h1 : m < r * p := lt_of_lt_of_le (Nat.lt_mul_div_succ m (by omega)) (Nat.mul_le_mul_left r (by omega))
  have h2 : r * p <= m + k := le_trans (Nat.mul_le_mul_left r hhi) (Nat.mul_div_le (m + k) r)
  exact scaled_prime_in_window_ne_lcmInterval hk hsep hr ⟨p, hp, Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hscale h1), h1, h2⟩ heq

private theorem multi_scale_prime_free_sharp {m n k r : Nat} (_hk : 1 <= k) (hsep : n + k <= m)
    (heq : lInt m k = lInt n k) (hr : 1 <= r) (hsharp : (r - 1) * (m + k) < r * (n + 1)) :
    ¬ ∃ p : Nat, p.Prime /\ m / r < p /\ p <= (m + k) / r := by
  rintro ⟨p, hp, hlo, hhi⟩
  have h1 : m < r * p := lt_of_lt_of_le (Nat.lt_mul_div_succ m (by omega)) (Nat.mul_le_mul_left r (by omega))
  have h2 : r * p <= m + k := le_trans (Nat.mul_le_mul_left r hhi) (Nat.mul_div_le (m + k) r)
  obtain ⟨_, hy, ⟨a, rfl⟩⟩ := (pdvd_lcm hp).mp (heq ▸ (pdvd_lcm hp).mpr ⟨r * p, mem_Ioc.mpr ⟨h1, h2⟩, dvd_mul_left p r⟩)
  have := mem_Ioc.mp hy
  have ha : a < r := Nat.lt_of_mul_lt_mul_right (by have := Nat.mul_comm p a; omega : a * p < r * p)
  have : r * (n + 1) <= r * (p * a) := Nat.mul_le_mul_left r (by omega)
  have : r * (p * a) = a * (r * p) := by ring
  have : a * (r * p) <= (r - 1) * (m + k) := Nat.mul_le_mul (by omega) h2; omega

private theorem scale_pullback_transfer {A B C m n k r : Nat} (hk : 1 <= k) (hsep : n + k <= m) (hr : 1 <= r)
    (hscale : r * (m - n + k - 1) <= m) (hA : r * A <= m) (hB : m < r * (B + 1))
    (hK : m / r < C * ((m + k) / r - m / r))
    (hP : ∀ M K : Nat, A <= M -> M <= B -> M < C * K -> ∃ p : Nat, p.Prime /\ M < p /\ p <= M + K) :
    lInt m k ≠ lInt n k := by
  intro heq
  have hlo : A <= m / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hA)
  have hhi : m / r < B + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hB)
  obtain ⟨p, hp, hplo, hphi⟩ := hP (m / r) ((m + k) / r - m / r) hlo (by omega) hK
  have := Nat.div_le_div_right (c := r) (Nat.le_add_right m k)
  exact multi_scale_prime_free hk hsep heq hr hscale ⟨p, hp, hplo, by omega⟩

private lemma div_lt_add {m k r C : Nat} (hr : 1 <= r) (h : m + C * (r - 1) < C * k) : m / r < C * ((m + k) / r - m / r) := by
  have := Nat.mul_div_le m r; have := Nat.div_add_mod (m + k) r; have := Nat.mod_lt (m + k) (show 0 < r by omega)
  have h4 : k <= r * ((m + k) / r - m / r) + (r - 1) := by rw [Nat.mul_sub]; omega
  have := Nat.mul_le_mul_left C h4
  have : C * (r * ((m + k) / r - m / r) + (r - 1)) = r * (C * ((m + k) / r - m / r)) + C * (r - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_left (by omega : r * (m / r) < r * (C * ((m + k) / r - m / r)))

private theorem scale_pullback_transfer_of_add_lt {A B C m n k r : Nat} (hk : 1 <= k) (hsep : n + k <= m)
    (hr : 1 <= r) (hscale : r * (m - n + k - 1) <= m) (hA : r * A <= m) (hB : m < r * (B + 1)) (hC : m + C * (r - 1) < C * k)
    (hP : ∀ M K : Nat, A <= M -> M <= B -> M < C * K -> ∃ p : Nat, p.Prime /\ M < p /\ p <= M + K) :
    lInt m k ≠ lInt n k := scale_pullback_transfer hk hsep hr hscale hA hB (div_lt_add hr hC) hP

private theorem scale_pullback_transfer_of_dvd {A B C m n k r : Nat} (hk : 1 <= k) (hsep : n + k <= m)
    (hr : 1 <= r) (hscale : r * (m - n + k - 1) <= m) (hA : r * A <= m) (hB : m < r * (B + 1)) (hdvd : r ∣ k) (hC : m < C * k)
    (hP : ∀ M K : Nat, A <= M -> M <= B -> M < C * K -> ∃ p : Nat, p.Prime /\ M < p /\ p <= M + K) :
    lInt m k ≠ lInt n k := by
  obtain ⟨q, rfl⟩ := hdvd
  have hK : m / r < C * ((m + r * q) / r - m / r) := by
    rw [Nat.add_mul_div_left m q (by omega), Nat.add_sub_cancel_left]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_assoc, Nat.mul_comm q r]; exact hC)
  exact scale_pullback_transfer hk hsep hr hscale hA hB hK hP

private theorem scale_pullback_r2_2pow24_2pow34 {C m n k : Nat} (hk : 1 <= k) (hsep : n + k <= m)
    (hscale : 2 * (m - n + k - 1) <= m) (hm_lo : 2 ^ 25 <= m) (hm_hi : m <= 2 ^ 35) (hC : m + C < C * k)
    (hP : ∀ M K : Nat, 2 ^ 24 <= M -> M <= 2 ^ 34 -> M < C * K -> ∃ p : Nat, p.Prime /\ M < p /\ p <= M + K) :
    lInt m k ≠ lInt n k :=
  scale_pullback_transfer_of_add_lt (r := 2) hk hsep (by omega) hscale (by omega) (by omega) (by simpa using hC) hP

private theorem scale_pullback_r2_sharp_2pow24_2pow34 {C m n k : Nat} (hk : 1 <= k) (hsep : n + k <= m)
    (hsharp : m + k < 2 * n + 2) (hm_lo : 2 ^ 25 <= m) (hm_hi : m <= 2 ^ 35) (hC : m + C < C * k)
    (hP : ∀ M K : Nat, 2 ^ 24 <= M -> M <= 2 ^ 34 -> M < C * K -> ∃ p : Nat, p.Prime /\ M < p /\ p <= M + K) :
    lInt m k ≠ lInt n k := by
  intro heq
  obtain ⟨p, hp, hplo, hphi⟩ := hP (m / 2) ((m + k) / 2 - m / 2) (by omega) (by omega) (div_lt_add (r := 2) (by omega) (by simpa using hC))
  exact multi_scale_prime_free_sharp (r := 2) hk hsep heq (by omega) (by omega) ⟨p, hp, hplo, by omega⟩

-- 3. LEGENDRE DEFECT-RATIO DIVISIBILITY & RATIO UPPER BOUND
private lemma fact_mul_prod (s k : Nat) : s.factorial * prodInterval s k = (s + k).factorial := by
  induction k with
  | zero => simp [prodInterval]
  | succ k ih => unfold prodInterval at ih ⊢; rw [← Nat.add_assoc, Finset.prod_Ioc_succ_top (by omega), ← mul_assoc, ih, Nat.factorial_succ, Nat.mul_comm]

private lemma fac_def_sum {s k p B : Nat} (hp : p.Prime) (hB : Nat.log p (s + k) < B) :
    (prodInterval s k / lInt s k).factorization p = ∑ j ∈ Ico 1 B, ((s + k) / p ^ j - s / p ^ j - 1) := by
  have h1 := congrArg (fun x => x.factorization p) (fact_mul_prod s k)
  have h2 := congrArg (fun x => x.factorization p) (Nat.mul_div_cancel' (lcm_dvd_prod s k))
  rw [fac_mul (Nat.factorial_pos s) (prod_pos s k), Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_mono_right (by omega)) hB),
    Nat.factorization_factorial hp hB] at h1
  rw [fac_mul (lcm_pos s k) (def_pos s k), fac_lcm_sum hp hB] at h2
  have h3 : ∑ j ∈ Ico 1 B, ((s + k) / p ^ j - s / p ^ j - 1) + ∑ j ∈ Ico 1 B, (if s / p ^ j < (s + k) / p ^ j then 1 else 0) +
      ∑ j ∈ Ico 1 B, s / p ^ j = ∑ j ∈ Ico 1 B, (s + k) / p ^ j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_; have := Nat.div_le_div_right (c := p ^ j) (show s <= s + k by omega); split_ifs <;> omega
  omega

private lemma def_dvd_pred (s k : Nat) (hk : 1 <= k) : prodInterval s k / lInt s k ∣ (k - 1).factorial :=
  dvd_of_fac (def_pos s k) (Nat.factorial_pos _) fun p hp => by
    rw [fac_def_sum hp (log_lt2 p (s + k) (s + k) le_rfl), Nat.factorization_factorial hp (log_lt2 p (k - 1) (s + k) (by omega))]
    refine Finset.sum_le_sum fun j _ => ?_
    have hd : 0 < p ^ j := Nat.pow_pos hp.pos
    have := Nat.div_add_mod s (p ^ j); have := Nat.mod_lt s hd
    have := Nat.div_add_mod (k - 1) (p ^ j); have := Nat.mod_lt (k - 1) hd
    have hlt : s + k < p ^ j * (s / p ^ j + (k - 1) / p ^ j + 2) := by
      have : p ^ j * (s / p ^ j + (k - 1) / p ^ j + 2) = p ^ j * (s / p ^ j) + p ^ j * ((k - 1) / p ^ j) + p ^ j + p ^ j := by ring
      omega
    have hdiv : (s + k) / p ^ j < s / p ^ j + (k - 1) / p ^ j + 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; exact hlt)
    generalize (s + k) / p ^ j = a at hdiv ⊢; generalize s / p ^ j = b at hdiv ⊢; generalize (k - 1) / p ^ j = c at hdiv ⊢; omega

private lemma fact_dvd_defL (s k : Nat) : k.factorial ∣ (prodInterval s k / lInt s k) * L_nat k :=
  dvd_of_fac (Nat.factorial_pos k) (Nat.mul_pos (def_pos s k) (L_pos k)) fun p hp => by
    rw [fac_mul (def_pos s k) (L_pos k), fac_def_sum hp (log_lt2 p (s + k) (s + k) le_rfl), fac_L hp,
      log_sum hp (log_lt2 p k (s + k) (by omega)), Nat.factorization_factorial hp (log_lt2 p k (s + k) (by omega)), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hd : 0 < p ^ j := Nat.pow_pos hp.pos
    have hle : s / p ^ j + k / p ^ j <= (s + k) / p ^ j := (Nat.le_div_iff_mul_le hd).mpr (by
      have := Nat.mul_div_le s (p ^ j); have := Nat.mul_div_le k (p ^ j)
      have h : (s / p ^ j + k / p ^ j) * p ^ j = p ^ j * (s / p ^ j) + p ^ j * (k / p ^ j) := by ring
      omega)
    split_ifs <;> omega

private theorem defect_ratio_mul_dvd {m n k : Nat} (hk : 1 <= k) :
    let Dm := prodInterval m k / lInt m k
    let Dn := prodInterval n k / lInt n k
    let g := Nat.gcd Dm Dn
    k * (Dm / g) * (Dn / g) ∣ L_nat k := by
  intro Dm Dn g; have hg : 0 < g := Nat.gcd_pos_of_pos_left Dn (def_pos m k)
  have h1 : k * Nat.lcm Dm Dn ∣ k.factorial := by
    rw [← Nat.mul_factorial_pred (by omega : k ≠ 0)]; exact Nat.mul_dvd_mul_left k (Nat.lcm_dvd (def_dvd_pred m k hk) (def_dvd_pred n k hk))
  have h2 : k.factorial ∣ g * L_nat k := by
    rw [(Nat.gcd_mul_right Dm (L_nat k) Dn).symm]; exact Nat.dvd_gcd (fact_dvd_defL m k) (fact_dvd_defL n k)
  have hlcm : Nat.lcm Dm Dn = g * (Dm / g) * (Dn / g) := Nat.eq_of_mul_eq_mul_left hg (by
    calc g * Nat.lcm Dm Dn = Dm * Dn := Nat.gcd_mul_lcm Dm Dn
      _ = (g * (Dm / g)) * (g * (Dn / g)) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left Dm Dn), Nat.mul_div_cancel' (Nat.gcd_dvd_right Dm Dn)]
      _ = g * (g * (Dm / g) * (Dn / g)) := by ring)
  have ht := h1.trans h2
  rw [hlcm, show k * (g * (Dm / g) * (Dn / g)) = g * (k * (Dm / g) * (Dn / g)) by ring] at ht
  exact (Nat.mul_dvd_mul_iff_left hg).mp ht

private theorem ratio_upper_bound {m n k : Nat} (hk : 1 <= k) (hnm : n <= m)
    (heq : lInt m k = lInt n k) : k * (m + k) ^ k <= L_nat k * (n + k) ^ k := by
  have h1 : k * (prodInterval m k / lInt m k) ∣ k.factorial := by
    rw [← Nat.mul_factorial_pred (by omega : k ≠ 0)]; exact Nat.mul_dvd_mul_left k (def_dvd_pred m k hk)
  have hDm := h1.trans (fact_dvd_defL n k)
  have hP : k * prodInterval m k <= prodInterval n k * L_nat k := by
    apply Nat.le_of_dvd (Nat.mul_pos (prod_pos n k) (L_pos k))
    have hm := Nat.mul_dvd_mul_left (lInt m k) hDm
    have hl : lInt m k * (k * (prodInterval m k / lInt m k)) = k * prodInterval m k := by
      calc _ = k * (lInt m k * (prodInterval m k / lInt m k)) := by ring
        _ = k * prodInterval m k := by rw [Nat.mul_div_cancel' (lcm_dvd_prod m k)]
    have hr : lInt m k * ((prodInterval n k / lInt n k) * L_nat k) = prodInterval n k * L_nat k := by
      calc _ = (lInt n k * (prodInterval n k / lInt n k)) * L_nat k := by rw [heq]; ring
        _ = prodInterval n k * L_nat k := by rw [Nat.mul_div_cancel' (lcm_dvd_prod n k)]
    rwa [hl, hr] at hm
  have hsh : ∀ s, prodInterval s k = ∏ i ∈ Icc 1 k, (s + i) := fun s =>
    Finset.prod_bij (fun x _ => x - s) (fun _ hx => by have := mem_Ioc.mp hx; exact mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ h1 _ h2 h => by have := mem_Ioc.mp h1; have := mem_Ioc.mp h2; omega)
      (fun i hi => by have := mem_Icc.mp hi; exact ⟨s + i, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ hx => by have := mem_Ioc.mp hx; omega)
  have hrat : prodInterval n k * (m + k) ^ k <= prodInterval m k * (n + k) ^ k := by
    rw [hsh n, hsh m, show (m + k) ^ k = ∏ _i ∈ Icc 1 k, (m + k) by simp,
      show (n + k) ^ k = ∏ _i ∈ Icc 1 k, (n + k) by simp, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun i hi => by have := mem_Icc.mp hi; nlinarith
  apply Nat.le_of_mul_le_mul_left _ (prod_pos n k)
  calc prodInterval n k * (k * (m + k) ^ k) = k * (prodInterval n k * (m + k) ^ k) := by ring
    _ <= k * (prodInterval m k * (n + k) ^ k) := Nat.mul_le_mul_left k hrat
    _ = (k * prodInterval m k) * (n + k) ^ k := by ring
    _ <= (prodInterval n k * L_nat k) * (n + k) ^ k := Nat.mul_le_mul_right _ hP
    _ = prodInterval n k * (L_nat k * (n + k) ^ k) := by ring

private theorem ratio_bound_of_L_nat_le {m n k P Q : Nat} (hk : 1 <= k) (hsep : n + k <= m)
    (heq : lInt m k = lInt n k) (hQ : 0 < Q) (hL : Q ^ k * L_nat k <= P ^ k) : Q * (m + k) < P * (n + k) := by
  have hk2 : 2 <= k := by
    by_contra hlt; obtain rfl : k = 1 := by omega
    have h1 : ∀ s, lInt s 1 = s + 1 := fun s => by
      unfold lInt; rw [show Ioc s (s + 1) = {s + 1} by ext x; simp only [mem_Ioc, mem_singleton]; omega]; simp
    rw [h1 m, h1 n] at heq; omega
  have hpow : (Q * (m + k)) ^ k < (P * (n + k)) ^ k := by
    have hpos : 0 < (Q * (m + k)) ^ k := Nat.pow_pos (Nat.mul_pos hQ (by omega))
    calc (Q * (m + k)) ^ k < 2 * (Q * (m + k)) ^ k := by omega
      _ <= k * (Q * (m + k)) ^ k := Nat.mul_le_mul_right _ hk2
      _ = Q ^ k * (k * (m + k) ^ k) := by rw [mul_pow]; ring
      _ <= Q ^ k * (L_nat k * (n + k) ^ k) := Nat.mul_le_mul_left _ (ratio_upper_bound hk (by omega) heq)
      _ = (Q ^ k * L_nat k) * (n + k) ^ k := by ring
      _ <= P ^ k * (n + k) ^ k := Nat.mul_le_mul_right _ hL
      _ = (P * (n + k)) ^ k := by rw [mul_pow]
  by_contra hge; exact Nat.not_lt.mpr (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) k) hpow

-- 4. BINARY SQUARING, BERNOULLI & ZERO-STIRLING PERIOD-SHIFT TOOLS
private def bpowAux (a : Nat) : Nat -> Nat -> Nat
  | 0, _ => 1
  | d + 1, n => if n = 0 then 1 else let h := bpowAux a d (n / 2); if n % 2 = 0 then h * h else h * h * a

private lemma bpow_eq (a d n : Nat) (hn : n < 2 ^ d) : bpowAux a d n = a ^ n := by
  induction d generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    rfl
  | succ d ih =>
    unfold bpowAux; dsimp only; by_cases h0 : n = 0
    · subst h0; simp
    · rw [if_neg h0, ih (n / 2) (by rw [pow_succ] at hn; omega)]
      split_ifs with hev
      · rw [← pow_add]; congr 1; omega
      · rw [← pow_add, ← pow_succ]; congr 1; omega

private lemma bernoulli (A d : Nat) : ∀ R, A ^ R + R * d * A ^ (R - 1) <= (A + d) ^ R
  | 0 => by simp
  | 1 => by simp
  | R + 2 => by
    have ih := Nat.mul_le_mul_right (A + d) (bernoulli A d (R + 1))
    rw [show R + 1 - 1 = R by omega] at ih
    rw [show R + 2 - 1 = R + 1 by omega, pow_succ (A + d), pow_succ A (R + 1)]
    have h2 : (A ^ (R + 1) + (R + 1) * d * A ^ R) * (A + d) =
        A ^ (R + 1) * A + (R + 2) * d * (A ^ R * A) + (R + 1) * d * d * A ^ R := by rw [pow_succ A R]; ring
    rw [pow_succ A R] at ih h2 ⊢; omega

private lemma bernoulli2 {A B R : Nat} (hR : 1 <= R) (hAB : A <= B) (h : A <= R * (B - A)) : 2 * A ^ R <= B ^ R := by
  have h1 := bernoulli A (B - A) R; rw [Nat.add_sub_cancel' hAB] at h1
  have h2 : A ^ R = A * A ^ (R - 1) := by conv_lhs => rw [show R = (R - 1) + 1 by omega, pow_succ']
  calc 2 * A ^ R = A ^ R + A * A ^ (R - 1) := by omega
    _ <= A ^ R + R * (B - A) * A ^ (R - 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
    _ <= B ^ R := h1

private lemma sub_bern (a b : Nat) (hba : b <= a) : ∀ k, a ^ k <= (a - b) ^ k + k * b * a ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    have ih := Nat.mul_le_mul_right (a - b) (sub_bern a b hba k)
    have h1 : k * b * a ^ (k - 1) * (a - b) <= k * b * a ^ k := by
      by_cases hk : k = 0
      · subst hk; simp
      · calc k * b * a ^ (k - 1) * (a - b) <= k * b * a ^ (k - 1) * a := Nat.mul_le_mul_left _ (Nat.sub_le a b)
          _ = k * b * (a ^ (k - 1) * a) := by ring
          _ = k * b * a ^ k := by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
    have h2 : a ^ (k + 1) = a ^ k * (a - b) + a ^ k * b := by rw [pow_succ, ← Nat.mul_add, Nat.sub_add_cancel hba]
    rw [Nat.add_mul, ← pow_succ] at ih; rw [h2, Nat.add_sub_cancel]
    have h3 : (k + 1) * b * a ^ k = k * b * a ^ k + a ^ k * b := by ring
    omega

private lemma add_pow_le2 {n Q k : Nat} (h : 2 * k * Q <= n) (hn : 0 < n) : (n + Q) ^ k <= 2 * n ^ k := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hQn : Q <= n := le_trans (Nat.le_mul_of_pos_left Q (by omega : 0 < 2 * k)) h
    have h1 := sub_bern n Q hQn k
    have h2 : 2 * (k * Q * n ^ (k - 1)) <= n ^ k := by
      calc 2 * (k * Q * n ^ (k - 1)) = (2 * k * Q) * n ^ (k - 1) := by ring
        _ <= n * n ^ (k - 1) := Nat.mul_le_mul_right _ h
        _ = n ^ k := by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
    have h3 : n ^ k <= 2 * (n - Q) ^ k := by omega
    have h4 : (n + Q) * (n - Q) <= n * n := by
      rw [Nat.mul_sub]; have hq : (n + Q) * n + Q * Q = n * n + (n + Q) * Q := by ring
      omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hn (n := k))
    calc (n + Q) ^ k * n ^ k <= (n + Q) ^ k * (2 * (n - Q) ^ k) := Nat.mul_le_mul_left _ h3
      _ = 2 * ((n + Q) * (n - Q)) ^ k := by rw [mul_pow]; ring
      _ <= 2 * (n * n) ^ k := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h4 k)
      _ = 2 * n ^ k * n ^ k := by rw [mul_pow]; ring

private lemma pow_mono_ratio {a b u v c : Nat} (hab : a <= b) (huv : u <= v) (ha : 0 < a) (h : b ^ v <= c * a ^ v) : b ^ u <= c * a ^ u := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos ha (n := v - u))
  calc b ^ u * a ^ (v - u) <= b ^ u * b ^ (v - u) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)
    _ = b ^ v := by rw [← pow_add, Nat.add_sub_cancel' huv]
    _ <= c * a ^ v := h
    _ = c * a ^ u * a ^ (v - u) := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' huv]

private lemma dpow_fact_ub (m d : Nat) : ∀ u B, d * (m + u) <= B -> d ^ u * (m + u).factorial <= B ^ u * m.factorial
  | 0, _, _ => by simp
  | u + 1, B, h => by
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ' d u, pow_succ' B u]
    have hprev : d * (m + u) <= B := le_trans (Nat.mul_le_mul_left d (by omega)) h
    calc d * d ^ u * ((m + u + 1) * (m + u).factorial) = (d * (m + u + 1)) * (d ^ u * (m + u).factorial) := by ring
      _ <= B * (B ^ u * m.factorial) := Nat.mul_le_mul h (dpow_fact_ub m d u B hprev)
      _ = B * B ^ u * m.factorial := by ring

private lemma dpow_fact_lb (m d : Nat) : ∀ u A, A <= d * (m + 1) -> A ^ u * m.factorial <= d ^ u * (m + u).factorial
  | 0, _, _ => by simp
  | u + 1, A, h => by
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ' A u, pow_succ' d u]
    have h1 : A <= d * (m + u + 1) := le_trans h (Nat.mul_le_mul_left d (by omega))
    calc A * A ^ u * m.factorial = A * (A ^ u * m.factorial) := by ring
      _ <= (d * (m + u + 1)) * (d ^ u * (m + u).factorial) := Nat.mul_le_mul h1 (dpow_fact_lb m d u A h)
      _ = d * d ^ u * ((m + u + 1) * (m + u).factorial) := by ring

private lemma fact_le_pow (a : Nat) : ∀ k, k <= a -> k.factorial <= a ^ k
  | 0, _ => by simp
  | k + 1, hk => by rw [Nat.factorial_succ, pow_succ']; exact Nat.mul_le_mul hk (fact_le_pow a k (by omega))

-- 5. Q = 55440, W = 2 CHEBYSHEV CERTIFICATE & PURE-NAT BOUND < 2.83
private def posList : List (Nat × Nat) := [(1,2),(6,2),(10,2),(15,2),(21,2),(22,2),(28,2),(35,2),(36,2),(55,2),(60,2),(88,2),(90,2),(99,4),(120,2),(126,6),(144,2),(154,2),(168,2),(210,10),(220,6),(264,1),(315,4),(330,4),(336,4),(396,2),(504,5),(560,8),(720,4),(770,4),(792,1),(924,6),(990,3),(1232,2),(1260,5),(1386,5),(1980,4),(2520,6),(2640,6),(3465,9),(3960,1),(4620,9),(5544,2),(6930,7),(7920,1),(9240,2),(11088,3)]
private def negList : List (Nat × Nat) := [(2,2),(3,2),(5,2),(7,2),(11,2),(18,2),(20,2),(24,2),(30,4),(42,2),(44,2),(63,2),(70,2),(84,2),(105,6),(110,4),(112,2),(132,2),(140,2),(165,2),(176,2),(180,2),(198,6),(231,2),(252,5),(308,6),(360,2),(385,4),(440,4),(495,3),(630,10),(660,2),(693,1),(840,2),(880,2),(1008,8),(1155,3),(1320,5),(1540,4),(1584,1),(1680,3),(1848,1),(2310,10),(2772,5),(3080,1),(3696,16),(5040,9),(6160,5),(13860,9),(18480,7),(27720,6),(55440,25)]
private def lsum : List Nat -> Nat | [] => 0 | a :: l => Nat.add a (lsum l)
private def fPos (r : Nat) : Nat := (posList.map (fun p => p.2 * (r / p.1))).sum
private def fNeg (r : Nat) : Nat := (negList.map (fun p => p.2 * (r / p.1))).sum
private def FPos (n : Nat) : Nat := (posList.map (fun p => (n / p.1).factorial ^ p.2)).prod
private def FNeg (n : Nat) : Nat := (negList.map (fun p => (n / p.1).factorial ^ p.2)).prod

private lemma lsum_raw (L : List (Nat × Nat)) (r : Nat) :
    lsum (L.map (fun p => Nat.mul p.2 (Nat.div r p.1))) = (L.map (fun p => p.2 * (r / p.1))).sum := by
  induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, lsum, List.sum_cons, ih]; rfl

private def fPosRaw (r : Nat) : Nat := let a := Nat.add; let m := Nat.mul; let d := Nat.div r; a (m 2 (d 1)) (a (m 2 (d 6)) (a (m 2 (d 10)) (a (m 2 (d 15)) (a (m 2 (d 21)) (a (m 2 (d 22)) (a (m 2 (d 28)) (a (m 2 (d 35)) (a (m 2 (d 36)) (a (m 2 (d 55)) (a (m 2 (d 60)) (a (m 2 (d 88)) (a (m 2 (d 90)) (a (m 4 (d 99)) (a (m 2 (d 120)) (a (m 6 (d 126)) (a (m 2 (d 144)) (a (m 2 (d 154)) (a (m 2 (d 168)) (a (m 10 (d 210)) (a (m 6 (d 220)) (a (m 1 (d 264)) (a (m 4 (d 315)) (a (m 4 (d 330)) (a (m 4 (d 336)) (a (m 2 (d 396)) (a (m 5 (d 504)) (a (m 8 (d 560)) (a (m 4 (d 720)) (a (m 4 (d 770)) (a (m 1 (d 792)) (a (m 6 (d 924)) (a (m 3 (d 990)) (a (m 2 (d 1232)) (a (m 5 (d 1260)) (a (m 5 (d 1386)) (a (m 4 (d 1980)) (a (m 6 (d 2520)) (a (m 6 (d 2640)) (a (m 9 (d 3465)) (a (m 1 (d 3960)) (a (m 9 (d 4620)) (a (m 2 (d 5544)) (a (m 7 (d 6930)) (a (m 1 (d 7920)) (a (m 2 (d 9240)) (a (m 3 (d 11088)) (0)))))))))))))))))))))))))))))))))))))))))))))))
private def fNegRaw (r : Nat) : Nat := let a := Nat.add; let m := Nat.mul; let d := Nat.div r; a (m 2 (d 2)) (a (m 2 (d 3)) (a (m 2 (d 5)) (a (m 2 (d 7)) (a (m 2 (d 11)) (a (m 2 (d 18)) (a (m 2 (d 20)) (a (m 2 (d 24)) (a (m 4 (d 30)) (a (m 2 (d 42)) (a (m 2 (d 44)) (a (m 2 (d 63)) (a (m 2 (d 70)) (a (m 2 (d 84)) (a (m 6 (d 105)) (a (m 4 (d 110)) (a (m 2 (d 112)) (a (m 2 (d 132)) (a (m 2 (d 140)) (a (m 2 (d 165)) (a (m 2 (d 176)) (a (m 2 (d 180)) (a (m 6 (d 198)) (a (m 2 (d 231)) (a (m 5 (d 252)) (a (m 6 (d 308)) (a (m 2 (d 360)) (a (m 4 (d 385)) (a (m 4 (d 440)) (a (m 3 (d 495)) (a (m 10 (d 630)) (a (m 2 (d 660)) (a (m 1 (d 693)) (a (m 2 (d 840)) (a (m 2 (d 880)) (a (m 8 (d 1008)) (a (m 3 (d 1155)) (a (m 5 (d 1320)) (a (m 4 (d 1540)) (a (m 1 (d 1584)) (a (m 3 (d 1680)) (a (m 1 (d 1848)) (a (m 10 (d 2310)) (a (m 5 (d 2772)) (a (m 1 (d 3080)) (a (m 16 (d 3696)) (a (m 9 (d 5040)) (a (m 5 (d 6160)) (a (m 9 (d 13860)) (a (m 7 (d 18480)) (a (m 6 (d 27720)) (a (m 25 (d 55440)) (0))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma fPR_eq (r : Nat) : fPosRaw r = fPos r := lsum_raw posList r
private lemma fNR_eq (r : Nat) : fNegRaw r = fNeg r := lsum_raw negList r

private def okH (r : Nat) : Bool := let p := fPosRaw r; let n := fNegRaw r; Nat.ble n p && Nat.ble p (Nat.add n 51)
private def okHd (r : Nat) : Bool := Nat.ble (Nat.add (fNegRaw r) 2) (fPosRaw r)
private def allR : Nat -> Nat -> (Nat -> Bool) -> Bool
  | 0, lo, f => f lo | Nat.succ d, lo, f => allR d lo f && allR d (Nat.add lo (Nat.pow 2 d)) f

private lemma allR_ok (d lo : Nat) (f : Nat -> Bool) (h : allR d lo f = true) : ∀ r, lo <= r -> r < lo + 2 ^ d -> f r = true := by
  induction d generalizing lo with
  | zero => intro r h1 h2; rw [show r = lo by omega]; exact h
  | succ d ih =>
    intro r h1 h2; simp only [allR, Bool.and_eq_true] at h
    have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    by_cases hm : r < lo + 2 ^ d
    · exact ih lo h.1 r h1 hm
    · exact ih (lo + 2 ^ d) h.2 r (by omega) (by omega)

private theorem chd1 : allR 6 1 okHd = true := by decide
private theorem chd2 : allR 5 64 okHd = true := by decide
private theorem c0 : allR 12 0 okH = true := by decide
private theorem c1 : allR 12 4096 okH = true := by decide
private theorem c2 : allR 12 8192 okH = true := by decide
private theorem c3 : allR 12 12288 okH = true := by decide
private theorem c4 : allR 12 16384 okH = true := by decide
private theorem c5 : allR 12 20480 okH = true := by decide
private theorem c6 : allR 11 24576 okH = true := by decide
private theorem c7 : allR 10 26624 okH = true := by decide
private theorem c8 : allR 6 27648 okH = true := by decide
private theorem c9 : allR 3 27712 okH = true := by decide

private lemma okH_all (r : Nat) (hr : r < 27720) : okH r = true :=
  let g d l h a b := allR_ok d l okH h r a b
  if h : r < 4096 then g 12 0 c0 (by omega) h else if h : r < 8192 then g 12 4096 c1 (by omega) h else
  if h : r < 12288 then g 12 8192 c2 (by omega) h else if h : r < 16384 then g 12 12288 c3 (by omega) h else
  if h : r < 20480 then g 12 16384 c4 (by omega) h else if h : r < 24576 then g 12 20480 c5 (by omega) h else
  if h : r < 26624 then g 11 24576 c6 (by omega) h else if h : r < 27648 then g 10 26624 c7 (by omega) h else
  if h : r < 27712 then g 6 27648 c8 (by omega) h else g 3 27712 c9 (by omega) (by omega)

private lemma pos_ok : ∀ p ∈ posList, 1 <= p.1 /\ 55440 % p.1 = 0 := by decide
private lemma neg_ok : ∀ p ∈ negList, 1 <= p.1 /\ 55440 % p.1 = 0 := by decide
private lemma fP_Q : fPos 55440 = 193148 := by decide
private lemma fN_Q : fNeg 55440 = 193148 := by decide
private lemma p_ws : (posList.map Prod.snd).sum = 168 := by decide
private lemma n_ws : (negList.map Prod.snd).sum = 219 := by decide

private lemma sum_per (L : List (Nat × Nat)) (hL : ∀ p ∈ L, 1 <= p.1 /\ 55440 % p.1 = 0) (q r : Nat) :
    (L.map (fun p => p.2 * ((55440 * q + r) / p.1))).sum = (L.map (fun p => p.2 * (55440 / p.1))).sum * q + (L.map (fun p => p.2 * (r / p.1))).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have hhd := hL hd (List.mem_cons_self ..); obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hhd.2
    have huq : 55440 / hd.1 = u := by rw [hu, Nat.mul_div_right u (by omega)]
    have hdiv : (55440 * q + r) / hd.1 = u * q + r / hd.1 := by conv_lhs => rw [hu, mul_assoc]; exact Nat.mul_add_div (by omega) (u * q) r
    simp only [List.map_cons, List.sum_cons, ih (fun p hp => hL p (List.mem_cons_of_mem hd hp)), hdiv, huq]; ring

private lemma sum_comp (L : List (Nat × Nat)) (hL : ∀ p ∈ L, 1 <= p.1 /\ 55440 % p.1 = 0) (r : Nat) (hr : r < 55440) :
    (L.map (fun p => p.2 * (r / p.1))).sum + (L.map (fun p => p.2 * ((55439 - r) / p.1))).sum + (L.map Prod.snd).sum =
      (L.map (fun p => p.2 * (55440 / p.1))).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have hhd := hL hd (List.mem_cons_self ..); obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hhd.2
    have huq : 55440 / hd.1 = u := by rw [hu, Nat.mul_div_right u (by omega)]
    have hql : r / hd.1 < u := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm, ← hu]; omega)
    have := Nat.div_add_mod r hd.1; have := Nat.mod_lt r (show 0 < hd.1 by omega)
    have : hd.1 * (u - 1 - r / hd.1) + hd.1 + hd.1 * (r / hd.1) = 55440 := by rw [hu, ← Nat.mul_add_one, ← Nat.mul_add]; congr 1; omega
    have h3 : 55439 - r = hd.1 * (u - 1 - r / hd.1) + (hd.1 - 1 - r % hd.1) := by omega
    have hd2 : (55439 - r) / hd.1 = u - 1 - r / hd.1 := by
      rw [h3, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show hd.1 - 1 - r % hd.1 < hd.1 by omega), add_zero]
    have : hd.2 * (r / hd.1) + hd.2 * ((55439 - r) / hd.1) + hd.2 = hd.2 * (55440 / hd.1) := by
      rw [show r / hd.1 + (55439 - r) / hd.1 + 1 = 55440 / hd.1 by rw [huq, hd2]; omega |> Eq.symm]; ring
    simp only [List.map_cons, List.sum_cons]; have := ih (fun p hp => hL p (List.mem_cons_of_mem hd hp)); omega

private lemma fPos_bds (k : Nat) : fNeg k <= fPos k /\ fPos k <= fNeg k + 51 := by
  set q := k / 55440; set r := k % 55440; have hkr := Nat.div_add_mod k 55440; have hr := Nat.mod_lt k (by omega : 0 < 55440)
  have hp : fPos k = 193148 * q + fPos r := by have h := sum_per posList pos_ok q r; rw [hkr] at h; exact fP_Q ▸ h
  have hn : fNeg k = 193148 * q + fNeg r := by have h := sum_per negList neg_ok q r; rw [hkr] at h; exact fN_Q ▸ h
  suffices fNeg r <= fPos r /\ fPos r <= fNeg r + 51 by omega
  by_cases hh : r < 27720
  · have hok := okH_all r hh; simp only [okH, Bool.and_eq_true, Nat.ble_eq, fPR_eq, fNR_eq] at hok; exact hok
  · have hok := okH_all (55439 - r) (by omega); simp only [okH, Bool.and_eq_true, Nat.ble_eq, fPR_eq, fNR_eq] at hok
    have hcp := sum_comp posList pos_ok r hr; have hcn := sum_comp negList neg_ok r hr
    change fPos r + fPos (55439 - r) + (posList.map Prod.snd).sum = fPos 55440 at hcp
    change fNeg r + fNeg (55439 - r) + (negList.map Prod.snd).sum = fNeg 55440 at hcn
    rw [p_ws, fP_Q] at hcp; rw [n_ws, fN_Q] at hcn
    have hok1 : fNeg (55439 - r) <= fPos (55439 - r) := hok.1
    have hok2 : fPos (55439 - r) <= fNeg (55439 - r) + 51 := hok.2; omega

private lemma fPos_hd (k : Nat) (hk1 : 1 <= k) (hk96 : k < 96) : fNeg k + 2 <= fPos k := by
  have hok : okHd k = true := if h64 : k < 64 then allR_ok 6 1 okHd chd1 k hk1 (by omega) else allR_ok 5 64 okHd chd2 k (by omega) (by omega)
  simp only [okHd, Nat.ble_eq, fPR_eq, fNR_eq] at hok; exact hok

private lemma lprod_pos (L : List (Nat × Nat)) (n : Nat) : 0 < (L.map (fun p => (n / p.1).factorial ^ p.2)).prod := by
  induction L with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.prod_cons]; exact Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos _)) ih

private lemma lprod_fac (L : List (Nat × Nat)) (n p B : Nat) (hp : p.Prime) (hB : ∀ x ∈ L, Nat.log p (n / x.1) < B) :
    ((L.map (fun x => (n / x.1).factorial ^ x.2)).prod).factorization p = ∑ j ∈ Ico 1 B, (L.map (fun x => x.2 * ((n / p ^ j) / x.1))).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [fac_mul (Nat.pow_pos (Nat.factorial_pos _)) (lprod_pos tl n), fac_pow,
      Nat.factorization_factorial hp (hB hd (List.mem_cons_self ..)), ih (fun x hx => hB x (List.mem_cons_of_mem hd hx)), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.div_div_eq_div_mul, Nat.mul_comm hd.1 (p ^ j), ← Nat.div_div_eq_div_mul]

private lemma L_sq_FNeg (n : Nat) : L_nat n ^ 2 * FNeg n <= L_nat (n / 96) ^ 2 * FPos n := by
  unfold FPos FNeg
  have hp1 := Nat.mul_pos (Nat.pow_pos (L_pos n) (n := 2)) (lprod_pos negList n)
  have hp2 := Nat.mul_pos (Nat.pow_pos (L_pos (n / 96)) (n := 2)) (lprod_pos posList n)
  refine Nat.le_of_dvd hp2 (dvd_of_fac hp1 hp2 fun p hp => ?_)
  set B := n + 2
  rw [fac_mul (Nat.pow_pos (L_pos n)) (lprod_pos negList n), fac_mul (Nat.pow_pos (L_pos (n / 96))) (lprod_pos posList n),
    fac_pow, fac_pow, fac_L hp, fac_L hp, log_sum hp (log_lt2 p n n le_rfl), log_sum hp (log_lt2 p (n / 96) n (Nat.div_le_self n 96)),
    lprod_fac posList n p B hp (fun x _ => log_lt2 p (n / x.1) n (Nat.div_le_self n x.1)),
    lprod_fac negList n p B hp (fun x _ => log_lt2 p (n / x.1) n (Nat.div_le_self n x.1)),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show (n / 96) / p ^ j = (n / p ^ j) / 96 by rw [Nat.div_div_eq_div_mul, Nat.mul_comm 96 (p ^ j), ← Nat.div_div_eq_div_mul]]
  generalize n / p ^ j = k
  change (2 * if 1 <= k then 1 else 0) + fNeg k <= (2 * if 1 <= k / 96 then 1 else 0) + fPos k
  have hge := (fPos_bds k).1
  by_cases hk0 : k = 0
  · subst hk0; simp [hge]
  · by_cases h96 : k < 96
    · have := fPos_hd k (by omega) h96; rw [if_pos (by omega : 1 <= k), Nat.div_eq_of_lt h96, if_neg (by omega)]; omega
    · rw [if_pos (by omega : 1 <= k), if_pos ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))]; omega

private def vp5 (p d : Nat) : Nat := if d % p = 0 then if (d / p) % p = 0 then if (d / p / p) % p = 0 then if (d / p / p / p) % p = 0 then 4 else 3 else 2 else 1 else 0
private lemma fac5_p : ∀ x ∈ posList, x.1 = 2 ^ vp5 2 x.1 * 3 ^ vp5 3 x.1 * 5 ^ vp5 5 x.1 * 7 ^ vp5 7 x.1 * 11 ^ vp5 11 x.1 := by decide
private lemma fac5_n : ∀ x ∈ negList, x.1 = 2 ^ vp5 2 x.1 * 3 ^ vp5 3 x.1 * 5 ^ vp5 5 x.1 * 7 ^ vp5 7 x.1 * 11 ^ vp5 11 x.1 := by decide
private def eSum (L : List (Nat × Nat)) (p : Nat) : Nat := (L.map (fun x => x.2 * (55440 / x.1) * vp5 p x.1)).sum
private def DProd (L : List (Nat × Nat)) : Nat := (L.map (fun x => x.1 ^ (x.2 * (55440 / x.1)))).prod
private lemma eSp : eSum posList 2 = 88812 /\ eSum posList 3 = 65296 /\ eSum posList 5 = 35683 /\ eSum posList 7 = 23419 /\ eSum posList 11 = 15740 := by decide
private lemma eSn : eSum negList 2 = 135054 /\ eSum negList 3 = 86710 /\ eSum negList 5 = 48083 /\ eSum negList 7 = 34115 /\ eSum negList 11 = 23088 := by decide

private lemma DProd_eq (L : List (Nat × Nat))
    (hf : ∀ x ∈ L, x.1 = 2 ^ vp5 2 x.1 * 3 ^ vp5 3 x.1 * 5 ^ vp5 5 x.1 * 7 ^ vp5 7 x.1 * 11 ^ vp5 11 x.1) :
    DProd L = 2 ^ eSum L 2 * 3 ^ eSum L 3 * 5 ^ eSum L 5 * 7 ^ eSum L 7 * 11 ^ eSum L 11 := by
  induction L with
  | nil => simp [DProd, eSum]
  | cons hd tl ih =>
    have htl := ih (fun x hx => hf x (List.mem_cons_of_mem hd hx))
    simp only [DProd, eSum, List.map_cons, List.prod_cons, List.sum_cons] at htl ⊢; rw [htl]; set E := hd.2 * (55440 / hd.1)
    have hb : hd.1 ^ E = 2 ^ (E * vp5 2 hd.1) * 3 ^ (E * vp5 3 hd.1) * 5 ^ (E * vp5 5 hd.1) * 7 ^ (E * vp5 7 hd.1) * 11 ^ (E * vp5 11 hd.1) := by
      conv_lhs => rw [hf hd (List.mem_cons_self ..)]; simp only [mul_pow, ← pow_mul, Nat.mul_comm _ E]
    rw [hb]; simp only [pow_add]; ring

private lemma mul_pow5 (a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 : Nat)
    (h1 : a1 + b1 = c1) (h2 : a2 + b2 = c2) (h3 : a3 + b3 = c3) (h4 : a4 + b4 = c4) (h5 : a5 + b5 = c5) :
    2 ^ c1 * 3 ^ c2 * 5 ^ c3 * 7 ^ c4 * 11 ^ c5 =
    (2 ^ a1 * 3 ^ a2 * 5 ^ a3 * 7 ^ a4 * 11 ^ a5) * (2 ^ b1 * 3 ^ b2 * 5 ^ b3 * 7 ^ b4 * 11 ^ b5) := by
  rw [← h1, ← h2, ← h3, ← h4, ← h5]; simp only [pow_add]; ring

private lemma DProd_mul : DProd negList = DProd posList * (2 ^ 46242 * 3 ^ 21414 * 5 ^ 12400 * 7 ^ 10696 * 11 ^ 7348) := by
  rw [DProd_eq posList fac5_p, DProd_eq negList fac5_n]
  obtain ⟨p2, p3, p5, p7, p11⟩ := eSp; obtain ⟨n2, n3, n5, n7, n11⟩ := eSn; rw [p2, p3, p5, p7, p11, n2, n3, n5, n7, n11]
  exact mul_pow5 88812 65296 35683 23419 15740 46242 21414 12400 10696 7348 135054 86710 48083 34115 23088
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma DProd_pos : 0 < DProd posList := by
  rw [DProd_eq posList fac5_p]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))

private lemma list_shift_ub (L : List (Nat × Nat)) (hL : ∀ p ∈ L, 1 <= p.1 /\ 55440 % p.1 = 0) (n : Nat) :
    DProd L * (L.map (fun p => ((n + 55440) / p.1).factorial ^ p.2)).prod <=
      (n + 55440) ^ (L.map (fun p => p.2 * (55440 / p.1))).sum * (L.map (fun p => (n / p.1).factorial ^ p.2)).prod := by
  induction L with
  | nil => simp [DProd]
  | cons hd tl ih =>
    have hhd := hL hd (List.mem_cons_self ..); obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hhd.2
    have huq : 55440 / hd.1 = u := by rw [hu, Nat.mul_div_right u (by omega)]
    have hdiv : (n + 55440) / hd.1 = n / hd.1 + u := by rw [hu, Nat.add_mul_div_left n u (by omega)]
    have h1 : hd.1 ^ u * (n / hd.1 + u).factorial <= (n + 55440) ^ u * (n / hd.1).factorial :=
      dpow_fact_ub (n / hd.1) hd.1 u (n + 55440) (by have := Nat.mul_div_le n hd.1; rw [Nat.mul_add, ← hu]; omega)
    have h2 := Nat.pow_le_pow_left h1 hd.2
    have h3 := ih (fun p hp => hL p (List.mem_cons_of_mem hd hp))
    have hm := Nat.mul_le_mul h2 h3
    simp only [DProd, List.map_cons, List.prod_cons, List.sum_cons, hdiv, huq] at hm ⊢
    convert hm using 1 <;> (simp only [mul_pow, ← pow_mul, pow_add, Nat.mul_comm u hd.2]; ring)

private lemma list_shift_lb (L : List (Nat × Nat)) (hL : ∀ p ∈ L, 1 <= p.1 /\ 55440 % p.1 = 0) (n : Nat) :
    n ^ (L.map (fun p => p.2 * (55440 / p.1))).sum * (L.map (fun p => (n / p.1).factorial ^ p.2)).prod <=
      DProd L * (L.map (fun p => ((n + 55440) / p.1).factorial ^ p.2)).prod := by
  induction L with
  | nil => simp [DProd]
  | cons hd tl ih =>
    have hhd := hL hd (List.mem_cons_self ..); obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hhd.2
    have huq : 55440 / hd.1 = u := by rw [hu, Nat.mul_div_right u (by omega)]
    have hdiv : (n + 55440) / hd.1 = n / hd.1 + u := by rw [hu, Nat.add_mul_div_left n u (by omega)]
    have h1 : n ^ u * (n / hd.1).factorial <= hd.1 ^ u * (n / hd.1 + u).factorial :=
      dpow_fact_lb (n / hd.1) hd.1 u n (le_of_lt (Nat.lt_mul_div_succ n (by omega)))
    have h2 := Nat.pow_le_pow_left h1 hd.2
    have h3 := ih (fun p hp => hL p (List.mem_cons_of_mem hd hp))
    have hm := Nat.mul_le_mul h2 h3
    simp only [DProd, List.map_cons, List.prod_cons, List.sum_cons, hdiv, huq] at hm ⊢
    convert hm using 1 <;> (simp only [mul_pow, ← pow_mul, pow_add, Nat.mul_comm u hd.2]; ring)

private lemma pb3 : 3 ^ 1000 <= 2 ^ 1585 := by rw [← bpow_eq 3 12 1000 (by omega), ← bpow_eq 2 12 1585 (by omega)]; decide
private lemma pb5 : 5 ^ 1000 <= 2 ^ 2322 := by rw [← bpow_eq 5 12 1000 (by omega), ← bpow_eq 2 12 2322 (by omega)]; decide
private lemma pb7 : 7 ^ 1000 <= 2 ^ 2808 := by rw [← bpow_eq 7 12 1000 (by omega), ← bpow_eq 2 12 2808 (by omega)]; decide
private lemma pb11 : 11 ^ 1000 <= 2 ^ 3460 := by rw [← bpow_eq 11 12 1000 (by omega), ← bpow_eq 2 12 3460 (by omega)]; decide

private lemma pprod_aux (e2 e3 e5 e7 e11 M b3 b5 b7 b11 E : Nat)
    (hE : e2 * M + e3 * b3 + e5 * b5 + e7 * b7 + e11 * b11 = E)
    (h3 : 3 ^ M <= 2 ^ b3) (h5 : 5 ^ M <= 2 ^ b5) (h7 : 7 ^ M <= 2 ^ b7) (h11 : 11 ^ M <= 2 ^ b11) :
    (2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11) ^ M <= 2 ^ E := by
  rw [← hE]
  have hp : ∀ p a b : Nat, p ^ M <= 2 ^ b -> (p ^ a) ^ M <= 2 ^ (a * b) := fun p a b h => by
    rw [← pow_mul, Nat.mul_comm a M, pow_mul]; exact le_trans (Nat.pow_le_pow_left h a) (by rw [← pow_mul, Nat.mul_comm])
  simp only [mul_pow]
  calc (2 ^ e2) ^ M * (3 ^ e3) ^ M * (5 ^ e5) ^ M * (7 ^ e7) ^ M * (11 ^ e11) ^ M
      <= 2 ^ (e2 * M) * 2 ^ (e3 * b3) * 2 ^ (e5 * b5) * 2 ^ (e7 * b7) * 2 ^ (e11 * b11) := by
        rw [← pow_mul]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (hp 3 _ _ h3)) (hp 5 _ _ h5)) (hp 7 _ _ h7)) (hp 11 _ _ h11)
    _ = 2 ^ (e2 * M + e3 * b3 + e5 * b5 + e7 * b7 + e11 * b11) := by simp only [← pow_add]

private lemma shift_combine {P1 P0 N1 N0 Dp Dn B n Q U t : Nat} (hDp : 0 < Dp) (hn : 0 < n)
    (hDn : Dn = Dp * B) (hub : Dp * P1 <= (n + Q) ^ U * P0) (hlb : n ^ U * N0 <= Dn * N1)
    (hpow : (n + Q) ^ U <= 2 ^ t * n ^ U) : P1 * N0 <= B * 2 ^ t * P0 * N1 := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hDp (Nat.pow_pos hn (n := U)))
  calc Dp * n ^ U * (P1 * N0) = (Dp * P1) * (n ^ U * N0) := by ring
    _ <= ((n + Q) ^ U * P0) * (Dn * N1) := Nat.mul_le_mul hub hlb
    _ <= (2 ^ t * n ^ U * P0) * (Dn * N1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
    _ = Dp * n ^ U * (B * 2 ^ t * P0 * N1) := by rw [hDn]; ring

private lemma step_decay_aux {P1 P0 N1 N0 B M t s e Q95 : Nat} (hM : 0 < M)
    (hstep : P1 * N0 <= B * 2 ^ t * P0 * N1) (hB : B ^ M <= 2 ^ e) (hgap : e + t * M + s * M <= 3 * Q95 * M / 96)
    (hdiv : 96 * (3 * Q95 * M / 96) = 3 * Q95 * M) :
    2 ^ (96 * s) * P1 ^ 96 * N0 ^ 96 <= 8 ^ Q95 * P0 ^ 96 * N1 ^ 96 := by
  refine le_of_pow_le hM ?_
  have h1 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hstep M) 96
  have h2 : (2 ^ (96 * s) * P1 ^ 96 * N0 ^ 96) ^ M = 2 ^ (96 * (s * M)) * ((P1 * N0) ^ M) ^ 96 := by
    simp only [mul_pow, ← pow_mul]; rw [Nat.mul_assoc 96 s M, Nat.mul_comm 96 M]; ring
  have h3 : (8 ^ Q95 * P0 ^ 96 * N1 ^ 96) ^ M = 2 ^ (3 * Q95 * M) * ((P0 * N1) ^ M) ^ 96 := by
    rw [show (8 : Nat) = 2 ^ 3 by decide]; simp only [mul_pow, ← pow_mul]; rw [Nat.mul_comm 96 M]; ring
  rw [h2, h3]
  calc 2 ^ (96 * (s * M)) * ((P1 * N0) ^ M) ^ 96
      <= 2 ^ (96 * (s * M)) * ((B * 2 ^ t * P0 * N1) ^ M) ^ 96 := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (96 * (s * M)) * (B ^ M) ^ 96 * 2 ^ (96 * (t * M)) * ((P0 * N1) ^ M) ^ 96 := by
        simp only [mul_pow, ← pow_mul]; rw [show t * M * 96 = 96 * (t * M) by ring]; ring
    _ <= 2 ^ (96 * (s * M)) * (2 ^ e) ^ 96 * 2 ^ (96 * (t * M)) * ((P0 * N1) ^ M) ^ 96 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB 96)))
    _ = 2 ^ (96 * (e + t * M + s * M)) * ((P0 * N1) ^ M) ^ 96 := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 2; ring
    _ <= 2 ^ (3 * Q95 * M) * ((P0 * N1) ^ M) ^ 96 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by rw [← hdiv]; exact Nat.mul_le_mul_left 96 hgap))

private lemma shift_one (n : Nat) (hn : 411919200 <= n) :
    2 ^ (96 * 101) * FPos (n + 55440) ^ 96 * FNeg n ^ 96 <= 8 ^ (95 * 55440) * FPos n ^ 96 * FNeg (n + 55440) ^ 96 := by
  have hub := list_shift_ub posList pos_ok n; change DProd posList * FPos (n + 55440) <= (n + 55440) ^ fPos 55440 * FPos n at hub; rw [fP_Q] at hub
  have hlb := list_shift_lb negList neg_ok n; change n ^ fNeg 55440 * FNeg n <= DProd negList * FNeg (n + 55440) at hlb; rw [fN_Q] at hlb
  have hpow : (n + 55440) ^ 193148 <= 2 ^ 52 * n ^ 193148 := by
    have h1 : (n + 55440) ^ (3715 * 52) <= 2 ^ 52 * n ^ (3715 * 52) := by
      have hp := Nat.pow_le_pow_left (add_pow_le2 (Q := 55440) (k := 3715) (by omega) (by omega)) 52
      simpa only [mul_pow, ← pow_mul] using hp
    exact pow_mono_ratio (by omega) (by omega) (by omega) h1
  have hstep := shift_combine DProd_pos (by omega : 0 < n) DProd_mul hub hlb hpow
  have hpp := pprod_aux 46242 21414 12400 10696 7348 1000 1585 2322 2808 3460 164434438 (by decide) pb3 pb5 pb7 pb11
  exact step_decay_aux (M := 1000) (t := 52) (s := 101) (e := 164434438) (Q95 := 95 * 55440) (by decide) hstep hpp (by decide) (by decide)

private lemma shift_iter (F G : Nat -> Nat) (Q s b E0 : Nat)
    (hstep : ∀ k, 2 ^ (96 * s) * F (b + Q * (k + 1)) ^ 96 * G (b + Q * k) ^ 96 <= 8 ^ (95 * Q) * F (b + Q * k) ^ 96 * G (b + Q * (k + 1)) ^ 96)
    (hF : ∀ k, 0 < F (b + Q * k)) (hG : ∀ k, 0 < G (b + Q * k)) (hbase : F b <= 2 ^ E0) :
    ∀ m, 2 ^ (96 * s * m) * F (b + Q * m) ^ 96 <= 2 ^ (96 * E0) * (8 ^ (95 * (b + Q * m)) * G (b + Q * m) ^ 96)
  | 0 => by
    have h1 : F b ^ 96 <= 2 ^ (96 * E0) := by rw [Nat.mul_comm 96 E0, pow_mul]; exact Nat.pow_le_pow_left hbase 96
    have h2 : 1 <= 8 ^ (95 * b) * G b ^ 96 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (hG 0))
    simpa only [mul_zero, add_zero, pow_zero, one_mul] using le_trans h1 (Nat.le_mul_of_pos_right _ h2)
  | m + 1 => by
    have ih := shift_iter F G Q s b E0 hstep hF hG hbase m
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (hG m) (n := 96))
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (hF m) (n := 96))
    have hl : 2 ^ (96 * s * (m + 1)) * F (b + Q * (m + 1)) ^ 96 * G (b + Q * m) ^ 96 * F (b + Q * m) ^ 96 =
        (2 ^ (96 * s) * F (b + Q * (m + 1)) ^ 96 * G (b + Q * m) ^ 96) * (2 ^ (96 * s * m) * F (b + Q * m) ^ 96) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add]; ring
    have hr : (8 ^ (95 * Q) * F (b + Q * m) ^ 96 * G (b + Q * (m + 1)) ^ 96) * (2 ^ (96 * E0) * (8 ^ (95 * (b + Q * m)) * G (b + Q * m) ^ 96)) =
        2 ^ (96 * E0) * (8 ^ (95 * (b + Q * (m + 1))) * G (b + Q * (m + 1)) ^ 96) * G (b + Q * m) ^ 96 * F (b + Q * m) ^ 96 := by
      rw [show 95 * (b + Q * (m + 1)) = 95 * Q + 95 * (b + Q * m) by ring, pow_add]; ring
    rw [hl, ← hr]; exact Nat.mul_le_mul (hstep m) ih

private lemma lprod_le_pow2 (L : List (Nat × Nat)) (b e : Nat) (hb : b <= 2 ^ e) :
    (L.map (fun p => (b / p.1).factorial ^ p.2)).prod <= 2 ^ (e * 2 ^ e * (L.map Prod.snd).sum) := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.mul_add, pow_add]
    have h1 : (b / hd.1).factorial <= 2 ^ (e * 2 ^ e) := by
      have h2 := le_trans (fact_le_pow (2 ^ e) (b / hd.1) (le_trans (Nat.div_le_self _ _) hb))
        (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (le_trans (Nat.div_le_self _ _) hb))
      rwa [← pow_mul] at h2
    have h3 : ((b / hd.1).factorial) ^ hd.2 <= 2 ^ (e * 2 ^ e * hd.2) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left h1 hd.2
    exact Nat.mul_le_mul h3 ih

private lemma le_pow2_eq {x a b : Nat} (h1 : x <= 2 ^ a) (h2 : a = b) : x <= 2 ^ b := h2 ▸ h1

private lemma cancel_pow2 {E1 E2 X Y : Nat} (hE : E1 <= E2) (h : 2 ^ E2 * X <= 2 ^ E1 * Y) : X <= Y :=
  Nat.le_of_mul_le_mul_left (le_trans (Nat.mul_le_mul_right X (Nat.pow_le_pow_right (by omega) hE)) h) (Nat.pow_pos (by omega))

private lemma FPos_step (n : Nat) (hn : 1435750996291920 <= n) : FPos n ^ 96 <= 8 ^ (95 * n) * FNeg n ^ 96 := by
  set b := 411919200 + (n - 411919200) % 55440
  set m := (n - 411919200) / 55440
  have hbm : b + 55440 * m = n := by have := Nat.div_add_mod (n - 411919200) 55440; omega
  have hm : 25897377063 <= m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hb_le : b <= 2 ^ 29 := by have := Nat.mod_lt (n - 411919200) (by omega : 0 < 55440); omega
  have hge_k : ∀ k, 411919200 <= b + 55440 * k := fun k => by omega
  have hcut : 96 * 2615635083264 <= 96 * 101 * m := by omega
  have hexp : 29 * 2 ^ 29 * (posList.map Prod.snd).sum = 2615635083264 := by rw [p_ws]; decide
  have hbase : FPos b <= 2 ^ 2615635083264 := le_pow2_eq (lprod_le_pow2 posList b 29 hb_le) hexp
  have hit := shift_iter FPos FNeg 55440 101 b 2615635083264 (fun k => by
    have heq : b + 55440 * (k + 1) = (b + 55440 * k) + 55440 := by ring
    rw [heq]; exact shift_one (b + 55440 * k) (hge_k k)) (fun k => lprod_pos posList _) (fun k => lprod_pos negList _) hbase m
  rw [hbm] at hit
  exact cancel_pow2 hcut hit

private lemma L_sq_base (k e A0 : Nat) (hk : k <= 2 ^ e) (hA : (2 * e - 3) * k <= A0) (he : 2 <= e) :
    L_nat k ^ 2 <= 2 ^ A0 * 8 ^ k := by
  have hL : L_nat k <= (2 ^ e) ^ k := le_trans (Nat.le_of_dvd (Nat.factorial_pos k)
    (Finset.lcm_dvd fun x hx => Nat.dvd_factorial (mem_Icc.mp hx).1 (mem_Icc.mp hx).2)) (fact_le_pow (2 ^ e) k hk)
  calc L_nat k ^ 2 <= ((2 ^ e) ^ k) ^ 2 := Nat.pow_le_pow_left hL 2
    _ = 2 ^ ((2 * e - 3) * k) * 8 ^ k := by
        rw [← pow_mul, ← pow_mul, show (8 : Nat) = 2 ^ 3 by decide, ← pow_mul, ← pow_add]; congr 1
        have : 2 * e - 3 + 3 = 2 * e := by omega
        calc e * (k * 2) = (2 * e) * k := by ring
          _ = (2 * e - 3 + 3) * k := by rw [this]
          _ = (2 * e - 3) * k + 3 * k := by ring
    _ <= 2 ^ A0 * 8 ^ k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hA)

private lemma L_sq_step (k A0 : Nat) (hih : L_nat (k / 96) ^ 2 <= 2 ^ A0 * 8 ^ (k / 96))
    (hstep : FPos k ^ 96 <= 8 ^ (95 * k) * FNeg k ^ 96) : L_nat k ^ 2 <= 2 ^ A0 * 8 ^ k := by
  have h96 : (L_nat k ^ 2 * FNeg k) ^ 96 <= (2 ^ A0 * 8 ^ k * FNeg k) ^ 96 := by
    have h96k : 96 * (k / 96) + 95 * k <= 96 * k := by have := Nat.mul_div_le k 96; omega
    calc (L_nat k ^ 2 * FNeg k) ^ 96 <= (L_nat (k / 96) ^ 2 * FPos k) ^ 96 := Nat.pow_le_pow_left (L_sq_FNeg k) 96
      _ = (L_nat (k / 96) ^ 2) ^ 96 * FPos k ^ 96 := mul_pow _ _ _
      _ <= (2 ^ A0 * 8 ^ (k / 96)) ^ 96 * (8 ^ (95 * k) * FNeg k ^ 96) := Nat.mul_le_mul (Nat.pow_le_pow_left hih 96) hstep
      _ = (2 ^ A0) ^ 96 * 8 ^ (96 * (k / 96) + 95 * k) * FNeg k ^ 96 := by rw [mul_pow, ← pow_mul, pow_add]; ring
      _ <= (2 ^ A0) ^ 96 * 8 ^ (96 * k) * FNeg k ^ 96 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h96k))
      _ = (2 ^ A0 * 8 ^ k * FNeg k) ^ 96 := by simp only [mul_pow, ← pow_mul, Nat.mul_comm k 96]
  exact Nat.le_of_mul_le_mul_right (le_of_pow_le (by omega) h96) (lprod_pos negList k)

private lemma L_sq_all (N2 e A0 : Nat) (hN2p : 0 < N2) (hN2 : N2 <= 2 ^ e) (hA : (2 * e - 3) * N2 <= A0) (he : 2 <= e)
    (hstep : ∀ k, N2 <= k -> FPos k ^ 96 <= 8 ^ (95 * k) * FNeg k ^ 96) (k : Nat) :
    L_nat k ^ 2 <= 2 ^ A0 * 8 ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < N2
    · exact L_sq_base k e A0 (by omega) (le_trans (Nat.mul_le_mul_left _ (by omega : k <= N2)) hA) he
    · exact L_sq_step k A0 (ih (k / 96) (Nat.div_lt_self (by omega) (by omega))) (hstep k (by omega))

private theorem L_nat_sq_le_eight_pow (k : Nat) : L_nat k ^ 2 <= 2 ^ 142139348632900080 * 8 ^ k :=
  L_sq_all 1435750996291920 51 142139348632900080 (by decide) (by decide) (by decide) (by decide) FPos_step k

private lemma L_ratio {P Q R k A0 : Nat} (hR : 1 <= R) (hPQ : 8 * Q ^ 2 <= P ^ 2)
    (hB : 8 * Q ^ 2 <= R * (P ^ 2 - 8 * Q ^ 2)) (hk : R * A0 <= k) (hL : L_nat k ^ 2 <= 2 ^ A0 * 8 ^ k) :
    Q ^ k * L_nat k <= P ^ k := by
  refine le_of_pow_le (k := 2) (by omega) ?_
  have hpowR : 2 ^ A0 * (8 * Q ^ 2) ^ (R * A0) <= (P ^ 2) ^ (R * A0) := by
    have hp := Nat.pow_le_pow_left (bernoulli2 hR hPQ hB) A0; rwa [mul_pow, ← pow_mul, ← pow_mul] at hp
  calc (Q ^ k * L_nat k) ^ 2 = (Q ^ 2) ^ k * L_nat k ^ 2 := by rw [mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
    _ <= (Q ^ 2) ^ k * (2 ^ A0 * 8 ^ k) := Nat.mul_le_mul_left _ hL
    _ = 2 ^ A0 * (8 * Q ^ 2) ^ k := by rw [mul_pow]; ring
    _ = (2 ^ A0 * (8 * Q ^ 2) ^ (R * A0)) * (8 * Q ^ 2) ^ (k - R * A0) := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
    _ <= (P ^ 2) ^ (R * A0) * (P ^ 2) ^ (k - R * A0) := Nat.mul_le_mul hpowR (Nat.pow_le_pow_left hPQ _)
    _ = (P ^ k) ^ 2 := by rw [← pow_add, Nat.add_sub_cancel' hk, ← pow_mul, Nat.mul_comm 2 k, pow_mul]

private theorem L_nat_le_285_pow {k : Nat} (hk : 9381197009771405280 <= k) : 100 ^ k * L_nat k <= 285 ^ k :=
  L_ratio (R := 66) (A0 := 142139348632900080) (by omega) (by omega) (by omega) (by omega) (L_nat_sq_le_eight_pow k)
private theorem L_nat_le_283_pow {k : Nat} (hk : 127783274420977171920 <= k) : 100 ^ k * L_nat k <= 283 ^ k :=
  L_ratio (R := 899) (A0 := 142139348632900080) (by omega) (by omega) (by omega) (by omega) (L_nat_sq_le_eight_pow k)
private theorem L_nat_le_2829_pow {k : Nat} (hk : 350942051774630297520 <= k) : 1000 ^ k * L_nat k <= 2829 ^ k :=
  L_ratio (R := 2469) (A0 := 142139348632900080) (by omega) (by omega) (by omega) (by omega) (L_nat_sq_le_eight_pow k)

private theorem ratio_bound_285 {m n k : Nat} (hk : 9381197009771405280 <= k) (hsep : n + k <= m)
    (heq : lInt m k = lInt n k) : 100 * (m + k) < 285 * (n + k) :=
  ratio_bound_of_L_nat_le (by omega) hsep heq (by omega) (L_nat_le_285_pow hk)
private theorem ratio_bound_283 {m n k : Nat} (hk : 127783274420977171920 <= k) (hsep : n + k <= m)
    (heq : lInt m k = lInt n k) : 100 * (m + k) < 283 * (n + k) :=
  ratio_bound_of_L_nat_le (by omega) hsep heq (by omega) (L_nat_le_283_pow hk)
private theorem ratio_bound_2829 {m n k : Nat} (hk : 350942051774630297520 <= k) (hsep : n + k <= m)
    (heq : lInt m k = lInt n k) : 1000 * (m + k) < 2829 * (n + k) :=
  ratio_bound_of_L_nat_le (by omega) hsep heq (by omega) (L_nat_le_2829_pow hk)

end OMA677MultiScale

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1_H4_R1.H1 := by
  intro m n k hk hsep _hgt hrat heq
  have hk0 : 350942051774630297520 ≤ k :=
    le_trans (by decide : 350942051774630297520 ≤ 2 ^ 69)
      (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 69 ≤ 4096)) hk)
  have hlt := OMA677MultiScale.ratio_bound_2829 hk0 hsep heq
  exact Nat.not_lt_of_ge hrat hlt
