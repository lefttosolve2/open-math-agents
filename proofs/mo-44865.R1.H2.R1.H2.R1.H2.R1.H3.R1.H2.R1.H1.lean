import OMAReductions.R_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# mo-44865.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1: `d n ≡ 2 mod 4`, any deficit `k ≥ 4` with `4 ∣ d a`

`d n ≡ 2 mod 4` ⇒ exactly one prime `q` has an odd exponent, and no exponent equals 3. Suppose
`n ^ D ≥ a ^ M` (`D = d n`, `M = d a`, `k = M - D`). Since `d (2a) > d a`, `n ≤ 2a`, hence
`a ^ k ≤ 2 ^ D`, and `2 ^ (m+1) ≤ n` gives `m k ≤ D`. `ooTreeR` finds, for such `n ≥ 2048` with
`D ≥ 38` outside `{25200, 35280, 39600, 100800}`, some `j < n` and `m ∈ {9, 10, 16, 28}` with
`2 ^ (m+1) ≤ n` and `(m+1) D < m d j`, so `d j > D + D/m ≥ M`: a contradiction. The witnesses
`j = n A / B` follow the shape of `n` around the largest prime `P` with exponent `≥ 2` and the Bertrand
primes `r1 ∈ (P, 2P)` and `r2 ∈ (r1, 2 r1)`; the larger values of `m` are paid for by explicit lower
bounds on `n`. `D ≥ 38` follows from `9 k ≤ D`, `k ≥ 4` and `D ≡ 2 mod 4`. `n ≤ 1260` is the kernel
table, and no `n ∈ [1261, 2048)` has `D ≡ 2 mod 4` with `D ≥ 38` (table `T5`).
-/

namespace OMA.S_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_proof

open OMA.S_mo_44865

theorem d_eq_prod {n : ℕ} (hn : n ≠ 0) : d n = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  unfold d; exact Nat.card_divisors hn

theorem fac_zero_of_not_mem {n p : ℕ} (hp : p ∉ n.primeFactors) : n.factorization p = 0 :=
  Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])

theorem d_eq_prod_sup {n : ℕ} (hn : n ≠ 0) {U : Finset ℕ} (hU : n.primeFactors ⊆ U) :
    d n = ∏ p ∈ U, (n.factorization p + 1) := by
  rw [d_eq_prod hn]
  apply Finset.prod_subset hU
  intro p _ hp
  simp [fac_zero_of_not_mem hp]

theorem d_ratio {n j : ℕ} (hn : n ≠ 0) (hj : j ≠ 0) (S : Finset ℕ)
    (h : ∀ p, p ∉ S → j.factorization p = n.factorization p) :
    d j * ∏ p ∈ S, (n.factorization p + 1) = d n * ∏ p ∈ S, (j.factorization p + 1) := by
  classical
  have hnU : n.primeFactors ⊆ n.primeFactors ∪ j.primeFactors ∪ S :=
    fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hjU : j.primeFactors ⊆ n.primeFactors ∪ j.primeFactors ∪ S :=
    fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hSU : S ⊆ n.primeFactors ∪ j.primeFactors ∪ S := fun x hx => Finset.mem_union_right _ hx
  rw [d_eq_prod_sup hn hnU, d_eq_prod_sup hj hjU, ← Finset.prod_sdiff hSU,
    ← Finset.prod_sdiff hSU (f := fun p => n.factorization p + 1)]
  have : ∏ p ∈ (n.primeFactors ∪ j.primeFactors ∪ S) \ S, (j.factorization p + 1) =
      ∏ p ∈ (n.primeFactors ∪ j.primeFactors ∪ S) \ S, (n.factorization p + 1) :=
    Finset.prod_congr rfl (fun p hp => by rw [h p (Finset.mem_sdiff.mp hp).2])
  rw [this]; ring

/-- The exchange `j = n / B * A`. -/
theorem witness {n A B : ℕ} (hn : n ≠ 0) (hB : B ∣ n) (hA : 0 < A) (hAB : A < B) (S : Finset ℕ)
    (hS : ∀ p, p ∉ S → A.factorization p = 0 ∧ B.factorization p = 0) :
    0 < n / B * A ∧ n / B * A < n ∧
    d (n / B * A) * ∏ p ∈ S, (n.factorization p + 1) =
      d n * ∏ p ∈ S, (n.factorization p - B.factorization p + A.factorization p + 1) := by
  have hB0 : 0 < B := by omega
  have hq : 0 < n / B := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hB) hB0
  have hfac : ∀ p, (n / B * A).factorization p =
      n.factorization p - B.factorization p + A.factorization p := by
    intro p
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_div hB,
      Finsupp.tsub_apply]
  refine ⟨Nat.mul_pos hq hA, ?_, ?_⟩
  · calc n / B * A < n / B * B := Nat.mul_lt_mul_of_pos_left hAB hq
      _ = n := Nat.div_mul_cancel hB
  · have h := d_ratio hn (Nat.mul_pos hq hA).ne' S
      (fun p hp => by rw [hfac, (hS p hp).1, (hS p hp).2]; simp)
    rw [h]
    congr 1
    exact Finset.prod_congr rfl (fun p _ => by rw [hfac])

theorem caseA {n p r : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : 2 ≤ n.factorization p) (hr : r.Prime)
    (hrn : ¬ r ∣ n) (hrp : r < p) (hd : 34 ≤ d n) : ∃ j, 0 < j ∧ j < n ∧ d n + 3 ≤ d j := by
  have hpd : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hne : p ≠ r := by omega
  obtain ⟨h0, hlt, key⟩ := witness hn hpd hr.pos hrp {p, r} (fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hr.factorization, hp.factorization, Ne.symm hx.1, Ne.symm hx.2])
  rw [Finset.prod_pair hne] at key
  simp [hr.factorization, hp.factorization, Finsupp.single_apply, hne, Ne.symm hne,
    Nat.factorization_eq_zero_of_not_dvd hrn] at key
  rw [Nat.sub_add_cancel (by omega)] at key
  refine ⟨_, h0, hlt, ?_⟩
  by_contra hc; push_neg at hc
  nlinarith [Nat.mul_le_mul hpn hd]

theorem fpr {p : ℕ} (hp : p.Prime) (x : ℕ) : p.factorization x = if p = x then 1 else 0 := by
  rw [hp.factorization, Finsupp.single_apply]

theorem fpow {p : ℕ} (hp : p.Prime) (k x : ℕ) : (p ^ k).factorization x = if p = x then k else 0 := by
  rw [hp.factorization_pow, Finsupp.single_apply]

theorem fmul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (x : ℕ) :
    (a * b).factorization x = a.factorization x + b.factorization x := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]

theorem fz {n r : ℕ} (h : ¬ r ∣ n) : n.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd h

theorem pdvd {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : k ≤ n.factorization p) : p ^ k ∣ n :=
  (hp.pow_dvd_iff_le_factorization hn).mpr h

theorem pqdvd {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) :
    p * q ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).mpr hpq) hpn hqn

theorem fdvd {n p : ℕ} (h : 1 ≤ n.factorization p) : p ∣ n := Nat.dvd_of_factorization_pos (by omega)

/-- `j = n r / P²`. -/
theorem caseSq {n P r : ℕ} (hn : n ≠ 0) (hP : P.Prime) (hr : r.Prime) (he : 4 ≤ n.factorization P)
    (hrn : ¬ r ∣ n) (hrP : r < P ^ 2) (hd : 34 ≤ d n) : ∃ j, 0 < j ∧ j < n ∧ d n + 3 ≤ d j := by
  have hne : P ≠ r := fun h => hrn (h ▸ fdvd (by omega))
  obtain ⟨h0, hlt, key⟩ := witness hn (pdvd hn hP (k := 2) (by omega)) hr.pos hrP {P, r}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpr hr, fpow hP]; simp [Ne.symm hx.1, Ne.symm hx.2])
  rw [Finset.prod_pair hne] at key
  simp only [fpr hr, fpow hP, fz hrn] at key; simp [hne, Ne.symm hne, fz hrn] at key
  refine ⟨_, h0, hlt, ?_⟩
  by_contra! hc
  obtain ⟨e, he'⟩ : ∃ e, n.factorization P = e + 4 := ⟨_, (Nat.sub_add_cancel he).symm⟩
  rw [he', show e + 4 - 2 + 1 = e + 3 by omega] at key
  nlinarith

theorem caseP2 {n : ℕ} (hn : n ≠ 0) (h2 : 2 ≤ n.factorization 2) (h3 : n.factorization 3 ≤ 1)
    (hb : d n ≤ 2 * (n.factorization 2 + 1)) (hd : 34 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ d n + 3 ≤ d j := by
  obtain ⟨h0, hlt, key⟩ := witness hn (pdvd hn Nat.prime_two (k := 2) h2) (by norm_num : 0 < 3)
    (by norm_num : 3 < 2 ^ 2) {2, 3}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpr Nat.prime_three, fpow Nat.prime_two]; simp [Ne.symm hx.1, Ne.symm hx.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / 2 ^ 2 * 3) = x at key ⊢
  rw [Finset.prod_pair (by norm_num)] at key
  simp only [fpr Nat.prime_three, fpow Nat.prime_two] at key; simp at key
  by_contra! hc
  obtain ⟨e, he⟩ : ∃ e, n.factorization 2 = e + 16 := ⟨n.factorization 2 - 16, by omega⟩
  rw [he, show e + 16 - 2 = e + 14 by omega] at key
  rcases (show n.factorization 3 = 0 ∨ n.factorization 3 = 1 by omega) with h | h <;>
    rw [h] at key <;> nlinarith

theorem caseP3b {n : ℕ} (hn : n ≠ 0) (h2 : 6 ≤ n.factorization 2) (h7 : ¬ 7 ∣ n) (hd : 34 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ d n + 3 ≤ d j := by
  have p7 : Nat.Prime 7 := by norm_num
  obtain ⟨h0, hlt, key⟩ := witness hn (pdvd hn Nat.prime_two (k := 3) (by omega)) (by norm_num : 0 < 7)
    (by norm_num : 7 < 2 ^ 3) {2, 7}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpr p7, fpow Nat.prime_two]; simp [Ne.symm hx.1, Ne.symm hx.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / 2 ^ 3 * 7) = x at key ⊢
  rw [Finset.prod_pair (by norm_num)] at key
  simp only [fpr p7, fpow Nat.prime_two, fz h7] at key; simp [fz h7] at key
  by_contra! hc
  obtain ⟨e, he⟩ : ∃ e, n.factorization 2 = e + 6 := ⟨n.factorization 2 - 6, by omega⟩
  rw [he, show e + 6 - 3 = e + 3 by omega] at key
  nlinarith

theorem caseP3d {n : ℕ} (hn : n ≠ 0) (h2 : 4 ≤ n.factorization 2) (h3 : 2 ≤ n.factorization 3)
    (h3' : n.factorization 3 ≤ 3) (h5 : ¬ 5 ∣ n)
    (hb : d n ≤ 2 * ((n.factorization 2 + 1) * (n.factorization 3 + 1))) (hd : 34 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ d n + 3 ≤ d j := by
  have p5 : Nat.Prime 5 := by norm_num
  obtain ⟨h0, hlt, key⟩ := witness hn (pqdvd Nat.prime_two Nat.prime_three (by norm_num)
      (fdvd (by omega)) (fdvd (by omega))) (by norm_num : 0 < 5) (by norm_num : 5 < 2 * 3) {2, 3, 5}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpr p5, fmul (by norm_num : (2:ℕ) ≠ 0) (by norm_num : (3:ℕ) ≠ 0),
        fpr Nat.prime_two, fpr Nat.prime_three]
      simp [Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / (2 * 3) * 5) = x at key ⊢
  rw [Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num)] at key
  simp only [fpr p5, fmul (by norm_num : (2:ℕ) ≠ 0) (by norm_num : (3:ℕ) ≠ 0),
        fpr Nat.prime_two, fpr Nat.prime_three, fz h5] at key
  simp [fz h5] at key
  by_contra! hc
  obtain ⟨a, ha⟩ : ∃ a, n.factorization 2 = a + 4 := ⟨n.factorization 2 - 4, by omega⟩
  rw [ha] at key hb
  rw [show a + 4 - 1 = a + 3 by omega] at key
  rcases (show n.factorization 3 = 2 ∨ n.factorization 3 = 3 by omega) with h | h <;>
    rw [h] at key hb <;> norm_num at key hb <;> nlinarith

theorem caseB2 {n P t r : ℕ} (hn : n ≠ 0) (hP : P.Prime) (ht : t.Prime) (hr : r.Prime) (hPt : P ≠ t)
    (hrn : ¬ r ∣ n) (hrPt : r < P * t) (heP : 2 ≤ n.factorization P) (heP' : n.factorization P ≤ 3)
    (het : 4 ≤ n.factorization t) (hd : 34 ≤ d n) : ∃ j, 0 < j ∧ j < n ∧ d n + 3 ≤ d j := by
  have hrP : r ≠ P := fun h => hrn (h ▸ fdvd (by omega))
  have hrt : r ≠ t := fun h => hrn (h ▸ fdvd (by omega))
  obtain ⟨h0, hlt, key⟩ := witness hn (pqdvd hP ht hPt (fdvd (by omega)) (fdvd (by omega))) hr.pos hrPt
    {P, t, r}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpr hr, fmul hP.ne_zero ht.ne_zero, fpr hP, fpr ht]
      simp [Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / (P * t) * r) = x at key ⊢
  rw [Finset.prod_insert (by simp [hPt, Ne.symm hrP]), Finset.prod_pair (Ne.symm hrt)] at key
  simp only [fpr hr, fmul hP.ne_zero ht.ne_zero, fpr hP, fpr ht, fz hrn] at key
  simp [hPt, Ne.symm hPt, hrP, hrt, Ne.symm hrP, Ne.symm hrt, fz hrn] at key
  by_contra! hc
  obtain ⟨k, hk⟩ : ∃ k, n.factorization t = k + 4 := ⟨n.factorization t - 4, by omega⟩
  rw [hk, show k + 4 - 1 + 1 = k + 4 by omega] at key
  rcases (show n.factorization P = 2 ∨ n.factorization P = 3 by omega) with h | h <;>
    rw [h] at key <;> norm_num at key <;> nlinarith

theorem caseFourP {n P : ℕ} (hn : n ≠ 0) (hP : P.Prime) (hP5 : 5 ≤ P) (h21 : 1 ≤ n.factorization 2)
    (h22 : n.factorization 2 ≤ 2) (heP : 2 ≤ n.factorization P) (heP' : n.factorization P ≤ 3)
    (hex : ¬ (n.factorization 2 = 1 ∧ n.factorization P = 3)) (hd : 34 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ d n + 3 ≤ d j := by
  have h2P : 2 ≠ P := by omega
  obtain ⟨h0, hlt, key⟩ := witness hn (fdvd (p := P) (by omega)) (by norm_num : 0 < 2 ^ 2)
    (by omega : 2 ^ 2 < P) {2, P}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpow Nat.prime_two, fpr hP]; simp [Ne.symm hx.1, Ne.symm hx.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / P * 2 ^ 2) = x at key ⊢
  rw [Finset.prod_pair h2P] at key
  simp only [fpow Nat.prime_two, fpr hP] at key; simp [h2P, Ne.symm h2P] at key
  rcases (show n.factorization 2 = 1 ∨ n.factorization 2 = 2 by omega) with h | h <;>
  rcases (show n.factorization P = 2 ∨ n.factorization P = 3 by omega) with h' | h' <;>
    rw [h, h'] at key <;> simp_all <;> omega

theorem caseB3z {n P r : ℕ} (hn : n ≠ 0) (hP : P.Prime) (hr : r.Prime) (hP11 : 11 ≤ P) (hPr : P < r)
    (hr2 : r < 2 * P) (hrn : ¬ r ∣ n) (h3 : n.factorization 3 = 2) (h7 : n.factorization 7 = 2)
    (heP : n.factorization P = 2) (hd : 34 ≤ d n) : ∃ j, 0 < j ∧ j < n ∧ d n + 3 ≤ d j := by
  have p7 : Nat.Prime 7 := by norm_num
  obtain ⟨h0, hlt, key⟩ := witness hn (pqdvd p7 hP (by omega) (fdvd (by omega)) (fdvd (by omega)))
    (Nat.mul_pos (by norm_num) hr.pos : 0 < 3 * r) (by omega : 3 * r < 7 * P) {3, 7, P, r}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fmul (by norm_num : (3:ℕ) ≠ 0) hr.ne_zero, fmul (by norm_num : (7:ℕ) ≠ 0) hP.ne_zero,
        fpr hr, fpr hP, fpr p7, fpr Nat.prime_three]
      simp [Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2.1, Ne.symm hx.2.2.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / (7 * P) * (3 * r)) = x at key ⊢
  rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
    Finset.prod_pair (by omega)] at key
  simp only [fmul (by norm_num : (3:ℕ) ≠ 0) hr.ne_zero, fmul (by norm_num : (7:ℕ) ≠ 0) hP.ne_zero,
        fpr hr, fpr hP, fpr p7, fpr Nat.prime_three, fz hrn, h3, h7, heP] at key
  simp [show P ≠ 3 by omega, show P ≠ 7 by omega, show r ≠ 3 by omega, show r ≠ 7 by omega,
    show r ≠ P by omega, show (3:ℕ) ≠ P by omega, show (7:ℕ) ≠ P by omega, show (3:ℕ) ≠ r by omega,
    show (7:ℕ) ≠ r by omega, show P ≠ r by omega, fz hrn, h3, h7, heP] at key
  omega

theorem caseB3y {n : ℕ} (hn : n ≠ 0) (h3 : n.factorization 3 = 2) (h5 : n.factorization 5 = 2)
    (h7 : n.factorization 7 = 2) (h11 : ¬ 11 ∣ n) (hd : 34 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ d n + 3 ≤ d j := by
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  obtain ⟨h0, hlt, key⟩ := witness hn (pqdvd p5 p7 (by norm_num) (fdvd (by omega)) (fdvd (by omega)))
    (by norm_num : 0 < 3 * 11) (by norm_num : 3 * 11 < 5 * 7) {3, 5, 7, 11}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fmul (by norm_num : (3:ℕ) ≠ 0) (by norm_num : (11:ℕ) ≠ 0),
        fmul (by norm_num : (5:ℕ) ≠ 0) (by norm_num : (7:ℕ) ≠ 0),
        fpr p5, fpr p7, fpr p11, fpr Nat.prime_three]
      simp [Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2.1, Ne.symm hx.2.2.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / (5 * 7) * (3 * 11)) = x at key ⊢
  rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
    Finset.prod_pair (by norm_num)] at key
  simp only [fmul (by norm_num : (3:ℕ) ≠ 0) (by norm_num : (11:ℕ) ≠ 0),
        fmul (by norm_num : (5:ℕ) ≠ 0) (by norm_num : (7:ℕ) ≠ 0),
        fpr p5, fpr p7, fpr p11, fpr Nat.prime_three, fz h11, h3, h5, h7] at key
  simp [fz h11, h3, h5, h7] at key
  omega

theorem caseB3x {n : ℕ} (hn : n ≠ 0) (h2 : n.factorization 2 = 3) (h3 : n.factorization 3 = 2)
    (h5 : n.factorization 5 = 2) (h7 : ¬ 7 ∣ n) (hd : 34 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ d n + 3 ≤ d j := by
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  obtain ⟨h0, hlt, key⟩ := witness hn (pqdvd Nat.prime_three p5 (by norm_num) (fdvd (by omega))
      (fdvd (by omega))) (by norm_num : 0 < 2 * 7) (by norm_num : 2 * 7 < 3 * 5) {2, 3, 5, 7}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fmul (by norm_num : (2:ℕ) ≠ 0) (by norm_num : (7:ℕ) ≠ 0),
        fmul (by norm_num : (3:ℕ) ≠ 0) (by norm_num : (5:ℕ) ≠ 0),
        fpr p5, fpr p7, fpr Nat.prime_two, fpr Nat.prime_three]
      simp [Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2.1, Ne.symm hx.2.2.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / (3 * 5) * (2 * 7)) = x at key ⊢
  rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
    Finset.prod_pair (by norm_num)] at key
  simp only [fmul (by norm_num : (2:ℕ) ≠ 0) (by norm_num : (7:ℕ) ≠ 0),
        fmul (by norm_num : (3:ℕ) ≠ 0) (by norm_num : (5:ℕ) ≠ 0),
        fpr p5, fpr p7, fpr Nat.prime_two, fpr Nat.prime_three, fz h7, h2, h3, h5] at key
  simp [fz h7, h2, h3, h5] at key
  omega

theorem caseI45 {n s P r : ℕ} (hn : n ≠ 0) (hs : s.Prime) (hP : P.Prime) (hr : r.Prime) (hsP : s ≠ P)
    (hes : 8 ≤ n.factorization s) (heP : n.factorization P = 2) (hrn : ¬ r ∣ n) (hrs : r < s ^ 2 * P)
    (hd : 81 ≤ d n) : ∃ j, 0 < j ∧ j < n ∧ d n + 3 ≤ d j := by
  have hrP : r ≠ P := fun h => hrn (h ▸ fdvd (by omega))
  have hrs' : r ≠ s := fun h => hrn (h ▸ fdvd (by omega))
  have hB : s ^ 2 * P ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (Nat.Coprime.pow_left 2 ((Nat.coprime_primes hs hP).mpr hsP)) (pdvd hn hs (by omega)) (fdvd (by omega))
  obtain ⟨h0, hlt, key⟩ := witness hn hB hr.pos hrs {s, P, r}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpr hr, fmul (pow_ne_zero 2 hs.ne_zero) hP.ne_zero, fpow hs, fpr hP]
      simp [Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / (s ^ 2 * P) * r) = x at key ⊢
  rw [Finset.prod_insert (by simp [hsP, Ne.symm hrs']), Finset.prod_pair (Ne.symm hrP)] at key
  simp only [fpr hr, fmul (pow_ne_zero 2 hs.ne_zero) hP.ne_zero, fpow hs, fpr hP, fz hrn, heP] at key
  simp [hsP, Ne.symm hsP, hrP, Ne.symm hrP, hrs', Ne.symm hrs', fz hrn, heP] at key
  by_contra! hc
  obtain ⟨k, hk⟩ : ∃ k, n.factorization s = k + 8 := ⟨n.factorization s - 8, by omega⟩
  rw [hk, show k + 8 - 2 = k + 6 by omega] at key
  nlinarith

theorem caseI6 {n P : ℕ} (hn : n ≠ 0) (hP : P.Prime) (hP11 : 11 ≤ P)
    (h2 : n.factorization 2 = 4 ∨ n.factorization 2 = 6) (h5 : n.factorization 5 = 2)
    (heP : n.factorization P = 2) (hd : 189 ≤ d n) : ∃ j, 0 < j ∧ j < n ∧ d n + 3 ≤ d j := by
  have p5 : Nat.Prime 5 := by norm_num
  obtain ⟨h0, hlt, key⟩ := witness hn (fdvd (p := P) (by omega)) (by norm_num : 0 < 2 * 5)
    (by omega : 2 * 5 < P) {2, 5, P}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fmul (by norm_num : (2:ℕ) ≠ 0) (by norm_num : (5:ℕ) ≠ 0), fpr p5, fpr Nat.prime_two,
        fpr hP]
      simp [Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / P * (2 * 5)) = x at key ⊢
  rw [Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega)] at key
  simp only [fmul (by norm_num : (2:ℕ) ≠ 0) (by norm_num : (5:ℕ) ≠ 0), fpr p5, fpr Nat.prime_two,
        fpr hP, h5, heP] at key
  simp [show P ≠ 2 by omega, show P ≠ 5 by omega, show (2:ℕ) ≠ P by omega, show (5:ℕ) ≠ P by omega,
    h5, heP] at key
  rcases h2 with h | h <;> rw [h] at key <;> omega

theorem d_le_of {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ)
    (h1 : ∀ p ∈ n.primeFactors, p ∉ S → n.factorization p = 1) (hc : (n.primeFactors \ S).card ≤ 1) :
    d n ≤ 2 * ∏ p ∈ S, (n.factorization p + 1) := by
  classical
  rw [d_eq_prod_sup hn (Finset.subset_union_left : n.primeFactors ⊆ n.primeFactors ∪ S),
    ← Finset.prod_sdiff (Finset.subset_union_right : S ⊆ n.primeFactors ∪ S), Finset.union_sdiff_right]
  have h2 : ∏ p ∈ n.primeFactors \ S, (n.factorization p + 1) = ∏ _p ∈ n.primeFactors \ S, 2 :=
    Finset.prod_congr rfl (fun p hp => by
      rw [h1 p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2])
  rw [h2, Finset.prod_const]
  have : 2 ^ (n.primeFactors \ S).card ≤ 2 :=
    calc 2 ^ (n.primeFactors \ S).card ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hc
      _ = 2 := by norm_num
  exact Nat.mul_le_mul_right _ this

theorem prod_le_d {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) : ∏ p ∈ S, (n.factorization p + 1) ≤ d n := by
  classical
  rw [d_eq_prod_sup hn (Finset.subset_union_left : n.primeFactors ⊆ n.primeFactors ∪ S),
    ← Finset.prod_sdiff (Finset.subset_union_right : S ⊆ n.primeFactors ∪ S)]
  exact Nat.le_mul_of_pos_left _ (Finset.prod_pos (fun p _ => Nat.succ_pos _))

theorem fpos {n s : ℕ} (hn : n ≠ 0) (hs : s.Prime) (h : s ∣ n) : 1 ≤ n.factorization s :=
  hs.factorization_pos_of_dvd hn h

theorem odd_one : Odd (1 : ℕ) := ⟨0, rfl⟩

/-- Even exponent in a range. -/
theorem even_cases {e : ℕ} (he : Even e) (h1 : 1 ≤ e) (h3 : e < 4) : e = 2 := by
  obtain ⟨k, hk⟩ := he; omega

theorem p57 {P : ℕ} (hP : P.Prime) (h5 : 5 ≤ P) (h11 : P < 11) : P = 5 ∨ P = 7 := by
  interval_cases P <;> simp_all <;> norm_num at hP

theorem r7 {r : ℕ} (hr : r.Prime) (h5 : 5 < r) (h10 : r < 10) : r = 7 := by
  interval_cases r <;> simp_all <;> norm_num at hr

theorem r1113 {r : ℕ} (hr : r.Prime) (h7 : 7 < r) (h14 : r < 14) : r = 11 ∨ r = 13 := by
  interval_cases r <;> simp_all <;> norm_num at hr

theorem mul_le4 {a b c e A B C E : ℕ} (ha : A ≤ a) (hb : B ≤ b) (hc : C ≤ c) (he : E ≤ e) :
    A * (B * (C * E)) ≤ a * (b * (c * e)) :=
  Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc he))

theorem p23 {P : ℕ} (hP : P.Prime) (h5 : P < 5) : P = 2 ∨ P = 3 := by
  have := hP.two_le
  interval_cases P <;> simp_all <;> norm_num at hP

theorem gt3 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : 3 < p := by
  have := hp.two_le
  rcases Nat.lt_or_ge 3 p with h | h
  · exact h
  · interval_cases p <;> simp_all

theorem odd_unique {n : ℕ} (hn : n ≠ 0) (h4 : d n % 4 ≠ 0) :
    ∀ p r, p.Prime → r.Prime → Odd (n.factorization p) → Odd (n.factorization r) → p = r := by
  intro p r hp hr hop hor
  by_contra hpr
  have mem : ∀ s, s.Prime → Odd (n.factorization s) → s ∈ n.primeFactors := fun s hs ho => by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (fun h => by rw [h] at ho; exact absurd ho (by decide))
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem x hp hop
    · exact mem x hr hor
  have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun x => n.factorization x + 1) hsub
  rw [Finset.prod_pair hpr, ← d_eq_prod hn] at hdvd
  obtain ⟨a, ha⟩ := hop
  obtain ⟨b, hb⟩ := hor
  rw [ha, hb] at hdvd
  have : 4 ∣ d n := Dvd.dvd.trans ⟨(a + 1) * (b + 1), by ring⟩ hdvd
  omega

theorem big_exp {a l : ℕ} (ha : a ≠ 0) (hl : l.Prime) (hdl : l ∣ d a) : 2 ^ (l - 1) ≤ a := by
  rw [d_eq_prod ha] at hdl
  obtain ⟨p, hp, hpl⟩ := (Prime.dvd_finset_prod_iff hl.prime _).mp hdl
  have pp := Nat.prime_of_mem_primeFactors hp
  have hle : l ≤ a.factorization p + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpl
  calc 2 ^ (l - 1) ≤ p ^ (l - 1) := Nat.pow_le_pow_left pp.two_le _
    _ ≤ p ^ a.factorization p := Nat.pow_le_pow_right pp.pos (by omega)
    _ ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (Nat.ordProj_dvd a p)

theorem d_cop {a b : ℕ} (h : Nat.Coprime a b) : d (a * b) = d a * d b := by
  unfold d; exact Nat.Coprime.card_divisors_mul h

theorem d_ppow {p : ℕ} (hp : p.Prime) (k : ℕ) : d (p ^ k) = k + 1 := by
  unfold d; rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem d_prime {p : ℕ} (hp : p.Prime) : d p = 2 := by
  have := d_ppow hp 1; simpa using this

theorem d1260 : d 1260 = 36 := by
  rw [show (1260 : ℕ) = 2 ^ 2 * (3 ^ 2 * (5 * 7)) by norm_num, d_cop (by norm_num), d_cop (by norm_num),
    d_cop (by norm_num), d_ppow Nat.prime_two, d_ppow Nat.prime_three, d_prime (by norm_num),
    d_prime (by norm_num)]

theorem d25200 : d 25200 = 90 := by
  rw [show (25200 : ℕ) = 2 ^ 4 * (3 ^ 2 * (5 ^ 2 * 7)) by norm_num, d_cop (by norm_num), d_cop (by norm_num),
    d_cop (by norm_num), d_ppow Nat.prime_two, d_ppow Nat.prime_three, d_ppow (by norm_num),
    d_prime (by norm_num)]

theorem d27720 : d 27720 = 96 := by
  rw [show (27720 : ℕ) = 2 ^ 3 * (3 ^ 2 * (5 * (7 * 11))) by norm_num, d_cop (by norm_num),
    d_cop (by norm_num), d_cop (by norm_num), d_cop (by norm_num), d_ppow Nat.prime_two,
    d_ppow Nat.prime_three, d_prime (by norm_num), d_prime (by norm_num), d_prime (by norm_num)]

theorem d83160 : d 83160 = 128 := by
  rw [show (83160 : ℕ) = 2 ^ 3 * (3 ^ 3 * (5 * (7 * 11))) by norm_num, d_cop (by norm_num),
    d_cop (by norm_num), d_cop (by norm_num), d_cop (by norm_num), d_ppow Nat.prime_two,
    d_ppow Nat.prime_three, d_prime (by norm_num), d_prime (by norm_num), d_prime (by norm_num)]

theorem d98280 : d 98280 = 128 := by
  rw [show (98280 : ℕ) = 2 ^ 3 * (3 ^ 3 * (5 * (7 * 13))) by norm_num, d_cop (by norm_num),
    d_cop (by norm_num), d_cop (by norm_num), d_cop (by norm_num), d_ppow Nat.prime_two,
    d_ppow Nat.prime_three, d_prime (by norm_num), d_prime (by norm_num), d_prime (by norm_num)]

theorem d100800 : d 100800 = 126 := by
  rw [show (100800 : ℕ) = 2 ^ 6 * (3 ^ 2 * (5 ^ 2 * 7)) by norm_num, d_cop (by norm_num), d_cop (by norm_num),
    d_cop (by norm_num), d_ppow Nat.prime_two, d_ppow Nat.prime_three, d_ppow (by norm_num),
    d_prime (by norm_num)]

theorem ineq1 : (100800 : ℕ) ^ 126 < 98280 ^ 128 := by norm_num
theorem ineq2 : (27720 : ℕ) ^ 88 < 25200 ^ 90 := by norm_num

/-! ### Small `n`: a kernel-checked table up to 1260 -/

theorem card_cnt {x : ℕ} (hx : x ≠ 0) :
    x.divisors.card = ((List.range (x + 1)).filter (fun k => x % k == 0)).length := by
  rw [← Nat.filter_dvd_eq_divisors hx]
  rw [Finset.card_def, Finset.filter_val]
  simp only [Finset.range_val, Multiset.range, Multiset.filter_coe, Multiset.coe_card]
  congr 1
  apply List.filter_congr
  intro k _
  cases h : x % k == 0 <;> simp_all [Nat.dvd_iff_mod_eq_zero]

/-- The integers up to 1260 whose divisor count is at least that of every smaller integer,
with their divisor counts. -/
def LP : List (ℕ × ℕ) := [(1, 1), (2, 2), (3, 2), (4, 3), (6, 4), (8, 4), (10, 4), (12, 6), (18, 6),
  (20, 6), (24, 8), (30, 8), (36, 9), (48, 10), (60, 12), (72, 12), (84, 12), (90, 12), (96, 12),
  (108, 12), (120, 16), (168, 16), (180, 18), (240, 20), (336, 20), (360, 24), (420, 24), (480, 24),
  (504, 24), (540, 24), (600, 24), (630, 24), (660, 24), (672, 24), (720, 30), (840, 32), (1080, 32),
  (1260, 36)]

/-- Divisor count by trial division (equal to `d` on positive integers, `card_cnt`). -/
def cnt (x : ℕ) : ℕ := ((List.range (x + 1)).filter (fun k => x % k == 0)).length

/-- Largest divisor count in `LP` among entries below `x`. -/
def bnd (x : ℕ) : ℕ := LP.foldr (fun c m => if c.1 < x then max c.2 m else m) 0

/-- Last entry of `LP` below `n`. -/
def lastBelow (n : ℕ) : ℕ × ℕ := LP.foldl (fun acc c => if c.1 < n then c else acc) (1, 1)

theorem d_cnt {x : ℕ} (hx : 0 < x) : d x = cnt x := by
  unfold d cnt; exact card_cnt hx.ne'

set_option maxHeartbeats 0 in
theorem T1 : ∀ x ∈ List.range 1261, 0 < x → x ∈ LP.map Prod.fst ∨ cnt x < bnd x := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem T2 : ∀ n ∈ List.range 1261, 1 < n → cnt n < (lastBelow n).2 →
    n ^ cnt n < (lastBelow n).1 ^ (lastBelow n).2 := by
  decide +kernel

theorem T2a : ∀ n ∈ List.range 1261, 1 < n → lastBelow n ∈ LP ∧ (lastBelow n).1 < n ∧
    ∀ c ∈ LP, c.1 < n → c.1 ≤ (lastBelow n).1 := by
  decide +kernel

theorem T3 : ∀ c ∈ LP, cnt c.1 = c.2 ∧ 0 < c.1 := by decide +kernel

theorem T4 : ∀ c ∈ LP, ∀ c' ∈ LP, c.1 ≤ c'.1 → c.2 ≤ c'.2 := by decide +kernel

theorem foldr_bnd (L : List (ℕ × ℕ)) (x v : ℕ)
    (h : v < L.foldr (fun c m => if c.1 < x then max c.2 m else m) 0) :
    ∃ c ∈ L, c.1 < x ∧ v < c.2 := by
  induction L with
  | nil => simp at h
  | cons c L ih =>
    simp only [List.foldr_cons] at h
    split_ifs at h with hc
    · rcases lt_max_iff.mp h with h | h
      · exact ⟨c, List.mem_cons_self .., hc, h⟩
      · obtain ⟨c', hc', h1, h2⟩ := ih h
        exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩
    · obtain ⟨c', hc', h1, h2⟩ := ih h
      exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

theorem small_case {a n : ℕ} (hn : n ≤ 1260) (ha : 0 < a) (han : a < n)
    (hcount : ∀ j, 0 < j → j < n → d j ≤ d a) (hlast : ∀ j, 0 < j → j < n → d j = d a → j ≤ a)
    (hdef : d n < d a) : n ^ d n < a ^ d a := by
  have hn1 : 1 < n := by omega
  have hnr : n ∈ List.range 1261 := List.mem_range.mpr (by omega)
  have har : a ∈ List.range 1261 := List.mem_range.mpr (by omega)
  obtain ⟨hgL, hgn, hgmax⟩ := T2a n hnr hn1
  have dLP : ∀ c ∈ LP, d c.1 = c.2 := fun c hc => by
    rw [d_cnt (T3 c hc).2]; exact (T3 c hc).1
  have hpos : ∀ c ∈ LP, 0 < c.1 := fun c hc => (T3 c hc).2
  rcases T1 a har ha with haL | hab
  · obtain ⟨c, hc, hca⟩ := List.mem_map.mp haL
    have hag : a ≤ (lastBelow n).1 := hca ▸ hgmax c hc (hca ▸ han)
    have h1 : d a ≤ d (lastBelow n).1 := by
      rw [← hca, dLP c hc, dLP _ hgL]; exact T4 c hc _ hgL (hca ▸ hag)
    have h2 := hcount _ (hpos _ hgL) hgn
    have hga : (lastBelow n).1 ≤ a := hlast _ (hpos _ hgL) hgn (by omega)
    have hgeq : (lastBelow n).1 = a := by omega
    have hda : d a = (lastBelow n).2 := by rw [← hgeq]; exact dLP _ hgL
    have := T2 n hnr hn1 (by rw [← d_cnt (by omega), ← hda]; exact hdef)
    rw [← d_cnt (by omega), hgeq] at this
    rwa [hda]
  · obtain ⟨c, hc, hca, hlt⟩ := foldr_bnd LP a _ hab
    have := hcount c.1 (hpos c hc) (by omega)
    rw [dLP c hc, d_cnt ha] at this
    omega

theorem odd_d_even_exp {n : ℕ} (hn : n ≠ 0) (h : Odd (d n)) : ∀ p, Even (n.factorization p) := by
  intro p
  by_cases hp : p ∈ n.primeFactors
  · by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h2 : 2 ∣ ∏ x ∈ n.primeFactors, (n.factorization x + 1) :=
      (even_iff_two_dvd.mp hodd.add_one).trans (Finset.dvd_prod_of_mem _ hp)
    rw [d_eq_prod hn] at h
    exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr h2)
  · rw [fac_zero_of_not_mem hp]; exact ⟨0, rfl⟩

theorem le5 {x : ℕ} (hx : x.Prime) (h5 : x ≤ 5) : x = 2 ∨ x = 3 ∨ x = 5 := by
  have := hx.two_le
  interval_cases x <;> simp_all <;> norm_num at hx


/-! ### Squares: a smaller integer with proportionally more divisors -/

theorem caseAR {n p r : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : 2 ≤ n.factorization p) (hr : r.Prime)
    (hrn : ¬ r ∣ n) (hrp : r < p) (hd : 1 ≤ d n) : ∃ j, 0 < j ∧ j < n ∧ 10 * d n < 9 * d j := by
  have hpd : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hne : p ≠ r := by omega
  obtain ⟨h0, hlt, key⟩ := witness hn hpd hr.pos hrp {p, r} (fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hr.factorization, hp.factorization, Ne.symm hx.1, Ne.symm hx.2])
  rw [Finset.prod_pair hne] at key
  simp [hr.factorization, hp.factorization, Finsupp.single_apply, hne, Ne.symm hne,
    Nat.factorization_eq_zero_of_not_dvd hrn] at key
  rw [Nat.sub_add_cancel (by omega)] at key
  refine ⟨_, h0, hlt, ?_⟩
  by_contra! hc
  nlinarith [Nat.mul_le_mul hpn hd]

theorem caseSqR {n P r : ℕ} (hn : n ≠ 0) (hP : P.Prime) (hr : r.Prime) (he : 4 ≤ n.factorization P)
    (hrn : ¬ r ∣ n) (hrP : r < P ^ 2) (hd : 1 ≤ d n) : ∃ j, 0 < j ∧ j < n ∧ 10 * d n < 9 * d j := by
  have hne : P ≠ r := fun h => hrn (h ▸ fdvd (by omega))
  obtain ⟨h0, hlt, key⟩ := witness hn (pdvd hn hP (k := 2) (by omega)) hr.pos hrP {P, r}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpr hr, fpow hP]; simp [Ne.symm hx.1, Ne.symm hx.2])
  rw [Finset.prod_pair hne] at key
  simp only [fpr hr, fpow hP, fz hrn] at key; simp [hne, Ne.symm hne, fz hrn] at key
  refine ⟨_, h0, hlt, ?_⟩
  by_contra! hc
  obtain ⟨e, he'⟩ : ∃ e, n.factorization P = e + 4 := ⟨_, (Nat.sub_add_cancel he).symm⟩
  rw [he', show e + 4 - 2 + 1 = e + 3 by omega] at key
  nlinarith

theorem caseP2R {n : ℕ} (hn : n ≠ 0) (h2 : 2 ≤ n.factorization 2) (h3 : ¬ 3 ∣ n)
    (hb : d n ≤ 2 * (n.factorization 2 + 1)) (hd : 33 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ 10 * d n < 9 * d j := by
  obtain ⟨h0, hlt, key⟩ := witness hn (pdvd hn Nat.prime_two (k := 2) h2) (by norm_num : 0 < 3)
    (by norm_num : 3 < 2 ^ 2) {2, 3}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpr Nat.prime_three, fpow Nat.prime_two]; simp [Ne.symm hx.1, Ne.symm hx.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / 2 ^ 2 * 3) = x at key ⊢
  rw [Finset.prod_pair (by norm_num)] at key
  simp only [fpr Nat.prime_three, fpow Nat.prime_two, fz h3] at key; simp [fz h3] at key
  by_contra! hc
  obtain ⟨e, he⟩ : ∃ e, n.factorization 2 = e + 16 := ⟨n.factorization 2 - 16, by omega⟩
  rw [he, show e + 16 - 2 = e + 14 by omega] at key
  nlinarith

theorem caseP3dR {n : ℕ} (hn : n ≠ 0) (h2 : 6 ≤ n.factorization 2) (h3 : n.factorization 3 = 2)
    (h5 : ¬ 5 ∣ n) (hd : 1 ≤ d n) : ∃ j, 0 < j ∧ j < n ∧ 10 * d n < 9 * d j := by
  have p5 : Nat.Prime 5 := by norm_num
  obtain ⟨h0, hlt, key⟩ := witness hn (pqdvd Nat.prime_two Nat.prime_three (by norm_num)
      (fdvd (by omega)) (fdvd (by omega))) (by norm_num : 0 < 5) (by norm_num : 5 < 2 * 3) {2, 3, 5}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpr p5, fmul (by norm_num : (2:ℕ) ≠ 0) (by norm_num : (3:ℕ) ≠ 0),
        fpr Nat.prime_two, fpr Nat.prime_three]
      simp [Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / (2 * 3) * 5) = x at key ⊢
  rw [Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num)] at key
  simp only [fpr p5, fmul (by norm_num : (2:ℕ) ≠ 0) (by norm_num : (3:ℕ) ≠ 0),
        fpr Nat.prime_two, fpr Nat.prime_three, fz h5, h3] at key
  simp [fz h5, h3] at key
  by_contra! hc
  obtain ⟨a, ha⟩ : ∃ a, n.factorization 2 = a + 6 := ⟨n.factorization 2 - 6, by omega⟩
  rw [ha, show a + 6 - 1 = a + 5 by omega] at key
  nlinarith

/-- `j = n r / (P t)` with `v_P = 2`: ratio `4 e_t / (3 (e_t + 1))`. -/
theorem caseB2R {n P t r m : ℕ} (hn : n ≠ 0) (hP : P.Prime) (ht : t.Prime) (hr : r.Prime) (hPt : P ≠ t)
    (hrn : ¬ r ∣ n) (hrPt : r < P * t) (heP : n.factorization P = 2)
    (het : 4 ≤ n.factorization t) (hd : 1 ≤ d n)
    (hm : 3 * (m + 1) * (n.factorization t + 1) < 4 * m * n.factorization t) :
    ∃ j, 0 < j ∧ j < n ∧ (m + 1) * d n < m * d j := by
  have hrP : r ≠ P := fun h => hrn (h ▸ fdvd (by omega))
  have hrt : r ≠ t := fun h => hrn (h ▸ fdvd (by omega))
  obtain ⟨h0, hlt, key⟩ := witness hn (pqdvd hP ht hPt (fdvd (by omega)) (fdvd (by omega))) hr.pos hrPt
    {P, t, r}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpr hr, fmul hP.ne_zero ht.ne_zero, fpr hP, fpr ht]
      simp [Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / (P * t) * r) = x at key ⊢
  rw [Finset.prod_insert (by simp [hPt, Ne.symm hrP]), Finset.prod_pair (Ne.symm hrt)] at key
  simp only [fpr hr, fmul hP.ne_zero ht.ne_zero, fpr hP, fpr ht, fz hrn] at key
  simp [hPt, Ne.symm hPt, hrP, hrt, Ne.symm hrP, Ne.symm hrt, fz hrn, heP] at key
  generalize n.factorization t = e at key hm het
  rw [show e - 1 + 1 = e by omega] at key
  -- key : x * (3 * (e + 1)) = d n * (2 * (e * 2))
  by_contra! hc
  have h1 : m * x * (3 * (e + 1)) ≤ (m + 1) * d n * (3 * (e + 1)) := Nat.mul_le_mul_right _ hc
  have h2 : m * x * (3 * (e + 1)) = m * (d n * (4 * e)) := by rw [mul_assoc, key]; ring
  have h3 : (m + 1) * d n * (3 * (e + 1)) < m * (d n * (4 * e)) := by
    have := Nat.mul_lt_mul_of_pos_left hm (show 0 < d n by omega)
    nlinarith
  omega

theorem caseFourPR {n P : ℕ} (hn : n ≠ 0) (hP : P.Prime) (hP5 : 5 ≤ P) (h2 : n.factorization 2 = 2)
    (heP : n.factorization P = 2) (hd : 1 ≤ d n) : ∃ j, 0 < j ∧ j < n ∧ 11 * d n < 10 * d j := by
  have h2P : 2 ≠ P := by omega
  obtain ⟨h0, hlt, key⟩ := witness hn (fdvd (p := P) (by omega)) (by norm_num : 0 < 2 ^ 2)
    (by omega : 2 ^ 2 < P) {2, P}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpow Nat.prime_two, fpr hP]; simp [Ne.symm hx.1, Ne.symm hx.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / P * 2 ^ 2) = x at key ⊢
  rw [Finset.prod_pair h2P] at key
  simp only [fpow Nat.prime_two, fpr hP] at key; simp [h2P, Ne.symm h2P, h2, heP] at key
  omega

theorem lt7 {x : ℕ} (hx : x.Prime) (h : x < 7) : x ≤ 5 := by
  interval_cases x <;> simp_all <;> norm_num at hx

theorem dvd4 {n a b c e : ℕ} (hab : Nat.Coprime a b) (habc : Nat.Coprime (a * b) c)
    (habce : Nat.Coprime (a * b * c) e) (ha : a ∣ n) (hb : b ∣ n) (hc : c ∣ n) (he : e ∣ n) :
    a * b * c * e ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd habce
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd habc (Nat.Coprime.mul_dvd_of_dvd_of_dvd hab ha hb) hc) he

theorem d3600 : d 3600 = 45 := by
  rw [show (3600 : ℕ) = 2 ^ 4 * (3 ^ 2 * 5 ^ 2) by norm_num, d_cop (by norm_num), d_cop (by norm_num),
    d_ppow Nat.prime_two, d_ppow Nat.prime_three, d_ppow (by norm_num)]

theorem d_two_mul {a : ℕ} (ha : 0 < a) : d a < d (2 * a) := by
  unfold d
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Nat.divisors_subset_of_dvd (by omega) (Dvd.intro_left 2 rfl))]
  refine ⟨2 * a, Nat.mem_divisors_self _ (by omega), fun h => ?_⟩
  have := Nat.divisor_le h
  omega

/-! ### One odd exponent: ratio witnesses -/

theorem fac_dvd_d {n : ℕ} (hn : n ≠ 0) (p : ℕ) : n.factorization p + 1 ∣ d n := by
  by_cases hp : p ∈ n.primeFactors
  · rw [d_eq_prod hn]; exact Finset.dvd_prod_of_mem _ hp
  · rw [fac_zero_of_not_mem hp]; exact one_dvd _

theorem no3 {n : ℕ} (hn : n ≠ 0) (h42 : d n % 4 = 2) (p : ℕ) : n.factorization p ≠ 3 := by
  intro h
  obtain ⟨c, hc⟩ := fac_dvd_d hn p
  rw [h] at hc
  omega

theorem odd_d_of_even {n : ℕ} (hn : n ≠ 0) (h : ∀ p, Even (n.factorization p)) : Odd (d n) := by
  rw [d_eq_prod hn]
  apply Finset.prod_induction _ (fun x => Odd x) (fun a b ha hb => ha.mul hb) (by decide)
  intro p _
  exact (h p).add_one

theorem pin {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) (hS : ∀ p, p.Prime → p ∣ n → p ∈ S) :
    n = ∏ p ∈ S, p ^ n.factorization p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_subset
  · intro p hp
    exact hS p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  · intro p _ hp
    simp [fac_zero_of_not_mem hp]

theorem cop_pp {p q : ℕ} (a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.Coprime (p ^ a) (q ^ b) :=
  Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).mpr hpq)

theorem le_of_cop {n a b : ℕ} (hn : n ≠ 0) (hab : Nat.Coprime a b) (ha : a ∣ n) (hb : b ∣ n) :
    a * b ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (hab.mul_dvd_of_dvd_of_dvd ha hb)

/-- A prime outside `{2, 3, 5, 7}` is coprime to `2^a 3^b 5^c 7^e`. -/
theorem cop4 {q : ℕ} (a b c e : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (h5 : q ≠ 5) (h7 : q ≠ 7) :
    Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ e) q := by
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have k := fun (p : ℕ) (k : ℕ) (hp : p.Prime) (hpq : p ≠ q) =>
    (by simpa using cop_pp k 1 hp hq hpq : Nat.Coprime (p ^ k) q)
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (k 2 a Nat.prime_two (Ne.symm h2))
    (k 3 b Nat.prime_three (Ne.symm h3))) (k 5 c p5 (Ne.symm h5))) (k 7 e p7 (Ne.symm h7))

theorem le7 {x : ℕ} (hx : x.Prime) (h : x ≤ 7) : x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 7 := by
  have := hx.two_le
  interval_cases x <;> simp_all <;> norm_num at hx

theorem two_or_four {e : ℕ} (h1 : 1 ≤ e) (h5 : e < 5) (h3 : e ≠ 3) (h1' : e ≠ 1) : e = 2 ∨ e = 4 := by
  omega

theorem lt11 {x : ℕ} (hx : x.Prime) (h : x < 11) : x ≤ 7 := by
  interval_cases x <;> simp_all <;> norm_num at hx

theorem p111317 {x : ℕ} (hx : x.Prime) (h1 : 11 ≤ x) (h2 : x < 19) : x = 11 ∨ x = 13 ∨ x = 17 := by
  interval_cases x <;> simp_all <;> norm_num at hx

/-- `j = 3n/4` with `v_3(n) = 1`. -/
theorem caseP2R1 {n : ℕ} (hn : n ≠ 0) (h2 : 2 ≤ n.factorization 2) (h3 : n.factorization 3 = 1)
    (hb : d n ≤ 2 * (n.factorization 2 + 1)) (hd : 38 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ 10 * d n < 9 * d j := by
  obtain ⟨h0, hlt, key⟩ := witness hn (pdvd hn Nat.prime_two (k := 2) h2) (by norm_num : 0 < 3)
    (by norm_num : 3 < 2 ^ 2) {2, 3}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpr Nat.prime_three, fpow Nat.prime_two]; simp [Ne.symm hx.1, Ne.symm hx.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / 2 ^ 2 * 3) = x at key ⊢
  rw [Finset.prod_pair (by norm_num)] at key
  simp only [fpr Nat.prime_three, fpow Nat.prime_two, h3] at key; simp [h3] at key
  by_contra! hc
  obtain ⟨e, he⟩ : ∃ e, n.factorization 2 = e + 18 := ⟨n.factorization 2 - 18, by omega⟩
  rw [he, show e + 18 - 2 = e + 16 by omega] at key
  nlinarith

/-- `j = 7n/8`. -/
theorem caseP3bR {n : ℕ} (hn : n ≠ 0) (h2 : 6 ≤ n.factorization 2) (h7 : ¬ 7 ∣ n) (hd : 1 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ 10 * d n < 9 * d j := by
  have p7 : Nat.Prime 7 := by norm_num
  obtain ⟨h0, hlt, key⟩ := witness hn (pdvd hn Nat.prime_two (k := 3) (by omega)) (by norm_num : 0 < 7)
    (by norm_num : 7 < 2 ^ 3) {2, 7}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpr p7, fpow Nat.prime_two]; simp [Ne.symm hx.1, Ne.symm hx.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / 2 ^ 3 * 7) = x at key ⊢
  rw [Finset.prod_pair (by norm_num)] at key
  simp only [fpr p7, fpow Nat.prime_two, fz h7] at key; simp [fz h7] at key
  by_contra! hc
  obtain ⟨e, he⟩ : ∃ e, n.factorization 2 = e + 6 := ⟨n.factorization 2 - 6, by omega⟩
  rw [he, show e + 6 - 3 = e + 3 by omega] at key
  nlinarith

/-- `j = n s² / P` with `v_s ∈ {1, 2}`, `v_P = 2`: ratio `4/3` or `10/9`. -/
theorem caseSqUpR {n s P : ℕ} (hn : n ≠ 0) (hs : s.Prime) (hP : P.Prime) (hsP : s ^ 2 < P)
    (hes : n.factorization s = 1 ∨ n.factorization s = 2) (heP : n.factorization P = 2)
    (hd : 1 ≤ d n) : ∃ j, 0 < j ∧ j < n ∧ 11 * d n < 10 * d j := by
  have hsP' : s ≠ P := by
    intro h; subst h; nlinarith [hs.two_le]
  obtain ⟨h0, hlt, key⟩ := witness hn (fdvd (p := P) (by omega)) (pow_pos hs.pos 2) hsP {s, P}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fpow hs, fpr hP]; simp [Ne.symm hx.1, Ne.symm hx.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / P * s ^ 2) = x at key ⊢
  rw [Finset.prod_pair hsP'] at key
  simp only [fpow hs, fpr hP] at key; simp [hsP', Ne.symm hsP', heP] at key
  rcases hes with h | h <;> rw [h] at key <;> omega

/-- `j = 33n/35` with `v_3 = 1`, `v_5 ≥ 2`, `v_7 = 2`. -/
theorem caseB7q3 {n : ℕ} (hn : n ≠ 0) (h3 : n.factorization 3 = 1) (h5 : 2 ≤ n.factorization 5)
    (h7 : n.factorization 7 = 2) (h11 : ¬ 11 ∣ n) (hd : 1 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ 10 * d n < 9 * d j := by
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  obtain ⟨h0, hlt, key⟩ := witness hn (pqdvd p5 p7 (by norm_num) (fdvd (by omega)) (fdvd (by omega)))
    (by norm_num : 0 < 3 * 11) (by norm_num : 3 * 11 < 5 * 7) {3, 5, 7, 11}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fmul (by norm_num : (3:ℕ) ≠ 0) (by norm_num : (11:ℕ) ≠ 0),
        fmul (by norm_num : (5:ℕ) ≠ 0) (by norm_num : (7:ℕ) ≠ 0),
        fpr p5, fpr p7, fpr p11, fpr Nat.prime_three]
      simp [Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2.1, Ne.symm hx.2.2.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / (5 * 7) * (3 * 11)) = x at key ⊢
  rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
    Finset.prod_pair (by norm_num)] at key
  simp only [fmul (by norm_num : (3:ℕ) ≠ 0) (by norm_num : (11:ℕ) ≠ 0),
        fmul (by norm_num : (5:ℕ) ≠ 0) (by norm_num : (7:ℕ) ≠ 0),
        fpr p5, fpr p7, fpr p11, fpr Nat.prime_three, fz h11, h3, h7] at key
  simp [fz h11, h3, h7] at key
  by_contra! hc
  obtain ⟨e, he⟩ : ∃ e, n.factorization 5 = e + 2 := ⟨n.factorization 5 - 2, by omega⟩
  rw [he, show e + 2 - 1 + 1 = e + 2 by omega] at key
  nlinarith [Nat.mul_le_mul_right (e + 3) hc]

/-- `j = 63n/(5q)` with `v_3 = v_5 = 2`, `v_q = 1`, `7 ∤ n`: ratio `10/9`. -/
theorem caseB5aR {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hq3 : q ≠ 3) (hq5 : q ≠ 5) (hq7 : q ≠ 7)
    (hq13 : 13 ≤ q) (h3 : n.factorization 3 = 2) (h5 : n.factorization 5 = 2)
    (hqe : n.factorization q = 1) (h7 : ¬ 7 ∣ n) (hd : 1 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ 11 * d n < 10 * d j := by
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  obtain ⟨h0, hlt, key⟩ := witness hn (pqdvd p5 hq (Ne.symm hq5) (fdvd (by omega)) (fdvd (by omega)))
    (by norm_num : 0 < 3 ^ 2 * 7) (by omega : 3 ^ 2 * 7 < 5 * q) {3, 5, 7, q}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fmul (by norm_num : (3 ^ 2:ℕ) ≠ 0) (by norm_num : (7:ℕ) ≠ 0),
        fmul (by norm_num : (5:ℕ) ≠ 0) hq.ne_zero, fpow Nat.prime_three, fpr p5, fpr p7, fpr hq]
      simp [Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2.1, Ne.symm hx.2.2.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / (5 * q) * (3 ^ 2 * 7)) = x at key ⊢
  rw [Finset.prod_insert (by simp [Ne.symm hq3]), Finset.prod_insert (by simp [Ne.symm hq5]),
    Finset.prod_pair (Ne.symm hq7)] at key
  simp only [fmul (by norm_num : (3 ^ 2:ℕ) ≠ 0) (by norm_num : (7:ℕ) ≠ 0),
        fmul (by norm_num : (5:ℕ) ≠ 0) hq.ne_zero, fpow Nat.prime_three, fpr p5, fpr p7, fpr hq,
        fz h7, h3, h5, hqe] at key
  simp [fz h7, h3, h5, hqe, hq3, hq5, hq7, Ne.symm hq3, Ne.symm hq5, Ne.symm hq7] at key
  omega

/-- `j = 33n/40` with `v_2 ≥ 8`, `v_3 = v_5 = 2`. -/
theorem caseI5aR {n : ℕ} (hn : n ≠ 0) (h2 : 8 ≤ n.factorization 2) (h3 : n.factorization 3 = 2)
    (h5 : n.factorization 5 = 2) (h11 : ¬ 11 ∣ n) (hd : 1 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ 10 * d n < 9 * d j := by
  have p5 : Nat.Prime 5 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  obtain ⟨h0, hlt, key⟩ := witness hn
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (pdvd hn Nat.prime_two (k := 3) (by omega))
      (fdvd (p := 5) (by omega)))
    (by norm_num : 0 < 3 * 11) (by norm_num : 3 * 11 < 2 ^ 3 * 5) {2, 3, 5, 11}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fmul (by norm_num : (3:ℕ) ≠ 0) (by norm_num : (11:ℕ) ≠ 0),
        fmul (by norm_num : (2 ^ 3:ℕ) ≠ 0) (by norm_num : (5:ℕ) ≠ 0),
        fpow Nat.prime_two, fpr p5, fpr p11, fpr Nat.prime_three]
      simp [Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2.1, Ne.symm hx.2.2.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / (2 ^ 3 * 5) * (3 * 11)) = x at key ⊢
  rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
    Finset.prod_pair (by norm_num)] at key
  simp only [fmul (by norm_num : (3:ℕ) ≠ 0) (by norm_num : (11:ℕ) ≠ 0),
        fmul (by norm_num : (2 ^ 3:ℕ) ≠ 0) (by norm_num : (5:ℕ) ≠ 0),
        fpow Nat.prime_two, fpr p5, fpr p11, fpr Nat.prime_three, fz h11, h3, h5] at key
  simp [fz h11, h3, h5] at key
  by_contra! hc
  obtain ⟨e, he⟩ : ∃ e, n.factorization 2 = e + 8 := ⟨n.factorization 2 - 8, by omega⟩
  rw [he, show e + 8 - 3 = e + 5 by omega] at key
  nlinarith

/-- `j = r n / (4 P)` with `v_2 ≥ 8`, `v_P = 2`: ratio `≥ 28/27`. -/
theorem caseI4R {n P r : ℕ} (hn : n ≠ 0) (hP : P.Prime) (hr : r.Prime) (hP2 : P ≠ 2) (hr2 : r ≠ 2)
    (hrP : r ≠ P) (h2 : 8 ≤ n.factorization 2) (heP : n.factorization P = 2) (hrn : ¬ r ∣ n)
    (hr4 : r < 2 ^ 2 * P) (hd : 1 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ 29 * d n < 28 * d j := by
  obtain ⟨h0, hlt, key⟩ := witness hn
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by simpa using cop_pp 2 1 Nat.prime_two hP (Ne.symm hP2))
      (pdvd hn Nat.prime_two (k := 2) (by omega)) (fdvd (p := P) (by omega)))
    hr.pos hr4 {2, P, r}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fmul (by norm_num : (2 ^ 2:ℕ) ≠ 0) hP.ne_zero, fpow Nat.prime_two, fpr hP, fpr hr]
      simp [Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / (2 ^ 2 * P) * r) = x at key ⊢
  rw [Finset.prod_insert (by simp [Ne.symm hP2, Ne.symm hr2]), Finset.prod_pair (Ne.symm hrP)] at key
  simp only [fmul (by norm_num : (2 ^ 2:ℕ) ≠ 0) hP.ne_zero, fpow Nat.prime_two, fpr hP, fpr hr,
    fz hrn, heP] at key
  simp [fz hrn, heP, hP2, hr2, hrP, Ne.symm hP2, Ne.symm hr2, Ne.symm hrP] at key
  by_contra! hc
  obtain ⟨e, he⟩ : ∃ e, n.factorization 2 = e + 8 := ⟨n.factorization 2 - 8, by omega⟩
  rw [he, show e + 8 - 2 = e + 6 by omega] at key
  nlinarith

/-- `j = 4 r n / (t P)` with `v_t = v_P = 2`, `v_2 ≤ 6`: ratio `8 (v_2 + 3) / (9 (v_2 + 1))`. -/
theorem caseITR {n t P r : ℕ} (hn : n ≠ 0) (ht : t.Prime) (hP : P.Prime) (hr : r.Prime)
    (ht2 : t ≠ 2) (hP2 : P ≠ 2) (hr2 : r ≠ 2) (htP : t ≠ P) (hrt : r ≠ t) (hrP : r ≠ P)
    (het : n.factorization t = 2) (heP : n.factorization P = 2) (h2 : n.factorization 2 ≤ 6)
    (hrn : ¬ r ∣ n) (hlt4 : 2 ^ 2 * r < t * P) (hd : 1 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ 10 * d n < 9 * d j := by
  obtain ⟨h0, hlt, key⟩ := witness hn (pqdvd ht hP htP (fdvd (by omega)) (fdvd (by omega)))
    (by have := hr.pos; positivity) hlt4 {2, t, P, r}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [fmul (by norm_num : (2 ^ 2:ℕ) ≠ 0) hr.ne_zero, fmul ht.ne_zero hP.ne_zero,
        fpow Nat.prime_two, fpr ht, fpr hP, fpr hr]
      simp [Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2.1, Ne.symm hx.2.2.2])
  refine ⟨_, h0, hlt, ?_⟩
  generalize d (n / (t * P) * (2 ^ 2 * r)) = x at key ⊢
  rw [Finset.prod_insert (by simp [Ne.symm ht2, Ne.symm hP2, Ne.symm hr2]),
    Finset.prod_insert (by simp [htP, Ne.symm hrt]), Finset.prod_pair (Ne.symm hrP)] at key
  simp only [fmul (by norm_num : (2 ^ 2:ℕ) ≠ 0) hr.ne_zero, fmul ht.ne_zero hP.ne_zero,
        fpow Nat.prime_two, fpr ht, fpr hP, fpr hr, fz hrn, het, heP] at key
  simp [fz hrn, het, heP, ht2, hP2, hr2, htP, hrt, hrP, Ne.symm ht2, Ne.symm hP2, Ne.symm hr2,
    Ne.symm htP, Ne.symm hrt, Ne.symm hrP] at key
  by_contra! hc
  generalize n.factorization 2 = e at key h2
  nlinarith

set_option maxHeartbeats 4000000 in
/-- One odd exponent (`d n ≡ 2 mod 4`), `d n ≥ 38`, `n ≥ 2048`, `n` not exceptional: some `j < n` and
`m` with `2 ^ (m + 1) ≤ n` and `(m + 1) d n < m d j`. -/
theorem ooTreeR {n : ℕ} (hn : n ≠ 0) (h42 : d n % 4 = 2) (hd : 38 ≤ d n) (hbig : 2048 ≤ n)
    (hx1 : n ≠ 25200) (hx2 : n ≠ 35280) (hx3 : n ≠ 39600) (hx4 : n ≠ 100800) :
    ∃ j m, 0 < j ∧ j < n ∧ 2 ^ (m + 1) ≤ n ∧ (m + 1) * d n < m * d j := by
  classical
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p19 : Nat.Prime 19 := by norm_num
  have q23 : Nat.Prime 23 := by norm_num
  have h10 : 2 ^ (9 + 1) ≤ n := by norm_num; omega
  have h11 : 2 ^ (10 + 1) ≤ n := by norm_num; omega
  have hd1 : 1 ≤ d n := by omega
  have hodd := odd_unique hn (by omega)
  have hno3 := no3 hn h42
  -- the prime with an odd exponent
  obtain ⟨q, hq, hqodd⟩ : ∃ q, q.Prime ∧ Odd (n.factorization q) := by
    by_contra! h
    have hev : ∀ p, Even (n.factorization p) := fun p => by
      by_cases hp : p.Prime
      · exact Nat.not_odd_iff_even.mp (h p hp)
      · rw [Nat.factorization_eq_zero_of_not_prime n hp]; exact ⟨0, rfl⟩
    have := odd_d_of_even hn hev
    rw [Nat.odd_iff] at this; omega
  have hoddq : ∀ p, p.Prime → Odd (n.factorization p) → p = q := fun p hp ho => hodd p q hp hq ho hqodd
  have hev : ∀ p, p ≠ q → Even (n.factorization p) := fun p hpq => by
    by_contra h
    have ho := Nat.not_even_iff_odd.mp h
    have hp : p.Prime := by
      by_contra hp; rw [Nat.factorization_eq_zero_of_not_prime n hp] at ho; exact absurd ho (by decide)
    exact hpq (hoddq p hp ho)
  have hqn : q ∣ n := fdvd (by obtain ⟨k, hk⟩ := hqodd; omega)
  have he2 : ∀ p, p.Prime → p ∣ n → p ≠ q → 2 ≤ n.factorization p := fun p hp hpn hpq => by
    obtain ⟨k, hk⟩ := hev p hpq; have := fpos hn hp hpn; omega
  have hqe1 : ∀ p, p.Prime → n.factorization p = 1 → p = q := fun p hp h =>
    hoddq p hp (by rw [h]; exact odd_one)
  -- the largest prime with exponent at least two
  set T := n.primeFactors.filter (fun p => 2 ≤ n.factorization p) with hT
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
      intro p hp
      have hpos := fpos hn (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      by_contra h
      have : p ∈ T := Finset.mem_filter.mpr ⟨hp, by omega⟩
      rw [hemp] at this; simp at this
    have hcard : (n.primeFactors \ ∅).card ≤ 1 := by
      rw [Finset.sdiff_empty]
      apply Finset.card_le_one.mpr
      intro p hp r hr
      rw [hqe1 p (Nat.prime_of_mem_primeFactors hp) (h1 p hp),
        hqe1 r (Nat.prime_of_mem_primeFactors hr) (h1 r hr)]
    have := d_le_of hn ∅ (fun p hp _ => h1 p hp) hcard
    simp at this; omega
  set P := T.max' hTne with hPdef
  have hPT : P ∈ T := Finset.max'_mem _ _
  obtain ⟨hPpf, heP2⟩ := Finset.mem_filter.mp hPT
  have hP := Nat.prime_of_mem_primeFactors hPpf
  have hPn := Nat.dvd_of_mem_primeFactors hPpf
  have hPmax : ∀ s, s.Prime → 2 ≤ n.factorization s → s ≤ P := fun s hs h2 =>
    Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hs, fdvd (by omega), hn⟩, h2⟩)
  clear_value P
  clear hPdef
  by_cases hA : ∃ r p, r.Prime ∧ ¬ r ∣ n ∧ p.Prime ∧ 2 ≤ n.factorization p ∧ r < p
  · obtain ⟨r, p, hr, hrn, hp, hpn, hrp⟩ := hA
    obtain ⟨j, h0, h1, h2⟩ := caseAR hn hp hpn hr hrn hrp hd1
    exact ⟨j, 9, h0, h1, h10, h2⟩
  push Not at hA
  have hbelow : ∀ s, s.Prime → s < P → s ∣ n := fun s hs hsP => by
    by_contra h; have := hA s P hs h hP heP2; omega
  have hexp1 : ∀ s, s.Prime → s ∣ n → P < s → n.factorization s = 1 := by
    intro s hs hsn hPs
    have hpos := fpos hn hs hsn
    by_contra h
    have := hPmax s hs (by omega); omega
  have habove : ∀ s, s.Prime → s ∣ n → P < s → s = q := fun s hs hsn hPs =>
    hqe1 s hs (hexp1 s hs hsn hPs)
  -- primes dividing `n` lie in `[2, P]` or equal `q`
  have hloc : ∀ s, s.Prime → s ∣ n → s ≤ P ∨ s = q := fun s hs hsn => by
    rcases Nat.lt_or_ge P s with h | h
    · exact Or.inr (habove s hs hsn h)
    · exact Or.inl h
  have hP2 := hP.two_le
  rcases Nat.lt_or_ge P 5 with hP5 | hP5
  · rcases p23 hP hP5 with rfl | rfl
    · -- `P = 2`
      have hb : d n ≤ 2 * (n.factorization 2 + 1) := by
        have hout : ∀ p ∈ n.primeFactors, p ∉ ({2} : Finset ℕ) → p = q := fun p hp hp2 => by
          simp only [Finset.mem_singleton] at hp2
          have hpp := Nat.prime_of_mem_primeFactors hp
          exact habove p hpp (Nat.dvd_of_mem_primeFactors hp) (by have := hpp.two_le; omega)
        have := d_le_of hn {2} (fun p hp hp2 => hexp1 p (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp) (by
            simp only [Finset.mem_singleton] at hp2
            have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)) (by
          apply Finset.card_le_one.mpr
          intro p hp r hr
          obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
          obtain ⟨hr1, hr2⟩ := Finset.mem_sdiff.mp hr
          rw [hout p hp1 hp2, hout r hr1 hr2])
        simpa using this
      by_cases h3 : 3 ∣ n
      · have h3q := habove 3 Nat.prime_three h3 (by norm_num)
        have h3e : n.factorization 3 = 1 := by
          have := fpos hn Nat.prime_three h3
          by_contra h
          have := hPmax 3 Nat.prime_three (by omega); omega
        obtain ⟨j, h0, h1, h2⟩ := caseP2R1 hn heP2 h3e hb hd
        exact ⟨j, 9, h0, h1, h10, h2⟩
      · obtain ⟨j, h0, h1, h2⟩ := caseP2R hn heP2 h3 hb (by omega)
        exact ⟨j, 9, h0, h1, h10, h2⟩
    · -- `P = 3`
      have h2n := hbelow 2 Nat.prime_two (by norm_num)
      have hb : d n ≤ 2 * ((n.factorization 2 + 1) * (n.factorization 3 + 1)) := by
        have hout : ∀ p ∈ n.primeFactors, p ∉ ({2, 3} : Finset ℕ) → p = q := fun p hp hp2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp2
          have hpp := Nat.prime_of_mem_primeFactors hp
          exact habove p hpp (Nat.dvd_of_mem_primeFactors hp) (gt3 hpp hp2.1 hp2.2)
        have := d_le_of hn {2, 3} (fun p hp hp2 => by
          have hpp := Nat.prime_of_mem_primeFactors hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp2
          exact hexp1 p hpp (Nat.dvd_of_mem_primeFactors hp) (gt3 hpp hp2.1 hp2.2)) (by
          apply Finset.card_le_one.mpr
          intro p hp r hr
          obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
          obtain ⟨hr1, hr2⟩ := Finset.mem_sdiff.mp hr
          rw [hout p hp1 hp2, hout r hr1 hr2])
        rwa [Finset.prod_pair (by norm_num)] at this
      by_cases h5 : 5 ∣ n
      · have h5q := habove 5 p5 h5 (by norm_num)
        have h3q : 3 ≠ q := by omega
        have h7 : ¬ 7 ∣ n := fun h => by have := habove 7 p7 h (by norm_num); omega
        by_cases h34 : 4 ≤ n.factorization 3
        · obtain ⟨j, h0, h1, h2⟩ := caseSqR hn Nat.prime_three p7 h34 h7 (by norm_num) hd1
          exact ⟨j, 9, h0, h1, h10, h2⟩
        have h3e : n.factorization 3 = 2 := by obtain ⟨k, hk⟩ := hev 3 h3q; omega
        rw [h3e] at hb
        obtain ⟨j, h0, h1, h2⟩ := caseP3bR hn (by omega) h7 hd1
        exact ⟨j, 9, h0, h1, h10, h2⟩
      · by_cases h34 : 4 ≤ n.factorization 3
        · obtain ⟨j, h0, h1, h2⟩ := caseSqR hn Nat.prime_three p5 h34 h5 (by norm_num) hd1
          exact ⟨j, 9, h0, h1, h10, h2⟩
        have h3e : n.factorization 3 = 2 := by have := hno3 3; omega
        rw [h3e] at hb
        obtain ⟨j, h0, h1, h2⟩ := caseP3dR hn (by omega) h3e h5 hd1
        exact ⟨j, 9, h0, h1, h10, h2⟩
  -- `P ≥ 5`
  have h2n := hbelow 2 Nat.prime_two (by omega)
  have h3n := hbelow 3 Nat.prime_three (by omega)
  obtain ⟨r1, hr1, hPr1, hr1le⟩ := Nat.exists_prime_lt_and_le_two_mul P hP.ne_zero
  have hr1lt : r1 < 2 * P := by
    rcases Nat.lt_or_ge r1 (2 * P) with h | h
    · exact h
    · exfalso
      have := hr1.eq_one_or_self_of_dvd 2 ⟨P, by omega⟩
      omega
  have hPP : 5 * P ≤ P * P := Nat.mul_le_mul_right P hP5
  by_cases hr1n : r1 ∣ n
  swap
  · ------------------------------------------------------------------ `r1 ∤ n`
    by_cases h4 : 4 ≤ n.factorization P
    · obtain ⟨j, h0, h1, h2⟩ := caseSqR hn hP hr1 h4 hr1n (by rw [sq]; omega) hd1
      exact ⟨j, 9, h0, h1, h10, h2⟩
    have heP : n.factorization P = 2 := by have := hno3 P; omega
    by_cases hB2a : ∃ t, t.Prime ∧ t ≠ P ∧ 5 ≤ n.factorization t
    · obtain ⟨t, ht, htP, het⟩ := hB2a
      have : P * 2 ≤ P * t := Nat.mul_le_mul_left P ht.two_le
      obtain ⟨j, h0, h1, h2⟩ := caseB2R (m := 10) hn hP ht hr1 (Ne.symm htP) hr1n (by omega) heP
        (by omega) hd1 (by omega)
      exact ⟨j, 10, h0, h1, h11, h2⟩
    push Not at hB2a
    have e2le := hB2a 2 Nat.prime_two (by omega)
    have e2pos := fpos hn Nat.prime_two h2n
    have e2n3 := hno3 2
    by_cases he2le : n.factorization 2 ≤ 2
    · obtain ⟨j, h0, h1, h2⟩ := caseSqUpR hn Nat.prime_two hP (by norm_num; omega) (by omega) heP hd1
      exact ⟨j, 10, h0, h1, h11, h2⟩
    have he24 : n.factorization 2 = 4 := by omega
    have e3le := hB2a 3 Nat.prime_three (by omega)
    have e3pos := fpos hn Nat.prime_three h3n
    have e3n3 := hno3 3
    -- the generic step `j = r1 n / (2 P)` needs `2^17 ≤ n`
    have B2 : 2 ^ (16 + 1) ≤ n → ∃ j m, 0 < j ∧ j < n ∧ 2 ^ (m + 1) ≤ n ∧ (m + 1) * d n < m * d j :=
      fun hsz => by
        obtain ⟨j, h0, h1, h2⟩ := caseB2R (m := 16) hn hP Nat.prime_two hr1 (by omega) hr1n (by omega)
          heP (by omega) hd1 (by omega)
        exact ⟨j, 16, h0, h1, hsz, h2⟩
    rcases Nat.lt_or_ge P 11 with hP11 | hP11
    · rcases p57 hP hP5 hP11 with rfl | rfl
      · -- `P = 5`, `r1 = 7`
        have hr17 : r1 = 7 := r7 hr1 hPr1 (by omega)
        subst hr17
        by_cases h31 : n.factorization 3 = 1
        · exfalso
          have h3q := hqe1 3 Nat.prime_three h31
          have hsub : n.primeFactors ⊆ {2, 3, 5} := fun p hp => by
            have hpp := Nat.prime_of_mem_primeFactors hp
            rcases hloc p hpp (Nat.dvd_of_mem_primeFactors hp) with h | h
            · rcases le5 hpp h with h | h | h <;> simp [h]
            · simp [h, ← h3q]
          have := d_eq_prod_sup hn hsub
          rw [Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num), he24, h31, heP] at this
          omega
        have h3e : n.factorization 3 = 2 ∨ n.factorization 3 = 4 := by
          omega
        have hqe : ∀ p, p = q → Odd (n.factorization p) := fun p h => h ▸ hqodd
        have hq3 : q ≠ 3 := fun h => by
          obtain ⟨k, hk⟩ := hqe 3 h.symm; omega
        have hq5 : q ≠ 5 := fun h => by
          obtain ⟨k, hk⟩ := hqe 5 h.symm; omega
        have hq2' : q ≠ 2 := fun h => by
          obtain ⟨k, hk⟩ := hqe 2 h.symm; omega
        have hq7 : q ≠ 7 := fun h => hr1n (h ▸ hqn)
        have hq11 : 11 ≤ q := by
          by_contra hlt
          rcases le7 hq (lt11 hq (by omega)) with h | h | h | h <;> omega
        have hqe1' : n.factorization q = 1 := hexp1 q hq hqn (by omega)
        rcases h3e with h3e | h3e
        · by_cases hq11' : q = 11
          · exfalso; subst hq11'
            have := pin hn {2, 3, 5, 11} (fun p hp hpn => by
              rcases hloc p hp hpn with h | h
              · rcases le5 hp h with h | h | h <;> simp [h]
              · simp [h])
            rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
              Finset.prod_pair (by norm_num), he24, h3e, heP, hqe1'] at this
            norm_num at this; omega
          obtain ⟨j, h0, h1, h2⟩ := caseB5aR hn hq hq3 hq5 hq7 (by
            have : q ≠ 12 := fun h => by rw [h] at hq; norm_num at hq
            omega) h3e heP hqe1' hr1n hd1
          exact ⟨j, 10, h0, h1, h11, h2⟩
        · apply B2
          have hc := cop4 4 4 2 0 hq hq2' hq3 hq5 hq7
          have := le_of_cop hn hc (dvd4 (by norm_num) (by norm_num) (by norm_num)
            (pdvd hn Nat.prime_two (by omega)) (pdvd hn Nat.prime_three (by omega)) (pdvd hn p5 (by omega))
            (by simp)) hqn
          norm_num at this ⊢; omega
      · -- `P = 7`
        have h5n := hbelow 5 p5 (by norm_num)
        have e5pos := fpos hn p5 h5n
        have e5le := hB2a 5 p5 (by norm_num)
        have e5n3 := hno3 5
        by_cases h31 : n.factorization 3 = 1
        · have h3q := hqe1 3 Nat.prime_three h31
          have h11n : ¬ 11 ∣ n := fun h => by have := habove 11 p11 h (by norm_num); omega
          have h5e : 2 ≤ n.factorization 5 := he2 5 p5 h5n (by omega)
          obtain ⟨j, h0, h1, h2⟩ := caseB7q3 hn h31 h5e heP h11n hd1
          exact ⟨j, 9, h0, h1, h10, h2⟩
        apply B2
        have h3e : n.factorization 3 = 2 ∨ n.factorization 3 = 4 :=
          two_or_four e3pos (by omega) e3n3 h31
        by_cases h51 : n.factorization 5 = 1
        · have h5q := hqe1 5 p5 h51
          rcases h3e with h3e | h3e
          · exfalso
            have := pin hn {2, 3, 5, 7} (fun p hp hpn => by
              rcases hloc p hp hpn with h | h
              · rcases le7 hp h with h | h | h | h <;> simp [h]
              · simp [h, ← h5q])
            rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
              Finset.prod_pair (by norm_num), he24, h3e, heP, h51] at this
            norm_num at this; omega
          · have := Nat.le_of_dvd (by omega) (dvd4 (by norm_num) (by norm_num) (by norm_num)
              (pdvd hn Nat.prime_two (k := 4) (by omega)) (pdvd hn Nat.prime_three (k := 4) (by omega))
              (pdvd hn p5 (k := 1) (by omega)) (pdvd hn p7 (k := 2) (by omega)))
            norm_num at this ⊢; omega
        have h5e : n.factorization 5 = 2 ∨ n.factorization 5 = 4 := by omega
        by_cases h22 : n.factorization 3 = 2 ∧ n.factorization 5 = 2
        · have hqe : ∀ p, p = q → Odd (n.factorization p) := fun p h => h ▸ hqodd
          have hq2 : q ≠ 2 := fun h => by obtain ⟨k, hk⟩ := hqe 2 h.symm; omega
          have hq3 : q ≠ 3 := fun h => by obtain ⟨k, hk⟩ := hqe 3 h.symm; omega
          have hq5 : q ≠ 5 := fun h => by obtain ⟨k, hk⟩ := hqe 5 h.symm; omega
          have hq7 : q ≠ 7 := fun h => by obtain ⟨k, hk⟩ := hqe 7 h.symm; omega
          have hq11 : 11 ≤ q := by
            by_contra hlt
            rcases le7 hq (lt11 hq (by omega)) with h | h | h | h <;> omega
          have hc := cop4 4 2 2 2 hq hq2 hq3 hq5 hq7
          have := le_of_cop hn hc (dvd4 (by norm_num) (by norm_num) (by norm_num)
            (pdvd hn Nat.prime_two (by omega)) (pdvd hn Nat.prime_three (by omega)) (pdvd hn p5 (by omega))
            (pdvd hn p7 (by omega))) hqn
          norm_num at this ⊢; omega
        · have := Nat.le_of_dvd (by omega) (dvd4 (by norm_num) (by norm_num) (by norm_num)
            (pdvd hn Nat.prime_two (k := 4) (by omega)) (pdvd hn Nat.prime_three (k := 2) (by omega))
            (pdvd hn p5 (k := 2) (by omega)) (pdvd hn p7 (k := 2) (by omega)))
          have h9 : 9 * (2 ^ 4 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2) ≤ n := by
            rcases h3e with h3e | h3e
            · have h54 : n.factorization 5 = 4 := by omega
              have := Nat.le_of_dvd (by omega) (dvd4 (by norm_num) (by norm_num) (by norm_num)
                (pdvd hn Nat.prime_two (k := 4) (by omega)) (pdvd hn Nat.prime_three (k := 2) (by omega))
                (pdvd hn p5 (k := 4) (by omega)) (pdvd hn p7 (k := 2) (by omega)))
              norm_num at this ⊢; omega
            · have := Nat.le_of_dvd (by omega) (dvd4 (by norm_num) (by norm_num) (by norm_num)
                (pdvd hn Nat.prime_two (k := 4) (by omega)) (pdvd hn Nat.prime_three (k := 4) (by omega))
                (pdvd hn p5 (k := 2) (by omega)) (pdvd hn p7 (k := 2) (by omega)))
              norm_num at this ⊢; omega
          norm_num at h9 ⊢; omega
    · -- `P ≥ 11`
      by_cases he3 : n.factorization 3 ≤ 2
      · obtain ⟨j, h0, h1, h2⟩ := caseSqUpR hn Nat.prime_three hP (by norm_num; omega) (by omega) heP hd1
        exact ⟨j, 10, h0, h1, h11, h2⟩
      apply B2
      have hc : Nat.Coprime (2 ^ 4 * 3 ^ 4) (P ^ 2) :=
        Nat.Coprime.mul_left (cop_pp 4 2 Nat.prime_two hP (by omega)) (cop_pp 4 2 Nat.prime_three hP (by omega))
      have := le_of_cop hn hc (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
        (pdvd hn Nat.prime_two (k := 4) (by omega)) (pdvd hn Nat.prime_three (k := 4) (by omega)))
        (pdvd hn hP (k := 2) (by omega))
      have h121 : 11 ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hP11 2
      have hB : 2 ^ 4 * 3 ^ 4 * 11 ^ 2 ≤ 2 ^ 4 * 3 ^ 4 * P ^ 2 := Nat.mul_le_mul_left _ h121
      norm_num at this hB ⊢; linarith
  ------------------------------------------------------------------ `r1 ∣ n`: `r1 = q`
  have hr1q := habove r1 hr1 hr1n hPr1
  have hPq : P ≠ r1 := by omega
  obtain ⟨r2, hr2, hr1r2, hr2le⟩ := Nat.exists_prime_lt_and_le_two_mul r1 hr1.ne_zero
  have hr2lt : r2 < 2 * r1 := by
    rcases Nat.lt_or_ge r2 (2 * r1) with h | h
    · exact h
    · exfalso
      have := hr2.eq_one_or_self_of_dvd 2 ⟨r1, by omega⟩
      omega
  have hr2n : ¬ r2 ∣ n := fun h => by have := habove r2 hr2 h (by omega); omega
  by_cases h4 : 4 ≤ n.factorization P
  · obtain ⟨j, h0, h1, h2⟩ := caseSqR hn hP hr2 h4 hr2n (by rw [sq]; omega) hd1
    exact ⟨j, 9, h0, h1, h10, h2⟩
  have heP : n.factorization P = 2 := by obtain ⟨k, hk⟩ := hev P (by omega); omega
  by_cases hI2 : ∃ t, t.Prime ∧ 5 ≤ t ∧ t ≠ P ∧ 4 ≤ n.factorization t
  · obtain ⟨t, ht, ht5, htP, het⟩ := hI2
    have htP' : t < P := lt_of_le_of_ne (hPmax t ht (by omega)) htP
    have : P * 5 ≤ P * t := Nat.mul_le_mul_left P ht5
    obtain ⟨j, h0, h1, h2⟩ := caseB2R (m := 16) hn hP ht hr2 (Ne.symm htP) hr2n (by omega) heP het hd1
      (by omega)
    refine ⟨j, 16, h0, h1, ?_, h2⟩
    have hc : Nat.Coprime (t ^ 4 * P ^ 2) (r1 ^ 1) :=
      Nat.Coprime.mul_left (cop_pp 4 1 ht hr1 (by omega)) (cop_pp 2 1 hP hr1 (by omega))
    have := le_of_cop hn hc (Nat.Coprime.mul_dvd_of_dvd_of_dvd (cop_pp 4 2 ht hP htP)
      (pdvd hn ht het) (pdvd hn hP (by omega))) (by simpa using hr1n)
    have e1 : 5 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht5 4
    have e2 : 6 ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e3 : 5 ^ 4 * 6 ^ 2 * 7 ≤ t ^ 4 * P ^ 2 * r1 ^ 1 :=
      Nat.mul_le_mul (Nat.mul_le_mul e1 e2) (by simp; omega)
    norm_num at e3 ⊢; linarith
  push Not at hI2
  have e2ge := he2 2 Nat.prime_two h2n (by omega)
  have e3ge := he2 3 Nat.prime_three h3n (by omega)
  by_cases he22 : n.factorization 2 = 2
  · obtain ⟨j, h0, h1, h2⟩ := caseSqUpR hn Nat.prime_two hP (by norm_num; omega) (by omega) heP hd1
    exact ⟨j, 10, h0, h1, h11, h2⟩
  have e2e := hev 2 (by omega)
  have e3e := hev 3 (by omega)
  have e24 : 4 ≤ n.factorization 2 := by obtain ⟨k, hk⟩ := e2e; omega
  rcases Nat.lt_or_ge P 11 with hP11 | hP11
  · rcases p57 hP hP5 hP11 with rfl | rfl
    · -- `P = 5`, `q = 7`
      have hr17 : r1 = 7 := r7 hr1 hPr1 (by omega)
      subst hr17
      have h11n : ¬ 11 ∣ n := fun h => by have := habove 11 p11 h (by norm_num); omega
      by_cases he32 : n.factorization 3 = 2
      · by_cases he28 : 8 ≤ n.factorization 2
        · obtain ⟨j, h0, h1, h2⟩ := caseI5aR hn he28 he32 heP h11n hd1
          exact ⟨j, 9, h0, h1, h10, h2⟩
        exfalso
        have h7e : n.factorization 7 = 1 := hexp1 7 hr1 hr1n (by norm_num)
        have hpin := pin hn {2, 3, 5, 7} (fun p hp hpn => by
          rcases hloc p hp hpn with h | h
          · rcases le5 hp h with h | h | h <;> simp [h]
          · simp [h, ← hr1q])
        rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_pair (by norm_num), he32, heP, h7e] at hpin
        have h46 : n.factorization 2 = 4 ∨ n.factorization 2 = 6 := by obtain ⟨k, hk⟩ := e2e; omega
        rcases h46 with h | h <;> rw [h] at hpin <;> norm_num at hpin <;> omega
      · have he34 : 4 ≤ n.factorization 3 := by obtain ⟨k, hk⟩ := e3e; omega
        obtain ⟨j, h0, h1, h2⟩ := caseB2R (m := 16) hn hP Nat.prime_three p11 (by norm_num) h11n
          (by norm_num) heP he34 hd1 (by omega)
        refine ⟨j, 16, h0, h1, ?_, h2⟩
        have := Nat.le_of_dvd (by omega) (dvd4 (by norm_num) (by norm_num) (by norm_num)
          (pdvd hn Nat.prime_two (k := 4) (by omega)) (pdvd hn Nat.prime_three (k := 4) (by omega))
          (pdvd hn p5 (k := 2) (by omega)) (pdvd hn hr1 (k := 1) (fpos hn hr1 hr1n)))
        norm_num at this ⊢; omega
    · -- `P = 7`, `q ∈ {11, 13}`
      have h5n := hbelow 5 p5 (by norm_num)
      have e5 : n.factorization 5 = 2 := by
        have := hI2 5 p5 le_rfl (by norm_num)
        have := he2 5 p5 h5n (by omega)
        obtain ⟨k, hk⟩ := hev 5 (by omega); omega
      have hbig' : 2 ^ (16 + 1) ≤ n := by
        have hc := cop4 4 2 2 2 hr1 (by omega) (by omega) (by omega) (by omega)
        have := le_of_cop hn hc (dvd4 (by norm_num) (by norm_num) (by norm_num)
          (pdvd hn Nat.prime_two (k := 4) (by omega)) (pdvd hn Nat.prime_three (k := 2) (by omega))
          (pdvd hn p5 (k := 2) (by omega)) (pdvd hn p7 (k := 2) (by omega))) hr1n
        norm_num at this ⊢; omega
      rcases r1113 hr1 hPr1 (by omega) with rfl | rfl
      · have h13 : ¬ 13 ∣ n := fun h => by have := habove 13 p13 h (by norm_num); omega
        obtain ⟨j, h0, h1, h2⟩ := caseB2R (m := 16) hn hP Nat.prime_two p13 (by norm_num) h13
          (by norm_num) heP e24 hd1 (by omega)
        exact ⟨j, 16, h0, h1, hbig', h2⟩
      · have h11 : ¬ 11 ∣ n := fun h => by have := habove 11 p11 h (by norm_num); omega
        obtain ⟨j, h0, h1, h2⟩ := caseB2R (m := 16) hn hP Nat.prime_two p11 (by norm_num) h11
          (by norm_num) heP e24 hd1 (by omega)
        exact ⟨j, 16, h0, h1, hbig', h2⟩
  -- `P ≥ 11`
  by_cases he32 : n.factorization 3 = 2
  · obtain ⟨j, h0, h1, h2⟩ := caseSqUpR hn Nat.prime_three hP (by norm_num; omega) (by omega) heP hd1
    exact ⟨j, 10, h0, h1, h11, h2⟩
  have e34 : 4 ≤ n.factorization 3 := by obtain ⟨k, hk⟩ := e3e; omega
  have h5n := hbelow 5 p5 (by omega)
  have h7n := hbelow 7 p7 (by omega)
  have ep : ∀ t, t.Prime → 5 ≤ t → t < P → n.factorization t = 2 := fun t ht ht5 htP => by
    have := hI2 t ht ht5 (by omega)
    have := he2 t ht (hbelow t ht htP) (by omega)
    obtain ⟨k, hk⟩ := hev t (by omega); omega
  by_cases he28 : 8 ≤ n.factorization 2
  · obtain ⟨j, h0, h1, h2⟩ := caseI4R hn hP hr2 (by omega) (by omega) (by omega) he28 heP hr2n
      (by norm_num; omega) hd1
    refine ⟨j, 28, h0, h1, ?_, h2⟩
    have hc : Nat.Coprime (2 ^ 8 * 3 ^ 4 * 5 ^ 2 * 7 ^ 2) (P ^ 2) := by
      have := cop4 8 4 2 2 hP (by omega) (by omega) (by omega) (by omega)
      exact Nat.Coprime.pow_right 2 this
    have := le_of_cop hn hc (dvd4 (by norm_num) (by norm_num) (by norm_num)
      (pdvd hn Nat.prime_two (k := 8) (by omega)) (pdvd hn Nat.prime_three (k := 4) (by omega))
      (pdvd hn p5 (k := 2) (by rw [ep 5 p5 le_rfl (by omega)])) (pdvd hn p7 (k := 2)
        (by rw [ep 7 p7 (by norm_num) (by omega)]))) (pdvd hn hP (k := 2) (by omega))
    have h121 : 11 ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hP11 2
    have hB : 2 ^ 8 * 3 ^ 4 * 5 ^ 2 * 7 ^ 2 * 11 ^ 2 ≤ 2 ^ 8 * 3 ^ 4 * 5 ^ 2 * 7 ^ 2 * P ^ 2 :=
      Nat.mul_le_mul_left _ h121
    norm_num at this hB ⊢; linarith
  have he26 : n.factorization 2 ≤ 6 := by obtain ⟨k, hk⟩ := e2e; omega
  -- `j = 4 r n / (t P)`
  have IT : ∀ t r, t.Prime → r.Prime → 5 ≤ t → t < P → P < r → r ≠ r1 → 4 * r < t * P →
      ∃ j m, 0 < j ∧ j < n ∧ 2 ^ (m + 1) ≤ n ∧ (m + 1) * d n < m * d j := fun t r ht hr ht5 htP hPr hrq hlt => by
    have hrn : ¬ r ∣ n := fun h => hrq (by have := habove r hr h hPr; omega)
    obtain ⟨j, h0, h1, h2⟩ := caseITR hn ht hP hr (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (ep t ht ht5 htP) heP he26 hrn (by norm_num; exact hlt) hd1
    exact ⟨j, 9, h0, h1, h10, h2⟩
  rcases Nat.lt_or_ge P 19 with hP19 | hP19
  · rcases p111317 hP hP11 hP19 with rfl | rfl | rfl
    · by_cases h : r1 = 13
      · exact IT 7 17 p7 p17 (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
      · exact IT 7 13 p7 p13 (by norm_num) (by norm_num) (by norm_num) (Ne.symm h) (by norm_num)
    · by_cases h : r1 = 17
      · exact IT 11 19 p11 p19 (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
      · exact IT 11 17 p11 p17 (by norm_num) (by norm_num) (by norm_num) (Ne.symm h) (by norm_num)
    · by_cases h : r1 = 19
      · exact IT 13 23 p13 q23 (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
      · exact IT 13 19 p13 p19 (by norm_num) (by norm_num) (by norm_num) (Ne.symm h) (by norm_num)
  · exact IT 17 r2 p17 hr2 (by norm_num) (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 0 in
/-- No `n ∈ [1261, 2048)` has `d n ≡ 2 mod 4` and `d n ≥ 38`. -/
theorem T5 : ∀ x ∈ List.range' 1261 787, cnt x % 4 = 2 → cnt x < 38 := by
  decide +kernel

/-! ### `d n ≡ 2 mod 4`: every deficit -/

theorem H1proof : ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 4 ≤ d a → 4 ∣ d a → d n % 4 = 2 →
    n ≠ 25200 → n ≠ 35280 → n ≠ 39600 → n ≠ 100800 → n ^ d n < a ^ d a := by
  intro a n ha han hcount hlast hdef h4 h42 hx1 hx2 hx3 hx4
  by_cases hsmall : n ≤ 1260
  · exact small_case hsmall ha han hcount hlast (by omega)
  push Not at hsmall
  have hn0 : n ≠ 0 := by omega
  by_contra! hge
  -- `n ≤ 2a`, since `d (2a) > d a`
  have hn2a : n ≤ 2 * a := by
    by_contra h
    have := hcount (2 * a) (by omega) (by omega)
    have := d_two_mul ha
    omega
  -- `a ^ k ≤ 2 ^ D` for the deficit `k = M - D`
  have hak : a ^ (d a - d n) ≤ 2 ^ d n := by
    have h1 : a ^ d a = a ^ d n * a ^ (d a - d n) := by rw [← pow_add]; congr 1; omega
    have h2 : n ^ d n ≤ 2 ^ d n * a ^ d n := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hn2a _
    have h3 : a ^ d n * a ^ (d a - d n) ≤ a ^ d n * 2 ^ d n := by
      rw [← h1, mul_comm (a ^ d n)]; exact hge.trans h2
    exact Nat.le_of_mul_le_mul_left h3 (pow_pos ha _)
  have hkey : ∀ m, 2 ^ (m + 1) ≤ n → m * (d a - d n) ≤ d n := by
    intro m hm
    have h2m : 2 ^ m ≤ a := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have : 2 ^ (m * (d a - d n)) ≤ 2 ^ d n := by
      rw [pow_mul]; exact (Nat.pow_le_pow_left h2m _).trans hak
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have h9 := hkey 9 (by norm_num; omega)
  have hD : 38 ≤ d n := by omega
  by_cases hmid : n < 2048
  · have hc := T5 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩) (by rw [← d_cnt (by omega)]; exact h42)
    rw [← d_cnt (by omega)] at hc
    omega
  push Not at hmid
  obtain ⟨j, m, hj0, hjn, hm, hj⟩ := ooTreeR hn0 h42 hD hmid hx1 hx2 hx3 hx4
  have hjc := hcount j hj0 hjn
  have hk := hkey m hm
  have e1 : m * d j ≤ m * d a := Nat.mul_le_mul_left m hjc
  have e2 : m * d a = m * d n + m * (d a - d n) := by rw [← Nat.mul_add]; congr 1; omega
  have e3 : (m + 1) * d n = m * d n + d n := by ring
  omega

end OMA.S_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_proof

theorem OMA.solution : OMA.R_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.S_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_proof.H1proof
