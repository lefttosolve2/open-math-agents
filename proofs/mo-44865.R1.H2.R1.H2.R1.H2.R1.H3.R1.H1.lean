import OMAReductions.R_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# mo-44865.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1: odd `d n`, any deficit `k ≥ 4` with `4 ∣ d a`

`d n` odd ⇒ `n` is a perfect square. Suppose `n ^ D ≥ a ^ M` (with `D = d n`, `M = d a`, `k = M - D`).
Since `d (2a) > d a`, we have `n ≤ 2a`, hence `a ^ k ≤ 2 ^ D`. So `2 ^ (m+1) ≤ n` gives `m k ≤ D`.
`sqTreeR` provides, for a square `n ≥ 1261` with `d n ≥ 33` and `n ≠ 3600`, some `j < n` and `m` with
`2 ^ (m+1) ≤ n` and `(m+1) D < m d j`. The cases are as in `sqTree`, with `m = 9`, `10` (all exponents
two, `n ≥ 44100`) or `16` (an exponent four next to a squared largest prime, `n ≥ 176400`). Then
`d j > D + D/m ≥ D + k = M`, contradicting the maximality of `M`. `d n ≥ 33` follows from `9 k ≤ D`
and `M ≥ d 1260 = 36`. For `n = 3600` we get `10 k ≤ 45`, which is impossible since `k ≥ 4` and
`4 ∣ 45 + k`. `n ≤ 1260` is the kernel table.
-/

namespace OMA.S_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_proof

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

theorem treeBig {n P : ℕ} (hn : n ≠ 0)
    (hodd : ∀ p r, p.Prime → r.Prime → Odd (n.factorization p) → Odd (n.factorization r) → p = r)
    (hd : 34 ≤ d n) (hx1 : n ≠ 25200) (hx2 : n ≠ 100800) (hP : P.Prime) (hP5 : 5 ≤ P)
    (heP2 : 2 ≤ n.factorization P) (hbelow : ∀ s, s.Prime → s < P → s ∣ n)
    (habove : ∀ s, s.Prime → s ∣ n → P < s → n.factorization s = 1) :
    ∃ j, 0 < j ∧ j < n ∧ d n + 3 ≤ d j := by
  classical
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have h2n := hbelow 2 Nat.prime_two (by omega)
  have h3n := hbelow 3 Nat.prime_three (by omega)
  have h21 := fpos hn Nat.prime_two h2n
  have h31 := fpos hn Nat.prime_three h3n
  have hPn : P ∣ n := fdvd (by omega)
  have oddA : ∀ s, s.Prime → s ∣ n → P < s → Odd (n.factorization s) := fun s hs hsn hPs => by
    rw [habove s hs hsn hPs]; exact odd_one
  obtain ⟨r1, hr1, hPr1, hr1le⟩ := Nat.exists_prime_lt_and_le_two_mul P hP.ne_zero
  have hr1lt : r1 < 2 * P := by
    rcases Nat.lt_or_ge r1 (2 * P) with h | h
    · exact h
    · exfalso
      have := hr1.eq_one_or_self_of_dvd 2 ⟨P, by omega⟩
      omega
  by_cases hr1n : r1 ∣ n
  · -- `r1` is the unique prime with an odd exponent
    have hev : ∀ s, s.Prime → s ≠ r1 → Even (n.factorization s) := fun s hs hsr => by
      by_contra h
      rw [Nat.not_even_iff_odd] at h
      exact hsr (hodd s r1 hs hr1 h (oddA r1 hr1 hr1n hPr1))
    obtain ⟨r2, hr2, hr1r2, hr2le⟩ := Nat.exists_prime_lt_and_le_two_mul r1 hr1.ne_zero
    have hr2n : ¬ r2 ∣ n := fun h =>
      absurd (hodd r2 r1 hr2 hr1 (oddA r2 hr2 h (by omega)) (oddA r1 hr1 hr1n hPr1)) (by omega)
    have heP : n.factorization P = 2 ∨ 4 ≤ n.factorization P := by
      obtain ⟨k, hk⟩ := hev P hP (by omega); omega
    rcases heP with heP | heP
    swap
    · have : 4 * P ≤ P * P := Nat.mul_le_mul_right P (by omega)
      exact caseSq hn hP hr2 heP hr2n (by rw [sq]; omega) hd
    by_cases hI2 : ∃ t, t.Prime ∧ t ∣ n ∧ 5 ≤ t ∧ t ≠ P ∧ 4 ≤ n.factorization t
    · obtain ⟨t, ht, htn, ht5, htP, hft⟩ := hI2
      have : P * 5 ≤ P * t := Nat.mul_le_mul_left P ht5
      exact caseB2 hn hP ht hr2 (Ne.symm htP) hr2n (by omega) (by omega) (by omega) hft hd
    push Not at hI2
    have he2 := hev 2 Nat.prime_two (by omega)
    have he3 := hev 3 Nat.prime_three (by omega)
    by_cases h22 : n.factorization 2 ≤ 2
    · exact caseFourP hn hP hP5 h21 h22 (by omega) (by omega) (by omega) hd
    have hfr1 := habove r1 hr1 hr1n hPr1
    -- lower bound on `d n` from the primes 2, 3, P, r1
    have hd4 : (n.factorization 2 + 1) * ((n.factorization 3 + 1) * ((n.factorization P + 1) *
        (n.factorization r1 + 1))) ≤ d n := by
      have := prod_le_d hn {2, 3, P, r1}
      rwa [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
        Finset.prod_pair (by omega)] at this
    rw [heP, hfr1] at hd4
    have he3' : 2 ≤ n.factorization 3 := by obtain ⟨k, hk⟩ := he3; omega
    have he2' : 4 ≤ n.factorization 2 := by obtain ⟨k, hk⟩ := he2; omega
    by_cases h28 : 8 ≤ n.factorization 2
    · have := mul_le4 (A := 9) (B := 3) (C := 3) (E := 2) (by omega : 9 ≤ n.factorization 2 + 1)
        (by omega : 3 ≤ n.factorization 3 + 1) (le_refl (2 + 1)) (le_refl (1 + 1))
      exact caseI45 hn Nat.prime_two hP hr2 (by omega) h28 heP hr2n (by omega) (by omega)
    by_cases h38 : 8 ≤ n.factorization 3
    · have := mul_le4 (A := 5) (B := 9) (C := 3) (E := 2) (by omega : 5 ≤ n.factorization 2 + 1)
        (by omega : 9 ≤ n.factorization 3 + 1) (le_refl (2 + 1)) (le_refl (1 + 1))
      exact caseI45 hn Nat.prime_three hP hr2 (by omega) h38 heP hr2n (by omega) (by omega)
    have h2c : n.factorization 2 = 4 ∨ n.factorization 2 = 6 := by
      obtain ⟨k, hk⟩ := he2; omega
    rcases Nat.lt_or_ge P 11 with hP11 | hP11
    · -- P = 5 or P = 7
      rcases p57 hP hP5 hP11 with rfl | rfl
      · -- P = 5, r1 = 7
        obtain rfl := r7 hr1 hPr1 hr1lt
        have h11 : ¬ 11 ∣ n := fun h =>
          absurd (hodd 11 7 p11 p7 (oddA 11 p11 h (by norm_num)) (oddA 7 p7 hr1n hPr1)) (by norm_num)
        by_cases h34 : 4 ≤ n.factorization 3
        · exact caseB2 hn hP Nat.prime_three p11 (by norm_num) h11 (by norm_num) (by omega) (by omega)
            h34 hd
        exfalso
        have h3e : n.factorization 3 = 2 := by obtain ⟨k, hk⟩ := he3; omega
        -- n = 2 ^ e * 3 ^ 2 * 5 ^ 2 * 7
        have hpf : n.primeFactors = {2, 3, 5, 7} := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            have hxp := Nat.prime_of_mem_primeFactors hx
            have hxn := Nat.dvd_of_mem_primeFactors hx
            rcases Nat.lt_or_ge 5 x with h5x | h5x
            · right; right; right
              exact hodd x 7 hxp p7 (oddA x hxp hxn h5x) (oddA 7 p7 hr1n hPr1)
            · interval_cases x <;> simp_all <;> norm_num at hxp
          · rintro (rfl | rfl | rfl | rfl)
            · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn⟩
            · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn⟩
            · exact Nat.mem_primeFactors.mpr ⟨p5, hPn, hn⟩
            · exact Nat.mem_primeFactors.mpr ⟨p7, hr1n, hn⟩
        have hprod := Nat.prod_factorization_pow_eq_self hn
        rw [Finsupp.prod, Nat.support_factorization, hpf] at hprod
        rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_pair (by norm_num), h3e, heP, hfr1] at hprod
        rcases h2c with h | h <;> rw [h] at hprod <;> norm_num at hprod <;> omega
      · -- P = 7, r1 ∈ {11, 13}
        have hr1c : r1 = 11 ∨ r1 = 13 := r1113 hr1 hPr1 hr1lt
        have hother : ¬ (24 - r1) ∣ n := by
          intro h
          have hp' : (24 - r1).Prime := by rcases hr1c with rfl | rfl <;> norm_num
          have := hodd (24 - r1) r1 hp' hr1 (oddA _ hp' h (by omega)) (oddA r1 hr1 hr1n hPr1)
          omega
        have hp' : (24 - r1).Prime := by rcases hr1c with rfl | rfl <;> norm_num
        exact caseB2 hn hP Nat.prime_two hp' (by norm_num) hother (by omega) (by omega) (by omega)
          (by omega) hd
    · -- P ≥ 11
      have h5n := hbelow 5 p5 (by omega)
      have he5 := hev 5 p5 (by omega)
      have h5e : n.factorization 5 = 2 :=
        even_cases he5 (fpos hn p5 h5n) (by have := hI2 5 p5 h5n le_rfl (by omega); omega)
      have hd5 : (n.factorization 2 + 1) * ((n.factorization 3 + 1) * ((n.factorization 5 + 1) *
          ((n.factorization P + 1) * (n.factorization r1 + 1)))) ≤ d n := by
        have := prod_le_d hn {2, 3, 5, P, r1}
        rwa [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega)] at this
      rw [heP, hfr1, h5e] at hd5
      have := Nat.mul_le_mul (by omega : 5 ≤ n.factorization 2 + 1)
        (mul_le4 (A := 3) (B := 3) (C := 3) (E := 2) (by omega : 3 ≤ n.factorization 3 + 1)
          (le_refl (2 + 1)) (le_refl (2 + 1)) (le_refl (1 + 1)))
      exact caseI6 hn hP hP11 h2c h5e heP (by omega)
  · -- `r1` does not divide `n`
    by_cases h4 : 4 ≤ n.factorization P
    · have : 2 * P ≤ P * P := Nat.mul_le_mul_right P (by omega)
      exact caseSq hn hP hr1 h4 hr1n (by rw [sq]; omega) hd
    by_cases hB2 : ∃ t, t.Prime ∧ t ∣ n ∧ t ≠ P ∧ 4 ≤ n.factorization t
    · obtain ⟨t, ht, htn, htP, hft⟩ := hB2
      have : P * 2 ≤ P * t := Nat.mul_le_mul_left P ht.two_le
      exact caseB2 hn hP ht hr1 (Ne.symm htP) hr1n (by omega) heP2 (by omega) hft hd
    push Not at hB2
    have h2le : n.factorization 2 < 4 := hB2 2 Nat.prime_two h2n (by omega)
    have hoddP : ∀ s, s.Prime → s ≠ P → s ≠ 2 → Odd (n.factorization 2) → Odd (n.factorization s) → False :=
      fun s hs hsP hs2 h2 h => hs2 (hodd s 2 hs Nat.prime_two h h2)
    by_cases hex : n.factorization 2 = 3 ∧ n.factorization P = 2
    · obtain ⟨h2e, hPe⟩ := hex
      have h2o : Odd (n.factorization 2) := by rw [h2e]; exact ⟨1, rfl⟩
      have fix : ∀ s, s.Prime → s ∣ n → s ≠ P → s ≠ 2 → s < P → n.factorization s = 2 := by
        intro s hs hsn hsP hs2 hsP'
        have hlt := hB2 s hs hsn hsP
        have hev : Even (n.factorization s) := by
          by_contra h; rw [Nat.not_even_iff_odd] at h; exact hoddP s hs hsP hs2 h2o h
        exact even_cases hev (fpos hn hs hsn) hlt
      have h3e := fix 3 Nat.prime_three h3n (by omega) (by omega) (by omega)
      rcases Nat.lt_or_ge P 11 with hP11 | hP11
      · rcases p57 hP hP5 hP11 with rfl | rfl
        · have h7 : ¬ 7 ∣ n := fun h =>
            absurd (hodd 7 2 p7 Nat.prime_two (oddA 7 p7 h (by norm_num)) h2o) (by norm_num)
          exact caseB3x hn h2e h3e hPe h7 hd
        · have h11 : ¬ 11 ∣ n := fun h =>
            absurd (hodd 11 2 p11 Nat.prime_two (oddA 11 p11 h (by norm_num)) h2o) (by norm_num)
          have h5e := fix 5 p5 (hbelow 5 p5 (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
          exact caseB3y hn h3e h5e hPe h11 hd
      · have h7e := fix 7 p7 (hbelow 7 p7 (by omega)) (by omega) (by omega) (by omega)
        exact caseB3z hn hP hr1 hP11 hPr1 hr1lt hr1n h3e h7e hPe hd
    · have hPle : n.factorization P ≤ 3 := by omega
      have h2ne3 : n.factorization 2 ≤ 2 := by
        by_contra h
        have h2e : n.factorization 2 = 3 := by omega
        have hPe : n.factorization P = 3 := by omega
        exact absurd (hodd 2 P Nat.prime_two hP (by rw [h2e]; exact ⟨1, rfl⟩)
          (by rw [hPe]; exact ⟨1, rfl⟩)) (by omega)
      refine caseFourP hn hP hP5 h21 h2ne3 heP2 hPle ?_ hd
      rintro ⟨h2e, hPe⟩
      exact absurd (hodd 2 P Nat.prime_two hP (by rw [h2e]; exact odd_one)
          (by rw [hPe]; exact ⟨1, rfl⟩)) (by omega)

theorem p23 {P : ℕ} (hP : P.Prime) (h5 : P < 5) : P = 2 ∨ P = 3 := by
  have := hP.two_le
  interval_cases P <;> simp_all <;> norm_num at hP

theorem gt3 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : 3 < p := by
  have := hp.two_le
  rcases Nat.lt_or_ge 3 p with h | h
  · exact h
  · interval_cases p <;> simp_all

theorem treeW {n : ℕ} (hn : n ≠ 0)
    (hodd : ∀ p r, p.Prime → r.Prime → Odd (n.factorization p) → Odd (n.factorization r) → p = r)
    (hd : 34 ≤ d n) (hx1 : n ≠ 25200) (hx2 : n ≠ 100800) : ∃ j, 0 < j ∧ j < n ∧ d n + 3 ≤ d j := by
  classical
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
      exact hodd p r (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hr)
        (by rw [h1 p hp]; exact odd_one) (by rw [h1 r hr]; exact odd_one)
    have := d_le_of hn ∅ (fun p hp _ => h1 p hp) hcard
    simp at this; omega
  set P := T.max' hTne with hPdef
  have hPT : P ∈ T := Finset.max'_mem _ _
  obtain ⟨hPpf, heP2⟩ := Finset.mem_filter.mp hPT
  have hP := Nat.prime_of_mem_primeFactors hPpf
  have hPmax : ∀ s, s.Prime → 2 ≤ n.factorization s → s ≤ P := fun s hs h2 =>
    Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hs, fdvd (by omega), hn⟩, h2⟩)
  clear_value P
  by_cases hA : ∃ r p, r.Prime ∧ ¬ r ∣ n ∧ p.Prime ∧ 2 ≤ n.factorization p ∧ r < p
  · obtain ⟨r, p, hr, hrn, hp, hpn, hrp⟩ := hA
    exact caseA hn hp hpn hr hrn hrp hd
  push Not at hA
  have hbelow : ∀ s, s.Prime → s < P → s ∣ n := fun s hs hsP => by
    by_contra h; have := hA s P hs h hP heP2; omega
  have habove : ∀ s, s.Prime → s ∣ n → P < s → n.factorization s = 1 := by
    intro s hs hsn hPs
    have hpos := fpos hn hs hsn
    by_contra h
    have := hPmax s hs (by omega); omega
  -- shape bound: primes outside `S` lie above `P`, so each has exponent one and there is at most one
  have hshape : ∀ S : Finset ℕ, (∀ p, p.Prime → p ∣ n → p ∉ S → P < p) →
      d n ≤ 2 * ∏ p ∈ S, (n.factorization p + 1) := by
    intro S hS
    apply d_le_of hn S
    · intro p hp hpS
      exact habove p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
        (hS p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) hpS)
    · apply Finset.card_le_one.mpr
      intro p hp r hr
      obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hr1, hr2⟩ := Finset.mem_sdiff.mp hr
      have pp := Nat.prime_of_mem_primeFactors hp1
      have rp := Nat.prime_of_mem_primeFactors hr1
      have pn := Nat.dvd_of_mem_primeFactors hp1
      have rn := Nat.dvd_of_mem_primeFactors hr1
      exact hodd p r pp rp (by rw [habove p pp pn (hS p pp pn hp2)]; exact odd_one)
        (by rw [habove r rp rn (hS r rp rn hr2)]; exact odd_one)
  have hP2 := hP.two_le
  rcases Nat.lt_or_ge P 5 with hP5 | hP5
  · rcases p23 hP hP5 with hP2' | hP3'
    · -- P = 2
      subst hP2'
      have h3 : n.factorization 3 ≤ 1 := by
        by_cases h3n : 3 ∣ n
        · rw [habove 3 Nat.prime_three h3n (by norm_num)]
        · rw [fz h3n]; omega
      have hb := hshape {2} (fun p pp _ hp2 => by
        have := pp.two_le; simp only [Finset.mem_singleton] at hp2; omega)
      simp at hb
      exact caseP2 hn heP2 h3 hb hd
    · -- P = 3
      subst hP3'
      have p5 : Nat.Prime 5 := by norm_num
      have p7 : Nat.Prime 7 := by norm_num
      have h2n := hbelow 2 Nat.prime_two (by norm_num)
      have h21 := fpos hn Nat.prime_two h2n
      have hb := hshape {2, 3} (fun p pp _ hp2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp2
        exact gt3 pp hp2.1 hp2.2)
      rw [Finset.prod_pair (by norm_num)] at hb
      by_cases h5 : 5 ∣ n
      · have h5e := habove 5 p5 h5 (by norm_num)
        have h7 : ¬ 7 ∣ n := fun h =>
          absurd (hodd 7 5 p7 p5 (by rw [habove 7 p7 h (by norm_num)]; exact odd_one)
            (by rw [h5e]; exact odd_one)) (by norm_num)
        by_cases h34 : 4 ≤ n.factorization 3
        · exact caseSq hn Nat.prime_three p7 h34 h7 (by norm_num) hd
        have h3e : n.factorization 3 = 2 := by
          by_contra h
          have h3e : n.factorization 3 = 3 := by omega
          exact absurd (hodd 3 5 Nat.prime_three p5 (by rw [h3e]; exact ⟨1, rfl⟩)
            (by rw [h5e]; exact odd_one)) (by norm_num)
        have h2ev : Even (n.factorization 2) := by
          by_contra h; rw [Nat.not_even_iff_odd] at h
          exact absurd (hodd 2 5 Nat.prime_two p5 h (by rw [h5e]; exact odd_one)) (by norm_num)
        rw [h3e] at hb
        have h26 : 6 ≤ n.factorization 2 := by obtain ⟨k, hk⟩ := h2ev; omega
        exact caseP3b hn h26 h7 hd
      · by_cases h34 : 4 ≤ n.factorization 3
        · exact caseSq hn Nat.prime_three p5 h34 h5 (by norm_num) hd
        by_cases h24 : 4 ≤ n.factorization 2
        · exact caseP3d hn h24 heP2 (by omega) h5 hb hd
        exfalso
        have := Nat.mul_le_mul (by omega : n.factorization 2 + 1 ≤ 4) (by omega : n.factorization 3 + 1 ≤ 4)
        omega
  · exact treeBig hn hodd hd hx1 hx2 hP hP5 heP2 hbelow habove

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

set_option maxHeartbeats 1000000 in
/-- Ratio version of `sqTree`: a perfect square `n ≥ 1261` with `d n ≥ 33`, `n ≠ 3600`, has `j < n`
and `m` with `2 ^ (m + 1) ≤ n` and `(m + 1) d n < m d j`. -/
theorem sqTreeR {n : ℕ} (hn : n ≠ 0) (hev : ∀ p, Even (n.factorization p)) (hd : 33 ≤ d n)
    (hx : n ≠ 3600) (hbig : 1261 ≤ n) :
    ∃ j m, 0 < j ∧ j < n ∧ 2 ^ (m + 1) ≤ n ∧ (m + 1) * d n < m * d j := by
  classical
  have h10 : 2 ^ (9 + 1) ≤ n := by norm_num; omega
  have hd1 : 1 ≤ d n := by omega
  have he2 : ∀ p, p.Prime → p ∣ n → 2 ≤ n.factorization p := fun p hp hpn => by
    obtain ⟨k, hk⟩ := hev p; have := fpos hn hp hpn; omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  set P := n.primeFactors.max' hne with hPdef
  have hPmem : P ∈ n.primeFactors := Finset.max'_mem _ _
  have hP := Nat.prime_of_mem_primeFactors hPmem
  have hPn := Nat.dvd_of_mem_primeFactors hPmem
  have hmax : ∀ s, s.Prime → s ∣ n → s ≤ P := fun s hs hsn =>
    Finset.le_max' _ s (Nat.mem_primeFactors.mpr ⟨hs, hsn, hn⟩)
  clear_value P
  by_cases hA : ∃ r p, r.Prime ∧ ¬ r ∣ n ∧ p.Prime ∧ p ∣ n ∧ r < p
  · obtain ⟨r, p, hr, hrn, hp, hpn, hrp⟩ := hA
    obtain ⟨j, h0, h1, h2⟩ := caseAR hn hp (he2 p hp hpn) hr hrn hrp hd1
    exact ⟨j, 9, h0, h1, h10, h2⟩
  push Not at hA
  have hbelow : ∀ s, s.Prime → s < P → s ∣ n := fun s hs hsP => by
    by_contra h; have := hA s P hs h hP hPn; omega
  have hP2 := hP.two_le
  have heP := he2 P hP hPn
  rcases Nat.lt_or_ge P 5 with hP5 | hP5
  · rcases p23 hP hP5 with rfl | rfl
    · have h3 : ¬ 3 ∣ n := fun h => by have := hmax 3 Nat.prime_three h; omega
      have hb : d n ≤ 2 * (n.factorization 2 + 1) := by
        have := d_le_of hn {2} (fun p hp hp2 => by
          exfalso; simp only [Finset.mem_singleton] at hp2
          have := hmax p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
          have := (Nat.prime_of_mem_primeFactors hp).two_le; omega) (by
          rw [Finset.eq_empty_of_forall_notMem (s := n.primeFactors \ {2}) (fun p hp => by
            obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
            simp only [Finset.mem_singleton] at hp2
            have := hmax p (Nat.prime_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp1)
            have := (Nat.prime_of_mem_primeFactors hp1).two_le; omega)]
          simp)
        simpa using this
      obtain ⟨j, h0, h1, h2⟩ := caseP2R hn heP h3 hb hd
      exact ⟨j, 9, h0, h1, h10, h2⟩
    · have p5 : Nat.Prime 5 := by norm_num
      have h5 : ¬ 5 ∣ n := fun h => by have := hmax 5 p5 h; omega
      by_cases h34 : 4 ≤ n.factorization 3
      · obtain ⟨j, h0, h1, h2⟩ := caseSqR hn Nat.prime_three p5 h34 h5 (by norm_num) hd1
        exact ⟨j, 9, h0, h1, h10, h2⟩
      have h3e : n.factorization 3 = 2 := by obtain ⟨k, hk⟩ := hev 3; omega
      have hb : d n ≤ 2 * ((n.factorization 2 + 1) * (n.factorization 3 + 1)) := by
        have := d_le_of hn {2, 3} (fun p hp hp2 => by
          exfalso; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp2
          have := hmax p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
          have := gt3 (Nat.prime_of_mem_primeFactors hp) hp2.1 hp2.2; omega) (by
          rw [Finset.eq_empty_of_forall_notMem (s := n.primeFactors \ {2, 3}) (fun p hp => by
            obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp2
            have := hmax p (Nat.prime_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp1)
            have := gt3 (Nat.prime_of_mem_primeFactors hp1) hp2.1 hp2.2; omega)]
          simp)
        rwa [Finset.prod_pair (by norm_num)] at this
      rw [h3e] at hb
      have h26 : 6 ≤ n.factorization 2 := by obtain ⟨k, hk⟩ := hev 2; omega
      obtain ⟨j, h0, h1, h2⟩ := caseP3dR hn h26 h3e h5 hd1
      exact ⟨j, 9, h0, h1, h10, h2⟩
  obtain ⟨r1, hr1, hPr1, hr1le⟩ := Nat.exists_prime_lt_and_le_two_mul P hP.ne_zero
  have hr1lt : r1 < 2 * P := by
    rcases Nat.lt_or_ge r1 (2 * P) with h | h
    · exact h
    · exfalso
      have := hr1.eq_one_or_self_of_dvd 2 ⟨P, by omega⟩
      omega
  have hr1n : ¬ r1 ∣ n := fun h => by have := hmax r1 hr1 h; omega
  by_cases h4 : 4 ≤ n.factorization P
  · have : 2 * P ≤ P * P := Nat.mul_le_mul_right P (by omega)
    obtain ⟨j, h0, h1, h2⟩ := caseSqR hn hP hr1 h4 hr1n (by rw [sq]; omega) hd1
    exact ⟨j, 9, h0, h1, h10, h2⟩
  have hPe : n.factorization P = 2 := by obtain ⟨k, hk⟩ := hev P; omega
  have h2n := hbelow 2 Nat.prime_two (by omega)
  have h3n := hbelow 3 Nat.prime_three (by omega)
  rcases Nat.lt_or_ge P 7 with hP7 | hP7
  · -- P = 5
    have hP5' : P = 5 := by
      rcases p57 hP hP5 (by omega) with h | h <;> omega
    subst hP5'
    have p7 : Nat.Prime 7 := by norm_num
    have h7 : ¬ 7 ∣ n := fun h => by have := hmax 7 p7 h; omega
    by_cases h34 : 4 ≤ n.factorization 3
    · obtain ⟨j, h0, h1, h2⟩ := caseSqR hn Nat.prime_three p7 h34 h7 (by norm_num) hd1
      exact ⟨j, 9, h0, h1, h10, h2⟩
    have h3e : n.factorization 3 = 2 := by
      obtain ⟨k, hk⟩ := hev 3; have := he2 3 Nat.prime_three h3n; omega
    have h22 := he2 2 Nat.prime_two h2n
    by_cases h26 : 6 ≤ n.factorization 2
    · obtain ⟨j, h0, h1, h2⟩ := caseB2R (m := 9) hn hP Nat.prime_two p7 (by norm_num) h7 (by norm_num)
        hPe (by omega) hd1 (by omega)
      exact ⟨j, 9, h0, h1, h10, h2⟩
    exfalso
    have hpf : n.primeFactors = {2, 3, 5} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hxm
        have hxp := Nat.prime_of_mem_primeFactors hxm
        exact le5 hxp (hmax x hxp (Nat.dvd_of_mem_primeFactors hxm))
      · rintro (rfl | rfl | rfl)
        · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn⟩
        · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn⟩
        · exact hPmem
    have h2c : n.factorization 2 = 2 ∨ n.factorization 2 = 4 := by obtain ⟨k, hk⟩ := hev 2; omega
    have hprod := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization, hpf] at hprod
    rw [Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num), h3e, hPe] at hprod
    rcases h2c with h | h <;> rw [h] at hprod <;> norm_num at hprod <;> omega
  · -- P ≥ 7: 2² 3² 5² 7² ∣ n
    have p5 : Nat.Prime 5 := by norm_num
    have p7 : Nat.Prime 7 := by norm_num
    have h5n := hbelow 5 p5 (by omega)
    have h7n : 7 ∣ n := by
      rcases Nat.lt_or_ge 7 P with h | h
      · exact hbelow 7 p7 h
      · have : P = 7 := by omega
        rw [← this]; exact hPn
    have hd44 : 2 ^ 2 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2 ∣ n := dvd4 (by norm_num) (by norm_num) (by norm_num)
      (pdvd hn Nat.prime_two (he2 2 Nat.prime_two h2n)) (pdvd hn Nat.prime_three (he2 3 Nat.prime_three h3n))
      (pdvd hn p5 (he2 5 p5 h5n)) (pdvd hn p7 (he2 7 p7 h7n))
    have hn44 : 44100 ≤ n := by have := Nat.le_of_dvd (by omega) hd44; norm_num at this; omega
    by_cases hB2 : ∃ t, t.Prime ∧ t ∣ n ∧ t ≠ P ∧ 4 ≤ n.factorization t
    · obtain ⟨t, ht, htn, htP, hft⟩ := hB2
      have : P * 2 ≤ P * t := Nat.mul_le_mul_left P ht.two_le
      -- n ≥ 2 ^ 17: the extra factor t² (t ≤ 7) or P² (P ≥ 11)
      have hn17 : 2 ^ (16 + 1) ≤ n := by
        have htP' : t < P := lt_of_le_of_ne (hmax t ht htn) htP
        rcases Nat.lt_or_ge P 11 with hP11 | hP11
        · have hP7' : P = 7 := by rcases p57 hP hP5 hP11 with h | h <;> omega
          have ht235 : t = 2 ∨ t = 3 ∨ t = 5 := le5 ht (lt7 ht (by omega))
          rcases ht235 with rfl | rfl | rfl
          · have := Nat.le_of_dvd (by omega) (dvd4 (by norm_num) (by norm_num) (by norm_num)
              (pdvd hn Nat.prime_two hft) (pdvd hn Nat.prime_three (he2 3 Nat.prime_three h3n))
              (pdvd hn p5 (he2 5 p5 h5n)) (pdvd hn p7 (he2 7 p7 h7n)))
            norm_num at this ⊢; omega
          · have := Nat.le_of_dvd (by omega) (dvd4 (by norm_num) (by norm_num) (by norm_num)
              (pdvd hn Nat.prime_two (he2 2 Nat.prime_two h2n)) (pdvd hn Nat.prime_three hft)
              (pdvd hn p5 (he2 5 p5 h5n)) (pdvd hn p7 (he2 7 p7 h7n)))
            norm_num at this ⊢; omega
          · have := Nat.le_of_dvd (by omega) (dvd4 (by norm_num) (by norm_num) (by norm_num)
              (pdvd hn Nat.prime_two (he2 2 Nat.prime_two h2n)) (pdvd hn Nat.prime_three (he2 3 Nat.prime_three h3n))
              (pdvd hn p5 hft) (pdvd hn p7 (he2 7 p7 h7n)))
            norm_num at this ⊢; omega
        · have p11 : Nat.Prime 11 := by norm_num
          have h11n : 11 ∣ n := by
            rcases Nat.lt_or_ge 11 P with h | h
            · exact hbelow 11 p11 h
            · have : P = 11 := by omega
              rw [← this]; exact hPn
          have hcop : Nat.Coprime (2 ^ 2 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2) (11 ^ 2) := by norm_num
          have := Nat.le_of_dvd (by omega)
            (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd44 (pdvd hn p11 (he2 11 p11 h11n)))
          norm_num at this ⊢; omega
      obtain ⟨j, h0, h1, h2⟩ := caseB2R (m := 16) hn hP ht hr1 (Ne.symm htP) hr1n (by omega) hPe hft
        hd1 (by omega)
      exact ⟨j, 16, h0, h1, hn17, h2⟩
    push Not at hB2
    have h2e : n.factorization 2 = 2 := by
      obtain ⟨k, hk⟩ := hev 2; have := he2 2 Nat.prime_two h2n
      have := hB2 2 Nat.prime_two h2n (by omega); omega
    obtain ⟨j, h0, h1, h2⟩ := caseFourPR hn hP (by omega) h2e hPe hd1
    exact ⟨j, 10, h0, h1, by norm_num; omega, h2⟩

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

/-! ### Odd `d n`: every deficit -/

theorem H1proof : ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 4 ≤ d a → 4 ∣ d a → Odd (d n) → n ^ d n < a ^ d a := by
  intro a n ha han hcount hlast hdef h4 hodd
  by_cases hsmall : n ≤ 1260
  · exact small_case hsmall ha han hcount hlast (by omega)
  push Not at hsmall
  have hM : 36 ≤ d a := d1260 ▸ hcount 1260 (by norm_num) hsmall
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
  have hD : 33 ≤ d n := by omega
  by_cases hx : n = 3600
  · subst hx
    have h10 := hkey 10 (by norm_num)
    rw [d3600] at h10 hD hdef
    omega
  obtain ⟨j, m, hj0, hjn, hm, hj⟩ := sqTreeR hn0 (odd_d_even_exp hn0 hodd) hD hx (by omega)
  have hjc := hcount j hj0 hjn
  have hk := hkey m hm
  have e1 : m * d j ≤ m * d a := Nat.mul_le_mul_left m hjc
  have e2 : m * d a = m * d n + m * (d a - d n) := by rw [← Nat.mul_add]; congr 1; omega
  have e3 : (m + 1) * d n = m * d n + d n := by ring
  omega

end OMA.S_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_proof

theorem OMA.solution : OMA.R_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.S_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_proof.H1proof
