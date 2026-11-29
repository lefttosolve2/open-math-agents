import OMAReductions.R_mo_487119_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction of step mo-487119.R1.H2.R1.H2.R1.H2.R1.H1: n = pq, p < q primes, both 1 (mod 3), none of
the five parent patterns applies ⟹ finalB n ≠ n. The walk is d_0 = 1, d_(i+1) = d_i + 1 + gcd(d_i, n).

Engine (proved here, def-free, on the parent module's orbit):
* the hit rules (q_hit_rule, p_hit_rule): an odd q-multiple bq (b < p) is visited iff
  bq mod 2p < p; an odd p-multiple ap (a < q) is visited iff no visited bq has bq < ap < bq + q;
* the offset decomposition (e_decomp): d_j = 2j + 1 + (p - 1)·#visited p-multiples below d_j
  + (q - 1)·#visited q-multiples below d_j;
* stretch: at any visited hit v (gcd g), if the next r values are coprime to n and the odd prime r
  divides 2n - 1 + (offset at v) + (g - 1), then r consecutive tests include one divisible by r
  and the walk fails (run_fail_mod). Every phase lemma of the earlier legs (phase_k, phase_cut,
  after_q, second, pure runs) is a special case;
* phase0: an odd prime r ≤ p with r | 2n - 1 fails at the test t = r;
* self_hit (TR24): a hit of a prime r | n at step j with r | 2j + 3 fails the next test.

* H1: p = 7 (proved separately by TR24, PR #115594).
* H2: p ≥ 13 ⟹ one of the three explicit witnesses exists (phase0, stretch, self_hit). It does
  not mention finalB. Checked for every pair below 10^10 (220877509 pairs, res_stretch.c on the
  research branch oma/mo-487119.R1.H2.R1.H2-research, witness primes r < 20000): no exception.
Owner waiver of 2026-11-29 for hard-case hypotheses applies to this tree.
-/


open OMA.S_mo_487119

namespace MO487119HR

lemma dseq_lt (n j : ℕ) : (Classical.choose MO487119N.dseq_ex) n j < (Classical.choose MO487119N.dseq_ex) n (j + 1) := by
  rw [MO487119N.dseq_succ]; omega

lemma dseq_strictMono (n : ℕ) : StrictMono ((Classical.choose MO487119N.dseq_ex) n) :=
  strictMono_nat_of_lt_succ (dseq_lt n)

lemma dseq_ge (n k : ℕ) : k + 1 ≤ (Classical.choose MO487119N.dseq_ex) n k := by
  induction k with
  | zero => simp [MO487119N.dseq_zero]
  | succ k ih => have := dseq_lt n k; omega

lemma dseq_odd (n : ℕ) (hn : n % 2 = 1) (j : ℕ) : (Classical.choose MO487119N.dseq_ex) n j % 2 = 1 := by
  induction j with
  | zero => simp [MO487119N.dseq_zero]
  | succ j ih =>
    rw [MO487119N.dseq_succ]
    have hg : Nat.gcd ((Classical.choose MO487119N.dseq_ex) n j) n % 2 = 1 :=
      Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr hn) (Nat.gcd_dvd_right _ _))
    omega

lemma bracket (n D : ℕ) (hD : 1 ≤ D) : ∃ j, (Classical.choose MO487119N.dseq_ex) n j ≤ D ∧ D < (Classical.choose MO487119N.dseq_ex) n (j + 1) := by
  have hex : ∃ k, D < (Classical.choose MO487119N.dseq_ex) n k := ⟨D, by have := dseq_ge n D; omega⟩
  have hk := Nat.find_spec hex
  have hk0 : Nat.find hex ≠ 0 := by
    intro h; rw [h, MO487119N.dseq_zero] at hk; omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨j, ?_, ?_⟩
  · have := Nat.find_min hex (show j < Nat.find hex by omega)
    omega
  · rw [hj] at hk; exact hk

lemma not_visited (n j D : ℕ) (h1 : (Classical.choose MO487119N.dseq_ex) n j < D) (h2 : D < (Classical.choose MO487119N.dseq_ex) n (j + 1)) (i : ℕ) :
    (Classical.choose MO487119N.dseq_ex) n i ≠ D := by
  intro hi; subst hi
  have a := (dseq_strictMono n).lt_iff_lt.mp h1
  have b := (dseq_strictMono n).lt_iff_lt.mp h2
  omega

lemma dvd_pq {p q g : ℕ} (hp : p.Prime) (hq : q.Prime) (h : g ∣ p * q) :
    g = 1 ∨ g = p ∨ g = q ∨ g = p * q := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp h
  rcases (Nat.dvd_prime hp).mp hy with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hz with rfl | rfl <;> simp

lemma gap1 {m x y : ℕ} (hx : m ∣ x) (hy : m ∣ y) (h1 : y < x) (h2 : x < y + m) : False := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := hy
  have hca : c < a := by
    by_contra h; push_neg at h
    exact absurd h1 (not_lt.mpr (Nat.mul_le_mul_left m h))
  have : m * (c + 1) ≤ m * a := Nat.mul_le_mul_left m hca
  nlinarith

lemma gap2 {m x y : ℕ} (hm : m % 2 = 1) (hxo : x % 2 = 1) (hyo : y % 2 = 1)
    (hx : m ∣ x) (hy : m ∣ y) (h1 : y < x) (h2 : x < y + 2 * m) : False := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := hy
  have hca : c < a := by
    by_contra h; push_neg at h
    exact absurd h1 (not_lt.mpr (Nat.mul_le_mul_left m h))
  have hac : a < c + 2 := by
    by_contra h; push_neg at h
    have : m * (c + 2) ≤ m * a := Nat.mul_le_mul_left m h
    nlinarith
  have ha : a = c + 1 := by omega
  subst ha
  have : m * (c + 1) = m * c + m := by ring
  omega

lemma hit (p q n D : ℕ) (hp : p.Prime) (hq : q.Prime) (hn : n = p * q)
    (hno : n % 2 = 1) (hD : D % 2 = 1) (hDn : D < n) (hnv : ∀ i, (Classical.choose MO487119N.dseq_ex) n i ≠ D) :
    ∃ d, d % 2 = 1 ∧ d < D ∧ ((p ∣ d ∧ D < d + p) ∨ (q ∣ d ∧ D < d + q)) := by
  obtain ⟨j, h1, h2⟩ := bracket n D (by omega)
  have hlt : (Classical.choose MO487119N.dseq_ex) n j < D := lt_of_le_of_ne h1 (hnv j)
  rw [MO487119N.dseq_succ] at h2
  have hdo := dseq_odd n hno j
  have hg := Nat.gcd_dvd_right ((Classical.choose MO487119N.dseq_ex) n j) n
  have hgd := Nat.gcd_dvd_left ((Classical.choose MO487119N.dseq_ex) n j) n
  have hgo : Nat.gcd ((Classical.choose MO487119N.dseq_ex) n j) n % 2 = 1 :=
    Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr hno) hg)
  rcases dvd_pq (g := Nat.gcd ((Classical.choose MO487119N.dseq_ex) n j) n) hp hq (by rw [← hn]; exact hg) with h | h | h | h
  · omega
  · refine ⟨(Classical.choose MO487119N.dseq_ex) n j, hdo, hlt, Or.inl ⟨h ▸ hgd, by omega⟩⟩
  · refine ⟨(Classical.choose MO487119N.dseq_ex) n j, hdo, hlt, Or.inr ⟨h ▸ hgd, by omega⟩⟩
  · rw [← hn] at h
    rw [h] at hgd
    have := Nat.le_of_dvd (by omega) hgd
    omega

theorem q_hit_rule (p q b : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (hb : b % 2 = 1) (hbp : b < p) :
    (∃ j, (Classical.choose MO487119N.dseq_ex) (p * q) j = b * q) ↔ (b * q) % (2 * p) < p := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq2 : q ≠ 2 := by omega
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hne : p ≠ q := by omega
  have hno : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hpo, hqo]
  have hNo : (b * q) % 2 = 1 := by rw [Nat.mul_mod, hb, hqo]
  have hNlt : b * q < p * q := by nlinarith [hq.pos]
  have hqN : q ∣ b * q := dvd_mul_left q b
  have hpn : p ∣ p * q := dvd_mul_right p q
  have hpN : ¬ p ∣ b * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  generalize hN : b * q = N at *
  generalize hn : p * q = n at *
  constructor
  · rintro ⟨i, hi⟩
    by_contra hlt
    push_neg at hlt
    have hdm := Nat.div_add_mod N (2 * p)
    have hmlt := Nat.mod_lt N (show 2 * p > 0 by omega)
    generalize N / (2 * p) = k at hdm
    generalize N % (2 * p) = r at hdm hmlt hlt
    obtain ⟨X, hX⟩ : ∃ X, 2 * p * k = 2 * X := ⟨p * k, by ring⟩
    have hr : r ≠ p := by
      rintro rfl
      apply hpN
      exact ⟨2 * k + 1, by rw [← hdm]; ring⟩
    obtain ⟨D, hD⟩ : ∃ D, D = 2 * p * k + p := ⟨_, rfl⟩
    have hDp : p ∣ D := ⟨2 * k + 1, by rw [hD]; ring⟩
    rw [hX] at hD hdm
    have hDo : D % 2 = 1 := by omega
    by_cases hvis : ∃ j, (Classical.choose MO487119N.dseq_ex) n j = D
    · obtain ⟨j, hj⟩ := hvis
      have hg : Nat.gcd D n = p := by
        have h1 : p ∣ Nat.gcd D n := Nat.dvd_gcd hDp hpn
        rcases dvd_pq (g := Nat.gcd D n) hp hq (by rw [hn]; exact Nat.gcd_dvd_right D n) with h | h | h | h
        · rw [h] at h1; exact absurd (Nat.le_of_dvd one_pos h1) (by omega)
        · exact h
        · rw [h] at h1; exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp h1) hne
        · have h3 := Nat.gcd_dvd_left D n
          rw [h, hn] at h3
          have := Nat.le_of_dvd (by omega) h3
          omega
      have hs : (Classical.choose MO487119N.dseq_ex) n (j + 1) = D + 1 + p := by rw [MO487119N.dseq_succ, hj, hg]
      exact not_visited n j N (by omega) (by omega) i hi
    · push_neg at hvis
      obtain ⟨d, hdo, hdD, hc⟩ := hit p q n D hp hq hn.symm hno hDo (by omega) hvis
      rcases hc with ⟨hpd, hlt2⟩ | ⟨hqd, hlt2⟩
      · exact gap1 hDp hpd hdD hlt2
      · exact gap2 hqo hNo hdo hqN hqd (by omega) (by omega)
  · intro hlt
    by_contra hnv
    push_neg at hnv
    obtain ⟨d, hdo, hdN, hc⟩ := hit p q n N hp hq hn.symm hno hNo hNlt hnv
    rcases hc with ⟨hpd, h2⟩ | ⟨hqd, h2⟩
    · obtain ⟨a, ha⟩ := hpd
      obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' a
      · have : d = 2 * (p * c) := by rw [ha]; ring
        omega
      · obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * p * c := ⟨_, rfl⟩
        have hd' : d = Y + p := by rw [ha, hY]; ring
        have e : N = p + (N - d) + Y := by omega
        rw [e, hY, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hlt
        omega
    · exact gap1 hqN hqd hdN h2


theorem p_hit_rule (p q a : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (ha : a % 2 = 1) (haq : a < q) :
    (∃ j, (Classical.choose MO487119N.dseq_ex) (p * q) j = a * p) ↔
      ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < a * p ∧ a * p < b * q + q := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq2 : q ≠ 2 := by omega
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hno : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hpo, hqo]
  have hDo : (a * p) % 2 = 1 := by rw [Nat.mul_mod, ha, hpo]
  have hDlt : a * p < p * q := by rw [mul_comm p q]; exact Nat.mul_lt_mul_of_pos_right haq hp.pos
  have hDp : p ∣ a * p := dvd_mul_left p a
  constructor
  · rintro ⟨i, hi⟩ ⟨b, hb, hbp, hmod, h1, h2⟩
    obtain ⟨j, hj⟩ := (q_hit_rule p q b hp hq hp2 hpq hb hbp).mpr hmod
    have hgq : q ≤ Nat.gcd (b * q) (p * q) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hp.pos hq.pos))
        (Nat.dvd_gcd (dvd_mul_left q b) (dvd_mul_left q p))
    have hs : (Classical.choose MO487119N.dseq_ex) (p * q) (j + 1) = b * q + 1 + Nat.gcd (b * q) (p * q) := by
      rw [MO487119N.dseq_succ, hj]
    exact not_visited (p * q) j (a * p) (by omega) (by omega) i hi
  · intro hnob
    by_contra hnv
    push_neg at hnv
    generalize hn : p * q = n at *
    generalize hD : a * p = D at *
    obtain ⟨j, h1, h2⟩ := bracket n D (by omega)
    have hlt : (Classical.choose MO487119N.dseq_ex) n j < D := lt_of_le_of_ne h1 (hnv j)
    rw [MO487119N.dseq_succ] at h2
    have hdo := dseq_odd n hno j
    have hg := Nat.gcd_dvd_right ((Classical.choose MO487119N.dseq_ex) n j) n
    have hgd := Nat.gcd_dvd_left ((Classical.choose MO487119N.dseq_ex) n j) n
    rcases dvd_pq (g := Nat.gcd ((Classical.choose MO487119N.dseq_ex) n j) n) hp hq (by rw [hn]; exact hg) with h | h | h | h
    · omega
    · rw [h] at h2 hgd
      exact gap1 hDp hgd hlt (by omega)
    · rw [h] at h2 hgd
      obtain ⟨b, hbd⟩ := hgd
      have hbd' : (Classical.choose MO487119N.dseq_ex) n j = b * q := by rw [hbd, mul_comm]
      have hbo : b % 2 = 1 := by
        rcases Nat.even_or_odd b with ⟨c, hc⟩ | hc
        · exfalso; rw [hbd', hc] at hdo
          have : (c + c) * q = 2 * (c * q) := by ring
          omega
        · exact Nat.odd_iff.mp hc
      have hbp : b < p := by
        by_contra hc; push_neg at hc
        have : p * q ≤ b * q := Nat.mul_le_mul_right q hc
        omega
      have hmod := (q_hit_rule p q b hp hq hp2 hpq hbo hbp).mp ⟨j, by rw [hn]; exact hbd'⟩
      exact hnob ⟨b, hbo, hbp, hmod, by omega, by omega⟩
    · rw [hn] at h
      rw [h] at hgd
      have := Nat.le_of_dvd (by omega) hgd
      omega

end MO487119HR


open OMA.S_mo_487119

namespace MO487119EE

open Classical

lemma dseq_lt (d : ℕ → ℕ → ℕ)
    (hd : ∀ n, d n 0 = 1 ∧ ∀ j, d n (j + 1) = d n j + 1 + Nat.gcd (d n j) n)
    (n j : ℕ) : d n j < d n (j + 1) := by
  rw [(hd n).2 j]; omega

lemma dseq_ge (d : ℕ → ℕ → ℕ)
    (hd : ∀ n, d n 0 = 1 ∧ ∀ j, d n (j + 1) = d n j + 1 + Nat.gcd (d n j) n)
    (n k : ℕ) : k + 1 ≤ d n k := by
  induction k with
  | zero => simp [(hd n).1]
  | succ k ih => have := dseq_lt d hd n k; omega

lemma not_visited (d : ℕ → ℕ → ℕ)
    (hd : ∀ n, d n 0 = 1 ∧ ∀ j, d n (j + 1) = d n j + 1 + Nat.gcd (d n j) n)
    (n j D : ℕ) (h1 : d n j < D) (h2 : D < d n (j + 1)) (i : ℕ) :
    d n i ≠ D := by
  have hm : StrictMono (d n) := strictMono_nat_of_lt_succ (dseq_lt d hd n)
  intro hi; subst hi
  have a := hm.lt_iff_lt.mp h1
  have b := hm.lt_iff_lt.mp h2
  omega

lemma dvd_pq {p q g : ℕ} (hp : p.Prime) (hq : q.Prime) (h : g ∣ p * q) :
    g = 1 ∨ g = p ∨ g = q ∨ g = p * q := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp h
  rcases (Nat.dvd_prime hp).mp hy with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hz with rfl | rfl <;> simp

lemma vcount_zero (d : ℕ → ℕ → ℕ) (n m : ℕ) :
    ((Finset.range 0).filter (fun x => m ∣ x ∧ ∃ i, d n i = x)).card = 0 := by
  simp

lemma vcount_step (d : ℕ → ℕ → ℕ) (n m k : ℕ) :
    ((Finset.range (k + 1)).filter (fun x => m ∣ x ∧ ∃ i, d n i = x)).card
      = ((Finset.range k).filter (fun x => m ∣ x ∧ ∃ i, d n i = x)).card
        + (if (m ∣ k ∧ ∃ i, d n i = k) then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma vcount_gap (d : ℕ → ℕ → ℕ)
    (hd : ∀ n, d n 0 = 1 ∧ ∀ j, d n (j + 1) = d n j + 1 + Nat.gcd (d n j) n)
    (n m j t : ℕ) (ht : d n j + 1 + t ≤ d n (j + 1)) :
    ((Finset.range (d n j + 1 + t)).filter (fun x => m ∣ x ∧ ∃ i, d n i = x)).card
      = ((Finset.range (d n j + 1)).filter (fun x => m ∣ x ∧ ∃ i, d n i = x)).card := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show d n j + 1 + (t + 1) = (d n j + 1 + t) + 1 by omega, vcount_step,
      ih (by omega), if_neg, Nat.add_zero]
    rintro ⟨_, i, hi⟩
    exact not_visited d hd n j _ (by omega) (by omega) i hi

lemma vcount_succ (d : ℕ → ℕ → ℕ)
    (hd : ∀ n, d n 0 = 1 ∧ ∀ j, d n (j + 1) = d n j + 1 + Nat.gcd (d n j) n)
    (n m j : ℕ) :
    ((Finset.range (d n (j + 1))).filter (fun x => m ∣ x ∧ ∃ i, d n i = x)).card
      = ((Finset.range (d n j)).filter (fun x => m ∣ x ∧ ∃ i, d n i = x)).card
        + (if m ∣ d n j then 1 else 0) := by
  have h := dseq_lt d hd n j
  have e : d n (j + 1) = d n j + 1 + (d n (j + 1) - d n j - 1) := by omega
  rw [e, vcount_gap d hd n m j _ (by omega), vcount_step]
  by_cases hm : m ∣ d n j
  · rw [if_pos ⟨hm, j, rfl⟩, if_pos hm]
  · rw [if_neg (fun h => hm h.1), if_neg hm]

lemma e_decomp_gen (d : ℕ → ℕ → ℕ)
    (hd : ∀ n, d n 0 = 1 ∧ ∀ j, d n (j + 1) = d n j + 1 + Nat.gcd (d n j) n)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) (j : ℕ)
    (hle : d (p * q) j ≤ p * q) :
    d (p * q) j = 2 * j + 1
      + (p - 1) * ((Finset.range (d (p * q) j)).filter
          (fun x => p ∣ x ∧ ∃ i, d (p * q) i = x)).card
      + (q - 1) * ((Finset.range (d (p * q) j)).filter
          (fun x => q ∣ x ∧ ∃ i, d (p * q) i = x)).card := by
  have hne : p ≠ q := by omega
  induction j with
  | zero =>
    rw [(hd _).1, vcount_step, vcount_step, vcount_zero, vcount_zero]
    have h0 : ¬ ∃ i, d (p * q) i = 0 := by
      rintro ⟨i, hi⟩; have := dseq_ge d hd (p * q) i; omega
    rw [if_neg (fun h => h0 h.2), if_neg (fun h => h0 h.2)]
    simp
  | succ j ih =>
    have hlt := dseq_lt d hd (p * q) j
    have ih' := ih (by omega)
    clear ih
    rw [vcount_succ d hd, vcount_succ d hd]
    generalize hA : ((Finset.range (d (p * q) j)).filter
      (fun x => p ∣ x ∧ ∃ i, d (p * q) i = x)).card = a at ih' ⊢
    generalize hB : ((Finset.range (d (p * q) j)).filter
      (fun x => q ∣ x ∧ ∃ i, d (p * q) i = x)).card = b at ih' ⊢
    rw [(hd _).2 j]
    have hg := Nat.gcd_dvd_right (d (p * q) j) (p * q)
    have hgd := Nat.gcd_dvd_left (d (p * q) j) (p * q)
    obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
    simp only [Nat.add_sub_cancel] at ih' ⊢
    rcases dvd_pq hp hq hg with h | h | h | h
    · have hpd : ¬ (P + 1) ∣ d ((P + 1) * (Q + 1)) j := by
        intro hd'
        have := Nat.dvd_gcd hd' (dvd_mul_right (P + 1) (Q + 1))
        rw [h] at this; have := Nat.le_of_dvd one_pos this; have := hp.two_le; omega
      have hqd : ¬ (Q + 1) ∣ d ((P + 1) * (Q + 1)) j := by
        intro hd'
        have := Nat.dvd_gcd hd' (dvd_mul_left (Q + 1) (P + 1))
        rw [h] at this; have := Nat.le_of_dvd one_pos this; have := hq.two_le; omega
      rw [h, if_neg hpd, if_neg hqd]; simp only [Nat.add_zero]; omega
    · have hpd : (P + 1) ∣ d ((P + 1) * (Q + 1)) j := by rw [h] at hgd; exact hgd
      have hqd : ¬ (Q + 1) ∣ d ((P + 1) * (Q + 1)) j := by
        intro hd'
        have := Nat.dvd_gcd hd' (dvd_mul_left (Q + 1) (P + 1))
        rw [h] at this; exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp this).symm
      rw [h, if_pos hpd, if_neg hqd]; simp only [Nat.add_zero]
      have : P * (a + 1) = P * a + P := by ring
      omega
    · have hqd : (Q + 1) ∣ d ((P + 1) * (Q + 1)) j := by rw [h] at hgd; exact hgd
      have hpd : ¬ (P + 1) ∣ d ((P + 1) * (Q + 1)) j := by
        intro hd'
        have := Nat.dvd_gcd hd' (dvd_mul_right (P + 1) (Q + 1))
        rw [h] at this; exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp this)
      rw [h, if_neg hpd, if_pos hqd]; simp only [Nat.add_zero]
      have : Q * (b + 1) = Q * b + Q := by ring
      omega
    · rw [h] at hgd
      have := Nat.le_of_dvd (by have := dseq_ge d hd ((P + 1) * (Q + 1)) j; omega) hgd
      omega

theorem e_decomp (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) (j : ℕ)
    (hle : (Classical.choose MO487119N.dseq_ex) (p * q) j ≤ p * q) :
    (Classical.choose MO487119N.dseq_ex) (p * q) j = 2 * j + 1
      + (p - 1) * ((Finset.range ((Classical.choose MO487119N.dseq_ex) (p * q) j)).filter
          (fun x => p ∣ x ∧ ∃ i, (Classical.choose MO487119N.dseq_ex) (p * q) i = x)).card
      + (q - 1) * ((Finset.range ((Classical.choose MO487119N.dseq_ex) (p * q) j)).filter
          (fun x => q ∣ x ∧ ∃ i, (Classical.choose MO487119N.dseq_ex) (p * q) i = x)).card :=
  e_decomp_gen _ (Classical.choose_spec MO487119N.dseq_ex) p q hp hq hp2 hpq j hle

end MO487119EE

namespace MO487119ST
open OMA.S_mo_487119
open Classical

theorem d_odd (n : ℕ) :
    ∀ i, (Classical.choose MO487119N.dseq_ex) n i % 2 = 1 := by
  intro i
  induction i with
  | zero => rw [MO487119N.dseq_zero]
  | succ i ih =>
    rw [MO487119N.dseq_succ]
    have h1 : Odd (Nat.gcd ((Classical.choose MO487119N.dseq_ex) n i) n) :=
      Odd.of_dvd_nat (Nat.odd_iff.mpr ih) (Nat.gcd_dvd_left _ _)
    have h2 := Nat.odd_iff.mp h1
    omega

theorem stretch (p q r v g : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hpq : p < q)
    (hr : r.Prime) (hr2 : r ≠ 2)
    (hv : (∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ v = b * q ∧ g = q) ∨
      (∃ a, a % 2 = 1 ∧ a < q ∧ v = a * p ∧ g = p ∧
        ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < v ∧ v < b * q + q))
    (hcop : ∀ i, i < r → Nat.gcd (v + g + 1 + 2 * i) (p * q) = 1)
    (hdiv : r ∣ 2 * (p * q) - 1 + ((p - 1) * ((Finset.range v).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card
      + (q - 1) * ((Finset.range v).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card
      + (g - 1))) :
    finalB (p * q) ≠ p * q := by
  intro hfin
  have hp3 := hp.two_le
  have hpo : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hqo : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  have hodd := d_odd (p * q)
  have hpq4 : p * 4 ≤ p * q := Nat.mul_le_mul_left _ (by omega)
  -- the hit index, v < p q and gcd (v, p q) = g
  obtain ⟨j, hj, hvlt, hg1, hgcd⟩ : ∃ j, (Classical.choose MO487119N.dseq_ex) (p * q) j = v ∧
      v < p * q ∧ 1 ≤ g ∧ Nat.gcd v (p * q) = g := by
    rcases hv with ⟨b, hb, hbp, hbm, rfl, hgq⟩ | ⟨a, ha, haq, rfl, hgp, hnc⟩
    · obtain ⟨j, hj⟩ := (MO487119HR.q_hit_rule p q b hp hq hp2 hpq hb hbp).mpr hbm
      exact ⟨j, hj, Nat.mul_lt_mul_of_pos_right hbp hq.pos, by omega,
        by rw [hgq]; exact MO487119S.gcd_q b p q hp (by omega) hbp⟩
    · obtain ⟨j, hj⟩ := (MO487119HR.p_hit_rule p q a hp hq hp2 hpq ha haq).mpr hnc
      refine ⟨j, hj, ?_, by omega, by rw [hgp]; exact MO487119S.gcd_p a p q hq (by omega) haq⟩
      rw [mul_comm p q]; exact Nat.mul_lt_mul_of_pos_right haq hp.pos
  have hed := MO487119EE.e_decomp p q hp hq hp2 hpq j (by omega)
  rw [hj] at hed
  have hA : (Finset.range v).filter
      (fun x => p ∣ x ∧ ∃ i, (Classical.choose MO487119N.dseq_ex) (p * q) i = x) =
      (Finset.range v).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q) := by
    apply Finset.filter_congr
    intro x hx
    rw [Finset.mem_range] at hx
    constructor
    · rintro ⟨⟨a, rfl⟩, hi⟩
      obtain ⟨i, hi⟩ := hi
      have hxo : (p * a) % 2 = 1 := by rw [← hi]; exact hodd i
      have hao : a % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one a with h | h
        · rw [Nat.mul_mod, h] at hxo; simp at hxo
        · exact h
      have haq : a < q := Nat.lt_of_mul_lt_mul_left (by omega : p * a < p * q)
      have := (MO487119HR.p_hit_rule p q a hp hq hp2 hpq hao haq).mp ⟨i, by rw [hi, mul_comm]⟩
      rw [mul_comm a p] at this
      exact ⟨hxo, dvd_mul_right p a, this⟩
    · rintro ⟨hxo, ⟨a, rfl⟩, hnc⟩
      have hao : a % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one a with h | h
        · rw [Nat.mul_mod, h] at hxo; simp at hxo
        · exact h
      have haq : a < q := Nat.lt_of_mul_lt_mul_left (by omega : p * a < p * q)
      rw [mul_comm p a] at hnc ⊢
      exact ⟨dvd_mul_left p a, (MO487119HR.p_hit_rule p q a hp hq hp2 hpq hao haq).mpr hnc⟩
  have hB : (Finset.range v).filter
      (fun x => q ∣ x ∧ ∃ i, (Classical.choose MO487119N.dseq_ex) (p * q) i = x) =
      (Finset.range v).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p) := by
    apply Finset.filter_congr
    intro x hx
    rw [Finset.mem_range] at hx
    constructor
    · rintro ⟨⟨b, rfl⟩, hi⟩
      obtain ⟨i, hi⟩ := hi
      have hxo : (q * b) % 2 = 1 := by rw [← hi]; exact hodd i
      have hbo : b % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one b with h | h
        · rw [Nat.mul_mod, h] at hxo; simp at hxo
        · exact h
      have hbp : b < p := Nat.lt_of_mul_lt_mul_left (by have : q * p = p * q := mul_comm q p; omega : q * b < q * p)
      have := (MO487119HR.q_hit_rule p q b hp hq hp2 hpq hbo hbp).mp ⟨i, by rw [hi, mul_comm]⟩
      rw [mul_comm b q] at this
      exact ⟨hxo, dvd_mul_right q b, this⟩
    · rintro ⟨hxo, ⟨b, rfl⟩, hm⟩
      have hbo : b % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one b with h | h
        · rw [Nat.mul_mod, h] at hxo; simp at hxo
        · exact h
      have hbp : b < p := Nat.lt_of_mul_lt_mul_left (by have : q * p = p * q := mul_comm q p; omega : q * b < q * p)
      rw [mul_comm q b] at hm ⊢
      exact ⟨dvd_mul_left q b, (MO487119HR.q_hit_rule p q b hp hq hp2 hpq hbo hbp).mpr hm⟩
  rw [hA, hB] at hed
  generalize ((Finset.range v).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card = A
    at hed hdiv
  generalize ((Finset.range v).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = B
    at hed hdiv
  generalize (p - 1) * A = PA at hed hdiv
  generalize (q - 1) * B = QB at hed hdiv
  have he : 2 * j + (PA + QB) + 1 = v := by omega
  have hht := MO487119S.hit (p * q) j v (PA + QB) (g - 1) hj he (by omega)
  -- r ≤ p
  have hrp : r ≤ p := by
    by_contra hcon
    obtain ⟨i, hi, hdv⟩ := MO487119Q.odd_cover p (v + g + 1) hp hp2
    have h1 := hcop i (by omega)
    have h2 : p ∣ Nat.gcd (v + g + 1 + 2 * i) (p * q) := Nat.dvd_gcd hdv (dvd_mul_right p q)
    rw [h1] at h2
    exact absurd (Nat.le_of_dvd one_pos h2) (by omega)
  refine MO487119N.run_fail_mod (p * q) r (j + 1) (PA + QB + (g - 1)) (by omega) hr hr2 hfin
    (by omega) ?_ hdiv
  intro i hi
  have hw := MO487119S.walk (p * q) (j + 1) _ _ hht.1 hht.2 i (by
    intro i' hi'
    rw [show v + 1 + (g - 1 + 1) + 2 * i' = v + g + 1 + 2 * i' by omega]
    exact hcop i' (by omega))
  rw [hw.1]
  have := hw.2
  congr 1
  omega

end MO487119ST


namespace MO487119Z
open OMA.S_mo_487119

/-- Phase 0: the walk is 1, 3, ..., p, so the test at t = r (an odd prime r ≤ p) is
gcd(2n + r - 1, r) = gcd(2n - 1, r). -/
theorem phase0 (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrp : r ≤ p) (hdiv : r ∣ 2 * (p * q) - 1) : finalB (p * q) ≠ p * q := by
  intro hfin
  have hro : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h | h
    · exact absurd h hr2
    · exact h
  have hsm : ∀ s : ℕ, s.Prime → s ∣ p * q → p ≤ s := by
    intro s hs hsd
    rcases (Nat.Prime.dvd_mul hs).mp hsd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hs hp).mp h]
    · rw [(Nat.prime_dvd_prime_iff_eq hs hq).mp h]; exact hpq.le
  have hp2 := hp.two_le
  have hpq2 : p * 2 ≤ p * q := Nat.mul_le_mul_left p (by have := hq.two_le; omega)
  have hn0 : p * q ≠ 0 := by omega
  have hj : (Classical.choose MO487119N.dseq_ex) (p * q) ((r - 1) / 2) = r := by
    rw [MO487119D.dseq_low (p * q) p hsm hn0 _ (by omega)]; omega
  have hg := MO487119N.reform (p * q) (by omega) hfin ((r - 1) / 2) (by omega)
  rw [hj] at hg
  have h1 : r ∣ 2 * (p * q) + r - 1 := by
    rw [show 2 * (p * q) + r - 1 = (2 * (p * q) - 1) + r by omega]
    exact Nat.dvd_add hdiv (dvd_refl r)
  have h2 : r ∣ 2 * ((r - 1) / 2) + 1 := by rw [show 2 * ((r - 1) / 2) + 1 = r by omega]
  have := Nat.dvd_gcd h1 h2
  rw [hg] at this
  exact hr.ne_one (Nat.dvd_one.mp this)

end MO487119Z

namespace MO487119W
open OMA.S_mo_487119

theorem self_hit (n r j : ℕ) (hr : r.Prime) (hrn : r ∣ n)
    (hrd : r ∣ (Classical.choose MO487119N.dseq_ex) n j) (hrt : r ∣ 2 * j + 3)
    (hj : j + 1 < n - 1) : finalB n ≠ n := by
  intro hfin
  have hg := MO487119N.reform n (by omega) hfin (j + 1) hj
  rw [MO487119N.dseq_succ] at hg
  have h1 : r ∣ 2 * n + ((Classical.choose MO487119N.dseq_ex) n j + 1 +
      Nat.gcd ((Classical.choose MO487119N.dseq_ex) n j) n) - 1 := by
    rw [show 2 * n + ((Classical.choose MO487119N.dseq_ex) n j + 1 +
      Nat.gcd ((Classical.choose MO487119N.dseq_ex) n j) n) - 1 =
      2 * n + (Classical.choose MO487119N.dseq_ex) n j +
      Nat.gcd ((Classical.choose MO487119N.dseq_ex) n j) n by omega]
    exact Nat.dvd_add (Nat.dvd_add (Dvd.dvd.mul_left hrn 2) hrd) (Nat.dvd_gcd hrd hrn)
  have h2 : r ∣ 2 * (j + 1) + 1 := by
    rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring]; exact hrt
  have := Nat.dvd_gcd h1 h2
  rw [hg] at this
  exact hr.ne_one (Nat.dvd_one.mp this)


theorem iter_eq (n : ℕ) : ∀ j, (fun d => d + 1 + Nat.gcd d n)^[j] 1 =
    (Classical.choose MO487119N.dseq_ex) n j := by
  intro j
  induction j with
  | zero => simp [MO487119N.dseq_zero]
  | succ j ih => rw [Function.iterate_succ_apply', ih, MO487119N.dseq_succ]

/-- self_hit with the orbit written as an iterate. -/
theorem self_hit_it (n r j : ℕ) (hr : r.Prime) (hrn : r ∣ n)
    (hrd : r ∣ (fun d => d + 1 + Nat.gcd d n)^[j] 1) (hrt : r ∣ 2 * j + 3)
    (hj : j + 1 < n - 1) : finalB n ≠ n :=
  self_hit n r j hr hrn (by rw [← iter_eq]; exact hrd) hrt hj

end MO487119W

namespace OMA.R_mo_487119_R1_H2_R1_H2_R1_H2_R1_H1_R1
open OMA.S_mo_487119
open Classical

/-- n = 7q: none of the parent patterns can apply (they all need 2r < p with r ∤ p - 1). -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 7 < q → q % 3 = 1 → finalB (7 * q) ≠ 7 * q

/-- p ≥ 13: the walk of pq has an explicit witness, namely an odd prime r ≤ p dividing 2pq - 1
(phase 0), or a hit v (a visited q-multiple or p-multiple, by the hit rules) followed by r values
coprime to pq with r ∣ 2pq - 1 + offset (the offset counts the visited multiples below v), or a
hit of a prime of pq at a step j with that prime dividing 2j + 3. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q → 13 ≤ p → p % 3 = 1 → q % 3 = 1 →
  (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≤ p ∧ r ∣ 2 * (p * q) - 1) ∨
  (∃ r v g : ℕ, r.Prime ∧ r ≠ 2 ∧
    ((∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ v = b * q ∧ g = q) ∨
      (∃ a, a % 2 = 1 ∧ a < q ∧ v = a * p ∧ g = p ∧
        ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < v ∧ v < b * q + q)) ∧
    (∀ i, i < r → Nat.gcd (v + g + 1 + 2 * i) (p * q) = 1) ∧
    r ∣ 2 * (p * q) - 1 + ((p - 1) * ((Finset.range v).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card
      + (q - 1) * ((Finset.range v).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card
      + (g - 1))) ∨
  (∃ r j : ℕ, r.Prime ∧ r ∣ p * q ∧ r ∣ (fun d => d + 1 + Nat.gcd d (p * q))^[j] 1 ∧
    r ∣ 2 * j + 3 ∧ j + 1 < p * q - 1)

theorem p_cases (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 1) : p = 7 ∨ 13 ≤ p := by
  rcases Nat.lt_or_ge p 13 with h | h
  · have h2 := hp.two_le
    interval_cases p <;> first | omega | (left; rfl) | (exfalso; norm_num at hp)
  · exact Or.inr h

theorem main : H1 → H2 → OMA.R_mo_487119_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p q hp hq hpq hp3 hq3 _ _ _ _ _
  rcases p_cases p hp hp3 with rfl | h13
  · exact h1 q hq hpq hq3
  rcases h2 p q hp hq hpq h13 hp3 hq3 with hF | hT | hS
  · obtain ⟨r, hr, hr2, hrp, hdv⟩ := hF
    exact MO487119Z.phase0 p q r hp hq hpq hr hr2 hrp hdv
  · obtain ⟨r, v, g, hr, hr2, hv, hcop, hdv⟩ := hT
    exact MO487119ST.stretch p q r v g hp (by omega) hq hpq hr hr2 hv hcop hdv
  · obtain ⟨r, j, hr, hrn, hrd, hrt, hj⟩ := hS
    exact MO487119W.self_hit_it (p * q) r j hr hrn hrd hrt hj

end OMA.R_mo_487119_R1_H2_R1_H2_R1_H2_R1_H1_R1
