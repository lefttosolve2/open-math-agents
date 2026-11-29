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
* no-leap classes (namespace MO487119NL): for an odd prime r the offset class of a phase is
  (p - 1)·#p-hits + (q - 1)·#q-hits mod r. If r ∣ q - p (all-mover), r ∣ q - 1 (qfix), r ∣ p - 1 (pfix)
  or r ∣ p + q - 2 (anti-mover), and r does not divide both p - 1 and q - 1, the class moves by 0 or
  ± one fixed amount at every hit, so no target class is leapt over; at most 2(r - 1) phases are
  shorter than r steps (close_count), so enough hits force a failure. all_mover_closed needs no
  orbit data (2(2(p r (2r - 1) + r) + 1 + 6p + q) < p²); the other classes are stated with the
  number c m J of visited multiples of m = p, q below the J-th orbit value (count forms).
* period clause (period_it): the walk restarts at 2n + 1 after the step J0 with value n, so every
  phase of period 0 is tested again in periods 1 and 2 with the offset shifted by E = 2n - 2(J0 + 1).
  If r ∤ E, a phase of r steps must avoid three classes mod r, so r - 2 phases with pairwise
  different offset classes cannot all survive.
* H2: p ≥ 13, none of the parent patterns pure / q ≡ -1 mod p (kept from the parent hypothesis), no
  all-mover prime, no count-form prime, no period clause ⟹ one of the three explicit witnesses
  exists (phase0, stretch, self_hit). Size of the remaining class: 488355 pairs below 2·10^7 in
  all, see h2_class_count_out.txt and h2_period_gen_count_out.txt on the research branch. It does
  not mention finalB. Checked for every pair below 10^10 (220877509 pairs, res_stretch.c on the
  research branch oma/mo-487119.R1.H2.R1.H2-research, witness primes r < 20000): no exception.
* Period-0 theorems (each an instance of stretch, cut out of H2; no orbit data, no period shift):
  MO487119GR.gap_run_r (Theorem T with the run lemma, any odd prime r): r does not divide p - 1,
  2r + 1 <= p, and no visible q-multiple cq for b < c < d with (d - b - 1) q >= (2r + 1) p + 2r - 1:
  the r phases after r consecutive odd p-multiples are full and their offsets differ by p - 1, so one
  is the witness. This is the gap clause of H2. T_star_r: 3q >= (2r + 1) p + 2r - 1 and q mod 2p /= 1
  give such a gap outright (exists_invisible). MO487119GAP / MO487119TS: the r = 5 forms.
  MO487119II.II_all: THE WHOLE CLASS (p, q) = (3, 2) mod 5 fails (p >= 13, p, q = 1 mod 3). Pieces:
  II_PP (q < 2p or q > 3p: witness after the hits p, 3p); for 2p < q < 3p, by c = q - 2p: II_5q, L1,
  L2, L3, L4 (the resonance 3q ~ 7p), L5, II_9p, II_11p, II_17p, L6, L7.
  Class (2, 3) mod 5: proved for q < 9p/7 (7q /= 8p + 5; MO487119IG.I_fr below 6p/5, MO487119I9.I_9q
  to 11p/9: witness after 9q, MO487119I13.I_13p to 9p/7: witness after 13p) and 4p/3 < q < 10p/3
  (Theorem S: MO487119SA.S_A, MO487119SB.S_B1; MO487119R1I.R1_I; MO487119IE.L8, the resonance 3q ~ 8p,
  L6g; MO487119IID.L7; MO487119IF.L9).
  Any odd prime r | p - 1 (TR37, MO487119PFR.PFr; r = 5: MO487119PF): the offset class only moves at
  q-hits, so the phase after a visible q-hit bq with r | 2pq - 1 + (q - 1)(#visible below b + 1) is the
  witness, or the phase after the p-hit that cuts it short; both cannot be short when q >= p + 4r.
  MO487119IRR.IRr (initial run, any odd prime r, 2r < p): if no visible q-multiple lies below 2(kp + r),
  the hits are p, 3p, ..., (2k - 1)p and the phase after the k-th is the witness when r | 2pq - 1 + (p - 1)k
  (k = 1 is MO487119H1R.H1r). In H2, V b says that bq is visited (b odd, b < p, bq mod 2p < p), O r that r is
  an odd prime, n = pq. Below 2*10^7 the arithmetic clauses now leave 29 of the 488,355 pairs
  (tr37/cand2.py on the research branch; 18,757 before these general-r clauses).
  NOT PROVED IN LEAN, paper only: (1) that the dropped parent pattern 2rp < q lies inside the gap clause
  for p, q = 1 mod 3 (argument above); (2) that the dropped r = 5 clause for q - p in {6, 12} (MO487119PF,
  still proved in this file) is not needed; H2 is stated without relying on either. The parent pattern 2rp < q is no longer listed: for p, q = 1 mod 3
  it lies inside the gap clause (b = 1, d = 3 once q >= (2r + 1) p + 2r - 1; q = 2rp + 1 would force r = 3).
* WHY H2 IS STRICTLY EASIER than the step it replaces. The step is: every pq (p >= 13, both 1 mod 3)
  outside the five parent patterns fails. H2 only asks for a witness for the pairs that ALSO escape
  every proved clause. The three arithmetic clauses alone (class (3, 2), the class (2, 3) ranges, the
  gap clause) exclude 2,311,980 of the 2,389,571 pairs below 10^8 (96.75%; 469,598 of 488,355 below
  2*10^7; h2_arith_count.py on the research branch). What they leave is explicit: p = 1 mod 5 with a
  small q / p (31,382 pairs) and the low strip q < (2r + 1) p / 3 of the other classes (46,209). The
  orbit clauses (all-mover, count forms, period clause) take every one of those: 0 of the 2,389,571
  pairs below 10^8 is left in the class of H2 (h2_period_gen_count.c). The witness statement itself
  (without any exclusion) was tested for all 220,877,509 pairs below 10^10: no exception.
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

namespace MO487119NL
open OMA.S_mo_487119
open Classical

theorem dseq_ex : ∃ d : ℕ → ℕ → ℕ, ∀ n, d n 0 = 1 ∧ ∀ j, d n (j + 1) = d n j + 1 + Nat.gcd (d n j) n :=
  ⟨fun n i => (fun d => d + 1 + Nat.gcd d n)^[i] 1,
   fun n => ⟨rfl, fun j => by simp only [Function.iterate_succ_apply']⟩⟩

theorem dseq_zero (n : ℕ) : Classical.choose dseq_ex n 0 = 1 := (Classical.choose_spec dseq_ex n).1

theorem dseq_succ (n j : ℕ) : Classical.choose dseq_ex n (j + 1) =
    Classical.choose dseq_ex n j + 1 + Nat.gcd (Classical.choose dseq_ex n j) n :=
  (Classical.choose_spec dseq_ex n).2 j

theorem f_ex : ∃ f : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ, ∀ n, f n = fun s j =>
    let i := j + 1
    (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + i), s.2 + Nat.gcd (s.1 + n - i) (s.2 + i - 1)) :=
  ⟨_, fun _ => rfl⟩

theorem f_def (n : ℕ) (s : ℕ × ℕ) (j : ℕ) : Classical.choose f_ex n s j =
    (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + (j + 1)),
     s.2 + Nat.gcd (s.1 + n - (j + 1)) (s.2 + (j + 1) - 1)) := by
  rw [Classical.choose_spec f_ex n]

theorem fold_ex : ∃ g : ℕ → ℕ → ℕ × ℕ, ∀ n j,
    g n j = (List.range j).foldl (Classical.choose f_ex n) (n, 1) := ⟨_, fun _ _ => rfl⟩

theorem fold_def (n j : ℕ) : Classical.choose fold_ex n j =
    (List.range j).foldl (Classical.choose f_ex n) (n, 1) := Classical.choose_spec fold_ex n j

theorem finalB_eq (n : ℕ) : finalB n = (Classical.choose fold_ex n (n - 1)).2 := by
  rw [fold_def, Classical.choose_spec f_ex n]; rfl

theorem vcount_ex : ∃ v : ℕ → ℕ → ℕ → ℕ, ∀ n m D,
    v n m D = ((Finset.range D).filter (fun x => m ∣ x ∧ ∃ i, Classical.choose dseq_ex n i = x)).card :=
  ⟨_, fun _ _ _ => rfl⟩

theorem vcount_def (n m D : ℕ) : Classical.choose vcount_ex n m D =
    ((Finset.range D).filter (fun x => m ∣ x ∧ ∃ i, Classical.choose dseq_ex n i = x)).card :=
  Classical.choose_spec vcount_ex n m D

theorem kap_ex : ∃ k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, ∀ n p q α β j,
    k n p q α β j = α * Classical.choose vcount_ex n p (Classical.choose dseq_ex n j)
      + β * Classical.choose vcount_ex n q (Classical.choose dseq_ex n j) :=
  ⟨_, fun _ _ _ _ _ _ => rfl⟩

theorem kap_def (n p q α β j : ℕ) : Classical.choose kap_ex n p q α β j =
    α * Classical.choose vcount_ex n p (Classical.choose dseq_ex n j)
      + β * Classical.choose vcount_ex n q (Classical.choose dseq_ex n j) :=
  Classical.choose_spec kap_ex n p q α β j

theorem cl_first_ex : ∃ c : ℕ → ℕ → ℕ → ℕ, ∀ n r j,
    (∃ i, i + 2 ≤ r ∧ Nat.gcd (Classical.choose dseq_ex n (j + i)) n ≠ 1) →
    c n r j + 2 ≤ r ∧ Nat.gcd (Classical.choose dseq_ex n (j + c n r j)) n ≠ 1 ∧
      ∀ k, k < c n r j → Nat.gcd (Classical.choose dseq_ex n (j + k)) n = 1 := by
  refine ⟨fun n r j => if h : ∃ i, i + 2 ≤ r ∧ Nat.gcd (Classical.choose dseq_ex n (j + i)) n ≠ 1
    then Nat.find h else 0, fun n r j h => ?_⟩
  simp only [dif_pos h]
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun k hk => ?_⟩
  have hmin := Nat.find_min h hk
  by_contra hc
  exact hmin ⟨by have := (Nat.find_spec h).1; omega, hc⟩

theorem cl_first_spec (n r j : ℕ)
    (h : ∃ i, i + 2 ≤ r ∧ Nat.gcd (Classical.choose dseq_ex n (j + i)) n ≠ 1) :
    Classical.choose cl_first_ex n r j + 2 ≤ r ∧
      Nat.gcd (Classical.choose dseq_ex n (j + Classical.choose cl_first_ex n r j)) n ≠ 1 ∧
      ∀ k, k < Classical.choose cl_first_ex n r j →
        Nat.gcd (Classical.choose dseq_ex n (j + k)) n = 1 :=
  Classical.choose_spec cl_first_ex n r j h

theorem dseq_iter (n i : ℕ) : Classical.choose dseq_ex n i = (fun d => d + 1 + Nat.gcd d n)^[i] 1 := by
  induction i with
  | zero => rw [dseq_zero]; rfl
  | succ k ih => rw [dseq_succ, ih, Function.iterate_succ_apply']

theorem fold_succ (n j : ℕ) : (Classical.choose fold_ex) n (j + 1) = (Classical.choose f_ex) n ((Classical.choose fold_ex) n j) j := by
  simp [fold_def, List.range_succ, List.foldl_append]

theorem snd_ge (n : ℕ) (hn : 1 ≤ n) : ∀ j ≤ n - 1, j + 1 ≤ ((Classical.choose fold_ex) n j).2 := by
  intro j hj
  induction j with
  | zero =>
    simp [fold_def]
  | succ j ih =>
    rw [fold_succ]
    have ihv := ih (by omega)
    have hpos : 0 < Nat.gcd (((Classical.choose fold_ex) n j).1 + n - (j + 1)) (((Classical.choose fold_ex) n j).2 + (j + 1) - 1) :=
      Nat.gcd_pos_of_pos_right _ (by
        have : 1 ≤ ((Classical.choose fold_ex) n j).2 := by omega
        omega)
    have he : ((Classical.choose f_ex) n ((Classical.choose fold_ex) n j) j).2 =
        ((Classical.choose fold_ex) n j).2 + Nat.gcd (((Classical.choose fold_ex) n j).1 + n - (j + 1)) (((Classical.choose fold_ex) n j).2 + (j + 1) - 1) := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact kap_def _ _ _ _ _ _ | rw [f_def] | simp only [f_def]
    omega

theorem snd_eq (n : ℕ) (hn : 1 ≤ n) (hend : ((Classical.choose fold_ex) n (n - 1)).2 = n) :
    ∀ j ≤ n - 1, ((Classical.choose fold_ex) n j).2 = j + 1 := by
  have hge := snd_ge n hn
  have key : ∀ t ≤ n - 1, ((Classical.choose fold_ex) n ((n - 1) - t)).2 = (n - 1) - t + 1 := by
    intro t ht
    induction t with
    | zero =>
      simp only [Nat.sub_zero]
      omega
    | succ t ih =>
      set m := (n - 1) - (t + 1)
      have hm : m + 1 = (n - 1) - t := by omega
      have ihv := ih (by omega)
      rw [← hm] at ihv
      rw [fold_succ] at ihv
      have hpos : 0 < Nat.gcd (((Classical.choose fold_ex) n m).1 + n - (m + 1)) (((Classical.choose fold_ex) n m).2 + (m + 1) - 1) :=
        Nat.gcd_pos_of_pos_right _ (by
          have : 1 ≤ ((Classical.choose fold_ex) n m).2 := by
            have := hge m (by omega)
            omega
          omega)
      have he : ((Classical.choose f_ex) n ((Classical.choose fold_ex) n m) m).2 =
          ((Classical.choose fold_ex) n m).2 +
            Nat.gcd (((Classical.choose fold_ex) n m).1 + n - (m + 1)) (((Classical.choose fold_ex) n m).2 + (m + 1) - 1) := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact kap_def _ _ _ _ _ _ | rw [f_def] | simp only [f_def]
      have hgm := hge m (by omega)
      have hgoal : ((Classical.choose fold_ex) n m).2 = m + 1 := by omega
      exact hgoal
  intro j hj
  have ht : (n - 1) - ((n - 1) - j) = j := by omega
  have hv := key ((n - 1) - j) (by omega)
  rw [ht] at hv
  exact hv

theorem inc_one (n : ℕ) (hn : 1 ≤ n) (hend : ((Classical.choose fold_ex) n (n - 1)).2 = n) :
    ∀ j < n - 1,
      Nat.gcd (((Classical.choose fold_ex) n j).1 + n - (j + 1)) (((Classical.choose fold_ex) n j).2 + (j + 1) - 1) = 1 := by
  intro j hj
  have h0 := snd_eq n hn hend j (by omega)
  have h1 := snd_eq n hn hend (j + 1) (by omega)
  rw [fold_succ] at h1
  have he : ((Classical.choose f_ex) n ((Classical.choose fold_ex) n j) j).2 =
      ((Classical.choose fold_ex) n j).2 + Nat.gcd (((Classical.choose fold_ex) n j).1 + n - (j + 1)) (((Classical.choose fold_ex) n j).2 + (j + 1) - 1) := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact kap_def _ _ _ _ _ _ | rw [f_def] | simp only [f_def]
  omega

theorem dseq_ge (n : ℕ) : ∀ j, 2 * j + 1 ≤ (Classical.choose dseq_ex) n j := by
  intro j
  induction j with
  | zero => simp [dseq_zero, dseq_succ]
  | succ j ih =>
    have hpos : 0 < Nat.gcd ((Classical.choose dseq_ex) n j) n := Nat.gcd_pos_of_pos_left _ (by omega)
    have he : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact kap_def _ _ _ _ _ _ | rw [f_def] | simp only [f_def]
    omega

theorem fst_inv (n : ℕ) (hn : 1 ≤ n) (hend : ((Classical.choose fold_ex) n (n - 1)).2 = n) :
    ∀ j ≤ n - 1, ((Classical.choose fold_ex) n j).1 + (j + 1) = n + (Classical.choose dseq_ex) n j := by
  intro j hj
  induction j with
  | zero => simp [fold_def, dseq_zero, dseq_succ]
  | succ j ih =>
    have ihv := ih (by omega)
    have hB := snd_eq n hn hend j (by omega)
    have hd := dseq_ge n j
    rw [fold_succ]
    have he : ((Classical.choose f_ex) n ((Classical.choose fold_ex) n j) j).1 =
        ((Classical.choose fold_ex) n j).1 + Nat.gcd (((Classical.choose fold_ex) n j).1 + ((Classical.choose fold_ex) n j).2) (((Classical.choose fold_ex) n j).1 - n + (j + 1)) := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact kap_def _ _ _ _ _ _ | rw [f_def] | simp only [f_def]
    have h1 : ((Classical.choose fold_ex) n j).1 + ((Classical.choose fold_ex) n j).2 = n + (Classical.choose dseq_ex) n j := by omega
    have h2 : ((Classical.choose fold_ex) n j).1 - n + (j + 1) = (Classical.choose dseq_ex) n j := by omega
    rw [h1, h2] at he
    have hg : Nat.gcd (n + (Classical.choose dseq_ex) n j) ((Classical.choose dseq_ex) n j) = Nat.gcd ((Classical.choose dseq_ex) n j) n := by
      rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm]
    have hds : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact kap_def _ _ _ _ _ _ | rw [f_def] | simp only [f_def]
    rw [hg] at he
    omega

theorem reform (n : ℕ) (hn : 1 ≤ n) (h : finalB n = n) :
    ∀ j < n - 1, Nat.gcd (2 * n + (Classical.choose dseq_ex) n j - 1) (2 * j + 1) = 1 := by
  intro j hj
  have hend : ((Classical.choose fold_ex) n (n - 1)).2 = n := by rw [← finalB_eq]; exact h
  have hg := inc_one n hn hend j hj
  have hB := snd_eq n hn hend j (by omega)
  have hA := fst_inv n hn hend j (by omega)
  have hd := dseq_ge n j
  rw [hB] at hg
  have e1 : ((Classical.choose fold_ex) n j).1 + n - (j + 1) = 2 * n + (Classical.choose dseq_ex) n j - 2 * (j + 1) := by omega
  have e2 : j + 1 + (j + 1) - 1 = 2 * j + 1 := by omega
  rw [e1, e2] at hg
  have e3 : 2 * n + (Classical.choose dseq_ex) n j - 1 = (2 * n + (Classical.choose dseq_ex) n j - 2 * (j + 1)) + (2 * j + 1) := by omega
  rw [e3, Nat.gcd_add_self_left]
  exact hg

theorem run_fail_mod (n r j0 e : ℕ) (hn : 1 ≤ n) (hr : r.Prime) (hr2 : r ≠ 2) (h : finalB n = n)
    (hj : j0 + r ≤ n - 1)
    (hrun : ∀ i, i < r → (Classical.choose dseq_ex) n (j0 + i) % r = (2 * (j0 + i) + 1 + e) % r)
    (hdiv : r ∣ 2 * n - 1 + e) : False := by
  obtain ⟨c, hc⟩ : ∃ c, r = 2 * c + 1 := by
    rcases hr.eq_two_or_odd' with h' | ⟨k, hk⟩
    · exact absurd h' hr2
    · exact ⟨k, hk⟩
  have hr0 : 0 < r := hr.pos
  obtain ⟨i, hi, hdi⟩ : ∃ i, i < r ∧ r ∣ 2 * (j0 + i) + 1 := by
    obtain ⟨a, ha⟩ : ∃ a, a = j0 / r := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = j0 % r := ⟨_, rfl⟩
    have hjab : j0 = r * a + b := by rw [ha, hb]; exact (Nat.div_add_mod j0 r).symm
    have hbr : b < r := by rw [hb]; exact Nat.mod_lt j0 hr0
    obtain ⟨ra, hra⟩ : ∃ ra, ra = r * a := ⟨_, rfl⟩
    rw [← hra] at hjab
    clear ha hb
    rcases Nat.lt_or_ge c b with hcb | hcb
    · refine ⟨r + c - b, by omega, ⟨2 * a + 3, ?_⟩⟩
      rw [show r * (2 * a + 3) = 2 * (r * a) + 3 * r by ring, ← hra]
      omega
    · refine ⟨c - b, by omega, ⟨2 * a + 1, ?_⟩⟩
      rw [show r * (2 * a + 1) = 2 * (r * a) + r by ring, ← hra]
      omega
  have hjlt : j0 + i < n - 1 := by omega
  have hg := reform n hn h (j0 + i) hjlt
  have hmod : (2 * n - 1 + (Classical.choose dseq_ex) n (j0 + i)) % r
      = ((2 * n - 1 + e) + (2 * (j0 + i) + 1)) % r := by
    have := Nat.ModEq.add_left (2 * n - 1) (hrun i hi)
    rw [show (2 * n - 1 + e) + (2 * (j0 + i) + 1) = 2 * n - 1 + (2 * (j0 + i) + 1 + e) by omega]
    exact this
  have hz : ((2 * n - 1 + e) + (2 * (j0 + i) + 1)) % r = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_add hdiv hdi)
  have hd1 : r ∣ 2 * n - 1 + (Classical.choose dseq_ex) n (j0 + i) := Nat.dvd_of_mod_eq_zero (hmod.trans hz)
  have hd0 := dseq_ge n (j0 + i)
  rw [show 2 * n + (Classical.choose dseq_ex) n (j0 + i) - 1 = 2 * n - 1 + (Classical.choose dseq_ex) n (j0 + i) by omega] at hg
  have hd := Nat.dvd_gcd hd1 hdi
  rw [hg] at hd
  exact hr.ne_one (Nat.dvd_one.mp hd)

theorem ap_fail (n r w e0 : ℕ) (js : ℕ → ℕ) (hn : 1 ≤ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hw : ¬ r ∣ w) (h : finalB n = n) (hj : ∀ m, m < r → js m + r ≤ n - 1)
    (hrun : ∀ m, m < r → ∀ i, i < r →
      (Classical.choose dseq_ex) n (js m + i) % r = (2 * (js m + i) + 1 + (e0 + m * w)) % r) : False := by
  obtain ⟨m, hm, hmd⟩ : ∃ m, m < r ∧ r ∣ 2 * n - 1 + e0 + m * w := by
    have := Fact.mk hr
    have hP : ((w : ℕ) : ZMod r) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hw
    set x : ZMod r := -((2 * n - 1 + e0 : ℕ) : ZMod r) * ((w : ℕ) : ZMod r)⁻¹ with hx
    refine ⟨x.val, ZMod.val_lt x, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add (2 * n - 1 + e0), Nat.cast_mul,
      ZMod.natCast_zmod_val, hx, mul_assoc, inv_mul_cancel₀ hP]
    ring
  exact run_fail_mod n r (js m) (e0 + m * w) hn hr hr2 h (hj m hm) (hrun m hm)
    (by rw [← add_assoc]; exact hmd)

theorem kappa_bridge (n r s : ℕ) (κ : ℕ → ℕ) (hn : 1 ≤ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hs : ¬ r ∣ s) (h : finalB n = n) :
    ∃ t, t < r ∧ ∀ j, j + r ≤ n - 1 →
      (∀ i, i < r → (Classical.choose dseq_ex) n (j + i) % r = (2 * (j + i) + 1 + s * κ j) % r) → κ j % r ≠ t := by
  have := Fact.mk hr
  have hP : ((s : ℕ) : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hs
  set x : ZMod r := -((2 * n - 1 : ℕ) : ZMod r) * ((s : ℕ) : ZMod r)⁻¹ with hx
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  intro j hj hrun hk
  have hc : ((κ j : ℕ) : ZMod r) = x := by
    have h1 : ((κ j % r : ℕ) : ZMod r) = x := by rw [hk]; exact ZMod.natCast_zmod_val x
    rwa [ZMod.natCast_mod] at h1
  have hdiv : r ∣ 2 * n - 1 + s * κ j := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, hc, hx,
      mul_comm ((s : ℕ) : ZMod r), mul_assoc, inv_mul_cancel₀ hP]
    ring
  exact run_fail_mod n r j (s * κ j) hn hr hr2 h hj hrun hdiv

lemma count_window (r t a : ℕ) :
    ∀ d, d < r →
      Nat.count (fun c => c % r = t) (a + 1 + d) ≤ Nat.count (fun c => c % r = t) (a + 1) + 1 ∧
      (Nat.count (fun c => c % r = t) (a + 1 + d) = Nat.count (fun c => c % r = t) (a + 1) + 1 →
        ∃ c, a < c ∧ c < a + 1 + d ∧ c % r = t) := by
  intro d
  induction d with
  | zero =>
    intro _
    rw [add_zero]
    exact ⟨by omega, fun h => by omega⟩
  | succ d ih =>
    intro hd
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e : a + 1 + (d + 1) = (a + 1 + d) + 1 := by omega
    rw [e, Nat.count_succ]
    by_cases hP : (a + 1 + d) % r = t
    · simp only [hP, if_true]
      have hno : Nat.count (fun c => c % r = t) (a + 1 + d)
          ≠ Nat.count (fun c => c % r = t) (a + 1) + 1 := by
        intro heq
        obtain ⟨c, hc1, hc2, hc3⟩ := h2 heq
        have hmod : (a + 1 + d) % r = c % r := by rw [hP, hc3]
        have hdvd : r ∣ (a + 1 + d) - c := (Nat.modEq_iff_dvd' (by omega)).1 hmod.symm
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      refine ⟨by omega, fun _ => ⟨a + 1 + d, by omega, by omega, hP⟩⟩
    · simp only [hP, if_false, add_zero]
      refine ⟨h1, fun heq => ?_⟩
      obtain ⟨c, hc1, hc2, hc3⟩ := h2 heq
      exact ⟨c, hc1, by omega, hc3⟩

theorem targets_le (r t : ℕ) (κ : ℕ → ℕ) (S : ℕ → Prop) [DecidablePred S] (h0 : κ 0 = 0)
    (hstep : ∀ i, κ i ≤ κ (i + 1) ∧ κ (i + 1) < κ i + r)
    (M : ℕ) (hS : ∀ i, i ≤ M → κ i % r = t → (i = 0 ∨ κ (i - 1) < κ i) → S i) :
    ∀ m, m ≤ M → Nat.count (fun c => c % r = t) (κ m + 1)
      ≤ Nat.count S (m + 1) + Nat.count (fun i => κ i + 2 ≤ κ (i + 1)) m := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [h0, Nat.count_succ, Nat.count_succ, Nat.count_zero, Nat.count_zero, Nat.count_zero]
    by_cases hP : 0 % r = t
    · have hS0 : S 0 := hS 0 (Nat.zero_le _) (by rw [h0]; exact hP) (Or.inl rfl)
      have hP' : (0 : ℕ) = t := by simpa using hP
      subst hP'
      simp [hS0]
    · have hP' : ¬ ((0 : ℕ) = t) := by simpa using hP
      simp [hP']
  | succ m ih' =>
    intro hmM
    have ih := ih' (by omega)
    obtain ⟨hle, hlt⟩ := hstep m
    rw [Nat.count_succ S (m + 1), Nat.count_succ (fun i => κ i + 2 ≤ κ (i + 1)) m]
    obtain ⟨d, hd⟩ : ∃ d, κ (m + 1) = κ m + d := ⟨κ (m + 1) - κ m, by omega⟩
    have hdr : d < r := by omega
    obtain ⟨hw1, hw2⟩ := count_window r t (κ m) d hdr
    have e : κ (m + 1) + 1 = κ m + 1 + d := by omega
    rw [e]
    by_cases hj : κ m + 2 ≤ κ (m + 1)
    · simp only [hj, if_true]
      omega
    · simp only [hj, if_false, add_zero]
      by_cases hd0 : d = 0
      · subst hd0
        simp only [add_zero] at *
        omega
      · have hd1 : d = 1 := by omega
        subst hd1
        by_cases hP : κ (m + 1) % r = t
        · have hSm : S (m + 1) := hS (m + 1) hmM hP (Or.inr (by simp; omega))
          simp only [hSm, if_true]
          omega
        · have hne : Nat.count (fun c => c % r = t) (κ m + 1 + 1)
              ≠ Nat.count (fun c => c % r = t) (κ m + 1) + 1 := by
            intro heq
            obtain ⟨c, hc1, hc2, hc3⟩ := hw2 heq
            have : c = κ (m + 1) := by omega
            rw [this] at hc3
            exact hP hc3
          omega

theorem mean_abstract (n r s J : ℕ) (κ : ℕ → ℕ) (hn : 1 ≤ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hs : ¬ r ∣ s) (h : finalB n = n) (h0 : κ 0 = 0)
    (hstep : ∀ i, κ i ≤ κ (i + 1) ∧ κ (i + 1) < κ i + r)
    (hmod : ∀ j, j ≤ J + r → (Classical.choose dseq_ex) n j % r = (2 * j + 1 + s * κ j) % r)
    (hJ : J + r ≤ n - 1) :
    ∃ t, t < r ∧ Nat.count (fun c => c % r = t) (κ J + 1)
      ≤ Nat.count (fun j => ∃ i, i < r ∧ κ (j + i) ≠ κ j) (J + 1)
        + Nat.count (fun i => κ i + 2 ≤ κ (i + 1)) J := by
  obtain ⟨t, ht, hforb⟩ := kappa_bridge n r s κ hn hr hr2 hs h
  refine ⟨t, ht, ?_⟩
  refine targets_le r t κ (fun j => ∃ i, i < r ∧ κ (j + i) ≠ κ j) h0 hstep J ?_ J le_rfl
  intro j hj hjt _
  by_contra hcon
  push_neg at hcon
  refine hforb j (by omega) (fun i hi => ?_) hjt
  rw [hmod (j + i) (by omega), hcon i hi]

lemma dseq_lt (n j : ℕ) : (Classical.choose dseq_ex) n j < (Classical.choose dseq_ex) n (j + 1) := by
  rw [dseq_succ]; omega

lemma dseq_strictMono (n : ℕ) : StrictMono ((Classical.choose dseq_ex) n) :=
  strictMono_nat_of_lt_succ (dseq_lt n)

lemma not_visited (n j D : ℕ) (h1 : (Classical.choose dseq_ex) n j < D) (h2 : D < (Classical.choose dseq_ex) n (j + 1)) (i : ℕ) :
    (Classical.choose dseq_ex) n i ≠ D := by
  intro hi; subst hi
  have a := (dseq_strictMono n).lt_iff_lt.mp h1
  have b := (dseq_strictMono n).lt_iff_lt.mp h2
  omega

lemma dvd_pq {p q g : ℕ} (hp : p.Prime) (hq : q.Prime) (h : g ∣ p * q) :
    g = 1 ∨ g = p ∨ g = q ∨ g = p * q := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp h
  rcases (Nat.dvd_prime hp).mp hy with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hz with rfl | rfl <;> simp

lemma vcount_zero (n m : ℕ) : (Classical.choose vcount_ex) n m 0 = 0 := by
  simp [vcount_def]

lemma vcount_step (n m k : ℕ) :
    (Classical.choose vcount_ex) n m (k + 1) = (Classical.choose vcount_ex) n m k + (if (m ∣ k ∧ ∃ i, (Classical.choose dseq_ex) n i = k) then 1 else 0) := by
  classical
  simp only [vcount_def]
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma vcount_gap (n m j t : ℕ) (ht : (Classical.choose dseq_ex) n j + 1 + t ≤ (Classical.choose dseq_ex) n (j + 1)) :
    (Classical.choose vcount_ex) n m ((Classical.choose dseq_ex) n j + 1 + t) = (Classical.choose vcount_ex) n m ((Classical.choose dseq_ex) n j + 1) := by
  induction t with
  | zero => first | rfl | rw [dseq_zero]
  | succ t ih =>
    rw [show (Classical.choose dseq_ex) n j + 1 + (t + 1) = ((Classical.choose dseq_ex) n j + 1 + t) + 1 by omega, vcount_step,
      ih (by omega), if_neg, Nat.add_zero]
    rintro ⟨_, i, hi⟩
    exact not_visited n j _ (by omega) (by omega) i hi

lemma vcount_succ (n m j : ℕ) :
    (Classical.choose vcount_ex) n m ((Classical.choose dseq_ex) n (j + 1)) = (Classical.choose vcount_ex) n m ((Classical.choose dseq_ex) n j) + (if m ∣ (Classical.choose dseq_ex) n j then 1 else 0) := by
  have h := dseq_lt n j
  have e : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + ((Classical.choose dseq_ex) n (j + 1) - (Classical.choose dseq_ex) n j - 1) := by omega
  rw [e, vcount_gap n m j _ (by omega), vcount_step]
  by_cases hm : m ∣ (Classical.choose dseq_ex) n j
  · rw [if_pos ⟨hm, j, rfl⟩, if_pos hm]
  · rw [if_neg (fun h => hm h.1), if_neg hm]

theorem e_decomp (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) (j : ℕ)
    (hle : (Classical.choose dseq_ex) (p * q) j ≤ p * q) :
    (Classical.choose dseq_ex) (p * q) j = 2 * j + 1 + (p - 1) * (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) j)
      + (q - 1) * (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) j) := by
  have hne : p ≠ q := by omega
  induction j with
  | zero =>
    rw [dseq_zero, vcount_step, vcount_step, vcount_zero, vcount_zero]
    have h0 : ¬ ∃ i, (Classical.choose dseq_ex) (p * q) i = 0 := by
      rintro ⟨i, hi⟩; have := dseq_ge (p * q) i; omega
    rw [if_neg (fun h => h0 h.2), if_neg (fun h => h0 h.2)]
    simp
  | succ j ih =>
    have hlt := dseq_lt (p * q) j
    have ih' := ih (by omega)
    clear ih
    rw [vcount_succ, vcount_succ]
    generalize hA : (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) j) = a at ih' ⊢
    generalize hB : (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) j) = b at ih' ⊢
    rw [dseq_succ]
    have hg := Nat.gcd_dvd_right ((Classical.choose dseq_ex) (p * q) j) (p * q)
    have hgd := Nat.gcd_dvd_left ((Classical.choose dseq_ex) (p * q) j) (p * q)
    obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
    simp only [Nat.add_sub_cancel] at ih' ⊢
    rcases dvd_pq hp hq hg with h | h | h | h
    · have hpd : ¬ (P + 1) ∣ (Classical.choose dseq_ex) ((P + 1) * (Q + 1)) j := by
        intro hd
        have := Nat.dvd_gcd hd (dvd_mul_right (P + 1) (Q + 1))
        rw [h] at this; have := Nat.le_of_dvd one_pos this; have := hp.two_le; omega
      have hqd : ¬ (Q + 1) ∣ (Classical.choose dseq_ex) ((P + 1) * (Q + 1)) j := by
        intro hd
        have := Nat.dvd_gcd hd (dvd_mul_left (Q + 1) (P + 1))
        rw [h] at this; have := Nat.le_of_dvd one_pos this; have := hq.two_le; omega
      rw [h, if_neg hpd, if_neg hqd]; simp only [Nat.add_zero]; omega
    · have hpd : (P + 1) ∣ (Classical.choose dseq_ex) ((P + 1) * (Q + 1)) j := by rw [h] at hgd; exact hgd
      have hqd : ¬ (Q + 1) ∣ (Classical.choose dseq_ex) ((P + 1) * (Q + 1)) j := by
        intro hd
        have := Nat.dvd_gcd hd (dvd_mul_left (Q + 1) (P + 1))
        rw [h] at this; exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp this).symm
      rw [h, if_pos hpd, if_neg hqd]; simp only [Nat.add_zero]
      have : P * (a + 1) = P * a + P := by ring
      omega
    · have hqd : (Q + 1) ∣ (Classical.choose dseq_ex) ((P + 1) * (Q + 1)) j := by rw [h] at hgd; exact hgd
      have hpd : ¬ (P + 1) ∣ (Classical.choose dseq_ex) ((P + 1) * (Q + 1)) j := by
        intro hd
        have := Nat.dvd_gcd hd (dvd_mul_right (P + 1) (Q + 1))
        rw [h] at this; exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp this)
      rw [h, if_neg hpd, if_pos hqd]; simp only [Nat.add_zero]
      have : Q * (b + 1) = Q * b + Q := by ring
      omega
    · rw [h] at hgd
      have := Nat.le_of_dvd (by have := dseq_ge ((P + 1) * (Q + 1)) j; omega) hgd
      omega

lemma count_ge (r t N : ℕ) (hr : 0 < r) (ht : t < r) :
    (N + 1) / r ≤ Nat.count (fun c => c % r = t) (N + 1) := by
  have h := Nat.count_modEq_card (N + 1) hr t
  calc (N + 1) / r ≤ Nat.count (· ≡ t [MOD r]) (N + 1) := by rw [h]; omega
    _ ≤ Nat.count (fun c => c % r = t) (N + 1) :=
      Nat.count_mono_left (fun k _ hk => by
        have h2 : k % r = t % r := hk
        rwa [Nat.mod_eq_of_lt ht] at h2)

theorem targets_le' (r t : ℕ) (κ : ℕ → ℕ) (S : ℕ → Prop) [DecidablePred S] (h0 : κ 0 = 0)
    (M : ℕ) (hstep : ∀ i, i < M → κ i ≤ κ (i + 1) ∧ κ (i + 1) < κ i + r)
    (hS : ∀ i, i ≤ M → κ i % r = t → (i = 0 ∨ κ (i - 1) < κ i) → S i) :
    ∀ m, m ≤ M → Nat.count (fun c => c % r = t) (κ m + 1)
      ≤ Nat.count S (m + 1) + Nat.count (fun i => κ i + 2 ≤ κ (i + 1)) m := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [h0, Nat.count_succ, Nat.count_succ, Nat.count_zero, Nat.count_zero, Nat.count_zero]
    by_cases hP : 0 % r = t
    · have hS0 : S 0 := hS 0 (Nat.zero_le _) (by rw [h0]; exact hP) (Or.inl rfl)
      have hP' : (0 : ℕ) = t := by simpa using hP
      subst hP'
      simp [hS0]
    · have hP' : ¬ ((0 : ℕ) = t) := by simpa using hP
      simp [hP']
  | succ m ih' =>
    intro hmM
    have ih := ih' (by omega)
    obtain ⟨hle, hlt⟩ := hstep m (by omega)
    rw [Nat.count_succ S (m + 1), Nat.count_succ (fun i => κ i + 2 ≤ κ (i + 1)) m]
    obtain ⟨d, hd⟩ : ∃ d, κ (m + 1) = κ m + d := ⟨κ (m + 1) - κ m, by omega⟩
    have hdr : d < r := by omega
    obtain ⟨hw1, hw2⟩ := count_window r t (κ m) d hdr
    have e : κ (m + 1) + 1 = κ m + 1 + d := by omega
    rw [e]
    by_cases hj : κ m + 2 ≤ κ (m + 1)
    · simp only [hj, if_true]
      omega
    · simp only [hj, if_false, add_zero]
      by_cases hd0 : d = 0
      · subst hd0
        simp only [add_zero] at *
        omega
      · have hd1 : d = 1 := by omega
        subst hd1
        by_cases hP : κ (m + 1) % r = t
        · have hSm : S (m + 1) := hS (m + 1) hmM hP (Or.inr (by simp; omega))
          simp only [hSm, if_true]
          omega
        · have hne : Nat.count (fun c => c % r = t) (κ m + 1 + 1)
              ≠ Nat.count (fun c => c % r = t) (κ m + 1) + 1 := by
            intro heq
            obtain ⟨c, hc1, hc2, hc3⟩ := hw2 heq
            have : c = κ (m + 1) := by omega
            rw [this] at hc3
            exact hP hc3
          omega

lemma vcount_start (n m : ℕ) : (Classical.choose vcount_ex) n m ((Classical.choose dseq_ex) n 0) = 0 := by
  rw [dseq_zero, vcount_step, vcount_zero]
  have h0 : ¬ ∃ i, (Classical.choose dseq_ex) n i = 0 := by
    rintro ⟨i, hi⟩; have := dseq_ge n i; omega
  rw [if_neg (fun h => h0 h.2)]

lemma kap_zero (n p q α β : ℕ) : (Classical.choose kap_ex) n p q α β 0 = 0 := by
  simp [kap_def, vcount_start]

lemma kap_succ (n p q α β j : ℕ) : (Classical.choose kap_ex) n p q α β (j + 1) = (Classical.choose kap_ex) n p q α β j
    + (if p ∣ (Classical.choose dseq_ex) n j then α else 0) + (if q ∣ (Classical.choose dseq_ex) n j then β else 0) := by
  simp only [kap_def]
  rw [vcount_succ, vcount_succ]
  split_ifs <;> ring

lemma not_both (p q d : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hd0 : 0 < d)
    (hd : d < p * q) : ¬ (p ∣ d ∧ q ∣ d) := by
  rintro ⟨h1, h2⟩
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hne
  have := Nat.le_of_dvd hd0 (hc.mul_dvd_of_dvd_of_dvd h1 h2)
  omega

lemma gcd_ne_one_iff (p q d : ℕ) (hp : p.Prime) (hq : q.Prime) :
    Nat.gcd d (p * q) ≠ 1 ↔ p ∣ d ∨ q ∣ d := by
  constructor
  · intro h
    have h3 := Nat.gcd_dvd_left d (p * q)
    rcases dvd_pq hp hq (Nat.gcd_dvd_right d (p * q)) with h1 | h1 | h1 | h1
    · exact absurd h1 h
    · left; rw [h1] at h3; exact h3
    · right; rw [h1] at h3; exact h3
    · left; rw [h1] at h3; exact (dvd_mul_right p q).trans h3
  · rintro (h | h) heq
    · have := Nat.dvd_gcd h (dvd_mul_right p q)
      rw [heq] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    · have := Nat.dvd_gcd h (dvd_mul_left q p)
      rw [heq] at this; exact hq.one_lt.ne' (Nat.dvd_one.mp this)

lemma kap_eq_of_gcd (p q α β j : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hg : Nat.gcd ((Classical.choose dseq_ex) (p * q) j) (p * q) = 1) :
    (Classical.choose kap_ex) (p * q) p q α β (j + 1) = (Classical.choose kap_ex) (p * q) p q α β j := by
  have h1 : ¬ (p ∣ (Classical.choose dseq_ex) (p * q) j) := fun h => (gcd_ne_one_iff p q _ hp hq).2 (Or.inl h) hg
  have h2 : ¬ (q ∣ (Classical.choose dseq_ex) (p * q) j) := fun h => (gcd_ne_one_iff p q _ hp hq).2 (Or.inr h) hg
  rw [kap_succ, if_neg h1, if_neg h2]
  simp

lemma kap_step (p q r α β j : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hαr : α < r) (hβr : β < r) (hd : (Classical.choose dseq_ex) (p * q) j < p * q) :
    (Classical.choose kap_ex) (p * q) p q α β j ≤ (Classical.choose kap_ex) (p * q) p q α β (j + 1) ∧
      (Classical.choose kap_ex) (p * q) p q α β (j + 1) < (Classical.choose kap_ex) (p * q) p q α β j + r := by
  have hnb := not_both p q _ hp hq (by omega) (by have := dseq_ge (p * q) j; omega) hd
  rw [kap_succ]
  by_cases h1 : p ∣ (Classical.choose dseq_ex) (p * q) j
  · have h2 : ¬ q ∣ (Classical.choose dseq_ex) (p * q) j := fun h2 => hnb ⟨h1, h2⟩
    rw [if_pos h1, if_neg h2]; omega
  · rw [if_neg h1]
    split_ifs <;> omega

lemma kap_mod (p q r s α β j : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (hα : (s * α) % r = (p - 1) % r) (hβ : (s * β) % r = (q - 1) % r)
    (hle : (Classical.choose dseq_ex) (p * q) j ≤ p * q) :
    (Classical.choose dseq_ex) (p * q) j % r = (2 * j + 1 + s * (Classical.choose kap_ex) (p * q) p q α β j) % r := by
  have h := e_decomp p q hp hq hp2 hpq j hle
  simp only [kap_def]
  generalize (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) j) = P at h ⊢
  generalize (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) j) = Q at h ⊢
  have hα' : p - 1 ≡ s * α [MOD r] := hα.symm
  have hβ' : q - 1 ≡ s * β [MOD r] := hβ.symm
  have h3 : 2 * j + 1 + (p - 1) * P + (q - 1) * Q ≡ 2 * j + 1 + s * α * P + s * β * Q [MOD r] :=
    Nat.ModEq.add (Nat.ModEq.add_left _ (hα'.mul_right P)) (hβ'.mul_right Q)
  have e : 2 * j + 1 + s * α * P + s * β * Q = 2 * j + 1 + s * (α * P + β * Q) := by ring
  rw [e] at h3
  rw [h]
  exact h3

lemma dseq_small (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ∀ k, 2 * k + 1 < p → (Classical.choose dseq_ex) (p * q) k = 2 * k + 1 ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) k) (p * q) = 1 := by
  have cop : ∀ k, 2 * k + 1 < p → Nat.gcd (2 * k + 1) (p * q) = 1 := by
    intro k hk
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).2
        (fun h => by have := Nat.le_of_dvd (by omega) h; omega))
    · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).2
        (fun h => by have := Nat.le_of_dvd (by omega) h; omega))
  intro k
  induction k with
  | zero => intro _; exact ⟨by rw [dseq_zero], by rw [dseq_zero]; exact Nat.gcd_one_left _⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, _⟩ := ih (by omega)
    have e : (Classical.choose dseq_ex) (p * q) (k + 1) = 2 * (k + 1) + 1 := by
      rw [dseq_succ, h1, cop k (by omega)]; ring
    exact ⟨e, by rw [e]; exact cop (k + 1) hk⟩

lemma jumps_le (p q α β J : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hJ : ∀ j, j < J → (Classical.choose dseq_ex) (p * q) j < p * q) :
    ∀ m, m ≤ J → Nat.count (fun i => (Classical.choose kap_ex) (p * q) p q α β i + 2 ≤ (Classical.choose kap_ex) (p * q) p q α β (i + 1)) m
      ≤ (if 2 ≤ α then (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) m) else 0)
        + (if 2 ≤ β then (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) m) else 0) := by
  intro m
  induction m with
  | zero => intro _; simp [vcount_start]
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    have hnb := not_both p q _ hp hq (by omega) (by have := dseq_ge (p * q) m; omega)
      (hJ m (by omega))
    rw [Nat.count_succ, kap_succ (p * q) p q α β m, vcount_succ (p * q) p m,
      vcount_succ (p * q) q m]
    by_cases h1 : p ∣ (Classical.choose dseq_ex) (p * q) m
    · have h2 : ¬ q ∣ (Classical.choose dseq_ex) (p * q) m := fun h2 => hnb ⟨h1, h2⟩
      simp only [if_pos h1, if_neg h2]
      split_ifs at ih' ⊢ <;> omega
    · simp only [if_neg h1]
      split_ifs at ih' ⊢ <;> omega

theorem mean_bound_gen (p q r s α β J : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hr2 : r ≠ 2) (hp2 : p ≠ 2) (hpq : p < q) (h2r : 2 * r ≤ p + 1) (hs : ¬ r ∣ s)
    (hα : (s * α) % r = (p - 1) % r) (hβ : (s * β) % r = (q - 1) % r)
    (hαr : α < r) (hβr : β < r)
    (hJ : (Classical.choose dseq_ex) (p * q) (J + r) < p * q)
    (hclose : Nat.count ((fun j => 1 ≤ j ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j - 1)) (p * q) ≠ 1 ∧ ∃ i, i + 2 ≤ r ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j + i)) (p * q) ≠ 1)) (J + 1) ≤ 2 * (r - 1))
    (hcnt : 2 * (r - 1)
        + (if 2 ≤ α then (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) J) else 0)
        + (if 2 ≤ β then (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) J) else 0)
      < (α * (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) J) + β * (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) J) + 1) / r) :
    finalB (p * q) ≠ p * q := by
  intro h
  have hn1 : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
  have hr0 : 0 < r := hr.pos
  have hmono : ∀ j, j ≤ J + r → (Classical.choose dseq_ex) (p * q) j < p * q := fun j hj =>
    lt_of_le_of_lt ((dseq_strictMono _).monotone hj) hJ
  have hge := dseq_ge (p * q) (J + r)
  obtain ⟨t, ht, hforb⟩ := kappa_bridge (p * q) r s ((Classical.choose kap_ex) (p * q) p q α β) hn1 hr hr2 hs h
  have hS : ∀ i, i ≤ J → (Classical.choose kap_ex) (p * q) p q α β i % r = t →
      (i = 0 ∨ (Classical.choose kap_ex) (p * q) p q α β (i - 1) < (Classical.choose kap_ex) (p * q) p q α β i) → (fun j => 1 ≤ j ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j - 1)) (p * q) ≠ 1 ∧ ∃ i, i + 2 ≤ r ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j + i)) (p * q) ≠ 1) i := by
    intro i hi hit hprev
    have hhit : ∃ k, k + 2 ≤ r ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (i + k)) (p * q) ≠ 1 := by
      by_contra hno
      push_neg at hno
      have hconst : ∀ k, k < r → (Classical.choose kap_ex) (p * q) p q α β (i + k) = (Classical.choose kap_ex) (p * q) p q α β i := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          rw [← add_assoc, kap_eq_of_gcd p q α β (i + k) hp hq (hno k (by omega)), ih (by omega)]
      refine hforb i (by omega) (fun k hk => ?_) hit
      rw [kap_mod p q r s α β (i + k) hp hq hp2 hpq hα hβ (le_of_lt (hmono (i + k) (by omega))),
        hconst k hk]
    obtain ⟨k, hk, hg⟩ := hhit
    rcases hprev with h0 | hlt
    · subst h0
      have := (dseq_small p q hp hq hpq k (by omega)).2
      rw [Nat.zero_add] at hg
      exact absurd this hg
    · have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; simp at hlt
        · exact h0
      refine ⟨hi1, ?_, k, hk, hg⟩
      intro hg1
      have := kap_eq_of_gcd p q α β (i - 1) hp hq hg1
      rw [show i - 1 + 1 = i by omega] at this
      omega
  have h5 := targets_le' r t ((Classical.choose kap_ex) (p * q) p q α β) ((fun j => 1 ≤ j ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j - 1)) (p * q) ≠ 1 ∧ ∃ i, i + 2 ≤ r ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j + i)) (p * q) ≠ 1)) (kap_zero _ _ _ _ _) J
    (fun i hi => kap_step p q r α β i hp hq hpq hαr hβr (hmono i (by omega))) hS J le_rfl
  have h6 := jumps_le p q α β J hp hq hpq (fun j hj => hmono j (by omega)) J le_rfl
  have h7 := count_ge r t ((Classical.choose kap_ex) (p * q) p q α β J) hr0 ht
  have hκJ : (Classical.choose kap_ex) (p * q) p q α β J
      = α * (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) J) + β * (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) J) := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact kap_def _ _ _ _ _ _ | rw [f_def] | simp only [f_def]
  rw [hκJ] at h7 h5
  have h8 := le_trans h7 (le_trans h5 (Nat.add_le_add hclose h6))
  rw [← add_assoc] at h8
  exact absurd hcnt (not_lt.mpr h8)

lemma coprime_of_lt {p b : ℕ} (hp : p.Prime) (hb0 : 0 < b) (hbp : b < p) : Nat.Coprime b p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hb0 hbp)).symm

lemma gcd_plain {p q D : ℕ} (hp : p.Prime) (hq : q.Prime) (h1 : ¬ p ∣ D) (h2 : ¬ q ∣ D) :
    Nat.gcd D (p * q) = 1 := by
  have c1 : Nat.Coprime D p := ((Nat.Prime.coprime_iff_not_dvd hp).2 h1).symm
  have c2 : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).2 h2).symm
  exact Nat.Coprime.mul_right c1 c2

theorem after_q_walk (p q b j : ℕ) (hp : p.Prime) (hq : q.Prime) (hb0 : 0 < b) (hbp : b < p)
    (hj : (Classical.choose dseq_ex) (p * q) j = b * q) :
    ∀ i, 2 * i ≤ q → (∀ k, k < i → ¬ p ∣ b * q + q + 1 + 2 * k) →
      (Classical.choose dseq_ex) (p * q) (j + 1 + i) = b * q + q + 1 + 2 * i := by
  intro i
  induction i with
  | zero =>
    intro _ _
    have hg : Nat.gcd (b * q) (p * q) = q := by
      rw [Nat.gcd_mul_right, (coprime_of_lt hp hb0 hbp), one_mul]
    rw [add_zero, dseq_succ, hj, hg]
    omega
  | succ i ih =>
    intro hlt hno
    have hprev := ih (by omega) (fun k hk => hno k (by omega))
    have hnp : ¬ p ∣ b * q + q + 1 + 2 * i := hno i (by omega)
    have hnq : ¬ q ∣ b * q + q + 1 + 2 * i := by
      intro hd
      have e : b * q + q + 1 + 2 * i = (b + 1) * q + (1 + 2 * i) := by ring
      rw [e] at hd
      have h2 : q ∣ 1 + 2 * i := (Nat.dvd_add_right (Dvd.intro_left (b + 1) rfl)).1 hd
      have := Nat.le_of_dvd (by omega) h2
      omega
    have e2 : j + 1 + (i + 1) = (j + 1 + i) + 1 := by omega
    rw [e2, dseq_succ, hprev, gcd_plain hp hq hnp hnq]
    omega

theorem after_p_walk (p q a j : ℕ) (hp : p.Prime) (hq : q.Prime) (ha0 : 0 < a) (haq : a < q)
    (hj : (Classical.choose dseq_ex) (p * q) j = a * p) :
    ∀ i, 2 * i ≤ p → (∀ k, k < i → ¬ q ∣ a * p + p + 1 + 2 * k) →
      (Classical.choose dseq_ex) (p * q) (j + 1 + i) = a * p + p + 1 + 2 * i := by
  intro i
  induction i with
  | zero =>
    intro _ _
    have hg : Nat.gcd (a * p) (p * q) = p := by
      rw [mul_comm p q, mul_comm a p, mul_comm q p, Nat.gcd_mul_left,
        (coprime_of_lt hq ha0 haq), mul_one]
    rw [add_zero, dseq_succ, hj, hg]
    omega
  | succ i ih =>
    intro hlt hno
    have hprev := ih (by omega) (fun k hk => hno k (by omega))
    have hnq : ¬ q ∣ a * p + p + 1 + 2 * i := hno i (by omega)
    have hnp : ¬ p ∣ a * p + p + 1 + 2 * i := by
      intro hd
      have e : a * p + p + 1 + 2 * i = (a + 1) * p + (1 + 2 * i) := by ring
      rw [e] at hd
      have h2 : p ∣ 1 + 2 * i := (Nat.dvd_add_right (Dvd.intro_left (a + 1) rfl)).1 hd
      have := Nat.le_of_dvd (by omega) h2
      omega
    have e2 : j + 1 + (i + 1) = (j + 1 + i) + 1 := by omega
    rw [e2, dseq_succ, hprev, gcd_plain hp hq hnp hnq]
    omega

lemma cl_n_odd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) :
    (p * q) % 2 = 1 := by
  have h1 : Odd p := hp.odd_of_ne_two hp2
  have h2 : Odd q := hq.odd_of_ne_two (by have := hp.two_le; omega)
  exact Nat.odd_iff.1 (h1.mul h2)

lemma cl_dseq_odd (n : ℕ) (hn : n % 2 = 1) : ∀ j, (Classical.choose dseq_ex) n j % 2 = 1 := by
  intro j
  induction j with
  | zero => first | rfl | rw [dseq_zero]
  | succ j ih =>
    rw [dseq_succ]
    have hg : Nat.gcd ((Classical.choose dseq_ex) n j) n % 2 = 1 := by
      by_contra hc
      have h2 : 2 ∣ Nat.gcd ((Classical.choose dseq_ex) n j) n := by omega
      have h3 : 2 ∣ (Classical.choose dseq_ex) n j := dvd_trans h2 (Nat.gcd_dvd_left _ _)
      omega
    omega

lemma cl_lt_succ (n j : ℕ) : (Classical.choose dseq_ex) n j < (Classical.choose dseq_ex) n (j + 1) := by
  rw [dseq_succ]; omega

lemma cl_strictMono (n : ℕ) : StrictMono ((Classical.choose dseq_ex) n) := strictMono_nat_of_lt_succ (cl_lt_succ n)

lemma cl_hit {p q D : ℕ} (hp : p.Prime) (hq : q.Prime) (h : Nat.gcd D (p * q) ≠ 1) :
    p ∣ D ∨ q ∣ D := by
  by_contra hc
  push_neg at hc
  exact h (gcd_plain hp hq hc.1 hc.2)

lemma cl_res_inj_aux (p q b1 b2 : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hle : b1 ≤ b2) (hb2 : b2 < p) (hm : (q * b1) % (2 * p) = (q * b2) % (2 * p)) : b1 = b2 := by
  obtain ⟨d, rfl⟩ : ∃ d, b2 = b1 + d := ⟨b2 - b1, by omega⟩
  have h : 2 * p ∣ q * (b1 + d) - q * b1 :=
    (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left q hle)).1 hm
  rw [mul_add, Nat.add_sub_cancel_left] at h
  have hpd : p ∣ q * d := dvd_trans (Dvd.intro_left 2 rfl) h
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hpd' : p ∣ d := (Nat.Coprime.dvd_mul_left hcop).1 hpd
  have := Nat.eq_zero_of_dvd_of_lt hpd' (by omega)
  omega

lemma cl_res_inj (p q B1 B2 : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (h1 : q ∣ B1) (h2 : q ∣ B2) (l1 : B1 < p * q) (l2 : B2 < p * q) (o1 : B1 % 2 = 1)
    (o2 : B2 % 2 = 1) (hm : B1 % (2 * p) = B2 % (2 * p)) : B1 = B2 := by
  obtain ⟨b1, rfl⟩ := h1
  obtain ⟨b2, rfl⟩ := h2
  have hb1 : b1 < p := by
    by_contra h; push_neg at h
    have := Nat.mul_le_mul_left q h
    rw [mul_comm q p] at this; omega
  have hb2 : b2 < p := by
    by_contra h; push_neg at h
    have := Nat.mul_le_mul_left q h
    rw [mul_comm q p] at this; omega
  have hne : p ≠ q := by omega
  rcases le_total b1 b2 with h | h
  · rw [cl_res_inj_aux p q b1 b2 hp hq hne h hb2 hm]
  · rw [cl_res_inj_aux p q b2 b1 hp hq hne h hb1 hm.symm]

lemma cl_noq_walk (p q a j1 i0 : ℕ) (hp : p.Prime) (hq : q.Prime) (ha0 : 0 < a) (haq : a < q)
    (hj : (Classical.choose dseq_ex) (p * q) j1 = a * p) (hi0 : 2 * i0 ≤ p)
    (hno : ∀ k, k < i0 → Nat.gcd ((Classical.choose dseq_ex) (p * q) (j1 + 1 + k)) (p * q) = 1) :
    ∀ i, i ≤ i0 → ∀ k, k < i → ¬ q ∣ a * p + p + 1 + 2 * k := by
  intro i
  induction i with
  | zero => intro _ k hk; omega
  | succ i ih =>
    intro hi k hk
    rcases Nat.lt_or_ge k i with h | h
    · exact ih (by omega) k h
    · have hk' : k = i := by omega
      subst hk'
      have hw := after_p_walk p q a j1 hp hq ha0 haq hj k (by omega) (ih (by omega))
      intro hd
      have hg := hno k (by omega)
      rw [hw] at hg
      have h3 : q ∣ Nat.gcd (a * p + p + 1 + 2 * k) (p * q) :=
        Nat.dvd_gcd hd (Dvd.intro_left p rfl)
      rw [hg] at h3
      have := Nat.le_of_dvd one_pos h3
      have := hq.two_le
      omega

lemma cl_nop_walk (p q b j1 i0 : ℕ) (hp : p.Prime) (hq : q.Prime) (hb0 : 0 < b) (hbp : b < p)
    (hj : (Classical.choose dseq_ex) (p * q) j1 = b * q) (hi0 : 2 * i0 ≤ q)
    (hno : ∀ k, k < i0 → Nat.gcd ((Classical.choose dseq_ex) (p * q) (j1 + 1 + k)) (p * q) = 1) :
    ∀ i, i ≤ i0 → ∀ k, k < i → ¬ p ∣ b * q + q + 1 + 2 * k := by
  intro i
  induction i with
  | zero => intro _ k hk; omega
  | succ i ih =>
    intro hi k hk
    rcases Nat.lt_or_ge k i with h | h
    · exact ih (by omega) k h
    · have hk' : k = i := by omega
      subst hk'
      have hw := after_q_walk p q b j1 hp hq hb0 hbp hj k (by omega) (ih (by omega))
      intro hd
      have hg := hno k (by omega)
      rw [hw] at hg
      have h3 : p ∣ Nat.gcd (b * q + q + 1 + 2 * k) (p * q) :=
        Nat.dvd_gcd hd (dvd_mul_right p q)
      rw [hg] at h3
      have := Nat.le_of_dvd one_pos h3
      have := hp.two_le
      omega

lemma cl_caseA (p q a j1 i0 : ℕ) (hp : p.Prime) (hq : q.Prime) (ha0 : 0 < a) (haq : a < q)
    (hj : (Classical.choose dseq_ex) (p * q) j1 = a * p) (hodd : (a * p) % 2 = 1) (h1 : 1 + 2 * i0 < p)
    (hno : ∀ k, k < i0 → Nat.gcd ((Classical.choose dseq_ex) (p * q) (j1 + 1 + k)) (p * q) = 1)
    (hhit : Nat.gcd ((Classical.choose dseq_ex) (p * q) (j1 + 1 + i0)) (p * q) ≠ 1) :
    q ∣ (Classical.choose dseq_ex) (p * q) (j1 + 1 + i0) ∧
      (Classical.choose dseq_ex) (p * q) (j1 + 1 + i0) % (2 * p) = (1 + 2 * i0) % (2 * p) := by
  have hw := after_p_walk p q a j1 hp hq ha0 haq hj i0 (by omega)
    (cl_noq_walk p q a j1 i0 hp hq ha0 haq hj (by omega) hno i0 le_rfl)
  have hnp : ¬ p ∣ (Classical.choose dseq_ex) (p * q) (j1 + 1 + i0) := by
    rw [hw]
    intro hd
    have e : a * p + p + 1 + 2 * i0 = (a + 1) * p + (1 + 2 * i0) := by ring
    rw [e] at hd
    have h2 : p ∣ 1 + 2 * i0 := (Nat.dvd_add_right (Dvd.intro_left (a + 1) rfl)).1 hd
    have := Nat.le_of_dvd (by omega) h2
    omega
  refine ⟨(cl_hit hp hq hhit).resolve_left hnp, ?_⟩
  rw [hw]
  have ha : Odd a := (Nat.odd_mul.1 (Nat.odd_iff.2 hodd)).1
  obtain ⟨m, rfl⟩ := ha
  have e : (2 * m + 1) * p + p + 1 + 2 * i0 = (1 + 2 * i0) + (2 * p) * (m + 1) := by ring
  rw [e, Nat.add_mul_mod_self_left]

lemma cl_caseB (p q b j1 i0 : ℕ) (hp : p.Prime) (hq : q.Prime) (hb0 : 0 < b) (hbp : b < p)
    (hj : (Classical.choose dseq_ex) (p * q) j1 = b * q) (h1 : 1 + 2 * i0 < q)
    (hno : ∀ k, k < i0 → Nat.gcd ((Classical.choose dseq_ex) (p * q) (j1 + 1 + k)) (p * q) = 1)
    (hhit : Nat.gcd ((Classical.choose dseq_ex) (p * q) (j1 + 1 + i0)) (p * q) ≠ 1)
    (hodd : (Classical.choose dseq_ex) (p * q) (j1 + 1 + i0) % 2 = 1) :
    (b * q + (q + 1 + 2 * i0)) % (2 * p) = p % (2 * p) := by
  have hw := after_q_walk p q b j1 hp hq hb0 hbp hj i0 (by omega)
    (cl_nop_walk p q b j1 i0 hp hq hb0 hbp hj (by omega) hno i0 le_rfl)
  have hnq : ¬ q ∣ (Classical.choose dseq_ex) (p * q) (j1 + 1 + i0) := by
    rw [hw]
    intro hd
    have e : b * q + q + 1 + 2 * i0 = (b + 1) * q + (1 + 2 * i0) := by ring
    rw [e] at hd
    have h2 : q ∣ 1 + 2 * i0 := (Nat.dvd_add_right (Dvd.intro_left (b + 1) rfl)).1 hd
    have := Nat.le_of_dvd (by omega) h2
    omega
  have hpd := (cl_hit hp hq hhit).resolve_right hnq
  rw [hw] at hpd hodd
  obtain ⟨t, ht⟩ := hpd
  rw [ht] at hodd
  have htodd : Odd t := (Nat.odd_mul.1 (Nat.odd_iff.2 hodd)).2
  obtain ⟨s, rfl⟩ := htodd
  have e : b * q + (q + 1 + 2 * i0) = p + (2 * p) * s := by
    rw [show b * q + (q + 1 + 2 * i0) = b * q + q + 1 + 2 * i0 by ring, ht]; ring
  rw [e, Nat.add_mul_mod_self_left]

lemma cl_struct (p q r j i0 : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (h2r : 2 * r ≤ p + 1) (hj1 : 1 ≤ j) (hlt : (Classical.choose dseq_ex) (p * q) (j + i0) < p * q)
    (hhit0 : Nat.gcd ((Classical.choose dseq_ex) (p * q) (j - 1)) (p * q) ≠ 1) (hi0 : i0 + 2 ≤ r)
    (hhit : Nat.gcd ((Classical.choose dseq_ex) (p * q) (j + i0)) (p * q) ≠ 1)
    (hno : ∀ k, k < i0 → Nat.gcd ((Classical.choose dseq_ex) (p * q) (j + k)) (p * q) = 1) :
    (p ∣ (Classical.choose dseq_ex) (p * q) (j - 1) → q ∣ (Classical.choose dseq_ex) (p * q) (j + i0) ∧
        (Classical.choose dseq_ex) (p * q) (j + i0) % (2 * p) = (1 + 2 * i0) % (2 * p)) ∧
    (¬ p ∣ (Classical.choose dseq_ex) (p * q) (j - 1) → q ∣ (Classical.choose dseq_ex) (p * q) (j - 1) ∧
        ((Classical.choose dseq_ex) (p * q) (j - 1) + (q + 1 + 2 * i0)) % (2 * p) = p % (2 * p)) := by
  obtain ⟨j1, rfl⟩ : ∃ j1, j = j1 + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hhit0 ⊢
  have hodd := cl_dseq_odd (p * q) (cl_n_odd hp hq hp2 hpq)
  have hlt0 : (Classical.choose dseq_ex) (p * q) j1 < p * q :=
    lt_of_lt_of_le (cl_strictMono (p * q) (by omega : j1 < j1 + 1 + i0)) (le_of_lt hlt)
  have hno' : ∀ k, k < i0 → Nat.gcd ((Classical.choose dseq_ex) (p * q) (j1 + 1 + k)) (p * q) = 1 := hno
  have hp3 := hp.two_le
  refine ⟨fun hA => ?_, fun hB => ?_⟩
  · obtain ⟨a, ha⟩ := hA
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · have := hodd j1; rw [ha, h] at this; simp at this
      · exact h
    have haq : a < q := by
      rw [ha] at hlt0; exact Nat.lt_of_mul_lt_mul_left hlt0
    have hj : (Classical.choose dseq_ex) (p * q) j1 = a * p := by rw [ha, mul_comm]
    have := hodd j1
    rw [hj] at this
    exact cl_caseA p q a j1 i0 hp hq ha0 haq hj this (by omega) hno' hhit
  · have hqd := (cl_hit hp hq hhit0).resolve_left hB
    refine ⟨hqd, ?_⟩
    obtain ⟨b, hb⟩ := hqd
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · have := hodd j1; rw [hb, h] at this; simp at this
      · exact h
    have hbp : b < p := by
      rw [hb, mul_comm p q] at hlt0; exact Nat.lt_of_mul_lt_mul_left hlt0
    have hj : (Classical.choose dseq_ex) (p * q) j1 = b * q := by rw [hb, mul_comm]
    rw [hj]
    exact cl_caseB p q b j1 i0 hp hq hb0 hbp hj (by omega) hno' hhit (hodd _)

theorem close_count (p q r J : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (hr3 : 3 ≤ r) (h2r : 2 * r ≤ p + 1) (hJ : (Classical.choose dseq_ex) (p * q) (J + r) < p * q) :
    Nat.count ((fun j => 1 ≤ j ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j - 1)) (p * q) ≠ 1 ∧ ∃ i, i + 2 ≤ r ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j + i)) (p * q) ≠ 1)) (J + 1) ≤ 2 * (r - 1) := by
  rw [Nat.count_eq_card_filter_range]
  have hodd := cl_dseq_odd (p * q) (cl_n_odd hp hq hp2 hpq)
  have hbd : ∀ k, k < J + r → (Classical.choose dseq_ex) (p * q) k < p * q := fun k hk =>
    lt_trans (cl_strictMono (p * q) hk) hJ
  
  have key : ∀ j, j ∈ (Finset.range (J + 1)).filter ((fun j => 1 ≤ j ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j - 1)) (p * q) ≠ 1 ∧ ∃ i, i + 2 ≤ r ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j + i)) (p * q) ≠ 1)) →
      1 ≤ j ∧ (Classical.choose cl_first_ex) (p * q) r j + 2 ≤ r ∧
      (Classical.choose dseq_ex) (p * q) (j + (Classical.choose cl_first_ex) (p * q) r j) < p * q ∧ (Classical.choose dseq_ex) (p * q) (j - 1) < p * q ∧
      (p ∣ (Classical.choose dseq_ex) (p * q) (j - 1) → q ∣ (Classical.choose dseq_ex) (p * q) (j + (Classical.choose cl_first_ex) (p * q) r j) ∧
        (Classical.choose dseq_ex) (p * q) (j + (Classical.choose cl_first_ex) (p * q) r j) % (2 * p) =
          (1 + 2 * (Classical.choose cl_first_ex) (p * q) r j) % (2 * p)) ∧
      (¬ p ∣ (Classical.choose dseq_ex) (p * q) (j - 1) → q ∣ (Classical.choose dseq_ex) (p * q) (j - 1) ∧
        ((Classical.choose dseq_ex) (p * q) (j - 1) + (q + 1 + 2 * (Classical.choose cl_first_ex) (p * q) r j)) % (2 * p) =
          p % (2 * p)) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjJ, hj1, hh0, hex⟩ := hj
    obtain ⟨s1, s2, s3⟩ := cl_first_spec (p * q) r j hex
    have hlt := hbd (j + (Classical.choose cl_first_ex) (p * q) r j) (by omega)
    refine ⟨hj1, s1, hlt, hbd _ (by omega), ?_⟩
    exact cl_struct p q r j _ hp hq hp2 hpq h2r hj1 hlt hh0 s1 s2 s3
  let f : ℕ → ℕ × ℕ := fun j =>
    (if p ∣ (Classical.choose dseq_ex) (p * q) (j - 1) then 0 else 1, (Classical.choose cl_first_ex) (p * q) r j)
  have hcard : ((Finset.range 2) ×ˢ (Finset.range (r - 1))).card = 2 * (r - 1) := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    have hj' : j ∈ (Finset.range (J + 1)).filter ((fun j => 1 ≤ j ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j - 1)) (p * q) ≠ 1 ∧ ∃ i, i + 2 ≤ r ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j + i)) (p * q) ≠ 1)) := hj
    obtain ⟨_, s1, _⟩ := key j hj'
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨?_, by show (Classical.choose cl_first_ex) (p * q) r j < r - 1; omega⟩
    show (if p ∣ (Classical.choose dseq_ex) (p * q) (j - 1) then 0 else 1) < 2
    split_ifs <;> omega
  · intro j hj j' hj' hf
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := key j hj
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := key j' hj'
    have hc : (if p ∣ (Classical.choose dseq_ex) (p * q) (j - 1) then 0 else 1) =
        (if p ∣ (Classical.choose dseq_ex) (p * q) (j' - 1) then 0 else 1) := congrArg Prod.fst hf
    have hi : (Classical.choose cl_first_ex) (p * q) r j = (Classical.choose cl_first_ex) (p * q) r j' := congrArg Prod.snd hf
    rw [← hi] at b3 b5 b6
    by_cases hA : p ∣ (Classical.choose dseq_ex) (p * q) (j - 1)
    · have hA' : p ∣ (Classical.choose dseq_ex) (p * q) (j' - 1) := by
        by_contra hA'
        rw [if_pos hA, if_neg hA'] at hc
        exact absurd hc (by decide)
      obtain ⟨x1, x2⟩ := a5 hA
      obtain ⟨y1, y2⟩ := b5 hA'
      have he := cl_res_inj p q _ _ hp hq hp2 hpq x1 y1 a3 b3 (hodd _) (hodd _)
        (x2.trans y2.symm)
      have := (cl_strictMono (p * q)).injective he
      omega
    · have hA' : ¬ p ∣ (Classical.choose dseq_ex) (p * q) (j' - 1) := by
        intro hA'
        rw [if_neg hA, if_pos hA'] at hc
        exact absurd hc (by decide)
      obtain ⟨x1, x2⟩ := a6 hA
      obtain ⟨y1, y2⟩ := b6 hA'
      have hm : (Classical.choose dseq_ex) (p * q) (j - 1) % (2 * p) = (Classical.choose dseq_ex) (p * q) (j' - 1) % (2 * p) :=
        Nat.ModEq.add_right_cancel' _ (x2.trans y2.symm)
      have he := cl_res_inj p q _ _ hp hq hp2 hpq x1 y1 a4 b4 (hodd _) (hodd _) hm
      have := (cl_strictMono (p * q)).injective he
      omega

theorem mean_bound_pq (p q r s α β J : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hr2 : r ≠ 2) (hp2 : p ≠ 2) (hpq : p < q) (h2r : 2 * r ≤ p + 1) (hs : ¬ r ∣ s)
    (hα : (s * α) % r = (p - 1) % r) (hβ : (s * β) % r = (q - 1) % r)
    (hαr : α < r) (hβr : β < r)
    (hJ : (Classical.choose dseq_ex) (p * q) (J + r) < p * q)
    (hcnt : 2 * (r - 1)
        + (if 2 ≤ α then (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) J) else 0)
        + (if 2 ≤ β then (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) J) else 0)
      < (α * (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) J) + β * (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) J) + 1) / r) :
    finalB (p * q) ≠ p * q := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  exact mean_bound_gen p q r s α β J hp hq hr hr2 hp2 hpq h2r hs hα hβ hαr hβr hJ
    (close_count p q r J hp hq hp2 hpq hr3 h2r hJ) hcnt

lemma walk_two (n j : ℕ) : ∀ k, (∀ i, i < k → Nat.gcd ((Classical.choose dseq_ex) n (j + i)) n = 1) →
    (Classical.choose dseq_ex) n (j + k) = (Classical.choose dseq_ex) n j + 2 * k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    have e := ih (fun i hi => h i (by omega))
    rw [show j + (k + 1) = (j + k) + 1 by omega, dseq_succ, h k (by omega), e]
    ring

lemma exists_res (p d : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ∃ i, i < p ∧ p ∣ d + 2 * i := by
  have := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
    exact hp2 this
  refine ⟨(-(d : ZMod p) / 2).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  field_simp
  ring

theorem hit_within (p q j : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) :
    ∃ i, i < p ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j + i)) (p * q) ≠ 1 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨i, hi, hdvd⟩ := exists_res p ((Classical.choose dseq_ex) (p * q) j) hp hp2
  have e := walk_two (p * q) j i (fun k hk => hcon k (by omega))
  have := hcon i hi
  rw [e] at this
  exact (gcd_ne_one_iff p q _ hp hq).2 (Or.inl hdvd) this

lemma kap_mono (n p q α β : ℕ) : Monotone ((Classical.choose kap_ex) n p q α β) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [kap_succ]
  omega

lemma kap_hit (p q j : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : Nat.gcd ((Classical.choose dseq_ex) (p * q) j) (p * q) ≠ 1) :
    (Classical.choose kap_ex) (p * q) p q 1 1 j + 1 ≤ (Classical.choose kap_ex) (p * q) p q 1 1 (j + 1) := by
  rw [kap_succ]
  rcases (gcd_ne_one_iff p q _ hp hq).1 h with h1 | h1
  · rw [if_pos h1]; split_ifs <;> omega
  · rw [if_pos h1]; split_ifs <;> omega

lemma kap_blocks (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) :
    ∀ b, b ≤ (Classical.choose kap_ex) (p * q) p q 1 1 (b * p) := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    obtain ⟨i, hi, hhit⟩ := hit_within p q (b * p) hp hq hp2
    have h1 := kap_hit p q _ hp hq hhit
    have h2 := kap_mono (p * q) p q 1 1 (show b * p ≤ b * p + i by omega)
    have h3 := kap_mono (p * q) p q 1 1 (show b * p + i + 1 ≤ (b + 1) * p by rw [Nat.succ_mul]; omega)
    omega

theorem hits_ge (p q J : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (hJ : (Classical.choose dseq_ex) (p * q) J ≤ p * q) :
    J / p ≤ (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) J) + (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) J) := by
  have h1 := kap_blocks p q hp hq hp2 (J / p)
  have h2 := kap_mono (p * q) p q 1 1 (Nat.div_mul_le_self J p)
  simp only [kap_def] at h1 h2
  omega

theorem all_mover_J (p q r J : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hp2 : p ≠ 2) (hpq : p < q) (h2r : 2 * r ≤ p + 1) (hrp : ¬ r ∣ p - 1) (hrq : r ∣ q - p)
    (hJ : (Classical.choose dseq_ex) (p * q) (J + r) < p * q) (hJ2 : p * (r * (2 * r - 1)) ≤ J) :
    finalB (p * q) ≠ p * q := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hp1 := hp.two_le
  obtain ⟨c, hc⟩ := hrq
  have hβ : ((p - 1) * 1) % r = (q - 1) % r := by
    rw [show q - 1 = (p - 1) + r * c by omega, Nat.add_mul_mod_self_left, Nat.mul_one]
  have hle : (Classical.choose dseq_ex) (p * q) J ≤ p * q := by
    have := (dseq_strictMono (p * q)).monotone (show J ≤ J + r by omega)
    omega
  have hH := hits_ge p q J hp hq hp2 hpq hle
  have hdiv : r * (2 * r - 1) ≤ J / p :=
    (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact hJ2)
  refine mean_bound_pq p q r (p - 1) 1 1 J hp hq hr hr2 hp2 hpq h2r hrp (by simp) hβ
    (by omega) (by omega) hJ ?_
  simp only [show ¬ (2 ≤ 1) by omega, if_false, Nat.one_mul, Nat.add_zero]
  generalize (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) J) = P at hH ⊢
  generalize (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) J) = Q at hH ⊢
  have h3 : 2 * r - 1 ≤ (P + Q + 1) / r := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    omega
  omega

lemma rd_card_div (k D : ℕ) (hk : 0 < k) (S : Finset ℕ) (hS : ∀ x ∈ S, x < D)
    (hinj : Set.InjOn (fun x => x / k) S) : k * S.card ≤ D + k := by
  have h1 : S.card ≤ (Finset.range (D / k + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x / k) _ hinj
    intro x hx
    simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_coe, Finset.mem_range]
    have := Nat.div_le_div_right (c := k) (hS x hx).le
    omega
  rw [Finset.card_range] at h1
  have h2 := Nat.mul_div_le D k
  calc k * S.card ≤ k * (D / k + 1) := Nat.mul_le_mul_left _ h1
    _ = k * (D / k) + k := by ring
    _ ≤ D + k := by omega

lemma rd_odd_div (m t : ℕ) (hm : 0 < m) : (m * (2 * t + 1)) / (2 * m) = t := by
  rw [mul_comm 2 m, Nat.mul_div_mul_left _ 2 hm]; omega

lemma rd_odd_form (m x : ℕ) (hx : m ∣ x) (hxo : x % 2 = 1) : ∃ t, x = m * (2 * t + 1) := by
  obtain ⟨a, rfl⟩ := hx
  have ha := (Nat.odd_mul.mp (Nat.odd_iff.mpr hxo)).2
  rw [Nat.odd_iff] at ha
  exact ⟨a / 2, by congr 1; omega⟩

lemma rd_eq_odd (m x y : ℕ) (hm : 0 < m) (hx : m ∣ x) (hy : m ∣ y) (hxo : x % 2 = 1)
    (hyo : y % 2 = 1) (h : x / (2 * m) = y / (2 * m)) : x = y := by
  obtain ⟨a, rfl⟩ := rd_odd_form m x hx hxo
  obtain ⟨b, rfl⟩ := rd_odd_form m y hy hyo
  rw [rd_odd_div m a hm, rd_odd_div m b hm] at h
  rw [h]

lemma rd_far (k x y : ℕ) (hk : 0 < k) (h : x + k ≤ y) : x / k < y / k := by
  have := Nat.div_le_div_right (c := k) h
  rw [Nat.add_div_right x hk] at this
  omega

lemma rd_eq_q (p q x y : ℕ) (hp : 0 < p) (hpq : p < q) (hx : q ∣ x) (hy : q ∣ y)
    (hxo : x % 2 = 1) (hyo : y % 2 = 1) (h : x / (2 * p) = y / (2 * p)) : x = y := by
  obtain ⟨a, rfl⟩ := rd_odd_form q x hx hxo
  obtain ⟨b, rfl⟩ := rd_odd_form q y hy hyo
  rcases lt_trichotomy a b with hab | hab | hab
  · have : q * (2 * a + 1) + 2 * p ≤ q * (2 * b + 1) := by
      have := Nat.mul_le_mul_left q (show 2 * a + 1 + 2 ≤ 2 * b + 1 by omega)
      nlinarith
    have := rd_far (2 * p) _ _ (by omega) this
    omega
  · rw [hab]
  · have : q * (2 * b + 1) + 2 * p ≤ q * (2 * a + 1) := by
      have := Nat.mul_le_mul_left q (show 2 * b + 1 + 2 ≤ 2 * a + 1 by omega)
      nlinarith
    have := rd_far (2 * p) _ _ (by omega) this
    omega

lemma rd_notboth (p q x : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hx0 : 0 < x)
    (hxn : x < p * q) (h1 : p ∣ x) (h2 : q ∣ x) : False := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have := Nat.le_of_dvd hx0 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h1 h2)
  omega

lemma rd_gcd_p (p q x : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h1 : p ∣ x) (h2 : ¬ q ∣ x) : Nat.gcd x (p * q) = p := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  rw [Nat.Coprime.gcd_mul x hcop, Nat.gcd_eq_right h1,
    Nat.Coprime.gcd_eq_one ((hq.coprime_iff_not_dvd.mpr h2).symm), mul_one]

lemma rd_gcd_q (p q x : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h1 : ¬ p ∣ x) (h2 : q ∣ x) : Nat.gcd x (p * q) = q := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  rw [Nat.Coprime.gcd_mul x hcop, Nat.gcd_eq_right h2,
    Nat.Coprime.gcd_eq_one ((hp.coprime_iff_not_dvd.mpr h1).symm), one_mul]

lemma rd_mixed (p q i k : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (hpx : p ∣ (Classical.choose dseq_ex) (p * q) i) (hqy : q ∣ (Classical.choose dseq_ex) (p * q) k)
    (hx : (Classical.choose dseq_ex) (p * q) i < p * q) (hy : (Classical.choose dseq_ex) (p * q) k < p * q)
    (hdiv : (Classical.choose dseq_ex) (p * q) i / (2 * p) = (Classical.choose dseq_ex) (p * q) k / (2 * p)) : False := by
  have hne : p ≠ q := by omega
  have hodd := cl_dseq_odd (p * q) (cl_n_odd hp hq hp2 hpq)
  have hx0 := dseq_ge (p * q) i
  have hy0 := dseq_ge (p * q) k
  have hqx : ¬ q ∣ (Classical.choose dseq_ex) (p * q) i := fun h => rd_notboth p q _ hp hq hne (by omega) hx hpx h
  have hpy : ¬ p ∣ (Classical.choose dseq_ex) (p * q) k := fun h => rd_notboth p q _ hp hq hne (by omega) hy h hqy
  have hsx : (Classical.choose dseq_ex) (p * q) (i + 1) = (Classical.choose dseq_ex) (p * q) i + 1 + p := by
    rw [dseq_succ, rd_gcd_p p q _ hp hq hne hpx hqx]
  have hsy : (Classical.choose dseq_ex) (p * q) (k + 1) = (Classical.choose dseq_ex) (p * q) k + 1 + q := by
    rw [dseq_succ, rd_gcd_q p q _ hp hq hne hpy hqy]
  obtain ⟨t, ht⟩ := rd_odd_form p _ hpx (hodd i)
  have hxt : (Classical.choose dseq_ex) (p * q) i / (2 * p) = t := by rw [ht]; exact rd_odd_div p t hp.pos
  have h1 := Nat.div_add_mod ((Classical.choose dseq_ex) (p * q) k) (2 * p)
  have h2 := Nat.mod_lt ((Classical.choose dseq_ex) (p * q) k) (show 0 < 2 * p by have := hp.pos; omega)
  rw [← hdiv, hxt] at h1
  have hx' : (Classical.choose dseq_ex) (p * q) i = 2 * p * t + p := by rw [ht]; ring
  generalize 2 * p * t = M at h1 hx'
  rcases lt_trichotomy ((Classical.choose dseq_ex) (p * q) i) ((Classical.choose dseq_ex) (p * q) k) with hlt | heq | hgt
  · exact not_visited (p * q) i ((Classical.choose dseq_ex) (p * q) k) hlt (by omega) k rfl
  · exact hqx (heq ▸ hqy)
  · exact not_visited (p * q) k ((Classical.choose dseq_ex) (p * q) i) hgt (by omega) i rfl

theorem hits_le (p q J : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (hJ : (Classical.choose dseq_ex) (p * q) J ≤ p * q) :
    2 * p * ((Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) J) + (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) J))
      ≤ (Classical.choose dseq_ex) (p * q) J + 2 * p := by
  have hne : p ≠ q := by omega
  have hodd := cl_dseq_odd (p * q) (cl_n_odd hp hq hp2 hpq)
  simp only [vcount_def]
  set D := (Classical.choose dseq_ex) (p * q) J with hD
  set A := (Finset.range D).filter (fun x => p ∣ x ∧ ∃ i, (Classical.choose dseq_ex) (p * q) i = x) with hA
  set B := (Finset.range D).filter (fun x => q ∣ x ∧ ∃ i, (Classical.choose dseq_ex) (p * q) i = x) with hB
  have hinter : (A ∩ B).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [hA, hB, Finset.mem_inter, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨⟨hxD, hpx, i, rfl⟩, ⟨_, hqx, _⟩⟩ := hx
    exact rd_notboth p q _ hp hq hne (by have := dseq_ge (p * q) i; omega) (by omega) hpx hqx
  have hu := Finset.card_union_add_card_inter A B
  rw [hinter, Nat.add_zero] at hu
  rw [← hu]
  apply rd_card_div (2 * p) D (by have := hp.pos; omega)
  · intro x hx
    simp only [hA, hB, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with h | h <;> exact h.1
  · intro x hx y hy hxy
    simp only [hA, hB, Finset.coe_union, Finset.coe_filter, Set.mem_union, Set.mem_setOf_eq,
      Finset.mem_range] at hx hy
    simp only at hxy
    rcases hx with ⟨hxD, hpx, i, rfl⟩ | ⟨hxD, hqx, i, rfl⟩ <;>
      rcases hy with ⟨hyD, hpy, k, rfl⟩ | ⟨hyD, hqy, k, rfl⟩
    · exact rd_eq_odd p _ _ hp.pos hpx hpy (hodd i) (hodd k) hxy
    · exact (rd_mixed p q i k hp hq hp2 hpq hpx hqy (by omega) (by omega) hxy).elim
    · exact (rd_mixed p q k i hp hq hp2 hpq hpy hqx (by omega) (by omega) hxy.symm).elim
    · exact rd_eq_q p q _ _ hp.pos hpq hqx hqy (hodd i) (hodd k) hxy

lemma qhits_le (p q J : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) :
    2 * q * (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) J) ≤ (Classical.choose dseq_ex) (p * q) J + 2 * q := by
  have hodd := cl_dseq_odd (p * q) (cl_n_odd hp hq hp2 hpq)
  simp only [vcount_def]
  apply rd_card_div (2 * q) _ (by have := hq.pos; omega)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    exact hx.1
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range] at hx hy
    obtain ⟨_, hqx, i, rfl⟩ := hx
    obtain ⟨_, hqy, k, rfl⟩ := hy
    exact rd_eq_odd q _ _ hq.pos hqx hqy (hodd i) (hodd k) hxy

theorem dseq_upper (p q J : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (hJ : (Classical.choose dseq_ex) (p * q) J ≤ p * q) :
    p * (Classical.choose dseq_ex) (p * q) J ≤ 2 * q * (2 * J + 1 + 6 * p + q) := by
  have he := e_decomp p q hp hq hp2 hpq J hJ
  have h1 := hits_le p q J hp hq hp2 hpq hJ
  have h2 := qhits_le p q J hp hq hp2 hpq
  generalize (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) J) = P at he h1 h2
  generalize (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) J) = Q at he h1 h2
  generalize (Classical.choose dseq_ex) (p * q) J = D at he h1 h2 ⊢
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, q = a + 1 + c := ⟨q - (a + 1), by omega⟩
  have e1 : a + 1 - 1 = a := by omega
  have e2 : a + 1 + c - 1 = a + c := by omega
  rw [e1, e2] at he
  have k1 := Nat.mul_le_mul_left ((a + 1 + c) * a) h1
  have k2 := Nat.mul_le_mul_left ((a + 1) * c) h2
  have k0 : 2 * (a + 1) * (a + 1 + c) * D
      = 2 * (a + 1) * (a + 1 + c) * (2 * J + 1 + a * P + (a + c) * Q) :=
    congrArg _ he
  have k3 : (a + 1 + c + (a + 1) ^ 2) * D
      ≤ (a + 1) * (2 * (a + 1 + c) * (2 * J + (a + 1 + c))) := by
    nlinarith [k0, k1, k2]
  have k4 : (a + 1 + c + (a + 1) ^ 2) * ((a + 1) * D)
      ≤ (a + 1 + c + (a + 1) ^ 2) * (2 * (a + 1 + c) * (2 * J + (a + 1 + c))) := by
    have m1 := Nat.mul_le_mul_left (a + 1) k3
    have m2 : (a + 1) * ((a + 1) * (2 * (a + 1 + c) * (2 * J + (a + 1 + c))))
        ≤ (a + 1 + c + (a + 1) ^ 2) * (2 * (a + 1 + c) * (2 * J + (a + 1 + c))) := by
      rw [← mul_assoc, ← pow_two]
      exact Nat.mul_le_mul_right _ (by omega)
    calc (a + 1 + c + (a + 1) ^ 2) * ((a + 1) * D)
        = (a + 1) * ((a + 1 + c + (a + 1) ^ 2) * D) := by ring
      _ ≤ _ := m1.trans m2
  have k5 := Nat.le_of_mul_le_mul_left k4 (by positivity)
  have k6 : 2 * (a + 1 + c) * (2 * J + (a + 1 + c))
      ≤ 2 * (a + 1 + c) * (2 * J + 1 + 6 * (a + 1) + (a + 1 + c)) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem rd_step_le (n : ℕ) (hodd : n % 2 = 1) (j : ℕ) (hlt : (Classical.choose dseq_ex) n j < n) :
    (Classical.choose dseq_ex) n (j + 1) ≤ n := by
  have he : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact kap_def _ _ _ _ _ _ | rw [f_def] | simp only [f_def]
  have hd := cl_dseq_odd n hodd j
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd ((Classical.choose dseq_ex) n j) n := ⟨_, rfl⟩
  rw [← hg] at he
  have hgo : g % 2 = 1 := by
    obtain ⟨c, hc⟩ : g ∣ n := by rw [hg]; exact Nat.gcd_dvd_right _ _
    rcases Nat.even_or_odd g with ⟨a, ha⟩ | ⟨a, ha⟩
    · exfalso
      rw [ha] at hc
      have : n = 2 * (a * c) := by rw [hc]; ring
      omega
    · omega
  have hgd : g ∣ n - (Classical.choose dseq_ex) n j := by
    rw [hg]; exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have h2d : 2 ∣ n - (Classical.choose dseq_ex) n j := by omega
  have hcop : Nat.Coprime 2 g := by
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_comm]
    rw [Nat.gcd_rec]
    have : g % 2 = 1 := hgo
    rw [this]; simp
  have h2g : 2 * g ∣ n - (Classical.choose dseq_ex) n j := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2d hgd
  have := Nat.le_of_dvd (by omega) h2g
  omega

theorem rd_visits_n (n : ℕ) (hodd : n % 2 = 1) : ∃ J0, (Classical.choose dseq_ex) n J0 = n := by
  by_contra hne
  push_neg at hne
  have key : ∀ j, (Classical.choose dseq_ex) n j < n := by
    intro j
    induction j with
    | zero =>
      have h0 : (Classical.choose dseq_ex) n 0 = 1 := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact kap_def _ _ _ _ _ _ | rw [f_def] | simp only [f_def]
      have := hne 0
      omega
    | succ j ih =>
      have := rd_step_le n hodd j ih
      have := hne (j + 1)
      omega
  have h1 := key n
  have h2 := dseq_ge n n
  omega

theorem below_n (p q J : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (h : 2 * (2 * J + 1 + 6 * p + q) < p * p) : (Classical.choose dseq_ex) (p * q) J < p * q := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨J0, hJ0⟩ := rd_visits_n (p * q) (cl_n_odd hp hq hp2 hpq)
  have hle : J0 ≤ J := by
    by_contra hc
    have := dseq_strictMono (p * q) (show J < J0 by omega)
    omega
  have hu := dseq_upper p q J0 hp hq hp2 hpq (by omega)
  rw [hJ0] at hu
  have h3 : 2 * q * (2 * J0 + 1 + 6 * p + q) ≤ 2 * q * (2 * J + 1 + 6 * p + q) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : q * (2 * (2 * J + 1 + 6 * p + q)) < q * (p * p) :=
    Nat.mul_lt_mul_of_pos_left h hq.pos
  have e1 : p * (p * q) = q * (p * p) := by ring
  have e2 : 2 * q * (2 * J + 1 + 6 * p + q) = q * (2 * (2 * J + 1 + 6 * p + q)) := by ring
  omega

theorem all_mover_closed (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hp2 : p ≠ 2) (hpq : p < q) (hrp : ¬ r ∣ p - 1) (hrq : r ∣ q - p)
    (h : 2 * (2 * (p * (r * (2 * r - 1)) + r) + 1 + 6 * p + q) < p * p) :
    finalB (p * q) ≠ p * q := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hm : 5 ≤ 2 * r - 1 := by omega
  have h5 : r * 5 ≤ r * (2 * r - 1) := Nat.mul_le_mul_left r hm
  have h6 : p * (r * 5) ≤ p * (r * (2 * r - 1)) := Nat.mul_le_mul_left p h5
  have h7 : p * (r * 5) = 5 * (p * r) := by ring
  have h8 : 20 * (p * r) < p * p := by omega
  have h2r : 2 * r ≤ p + 1 := by
    by_contra hc
    have h9 : p ≤ 20 * r := by omega
    have h10 : p * p ≤ p * (20 * r) := Nat.mul_le_mul_left p h9
    have h11 : p * (20 * r) = 20 * (p * r) := by ring
    omega
  exact all_mover_J p q r (p * (r * (2 * r - 1))) hp hq hr hr2 hp2 hpq h2r hrp hrq
    (below_n p q _ hp hq hp2 hpq h) le_rfl

theorem qfix_J (p q r J : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hp2 : p ≠ 2) (hpq : p < q) (h2r : 2 * r ≤ p + 1) (hrp : ¬ r ∣ p - 1) (hrq : r ∣ q - 1)
    (hJ : (Classical.choose dseq_ex) (p * q) (J + r) < p * q)
    (hcnt : r * (2 * r - 1) ≤ (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) J) + 1) :
    finalB (p * q) ≠ p * q := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  obtain ⟨c, hc⟩ := hrq
  have hβ : ((p - 1) * 0) % r = (q - 1) % r := by
    rw [hc, Nat.mul_zero, Nat.mul_mod_right, Nat.zero_mod]
  refine mean_bound_pq p q r (p - 1) 1 0 J hp hq hr hr2 hp2 hpq h2r hrp (by simp) hβ
    (by omega) (by omega) hJ ?_
  simp only [show ¬ (2 ≤ 1) by omega, show ¬ (2 ≤ 0) by omega, if_false, Nat.one_mul,
    Nat.zero_mul, Nat.add_zero]
  generalize (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) J) = P at hcnt ⊢
  have h3 : 2 * r - 1 ≤ (P + 1) / r := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact hcnt
  omega

theorem pfix_J (p q r J : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hp2 : p ≠ 2) (hpq : p < q) (h2r : 2 * r ≤ p + 1) (hrq : ¬ r ∣ q - 1) (hrp : r ∣ p - 1)
    (hJ : (Classical.choose dseq_ex) (p * q) (J + r) < p * q)
    (hcnt : r * (2 * r - 1) ≤ (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) J) + 1) :
    finalB (p * q) ≠ p * q := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  obtain ⟨c, hc⟩ := hrp
  have hα : ((q - 1) * 0) % r = (p - 1) % r := by
    rw [hc, Nat.mul_zero, Nat.mul_mod_right, Nat.zero_mod]
  refine mean_bound_pq p q r (q - 1) 0 1 J hp hq hr hr2 hp2 hpq h2r hrq hα (by simp)
    (by omega) (by omega) hJ ?_
  simp only [show ¬ (2 ≤ 1) by omega, show ¬ (2 ≤ 0) by omega, if_false, Nat.one_mul,
    Nat.zero_mul, Nat.add_zero, Nat.zero_add]
  generalize (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) J) = Q at hcnt ⊢
  have h3 : 2 * r - 1 ≤ (Q + 1) / r := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact hcnt
  omega

theorem qfix_it (p q r J : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hp2 : p ≠ 2) (hpq : p < q) (h2r : 2 * r ≤ p + 1) (hrp : ¬ r ∣ p - 1) (hrq : r ∣ q - 1)
    (hJ : (fun d => d + 1 + Nat.gcd d (p * q))^[J + r] 1 < p * q)
    (hcnt : r * (2 * r - 1) ≤ ((Finset.range ((fun d => d + 1 + Nat.gcd d (p * q))^[J] 1)).filter
      (fun x => p ∣ x ∧ ∃ i, (fun d => d + 1 + Nat.gcd d (p * q))^[i] 1 = x)).card + 1) :
    finalB (p * q) ≠ p * q := by
  refine qfix_J p q r J hp hq hr hr2 hp2 hpq h2r hrp hrq ?_ ?_
  · rw [dseq_iter]; exact hJ
  · rw [vcount_def]; simp only [dseq_iter]; exact hcnt

theorem pfix_it (p q r J : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hp2 : p ≠ 2) (hpq : p < q) (h2r : 2 * r ≤ p + 1) (hrq : ¬ r ∣ q - 1) (hrp : r ∣ p - 1)
    (hJ : (fun d => d + 1 + Nat.gcd d (p * q))^[J + r] 1 < p * q)
    (hcnt : r * (2 * r - 1) ≤ ((Finset.range ((fun d => d + 1 + Nat.gcd d (p * q))^[J] 1)).filter
      (fun x => q ∣ x ∧ ∃ i, (fun d => d + 1 + Nat.gcd d (p * q))^[i] 1 = x)).card + 1) :
    finalB (p * q) ≠ p * q := by
  refine pfix_J p q r J hp hq hr hr2 hp2 hpq h2r hrq hrp ?_ ?_
  · rw [dseq_iter]; exact hJ
  · rw [vcount_def]; simp only [dseq_iter]; exact hcnt

theorem amax_ex : ∃ A : ℕ → ℕ → ℕ → ℕ → ℕ, ∀ n p q, A n p q 0 = 0 ∧ ∀ i, A n p q (i + 1) =
    max (A n p q i) (Classical.choose vcount_ex n p (Classical.choose dseq_ex n (i + 1))
                      - Classical.choose vcount_ex n q (Classical.choose dseq_ex n (i + 1))) :=
  ⟨fun n p q i => Nat.rec 0 (fun i a => max a (Classical.choose vcount_ex n p (Classical.choose dseq_ex n (i + 1))
      - Classical.choose vcount_ex n q (Classical.choose dseq_ex n (i + 1)))) i,
    fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

lemma amax_zero (n p q : ℕ) : Classical.choose amax_ex n p q 0 = 0 :=
  (Classical.choose_spec amax_ex n p q).1

lemma amax_succ (n p q i : ℕ) : Classical.choose amax_ex n p q (i + 1) =
    max (Classical.choose amax_ex n p q i) (Classical.choose vcount_ex n p (Classical.choose dseq_ex n (i + 1))
      - Classical.choose vcount_ex n q (Classical.choose dseq_ex n (i + 1))) :=
  (Classical.choose_spec amax_ex n p q).2 i

lemma amax_ge (n p q i : ℕ) :
    (Classical.choose vcount_ex) n p ((Classical.choose dseq_ex) n i) - (Classical.choose vcount_ex) n q ((Classical.choose dseq_ex) n i) ≤ (Classical.choose amax_ex) n p q i := by
  cases i with
  | zero => simp [vcount_start, amax_zero]
  | succ i => rw [amax_succ]; exact le_max_right _ _

lemma amax_step (n p q i : ℕ) :
    (Classical.choose amax_ex) n p q i ≤ (Classical.choose amax_ex) n p q (i + 1) ∧ (Classical.choose amax_ex) n p q (i + 1) ≤ (Classical.choose amax_ex) n p q i + 1 := by
  have h1 := amax_ge n p q i
  have hp := vcount_succ n p i
  have hq := vcount_succ n q i
  rw [amax_succ, max_def]
  split_ifs at hp hq ⊢ <;> omega

lemma amax_eq_of_gcd (p q i : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hg : Nat.gcd ((Classical.choose dseq_ex) (p * q) i) (p * q) = 1) :
    (Classical.choose amax_ex) (p * q) p q (i + 1) = (Classical.choose amax_ex) (p * q) p q i := by
  have h1 : ¬ (p ∣ (Classical.choose dseq_ex) (p * q) i) := fun h => (gcd_ne_one_iff p q _ hp hq).2 (Or.inl h) hg
  have h2 : ¬ (q ∣ (Classical.choose dseq_ex) (p * q) i) := fun h => (gcd_ne_one_iff p q _ hp hq).2 (Or.inr h) hg
  have h3 := amax_ge (p * q) p q i
  rw [amax_succ, vcount_succ, vcount_succ, if_neg h1, if_neg h2, max_def]
  split_ifs <;> omega

lemma amax_new (n p q i : ℕ) (h : i = 0 ∨ (Classical.choose amax_ex) n p q (i - 1) < (Classical.choose amax_ex) n p q i) :
    (Classical.choose vcount_ex) n q ((Classical.choose dseq_ex) n i) ≤ (Classical.choose vcount_ex) n p ((Classical.choose dseq_ex) n i) ∧
      (Classical.choose amax_ex) n p q i = (Classical.choose vcount_ex) n p ((Classical.choose dseq_ex) n i) - (Classical.choose vcount_ex) n q ((Classical.choose dseq_ex) n i) := by
  cases i with
  | zero => simp [vcount_start, amax_zero]
  | succ k =>
    rcases h with h | h
    · omega
    · simp only [Nat.add_sub_cancel] at h
      rw [amax_succ, max_def] at h ⊢
      split_ifs at h ⊢ with hc <;> omega


theorem anti_mover_J (p q r J : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hp2 : p ≠ 2) (hpq : p < q) (h2r : 2 * r ≤ p + 1) (hrp : ¬ r ∣ p - 1) (hrs : r ∣ p + q - 2)
    (hJ : (Classical.choose dseq_ex) (p * q) (J + r) < p * q)
    (hcnt : (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) J) + r * (2 * r - 1)
              ≤ (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) J)) :
    finalB (p * q) ≠ p * q := by
  intro h
  have hn1 : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
  have hr0 : 0 < r := hr.pos
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hmono : ∀ j, j ≤ J + r → (Classical.choose dseq_ex) (p * q) j < p * q := fun j hj =>
    lt_of_le_of_lt ((dseq_strictMono _).monotone hj) hJ
  have hge := dseq_ge (p * q) (J + r)
  have hα : ((p - 1) * 1) % r = (p - 1) % r := by rw [mul_one]
  have hβ : ((p - 1) * (r - 1)) % r = (q - 1) % r := by
    have e1 : (p - 1) * (r - 1) = (p - 1) * r - (p - 1) := Nat.mul_sub_one _ _
    have e2 : p - 1 ≤ (p - 1) * r := Nat.le_mul_of_pos_right _ hr0
    have h1 : (p - 1) * (r - 1) + (p - 1) ≡ 0 [MOD r] :=
      Nat.modEq_zero_iff_dvd.2 ⟨p - 1, by rw [e1, Nat.sub_add_cancel e2, mul_comm]⟩
    have h2 : (q - 1) + (p - 1) ≡ 0 [MOD r] :=
      Nat.modEq_zero_iff_dvd.2 (by rw [show q - 1 + (p - 1) = p + q - 2 by omega]; exact hrs)
    exact Nat.ModEq.add_right_cancel' (p - 1) (h1.trans h2.symm)
  obtain ⟨t, ht, hforb⟩ :=
    kappa_bridge (p * q) r (p - 1) ((Classical.choose kap_ex) (p * q) p q 1 (r - 1)) hn1 hr hr2 hrp h
  have hkapA : ∀ i, (i = 0 ∨ (Classical.choose amax_ex) (p * q) p q (i - 1) < (Classical.choose amax_ex) (p * q) p q i) →
      (Classical.choose kap_ex) (p * q) p q 1 (r - 1) i % r = (Classical.choose amax_ex) (p * q) p q i % r := by
    intro i hi
    obtain ⟨hQP, hA⟩ := amax_new (p * q) p q i hi
    simp only [kap_def]
    generalize (Classical.choose vcount_ex) (p * q) p ((Classical.choose dseq_ex) (p * q) i) = P at hQP hA ⊢
    generalize (Classical.choose vcount_ex) (p * q) q ((Classical.choose dseq_ex) (p * q) i) = Q at hQP hA ⊢
    have e1 : (r - 1) * Q = r * Q - Q := Nat.sub_one_mul _ _
    have e2 : Q ≤ r * Q := Nat.le_mul_of_pos_left _ hr0
    have e3 : 1 * P + (r - 1) * Q = (Classical.choose amax_ex) (p * q) p q i + r * Q := by omega
    rw [e3, Nat.add_mul_mod_self_left]
  have hS : ∀ i, i ≤ J → (Classical.choose amax_ex) (p * q) p q i % r = t →
      (i = 0 ∨ (Classical.choose amax_ex) (p * q) p q (i - 1) < (Classical.choose amax_ex) (p * q) p q i) → (fun j => 1 ≤ j ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j - 1)) (p * q) ≠ 1 ∧ ∃ i, i + 2 ≤ r ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j + i)) (p * q) ≠ 1) i := by
    intro i hi hit hprev
    have hit' := (hkapA i hprev).trans hit
    have hhit : ∃ k, k + 2 ≤ r ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (i + k)) (p * q) ≠ 1 := by
      by_contra hno
      push_neg at hno
      have hconst : ∀ k, k < r →
          (Classical.choose kap_ex) (p * q) p q 1 (r - 1) (i + k) = (Classical.choose kap_ex) (p * q) p q 1 (r - 1) i := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          rw [← add_assoc, kap_eq_of_gcd p q 1 (r - 1) (i + k) hp hq (hno k (by omega)),
            ih (by omega)]
      refine hforb i (by omega) (fun k hk => ?_) hit'
      rw [kap_mod p q r (p - 1) 1 (r - 1) (i + k) hp hq hp2 hpq hα hβ
        (le_of_lt (hmono (i + k) (by omega))), hconst k hk]
    obtain ⟨k, hk, hg⟩ := hhit
    rcases hprev with h0 | hlt
    · subst h0
      have := (dseq_small p q hp hq hpq k (by omega)).2
      rw [Nat.zero_add] at hg
      exact absurd this hg
    · have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; simp at hlt
        · exact h0
      refine ⟨hi1, ?_, k, hk, hg⟩
      intro hg1
      have := amax_eq_of_gcd p q (i - 1) hp hq hg1
      rw [show i - 1 + 1 = i by omega] at this
      omega
  have hstep : ∀ i, i < J → (Classical.choose amax_ex) (p * q) p q i ≤ (Classical.choose amax_ex) (p * q) p q (i + 1) ∧
      (Classical.choose amax_ex) (p * q) p q (i + 1) < (Classical.choose amax_ex) (p * q) p q i + r := by
    intro i _
    have := amax_step (p * q) p q i
    omega
  have h5 := targets_le' r t ((Classical.choose amax_ex) (p * q) p q) ((fun j => 1 ≤ j ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j - 1)) (p * q) ≠ 1 ∧ ∃ i, i + 2 ≤ r ∧ Nat.gcd ((Classical.choose dseq_ex) (p * q) (j + i)) (p * q) ≠ 1)) (amax_zero _ _ _) J
    hstep hS J le_rfl
  have hjump : ∀ m, Nat.count (fun i => (Classical.choose amax_ex) (p * q) p q i + 2 ≤ (Classical.choose amax_ex) (p * q) p q (i + 1)) m
      = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have := amax_step (p * q) p q m
      rw [if_neg (by omega)]
  rw [hjump J] at h5
  have h7 := count_ge r t ((Classical.choose amax_ex) (p * q) p q J) hr0 ht
  have hclose := close_count p q r J hp hq hp2 hpq hr3 h2r hJ
  have hAJ := amax_ge (p * q) p q J
  have hdiv : 2 * r - 1 ≤ ((Classical.choose amax_ex) (p * q) p q J + 1) / r := by
    rw [Nat.le_div_iff_mul_le hr0, mul_comm]
    omega
  omega

lemma anti_dseq_iter (n i : ℕ) :
    Classical.choose dseq_ex n i = (fun d => d + 1 + Nat.gcd d n)^[i] 1 := by
  induction i with
  | zero => rw [dseq_zero]; rfl
  | succ i ih => rw [dseq_succ, ih, Function.iterate_succ_apply']

theorem anti_it (p q r J : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hp2 : p ≠ 2) (hpq : p < q) (h2r : 2 * r ≤ p + 1) (hrp : ¬ r ∣ p - 1) (hrs : r ∣ p + q - 2)
    (hJ : (fun d => d + 1 + Nat.gcd d (p * q))^[J + r] 1 < p * q)
    (hcnt : ((Finset.range ((fun d => d + 1 + Nat.gcd d (p * q))^[J] 1)).filter
          (fun x => q ∣ x ∧ ∃ i, (fun d => d + 1 + Nat.gcd d (p * q))^[i] 1 = x)).card + r * (2 * r - 1)
        ≤ ((Finset.range ((fun d => d + 1 + Nat.gcd d (p * q))^[J] 1)).filter
          (fun x => p ∣ x ∧ ∃ i, (fun d => d + 1 + Nat.gcd d (p * q))^[i] 1 = x)).card) :
    finalB (p * q) ≠ p * q := by
  refine anti_mover_J p q r J hp hq hr hr2 hp2 hpq h2r hrp hrs (by rw [anti_dseq_iter]; exact hJ) ?_
  simp only [vcount_def, anti_dseq_iter]
  convert hcnt


theorem dseq_shift (n J0 : ℕ) (h : Classical.choose dseq_ex n J0 = n) :
    ∀ i, Classical.choose dseq_ex n (J0 + 1 + i) = 2 * n + Classical.choose dseq_ex n i := by
  intro i
  induction i with
  | zero =>
    have he := dseq_succ n J0
    rw [h, Nat.gcd_self] at he
    rw [Nat.add_zero, he, dseq_zero]
    ring
  | succ i ih =>
    have he := dseq_succ n (J0 + 1 + i)
    have he2 := dseq_succ n i
    rw [show J0 + 1 + i + 1 = J0 + 1 + (i + 1) by ring, ih] at he
    have hg : Nat.gcd (2 * n + Classical.choose dseq_ex n i) n =
        Nat.gcd (Classical.choose dseq_ex n i) n := by
      rw [show 2 * n + Classical.choose dseq_ex n i = Classical.choose dseq_ex n i + n * 2 by ring,
        Nat.gcd_add_mul_left_left]
    rw [hg] at he
    omega

theorem dseq_shift_k (n J0 : ℕ) (h : Classical.choose dseq_ex n J0 = n) :
    ∀ k i, Classical.choose dseq_ex n (k * (J0 + 1) + i) = 2 * k * n + Classical.choose dseq_ex n i := by
  intro k
  induction k with
  | zero => intro i; simp
  | succ k ih =>
    intro i
    rw [show (k + 1) * (J0 + 1) + i = J0 + 1 + (k * (J0 + 1) + i) by ring,
      dseq_shift n J0 h, ih]
    ring

theorem run_fail_period (n r J0 k j0 e : ℕ) (hn : 1 ≤ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (h : finalB n = n) (hJ : Classical.choose dseq_ex n J0 = n)
    (hj : k * (J0 + 1) + j0 + r ≤ n - 1)
    (hrun : ∀ i, i < r → Classical.choose dseq_ex n (j0 + i) % r = (2 * (j0 + i) + 1 + e) % r)
    (hdiv : r ∣ 2 * n - 1 + e + k * (2 * n - 2 * (J0 + 1))) : False := by
  have hJ0 : 2 * J0 + 1 ≤ n := by have := dseq_ge n J0; omega
  have hk : k * (2 * n - 2 * (J0 + 1)) + 2 * (k * (J0 + 1)) = 2 * k * n := by
    have h1 : 2 * n - 2 * (J0 + 1) + 2 * (J0 + 1) = 2 * n := by omega
    calc k * (2 * n - 2 * (J0 + 1)) + 2 * (k * (J0 + 1))
        = k * (2 * n - 2 * (J0 + 1) + 2 * (J0 + 1)) := by ring
      _ = 2 * k * n := by rw [h1]; ring
  refine run_fail_mod n r (k * (J0 + 1) + j0) (e + k * (2 * n - 2 * (J0 + 1))) hn hr hr2 h hj ?_ ?_
  · intro i hi
    have h1 := hrun i hi
    rw [show k * (J0 + 1) + j0 + i = k * (J0 + 1) + (j0 + i) by ring, dseq_shift_k n J0 hJ]
    have h2 : 2 * (k * (J0 + 1) + (j0 + i)) + 1 + (e + k * (2 * n - 2 * (J0 + 1)))
        = 2 * k * n + (2 * (j0 + i) + 1 + e) := by omega
    rw [h2, Nat.add_mod, h1, ← Nat.add_mod]
  · rw [show 2 * n - 1 + (e + k * (2 * n - 2 * (J0 + 1))) =
      2 * n - 1 + e + k * (2 * n - 2 * (J0 + 1)) by ring]
    exact hdiv

theorem period_runs (n r J0 : ℕ) (js es : ℕ → ℕ) (hn : 1 ≤ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hJ : Classical.choose dseq_ex n J0 = n)
    (hfit : ∀ k, k + 2 < r → 2 * (J0 + 1) + js k + r ≤ n - 1)
    (hrun : ∀ k, k + 2 < r → ∀ i, i < r →
       Classical.choose dseq_ex n (js k + i) % r = (2 * (js k + i) + 1 + es k) % r)
    (hdist : ∀ k l, k < l → l + 2 < r → ¬ r ∣ es l - es k)
    (hE : ¬ r ∣ 2 * n - 2 * (J0 + 1)) : finalB n ≠ n := by
  intro h
  haveI := Fact.mk hr
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hfail : ∀ k, k + 2 < r → ∀ m, m < 3 →
      ¬ r ∣ 2 * n - 1 + es k + m * (2 * n - 2 * (J0 + 1)) := by
    intro k hk m hm hd
    have hf := hfit k hk
    exact run_fail_period n r J0 m (js k) (es k) hn hr hr2 h hJ
      (by interval_cases m <;> omega) (hrun k hk) hd
  obtain ⟨E, hEd⟩ : ∃ E, E = 2 * n - 2 * (J0 + 1) := ⟨_, rfl⟩
  rw [← hEd] at hfail hE
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ZMod r, ∀ k, f k = ((2 * n - 1 + es k : ℕ) : ZMod r) :=
    ⟨_, fun _ => rfl⟩
  have hdvd : ∀ a : ℕ, ((a : ℕ) : ZMod r) = 0 ↔ r ∣ a := fun a => ZMod.natCast_eq_zero_iff a r
  have hEz : (E : ZMod r) ≠ 0 := fun h0 => hE ((hdvd E).1 h0)
  have h2z : (2 : ZMod r) ≠ 0 := by
    intro h0
    have h2r : r ∣ 2 := (hdvd 2).1 (by exact_mod_cast h0)
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h2r)
  have hT : ({0, -(E : ZMod r), -2 * (E : ZMod r)} : Finset (ZMod r)).card = 3 := by
    rw [Finset.card_eq_three]
    refine ⟨0, -(E : ZMod r), -2 * (E : ZMod r), ?_, ?_, ?_, rfl⟩
    · intro h0; apply hEz; linear_combination h0
    · intro h0
      have h1 : (2 : ZMod r) * E = 0 := by linear_combination h0
      exact mul_ne_zero h2z hEz h1
    · intro h0; apply hEz; linear_combination h0
  have hinj : Set.InjOn f (Finset.range (r - 2) : Set ℕ) := by
    intro k hk l hl hkl
    simp only [Finset.coe_range, Set.mem_Iio] at hk hl
    by_contra hne
    have key : ∀ a b, a < b → b < r - 2 → f a = f b → False := by
      intro a b hab hb hfab
      have hd := hdist a b hab (by omega)
      have hle : es a ≤ es b := by
        by_contra hlt
        apply hd
        rw [Nat.sub_eq_zero_of_le (by omega)]
        exact dvd_zero r
      apply hd
      rw [← hdvd]
      have h3 : ((2 * n - 1 + es b : ℕ) : ZMod r) =
          ((2 * n - 1 + es a : ℕ) : ZMod r) + ((es b - es a : ℕ) : ZMod r) := by
        rw [show 2 * n - 1 + es b = (2 * n - 1 + es a) + (es b - es a) by omega, Nat.cast_add]
      rw [hf, hf] at hfab
      linear_combination -h3 - hfab
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key k l hlt hl hkl
    · exact key l k hlt hk hkl.symm
  have hsub : (Finset.range (r - 2)).image f ⊆
      Finset.univ \ ({0, -(E : ZMod r), -2 * (E : ZMod r)} : Finset (ZMod r)) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [Finset.mem_range] at hk
    have hc : ∀ m : ℕ, m < 3 → f k + (m : ZMod r) * (E : ZMod r) ≠ 0 := by
      intro m hm h0
      apply hfail k (by omega) m hm
      rw [← hdvd, Nat.cast_add (2 * n - 1 + es k), Nat.cast_mul, ← hf]
      exact h0
    have f0 := hc 0 (by norm_num)
    have f1 := hc 1 (by norm_num)
    have f2 := hc 2 (by norm_num)
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro hz; apply f0; rw [hz]; ring
    · intro hz; apply f1; rw [hz]; push_cast; ring
    · intro hz; apply f2; rw [hz]; push_cast; ring
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_univ_sdiff, ZMod.card,
    hT] at hc1
  omega

theorem period_it (n r J0 : ℕ) (js es : ℕ → ℕ) (hn : 1 ≤ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hJ : (fun d => d + 1 + Nat.gcd d n)^[J0] 1 = n)
    (hfit : ∀ k, k + 2 < r → 2 * (J0 + 1) + js k + r ≤ n - 1)
    (hrun : ∀ k, k + 2 < r → ∀ i, i < r →
       (fun d => d + 1 + Nat.gcd d n)^[js k + i] 1 % r = (2 * (js k + i) + 1 + es k) % r)
    (hdist : ∀ k l, k < l → l + 2 < r → ¬ r ∣ es l - es k)
    (hE : ¬ r ∣ 2 * n - 2 * (J0 + 1)) : finalB n ≠ n := by
  refine period_runs n r J0 js es hn hr hr2 (by rw [dseq_iter]; exact hJ) hfit ?_ hdist hE
  intro k hk i hi
  rw [dseq_iter]
  exact hrun k hk i hi

end MO487119NL

namespace MO487119SA
open OMA.S_mo_487119
open Classical

theorem noq (p q : ℕ) (hq : q.Prime) (hpq : p < q) (h11 : 11 ≤ p)
    (hnov : ∀ b, b % 2 = 1 → b < p → (b * q) % (2 * p) < p → 8 * p + 10 ≤ b * q)
    (x : ℕ) (hx : x % 2 = 1) (hqx : q ∣ x) (hxm : x % (2 * p) < p) (hxl : x < 8 * p + 10) :
    False := by
  obtain ⟨c, rfl⟩ := hqx
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hco : c % 2 = 1 := by
    rw [Nat.mul_mod, hqo] at hx; omega
  have hcp : c < p := by
    by_contra h
    push Not at h
    have : p * p ≤ q * c := Nat.mul_le_mul (le_of_lt hpq) h
    nlinarith
  have := hnov c hco hcp (by rw [Nat.mul_comm c q]; exact hxm)
  rw [Nat.mul_comm c q] at this
  omega

theorem nowin (p q : ℕ)
    (hnov : ∀ b, b % 2 = 1 → b < p → (b * q) % (2 * p) < p → 8 * p + 10 ≤ b * q)
    (x : ℕ) (hx : x ≤ 7 * p) :
    ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q := by
  rintro ⟨b, h1, h2, h3, h4, _⟩
  have := hnov b h1 h2 h3
  omega

theorem first_run_j (p q j : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h11 : 11 ≤ p)
    (hnov : ∀ b, b % 2 = 1 → b < p → (b * q) % (2 * p) < p → 8 * p + 10 ≤ b * q)
    (hj : j ≤ 3) (hdiv : 5 ∣ 2 * (p * q) - 1 + ((p - 1) * j + (q - 1) * 0 + (p - 1))) :
    finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hv7 : (2 * j + 1) * p ≤ 7 * p := Nat.mul_le_mul_right _ (by omega)
  have hcard1 : ((Finset.range ((2 * j + 1) * p)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card
      = j := by
    have e : (Finset.range ((2 * j + 1) * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)
        = (Finset.range j).image (fun m => (2 * m + 1) * p) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxl, hxo, ⟨c, rfl⟩, -⟩
        have hc : c < 2 * j + 1 := by
          by_contra h
          push Not at h
          nlinarith
        have hco : c % 2 = 1 := by rw [Nat.mul_mod, hpo] at hxo; omega
        refine ⟨c / 2, by omega, ?_⟩
        rw [show 2 * (c / 2) + 1 = c by omega, Nat.mul_comm]
      · rintro ⟨m, hm, rfl⟩
        refine ⟨by nlinarith, ?_, dvd_mul_left _ _, nowin p q hnov _ ?_⟩
        · rw [Nat.mul_mod, hpo]; omega
        · exact le_trans (Nat.mul_le_mul_right _ (by omega)) hv7
    rw [e, Finset.card_image_of_injective, Finset.card_range]
    intro a b h
    have := Nat.eq_of_mul_eq_mul_right hp.pos h
    omega
  have hcard2 : ((Finset.range ((2 * j + 1) * p)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x hx ⟨h1, h2, h3⟩
    rw [Finset.mem_range] at hx
    exact noq p q hq hpq h11 hnov x h1 h2 h3 (by omega)
  refine MO487119ST.stretch p q 5 ((2 * j + 1) * p) p hp hp2 hq hpq (by norm_num) (by norm_num)
    (Or.inr ⟨2 * j + 1, by omega, by omega, rfl, rfl, nowin p q hnov _ hv7⟩) ?_ ?_
  · intro i hi
    show Nat.Coprime _ _
    have hy : (2 * j + 1) * p + p + 1 + 2 * i = (j + 1) * (2 * p) + (1 + 2 * i) := by ring
    have hb : (j + 1) * (2 * p) ≤ 4 * (2 * p) := Nat.mul_le_mul_right _ (by omega)
    rw [hy]
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hd
      have h1 : p ∣ (j + 1) * (2 * p) := ⟨(j + 1) * 2, by ring⟩
      have h2 := (Nat.dvd_add_right h1).mp hd
      have := Nat.le_of_dvd (by omega) h2
      omega
    · apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hq]
      intro hd
      have hodd : ∀ t, (t * 2 + (1 + 2 * i)) % 2 = 1 := by intro t; omega
      have hmod : ((j + 1) * (2 * p) + (1 + 2 * i)) % (2 * p) = 1 + 2 * i := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      refine noq p q hq hpq h11 hnov _ ?_ hd (by omega) (by omega)
      have := hodd ((j + 1) * p)
      rw [show (j + 1) * p * 2 = (j + 1) * (2 * p) by ring] at this
      exact this
  · rw [hcard1, hcard2]; exact hdiv

theorem first_run (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h11 : 11 ≤ p)
    (h5 : ¬ 5 ∣ p - 1)
    (hnov : ∀ b, b % 2 = 1 → b < p → (b * q) % (2 * p) < p → 8 * p + 10 ≤ b * q) :
    finalB (p * q) ≠ p * q := by
  have hC : 5 ∣ 2 * (p * q) - 1 ∨
      5 ∣ 2 * (p * q) - 1 + ((p - 1) * 0 + (q - 1) * 0 + (p - 1)) ∨
      5 ∣ 2 * (p * q) - 1 + ((p - 1) * 1 + (q - 1) * 0 + (p - 1)) ∨
      5 ∣ 2 * (p * q) - 1 + ((p - 1) * 2 + (q - 1) * 0 + (p - 1)) ∨
      5 ∣ 2 * (p * q) - 1 + ((p - 1) * 3 + (q - 1) * 0 + (p - 1)) := by
    generalize p * q = n
    clear hnov
    generalize hC : 2 * n - 1 = C
    generalize hA : p - 1 = A
    have ha : A % 5 = 1 ∨ A % 5 = 2 ∨ A % 5 = 3 ∨ A % 5 = 4 := by omega
    have hc : C % 5 = 0 ∨ C % 5 = 1 ∨ C % 5 = 2 ∨ C % 5 = 3 ∨ C % 5 = 4 := by omega
    rcases ha with ha | ha | ha | ha <;> rcases hc with hc | hc | hc | hc | hc <;> omega
  rcases hC with h | h | h | h | h
  · exact MO487119Z.phase0 p q 5 hp hq hpq (by norm_num) (by norm_num) (by omega) h
  · exact first_run_j p q 0 hp hq hpq h11 hnov (by norm_num) h
  · exact first_run_j p q 1 hp hq hpq h11 hnov (by norm_num) h
  · exact first_run_j p q 2 hp hq hpq h11 hnov (by norm_num) h
  · exact first_run_j p q 3 hp hq hpq h11 hnov (by norm_num) h

theorem S_A (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h25 : 25 ≤ p) (h1 : 5 * p < 3 * q)
    (h2 : q < 2 * p) (h5 : ¬ 5 ∣ p - 1) : finalB (p * q) ≠ p * q := by
  refine first_run p q hp hq (by omega) (by omega) h5 ?_
  intro b hb hbp h3
  have hc : b = 1 ∨ b = 3 ∨ 5 ≤ b := by omega
  rcases hc with rfl | rfl | hc
  · rw [one_mul, Nat.mod_eq_of_lt (by omega)] at h3
    omega
  · have e : 3 * q = (3 * q - 4 * p) + (2 * p) * 2 := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h3
    omega
  · have := Nat.mul_le_mul_right q hc
    omega

end MO487119SA

namespace MO487119SB
open OMA.S_mo_487119
open Classical

lemma nowin (p q x : ℕ) (hq2 : q < 2 * p) (hpq : p ≤ q) (hx : x ≤ 3 * q) :
    ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q := by
  rintro ⟨b, hb, -, hvis, hlt, -⟩
  have h3 : b < 3 := Nat.lt_of_mul_lt_mul_right (a := q) (by omega)
  interval_cases b
  · omega
  · rw [one_mul, Nat.mod_eq_of_lt hq2] at hvis
    omega
  · omega

lemma qcount (p q v : ℕ) (hq2 : q < 2 * p) (hpq : p ≤ q) (hv : v ≤ 3 * q) :
    (Finset.range v).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p) = ∅ := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
  rintro ⟨hx, hodd, ⟨m, rfl⟩, hvis⟩
  have h3 : m < 3 := Nat.lt_of_mul_lt_mul_left (a := q) (by omega)
  interval_cases m
  · omega
  · rw [mul_one, Nat.mod_eq_of_lt hq2] at hvis
    omega
  · omega

lemma cop (p q x : ℕ) (hp : p.Prime) (hq : q.Prime) (hnp : ¬ p ∣ x) (hnq : ¬ q ∣ x) :
    Nat.gcd x (p * q) = 1 :=
  Nat.Coprime.mul_right (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).2 hnp))
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).2 hnq))

lemma ndvd_between (m x k : ℕ) (_hm : 0 < m) (h1 : k * m < x) (h2 : x < (k + 2) * m)
    (hx : x % 2 = 1) (hk : k % 2 = 1) : ¬ m ∣ x := by
  rintro ⟨c, rfl⟩
  have a1 : k < c := Nat.lt_of_mul_lt_mul_left (a := m) (by rw [mul_comm m k]; omega)
  have a2 : c < k + 2 := Nat.lt_of_mul_lt_mul_left (a := m) (by rw [mul_comm m (k + 2)]; omega)
  have : c = k + 1 := by omega
  subst this
  have : m * (k + 1) = m * k + m := by ring
  rw [this] at hx
  have : (m * k) % 2 = m % 2 := by rw [Nat.mul_mod, hk]; simp
  omega

lemma ndvd_one (m x k : ℕ) (h1 : k * m < x) (h2 : x < (k + 1) * m) : ¬ m ∣ x := by
  rintro ⟨c, rfl⟩
  have a1 : k < c := Nat.lt_of_mul_lt_mul_left (a := m) (by rw [mul_comm m k]; omega)
  have a2 : c < k + 1 := Nat.lt_of_mul_lt_mul_left (a := m) (by rw [mul_comm m (k + 1)]; omega)
  omega

theorem S_B1 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h28 : 28 ≤ p) (h1 : 4 * p < 3 * q)
    (h2 : 3 * q < 5 * p) (hres : p % 5 = 2 ∧ q % 5 = 3) : finalB (p * q) ≠ p * q := by
  have hpq : p < q := by omega
  have hq2 : q < 2 * p := by omega
  have hpo : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hqo : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
  have hA : (Finset.range (3 * q)).filter (fun x => x % 2 = 1 ∧ p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧
      (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q) = {p, 3 * p} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hodd, ⟨m, rfl⟩, -⟩
      have h5 : m < 5 := by
        by_contra hc
        have := Nat.mul_le_mul_left p (show 5 ≤ m by omega)
        omega
      interval_cases m <;> omega
    · rintro (h | h) <;> rw [h]
      · exact ⟨by omega, hpo, dvd_refl _, nowin p q p hq2 hpq.le (by omega)⟩
      · exact ⟨by omega, by omega, Dvd.intro_left 3 rfl, nowin p q _ hq2 hpq.le (by omega)⟩
  have h3v : (3 * q) % (2 * p) < p := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hcard : ({p, 3 * p} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  refine MO487119ST.stretch p q 5 (3 * q) q hp (by omega) hq hpq Nat.prime_five (by omega)
    (Or.inl ⟨3, rfl, by omega, h3v, rfl, rfl⟩) ?_ ?_
  · intro i hi
    apply cop p q _ hp hq
    · exact ndvd_between p _ 5 (by omega) (by omega) (by omega) (by omega) rfl
    · exact ndvd_between q _ 3 (by omega) (by omega) (by omega) (by omega) rfl
  · rw [hA, hcard, qcount p q (3 * q) hq2 hpq.le le_rfl, Finset.card_empty]
    have hN : (p * q) % 5 = 1 := by rw [Nat.mul_mod, hres.1, hres.2]
    apply Nat.dvd_of_mod_eq_zero
    generalize p * q = N at hN ⊢
    omega

theorem S_B2 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hp3 : p % 3 = 1)
    (h1 : 4 * p < 3 * q) (h2 : 3 * q < 5 * p) (hres : p % 5 = 3 ∧ q % 5 = 2) :
    finalB (p * q) ≠ p * q := by
  have hpq : p < q := by omega
  have hq2 : q < 2 * p := by omega
  have hpo : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hqo : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
  have hbig : 4 * p + 9 < 3 * q := by omega
  have hA : (Finset.range (3 * p)).filter (fun x => x % 2 = 1 ∧ p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧
      (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q) = {p} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hodd, ⟨m, rfl⟩, -⟩
      have h5 : m < 3 := by
        by_contra hc
        have := Nat.mul_le_mul_left p (show 3 ≤ m by omega)
        omega
      interval_cases m <;> omega
    · rintro h
      rw [h]
      exact ⟨by omega, hpo, dvd_refl _, nowin p q p hq2 hpq.le (by omega)⟩
  refine MO487119ST.stretch p q 5 (3 * p) p hp (by omega) hq hpq Nat.prime_five (by omega)
    (Or.inr ⟨3, rfl, by omega, rfl, rfl, nowin p q _ hq2 hpq.le (by omega)⟩) ?_ ?_
  · intro i hi
    apply cop p q _ hp hq
    · exact ndvd_one p _ 4 (by omega) (by omega)
    · exact ndvd_between q _ 1 (by omega) (by omega) (by omega) (by omega) rfl
  · rw [hA, Finset.card_singleton, qcount p q (3 * p) hq2 hpq.le (by omega), Finset.card_empty]
    have hN : (p * q) % 5 = 1 := by rw [Nat.mul_mod, hres.1, hres.2]
    apply Nat.dvd_of_mod_eq_zero
    generalize p * q = N at hN ⊢
    omega

end MO487119SB

namespace MO487119R1I
open OMA.S_mo_487119
open Classical

lemma qres (p q : ℕ) (h1 : 2 * p ≤ q) (h2 : q < 3 * p) : q % (2 * p) = q - 2 * p := by
  have e : q = (q - 2 * p) + 2 * p * 1 := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

lemma res3 (p q : ℕ) (h1 : 6 * p ≤ 3 * q) (h2 : 3 * q < 8 * p) :
    (3 * q) % (2 * p) = 3 * q - 6 * p := by
  have e : 3 * q = (3 * q - 6 * p) + 2 * p * 3 := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

lemma hdiv5 (p q : ℕ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hres : p % 5 = 2 ∧ q % 5 = 3) :
    5 ∣ 2 * (p * q) - 1 + ((p - 1) * 1 + (q - 1) * 1 + (p - 1)) := by
  have hn : (p * q) % 5 = 1 := by rw [Nat.mul_mod, hres.1, hres.2]
  have hn1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  apply Nat.dvd_of_mod_eq_zero
  generalize p * q = n at hn hn1
  omega

lemma ndvd (n y k : ℕ) (h1 : n * k < y) (h2 : y < n * (k + 1)) : ¬ n ∣ y := by
  rintro ⟨c, rfl⟩
  rcases Nat.lt_or_ge c (k + 1) with h | h
  · have := Nat.mul_le_mul_left n (show c ≤ k by omega)
    omega
  · have := Nat.mul_le_mul_left n h
    omega

lemma cop (p q y k : ℕ) (hp : p.Prime) (hq : q.Prime) (hp1 : p * k < y) (hp2 : y < p * (k + 1))
    (m : ℕ) (hm1 : q * m < y) (hm2 : y < q * (m + 1)) :
    Nat.gcd y (p * q) = 1 := by
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    exact ndvd _ _ _ hp1 hp2
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    exact ndvd _ _ _ hm1 hm2

theorem R1_I_lo (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (h1 : 2 * p < q)
    (h2 : 2 * q < 5 * p) (hres : p % 5 = 2 ∧ q % 5 = 3) : finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hc9 : 2 * p + 9 ≤ q := by omega
  have hqr := qres p q (by omega) (by omega)
  have hcard1 : ((Finset.range (5 * p)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card
      = 1 := by
    have e : (Finset.range (5 * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)
        = {p} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hxl, hxo, ⟨m, rfl⟩, hnw⟩
        have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hpo] at hxo; omega
        have hm : m < 5 := by
          by_contra h
          have := Nat.mul_le_mul_left p (show 5 ≤ m by omega)
          omega
        have : m = 1 ∨ m = 3 := by omega
        rcases this with rfl | rfl
        · simp
        · exact absurd ⟨1, by norm_num, by omega, by rw [one_mul]; omega, by omega, by omega⟩ hnw
      · intro hx
        rw [hx]
        refine ⟨by omega, hpo, dvd_refl p, ?_⟩
        rintro ⟨b, hb, -, -, hbq, -⟩
        have := Nat.mul_le_mul_right q (show 1 ≤ b by omega)
        omega
    rw [e, Finset.card_singleton]
  have hcard2 : ((Finset.range (5 * p)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 1 := by
    have e : (Finset.range (5 * p)).filter
        (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p) = {q} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hxl, hxo, ⟨m, rfl⟩, -⟩
        have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hqo] at hxo; omega
        have hm : m < 3 := by
          by_contra h
          have := Nat.mul_le_mul_left q (show 3 ≤ m by omega)
          omega
        have : m = 1 := by omega
        subst this
        simp
      · intro hx
        rw [hx]
        exact ⟨by omega, hqo, dvd_refl q, by omega⟩
    rw [e, Finset.card_singleton]
  refine MO487119ST.stretch p q 5 (5 * p) p hp hp2 hq (by omega) (by norm_num) (by norm_num)
    (Or.inr ⟨5, by norm_num, by omega, rfl, rfl, ?_⟩) ?_ ?_
  · rintro ⟨b, hb, -, -, hbq, hbq2⟩
    have : b = 1 ∨ 3 ≤ b := by omega
    rcases this with rfl | h
    · omega
    · have := Nat.mul_le_mul_right q h
      omega
  · intro i hi
    exact cop p q _ 6 hp hq (by omega) (by omega) 2 (by omega) (by omega)
  · rw [hcard1, hcard2]; exact hdiv5 p q (by omega) (by omega) hres

theorem R1_I_hi (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (h1 : 5 * p < 2 * q)
    (h2 : 3 * q < 8 * p) (hres : p % 5 = 2 ∧ q % 5 = 3) : finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hqr := qres p q (by omega) (by omega)
  have hr3 := res3 p q (by omega) h2
  have hcard1 : ((Finset.range (7 * p)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card
      = 1 := by
    have e : (Finset.range (7 * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)
        = {p} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hxl, hxo, ⟨m, rfl⟩, hnw⟩
        have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hpo] at hxo; omega
        have hm : m < 7 := by
          by_contra h
          have := Nat.mul_le_mul_left p (show 7 ≤ m by omega)
          omega
        have : m = 1 ∨ m = 3 ∨ m = 5 := by omega
        rcases this with rfl | rfl | rfl
        · simp
        · exact absurd ⟨1, by norm_num, by omega, by rw [one_mul]; omega, by omega, by omega⟩ hnw
        · exact absurd ⟨1, by norm_num, by omega, by rw [one_mul]; omega, by omega, by omega⟩ hnw
      · intro hx
        rw [hx]
        refine ⟨by omega, hpo, dvd_refl p, ?_⟩
        rintro ⟨b, hb, -, -, hbq, -⟩
        have := Nat.mul_le_mul_right q (show 1 ≤ b by omega)
        omega
    rw [e, Finset.card_singleton]
  have hcard2 : ((Finset.range (7 * p)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 1 := by
    have e : (Finset.range (7 * p)).filter
        (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p) = {q} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hxl, hxo, ⟨m, rfl⟩, hxr⟩
        have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hqo] at hxo; omega
        have hm : m < 4 := by
          by_contra h
          have := Nat.mul_le_mul_left q (show 4 ≤ m by omega)
          omega
        have : m = 1 ∨ m = 3 := by omega
        rcases this with rfl | rfl
        · simp
        · rw [Nat.mul_comm, hr3] at hxr
          omega
      · intro hx
        rw [hx]
        exact ⟨by omega, hqo, dvd_refl q, by omega⟩
    rw [e, Finset.card_singleton]
  refine MO487119ST.stretch p q 5 (7 * p) p hp hp2 hq (by omega) (by norm_num) (by norm_num)
    (Or.inr ⟨7, by norm_num, by omega, rfl, rfl, ?_⟩) ?_ ?_
  · rintro ⟨b, hb, -, hbv, hbq, hbq2⟩
    have : b = 1 ∨ b = 3 ∨ 5 ≤ b := by omega
    rcases this with rfl | rfl | h
    · omega
    · rw [hr3] at hbv
      omega
    · have := Nat.mul_le_mul_right q h
      omega
  · intro i hi
    exact cop p q _ 8 hp hq (by omega) (by omega) 3 (by omega) (by omega)
  · rw [hcard1, hcard2]; exact hdiv5 p q (by omega) (by omega) hres

theorem R1_I (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (h1 : 2 * p < q)
    (h2 : 3 * q < 8 * p) (hres : p % 5 = 2 ∧ q % 5 = 3) : finalB (p * q) ≠ p * q := by
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  rcases Nat.lt_or_ge (2 * q) (5 * p) with h | h
  · exact R1_I_lo p q hp hq h13 h1 h hres
  · exact R1_I_hi p q hp hq h13 (by omega) h2 hres

end MO487119R1I

namespace MO487119GAP
open OMA.S_mo_487119
open Classical

theorem res5 (K d : ℕ) (hd : ¬ 5 ∣ d) : ∃ i, 1 ≤ i ∧ i ≤ 5 ∧ 5 ∣ K + i * d := by
  by_contra h
  push Not at h
  have h1 := h 1 le_rfl (by norm_num)
  have h2 := h 2 (by norm_num) (by norm_num)
  have h3 := h 3 (by norm_num) (by norm_num)
  have h4 := h 4 (by norm_num) (by norm_num)
  have h5 := h 5 (by norm_num) le_rfl
  have hd5 : d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
  have hK : K % 5 = 0 ∨ K % 5 = 1 ∨ K % 5 = 2 ∨ K % 5 = 3 ∨ K % 5 = 4 := by omega
  rcases hd5 with h' | h' | h' | h' <;> rcases hK with h'' | h'' | h'' | h'' | h'' <;> omega

theorem first_odd (N p : ℕ) (hp : 0 < p) (hnd : ¬ p ∣ N) :
    ∃ a, a % 2 = 1 ∧ N < a * p ∧ a * p < N + 2 * p := by
  have h1 := Nat.div_add_mod N p
  have h2 := Nat.mod_lt N hp
  have h3 : N % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  generalize N / p = m at h1
  generalize N % p = r at h1 h2 h3
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have e1 : p * (k + k) = 2 * (p * k) := by ring
    have e2 : (k + k + 1) * p = 2 * (p * k) + p := by ring
    refine ⟨k + k + 1, by omega, ?_, ?_⟩ <;> omega
  · subst hk
    have e1 : p * (2 * k + 1) = 2 * (p * k) + p := by ring
    have e2 : (2 * k + 1 + 2) * p = 2 * (p * k) + 3 * p := by ring
    refine ⟨2 * k + 1 + 2, by omega, ?_, ?_⟩ <;> omega

theorem nw (p q b b' a : ℕ)
    (hnone : ∀ c, c % 2 = 1 → b < c → c < b' → ¬ (c * q) % (2 * p) < p)
    (hlo : (b + 1) * q < a * p) (hhi : a * p < b' * q) :
    ¬ ∃ c, c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p ∧ c * q < a * p ∧ a * p < c * q + q := by
  rintro ⟨c, hc, hcp, hvis, h1, h2⟩
  by_cases hcb : c ≤ b
  · have h3 : (c + 1) * q ≤ (b + 1) * q := Nat.mul_le_mul_right q (by omega)
    have e : (c + 1) * q = c * q + q := by ring
    omega
  by_cases hcb' : b' ≤ c
  · have := Nat.mul_le_mul_right q hcb'
    omega
  exact hnone c hc (by omega) (by omega) hvis

theorem cop (p q b b' a j : ℕ) (hp : p.Prime) (hq : q.Prime) (h11 : 11 ≤ p) (hj : j < 5)
    (hnone : ∀ c, c % 2 = 1 → b < c → c < b' → ¬ (c * q) % (2 * p) < p)
    (ha : a % 2 = 1) (hlo : (b + 1) * q < a * p) (hhi : a * p + p + 9 < b' * q) :
    Nat.gcd (a * p + p + 1 + 2 * j) (p * q) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  have hw1 : (2 * k + 1) * p + p + 1 + 2 * j = (1 + 2 * j) + (2 * p) * (k + 1) := by ring
  have hw2 : (2 * k + 1) * p + p + 1 + 2 * j = (1 + 2 * j) + p * (2 * (k + 1)) := by ring
  have hw3 : (2 * k + 1) * p + p + 1 + 2 * j = (1 + 2 * j) + 2 * (p * (k + 1)) := by ring
  have hmod : ((2 * k + 1) * p + p + 1 + 2 * j) % (2 * p) = 1 + 2 * j := by
    rw [hw1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have hm : ((2 * k + 1) * p + p + 1 + 2 * j) % p = 1 + 2 * j := by
      rw [hw2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    omega
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    rintro ⟨m, hm⟩
    have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by
      intro h2; rw [h2] at hm; omega)
    have hmo : m % 2 = 1 := by
      have hwo : ((2 * k + 1) * p + p + 1 + 2 * j) % 2 = 1 := by omega
      rw [hm, Nat.mul_mod, hqo] at hwo
      omega
    have hbm : b + 1 < m := by
      have : (b + 1) * q < m * q := by rw [Nat.mul_comm m q]; omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hmb : m < b' := by
      have : m * q < b' * q := by rw [Nat.mul_comm m q]; omega
      exact Nat.lt_of_mul_lt_mul_right this
    apply hnone m hmo (by omega) hmb
    rw [Nat.mul_comm m q, ← hm, hmod]
    omega

theorem pstep (p q b b' a : ℕ) (hpo : p % 2 = 1) (hp0 : 0 < p)
    (hnone : ∀ c, c % 2 = 1 → b < c → c < b' → ¬ (c * q) % (2 * p) < p)
    (ha : a % 2 = 1) (hlo : (b + 1) * q < a * p) (hhi : a * p + 2 * p ≤ b' * q) :
    ((Finset.range (a * p + 2 * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ c, c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p ∧ c * q < x ∧ x < c * q + q)).card
    = ((Finset.range (a * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ c, c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p ∧ c * q < x ∧ x < c * q + q)).card
      + 1 := by
  rw [← Finset.card_insert_of_notMem (s := (Finset.range (a * p)).filter _) (a := a * p)
    (by simp)]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨hx, hxo, ⟨k, rfl⟩, hnw⟩
    by_cases hlt : p * k < a * p
    · exact Or.inr ⟨hlt, hxo, ⟨k, rfl⟩, hnw⟩
    · left
      have h1 : p * a ≤ p * k := by rw [Nat.mul_comm p a]; omega
      have h2 : p * k < p * (a + 2) := by
        have : p * (a + 2) = a * p + 2 * p := by ring
        omega
      have h3 := Nat.le_of_mul_le_mul_left h1 hp0
      have h4 := Nat.lt_of_mul_lt_mul_left h2
      rcases (show k = a ∨ k = a + 1 by omega) with h | h
      · rw [h, Nat.mul_comm]
      · exfalso
        rw [h, Nat.mul_mod] at hxo
        have : (a + 1) % 2 = 0 := by omega
        rw [this] at hxo
        simp at hxo
  · rintro (rfl | ⟨hx, hxo, hd, hnw⟩)
    · refine ⟨by omega, ?_, Dvd.intro_left a rfl, nw p q b b' a hnone hlo (by omega)⟩
      rw [Nat.mul_mod, ha, hpo]
    · exact ⟨by omega, hxo, hd, hnw⟩

theorem qstep (p q b b' a : ℕ)
    (hnone : ∀ c, c % 2 = 1 → b < c → c < b' → ¬ (c * q) % (2 * p) < p)
    (hlo : (b + 1) * q < a * p) (hhi : a * p + 2 * p ≤ b' * q) :
    ((Finset.range (a * p + 2 * p)).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card
    = ((Finset.range (a * p)).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hx, hxo, ⟨m, rfl⟩, hxm⟩
    refine ⟨?_, hxo, ⟨m, rfl⟩, hxm⟩
    by_contra hge
    have hmo : m % 2 = 1 := by
      rw [Nat.mul_mod] at hxo
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · rw [h] at hxo; simp at hxo
      · exact h
    have hbm : b + 1 < m := by
      have : (b + 1) * q < m * q := by rw [Nat.mul_comm m q]; omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hmb : m < b' := by
      have : m * q < b' * q := by rw [Nat.mul_comm m q]; omega
      exact Nat.lt_of_mul_lt_mul_right this
    exact hnone m hmo (by omega) hmb (by rw [Nat.mul_comm m q]; exact hxm)
  · rintro ⟨hx, hxo, hd, hxm⟩
    exact ⟨by omega, hxo, hd, hxm⟩

theorem gap_run (p q b b' : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h11 : 11 ≤ p)
    (h5 : ¬ 5 ∣ p - 1) (hbb : b < b') (hb'p : b' ≤ p)
    (hnone : ∀ c, c % 2 = 1 → b < c → c < b' → ¬ (c * q) % (2 * p) < p)
    (hlen : (b + 1) * q + 11 * p + 9 ≤ b' * q) :
    finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hp0 : 0 < p := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hbb1 : b + 1 < b' := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_right q h
    omega
  have hnd : ¬ p ∣ (b + 1) * q := by
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · have := Nat.le_of_dvd (by omega) h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).1 h
      omega
  have hb'q : b' * q ≤ p * q := Nat.mul_le_mul_right q hb'p
  obtain ⟨a1, ha1, hlo1, hhi1⟩ := first_odd ((b + 1) * q) p hp0 hnd
  have hA : ∀ t, t ≤ 4 → (b + 1) * q < (a1 + 2 * t) * p ∧ (a1 + 2 * t) * p + p + 9 < b' * q ∧
      (t < 4 → (a1 + 2 * t) * p + 2 * p ≤ b' * q) := by
    intro t ht
    have e : (a1 + 2 * t) * p = a1 * p + 2 * (t * p) := by ring
    have h1 : t * p ≤ 4 * p := Nat.mul_le_mul_right p ht
    refine ⟨by omega, by omega, fun ht4 => ?_⟩
    have h2 : t * p ≤ 3 * p := Nat.mul_le_mul_right p (by omega)
    omega
  have key : ∀ t, t ≤ 4 →
      ((Finset.range ((a1 + 2 * t) * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ c, c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p ∧ c * q < x ∧ x < c * q + q)).card
      = ((Finset.range (a1 * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ c, c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p ∧ c * q < x ∧ x < c * q + q)).card
        + t ∧
      ((Finset.range ((a1 + 2 * t) * p)).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card
      = ((Finset.range (a1 * p)).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      obtain ⟨hl, _, hh⟩ := hA t (by omega)
      have e : (a1 + 2 * (t + 1)) * p = (a1 + 2 * t) * p + 2 * p := by ring
      rw [e, pstep p q b b' (a1 + 2 * t) hpo hp0 hnone (by omega) hl (hh (by omega)),
        qstep p q b b' (a1 + 2 * t) hnone hl (hh (by omega)), ih1, ih2]
      exact ⟨by omega, rfl⟩
  obtain ⟨i, hi1, hi5, hi⟩ := res5 (2 * (p * q) - 1 + (p - 1) *
      ((Finset.range (a1 * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ c, c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p ∧ c * q < x ∧ x < c * q + q)).card
      + (q - 1) *
      ((Finset.range (a1 * p)).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card)
      (p - 1) h5
  obtain ⟨s, rfl⟩ : ∃ s, i = s + 1 := ⟨i - 1, by omega⟩
  obtain ⟨hl, hh, _⟩ := hA s (by omega)
  obtain ⟨k1, k2⟩ := key s (by omega)
  apply MO487119ST.stretch p q 5 ((a1 + 2 * s) * p) p hp hp2 hq hpq (by norm_num) (by norm_num)
  · right
    refine ⟨a1 + 2 * s, by omega, ?_, rfl, rfl, nw p q b b' _ hnone hl (by omega)⟩
    have : (a1 + 2 * s) * p < q * p := by rw [Nat.mul_comm q p]; omega
    exact Nat.lt_of_mul_lt_mul_right this
  · intro j hj
    exact cop p q b b' (a1 + 2 * s) j hp hq h11 hj hnone (by omega) hl hh
  · rw [k1, k2]
    generalize ((Finset.range (a1 * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ c, c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p ∧ c * q < x ∧ x < c * q + q)).card
      = P1 at hi ⊢
    generalize ((Finset.range (a1 * p)).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card
      = Q1 at hi ⊢
    generalize 2 * (p * q) - 1 = E at hi ⊢
    generalize p - 1 = d at hi ⊢
    have e : E + (d * (P1 + s) + (q - 1) * Q1 + d) = E + d * P1 + (q - 1) * Q1 + (s + 1) * d := by
      ring
    rw [e]
    exact hi

theorem hard5_gap (p q b b' : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p)
    (h4 : 11 * p + 9 ≤ 3 * q)
    (h5 : ¬ 5 ∣ p - 1) (hgap : b + 4 ≤ b') (hb'p : b' ≤ p)
    (hnone : ∀ c, c % 2 = 1 → b < c → c < b' → ¬ (c * q) % (2 * p) < p) :
    finalB (p * q) ≠ p * q := by
  have h1 := Nat.mul_le_mul_right q hgap
  have e : (b + 4) * q = (b + 1) * q + 3 * q := by ring
  exact gap_run p q b b' hp hq (by omega) (by omega) h5 (by omega) hb'p hnone (by omega)

end MO487119GAP

namespace MO487119IIA
open OMA.S_mo_487119
open Classical

lemma qres (p q : ℕ) (h1 : 2 * p ≤ q) (h2 : q < 3 * p) : q % (2 * p) = q - 2 * p := by
  have e : q = (q - 2 * p) + 2 * p * 1 := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

lemma res3 (p q : ℕ) (h1 : 6 * p ≤ 3 * q) (h2 : 3 * q < 8 * p) :
    (3 * q) % (2 * p) = 3 * q - 6 * p := by
  have e : 3 * q = (3 * q - 6 * p) + 2 * p * 3 := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

lemma hdivA (p q : ℕ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hres : p % 5 = 3 ∧ q % 5 = 2) :
    5 ∣ 2 * (p * q) - 1 + ((p - 1) * 1 + (q - 1) * 0 + (p - 1)) := by
  have hn : (p * q) % 5 = 1 := by rw [Nat.mul_mod, hres.1, hres.2]
  have hn1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  apply Nat.dvd_of_mod_eq_zero
  generalize p * q = n at hn hn1
  omega

lemma hdivB (p q : ℕ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hres : p % 5 = 3 ∧ q % 5 = 2) :
    5 ∣ 2 * (p * q) - 1 + ((p - 1) * 3 + (q - 1) * 1 + (p - 1)) := by
  have hn : (p * q) % 5 = 1 := by rw [Nat.mul_mod, hres.1, hres.2]
  have hn1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  apply Nat.dvd_of_mod_eq_zero
  generalize p * q = n at hn hn1
  omega

lemma ndvd (n y k : ℕ) (h1 : n * k < y) (h2 : y < n * (k + 1)) : ¬ n ∣ y := by
  rintro ⟨c, rfl⟩
  rcases Nat.lt_or_ge c (k + 1) with h | h
  · have := Nat.mul_le_mul_left n (show c ≤ k by omega)
    omega
  · have := Nat.mul_le_mul_left n h
    omega

lemma cop (p q y k : ℕ) (hp : p.Prime) (hq : q.Prime) (hp1 : p * k < y) (hp2 : y < p * (k + 1))
    (m : ℕ) (hm1 : q * m < y) (hm2 : y < q * (m + 1)) :
    Nat.gcd y (p * q) = 1 := by
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    exact ndvd _ _ _ hp1 hp2
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    exact ndvd _ _ _ hm1 hm2

/-- x lies in no window when b = 3 is not visible and x is outside (q, 2q) and at most 5q. -/
lemma nowin (p q x : ℕ) (h3 : p ≤ (3 * q) % (2 * p)) (hx : x ≤ q ∨ 2 * q ≤ x) (hx5 : x ≤ 5 * q) :
    ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q := by
  rintro ⟨b, hb, -, hbv, hbq, hbq2⟩
  have : b = 1 ∨ b = 3 ∨ 5 ≤ b := by omega
  rcases this with rfl | rfl | h
  · omega
  · omega
  · have := Nat.mul_le_mul_right q h
    omega

theorem II_PP (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hpq : p < q) (hp3 : p % 3 = 1)
    (hq3 : q % 3 = 1) (hrange : q < 2 * p ∨ 3 * p < q) (hres : p % 5 = 3 ∧ q % 5 = 2) :
    finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hcard1 : ((Finset.range (3 * p)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card
      = 1 := by
    have e : (Finset.range (3 * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)
        = {p} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hxl, hxo, ⟨m, rfl⟩, -⟩
        have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hpo] at hxo; omega
        have hm : m < 3 := by
          by_contra h
          have := Nat.mul_le_mul_left p (show 3 ≤ m by omega)
          omega
        have : m = 1 := by omega
        subst this
        simp
      · intro hx
        rw [hx]
        refine ⟨by omega, hpo, dvd_refl p, ?_⟩
        rintro ⟨b, hb, -, -, hbq, -⟩
        have := Nat.mul_le_mul_right q (show 1 ≤ b by omega)
        omega
    rw [e, Finset.card_singleton]
  have hcard2 : ((Finset.range (3 * p)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 0 := by
    have e : (Finset.range (3 * p)).filter
        (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨hxl, hxo, ⟨m, rfl⟩, hxr⟩
      have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hqo] at hxo; omega
      have hm : m < 3 := by
        by_contra h
        have := Nat.mul_le_mul_left q (show 3 ≤ m by omega)
        omega
      have : m = 1 := by omega
      subst this
      rw [mul_one, Nat.mod_eq_of_lt (by omega)] at hxr
      omega
    rw [e, Finset.card_empty]
  refine MO487119ST.stretch p q 5 (3 * p) p hp hp2 hq hpq (by norm_num) (by norm_num)
    (Or.inr ⟨3, by norm_num, by omega, rfl, rfl, ?_⟩) ?_ ?_
  · rintro ⟨b, hb, -, hbv, hbq, hbq2⟩
    rcases hrange with hr | hr
    · have : b = 1 ∨ 3 ≤ b := by omega
      rcases this with rfl | h
      · rw [one_mul, Nat.mod_eq_of_lt (by omega)] at hbv
        omega
      · have := Nat.mul_le_mul_right q h
        omega
    · have := Nat.mul_le_mul_right q (show 1 ≤ b by omega)
      omega
  · intro i hi
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      exact ndvd _ _ 4 (by omega) (by omega)
    · apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hq]
      rintro ⟨m, hm⟩
      have hm5 : m < 5 := by
        by_contra h
        have := Nat.mul_le_mul_left q (show 5 ≤ m by omega)
        omega
      interval_cases m <;> omega
  · rw [hcard1, hcard2]; exact hdivA p q (by omega) (by omega) hres

theorem II_9p (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (h1 : 12 * p < 5 * q)
    (h2 : 2 * q < 5 * p) (hres : p % 5 = 3 ∧ q % 5 = 2) : finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hqr := qres p q (by omega) (by omega)
  have hr3 := res3 p q (by omega) (by omega)
  have h3 : p ≤ (3 * q) % (2 * p) := by rw [hr3]; omega
  have hcard1 : ((Finset.range (9 * p)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card
      = 3 := by
    have e : (Finset.range (9 * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)
        = {p, 5 * p, 7 * p} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxl, hxo, ⟨m, rfl⟩, hnw⟩
        have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hpo] at hxo; omega
        have hm : m < 9 := by
          by_contra h
          have := Nat.mul_le_mul_left p (show 9 ≤ m by omega)
          omega
        have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · omega
        · exact absurd ⟨1, by norm_num, by omega, by rw [one_mul]; omega, by omega, by omega⟩ hnw
        · omega
        · omega
      · intro hx
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rcases hx with h | h | h <;> rw [h]
          · exact hpo
          · rw [Nat.mul_mod, hpo]
          · rw [Nat.mul_mod, hpo]
        · rcases hx with h | h | h <;> rw [h] <;> exact dvd_mul_left _ _
        · exact nowin p q x h3 (by omega) (by omega)
    rw [e]
    exact Finset.card_eq_three.mpr ⟨p, 5 * p, 7 * p, by omega, by omega, by omega, rfl⟩
  have hcard2 : ((Finset.range (9 * p)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 1 := by
    have e : (Finset.range (9 * p)).filter
        (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p) = {q} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hxl, hxo, ⟨m, rfl⟩, hxr⟩
        have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hqo] at hxo; omega
        have hm : m < 5 := by
          by_contra h
          have := Nat.mul_le_mul_left q (show 5 ≤ m by omega)
          omega
        have : m = 1 ∨ m = 3 := by omega
        rcases this with rfl | rfl
        · simp
        · rw [Nat.mul_comm, hr3] at hxr
          omega
      · intro hx
        rw [hx]
        exact ⟨by omega, hqo, dvd_refl q, by omega⟩
    rw [e, Finset.card_singleton]
  refine MO487119ST.stretch p q 5 (9 * p) p hp hp2 hq (by omega) (by norm_num) (by norm_num)
    (Or.inr ⟨9, by norm_num, by omega, rfl, rfl, nowin p q _ h3 (by omega) (by omega)⟩) ?_ ?_
  · intro i hi
    exact cop p q _ 10 hp hq (by omega) (by omega) 4 (by omega) (by omega)
  · rw [hcard1, hcard2]; exact hdivB p q (by omega) (by omega) hres

theorem II_11p (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (h1 : 5 * p < 2 * q)
    (h2 : 3 * q < 8 * p) (hres : p % 5 = 3 ∧ q % 5 = 2) : finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hqr := qres p q (by omega) (by omega)
  have hr3 := res3 p q (by omega) (by omega)
  have h3 : p ≤ (3 * q) % (2 * p) := by rw [hr3]; omega
  have hcard1 : ((Finset.range (11 * p)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card
      = 3 := by
    have e : (Finset.range (11 * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)
        = {p, 7 * p, 9 * p} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxl, hxo, ⟨m, rfl⟩, hnw⟩
        have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hpo] at hxo; omega
        have hm : m < 11 := by
          by_contra h
          have := Nat.mul_le_mul_left p (show 11 ≤ m by omega)
          omega
        have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · omega
        · exact absurd ⟨1, by norm_num, by omega, by rw [one_mul]; omega, by omega, by omega⟩ hnw
        · exact absurd ⟨1, by norm_num, by omega, by rw [one_mul]; omega, by omega, by omega⟩ hnw
        · omega
        · omega
      · intro hx
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rcases hx with h | h | h <;> rw [h]
          · exact hpo
          · rw [Nat.mul_mod, hpo]
          · rw [Nat.mul_mod, hpo]
        · rcases hx with h | h | h <;> rw [h] <;> exact dvd_mul_left _ _
        · exact nowin p q x h3 (by omega) (by omega)
    rw [e]
    exact Finset.card_eq_three.mpr ⟨p, 7 * p, 9 * p, by omega, by omega, by omega, rfl⟩
  have hcard2 : ((Finset.range (11 * p)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 1 := by
    have e : (Finset.range (11 * p)).filter
        (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p) = {q} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hxl, hxo, ⟨m, rfl⟩, hxr⟩
        have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hqo] at hxo; omega
        have hm : m < 5 := by
          by_contra h
          have := Nat.mul_le_mul_left q (show 5 ≤ m by omega)
          omega
        have : m = 1 ∨ m = 3 := by omega
        rcases this with rfl | rfl
        · simp
        · rw [Nat.mul_comm, hr3] at hxr
          omega
      · intro hx
        rw [hx]
        exact ⟨by omega, hqo, dvd_refl q, by omega⟩
    rw [e, Finset.card_singleton]
  refine MO487119ST.stretch p q 5 (11 * p) p hp hp2 hq (by omega) (by norm_num) (by norm_num)
    (Or.inr ⟨11, by norm_num, by omega, rfl, rfl, nowin p q _ h3 (by omega) (by omega)⟩) ?_ ?_
  · intro i hi
    exact cop p q _ 12 hp hq (by omega) (by omega) 4 (by omega) (by omega)
  · rw [hcard1, hcard2]; exact hdivB p q (by omega) (by omega) hres


end MO487119IIA

namespace MO487119IIB
open OMA.S_mo_487119
open Classical

lemma qres (p q : ℕ) (h1 : 2 * p ≤ q) (h2 : q < 3 * p) : q % (2 * p) = q - 2 * p := by
  have e : q = (q - 2 * p) + 2 * p * 1 := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

lemma res3a (p q : ℕ) (h1 : 6 * p ≤ 3 * q) (h2 : 3 * q < 8 * p) :
    (3 * q) % (2 * p) = 3 * q - 6 * p := by
  have e : 3 * q = (3 * q - 6 * p) + 2 * p * 3 := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

lemma res3b (p q : ℕ) (h1 : 8 * p ≤ 3 * q) (h2 : 3 * q < 10 * p) :
    (3 * q) % (2 * p) = 3 * q - 8 * p := by
  have e : 3 * q = (3 * q - 8 * p) + 2 * p * 4 := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

lemma res5a (p q : ℕ) (h1 : 10 * p ≤ 5 * q) (h2 : 5 * q < 12 * p) :
    (5 * q) % (2 * p) = 5 * q - 10 * p := by
  have e : 5 * q = (5 * q - 10 * p) + 2 * p * 5 := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

lemma res5b (p q : ℕ) (h1 : 12 * p ≤ 5 * q) (h2 : 5 * q < 14 * p) :
    (5 * q) % (2 * p) = 5 * q - 12 * p := by
  have e : 5 * q = (5 * q - 12 * p) + 2 * p * 6 := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

lemma hdiv17 (p q : ℕ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hres : p % 5 = 3 ∧ q % 5 = 2) :
    5 ∣ 2 * (p * q) - 1 + ((p - 1) * 5 + (q - 1) * 2 + (p - 1)) := by
  have hn : (p * q) % 5 = 1 := by rw [Nat.mul_mod, hres.1, hres.2]
  have hn1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  apply Nat.dvd_of_mod_eq_zero
  generalize p * q = n at hn hn1
  omega

lemma hdiv5q (p q : ℕ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hres : p % 5 = 3 ∧ q % 5 = 2) :
    5 ∣ 2 * (p * q) - 1 + ((p - 1) * 3 + (q - 1) * 2 + (q - 1)) := by
  have hn : (p * q) % 5 = 1 := by rw [Nat.mul_mod, hres.1, hres.2]
  have hn1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  apply Nat.dvd_of_mod_eq_zero
  generalize p * q = n at hn hn1
  omega

lemma ndvd (n y k : ℕ) (h1 : n * k < y) (h2 : y < n * (k + 1)) : ¬ n ∣ y := by
  rintro ⟨c, rfl⟩
  rcases Nat.lt_or_ge c (k + 1) with h | h
  · have := Nat.mul_le_mul_left n (show c ≤ k by omega)
    omega
  · have := Nat.mul_le_mul_left n h
    omega

lemma cop (p q y k : ℕ) (hp : p.Prime) (hq : q.Prime) (hp1 : p * k < y) (hp2 : y < p * (k + 1))
    (m : ℕ) (hm1 : q * m < y) (hm2 : y < q * (m + 1)) :
    Nat.gcd y (p * q) = 1 := by
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    exact ndvd _ _ _ hp1 hp2
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    exact ndvd _ _ _ hm1 hm2

lemma nw17 (p q : ℕ) (h13 : 13 ≤ p) (h1 : 8 * p < 3 * q) (h2 : 7 * q < 19 * p)
    (hr5 : (5 * q) % (2 * p) = 5 * q - 12 * p) (x : ℕ)
    (hx : x = p ∨ x = 7 * p ∨ x = 11 * p ∨ x = 13 * p ∨ x = 15 * p ∨ x = 17 * p) :
    ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q := by
  rintro ⟨b, hb, -, hbv, hbq, hbq2⟩
  have : b = 1 ∨ b = 3 ∨ b = 5 ∨ 7 ≤ b := by omega
  rcases this with rfl | rfl | rfl | h
  · omega
  · omega
  · rw [hr5] at hbv
    omega
  · have := Nat.mul_le_mul_right q h
    omega

lemma c17p (p q : ℕ) (hpo : p % 2 = 1) (h13 : 13 ≤ p) (h1 : 8 * p < 3 * q) (h2 : 7 * q < 19 * p)
    (hqr : q % (2 * p) = q - 2 * p) (hr3 : (3 * q) % (2 * p) = 3 * q - 8 * p)
    (hr5 : (5 * q) % (2 * p) = 5 * q - 12 * p) :
    ((Finset.range (17 * p)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card
      = 5 := by
  have e : (Finset.range (17 * p)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)
      = {p, 7 * p, 11 * p, 13 * p, 15 * p} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxl, hxo, ⟨m, rfl⟩, hnw⟩
      have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hpo] at hxo; omega
      have hm : m < 17 := by
        by_contra h
        have := Nat.mul_le_mul_left p (show 17 ≤ m by omega)
        omega
      have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by omega
      clear hxl hxo hm hmo
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · exact absurd ⟨1, by norm_num, by omega, by rw [one_mul]; omega, by omega, by omega⟩ hnw
      · exact absurd ⟨1, by norm_num, by omega, by rw [one_mul]; omega, by omega, by omega⟩ hnw
      · omega
      · exact absurd ⟨3, by norm_num, by omega, by rw [hr3]; omega, by omega, by omega⟩ hnw
      · omega
      · omega
      · omega
    · intro hx
      refine ⟨by omega, by omega, ?_, nw17 p q h13 h1 h2 hr5 x (by omega)⟩
      rcases hx with h | h | h | h | h <;> rw [h]
      all_goals exact dvd_mul_left p _
  rw [e]
  repeat rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [Finset.card_singleton]

lemma d17q (p q : ℕ) (hqo : q % 2 = 1) (h13 : 13 ≤ p) (h1 : 8 * p < 3 * q) (h2 : 7 * q < 19 * p)
    (hqr : q % (2 * p) = q - 2 * p) (hr3 : (3 * q) % (2 * p) = 3 * q - 8 * p)
    (hr5 : (5 * q) % (2 * p) = 5 * q - 12 * p) :
    ((Finset.range (17 * p)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 2 := by
  have e : (Finset.range (17 * p)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p) = {q, 3 * q} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxl, hxo, ⟨m, rfl⟩, hxr⟩
      have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hqo] at hxo; omega
      have hm : m < 7 := by
        by_contra h
        have := Nat.mul_le_mul_left q (show 7 ≤ m by omega)
        omega
      have : m = 1 ∨ m = 3 ∨ m = 5 := by omega
      rcases this with rfl | rfl | rfl
      · omega
      · omega
      · rw [Nat.mul_comm, hr5] at hxr
        omega
    · rintro (h | h) <;> rw [h]
      · exact ⟨by omega, hqo, dvd_refl q, by omega⟩
      · exact ⟨by omega, by omega, dvd_mul_left q 3, by rw [hr3]; omega⟩
  rw [e, Finset.card_pair (by omega)]

theorem II_17p (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hq3 : q % 3 = 1)
    (h1 : 8 * p < 3 * q) (h2 : 7 * q < 19 * p) (hres : p % 5 = 3 ∧ q % 5 = 2) :
    finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hqr := qres p q (by omega) (by omega)
  have hr3 := res3b p q (by omega) (by omega)
  have hr5 := res5b p q (by omega) (by omega)
  have h7 : 18 * p + 15 ≤ 7 * q := by omega
  refine MO487119ST.stretch p q 5 (17 * p) p hp hp2 hq (by omega) (by norm_num) (by norm_num)
    (Or.inr ⟨17, by norm_num, by omega, rfl, rfl, nw17 p q h13 h1 h2 hr5 _ (by omega)⟩) ?_ ?_
  · intro i hi
    exact cop p q _ 18 hp hq (by omega) (by omega) 6 (by omega) (by omega)
  · rw [c17p p q hpo h13 h1 h2 hqr hr3 hr5, d17q p q hqo h13 h1 h2 hqr hr3 hr5]
    exact hdiv17 p q (by omega) (by omega) hres

lemma c5p (p q : ℕ) (hpo : p % 2 = 1) (h13 : 13 ≤ p) (h1 : 2 * p < q) (h2 : 5 * q < 11 * p)
    (hqr : q % (2 * p) = q - 2 * p) (hr3 : (3 * q) % (2 * p) = 3 * q - 6 * p) :
    ((Finset.range (5 * q)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card
      = 3 := by
  have e : (Finset.range (5 * q)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)
      = {p, 5 * p, 9 * p} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxl, hxo, ⟨m, rfl⟩, hnw⟩
      have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hpo] at hxo; omega
      have hm : m < 11 := by
        by_contra h
        have := Nat.mul_le_mul_left p (show 11 ≤ m by omega)
        omega
      have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 := by omega
      clear hxl hxo hm hmo
      rcases this with rfl | rfl | rfl | rfl | rfl
      · omega
      · exact absurd ⟨1, by norm_num, by omega, by rw [one_mul]; omega, by omega, by omega⟩ hnw
      · omega
      · exact absurd ⟨3, by norm_num, by omega, by rw [hr3]; omega, by omega, by omega⟩ hnw
      · omega
    · intro hx
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rcases hx with h | h | h <;> rw [h]
        all_goals exact dvd_mul_left p _
      · rintro ⟨b, hb, -, -, hbq, hbq2⟩
        have : b = 1 ∨ b = 3 ∨ 5 ≤ b := by omega
        rcases this with rfl | rfl | h
        · omega
        · omega
        · have := Nat.mul_le_mul_right q h
          omega
  rw [e]
  repeat rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [Finset.card_singleton]

lemma d5q (p q : ℕ) (hqo : q % 2 = 1) (h13 : 13 ≤ p) (h1 : 2 * p < q) (h2 : 5 * q < 11 * p)
    (hqr : q % (2 * p) = q - 2 * p) (hr3 : (3 * q) % (2 * p) = 3 * q - 6 * p) :
    ((Finset.range (5 * q)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 2 := by
  have e : (Finset.range (5 * q)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p) = {q, 3 * q} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxl, hxo, ⟨m, rfl⟩, -⟩
      have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hqo] at hxo; omega
      have hm : m < 5 := by
        by_contra h
        have := Nat.mul_le_mul_left q (show 5 ≤ m by omega)
        omega
      have : m = 1 ∨ m = 3 := by omega
      rcases this with rfl | rfl
      · omega
      · omega
    · rintro (h | h) <;> rw [h]
      · exact ⟨by omega, hqo, dvd_refl q, by omega⟩
      · exact ⟨by omega, by omega, dvd_mul_left q 3, by rw [hr3]; omega⟩
  rw [e, Finset.card_pair (by omega)]

theorem II_5q (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (h1 : 2 * p < q)
    (h2 : 5 * q < 11 * p) (hne : 13 * p ≠ 6 * q + 7) (hres : p % 5 = 3 ∧ q % 5 = 2) :
    finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hqr := qres p q (by omega) (by omega)
  have hr3 := res3a p q (by omega) (by omega)
  have hr5 := res5a p q (by omega) (by omega)
  refine MO487119ST.stretch p q 5 (5 * q) q hp hp2 hq (by omega) (by norm_num) (by norm_num)
    (Or.inl ⟨5, by norm_num, by omega, by rw [hr5]; omega, rfl, rfl⟩) ?_ ?_
  · intro i hi
    have hne' : 5 * q + q + 1 + 2 * i ≠ 13 * p := by omega
    rcases Nat.lt_or_ge (5 * q + q + 1 + 2 * i) (13 * p) with h | h
    · exact cop p q _ 12 hp hq (by omega) (by omega) 6 (by omega) (by omega)
    · exact cop p q _ 13 hp hq (by omega) (by omega) 6 (by omega) (by omega)
  · rw [c5p p q hpo h13 h1 h2 hqr hr3, d5q p q hqo h13 h1 h2 hqr hr3]
    exact hdiv5q p q (by omega) (by omega) hres

end MO487119IIB

namespace MO487119IIC
open OMA.S_mo_487119

theorem inv (p x k : ℕ) (hp : 0 < p) (h1 : 2 * p * k + p ≤ x) (h2 : x < 2 * p * k + 2 * p) :
    ¬ x % (2 * p) < p := by
  have hd : x / (2 * p) = k := by
    apply Nat.div_eq_of_lt_le
    · have : k * (2 * p) = 2 * p * k := Nat.mul_comm _ _
      omega
    · have : (k + 1) * (2 * p) = 2 * p * k + 2 * p := by ring
      omega
  rw [Nat.mod_eq_sub_mul_div, hd]
  generalize 2 * p * k = A at *
  omega

theorem odd_of (p : ℕ) (hp : p.Prime) (h : 3 ≤ p) : p % 2 = 1 :=
  hp.eq_two_or_odd.resolve_left (by omega)

theorem L1 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hres : p % 5 = 3 ∧ q % 5 = 2)
    (h1 : 2 * p < q) (h2 : 13 * p = 6 * q + 7) : finalB (p * q) ≠ p * q := by
  have ho := odd_of p hp (by omega)
  have hqo := odd_of q hq (by omega)
  have h27 : q ≠ 27 := by rintro rfl; norm_num at hq
  have hp73 : 73 ≤ p := by omega
  apply MO487119GAP.gap_run p q 5 13 hp hq (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro c hc hbc hcb
    have : c = 7 ∨ c = 9 ∨ c = 11 := by omega
    rcases this with rfl | rfl | rfl
    · exact inv p _ 7 (by omega) (by omega) (by omega)
    · exact inv p _ 9 (by omega) (by omega) (by omega)
    · exact inv p _ 11 (by omega) (by omega) (by omega)
  · omega

theorem L2 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hres : p % 5 = 3 ∧ q % 5 = 2)
    (h1 : 11 * p < 5 * q) (h2 : 9 * q < 20 * p) : finalB (p * q) ≠ p * q := by
  apply MO487119GAP.gap_run p q 3 11 hp hq (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro c hc hbc hcb
    have : c = 5 ∨ c = 7 ∨ c = 9 := by omega
    rcases this with rfl | rfl | rfl
    · exact inv p _ 5 (by omega) (by omega) (by omega)
    · exact inv p _ 7 (by omega) (by omega) (by omega)
    · exact inv p _ 9 (by omega) (by omega) (by omega)
  · omega

theorem L3 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hres : p % 5 = 3 ∧ q % 5 = 2)
    (h1 : 20 * p < 9 * q) (h2 : 7 * q < 16 * p) : finalB (p * q) ≠ p * q := by
  have ho := odd_of p hp (by omega)
  have hqo := odd_of q hq (by omega)
  apply MO487119GAP.gap_run p q 3 9 hp hq (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro c hc hbc hcb
    have : c = 5 ∨ c = 7 := by omega
    rcases this with rfl | rfl
    · exact inv p _ 5 (by omega) (by omega) (by omega)
    · exact inv p _ 7 (by omega) (by omega) (by omega)
  · omega

theorem L5 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hres : p % 5 = 3 ∧ q % 5 = 2)
    (h1 : 7 * p < 3 * q) (h2 : 5 * q < 12 * p) : finalB (p * q) ≠ p * q := by
  have ho := odd_of p hp (by omega)
  have hqo := odd_of q hq (by omega)
  apply MO487119GAP.gap_run p q 1 7 hp hq (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro c hc hbc hcb
    have : c = 3 ∨ c = 5 := by omega
    rcases this with rfl | rfl
    · exact inv p _ 3 (by omega) (by omega) (by omega)
    · exact inv p _ 5 (by omega) (by omega) (by omega)
  · omega

theorem L6 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hres : p % 5 = 3 ∧ q % 5 = 2)
    (h1 : 19 * p < 7 * q) (h2 : 9 * q < 25 * p) : finalB (p * q) ≠ p * q := by
  apply MO487119GAP.gap_run p q 3 9 hp hq (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro c hc hbc hcb
    have : c = 5 ∨ c = 7 := by omega
    rcases this with rfl | rfl
    · exact inv p _ 6 (by omega) (by omega) (by omega)
    · exact inv p _ 9 (by omega) (by omega) (by omega)
  · omega


end MO487119IIC

namespace MO487119IID
open OMA.S_mo_487119

theorem inv_gen (x s p k w : ℕ) (h : x + s = 2 * p * k + w) (h1 : p + s ≤ w) (h2 : w < 2 * p + s) :
    ¬ x % (2 * p) < p := by
  generalize hK : 2 * p * k = K at h
  have hx : x = (w - s) + 2 * p * k := by omega
  rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

theorem L4 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h19 : 19 ≤ p) (h5 : ¬ 5 ∣ p - 1)
    (h1 : 16 * p < 7 * q) (h2 : 3 * q < 7 * p) : finalB (p * q) ≠ p * q := by
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨c, hqc⟩ : ∃ c, q = 2 * p + c := ⟨q - 2 * p, by omega⟩
  obtain ⟨d, hpd⟩ : ∃ d, p = 3 * c + d := ⟨p - 3 * c, by omega⟩
  have hco : c % 2 = 1 := by omega
  have hde : d % 2 = 0 := by omega
  have hd2 : 2 ≤ d := by omega
  have hcd : 2 * d < c := by omega
  have hdiv := Nat.div_add_mod c (2 * d)
  have hmod := Nat.mod_lt c (show 0 < 2 * d by omega)
  set i := c / (2 * d) with hi
  generalize hrr : c % (2 * d) = rr at hdiv hmod
  generalize ht : (i + 1) * d = t
  have hid : 2 * d * i = 2 * (i * d) := by ring
  have htd : t = i * d + d := by rw [← ht]; ring
  have hj1 : c < 2 * t := by omega
  have hj2 : 2 * t ≤ c + 2 * d := by omega
  have hti : 2 * (i + 1) ≤ t := by rw [← ht]; nlinarith
  have h5q : 11 * p + 9 ≤ 5 * q := by omega
  refine MO487119GAP.gap_run p q (6 * i + 3) (6 * i + 9) hp hq (by omega) (by omega) h5
    (by omega) (by omega) ?_ (by nlinarith)
  intro m hm hlo hhi
  have hm' : m = 6 * i + 5 ∨ m = 6 * i + 7 := by omega
  rcases hm' with rfl | rfl
  · apply inv_gen _ (2 * t + c) p (7 * i + 5) (2 * p) _ (by omega) (by omega)
    rw [← ht, hqc, hpd]; ring
  · apply inv_gen _ (2 * t) p (7 * i + 7) (2 * p + c) _ (by omega) (by omega)
    rw [← ht, hqc, hpd]; ring

theorem L7 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (h5 : ¬ 5 ∣ p - 1)
    (h1 : 25 * p < 9 * q) (h2 : q < 3 * p) : finalB (p * q) ≠ p * q := by
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨e, hqe⟩ : ∃ e, q + e = 3 * p := ⟨3 * p - q, by omega⟩
  have he2 : 2 ≤ e := by omega
  have h9e : 9 * e < 2 * p := by omega
  have hdiv := Nat.div_add_mod p e
  have hmod := Nat.mod_lt p (show 0 < e by omega)
  have hdm2 := Nat.div_mul_le_self (2 * p) e
  set x := p / e with hx
  set y := 2 * p / e with hy
  generalize hrr : p % e = rr at hdiv hmod
  have hx4 : 4 ≤ x := by
    by_contra hc
    have : e * x ≤ e * 3 := Nat.mul_le_mul_left e (by omega)
    omega
  have hxp : x ≤ p / 2 := Nat.div_le_div_left he2 (by norm_num)
  have hyx : x + 5 ≤ y := by
    rw [hy, Nat.le_div_iff_mul_le (by omega)]
    rcases Nat.lt_or_ge x 5 with h | h
    · have : x = 4 := by omega
      rw [this] at hdiv ⊢
      omega
    · have : 5 * e ≤ x * e := Nat.mul_le_mul_right e h
      nlinarith
  have h5q : 11 * p + 9 ≤ 5 * q := by omega
  have hb6 : x + 6 ≤ min (y + 1) p := by
    rcases le_total (y + 1) p with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  have hlen := Nat.mul_le_mul_right q hb6
  refine MO487119GAP.gap_run p q x (min (y + 1) p) hp hq (by omega) (by omega) h5
    (by omega) (min_le_right _ _) ?_ (by nlinarith)
  intro m hm hlo hhi
  have hmy : m ≤ y := by have := lt_of_lt_of_le hhi (min_le_left _ _); omega
  obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 1 := ⟨m / 2, by omega⟩
  have hA : p < (2 * s + 1) * e := by
    have : (x + 1) * e ≤ (2 * s + 1) * e := Nat.mul_le_mul_right e (by omega)
    nlinarith
  have hB : (2 * s + 1) * e ≤ 2 * p := by
    have : (2 * s + 1) * e ≤ y * e := Nat.mul_le_mul_right e hmy
    omega
  apply inv_gen _ ((2 * s + 1) * e) p (3 * s) (3 * p) _ (by omega) (by omega)
  have : (2 * s + 1) * (q + e) = (2 * s + 1) * (3 * p) := by rw [hqe]
  nlinarith

end MO487119IID

namespace MO487119II
open OMA.S_mo_487119

/-- The whole class p ≡ 3, q ≡ 2 (mod 5) (p, q ≡ 1 mod 3, p ≥ 13): period 0 has an r = 5 witness. -/
theorem II_all (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hpq : p < q) (hp3 : p % 3 = 1)
    (hq3 : q % 3 = 1) (hres : p % 5 = 3 ∧ q % 5 = 2) : finalB (p * q) ≠ p * q := by
  obtain ⟨ha, hb⟩ := hres
  have hpo : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h5 : ¬ 5 ∣ p - 1 := by omega
  rcases Nat.lt_or_ge q (2 * p) with h | h
  · exact MO487119IIA.II_PP p q hp hq h13 hpq hp3 hq3 (Or.inl h) ⟨ha, hb⟩
  rcases Nat.lt_or_ge (3 * p) q with h' | h'
  · exact MO487119IIA.II_PP p q hp hq h13 hpq hp3 hq3 (Or.inr h') ⟨ha, hb⟩
  have h2p : 2 * p < q := by omega
  have h3p : q < 3 * p := by omega
  rcases Nat.lt_or_ge (5 * q) (11 * p) with c1 | c1
  · by_cases hf : 13 * p = 6 * q + 7
    · exact MO487119IIC.L1 p q hp hq h13 ⟨ha, hb⟩ h2p hf
    · exact MO487119IIB.II_5q p q hp hq h13 h2p c1 hf ⟨ha, hb⟩
  rcases Nat.lt_or_ge (9 * q) (20 * p) with c2 | c2
  · exact MO487119IIC.L2 p q hp hq h13 ⟨ha, hb⟩ (by omega) c2
  rcases Nat.lt_or_ge (7 * q) (16 * p) with c3 | c3
  · exact MO487119IIC.L3 p q hp hq h13 ⟨ha, hb⟩ (by omega) c3
  rcases Nat.lt_or_ge (3 * q) (7 * p) with c4 | c4
  · exact MO487119IID.L4 p q hp hq (by omega) h5 (by omega) c4
  rcases Nat.lt_or_ge (5 * q) (12 * p) with c5 | c5
  · exact MO487119IIC.L5 p q hp hq h13 ⟨ha, hb⟩ (by omega) c5
  rcases Nat.lt_or_ge (2 * q) (5 * p) with c6 | c6
  · exact MO487119IIA.II_9p p q hp hq h13 (by omega) c6 ⟨ha, hb⟩
  rcases Nat.lt_or_ge (3 * q) (8 * p) with c7 | c7
  · exact MO487119IIA.II_11p p q hp hq h13 (by omega) c7 ⟨ha, hb⟩
  rcases Nat.lt_or_ge (7 * q) (19 * p) with c8 | c8
  · exact MO487119IIB.II_17p p q hp hq h13 hq3 (by omega) c8 ⟨ha, hb⟩
  rcases Nat.lt_or_ge (9 * q) (25 * p) with c9 | c9
  · exact MO487119IIC.L6 p q hp hq h13 ⟨ha, hb⟩ (by omega) c9
  · exact MO487119IID.L7 p q hp hq h13 h5 (by omega) h3p

end MO487119II

namespace MO487119TS
open OMA.S_mo_487119

theorem exists_invisible (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h11 : 11 ≤ p) (hpq : p < q)
    (hne : q % (2 * p) ≠ 1) : ∃ c, c % 2 = 1 ∧ 3 ≤ c ∧ c + 2 ≤ p ∧ p ≤ (c * q) % (2 * p) := by
  have hpo : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hqo : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
  have hqp : q % p ≠ 0 := by
    intro h
    have hd := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.Prime.eq_one_or_self_of_dvd hq p hd) with h1 | h1 <;> omega
  have hr2 : q % (2 * p) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd q (dvd_mul_right 2 p)]; exact hqo
  have hrp : q % (2 * p) % p = q % p := Nat.mod_mod_of_dvd q (dvd_mul_left p 2)
  have hrlt : q % (2 * p) < 2 * p := Nat.mod_lt _ (by omega)
  have hqplt : q % p < p := Nat.mod_lt _ (by omega)
  have hsplit : q % (2 * p) = q % p ∨ q % (2 * p) = q % p + p := by
    rw [← hrp]
    generalize q % (2 * p) = r at hrlt ⊢
    by_cases h : r < p
    · left; rw [Nat.mod_eq_of_lt h]
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hs : 2 * q % (2 * p) = 2 * (q % p) := Nat.mul_mod_mul_left 2 q p
  have hstep : ∀ c, (c + 2) * q % (2 * p) = (c * q % (2 * p) + 2 * (q % p)) % (2 * p) := by
    intro c; rw [Nat.add_mul, Nat.add_mod, hs]
  have hlt : ∀ c, c * q % (2 * p) < 2 * p := fun c => Nat.mod_lt _ (by omega)
  by_contra hcon
  have hall : ∀ c, c % 2 = 1 → 3 ≤ c → c + 2 ≤ p → c * q % (2 * p) < p := by
    intro c h1 h2 h3
    by_contra h
    exact hcon ⟨c, h1, h2, h3, by omega⟩
  have hr3 := hall 3 (by norm_num) le_rfl (by omega)
  obtain ⟨i, hi⟩ : ∃ i, p = 2 * i + 5 := ⟨(p - 5) / 2, by omega⟩
  rcases Nat.lt_or_ge (2 * (q % p)) p with hsl | hsg
  · have hs4 : 4 ≤ 2 * (q % p) := by
      rcases hsplit with h | h <;> omega
    have key : ∀ j, 3 + 2 * j + 2 ≤ p →
        (3 + 2 * j) * q % (2 * p) = 3 * q % (2 * p) + j * (2 * (q % p)) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have e := ih (by omega)
        have hl := hall (3 + 2 * j) (by omega) (by omega) (by omega)
        rw [e] at hl
        rw [show 3 + 2 * (j + 1) = (3 + 2 * j) + 2 by ring, hstep, e,
          Nat.mod_eq_of_lt (by omega)]
        ring
    have e := key i (by omega)
    have hl := hall (3 + 2 * i) (by omega) (by omega) (by omega)
    have hm : i * 4 ≤ i * (2 * (q % p)) := Nat.mul_le_mul_left i hs4
    omega
  · have hsp : p < 2 * (q % p) := by omega
    have key : ∀ j, 3 + 2 * j + 2 ≤ p →
        (3 + 2 * j) * q % (2 * p) + j * (2 * p - 2 * (q % p)) = 3 * q % (2 * p) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have e := ih (by omega)
        have hl := hall (3 + 2 * j) (by omega) (by omega) (by omega)
        have hl2 := hall (3 + 2 * (j + 1)) (by omega) (by omega) (by omega)
        rw [show 3 + 2 * (j + 1) = (3 + 2 * j) + 2 by ring, hstep] at hl2 ⊢
        have hx := hlt (3 + 2 * j)
        generalize (3 + 2 * j) * q % (2 * p) = x at e hl hl2 hx ⊢
        by_cases hc : x + 2 * (q % p) < 2 * p
        · rw [Nat.mod_eq_of_lt hc] at hl2; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [Nat.add_mul, one_mul]
          omega
    have e := key i (by omega)
    by_cases ht : 4 ≤ 2 * p - 2 * (q % p)
    · have hm : i * 4 ≤ i * (2 * p - 2 * (q % p)) := Nat.mul_le_mul_left i ht
      omega
    · have ha : q % p = p - 1 := by omega
      have hq2 : q % (2 * p) = 2 * p - 1 := by rcases hsplit with h | h <;> omega
      have h3 : 3 * q % (2 * p) = 2 * p - 3 := by
        rw [Nat.mul_mod, hq2, Nat.mod_eq_of_lt (show 3 < 2 * p by omega),
          show 3 * (2 * p - 1) = (2 * p - 3) + 2 * p * 2 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega

theorem T_star (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hp3 : p % 3 = 1)
    (hq3 : q % 3 = 1) (h5 : ¬ 5 ∣ p - 1) (hlen : 11 * p + 9 ≤ 3 * q) (hE : q ≠ 6 * p + 1) :
    finalB (p * q) ≠ p * q := by
  have hpq : p < q := by omega
  by_cases hne : q % (2 * p) = 1
  · have hdm := Nat.div_add_mod q (2 * p)
    rw [hne] at hdm
    generalize q / (2 * p) = k at hdm
    obtain ⟨j, hj⟩ : ∃ j, p = 3 * j + 1 := ⟨p / 3, by omega⟩
    have hq' : q = 6 * (j * k) + 2 * k + 1 := by rw [← hdm, hj]; ring
    have hk3 : k % 3 = 0 := by omega
    have hk2 : 2 ≤ k := by
      by_contra hk
      have : p * k ≤ p * 1 := Nat.mul_le_mul_left p (by omega)
      have : q = 2 * (p * k) + 1 := by rw [← hdm]; ring
      omega
    have hk6 : 6 ≤ k := by
      by_contra hk
      have : k = 3 := by omega
      subst this
      exact hE (by omega)
    have : p * 6 ≤ p * k := Nat.mul_le_mul_left p hk6
    have : q = 2 * (p * k) + 1 := by rw [← hdm]; ring
    exact MO487119GAP.gap_run p q 1 3 hp hq hpq (by omega) h5 (by omega) (by omega)
      (fun c h1 h2 h3 => absurd h3 (by omega)) (by omega)
  · obtain ⟨c, hc1, hc3, hcp, hcv⟩ := exists_invisible p q hp hq (by omega) hpq hne
    have hm : (c + 2) * q = (c - 2 + 1) * q + 3 * q := by
      rw [← Nat.add_mul, show c - 2 + 1 + 3 = c + 2 by omega]
    refine MO487119GAP.gap_run p q (c - 2) (c + 2) hp hq hpq (by omega) h5 (by omega) hcp
      (fun m h1 h2 h3 => ?_) (by omega)
    have : m = c := by omega
    subst this
    omega

end MO487119TS

namespace MO487119IE
open OMA.S_mo_487119

theorem inv_gen (x s p k w : ℕ) (h : x + s = 2 * p * k + w) (h1 : p + s ≤ w) (h2 : w < 2 * p + s) :
    ¬ x % (2 * p) < p := by
  generalize hK : 2 * p * k = K at h
  have hx : x = (w - s) + 2 * p * k := by omega
  rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

theorem inv (p x k : ℕ) (hp : 0 < p) (h1 : 2 * p * k + p ≤ x) (h2 : x < 2 * p * k + 2 * p) :
    ¬ x % (2 * p) < p := by
  have hd : x / (2 * p) = k := by
    apply Nat.div_eq_of_lt_le
    · have : k * (2 * p) = 2 * p * k := Nat.mul_comm _ _
      omega
    · have : (k + 1) * (2 * p) = 2 * p * k + 2 * p := by ring
      omega
  rw [Nat.mod_eq_sub_mul_div, hd]
  generalize 2 * p * k = A at *
  omega

theorem L6g (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (h5 : ¬ 5 ∣ p - 1)
    (h1 : 19 * p < 7 * q) (h2 : 9 * q < 25 * p) : finalB (p * q) ≠ p * q := by
  apply MO487119GAP.gap_run p q 3 9 hp hq (by omega) (by omega) h5 (by omega) (by omega)
  · intro c hc hbc hcb
    have : c = 5 ∨ c = 7 := by omega
    rcases this with rfl | rfl
    · exact inv p _ 6 (by omega) (by omega) (by omega)
    · exact inv p _ 9 (by omega) (by omega) (by omega)
  · omega

theorem L8 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (h5 : ¬ 5 ∣ p - 1)
    (h1 : 8 * p + 3 ≤ 3 * q) (h2 : 4 * q < 11 * p) : finalB (p * q) ≠ p * q := by
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨c, hqc⟩ : ∃ c, q = 2 * p + c := ⟨q - 2 * p, by omega⟩
  obtain ⟨d, hkey⟩ : ∃ d, 3 * c = 2 * p + d := ⟨3 * c - 2 * p, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, 2 * c = p + m := ⟨2 * c - p, by omega⟩
  have hd3 : 3 ≤ d := by omega
  have h4c : 4 * c < 3 * p := by omega
  have hmd : d < m := by omega
  have hdiv := Nat.div_add_mod (m + d - 1) (2 * d)
  have hmod := Nat.mod_lt (m + d - 1) (show 0 < 2 * d by omega)
  generalize hrr : (m + d - 1) % (2 * d) = rr at hdiv hmod
  generalize hj : (m + d - 1) / (2 * d) = j at hdiv
  have hjd : 2 * d * j = 2 * (j * d) := by ring
  generalize ht : j * d = t at hjd
  have hA : m ≤ 2 * t + d := by omega
  have hB : 2 * t < m + d := by omega
  have hj1 : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    subst this
    omega
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h6t : 3 * (i + 1) ≤ t := by rw [← ht]; nlinarith
  have hmul : (i + 1) * (3 * c) = (i + 1) * (2 * p + d) := by rw [hkey]
  have h5q : 11 * p + 9 ≤ 5 * q := by omega
  refine MO487119GAP.gap_run p q (6 * i + 3) (6 * i + 9) hp hq (by omega) (by omega) h5
    (by omega) (by omega) ?_ (by nlinarith)
  intro n hn hlo hhi
  have hn' : n = 6 * i + 5 ∨ n = 6 * i + 7 := by omega
  rcases hn' with rfl | rfl
  · apply inv_gen _ c p (8 * i + 6) (2 * p + 2 * t) _ (by omega) (by omega)
    rw [← ht, hqc]; linarith [hmul, hm, hkey]
  · apply inv_gen _ m p (8 * i + 9) (p + 2 * t + d) _ (by omega) (by omega)
    rw [← ht, hqc]; linarith [hmul, hm, hkey]

end MO487119IE

namespace MO487119IF
open OMA.S_mo_487119

theorem inv (p x k : ℕ) (hp : 0 < p) (h1 : 2 * p * k + p ≤ x) (h2 : x < 2 * p * k + 2 * p) :
    ¬ x % (2 * p) < p := by
  have hd : x / (2 * p) = k := by
    apply Nat.div_eq_of_lt_le
    · have : k * (2 * p) = 2 * p * k := Nat.mul_comm _ _
      omega
    · have : (k + 1) * (2 * p) = 2 * p * k + 2 * p := by ring
      omega
  rw [Nat.mod_eq_sub_mul_div, hd]
  generalize 2 * p * k = A at *
  omega

/-- 3p < q < 10p/3: no q-multiple is visible below 5q (q, 3q have residues p + f, p + 3f mod 2p,
f = q - 3p < p/3), so the gap (0, 5) has length 4q ≥ 11p + 9. -/
theorem L9 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (h5 : ¬ 5 ∣ p - 1)
    (h1 : 3 * p < q) (h2 : 3 * q < 10 * p) : finalB (p * q) ≠ p * q := by
  apply MO487119GAP.gap_run p q 0 5 hp hq (by omega) (by omega) h5 (by omega) (by omega)
  · intro c hc hbc hcb
    have : c = 1 ∨ c = 3 := by omega
    rcases this with rfl | rfl
    · exact inv p _ 1 (by omega) (by omega) (by omega)
    · exact inv p _ 4 (by omega) (by omega) (by omega)
  · omega

end MO487119IF

namespace MO487119IG
open OMA.S_mo_487119

/-- Class (2, 3), q < 6p/5, 7q ≠ 8p + 5: no q-multiple is visible below 8p + 10 (first_run). -/
theorem I_fr (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hpq : p < q) (h1 : 5 * q < 6 * p)
    (hne : 7 * q ≠ 8 * p + 5) (hres : p % 5 = 2 ∧ q % 5 = 3) : finalB (p * q) ≠ p * q := by
  obtain ⟨ha, hb5⟩ := hres
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  apply MO487119SA.first_run p q hp hq hpq (by omega) (by omega)
  intro b hb hbp hv
  by_contra hlt
  rcases Nat.lt_or_ge b 9 with h9 | h9
  · interval_cases b
    · omega
    · exact MO487119IF.inv p _ 0 (by omega) (by omega) (by omega) hv
    · omega
    · exact MO487119IF.inv p _ 1 (by omega) (by omega) (by omega) hv
    · omega
    · exact MO487119IF.inv p _ 2 (by omega) (by omega) (by omega) hv
    · omega
    · rcases Nat.lt_or_ge (7 * q) (8 * p) with h8 | h8
      · exact MO487119IF.inv p _ 3 (by omega) (by omega) (by omega) hv
      · omega
    · omega
  · have := Nat.mul_le_mul_right q h9
    omega

end MO487119IG

namespace MO487119GR
open OMA.S_mo_487119
open Classical

theorem res_r (r K d : ℕ) (hr : r.Prime) (hd : ¬ r ∣ d) : ∃ i, 1 ≤ i ∧ i ≤ r ∧ r ∣ K + i * d := by
  haveI := Fact.mk hr
  have hd' : (d : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hd
  have hx : r ∣ K + (-(K : ZMod r) / d).val * d := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd']
    ring
  have hlt := ZMod.val_lt (-(K : ZMod r) / (d : ZMod r))
  rcases Nat.eq_zero_or_pos (-(K : ZMod r) / (d : ZMod r)).val with h0 | h0
  · rw [h0, Nat.zero_mul, Nat.add_zero] at hx
    exact ⟨r, hr.one_le, le_rfl, Dvd.dvd.add hx (Dvd.intro _ rfl)⟩
  · exact ⟨_, h0, hlt.le, hx⟩

theorem cop_r (p q b b' a j r : ℕ) (hp : p.Prime) (hq : q.Prime) (hrp : 2 * r + 1 ≤ p) (hj : j < r)
    (hnone : ∀ c, c % 2 = 1 → b < c → c < b' → ¬ (c * q) % (2 * p) < p)
    (ha : a % 2 = 1) (hlo : (b + 1) * q < a * p) (hhi : a * p + p + 2 * r ≤ b' * q) :
    Nat.gcd (a * p + p + 1 + 2 * j) (p * q) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  have hw1 : (2 * k + 1) * p + p + 1 + 2 * j = (1 + 2 * j) + (2 * p) * (k + 1) := by ring
  have hw2 : (2 * k + 1) * p + p + 1 + 2 * j = (1 + 2 * j) + p * (2 * (k + 1)) := by ring
  have hw3 : (2 * k + 1) * p + p + 1 + 2 * j = (1 + 2 * j) + 2 * (p * (k + 1)) := by ring
  have hmod : ((2 * k + 1) * p + p + 1 + 2 * j) % (2 * p) = 1 + 2 * j := by
    rw [hw1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have hm : ((2 * k + 1) * p + p + 1 + 2 * j) % p = 1 + 2 * j := by
      rw [hw2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    omega
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    rintro ⟨m, hm⟩
    have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by
      intro h2; rw [h2] at hm; omega)
    have hmo : m % 2 = 1 := by
      have hwo : ((2 * k + 1) * p + p + 1 + 2 * j) % 2 = 1 := by omega
      rw [hm, Nat.mul_mod, hqo] at hwo
      omega
    have hbm : b + 1 < m := by
      have : (b + 1) * q < m * q := by rw [Nat.mul_comm m q]; omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hmb : m < b' := by
      have : m * q < b' * q := by rw [Nat.mul_comm m q]; omega
      exact Nat.lt_of_mul_lt_mul_right this
    apply hnone m hmo (by omega) hmb
    rw [Nat.mul_comm m q, ← hm, hmod]
    omega

theorem gap_run_r (p q r b b' : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrp : 2 * r + 1 ≤ p) (h5 : ¬ r ∣ p - 1) (hb'p : b' ≤ p)
    (hnone : ∀ c, c % 2 = 1 → b < c → c < b' → ¬ (c * q) % (2 * p) < p)
    (hlen : (b + 1) * q + (2 * r + 1) * p + 2 * r - 1 ≤ b' * q) :
    finalB (p * q) ≠ p * q := by
  have hr2le := hr.two_le
  have erp : (2 * r + 1) * p = 2 * (r * p) + p := by ring
  have hrp1 : 1 * p ≤ r * p := Nat.mul_le_mul_right p (by omega)
  have hp2 : p ≠ 2 := by omega
  have hp0 : 0 < p := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hbb1 : b + 1 < b' := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_right q h
    omega
  have hnd : ¬ p ∣ (b + 1) * q := by
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · have := Nat.le_of_dvd (by omega) h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).1 h
      omega
  have hb'q : b' * q ≤ p * q := Nat.mul_le_mul_right q hb'p
  obtain ⟨a1, ha1, hlo1, hhi1⟩ := MO487119GAP.first_odd ((b + 1) * q) p hp0 hnd
  have hA : ∀ t, t + 1 ≤ r → (b + 1) * q < (a1 + 2 * t) * p ∧ (a1 + 2 * t) * p + p + 2 * r ≤ b' * q ∧
      (t + 2 ≤ r → (a1 + 2 * t) * p + 2 * p ≤ b' * q) := by
    intro t ht
    have e : (a1 + 2 * t) * p = a1 * p + 2 * (t * p) := by ring
    have h1 : (t + 1) * p ≤ r * p := Nat.mul_le_mul_right p ht
    have e1 : (t + 1) * p = t * p + p := by ring
    refine ⟨by omega, by omega, fun ht4 => ?_⟩
    have h2 : (t + 2) * p ≤ r * p := Nat.mul_le_mul_right p ht4
    have e2 : (t + 2) * p = t * p + 2 * p := by ring
    omega
  have key : ∀ t, t + 1 ≤ r →
      ((Finset.range ((a1 + 2 * t) * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ c, c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p ∧ c * q < x ∧ x < c * q + q)).card
      = ((Finset.range (a1 * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ c, c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p ∧ c * q < x ∧ x < c * q + q)).card
        + t ∧
      ((Finset.range ((a1 + 2 * t) * p)).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card
      = ((Finset.range (a1 * p)).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      obtain ⟨hl, _, hh⟩ := hA t (by omega)
      have e : (a1 + 2 * (t + 1)) * p = (a1 + 2 * t) * p + 2 * p := by ring
      rw [e, MO487119GAP.pstep p q b b' (a1 + 2 * t) hpo hp0 hnone (by omega) hl (hh (by omega)),
        MO487119GAP.qstep p q b b' (a1 + 2 * t) hnone hl (hh (by omega)), ih1, ih2]
      exact ⟨by omega, rfl⟩
  obtain ⟨i, hi1, hi5, hi⟩ := res_r r (2 * (p * q) - 1 + (p - 1) *
      ((Finset.range (a1 * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ c, c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p ∧ c * q < x ∧ x < c * q + q)).card
      + (q - 1) *
      ((Finset.range (a1 * p)).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card)
      (p - 1) hr h5
  obtain ⟨s, rfl⟩ : ∃ s, i = s + 1 := ⟨i - 1, by omega⟩
  obtain ⟨hl, hh, _⟩ := hA s (by omega)
  obtain ⟨k1, k2⟩ := key s (by omega)
  apply MO487119ST.stretch p q r ((a1 + 2 * s) * p) p hp hp2 hq hpq hr hr2
  · right
    refine ⟨a1 + 2 * s, by omega, ?_, rfl, rfl, MO487119GAP.nw p q b b' _ hnone hl (by omega)⟩
    have : (a1 + 2 * s) * p < q * p := by rw [Nat.mul_comm q p]; omega
    exact Nat.lt_of_mul_lt_mul_right this
  · intro j hj
    exact cop_r p q b b' (a1 + 2 * s) j r hp hq hrp hj hnone (by omega) hl hh
  · rw [k1, k2]
    generalize ((Finset.range (a1 * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ c, c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p ∧ c * q < x ∧ x < c * q + q)).card
      = P1 at hi ⊢
    generalize ((Finset.range (a1 * p)).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card
      = Q1 at hi ⊢
    generalize 2 * (p * q) - 1 = E at hi ⊢
    generalize p - 1 = d at hi ⊢
    have e : E + (d * (P1 + s) + (q - 1) * Q1 + d) = E + d * P1 + (q - 1) * Q1 + (s + 1) * d := by
      ring
    rw [e]
    exact hi


/-- r-version of T_star: an odd prime r with 2r + 1 ≤ p, r ∤ p - 1, 3q ≥ (2r + 1) p + 2r - 1, q mod 2p ≠ 1. -/
theorem T_star_r (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (h11 : 11 ≤ p) (hpq : p < q) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrp : 2 * r + 1 ≤ p) (h5 : ¬ r ∣ p - 1)
    (hlen : (2 * r + 1) * p + 2 * r - 1 ≤ 3 * q) (hne : q % (2 * p) ≠ 1) : finalB (p * q) ≠ p * q := by
  obtain ⟨c, hc, hc3, hcp, hinv⟩ := MO487119TS.exists_invisible p q hp hq h11 hpq hne
  have e1 : (c - 2 + 1) * q = c * q - q := by
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
    have : (k + 2 - 2 + 1) * q = (k + 2) * q - q := by
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.add_mul]; omega
    exact this
  have e2 : (c + 2) * q = c * q + 2 * q := by ring
  have hcq : q ≤ c * q := Nat.le_mul_of_pos_left q (by omega)
  apply gap_run_r p q r (c - 2) (c + 2) hp hq hpq hr hr2 hrp h5 (by omega)
  · intro m hm h1 h2 hv
    have : m = c := by omega
    subst this
    omega
  · omega

end MO487119GR

namespace MO487119I9
open OMA.S_mo_487119
open Classical

lemma resk (p x k : ℕ) (h1 : 2 * p * k ≤ x) (h2 : x < 2 * p * k + 2 * p) :
    x % (2 * p) = x - 2 * p * k := by
  have e : x = (x - 2 * p * k) + 2 * p * k := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

lemma hdiv9 (p q : ℕ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hres : p % 5 = 2 ∧ q % 5 = 3) :
    5 ∣ 2 * (p * q) - 1 + ((p - 1) * 3 + (q - 1) * 2 + (q - 1)) := by
  have hn : (p * q) % 5 = 1 := by rw [Nat.mul_mod, hres.1, hres.2]
  have hn1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  apply Nat.dvd_of_mod_eq_zero
  generalize p * q = n at hn hn1
  omega

lemma c9p (p q : ℕ) (hpo : p % 2 = 1) (h13 : 13 ≤ p) (h1 : 6 * p < 5 * q) (h2 : 9 * q < 11 * p)
    (hpq : p < q) (hq1 : q % (2 * p) = q) (hr3 : (3 * q) % (2 * p) = 3 * q - 2 * p)
    (hr5 : (5 * q) % (2 * p) = 5 * q - 6 * p) (hr7 : (7 * q) % (2 * p) = 7 * q - 8 * p) :
    ((Finset.range (9 * q)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card
      = 3 := by
  have e : (Finset.range (9 * q)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)
      = {p, 3 * p, 5 * p} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxl, hxo, ⟨m, rfl⟩, hnw⟩
      have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hpo] at hxo; omega
      have hm : m < 11 := by
        by_contra h
        have := Nat.mul_le_mul_left p (show 11 ≤ m by omega)
        omega
      have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 := by omega
      clear hxl hxo hm hmo
      rcases this with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · exact absurd ⟨5, by norm_num, by omega, by rw [hr5]; omega, by omega, by omega⟩ hnw
      · exact absurd ⟨7, by norm_num, by omega, by rw [hr7]; omega, by omega, by omega⟩ hnw
    · intro hx
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rcases hx with h | h | h <;> rw [h]
        all_goals exact dvd_mul_left p _
      · rintro ⟨b, hb, -, hbv, hbq, hbq2⟩
        have : b = 1 ∨ b = 3 ∨ 5 ≤ b := by omega
        rcases this with rfl | rfl | h
        · rw [one_mul, hq1] at hbv
          omega
        · rw [hr3] at hbv
          omega
        · have := Nat.mul_le_mul_right q h
          omega
  rw [e]
  repeat rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [Finset.card_singleton]

lemma d9q (p q : ℕ) (hqo : q % 2 = 1) (h13 : 13 ≤ p) (h1 : 6 * p < 5 * q) (h2 : 9 * q < 11 * p)
    (hpq : p < q) (hq1 : q % (2 * p) = q) (hr3 : (3 * q) % (2 * p) = 3 * q - 2 * p)
    (hr5 : (5 * q) % (2 * p) = 5 * q - 6 * p) (hr7 : (7 * q) % (2 * p) = 7 * q - 8 * p) :
    ((Finset.range (9 * q)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 2 := by
  have e : (Finset.range (9 * q)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p) = {5 * q, 7 * q} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxl, hxo, ⟨m, rfl⟩, hxr⟩
      have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hqo] at hxo; omega
      have hm : m < 9 := by
        by_contra h
        have := Nat.mul_le_mul_left q (show 9 ≤ m by omega)
        omega
      have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [mul_one, hq1] at hxr
        omega
      · rw [Nat.mul_comm, hr3] at hxr
        omega
      · omega
      · omega
    · rintro (h | h) <;> rw [h]
      · exact ⟨by omega, by omega, dvd_mul_left q 5, by rw [hr5]; omega⟩
      · exact ⟨by omega, by omega, dvd_mul_left q 7, by rw [hr7]; omega⟩
  rw [e, Finset.card_pair (by omega)]

theorem I_9q (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (h1 : 6 * p < 5 * q)
    (h2 : 9 * q < 11 * p) (hres : p % 5 = 2 ∧ q % 5 = 3) : finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hpq : p < q := by omega
  have hq1 : q % (2 * p) = q := Nat.mod_eq_of_lt (by omega)
  have hr3 : (3 * q) % (2 * p) = 3 * q - 2 * p := by
    have := resk p (3 * q) 1 (by omega) (by omega); rw [this]; omega
  have hr5 : (5 * q) % (2 * p) = 5 * q - 6 * p := by
    have := resk p (5 * q) 3 (by omega) (by omega); rw [this]; omega
  have hr7 : (7 * q) % (2 * p) = 7 * q - 8 * p := by
    have := resk p (7 * q) 4 (by omega) (by omega); rw [this]; omega
  have hr9 : (9 * q) % (2 * p) = 9 * q - 10 * p := by
    have := resk p (9 * q) 5 (by omega) (by omega); rw [this]; omega
  refine MO487119ST.stretch p q 5 (9 * q) q hp hp2 hq hpq (by norm_num) (by norm_num)
    (Or.inl ⟨9, by norm_num, by omega, by rw [hr9]; omega, rfl, rfl⟩) ?_ ?_
  · intro i hi
    exact MO487119IIB.cop p q _ 12 hp hq (by omega) (by omega) 10 (by omega) (by omega)
  · rw [c9p p q hpo h13 h1 h2 hpq hq1 hr3 hr5 hr7, d9q p q hqo h13 h1 h2 hpq hq1 hr3 hr5 hr7]
    exact hdiv9 p q (by omega) (by omega) hres

end MO487119I9

namespace MO487119I13
open OMA.S_mo_487119
open Classical

lemma rmod (q p k : ℕ) (h1 : 2 * p * k ≤ q) (h2 : q < 2 * p * k + 2 * p) :
    q % (2 * p) = q - 2 * p * k := by
  have e : q = (q - 2 * p * k) + 2 * p * k := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

lemma nw13 (p q : ℕ) (h1 : 11 * p < 9 * q) (h2 : 7 * q < 9 * p)
    (hr3 : (3 * q) % (2 * p) = 3 * q - 2 * p * 1) (x : ℕ)
    (hx : x = p ∨ x = 3 * p ∨ x = 5 * p ∨ x = 11 * p ∨ x = 13 * p) :
    ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q := by
  rintro ⟨b, hb, -, hbv, hbq, hbq2⟩
  have : b = 1 ∨ b = 3 ∨ b = 9 ∨ (5 ≤ b ∧ b ≤ 7) ∨ 11 ≤ b := by omega
  rcases this with rfl | rfl | rfl | ⟨h, h'⟩ | h
  · omega
  · rw [hr3] at hbv
    omega
  · omega
  · have := Nat.mul_le_mul_right q h
    have := Nat.mul_le_mul_right q h'
    omega
  · have := Nat.mul_le_mul_right q h
    omega

lemma c13p (p q : ℕ) (hpo : p % 2 = 1) (h13 : 13 ≤ p) (h1 : 11 * p < 9 * q) (h2 : 7 * q < 9 * p)
    (hr3 : (3 * q) % (2 * p) = 3 * q - 2 * p * 1)
    (hr5 : (5 * q) % (2 * p) = 5 * q - 2 * p * 3)
    (hr7 : (7 * q) % (2 * p) = 7 * q - 2 * p * 4) :
    ((Finset.range (13 * p)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card
      = 4 := by
  have e : (Finset.range (13 * p)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)
      = {p, 3 * p, 5 * p, 11 * p} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxl, hxo, ⟨m, rfl⟩, hnw⟩
      have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hpo] at hxo; omega
      have hm : m < 13 := by
        by_contra h
        have := Nat.mul_le_mul_left p (show 13 ≤ m by omega)
        omega
      have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 := by omega
      clear hxl hxo hm hmo
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · exact absurd ⟨5, by norm_num, by omega, by rw [hr5]; omega, by omega, by omega⟩ hnw
      · exact absurd ⟨7, by norm_num, by omega, by rw [hr7]; omega, by omega, by omega⟩ hnw
      · omega
    · intro hx
      refine ⟨by omega, by omega, ?_, nw13 p q h1 h2 hr3 x (by omega)⟩
      rcases hx with h | h | h | h <;> rw [h]
      all_goals exact dvd_mul_left p _
  rw [e]
  repeat rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [Finset.card_singleton]

lemma d13q (p q : ℕ) (hqo : q % 2 = 1) (h13 : 13 ≤ p) (h1 : 11 * p < 9 * q) (h2 : 7 * q < 9 * p)
    (hqr : q % (2 * p) = q - 2 * p * 0)
    (hr3 : (3 * q) % (2 * p) = 3 * q - 2 * p * 1)
    (hr5 : (5 * q) % (2 * p) = 5 * q - 2 * p * 3)
    (hr7 : (7 * q) % (2 * p) = 7 * q - 2 * p * 4)
    (hr9 : (9 * q) % (2 * p) = 9 * q - 2 * p * 5) :
    ((Finset.range (13 * p)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 2 := by
  have e : (Finset.range (13 * p)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p) = {5 * q, 7 * q} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxl, hxo, ⟨m, rfl⟩, hxr⟩
      have hmo : m % 2 = 1 := by rw [Nat.mul_mod, hqo] at hxo; omega
      have hm : m < 11 := by
        by_contra h
        have := Nat.mul_le_mul_left q (show 11 ≤ m by omega)
        omega
      have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · rw [Nat.mul_one, hqr] at hxr
        omega
      · rw [Nat.mul_comm, hr3] at hxr
        omega
      · omega
      · omega
      · rw [Nat.mul_comm, hr9] at hxr
        omega
    · rintro (h | h) <;> rw [h]
      · exact ⟨by omega, by omega, dvd_mul_left q 5, by rw [hr5]; omega⟩
      · exact ⟨by omega, by omega, dvd_mul_left q 7, by rw [hr7]; omega⟩
  rw [e, Finset.card_pair (by omega)]

lemma hdiv13 (p q : ℕ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hres : p % 5 = 2 ∧ q % 5 = 3) :
    5 ∣ 2 * (p * q) - 1 + ((p - 1) * 4 + (q - 1) * 2 + (p - 1)) := by
  have hn : (p * q) % 5 = 1 := by rw [Nat.mul_mod, hres.1, hres.2]
  have hn1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  apply Nat.dvd_of_mod_eq_zero
  generalize p * q = n at hn hn1
  omega

theorem I_13p (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hp3 : p % 3 = 1)
    (hq3 : q % 3 = 1) (h1 : 11 * p < 9 * q) (h2 : 7 * q < 9 * p)
    (hres : p % 5 = 2 ∧ q % 5 = 3) : finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hqr := rmod q p 0 (by omega) (by omega)
  have hr3 := rmod (3 * q) p 1 (by omega) (by omega)
  have hr5 := rmod (5 * q) p 3 (by omega) (by omega)
  have hr7 := rmod (7 * q) p 4 (by omega) (by omega)
  have hr9 := rmod (9 * q) p 5 (by omega) (by omega)
  have h37 : 37 ≤ p := by omega
  refine MO487119ST.stretch p q 5 (13 * p) p hp hp2 hq (by omega) (by norm_num) (by norm_num)
    (Or.inr ⟨13, by norm_num, by omega, rfl, rfl, nw13 p q h1 h2 hr3 _ (by omega)⟩) ?_ ?_
  · intro i hi
    have hne : 13 * p + p + 1 + 2 * i ≠ 11 * q := by omega
    rcases Nat.lt_or_ge (13 * p + p + 1 + 2 * i) (11 * q) with h | h
    · exact MO487119IIB.cop p q _ 14 hp hq (by omega) (by omega) 10 (by omega) (by omega)
    · exact MO487119IIB.cop p q _ 14 hp hq (by omega) (by omega) 11 (by omega) (by omega)
  · rw [c13p p q hpo h13 h1 h2 hr3 hr5 hr7, d13q p q hqo h13 h1 h2 hqr hr3 hr5 hr7 hr9]
    exact hdiv13 p q (by omega) (by omega) hres

end MO487119I13

namespace MO487119PF
open OMA.S_mo_487119
open Classical

lemma gcd1 (p q x : ℕ) (hp : p.Prime) (hq : q.Prime) (hnp : ¬ p ∣ x) (hnq : ¬ q ∣ x) :
    Nat.gcd x (p * q) = 1 := by
  apply Nat.Coprime.mul_right
  · exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnp).symm
  · exact ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnq).symm

lemma nqd (q b x : ℕ) (h1 : b * q < x) (h2 : x < b * q + q) : ¬ q ∣ x := by
  rintro ⟨m, rfl⟩
  have e1 : b < m := by
    have : b * q < m * q := by rw [Nat.mul_comm m q]; exact h1
    exact Nat.lt_of_mul_lt_mul_right this
  have e2 : m < b + 1 := by
    have : m * q < (b + 1) * q := by rw [Nat.mul_comm m q, Nat.add_mul, one_mul]; exact h2
    exact Nat.lt_of_mul_lt_mul_right this
  omega

lemma nqd2 (q b x : ℕ) (h1 : b * q + q < x) (h2 : x < b * q + 3 * q) (h3 : x ≠ b * q + 2 * q) :
    ¬ q ∣ x := by
  rintro ⟨m, rfl⟩
  have e1 : b + 1 < m := by
    have : (b + 1) * q < m * q := by rw [Nat.mul_comm m q, Nat.add_mul, one_mul]; exact h1
    exact Nat.lt_of_mul_lt_mul_right this
  have e2 : m < b + 3 := by
    have e : (b + 3) * q = b * q + 3 * q := by ring
    have : m * q < (b + 3) * q := by rw [Nat.mul_comm m q, e]; exact h2
    exact Nat.lt_of_mul_lt_mul_right this
  have : m = b + 2 := by omega
  subst this
  apply h3
  ring

lemma hdg (p q P Q g : ℕ) (hp1 : p % 5 = 1) (hq0 : 1 ≤ q) (hg : 1 ≤ g)
    (h : (2 * (p * q) + (q - 1) * Q + g) % 5 = 2) :
    5 ∣ 2 * (p * q) - 1 + ((p - 1) * P + (q - 1) * Q + (g - 1)) := by
  obtain ⟨k, hk⟩ : ∃ k, p - 1 = 5 * k := ⟨(p - 1) / 5, by omega⟩
  have n1 : 1 ≤ p * q := Nat.mul_pos (by omega) (by omega)
  rw [hk, mul_assoc]
  apply Nat.dvd_of_mod_eq_zero
  generalize k * P = s
  generalize (q - 1) * Q = t at h ⊢
  generalize p * q = n at h n1 ⊢
  omega

lemma qmem (p q v x : ℕ) (hqo : q % 2 = 1) :
    x ∈ (Finset.range v).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p) ↔
      ∃ c, c % 2 = 1 ∧ c * q < v ∧ (c * q) % (2 * p) < p ∧ x = c * q := by
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hx, hxo, ⟨m, rfl⟩, hr⟩
    refine ⟨m, ?_, by rw [Nat.mul_comm]; exact hx, by rw [Nat.mul_comm]; exact hr, Nat.mul_comm _ _⟩
    rw [Nat.mul_mod, hqo] at hxo
    omega
  · rintro ⟨c, hc, h1, h2, rfl⟩
    refine ⟨h1, ?_, Dvd.intro_left c rfl, h2⟩
    rw [Nat.mul_mod, hc, hqo]

lemma nowin (p q b a : ℕ) (hb : b % 2 = 1)
    (hall : ∀ c, c % 2 = 1 → c < b → (c * q) % (2 * p) < p → c * q + q ≤ a * p)
    (hlo : b * q + q < a * p) (hhi : a * p < b * q + 2 * q) :
    ¬ ∃ c, c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p ∧ c * q < a * p ∧ a * p < c * q + q := by
  rintro ⟨c, hc, -, hcv, h1, h2⟩
  rcases Nat.lt_or_ge c b with h | h
  · have := hall c hc h hcv
    omega
  · rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'
      omega
    · have h3 : b + 2 ≤ c := by omega
      have := Nat.mul_le_mul_right q h3
      have e : (b + 2) * q = b * q + 2 * q := by ring
      omega

lemma c0 (p q b1 : ℕ) (hqo : q % 2 = 1)
    (hmin : ∀ c, c % 2 = 1 → c < b1 → ¬ (c * q) % (2 * p) < p) :
    ((Finset.range (b1 * q)).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  rw [qmem p q _ x hqo] at hx
  obtain ⟨c, hc, h1, h2, -⟩ := hx
  exact hmin c hc (Nat.lt_of_mul_lt_mul_right h1) h2

lemma c1 (p q b1 v : ℕ) (hqo : q % 2 = 1) (hb1o : b1 % 2 = 1) (hb1v : (b1 * q) % (2 * p) < p)
    (hmin : ∀ c, c % 2 = 1 → c < b1 → ¬ (c * q) % (2 * p) < p)
    (hnone : ∀ c, c % 2 = 1 → b1 < c → c * q < v → ¬ (c * q) % (2 * p) < p)
    (hlo : b1 * q < v) :
    ((Finset.range v).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨b1 * q, ?_⟩
  ext x
  rw [qmem p q _ x hqo, Finset.mem_singleton]
  constructor
  · rintro ⟨c, hc, h1, h2, rfl⟩
    have : c = b1 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact hmin c hc h h2
      · exact hnone c hc h h1 h2
    rw [this]
  · rintro rfl
    exact ⟨b1, hb1o, hlo, hb1v, rfl⟩

lemma c2 (p q b1 b2 v : ℕ) (hqo : q % 2 = 1) (hb1o : b1 % 2 = 1) (hb1v : (b1 * q) % (2 * p) < p)
    (hb2o : b2 % 2 = 1) (hb2v : (b2 * q) % (2 * p) < p) (h12 : b1 < b2)
    (hmin : ∀ c, c % 2 = 1 → c < b1 → ¬ (c * q) % (2 * p) < p)
    (hmid : ∀ c, c % 2 = 1 → b1 < c → c < b2 → ¬ (c * q) % (2 * p) < p)
    (hnone : ∀ c, c % 2 = 1 → b2 < c → c * q < v → ¬ (c * q) % (2 * p) < p)
    (hlo : b2 * q < v) (hq0 : 0 < q) :
    ((Finset.range v).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 2 := by
  have hne : b1 * q ≠ b2 * q := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right h12 hq0)
  have hlo1 : b1 * q < v := lt_trans (Nat.mul_lt_mul_of_pos_right h12 hq0) hlo
  rw [Finset.card_eq_two]
  refine ⟨b1 * q, b2 * q, hne, ?_⟩
  ext x
  rw [qmem p q _ x hqo, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨c, hc, h1, h2, rfl⟩
    rcases Nat.lt_trichotomy c b1 with h | h | h
    · exact absurd h2 (hmin c hc h)
    · left; rw [h]
    · rcases Nat.lt_trichotomy c b2 with h' | h' | h'
      · exact absurd h2 (hmid c hc h h')
      · right; rw [h']
      · exact absurd h2 (hnone c hc h' h1)
  · rintro (rfl | rfl)
    · exact ⟨b1, hb1o, hlo1, hb1v, rfl⟩
    · exact ⟨b2, hb2o, hlo, hb2v, rfl⟩

theorem PF4 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hpq : p < q) (h1 : p % 5 = 1)
    (h4 : q % 5 = 4) (hne : q ≠ p + 18) (hne8 : q ≠ p + 8)
    (hv : ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p) :
    finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hn : (p * q) % 5 = 4 := by rw [Nat.mul_mod, h1, h4]
  obtain ⟨b1, ⟨hb1o, hb1p, hb1v⟩, hmin'⟩ : ∃ b1, (b1 % 2 = 1 ∧ b1 < p ∧ (b1 * q) % (2 * p) < p) ∧
      ∀ c, c < b1 → ¬ (c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p) :=
    ⟨Nat.find hv, Nat.find_spec hv, fun c hc => Nat.find_min hv hc⟩
  have hmin : ∀ c, c % 2 = 1 → c < b1 → ¬ (c * q) % (2 * p) < p :=
    fun c hc hcb hcv => hmin' c hcb ⟨hc, by omega, hcv⟩
  have hBo : (b1 * q) % 2 = 1 := by rw [Nat.mul_mod, hb1o, hqo]
  have hBlt : b1 * q + 2 * q ≤ p * q := by
    have := Nat.mul_le_mul_right q (show b1 + 2 ≤ p by omega)
    have e : (b1 + 2) * q = b1 * q + 2 * q := by ring
    omega
  by_cases hA : ∀ i, i < 5 → ¬ p ∣ b1 * q + q + 1 + 2 * i
  · refine MO487119ST.stretch p q 5 (b1 * q) q hp hp2 hq hpq Nat.prime_five (by norm_num)
      (Or.inl ⟨b1, hb1o, hb1p, hb1v, rfl, rfl⟩) ?_ ?_
    · intro i hi
      exact gcd1 p q _ hp hq (hA i hi) (nqd q (b1 + 1) _ (by rw [Nat.add_mul, one_mul]; omega)
        (by rw [Nat.add_mul, one_mul]; omega))
    · rw [c0 p q b1 hqo hmin]
      apply hdg p q _ 0 q h1 (by omega) (by omega)
      generalize p * q = n at hn ⊢
      omega
  · push Not at hA
    obtain ⟨i0, hi0, a, ha⟩ := hA
    rw [Nat.mul_comm p a] at ha
    have hao : a % 2 = 1 := by
      have hx : (a * p) % 2 = 1 := by omega
      rw [Nat.mul_mod, hpo] at hx
      omega
    have haq : a < q := by
      have : a * p < q * p := by rw [Nat.mul_comm q p]; omega
      exact Nat.lt_of_mul_lt_mul_right this
    refine MO487119ST.stretch p q 5 (a * p) p hp hp2 hq hpq Nat.prime_five (by norm_num)
      (Or.inr ⟨a, hao, haq, rfl, rfl,
        nowin p q b1 a hb1o (fun c hc hcb hcv => absurd hcv (hmin c hc hcb)) (by omega)
          (by omega)⟩) ?_ ?_
    · intro i hi
      have hpm : (a * p + p + 1 + 2 * i) % p = 1 + 2 * i := by
        have e : a * p + p + 1 + 2 * i = (1 + 2 * i) + p * (a + 1) := by ring
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      refine gcd1 p q _ hp hq ?_ (nqd2 q b1 _ (by omega) (by omega) (by omega))
      rw [Nat.dvd_iff_mod_eq_zero, hpm]
      omega
    · rw [c1 p q b1 (a * p) hqo hb1o hb1v hmin (fun c hc hcb hcq _ => by
        have := Nat.mul_le_mul_right q (show b1 + 2 ≤ c by omega)
        have e : (b1 + 2) * q = b1 * q + 2 * q := by ring
        omega) (by omega)]
      apply hdg p q _ 1 p h1 (by omega) (by omega)
      generalize p * q = n at hn ⊢
      omega

theorem PF2 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hpq : p < q) (h1 : p % 5 = 1)
    (h2 : q % 5 = 2) (hne : q ≠ p + 6) (hne16 : q ≠ p + 16)
    (hv : ∃ b c, b < c ∧ b % 2 = 1 ∧ (b * q) % (2 * p) < p ∧ c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p) :
    finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hn : (p * q) % 5 = 2 := by rw [Nat.mul_mod, h1, h2]
  obtain ⟨b0, c0', hbc, hb0o, hb0v, hc0o, hc0p, hc0v⟩ := hv
  have hv1 : ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p := ⟨b0, hb0o, by omega, hb0v⟩
  obtain ⟨b1, ⟨hb1o, hb1p, hb1v⟩, hmin'⟩ : ∃ b1, (b1 % 2 = 1 ∧ b1 < p ∧ (b1 * q) % (2 * p) < p) ∧
      ∀ c, c < b1 → ¬ (c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p) :=
    ⟨Nat.find hv1, Nat.find_spec hv1, fun c hc => Nat.find_min hv1 hc⟩
  have hmin : ∀ c, c % 2 = 1 → c < b1 → ¬ (c * q) % (2 * p) < p :=
    fun c hc hcb hcv => hmin' c hcb ⟨hc, by omega, hcv⟩
  have hb10 : b1 ≤ b0 := by
    by_contra h
    exact hmin b0 hb0o (by omega) hb0v
  have hv2 : ∃ b, (b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p) ∧ b1 < b :=
    ⟨c0', ⟨hc0o, hc0p, hc0v⟩, by omega⟩
  obtain ⟨b2, ⟨⟨hb2o, hb2p, hb2v⟩, h12⟩, hmid'⟩ : ∃ b2,
      ((b2 % 2 = 1 ∧ b2 < p ∧ (b2 * q) % (2 * p) < p) ∧ b1 < b2) ∧
      ∀ c, c < b2 → ¬ ((c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p) ∧ b1 < c) :=
    ⟨Nat.find hv2, Nat.find_spec hv2, fun c hc => Nat.find_min hv2 hc⟩
  have hmid : ∀ c, c % 2 = 1 → b1 < c → c < b2 → ¬ (c * q) % (2 * p) < p :=
    fun c hc hbc hcb hcv => hmid' c hcb ⟨⟨hc, by omega, hcv⟩, hbc⟩
  have hBo : (b2 * q) % 2 = 1 := by rw [Nat.mul_mod, hb2o, hqo]
  have hBlt : b2 * q + 2 * q ≤ p * q := by
    have := Nat.mul_le_mul_right q (show b2 + 2 ≤ p by omega)
    have e : (b2 + 2) * q = b2 * q + 2 * q := by ring
    omega
  have h12q : b1 * q + q ≤ b2 * q := by
    have := Nat.mul_le_mul_right q (show b1 + 1 ≤ b2 by omega)
    rw [Nat.add_mul, one_mul] at this
    exact this
  by_cases hA : ∀ i, i < 5 → ¬ p ∣ b2 * q + q + 1 + 2 * i
  · refine MO487119ST.stretch p q 5 (b2 * q) q hp hp2 hq hpq Nat.prime_five (by norm_num)
      (Or.inl ⟨b2, hb2o, hb2p, hb2v, rfl, rfl⟩) ?_ ?_
    · intro i hi
      exact gcd1 p q _ hp hq (hA i hi) (nqd q (b2 + 1) _ (by rw [Nat.add_mul, one_mul]; omega)
        (by rw [Nat.add_mul, one_mul]; omega))
    · rw [c1 p q b1 (b2 * q) hqo hb1o hb1v hmin (fun c hc hcb hcq => hmid c hc hcb
        (Nat.lt_of_mul_lt_mul_right hcq)) (by omega)]
      apply hdg p q _ 1 q h1 (by omega) (by omega)
      generalize p * q = n at hn ⊢
      omega
  · push Not at hA
    obtain ⟨i0, hi0, a, ha⟩ := hA
    rw [Nat.mul_comm p a] at ha
    have hao : a % 2 = 1 := by
      have hx : (a * p) % 2 = 1 := by omega
      rw [Nat.mul_mod, hpo] at hx
      omega
    have haq : a < q := by
      have : a * p < q * p := by rw [Nat.mul_comm q p]; omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hall : ∀ c, c % 2 = 1 → c < b2 → (c * q) % (2 * p) < p → c * q + q ≤ a * p := by
      intro c hc hcb hcv
      have hcb1 : c ≤ b1 := by
        by_contra h
        exact hmid c hc (by omega) hcb hcv
      have := Nat.mul_le_mul_right q hcb1
      omega
    refine MO487119ST.stretch p q 5 (a * p) p hp hp2 hq hpq Nat.prime_five (by norm_num)
      (Or.inr ⟨a, hao, haq, rfl, rfl, nowin p q b2 a hb2o hall (by omega) (by omega)⟩) ?_ ?_
    · intro i hi
      have hpm : (a * p + p + 1 + 2 * i) % p = 1 + 2 * i := by
        have e : a * p + p + 1 + 2 * i = (1 + 2 * i) + p * (a + 1) := by ring
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      refine gcd1 p q _ hp hq ?_ (nqd2 q b2 _ (by omega) (by omega) (by omega))
      rw [Nat.dvd_iff_mod_eq_zero, hpm]
      omega
    · rw [c2 p q b1 b2 (a * p) hqo hb1o hb1v hb2o hb2v h12 hmin hmid (fun c hc hcb hcq _ => by
        have := Nat.mul_le_mul_right q (show b2 + 2 ≤ c by omega)
        have e : (b2 + 2) * q = b2 * q + 2 * q := by ring
        omega) (by omega) hq.pos]
      apply hdg p q _ 2 p h1 (by omega) (by omega)
      generalize p * q = n at hn ⊢
      omega

end MO487119PF

namespace MO487119H1R
open OMA.S_mo_487119
open Classical

theorem H1r (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hpq : p < q) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrp : 2 * r < p) (hdiv : r ∣ 2 * (p * q) + p - 2)
    (hq2 : q < 2 * p ∨ 2 * (p + r) ≤ q) : finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hc1 : ((Finset.range p).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card
      = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x hx ⟨h1, h2, -⟩
    rw [Finset.mem_range] at hx
    have := Nat.le_of_dvd (by omega) h2
    omega
  have hc2 : ((Finset.range p).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x hx ⟨h1, h2, -⟩
    rw [Finset.mem_range] at hx
    have := Nat.le_of_dvd (by omega) h2
    omega
  refine MO487119ST.stretch p q r p p hp hp2 hq hpq hr hr2
    (Or.inr ⟨1, by norm_num, by omega, by omega, rfl, ?_⟩) ?_ ?_
  · rintro ⟨b, hb, -, -, hlt, -⟩
    have : 1 ≤ b := by omega
    have := Nat.mul_le_mul_right q this
    omega
  · intro i hi
    have hx1 : 1 * p < p + p + 1 + 2 * i := by omega
    have hx2 : p + p + 1 + 2 * i < (1 + 2) * p := by omega
    apply MO487119SB.cop p q _ hp hq
    · exact MO487119SB.ndvd_between p _ 1 hp.pos hx1 hx2 (by omega) (by norm_num)
    · rcases Nat.lt_or_ge (p + p + 1 + 2 * i) q with h | h
      · intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      · have hne : p + p + 1 + 2 * i ≠ q := by omega
        exact MO487119SB.ndvd_between q _ 1 hq.pos (by omega) (by omega) (by omega) (by norm_num)
  · rw [hc1, hc2]
    have hn : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
    have e : 2 * (p * q) - 1 + ((p - 1) * 0 + (q - 1) * 0 + (p - 1)) = 2 * (p * q) + p - 2 := by
      omega
    rw [e]
    exact hdiv

end MO487119H1R

namespace MO487119PFR
open OMA.S_mo_487119
open Classical

lemma gcd1 (p q x : ℕ) (hp : p.Prime) (hq : q.Prime) (hnp : ¬ p ∣ x) (hnq : ¬ q ∣ x) :
    Nat.gcd x (p * q) = 1 := by
  apply Nat.Coprime.mul_right
  · exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnp).symm
  · exact ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnq).symm

lemma nqd (q b x : ℕ) (h1 : b * q < x) (h2 : x < b * q + q) : ¬ q ∣ x := by
  rintro ⟨m, rfl⟩
  have e1 : b < m := by
    have : b * q < m * q := by rw [Nat.mul_comm m q]; exact h1
    exact Nat.lt_of_mul_lt_mul_right this
  have e2 : m < b + 1 := by
    have : m * q < (b + 1) * q := by rw [Nat.mul_comm m q, Nat.add_mul, one_mul]; exact h2
    exact Nat.lt_of_mul_lt_mul_right this
  omega

lemma qmem (p q v x : ℕ) (hqo : q % 2 = 1) :
    x ∈ (Finset.range v).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p) ↔
      ∃ c, c % 2 = 1 ∧ c * q < v ∧ (c * q) % (2 * p) < p ∧ x = c * q := by
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hx, hxo, ⟨m, rfl⟩, hr⟩
    refine ⟨m, ?_, by rw [Nat.mul_comm]; exact hx, by rw [Nat.mul_comm]; exact hr, Nat.mul_comm _ _⟩
    rw [Nat.mul_mod, hqo] at hxo
    omega
  · rintro ⟨c, hc, h1, h2, rfl⟩
    refine ⟨h1, ?_, Dvd.intro_left c rfl, h2⟩
    rw [Nat.mul_mod, hc, hqo]

lemma nowin (p q b a : ℕ) (hb : b % 2 = 1)
    (hall : ∀ c, c % 2 = 1 → c < b → (c * q) % (2 * p) < p → c * q + q ≤ a * p)
    (hlo : b * q + q < a * p) (hhi : a * p < b * q + 2 * q) :
    ¬ ∃ c, c % 2 = 1 ∧ c < p ∧ (c * q) % (2 * p) < p ∧ c * q < a * p ∧ a * p < c * q + q := by
  rintro ⟨c, hc, -, hcv, h1, h2⟩
  rcases Nat.lt_or_ge c b with h | h
  · have := hall c hc h hcv
    omega
  · rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'
      omega
    · have h3 : b + 2 ≤ c := by omega
      have := Nat.mul_le_mul_right q h3
      have e : (b + 2) * q = b * q + 2 * q := by ring
      omega

lemma cnt (p q B v : ℕ) (hqo : q % 2 = 1) (hBp : B ≤ p)
    (h : ∀ c, c % 2 = 1 → (c * q < v ↔ c < B)) :
    ((Finset.range v).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card =
      ((Finset.range B).filter (fun c => c % 2 = 1 ∧ c < p ∧ c * q % (2 * p) < p)).card := by
  have hq0 : 0 < q := by omega
  have e : (Finset.range v).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p) =
      ((Finset.range B).filter (fun c => c % 2 = 1 ∧ c < p ∧ c * q % (2 * p) < p)).image
        (fun c => c * q) := by
    ext x
    rw [qmem p q v x hqo, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨c, hc, h1, h2, rfl⟩
      have hcB := (h c hc).mp h1
      exact ⟨c, ⟨hcB, hc, by omega, h2⟩, rfl⟩
    · rintro ⟨c, ⟨hcB, hc, -, h2⟩, rfl⟩
      exact ⟨c, hc, (h c hc).mpr hcB, h2, rfl⟩
  rw [e, Finset.card_image_of_injective]
  intro a b hab
  exact Nat.eq_of_mul_eq_mul_right hq0 hab

lemma cnt1 (p b : ℕ) (q : ℕ) (hb : b % 2 = 1 ∧ b < p ∧ b * q % (2 * p) < p) :
    ((Finset.range (b + 1)).filter (fun c => c % 2 = 1 ∧ c < p ∧ c * q % (2 * p) < p)).card =
      ((Finset.range b).filter (fun c => c % 2 = 1 ∧ c < p ∧ c * q % (2 * p) < p)).card + 1 := by
  rw [Finset.range_add_one, Finset.filter_insert, if_pos hb, Finset.card_insert_of_notMem]
  simp

theorem PFr (p q r b : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hpq : p < q) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrp : r ∣ p - 1) (hq4 : p + 4 * r ≤ q)
    (hb : b % 2 = 1 ∧ b < p ∧ b * q % (2 * p) < p)
    (hdiv : r ∣ 2 * (p * q) - 1 + (q - 1) * (((Finset.range b).filter
        (fun c => c % 2 = 1 ∧ c < p ∧ c * q % (2 * p) < p)).card + 1)) :
    finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hro : r % 2 = 1 := hr.eq_two_or_odd.resolve_left hr2
  have hr2p : 2 * r + 1 ≤ p := by
    obtain ⟨m, hm⟩ := hrp
    have hm2 : m % 2 = 0 := by
      have h0 : (r * m) % 2 = 0 := by omega
      rw [Nat.mul_mod, hro] at h0
      omega
    have hm1 : 2 ≤ m := by
      rcases Nat.lt_or_ge m 2 with h | h
      · have : m = 0 := by omega
        subst this
        omega
      · exact h
    have := Nat.mul_le_mul_left r hm1
    omega
  obtain ⟨hbo, hbp, hbv⟩ := hb
  set k := ((Finset.range b).filter (fun c => c % 2 = 1 ∧ c < p ∧ c * q % (2 * p) < p)).card
    with hk
  have hBlt : b * q + 2 * q ≤ p * q := by
    have := Nat.mul_le_mul_right q (show b + 2 ≤ p by omega)
    have e : (b + 2) * q = b * q + 2 * q := by ring
    omega
  have hq0 : 0 < q := by omega
  by_cases hA : ∀ i, i < r → ¬ p ∣ b * q + q + 1 + 2 * i
  · refine MO487119ST.stretch p q r (b * q) q hp hp2 hq hpq hr hr2
      (Or.inl ⟨b, hbo, hbp, hbv, rfl, rfl⟩) ?_ ?_
    · intro i hi
      exact gcd1 p q _ hp hq (hA i hi) (nqd q (b + 1) _ (by rw [Nat.add_mul, one_mul]; omega)
        (by rw [Nat.add_mul, one_mul]; omega))
    · rw [cnt p q b (b * q) hqo (by omega) (fun c _ => Nat.mul_lt_mul_right hq0)]
      rw [← hk]
      have e : ∀ s t P : ℕ, s + ((p - 1) * P + t * k + t) = (s + t * (k + 1)) + (p - 1) * P :=
        fun s t P => by ring
      rw [e]
      exact dvd_add hdiv (Dvd.dvd.mul_right hrp _)
  · push Not at hA
    obtain ⟨i0, hi0, a, ha⟩ := hA
    rw [Nat.mul_comm p a] at ha
    have hao : a % 2 = 1 := by
      have hx : (a * p) % 2 = 1 := by
        have hBo : (b * q) % 2 = 1 := by rw [Nat.mul_mod, hbo, hqo]
        omega
      rw [Nat.mul_mod, hpo] at hx
      omega
    have haq : a < q := by
      have : a * p < q * p := by rw [Nat.mul_comm q p]; omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hall : ∀ c, c % 2 = 1 → c < b → (c * q) % (2 * p) < p → c * q + q ≤ a * p := by
      intro c _ hcb _
      have := Nat.mul_le_mul_right q (show c + 1 ≤ b by omega)
      rw [Nat.add_mul, one_mul] at this
      omega
    refine MO487119ST.stretch p q r (a * p) p hp hp2 hq hpq hr hr2
      (Or.inr ⟨a, hao, haq, rfl, rfl, nowin p q b a hbo hall (by omega) (by omega)⟩) ?_ ?_
    · intro i hi
      have hpm : (a * p + p + 1 + 2 * i) % p = 1 + 2 * i := by
        have e : a * p + p + 1 + 2 * i = (1 + 2 * i) + p * (a + 1) := by ring
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      refine gcd1 p q _ hp hq ?_ (nqd q (b + 1) _ (by rw [Nat.add_mul, one_mul]; omega)
        (by rw [Nat.add_mul, one_mul]; omega))
      rw [Nat.dvd_iff_mod_eq_zero, hpm]
      omega
    · have hc : ∀ c, c % 2 = 1 → (c * q < a * p ↔ c < b + 1) := by
        intro c hc
        constructor
        · intro h1
          have h2 : c * q < (b + 2) * q := by
            have e : (b + 2) * q = b * q + 2 * q := by ring
            omega
          have := Nat.lt_of_mul_lt_mul_right h2
          omega
        · intro h1
          have := Nat.mul_le_mul_right q (show c ≤ b by omega)
          omega
      rw [cnt p q (b + 1) (a * p) hqo (by omega) hc, cnt1 p b q ⟨hbo, hbp, hbv⟩, ← hk]
      have e : ∀ s t P : ℕ, s + ((p - 1) * P + t * (k + 1) + (p - 1)) =
          (s + t * (k + 1)) + (p - 1) * (P + 1) := fun s t P => by ring
      rw [e]
      exact dvd_add hdiv (Dvd.dvd.mul_right hrp _)

end MO487119PFR

namespace MO487119IRR
open OMA.S_mo_487119
open Classical

theorem noq (p q L : ℕ) (hq : q.Prime) (hpq : p < q) (h13 : 13 ≤ p) (hL : L ≤ p * p)
    (hnov : ∀ b, b % 2 = 1 → b < p → (b * q) % (2 * p) < p → L ≤ b * q)
    (x : ℕ) (hx : x % 2 = 1) (hqx : q ∣ x) (hxm : x % (2 * p) < p) (hxl : x < L) :
    False := by
  obtain ⟨c, rfl⟩ := hqx
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hco : c % 2 = 1 := by
    rw [Nat.mul_mod, hqo] at hx; omega
  have hcp : c < p := by
    by_contra h
    push Not at h
    have : p * p ≤ q * c := Nat.mul_le_mul (le_of_lt hpq) h
    omega
  have := hnov c hco hcp (by rw [Nat.mul_comm c q]; exact hxm)
  rw [Nat.mul_comm c q] at this
  omega

theorem nowin (p q L : ℕ)
    (hnov : ∀ b, b % 2 = 1 → b < p → (b * q) % (2 * p) < p → L ≤ b * q)
    (x : ℕ) (hx : x < L) :
    ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q := by
  rintro ⟨b, h1, h2, h3, h4, _⟩
  have := hnov b h1 h2 h3
  omega

/-- Initial run, any odd prime r: if no visible q-multiple lies below 2(kp + r), the hits are
p, 3p, ..., (2k - 1)p and the phase after the k-th one is the witness when r ∣ 2pq - 1 + (p - 1)k. -/
theorem IRr (p q r k : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hpq : p < q) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrp : 2 * r < p) (hk : k ≤ r) (hdiv : r ∣ 2 * (p * q) - 1 + (p - 1) * k)
    (hv : ∀ b, b % 2 = 1 ∧ b < p ∧ b * q % (2 * p) < p → 2 * (k * p + r) ≤ b * q) :
    finalB (p * q) ≠ p * q := by
  have hp2 : p ≠ 2 := by omega
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  rcases k with _ | j
  · exact MO487119Z.phase0 p q r hp hq hpq hr hr2 (by omega) (by simpa using hdiv)
  obtain ⟨L, hLdef⟩ : ∃ L, L = 2 * ((j + 1) * p + r) := ⟨_, rfl⟩
  have hnov : ∀ b, b % 2 = 1 → b < p → (b * q) % (2 * p) < p → L ≤ b * q := by
    intro b h1 h2 h3
    rw [hLdef]
    exact hv b ⟨h1, h2, h3⟩
  have e1 : (j + 1) * p = j * p + p := by ring
  have e2 : (2 * j + 1) * p = 2 * (j * p) + p := by ring
  have hL : L ≤ p * p := by
    have h1 : (j + 1) * p ≤ r * p := Nat.mul_le_mul_right p hk
    have h3 : (2 * r + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
    have e3 : (2 * r + 1) * p = 2 * (r * p) + p := by ring
    omega
  have hv7 : (2 * j + 1) * p < L := by omega
  have hcard1 : ((Finset.range ((2 * j + 1) * p)).filter (fun x => x % 2 = 1 ∧
      p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)).card
      = j := by
    have e : (Finset.range ((2 * j + 1) * p)).filter (fun x => x % 2 = 1 ∧
        p ∣ x ∧ ¬ ∃ b, b % 2 = 1 ∧ b < p ∧ (b * q) % (2 * p) < p ∧ b * q < x ∧ x < b * q + q)
        = (Finset.range j).image (fun m => (2 * m + 1) * p) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxl, hxo, ⟨c, rfl⟩, -⟩
        have hc : c < 2 * j + 1 := by
          by_contra h
          push Not at h
          nlinarith
        have hco : c % 2 = 1 := by rw [Nat.mul_mod, hpo] at hxo; omega
        refine ⟨c / 2, by omega, ?_⟩
        rw [show 2 * (c / 2) + 1 = c by omega, Nat.mul_comm]
      · rintro ⟨m, hm, rfl⟩
        have hle : (2 * m + 1) * p ≤ (2 * j + 1) * p := Nat.mul_le_mul_right _ (by omega)
        refine ⟨by nlinarith, ?_, dvd_mul_left _ _, nowin p q L hnov _ (by omega)⟩
        rw [Nat.mul_mod, hpo]; omega
    rw [e, Finset.card_image_of_injective, Finset.card_range]
    intro a b h
    have := Nat.eq_of_mul_eq_mul_right hp.pos h
    omega
  have hcard2 : ((Finset.range ((2 * j + 1) * p)).filter
      (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2 * p) < p)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x hx ⟨h1, h2, h3⟩
    rw [Finset.mem_range] at hx
    exact noq p q L hq hpq h13 hL hnov x h1 h2 h3 (by omega)
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    omega
  refine MO487119ST.stretch p q r ((2 * j + 1) * p) p hp hp2 hq hpq hr hr2
    (Or.inr ⟨2 * j + 1, by omega, by omega, rfl, rfl, nowin p q L hnov _ hv7⟩) ?_ ?_
  · intro i hi
    show Nat.Coprime _ _
    have hy : (2 * j + 1) * p + p + 1 + 2 * i = (j + 1) * (2 * p) + (1 + 2 * i) := by ring
    rw [hy]
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hd
      have h1 : p ∣ (j + 1) * (2 * p) := ⟨(j + 1) * 2, by ring⟩
      have h2 := (Nat.dvd_add_right h1).mp hd
      have := Nat.le_of_dvd (by omega) h2
      omega
    · apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hq]
      intro hd
      have hodd : ∀ t, (t * 2 + (1 + 2 * i)) % 2 = 1 := by intro t; omega
      have hmod : ((j + 1) * (2 * p) + (1 + 2 * i)) % (2 * p) = 1 + 2 * i := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have e4 : (j + 1) * (2 * p) = 2 * ((j + 1) * p) := by ring
      refine noq p q L hq hpq h13 hL hnov _ ?_ hd (by omega) (by omega)
      have := hodd ((j + 1) * p)
      rw [show (j + 1) * p * 2 = (j + 1) * (2 * p) by ring] at this
      exact this
  · rw [hcard1, hcard2]
    have e : (p - 1) * j + (q - 1) * 0 + (p - 1) = (p - 1) * (j + 1) := by ring
    rw [e]
    exact hdiv

end MO487119IRR

namespace OMA.R_mo_487119_R1_H2_R1_H2_R1_H2_R1_H1_R1
open OMA.S_mo_487119
open Classical

/-- n = 7q: none of the parent patterns can apply (they all need 2r < p with r ∤ p - 1). -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 7 < q → q % 3 = 1 → finalB (7 * q) ≠ 7 * q

/-- p ≥ 13: the walk of pq has an explicit witness, namely an odd prime r ≤ p dividing 2pq - 1
(phase 0), or a hit v (a visited q-multiple or p-multiple, by the hit rules) followed by r values
coprime to pq with r ∣ 2pq - 1 + offset (the offset counts the visited multiples below v), or a
hit of a prime of pq at a step j with that prime dividing 2j + 3. W is the walk map and c m J the
number of visited multiples of m below the J-th orbit value. Excluded: the parent patterns pure and
q ≡ -1 mod p, and the classes proved in MO487119NL (all-mover in closed form, the three count forms,
the period clause). -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q → 13 ≤ p → p % 3 = 1 → q % 3 = 1 →
 ∀ (n : ℕ) (W : ℕ → ℕ) (c : ℕ → ℕ → ℕ) (O : ℕ → Prop), n = p*q → W = (fun d => d + 1 + Nat.gcd d n) →
 (∀ r, O r ↔ r.Prime ∧ r ≠ 2) →
 (∀ m J, c m J = ((Finset.range (W^[J] 1)).filter (fun x => m ∣ x ∧ ∃ i, W^[i] 1 = x)).card) →
 ∀ V : ℕ → Prop, (∀ b, V b ↔ b % 2 = 1 ∧ b < p ∧ b*q % (2*p) < p) →
 ¬ (q % p = p - 1) →
 ¬ (q = 6*p + 1 ∧ ∃ r, O r ∧ 5 ≤ r ∧ ¬ r ∣ 3*p - 1 ∧ 4*r + 3 ≤ p) →
 ¬ (∃ r, O r ∧ ¬ r ∣ p - 1 ∧ r ∣ q - p ∧ 2*(2*(p*(r*(2*r - 1)) + r) + 1 + 6*p + q) < p*p) →
 ¬ (∃ r J, O r ∧ 2*r ≤ p + 1 ∧ W^[J + r] 1 < n ∧ ((r ∣ q - 1 ∧ ¬ r ∣ p - 1 ∧ r*(2*r - 1) ≤ c p J + 1) ∨ (r ∣ p - 1 ∧ ¬ r ∣ q - 1 ∧ r*(2*r - 1) ≤ c q J + 1) ∨ (r ∣ p + q - 2 ∧ ¬ r ∣ p - 1 ∧ c q J + r*(2*r - 1) ≤ c p J))) →
 ¬ (∃ r J0 : ℕ, ∃ js es : ℕ → ℕ, O r ∧ W^[J0] 1 = n ∧ (∀ k, k + 2 < r → 2*(J0 + 1) + js k + r ≤ n - 1) ∧ (∀ k, k + 2 < r → ∀ i, i < r → W^[js k + i] 1 % r = (2*(js k + i) + 1 + es k) % r) ∧ (∀ k l, k < l → l + 2 < r → ¬ r ∣ es l - es k) ∧ ¬ r ∣ 2*n - 2*(J0 + 1)) →
 ¬ (p % 5 = 2 ∧ q % 5 = 3 ∧ (7*q < 9*p ∧ 7*q ≠ 8*p + 5 ∨ 4*p < 3*q ∧ 3*q < 10*p)) →
 ¬ (p % 5 = 3 ∧ q % 5 = 2) →
 ¬ (∃ r b d, O r ∧ 2*r < p ∧ ¬ r ∣ p - 1 ∧ d ≤ p ∧ b*q + q + (2*r + 1)*p + 2*r - 1 ≤ d*q ∧ ∀ c, V c → c ≤ b ∨ d ≤ c) →
 ¬ (∃ r b, O r ∧ r ∣ p - 1 ∧ p + 4*r ≤ q ∧ V b ∧ r ∣ 2*n - 1 + (q - 1)*(((Finset.range b).filter V).card + 1)) →
 ¬ (∃ r k, O r ∧ 2*r < p ∧ k ≤ r ∧ r ∣ 2*n - 1 + (p - 1)*k ∧ ∀ b, V b → 2*(k*p + r) ≤ b*q) →
 (∃ r, O r ∧ r ≤ p ∧ r ∣ 2*n - 1) ∨
 (∃ r v g, O r ∧
 ((∃ b, V b ∧ v = b*q ∧ g = q) ∨
 (∃ a, a % 2 = 1 ∧ a < q ∧ v = a*p ∧ g = p ∧
 ¬ ∃ b, V b ∧ b*q < v ∧ v < b*q + q)) ∧
 (∀ i, i < r → Nat.gcd (v + g + 1 + 2*i) n = 1) ∧
 r ∣ 2*n - 1 + ((p - 1)*((Finset.range v).filter (fun x => x % 2 = 1 ∧
 p ∣ x ∧ ¬ ∃ b, V b ∧ b*q < x ∧ x < b*q + q)).card
 + (q - 1)*((Finset.range v).filter (fun x => x % 2 = 1 ∧ q ∣ x ∧ x % (2*p) < p)).card
 + (g - 1))) ∨
 (∃ r j : ℕ, r.Prime ∧ r ∣ n ∧ r ∣ W^[j] 1 ∧
 r ∣ 2*j + 3 ∧ j + 1 < n - 1)

theorem p_cases (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 1) : p = 7 ∨ 13 ≤ p := by
  rcases Nat.lt_or_ge p 13 with h | h
  · have h2 := hp.two_le
    interval_cases p <;> first | omega | (left; rfl) | (exfalso; norm_num at hp)
  · exact Or.inr h

theorem main : H1 → H2 → OMA.R_mo_487119_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p q hp hq hpq hp3 hq3 _ _ hC _ hE
  rcases p_cases p hp hp3 with rfl | h13
  · exact h1 q hq hpq hq3
  have hp2 : p ≠ 2 := by omega
  by_cases hM : (∃ r : ℕ, (r.Prime ∧ r ≠ 2) ∧ ¬ r ∣ p - 1 ∧ r ∣ q - p ∧ 2 * (2 * (p * (r * (2 * r - 1)) + r) + 1 + 6 * p + q) < p * p)
  · obtain ⟨r, ⟨hr, hr2⟩, hrp, hrq, hb⟩ := hM
    exact MO487119NL.all_mover_closed p q r hp hq hr hr2 hp2 hpq hrp hrq hb
  by_cases hK : (∃ r J : ℕ, (r.Prime ∧ r ≠ 2) ∧ 2 * r ≤ p + 1 ∧ (fun d => d + 1 + Nat.gcd d (p * q))^[J + r] 1 < p * q ∧ ((r ∣ q - 1 ∧ ¬ r ∣ p - 1 ∧ r * (2 * r - 1) ≤ ((Finset.range ((fun d => d + 1 + Nat.gcd d (p * q))^[J] 1)).filter (fun x => p ∣ x ∧ ∃ i, (fun d => d + 1 + Nat.gcd d (p * q))^[i] 1 = x)).card + 1) ∨ (r ∣ p - 1 ∧ ¬ r ∣ q - 1 ∧ r * (2 * r - 1) ≤ ((Finset.range ((fun d => d + 1 + Nat.gcd d (p * q))^[J] 1)).filter (fun x => q ∣ x ∧ ∃ i, (fun d => d + 1 + Nat.gcd d (p * q))^[i] 1 = x)).card + 1) ∨ (r ∣ p + q - 2 ∧ ¬ r ∣ p - 1 ∧ ((Finset.range ((fun d => d + 1 + Nat.gcd d (p * q))^[J] 1)).filter (fun x => q ∣ x ∧ ∃ i, (fun d => d + 1 + Nat.gcd d (p * q))^[i] 1 = x)).card + r * (2 * r - 1) ≤ ((Finset.range ((fun d => d + 1 + Nat.gcd d (p * q))^[J] 1)).filter (fun x => p ∣ x ∧ ∃ i, (fun d => d + 1 + Nat.gcd d (p * q))^[i] 1 = x)).card)))
  · obtain ⟨r, J, ⟨hr, hr2⟩, h2r, hJ, hd⟩ := hK
    rcases hd with ⟨hrq, hrp, hc⟩ | ⟨hrp, hrq, hc⟩ | ⟨hrs, hrp, hc⟩
    · exact MO487119NL.qfix_it p q r J hp hq hr hr2 hp2 hpq h2r hrp hrq hJ hc
    · exact MO487119NL.pfix_it p q r J hp hq hr hr2 hp2 hpq h2r hrq hrp hJ hc
    · exact MO487119NL.anti_it p q r J hp hq hr hr2 hp2 hpq h2r hrp hrs hJ hc
  by_cases hP : (∃ r J0 : ℕ, ∃ js es : ℕ → ℕ, (r.Prime ∧ r ≠ 2) ∧ (fun d => d + 1 + Nat.gcd d (p * q))^[J0] 1 = p * q ∧ (∀ k, k + 2 < r → 2 * (J0 + 1) + js k + r ≤ p * q - 1) ∧ (∀ k, k + 2 < r → ∀ i, i < r → (fun d => d + 1 + Nat.gcd d (p * q))^[js k + i] 1 % r = (2 * (js k + i) + 1 + es k) % r) ∧ (∀ k l, k < l → l + 2 < r → ¬ r ∣ es l - es k) ∧ ¬ r ∣ 2 * (p * q) - 2 * (J0 + 1))
  · obtain ⟨r, J0, js, es, ⟨hr, hr2⟩, hJ, hfit, hrun, hdist, hE'⟩ := hP
    exact MO487119NL.period_it (p * q) r J0 js es (Nat.mul_pos hp.pos hq.pos) hr hr2 hJ hfit hrun hdist hE'
  by_cases hI0 : (p % 5 = 2 ∧ q % 5 = 3 ∧ 5 * q < 6 * p ∧ 7 * q ≠ 8 * p + 5)
  · exact MO487119IG.I_fr p q hp hq h13 hpq hI0.2.2.1 hI0.2.2.2 ⟨hI0.1, hI0.2.1⟩
  by_cases hI9 : (p % 5 = 2 ∧ q % 5 = 3 ∧ 6 * p < 5 * q ∧ 9 * q < 11 * p)
  · exact MO487119I9.I_9q p q hp hq h13 hI9.2.2.1 hI9.2.2.2 ⟨hI9.1, hI9.2.1⟩
  by_cases hI13 : (p % 5 = 2 ∧ q % 5 = 3 ∧ 11 * p < 9 * q ∧ 7 * q < 9 * p)
  · exact MO487119I13.I_13p p q hp hq h13 hp3 hq3 hI13.2.2.1 hI13.2.2.2 ⟨hI13.1, hI13.2.1⟩
  by_cases hI : (p % 5 = 2 ∧ q % 5 = 3 ∧ (7 * q < 9 * p ∧ 7 * q ≠ 8 * p + 5 ∨ 4 * p < 3 * q ∧ 3 * q < 10 * p))
  · obtain ⟨ha, hb, hor⟩ := hI
    obtain ⟨h1, h10⟩ : 4 * p < 3 * q ∧ 3 * q < 10 * p := by
      rcases hor with h | h
      · exfalso
        have e1 : ¬ (5 * q < 6 * p) := fun h' => hI0 ⟨ha, hb, h', h.2⟩
        have e2 : ¬ (6 * p < 5 * q ∧ 9 * q < 11 * p) := fun h' => hI9 ⟨ha, hb, h'⟩
        have e3 : ¬ (11 * p < 9 * q ∧ 7 * q < 9 * p) := fun h' => hI13 ⟨ha, hb, h'⟩
        omega
      · exact h
    have h28 : 28 ≤ p := by
      by_contra hlt
      have h22 : p = 22 := by omega
      rw [h22] at hp
      exact absurd hp (by norm_num)
    have h5 : ¬ 5 ∣ p - 1 := by omega
    rcases Nat.lt_or_ge (3 * q) (8 * p) with h2' | h8
    · rcases Nat.lt_or_ge (2 * p) q with hq2 | hq2
      · exact MO487119R1I.R1_I p q hp hq h13 hq2 h2' ⟨ha, hb⟩
      · have hq2' : q < 2 * p := by omega
        rcases Nat.lt_or_ge (5 * p) (3 * q) with h5' | h5'
        · exact MO487119SA.S_A p q hp hq (by omega) h5' hq2' h5
        · exact MO487119SB.S_B1 p q hp hq h28 h1 (by omega) ⟨ha, hb⟩
    · rcases Nat.lt_or_ge (4 * q) (11 * p) with h11 | h11
      · exact MO487119IE.L8 p q hp hq h13 h5 (by omega) h11
      · rcases Nat.lt_or_ge (9 * q) (25 * p) with h25 | h25
        · exact MO487119IE.L6g p q hp hq h13 h5 (by omega) h25
        · rcases Nat.lt_or_ge q (3 * p) with h3 | h3
          · exact MO487119IID.L7 p q hp hq h13 h5 (by omega) h3
          · exact MO487119IF.L9 p q hp hq h13 h5 (by omega) h10
  by_cases hII : (p % 5 = 3 ∧ q % 5 = 2)
  · exact MO487119II.II_all p q hp hq h13 hpq hp3 hq3 hII
  by_cases hG : (∃ r b d, (Nat.Prime r ∧ r ≠ 2) ∧ 2 * r < p ∧ ¬ r ∣ p - 1 ∧ d ≤ p ∧ b * q + q + (2 * r + 1) * p + 2 * r - 1 ≤ d * q ∧ ∀ c, (c % 2 = 1 ∧ c < p ∧ c * q % (2 * p) < p) → c ≤ b ∨ d ≤ c)
  · obtain ⟨r, b, d, ⟨hr, hr2⟩, hrp, h5, hd, hlen, hnone⟩ := hG
    have hexp : (b + 1) * q = b * q + q := by ring
    exact MO487119GR.gap_run_r p q r b d hp hq hpq hr hr2 (by omega) h5 hd
      (fun c hc h1 h2 h3 => by have := hnone c ⟨hc, by omega, h3⟩; omega) (by omega)
  by_cases hPF : (∃ r b, (Nat.Prime r ∧ r ≠ 2) ∧ r ∣ p - 1 ∧ p + 4 * r ≤ q ∧ (b % 2 = 1 ∧ b < p ∧ b * q % (2 * p) < p) ∧ r ∣ 2 * (p * q) - 1 + (q - 1) * (((Finset.range b).filter (fun b => b % 2 = 1 ∧ b < p ∧ b * q % (2 * p) < p)).card + 1))
  · obtain ⟨r, b, ⟨hr, hr2⟩, hrp, hq4, hb, hdv⟩ := hPF
    exact MO487119PFR.PFr p q r b hp hq h13 hpq hr hr2 hrp hq4 hb hdv
  by_cases hH1 : (∃ r k, (Nat.Prime r ∧ r ≠ 2) ∧ 2 * r < p ∧ k ≤ r ∧ r ∣ 2 * (p * q) - 1 + (p - 1) * k ∧ ∀ b, (b % 2 = 1 ∧ b < p ∧ b * q % (2 * p) < p) → 2 * (k * p + r) ≤ b * q)
  · obtain ⟨r, k, ⟨hr, hr2⟩, hrp, hk, hdv, hvv⟩ := hH1
    exact MO487119IRR.IRr p q r k hp hq h13 hpq hr hr2 hrp hk hdv hvv
  rcases h2 p q hp hq hpq h13 hp3 hq3 _ _ _ (fun r => r.Prime ∧ r ≠ 2) rfl rfl (fun _ => Iff.rfl) (fun _ _ => rfl) (fun b => b % 2 = 1 ∧ b < p ∧ b * q % (2 * p) < p) (fun _ => Iff.rfl) (fun h => hC ⟨h13, h⟩) (fun ⟨h6, r, hO, h⟩ => hE ⟨h6, r, hO.1, h⟩) hM hK hP hI hII hG (fun ⟨r, b, hO, hrp, hq4, hb, hdv⟩ => hPF ⟨r, b, hO, hrp, hq4, hb, by convert hdv using 5; ext; simp only [Finset.mem_filter]⟩) hH1 with hF | hT | hS
  · obtain ⟨r, ⟨hr, hr2⟩, hrp, hdv⟩ := hF
    exact MO487119Z.phase0 p q r hp hq hpq hr hr2 hrp hdv
  · obtain ⟨r, v, g, ⟨hr, hr2⟩, hv, hcop, hdv⟩ := hT
    simp only [and_assoc] at hv hdv
    exact MO487119ST.stretch p q r v g hp (by omega) hq hpq hr hr2 hv hcop hdv
  · obtain ⟨r, j, hr, hrn, hrd, hrt, hj⟩ := hS
    exact MO487119W.self_hit_it (p * q) r j hr hrn hrd hrt hj

end OMA.R_mo_487119_R1_H2_R1_H2_R1_H2_R1_H1_R1
