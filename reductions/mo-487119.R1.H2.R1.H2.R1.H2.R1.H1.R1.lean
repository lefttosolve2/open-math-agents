import OMAReductions.R_mo_487119_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction of step mo-487119.R1.H2.R1.H2.R1.H2.R1.H1: n = pq, p < q primes, both 1 (mod 3), none of
the five parent patterns applies (pure run with 2rp < q, qfix, q = -1 mod p, start-of-walk window,
q = 6p + 1) ⟹ finalB n ≠ n. The walk is d_0 = 1, d_(i+1) = d_i + 1 + gcd(d_i, n).

main proves two new cases:
* the start-of-walk window pattern with the window condition needed only at ODD d
  (vis_start_odd; the walk of an odd n visits only odd values). The parent pattern also asked it
  at even d, where a q-multiple always sits in the visible half when q is close to p;
* q = (2m + 1)p - c with m ≥ 1, c ≥ 2 even (res_neg): the hit word is (Q P^m)^k while
  (2k + 1)c < p, each block adds w = (q - 1) + m(p - 1) to the offset; for an odd prime r with
  r ∤ w, (2r - 1)c + 1 ≤ p and 2r + 1 ≤ p, r blocks cover every class mod r and one test fails
  (ap_fail). This includes the resonance q = 3p - 2 (w = 4(p - 1)).

* H1: p = 7. None of the parent patterns can apply to n = 7q (they need an odd prime r with
  r ∤ p - 1 and 2r < p). Below 2·10^7: 103548 such n, every one fails (composite_search.c of the
  research notes: all odd composites below 2·10^7 fail).
* H2: p ≥ 13 and neither new pattern applies. Below 2·10^7 the parent class with p ≥ 13 has 43475
  n; the odd window pattern leaves 35955, res_neg leaves 34108; every one fails (same search).
  All but 428 of the 35955 are settled by the mean bound (mean_bound_pq, research notes; not used
  here since its hypothesis counts orbit hits), and each of those 428 has a phase of at least r
  steps with r | 2n - 1 + e in period 0 for some r ≤ 13 (res_h1left.c, research branch
  oma/mo-487119.R1.H2.R1.H2-research).
H1 and H2 are the parent hypothesis split by the least prime (p = 7 against p ≥ 13), with the new
cases removed from H2. Owner waiver of 2026-11-29 for hard-case hypotheses applies to this tree.
-/


namespace MO487119V
open OMA.S_mo_487119
open MO487119N MO487119D

/-- dseq_pure_from_vis with the gcd hypothesis only at orbit-parity values -/
theorem dseq_pure_from_vis' (n p r j1 : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (hd : (Classical.choose dseq_ex) n j1 % p = 1)
    (hg : ∀ d, (Classical.choose dseq_ex) n j1 ≤ d → d ≤ (Classical.choose dseq_ex) n j1 + 2 * r * p →
      (d - (Classical.choose dseq_ex) n j1) % 2 = 0 →
      (d - (Classical.choose dseq_ex) n j1) % (2 * p) < p → Nat.gcd d n ∣ p) :
    ∀ i, i ≤ r * ((p + 1) / 2) →
      (Classical.choose dseq_ex) n (j1 + i) = (Classical.choose dseq_ex) n j1 + 2 * i + (p - 1) * (i / ((p + 1) / 2)) := by
  obtain ⟨h, hh⟩ : ∃ h, p + 1 = 2 * h := by
    rcases hp.eq_two_or_odd' with h | ⟨k, hk⟩
    · exact absurd h hp2
    · exact ⟨k + 1, by omega⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hh2 : (q + 1 + 1) / 2 = h := by omega
  rw [hh2, Nat.add_sub_cancel]
  have hh0 : 0 < h := by omega
  obtain ⟨k, hk⟩ : ∃ k, (Classical.choose dseq_ex) n j1 = (q + 1) * k + 1 :=
    ⟨(Classical.choose dseq_ex) n j1 / (q + 1), by have := Nat.div_add_mod ((Classical.choose dseq_ex) n j1) (q + 1); omega⟩
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have ihv := ih (by omega)
    rw [show j1 + (i + 1) = (j1 + i) + 1 by omega]
    rw [show (Classical.choose dseq_ex) n (j1 + i + 1) = (Classical.choose dseq_ex) n (j1 + i) + 1 + Nat.gcd ((Classical.choose dseq_ex) n (j1 + i)) n from dseq_succ _ _]
    rw [ihv]
    obtain ⟨c, hc⟩ : ∃ c, c = i / h := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = i % h := ⟨_, rfl⟩
    have hjcs : i = c * h + s := by
      rw [hc, hs, mul_comm]; exact (Nat.div_add_mod i h).symm
    have hslt : s < h := by rw [hs]; exact Nat.mod_lt i hh0
    rw [← hc]
    have hcr : c < r := by
      have h1 : c * h < r * h := by omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hY : (q + 1) * (c + 1) ≤ (q + 1) * r := Nat.mul_le_mul_left _ (by omega)
    have hD : (Classical.choose dseq_ex) n j1 + 2 * i + q * c = (q + 1) * (k + 2 * c) + (2 * s + 1) := by
      have : c * (q + 2) = 2 * (c * h) := by rw [show q + 2 = 2 * h by omega]; ring
      rw [hk, hjcs]; nlinarith [this]
    have hrp : 2 * r * (q + 1) = 2 * ((q + 1) * r) := by ring
    have hkc : (q + 1) * (k + 2 * c) = (q + 1) * k + 2 * ((q + 1) * c) := by ring
    have hc1 : (q + 1) * (c + 1) = (q + 1) * c + (q + 1) := by ring
    have hvis : ((Classical.choose dseq_ex) n j1 + 2 * i + q * c - (Classical.choose dseq_ex) n j1) % (2 * (q + 1)) < q + 1 := by
      have e2 : (2 * (q + 1)) * c = 2 * ((q + 1) * c) := by ring
      rw [show (Classical.choose dseq_ex) n j1 + 2 * i + q * c - (Classical.choose dseq_ex) n j1 = 2 * s + (2 * (q + 1)) * c by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    have hev : ((Classical.choose dseq_ex) n j1 + 2 * i + q * c - (Classical.choose dseq_ex) n j1) % 2 = 0 := by
      have e2 : (2 * (q + 1)) * c = 2 * ((q + 1) * c) := by ring
      rw [show (Classical.choose dseq_ex) n j1 + 2 * i + q * c - (Classical.choose dseq_ex) n j1 = 2 * (s + (q + 1) * c) by omega]
      exact Nat.mul_mod_right _ _
    have hK := hg ((Classical.choose dseq_ex) n j1 + 2 * i + q * c) (by omega) (by omega) hev hvis
    rcases (Nat.dvd_prime hp).mp hK with hgc | hgc
    · rw [hgc]
      have hs1 : s + 1 < h := by
        by_contra hcon
        have h1 : (q + 1) ∣ (Classical.choose dseq_ex) n j1 + 2 * i + q * c := by
          rw [hD, show 2 * s + 1 = (q + 1) * 1 by omega, ← mul_add]
          exact dvd_mul_right _ _
        have h2 := Nat.dvd_gcd h1 hpn
        rw [hgc] at h2
        have := Nat.le_of_dvd one_pos h2
        omega
      have e : (i + 1) / h = c := by
        rw [show i + 1 = (s + 1) + c * h by omega, Nat.add_mul_div_right _ _ hh0,
          Nat.div_eq_of_lt hs1, zero_add]
      rw [e]; omega
    · rw [hgc]
      have hdv : (q + 1) ∣ 2 * s + 1 := by
        have h1 : (q + 1) ∣ (Classical.choose dseq_ex) n j1 + 2 * i + q * c := by
          rw [← hgc]; exact Nat.gcd_dvd_left _ _
        rw [hD] at h1
        exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h1
      have hs1 : s + 1 = h := by
        have := Nat.le_of_dvd (by omega) hdv
        omega
      have e : (i + 1) / h = c + 1 := by
        rw [show i + 1 = (c + 1) * h by rw [hjcs, ← hs1]; ring, Nat.mul_div_cancel _ hh0]
      rw [e, show q * (c + 1) = q * c + q by ring]; omega

/-- pure_anywhere_vis with the parity-restricted gcd hypothesis -/
theorem pure_anywhere_vis' (n p r j1 : ℕ) (hn : 1 ≤ n) (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrp : ¬ r ∣ p - 1) (hlt : 2 * r < p)
    (hd : (Classical.choose dseq_ex) n j1 % p = 1)
    (hg : ∀ d, (Classical.choose dseq_ex) n j1 ≤ d → d ≤ (Classical.choose dseq_ex) n j1 + 2 * r * p →
      (d - (Classical.choose dseq_ex) n j1) % 2 = 0 →
      (d - (Classical.choose dseq_ex) n j1) % (2 * p) < p → Nat.gcd d n ∣ p)
    (hrange : j1 + r * ((p + 1) / 2) ≤ n - 1) : finalB n ≠ n := by
  intro hfin
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hp2 : p ≠ 2 := by omega
  have hpure := dseq_pure_from_vis' n p r j1 hp hp2 hpn hd hg
  obtain ⟨h, hh⟩ : ∃ h, h = (p + 1) / 2 := ⟨_, rfl⟩
  rw [← hh] at hpure hrange
  have hh0 : 0 < h := by omega
  have hrh : r ≤ h := by omega
  have hA := dseq_ge n j1
  apply ap_fail n r (p - 1) ((Classical.choose dseq_ex) n j1 - (2 * j1 + 1)) (fun m => j1 + m * h) hn hr hr2 hrp hfin
  · intro m hm
    have h1 : (m + 1) * h ≤ r * h := Nat.mul_le_mul_right _ (by omega)
    have h2 : (m + 1) * h = m * h + h := by ring
    show j1 + m * h + r ≤ n - 1
    omega
  · intro m hm i hi
    show (Classical.choose dseq_ex) n (j1 + m * h + i) % r = (2 * (j1 + m * h + i) + 1 + ((Classical.choose dseq_ex) n j1 - (2 * j1 + 1) + m * (p - 1))) % r
    have h1 : (m + 1) * h ≤ r * h := Nat.mul_le_mul_right _ (by omega)
    have h2 : (m + 1) * h = m * h + h := by ring
    have hv := hpure (m * h + i) (by omega)
    have e : (m * h + i) / h = m := by
      rw [show m * h + i = i + m * h by ring, Nat.add_mul_div_right _ _ hh0,
        Nat.div_eq_of_lt (by omega), zero_add]
    rw [e, ← add_assoc] at hv
    rw [hv, mul_comm (p - 1) m]
    congr 1
    omega

theorem vis_start_odd (n p r : ℕ) (hno : n % 2 = 1) (hp : p.Prime) (hpn : p ∣ n)
    (hsm : ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q)
    (hn : p ^ 2 ≤ n) (hr : r.Prime) (hr2 : r ≠ 2) (hrp : ¬ r ∣ p - 1) (hlt : 2 * r < p)
    (hg : ∀ d, 2 * p + 1 ≤ d → d ≤ 2 * p + 1 + 2 * r * p → d % 2 = 1 →
      (d - (2 * p + 1)) % (2 * p) < p → Nat.gcd d n ∣ p) : finalB n ≠ n := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hpo : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hn0 : n ≠ 0 := by have := hp.two_le; intro h; rw [h] at hn; nlinarith
  have hpj : (Classical.choose MO487119N.dseq_ex) n ((p - 1) / 2) = p := by
    rw [dseq_low n p hsm hn0 _ (by omega)]; omega
  have hj1 : (Classical.choose MO487119N.dseq_ex) n ((p - 1) / 2 + 1) = 2 * p + 1 := by
    rw [MO487119N.dseq_succ, hpj, Nat.gcd_eq_left hpn]; ring
  refine pure_anywhere_vis' n p r ((p - 1) / 2 + 1) (by omega) hp hpn hr hr2 hrp hlt ?_ ?_ ?_
  · rw [hj1, show 2 * p + 1 = 1 + p * 2 by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hp.one_lt
  · rw [hj1]
    intro d h1 h2 hev hw
    exact hg d h1 h2 (by omega) hw
  · have h1 : (p + 1) / 2 ≤ p := by omega
    have h2 : r * ((p + 1) / 2) ≤ r * p := Nat.mul_le_mul_left r h1
    have h3 : (r + 1) * p ≤ p ^ 2 - p := by
      have : r + 1 ≤ p - 1 := by omega
      have := Nat.mul_le_mul_right p this
      rw [Nat.sub_mul, one_mul, ← sq] at this; exact this
    have h4 : p ≤ p ^ 2 := by nlinarith
    rw [add_mul] at h3
    omega

end MO487119V


namespace MO487119RN
open OMA.S_mo_487119

theorem nd (y p a : ℕ) (h1 : a * p < y) (h2 : y < (a + 1) * p) : ¬ p ∣ y := by
  rintro ⟨t, rfl⟩
  have ha : a < t := by
    by_contra hc
    replace hc := not_lt.mp hc
    have := Nat.mul_le_mul_left p hc
    nlinarith
  have hb : t < a + 1 := by
    by_contra hc
    replace hc := not_lt.mp hc
    have := Nat.mul_le_mul_left p hc
    nlinarith
  omega

theorem cop2 (y p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (h1 : a * p < y) (h2 : y < (a + 1) * p)
    (h3 : b * q < y) (h4 : y < (b + 1) * q) : Nat.gcd y (p * q) = 1 :=
  Nat.Coprime.mul_right ((hp.coprime_iff_not_dvd.mpr (nd y p a h1 h2)).symm)
    ((hq.coprime_iff_not_dvd.mpr (nd y q b h3 h4)).symm)

theorem cop1 (p q m c2 k l : ℕ) (hp : p.Prime) (hq : q.Prime) (hqd : q + 2 * c2 = (2 * m + 1) * p)
    (h1 : 2 * k * (2 * c2) < p) (h2 : 1 + 2 * l < p + 2 * k * (2 * c2)) (h3 : 1 + 2 * l < q) :
    Nat.gcd (2 * k * q + 1 + 2 * l) (p * q) = 1 := by
  refine Nat.Coprime.mul_right ((hp.coprime_iff_not_dvd.mpr ?_).symm)
    ((hq.coprime_iff_not_dvd.mpr (nd _ q (2 * k) (by linarith) (by linarith))).symm)
  rintro ⟨t, ht⟩
  have hA : 2 * k * (2 * m + 1) * p = 2 * k * q + 2 * k * (2 * c2) := by
    rw [mul_assoc, ← hqd]; ring
  have ha : 2 * k * (2 * m + 1) < t + 1 := by
    by_contra hc
    replace hc := not_lt.mp hc
    have := Nat.mul_le_mul_left p hc
    nlinarith
  have hb : t < 2 * k * (2 * m + 1) + 1 := by
    by_contra hc
    replace hc := not_lt.mp hc
    have := Nat.mul_le_mul_left p hc
    nlinarith
  have ht2 : t = 2 * k * (2 * m + 1) := by omega
  rw [ht2] at ht
  have e : 2 * k * (2 * c2) = 2 * (2 * (k * c2)) := by ring
  have : 1 + 2 * l = 2 * (2 * (k * c2)) := by nlinarith
  omega

theorem prun (p q a b j E : ℕ) (hp : p.Prime) (hq : q.Prime) (hpo : p % 2 = 1)
    (hj : (Classical.choose MO487119N.dseq_ex) (p * q) j = a * p + 1) (he : 2 * j + E + 1 = a * p + 1)
    (hb : b * q ≤ a * p) :
    ∀ i, (a + 2 * i) * p < (b + 1) * q + p → a + 2 * i < q →
      ∃ j', (Classical.choose MO487119N.dseq_ex) (p * q) j' = (a + 2 * i) * p + 1 ∧
        2 * j' + (E + i * (p - 1)) + 1 = (a + 2 * i) * p + 1 := by
  obtain ⟨h, rfl⟩ : ∃ h, p = 2 * h + 1 := ⟨p / 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  intro i
  induction i with
  | zero => intro _ _; exact ⟨j, by simpa using hj, by simpa using he⟩
  | succ i ih =>
    intro h1 h2
    obtain ⟨j1, w1, e1⟩ := ih (by nlinarith) (by omega)
    obtain ⟨w2, e2⟩ := MO487119S.walk _ j1 _ _ w1 e1 h (fun l hl => cop2 _ (2 * h + 1) q (a + 2 * i) b
      hp hq (by linarith) (by nlinarith) (by nlinarith) (by nlinarith))
    have v2 : (a + 2 * i) * (2 * h + 1) + 1 + 2 * h = (a + 2 * i + 1) * (2 * h + 1) := by ring
    rw [v2] at w2 e2
    obtain ⟨w3, e3⟩ := MO487119S.hit _ _ _ _ (2 * h) w2 e2
      (MO487119S.gcd_p (a + 2 * i + 1) (2 * h + 1) q hq (by omega) (by omega))
    have v3 : (a + 2 * i + 1) * (2 * h + 1) + 1 + (2 * h + 1) = (a + 2 * (i + 1)) * (2 * h + 1) + 1 := by
      ring
    rw [v3] at w3 e3
    exact ⟨_, w3, by linarith⟩

theorem block (p q m c k j E : ℕ) (hp : p.Prime) (hq : q.Prime) (hm : 1 ≤ m) (hpo : p % 2 = 1)
    (hc : 2 ≤ c) (hce : c % 2 = 0) (hqd : q + c = (2 * m + 1) * p) (hck : (2 * k + 1) * c + 1 ≤ p)
    (hj : (Classical.choose MO487119N.dseq_ex) (p * q) j = 2 * k * q + 1)
    (he : 2 * j + E + 1 = 2 * k * q + 1) :
    ∃ j', (Classical.choose MO487119N.dseq_ex) (p * q) j' = 2 * (k + 1) * q + 1 ∧
      2 * j' + (E + ((q - 1) + m * (p - 1))) + 1 = 2 * (k + 1) * q + 1 := by
  obtain ⟨h, rfl⟩ : ∃ h, p = 2 * h + 1 := ⟨p / 2, by omega⟩
  obtain ⟨c2, rfl⟩ : ∃ c2, c = 2 * c2 := ⟨c / 2, by omega⟩
  obtain ⟨m1, rfl⟩ : ∃ m1, m = m1 + 1 := ⟨m - 1, by omega⟩
  obtain ⟨q1, rfl⟩ : ∃ q1, q = q1 + 1 := ⟨q - 1, by have := hq.one_lt; omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨A, hA0⟩ : ∃ A, A = 2 * k * (2 * (m1 + 1) + 1) := ⟨_, rfl⟩
  have hAp : A * (2 * h + 1) = 2 * k * (q1 + 1) + 2 * k * (2 * c2) := by
    rw [hA0, mul_assoc, ← hqd]; ring
  have hc2 : 1 ≤ c2 := by omega
  have hk1 : 4 * (k * c2) + 2 * c2 ≤ 2 * h := by linarith
  have hkc : k ≤ k * c2 := Nat.le_mul_of_pos_right k hc2
  have hB : (2 * k + 1) * (q1 + 1) + (2 * k + 1) * (2 * c2) = (A + 2 * m1 + 3) * (2 * h + 1) := by
    rw [hA0, ← mul_add, hqd]; ring
  have hAq : A + 2 * m1 + 2 < q1 + 1 := by
    have h1 : 2 * k + 2 * c2 ≤ 2 * h := by linarith
    have h2 := Nat.mul_le_mul_left (2 * m1 + 3) h1
    linarith [Nat.zero_le (m1 * c2)]
  obtain ⟨w1, e1⟩ := MO487119S.walk ((2 * h + 1) * (q1 + 1)) j _ E hj he (h + k * (2 * c2))
    (fun i hi => cop1 (2 * h + 1) (q1 + 1) (m1 + 1) c2 k i hp hq hqd (by linarith) (by linarith)
      (by linarith [Nat.zero_le (m1 * h)]))
  have v1 : 2 * k * (q1 + 1) + 1 + 2 * (h + k * (2 * c2)) = (A + 1) * (2 * h + 1) := by linarith
  rw [v1] at w1 e1
  obtain ⟨w2, e2⟩ := MO487119S.hit _ _ _ _ (2 * h) w1 e1
    (MO487119S.gcd_p (A + 1) (2 * h + 1) (q1 + 1) hq (by omega) (by omega))
  have v2 : (A + 1) * (2 * h + 1) + 1 + (2 * h + 1) = (A + 2) * (2 * h + 1) + 1 := by ring
  rw [v2] at w2 e2
  obtain ⟨j3, w3, e3⟩ := prun (2 * h + 1) (q1 + 1) (A + 2) (2 * k) _ _ hp hq (by omega) w2 e2
    (by linarith) m1 (by linarith) (by omega)
  simp only [Nat.add_sub_cancel] at e3
  have hL : (2 * k + 1) * c2 ≤ h := by linarith
  obtain ⟨L2, hL2⟩ : ∃ L2, L2 + (2 * k + 1) * c2 = h := ⟨h - (2 * k + 1) * c2, by omega⟩
  obtain ⟨w4, e4⟩ := MO487119S.walk _ j3 _ _ w3 e3 L2 (fun i hi => cop2 _ (2 * h + 1) (q1 + 1)
    (A + 2 + 2 * m1) (2 * k) hp hq (by linarith) (by linarith) (by linarith [Nat.zero_le (m1 * h)]) (by linarith))
  have v4 : (A + 2 + 2 * m1) * (2 * h + 1) + 1 + 2 * L2 = (2 * k + 1) * (q1 + 1) := by linarith
  rw [v4] at w4 e4
  obtain ⟨w5, e5⟩ := MO487119S.hit _ _ _ _ q1 w4 e4
    (MO487119S.gcd_q (2 * k + 1) (2 * h + 1) (q1 + 1) hp (by omega) (by linarith))
  have v5 : (2 * k + 1) * (q1 + 1) + 1 + (q1 + 1) = 2 * (k + 1) * (q1 + 1) + 1 := by ring
  rw [v5] at w5 e5
  exact ⟨_, w5, by linarith⟩

theorem blocks (p q m c : ℕ) (hp : p.Prime) (hq : q.Prime) (hm : 1 ≤ m) (hpo : p % 2 = 1)
    (hc : 2 ≤ c) (hce : c % 2 = 0) (hqd : q + c = (2 * m + 1) * p) :
    ∀ k, 2 * k * c + 1 ≤ p + c → ∃ j, (Classical.choose MO487119N.dseq_ex) (p * q) j = 2 * k * q + 1 ∧
      2 * j + k * ((q - 1) + m * (p - 1)) + 1 = 2 * k * q + 1 := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, by simpa using MO487119N.dseq_zero (p * q), by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨j, hj, he⟩ := ih (by nlinarith)
    obtain ⟨j', hj', he'⟩ := block p q m c k j _ hp hq hm hpo hc hce hqd (by nlinarith) hj he
    exact ⟨j', hj', by nlinarith⟩

theorem res_neg (p q m c r : ℕ) (hp : p.Prime) (hq : q.Prime) (hm : 1 ≤ m) (hc : 2 ≤ c)
    (hce : c % 2 = 0) (hqd : q + c = (2 * m + 1) * p) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrw : ¬ r ∣ (q - 1) + m * (p - 1)) (hcp : (2 * r - 1) * c + 1 ≤ p) (hrp : 2 * r + 1 ≤ p) :
    finalB (p * q) ≠ p * q := by
  intro hfin
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hpo : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hcp' : 2 * r * c + 1 ≤ p + c := by
    have e : (2 * r - 1) * c + c = 2 * r * c := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hcl : c ≤ (2 * r - 1) * c := Nat.le_mul_of_pos_left c (by omega)
  have h3p : 3 * p ≤ (2 * m + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hqp : p < q := by omega
  have hS : ∀ k, k < r → ∃ j, (Classical.choose MO487119N.dseq_ex) (p * q) j = 2 * k * q + 1 ∧
      2 * j + k * ((q - 1) + m * (p - 1)) + 1 = 2 * k * q + 1 := fun k hk =>
    blocks p q m c hp hq hm hpo hc hce hqd k
      (by have := Nat.mul_le_mul_right c (show 2 * k + 2 ≤ 2 * r by omega); nlinarith)
  choose! js hjs hje using hS
  obtain ⟨c2, rfl⟩ : ∃ c2, c = 2 * c2 := ⟨c / 2, by omega⟩
  refine MO487119N.ap_fail (p * q) r ((q - 1) + m * (p - 1)) 0 js (Nat.mul_pos hp.pos hq.pos) hr hr2
    hrw hfin ?_ ?_
  · intro k hk
    have h1 := hje k hk
    have a1 : js k ≤ k * q := by nlinarith [Nat.zero_le (k * ((q - 1) + m * (p - 1)))]
    have a2 : k * q ≤ r * q := Nat.mul_le_mul_right q hk.le
    have a3 : (2 * r + 1) * q ≤ p * q := Nat.mul_le_mul_right q hrp
    have a4 : r + 1 ≤ (r + 1) * q := Nat.le_mul_of_pos_right _ hq.pos
    have : js k + r + 1 ≤ p * q := by nlinarith
    omega
  · intro k hk i hi
    have hkc := Nat.mul_le_mul_right (2 * c2) (show 2 * k + 2 ≤ 2 * r by omega)
    obtain ⟨w, -⟩ := MO487119S.walk (p * q) (js k) _ _ (hjs k hk) (hje k hk) i
      (fun l hl => cop1 p q m c2 k l hp hq hqd (by nlinarith) (by nlinarith) (by omega))
    rw [w]
    congr 1
    have := hje k hk
    omega

end MO487119RN

namespace OMA.R_mo_487119_R1_H2_R1_H2_R1_H2_R1_H1_R1
open OMA.S_mo_487119

/-- n = 7q: none of the parent patterns can apply (they all need 2r < p with r ∤ p - 1). -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 7 < q → q % 3 = 1 → finalB (7 * q) ≠ 7 * q

/-- p ≥ 13: the parent class minus the odd-window start pattern and the q = (2m+1)p - c blocks. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q → 13 ≤ p → p % 3 = 1 → q % 3 = 1 →
  (¬ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ p - 1 ∧ 2 * r < p ∧ 2 * r * p < q) →
  (¬ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ 2 * r < p ∧ 2 * p < q ∧ r ∣ q - 1 ∧ ¬ r ∣ p - 1 ∧
      ∀ i, 1 ≤ i → i + 2 ≤ r → ¬ p ∣ q + 2 * i) →
  ¬ (q % p = p - 1) →
  (¬ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ p - 1 ∧ 2 * r < p ∧
      ∀ d, 2 * p + 1 ≤ d → d ≤ 2 * p + 1 + 2 * r * p → d % 2 = 1 → (d - (2 * p + 1)) % (2 * p) < p →
        Nat.gcd d (p * q) ∣ p) →
  ¬ (q = 6 * p + 1 ∧ ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ ¬ r ∣ 3 * p - 1 ∧ 4 * r + 3 ≤ p) →
  (¬ ∃ m c r : ℕ, 1 ≤ m ∧ 2 ≤ c ∧ c % 2 = 0 ∧ q + c = (2 * m + 1) * p ∧ r.Prime ∧ r ≠ 2 ∧
      ¬ r ∣ (q - 1) + m * (p - 1) ∧ (2 * r - 1) * c + 1 ≤ p ∧ 2 * r + 1 ≤ p) →
  finalB (p * q) ≠ p * q

theorem p_cases (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 1) : p = 7 ∨ 13 ≤ p := by
  rcases Nat.lt_or_ge p 13 with h | h
  · have h2 := hp.two_le
    interval_cases p <;> first | omega | (left; rfl) | (exfalso; norm_num at hp)
  · exact Or.inr h

theorem main : H1 → H2 → OMA.R_mo_487119_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p q hp hq hpq hp3 hq3 hA hB hC hD hE
  rcases p_cases p hp hp3 with rfl | h13
  · exact h1 q hq hpq hq3
  have hpo : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hqo : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  by_cases hD' : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ p - 1 ∧ 2 * r < p ∧
      ∀ d, 2 * p + 1 ≤ d → d ≤ 2 * p + 1 + 2 * r * p → d % 2 = 1 → (d - (2 * p + 1)) % (2 * p) < p →
        Nat.gcd d (p * q) ∣ p
  · obtain ⟨r, hr, hr2, hrp, h2r, hg⟩ := hD'
    refine MO487119V.vis_start_odd (p * q) p r ?_ hp (dvd_mul_right p q) ?_ ?_ hr hr2 hrp h2r hg
    · rw [Nat.mul_mod, hpo, hqo]
    · intro s hs hsd
      rcases (Nat.Prime.dvd_mul hs).mp hsd with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hs hp).mp h]
      · rw [(Nat.prime_dvd_prime_iff_eq hs hq).mp h]; exact hpq.le
    · rw [sq]; exact Nat.mul_le_mul_left p hpq.le
  by_cases hR : ∃ m c r : ℕ, 1 ≤ m ∧ 2 ≤ c ∧ c % 2 = 0 ∧ q + c = (2 * m + 1) * p ∧ r.Prime ∧ r ≠ 2 ∧
      ¬ r ∣ (q - 1) + m * (p - 1) ∧ (2 * r - 1) * c + 1 ≤ p ∧ 2 * r + 1 ≤ p
  · obtain ⟨m, c, r, hm, hc, hce, hqd, hr, hr2, hrw, hcp, hrp⟩ := hR
    exact MO487119RN.res_neg p q m c r hp hq hm hc hce hqd hr hr2 hrw hcp hrp
  exact h2 p q hp hq hpq h13 hp3 hq3 hA hB (fun h => hC ⟨h13, h⟩) hD' hE hR

end OMA.R_mo_487119_R1_H2_R1_H2_R1_H2_R1_H1_R1
