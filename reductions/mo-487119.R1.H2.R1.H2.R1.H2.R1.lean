import OMAReductions.R_mo_487119_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction of step mo-487119.R1.H2.R1.H2.R1.H2: odd composite n, not a prime power, every prime
factor ≡ 1 (mod 3) ⟹ finalB n ≠ n. The walk is d_0 = 1, d_(i+1) = d_i + 1 + gcd(d_i, n).

H1 and H2 are the remaining hard cases; main proves:
* the pure-run pattern (pure_fails): a prime p ∣ n and an odd prime r with r ∤ p - 1, 2r < p,
  p² ≤ n, every other prime factor of n above 2rp (r consecutive pure p-phases cover every class
  mod r, so one test fails);
* for n = pq, p < q primes: the same pattern with p; the q-fixed pattern (qfix: r odd prime,
  2r < p, 2p < q, r ∣ q - 1, r ∤ p - 1, p ∤ q + 2i for 1 ≤ i ≤ r - 2); and q ≡ -1 (mod p) with
  p ≥ 13 (q_neg_one: no multiple of q is hit, so the p-hits give a pure run);
* Theorem D at the start of the walk (vis_start, from pure_anywhere_vis): with p the least prime
  factor (for n = pq, p < q), an odd prime r with r ∤ p - 1 and 2r < p, and gcd(d, n) ∣ p for every
  d in [2p + 1, 2p + 1 + 2rp] with (d - 2p - 1) mod 2p < p. The walk passes d = p and 2p + 1, and
  those d are the only ones the next r pure p-phases can hit; one of those r phases has a test
  divisible by r, so the walk fails as in pure_fails.
  Below 300000 this closes 330 of the 12244 n in the step's class that the patterns above leave;
* n = p(6p + 1) (six_fails), the CONJ-5 exception q = 6p + 1: the hit word is (P P P Q)^k with hits
  (12k+1)p, (12k+3)p, (12k+5)p, (2k+1)q, so the phase after the k-th q-hit has offset (k+1)(9p - 3);
  for an odd prime r ≥ 5 with r ∤ 3p - 1 and 4r + 3 ≤ p, r such phases cover every class mod r and
  one test fails (ap_fail). This includes p ≡ 2 (mod 5), where r = 5 is dodged.

* H1: n = pq, p < q primes ≡ 1 (mod 3), none of the five semiprime patterns applies.
* H2: n has at least three prime factors with multiplicity (not pq), neither the pure-run nor the
  start-of-walk pattern applies.
Tested: all 8729393 odd composites below 2*10^7 have finalB n ≠ n (composite_search.c), the same
range as the step itself; so both hypotheses are checked on every n below 2*10^7 in their class.
Lemmas from research legs by the same owner (branch oma/mo-487119.R1.H2.R1.H2-research:
General.lean, Step2PureVis.lean, Step2RotQfix.lean, Step2RotNeg.lean; six_fails is new), with helper
definitions replaced by
existence theorems.
-/

-- Reduction mo-487119.R1.H2.R1.H2.R1.H2.R1 of step mo-487119.R1.H2.R1.H2.R1.H2
-- Closes the pure-run, start-of-walk, q-fixed, q ≡ -1 (mod p) and q = 6p + 1 patterns; the rest are H1, H2.

namespace MO487119P

/-- GOAL A: residues of the orbit mod p for a prime power n = p^a. -/
theorem dseq_mod (p a : ℕ) (D : ℕ → ℕ) (hd0 : D 0 = 1)
    (hds : ∀ j, D (j + 1) = D j + 1 + Nat.gcd (D j) (p ^ a)) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) :
    ∀ j, D j % p = (1 + 2 * (j % ((p + 1) / 2))) % p := by
  have hp3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h hp2
    · have := hp.two_le
      obtain ⟨k, hk⟩ := h
      omega
  obtain ⟨h, hh⟩ : ∃ h, p + 1 = 2 * h := by
    rcases hp.eq_two_or_odd' with h | ⟨k, hk⟩
    · exact absurd h hp2
    · exact ⟨k + 1, by omega⟩
  have hh2 : (p + 1) / 2 = h := by omega
  rw [hh2]
  have hpos : 0 < p := by omega
  intro j
  induction j with
  | zero => simp [hd0]
  | succ j ih =>
    rw [hds]
    set d := D j with hd
    have hdm : d = p * (d / p) + d % p := (Nat.div_add_mod d p).symm
    have hs : j % h < h := Nat.mod_lt _ (by omega)
    have hsucc : (j + 1) % h = (j % h + 1) % h := by
      rw [Nat.add_mod, Nat.one_mod_eq_one.mpr (by omega)]
    by_cases hlt : j % h + 1 < h
    · rw [hsucc, Nat.mod_eq_of_lt hlt]
      have hr : d % p = 1 + 2 * (j % h) := by
        rw [ih]; exact Nat.mod_eq_of_lt (by omega)
      have hnd : ¬ p ∣ d := by
        intro hdv
        rw [Nat.dvd_iff_mod_eq_zero] at hdv
        omega
      have hcop : Nat.Coprime d p := by
        rw [Nat.coprime_comm]; exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
      have hg : Nat.gcd d (p ^ a) = 1 := Nat.Coprime.pow_right a hcop
      rw [hg]
      generalize hk : d / p = k at hdm
      generalize hs' : j % h = s at hr hlt
      rw [hdm, hr]
      have : p * k + (1 + 2 * s) + 1 + 1 = (1 + 2 * (s + 1)) + p * k := by ring
      rw [this, Nat.add_mul_mod_self_left]
    · have hs1 : j % h + 1 = h := by omega
      rw [hsucc, hs1, Nat.mod_self]
      have hr : d % p = 0 := by
        rw [ih, show 1 + 2 * (j % h) = p by omega, Nat.mod_self]
      have hpd : p ∣ d := Nat.dvd_of_mod_eq_zero hr
      have hpg : p ∣ Nat.gcd d (p ^ a) :=
        Nat.dvd_gcd hpd (dvd_pow_self p (by omega))
      obtain ⟨x, hx⟩ := hpd
      obtain ⟨y, hy⟩ := hpg
      rw [hy, hx]
      have : p * x + 1 + p * y = 1 + 2 * 0 + p * (x + y) := by ring
      rw [this, Nat.add_mul_mod_self_left]

/-- GOAL B: at index j = (p^2 - 1) / 2 the test gcd is divisible by p. -/
theorem prime_power_fails (p a : ℕ) (D : ℕ → ℕ) (hd0 : D 0 = 1)
    (hds : ∀ j, D (j + 1) = D j + 1 + Nat.gcd (D j) (p ^ a)) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 2 ≤ a) :
    (p ^ 2 - 1) / 2 < p ^ a - 1 ∧
    Nat.gcd (2 * p ^ a + D ((p ^ 2 - 1) / 2) - 1) (2 * ((p ^ 2 - 1) / 2) + 1) ≠ 1 := by
  have hA := dseq_mod p a D hd0 hds hp hp2 (by omega)
  have hp3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h hp2
    · have := hp.two_le
      obtain ⟨k, hk⟩ := h
      omega
  obtain ⟨h, hh⟩ : ∃ h, p + 1 = 2 * h := by
    rcases hp.eq_two_or_odd' with h | ⟨k, hk⟩
    · exact absurd h hp2
    · exact ⟨k + 1, by omega⟩
  have hh2 : (p + 1) / 2 = h := by omega
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hsq : p ^ 2 = 2 * (q * h) + 1 := by
    have : q * (q + 2) = 2 * (q * h) := by
      rw [show q + 2 = 2 * h by omega]; ring
    rw [hq]; nlinarith
  have hj0 : (p ^ 2 - 1) / 2 = q * h := by
    rw [hsq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num)]
  have hmod : (q * h) % h = 0 := Nat.mul_mod_left q h
  have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have hqh : 4 ≤ q * h := by nlinarith
  rw [hj0]
  constructor
  · generalize p ^ a = A at hpow
    generalize p ^ 2 = B at hsq hpow
    omega
  · have hd := hA (q * h)
    rw [hh2, hmod] at hd
    have h1 : (1 + 2 * 0) % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1] at hd
    set d := D (q * h)
    have hdm : d = p * (d / p) + d % p := (Nat.div_add_mod d p).symm
    rw [hd] at hdm
    generalize d / p = K at hdm
    have hdiv1 : p ∣ 2 * p ^ a + d - 1 := by
      have e : 2 * p ^ a + d - 1 = p * (2 * p ^ (a - 1) + K) := by
        have : p ^ a = p * p ^ (a - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hdm, this]
        generalize p ^ (a - 1) = C
        rw [← Nat.add_assoc, Nat.add_sub_cancel]
        ring
      rw [e]; exact dvd_mul_right _ _
    have hdiv2 : p ∣ 2 * (q * h) + 1 := by
      rw [← hsq]; exact dvd_pow_self p (by norm_num)
    intro hg
    have := Nat.dvd_gcd hdiv1 hdiv2
    rw [hg] at this
    have := Nat.le_of_dvd one_pos this
    omega

theorem snd_ge (n : ℕ) (g : ℕ → ℕ × ℕ) (hg0 : g 0 = (n, 1))
    (hgs : ∀ j, g (j + 1) = ((g j).1 + Nat.gcd ((g j).1 + (g j).2) ((g j).1 - n + (j + 1)),
      (g j).2 + Nat.gcd ((g j).1 + n - (j + 1)) ((g j).2 + (j + 1) - 1))) (hn : 1 ≤ n) : ∀ j ≤ n - 1, j + 1 ≤ (g j).2 := by
  intro j hj
  induction j with
  | zero =>
    simp [hg0]
  | succ j ih =>
    have ihv := ih (by omega)
    have hpos : 0 < Nat.gcd ((g j).1 + n - (j + 1)) ((g j).2 + (j + 1) - 1) :=
      Nat.gcd_pos_of_pos_right _ (by
        have : 1 ≤ (g j).2 := by omega
        omega)
    have he : (g (j + 1)).2 =
        (g j).2 + Nat.gcd ((g j).1 + n - (j + 1)) ((g j).2 + (j + 1) - 1) := by rw [hgs]
    omega

theorem snd_eq (n : ℕ) (g : ℕ → ℕ × ℕ) (hg0 : g 0 = (n, 1))
    (hgs : ∀ j, g (j + 1) = ((g j).1 + Nat.gcd ((g j).1 + (g j).2) ((g j).1 - n + (j + 1)),
      (g j).2 + Nat.gcd ((g j).1 + n - (j + 1)) ((g j).2 + (j + 1) - 1))) (hn : 1 ≤ n) (hend : (g (n - 1)).2 = n) :
    ∀ j ≤ n - 1, (g j).2 = j + 1 := by
  have hge := snd_ge n g hg0 hgs hn
  have key : ∀ t ≤ n - 1, (g ((n - 1) - t)).2 = (n - 1) - t + 1 := by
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
      have hpos : 0 < Nat.gcd ((g m).1 + n - (m + 1)) ((g m).2 + (m + 1) - 1) :=
        Nat.gcd_pos_of_pos_right _ (by
          have : 1 ≤ (g m).2 := by
            have := hge m (by omega)
            omega
          omega)
      have he : (g (m + 1)).2 =
          (g m).2 +
            Nat.gcd ((g m).1 + n - (m + 1)) ((g m).2 + (m + 1) - 1) := by rw [hgs]
      have hgm := hge m (by omega)
      have hgoal : (g m).2 = m + 1 := by omega
      exact hgoal
  intro j hj
  have ht : (n - 1) - ((n - 1) - j) = j := by omega
  have hv := key ((n - 1) - j) (by omega)
  rw [ht] at hv
  exact hv

theorem inc_one (n : ℕ) (g : ℕ → ℕ × ℕ) (hg0 : g 0 = (n, 1))
    (hgs : ∀ j, g (j + 1) = ((g j).1 + Nat.gcd ((g j).1 + (g j).2) ((g j).1 - n + (j + 1)),
      (g j).2 + Nat.gcd ((g j).1 + n - (j + 1)) ((g j).2 + (j + 1) - 1))) (hn : 1 ≤ n) (hend : (g (n - 1)).2 = n) :
    ∀ j < n - 1,
      Nat.gcd ((g j).1 + n - (j + 1)) ((g j).2 + (j + 1) - 1) = 1 := by
  intro j hj
  have h0 := snd_eq n g hg0 hgs hn hend j (by omega)
  have h1 := snd_eq n g hg0 hgs hn hend (j + 1) (by omega)
  have he : (g (j + 1)).2 =
      (g j).2 + Nat.gcd ((g j).1 + n - (j + 1)) ((g j).2 + (j + 1) - 1) := by rw [hgs]
  omega

theorem dseq_ge (n : ℕ) (D : ℕ → ℕ) (hd0 : D 0 = 1)
    (hds : ∀ j, D (j + 1) = D j + 1 + Nat.gcd (D j) n) : ∀ j, 2 * j + 1 ≤ D j := by
  intro j
  induction j with
  | zero => simp [hd0]
  | succ j ih =>
    have hpos : 0 < Nat.gcd (D j) n := Nat.gcd_pos_of_pos_left _ (by omega)
    have he := hds j
    omega

theorem fst_inv (n : ℕ) (g : ℕ → ℕ × ℕ) (hg0 : g 0 = (n, 1))
    (hgs : ∀ j, g (j + 1) = ((g j).1 + Nat.gcd ((g j).1 + (g j).2) ((g j).1 - n + (j + 1)),
      (g j).2 + Nat.gcd ((g j).1 + n - (j + 1)) ((g j).2 + (j + 1) - 1)))
    (D : ℕ → ℕ) (hd0 : D 0 = 1)
    (hds : ∀ j, D (j + 1) = D j + 1 + Nat.gcd (D j) n) (hn : 1 ≤ n) (hend : (g (n - 1)).2 = n) :
    ∀ j ≤ n - 1, (g j).1 + (j + 1) = n + D j := by
  intro j hj
  induction j with
  | zero => simp [hg0, hd0]
  | succ j ih =>
    have ihv := ih (by omega)
    have hB := snd_eq n g hg0 hgs hn hend j (by omega)
    have hd := dseq_ge n D hd0 hds j
    have he : (g (j + 1)).1 =
        (g j).1 + Nat.gcd ((g j).1 + (g j).2) ((g j).1 - n + (j + 1)) := by rw [hgs]
    have h1 : (g j).1 + (g j).2 = n + D j := by omega
    have h2 : (g j).1 - n + (j + 1) = D j := by omega
    rw [h1, h2] at he
    have hg : Nat.gcd (n + D j) (D j) = Nat.gcd (D j) n := by
      rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm]
    have hds1 := hds j
    rw [hg] at he
    omega

/-- GOAL 1 -/
theorem reform (n : ℕ) (g : ℕ → ℕ × ℕ) (hg0 : g 0 = (n, 1))
    (hgs : ∀ j, g (j + 1) = ((g j).1 + Nat.gcd ((g j).1 + (g j).2) ((g j).1 - n + (j + 1)),
      (g j).2 + Nat.gcd ((g j).1 + n - (j + 1)) ((g j).2 + (j + 1) - 1)))
    (D : ℕ → ℕ) (hd0 : D 0 = 1)
    (hds : ∀ j, D (j + 1) = D j + 1 + Nat.gcd (D j) n) (hn : 1 ≤ n) (hend : (g (n - 1)).2 = n) :
    ∀ j < n - 1, Nat.gcd (2 * n + D j - 1) (2 * j + 1) = 1 := by
  intro j hj
  have hg := inc_one n g hg0 hgs hn hend j hj
  have hB := snd_eq n g hg0 hgs hn hend j (by omega)
  have hA := fst_inv n g hg0 hgs D hd0 hds hn hend j (by omega)
  have hd := dseq_ge n D hd0 hds j
  rw [hB] at hg
  have e1 : (g j).1 + n - (j + 1) = 2 * n + D j - 2 * (j + 1) := by omega
  have e2 : j + 1 + (j + 1) - 1 = 2 * j + 1 := by omega
  rw [e1, e2] at hg
  have e3 : 2 * n + D j - 1 = (2 * n + D j - 2 * (j + 1)) + (2 * j + 1) := by omega
  rw [e3, Nat.gcd_add_self_left]
  exact hg


theorem run_fail (n r j0 e : ℕ) (g : ℕ → ℕ × ℕ) (hg0 : g 0 = (n, 1))
    (hgs : ∀ j, g (j + 1) = ((g j).1 + Nat.gcd ((g j).1 + (g j).2) ((g j).1 - n + (j + 1)),
      (g j).2 + Nat.gcd ((g j).1 + n - (j + 1)) ((g j).2 + (j + 1) - 1)))
    (D : ℕ → ℕ) (hd0 : D 0 = 1)
    (hds : ∀ j, D (j + 1) = D j + 1 + Nat.gcd (D j) n) (hn : 1 ≤ n) (hr : r.Prime) (hr2 : r ≠ 2) (hend : (g (n - 1)).2 = n)
    (hj : j0 + r ≤ n - 1) (hrun : ∀ i, i < r → D (j0 + i) = 2 * (j0 + i) + 1 + e)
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
  have hg := reform n g hg0 hgs D hd0 hds hn hend (j0 + i) hjlt
  rw [hrun i hi] at hg
  have e3 : 2 * n + (2 * (j0 + i) + 1 + e) - 1 = (2 * n - 1 + e) + (2 * (j0 + i) + 1) := by
    omega
  rw [e3] at hg
  have hd := Nat.dvd_gcd (Nat.dvd_add hdiv hdi) hdi
  rw [hg] at hd
  exact hr.ne_one (Nat.dvd_one.mp hd)

lemma gcd_dvd_p (n p d B : ℕ) (hd0 : 0 < d) (hdB : d ≤ B) (hB : B < p ^ 2)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → B < q) : Nat.gcd d n ∣ p := by
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd d n := ⟨_, rfl⟩
  rw [← hg]
  have hg0 : g ≠ 0 := by rw [hg]; exact (Nat.gcd_pos_of_pos_left n hd0).ne'
  have hgd : g ∣ d := by rw [hg]; exact Nat.gcd_dvd_left d n
  have hgn : g ∣ n := by rw [hg]; exact Nat.gcd_dvd_right d n
  have hgle : g ≤ d := Nat.le_of_dvd hd0 hgd
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hg0 (p := p) (fun {r} hr hrg => by
    by_contra hne
    have h1 := hq r hr (hrg.trans hgn) hne
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hrg
    omega)
  generalize g.primeFactorsList.length = k at hpow
  subst hpow
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> simp
  · have h3 := Nat.le_of_dvd hd0 ((Nat.pow_dvd_pow p hk).trans hgd)
    omega

theorem dseq_pure (n p B : ℕ) (D : ℕ → ℕ) (hd0 : D 0 = 1)
    (hds : ∀ j, D (j + 1) = D j + 1 + Nat.gcd (D j) n) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hB : B < p ^ 2)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → B < q) :
    ∀ j, 2 * j + 1 + (p - 1) * (j / ((p + 1) / 2)) ≤ B →
      D j = 2 * j + 1 + (p - 1) * (j / ((p + 1) / 2)) := by
  obtain ⟨h, hh⟩ : ∃ h, p + 1 = 2 * h := by
    rcases hp.eq_two_or_odd' with h | ⟨k, hk⟩
    · exact absurd h hp2
    · exact ⟨k + 1, by omega⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hh2 : (q + 1 + 1) / 2 = h := by omega
  rw [hh2, Nat.add_sub_cancel]
  have hh0 : 0 < h := by omega
  intro j
  induction j with
  | zero => intro _; simp [hd0]
  | succ j ih =>
    intro hj
    have hmono : j / h ≤ (j + 1) / h := Nat.div_le_div_right (Nat.le_succ j)
    have hmono2 : q * (j / h) ≤ q * ((j + 1) / h) := Nat.mul_le_mul_left q hmono
    have hjB : 2 * j + 1 + q * (j / h) ≤ B := by omega
    have ihj := ih hjB
    rw [hds]
    rw [ihj]
    obtain ⟨c, hc⟩ : ∃ c, c = j / h := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = j % h := ⟨_, rfl⟩
    have hjcs : j = c * h + s := by
      rw [hc, hs, mul_comm]; exact (Nat.div_add_mod j h).symm
    have hslt : s < h := by rw [hs]; exact Nat.mod_lt j hh0
    rw [← hc] at hjB ⊢
    have hD : 2 * j + 1 + q * c = (q + 1) * (2 * c) + (2 * s + 1) := by
      have : c * (q + 2) = 2 * (c * h) := by rw [show q + 2 = 2 * h by omega]; ring
      rw [hjcs]; nlinarith [this]
    have hDpos : 0 < 2 * j + 1 + q * c := by omega
    have hK := gcd_dvd_p n (q + 1) _ B hDpos hjB hB hq
    rcases (Nat.dvd_prime hp).mp hK with hg | hg
    · rw [hg]
      have hnd : ¬ (q + 1) ∣ 2 * s + 1 := by
        intro hdv
        have h1 : (q + 1) ∣ 2 * j + 1 + q * c := by
          rw [hD]; exact (Nat.dvd_add_right (dvd_mul_right _ _)).mpr hdv
        have h2 := Nat.dvd_gcd h1 hpn
        rw [hg] at h2
        have := Nat.le_of_dvd one_pos h2
        omega
      have hs1 : s + 1 < h := by
        by_contra hcon
        exact hnd (by rw [show 2 * s + 1 = q + 1 by omega])
      have e : (j + 1) / h = c := by
        rw [show j + 1 = (s + 1) + c * h by rw [hjcs]; ring, Nat.add_mul_div_right _ _ hh0,
          Nat.div_eq_of_lt hs1, zero_add]
      rw [e]; ring
    · rw [hg]
      have hdv : (q + 1) ∣ 2 * s + 1 := by
        have h1 : (q + 1) ∣ 2 * j + 1 + q * c := by
          rw [← hg]; exact Nat.gcd_dvd_left _ _
        rw [hD] at h1
        exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h1
      have hs1 : s + 1 = h := by
        have := Nat.le_of_dvd (by omega) hdv
        omega
      have e : (j + 1) / h = c + 1 := by
        rw [show j + 1 = (c + 1) * h by rw [hjcs, ← hs1]; ring, Nat.mul_div_cancel _ hh0]
      rw [e]; ring

theorem fold_spec (n : ℕ) (hfin : OMA.S_mo_487119.finalB n = n) :
    ∃ g : ℕ → ℕ × ℕ, g 0 = (n, 1) ∧
      (∀ j, g (j + 1) = ((g j).1 + Nat.gcd ((g j).1 + (g j).2) ((g j).1 - n + (j + 1)),
        (g j).2 + Nat.gcd ((g j).1 + n - (j + 1)) ((g j).2 + (j + 1) - 1))) ∧
      (g (n - 1)).2 = n := by
  refine ⟨fun j => (List.range j).foldl (fun s j =>
      (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + (j + 1)),
       s.2 + Nat.gcd (s.1 + n - (j + 1)) (s.2 + (j + 1) - 1))) (n, 1), rfl, ?_, hfin⟩
  intro j
  simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem dseq_spec (n : ℕ) :
    ∃ D : ℕ → ℕ, D 0 = 1 ∧ ∀ j, D (j + 1) = D j + 1 + Nat.gcd (D j) n :=
  ⟨fun j => (fun d => d + 1 + Nat.gcd d n)^[j] 1, rfl,
    fun j => Function.iterate_succ_apply' (fun d => d + 1 + Nat.gcd d n) j 1⟩

theorem pp_fails (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 2 ≤ a) :
    OMA.S_mo_487119.finalB (p ^ a) ≠ p ^ a := by
  intro hfin
  obtain ⟨g, hg0, hgs, hend⟩ := fold_spec (p ^ a) hfin
  obtain ⟨D, hd0, hds⟩ := dseq_spec (p ^ a)
  obtain ⟨hlt, hne⟩ := prime_power_fails p a D hd0 hds hp hp2 ha
  have hn : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.pos
  exact hne (reform (p ^ a) g hg0 hgs D hd0 hds hn hend _ hlt)

theorem pure_fails (n p r : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrp : ¬ r ∣ p - 1) (hlt : 2 * r < p) (hn : p ^ 2 ≤ n)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → 2 * r * p < q) : OMA.S_mo_487119.finalB n ≠ n := by
  intro hfin
  obtain ⟨g, hg0, hgs, hend⟩ := fold_spec n hfin
  obtain ⟨D, hd0, hds⟩ := dseq_spec n
  have hr3 : 3 ≤ r := by
    have := hr.two_le; omega
  have hp2 : p ≠ 2 := by omega
  obtain ⟨m, hm, hmd⟩ : ∃ m, m < r ∧ r ∣ 2 * n - 1 + (p - 1) * m := by
    have := Fact.mk hr
    have hP : ((p - 1 : ℕ) : ZMod r) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hrp
    set x : ZMod r := -((2 * n - 1 : ℕ) : ZMod r) * ((p - 1 : ℕ) : ZMod r)⁻¹ with hx
    refine ⟨x.val, ZMod.val_lt x, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, hx,
      mul_comm (((p - 1 : ℕ) : ZMod r)), mul_assoc, inv_mul_cancel₀ hP]
    ring
  obtain ⟨h, hh⟩ : ∃ h, p + 1 = 2 * h := by
    rcases hp.eq_two_or_odd' with h | ⟨k, hk⟩
    · exact absurd h hp2
    · exact ⟨k + 1, by omega⟩
  have hh2 : (p + 1) / 2 = h := by omega
  have hh0 : 0 < h := by omega
  have hrh : r ≤ h := by omega
  have hB : 2 * r * p < p ^ 2 := by
    rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have hpure := dseq_pure n p (2 * r * p) D hd0 hds hp hp2 hpn hB hq
  rw [hh2] at hpure
  have hn1 : 1 ≤ n := by
    have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  refine run_fail n r (m * h) ((p - 1) * m) g hg0 hgs D hd0 hds hn1 hr hr2 hend ?_ ?_ hmd
  · have h1 : m * h + h ≤ r * h := by
      have := Nat.mul_le_mul_right h (show m + 1 ≤ r by omega)
      rw [add_mul, one_mul] at this; exact this
    have h2 : (2 * r) * (2 * h) ≤ (p - 1) * (p + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : (p - 1) * (p + 1) + 1 = p ^ 2 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    have h4 : (2 * r) * (2 * h) = 4 * (r * h) := by ring
    clear hpure hq hmd hfin hend hpn hrp
    omega
  · intro i hi
    have hdiv : (m * h + i) / h = m := by
      rw [add_comm, Nat.add_mul_div_right _ _ hh0, Nat.div_eq_of_lt (by omega), zero_add]
    have hbound : 2 * (m * h + i) + 1 + (p - 1) * ((m * h + i) / h) ≤ 2 * r * p := by
      rw [hdiv]
      have e1 : 2 * (m * h + i) + 1 + (p - 1) * m = 2 * (p * m) + 2 * i + 1 := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        have : m * (q + 2) = 2 * (m * h) := by rw [show q + 2 = 2 * h by omega]; ring
        nlinarith [this]
      have e2 : p * (m + 1) ≤ p * r := Nat.mul_le_mul_left p (by omega)
      have e3 : 2 * r * p = 2 * (p * r) := by ring
      rw [e1, e3]
      rw [mul_add, mul_one] at e2
      omega
    have := hpure (m * h + i) hbound
    rw [hdiv] at this
    exact this

end MO487119P


namespace MO487119Q
open OMA.S_mo_487119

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

theorem hitsP_ex : ∃ h : ℕ → ℕ → ℕ → ℕ, ∀ n p, h n p 0 = 0 ∧ ∀ j, h n p (j + 1) =
    h n p j + (if p ∣ Classical.choose dseq_ex n j then 1 else 0) :=
  ⟨fun n p j => Nat.rec 0
      (fun i acc => acc + (if p ∣ Classical.choose dseq_ex n i then 1 else 0)) j,
   fun _ _ => ⟨rfl, fun _ => rfl⟩⟩

theorem hitsP_zero (n p : ℕ) : Classical.choose hitsP_ex n p 0 = 0 :=
  (Classical.choose_spec hitsP_ex n p).1

theorem hitsP_succ (n p j : ℕ) : Classical.choose hitsP_ex n p (j + 1) =
    Classical.choose hitsP_ex n p j + (if p ∣ Classical.choose dseq_ex n j then 1 else 0) :=
  (Classical.choose_spec hitsP_ex n p).2 j

theorem fold_succ (n j : ℕ) : (Classical.choose fold_ex) n (j + 1) = Classical.choose f_ex n ((Classical.choose fold_ex) n j) j := by
  rw [fold_def, fold_def, List.range_succ, List.foldl_append]; rfl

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
    have he : (Classical.choose f_ex n ((Classical.choose fold_ex) n j) j).2 =
        ((Classical.choose fold_ex) n j).2 + Nat.gcd (((Classical.choose fold_ex) n j).1 + n - (j + 1)) (((Classical.choose fold_ex) n j).2 + (j + 1) - 1) := by rw [f_def]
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
      have he : (Classical.choose f_ex n ((Classical.choose fold_ex) n m) m).2 =
          ((Classical.choose fold_ex) n m).2 +
            Nat.gcd (((Classical.choose fold_ex) n m).1 + n - (m + 1)) (((Classical.choose fold_ex) n m).2 + (m + 1) - 1) := by rw [f_def]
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
  have he : (Classical.choose f_ex n ((Classical.choose fold_ex) n j) j).2 =
      ((Classical.choose fold_ex) n j).2 + Nat.gcd (((Classical.choose fold_ex) n j).1 + n - (j + 1)) (((Classical.choose fold_ex) n j).2 + (j + 1) - 1) := by rw [f_def]
  omega

theorem dseq_ge (n : ℕ) : ∀ j, 2 * j + 1 ≤ (Classical.choose dseq_ex) n j := by
  intro j
  induction j with
  | zero => simp [dseq_zero]
  | succ j ih =>
    have hpos : 0 < Nat.gcd ((Classical.choose dseq_ex) n j) n := Nat.gcd_pos_of_pos_left _ (by omega)
    have he := dseq_succ n j
    omega

theorem fst_inv (n : ℕ) (hn : 1 ≤ n) (hend : ((Classical.choose fold_ex) n (n - 1)).2 = n) :
    ∀ j ≤ n - 1, ((Classical.choose fold_ex) n j).1 + (j + 1) = n + (Classical.choose dseq_ex) n j := by
  intro j hj
  induction j with
  | zero => simp [fold_def, dseq_zero]
  | succ j ih =>
    have ihv := ih (by omega)
    have hB := snd_eq n hn hend j (by omega)
    have hd := dseq_ge n j
    rw [fold_succ]
    have he : (Classical.choose f_ex n ((Classical.choose fold_ex) n j) j).1 =
        ((Classical.choose fold_ex) n j).1 + Nat.gcd (((Classical.choose fold_ex) n j).1 + ((Classical.choose fold_ex) n j).2) (((Classical.choose fold_ex) n j).1 - n + (j + 1)) := by rw [f_def]
    have h1 : ((Classical.choose fold_ex) n j).1 + ((Classical.choose fold_ex) n j).2 = n + (Classical.choose dseq_ex) n j := by omega
    have h2 : ((Classical.choose fold_ex) n j).1 - n + (j + 1) = (Classical.choose dseq_ex) n j := by omega
    rw [h1, h2] at he
    have hg : Nat.gcd (n + (Classical.choose dseq_ex) n j) ((Classical.choose dseq_ex) n j) = Nat.gcd ((Classical.choose dseq_ex) n j) n := by
      rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm]
    have hds := dseq_succ n j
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

theorem mover_bridge (n r s : ℕ) (cnt : ℕ → ℕ) (hn : 1 ≤ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hs : ¬ r ∣ s)
    (hmod : ∀ j, (Classical.choose dseq_ex) n j % r = (2 * j + 1 + cnt j * s) % r)
    (hstep : ∀ j, cnt (j + 1) = cnt j ∨ cnt (j + 1) = cnt j + 1)
    (h0 : ∀ i, i < r → cnt i = 0)
    (hlong : ∀ j, cnt (j + 1) = cnt j + 1 → ∀ i, i < r → cnt (j + 1 + i) = cnt j + 1)
    (hmany : ∃ j, j + r ≤ n - 1 ∧ r - 1 ≤ cnt j) : finalB n ≠ n := by
  intro h
  obtain ⟨j, hj, hcj⟩ := hmany
  have hr0 : 0 < r := hr.pos
  have hc0 : cnt 0 = 0 := h0 0 hr0
  have reach : ∀ k m, m ≤ cnt k → ∃ k', k' ≤ k ∧ cnt k' = m := by
    intro k
    induction k with
    | zero => intro m hm; exact ⟨0, le_refl _, by omega⟩
    | succ k ih =>
      intro m hm
      rcases Nat.lt_or_ge (cnt k) m with hlt | hge
      · refine ⟨k + 1, le_refl _, ?_⟩
        rcases hstep k with h1 | h1 <;> omega
      · obtain ⟨k', hk', hk'e⟩ := ih m hge
        exact ⟨k', by omega, hk'e⟩
  have hex : ∀ m, m < r → ∃ k, cnt k = m := fun m hm => by
    obtain ⟨k', _, e⟩ := reach j m (by omega)
    exact ⟨k', e⟩
  classical
  let js : ℕ → ℕ := fun m => if hm : ∃ k, cnt k = m then Nat.find hm else 0
  have hjs_spec : ∀ m, m < r → cnt (js m) = m ∧ js m ≤ j ∧ ∀ k, k < js m → cnt k ≠ m := by
    intro m hm
    have he := hex m hm
    have hjsm : js m = Nat.find he := by simp only [js, dif_pos he]
    obtain ⟨k', hk', hk'e⟩ := reach j m (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hjsm]; exact Nat.find_spec he
    · rw [hjsm]; exact le_trans (Nat.find_min' he hk'e) hk'
    · intro k hk; rw [hjsm] at hk; exact Nat.find_min he hk
  have hrun : ∀ m, m < r → ∀ i, i < r → cnt (js m + i) = m := by
    intro m hm i hi
    obtain ⟨hc, _, hmin⟩ := hjs_spec m hm
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      have hz : js 0 = 0 := by
        by_contra hne
        exact hmin 0 (by omega) hc0
      rw [hz, Nat.zero_add]; exact h0 i hi
    · obtain ⟨k, hk⟩ : ∃ k, js m = k + 1 := by
        rcases Nat.eq_zero_or_pos (js m) with h' | h'
        · rw [h'] at hc; omega
        · exact ⟨js m - 1, by omega⟩
      have hk1 : cnt k ≠ m := hmin k (by omega)
      rw [hk] at hc
      have hinc : cnt (k + 1) = cnt k + 1 := by rcases hstep k with h1 | h1 <;> omega
      rw [hk]
      have := hlong k hinc i hi
      omega
  exact ap_fail n r s 0 js hn hr hr2 hs h
    (fun m hm => by have := (hjs_spec m hm).2.1; omega)
    (fun m hm i hi => by rw [hmod, hrun m hm i hi, Nat.zero_add])



theorem gcd_prime_ite (d p : ℕ) (hp : p.Prime) :
    Nat.gcd d p = if p ∣ d then p else 1 := by
  split_ifs with h
  · exact Nat.gcd_eq_right h
  · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)

theorem gcd_pq (p q d : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.gcd d (p * q) = (if p ∣ d then p else 1) * (if q ∣ d then q else 1) := by
  rw [Nat.Coprime.gcd_mul d ((Nat.coprime_primes hp hq).mpr hne), gcd_prime_ite d p hp,
    gcd_prime_ite d q hq]


theorem step_none (p q j : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h1 : ¬ p ∣ (Classical.choose dseq_ex) (p * q) j) (h2 : ¬ q ∣ (Classical.choose dseq_ex) (p * q) j) :
    (Classical.choose dseq_ex) (p * q) (j + 1) = (Classical.choose dseq_ex) (p * q) j + 2 := by
  rw [dseq_succ, gcd_pq p q _ hp hq hne, if_neg h1, if_neg h2]

theorem step_q (p q j : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h1 : ¬ p ∣ (Classical.choose dseq_ex) (p * q) j) (h2 : q ∣ (Classical.choose dseq_ex) (p * q) j) :
    (Classical.choose dseq_ex) (p * q) (j + 1) = (Classical.choose dseq_ex) (p * q) j + 1 + q := by
  rw [dseq_succ, gcd_pq p q _ hp hq hne, if_neg h1, if_pos h2, one_mul]

theorem step_p (p q j : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h1 : p ∣ (Classical.choose dseq_ex) (p * q) j) : ∃ u, (Classical.choose dseq_ex) (p * q) (j + 1) = p * u + 1 := by
  obtain ⟨c, hc⟩ := h1
  rw [dseq_succ, gcd_pq p q _ hp hq hne, if_pos ⟨c, hc⟩, hc]
  split_ifs
  · exact ⟨c + q, by ring⟩
  · exact ⟨c + 1, by ring⟩

theorem hitsP_modZ (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hrq : r ∣ q - 1) : ∀ j, ((Classical.choose dseq_ex) (p * q) j : ZMod r) =
      2 * j + 1 + ((Classical.choose hitsP_ex) (p * q) p j : ZMod r) * ((p : ZMod r) - 1) := by
  have hq1 : (q : ZMod r) = 1 := by
    have : q = (q - 1) + 1 := by have := hq.one_lt; omega
    rw [this, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hrq]; simp
  intro j
  induction j with
  | zero => simp [dseq_zero, hitsP_zero]
  | succ j ih =>
    rw [dseq_succ, gcd_pq p q _ hp hq hne]
    rw [hitsP_succ]
    split_ifs <;> push_cast
    · linear_combination ih + (p : ZMod r) * hq1
    · linear_combination ih
    · linear_combination ih + hq1
    · linear_combination ih

theorem hitsP_mod (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hrq : r ∣ q - 1) (j : ℕ) :
    (Classical.choose dseq_ex) (p * q) j % r = (2 * j + 1 + (Classical.choose hitsP_ex) (p * q) p j * (p - 1)) % r := by
  rw [← ZMod.natCast_eq_natCast_iff', hitsP_modZ p q r hp hq hne hrq j]
  push_cast [Nat.cast_sub hp.one_le]
  ring

theorem window (p q r t u : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h2r : 2 * r < p) (hrq2 : 2 * r < q)
    (hres : ∀ i, 1 ≤ i → i + 2 ≤ r → ¬ p ∣ q + 2 * i)
    (ht : (Classical.choose dseq_ex) (p * q) t = p * u + 1) :
    ∀ i, i + 2 ≤ r → ¬ p ∣ (Classical.choose dseq_ex) (p * q) (t + i) := by
  have inv : ∀ i, i + 2 ≤ r → ((Classical.choose dseq_ex) (p * q) (t + i) = p * u + 1 + 2 * i ∨
      ∃ k c, k < i ∧ p * u + 1 + 2 * k = q * c ∧ (Classical.choose dseq_ex) (p * q) (t + i) = p * u + 2 * i + q) ∧
      ¬ p ∣ (Classical.choose dseq_ex) (p * q) (t + i) := by
    have ndv : ∀ i, i + 2 ≤ r → ((Classical.choose dseq_ex) (p * q) (t + i) = p * u + 1 + 2 * i ∨
        ∃ k c, k < i ∧ p * u + 1 + 2 * k = q * c ∧ (Classical.choose dseq_ex) (p * q) (t + i) = p * u + 2 * i + q) →
        ¬ p ∣ (Classical.choose dseq_ex) (p * q) (t + i) := by
      intro i hi hcase hd
      rcases hcase with hA | ⟨k, c, hk, _, hB⟩
      · rw [hA, add_assoc] at hd
        have h1 := (Nat.dvd_add_right (dvd_mul_right p u)).mp hd
        have := Nat.le_of_dvd (by omega) h1
        omega
      · rw [hB, add_assoc] at hd
        have h1 := (Nat.dvd_add_right (dvd_mul_right p u)).mp hd
        rw [add_comm] at h1
        exact hres i (by omega) hi h1
    intro i
    induction i with
    | zero =>
      intro hi
      have hc : (Classical.choose dseq_ex) (p * q) (t + 0) = p * u + 1 + 2 * 0 ∨
          ∃ k c, k < 0 ∧ p * u + 1 + 2 * k = q * c ∧
            (Classical.choose dseq_ex) (p * q) (t + 0) = p * u + 2 * 0 + q := Or.inl (by simpa using ht)
      exact ⟨hc, ndv 0 hi hc⟩
    | succ i ih =>
      intro hi
      obtain ⟨hcase, hnp⟩ := ih (by omega)
      have hc : (Classical.choose dseq_ex) (p * q) (t + (i + 1)) = p * u + 1 + 2 * (i + 1) ∨
          ∃ k c, k < i + 1 ∧ p * u + 1 + 2 * k = q * c ∧
            (Classical.choose dseq_ex) (p * q) (t + (i + 1)) = p * u + 2 * (i + 1) + q := by
        rw [← add_assoc]
        rcases hcase with hA | ⟨k, c, hk, hkc, hB⟩
        · by_cases hqd : q ∣ (Classical.choose dseq_ex) (p * q) (t + i)
          · right
            obtain ⟨c, hc⟩ := hqd
            refine ⟨i, c, by omega, by rw [← hc, hA], ?_⟩
            rw [step_q p q _ hp hq hne hnp ⟨c, hc⟩, hA]; ring
          · left
            rw [step_none p q _ hp hq hne hnp hqd, hA]; ring
        · have hnq : ¬ q ∣ (Classical.choose dseq_ex) (p * q) (t + i) := by
            intro hd
            have e : (Classical.choose dseq_ex) (p * q) (t + i) = q * (c + 1) + (2 * (i - k) - 1) := by
              have : q * (c + 1) = q * c + q := by ring
              rw [this, hB]; omega
            rw [e] at hd
            have h1 := (Nat.dvd_add_right (dvd_mul_right q (c + 1))).mp hd
            have := Nat.le_of_dvd (by omega) h1
            omega
          right
          refine ⟨k, c, by omega, hkc, ?_⟩
          rw [step_none p q _ hp hq hne hnp hnq, hB]; ring
      exact ⟨hc, ndv (i + 1) hi hc⟩
  intro i hi
  exact (inv i hi).2

theorem hits_const (p q r t u : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h2r : 2 * r < p) (hrq2 : 2 * r < q)
    (hres : ∀ i, 1 ≤ i → i + 2 ≤ r → ¬ p ∣ q + 2 * i)
    (ht : (Classical.choose dseq_ex) (p * q) t = p * u + 1) :
    ∀ i, i < r → (Classical.choose hitsP_ex) (p * q) p (t + i) = (Classical.choose hitsP_ex) (p * q) p t := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [← add_assoc]
    rw [hitsP_succ]
    rw [if_neg (window p q r t u hp hq hne h2r hrq2 hres ht i (by omega)), ih (by omega), Nat.add_zero]

theorem run_plain (p q t : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ∀ m, (∀ i, i < m → ¬ p ∣ (Classical.choose dseq_ex) (p * q) (t + i) ∧ ¬ q ∣ (Classical.choose dseq_ex) (p * q) (t + i)) →
      (Classical.choose dseq_ex) (p * q) (t + m) = (Classical.choose dseq_ex) (p * q) t + 2 * m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    rw [← add_assoc, step_none p q _ hp hq hne (h m (by omega)).1 (h m (by omega)).2,
      ih (fun i hi => h i (by omega))]
    ring

theorem odd_cover (p D : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ∃ i, i < p ∧ p ∣ D + 2 * i := by
  obtain ⟨a, ha⟩ : ∃ a, p = 2 * a + 1 := by
    rcases hp.eq_two_or_odd' with h' | ⟨k, hk⟩
    · exact absurd h' hp2
    · exact ⟨k, hk⟩
  have hD := Nat.div_add_mod D p
  have hx : D % p < p := Nat.mod_lt D hp.pos
  set x := D % p
  set y := p * (D / p)
  rcases Nat.even_or_odd x with ⟨b, hb⟩ | ⟨b, hb⟩
  · rcases Nat.eq_zero_or_pos b with h0 | hpos
    · refine ⟨0, hp.pos, ⟨D / p, ?_⟩⟩; omega
    · refine ⟨p - b, by omega, ⟨D / p + 2, ?_⟩⟩
      rw [mul_add]; omega
  · refine ⟨a - b, by omega, ⟨D / p + 1, ?_⟩⟩
    rw [mul_add]; omega

theorem after_q (p q t c : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp2 : p ≠ 2)
    (hpq : 2 * p < q) (ht : (Classical.choose dseq_ex) (p * q) t = q * c + 1) :
    ∃ i, i < p ∧ p ∣ (Classical.choose dseq_ex) (p * q) (t + i) := by
  by_contra hno
  push Not at hno
  have run : ∀ m, m ≤ p → (Classical.choose dseq_ex) (p * q) (t + m) = q * c + 1 + 2 * m := by
    intro m
    induction m with
    | zero => intro _; simpa using ht
    | succ m ih =>
      intro hm
      have e := ih (by omega)
      have hnq : ¬ q ∣ (Classical.choose dseq_ex) (p * q) (t + m) := by
        intro hd
        rw [e, add_assoc] at hd
        have h1 := (Nat.dvd_add_right (dvd_mul_right q c)).mp hd
        have := Nat.le_of_dvd (by omega) h1
        omega
      rw [← add_assoc, step_none p q _ hp hq hne (hno m (by omega)) hnq, e]
      ring
  obtain ⟨i, hi, hd⟩ := odd_cover p ((Classical.choose dseq_ex) (p * q) t) hp hp2
  apply hno i hi
  rw [run i (by omega), ← ht]
  exact hd

theorem any_hit (p q t : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp2 : p ≠ 2) :
    ∃ i, i < p ∧ (p ∣ (Classical.choose dseq_ex) (p * q) (t + i) ∨ q ∣ (Classical.choose dseq_ex) (p * q) (t + i)) := by
  by_contra hno
  push Not at hno
  obtain ⟨i, hi, hd⟩ := odd_cover p ((Classical.choose dseq_ex) (p * q) t) hp hp2
  apply (hno i hi).1
  rw [run_plain p q t hp hq hne i (fun i' hi' => hno i' (by omega))]
  exact hd

theorem hit_within (p q t : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp2 : p ≠ 2)
    (hpq : 2 * p < q) : ∃ k, k < 2 * p ∧ p ∣ (Classical.choose dseq_ex) (p * q) (t + k) := by
  obtain ⟨i, hi, hd⟩ := any_hit p q t hp hq hne hp2
  by_cases hpd : p ∣ (Classical.choose dseq_ex) (p * q) (t + i)
  · exact ⟨i, by omega, hpd⟩
  · have hqd : q ∣ (Classical.choose dseq_ex) (p * q) (t + i) := hd.resolve_left hpd
    obtain ⟨c, hc⟩ := hqd
    have e : (Classical.choose dseq_ex) (p * q) (t + i + 1) = q * (c + 1) + 1 := by
      rw [step_q p q _ hp hq hne hpd ⟨c, hc⟩, hc]; ring
    obtain ⟨i', hi', hd'⟩ := after_q p q (t + i + 1) (c + 1) hp hq hne hp2 hpq e
    refine ⟨i + 1 + i', by omega, ?_⟩
    rw [show t + (i + 1 + i') = t + i + 1 + i' by omega]
    exact hd'

theorem hitsP_mono (n p j : ℕ) : ∀ m, (Classical.choose hitsP_ex) n p j ≤ (Classical.choose hitsP_ex) n p (j + m) := by
  intro m
  induction m with
  | zero => exact le_refl _
  | succ m ih =>
    rw [← add_assoc]
    rw [hitsP_succ]
    omega

theorem hitsP_lower (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp2 : p ≠ 2)
    (hpq : 2 * p < q) : ∀ m, m ≤ (Classical.choose hitsP_ex) (p * q) p (2 * p * m) := by
  intro m
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨k, hk, hd⟩ := hit_within p q (2 * p * m) hp hq hne hp2 hpq
    have h1 : (Classical.choose hitsP_ex) (p * q) p (2 * p * m + k + 1) = (Classical.choose hitsP_ex) (p * q) p (2 * p * m + k) + 1 := by
      rw [hitsP_succ, if_pos hd]
    have h2 := hitsP_mono (p * q) p (2 * p * m) k
    have h3 := hitsP_mono (p * q) p (2 * p * m + k + 1) (2 * p - k - 1)
    rw [show 2 * p * m + k + 1 + (2 * p - k - 1) = 2 * p * (m + 1) by
      rw [mul_add, mul_one]; omega] at h3
    omega

theorem qfix (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (h2r : 2 * r < p) (hpq : 2 * p < q) (hrq : r ∣ q - 1) (hrp : ¬ r ∣ p - 1)
    (hres : ∀ i, 1 ≤ i → i + 2 ≤ r → ¬ p ∣ q + 2 * i) :
    OMA.S_mo_487119.finalB (p * q) ≠ p * q := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hne : p ≠ q := by omega
  have hp2 : p ≠ 2 := by omega
  have hrq2 : 2 * r < q := by omega
  have hpos : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  apply mover_bridge (p * q) r (p - 1) ((Classical.choose hitsP_ex) (p * q) p) hpos hr hr2 hrp
  · exact hitsP_mod p q r hp hq hne hrq
  · intro j
    rw [hitsP_succ]
    split_ifs <;> simp
  · intro i hi
    have := hits_const p q r 0 0 hp hq hne h2r hrq2 hres (by simp [dseq_zero]) i hi
    rw [Nat.zero_add] at this
    rw [this, hitsP_zero]
  · intro j hj i hi
    have hpd : p ∣ (Classical.choose dseq_ex) (p * q) j := by
      by_contra hn
      rw [hitsP_succ, if_neg hn] at hj
      omega
    obtain ⟨u, hu⟩ := step_p p q j hp hq hne hpd
    rw [hits_const p q r (j + 1) u hp hq hne h2r hrq2 hres hu i hi, hj]
  · refine ⟨2 * p * (r - 1), ?_, ?_⟩
    · have hX : 2 * p * (r - 1) + 2 * p = 2 * p * r := by
        rw [← mul_add_one]; congr 1; omega
      have hY : 2 * p * r ≤ p * q := by
        rw [mul_comm 2 p, mul_assoc]
        exact Nat.mul_le_mul_left p (by omega)
      omega
    · exact hitsP_lower p q hp hq hne hp2 hpq (r - 1)

end MO487119Q


namespace MO487119N
open OMA.S_mo_487119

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

theorem fold_succ (n j : ℕ) : Classical.choose fold_ex n (j + 1) =
    Classical.choose f_ex n (Classical.choose fold_ex n j) j := by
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
        ((Classical.choose fold_ex) n j).2 + Nat.gcd (((Classical.choose fold_ex) n j).1 + n - (j + 1)) (((Classical.choose fold_ex) n j).2 + (j + 1) - 1) := by rw [f_def]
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
            Nat.gcd (((Classical.choose fold_ex) n m).1 + n - (m + 1)) (((Classical.choose fold_ex) n m).2 + (m + 1) - 1) := by rw [f_def]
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
      ((Classical.choose fold_ex) n j).2 + Nat.gcd (((Classical.choose fold_ex) n j).1 + n - (j + 1)) (((Classical.choose fold_ex) n j).2 + (j + 1) - 1) := by rw [f_def]
  omega

theorem dseq_ge (n : ℕ) : ∀ j, 2 * j + 1 ≤ (Classical.choose dseq_ex) n j := by
  intro j
  induction j with
  | zero => simp [dseq_zero]
  | succ j ih =>
    have hpos : 0 < Nat.gcd ((Classical.choose dseq_ex) n j) n := Nat.gcd_pos_of_pos_left _ (by omega)
    have he : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := dseq_succ _ _
    omega

theorem fst_inv (n : ℕ) (hn : 1 ≤ n) (hend : ((Classical.choose fold_ex) n (n - 1)).2 = n) :
    ∀ j ≤ n - 1, ((Classical.choose fold_ex) n j).1 + (j + 1) = n + (Classical.choose dseq_ex) n j := by
  intro j hj
  induction j with
  | zero => simp [fold_def, dseq_zero]
  | succ j ih =>
    have ihv := ih (by omega)
    have hB := snd_eq n hn hend j (by omega)
    have hd := dseq_ge n j
    rw [fold_succ]
    have he : ((Classical.choose f_ex) n ((Classical.choose fold_ex) n j) j).1 =
        ((Classical.choose fold_ex) n j).1 + Nat.gcd (((Classical.choose fold_ex) n j).1 + ((Classical.choose fold_ex) n j).2) (((Classical.choose fold_ex) n j).1 - n + (j + 1)) := by rw [f_def]
    have h1 : ((Classical.choose fold_ex) n j).1 + ((Classical.choose fold_ex) n j).2 = n + (Classical.choose dseq_ex) n j := by omega
    have h2 : ((Classical.choose fold_ex) n j).1 - n + (j + 1) = (Classical.choose dseq_ex) n j := by omega
    rw [h1, h2] at he
    have hg : Nat.gcd (n + (Classical.choose dseq_ex) n j) ((Classical.choose dseq_ex) n j) = Nat.gcd ((Classical.choose dseq_ex) n j) n := by
      rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm]
    have hds : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := dseq_succ _ _
    rw [hg] at he
    omega

/-- GOAL 1 -/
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

/-- congruence version of run_fail: the orbit only has to agree with 2j+1+e modulo r -/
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

/-- r phases whose offsets form an arithmetic progression with difference w, r not dividing w -/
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


/-- closed form of the orbit over r consecutive pure p-phases starting anywhere, just after a p-hit -/
theorem dseq_pure_from (n p r j1 : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (hd : (Classical.choose dseq_ex) n j1 % p = 1)
    (hg : ∀ d, (Classical.choose dseq_ex) n j1 ≤ d → d ≤ (Classical.choose dseq_ex) n j1 + 2 * r * p → Nat.gcd d n ∣ p) :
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
    have hK := hg ((Classical.choose dseq_ex) n j1 + 2 * i + q * c) (by omega) (by omega)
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

/-- r consecutive pure p-phases anywhere in the orbit force finalB n ≠ n -/
theorem pure_anywhere (n p r j1 : ℕ) (hn : 1 ≤ n) (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrp : ¬ r ∣ p - 1) (hlt : 2 * r < p)
    (hd : (Classical.choose dseq_ex) n j1 % p = 1)
    (hg : ∀ d, (Classical.choose dseq_ex) n j1 ≤ d → d ≤ (Classical.choose dseq_ex) n j1 + 2 * r * p → Nat.gcd d n ∣ p)
    (hrange : j1 + r * ((p + 1) / 2) ≤ n - 1) : finalB n ≠ n := by
  intro hfin
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hp2 : p ≠ 2 := by omega
  have hpure := dseq_pure_from n p r j1 hp hp2 hpn hd hg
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

/-- dseq_pure_from with the gcd hypothesis only on the visited half-windows -/
theorem dseq_pure_from_vis (n p r j1 : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (hd : (Classical.choose dseq_ex) n j1 % p = 1)
    (hg : ∀ d, (Classical.choose dseq_ex) n j1 ≤ d → d ≤ (Classical.choose dseq_ex) n j1 + 2 * r * p →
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
    have hK := hg ((Classical.choose dseq_ex) n j1 + 2 * i + q * c) (by omega) (by omega) hvis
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

/-- pure_anywhere with the gcd hypothesis only on the visited half-windows -/
theorem pure_anywhere_vis (n p r j1 : ℕ) (hn : 1 ≤ n) (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrp : ¬ r ∣ p - 1) (hlt : 2 * r < p)
    (hd : (Classical.choose dseq_ex) n j1 % p = 1)
    (hg : ∀ d, (Classical.choose dseq_ex) n j1 ≤ d → d ≤ (Classical.choose dseq_ex) n j1 + 2 * r * p →
      (d - (Classical.choose dseq_ex) n j1) % (2 * p) < p → Nat.gcd d n ∣ p)
    (hrange : j1 + r * ((p + 1) / 2) ≤ n - 1) : finalB n ≠ n := by
  intro hfin
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hp2 : p ≠ 2 := by omega
  have hpure := dseq_pure_from_vis n p r j1 hp hp2 hpn hd hg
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

/-! Semiprimes `p * q` with `q ≡ -1 (mod p)` -/

theorem exists_r (p : ℕ) (hp : p.Prime) (h13 : 13 ≤ p) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ p - 1 ∧ 2 * r < p := by
  by_cases h3 : 3 ∣ p - 1
  · by_cases h5 : 5 ∣ p - 1
    · have h15 : 15 ∣ p - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h5
      have hp31 : 31 ≤ p := by
        obtain ⟨t, ht⟩ := h15
        rcases Nat.lt_or_ge t 2 with ht2 | ht2
        · have : p = 16 := by omega
          subst this; norm_num at hp
        · omega
      obtain ⟨r, hr, hmr, hrm⟩ := Nat.exists_prime_lt_and_le_two_mul ((p - 1) / 4) (by omega)
      refine ⟨r, hr, by omega, ?_, by omega⟩
      intro hrd
      have hr8 : 8 ≤ r := by omega
      have hcop : Nat.Coprime 15 r := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hr]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        interval_cases r <;> first | omega | norm_num at hr
      have := Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h15 hrd)
      omega
    · exact ⟨5, Nat.prime_five, by norm_num, h5, by omega⟩
  · exact ⟨3, Nat.prime_three, by norm_num, h3, by omega⟩

theorem gcd_small (a p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ha : 0 < a) (hap : a < p)
    (hpq : p < q) : Nat.gcd a (p * q) = 1 := by
  have h1 : Nat.Coprime a p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
    (fun h => absurd (Nat.le_of_dvd ha h) (by omega)))
  have h2 : Nat.Coprime a q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).2
    (fun h => absurd (Nat.le_of_dvd ha h) (by omega)))
  exact Nat.Coprime.mul_right h1 h2

theorem dseq_small (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ∀ i, 2 * i + 1 ≤ p → (Classical.choose dseq_ex) (p * q) i = 2 * i + 1 := by
  intro i
  induction i with
  | zero => intro _; exact dseq_zero _
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have he : (Classical.choose dseq_ex) (p * q) (i + 1) =
        (Classical.choose dseq_ex) (p * q) i + 1 + Nat.gcd ((Classical.choose dseq_ex) (p * q) i) (p * q) := dseq_succ _ _
    rw [h1] at he
    have h3 := gcd_small (2 * i + 1) p q hp hq (by omega) (by omega) hpq
    omega

theorem q_neg_one_r (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrp : ¬ r ∣ p - 1) (hlt : 2 * r < p) (hpq : p < q) (hmod : q % p = p - 1) :
    finalB (p * q) ≠ p * q := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hp7 : 7 ≤ p := by omega
  obtain ⟨h, hh⟩ : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨u, hu⟩ : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ : ∃ k, q + 1 = 2 * p * k := by
    have hqd := Nat.div_add_mod q p
    obtain ⟨m, hm⟩ : ∃ m, m = q / p := ⟨_, rfl⟩
    rw [← hm, hmod] at hqd
    have h1 : q + 1 = p * (m + 1) := by
      have : p * (m + 1) = p * m + p := by ring
      omega
    obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' (m + 1)
    · exact ⟨a, by rw [h1, ha]; ring⟩
    · exfalso
      rw [ha, show p * (2 * a + 1) = 2 * (p * a) + p by ring] at h1
      omega
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hk; omega
    · exact h0
  have hpos : 1 ≤ p * q := Nat.mul_pos (by omega) (by omega)
  have hDh : (Classical.choose dseq_ex) (p * q) h = p := by
    rw [dseq_small p q hp hq hpq h (by omega)]; omega
  have hD : (Classical.choose dseq_ex) (p * q) (h + 1) = 2 * p + 1 := by
    have he : (Classical.choose dseq_ex) (p * q) (h + 1) =
        (Classical.choose dseq_ex) (p * q) h + 1 + Nat.gcd ((Classical.choose dseq_ex) (p * q) h) (p * q) := dseq_succ _ _
    rw [he, hDh, Nat.gcd_eq_left (dvd_mul_right p q)]; ring
  have hj : (p + 1) / 2 = h + 1 := by omega
  apply pure_anywhere_vis (p * q) p r (h + 1) hpos hp (dvd_mul_right p q) hr hr2 hrp hlt
  · rw [hD, show 2 * p + 1 = 1 + p * 2 by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  · intro d hd1 hd2 hdm
    rw [hD] at hd1 hd2 hdm
    have hnq : ¬ q ∣ d := by
      rintro ⟨b, hb⟩
      have hb1 : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with h0 | h0
        · rw [h0, mul_zero] at hb; omega
        · exact h0
      have h2pq : 2 * p * 1 ≤ 2 * p * k := Nat.mul_le_mul_left _ hk1
      have hbp : b < p := by
        by_contra hbp
        replace hbp := Nat.le_of_not_lt hbp
        have e1 : q * p ≤ q * b := Nat.mul_le_mul_left _ hbp
        have e2 : (2 * r + 1) * p ≤ p * p := Nat.mul_le_mul_right _ (by omega)
        have e3 : (2 * p) * p ≤ (q + 1) * p := Nat.mul_le_mul_right _ (by omega)
        have e5 : 7 * p ≤ p * p := Nat.mul_le_mul_right _ hp7
        nlinarith
      obtain ⟨c, hc⟩ : ∃ c, d + b = 2 * p * c :=
        ⟨k * b, by rw [hb, show q * b + b = (q + 1) * b by ring, hk]; ring⟩
      have hc2 : 2 ≤ c := by
        by_contra hc2
        have : 2 * p * c ≤ 2 * p * 1 := Nat.mul_le_mul_left _ (by omega)
        omega
      obtain ⟨e, rfl⟩ : ∃ e, c = e + 2 := ⟨c - 2, by omega⟩
      have hx : d - (2 * p + 1) = (2 * p - b - 1) + 2 * p * e := by
        rw [show 2 * p * (e + 2) = 2 * p * e + 4 * p by ring] at hc
        omega
      rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hdm
      omega
    have hg1 : Nat.Coprime (Nat.gcd d (p * q)) q :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).2
        (fun hh' => hnq (hh'.trans (Nat.gcd_dvd_left d _))))
    exact hg1.dvd_of_dvd_mul_right (Nat.gcd_dvd_right d (p * q))
  · rw [hj]
    have e1 : h + 1 + r * (h + 1) = (r + 1) * (h + 1) := by ring
    have e2 : (r + 1) * (h + 1) ≤ (h + 1) * (h + 1) := Nat.mul_le_mul_right _ (by omega)
    have e3 : p * (p + 1) ≤ p * q := Nat.mul_le_mul_left _ (by omega)
    have e3' : p * (p + 1) = p * p + p := by ring
    have e4 : (h + 1) * (h + 1) + 1 ≤ p * p := by rw [hh]; nlinarith
    omega

theorem q_neg_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hpq : p < q)
    (hmod : q % p = p - 1) : finalB (p * q) ≠ p * q := by
  obtain ⟨r, hr, hr2, hrp, hlt⟩ := exists_r p hp h13
  exact q_neg_one_r p q r hp hq hr hr2 hrp hlt hpq hmod

end MO487119N

namespace MO487119D
open OMA.S_mo_487119

theorem dseq_low (n p : ℕ) (hsm : ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) (hn : n ≠ 0) :
    ∀ j, 2 * j + 1 ≤ p → (Classical.choose MO487119N.dseq_ex) n j = 2 * j + 1 := by
  intro j
  induction j with
  | zero => intro _; exact MO487119N.dseq_zero _
  | succ j ih =>
    intro hj
    rw [MO487119N.dseq_succ, ih (by omega)]
    have hg : Nat.gcd (2 * j + 1) n = 1 := by
      by_contra hne
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
      have h1 := hsm q hq (hqd.trans (Nat.gcd_dvd_right _ _))
      have h2 := Nat.le_of_dvd (by omega) (hqd.trans (Nat.gcd_dvd_left _ _))
      omega
    rw [hg]; ring

/-- Theorem D at the start of the orbit: the walk passes d = p and then 2p + 1, so r pure
p-phases follow unless a foreign divisor sits on their visible halves. -/
theorem vis_start (n p r : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hsm : ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q)
    (hn : p ^ 2 ≤ n) (hr : r.Prime) (hr2 : r ≠ 2) (hrp : ¬ r ∣ p - 1) (hlt : 2 * r < p)
    (hg : ∀ d, 2 * p + 1 ≤ d → d ≤ 2 * p + 1 + 2 * r * p → (d - (2 * p + 1)) % (2 * p) < p →
      Nat.gcd d n ∣ p) : finalB n ≠ n := by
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
  refine MO487119N.pure_anywhere_vis n p r ((p - 1) / 2 + 1) (by omega) hp hpn hr hr2 hrp hlt ?_ ?_ ?_
  · rw [hj1, show 2 * p + 1 = 1 + p * 2 by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hp.one_lt
  · rw [hj1]; exact hg
  · have h1 : (p + 1) / 2 ≤ p := by omega
    have h2 : r * ((p + 1) / 2) ≤ r * p := Nat.mul_le_mul_left r h1
    have h3 : (r + 1) * p ≤ p ^ 2 - p := by
      have : r + 1 ≤ p - 1 := by omega
      have := Nat.mul_le_mul_right p this
      rw [Nat.sub_mul, one_mul, ← sq] at this; exact this
    have h4 : p ≤ p ^ 2 := by nlinarith
    rw [add_mul] at h3
    omega

end MO487119D

namespace MO487119S
open OMA.S_mo_487119

theorem walk (n j x E : ℕ) (hj : (Classical.choose MO487119N.dseq_ex) n j = x) (he : 2 * j + E + 1 = x)
    (L : ℕ) (hc : ∀ i, i < L → Nat.gcd (x + 2 * i) n = 1) :
    (Classical.choose MO487119N.dseq_ex) n (j + L) = x + 2 * L ∧ 2 * (j + L) + E + 1 = x + 2 * L := by
  have key : ∀ i, i ≤ L → (Classical.choose MO487119N.dseq_ex) n (j + i) = x + 2 * i := by
    intro i
    induction i with
    | zero => intro _; simpa using hj
    | succ i ih =>
      intro hi
      rw [← add_assoc, MO487119N.dseq_succ, ih (by omega), hc i (by omega)]
      ring
  exact ⟨key L le_rfl, by omega⟩

theorem hit (n j x E g : ℕ) (hj : (Classical.choose MO487119N.dseq_ex) n j = x) (he : 2 * j + E + 1 = x)
    (hg : Nat.gcd x n = g + 1) :
    (Classical.choose MO487119N.dseq_ex) n (j + 1) = x + 1 + (g + 1) ∧
      2 * (j + 1) + (E + g) + 1 = x + 1 + (g + 1) := by
  refine ⟨by rw [MO487119N.dseq_succ, hj, hg], by omega⟩

theorem ndvd (y p a s : ℕ) (hy : y = a * p + s) (hs : 0 < s) (hsp : s < p) : ¬ p ∣ y := by
  intro h
  rw [hy] at h
  have := (Nat.dvd_add_right (dvd_mul_left p a)).mp h
  exact absurd (Nat.le_of_dvd hs this) (by omega)

theorem cop (y p q : ℕ) (hp : p.Prime) (hq : q.Prime) (a b s u : ℕ) (hy1 : y = a * p + s) (hs : 0 < s)
    (hsp : s < p) (hy2 : y = b * q + u) (hu : 0 < u) (huq : u < q) : Nat.gcd y (p * q) = 1 :=
  Nat.Coprime.mul_right ((hp.coprime_iff_not_dvd.mpr (ndvd y p a s hy1 hs hsp)).symm)
    ((hq.coprime_iff_not_dvd.mpr (ndvd y q b u hy2 hu huq)).symm)

theorem gcd_p (a p q : ℕ) (hq : q.Prime) (ha : 0 < a) (haq : a < q) : Nat.gcd (a * p) (p * q) = p := by
  rw [mul_comm a p, Nat.gcd_mul_left]
  have : Nat.gcd a q = 1 := (Nat.coprime_comm.mp ((hq.coprime_iff_not_dvd).mpr
    (fun h => absurd (Nat.le_of_dvd ha h) (by omega))))
  rw [this, mul_one]

theorem gcd_q (b p q : ℕ) (hp : p.Prime) (hb : 0 < b) (hbp : b < p) : Nat.gcd (b * q) (p * q) = q := by
  rw [Nat.gcd_mul_right]
  have : Nat.gcd b p = 1 := (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr
    (fun h => absurd (Nat.le_of_dvd hb h) (by omega))))
  rw [this, one_mul]

/-- One block of the walk for n = p q, q = 6p + 1, p = 2(k + t) + 1: hits (12k+1)p, (12k+3)p,
(12k+5)p, (2k+1)q, each followed by its walk of steps of 2. -/
theorem block (p q k t j E : ℕ) (hp : p.Prime) (hq : q.Prime) (hpd : p = 2 * (k + t) + 1)
    (hqd : q = 6 * p + 1) (ht : 1 ≤ t) (hkq : 12 * k + 5 < q)
    (hj : (Classical.choose MO487119N.dseq_ex) (p * q) j = 12 * k * p + 2 * k + 1)
    (he : 2 * j + E + 1 = 12 * k * p + 2 * k + 1) :
    ∃ j', (Classical.choose MO487119N.dseq_ex) (p * q) j' = 12 * (k + 1) * p + 2 * (k + 1) + 1 ∧
      2 * j' + (E + (3 * (2 * (k + t)) + 6 * p)) + 1 = 12 * (k + 1) * p + 2 * (k + 1) + 1 := by
  have hgp : p = 2 * (k + t) + 1 := hpd
  obtain ⟨w1, e1⟩ := walk (p * q) j _ E hj he t (fun i hi => cop _ p q hp hq (12 * k) (2 * k)
    (2 * k + 1 + 2 * i) (2 * i + 1) (by ring) (by omega) (by omega) (by rw [hqd]; ring) (by omega) (by omega))
  rw [show 12 * k * p + 2 * k + 1 + 2 * t = (12 * k + 1) * p by rw [hpd]; ring] at w1 e1
  obtain ⟨w2, e2⟩ := hit (p * q) _ _ _ (2 * (k + t)) w1 e1
    ((gcd_p _ p q hq (by omega) (by omega)).trans hgp)
  rw [show (12 * k + 1) * p + 1 + (2 * (k + t) + 1) = (12 * k + 2) * p + 1 by rw [hpd]; ring] at w2 e2
  obtain ⟨w3, e3⟩ := walk (p * q) _ _ _ w2 e2 (k + t) (fun i hi => cop _ p q hp hq (12 * k + 2) (2 * k)
    (1 + 2 * i) (2 * p + 1 - 2 * k + 2 * i) (by ring) (by omega) (by omega)
    (by rw [hqd]; zify [show 2 * k ≤ 2 * p + 1 by omega]; push_cast; ring) (by omega) (by omega))
  rw [show (12 * k + 2) * p + 1 + 2 * (k + t) = (12 * k + 3) * p by rw [hpd]; ring] at w3 e3
  obtain ⟨w4, e4⟩ := hit (p * q) _ _ _ (2 * (k + t)) w3 e3
    ((gcd_p _ p q hq (by omega) (by omega)).trans hgp)
  rw [show (12 * k + 3) * p + 1 + (2 * (k + t) + 1) = (12 * k + 4) * p + 1 by rw [hpd]; ring] at w4 e4
  obtain ⟨w5, e5⟩ := walk (p * q) _ _ _ w4 e4 (k + t) (fun i hi => cop _ p q hp hq (12 * k + 4) (2 * k)
    (1 + 2 * i) (4 * p + 1 - 2 * k + 2 * i) (by ring) (by omega) (by omega)
    (by rw [hqd]; zify [show 2 * k ≤ 4 * p + 1 by omega]; push_cast; ring) (by omega) (by omega))
  rw [show (12 * k + 4) * p + 1 + 2 * (k + t) = (12 * k + 5) * p by rw [hpd]; ring] at w5 e5
  obtain ⟨w6, e6⟩ := hit (p * q) _ _ _ (2 * (k + t)) w5 e5
    ((gcd_p _ p q hq (by omega) (by omega)).trans hgp)
  rw [show (12 * k + 5) * p + 1 + (2 * (k + t) + 1) = (12 * k + 6) * p + 1 by rw [hpd]; ring] at w6 e6
  obtain ⟨w7, e7⟩ := walk (p * q) _ _ _ w6 e6 k (fun i hi => cop _ p q hp hq (12 * k + 6) (2 * k)
    (1 + 2 * i) (6 * p + 1 - 2 * k + 2 * i) (by ring) (by omega) (by omega)
    (by rw [hqd]; zify [show 2 * k ≤ 6 * p + 1 by omega]; push_cast; ring) (by omega) (by omega))
  rw [show (12 * k + 6) * p + 1 + 2 * k = (2 * k + 1) * q by rw [hqd]; ring] at w7 e7
  obtain ⟨w8, e8⟩ := hit (p * q) _ _ _ (6 * p) w7 e7
    ((gcd_q _ p q hp (by omega) (by omega)).trans (by rw [hqd]))
  have v8 : (2 * k + 1) * q + 1 + (6 * p + 1) = 12 * (k + 1) * p + 2 * (k + 1) + 1 := by rw [hqd]; ring
  rw [v8] at w8 e8
  refine ⟨_, w8, ?_⟩
  linarith

theorem blocks (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqd : q = 6 * p + 1) (hpo : p % 2 = 1) :
    ∀ m, 2 * m + 1 ≤ p → ∃ j, (Classical.choose MO487119N.dseq_ex) (p * q) j = 12 * m * p + 2 * m + 1 ∧
      2 * j + m * (3 * (p - 1) + 6 * p) + 1 = 12 * m * p + 2 * m + 1 := by
  intro m
  induction m with
  | zero => intro _; exact ⟨0, by simpa using MO487119N.dseq_zero (p * q), by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨j, hj, he⟩ := ih (by omega)
    obtain ⟨j', hj', he'⟩ := block p q m ((p - 1) / 2 - m) j _ hp hq (by omega) hqd (by omega)
      (by omega) hj he
    refine ⟨j', hj', ?_⟩
    have e : 3 * (2 * (m + ((p - 1) / 2 - m))) = 3 * (p - 1) := by congr 1; omega
    rw [e] at he'
    linarith

theorem six_fails (p r : ℕ) (hp : p.Prime) (hq : (6 * p + 1).Prime) (hr : r.Prime) (hr5 : 5 ≤ r)
    (hrw : ¬ r ∣ 3 * p - 1) (hpr : 4 * r + 3 ≤ p) : finalB (p * (6 * p + 1)) ≠ p * (6 * p + 1) := by
  intro hfin
  have hpo : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  set q := 6 * p + 1 with hqd
  have hw : ¬ r ∣ 3 * (p - 1) + 6 * p := by
    rw [show 3 * (p - 1) + 6 * p = 3 * (3 * p - 1) by omega]
    intro h
    rcases (Nat.Prime.dvd_mul hr).mp h with h3 | h3
    · have := Nat.le_of_dvd (by norm_num) h3; omega
    · exact hrw h3
  have hS : ∀ m, m < r → ∃ j, (Classical.choose MO487119N.dseq_ex) (p * q) j
      = 12 * (m + 1) * p + 2 * (m + 1) + 1 ∧
      2 * j + (m + 1) * (3 * (p - 1) + 6 * p) + 1 = 12 * (m + 1) * p + 2 * (m + 1) + 1 :=
    fun m hm => blocks p q hp hq hqd hpo (m + 1) (by omega)
  choose! js hjs hje using hS
  refine MO487119N.ap_fail (p * q) r (3 * (p - 1) + 6 * p) (3 * (p - 1) + 6 * p) js
    (Nat.mul_pos hp.pos (by omega)) hr (by omega) hw hfin ?_ ?_
  · intro m hm
    have h1 := hje m hm
    have h2 : 2 * js m + 1 ≤ 12 * r * p + 2 * r + 1 := by nlinarith
    have h3 : 12 * r * p + 4 * r + 3 ≤ 2 * (p * q) := by rw [hqd]; nlinarith
    omega
  · intro m hm i hi
    obtain ⟨w, -⟩ := walk (p * q) (js m) _ _ (hjs m hm) (hje m hm) i (fun l hl => cop _ p q hp hq
      (12 * (m + 1)) (2 * (m + 1)) (2 * (m + 1) + 1 + 2 * l) (2 * l + 1) (by ring) (by omega) (by omega)
      (by rw [hqd]; ring) (by omega) (by omega))
    rw [w]
    congr 1
    have := hje m hm
    linarith

end MO487119S

namespace OMA.R_mo_487119_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mo_487119

def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q → p % 3 = 1 → q % 3 = 1 →
  (¬ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ p - 1 ∧ 2 * r < p ∧ 2 * r * p < q) →
  (¬ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ 2 * r < p ∧ 2 * p < q ∧ r ∣ q - 1 ∧ ¬ r ∣ p - 1 ∧
      ∀ i, 1 ≤ i → i + 2 ≤ r → ¬ p ∣ q + 2 * i) →
  ¬ (13 ≤ p ∧ q % p = p - 1) →
  (¬ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ p - 1 ∧ 2 * r < p ∧
      ∀ d, 2 * p + 1 ≤ d → d ≤ 2 * p + 1 + 2 * r * p → (d - (2 * p + 1)) % (2 * p) < p →
        Nat.gcd d (p * q) ∣ p) →
  ¬ (q = 6 * p + 1 ∧ ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ ¬ r ∣ 3 * p - 1 ∧ 4 * r + 3 ≤ p) →
  finalB (p * q) ≠ p * q

def H2 : Prop := ∀ n : ℕ, n % 2 = 1 → 1 < n → ¬ n.Prime → ¬ IsPrimePow n →
  (∀ q : ℕ, q.Prime → q ∣ n → q % 3 = 1) →
  (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) →
  (¬ ∃ p r : ℕ, p.Prime ∧ p ∣ n ∧ r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ p - 1 ∧ 2 * r < p ∧ p ^ 2 ≤ n ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → 2 * r * p < q) →
  (¬ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ n.minFac - 1 ∧ 2 * r < n.minFac ∧
      ∀ d, 2 * n.minFac + 1 ≤ d → d ≤ 2 * n.minFac + 1 + 2 * r * n.minFac → (d - (2 * n.minFac + 1)) % (2 * n.minFac) < n.minFac →
        Nat.gcd d n ∣ n.minFac) →
  finalB n ≠ n

theorem semi_case (h1 : H1) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hp3 : p % 3 = 1) (hq3 : q % 3 = 1) : finalB (p * q) ≠ p * q := by
  by_cases hA : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ p - 1 ∧ 2 * r < p ∧ 2 * r * p < q
  · obtain ⟨r, hr, hr2, hrp, h2r, hrq⟩ := hA
    refine MO487119P.pure_fails (p * q) p r hp (dvd_mul_right p q) hr hr2 hrp h2r ?_ ?_
    · rw [sq]; exact Nat.mul_le_mul_left p hlt.le
    · intro s hs hsd hsp
      rcases (Nat.Prime.dvd_mul hs).mp hsd with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hs hp).mp h) hsp
      · rw [(Nat.prime_dvd_prime_iff_eq hs hq).mp h]; exact hrq
  by_cases hB : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ 2 * r < p ∧ 2 * p < q ∧ r ∣ q - 1 ∧ ¬ r ∣ p - 1 ∧
      ∀ i, 1 ≤ i → i + 2 ≤ r → ¬ p ∣ q + 2 * i
  · obtain ⟨r, hr, hr2, h2r, hpq, hrq, hrp, hres⟩ := hB
    exact MO487119Q.qfix p q r hp hq hr hr2 h2r hpq hrq hrp hres
  by_cases hC : 13 ≤ p ∧ q % p = p - 1
  · exact MO487119N.q_neg_one p q hp hq hC.1 hlt hC.2
  by_cases hD : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ p - 1 ∧ 2 * r < p ∧
      ∀ d, 2 * p + 1 ≤ d → d ≤ 2 * p + 1 + 2 * r * p → (d - (2 * p + 1)) % (2 * p) < p →
        Nat.gcd d (p * q) ∣ p
  · obtain ⟨r, hr, hr2, hrp, h2r, hg⟩ := hD
    refine MO487119D.vis_start (p * q) p r hp (dvd_mul_right p q) ?_ ?_ hr hr2 hrp h2r hg
    · intro s hs hsd
      rcases (Nat.Prime.dvd_mul hs).mp hsd with h | h
      · exact ((Nat.prime_dvd_prime_iff_eq hs hp).mp h).ge
      · rw [(Nat.prime_dvd_prime_iff_eq hs hq).mp h]; exact hlt.le
    · rw [sq]; exact Nat.mul_le_mul_left p hlt.le
  by_cases hE : q = 6 * p + 1 ∧ ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ ¬ r ∣ 3 * p - 1 ∧ 4 * r + 3 ≤ p
  · obtain ⟨rfl, r, hr, hr5, hrw, hpr⟩ := hE
    exact MO487119S.six_fails p r hp hq hr hr5 hrw hpr
  exact h1 p q hp hq hlt hp3 hq3 hA hB hC hD hE

theorem main : H1 → H2 → OMA.R_mo_487119_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hodd hn1 hnp hpp hall
  by_cases hs : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q
  · obtain ⟨p, q, hp, hq, hne, rfl⟩ := hs
    have hp3 := hall p hp (dvd_mul_right p q)
    have hq3 := hall q hq (dvd_mul_left q p)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact semi_case h1 p q hp hq hlt hp3 hq3
    · rw [mul_comm]; exact semi_case h1 q p hq hp hlt hq3 hp3
  by_cases hpf : ∃ p r : ℕ, p.Prime ∧ p ∣ n ∧ r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ p - 1 ∧ 2 * r < p ∧
      p ^ 2 ≤ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → 2 * r * p < q
  · obtain ⟨p, r, hp, hpn, hr, hr2, hrp, hlt, hpn2, hqq⟩ := hpf
    exact MO487119P.pure_fails n p r hp hpn hr hr2 hrp hlt hpn2 hqq
  by_cases hD : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ n.minFac - 1 ∧ 2 * r < n.minFac ∧
      ∀ d, 2 * n.minFac + 1 ≤ d → d ≤ 2 * n.minFac + 1 + 2 * r * n.minFac →
        (d - (2 * n.minFac + 1)) % (2 * n.minFac) < n.minFac → Nat.gcd d n ∣ n.minFac
  · obtain ⟨r, hr, hr2, hrp, h2r, hg⟩ := hD
    exact MO487119D.vis_start n n.minFac r (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
      (fun q hq hd => Nat.minFac_le_of_dvd hq.two_le hd) (Nat.minFac_sq_le_self (by omega) hnp)
      hr hr2 hrp h2r hg
  exact h2 n hodd hn1 hnp hpp hall hs hpf hD

end OMA.R_mo_487119_R1_H2_R1_H2_R1_H2_R1
