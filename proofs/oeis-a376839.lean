import OMAStatements.S_oeis_a376839
import Mathlib

/-!
# OEIS A376839 is a permutation of the positive integers, with the primes in order

`a(1) = 1`. If the prime factors of `a(n-1)` form an initial segment of the primes
(`KernelPrimorial`), then `a(n)` is the least prime not yet used; otherwise `a(n)` is the least
unused positive multiple of the least prime not dividing `a(n-1)`.

**Primes in order.** Call a term *bad* if it is divisible by every prime up to some prime `r`
that has not been used yet. Let `x` be the first bad term. It is not produced by the prime rule
(it would equal `r`), so it is the least unused multiple of some prime `p`, and `p ≠ r` (else
`x = r`). Then `u = x / r` is a smaller multiple of `p`, hence an earlier term. It is not
divisible by `r` (it would be bad), so every prime below `r` divides it and `r` does not. If `u`
is not kernel-primorial, its least non-dividing prime is `r` and the next term is `r`. If it is,
the next term is the least unused prime `r₀ ≤ r`; `r₀ = r` is impossible and `r₀ < r` makes `u`
bad. So there are no bad terms: the least prime not dividing a term is at most every unused
prime, and a prime produced by the multiple rule is the least unused prime.

**Every even number occurs.** Let `e` be the least missing positive even number. Once the smaller
ones are used, an odd term would be followed by `e`, so all later terms are even; a later
kernel-primorial term would be followed by an odd prime, so there is none. Odd numbers beyond the
early terms are then never used, so the least non-dividing prime `p` of a late term is below the
early bound `E` (else the next term is `p`, odd), and the next term is at most `p (2 E + 1)`.
Infinitely many distinct terms would be bounded.

**Every odd number occurs.** Let `m > 1` be odd and the least missing number, `r` its least prime
factor and `Q` the product of the primes below `r`. For a large prime `q` the even number `Q q`
occurs late; it is not kernel-primorial and its least non-dividing prime is `r`, so the next term
is the least unused multiple of `r`, which is `m`.
-/

open OMA.S_oeis_a376839

namespace A376839Aux

/-- The primes not dividing `x`. -/
def LndSet (x : ℕ) : Set ℕ := {p | p.Prime ∧ ¬ p ∣ x}

/-- Unused primes after `t 0, ..., t n`. -/
def PrimeCand (t : ℕ → ℕ) (n : ℕ) : Set ℕ := {q | q.Prime ∧ ∀ i, i ≤ n → t i ≠ q}

/-- Unused positive multiples of the least prime not dividing `t n`. -/
def MultCand (t : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ sInf (LndSet (t n)) ∣ m ∧ ∀ i, i ≤ n → t i ≠ m}

/-- The defining recurrence. -/
structure Seq (t : ℕ → ℕ) : Prop where
  zero : t 0 = 1
  stepK : ∀ n, KernelPrimorial (t n) → t (n + 1) = sInf (PrimeCand t n)
  stepM : ∀ n, ¬ KernelPrimorial (t n) → t (n + 1) = sInf (MultCand t n)

lemma lndSet_nonempty {x : ℕ} (hx : 1 ≤ x) : (LndSet x).Nonempty := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (x + 1)
  refine ⟨p, hpp, fun h => ?_⟩
  have := Nat.le_of_dvd hx h
  omega

lemma lnd_prime {x : ℕ} (hx : 1 ≤ x) : (sInf (LndSet x)).Prime :=
  (Nat.sInf_mem (lndSet_nonempty hx)).1

lemma lnd_not_dvd {x : ℕ} (hx : 1 ≤ x) : ¬ sInf (LndSet x) ∣ x :=
  (Nat.sInf_mem (lndSet_nonempty hx)).2

lemma lnd_le_of_not_dvd {x s : ℕ} (hs : s.Prime) (h : ¬ s ∣ x) : sInf (LndSet x) ≤ s :=
  Nat.sInf_le (show s ∈ LndSet x from ⟨hs, h⟩)

lemma lnd_eq {x r : ℕ} (hr : r.Prime) (hnd : ¬ r ∣ x) (hall : ∀ q, q.Prime → q < r → q ∣ x) :
    sInf (LndSet x) = r := by
  have hmem : r ∈ LndSet x := ⟨hr, hnd⟩
  have hle : sInf (LndSet x) ≤ r := Nat.sInf_le hmem
  have hin := Nat.sInf_mem (⟨r, hmem⟩ : (LndSet x).Nonempty)
  rcases Nat.lt_or_ge (sInf (LndSet x)) r with hlt | hge
  · exact absurd (hall _ hin.1 hlt) hin.2
  · omega

lemma primeCand_nonempty (t : ℕ → ℕ) (n : ℕ) : (PrimeCand t n).Nonempty := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes ((Finset.range (n + 1)).sup t + 1)
  refine ⟨p, hpp, fun i hi heq => ?_⟩
  have := Finset.le_sup (f := t) (Finset.mem_range.2 (show i < n + 1 by omega))
  omega

lemma multCand_nonempty (t : ℕ → ℕ) (n : ℕ) (hx : 1 ≤ t n) : (MultCand t n).Nonempty := by
  have hp := lnd_prime hx
  have h2 : (Finset.range (n + 1)).sup t + 1 ≤
      sInf (LndSet (t n)) * ((Finset.range (n + 1)).sup t + 1) :=
    Nat.le_mul_of_pos_left _ hp.pos
  refine ⟨sInf (LndSet (t n)) * ((Finset.range (n + 1)).sup t + 1), ?_, dvd_mul_right _ _,
    fun i hi heq => ?_⟩
  · omega
  · have h1 := Finset.le_sup (f := t) (Finset.mem_range.2 (show i < n + 1 by omega))
    omega

lemma pos {t : ℕ → ℕ} (h : Seq t) : ∀ n, 1 ≤ t n := by
  intro n
  induction n with
  | zero => rw [h.zero]
  | succ n ih =>
    by_cases hk : KernelPrimorial (t n)
    · rw [h.stepK n hk]
      exact (Nat.sInf_mem (primeCand_nonempty t n)).1.one_lt.le
    · rw [h.stepM n hk]
      exact (Nat.sInf_mem (multCand_nonempty t n ih)).1

lemma specK {t : ℕ → ℕ} (h : Seq t) {n : ℕ} (hk : KernelPrimorial (t n)) :
    (t (n + 1)).Prime ∧ (∀ i, i ≤ n → t i ≠ t (n + 1)) ∧
      ∀ q, q.Prime → (∀ i, i ≤ n → t i ≠ q) → t (n + 1) ≤ q := by
  have hmem := Nat.sInf_mem (primeCand_nonempty t n)
  rw [← h.stepK n hk] at hmem
  refine ⟨hmem.1, hmem.2, fun q hq hfresh => ?_⟩
  rw [h.stepK n hk]
  exact Nat.sInf_le ⟨hq, hfresh⟩

lemma specM {t : ℕ → ℕ} (h : Seq t) {n : ℕ} (hk : ¬ KernelPrimorial (t n)) :
    1 ≤ t (n + 1) ∧ sInf (LndSet (t n)) ∣ t (n + 1) ∧ (∀ i, i ≤ n → t i ≠ t (n + 1)) ∧
      ∀ m, 1 ≤ m → sInf (LndSet (t n)) ∣ m → (∀ i, i ≤ n → t i ≠ m) → t (n + 1) ≤ m := by
  have hmem := Nat.sInf_mem (multCand_nonempty t n (pos h n))
  rw [← h.stepM n hk] at hmem
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, fun m h1 h2 h3 => ?_⟩
  rw [h.stepM n hk]
  exact Nat.sInf_le ⟨h1, h2, h3⟩

lemma fresh {t : ℕ → ℕ} (h : Seq t) (n : ℕ) : ∀ i, i ≤ n → t i ≠ t (n + 1) := by
  by_cases hk : KernelPrimorial (t n)
  · exact (specK h hk).2.1
  · exact (specM h hk).2.2.1

lemma injective {t : ℕ → ℕ} (h : Seq t) : Function.Injective t := by
  have key : ∀ i j, i < j → t i ≠ t j := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact fresh h k i (by omega)
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (key i j hlt)
  · exact heq
  · exact absurd hij.symm (key j i hgt)

lemma kp_one : KernelPrimorial 1 := fun _ hp hd => absurd hd hp.not_dvd_one

lemma one_eq_two {t : ℕ → ℕ} (h : Seq t) : t 1 = 2 := by
  have hk : KernelPrimorial (t 0) := by rw [h.zero]; exact kp_one
  obtain ⟨hp, _, hmin⟩ := specK h hk
  have hle : t (0 + 1) ≤ 2 := hmin 2 Nat.prime_two (fun i hi heq => by
    have hi0 : i = 0 := by omega
    rw [hi0, h.zero] at heq
    omega)
  have h2 := hp.two_le
  have e : t 1 = t (0 + 1) := rfl
  omega

/-- No term is divisible by every prime up to an unused prime. -/
lemma noBad {t : ℕ → ℕ} (h : Seq t) :
    ∀ n r, r.Prime → (∀ i, i ≤ n → t i ≠ r) → ∃ s, s.Prime ∧ s ≤ r ∧ ¬ s ∣ t n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r hr hun
  by_contra hcon
  have hall : ∀ s, s.Prime → s ≤ r → s ∣ t n := by
    intro s hs hsr
    by_contra hnd
    exact hcon ⟨s, hs, hsr, hnd⟩
  cases n with
  | zero =>
    have h1 := hall r hr le_rfl
    rw [h.zero] at h1
    exact hr.not_dvd_one h1
  | succ m =>
    have hrx : r ∣ t (m + 1) := hall r hr le_rfl
    by_cases hk : KernelPrimorial (t m)
    · obtain ⟨hp, _, _⟩ := specK h hk
      have e : r = t (m + 1) := (Nat.prime_dvd_prime_iff_eq hr hp).1 hrx
      exact hun (m + 1) le_rfl e.symm
    · obtain ⟨hx1, hpx, hfresh, hmin⟩ := specM h hk
      have hp' := lnd_prime (pos h m)
      by_cases hpr : sInf (LndSet (t m)) = r
      · rw [hpr] at hmin
        have hle : t (m + 1) ≤ r := hmin r hr.one_lt.le dvd_rfl (fun i hi => hun i (by omega))
        have hge : r ≤ t (m + 1) := Nat.le_of_dvd (by omega) hrx
        exact hun (m + 1) le_rfl (by omega)
      · obtain ⟨u, hu⟩ := hrx
        have hu1 : 1 ≤ u := by
          rcases Nat.eq_zero_or_pos u with h0 | h0
          · rw [h0, Nat.mul_zero] at hu
            omega
          · exact h0
        have hpu : sInf (LndSet (t m)) ∣ u := by
          have h1 : sInf (LndSet (t m)) ∣ r * u := by rw [← hu]; exact hpx
          rcases (Nat.Prime.dvd_mul hp').1 h1 with h2 | h2
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hp' hr).1 h2) hpr
          · exact h2
        have hult : u < t (m + 1) := by
          have h2 := Nat.mul_le_mul_right u hr.two_le
          rw [hu]
          linarith
        have hused : ∃ n₀, n₀ ≤ m ∧ t n₀ = u := by
          by_contra hno
          have hfr : ∀ i, i ≤ m → t i ≠ u := fun i hi heq => hno ⟨i, hi, heq⟩
          have := hmin u hu1 hpu hfr
          omega
        obtain ⟨n₀, hn₀, htn₀⟩ := hused
        have hun₀ : ∀ i, i ≤ n₀ → t i ≠ r := fun i hi => hun i (by omega)
        have hbelow : ∀ s, s.Prime → s < r → s ∣ u := by
          intro s hs hsr
          have h1 : s ∣ r * u := by rw [← hu]; exact hall s hs hsr.le
          rcases (Nat.Prime.dvd_mul hs).1 h1 with h2 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hs hr).1 h2
            omega
          · exact h2
        have hru : ¬ r ∣ u := by
          obtain ⟨s, hs, hsr, hsu⟩ := ih n₀ (by omega) r hr hun₀
          rw [htn₀] at hsu
          rcases Nat.lt_or_ge s r with hlt | hge
          · exact absurd (hbelow s hs hlt) hsu
          · have e : s = r := by omega
            rw [e] at hsu
            exact hsu
        by_cases hku : KernelPrimorial (t n₀)
        · obtain ⟨hq, hqfresh, hqmin⟩ := specK h hku
          have hle : t (n₀ + 1) ≤ r := hqmin r hr hun₀
          rcases Nat.lt_or_ge (t (n₀ + 1)) r with hlt | hge
          · obtain ⟨s, hs, hsr, hsu⟩ := ih n₀ (by omega) (t (n₀ + 1)) hq hqfresh
            rw [htn₀] at hsu
            exact hsu (hbelow s hs (by omega))
          · exact hun (n₀ + 1) (by omega) (by omega)
        · obtain ⟨hy1, hpy, hyfresh, hymin⟩ := specM h hku
          have hlnd : sInf (LndSet (t n₀)) = r := by
            rw [htn₀]
            exact lnd_eq hr hru hbelow
          rw [hlnd] at hpy hymin
          have hle : t (n₀ + 1) ≤ r := hymin r hr.one_lt.le dvd_rfl hun₀
          have hge : r ≤ t (n₀ + 1) := Nat.le_of_dvd (by omega) hpy
          exact hun (n₀ + 1) (by omega) (by omega)

lemma lnd_le_unused {t : ℕ → ℕ} (h : Seq t) {n r : ℕ} (hr : r.Prime)
    (hun : ∀ i, i ≤ n → t i ≠ r) : sInf (LndSet (t n)) ≤ r := by
  obtain ⟨s, hs, hsr, hsd⟩ := noBad h n r hr hun
  exact le_trans (lnd_le_of_not_dvd hs hsd) hsr

/-- A prime term is preceded by all smaller primes. -/
lemma prime_term {t : ℕ → ℕ} (h : Seq t) {n : ℕ} (hp : (t (n + 1)).Prime) :
    ∀ q, q.Prime → q < t (n + 1) → ∃ i, i ≤ n ∧ t i = q := by
  intro q hq hlt
  by_contra hno
  have hfr : ∀ i, i ≤ n → t i ≠ q := fun i hi heq => hno ⟨i, hi, heq⟩
  by_cases hk : KernelPrimorial (t n)
  · have := (specK h hk).2.2 q hq hfr
    omega
  · obtain ⟨hx1, hpx, hfresh, hmin⟩ := specM h hk
    have hpl := lnd_prime (pos h n)
    have heq : sInf (LndSet (t n)) = t (n + 1) := (Nat.prime_dvd_prime_iff_eq hpl hp).1 hpx
    have := lnd_le_unused h hq hfr
    omega

lemma primes_in_order {t : ℕ → ℕ} (h : Seq t) {i j : ℕ} (hi : (t i).Prime) (hj : (t j).Prime)
    (hlt : t i < t j) : i < j := by
  by_contra hnot
  have hne : i ≠ j := fun e => by
    rw [e] at hlt
    omega
  have hj0 : j ≠ 0 := fun e => by
    rw [e, h.zero] at hj
    exact Nat.not_prime_one hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨l, hl, hle⟩ := prime_term h hj (t i) hi hlt
  have := injective h hle
  omega

/-- Every positive even number occurs. -/
lemma even_appears {t : ℕ → ℕ} (h : Seq t) : ∀ e, 0 < e → Even e → ∃ n, t n = e := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro he hev
  by_contra hcon
  have hnot : ∀ n, t n ≠ e := fun n hn => hcon ⟨n, hn⟩
  have hbound : ∀ b, b ≤ e →
      ∃ N, ∀ e', e' < b → 0 < e' → Even e' → ∃ i, i < N ∧ t i = e' := by
    intro b
    induction b with
    | zero => intro _; exact ⟨0, fun e' h' => absurd h' (Nat.not_lt_zero _)⟩
    | succ b ihb =>
      intro hb
      obtain ⟨N, hN⟩ := ihb (by omega)
      by_cases hbe : 0 < b ∧ Even b
      · obtain ⟨i, hi⟩ := ih b (by omega) hbe.1 hbe.2
        refine ⟨max N (i + 1), fun e' he' h0 hev' => ?_⟩
        by_cases heb : e' = b
        · exact ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right N (i + 1)), by rw [hi, heb]⟩
        · obtain ⟨i', hi', hti'⟩ := hN e' (by omega) h0 hev'
          exact ⟨i', lt_of_lt_of_le hi' (le_max_left N (i + 1)), hti'⟩
      · refine ⟨N, fun e' he' h0 hev' => ?_⟩
        by_cases heb : e' = b
        · subst heb
          exact absurd ⟨h0, hev'⟩ hbe
        · exact hN e' (by omega) h0 hev'
  obtain ⟨N, hN⟩ := hbound e le_rfl
  -- from stage `max N 1` on, every term is even
  have heven : ∀ n, N ≤ n → 1 ≤ n → Even (t n) := by
    intro n hn hn1
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h2nd : ¬ 2 ∣ t n := fun h2 => (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2)
    have hne1 : t n ≠ 1 := fun e1 => by
      have := injective h (e1.trans h.zero.symm)
      omega
    have hk : ¬ KernelPrimorial (t n) := by
      intro hk
      have hmf := Nat.minFac_prime hne1
      have hmd := Nat.minFac_dvd (t n)
      have h2lt : 2 < (t n).minFac := by
        have h2le := hmf.two_le
        rcases Nat.lt_or_ge 2 (t n).minFac with hgt | hle
        · exact hgt
        · have e2 : (t n).minFac = 2 := by omega
          rw [e2] at hmd
          exact absurd hmd h2nd
      exact h2nd (hk _ hmf hmd 2 Nat.prime_two h2lt)
    have hl2 : sInf (LndSet (t n)) = 2 :=
      lnd_eq Nat.prime_two h2nd (fun q hq hlt => by
        have := hq.two_le
        omega)
    obtain ⟨hx1, hpx, hfresh, hmin⟩ := specM h hk
    rw [hl2] at hpx hmin
    have hle : t (n + 1) ≤ e := hmin e he (even_iff_two_dvd.1 hev) (fun i _ => hnot i)
    have hge : ¬ t (n + 1) < e := by
      intro hlt
      obtain ⟨i, hi, hti⟩ := hN (t (n + 1)) hlt hx1 (even_iff_two_dvd.2 hpx)
      exact hfresh i (by omega) hti
    exact hnot (n + 1) (by omega)
  obtain ⟨N₁, hN₁, hN₁1⟩ : ∃ N₁, N ≤ N₁ ∧ 1 ≤ N₁ := ⟨max N 1, le_max_left _ _, le_max_right _ _⟩
  have heven' : ∀ n, N₁ ≤ n → Even (t n) := fun n hn => heven n (by omega) (by omega)
  -- no late kernel-primorial term
  have hnk : ∀ n, N₁ ≤ n → ¬ KernelPrimorial (t n) := by
    intro n hn hk
    obtain ⟨hp, hfresh, _⟩ := specK h hk
    have hev1 := heven' (n + 1) (by omega)
    have h2 : t (n + 1) = 2 := (Nat.Prime.even_iff hp).1 hev1
    exact hfresh 1 (by omega) ((one_eq_two h).trans h2.symm)
  -- a bound for the early terms
  obtain ⟨E, hE⟩ : ∃ E, ∀ i, i ≤ N₁ → t i < E :=
    ⟨(Finset.range (N₁ + 1)).sup t + 1, fun i hi => by
      have := Finset.le_sup (f := t) (Finset.mem_range.2 (show i < N₁ + 1 by omega))
      omega⟩
  have hoddfree : ∀ c, E ≤ c → Odd c → ∀ i, t i ≠ c := by
    intro c hc hodd i heq
    rcases Nat.lt_or_ge N₁ i with hlt | hle
    · have hev2 := heven' i (by omega)
      rw [heq] at hev2
      exact (Nat.not_even_iff_odd.2 hodd) hev2
    · have := hE i hle
      omega
  have hstep : ∀ n, N₁ ≤ n → t (n + 1) ≤ E * (2 * E + 1) := by
    intro n hn
    have hk := hnk n hn
    obtain ⟨hx1, hpx, hfresh, hmin⟩ := specM h hk
    have hpl := lnd_prime (pos h n)
    have hpnd := lnd_not_dvd (pos h n)
    have hp2 : sInf (LndSet (t n)) ≠ 2 := fun e2 => by
      rw [e2] at hpnd
      exact hpnd (even_iff_two_dvd.1 (heven' n hn))
    have hpodd : Odd (sInf (LndSet (t n))) := hpl.odd_of_ne_two hp2
    have hpE : sInf (LndSet (t n)) < E := by
      by_contra hge
      have hle : t (n + 1) ≤ sInf (LndSet (t n)) :=
        hmin _ hpl.one_lt.le dvd_rfl (fun i _ => hoddfree _ (by omega) hpodd i)
      have hge' : sInf (LndSet (t n)) ≤ t (n + 1) := Nat.le_of_dvd (by omega) hpx
      have heq : t (n + 1) = sInf (LndSet (t n)) := by omega
      have hev2 := heven' (n + 1) (by omega)
      rw [heq] at hev2
      exact (Nat.not_even_iff_odd.2 hpodd) hev2
    have hc : Odd (sInf (LndSet (t n)) * (2 * E + 1)) := hpodd.mul ⟨E, by ring⟩
    have hcE : E ≤ sInf (LndSet (t n)) * (2 * E + 1) :=
      le_trans (by omega : E ≤ 2 * E + 1) (Nat.le_mul_of_pos_left _ hpl.pos)
    have hle : t (n + 1) ≤ sInf (LndSet (t n)) * (2 * E + 1) :=
      hmin _ (Nat.mul_pos hpl.pos (by omega)) (dvd_mul_right _ _)
        (fun i _ => hoddfree _ hcE hc i)
    exact le_trans hle (Nat.mul_le_mul_right _ hpE.le)
  -- infinitely many distinct terms below a bound
  have hinj : Function.Injective (fun j => t (N₁ + j + 1)) := fun j j' hjj => by
    have := injective h hjj
    omega
  have hfin : (Set.range (fun j => t (N₁ + j + 1))).Finite :=
    (Set.finite_Iic (E * (2 * E + 1))).subset (by
      rintro _ ⟨j, rfl⟩
      exact hstep (N₁ + j) (by omega))
  exact (Set.infinite_range_of_injective hinj) hfin

/-- Every positive integer occurs. -/
lemma surjective {t : ℕ → ℕ} (h : Seq t) : ∀ m, 1 ≤ m → ∃ n, t n = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  rcases Nat.even_or_odd m with hev | hodd
  · exact even_appears h m hm hev
  by_cases hm1 : m = 1
  · exact ⟨0, by rw [h.zero, hm1]⟩
  by_contra hcon
  have hnot : ∀ n, t n ≠ m := fun n hn => hcon ⟨n, hn⟩
  have hbound : ∀ b, b ≤ m → ∃ N, ∀ m', m' < b → 1 ≤ m' → ∃ i, i < N ∧ t i = m' := by
    intro b
    induction b with
    | zero => intro _; exact ⟨0, fun m' h' => absurd h' (Nat.not_lt_zero _)⟩
    | succ b ihb =>
      intro hb
      obtain ⟨N, hN⟩ := ihb (by omega)
      by_cases hb1 : 1 ≤ b
      · obtain ⟨i, hi⟩ := ih b (by omega) hb1
        refine ⟨max N (i + 1), fun m' hm' h1' => ?_⟩
        by_cases hmb : m' = b
        · exact ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right N (i + 1)), by rw [hi, hmb]⟩
        · obtain ⟨i', hi', hti'⟩ := hN m' (by omega) h1'
          exact ⟨i', lt_of_lt_of_le hi' (le_max_left N (i + 1)), hti'⟩
      · exact ⟨N, fun m' hm' h1' => by omega⟩
  obtain ⟨N, hN⟩ := hbound m le_rfl
  -- the least prime factor of `m` is an odd prime
  have hr := Nat.minFac_prime hm1
  have hrm := Nat.minFac_dvd m
  have h2m : ¬ 2 ∣ m := fun h2 => (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2)
  have hr3 : 3 ≤ m.minFac := by
    have h2le := hr.two_le
    rcases Nat.lt_or_ge 2 m.minFac with hgt | hle
    · exact hgt
    · have e2 : m.minFac = 2 := by omega
      rw [e2] at hrm
      exact absurd hrm h2m
  -- the product of the primes below it
  have hQdvd : ∀ s, s.Prime → s < m.minFac →
      s ∣ ∏ s' ∈ (Finset.range m.minFac).filter Nat.Prime, s' := fun s hs hsr =>
    Finset.dvd_prod_of_mem (fun s' => s') (Finset.mem_filter.2 ⟨Finset.mem_range.2 hsr, hs⟩)
  have hQpos : 0 < ∏ s' ∈ (Finset.range m.minFac).filter Nat.Prime, s' :=
    Finset.prod_pos (fun s hs => (Finset.mem_filter.1 hs).2.pos)
  have hrQ : ¬ m.minFac ∣ ∏ s' ∈ (Finset.range m.minFac).filter Nat.Prime, s' := by
    intro hd
    obtain ⟨s, hs, hrs⟩ := (Prime.dvd_finset_prod_iff (Nat.Prime.prime hr) _).1 hd
    rw [Finset.mem_filter, Finset.mem_range] at hs
    have := (Nat.prime_dvd_prime_iff_eq hr hs.2).1 hrs
    omega
  -- a bound for the early terms and a large prime
  obtain ⟨Bd, hBd⟩ : ∃ Bd, ∀ i, i < N → t i ≤ Bd :=
    ⟨(Finset.range N).sup t, fun i hi => Finset.le_sup (f := t) (Finset.mem_range.2 hi)⟩
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (max m.minFac Bd + 1)
  have hqr : m.minFac < q := by
    have := le_max_left m.minFac Bd
    omega
  have hqB : Bd < q := by
    have := le_max_right m.minFac Bd
    omega
  -- the even number `Q * q` occurs, and late
  have hxev : Even ((∏ s' ∈ (Finset.range m.minFac).filter Nat.Prime, s') * q) :=
    (even_iff_two_dvd.2 (hQdvd 2 Nat.prime_two (by omega))).mul_right q
  obtain ⟨n, hn⟩ := even_appears h _ (Nat.mul_pos hQpos hq.pos) hxev
  have hnN : N ≤ n := by
    by_contra hlt
    have h1 := hBd n (by omega)
    have h2 : q ≤ (∏ s' ∈ (Finset.range m.minFac).filter Nat.Prime, s') * q :=
      Nat.le_mul_of_pos_left q hQpos
    rw [hn] at h1
    omega
  have hrx : ¬ m.minFac ∣ t n := by
    rw [hn]
    intro hd
    rcases (Nat.Prime.dvd_mul hr).1 hd with h1 | h1
    · exact hrQ h1
    · have := (Nat.prime_dvd_prime_iff_eq hr hq).1 h1
      omega
  have hk : ¬ KernelPrimorial (t n) := fun hk =>
    hrx (hk q hq (by rw [hn]; exact dvd_mul_left q _) m.minFac hr hqr)
  have hlnd : sInf (LndSet (t n)) = m.minFac :=
    lnd_eq hr hrx (fun s hs hsr => by
      rw [hn]
      exact Dvd.dvd.mul_right (hQdvd s hs hsr) q)
  obtain ⟨hx1, hpx, hfresh, hmin⟩ := specM h hk
  rw [hlnd] at hmin
  have hle : t (n + 1) ≤ m := hmin m hm hrm (fun i _ => hnot i)
  have hge : ¬ t (n + 1) < m := by
    intro hlt
    obtain ⟨i, hi, hti⟩ := hN (t (n + 1)) hlt hx1
    exact hfresh i (by omega) hti
  exact hnot (n + 1) (by omega)

/-! ### The statement's list-based definition satisfies the recurrence -/

lemma tab_succ (n : ℕ) : tab (n + 1) = tab n ++ [next (tab n)] := rfl

lemma tab_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tab_succ, List.length_append, ih]; rfl

lemma getD_tab : ∀ n i, i < n → (tab n).getD i 0 = (tab (i + 1)).getD i 0
  | 0, i, h => by omega
  | n + 1, i, h => by
    by_cases hi : i < n
    · rw [tab_succ n, List.getD_append _ _ _ _ (by rw [tab_length]; exact hi)]
      exact getD_tab n i hi
    · have hi' : i = n := by omega
      subst hi'
      rfl

lemma term_eq_next (n : ℕ) : (tab (n + 1)).getD n 0 = next (tab n) := by
  rw [tab_succ n, List.getD_append_right _ _ _ _ (by rw [tab_length])]
  simp [tab_length]

lemma mem_tab (n c : ℕ) : c ∈ tab n ↔ ∃ i, i < n ∧ (tab (i + 1)).getD i 0 = c := by
  constructor
  · intro hc
    obtain ⟨i, hi, hic⟩ := List.mem_iff_getElem.1 hc
    have hi' : i < n := by rw [tab_length] at hi; exact hi
    refine ⟨i, hi', ?_⟩
    rw [← getD_tab n i hi', List.getD_eq_getElem _ _ hi]
    exact hic
  · rintro ⟨i, hi, hic⟩
    have hi' : i < (tab n).length := by rw [tab_length]; exact hi
    rw [← getD_tab n i hi, List.getD_eq_getElem _ _ hi'] at hic
    rw [← hic]
    exact List.getElem_mem hi'

lemma next_of_kp (l : List ℕ) (hl : l.length ≠ 0)
    (hk : KernelPrimorial (l.getD (l.length - 1) 0)) :
    next l = sInf {q : ℕ | q.Prime ∧ q ∉ l} := by
  unfold next
  rw [if_neg hl]
  exact if_pos hk

lemma next_of_not_kp (l : List ℕ) (hl : l.length ≠ 0)
    (hk : ¬ KernelPrimorial (l.getD (l.length - 1) 0)) :
    next l = sInf {m : ℕ | 1 ≤ m ∧
      sInf {p : ℕ | p.Prime ∧ ¬ p ∣ l.getD (l.length - 1) 0} ∣ m ∧ m ∉ l} := by
  unfold next
  rw [if_neg hl]
  exact if_neg hk

lemma last_tab (n : ℕ) :
    (tab (n + 1)).getD ((tab (n + 1)).length - 1) 0 = (tab (n + 1)).getD n 0 := by
  rw [tab_length, Nat.add_sub_cancel]

lemma seq_tab : Seq (fun i => (tab (i + 1)).getD i 0) where
  zero := by
    show (tab (0 + 1)).getD 0 0 = 1
    rw [term_eq_next 0]
    have h0 : (tab 0).length = 0 := rfl
    unfold next
    rw [if_pos h0]
  stepK := by
    intro n hk
    have hk' : KernelPrimorial ((tab (n + 1)).getD ((tab (n + 1)).length - 1) 0) := by
      rw [last_tab]
      exact hk
    have hlen : (tab (n + 1)).length ≠ 0 := by rw [tab_length]; omega
    show (tab (n + 1 + 1)).getD (n + 1) 0 = _
    rw [term_eq_next (n + 1), next_of_kp _ hlen hk']
    congr 1
    ext q
    simp only [PrimeCand, Set.mem_ofPred_eq, mem_tab]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i hi heq => h2 ⟨i, by omega, heq⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun ⟨i, hi, heq⟩ => h2 i (by omega) heq⟩
  stepM := by
    intro n hk
    have hk' : ¬ KernelPrimorial ((tab (n + 1)).getD ((tab (n + 1)).length - 1) 0) := by
      rw [last_tab]
      exact hk
    have hlen : (tab (n + 1)).length ≠ 0 := by rw [tab_length]; omega
    show (tab (n + 1 + 1)).getD (n + 1) 0 = _
    rw [term_eq_next (n + 1), next_of_not_kp _ hlen hk', last_tab]
    congr 1
    ext m
    simp only [MultCand, LndSet, Set.mem_ofPred_eq, mem_tab]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun i hi heq => h3 ⟨i, by omega, heq⟩⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun ⟨i, hi, heq⟩ => h3 i (by omega) heq⟩

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = (tab (n - 1 + 1)).getD (n - 1) 0 :=
  getD_tab n (n - 1) (by omega)

end A376839Aux

open A376839Aux OMA.S_oeis_a376839 in
theorem OMA.solution : type_of% @OMA.S_oeis_a376839.main := by
  have hseq : Seq (fun i => (tab (i + 1)).getD i 0) := seq_tab
  have hpos := pos hseq
  have hinj := injective hseq
  have hsurj := surjective hseq
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro n hn
    show 1 ≤ a n
    rw [a_eq n hn]
    exact hpos (n - 1)
  · intro i hi j hj hij
    have hi' : 1 ≤ i := hi
    have hj' : 1 ≤ j := hj
    rw [a_eq i hi', a_eq j hj'] at hij
    have e : i - 1 = j - 1 := hinj hij
    omega
  · intro m hm
    obtain ⟨n, hn⟩ := hsurj m hm
    refine ⟨n + 1, ?_, ?_⟩
    · show 1 ≤ n + 1
      omega
    · rw [a_eq (n + 1) (by omega), Nat.add_sub_cancel]
      exact hn
  · intro i j hi hj hpi hpj hlt
    rw [a_eq i hi] at hpi hlt
    rw [a_eq j hj] at hpj hlt
    have e : i - 1 < j - 1 :=
      primes_in_order (t := fun i => (tab (i + 1)).getD i 0) hseq hpi hpj hlt
    omega
