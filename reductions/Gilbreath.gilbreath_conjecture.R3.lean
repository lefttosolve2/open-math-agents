import FormalConjectures.Wikipedia.Gilbreath

-- Reduction Gilbreath.gilbreath_conjecture.R3 of Gilbreath's conjecture
-- Credit: @scootermi

/-!
# Gilbreath's conjecture from a cap, no long zero runs, and a typical window

Start with the primes and repeatedly take absolute differences of neighbours; the conjecture
says that every row after the first begins with `1`. Every entry of a row `k ≥ 1` past the first
is even, so it is enough that the second entry `d n 1` of every row `n ≥ 1` is at most `2`
(then it is `0` or `2`, and the next row begins with `|0 - 1| = 1` or `|2 - 1| = 1`).

For `n ≥ 500` this follows the windowing/drift argument of Chase, Hunter and Tao
(arXiv 2607.08712, Lemmas 5.1/5.2), redone for the array `Gilbreath.d`. If `d n 1 ≥ 3`, a large
value can be walked up through the triangle ("light cone") of entries that `d n 1` depends on,
one row at a time, down to row `R = ⌊√n⌋ + 100`. At each step either the parent block contains a
strictly larger value (this happens at most `M` times, by the cap) or the parent block takes only
the values `0` and `w`, and then the absence of long zero runs keeps it attaining `w`. The
horizontal position moves by at most the zero-run length `L` per strict increase, so the large
value lands in row `R` within distance `L · M` of the centre of the cone. The window hypothesis
says that every entry there is at most `2`, which is a contradiction.

* `H1`: rows `1` to `500` begin with `1` (a finite, kernel-checkable range; same as R1's `H1`).
* `H2` (cap): the `j`-th prime gap `p_{j+1} - p_j` is at most `2 (⌊√p⌋ + 1)(⌊log₂ p⌋ + 1)` with
  `p = p_{j+1}` (primes `0`-indexed, `p_0 = 2`). This is provable from the Riemann hypothesis via
  Dudek (2015): under RH, for every `x ≥ 2` there is a prime in `(x - (4/π)√x log x, x]`.
* `H3` (no long zero runs): in every row `r ≥ 100`, a run of zeros starting at column `a ≥ 1` has
  length less than `⌊(a + r)^{1/4}⌋ + 64`.
* `H4` (typical window): for `n ≥ 500`, at depth `R = ⌊√n⌋ + 100`, every entry of row `R` whose
  column lies inside the cone of `(n, 1)` and within doubled distance `L · M` of the cone's centre
  is at most `2`, where `L = ⌊(n + 2)^{1/4}⌋ + 64` and `M = 2 (⌊√p⌋ + 1)(⌊log₂ p⌋ + 1)` with
  `p = p_{n+1}` (the `H2` cap at the largest row-`1` column of the cone). The window has width about
  `n^{1/4} √(p_n) log p_n`, far smaller than the cone width `n`.
-/

namespace OMA.R_Gilbreath_gilbreath_conjecture_R3

open Gilbreath

/-- Finite range: rows `1` to `500` begin with `1`. -/
def H1 : Prop :=
  ∀ k : ℕ+, (k : ℕ) ≤ 500 → Gilbreath.d k 0 = 1

/-- Cap (provable from RH via Dudek 2015): `p_{j+1} - p_j ≤ 2(⌊√p_{j+1}⌋ + 1)(⌊log₂ p_{j+1}⌋ + 1)`. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → Gilbreath.d 1 j ≤
    2 * (Nat.sqrt (Gilbreath.d 0 (j + 1)) + 1) * (Nat.log 2 (Gilbreath.d 0 (j + 1)) + 1)

/-- No long zero runs in rows `≥ 100`: a zero run starting at column `a ≥ 1` of row `r`
has length `< ⌊(a+r)^{1/4}⌋ + 64`. -/
def H3 : Prop :=
  ∀ r a : ℕ, 100 ≤ r → 1 ≤ a →
    ∃ t, t < Nat.sqrt (Nat.sqrt (a + r)) + 64 ∧ Gilbreath.d r (a + t) ≠ 0

/-- Typical window: at depth `R = ⌊√n⌋ + 100`, on the window of doubled half-width `L·M`
centred at the apex centre and clipped to the cone of `(n,1)`, all entries are `≤ 2`; here
`L = ⌊(n+2)^{1/4}⌋ + 64` and `M = 2(⌊√p_{n+1}⌋ + 1)(⌊log₂ p_{n+1}⌋ + 1)` is the `H2` cap at scale `n`. -/
def H4 : Prop :=
  ∀ n c : ℕ, 500 ≤ n → 1 ≤ c → c + (Nat.sqrt n + 100) ≤ n + 1 →
    2 * c + (Nat.sqrt n + 100) ≤ n + 2 +
      (Nat.sqrt (Nat.sqrt (n + 2)) + 64) * (2 * (Nat.sqrt (Gilbreath.d 0 (n + 1)) + 1) * (Nat.log 2 (Gilbreath.d 0 (n + 1)) + 1)) →
    n + 2 ≤ 2 * c + (Nat.sqrt n + 100) +
      (Nat.sqrt (Nat.sqrt (n + 2)) + 64) * (2 * (Nat.sqrt (Gilbreath.d 0 (n + 1)) + 1) * (Nat.log 2 (Gilbreath.d 0 (n + 1)) + 1)) →
    Gilbreath.d (Nat.sqrt n + 100) c ≤ 2

lemma d_succ (k n : ℕ) : d (k + 1) n = Int.natAbs ((d k (n + 1) : ℤ) - d k n) := rfl

lemma d_zero_odd (i : ℕ) (hi : 1 ≤ i) : d 0 i % 2 = 1 := by
  show i.nth Nat.Prime % 2 = 1
  have hp : (i.nth Nat.Prime).Prime := Nat.prime_nth_prime i
  have hlt : (0 : ℕ).nth Nat.Prime < i.nth Nat.Prime :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at hlt
  rcases hp.eq_two_or_odd with h | h
  · omega
  · exact h

lemma d_even (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : 1 ≤ i) : d k i % 2 = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [d_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · have h1 := d_zero_odd (i + 1) (by omega)
      have h2 := d_zero_odd i hi
      omega
    · have h1 := ih hk' (i + 1) (by omega)
      have h2 := ih hk' i hi
      omega

/-- The two cases of an absolute difference. -/
lemma d_succ_cases (r j : ℕ) :
    (d r j ≤ d r (j + 1) ∧ d (r + 1) j = d r (j + 1) - d r j) ∨
    (d r (j + 1) ≤ d r j ∧ d (r + 1) j = d r j - d r (j + 1)) := by
  rw [d_succ]
  omega

/-- A bound on a stretch of row `1` bounds the triangle below it. -/
lemma cap_cone (M : ℕ) :
    ∀ r, 1 ≤ r → ∀ j, (∀ t, j ≤ t → t < j + r → d 1 t ≤ M) → d r j ≤ M := by
  intro r hr
  induction r with
  | zero => omega
  | succ s ih =>
    intro j hj
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact hj j le_rfl (by omega)
    · have h1 := ih hs j (fun t ht1 ht2 => hj t ht1 (by omega))
      have h2 := ih hs (j + 1) (fun t ht1 ht2 => hj t (by omega) (by omega))
      have := d_succ_cases s j
      omega

/-- If a block of row `r+1` takes only the values `0, w` and attains `w`, and its parent block
is bounded by `w`, then the parent takes only the values `0, w` and attains `w`. -/
lemma chain01 (r a ℓ w : ℕ) (hw : 0 < w)
    (hpar : ∀ t, t ≤ ℓ → d r (a + t) ≤ w)
    (hch : ∀ t, t < ℓ → d (r + 1) (a + t) = 0 ∨ d (r + 1) (a + t) = w)
    (hatt : ∃ t, t < ℓ ∧ d (r + 1) (a + t) = w) :
    (∀ t, t ≤ ℓ → d r (a + t) = 0 ∨ d r (a + t) = w) ∧ (∃ t, t ≤ ℓ ∧ d r (a + t) = w) := by
  have adj : ∀ t, t < ℓ → ((d r (a + t) = 0 ∨ d r (a + t) = w) ↔
      (d r (a + (t + 1)) = 0 ∨ d r (a + (t + 1)) = w)) := by
    intro t ht
    have h1 := hpar t (by omega)
    have h2 := hpar (t + 1) (by omega)
    have h3 := hch t ht
    have h4 := d_succ_cases r (a + t)
    rw [show a + t + 1 = a + (t + 1) by omega] at h4
    omega
  have prop : ∀ s, s ≤ ℓ → ((d r (a + s) = 0 ∨ d r (a + s) = w) ↔
      (d r (a + 0) = 0 ∨ d r (a + 0) = w)) := by
    intro s
    induction s with
    | zero => intro _; exact Iff.rfl
    | succ s ih => intro hs; exact (adj s (by omega)).symm.trans (ih (by omega))
  obtain ⟨t0, ht0, hv⟩ := hatt
  have h1 := hpar t0 (by omega)
  have h2 := hpar (t0 + 1) (by omega)
  have h4 := d_succ_cases r (a + t0)
  rw [show a + t0 + 1 = a + (t0 + 1) by omega] at h4
  have hP : d r (a + t0) = 0 ∨ d r (a + t0) = w := by omega
  have hP0 := (prop t0 (by omega)).mp hP
  refine ⟨fun t ht => (prop t ht).mpr hP0, ?_⟩
  rcases (show d r (a + t0) = w ∨ d r (a + (t0 + 1)) = w by omega) with h | h
  · exact ⟨t0, by omega, h⟩
  · exact ⟨t0 + 1, by omega, h⟩

/-- One step of the drift (CHT Lemma 5.1, cases (b1), (b2), (c)): a `{0,w}`-block of row `r+1`
in the cone of `(k, c0)`, attaining `w`, of length `≤ L`, near the cone centre, yields such a
block in row `r` (possibly with larger `w`, moving by at most `L` per unit increase of `w`). -/
lemma drift_step (k c0 v L r : ℕ) (hL : 1 ≤ L) (hv : 1 ≤ v)
    (hZ : ∀ a, c0 ≤ a → a + L + r ≤ c0 + k + 1 → ∃ t, t < L ∧ d r (a + t) ≠ 0)
    (a ℓ w : ℕ)
    (hInv : 1 ≤ ℓ ∧ ℓ ≤ L ∧ v ≤ w ∧ c0 ≤ a ∧ a + ℓ + (r + 1) ≤ c0 + k + 1 ∧
      (∀ t, t < ℓ → d (r + 1) (a + t) = 0 ∨ d (r + 1) (a + t) = w) ∧
      (∃ t, t < ℓ ∧ d (r + 1) (a + t) = w) ∧
      2 * a + ℓ + (r + 1) + L * v ≤ 2 * c0 + k + 2 + L * w ∧
      2 * c0 + k + 1 + L * v ≤ 2 * a + ℓ + (r + 1) + 1 + L * w) :
    ∃ a' ℓ' w', 1 ≤ ℓ' ∧ ℓ' ≤ L ∧ v ≤ w' ∧ c0 ≤ a' ∧ a' + ℓ' + r ≤ c0 + k + 1 ∧
      (∀ t, t < ℓ' → d r (a' + t) = 0 ∨ d r (a' + t) = w') ∧
      (∃ t, t < ℓ' ∧ d r (a' + t) = w') ∧
      2 * a' + ℓ' + r + L * v ≤ 2 * c0 + k + 2 + L * w' ∧
      2 * c0 + k + 1 + L * v ≤ 2 * a' + ℓ' + r + 1 + L * w' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hInv
  have hvw : L * v ≤ L * w := Nat.mul_le_mul_left L h3
  by_cases hc : ∃ s, s ≤ ℓ ∧ w < d r (a + s)
  · obtain ⟨s, hs, hws⟩ := hc
    have hm : L * w + L ≤ L * d r (a + s) := by
      have := Nat.mul_le_mul_left L (show w + 1 ≤ d r (a + s) by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    refine ⟨a + s, 1, d r (a + s), le_rfl, hL, by omega, by omega, by omega, ?_,
      ⟨0, by omega, by simp⟩, by omega, by omega⟩
    intro t ht
    have : t = 0 := by omega
    subst this
    right
    simp
  · push Not at hc
    obtain ⟨hP, hPatt⟩ := chain01 r a ℓ w (by omega) hc h6 h7
    by_cases hb : ℓ + 1 ≤ L
    · obtain ⟨t1, ht1, e1⟩ := hPatt
      exact ⟨a, ℓ + 1, w, by omega, hb, h3, h4, by omega, fun t ht => hP t (by omega),
        ⟨t1, by omega, e1⟩, by omega, by omega⟩
    · have hl : ℓ = L := by omega
      by_cases hside : 2 * c0 + k + 2 ≤ 2 * a + ℓ + (r + 1)
      · obtain ⟨t, ht, hne⟩ := hZ a h4 (by omega)
        refine ⟨a, L, w, hL, le_rfl, h3, h4, by omega, fun t ht => hP t (by omega),
          ⟨t, ht, ?_⟩, by omega, by omega⟩
        rcases hP t (by omega) with e | e
        · exact absurd e hne
        · exact e
      · obtain ⟨t, ht, hne⟩ := hZ (a + 1) (by omega) (by omega)
        refine ⟨a + 1, L, w, hL, le_rfl, h3, by omega, by omega, fun t' ht' => ?_,
          ⟨t, ht, ?_⟩, by omega, by omega⟩
        · rw [show a + 1 + t' = a + (t' + 1) by omega]
          exact hP (t' + 1) (by omega)
        · rw [show a + 1 + t = a + (t + 1) by omega] at hne ⊢
          rcases hP (t + 1) (by omega) with e | e
          · exact absurd e hne
          · exact e

/-- Iterating the drift step from the apex `(k, c0)` down to row `R`. -/
lemma drift_iter (k c0 v L R : ℕ) (hL : 1 ≤ L) (hv : 1 ≤ v) (hRk : R ≤ k)
    (hZ : ∀ r a, R ≤ r → r < k → c0 ≤ a → a + L + r ≤ c0 + k + 1 →
      ∃ t, t < L ∧ d r (a + t) ≠ 0)
    (happ : v ≤ d k c0) :
    ∀ s, s ≤ k - R → ∃ r a ℓ w, r + s = k ∧ 1 ≤ ℓ ∧ ℓ ≤ L ∧ v ≤ w ∧ c0 ≤ a ∧
      a + ℓ + r ≤ c0 + k + 1 ∧
      (∀ t, t < ℓ → d r (a + t) = 0 ∨ d r (a + t) = w) ∧
      (∃ t, t < ℓ ∧ d r (a + t) = w) ∧
      2 * a + ℓ + r + L * v ≤ 2 * c0 + k + 2 + L * w ∧
      2 * c0 + k + 1 + L * v ≤ 2 * a + ℓ + r + 1 + L * w := by
  intro s
  induction s with
  | zero =>
    intro _
    have hvw : L * v ≤ L * d k c0 := Nat.mul_le_mul_left L happ
    refine ⟨k, c0, 1, d k c0, by omega, le_rfl, hL, happ, le_rfl, by omega, ?_,
      ⟨0, by omega, by simp⟩, by omega, by omega⟩
    intro t ht
    have : t = 0 := by omega
    subst this
    right
    simp
  | succ s ih =>
    intro hs
    obtain ⟨r, a, ℓ, w, hr, hInv⟩ := ih (by omega)
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨a', ℓ', w', hI'⟩ := drift_step k c0 v L r' hL hv
      (fun a ha1 ha2 => hZ r' a (by omega) (by omega) ha1 ha2) a ℓ w hInv
    exact ⟨r', a', ℓ', w', by omega, hI'⟩

/-- The drift lemma (d-form of CHT Lemma 5.2): a value `≥ v` at the apex `(k, c0)` gives a value
`w ≥ v` in row `R` of its cone, at doubled distance `≤ L · (w - v + 1)` from the apex centre. -/
lemma drift (k c0 v L R : ℕ) (hL : 1 ≤ L) (hv : 1 ≤ v) (hRk : R ≤ k)
    (hZ : ∀ r a, R ≤ r → r < k → c0 ≤ a → a + L + r ≤ c0 + k + 1 →
      ∃ t, t < L ∧ d r (a + t) ≠ 0)
    (happ : v ≤ d k c0) :
    ∃ c, c0 ≤ c ∧ c + R ≤ c0 + k ∧ v ≤ d R c ∧
      2 * c + R + L * v ≤ 2 * c0 + k + L + L * d R c ∧
      2 * c0 + k + L * v ≤ 2 * c + R + L + L * d R c := by
  obtain ⟨r, a, ℓ, w, hr, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    drift_iter k c0 v L R hL hv hRk hZ happ (k - R) le_rfl
  have hrR : r = R := by omega
  subst hrR
  obtain ⟨t, ht, hw⟩ := h7
  subst hw
  exact ⟨a + t, by omega, by omega, h3, by omega, by omega⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @Gilbreath.gilbreath_conjecture := by
  intro h1 h2 h3 h4 k
  have key1 : ∀ m : ℕ, 1 ≤ m → d m 1 ≤ 2 := by
    intro m hm
    by_cases hsmall : m ≤ 499
    · have e1 : d m 0 = 1 := h1 ⟨m, by omega⟩ (show m ≤ 500 by omega)
      have e2 : d (m + 1) 0 = 1 := h1 ⟨m + 1, by omega⟩ (show m + 1 ≤ 500 by omega)
      have hc := d_succ_cases m 0
      simp only [Nat.zero_add] at hc
      omega
    · by_contra hcon
      have h3m : 3 ≤ d m 1 := by omega
      obtain ⟨S, hS⟩ : ∃ S, S = Nat.sqrt m := ⟨_, rfl⟩
      obtain ⟨L, hLd⟩ : ∃ L, L = Nat.sqrt (Nat.sqrt (m + 2)) + 64 := ⟨_, rfl⟩
      obtain ⟨M, hMd⟩ : ∃ M, M = 2 * (Nat.sqrt (d 0 (m + 1)) + 1) * (Nat.log 2 (d 0 (m + 1)) + 1) :=
        ⟨_, rfl⟩
      have hSS : S * S ≤ m := by rw [hS]; exact Nat.sqrt_le m
      have hRm : S + 100 ≤ m := by nlinarith
      have hZ : ∀ r a, S + 100 ≤ r → r < m → 1 ≤ a → a + L + r ≤ 1 + m + 1 →
          ∃ t, t < L ∧ d r (a + t) ≠ 0 := by
        intro r a hr _ ha hb
        obtain ⟨t, ht, hne⟩ := h3 r a (by omega) ha
        refine ⟨t, ?_, hne⟩
        have : Nat.sqrt (Nat.sqrt (a + r)) ≤ Nat.sqrt (Nat.sqrt (m + 2)) :=
          Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (by omega))
        omega
      obtain ⟨c, hc1, hc2, hcv, hp1, hp2⟩ :=
        drift m 1 3 L (S + 100) (by omega) (by norm_num) (by omega) hZ h3m
      have hcap : d (S + 100) c ≤ M := by
        apply cap_cone M (S + 100) (by omega) c
        intro t ht1 ht2
        have hmono : d 0 (t + 1) ≤ d 0 (m + 1) :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
        rw [hMd]
        refine le_trans (h2 t (by omega)) ?_
        exact Nat.mul_le_mul
          (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.sqrt_le_sqrt hmono) 1))
          (Nat.add_le_add_right (Nat.log_mono_right hmono) 1)
      have hLM : L * d (S + 100) c ≤ L * M := Nat.mul_le_mul_left L hcap
      have h4' := h4 m c
      rw [← hMd, ← hLd, ← hS] at h4'
      have := h4' (by omega) hc1 (by omega) (by omega) (by omega)
      omega
  have key : ∀ m : ℕ, d (m + 1) 0 = 1 := by
    intro m
    induction m with
    | zero =>
      rw [d_succ]
      show Int.natAbs (((1 : ℕ).nth Nat.Prime : ℤ) - ((0 : ℕ).nth Nat.Prime : ℤ)) = 1
      rw [Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two]
      rfl
    | succ m ih =>
      rw [d_succ, ih]
      have he := d_even (m + 1) (by omega) 1 le_rfl
      have hb : d (m + 1) 1 ≤ 2 := key1 (m + 1) (by omega)
      have h02 : d (m + 1) 1 = 0 ∨ d (m + 1) 1 = 2 := by omega
      rcases h02 with h | h <;> rw [h] <;> norm_num
  obtain ⟨k, hk⟩ := k
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact key m


end OMA.R_Gilbreath_gilbreath_conjecture_R3
