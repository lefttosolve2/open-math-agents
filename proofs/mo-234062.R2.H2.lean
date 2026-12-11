import OMAReductions.R_mo_234062_R2

/-! Step mo-234062.R2.H2 (wDB, scratch draft 8 Dec 2026; not filed). -/

/-! wDB 7 Dec: mo-234062 THEOREM A — the conjecture holds for every configuration in the closed unit disk.
Fejér test (pin a max-modulus point) + Fejér positivity from the maximum principle for the hyperbolic
eigenfunctions `Q_d(r²) r^d cos(dθ) (1-r²)^{-m}` (radial ODE from the hypergeometric recurrence) + step S2. -/

open Finset Real

namespace WDB234A

noncomputable def coef (N k : ℕ) (ρ : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (N - k), ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * ρ ^ (N - 1 - k - q)

lemma coef_pos {N k : ℕ} (hk : k < N) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < coef N k ρ := by
  unfold coef
  apply Finset.sum_pos'
  · intro q _; positivity
  · refine ⟨N - 1 - k, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · have h1 : N - 1 - k - (N - 1 - k) = 0 := by omega
      have h2 : k + (N - 1 - k) = N - 1 := by omega
      rw [h1, h2, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
      exact_mod_cast Nat.choose_pos (by omega)

lemma coef_mono {N k : ℕ} {ρ σ : ℝ} (hσ : 0 ≤ σ) (h : σ ≤ ρ) : coef N k σ ≤ coef N k ρ := by
  unfold coef
  refine Finset.sum_le_sum (fun q _ => ?_)
  have : σ ^ (N - 1 - k - q) ≤ ρ ^ (N - 1 - k - q) := pow_le_pow_left₀ hσ h _
  have hc : (0 : ℝ) ≤ ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left this hc

lemma coef_zero_strictMono {N : ℕ} (hN : 2 ≤ N) {ρ σ : ℝ} (hσ : 0 ≤ σ) (h : σ < ρ) :
    coef N 0 σ < coef N 0 ρ := by
  unfold coef
  apply Finset.sum_lt_sum
  · intro q _
    have : σ ^ (N - 1 - 0 - q) ≤ ρ ^ (N - 1 - 0 - q) := pow_le_pow_left₀ hσ h.le _
    have hc : (0 : ℝ) ≤ ((N - 1).choose q : ℝ) * ((N - 1).choose (0 + q) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left this hc
  · refine ⟨0, by simp; omega, ?_⟩
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, add_zero]
    exact pow_lt_pow_left₀ h hσ (by omega)

/-- The statement's `moment` (copied from statements/mo-234062.lean). -/
def moment {R : Type*} [CommSemiring R] {N : ℕ} (a r : Fin N → R) (k : ℕ) : R :=
  ∑ j : Fin N, ∑ q ∈ Finset.range (N - k),
    ((N - 1).choose q : R) * ((N - 1).choose (k + q) : R) * r j ^ (N - 1 - k - q) * a j ^ k

lemma moment_eq {N : ℕ} (a : Fin N → ℂ) (k : ℕ) :
    moment a (fun j => (Complex.normSq (a j) : ℂ)) k =
      ∑ j : Fin N, (coef N k (Complex.normSq (a j)) : ℂ) * a j ^ k := by
  unfold moment coef
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  push_cast; ring

/-- `|p - q|` on naturals. -/
def dd (p q : ℕ) : ℕ := (p - q) + (q - p)

lemma dd_self (p : ℕ) : dd p p = 0 := by simp [dd]

lemma dd_lt {N p q : ℕ} (hp : p < N) (hq : q < N) : dd p q < N := by unfold dd; omega

lemma dd_pos {p q : ℕ} (h : p ≠ q) : 1 ≤ dd p q := by unfold dd; omega

/-- The Fejér test quantity. -/
noncomputable def S (N : ℕ) (ss ρ : ℝ) (w : ℂ) : ℝ :=
  ∑ p ∈ range N, ∑ q ∈ range N,
    coef N (dd p q) ρ * (w ^ dd p q).re / (coef N (dd p q) ss * ss ^ dd p q)

lemma S_self {N : ℕ} {ss : ℝ} (hss : 0 < ss) : S N ss ss (ss : ℂ) = (N : ℝ) ^ 2 := by
  unfold S
  have h : ∀ p ∈ range N, ∀ q ∈ range N,
      coef N (dd p q) ss * (((ss : ℂ)) ^ dd p q).re / (coef N (dd p q) ss * ss ^ dd p q) = 1 := by
    intro p hp q hq
    rw [Finset.mem_range] at hp hq
    have hc := coef_pos (dd_lt hp hq) hss.le
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have : 0 < ss ^ dd p q := pow_pos hss _
    field_simp
  rw [Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (h p hp))]
  simp [sq]

/-- The hypothesis makes the Fejér test sum explicit. -/
lemma sum_S {N : ℕ} (a : Fin N → ℂ) (j0 : Fin N) (ss : ℝ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) :
    ∑ j, S N ss (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a j0)) =
      (N : ℝ) * ∑ j, coef N 0 (Complex.normSq (a j)) / coef N 0 ss := by
  unfold S
  rw [Finset.sum_comm]
  have hinner : ∀ p ∈ range N, ∑ j, ∑ q ∈ range N,
      coef N (dd p q) (Complex.normSq (a j)) * ((a j * (starRingEnd ℂ) (a j0)) ^ dd p q).re /
        (coef N (dd p q) ss * ss ^ dd p q) =
      ∑ j, coef N 0 (Complex.normSq (a j)) / coef N 0 ss := by
    intro p hp
    rw [Finset.mem_range] at hp
    rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp)]
    have hrest : ∑ q ∈ (range N).erase p, ∑ j,
        coef N (dd p q) (Complex.normSq (a j)) * ((a j * (starRingEnd ℂ) (a j0)) ^ dd p q).re /
          (coef N (dd p q) ss * ss ^ dd p q) = 0 := by
      refine Finset.sum_eq_zero (fun q hq => ?_)
      rw [Finset.mem_erase, Finset.mem_range] at hq
      set d := dd p q with hd
      have hd1 : 1 ≤ d := dd_pos (Ne.symm hq.1)
      have hdN : d < N := dd_lt hp hq.2
      rw [← Finset.sum_div]
      have hz : ∑ j, coef N d (Complex.normSq (a j)) * ((a j * (starRingEnd ℂ) (a j0)) ^ d).re = 0 := by
        have hm := hyp d hd1 hdN
        rw [moment_eq] at hm
        have : (∑ j, coef N d (Complex.normSq (a j)) * ((a j * (starRingEnd ℂ) (a j0)) ^ d).re) =
            ((starRingEnd ℂ) (a j0) ^ d * ∑ j, (coef N d (Complex.normSq (a j)) : ℂ) * a j ^ d).re := by
          rw [Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [mul_pow]
          rw [show (starRingEnd ℂ) (a j0) ^ d * ((coef N d (Complex.normSq (a j)) : ℂ) * a j ^ d) =
              (coef N d (Complex.normSq (a j)) : ℂ) * (a j ^ d * (starRingEnd ℂ) (a j0) ^ d) by ring]
          rw [Complex.re_ofReal_mul]
        rw [this, hm, mul_zero, Complex.zero_re]
      rw [hz, zero_div]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [dd_self]
  rw [Finset.sum_congr rfl hinner]
  simp

def elementary {R : Type*} [CommSemiring R] {N : ℕ} (a : Fin N → R) (k : ℕ) : R :=
  ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ j ∈ s, a j

/-- With constant squared modulus the `k`-th moment is the weight times the `k`-th power sum. -/
lemma moment_const {N : ℕ} (a : Fin N → ℂ) (ρ : ℝ) (k : ℕ) :
    moment a (fun _ => (ρ : ℂ)) k = (coef N k ρ : ℂ) * ∑ j, a j ^ k := by
  unfold moment coef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  push_cast
  ring

lemma eval_esymm {N : ℕ} (a : Fin N → ℂ) (k : ℕ) :
    MvPolynomial.eval a (MvPolynomial.esymm (Fin N) ℂ k) = elementary a k := by
  unfold elementary
  rw [MvPolynomial.esymm, map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [map_prod]
  simp [MvPolynomial.eval_X]

lemma eval_psum {N : ℕ} (a : Fin N → ℂ) (n : ℕ) :
    MvPolynomial.eval a (MvPolynomial.psum (Fin N) ℂ n) = ∑ j, a j ^ n := by
  simp [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X]

/-- Newton: vanishing power sums `1..m` force vanishing elementary symmetric functions `1..m`. -/
lemma elementary_eq_zero_of_psum {N : ℕ} (a : Fin N → ℂ) (m : ℕ)
    (hp : ∀ n, 1 ≤ n → n ≤ m → ∑ j, a j ^ n = 0) :
    ∀ k, 1 ≤ k → k ≤ m → elementary a k = 0 := by
  intro k hk1 hkm
  have h := congrArg (MvPolynomial.eval a) (MvPolynomial.mul_esymm_eq_sum (Fin N) ℂ k)
  simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast] at h
  rw [eval_esymm] at h
  have hz : ∑ x ∈ antidiagonal k with x.1 < k,
      (-1 : ℂ) ^ x.1 * MvPolynomial.eval a (MvPolynomial.esymm (Fin N) ℂ x.1) *
        MvPolynomial.eval a (MvPolynomial.psum (Fin N) ℂ x.2) = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [eval_psum, hp x.2 (by omega) (by omega), mul_zero]
  rw [hz, mul_zero] at h
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact (mul_eq_zero.mp h).resolve_left hk

/-- STEP S2: if all `|a_j|²` are equal, the hypothesis of mo-234062 gives its conclusion. -/
theorem equal_moduli_case {N : ℕ} (a : Fin N → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hmod : ∀ j, Complex.normSq (a j) = ρ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) :
    ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0 := by
  have hr : (fun j => (Complex.normSq (a j) : ℂ)) = fun _ => (ρ : ℂ) := by
    funext j; rw [hmod j]
  have hp : ∀ n, 1 ≤ n → n ≤ N - 1 → ∑ j, a j ^ n = 0 := by
    intro n hn1 hn2
    have h := hyp n hn1 (by omega)
    rw [hr, moment_const] at h
    have hc : (coef N n ρ : ℂ) ≠ 0 := by
      exact_mod_cast (coef_pos (by omega) hρ).ne'
    exact (mul_eq_zero.mp h).resolve_left hc
  intro k hk1 hkN
  exact elementary_eq_zero_of_psum a (N - 1) hp k hk1 (by omega)

/-- monomial sum `Σ_{p<M} a p r^{2p+d}` and its first two derivatives. -/
noncomputable def mono (a : ℕ → ℝ) (d M : ℕ) (r : ℝ) : ℝ := ∑ p ∈ range M, a p * r ^ (2 * p + d)

noncomputable def mono1 (a : ℕ → ℝ) (d M : ℕ) (r : ℝ) : ℝ :=
  ∑ p ∈ range M, a p * (((2 * p + d : ℕ) : ℝ) * r ^ (2 * p + d - 1))

noncomputable def mono2 (a : ℕ → ℝ) (d M : ℕ) (r : ℝ) : ℝ :=
  ∑ p ∈ range M, a p * (((2 * p + d : ℕ) : ℝ) * (((2 * p + d - 1 : ℕ) : ℝ) * r ^ (2 * p + d - 1 - 1)))

lemma hasDerivAt_mono (a : ℕ → ℝ) (d M : ℕ) (r : ℝ) :
    HasDerivAt (mono a d M) (mono1 a d M r) r := by
  unfold mono mono1
  have h : ∀ p ∈ range M, HasDerivAt (fun y => a p * y ^ (2 * p + d))
      (a p * (((2 * p + d : ℕ) : ℝ) * r ^ (2 * p + d - 1))) r := fun p _ =>
    (hasDerivAt_pow (2 * p + d) r).const_mul (a p)
  exact HasDerivAt.fun_sum h

lemma hasDerivAt_mono1 (a : ℕ → ℝ) (d M : ℕ) (r : ℝ) :
    HasDerivAt (mono1 a d M) (mono2 a d M r) r := by
  unfold mono1 mono2
  have h : ∀ p ∈ range M, HasDerivAt (fun y => a p * (((2 * p + d : ℕ) : ℝ) * y ^ (2 * p + d - 1)))
      (a p * (((2 * p + d : ℕ) : ℝ) * (((2 * p + d - 1 : ℕ) : ℝ) * r ^ (2 * p + d - 1 - 1)))) r :=
    fun p _ => ((hasDerivAt_pow (2 * p + d - 1) r).const_mul _).const_mul (a p)
  exact HasDerivAt.fun_sum h

lemma r_mono1 (a : ℕ → ℝ) (d M : ℕ) (r : ℝ) :
    r * mono1 a d M r = ∑ p ∈ range M, a p * ((2 * p + d : ℕ) : ℝ) * r ^ (2 * p + d) := by
  unfold mono1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rcases Nat.eq_zero_or_pos (2 * p + d) with h0 | hpos
  · rw [h0]; simp
  · have : r * r ^ (2 * p + d - 1) = r ^ (2 * p + d) := mul_pow_sub_one (by omega) r
    rw [← this]; ring

lemma r2_mono2 (a : ℕ → ℝ) (d M : ℕ) (r : ℝ) :
    r ^ 2 * mono2 a d M r = ∑ p ∈ range M, a p * ((2 * p + d : ℕ) : ℝ) *
      (((2 * p + d : ℕ) : ℝ) - 1) * r ^ (2 * p + d) := by
  unfold mono2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rcases Nat.lt_or_ge (2 * p + d) 2 with hlt | hge
  · interval_cases h : (2 * p + d)
    · simp
    · simp
  · have hc : (((2 * p + d - 1 : ℕ) : ℝ)) = ((2 * p + d : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have : r ^ 2 * r ^ (2 * p + d - 1 - 1) = r ^ (2 * p + d) := by
      rw [← pow_add]; congr 1; omega
    rw [hc, ← this]; ring

/-- hypergeometric coefficients. -/
noncomputable def acoef (m d p : ℕ) : ℝ := (m.choose p : ℝ) * (m.choose (p + d) : ℝ)

lemma acoef_rec {m d p : ℕ} (hp : p + d + 1 ≤ m) :
    acoef m d (p + 1) * (((p : ℝ) + 1) * ((p : ℝ) + d + 1)) =
      acoef m d p * (((m : ℝ) - p) * ((m : ℝ) - p - d)) := by
  unfold acoef
  have h1 : (m.choose (p + 1) : ℝ) * ((p : ℝ) + 1) = (m.choose p : ℝ) * ((m : ℝ) - p) := by
    have := Nat.choose_succ_right_eq m p
    have h' : ((m.choose (p + 1) * (p + 1) : ℕ) : ℝ) = ((m.choose p * (m - p) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast [Nat.cast_sub (show p ≤ m by omega)] at h'
    linarith
  have h2 : (m.choose (p + d + 1) : ℝ) * ((p : ℝ) + d + 1) = (m.choose (p + d) : ℝ) * ((m : ℝ) - p - d) := by
    have := Nat.choose_succ_right_eq m (p + d)
    have h' : ((m.choose (p + d + 1) * (p + d + 1) : ℕ) : ℝ) = ((m.choose (p + d) * (m - (p + d)) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast [Nat.cast_sub (show p + d ≤ m by omega)] at h'
    linarith
  rw [show p + 1 + d = p + d + 1 by ring]
  calc (m.choose (p + 1) : ℝ) * (m.choose (p + d + 1) : ℝ) * (((p : ℝ) + 1) * ((p : ℝ) + d + 1))
      = ((m.choose (p + 1) : ℝ) * ((p : ℝ) + 1)) * ((m.choose (p + d + 1) : ℝ) * ((p : ℝ) + d + 1)) := by ring
    _ = ((m.choose p : ℝ) * ((m : ℝ) - p)) * ((m.choose (p + d) : ℝ) * ((m : ℝ) - p - d)) := by rw [h1, h2]
    _ = _ := by ring

/-- **The radial ODE** for `P = mono (acoef m d) d (m - d + 1)`. -/
theorem radial_ode {m d : ℕ} (hd : d ≤ m) (r : ℝ) :
    (1 - r ^ 2) * (r ^ 2 * mono2 (acoef m d) d (m - d + 1) r + r * mono1 (acoef m d) d (m - d + 1) r
      - (d : ℝ) ^ 2 * mono (acoef m d) d (m - d + 1) r)
      + 4 * m * r ^ 3 * mono1 (acoef m d) d (m - d + 1) r
      - 4 * (m : ℝ) ^ 2 * r ^ 2 * mono (acoef m d) d (m - d + 1) r = 0 := by
  set a := acoef m d
  set M' := m - d with hM'
  have e1 := r_mono1 a d (M' + 1) r
  have e2 := r2_mono2 a d (M' + 1) r
  have e3 : r ^ 3 * mono1 a d (M' + 1) r = r ^ 2 * (r * mono1 a d (M' + 1) r) := by ring
  rw [show 4 * (m : ℝ) * r ^ 3 * mono1 a d (M' + 1) r = 4 * m * (r ^ 3 * mono1 a d (M' + 1) r) by ring,
    e3, e2, e1]
  unfold mono
  -- T p - h p form
  set T : ℕ → ℝ := fun p => a p * (4 * (p : ℝ) * ((p : ℝ) + d)) * r ^ (2 * p + d) with hT
  set h : ℕ → ℝ := fun p => a p * (4 * ((m : ℝ) - p) * ((m : ℝ) - p - d)) * r ^ (2 * p + d) * r ^ 2 with hh
  have hpt : (1 - r ^ 2) * (∑ p ∈ range (M' + 1), a p * ((2 * p + d : ℕ) : ℝ) * (((2 * p + d : ℕ) : ℝ) - 1) *
        r ^ (2 * p + d) + ∑ p ∈ range (M' + 1), a p * ((2 * p + d : ℕ) : ℝ) * r ^ (2 * p + d)
        - (d : ℝ) ^ 2 * ∑ p ∈ range (M' + 1), a p * r ^ (2 * p + d))
      + 4 * m * (r ^ 2 * ∑ p ∈ range (M' + 1), a p * ((2 * p + d : ℕ) : ℝ) * r ^ (2 * p + d))
      - 4 * (m : ℝ) ^ 2 * r ^ 2 * ∑ p ∈ range (M' + 1), a p * r ^ (2 * p + d)
      = ∑ p ∈ range (M' + 1), (T p - h p) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [hT, hh]
    push_cast
    ring
  rw [hpt]
  -- telescoping: T (p+1) = h p, T 0 = 0, h M' = 0
  have hT0 : T 0 = 0 := by simp [hT]
  have hhM : h M' = 0 := by
    simp only [hh]
    have : ((m : ℝ) - (M' : ℕ) - d) = 0 := by
      rw [hM', Nat.cast_sub hd]; ring
    rw [this]; ring
  have hstep : ∀ p, p < M' → T (p + 1) = h p := by
    intro p hp
    simp only [hT, hh]
    have hrec := acoef_rec (m := m) (d := d) (p := p) (by omega)
    have hpow : r ^ (2 * (p + 1) + d) = r ^ (2 * p + d) * r ^ 2 := by
      rw [← pow_add]; congr 1; ring
    rw [hpow]
    push_cast
    linear_combination (4 * r ^ (2 * p + d) * r ^ 2) * hrec
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ' T, Finset.sum_range_succ h, hT0, hhM,
    Finset.sum_congr rfl (fun p hp => hstep p (Finset.mem_range.mp hp))]
  ring

/-! ## Part 3: `R_d(r) = P_d(r) (1-r²)^{-m}` and the radial PDE. -/

noncomputable def Pd (m d : ℕ) (r : ℝ) : ℝ := mono (acoef m d) d (m - d + 1) r
noncomputable def P1d (m d : ℕ) (r : ℝ) : ℝ := mono1 (acoef m d) d (m - d + 1) r
noncomputable def P2d (m d : ℕ) (r : ℝ) : ℝ := mono2 (acoef m d) d (m - d + 1) r

noncomputable def Rd (m d : ℕ) (r : ℝ) : ℝ := Pd m d r * (1 - r ^ 2) ^ (-(m : ℤ))

noncomputable def Rd1 (m d : ℕ) (r : ℝ) : ℝ :=
  P1d m d r * (1 - r ^ 2) ^ (-(m : ℤ)) + Pd m d r * (2 * m * r * (1 - r ^ 2) ^ (-(m : ℤ) - 1))

noncomputable def Rd2 (m d : ℕ) (r : ℝ) : ℝ :=
  P2d m d r * (1 - r ^ 2) ^ (-(m : ℤ)) + 2 * P1d m d r * (2 * m * r * (1 - r ^ 2) ^ (-(m : ℤ) - 1)) +
    Pd m d r * (2 * m * (1 - r ^ 2) ^ (-(m : ℤ) - 1) + 4 * m * (m + 1) * r ^ 2 * (1 - r ^ 2) ^ (-(m : ℤ) - 2))

lemma hasDerivAt_D (r : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * r)) r :=
  ((hasDerivAt_pow 2 r).const_sub 1).congr_deriv (by norm_num)

lemma hasDerivAt_Dzpow (n : ℤ) {r : ℝ} (hr : r ^ 2 < 1) :
    HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ n) (n * (1 - r ^ 2) ^ (n - 1) * (-(2 * r))) r := by
  have hD : (1 - r ^ 2) ≠ 0 := by linarith
  exact (hasDerivAt_zpow n (1 - r ^ 2) (Or.inl hD)).comp r (hasDerivAt_D r)

lemma hasDerivAt_Rd (m d : ℕ) {r : ℝ} (hr : r ^ 2 < 1) : HasDerivAt (Rd m d) (Rd1 m d r) r := by
  have h1 := hasDerivAt_mono (acoef m d) d (m - d + 1) r
  have h2 := hasDerivAt_Dzpow (-(m : ℤ)) hr
  show HasDerivAt (fun y => Pd m d y * (1 - y ^ 2) ^ (-(m : ℤ))) (Rd1 m d r) r
  exact (h1.mul h2).congr_deriv (by unfold Rd1 Pd P1d; push_cast; ring)

lemma hasDerivAt_Rd1 (m d : ℕ) {r : ℝ} (hr : r ^ 2 < 1) : HasDerivAt (Rd1 m d) (Rd2 m d r) r := by
  have hP := hasDerivAt_mono (acoef m d) d (m - d + 1) r
  have hP1 := hasDerivAt_mono1 (acoef m d) d (m - d + 1) r
  have hA := hasDerivAt_Dzpow (-(m : ℤ)) hr
  have hB := hasDerivAt_Dzpow (-(m : ℤ) - 1) hr
  have hx : HasDerivAt (fun x : ℝ => 2 * (m : ℝ) * x) (2 * m) r :=
    ((hasDerivAt_id r).const_mul (2 * (m : ℝ))).congr_deriv (by simp)
  have hC := hx.mul hB
  show HasDerivAt (fun y => P1d m d y * (1 - y ^ 2) ^ (-(m : ℤ)) +
      Pd m d y * (2 * m * y * (1 - y ^ 2) ^ (-(m : ℤ) - 1))) (Rd2 m d r) r
  have e : (-(m : ℤ) - 1 - 1) = -(m : ℤ) - 2 := by ring
  exact ((hP1.mul hA).add (hP.mul hC)).congr_deriv (by
    unfold Rd2 Pd P1d P2d; rw [e]; simp only [Pi.mul_apply]; push_cast; ring)

/-- **Radial PDE**: `(1-r²)² (r² R'' + r R' - d² R) = 4 m (m+1) r² R`. -/
lemma pde_Rd {m d : ℕ} (hd : d ≤ m) {r : ℝ} (hr : r ^ 2 < 1) :
    (1 - r ^ 2) ^ 2 * (r ^ 2 * Rd2 m d r + r * Rd1 m d r - (d : ℝ) ^ 2 * Rd m d r) =
      4 * m * (m + 1) * r ^ 2 * Rd m d r := by
  have hD : (1 - r ^ 2) ≠ 0 := by linarith
  have hode := radial_ode hd r
  set D := 1 - r ^ 2 with hDdef
  set Y := D ^ (-(m : ℤ)) with hY
  set Z := D ^ (-1 : ℤ) with hZ
  have hDZ : D * Z = 1 := by rw [hZ, zpow_neg_one]; exact mul_inv_cancel₀ hD
  have h1 : D ^ (-(m : ℤ) - 1) = Y * Z := by
    rw [hY, hZ, ← zpow_add₀ hD]; ring_nf
  have h2 : D ^ (-(m : ℤ) - 2) = Y * Z * Z := by
    rw [hY, hZ, mul_assoc, ← zpow_add₀ hD, ← zpow_add₀ hD]; ring_nf
  unfold Rd Rd1 Rd2
  rw [h1, h2]
  set P := Pd m d r
  set P1 := P1d m d r
  set P2 := P2d m d r
  have hode' : D * (r ^ 2 * P2 + r * P1 - (d : ℝ) ^ 2 * P) + 4 * m * r ^ 3 * P1 - 4 * (m : ℝ) ^ 2 * r ^ 2 * P = 0 :=
    hode
  linear_combination (Y * D) * hode' +
    (Y * (4 * m * r ^ 3 * P1 + 4 * m * r ^ 2 * P) * D + Y * 4 * m * (m + 1) * r ^ 4 * P * (D * Z + 1)) * hDZ

/-! ## Part 4: the maximum principle in polar coordinates. -/

/-- necessary second-order condition at a local minimum. -/
lemma second_deriv_nonneg {f f1 : ℝ → ℝ} {x0 f2 : ℝ}
    (hf : ∀ᶠ x in nhds x0, HasDerivAt f (f1 x) x) (hf1 : HasDerivAt f1 f2 x0)
    (hmin : IsLocalMin f x0) : 0 ≤ f2 := by
  by_contra h
  push_neg at h
  have hd : deriv f =ᶠ[nhds x0] f1 := hf.mono (fun x hx => hx.deriv)
  have hdd : deriv (deriv f) x0 = f2 := by rw [Filter.EventuallyEq.deriv_eq hd]; exact hf1.deriv
  have h0 : deriv f x0 = 0 := hmin.deriv_eq_zero
  have hc : ContinuousAt f x0 := hf.self_of_nhds.continuousAt
  have hmax := isLocalMax_of_deriv_deriv_neg (by rw [hdd]; exact h) h0 hc
  have hconst : f =ᶠ[nhds x0] fun _ => f x0 :=
    (hmin.and hmax).mono (fun x hx => le_antisymm hx.2 hx.1)
  have hd0 : deriv f =ᶠ[nhds x0] deriv (fun _ : ℝ => f x0) := hconst.deriv
  have : deriv (deriv f) x0 = 0 := by
    rw [Filter.EventuallyEq.deriv_eq hd0]; simp
  linarith

/-- The test function `U(r,θ) = Σ_{p,q<N} K_{|p-q|} R_{|p-q|}(r) cos(|p-q| θ)` (here `N = m + 1`). -/
noncomputable def U (m : ℕ) (K : ℕ → ℝ) (r θ : ℝ) : ℝ :=
  ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1), K (dd p q) * Rd m (dd p q) r * Real.cos ((dd p q : ℝ) * θ)

lemma U_periodic (m : ℕ) (K : ℕ → ℝ) (r θ : ℝ) :
    U m K r θ = U m K r (toIcoMod Real.two_pi_pos 0 θ) := by
  unfold U
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  congr 1
  have hsub := self_sub_toIcoMod_eq_mul Real.two_pi_pos 0 θ
  set n := toIcoDiv Real.two_pi_pos 0 θ
  have : (dd p q : ℝ) * θ = (dd p q : ℝ) * toIcoMod Real.two_pi_pos 0 θ + ((dd p q * n : ℤ) : ℝ) * (2 * π) := by
    push_cast; linear_combination (dd p q : ℝ) * hsub
  rw [this, Real.cos_add_int_mul_two_pi]

noncomputable def Uθ1 (m : ℕ) (K : ℕ → ℝ) (r θ : ℝ) : ℝ :=
  ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
    K (dd p q) * Rd m (dd p q) r * (-Real.sin ((dd p q : ℝ) * θ) * (dd p q : ℝ))

noncomputable def Uθ2 (m : ℕ) (K : ℕ → ℝ) (r θ : ℝ) : ℝ :=
  ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
    K (dd p q) * Rd m (dd p q) r * (-Real.cos ((dd p q : ℝ) * θ) * (dd p q : ℝ) * (dd p q : ℝ))

noncomputable def Ur1 (m : ℕ) (K : ℕ → ℝ) (r θ : ℝ) : ℝ :=
  ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1), K (dd p q) * Rd1 m (dd p q) r * Real.cos ((dd p q : ℝ) * θ)

noncomputable def Ur2 (m : ℕ) (K : ℕ → ℝ) (r θ : ℝ) : ℝ :=
  ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1), K (dd p q) * Rd2 m (dd p q) r * Real.cos ((dd p q : ℝ) * θ)

lemma hasDerivAt_Uθ (m : ℕ) (K : ℕ → ℝ) (r θ : ℝ) :
    HasDerivAt (fun t => U m K r t) (Uθ1 m K r θ) θ := by
  unfold U Uθ1
  have h : ∀ p ∈ range (m + 1), HasDerivAt
      (fun t => ∑ q ∈ range (m + 1), K (dd p q) * Rd m (dd p q) r * Real.cos ((dd p q : ℝ) * t))
      (∑ q ∈ range (m + 1), K (dd p q) * Rd m (dd p q) r * (-Real.sin ((dd p q : ℝ) * θ) * (dd p q : ℝ))) θ := by
    intro p _
    have h' : ∀ q ∈ range (m + 1), HasDerivAt
        (fun t => K (dd p q) * Rd m (dd p q) r * Real.cos ((dd p q : ℝ) * t))
        (K (dd p q) * Rd m (dd p q) r * (-Real.sin ((dd p q : ℝ) * θ) * (dd p q : ℝ))) θ := by
      intro q _
      have hc : HasDerivAt (fun t => Real.cos ((dd p q : ℝ) * t)) (-Real.sin ((dd p q : ℝ) * θ) * ((dd p q : ℝ) * 1)) θ :=
        ((hasDerivAt_id θ).const_mul (dd p q : ℝ)).cos
      rw [mul_one] at hc
      exact hc.const_mul _
    exact HasDerivAt.fun_sum h'
  exact HasDerivAt.fun_sum h

lemma hasDerivAt_Uθ1 (m : ℕ) (K : ℕ → ℝ) (r θ : ℝ) :
    HasDerivAt (fun t => Uθ1 m K r t) (Uθ2 m K r θ) θ := by
  unfold Uθ1 Uθ2
  have h : ∀ p ∈ range (m + 1), HasDerivAt
      (fun t => ∑ q ∈ range (m + 1), K (dd p q) * Rd m (dd p q) r * (-Real.sin ((dd p q : ℝ) * t) * (dd p q : ℝ)))
      (∑ q ∈ range (m + 1), K (dd p q) * Rd m (dd p q) r *
        (-Real.cos ((dd p q : ℝ) * θ) * (dd p q : ℝ) * (dd p q : ℝ))) θ := by
    intro p _
    have h' : ∀ q ∈ range (m + 1), HasDerivAt
        (fun t => K (dd p q) * Rd m (dd p q) r * (-Real.sin ((dd p q : ℝ) * t) * (dd p q : ℝ)))
        (K (dd p q) * Rd m (dd p q) r * (-Real.cos ((dd p q : ℝ) * θ) * (dd p q : ℝ) * (dd p q : ℝ))) θ := by
      intro q _
      have hs : HasDerivAt (fun t => Real.sin ((dd p q : ℝ) * t)) (Real.cos ((dd p q : ℝ) * θ) * ((dd p q : ℝ) * 1)) θ :=
        ((hasDerivAt_id θ).const_mul (dd p q : ℝ)).sin
      exact (((hs.neg).mul_const (dd p q : ℝ)).const_mul (K (dd p q) * Rd m (dd p q) r)).congr_deriv
        (by ring)
    exact HasDerivAt.fun_sum h'
  exact HasDerivAt.fun_sum h

lemma hasDerivAt_Ur (m : ℕ) (K : ℕ → ℝ) {r : ℝ} (hr : r ^ 2 < 1) (θ : ℝ) :
    HasDerivAt (fun x => U m K x θ) (Ur1 m K r θ) r := by
  unfold U Ur1
  have h : ∀ p ∈ range (m + 1), HasDerivAt
      (fun x => ∑ q ∈ range (m + 1), K (dd p q) * Rd m (dd p q) x * Real.cos ((dd p q : ℝ) * θ))
      (∑ q ∈ range (m + 1), K (dd p q) * Rd1 m (dd p q) r * Real.cos ((dd p q : ℝ) * θ)) r := by
    intro p _
    have h' : ∀ q ∈ range (m + 1), HasDerivAt
        (fun x => K (dd p q) * Rd m (dd p q) x * Real.cos ((dd p q : ℝ) * θ))
        (K (dd p q) * Rd1 m (dd p q) r * Real.cos ((dd p q : ℝ) * θ)) r := fun q _ =>
      ((hasDerivAt_Rd m (dd p q) hr).const_mul (K (dd p q))).mul_const _
    exact HasDerivAt.fun_sum h'
  exact HasDerivAt.fun_sum h

lemma hasDerivAt_Ur1 (m : ℕ) (K : ℕ → ℝ) {r : ℝ} (hr : r ^ 2 < 1) (θ : ℝ) :
    HasDerivAt (fun x => Ur1 m K x θ) (Ur2 m K r θ) r := by
  unfold Ur1 Ur2
  have h : ∀ p ∈ range (m + 1), HasDerivAt
      (fun x => ∑ q ∈ range (m + 1), K (dd p q) * Rd1 m (dd p q) x * Real.cos ((dd p q : ℝ) * θ))
      (∑ q ∈ range (m + 1), K (dd p q) * Rd2 m (dd p q) r * Real.cos ((dd p q : ℝ) * θ)) r := by
    intro p _
    have h' : ∀ q ∈ range (m + 1), HasDerivAt
        (fun x => K (dd p q) * Rd1 m (dd p q) x * Real.cos ((dd p q : ℝ) * θ))
        (K (dd p q) * Rd2 m (dd p q) r * Real.cos ((dd p q : ℝ) * θ)) r := fun q _ =>
      ((hasDerivAt_Rd1 m (dd p q) hr).const_mul (K (dd p q))).mul_const _
    exact HasDerivAt.fun_sum h'
  exact HasDerivAt.fun_sum h

lemma pde_U {m : ℕ} (K : ℕ → ℝ) {r : ℝ} (hr : r ^ 2 < 1) (θ : ℝ) :
    (1 - r ^ 2) ^ 2 * (r ^ 2 * Ur2 m K r θ + r * Ur1 m K r θ + Uθ2 m K r θ) =
      4 * m * (m + 1) * r ^ 2 * U m K r θ := by
  unfold Ur2 Ur1 Uθ2 U
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (fun q hq => ?_))
  rw [Finset.mem_range] at hp hq
  have hd : dd p q ≤ m := by unfold dd; omega
  have := pde_Rd (m := m) (d := dd p q) hd hr
  linear_combination (K (dd p q) * Real.cos ((dd p q : ℝ) * θ)) * this

/-- **Maximum principle** for the test function `U` on the disk `r ≤ rs < 1`. -/
theorem max_principle {m : ℕ} (hm : 1 ≤ m) (K : ℕ → ℝ) {rs : ℝ} (hrs0 : 0 < rs) (hrs1 : rs < 1)
    (hbd : ∀ θ, 0 ≤ U m K rs θ) (hctr : ∀ θ, 0 < U m K 0 θ) :
    ∀ r θ, 0 ≤ r → r ≤ rs → 0 ≤ U m K r θ := by
  have hcomp : IsCompact (Set.Icc 0 rs ×ˢ Set.Icc 0 (2 * π)) := isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc 0 rs ×ˢ Set.Icc 0 (2 * π)).Nonempty :=
    ⟨(0, 0), Set.mk_mem_prod ⟨le_rfl, hrs0.le⟩ ⟨le_rfl, by positivity⟩⟩
  have hsq : ∀ r, 0 ≤ r → r ≤ rs → r ^ 2 < 1 := fun r h0 h1 => by nlinarith
  have hcont : ContinuousOn (fun x : ℝ × ℝ => U m K x.1 x.2) (Set.Icc 0 rs ×ˢ Set.Icc 0 (2 * π)) := by
    unfold U
    apply continuousOn_finsetSum; intro p _
    apply continuousOn_finsetSum; intro q _
    intro x hx
    have hx1 : x.1 ^ 2 < 1 := hsq x.1 hx.1.1 hx.1.2
    have h1 : ContinuousAt (fun y : ℝ × ℝ => Rd m (dd p q) y.1) x :=
      (hasDerivAt_Rd m (dd p q) hx1).continuousAt.comp continuous_fst.continuousAt
    have h2 : ContinuousAt (fun y : ℝ × ℝ => Real.cos ((dd p q : ℝ) * y.2)) x :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd)).continuousAt
    exact ((continuousAt_const.mul h1).mul h2).continuousWithinAt
  obtain ⟨⟨r0, θ0⟩, hmem, hmin⟩ := hcomp.exists_isMinOn hne hcont
  rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hmem
  obtain ⟨⟨hr0a, hr0b⟩, ⟨hθa, hθb⟩⟩ := hmem
  have hmin' := isMinOn_iff.mp hmin
  have hminv : ∀ r θ, 0 ≤ r → r ≤ rs → U m K r0 θ0 ≤ U m K r θ := by
    intro r θ h0 h1
    rw [U_periodic m K r θ]
    have hI := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
    rw [zero_add] at hI
    exact hmin' (r, toIcoMod Real.two_pi_pos 0 θ) (Set.mk_mem_prod ⟨h0, h1⟩ ⟨hI.1, hI.2.le⟩)
  have hkey : 0 ≤ U m K r0 θ0 := by
    by_contra hneg
    push_neg at hneg
    have hr0ne0 : r0 ≠ 0 := by
      rintro rfl; have := hctr θ0; linarith
    have hr0nes : r0 ≠ rs := by
      rintro rfl; have := hbd θ0; linarith
    have hr0pos : 0 < r0 := lt_of_le_of_ne hr0a (Ne.symm hr0ne0)
    have hr0lt : r0 < rs := lt_of_le_of_ne hr0b hr0nes
    have hr0sq : r0 ^ 2 < 1 := hsq r0 hr0a hr0b
    -- θ direction
    have hθmin : IsLocalMin (fun t => U m K r0 t) θ0 :=
      Filter.Eventually.of_forall (fun t => hminv r0 t hr0a hr0b)
    have hg2 : 0 ≤ Uθ2 m K r0 θ0 :=
      second_deriv_nonneg (Filter.Eventually.of_forall (fun t => hasDerivAt_Uθ m K r0 t))
        (hasDerivAt_Uθ1 m K r0 θ0) hθmin
    -- r direction
    have hrmin : IsLocalMin (fun x => U m K x θ0) r0 := by
      filter_upwards [Icc_mem_nhds hr0pos hr0lt] with x hx
      exact hminv x θ0 hx.1 hx.2
    have hev : ∀ᶠ x in nhds r0, HasDerivAt (fun y => U m K y θ0) (Ur1 m K x θ0) x := by
      filter_upwards [Icc_mem_nhds hr0pos hr0lt] with x hx
      exact hasDerivAt_Ur m K (hsq x hx.1 (le_trans hx.2 le_rfl)) θ0
    have hf2 : 0 ≤ Ur2 m K r0 θ0 := second_deriv_nonneg hev (hasDerivAt_Ur1 m K hr0sq θ0) hrmin
    have hf1 : Ur1 m K r0 θ0 = 0 := hrmin.hasDerivAt_eq_zero (hasDerivAt_Ur m K hr0sq θ0)
    have hpde := pde_U (m := m) K hr0sq θ0
    rw [hf1] at hpde
    have hin : 0 ≤ r0 ^ 2 * Ur2 m K r0 θ0 + r0 * 0 + Uθ2 m K r0 θ0 := by
      have := mul_nonneg (sq_nonneg r0) hf2; linarith
    have hL : 0 ≤ (1 - r0 ^ 2) ^ 2 * (r0 ^ 2 * Ur2 m K r0 θ0 + r0 * 0 + Uθ2 m K r0 θ0) :=
      mul_nonneg (sq_nonneg _) hin
    have hm' : (0 : ℝ) < 4 * m * (m + 1) * r0 ^ 2 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      positivity
    have hR : 4 * m * (m + 1) * r0 ^ 2 * U m K r0 θ0 < 0 := mul_neg_of_pos_of_neg hm' hneg
    linarith
  intro r θ h0 h1
  exact le_trans hkey (hminv r θ h0 h1)

/-! ## Part 5: boundary data = Fejér kernel, centre value, the Fejér positivity, Theorem A. -/

lemma Pd_eq {m d : ℕ} (hd : d ≤ m) (r : ℝ) : Pd m d r = coef (m + 1) d (r ^ 2) * r ^ d := by
  unfold Pd mono acoef coef
  rw [show m + 1 - d = m - d + 1 by omega, Finset.sum_mul]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.mem_range] at hp
  rw [show m - d + 1 - 1 - p = m - (p + d) by omega, show m + 1 - 1 = m by omega,
    show d + (m - (p + d)) = m - p by omega, show m - d - (m - (p + d)) = p by omega,
    Nat.choose_symm (by omega : p + d ≤ m), Nat.choose_symm (by omega : p ≤ m)]
  rw [show 2 * p + d = 2 * p + d by rfl, pow_add, pow_mul]
  ring

lemma Pd_pos {m d : ℕ} (hd : d ≤ m) {r : ℝ} (hr : 0 < r) : 0 < Pd m d r := by
  rw [Pd_eq hd]
  exact mul_pos (coef_pos (by omega) (sq_nonneg r)) (pow_pos hr d)

lemma dd_le {m p q : ℕ} (hp : p < m + 1) (hq : q < m + 1) : dd p q ≤ m := by unfold dd; omega

/-- `Σ_{p,q<N} cos(|p-q| θ) = |Σ_p e^{ipθ}|² ≥ 0`. -/
lemma fejer_sq (N : ℕ) (θ : ℝ) :
    0 ≤ ∑ p ∈ range N, ∑ q ∈ range N, Real.cos ((dd p q : ℝ) * θ) := by
  have h : ∀ p q : ℕ, Real.cos ((dd p q : ℝ) * θ) =
      Real.cos ((p : ℝ) * θ) * Real.cos ((q : ℝ) * θ) + Real.sin ((p : ℝ) * θ) * Real.sin ((q : ℝ) * θ) := by
    intro p q
    rw [← Real.cos_sub]
    rcases le_total q p with hqp | hpq
    · have : (dd p q : ℝ) = (p : ℝ) - q := by
        unfold dd; rw [Nat.sub_eq_zero_of_le hqp, add_zero, Nat.cast_sub hqp]
      rw [this]; ring_nf
    · have : (dd p q : ℝ) = (q : ℝ) - p := by
        unfold dd; rw [Nat.sub_eq_zero_of_le hpq, zero_add, Nat.cast_sub hpq]
      rw [this, ← Real.cos_neg]; ring_nf
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

end WDB234A

/-! wDB 7 Dec: mo-234062, theorem "all but one concyclic ⇒ all concyclic" (new special case for every N).
If `N - 1` of the points have the same squared modulus `s`, the hypothesis forces the last one to have
squared modulus `s` as well. Key: a POSITIVE Newton recursion for the other points' elementary symmetric
functions, `k T_k = Σ_{i<k} T_i c_{k-i}`. -/

open Finset

namespace WDB234O

/-- Radial weight of the `k`-th moment (as in mo-234062's `moment`, at squared modulus `ρ`). -/
noncomputable def coef (N k : ℕ) (ρ : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (N - k), ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * ρ ^ (N - 1 - k - q)

lemma coef_pos {N k : ℕ} (hk : k < N) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < coef N k ρ := by
  unfold coef
  apply Finset.sum_pos'
  · intro q _; positivity
  · refine ⟨N - 1 - k, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · have h1 : N - 1 - k - (N - 1 - k) = 0 := by omega
      have h2 : k + (N - 1 - k) = N - 1 := by omega
      rw [h1, h2, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
      exact_mod_cast Nat.choose_pos (by omega)

lemma coef_mono {N k : ℕ} {ρ σ : ℝ} (hσ : 0 ≤ σ) (h : σ ≤ ρ) : coef N k σ ≤ coef N k ρ := by
  unfold coef
  refine Finset.sum_le_sum (fun q _ => ?_)
  have : σ ^ (N - 1 - k - q) ≤ ρ ^ (N - 1 - k - q) := pow_le_pow_left₀ hσ h _
  have hc : (0 : ℝ) ≤ ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left this hc

/-- The positive Newton recursion `T 0 = 1`, `(k+1) T (k+1) = Σ_{i ≤ k} T i * c (k+1-i)`. -/
noncomputable def T (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (∑ i : Fin (k + 1), T c i * c (k + 1 - i)) / (k + 1)

lemma eval_esymm' {σ : Type*} [Fintype σ] (b : σ → ℂ) (k : ℕ) :
    MvPolynomial.eval b (MvPolynomial.esymm σ ℂ k) =
      ∑ t ∈ (Finset.univ : Finset σ).powersetCard k, ∏ j ∈ t, b j := by
  rw [MvPolynomial.esymm, map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [map_prod]; simp [MvPolynomial.eval_X]

lemma eval_psum' {σ : Type*} [Fintype σ] (b : σ → ℂ) (n : ℕ) :
    MvPolynomial.eval b (MvPolynomial.psum σ ℂ n) = ∑ j, b j ^ n := by
  simp [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X]

def moment {R : Type*} [CommSemiring R] {N : ℕ} (a r : Fin N → R) (k : ℕ) : R :=
  ∑ j : Fin N, ∑ q ∈ Finset.range (N - k),
    ((N - 1).choose q : R) * ((N - 1).choose (k + q) : R) * r j ^ (N - 1 - k - q) * a j ^ k

lemma moment_eq {N : ℕ} (a : Fin N → ℂ) (k : ℕ) :
    moment a (fun j => (Complex.normSq (a j) : ℂ)) k =
      ∑ j : Fin N, (coef N k (Complex.normSq (a j)) : ℂ) * a j ^ k := by
  unfold moment coef
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  push_cast; ring

end WDB234O

/-! wDB 7 Dec: mo-234062, "all but TWO on the max circle ⇒ impossible unless all on it" (TWO-OFF), every `N ≥ 3`.
If all points except `a j1`, `a j2` have squared modulus `s`, and `normSq (a j2) ≤ normSq (a j1) < s`, the
hypothesis is contradictory. Proof: Newton for the ring (`e_k = (-1)^k TC_k(q)`, `q_k = c1_k u^k + c2_k v^k`,
`u = a j1`, `v = a j2`), `e_m = 0` (ring has `m - 1` points), and the shifted sequence `G_k = TC_k - u TC_{k-1}`
obeys the Newton recursion with weights `ζ_i = q_i - u^i`, `‖ζ_i‖ ≤ ‖u‖^i`, hence `‖G_k‖ ≤ ‖u‖^k`; at `k = m`:
`‖u‖ ‖TC_{m-1}‖ ≤ ‖u‖^m`, while `‖TC_{m-1}‖² = s^{m-1}`. -/

open Finset

namespace WDB234T

/-- Radial weight of the `k`-th moment (as in mo-234062's `moment`, at squared modulus `ρ`). -/
noncomputable def coef (N k : ℕ) (ρ : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (N - k), ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * ρ ^ (N - 1 - k - q)

lemma coef_pos {N k : ℕ} (hk : k < N) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < coef N k ρ := by
  unfold coef
  apply Finset.sum_pos'
  · intro q _; positivity
  · refine ⟨N - 1 - k, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · have h1 : N - 1 - k - (N - 1 - k) = 0 := by omega
      have h2 : k + (N - 1 - k) = N - 1 := by omega
      rw [h1, h2, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
      exact_mod_cast Nat.choose_pos (by omega)

lemma coef_mono {N k : ℕ} {ρ σ : ℝ} (hσ : 0 ≤ σ) (h : σ ≤ ρ) : coef N k σ ≤ coef N k ρ := by
  unfold coef
  refine Finset.sum_le_sum (fun q _ => ?_)
  have : σ ^ (N - 1 - k - q) ≤ ρ ^ (N - 1 - k - q) := pow_le_pow_left₀ hσ h _
  have hc : (0 : ℝ) ≤ ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left this hc

/-- Complex Newton recursion `TC 0 = 1`, `(k+1) TC (k+1) = Σ_{i ≤ k} TC i * q (k+1-i)`. -/
noncomputable def TC (q : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => (∑ i : Fin (k + 1), TC q i * q (k + 1 - i)) / (k + 1)

lemma TC_zero (q : ℕ → ℂ) : TC q 0 = 1 := by rw [TC]

lemma TC_succ (q : ℕ → ℂ) (k : ℕ) :
    ((k : ℂ) + 1) * TC q (k + 1) = ∑ i ∈ range (k + 1), TC q i * q (k + 1 - i) := by
  rw [TC, ← Fin.sum_univ_eq_sum_range (fun i => TC q i * q (k + 1 - i))]
  have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

lemma TC_rec (q : ℕ → ℂ) (k : ℕ) :
    (k : ℂ) * TC q k = ∑ i ∈ range k, TC q i * q (k - i) := by
  rcases k with _ | k
  · simp
  · push_cast; exact TC_succ q k

/-- Shifted sequence `G 0 = 1`, `G (k+1) = TC (k+1) - u * TC k` (coefficients of `(1 - u t) · Σ TC_k t^k`). -/
noncomputable def G (q : ℕ → ℂ) (u : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => TC q (k + 1) - u * TC q k

lemma G_tele (q : ℕ → ℂ) (u : ℂ) : ∀ k, ∑ i ∈ range (k + 1), G q u i * u ^ (k - i) = TC q k := by
  intro k
  induction k with
  | zero => simp [G, TC_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ range (k + 1), G q u i * u ^ (k + 1 - i) =
        u * ∑ i ∈ range (k + 1), G q u i * u ^ (k - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have : k + 1 - i = (k - i) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [h1, ih, Nat.sub_self, pow_zero, mul_one]
    simp only [G]
    ring

lemma G_A (q : ℕ → ℂ) (u : ℂ) (k : ℕ) :
    ∑ i ∈ range (k + 1), G q u i * q (k + 1 - i) =
      ∑ i ∈ range (k + 1), TC q i * q (k + 1 - i) - u * ∑ i ∈ range k, TC q i * q (k - i) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => TC q i * q (k + 1 - i)), Finset.mul_sum]
  have h : ∀ i ∈ range k, G q u (i + 1) * q (k + 1 - (i + 1)) =
      TC q (i + 1) * q (k + 1 - (i + 1)) - u * (TC q i * q (k - i)) := by
    intro i _
    have : k + 1 - (i + 1) = k - i := by omega
    rw [this]; simp only [G]; ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]
  simp only [G, TC_zero]
  ring

lemma G_succ (q : ℕ → ℂ) (u : ℂ) (k : ℕ) :
    ((k : ℂ) + 1) * G q u (k + 1) =
      ∑ i ∈ range (k + 1), G q u i * (q (k + 1 - i) - u ^ (k + 1 - i)) := by
  have hB : ∑ i ∈ range (k + 1), G q u i * u ^ (k + 1 - i) = u * TC q k := by
    rw [← G_tele q u k, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have : k + 1 - i = (k - i) + 1 := by omega
    rw [this, pow_succ]; ring
  have hsplit : ∑ i ∈ range (k + 1), G q u i * (q (k + 1 - i) - u ^ (k + 1 - i)) =
      ∑ i ∈ range (k + 1), G q u i * q (k + 1 - i) - ∑ i ∈ range (k + 1), G q u i * u ^ (k + 1 - i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [hsplit, hB, G_A, ← TC_succ q k, ← TC_rec q k]
  simp only [G]
  ring

lemma eval_esymm' {σ : Type*} [Fintype σ] (b : σ → ℂ) (k : ℕ) :
    MvPolynomial.eval b (MvPolynomial.esymm σ ℂ k) =
      ∑ t ∈ (Finset.univ : Finset σ).powersetCard k, ∏ j ∈ t, b j := by
  rw [MvPolynomial.esymm, map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [map_prod]; simp [MvPolynomial.eval_X]

lemma eval_psum' {σ : Type*} [Fintype σ] (b : σ → ℂ) (n : ℕ) :
    MvPolynomial.eval b (MvPolynomial.psum σ ℂ n) = ∑ j, b j ^ n := by
  simp [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X]

/-- Newton with power sums `p_k = -q_k`: the elementary symmetric functions are `(-1)^k TC_k(q)`. -/
lemma esymm_eqC {σ : Type*} [Fintype σ] [DecidableEq σ] (b : σ → ℂ) (q : ℕ → ℂ) (m : ℕ)
    (hp : ∀ k, 1 ≤ k → k ≤ m → ∑ j, b j ^ k = -q k) :
    ∀ k, k ≤ m → MvPolynomial.eval b (MvPolynomial.esymm σ ℂ k) = (-1) ^ k * TC q k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | k
    · simp [MvPolynomial.esymm_zero, TC_zero]
    · have hN := congrArg (MvPolynomial.eval b) (MvPolynomial.mul_esymm_eq_sum σ ℂ (k + 1))
      simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast] at hN
      have hsum : ∑ x ∈ antidiagonal (k + 1) with x.1 < k + 1,
          (-1 : ℂ) ^ x.1 * MvPolynomial.eval b (MvPolynomial.esymm σ ℂ x.1) *
            MvPolynomial.eval b (MvPolynomial.psum σ ℂ x.2) =
          ∑ i ∈ range (k + 1), (-1 : ℂ) ^ i * ((-1) ^ i * TC q i) * (-q (k + 1 - i)) := by
        rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
        have hlast : (if (k + 1, k + 1 - (k + 1)).1 < k + 1 then (-1 : ℂ) ^ (k + 1, k + 1 - (k + 1)).1 *
            MvPolynomial.eval b (MvPolynomial.esymm σ ℂ (k + 1, k + 1 - (k + 1)).1) *
            MvPolynomial.eval b (MvPolynomial.psum σ ℂ (k + 1, k + 1 - (k + 1)).2) else 0) = 0 := by
          simp
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        dsimp only
        rw [if_pos hi, ih i (by omega) (by omega), eval_psum', hp (k + 1 - i) (by omega) (by omega)]
      rw [hsum] at hN
      have hterm : ∀ i ∈ range (k + 1), (-1 : ℂ) ^ i * ((-1) ^ i * TC q i) * (-q (k + 1 - i)) =
          -(TC q i * q (k + 1 - i)) := by
        intro i _
        have hsq : ((-1 : ℂ) ^ i) * ((-1 : ℂ) ^ i) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
        linear_combination (-(TC q i * q (k + 1 - i))) * hsq
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← TC_succ q k] at hN
      have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
      apply mul_left_cancel₀ hk0
      rw [hN]
      push_cast
      ring

/-- The statement's `moment` (copied from statements/mo-234062.lean). -/
def moment {R : Type*} [CommSemiring R] {N : ℕ} (a r : Fin N → R) (k : ℕ) : R :=
  ∑ j : Fin N, ∑ q ∈ Finset.range (N - k),
    ((N - 1).choose q : R) * ((N - 1).choose (k + q) : R) * r j ^ (N - 1 - k - q) * a j ^ k

lemma moment_eq {N : ℕ} (a : Fin N → ℂ) (k : ℕ) :
    moment a (fun j => (Complex.normSq (a j) : ℂ)) k =
      ∑ j : Fin N, (coef N k (Complex.normSq (a j)) : ℂ) * a j ^ k := by
  unfold moment coef
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  push_cast; ring

end WDB234T

namespace WDB234W

open Finset

end WDB234W

/-! wDB 7 Dec: mo-234062 ring-identity CERTIFICATES (general Π-certificate `pi_cert`) and the DOMINANT-POINT
theorem `dominant_off` (generalises TWO-OFF to any number of points strictly inside the max circle).
Ring identity: for `R = {j : |a_j|² = s}` (`n` points) the power sums of `R` are `-q_k`,
`q_k = Σ_{j ∉ R} (coef_k(|a_j|²)/coef_k(s)) a_j^k`, so `e_k(R) = (-1)^k TC_k(q)` (Newton), `TC_k = 0` for
`n < k ≤ N - 1`, `|TC_n|² = s^n`. Multiplying by `∏_{γ ∈ l}(1 - γ t)` (shifted weights `q_i - Σ γ^i`) moves the top
coefficient to index `n + |l|`; the triangle inequality bounds it by the positive Newton recursion `TR`. -/
open Finset

namespace WDB234D

/-- Radial weight of the `k`-th moment (as in mo-234062's `moment`, at squared modulus `ρ`). -/
noncomputable def coef (N k : ℕ) (ρ : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (N - k), ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * ρ ^ (N - 1 - k - q)

lemma coef_pos {N k : ℕ} (hk : k < N) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < coef N k ρ := by
  unfold coef
  apply Finset.sum_pos'
  · intro q _; positivity
  · refine ⟨N - 1 - k, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · have h1 : N - 1 - k - (N - 1 - k) = 0 := by omega
      have h2 : k + (N - 1 - k) = N - 1 := by omega
      rw [h1, h2, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
      exact_mod_cast Nat.choose_pos (by omega)

lemma coef_mono {N k : ℕ} {ρ σ : ℝ} (hσ : 0 ≤ σ) (h : σ ≤ ρ) : coef N k σ ≤ coef N k ρ := by
  unfold coef
  refine Finset.sum_le_sum (fun q _ => ?_)
  have : σ ^ (N - 1 - k - q) ≤ ρ ^ (N - 1 - k - q) := pow_le_pow_left₀ hσ h _
  have hc : (0 : ℝ) ≤ ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left this hc

/-- Complex Newton recursion `TC 0 = 1`, `(k+1) TC (k+1) = Σ_{i ≤ k} TC i * q (k+1-i)`. -/
noncomputable def TC (q : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => (∑ i : Fin (k + 1), TC q i * q (k + 1 - i)) / (k + 1)

lemma TC_zero (q : ℕ → ℂ) : TC q 0 = 1 := by rw [TC]

lemma TC_succ (q : ℕ → ℂ) (k : ℕ) :
    ((k : ℂ) + 1) * TC q (k + 1) = ∑ i ∈ range (k + 1), TC q i * q (k + 1 - i) := by
  rw [TC, ← Fin.sum_univ_eq_sum_range (fun i => TC q i * q (k + 1 - i))]
  have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

lemma TC_rec (q : ℕ → ℂ) (k : ℕ) :
    (k : ℂ) * TC q k = ∑ i ∈ range k, TC q i * q (k - i) := by
  rcases k with _ | k
  · simp
  · push_cast; exact TC_succ q k

noncomputable def G (q : ℕ → ℂ) (u : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => TC q (k + 1) - u * TC q k

lemma G_tele (q : ℕ → ℂ) (u : ℂ) : ∀ k, ∑ i ∈ range (k + 1), G q u i * u ^ (k - i) = TC q k := by
  intro k
  induction k with
  | zero => simp [G, TC_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ range (k + 1), G q u i * u ^ (k + 1 - i) =
        u * ∑ i ∈ range (k + 1), G q u i * u ^ (k - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have : k + 1 - i = (k - i) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [h1, ih, Nat.sub_self, pow_zero, mul_one]
    simp only [G]
    ring

lemma G_A (q : ℕ → ℂ) (u : ℂ) (k : ℕ) :
    ∑ i ∈ range (k + 1), G q u i * q (k + 1 - i) =
      ∑ i ∈ range (k + 1), TC q i * q (k + 1 - i) - u * ∑ i ∈ range k, TC q i * q (k - i) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => TC q i * q (k + 1 - i)), Finset.mul_sum]
  have h : ∀ i ∈ range k, G q u (i + 1) * q (k + 1 - (i + 1)) =
      TC q (i + 1) * q (k + 1 - (i + 1)) - u * (TC q i * q (k - i)) := by
    intro i _
    have : k + 1 - (i + 1) = k - i := by omega
    rw [this]; simp only [G]; ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]
  simp only [G, TC_zero]
  ring

lemma G_succ (q : ℕ → ℂ) (u : ℂ) (k : ℕ) :
    ((k : ℂ) + 1) * G q u (k + 1) =
      ∑ i ∈ range (k + 1), G q u i * (q (k + 1 - i) - u ^ (k + 1 - i)) := by
  have hB : ∑ i ∈ range (k + 1), G q u i * u ^ (k + 1 - i) = u * TC q k := by
    rw [← G_tele q u k, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have : k + 1 - i = (k - i) + 1 := by omega
    rw [this, pow_succ]; ring
  have hsplit : ∑ i ∈ range (k + 1), G q u i * (q (k + 1 - i) - u ^ (k + 1 - i)) =
      ∑ i ∈ range (k + 1), G q u i * q (k + 1 - i) - ∑ i ∈ range (k + 1), G q u i * u ^ (k + 1 - i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [hsplit, hB, G_A, ← TC_succ q k, ← TC_rec q k]
  simp only [G]
  ring

lemma eval_esymm' {σ : Type*} [Fintype σ] (b : σ → ℂ) (k : ℕ) :
    MvPolynomial.eval b (MvPolynomial.esymm σ ℂ k) =
      ∑ t ∈ (Finset.univ : Finset σ).powersetCard k, ∏ j ∈ t, b j := by
  rw [MvPolynomial.esymm, map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [map_prod]; simp [MvPolynomial.eval_X]

lemma eval_psum' {σ : Type*} [Fintype σ] (b : σ → ℂ) (n : ℕ) :
    MvPolynomial.eval b (MvPolynomial.psum σ ℂ n) = ∑ j, b j ^ n := by
  simp [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X]

/-- Newton with power sums `p_k = -q_k`: the elementary symmetric functions are `(-1)^k TC_k(q)`. -/
lemma esymm_eqC {σ : Type*} [Fintype σ] [DecidableEq σ] (b : σ → ℂ) (q : ℕ → ℂ) (m : ℕ)
    (hp : ∀ k, 1 ≤ k → k ≤ m → ∑ j, b j ^ k = -q k) :
    ∀ k, k ≤ m → MvPolynomial.eval b (MvPolynomial.esymm σ ℂ k) = (-1) ^ k * TC q k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | k
    · simp [MvPolynomial.esymm_zero, TC_zero]
    · have hN := congrArg (MvPolynomial.eval b) (MvPolynomial.mul_esymm_eq_sum σ ℂ (k + 1))
      simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast] at hN
      have hsum : ∑ x ∈ antidiagonal (k + 1) with x.1 < k + 1,
          (-1 : ℂ) ^ x.1 * MvPolynomial.eval b (MvPolynomial.esymm σ ℂ x.1) *
            MvPolynomial.eval b (MvPolynomial.psum σ ℂ x.2) =
          ∑ i ∈ range (k + 1), (-1 : ℂ) ^ i * ((-1) ^ i * TC q i) * (-q (k + 1 - i)) := by
        rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
        have hlast : (if (k + 1, k + 1 - (k + 1)).1 < k + 1 then (-1 : ℂ) ^ (k + 1, k + 1 - (k + 1)).1 *
            MvPolynomial.eval b (MvPolynomial.esymm σ ℂ (k + 1, k + 1 - (k + 1)).1) *
            MvPolynomial.eval b (MvPolynomial.psum σ ℂ (k + 1, k + 1 - (k + 1)).2) else 0) = 0 := by
          simp
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        dsimp only
        rw [if_pos hi, ih i (by omega) (by omega), eval_psum', hp (k + 1 - i) (by omega) (by omega)]
      rw [hsum] at hN
      have hterm : ∀ i ∈ range (k + 1), (-1 : ℂ) ^ i * ((-1) ^ i * TC q i) * (-q (k + 1 - i)) =
          -(TC q i * q (k + 1 - i)) := by
        intro i _
        have hsq : ((-1 : ℂ) ^ i) * ((-1 : ℂ) ^ i) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
        linear_combination (-(TC q i * q (k + 1 - i))) * hsq
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← TC_succ q k] at hN
      have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
      apply mul_left_cancel₀ hk0
      rw [hN]
      push_cast
      ring

/-- The statement's `moment` (copied from statements/mo-234062.lean). -/
def moment {R : Type*} [CommSemiring R] {N : ℕ} (a r : Fin N → R) (k : ℕ) : R :=
  ∑ j : Fin N, ∑ q ∈ Finset.range (N - k),
    ((N - 1).choose q : R) * ((N - 1).choose (k + q) : R) * r j ^ (N - 1 - k - q) * a j ^ k

lemma moment_eq {N : ℕ} (a : Fin N → ℂ) (k : ℕ) :
    moment a (fun j => (Complex.normSq (a j) : ℂ)) k =
      ∑ j : Fin N, (coef N k (Complex.normSq (a j)) : ℂ) * a j ^ k := by
  unfold moment coef
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  push_cast; ring

end WDB234D

/-! wDB 7 Dec (run 4): SECTOR THEOREM. Sector condition `cos φ · ‖z‖ ≤ Re z` is closed under sums (triangle inequality)
and under products (angles add); so if every weight `ζ_i` lies in the sector of half-angle `i α`, the Newton coefficient
`TC_K(ζ)` lies in the sector of half-angle `K α` and has positive real part when `K α < π/2`. With the ring identity
(`TC_{n+1}(q) = 0` for a common-modulus set of `n` points and at least two other points) this refutes every configuration
whose points off one centred circle lie in a sector of half-angle `< π / (2(n+1))`. -/

namespace WDB234D

end WDB234D

/-! wDB 7 Dec (run 4): FEJÉR-OUT — Theorem A beyond the unit disk. Palindromic weights
`coef_d(ss) = ss^(m-d) coef_d(1/ss)` give `S_N(ss; ρ; w) = ss^(-m) S_N(1/ss; ρ; w/ss)`, so Fejér positivity at the
max point `j0` with `|a_{j0}|² = ss ≥ 1` holds for every point with `|a_j|² ≤ 1/ss`; points on the max circle pass the
plain Fejér test. Hence: max point outside the unit circle and every other point either on the max circle or in
`|a_j|² ≤ 1/|a_{j0}|²` ⇒ all moduli equal ⇒ (S2) the conclusion. -/

namespace WDB234X

open Finset WDB234A

lemma coef_palin {N k : ℕ} (hk : k < N) {ss : ℝ} (hss : 0 < ss) :
    coef N k ss = ss ^ (N - 1 - k) * coef N k (1 / ss) := by
  unfold coef
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [Finset.mem_range] at hq
  have h1 : N - 1 - k - (N - k - 1 - q) = q := by omega
  have h2 : k + (N - k - 1 - q) = N - 1 - q := by omega
  rw [h1, h2]
  have hc1 : (N - 1).choose (N - k - 1 - q) = (N - 1).choose (k + q) := by
    rw [show N - k - 1 - q = (N - 1) - (k + q) by omega]; exact Nat.choose_symm (by omega)
  have hc2 : (N - 1).choose (N - 1 - q) = (N - 1).choose q := Nat.choose_symm (by omega)
  rw [hc1, hc2]
  have hpow : ss ^ (N - 1 - k) * (1 / ss) ^ (N - 1 - k - q) = ss ^ q := by
    have hsplit : ss ^ (N - 1 - k) = ss ^ q * ss ^ (N - 1 - k - q) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hss.ne'), mul_one]
  rw [← hpow]
  ring

end WDB234X

/-! wDB 7 Dec (run 5): DIAG-1 FEJÉR CERTIFICATE (phase-aware, any number of moduli, any reference point).
With `S` the Fejér test quantity of Theorem A, put `Wd_j = S_j − N·Q_0(s_j)/Q_0(s0) + N` (the Fejér test of the
Toeplitz matrix `Toep(1, λ_1, …, λ_m)` with diagonal normalised to 1). The hypothesis gives `Σ_j Wd_j = N²` and
`Wd_{j0} = N²`, so `Σ_{j ≠ j0} Wd_j = 0`; points on the circle of `j0` have `Wd_j = S_j ≥ 0` (Fejér square).
Hence: if every point off the circle of `j0` has `Wd_j > 0`, there is no such point. (Numerically `Wd > 0` holds for
every modulus pair `s_j < s0` and every phase when `N ≤ 16`, so for `N ≤ 16` this reduces S3 to an explicit
three-variable trigonometric inequality; it fails for `N ≥ 21` at large radius.) -/

namespace WDB234Y

open Finset WDB234A

/-- Diagonal-1 Fejér quantity `Wd = S − N·Q_0(ρ)/Q_0(ss) + N`. -/
noncomputable def Wd (N : ℕ) (ss ρ : ℝ) (w : ℂ) : ℝ :=
  S N ss ρ w - (N : ℝ) * (coef N 0 ρ / coef N 0 ss) + N

end WDB234Y

/-! wDB 7 Dec (run 5): single-sum form of the diag-1 Fejér quantity (interface for certificate proofs of (W)). -/

namespace WDB234Y

open Finset WDB234A

/-- Double sum over `|p − q|` = diagonal + twice the off-diagonal counts `N − k`. -/
lemma sum_dd (g : ℕ → ℝ) (N : ℕ) :
    ∑ p ∈ range N, ∑ q ∈ range N, g (dd p q) =
      (N : ℝ) * g 0 + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * g k := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hrow : ∑ q ∈ range (n + 1), g (dd n q) = g 0 + ∑ k ∈ Ico 1 (n + 1), g k := by
      rw [sum_range_succ]
      have h1 : dd n n = 0 := by simp [dd]
      rw [h1, add_comm]
      congr 1
      rw [← sum_range_reflect]
      rw [sum_Ico_eq_sum_range]
      refine sum_congr (by simp) (fun q hq => ?_)
      rw [mem_range] at hq
      congr 1; simp only [dd]; omega
    have hcol : ∀ p ∈ range n, g (dd p n) = g (n - p) := by
      intro p hp; rw [mem_range] at hp; congr 1; simp only [dd]; omega
    have hsplit : ∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), g (dd p q) =
        ∑ p ∈ range n, ∑ q ∈ range n, g (dd p q) + ∑ p ∈ range n, g (dd p n) +
          ∑ q ∈ range (n + 1), g (dd n q) := by
      rw [sum_range_succ]
      congr 1
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun p _ => ?_)
      rw [sum_range_succ]
    have hcolsum : ∑ p ∈ range n, g (dd p n) = ∑ k ∈ Ico 1 (n + 1), g k := by
      rw [sum_congr rfl hcol, ← sum_range_reflect, sum_Ico_eq_sum_range]
      refine sum_congr (by simp) (fun q hq => ?_)
      rw [mem_range] at hq
      congr 1; omega
    rw [hsplit, ih, hcolsum, hrow]
    have hIco : ∑ k ∈ Ico 1 (n + 1), ((↑(n + 1) : ℝ) - k) * g k =
        ∑ k ∈ Ico 1 (n + 1), (((n : ℝ) - k) * g k + g k) := by
      refine sum_congr rfl (fun k _ => ?_); push_cast; ring
    rw [hIco, sum_add_distrib]
    have htop : ∑ k ∈ Ico 1 (n + 1), ((n : ℝ) - k) * g k = ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * g k := by
      by_cases hn : n = 0
      · subst hn; simp
      · rw [sum_Ico_succ_top (by omega : 1 ≤ n)]; simp
    rw [htop]
    push_cast
    ring

/-- **Single-sum form**: `Wd N ss ρ w = N + 2 Σ_{k=1}^{N−1} (N−k)·Q_k(ρ) Re(w^k) / (Q_k(ss) ss^k)`. With `|w|² = ρ·ss` and
`w = |w| e^{iθ}` the summand is `(N−k) λ_k cos(kθ)`, `λ_k = (ρ/ss)^{k/2} Q_k(ρ)/Q_k(ss)`: this is the inequality (W). -/
lemma Wd_eq (N : ℕ) (ss ρ : ℝ) (w : ℂ) :
    Wd N ss ρ w = N + 2 * ∑ k ∈ Ico 1 N,
      ((N : ℝ) - k) * (coef N k ρ * (w ^ k).re / (coef N k ss * ss ^ k)) := by
  have h := sum_dd (fun d => coef N d ρ * (w ^ d).re / (coef N d ss * ss ^ d)) N
  beta_reduce at h
  unfold Wd S
  rw [h]
  simp only [pow_zero, Complex.one_re, mul_one]
  ring

/-- Polar form of the real part of a power. -/
lemma re_pow_polar (w : ℂ) (k : ℕ) : (w ^ k).re = ‖w‖ ^ k * Real.cos (k * Complex.arg w) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
  rw [show (k : ℂ) * (↑(Complex.arg w) * Complex.I) = ↑((k : ℝ) * Complex.arg w) * Complex.I by push_cast; ring]
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma pin_zero {N : ℕ} (hN : 2 ≤ N) (a : Fin N → ℂ) (i : Fin N)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0)
    (hpos : 0 < Complex.normSq (a i)) :
    ∑ j ∈ univ.erase i, Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) = 0 := by
  classical
  set ss := Complex.normSq (a i) with hss
  have hsum := sum_S a i ss hyp
  have hc0 : 0 < coef N 0 ss := coef_pos (by omega) hpos.le
  set F : Fin N → ℝ := fun j => Wd N ss (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) with hF
  have hWsum : ∑ j, F j = (N : ℝ) ^ 2 := by
    simp only [hF, Wd]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hself : F i = (N : ℝ) ^ 2 := by
    simp only [hF, Wd]
    rw [Complex.mul_conj, S_self hpos, div_self hc0.ne']
    ring
  have h := Finset.add_sum_erase univ F (Finset.mem_univ i)
  rw [hWsum, hself] at h
  linarith

/-- Fejér positivity in single-sum form: `0 ≤ N + 2 Σ_{k=1}^{N−1} (N−k) cos(kθ)` (= |Σ_{p<N} e^{ipθ}|²). -/
lemma fejer_cos_nonneg (N : ℕ) (θ : ℝ) :
    0 ≤ (N : ℝ) + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) := by
  have h := sum_dd (fun d => Real.cos ((d : ℝ) * θ)) N
  beta_reduce at h
  have h0 := fejer_sq N θ
  rw [h] at h0
  simpa using h0

end WDB234Y

namespace WDB234M

open Finset

end WDB234M

/-! wDB run 8 (8 Dec): dossier R8.1/R8.3 local rigidity — LAYER 1: the weighted pin sum `T = Σ_i c_i R_i` in pair form
(`T_pair_zero`), and the elementary pair inequalities used by the proof (window facts, optimal pairwise angle step,
cubic identity, Laplacian/Gershgorin bound). -/
namespace WDB234LR

open Finset Real WDB234A WDB234Y

/-- `φ_k(s) = √s^k · Q_k(s)` (`Q_k = coef N k`, palindromic form). -/
noncomputable def phi (N k : ℕ) (s : ℝ) : ℝ := Real.sqrt s ^ k * coef N k s

lemma phi_pos {N k : ℕ} (hk : k < N) {s : ℝ} (hs : 0 < s) : 0 < phi N k s := by
  unfold phi
  have h1 := coef_pos hk hs.le
  have h2 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  positivity

/-- Weighted pin sum: for every weight vector `c`, `Σ_i c_i R_i = 0`. -/
lemma wpin_zero {N : ℕ} (hN : 2 ≤ N) (a : Fin N → ℂ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0)
    (hpos : ∀ i, 0 < Complex.normSq (a i)) (c : Fin N → ℝ) :
    ∑ i, c i * ∑ j ∈ univ.erase i,
      Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) = 0 :=
  Finset.sum_eq_zero (fun i _ => by rw [pin_zero hN a i hyp (hpos i), mul_zero])

lemma sum_erase_eq {N : ℕ} (G : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, G i j = ∑ i, ∑ j, G i j - ∑ i, G i i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]

/-- Symmetrisation of an off-diagonal double sum. -/
lemma pair_symm {N : ℕ} (F : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, F i j = ∑ i, ∑ j ∈ univ.erase i, (F i j + F j i) / 2 := by
  have h1 := sum_erase_eq F
  have h2 := sum_erase_eq (fun i j => (F i j + F j i) / 2)
  rw [h1, h2]
  have hc : ∑ i, ∑ j, F j i = ∑ i, ∑ j, F i j := Finset.sum_comm
  have e : ∑ i, ∑ j, (F i j + F j i) / 2 = (∑ i, ∑ j, F i j + ∑ i, ∑ j, F j i) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  have d : ∑ i, (F i i + F i i) / 2 = ∑ i, F i i := Finset.sum_congr rfl (fun i _ => by ring)
  rw [e, hc, d]
  ring

/-- `Wd` in `φ`-ratio form: `Wd = N + 2 Σ_k (N−k) (φ_k(ρ)/φ_k(ss)) cos(k arg w)` when `|w|² = ss ρ`. -/
lemma Wd_phi (N : ℕ) {ss ρ : ℝ} (hss : 0 < ss) (hρ : 0 < ρ) (w : ℂ) (hw : Complex.normSq w = ss * ρ) :
    Wd N ss ρ w = N + 2 * ∑ k ∈ Ico 1 N,
      ((N : ℝ) - k) * (phi N k ρ / phi N k ss * Real.cos (k * Complex.arg w)) := by
  rw [Wd_eq]
  refine congrArg (fun z => (N : ℝ) + 2 * z) (Finset.sum_congr rfl (fun k hk => ?_))
  have hkN : k < N := (Finset.mem_Ico.mp hk).2
  have hc := coef_pos hkN hss.le
  have hs0 : 0 < Real.sqrt ss := Real.sqrt_pos.mpr hss
  have hnorm : ‖w‖ = Real.sqrt ss * Real.sqrt ρ := by
    rw [← Real.sqrt_mul hss.le, ← hw, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hsq : ss ^ k = Real.sqrt ss ^ k * Real.sqrt ss ^ k := by
    rw [← mul_pow, Real.mul_self_sqrt hss.le]
  rw [re_pow_polar, hnorm, hsq, mul_pow]
  unfold phi
  have h1 : Real.sqrt ss ^ k ≠ 0 := pow_ne_zero _ hs0.ne'
  have h2 : coef N k ss ≠ 0 := hc.ne'
  field_simp

lemma cos_arg_conj (w : ℂ) (k : ℕ) :
    Real.cos (k * Complex.arg ((starRingEnd ℂ) w)) = Real.cos (k * Complex.arg w) := by
  rw [Complex.arg_conj]
  split_ifs with h
  · rw [h]
  · rw [mul_neg, Real.cos_neg]

noncomputable def hk {N : ℕ} (a : Fin N → ℂ) (k : ℕ) (i j : Fin N) : ℝ :=
  Real.log (phi N k (Complex.normSq (a j))) - Real.log (phi N k (Complex.normSq (a i)))

lemma Wd_zero_w (N : ℕ) (ss ρ : ℝ) : Wd N ss ρ 0 = N := by
  rw [Wd_eq]
  have h : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (coef N k ρ * ((0 : ℂ) ^ k).re / (coef N k ss * ss ^ k)) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    rw [zero_pow hk0, Complex.zero_re, mul_zero, zero_div, mul_zero]
  rw [h, mul_zero, add_zero]

/-- Equal moduli: `Wd(s, s, w) = D(arg w) ≥ 0` (Fejér square) when `|w|² = s²`. -/
lemma Wd_equal_nonneg (N : ℕ) {s : ℝ} (hs : 0 < s) (w : ℂ) (hw : Complex.normSq w = s * s) :
    0 ≤ Wd N s s w := by
  rw [Wd_phi N hs hs w hw]
  have : ∀ k ∈ Ico 1 N, ((N : ℝ) - k) * (phi N k s / phi N k s * Real.cos (k * Complex.arg w)) =
      ((N : ℝ) - k) * Real.cos (k * Complex.arg w) := by
    intro k hk
    have hkN : k < N := (Finset.mem_Ico.mp hk).2
    rw [div_self (phi_pos hkN hs).ne', one_mul]
  rw [Finset.sum_congr rfl this]
  exact fejer_cos_nonneg N _

/-- **REDUCTION TO THE PER-PAIR LEMMA** (dossier R8.10/R8.11): if for some exponent `lam` the pair inequality
`s^lam·Wd(s, s', w) + s'^lam·Wd(s', s, w̄) > 0` holds whenever `0 < s < s'` and `|w|² = s s'`, then every solution of the
hypothesis with all `a_j ≠ 0` has equal moduli (then `WDB234A.equal_moduli_case` gives the conclusion). -/
theorem equal_moduli_of_PP {N : ℕ} (hN : 2 ≤ N) (lam : ℝ)
    (hPP : ∀ (s s' : ℝ) (w : ℂ), 0 < s → s < s' → Complex.normSq w = s * s' →
      0 < s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w))
    (a : Fin N → ℂ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0)
    (hpos : ∀ i, 0 < Complex.normSq (a i)) :
    ∀ i j, Complex.normSq (a i) = Complex.normSq (a j) := by
  classical
  set c : Fin N → ℝ := fun i => Complex.normSq (a i) ^ lam with hc
  set G : Fin N → Fin N → ℝ := fun i j =>
    c i * Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) +
    c j * Wd N (Complex.normSq (a j)) (Complex.normSq (a i)) (a i * (starRingEnd ℂ) (a j)) with hG
  have hconj : ∀ i j, (starRingEnd ℂ) (a j * (starRingEnd ℂ) (a i)) = a i * (starRingEnd ℂ) (a j) := by
    intro i j; rw [map_mul, Complex.conj_conj, mul_comm]
  have hnorm : ∀ i j, Complex.normSq (a j * (starRingEnd ℂ) (a i)) =
      Complex.normSq (a i) * Complex.normSq (a j) := by
    intro i j; rw [Complex.normSq_mul, Complex.normSq_conj, mul_comm]
  have hGpos : ∀ i j, Complex.normSq (a i) ≠ Complex.normSq (a j) → 0 < G i j := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hPP _ _ (a j * (starRingEnd ℂ) (a i)) (hpos i) h (hnorm i j)
      rw [hconj i j] at h1
      exact h1
    · have h1 := hPP _ _ (a i * (starRingEnd ℂ) (a j)) (hpos j) h (hnorm j i)
      rw [hconj j i] at h1
      simp only [hG, hc]
      linarith
  have hGnn : ∀ i j, 0 ≤ G i j := by
    intro i j
    by_cases hne : Complex.normSq (a i) = Complex.normSq (a j)
    · have h1 := Wd_equal_nonneg N (hpos i) (a j * (starRingEnd ℂ) (a i)) (by rw [hnorm, hne])
      have h2 := Wd_equal_nonneg N (hpos j) (a i * (starRingEnd ℂ) (a j)) (by rw [hnorm, hne])
      simp only [hG, hc]
      rw [hne] at h1 ⊢
      have hc0 : 0 ≤ Complex.normSq (a j) ^ lam := Real.rpow_nonneg (hpos j).le _
      nlinarith [mul_nonneg hc0 h1, mul_nonneg hc0 h2]
    · exact (hGpos i j hne).le
  have h0 := wpin_zero hN a hyp hpos c
  simp only [Finset.mul_sum] at h0
  rw [pair_symm] at h0
  have hsum0 : ∑ i, ∑ j ∈ univ.erase i, G i j / 2 = 0 := h0
  have hnn : ∀ i ∈ (univ : Finset (Fin N)), 0 ≤ ∑ j ∈ univ.erase i, G i j / 2 :=
    fun i _ => Finset.sum_nonneg (fun j _ => by have := hGnn i j; linarith)
  intro i j
  by_contra hne
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
  have hij0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by have := hGnn i j; linarith)).mp hi j
    (Finset.mem_erase.mpr ⟨fun h => hij h.symm, Finset.mem_univ j⟩)
  have := hGpos i j hne
  linarith

/-- **mo-234062 FROM THE PER-PAIR LEMMA** (all points nonzero): `PP(N, lam)` ⇒ the conclusion. -/
theorem main_of_PP_pos {N : ℕ} (hN : 2 ≤ N) (lam : ℝ)
    (hPP : ∀ (s s' : ℝ) (w : ℂ), 0 < s → s < s' → Complex.normSq w = s * s' →
      0 < s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w))
    (a : Fin N → ℂ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0)
    (hpos : ∀ i, 0 < Complex.normSq (a i)) :
    ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0 := by
  obtain ⟨i0⟩ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have heq := equal_moduli_of_PP hN lam hPP a hyp hpos
  exact equal_moduli_case a (Complex.normSq (a i0)) (Complex.normSq_nonneg _) (fun j => heq j i0) hyp

end WDB234LR

/-! wDB run 8 (DRAFT, NOT YET COMPILED; append after locrig_part.lean.txt): the zero-point case of the per-pair reduction. -/
namespace WDB234LR

open Finset Real WDB234A WDB234Y

/-- Symmetrisation of an off-diagonal double sum over a subset `S`. -/
lemma pair_symm_on {N : ℕ} (S : Finset (Fin N)) (F : Fin N → Fin N → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, F i j = ∑ i ∈ S, ∑ j ∈ S.erase i, (F i j + F j i) / 2 := by
  have e1 : ∀ G : Fin N → Fin N → ℝ,
      ∑ i ∈ S, ∑ j ∈ S.erase i, G i j = ∑ i ∈ S, ∑ j ∈ S, G i j - ∑ i ∈ S, G i i := by
    intro G
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.sum_erase_eq_sub hi]
  have h1 := e1 F
  have h2 := e1 (fun i j => (F i j + F j i) / 2)
  rw [h1, h2]
  have hc : ∑ i ∈ S, ∑ j ∈ S, F j i = ∑ i ∈ S, ∑ j ∈ S, F i j := Finset.sum_comm
  have e : ∑ i ∈ S, ∑ j ∈ S, (F i j + F j i) / 2 =
      (∑ i ∈ S, ∑ j ∈ S, F i j + ∑ i ∈ S, ∑ j ∈ S, F j i) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  have d : ∑ i ∈ S, (F i i + F i i) / 2 = ∑ i ∈ S, F i i := Finset.sum_congr rfl (fun i _ => by ring)
  rw [e, hc, d]
  ring

/-- **mo-234062 FROM THE PER-PAIR LEMMA** (general configurations, zero points included). -/
theorem main_of_PP {N : ℕ} (hN : 2 ≤ N) (lam : ℝ)
    (hPP : ∀ (s s' : ℝ) (w : ℂ), 0 < s → s < s' → Complex.normSq w = s * s' →
      0 < s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w))
    (a : Fin N → ℂ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) :
    ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0 := by
  classical
  by_cases hall : ∀ i, 0 < Complex.normSq (a i)
  · exact main_of_PP_pos hN lam hPP a hyp hall
  by_cases hnone : ∀ i, Complex.normSq (a i) = 0
  · exact equal_moduli_case a 0 le_rfl hnone hyp
  exfalso
  obtain ⟨i0, hi0⟩ := not_forall.mp hnone
  have hi0' : 0 < Complex.normSq (a i0) := lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hi0)
  obtain ⟨j0, hj0⟩ := not_forall.mp hall
  set P := (univ : Finset (Fin N)).filter (fun i => 0 < Complex.normSq (a i)) with hP
  set Z := (univ : Finset (Fin N)).filter (fun i => ¬ 0 < Complex.normSq (a i)) with hZ
  have hj0Z : j0 ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
  have hi0P : i0 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0'⟩
  have hzero : ∀ j ∈ Z, a j = 0 := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact Complex.normSq_eq_zero.mp (le_antisymm (not_lt.mp h) (Complex.normSq_nonneg _))
  set c : Fin N → ℝ := fun i => Complex.normSq (a i) ^ lam with hc
  -- each pin at a nonzero point splits into nonzero partners and zero partners (each zero partner contributes N)
  have hsplit : ∀ i ∈ P, ∑ j ∈ univ.erase i,
      Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) =
      ∑ j ∈ P.erase i, Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) +
        Z.card * (N : ℝ) := by
    intro i hi
    have hiZ : i ∉ Z := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hi).2
    have hU : univ.erase i = P.erase i ∪ Z := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, hP, hZ, Finset.mem_filter, true_and]
      constructor
      · intro hji; by_cases hj : 0 < Complex.normSq (a j)
        · exact Or.inl ⟨hji, hj⟩
        · exact Or.inr hj
      · rintro (⟨hji, _⟩ | hj)
        · exact hji
        · rintro rfl; exact hj (Finset.mem_filter.mp hi).2
    have hdisj : Disjoint (P.erase i) Z := by
      rw [Finset.disjoint_left]
      intro j hj hjZ
      exact (Finset.mem_filter.mp hjZ).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
    rw [hU, Finset.sum_union hdisj]
    congr 1
    rw [Finset.sum_congr rfl (fun j hj => by rw [hzero j hj, zero_mul, Wd_zero_w])]
    simp
  have hpin : ∀ i ∈ P, ∑ j ∈ P.erase i,
      Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) = -(Z.card * (N : ℝ)) := by
    intro i hi
    have h := pin_zero hN a i hyp (Finset.mem_filter.mp hi).2
    rw [hsplit i hi] at h
    linarith
  -- weighted sum over the nonzero points
  have hsum : ∑ i ∈ P, ∑ j ∈ P.erase i,
      c i * Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) =
      -(Z.card * (N : ℝ)) * ∑ i ∈ P, c i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← Finset.mul_sum, hpin i hi]; ring
  have hneg : ∑ i ∈ P, ∑ j ∈ P.erase i,
      c i * Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) < 0 := by
    rw [hsum]
    have hZc : (0 : ℝ) < Z.card := by exact_mod_cast Finset.card_pos.mpr ⟨j0, hj0Z⟩
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hcP : 0 < ∑ i ∈ P, c i :=
      Finset.sum_pos (fun i hi => Real.rpow_pos_of_pos (Finset.mem_filter.mp hi).2 _) ⟨i0, hi0P⟩
    nlinarith [mul_pos hZc hN0]
  -- but the same sum is a sum of nonnegative pair terms
  have hnn : 0 ≤ ∑ i ∈ P, ∑ j ∈ P.erase i,
      c i * Wd N (Complex.normSq (a i)) (Complex.normSq (a j)) (a j * (starRingEnd ℂ) (a i)) := by
    rw [pair_symm_on]
    refine Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj => ?_))
    have hpi := (Finset.mem_filter.mp hi).2
    have hpj := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
    have hnorm : ∀ i j, Complex.normSq (a j * (starRingEnd ℂ) (a i)) =
        Complex.normSq (a i) * Complex.normSq (a j) := by
      intro i j; rw [Complex.normSq_mul, Complex.normSq_conj, mul_comm]
    have hconj : ∀ i j, (starRingEnd ℂ) (a j * (starRingEnd ℂ) (a i)) = a i * (starRingEnd ℂ) (a j) := by
      intro i j; rw [map_mul, Complex.conj_conj, mul_comm]
    rcases lt_trichotomy (Complex.normSq (a i)) (Complex.normSq (a j)) with h | h | h
    · have h1 := hPP _ _ (a j * (starRingEnd ℂ) (a i)) hpi h (hnorm i j)
      rw [hconj i j] at h1
      simp only [hc]; linarith
    · have h1 := Wd_equal_nonneg N hpi (a j * (starRingEnd ℂ) (a i)) (by rw [hnorm, h])
      have h2 := Wd_equal_nonneg N hpj (a i * (starRingEnd ℂ) (a j)) (by rw [hnorm, h])
      simp only [hc]
      rw [h] at h1 ⊢
      have hc0 : 0 ≤ Complex.normSq (a j) ^ lam := Real.rpow_nonneg hpj.le _
      nlinarith [mul_nonneg hc0 h1, mul_nonneg hc0 h2]
    · have h1 := hPP _ _ (a i * (starRingEnd ℂ) (a j)) hpj h (hnorm j i)
      rw [hconj j i] at h1
      simp only [hc]; linarith
  linarith

end WDB234LR

/-! wDB run 8 (8 Dec): generic all-N reduction of the per-pair lemma to a compact core — the large-ratio TAIL. -/
namespace WDB234LR

open Finset Real WDB234A WDB234Y

lemma coef_le_coef {N k : ℕ} {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') : coef N k s ≤ coef N k s' := by
  unfold coef
  refine Finset.sum_le_sum (fun q _ => ?_)
  have h1 : s ^ (N - 1 - k - q) ≤ s' ^ (N - 1 - k - q) := pow_le_pow_left₀ hs hss _
  have h0 : (0:ℝ) ≤ ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left h1 h0

lemma coef_le_ratio {N k : ℕ} {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    coef N k s' ≤ (s' / s) ^ (N - 1 - k) * coef N k s := by
  unfold coef
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun q _ => ?_)
  have hr : 1 ≤ s' / s := (one_le_div hs).mpr hss
  have e1 : s' ^ (N - 1 - k - q) = (s' / s) ^ (N - 1 - k - q) * s ^ (N - 1 - k - q) := by
    rw [← mul_pow, div_mul_cancel₀ _ hs.ne']
  have e2 : (s' / s) ^ (N - 1 - k - q) ≤ (s' / s) ^ (N - 1 - k) := pow_le_pow_right₀ hr (by omega)
  have h0 : (0:ℝ) ≤ ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * s ^ (N - 1 - k - q) := by
    positivity
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_right e2 h0]

lemma q_facts {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    1 ≤ Real.sqrt s' / Real.sqrt s ∧ (Real.sqrt s' / Real.sqrt s) ^ 2 = s' / s ∧
      Real.sqrt s' = (Real.sqrt s' / Real.sqrt s) * Real.sqrt s := by
  have h0 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  refine ⟨?_, ?_, ?_⟩
  · rw [one_le_div h0]; exact Real.sqrt_le_sqrt hss
  · rw [div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hs.le]
  · rw [div_mul_cancel₀ _ h0.ne']

/-- Ratio bounds (`k ≥ 1`, `q = √s'/√s`): `φ_k(s') ≤ q^(2(N−1)−1)·φ_k(s)` and `q·φ_k(s) ≤ φ_k(s')`. -/
lemma phi_ratio_bounds {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    phi N k s' ≤ (Real.sqrt s' / Real.sqrt s) ^ (2 * (N - 1) - 1) * phi N k s ∧
    (Real.sqrt s' / Real.sqrt s) * phi N k s ≤ phi N k s' := by
  obtain ⟨hq1, hq2, hq3⟩ := q_facts hs hss
  have hs' : 0 < s' := lt_of_lt_of_le hs hss
  have hc := coef_pos hkN hs.le
  have hc' := coef_pos hkN hs'.le
  have hsk : 0 ≤ Real.sqrt s ^ k := pow_nonneg (Real.sqrt_nonneg _) k
  set q := Real.sqrt s' / Real.sqrt s with hq
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq1
  constructor
  · have hr := coef_le_ratio (N := N) (k := k) hs hss
    rw [← hq2] at hr
    unfold phi
    rw [hq3, mul_pow]
    have hexp : q ^ k * (q ^ 2) ^ (N - 1 - k) = q ^ (2 * (N - 1) - k) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hmono : q ^ (2 * (N - 1) - k) ≤ q ^ (2 * (N - 1) - 1) := pow_le_pow_right₀ hq1 (by omega)
    calc q ^ k * Real.sqrt s ^ k * coef N k s'
        ≤ q ^ k * Real.sqrt s ^ k * ((q ^ 2) ^ (N - 1 - k) * coef N k s) :=
          mul_le_mul_of_nonneg_left hr (mul_nonneg (pow_nonneg hq0.le k) hsk)
      _ = q ^ (2 * (N - 1) - k) * (Real.sqrt s ^ k * coef N k s) := by rw [← hexp]; ring
      _ ≤ q ^ (2 * (N - 1) - 1) * (Real.sqrt s ^ k * coef N k s) :=
          mul_le_mul_of_nonneg_right hmono (mul_nonneg hsk hc.le)
  · unfold phi
    rw [hq3, mul_pow]
    have hcc := coef_le_coef (N := N) (k := k) hs.le hss
    have hqk : q ≤ q ^ k := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ k := pow_le_pow_right₀ hq1 hk
    calc q * (Real.sqrt s ^ k * coef N k s) ≤ q ^ k * (Real.sqrt s ^ k * coef N k s') :=
          mul_le_mul hqk (mul_le_mul_of_nonneg_left hcc hsk) (mul_nonneg hsk hc.le) (pow_nonneg hq0.le k)
      _ = q ^ k * Real.sqrt s ^ k * coef N k s' := by ring

lemma sum_Nk (N : ℕ) : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | hn
    · subst h; simp
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n)]
      have e : ∑ k ∈ Ico 1 n, (((n + 1 : ℕ) : ℝ) - k) * 2 = ∑ k ∈ Ico 1 n, (((n : ℝ) - k) * 2 + 2) := by
        refine Finset.sum_congr rfl (fun k _ => ?_); push_cast; ring
      rw [e, Finset.sum_add_distrib, ih, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hn1]; push_cast; ring

/-- **TAIL OF THE PER-PAIR LEMMA** (all `N`, all `s`): if `λ ≥ N − 1` and `√s'/√s > 2(N−1)` (i.e. `s' > 4(N−1)²·s`), the pair
inequality holds. -/
theorem tail_pos {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : (N : ℝ) - 1 ≤ lam) {s s' : ℝ} (hs : 0 < s)
    (hbig : 2 * ((N : ℝ) - 1) < Real.sqrt s' / Real.sqrt s) (w : ℂ) (hw : Complex.normSq w = s * s') :
    0 < s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h0 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hss : s ≤ s' := by
    have h1 : 1 < Real.sqrt s' / Real.sqrt s := by linarith
    rw [one_lt_div h0] at h1
    exact ((Real.sqrt_lt_sqrt_iff hs.le).mp h1).le
  have hs' : 0 < s' := lt_of_lt_of_le hs hss
  obtain ⟨hq1, hq2, hq3⟩ := q_facts hs hss
  set q := Real.sqrt s' / Real.sqrt s with hq
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq1
  set S : ℝ := ∑ k ∈ Ico 1 N, ((N : ℝ) - k) with hS
  have hS2 : S * 2 = (N : ℝ) * ((N : ℝ) - 1) := by rw [hS, Finset.sum_mul]; exact sum_Nk N
  have hNk : ∀ k ∈ Ico 1 N, (0 : ℝ) ≤ (N : ℝ) - k := by
    intro k hk; have := (Finset.mem_Ico.mp hk).2
    have : (k : ℝ) < N := by exact_mod_cast this
    linarith
  -- lower bounds of the two Wd's
  have hW1 : (N : ℝ) - 2 * (S * q ^ (2 * (N - 1) - 1)) ≤ Wd N s s' w := by
    rw [Wd_phi N hs hs' w hw]
    have : -(S * q ^ (2 * (N - 1) - 1)) ≤ ∑ k ∈ Ico 1 N,
        ((N : ℝ) - k) * (phi N k s' / phi N k s * Real.cos (k * Complex.arg w)) := by
      rw [hS, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hkN := (Finset.mem_Ico.mp hk).2
      have hp := phi_pos hkN hs
      have hb := (phi_ratio_bounds hk1 hkN hs hss).1
      have hr : phi N k s' / phi N k s ≤ q ^ (2 * (N - 1) - 1) := by rw [div_le_iff₀ hp]; exact hb
      have hr0 : 0 ≤ phi N k s' / phi N k s := (div_pos (phi_pos hkN hs') hp).le
      have hcos := Real.neg_one_le_cos (k * Complex.arg w)
      have hm : -(q ^ (2 * (N - 1) - 1)) ≤ phi N k s' / phi N k s * Real.cos (k * Complex.arg w) := by
        nlinarith
      have := hNk k hk
      nlinarith
    linarith
  have hW2 : (N : ℝ) - 2 * (S * (1 / q)) ≤ Wd N s' s ((starRingEnd ℂ) w) := by
    have hw' : Complex.normSq ((starRingEnd ℂ) w) = s' * s := by rw [Complex.normSq_conj, hw, mul_comm]
    rw [Wd_phi N hs' hs _ hw']
    have : -(S * (1 / q)) ≤ ∑ k ∈ Ico 1 N,
        ((N : ℝ) - k) * (phi N k s / phi N k s' * Real.cos (k * Complex.arg ((starRingEnd ℂ) w))) := by
      rw [hS, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hkN := (Finset.mem_Ico.mp hk).2
      have hp' := phi_pos hkN hs'
      have hb := (phi_ratio_bounds hk1 hkN hs hss).2
      have hr : phi N k s / phi N k s' ≤ 1 / q := by
        rw [div_le_div_iff₀ hp' hq0]; linarith
      have hr0 : 0 ≤ phi N k s / phi N k s' := (div_pos (phi_pos hkN hs) hp').le
      have hcos := Real.neg_one_le_cos (k * Complex.arg ((starRingEnd ℂ) w))
      have hm : -(1 / q) ≤ phi N k s / phi N k s' * Real.cos (k * Complex.arg ((starRingEnd ℂ) w)) := by
        nlinarith
      have := hNk k hk
      nlinarith
    linarith
  -- powers: s^λ q^(2(N−1)−1) ≤ s'^λ / q
  have hsl : 0 < s ^ lam := Real.rpow_pos_of_pos hs lam
  have hs'l : 0 < s' ^ lam := Real.rpow_pos_of_pos hs' lam
  have hpow : s ^ lam * q ^ (2 * (N - 1) - 1) ≤ s' ^ lam / q := by
    have hq2' : q ^ (2 * (N - 1)) = (s' / s) ^ ((N - 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, ← hq2, ← pow_mul]
    have hmono : (s' / s) ^ ((N - 1 : ℕ) : ℝ) ≤ (s' / s) ^ lam := by
      apply Real.rpow_le_rpow_of_exponent_le ((one_le_div hs).mpr hss)
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hsplit : s' ^ lam = s ^ lam * (s' / s) ^ lam := by
      rw [← Real.mul_rpow hs.le (div_nonneg hs'.le hs.le), show s * (s' / s) = s' by field_simp]
    have hqe : q ^ (2 * (N - 1) - 1) * q = q ^ (2 * (N - 1)) := by
      rw [← pow_succ]; congr 1; omega
    rw [le_div_iff₀ hq0, hsplit, mul_assoc, hqe, hq2']
    exact mul_le_mul_of_nonneg_left hmono hsl.le
  -- combine
  have hS0 : 0 ≤ S := Finset.sum_nonneg hNk
  have hNpos : (0 : ℝ) < N := by linarith
  have h4 : 4 * S < (N : ℝ) * q := by nlinarith [mul_lt_mul_of_pos_left hbig hNpos, hS2]
  have hfin : s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w) ≥
      s ^ lam * (N : ℝ) + s' ^ lam * ((N : ℝ) - 4 * S / q) := by
    have a1 := mul_le_mul_of_nonneg_left hW1 hsl.le
    have a2 := mul_le_mul_of_nonneg_left hW2 hs'l.le
    have a3 : s ^ lam * (2 * (S * q ^ (2 * (N - 1) - 1))) ≤ 2 * S * (s' ^ lam / q) := by
      nlinarith [mul_le_mul_of_nonneg_left hpow (by linarith : (0:ℝ) ≤ 2 * S)]
    have a4 : s' ^ lam * ((N : ℝ) - 2 * (S * (1 / q))) = s' ^ lam * (N : ℝ) - 2 * S * (s' ^ lam / q) := by
      ring
    have a5 : s' ^ lam * ((N : ℝ) - 4 * S / q) = s' ^ lam * (N : ℝ) - 4 * S * (s' ^ lam / q) := by
      ring
    nlinarith [a1, a2, a3, a4, a5]
  have hpos : 0 < (N : ℝ) - 4 * S / q := by
    rw [sub_pos, div_lt_iff₀ hq0]; linarith
  nlinarith [mul_pos hs'l hpos, mul_pos hsl hNpos]

/-- **hPP FROM THE COMPACT CORE**: for `λ ≥ N − 1`, the per-pair inequality for all `0 < s < s'` follows from the inequality on the
core `s < s' ≤ 4(N−1)²·s` (more precisely `√s'/√s ≤ 2(N−1)`); the tail is `tail_pos`. -/
theorem hPP_of_core {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : (N : ℝ) - 1 ≤ lam)
    (hcore : ∀ (s s' : ℝ) (w : ℂ), 0 < s → s < s' → Real.sqrt s' / Real.sqrt s ≤ 2 * ((N : ℝ) - 1) →
      Complex.normSq w = s * s' → 0 < s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w)) :
    ∀ (s s' : ℝ) (w : ℂ), 0 < s → s < s' → Complex.normSq w = s * s' →
      0 < s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w) := by
  intro s s' w hs hss hw
  rcases le_or_gt (Real.sqrt s' / Real.sqrt s) (2 * ((N : ℝ) - 1)) with h | h
  · exact hcore s s' w hs hss h hw
  · exact tail_pos hN hlam hs h w hw

/-- **mo-234062 FROM THE CORE**: `λ ≥ N − 1` and the per-pair inequality on the compact-ratio core ⇒ main's conclusion. -/
theorem main_of_core {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : (N : ℝ) - 1 ≤ lam)
    (hcore : ∀ (s s' : ℝ) (w : ℂ), 0 < s → s < s' → Real.sqrt s' / Real.sqrt s ≤ 2 * ((N : ℝ) - 1) →
      Complex.normSq w = s * s' → 0 < s ^ lam * Wd N s s' w + s' ^ lam * Wd N s' s ((starRingEnd ℂ) w))
    (a : Fin N → ℂ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) :
    ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0 :=
  main_of_PP hN lam (hPP_of_core hN hlam hcore) a hyp

end WDB234LR

/-! wDB run 9 (8 Dec): **LEMMA (P2) ⇒ mo-234062** (and (P) ⇒ (P2)) — wDG's per-pair reduction (steps 1–2), formal.
`LemmaP2 N`: for all `σ1, σ2 ≥ 1`, `Toep((m/2)²; ν_1(σ1)ν_1(σ2), …, ν_m(σ1)ν_m(σ2))` is positive definite
(`m = N − 1`, `ν_k = μ_k − m/2`, `μ_k(σ) = k/2 + σQ_k'(σ)/Q_k(σ)` = log-derivative of `φ_k(e^u)` at `u = log σ`);
equivalently `Toep(1; ρ_k(σ1)ρ_k(σ2)) ≻ 0`, `ρ_k = ν_k/(m/2)` (`lemmaP2_iff_rho`). `LemmaP N` (one parameter,
`Toep(m/2; ν(σ)) ≻ 0`) implies it by the Schur product theorem (`lemmaP2_of_P`); (P) is FALSE for N ≳ 608 (wDH).
Chain (λ = m): `s^m Wd(s,s',w) + s'^m Wd(s',s,w̄) = 2(ss')^{m/2}·[x_c^T Toep(cosh Z) x_c + x_s^T Toep(cosh Z) x_s]`
(Fejér vectors `x_c = (cos pθ)_p`, `x_s = (sin pθ)_p`), `Z = E(b) − E(a)`, `a = log s`, `b = log s'`,
`E_0(u) = (m/2)u`, `E_k(u) = ((k−m)/2)u + log Q_k(e^u)` (EVEN in `u` by palindromy);
`Toep(cosh Z) = Σ_j Toep(Z²)^{∘j}/(2j)!` (Schur: `Matrix.PosSemidef.hadamard`), so `Toep(Z²) ≻ 0` suffices;
for `0 ≤ a < b`: `H(u,v) = x^T Toep((E(u)−E(a))(E(v)−E(a))) x` has `∂_u∂_v H = x^T Toep(pent(e^u)pent(e^v)) x > 0` (P2),
`H(a,·) = H(·,a) = 0` ⇒ `H(b,b) > 0` (mean value theorem twice = product-measure average);
`a < 0 ≤ a + b`: `Z² = Z'² + m²b|a|·δ_0` with `Z' = E(b) − E(−a)` (evenness); `a + b < 0`: inversion `(a,b) ↦ (−b,−a)`. -/

namespace WDB234P

open Finset Real WDB234A WDB234Y WDB234LR

/-- `x·Q_k'(x)` for `Q_k = coef N k` (palindromic form). -/
noncomputable def coefD (N k : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (N - k), ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) *
    ((N - 1 - k - q : ℕ) : ℝ) * x ^ (N - 1 - k - q)

/-- `ν_k(σ) = μ_k(σ) − m/2`, `μ_k(σ) = k/2 + σ Q_k'(σ)/Q_k(σ)` (wDG's `ν_k`; `μ_k = k/2 + E[p]` for weights `C(m,p)C(m,p+k)σ^p`). -/
noncomputable def nuP (N k : ℕ) (σ : ℝ) : ℝ :=
  (k : ℝ) / 2 + coefD N k σ / coef N k σ - ((N : ℝ) - 1) / 2

/-- Symbol of the Toeplitz matrix of Lemma (P): `m/2` at `k = 0`, `ν_k(σ)` at `k ≥ 1`. -/
noncomputable def pent (N : ℕ) (σ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then ((N : ℝ) - 1) / 2 else nuP N k σ

noncomputable def qf {N : ℕ} (A : ℕ → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ p : Fin N, ∑ q : Fin N, x p * x q * A (dd p.1 q.1)

noncomputable def tmat (N : ℕ) (A : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p q => A (dd p.1 q.1)

lemma dd_swap (p q : ℕ) : dd p q = dd q p := by unfold dd; omega

lemma tmat_herm (N : ℕ) (A : ℕ → ℝ) : (tmat N A).IsHermitian :=
  Matrix.IsHermitian.ext fun p q => by
    simp only [tmat, Matrix.of_apply, star_trivial]
    rw [dd_swap]

lemma dot_tmat (N : ℕ) (A : ℕ → ℝ) (x : Fin N → ℝ) :
    dotProduct (star x) ((tmat N A).mulVec x) = qf A x := by
  simp only [qf, tmat, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))

lemma qf_nonneg_of_psd {N : ℕ} {A : ℕ → ℝ} (h : (tmat N A).PosSemidef) (x : Fin N → ℝ) :
    0 ≤ qf A x := by
  have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 x
  rwa [dot_tmat] at h2

lemma psd_tmat {N : ℕ} {A : ℕ → ℝ} (h : ∀ x : Fin N → ℝ, 0 ≤ qf A x) : (tmat N A).PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨tmat_herm N A, fun x => by rw [dot_tmat]; exact h x⟩

lemma tmat_hadamard (N : ℕ) (A B : ℕ → ℝ) :
    Matrix.hadamard (tmat N A) (tmat N B) = tmat N (fun k => A k * B k) := by
  ext p q
  simp only [tmat, Matrix.hadamard_apply, Matrix.of_apply]

lemma qf_congr {N : ℕ} {A B : ℕ → ℝ} (h : ∀ k, k < N → A k = B k) (x : Fin N → ℝ) :
    qf A x = qf B x := by
  unfold qf
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  rw [h _ (dd_lt p.2 q.2)]

lemma qf_sub {N : ℕ} (A B : ℕ → ℝ) (x : Fin N → ℝ) :
    qf A x - qf B x = qf (fun k => A k - B k) x := by
  unfold qf
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun q _ => by ring)

lemma qf_smul {N : ℕ} (c : ℝ) (A : ℕ → ℝ) (x : Fin N → ℝ) :
    qf (fun k => c * A k) x = c * qf A x := by
  unfold qf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun q _ => by ring)

lemma qf_ones {N : ℕ} (x : Fin N → ℝ) : qf (fun _ => (1 : ℝ)) x = (∑ p, x p) ^ 2 := by
  simp only [qf, mul_one]
  rw [sq, Finset.sum_mul_sum]

/-- Hadamard powers of a PSD Toeplitz matrix are PSD (Schur product theorem). -/
lemma psd_pow {N : ℕ} {Z : ℕ → ℝ} (hZ : (tmat N Z).PosSemidef) (n : ℕ) :
    (tmat N (fun k => Z k ^ n)).PosSemidef := by
  induction n with
  | zero =>
    refine psd_tmat (fun x => ?_)
    simp only [pow_zero]
    rw [qf_ones]
    positivity
  | succ n ih =>
    have h := Matrix.PosSemidef.hadamard ih hZ
    rw [tmat_hadamard] at h
    simpa only [pow_succ] using h

lemma hasDerivAt_exp_pow (n : ℕ) (u : ℝ) :
    HasDerivAt (fun v => Real.exp v ^ n) ((n : ℝ) * Real.exp u ^ n) u := by
  refine ((Real.hasDerivAt_exp u).fun_pow n).congr_deriv ?_
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

lemma hasDerivAt_coef_exp (N k : ℕ) (u : ℝ) :
    HasDerivAt (fun v => coef N k (Real.exp v)) (coefD N k (Real.exp u)) u := by
  unfold coef coefD
  refine HasDerivAt.fun_sum (fun q _ => ?_)
  have h := (hasDerivAt_exp_pow (N - 1 - k - q) u).const_mul
    (((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ))
  refine h.congr_deriv ?_
  ring

/-- `E_0(u) = (m/2)u`, `E_k(u) = ((k−m)/2)u + log Q_k(e^u)` (`= log φ_k(e^u) − (m/2)u`). -/
noncomputable def Eent (N k : ℕ) (u : ℝ) : ℝ :=
  if k = 0 then ((N : ℝ) - 1) / 2 * u
  else ((k : ℝ) / 2 - ((N : ℝ) - 1) / 2) * u + Real.log (coef N k (Real.exp u))

lemma Eent_zero (N : ℕ) (u : ℝ) : Eent N 0 u = ((N : ℝ) - 1) / 2 * u := by
  rw [Eent, if_pos rfl]

lemma Eent_ne {N k : ℕ} (hk0 : k ≠ 0) (u : ℝ) :
    Eent N k u = ((k : ℝ) / 2 - ((N : ℝ) - 1) / 2) * u + Real.log (coef N k (Real.exp u)) := by
  rw [Eent, if_neg hk0]

/-- `dE_k/du = pent(e^u)_k` (`= m/2` at `k = 0`, `ν_k(e^u)` at `k ≥ 1`). -/
lemma hasDerivAt_Eent {N k : ℕ} (hk : k < N) (u : ℝ) :
    HasDerivAt (Eent N k) (pent N (Real.exp u) k) u := by
  by_cases h0 : k = 0
  · subst h0
    have e : Eent N 0 = fun v => ((N : ℝ) - 1) / 2 * v := funext (Eent_zero N)
    rw [e, pent, if_pos rfl]
    exact ((hasDerivAt_id' u).const_mul (((N : ℝ) - 1) / 2)).congr_deriv (by ring)
  · have e : Eent N k = fun v => ((k : ℝ) / 2 - ((N : ℝ) - 1) / 2) * v +
        Real.log (coef N k (Real.exp v)) := funext (Eent_ne h0)
    rw [e]
    have hc : coef N k (Real.exp u) ≠ 0 := (coef_pos hk (Real.exp_pos u).le).ne'
    have h1 := (hasDerivAt_id' u).const_mul ((k : ℝ) / 2 - ((N : ℝ) - 1) / 2)
    have h2 := (hasDerivAt_coef_exp N k u).log hc
    refine (h1.add h2).congr_deriv ?_
    rw [pent, if_neg h0, nuP]
    ring

lemma hasDerivAt_qf {N : ℕ} (x : Fin N → ℝ) {A : ℕ → ℝ → ℝ} {A' : ℕ → ℝ} {t : ℝ}
    (h : ∀ k, k < N → HasDerivAt (A k) (A' k) t) :
    HasDerivAt (fun s => qf (fun k => A k s) x) (qf A' x) t := by
  show HasDerivAt (fun s => ∑ p : Fin N, ∑ q : Fin N, x p * x q * A (dd p.1 q.1) s)
    (∑ p : Fin N, ∑ q : Fin N, x p * x q * A' (dd p.1 q.1)) t
  exact HasDerivAt.fun_sum (fun p _ => HasDerivAt.fun_sum (fun q _ =>
    (h _ (dd_lt p.2 q.2)).const_mul (x p * x q)))

lemma Eent_neg {N k : ℕ} (hk0 : k ≠ 0) (hk : k < N) (u : ℝ) : Eent N k (-u) = Eent N k u := by
  rw [Eent_ne hk0, Eent_ne hk0]
  have hpal := WDB234X.coef_palin hk (Real.exp_pos u)
  have he : Real.exp (-u) = 1 / Real.exp u := by rw [Real.exp_neg, one_div]
  have hc := coef_pos hk (Real.exp_pos (-u)).le
  rw [he] at hc ⊢
  rw [hpal, Real.log_mul (pow_ne_zero _ (Real.exp_pos u).ne') hc.ne', Real.log_pow, Real.log_exp]
  have hcast : ((N - 1 - k : ℕ) : ℝ) = (N : ℝ) - 1 - k := by
    rw [Nat.cast_sub (show k ≤ N - 1 by omega), Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
  rw [hcast]
  ring

lemma qf_diag {N : ℕ} (c : ℝ) (x : Fin N → ℝ) :
    qf (fun k => if k = 0 then c else 0) x = c * ∑ p, x p ^ 2 := by
  unfold qf
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_eq_single p]
  · rw [dd_self, if_pos rfl]; ring
  · intro q _ hqp
    have hne : dd p.1 q.1 ≠ 0 := by
      have h1 := dd_pos (fun h => hqp (Fin.ext h.symm))
      omega
    rw [if_neg hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ p) h

lemma cos_dd (p q : ℕ) (θ : ℝ) :
    Real.cos ((dd p q : ℝ) * θ) = Real.cos (p * θ) * Real.cos (q * θ) + Real.sin (p * θ) * Real.sin (q * θ) := by
  rcases le_total p q with h | h
  · have e : dd p q = q - p := by unfold dd; omega
    rw [e, Nat.cast_sub h, sub_mul, Real.cos_sub]
    ring
  · have e : dd p q = p - q := by unfold dd; omega
    rw [e, Nat.cast_sub h, sub_mul, Real.cos_sub]

/-- Fejér vectors: `N C_0 + 2Σ(N−k) C_k cos kθ = x_c^T Toep(C) x_c + x_s^T Toep(C) x_s`. -/
lemma fejer_qf (N : ℕ) (C : ℕ → ℝ) (θ : ℝ) :
    (N : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (C k * Real.cos (k * θ)) =
      qf C (fun p : Fin N => Real.cos (p.1 * θ)) + qf C (fun p : Fin N => Real.sin (p.1 * θ)) := by
  have h := sum_dd (fun k => C k * Real.cos (k * θ)) N
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h
  rw [← h]
  simp only [Finset.sum_range]
  unfold qf
  beta_reduce
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [cos_dd]
  ring

lemma phi_exp {N k : ℕ} (hk : k < N) (u : ℝ) :
    phi N k (Real.exp u) = Real.exp ((k : ℝ) / 2 * u + Real.log (coef N k (Real.exp u))) := by
  unfold phi
  have hc := coef_pos hk (Real.exp_pos u).le
  have hsq : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
    have e : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    exact Real.sqrt_mul_self (Real.exp_pos _).le
  rw [hsq, Real.exp_add, Real.exp_log hc, ← Real.exp_nat_mul,
    show (k : ℝ) * (u / 2) = (k : ℝ) / 2 * u by ring]

lemma term_k {N k : ℕ} (hk0 : k ≠ 0) (hk : k < N) (a b c : ℝ) :
    Real.exp (a * ((N : ℝ) - 1)) * (phi N k (Real.exp b) / phi N k (Real.exp a) * c) +
      Real.exp (b * ((N : ℝ) - 1)) * (phi N k (Real.exp a) / phi N k (Real.exp b) * c) =
    2 * Real.exp (((N : ℝ) - 1) / 2 * (a + b)) * (Real.cosh (Eent N k b - Eent N k a) * c) := by
  rw [phi_exp hk, phi_exp hk, Eent_ne hk0, Eent_ne hk0, Real.cosh_eq]
  set La := Real.log (coef N k (Real.exp a))
  set Lb := Real.log (coef N k (Real.exp b))
  set m := (N : ℝ) - 1
  have e1 : Real.exp (a * m) * (Real.exp ((k : ℝ) / 2 * b + Lb) / Real.exp ((k : ℝ) / 2 * a + La)) =
      Real.exp (m / 2 * (a + b)) *
        Real.exp (((k : ℝ) / 2 - m / 2) * b + Lb - (((k : ℝ) / 2 - m / 2) * a + La)) := by
    rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (b * m) * (Real.exp ((k : ℝ) / 2 * a + La) / Real.exp ((k : ℝ) / 2 * b + Lb)) =
      Real.exp (m / 2 * (a + b)) *
        Real.exp (-(((k : ℝ) / 2 - m / 2) * b + Lb - (((k : ℝ) / 2 - m / 2) * a + La))) := by
    rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination c * e1 + c * e2

lemma term_0 (N : ℕ) (a b : ℝ) :
    Real.exp (a * ((N : ℝ) - 1)) + Real.exp (b * ((N : ℝ) - 1)) =
      2 * Real.exp (((N : ℝ) - 1) / 2 * (a + b)) * Real.cosh (Eent N 0 b - Eent N 0 a) := by
  rw [Eent_zero, Eent_zero, Real.cosh_eq]
  set m := (N : ℝ) - 1
  have e1 : Real.exp (m / 2 * (a + b)) * Real.exp (m / 2 * b - m / 2 * a) = Real.exp (b * m) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (m / 2 * (a + b)) * Real.exp (-(m / 2 * b - m / 2 * a)) = Real.exp (a * m) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination -e1 - e2

/-- **Pair identity** (λ = m): `F = 2 (ss')^{m/2} [N cosh Z_0 + 2Σ(N−k) cosh Z_k cos kθ]`, `s = e^a`, `s' = e^b`. -/
lemma pair_cosh {N : ℕ} (a b θ : ℝ) :
    Real.exp a ^ ((N : ℝ) - 1) * ((N : ℝ) + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
        (phi N k (Real.exp b) / phi N k (Real.exp a) * Real.cos (k * θ))) +
      Real.exp b ^ ((N : ℝ) - 1) * ((N : ℝ) + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
        (phi N k (Real.exp a) / phi N k (Real.exp b) * Real.cos (k * θ))) =
      2 * Real.exp (((N : ℝ) - 1) / 2 * (a + b)) *
        ((N : ℝ) * Real.cosh (Eent N 0 b - Eent N 0 a) + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
          (Real.cosh (Eent N k b - Eent N k a) * Real.cos (k * θ))) := by
  rw [← Real.exp_mul, ← Real.exp_mul]
  have hs : ∑ k ∈ Ico 1 N, (Real.exp (a * ((N : ℝ) - 1)) * (((N : ℝ) - k) *
        (phi N k (Real.exp b) / phi N k (Real.exp a) * Real.cos (k * θ))) +
      Real.exp (b * ((N : ℝ) - 1)) * (((N : ℝ) - k) *
        (phi N k (Real.exp a) / phi N k (Real.exp b) * Real.cos (k * θ)))) =
      2 * Real.exp (((N : ℝ) - 1) / 2 * (a + b)) * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
        (Real.cosh (Eent N k b - Eent N k a) * Real.cos (k * θ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 := Finset.mem_Ico.mp hk
    have h := term_k (N := N) (k := k) (by omega) hk1.2 a b (Real.cos (k * θ))
    linear_combination ((N : ℝ) - k) * h
  have h0 := term_0 N a b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  linear_combination (N : ℝ) * h0 + 2 * hs

end WDB234P

/-! wDB run 9 (8 Dec): **LEMMA (E) ⇒ PP ⇒ mo-234062** (the all-N interface; manager/wDH 06:0x) and **(P2) ⇒ (E)**.
(P2) fails for N ≳ 10⁴ (wDH: Toep(C) indefinite there; the bad eigenvector is odd), but only Fejér vectors matter:
`P(θ) = N cosh Z_0 + 2Σ(N−k) cosh Z_k cos kθ = D(θ) + Σ_{j≥1} τ^{2j}/(2j)!·E_j(θ)`, `Z = τY`, `τ = b − a`,
`E_j(θ) = Σ_{|k|<N}(N−|k|) Y_k^{2j} e^{ikθ}`, `Y_k = (E_k(b) − E_k(a))/(b − a)` (path mean of `ν_k(e^u)`; `Y_0 = m/2`).
Strictness at the Fejér nodes: `|Y_k| ≤ (m−1)/2 < m/2 = Y_0` (`ν_k ∈ [−(m−k)/2, (m−k)/2]`), so `E_J > 0` for large `J`. -/

namespace WDB234P

open Finset Real WDB234A WDB234Y WDB234LR

/-- Path mean `Y_k = (E_k(b) − E_k(a))/(b − a)` (`Y_0 = m/2`; `Y_k` = mean of `ν_k(e^u)` over `u ∈ [a, b]`). -/
noncomputable def Ymean (N k : ℕ) (a b : ℝ) : ℝ := (Eent N k b - Eent N k a) / (b - a)

/-- `E_j(θ) = Σ_{|k|<N} (N−|k|) Y_k^{2j} e^{ikθ} = N Y_0^{2j} + 2Σ_{k=1}^{N−1}(N−k) Y_k^{2j} cos kθ`. -/
noncomputable def Ej (N : ℕ) (a b : ℝ) (j : ℕ) (θ : ℝ) : ℝ :=
  (N : ℝ) * Ymean N 0 a b ^ (2 * j) +
    2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (Ymean N k a b ^ (2 * j) * Real.cos (k * θ))

noncomputable def Pfun (N : ℕ) (a b θ : ℝ) : ℝ :=
  (N : ℝ) * Real.cosh (Eent N 0 b - Eent N 0 a) + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
    (Real.cosh (Eent N k b - Eent N k a) * Real.cos (k * θ))

/-- `n`-th term of the cosh series of `P`: `(N Z_0^{2n} + 2Σ(N−k) Z_k^{2n} cos kθ)/(2n)!`. -/
noncomputable def Pterm (N : ℕ) (a b θ : ℝ) (n : ℕ) : ℝ :=
  ((N : ℝ) * (Eent N 0 b - Eent N 0 a) ^ (2 * n) + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
    ((Eent N k b - Eent N k a) ^ (2 * n) * Real.cos (k * θ))) / ((2 * n).factorial : ℝ)

lemma Pfun_hasSum (N : ℕ) (a b θ : ℝ) : HasSum (Pterm N a b θ) (Pfun N a b θ) := by
  have h0 := (Real.hasSum_cosh (Eent N 0 b - Eent N 0 a)).mul_left (N : ℝ)
  have hk := hasSum_sum (s := Ico 1 N) (fun k _ =>
    ((Real.hasSum_cosh (Eent N k b - Eent N k a)).mul_right (Real.cos (k * θ))).mul_left ((N : ℝ) - k))
  have h := h0.add (hk.mul_left 2)
  have e : Pterm N a b θ = fun n : ℕ =>
      (N : ℝ) * ((Eent N 0 b - Eent N 0 a) ^ (2 * n) / ((2 * n).factorial : ℝ)) +
        2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
          ((Eent N k b - Eent N k a) ^ (2 * n) / ((2 * n).factorial : ℝ) * Real.cos (k * θ)) := by
    funext n
    unfold Pterm
    have hs : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
          ((Eent N k b - Eent N k a) ^ (2 * n) / ((2 * n).factorial : ℝ) * Real.cos (k * θ)) =
        (∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
          ((Eent N k b - Eent N k a) ^ (2 * n) * Real.cos (k * θ))) / ((2 * n).factorial : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hs]
    ring
  rw [e]
  exact h

lemma Ymean_zero (N : ℕ) {a b : ℝ} (hab : a < b) : Ymean N 0 a b = ((N : ℝ) - 1) / 2 := by
  unfold Ymean
  rw [Eent_zero, Eent_zero]
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [show ((N : ℝ) - 1) / 2 * b - ((N : ℝ) - 1) / 2 * a = ((N : ℝ) - 1) / 2 * (b - a) by ring,
    mul_div_assoc, div_self h, mul_one]

lemma Z_eq_Ymean (N k : ℕ) {a b : ℝ} (hab : a < b) :
    Eent N k b - Eent N k a = (b - a) * Ymean N k a b := by
  unfold Ymean
  have h : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [mul_comm, div_mul_cancel₀ _ h]

/-- `N Z_0^{2n} + 2Σ(N−k) Z_k^{2n} cos kθ = τ^{2n} E_n(θ)`. -/
lemma Eprime_eq (N : ℕ) {a b : ℝ} (hab : a < b) (n : ℕ) (θ : ℝ) :
    (N : ℝ) * (Eent N 0 b - Eent N 0 a) ^ (2 * n) + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
      ((Eent N k b - Eent N k a) ^ (2 * n) * Real.cos (k * θ)) = (b - a) ^ (2 * n) * Ej N a b n θ := by
  unfold Ej
  have hs : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * ((Eent N k b - Eent N k a) ^ (2 * n) * Real.cos (k * θ)) =
      (b - a) ^ (2 * n) * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (Ymean N k a b ^ (2 * n) * Real.cos (k * θ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Z_eq_Ymean N k hab, mul_pow]
    ring
  rw [hs, Z_eq_Ymean N 0 hab, mul_pow]
  ring

lemma coefD_nonneg (N k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ coefD N k x := by
  unfold coefD
  exact Finset.sum_nonneg (fun q _ => by positivity)

lemma coefD_le (N k : ℕ) (hk : k < N) {x : ℝ} (hx : 0 ≤ x) :
    coefD N k x ≤ ((N : ℝ) - 1 - k) * coef N k x := by
  unfold coefD coef
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun q hq => ?_)
  have hle : ((N - 1 - k - q : ℕ) : ℝ) ≤ (N : ℝ) - 1 - k := by
    have h1 : ((N - 1 - k - q : ℕ) : ℝ) ≤ ((N - 1 - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have hc : ((N - 1 - k : ℕ) : ℝ) = (N : ℝ) - 1 - k := by
      rw [Nat.cast_sub (show k ≤ N - 1 by omega), Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
    linarith
  have hnn : 0 ≤ ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q) := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_right hle hnn]

/-- `ν_k(σ)² ≤ ((m−1)/2)²` for `1 ≤ k < N`, `σ > 0` (`ν_k ∈ [−(m−k)/2, (m−k)/2]`). -/
lemma nuP_sq_le {N k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) {σ : ℝ} (hσ : 0 < σ) :
    nuP N k σ ^ 2 ≤ (((N : ℝ) - 2) / 2) ^ 2 := by
  have hc := coef_pos hk hσ.le
  have h0 := coefD_nonneg N k hσ.le
  have h1 := coefD_le N k hk hσ.le
  have hr0 : 0 ≤ coefD N k σ / coef N k σ := div_nonneg h0 hc.le
  have hr1 : coefD N k σ / coef N k σ ≤ (N : ℝ) - 1 - k := by
    rw [div_le_iff₀ hc]; linarith
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  unfold nuP
  apply sq_le_sq'
  · linarith
  · linarith

/-- `Y_k² ≤ ((m−1)/2)²` for `1 ≤ k < N` (mean value theorem: `Y_k = ν_k(e^ξ)`). -/
lemma Ymean_sq_le {N k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) {a b : ℝ} (hab : a < b) :
    Ymean N k a b ^ 2 ≤ (((N : ℝ) - 2) / 2) ^ 2 := by
  obtain ⟨c, _, hcd⟩ := exists_hasDerivAt_eq_slope (Eent N k) (fun u => pent N (Real.exp u) k) hab
    (fun y _ => (hasDerivAt_Eent hk y).continuousAt.continuousWithinAt)
    (fun y _ => hasDerivAt_Eent hk y)
  have hcd' : pent N (Real.exp c) k = (Eent N k b - Eent N k a) / (b - a) := hcd
  have hY : Ymean N k a b = nuP N k (Real.exp c) := by
    unfold Ymean
    rw [← hcd', pent, if_neg (show k ≠ 0 by omega)]
  rw [hY]
  exact nuP_sq_le hk1 hk (Real.exp_pos c)

/-- Strictness: for some `J ≥ 1`, `E_J(θ) > 0` for every `θ` (`Y_0 = m/2` dominates). -/
lemma Ej_large {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hab : a < b) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ θ : ℝ, 0 < Ej N a b J θ := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (((N : ℝ) - 1) / 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (((N : ℝ) - 2) / 2) ^ 2 := ⟨_, rfl⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  have hApos : 0 < A := by rw [hA]; exact pow_pos (by linarith) 2
  have hB0 : 0 ≤ B := by rw [hB]; exact sq_nonneg _
  have hBA : B < A := by
    rw [hA, hB]
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  have hr0 : 0 ≤ B / A := div_nonneg hB0 hApos.le
  have hr1 : B / A < 1 := (div_lt_one hApos).mpr hBA
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos one_pos hN1) hr1
  refine ⟨n + 1, by omega, fun θ => ?_⟩
  have hrJ : (B / A) ^ (n + 1) < 1 / ((N : ℝ) - 1) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hr0 hr1.le (by omega)) hn
  have h5 : ((N : ℝ) - 1) * (B / A) ^ (n + 1) < 1 := by
    rw [lt_div_iff₀ hN1] at hrJ
    linarith
  have hAJ := pow_pos hApos (n + 1)
  have hBJ : ((N : ℝ) - 1) * B ^ (n + 1) < A ^ (n + 1) := by
    have e : B ^ (n + 1) = (B / A) ^ (n + 1) * A ^ (n + 1) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hApos.ne')]
    rw [e]
    have h6 := mul_lt_mul_of_pos_right h5 hAJ
    linarith
  have hterm : ∀ k ∈ Ico 1 N, -(((N : ℝ) - k) * B ^ (n + 1)) ≤
      ((N : ℝ) - k) * (Ymean N k a b ^ (2 * (n + 1)) * Real.cos (k * θ)) := by
    intro k hk
    have hk1 := Finset.mem_Ico.mp hk
    have hkN : (k : ℝ) < N := by exact_mod_cast hk1.2
    have hNk : 0 ≤ (N : ℝ) - k := by linarith
    have hY := Ymean_sq_le hk1.1 hk1.2 hab
    rw [← hB] at hY
    have hYJ : Ymean N k a b ^ (2 * (n + 1)) ≤ B ^ (n + 1) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hY _
    have hY0 : 0 ≤ Ymean N k a b ^ (2 * (n + 1)) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have hcos := Real.neg_one_le_cos (k * θ)
    have h7 : -(B ^ (n + 1)) ≤ Ymean N k a b ^ (2 * (n + 1)) * Real.cos (k * θ) := by
      have h8 := mul_nonneg hY0 (show 0 ≤ Real.cos (k * θ) + 1 by linarith)
      nlinarith
    have h9 := mul_le_mul_of_nonneg_left h7 hNk
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hS : ∑ k ∈ Ico 1 N, -(((N : ℝ) - k) * B ^ (n + 1)) =
      -(B ^ (n + 1) / 2) * ((N : ℝ) * ((N : ℝ) - 1)) := by
    rw [← sum_Nk N, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hY0 : Ymean N 0 a b ^ (2 * (n + 1)) = A ^ (n + 1) := by
    rw [Ymean_zero N hab, pow_mul, ← hA]
  unfold Ej
  rw [hY0]
  have hNpos : 0 < (N : ℝ) := by linarith
  have h10 : 0 < (N : ℝ) * (A ^ (n + 1) - ((N : ℝ) - 1) * B ^ (n + 1)) :=
    mul_pos hNpos (by linarith)
  nlinarith

lemma Pfun_inv (N : ℕ) (a b θ : ℝ) : Pfun N (-b) (-a) θ = Pfun N a b θ := by
  unfold Pfun
  have h0 : Real.cosh (Eent N 0 (-a) - Eent N 0 (-b)) = Real.cosh (Eent N 0 b - Eent N 0 a) := by
    rw [Eent_zero, Eent_zero, Eent_zero, Eent_zero]
    congr 1
    ring
  have hs : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (Real.cosh (Eent N k (-a) - Eent N k (-b)) * Real.cos (k * θ)) =
      ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (Real.cosh (Eent N k b - Eent N k a) * Real.cos (k * θ)) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 := Finset.mem_Ico.mp hk
    rw [Eent_neg (show k ≠ 0 by omega) hk1.2, Eent_neg (show k ≠ 0 by omega) hk1.2,
      show Eent N k a - Eent N k b = -(Eent N k b - Eent N k a) by ring, Real.cosh_neg]
  rw [h0, hs]

end WDB234P

/-! wDG run 7 (8 Dec): CORNER-(P) (dossier "wDG RUN 7" N14) — Schur-complement / discriminant argument, stated with
wDB's EChain objects (`WDB234P.qf`, `WDB234A.dd`, `WDB234P.pent`, `WDB234P.nuP`). -/

namespace WDG234C

open Finset Real WDB234A WDB234P

/-- real bilinear form of a square array -/
def bf {n : ℕ} (A : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) : ℝ := ∑ p, ∑ q, a p * A p q * b q

/-- ABSTRACT DISCRIMINANT LEMMA. If `A` is symmetric, `v` has total mass 1, `v A v = β`, `v A y = −⟨w, y⟩` and
`y A y ≥ κ‖y‖²` for every `y ⊥ 1`, and `‖w‖² ≤ β κ`, then `x A x ≥ 0` for every `x`. -/
theorem schur_disc {n : ℕ} (A : Fin n → Fin n → ℝ) (v w : Fin n → ℝ) (β κ : ℝ)
    (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hv : ∑ p, v p = 1) (hsym : ∀ p q, A p q = A q p)
    (hvv : bf A v v = β)
    (hcross : ∀ y : Fin n → ℝ, ∑ p, y p = 0 → bf A v y = - ∑ q, w q * y q)
    (hcnd : ∀ y : Fin n → ℝ, ∑ p, y p = 0 → κ * ∑ p, y p ^ 2 ≤ bf A y y)
    (hdisc : ∑ q, w q ^ 2 ≤ β * κ) (x : Fin n → ℝ) : 0 ≤ bf A x x := by
  set S := ∑ p, x p with hS
  set y : Fin n → ℝ := fun p => x p - S * v p with hy_def
  have hy : ∑ p, y p = 0 := by
    simp only [hy_def, Finset.sum_sub_distrib, ← Finset.mul_sum, hv, mul_one, hS, sub_self]
  have hxp : ∀ p, x p = S * v p + y p := by intro p; simp only [hy_def]; ring
  have hexp : bf A x x = S ^ 2 * bf A v v + 2 * S * bf A v y + bf A y y := by
    have e0 : bf A x x = ∑ p, ∑ q, (S * v p + y p) * A p q * (S * v q + y q) := by
      unfold bf; simp only [← hxp]
    have e1 : ∀ p q, (S * v p + y p) * A p q * (S * v q + y q)
        = S ^ 2 * (v p * A p q * v q) + S * (v p * A p q * y q) + S * (y p * A p q * v q)
          + y p * A p q * y q := by
      intro p q; ring
    have e2 : ∑ p, ∑ q, y p * A p q * v q = ∑ p, ∑ q, v p * A p q * y q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
      rw [hsym]; ring
    rw [e0]; simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold bf; rw [e2]; ring
  set c := ∑ q, w q * y q with hc
  set Y2 := ∑ p, y p ^ 2 with hY2
  have hY2nn : 0 ≤ Y2 := Finset.sum_nonneg (fun p _ => sq_nonneg (y p))
  have hcs : c ^ 2 ≤ (∑ q, w q ^ 2) * Y2 := Finset.sum_mul_sq_le_sq_mul_sq _ w y
  have h1 : c ^ 2 ≤ β * κ * Y2 := le_trans hcs (mul_le_mul_of_nonneg_right hdisc hY2nn)
  have h2 : S ^ 2 * c ^ 2 ≤ S ^ 2 * (β * κ * Y2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg S)
  have h3 : (2 * S * c) ^ 2 ≤ (S ^ 2 * β + κ * Y2) ^ 2 := by
    nlinarith [h2, sq_nonneg (S ^ 2 * β - κ * Y2)]
  have h4 : 0 ≤ S ^ 2 * β + κ * Y2 := by positivity
  have h5 : |2 * S * c| ≤ S ^ 2 * β + κ * Y2 := abs_le_of_sq_le_sq h3 h4
  have h6 := hcnd y hy
  rw [hexp, hvv, hcross y hy]
  nlinarith [le_abs_self (2 * S * c), h5, h6]

/-- boundary vector `(e_0 + e_m)/2` on `Fin (m+1)` -/
noncomputable def vv (m : ℕ) (p : Fin (m + 1)) : ℝ :=
  (if p = 0 then 1 / 2 else 0) + (if p = Fin.last m then 1 / 2 else 0)

/-- `w_q = Y_q + Y_{m−q}` for `0 < q < m`, `w_0 = w_m = 0` -/
def ww (m : ℕ) (Y : ℕ → ℝ) (q : Fin (m + 1)) : ℝ :=
  if q.val = 0 ∨ q.val = m then 0 else Y q.val + Y (m - q.val)

/-- profile of `m·Toep(ρ)`: `a 0 = m`, `a k = m − k − 2 Y_k` -/
def aa (m : ℕ) (Y : ℕ → ℝ) (k : ℕ) : ℝ := if k = 0 then (m : ℝ) else (m : ℝ) - k - 2 * Y k

lemma sum_vv_mul {m : ℕ} (g : Fin (m + 1) → ℝ) : ∑ p, vv m p * g p = (g 0 + g (Fin.last m)) / 2 := by
  simp only [vv, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

lemma dd_zero_left' {m : ℕ} (q : Fin (m + 1)) : dd (0 : Fin (m + 1)).1 q.1 = q.1 := by
  unfold dd; simp

lemma dd_last_left' {m : ℕ} (q : Fin (m + 1)) : dd (Fin.last m).1 q.1 = m - q.1 := by
  have hq := q.isLt; unfold dd; simp only [Fin.val_last]; omega

lemma dd_comm' (p q : ℕ) : dd p q = dd q p := by unfold dd; omega

lemma dd_eq_zero' {m : ℕ} (p q : Fin (m + 1)) : dd p.1 q.1 = 0 ↔ p = q := by
  unfold dd; constructor
  · intro h; exact Fin.ext (by omega)
  · intro h; rw [h]; omega

lemma aa_m {m : ℕ} (hm : 1 ≤ m) (Y : ℕ → ℝ) (hYm : Y m = 0) : aa m Y m = 0 := by
  unfold aa; rw [if_neg (by omega), hYm]; ring

lemma row_sum {m : ℕ} (hm : 1 ≤ m) (Y : ℕ → ℝ) (hYm : Y m = 0) (q : Fin (m + 1)) :
    (aa m Y (dd (0 : Fin (m + 1)).1 q.1) + aa m Y (dd (Fin.last m).1 q.1)) / 2 = (m : ℝ) / 2 - ww m Y q := by
  have hq := q.isLt
  rw [dd_zero_left', dd_last_left']
  by_cases h0 : q.val = 0
  · rw [h0, Nat.sub_zero, aa_m hm Y hYm]; unfold ww aa; rw [if_pos (Or.inl h0), if_pos rfl]; ring
  by_cases hmq : q.val = m
  · rw [hmq, Nat.sub_self, aa_m hm Y hYm]; unfold ww aa; rw [if_pos (Or.inr hmq), if_pos rfl]; ring
  · unfold ww aa
    rw [if_neg h0, if_neg (by omega : m - q.val ≠ 0), if_neg (by tauto)]
    rw [Nat.cast_sub (by omega : q.val ≤ m)]; ring

/-- **CORNER-(P), Toeplitz instance** (in `qf` form). Hypotheses: `Y_m = 0`, `Y_0 ≥ 0`, window CND of `k ↦ k/2 + Y_k`
(natural value `Y_0` at `0`), discriminant `Σ_q (w_q − c)² ≤ m·Y_0` (any constant `c`, e.g. the mean of `w`).
Conclusion: `Toep(a)` with `a 0 = m`, `a k = m − k − 2Y_k` is positive semidefinite. -/
theorem cornerP_qf (m : ℕ) (hm : 1 ≤ m) (Y : ℕ → ℝ) (hYm : Y m = 0) (hY0 : 0 ≤ Y 0)
    (hcnd : ∀ y : Fin (m + 1) → ℝ, ∑ p, y p = 0 → qf (fun k => (k : ℝ) / 2 + Y k) y ≤ 0)
    (c : ℝ) (hdisc : ∑ q, (ww m Y q - c) ^ 2 ≤ (m : ℝ) * Y 0) (x : Fin (m + 1) → ℝ) :
    0 ≤ qf (aa m Y) x := by
  set A : Fin (m + 1) → Fin (m + 1) → ℝ := fun p q => aa m Y (dd p.1 q.1) with hA
  have hqf : ∀ z : Fin (m + 1) → ℝ, qf (aa m Y) z = bf A z z := by
    intro z; unfold qf bf; refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_)); ring
  have hsym : ∀ p q, A p q = A q p := by intro p q; simp only [hA]; rw [dd_comm']
  have hv : ∑ p, vv m p = 1 := by
    have := sum_vv_mul (m := m) (fun _ => (1 : ℝ)); simp only [mul_one] at this; rw [this]; ring
  have hvv : bf A (vv m) (vv m) = (m : ℝ) / 2 := by
    unfold bf
    have e : ∀ p, ∑ q, vv m p * A p q * vv m q = vv m p * ((A p 0 + A p (Fin.last m)) / 2) := by
      intro p
      have h := sum_vv_mul (m := m) (fun q => vv m p * A p q)
      have h' : ∑ q, vv m p * A p q * vv m q = ∑ q, vv m q * (vv m p * A p q) :=
        Finset.sum_congr rfl (fun q _ => by ring)
      rw [h', h]; ring
    simp only [e]
    rw [sum_vv_mul (fun p => (A p 0 + A p (Fin.last m)) / 2)]
    have e1 : A 0 (Fin.last m) = 0 := by
      simp only [hA]; rw [dd_zero_left', Fin.val_last, aa_m hm Y hYm]
    have e2 : A (Fin.last m) 0 = 0 := by rw [hsym]; exact e1
    have e3 : A 0 0 = m := by simp only [hA]; rw [dd_zero_left']; simp [aa]
    have e4 : A (Fin.last m) (Fin.last m) = m := by
      simp only [hA]; rw [dd_last_left', Fin.val_last, Nat.sub_self]; simp [aa]
    rw [e1, e2, e3, e4]; ring
  have hcross : ∀ y : Fin (m + 1) → ℝ, ∑ p, y p = 0 →
      bf A (vv m) y = - ∑ q, (ww m Y q - c) * y q := by
    intro y hy
    unfold bf
    rw [Finset.sum_comm]
    have e : ∀ q, ∑ p, vv m p * A p q * y q = ((m : ℝ) / 2 - ww m Y q) * y q := by
      intro q
      have h := sum_vv_mul (m := m) (fun p => A p q * y q)
      have h' : ∑ p, vv m p * A p q * y q = ∑ p, vv m p * (A p q * y q) :=
        Finset.sum_congr rfl (fun p _ => by ring)
      rw [h', h, ← row_sum hm Y hYm q]
      simp only [hA]
      rw [dd_comm' (0 : Fin (m + 1)).1 q.1, dd_comm' (Fin.last m).1 q.1]; ring
    simp only [e]
    have e1 : ∑ q, (ww m Y q - c) * y q = ∑ q, ww m Y q * y q - c * ∑ q, y q := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun q _ => ?_); ring
    have e2 : ∑ q, ((m : ℝ) / 2 - ww m Y q) * y q = (m : ℝ) / 2 * ∑ q, y q - ∑ q, ww m Y q * y q := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun q _ => ?_); ring
    rw [e1, e2, hy]; ring
  have hcndA : ∀ y : Fin (m + 1) → ℝ, ∑ p, y p = 0 → (2 * Y 0) * ∑ p, y p ^ 2 ≤ bf A y y := by
    intro y hy
    have hsplit : ∀ p q, y p * A p q * y q = (m : ℝ) * (y p * y q)
        - 2 * (y p * y q * ((dd p.1 q.1 : ℝ) / 2 + Y (dd p.1 q.1)))
        + (if p = q then 2 * Y 0 * (y p * y q) else 0) := by
      intro p q; simp only [hA]; unfold aa
      by_cases h : p = q
      · have h0 : dd p.1 q.1 = 0 := (dd_eq_zero' p q).2 h
        rw [if_pos h0, if_pos h, h0]; push_cast; ring
      · have h0 : dd p.1 q.1 ≠ 0 := fun h' => h ((dd_eq_zero' p q).1 h')
        rw [if_neg h0, if_neg h]; ring
    have hS1 : ∑ p, ∑ q, y p * A p q * y q = ∑ p, ∑ q, ((m : ℝ) * (y p * y q))
        - 2 * ∑ p, ∑ q, (y p * y q * ((dd p.1 q.1 : ℝ) / 2 + Y (dd p.1 q.1)))
        + ∑ p, ∑ q, (if p = q then 2 * Y 0 * (y p * y q) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun q _ => hsplit p q)
    have hT1 : ∑ p, ∑ q, ((m : ℝ) * (y p * y q)) = 0 := by
      have e : ∑ p, ∑ q, ((m : ℝ) * (y p * y q)) = (m : ℝ) * ((∑ p, y p) * (∑ q, y q)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.mul_sum]
      rw [e, hy]; ring
    have hT3 : ∑ p, ∑ q, (if p = q then 2 * Y 0 * (y p * y q) else 0) = 2 * Y 0 * ∑ p, y p ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      ring
    have hc := hcnd y hy
    simp only [qf] at hc
    unfold bf
    rw [hS1, hT1, hT3]
    linarith
  have hdisc' : ∑ q, (ww m Y q - c) ^ 2 ≤ (m : ℝ) / 2 * (2 * Y 0) := by linarith
  have h := schur_disc A (vv m) (fun q => ww m Y q - c) ((m : ℝ) / 2) (2 * Y 0) (by linarith) (by positivity)
    hv hsym hvv hcross hcndA hdisc' x
  rw [hqf]; exact h

end WDG234C

/-! wDG run 7 part 2: bridge to EChain's `pent`/`nuP` (single σ) and the PATH version in EChain's `Ej` terms. -/

namespace WDG234C

open Finset Real WDB234A WDB234P

/-- defect `Y_k(σ) = (m − k)/2 − ν_k(σ)` (`N = m+1`; natural value at `k = 0`) -/
noncomputable def Yd (N : ℕ) (σ : ℝ) (k : ℕ) : ℝ := ((N : ℝ) - 1 - k) / 2 - nuP N k σ

lemma aa_Yd (m : ℕ) (σ : ℝ) (k : ℕ) : aa m (Yd (m + 1) σ) k = 2 * pent (m + 1) σ k := by
  unfold aa Yd pent
  by_cases h : k = 0
  · rw [if_pos h, if_pos h]; push_cast; ring
  · rw [if_neg h, if_neg h]; push_cast; ring

lemma Yd_m (m : ℕ) (σ : ℝ) : Yd (m + 1) σ m = 0 := by
  have hD : coefD (m + 1) m σ = 0 := by
    unfold coefD
    rw [show m + 1 - m = 1 by omega, Finset.sum_range_one]
    simp
  unfold Yd nuP
  rw [hD, zero_div]
  push_cast; ring

/-- **CORNER-(P), single σ, EChain form**: window CND of `ν(σ)` (`qf(ν) ≥ 0` on `1^⊥`), `Y_0 ≥ 0` and the discriminant
condition `Σ_q (w_q − c)² ≤ m·Y_0` ⇒ `Toep(pent(σ))` is positive semidefinite. -/
theorem cornerP_pent (m : ℕ) (hm : 1 ≤ m) (σ : ℝ) (hY0 : 0 ≤ Yd (m + 1) σ 0)
    (hcnd : ∀ y : Fin (m + 1) → ℝ, ∑ p, y p = 0 → 0 ≤ qf (fun k => nuP (m + 1) k σ) y)
    (c : ℝ) (hdisc : ∑ q, (ww m (Yd (m + 1) σ) q - c) ^ 2 ≤ (m : ℝ) * Yd (m + 1) σ 0)
    (x : Fin (m + 1) → ℝ) : 0 ≤ qf (pent (m + 1) σ) x := by
  have hcnd' : ∀ y : Fin (m + 1) → ℝ, ∑ p, y p = 0 →
      qf (fun k => (k : ℝ) / 2 + Yd (m + 1) σ k) y ≤ 0 := by
    intro y hy
    have e : qf (fun k => (k : ℝ) / 2 + Yd (m + 1) σ k) y =
        qf (fun _ => (m : ℝ) / 2 * 1) y - qf (fun k => nuP (m + 1) k σ) y := by
      rw [qf_sub]
      refine qf_congr (fun k _ => ?_) y
      unfold Yd; push_cast; ring
    rw [e, qf_smul, qf_ones, hy]
    have := hcnd y hy
    nlinarith
  have h := cornerP_qf m hm (Yd (m + 1) σ) (Yd_m m σ) hY0 hcnd' c hdisc x
  have e2 : qf (aa m (Yd (m + 1) σ)) x = 2 * qf (pent (m + 1) σ) x := by
    rw [← qf_smul]
    exact qf_congr (fun k _ => aa_Yd m σ k) x
  rw [e2] at h
  linarith

/-- path integral: if every `Toep(pent(e^u))`, `u ∈ [a, b]`, is PSD, so is `Toep(E(b) − E(a))`. -/
lemma qfZ_nonneg {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hP : ∀ u, a ≤ u → u ≤ b → ∀ x : Fin N → ℝ, 0 ≤ qf (pent N (Real.exp u)) x) (x : Fin N → ℝ) :
    0 ≤ qf (fun k => Eent N k b - Eent N k a) x := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp [qf]
  · have hd : ∀ t, HasDerivAt (fun s => qf (fun k => Eent N k s - Eent N k a) x)
        (qf (pent N (Real.exp t)) x) t :=
      fun t => hasDerivAt_qf x (fun k hk => (hasDerivAt_Eent hk t).sub_const (Eent N k a))
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope
      (fun s => qf (fun k => Eent N k s - Eent N k a) x) (fun t => qf (pent N (Real.exp t)) x) h
      (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
    have h0 : qf (fun k => Eent N k a - Eent N k a) x = 0 := by simp [qf]
    have h1 := hP c hc.1.le hc.2.le x
    rw [hcd, h0, sub_zero] at h1
    have hba : 0 < b - a := sub_pos.mpr h
    exact (div_nonneg_iff.mp h1).elim (fun hh => hh.1) (fun hh => by linarith [hh.2])

/-- **CORNER ⇒ LEMMA (E) on the path**: if `Toep(pent(e^u))` is PSD for every `u ∈ [a, b]`, then `E_j(θ) ≥ 0` for every `j`, `θ`. -/
theorem cornerE {N : ℕ} {a b : ℝ} (hab : a < b)
    (hP : ∀ u, a ≤ u → u ≤ b → ∀ x : Fin N → ℝ, 0 ≤ qf (pent N (Real.exp u)) x) (j : ℕ) (θ : ℝ) :
    0 ≤ Ej N a b j θ := by
  have hZ : (tmat N (fun k => Eent N k b - Eent N k a)).PosSemidef := psd_tmat (qfZ_nonneg hab.le hP)
  have hpow := psd_pow hZ (2 * j)
  have hF := fejer_qf N (fun k => (Eent N k b - Eent N k a) ^ (2 * j)) θ
  beta_reduce at hF
  have hE' : 0 ≤ (b - a) ^ (2 * j) * Ej N a b j θ := by
    rw [← Eprime_eq N hab j θ, hF]
    exact add_nonneg (qf_nonneg_of_psd hpow _) (qf_nonneg_of_psd hpow _)
  have hτ : 0 < (b - a) ^ (2 * j) := pow_pos (sub_pos.mpr hab) _
  rcases le_or_gt 0 (Ej N a b j θ) with h | h
  · exact h
  · exfalso
    have := mul_neg_of_pos_of_neg hτ h
    linarith

/-- **CORNER THEOREM (EChain terms, hypotheses per σ on the path)**: window CND (named hypothesis), `Y_0 ≥ 0` and the
discriminant condition at every `σ = e^u`, `u ∈ [a, b]` ⇒ `E_j(θ) ≥ 0` for all `j`, `θ`. -/
theorem cornerE_main (m : ℕ) (hm : 1 ≤ m) {a b : ℝ} (hab : a < b)
    (hcnd : ∀ u, a ≤ u → u ≤ b → ∀ y : Fin (m + 1) → ℝ, ∑ p, y p = 0 →
      0 ≤ qf (fun k => nuP (m + 1) k (Real.exp u)) y)
    (hY0 : ∀ u, a ≤ u → u ≤ b → 0 ≤ Yd (m + 1) (Real.exp u) 0)
    (hdisc : ∀ u, a ≤ u → u ≤ b → ∃ c : ℝ,
      ∑ q, (ww m (Yd (m + 1) (Real.exp u)) q - c) ^ 2 ≤ (m : ℝ) * Yd (m + 1) (Real.exp u) 0)
    (j : ℕ) (θ : ℝ) : 0 ≤ Ej (m + 1) a b j θ := by
  refine cornerE hab (fun u hu1 hu2 x => ?_) j θ
  obtain ⟨c, hc⟩ := hdisc u hu1 hu2
  exact cornerP_pent m hm (Real.exp u) (hY0 u hu1 hu2) (hcnd u hu1 hu2) c hc x

end WDG234C

/-! wDG run 7 part 3: elementary Stein bounds for the defect `Y_k(σ)` (dossier N15/N18/N19), all by hand, no numerics. -/

namespace WDG234C

open Finset Real WDB234A WDB234P

lemma shift1 (W : ℕ → ℝ) (n : ℕ) :
    ∑ q ∈ range (n + 1), (q : ℝ) * W q = ∑ q ∈ range n, ((q : ℝ) + 1) * W (q + 1) := by
  rw [Finset.sum_range_succ']; simp

lemma stein_upper (W : ℕ → ℝ) (n : ℕ) (μ : ℝ) (hμ : 0 ≤ μ) (hW : ∀ q, 0 ≤ W q)
    (h : ∀ q, q < n → ((q : ℝ) + 1) * W (q + 1) ≤ μ * W q) :
    ∑ q ∈ range (n + 1), (q : ℝ) * W q ≤ μ * ∑ q ∈ range (n + 1), W q := by
  rw [shift1]
  calc ∑ q ∈ range n, ((q : ℝ) + 1) * W (q + 1) ≤ ∑ q ∈ range n, μ * W q :=
        Finset.sum_le_sum (fun q hq => h q (Finset.mem_range.mp hq))
    _ = μ * ∑ q ∈ range n, W q := by rw [Finset.mul_sum]
    _ ≤ μ * ∑ q ∈ range (n + 1), W q := by
        apply mul_le_mul_of_nonneg_left _ hμ
        rw [Finset.sum_range_succ]; linarith [hW n]

lemma cs_inv (s : Finset ℕ) (W : ℕ → ℝ) (hW : ∀ q, 0 ≤ W q) :
    (∑ q ∈ s, W q) ^ 2 ≤ (∑ q ∈ s, W q / ((q : ℝ) + 1)) * ∑ q ∈ s, W q * ((q : ℝ) + 1) := by
  have hq : ∀ q : ℕ, (0 : ℝ) < (q : ℝ) + 1 := fun q => by positivity
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun q => Real.sqrt (W q / ((q : ℝ) + 1)))
    (fun q => Real.sqrt (W q * ((q : ℝ) + 1)))
  have e1 : ∀ q : ℕ, Real.sqrt (W q / ((q : ℝ) + 1)) * Real.sqrt (W q * ((q : ℝ) + 1)) = W q := by
    intro q
    rw [← Real.sqrt_mul (div_nonneg (hW q) (hq q).le)]
    have : W q / ((q : ℝ) + 1) * (W q * ((q : ℝ) + 1)) = W q * W q := by
      rw [div_mul_eq_mul_div, div_eq_iff (hq q).ne']; ring
    rw [this, Real.sqrt_mul_self (hW q)]
  have e2 : ∀ q : ℕ, Real.sqrt (W q / ((q : ℝ) + 1)) ^ 2 = W q / ((q : ℝ) + 1) :=
    fun q => Real.sq_sqrt (div_nonneg (hW q) (hq q).le)
  have e3 : ∀ q : ℕ, Real.sqrt (W q * ((q : ℝ) + 1)) ^ 2 = W q * ((q : ℝ) + 1) :=
    fun q => Real.sq_sqrt (mul_nonneg (hW q) (hq q).le)
  simp only [e1, e2, e3] at h
  exact h

lemma stein_lower (W : ℕ → ℝ) (n : ℕ) (μ m : ℝ) (hμ : 0 ≤ μ) (hm : 0 < m) (hW : ∀ q, 0 ≤ W q)
    (h : ∀ q, q < n → μ * (W q * (1 - 2 * (q : ℝ) / m) / ((q : ℝ) + 1)) ≤ ((q : ℝ) + 1) * W (q + 1))
    (hlast : 1 - 2 * (n : ℝ) / m ≤ 0) :
    μ * (∑ q ∈ range (n + 1), W q / ((q : ℝ) + 1) - 2 / m * ∑ q ∈ range (n + 1), W q)
      ≤ ∑ q ∈ range (n + 1), (q : ℝ) * W q := by
  have hq1 : ∀ q : ℕ, (0 : ℝ) < (q : ℝ) + 1 := fun q => by positivity
  have key : ∀ q : ℕ, μ * (W q / ((q : ℝ) + 1) - 2 / m * W q) ≤ μ * (W q * (1 - 2 * (q : ℝ) / m) / ((q : ℝ) + 1)) := by
    intro q
    apply mul_le_mul_of_nonneg_left _ hμ
    have h1 : W q * (q : ℝ) / ((q : ℝ) + 1) ≤ W q := by
      rw [div_le_iff₀ (hq1 q)]; nlinarith [hW q]
    have e : W q * (1 - 2 * (q : ℝ) / m) / ((q : ℝ) + 1) =
        W q / ((q : ℝ) + 1) - 2 / m * (W q * (q : ℝ) / ((q : ℝ) + 1)) := by
      field_simp <;> ring
    rw [e]
    have h2 : 0 ≤ 2 / m := by positivity
    nlinarith
  have hlastt : μ * (W n * (1 - 2 * (n : ℝ) / m) / ((n : ℝ) + 1)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hμ
    apply div_nonpos_of_nonpos_of_nonneg _ (hq1 n).le
    exact mul_nonpos_of_nonneg_of_nonpos (hW n) hlast
  calc μ * (∑ q ∈ range (n + 1), W q / ((q : ℝ) + 1) - 2 / m * ∑ q ∈ range (n + 1), W q)
      = ∑ q ∈ range (n + 1), μ * (W q / ((q : ℝ) + 1) - 2 / m * W q) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ ∑ q ∈ range (n + 1), μ * (W q * (1 - 2 * (q : ℝ) / m) / ((q : ℝ) + 1)) :=
        Finset.sum_le_sum (fun q _ => key q)
    _ ≤ ∑ q ∈ range n, μ * (W q * (1 - 2 * (q : ℝ) / m) / ((q : ℝ) + 1)) := by
        rw [Finset.sum_range_succ]; linarith
    _ ≤ ∑ q ∈ range n, ((q : ℝ) + 1) * W (q + 1) :=
        Finset.sum_le_sum (fun q hq => h q (Finset.mem_range.mp hq))
    _ = ∑ q ∈ range (n + 1), (q : ℝ) * W q := (shift1 W n).symm

/-- weights of the defect law: `W_q = C(m,q) C(m,k+q) σ^(m−k−q)` -/
noncomputable def Wt (m k : ℕ) (σ : ℝ) (q : ℕ) : ℝ :=
  (m.choose q : ℝ) * (m.choose (k + q) : ℝ) * σ ^ (m - k - q)

lemma Wt_nonneg (m k : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (q : ℕ) : 0 ≤ Wt m k σ q := by
  unfold Wt; positivity

lemma coef_Wt {m k : ℕ} (hk : k ≤ m) (σ : ℝ) : coef (m + 1) k σ = ∑ q ∈ range (m - k + 1), Wt m k σ q := by
  unfold coef Wt
  rw [show m + 1 - k = m - k + 1 by omega, show m + 1 - 1 = m by omega]

lemma coefD_Wt {m k : ℕ} (hk : k ≤ m) (σ : ℝ) :
    coefD (m + 1) k σ = ∑ q ∈ range (m - k + 1), ((m : ℝ) - k - q) * Wt m k σ q := by
  unfold coefD Wt
  rw [show m + 1 - k = m - k + 1 by omega, show m + 1 - 1 = m by omega]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hq' : q ≤ m - k := by have := Finset.mem_range.mp hq; omega
  rw [show m - k - q = m - (k + q) by omega, Nat.cast_sub (by omega : k + q ≤ m)]
  push_cast; ring

/-- `Y_k(σ)` is the mean of `q` under the weights `W_q`. -/
lemma Yd_eq {m k : ℕ} (hk : k ≤ m) {σ : ℝ} (hσ : 0 ≤ σ) :
    Yd (m + 1) σ k = (∑ q ∈ range (m - k + 1), (q : ℝ) * Wt m k σ q) / ∑ q ∈ range (m - k + 1), Wt m k σ q := by
  have hZ : 0 < coef (m + 1) k σ := coef_pos (by omega) hσ
  have hZ' := hZ; rw [coef_Wt hk] at hZ'
  unfold Yd nuP
  rw [coefD_Wt hk, coef_Wt hk]
  have e : ∑ q ∈ range (m - k + 1), ((m : ℝ) - k - q) * Wt m k σ q =
      ((m : ℝ) - k) * ∑ q ∈ range (m - k + 1), Wt m k σ q - ∑ q ∈ range (m - k + 1), (q : ℝ) * Wt m k σ q := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun q _ => by ring)
  rw [e]
  push_cast
  field_simp <;> ring

/-- ratio identity `(q+1) W_{q+1} (k+q+1) σ = W_q (m−q)(m−k−q)` for `q < m − k`. -/
lemma Wt_ratio {m k q : ℕ} (hq : q < m - k) (σ : ℝ) :
    ((q : ℝ) + 1) * Wt m k σ (q + 1) * ((k : ℝ) + q + 1) * σ = Wt m k σ q * ((m : ℝ) - q) * ((m : ℝ) - k - q) := by
  have hc1 : (m.choose (q + 1) : ℝ) * ((q : ℝ) + 1) = (m.choose q : ℝ) * ((m : ℝ) - q) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq m q)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
    rw [Nat.cast_sub (by omega : q ≤ m)] at h
    exact h
  have hc2 : (m.choose (k + q + 1) : ℝ) * ((k : ℝ) + q + 1) = (m.choose (k + q) : ℝ) * ((m : ℝ) - k - q) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq m (k + q))
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
    rw [Nat.cast_sub (by omega : k + q ≤ m)] at h
    push_cast at h
    linarith
  have hp : σ ^ (m - k - q) = σ ^ (m - k - (q + 1)) * σ := by
    rw [← pow_succ]; congr 1; omega
  unfold Wt
  rw [show k + (q + 1) = k + q + 1 by omega, hp]
  calc ((q : ℝ) + 1) * ((m.choose (q + 1) : ℝ) * (m.choose (k + q + 1) : ℝ) * σ ^ (m - k - (q + 1))) *
        ((k : ℝ) + q + 1) * σ
      = ((m.choose (q + 1) : ℝ) * ((q : ℝ) + 1)) * ((m.choose (k + q + 1) : ℝ) * ((k : ℝ) + q + 1)) *
          (σ ^ (m - k - (q + 1)) * σ) := by ring
    _ = ((m.choose q : ℝ) * ((m : ℝ) - q)) * ((m.choose (k + q) : ℝ) * ((m : ℝ) - k - q)) *
          (σ ^ (m - k - (q + 1)) * σ) := by rw [hc1, hc2]
    _ = _ := by ring

/-- **STEIN UPPER BOUND**: `Y_k(σ) ≤ λ²/(k+1)`, `λ² = m²/σ`. -/
lemma Yd_upper {m k : ℕ} (hk : k ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    Yd (m + 1) σ k ≤ (m : ℝ) ^ 2 / (((k : ℝ) + 1) * σ) := by
  have hW := Wt_nonneg m k hσ.le
  have hZ : 0 < ∑ q ∈ range (m - k + 1), Wt m k σ q := by rw [← coef_Wt hk]; exact coef_pos (by omega) hσ.le
  rw [Yd_eq hk hσ.le, div_le_iff₀ hZ]
  apply stein_upper _ _ _ (by positivity) hW
  intro q hq
  have hr := Wt_ratio hq σ
  have hq' : (q : ℝ) + 1 ≤ m - k := by
    have : q + 1 ≤ m - k := hq
    have h2 : ((q + 1 : ℕ) : ℝ) ≤ ((m - k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [Nat.cast_sub hk] at h2; linarith
  have hA : 0 ≤ ((q : ℝ) + 1) * Wt m k σ (q + 1) := mul_nonneg (by positivity) (hW _)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h1 : ((q : ℝ) + 1) * Wt m k σ (q + 1) * (((k : ℝ) + 1) * σ) ≤
      ((q : ℝ) + 1) * Wt m k σ (q + 1) * (((k : ℝ) + q + 1) * σ) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hA
  have hr' : ((q : ℝ) + 1) * Wt m k σ (q + 1) * (((k : ℝ) + q + 1) * σ) =
      Wt m k σ q * ((m : ℝ) - q) * ((m : ℝ) - k - q) := by rw [← hr]; ring
  have h2 : Wt m k σ q * ((m : ℝ) - q) * ((m : ℝ) - k - q) ≤ (m : ℝ) ^ 2 * Wt m k σ q := by
    have hmq : 0 ≤ (m : ℝ) - q := by linarith
    have hmkq : 0 ≤ (m : ℝ) - k - q := by linarith
    have hprod : ((m : ℝ) - q) * ((m : ℝ) - k - q) ≤ (m : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hprod (hW q)
    nlinarith
  calc ((q : ℝ) + 1) * Wt m k σ (q + 1) * (((k : ℝ) + 1) * σ)
      ≤ ((q : ℝ) + 1) * Wt m k σ (q + 1) * (((k : ℝ) + q + 1) * σ) := h1
    _ = Wt m k σ q * ((m : ℝ) - q) * ((m : ℝ) - k - q) := hr'
    _ ≤ (m : ℝ) ^ 2 * Wt m k σ q := h2

lemma Yd0_low {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    (m : ℝ) ^ 2 / σ * (1 - 2 * (Yd (m + 1) σ 0 + 1) / m) ≤ Yd (m + 1) σ 0 * (Yd (m + 1) σ 0 + 1) := by
  have hW := Wt_nonneg m 0 hσ.le
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set Z := ∑ q ∈ range (m - 0 + 1), Wt m 0 σ q with hZdef
  set M := ∑ q ∈ range (m - 0 + 1), (q : ℝ) * Wt m 0 σ q with hMdef
  set T := ∑ q ∈ range (m - 0 + 1), Wt m 0 σ q / ((q : ℝ) + 1) with hTdef
  have hZ : 0 < Z := by rw [hZdef, ← coef_Wt (Nat.zero_le m)]; exact coef_pos (by omega) hσ.le
  set μ := (m : ℝ) ^ 2 / σ with hμdef
  have hμ : 0 ≤ μ := by positivity
  have hlow : μ * (T - 2 / m * Z) ≤ M := by
    apply stein_lower _ (m - 0) μ (m : ℝ) hμ hm0 hW
    · intro q hq
      have hr := Wt_ratio (k := 0) hq σ
      simp only [Nat.cast_zero, zero_add, sub_zero] at hr
      have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have hA : ((q : ℝ) + 1) * Wt m 0 σ (q + 1) = Wt m 0 σ q * ((m : ℝ) - q) ^ 2 / (((q : ℝ) + 1) * σ) := by
        rw [eq_div_iff (by positivity)]; nlinarith [hr]
      rw [hA, hμdef]
      have lhs_eq : (m : ℝ) ^ 2 / σ * (Wt m 0 σ q * (1 - 2 * (q : ℝ) / m) / ((q : ℝ) + 1)) =
          Wt m 0 σ q * ((m : ℝ) ^ 2 - 2 * m * q) / (((q : ℝ) + 1) * σ) := by
        field_simp <;> ring
      rw [lhs_eq]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg (hW q) (sq_nonneg (q : ℝ))]
    · have e : (((m - 0 : ℕ) : ℝ)) = (m : ℝ) := by simp
      rw [e, mul_div_assoc, div_self hm0.ne']; norm_num
  have hcs := cs_inv (range (m - 0 + 1)) (Wt m 0 σ) hW
  have hsum : ∑ q ∈ range (m - 0 + 1), Wt m 0 σ q * ((q : ℝ) + 1) = M + Z := by
    rw [hMdef, hZdef, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun q _ => by ring)
  rw [hsum] at hcs
  have hY : Yd (m + 1) σ 0 = M / Z := Yd_eq (Nat.zero_le m) hσ.le
  have hMZ : M = Yd (m + 1) σ 0 * Z := by rw [hY]; exact (div_mul_cancel₀ M hZ.ne').symm
  set Y := Yd (m + 1) σ 0
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun q _ => mul_nonneg (Nat.cast_nonneg q) (hW q))
  have key : μ * (Z ^ 2 - 2 / m * Z * (M + Z)) ≤ M * (M + Z) := by
    have h1 : μ * Z ^ 2 ≤ μ * (T * (M + Z)) := mul_le_mul_of_nonneg_left hcs hμ
    have h2 : μ * T ≤ M + μ * (2 / m * Z) := by linarith
    have h3 : μ * T * (M + Z) ≤ (M + μ * (2 / m * Z)) * (M + Z) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    nlinarith
  rw [hMZ] at key
  have hZ2 : 0 < Z ^ 2 := by positivity
  have h4 : Z ^ 2 * (μ * (1 - 2 * (Y + 1) / m)) ≤ Z ^ 2 * (Y * (Y + 1)) := by
    have e1 : Z ^ 2 * (μ * (1 - 2 * (Y + 1) / m)) = μ * (Z ^ 2 - 2 / m * Z * (Y * Z + Z)) := by ring
    have e2 : Z ^ 2 * (Y * (Y + 1)) = Y * Z * (Y * Z + Z) := by ring
    rw [e1, e2]; exact key
  exact le_of_mul_le_mul_left h4 hZ2

lemma Yd_nonneg {m k : ℕ} (hk : k ≤ m) {σ : ℝ} (hσ : 0 < σ) : 0 ≤ Yd (m + 1) σ k := by
  have hW := Wt_nonneg m k hσ.le
  rw [Yd_eq hk hσ.le]
  apply div_nonneg
  · exact Finset.sum_nonneg (fun q _ => mul_nonneg (Nat.cast_nonneg q) (hW q))
  · exact Finset.sum_nonneg (fun q _ => hW q)

end WDG234C

/-! wDG run 7 part 4: the cell-free discriminant algebra (dossier N19 (b)) and the FINAL CORNER THEOREM in EChain terms:
`m ≥ 30`, every `σ = e^u` on the path with `λ⁴ ≤ 0.52·m` (`λ = m/√σ`, i.e. `m³ ≤ 0.52 σ²`), window CND (named hypothesis)
⇒ `E_j(θ) ≥ 0` for all `j`, `θ`. Interface agreed with wDH (manager 09:44): `L0(m) := (2/3)(0.52 m)^{1/4}`. -/

namespace WDG234C

open Finset Real WDB234A WDB234P

lemma inv_sq_sum (M : ℕ) : ∑ q ∈ range M, (1 : ℝ) / ((q : ℝ) + 2) ^ 2 ≤ 25 / 36 := by
  have key : ∀ M : ℕ, 2 ≤ M → ∑ q ∈ range M, (1 : ℝ) / ((q : ℝ) + 2) ^ 2 ≤ 25 / 36 - 1 / ((M : ℝ) + 1) := by
    intro M hM
    induction M with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_ge n 2 with h | h
      · have hn : n = 1 := by omega
        subst hn; norm_num [Finset.sum_range_succ]
      · rw [Finset.sum_range_succ]
        have h0 := ih h
        have hn : (2 : ℝ) ≤ n := by exact_mod_cast h
        have h1 : (1 : ℝ) / ((n : ℝ) + 2) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
          rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have e : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
        rw [e]
        linarith
  rcases Nat.lt_or_ge M 2 with h | h
  · interval_cases M <;> norm_num [Finset.sum_range_succ]
  · have := key M h
    have h2 : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
    linarith

/-- the interior `w`-sum: `Σ_q w_q² ≤ (43/18) L²` when `0 ≤ Y_q ≤ L/(q+1)` (`w_q = Y_q + Y_{m−q}`, `w_0 = w_m = 0`). -/
lemma ww_sum_bound (m : ℕ) (hm : 2 ≤ m) (Y : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hYn : ∀ q, q ≤ m → 0 ≤ Y q) (hYu : ∀ q, 1 ≤ q → q ≤ m → Y q ≤ L / ((q : ℝ) + 1)) :
    ∑ q : Fin (m + 1), (ww m Y q - 0) ^ 2 ≤ 43 / 18 * L ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  set g : ℕ → ℝ := fun q => if q = 0 ∨ q = n + 2 then 0 else (Y q + Y (n + 2 - q)) ^ 2 with hg
  have e0 : ∑ q : Fin (n + 2 + 1), (ww (n + 2) Y q - 0) ^ 2 = ∑ q ∈ range (n + 2 + 1), g q := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [ww, hg, sub_zero]
    split_ifs <;> simp
  rw [e0, Finset.sum_range_succ, Finset.sum_range_succ']
  have g0 : g 0 = 0 := by simp [hg]
  have gm : g (n + 2) = 0 := by simp [hg]
  rw [g0, gm, add_zero, add_zero]
  have hb : ∀ q ∈ range (n + 1), g (q + 1) ≤
      L ^ 2 * (1 / ((q : ℝ) + 2) ^ 2 + 1 / (((n - q : ℕ) : ℝ) + 2) ^ 2 + 1 / ((n : ℝ) + 2)) := by
    intro q hq
    have hq' : q ≤ n := by have := Finset.mem_range.mp hq; omega
    have hgq : g (q + 1) = (Y (q + 1) + Y (n + 2 - (q + 1))) ^ 2 := by
      simp only [hg]; rw [if_neg (by omega)]
    rw [hgq]
    have hc : ((n - q : ℕ) : ℝ) = (n : ℝ) - q := Nat.cast_sub hq'
    have hidx : n + 2 - (q + 1) = (n - q) + 1 := by omega
    rw [hidx]
    have hA := hYu (q + 1) (by omega) (by omega)
    have hB := hYu (n - q + 1) (by omega) (by omega)
    push_cast at hA hB
    rw [hc] at hB ⊢
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hnq : (q : ℝ) ≤ n := by exact_mod_cast hq'
    have ha : Y (q + 1) ≤ L / ((q : ℝ) + 2) := by
      have e : (q : ℝ) + 1 + 1 = (q : ℝ) + 2 := by ring
      rw [e] at hA; exact hA
    have hb' : Y (n - q + 1) ≤ L / ((n : ℝ) - q + 2) := by
      have e : (n : ℝ) - q + 1 + 1 = (n : ℝ) - q + 2 := by ring
      rw [e] at hB; exact hB
    have hpos1 : (0 : ℝ) < (q : ℝ) + 2 := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) - q + 2 := by linarith
    have hsq : (Y (q + 1) + Y (n - q + 1)) ^ 2 ≤ (L / ((q : ℝ) + 2) + L / ((n : ℝ) - q + 2)) ^ 2 := by
      have h1 := hYn (q + 1) (by omega); have h2 := hYn (n - q + 1) (by omega)
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    have hcross : 2 * (1 / (((q : ℝ) + 2) * ((n : ℝ) - q + 2))) ≤ 1 / ((n : ℝ) + 2) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hnq)]
    have hexp : (L / ((q : ℝ) + 2) + L / ((n : ℝ) - q + 2)) ^ 2 =
        L ^ 2 * (1 / ((q : ℝ) + 2) ^ 2 + 1 / ((n : ℝ) - q + 2) ^ 2 + 2 * (1 / (((q : ℝ) + 2) * ((n : ℝ) - q + 2)))) := by
      field_simp <;> ring
    have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
    calc (Y (q + 1) + Y (n - q + 1)) ^ 2 ≤ (L / ((q : ℝ) + 2) + L / ((n : ℝ) - q + 2)) ^ 2 := hsq
      _ = L ^ 2 * (1 / ((q : ℝ) + 2) ^ 2 + 1 / ((n : ℝ) - q + 2) ^ 2 + 2 * (1 / (((q : ℝ) + 2) * ((n : ℝ) - q + 2)))) := hexp
      _ ≤ L ^ 2 * (1 / ((q : ℝ) + 2) ^ 2 + 1 / ((n : ℝ) - q + 2) ^ 2 + 1 / ((n : ℝ) + 2)) := by
          apply mul_le_mul_of_nonneg_left _ hL2; linarith
  have hs := Finset.sum_le_sum hb
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  have s1 := inv_sq_sum (n + 1)
  have s2 : ∑ q ∈ range (n + 1), (1 : ℝ) / (((n - q : ℕ) : ℝ) + 2) ^ 2 ≤ 25 / 36 := by
    have hr := Finset.sum_range_reflect (fun q => (1 : ℝ) / ((q : ℝ) + 2) ^ 2) (n + 1)
    simp only [Nat.add_sub_cancel] at hr
    rw [hr]; exact s1
  have s3 : ∑ q ∈ range (n + 1), (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div, div_le_one (by positivity)]
    push_cast; linarith
  have htot : ∑ q ∈ range (n + 1), (1 : ℝ) / ((q : ℝ) + 2) ^ 2 + ∑ q ∈ range (n + 1), (1 : ℝ) / (((n - q : ℕ) : ℝ) + 2) ^ 2
      + ∑ q ∈ range (n + 1), (1 : ℝ) / ((n : ℝ) + 2) ≤ 43 / 18 := by linarith
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  calc ∑ q ∈ range (n + 1), g (q + 1) ≤ _ := hs
    _ ≤ L ^ 2 * (43 / 18) := mul_le_mul_of_nonneg_left htot hL2
    _ = 43 / 18 * L ^ 2 := by ring

/-- cell-free discriminant algebra: `m ≥ 30`, `L² ≤ 0.52 m`, `L(1 − 2(Y+1)/m) ≤ Y(Y+1)` ⇒ `(43/18) L² ≤ m Y`. -/
lemma disc_alg (m L Y : ℝ) (hm : 30 ≤ m) (hL : 0 ≤ L) (hL2 : L ^ 2 ≤ 13 / 25 * m) (hY : 0 ≤ Y)
    (hlow : L * (1 - 2 * (Y + 1) / m) ≤ Y * (Y + 1)) : 43 / 18 * L ^ 2 ≤ m * Y := by
  have hm0 : 0 < m := by linarith
  have hA : 43 / 18 * L + 2 ≤ m * (4 / 9) := by
    have h2 : 0 ≤ m * (4 / 9) - 2 := by linarith
    have h1 : (43 / 18 * L) ^ 2 ≤ (m * (4 / 9) - 2) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hm)]
    have := abs_le_of_sq_le_sq h1 h2
    linarith [le_abs_self (43 / 18 * L)]
  have hB : 43 / 18 * L ^ 2 / m + 1 ≤ 9 / 4 := by
    have : 43 / 18 * L ^ 2 / m ≤ 5 / 4 := by rw [div_le_iff₀ hm0]; nlinarith
    linarith
  by_contra hcon
  push_neg at hcon
  set t := 43 / 18 * L ^ 2 / m with ht_def
  have ht : Y < t := by rw [ht_def, lt_div_iff₀ hm0]; linarith
  have hL' : L ≤ (Y + 1) * (Y + 2 * L / m) := by
    have e : (Y + 1) * (Y + 2 * L / m) = Y * (Y + 1) + L * (2 * (Y + 1) / m) := by ring
    have e2 : L * (1 - 2 * (Y + 1) / m) = L - L * (2 * (Y + 1) / m) := by ring
    linarith
  have hc0 : 0 ≤ 2 * L / m := by positivity
  have hYt : (Y + 1) * (Y + 2 * L / m) < (t + 1) * (t + 2 * L / m) := by
    nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < t + Y + 1 + 2 * L / m by linarith)]
  have htL : (t + 1) * (t + 2 * L / m) ≤ L := by
    have e : t + 2 * L / m = L * (43 / 18 * L + 2) / m := by rw [ht_def]; field_simp <;> ring
    rw [e]
    have h5 : 0 ≤ L * (43 / 18 * L + 2) / m := by positivity
    have h3 : L * (43 / 18 * L + 2) / m ≤ L * (4 / 9) := by
      rw [div_le_iff₀ hm0]
      have := mul_le_mul_of_nonneg_left hA hL
      nlinarith
    calc (t + 1) * (L * (43 / 18 * L + 2) / m) ≤ 9 / 4 * (L * (43 / 18 * L + 2) / m) :=
          mul_le_mul_of_nonneg_right hB h5
      _ ≤ 9 / 4 * (L * (4 / 9)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = L := by ring
  linarith

/-- **FINAL CORNER THEOREM (EChain terms).** `N = m+1`, `m ≥ 30`; a log-path `a < b` lying in the corner
`λ⁴ ≤ 0.52 m` at its lower end (`m³ ≤ 0.52 e^{2a}`; then at every `u ≥ a`); window CND of `ν(e^u)` on the path (NAMED
HYPOTHESIS — the PD-lemma derivative step, not yet formalised) ⇒ `E_j(θ) ≥ 0` for all `j`, `θ`. -/
theorem corner_final (m : ℕ) (hm : 30 ≤ m) {a b : ℝ} (hab : a < b)
    (hcorner : (m : ℝ) ^ 3 ≤ 13 / 25 * Real.exp a ^ 2)
    (hcnd : ∀ u, a ≤ u → u ≤ b → ∀ y : Fin (m + 1) → ℝ, ∑ p, y p = 0 →
      0 ≤ qf (fun k => nuP (m + 1) k (Real.exp u)) y)
    (j : ℕ) (θ : ℝ) : 0 ≤ Ej (m + 1) a b j θ := by
  have hm1 : 1 ≤ m := by omega
  refine cornerE_main m hm1 hab hcnd (fun u _ _ => Yd_nonneg (Nat.zero_le m) (Real.exp_pos u)) ?_ j θ
  intro u hu1 hu2
  refine ⟨0, ?_⟩
  set σ := Real.exp u with hσdef
  have hσ : 0 < σ := Real.exp_pos u
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set L := (m : ℝ) ^ 2 / σ with hLdef
  have hL : 0 ≤ L := by positivity
  have hσa : Real.exp a ≤ σ := Real.exp_le_exp.mpr hu1
  have hL2 : L ^ 2 ≤ 13 / 25 * (m : ℝ) := by
    have h1 : (m : ℝ) ^ 3 ≤ 13 / 25 * σ ^ 2 := by
      have : Real.exp a ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (Real.exp_pos a).le hσa 2
      nlinarith
    rw [hLdef, div_pow, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 hm0.le
    nlinarith
  have hYn : ∀ q, q ≤ m → 0 ≤ Yd (m + 1) σ q := fun q hq => Yd_nonneg hq hσ
  have hYu : ∀ q, 1 ≤ q → q ≤ m → Yd (m + 1) σ q ≤ L / ((q : ℝ) + 1) := by
    intro q _ hq2
    have h := Yd_upper (k := q) hq2 hσ
    rw [hLdef, div_div]
    calc Yd (m + 1) σ q ≤ (m : ℝ) ^ 2 / (((q : ℝ) + 1) * σ) := h
      _ = (m : ℝ) ^ 2 / (σ * ((q : ℝ) + 1)) := by ring
  have hW := ww_sum_bound m (by omega) (Yd (m + 1) σ) L hL hYn hYu
  have hlow := Yd0_low hm1 hσ
  have hY0 := Yd_nonneg (Nat.zero_le m) hσ
  have hd := disc_alg (m : ℝ) L (Yd (m + 1) σ 0) (by exact_mod_cast hm) hL hL2 hY0 hlow
  linarith

end WDG234C

/-! wDB run 10 (8 Dec): **STEP INTERFACES** for mo-234062 (manager 09:33: plan B = own reduction tree, ≤ 4 hypotheses per node).
Each `Prop` below is meant to be a stand-alone step: base-case ranges (`BaseRange`), σ-ranges of (P) (`LemmaPOn`, `CornerP`), the large-N side
(`LargeFrom`, or the per-pair statement `PairPos` in exponential coordinates = wDH8.1's `P(θ)`), with the glue theorems compiled. -/

namespace WDB234I

open Finset Real WDB234A WDB234Y WDB234LR WDB234P

/-- mo-234062's conclusion for one `N` (same shape as `OMA.S_mo_234062.main` at `N`). -/
def Concl (N : ℕ) : Prop :=
  ∀ a : Fin N → ℂ, (∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) →
    ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0

def PairPos (N : ℕ) : Prop := ∀ a b : ℝ, a < b → 0 ≤ a + b → ∀ θ : ℝ, 0 < Pfun N a b θ

theorem pairPos_pos {N : ℕ} (h : PairPos N) {a b : ℝ} (hab : a < b) (θ : ℝ) : 0 < Pfun N a b θ := by
  rcases le_or_gt 0 (a + b) with hs | hs
  · exact h a b hab hs θ
  · rw [← Pfun_inv N a b θ]
    exact h (-b) (-a) (by linarith) (by linarith) θ

/-- **PairPos N ⇒ conclusion for N** (via the compiled per-pair reduction `main_of_core`, λ = N − 1). -/
theorem concl_of_PairPos {N : ℕ} (hN : 2 ≤ N) (h : PairPos N) : Concl N := by
  intro a0 hyp
  refine main_of_core hN (le_refl _) (fun s s' w hs hss _ hw => ?_) a0 hyp
  have hs' : 0 < s' := lt_trans hs hss
  have hw' : Complex.normSq ((starRingEnd ℂ) w) = s' * s := by
    rw [Complex.normSq_conj, hw, mul_comm]
  rw [Wd_phi N hs hs' w hw, Wd_phi N hs' hs _ hw']
  simp only [cos_arg_conj]
  set θ := Complex.arg w
  obtain ⟨a, rfl⟩ : ∃ a, s = Real.exp a := ⟨Real.log s, (Real.exp_log hs).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, s' = Real.exp b := ⟨Real.log s', (Real.exp_log hs').symm⟩
  have hab : a < b := Real.exp_lt_exp.mp hss
  rw [pair_cosh a b θ]
  have hE2 : 0 < 2 * Real.exp (((N : ℝ) - 1) / 2 * (a + b)) := by positivity
  exact mul_pos hE2 (pairPos_pos h hab θ)

end WDB234I

/-! wDB run 11 (8 Dec): **ASSEMBLY OF THE LARGE-N SIDE** (manager 09:45). For `N ≥ 31`, `PairPos N` (hence the conclusion for `N`) from
* (1) DIAGONAL DOMINANCE for long pairs `τ = b − a ≥ 2 ln 3` (by hand: `|Z_k| ≤ (m−k)τ/2`, `2Σ(N−k)x^k(1 + x^{2(m−k)}) < N(1 + x^{2m})` at
  `x = e^{−τ/2} ≤ 1/3`),
* (2) the CORNER `λ(|a|)⁴ ≤ 0.52 m` (`m³ ≤ (13/25) e^{2|a|}`): wDG's `WDG234C.corner_final` (E_j ≥ 0 for all j) on the path `[|a|, b]`,
  transported to the pair by the `w`-scaling `Y_k(a,b) = w·Y_k(|a|,b)` (evenness of `E_k`); input: the window CND `WinCND N`,
* (3) the OUTER pairs (`τ < 2 ln 3`, `L(b) = m/sinh(b/2) ≥ L0(m) = (2/3)(0.52 m)^{1/4}`) as the named hypothesis `OuterPos N`;
  every pair that is neither long nor corner is outer (length argument: `λ(|a|) > Λ`, `λ(b) < L(b)/2 < Λ/3` ⇒ `b − |a| > 2 ln 3`). -/

namespace WDB234G

open Finset Real WDB234A WDB234Y WDB234P WDB234I

/-! ### (1) diagonal dominance -/

lemma nuP_abs_le {N k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) {σ : ℝ} (hσ : 0 < σ) :
    |nuP N k σ| ≤ ((N : ℝ) - 1 - k) / 2 := by
  have hc := coef_pos hk hσ.le
  have h0 := coefD_nonneg N k hσ.le
  have h1 := coefD_le N k hk hσ.le
  have hr0 : 0 ≤ coefD N k σ / coef N k σ := div_nonneg h0 hc.le
  have hr1 : coefD N k σ / coef N k σ ≤ (N : ℝ) - 1 - k := by
    rw [div_le_iff₀ hc]; linarith
  unfold nuP
  rw [abs_le]
  constructor <;> linarith

lemma Z_abs_le {N k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) {a b : ℝ} (hab : a < b) :
    |Eent N k b - Eent N k a| ≤ ((N : ℝ) - 1 - k) / 2 * (b - a) := by
  obtain ⟨c, _, hcd⟩ := exists_hasDerivAt_eq_slope (Eent N k) (fun u => pent N (Real.exp u) k) hab
    (fun y _ => (hasDerivAt_Eent hk y).continuousAt.continuousWithinAt)
    (fun y _ => hasDerivAt_Eent hk y)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcd1 : pent N (Real.exp c) k = (Eent N k b - Eent N k a) / (b - a) := hcd
  have hcd' : Eent N k b - Eent N k a = pent N (Real.exp c) k * (b - a) := by
    rw [hcd1, div_mul_cancel₀ _ hba.ne']
  rw [hcd', abs_mul, abs_of_pos hba, pent, if_neg (show k ≠ 0 by omega)]
  exact mul_le_mul_of_nonneg_right (nuP_abs_le hk1 hk (Real.exp_pos c)) hba.le

lemma Pfun_ge (N : ℕ) (a b θ : ℝ) :
    (N : ℝ) * Real.cosh (Eent N 0 b - Eent N 0 a) -
      2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Real.cosh (Eent N k b - Eent N k a) ≤ Pfun N a b θ := by
  unfold Pfun
  have h : -(∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Real.cosh (Eent N k b - Eent N k a)) ≤
      ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (Real.cosh (Eent N k b - Eent N k a) * Real.cos (k * θ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk' := (Finset.mem_Ico.mp hk).2
    have hNk : 0 ≤ (N : ℝ) - k := by
      have : (k : ℝ) < N := by exact_mod_cast hk'
      linarith
    have hc := Real.cosh_pos (Eent N k b - Eent N k a)
    have hcos := Real.neg_one_le_cos (k * θ)
    have h3 : 0 ≤ ((N : ℝ) - k) * Real.cosh (Eent N k b - Eent N k a) * (1 + Real.cos (k * θ)) :=
      mul_nonneg (mul_nonneg hNk hc.le) (by linarith)
    nlinarith [h3]
  linarith

lemma two_sq_lt_three_pow (m : ℕ) (hm : 2 ≤ m) : 2 * (m : ℝ) ^ 2 < 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    have e : (3 : ℝ) ^ (n + 1) = 3 * 3 ^ n := by ring
    rw [e]
    nlinarith [ih, mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hn'), hn']

/-- The diagonal-dominance sum at `x ≤ 1/3`: `2Σ_{k=1}^{m}(N−k)(x^k + x^{2m−k}) < N(1 + x^{2m})` (`m = N − 1 ≥ 2`). -/
lemma dd_sum {N : ℕ} (hN : 3 ≤ N) {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 3) :
    2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (x ^ k + x ^ (2 * (N - 1) - k)) <
      (N : ℝ) * (1 + x ^ (2 * (N - 1))) := by
  have hx1 : x ≤ 1 := by linarith
  have hS1 : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * x ^ k ≤ ((N : ℝ) - 1) * ∑ k ∈ Ico 1 N, x ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0.le _)
  have hgeom : ∑ k ∈ Ico 1 N, x ^ k ≤ 1 / 2 := by
    rw [geom_sum_Ico (by linarith : x ≠ 1) (by omega : 1 ≤ N)]
    have hN' : 0 ≤ x ^ N := pow_nonneg hx0.le _
    rw [div_le_iff_of_neg (by linarith : x - 1 < 0), pow_one]
    nlinarith
  have hS2 : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * x ^ (2 * (N - 1) - k) ≤
      ((N - 1 : ℕ) : ℝ) ^ 2 * x ^ (N - 1) := by
    have h1 : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * x ^ (2 * (N - 1) - k) ≤
        ∑ k ∈ Ico 1 N, ((N - 1 : ℕ) : ℝ) * x ^ (N - 1) := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk := Finset.mem_Ico.mp hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hpow : x ^ (2 * (N - 1) - k) ≤ x ^ (N - 1) := pow_le_pow_of_le_one hx0.le hx1 (by omega)
      have hNk : 0 ≤ (N : ℝ) - k := by
        have : (k : ℝ) < N := by exact_mod_cast hk.2
        linarith
      have hc : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N)]; norm_num
      calc ((N : ℝ) - k) * x ^ (2 * (N - 1) - k) ≤ ((N : ℝ) - k) * x ^ (N - 1) :=
            mul_le_mul_of_nonneg_left hpow hNk
        _ ≤ ((N - 1 : ℕ) : ℝ) * x ^ (N - 1) :=
            mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (pow_nonneg hx0.le _)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    nlinarith [h1]
  have hkey : 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * x ^ (N - 1) < 1 := by
    have h3 := two_sq_lt_three_pow (N - 1) (by omega)
    have hxm : x ^ (N - 1) ≤ (1 / 3) ^ (N - 1) := pow_le_pow_left₀ hx0.le hx _
    have h13 : (3 : ℝ) ^ (N - 1) * (1 / 3) ^ (N - 1) = 1 := by rw [← mul_pow]; norm_num
    have hp : 0 ≤ 2 * ((N - 1 : ℕ) : ℝ) ^ 2 := by positivity
    calc 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * x ^ (N - 1) ≤ 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * (1 / 3) ^ (N - 1) :=
          mul_le_mul_of_nonneg_left hxm hp
      _ < 3 ^ (N - 1) * (1 / 3) ^ (N - 1) := mul_lt_mul_of_pos_right h3 (by positivity)
      _ = 1 := h13
  have hsplit : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (x ^ k + x ^ (2 * (N - 1) - k)) =
      ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * x ^ k + ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * x ^ (2 * (N - 1) - k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hG := mul_le_mul_of_nonneg_left hgeom hN1
  have hpos : 0 ≤ (N : ℝ) * x ^ (2 * (N - 1)) := by positivity
  rw [hsplit]
  nlinarith [hS1, hS2, hkey, hG, hpos]

lemma cosh_scaled (y : ℝ) (m j : ℕ) (hj : j ≤ m) :
    2 * Real.cosh (((m : ℝ) - j) * y) =
      Real.exp (m * y) * (Real.exp (-y) ^ j + Real.exp (-y) ^ (2 * m - j)) := by
  have hc : ((2 * m - j : ℕ) : ℝ) = 2 * (m : ℝ) - j := by
    rw [Nat.cast_sub (by omega : j ≤ 2 * m)]; push_cast; ring
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hc, mul_add, ← Real.exp_add, ← Real.exp_add, Real.cosh_eq]
  have e1 : (m : ℝ) * y + (j : ℝ) * (-y) = ((m : ℝ) - j) * y := by ring
  have e2 : (m : ℝ) * y + (2 * (m : ℝ) - j) * (-y) = -(((m : ℝ) - j) * y) := by ring
  rw [e1, e2]
  ring

/-- **(1) DIAGONAL DOMINANCE**: every pair of log-length `b − a ≥ 2 ln 3` has `P(θ) > 0` (any `N ≥ 3`). -/
theorem pfun_pos_long {N : ℕ} (hN : 3 ≤ N) {a b : ℝ} (hab : a < b) (hτ : 2 * Real.log 3 ≤ b - a)
    (θ : ℝ) : 0 < Pfun N a b θ := by
  set y := (b - a) / 2 with hy
  have hy3 : Real.log 3 ≤ y := by rw [hy]; linarith
  set x := Real.exp (-y) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hxy : x * Real.exp y = 1 := by rw [hx, ← Real.exp_add]; simp
  have hey : (3 : ℝ) ≤ Real.exp y := by
    calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp y := Real.exp_le_exp.mpr hy3
  have hx3 : x ≤ 1 / 3 := by nlinarith
  have hm : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]; norm_num
  set E := Real.exp (((N - 1 : ℕ) : ℝ) * y) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hZ0 : Eent N 0 b - Eent N 0 a = (((N - 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * y := by
    rw [Eent_zero, Eent_zero, hm, hy]; push_cast; ring
  have hC0 : 2 * Real.cosh (Eent N 0 b - Eent N 0 a) = E * (1 + x ^ (2 * (N - 1))) := by
    rw [hZ0, cosh_scaled y (N - 1) 0 (Nat.zero_le _), pow_zero, Nat.sub_zero]
  have hCk : ∀ k ∈ Ico 1 N, 2 * Real.cosh (Eent N k b - Eent N k a) ≤
      E * (x ^ k + x ^ (2 * (N - 1) - k)) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    rw [← cosh_scaled y (N - 1) k (by omega)]
    have hkR : (k : ℝ) ≤ (N : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk'.2
      linarith
    have hy0 : 0 ≤ y := le_trans (Real.log_nonneg (by norm_num)) hy3
    have hle : |Eent N k b - Eent N k a| ≤ |(((N - 1 : ℕ) : ℝ) - k) * y| := by
      rw [abs_of_nonneg (mul_nonneg (by rw [hm]; linarith) hy0)]
      calc |Eent N k b - Eent N k a| ≤ ((N : ℝ) - 1 - k) / 2 * (b - a) := Z_abs_le hk'.1 hk'.2 hab
        _ = (((N - 1 : ℕ) : ℝ) - k) * y := by rw [hm, hy]; ring
    have := Real.cosh_le_cosh.mpr hle
    linarith
  have hsum : 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Real.cosh (Eent N k b - Eent N k a) ≤
      E * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (x ^ k + x ^ (2 * (N - 1) - k)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hNk : 0 ≤ (N : ℝ) - k := by
      have : (k : ℝ) < N := by exact_mod_cast (Finset.mem_Ico.mp hk).2
      linarith
    have h2 := mul_le_mul_of_nonneg_left (hCk k hk) hNk
    nlinarith [h2]
  have hdd := dd_sum hN hx0 hx3
  have hmul := mul_lt_mul_of_pos_left hdd hEpos
  have hge := Pfun_ge N a b θ
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hC0' : (N : ℝ) * (2 * Real.cosh (Eent N 0 b - Eent N 0 a)) = (N : ℝ) * (E * (1 + x ^ (2 * (N - 1)))) := by
    rw [hC0]
  nlinarith [hmul, hsum, hge, hC0']

/-! ### (2) corner (wDG `corner_final`) and the `w`-scaling -/

/-- Window CND of `ν(σ)` for every `σ ≥ 1` (= `D_k = m/2 − ν_k(σ)` conditionally negative definite on `{0..m}`; wDG's `hcnd`). -/
def WinCND (N : ℕ) : Prop :=
  ∀ σ : ℝ, 1 ≤ σ → ∀ y : Fin N → ℝ, ∑ p, y p = 0 → 0 ≤ qf (fun k => nuP N k σ) y

/-- Per-pair version of `Pfun_pos_half`: `E_j ≥ 0` for all `j ≥ 1` (this pair only) ⇒ `P > 0`. -/
lemma Pfun_pos_of_Ej {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hab : a < b)
    (hE : ∀ j : ℕ, 1 ≤ j → ∀ θ : ℝ, 0 ≤ Ej N a b j θ) (θ : ℝ) : 0 < Pfun N a b θ := by
  obtain ⟨J, _, hJ⟩ := Ej_large hN hab
  have hnn : ∀ n : ℕ, 0 ≤ Pterm N a b θ n := by
    intro n
    unfold Pterm
    apply div_nonneg _ (by positivity)
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp only [mul_zero, pow_zero, one_mul, mul_one]
      exact fejer_cos_nonneg N θ
    · rw [Eprime_eq N hab n θ]
      exact mul_nonneg (pow_nonneg (sub_pos.mpr hab).le _) (hE n h0 θ)
  have hJpos : 0 < Pterm N a b θ J := by
    unfold Pterm
    rw [Eprime_eq N hab J θ]
    exact div_pos (mul_pos (pow_pos (sub_pos.mpr hab) _) (hJ θ)) (by positivity)
  exact lt_of_lt_of_le hJpos (le_hasSum (Pfun_hasSum N a b θ) J (fun n _ => hnn n))

/-- `w`-scaling: for `a < 0`, `−a ≤ b`: `Y_k(a, b) = w · Y_k(−a, b)`, `w = (b + a)/(b − a)` (`k ≥ 1`; evenness of `E_k`). -/
lemma Ymean_neg {N k : ℕ} (hk0 : k ≠ 0) (hk : k < N) {a b : ℝ} (ha : a < 0) (hab : -a ≤ b) :
    Ymean N k a b = (b + a) / (b - a) * Ymean N k (-a) b := by
  unfold Ymean
  rw [← Eent_neg hk0 hk a]
  have hba : 0 < b - a := by linarith
  rcases eq_or_lt_of_le hab with h | h
  · rw [← h]
    simp
  · have hb : 0 < b - -a := by linarith
    field_simp
    ring

lemma Ej_neg_scale {N : ℕ} {a b : ℝ} (ha : a < 0) (hab : -a < b) (j : ℕ) (θ : ℝ) :
    Ej N a b j θ = ((b + a) / (b - a)) ^ (2 * j) * Ej N (-a) b j θ +
      (1 - ((b + a) / (b - a)) ^ (2 * j)) * ((N : ℝ) * (((N : ℝ) - 1) / 2) ^ (2 * j)) := by
  have hab' : a < b := by linarith
  unfold Ej
  rw [Ymean_zero N hab', Ymean_zero N hab]
  have hs : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (Ymean N k a b ^ (2 * j) * Real.cos (k * θ)) =
      ((b + a) / (b - a)) ^ (2 * j) *
        ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (Ymean N k (-a) b ^ (2 * j) * Real.cos (k * θ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_Ico.mp hk
    rw [Ymean_neg (show k ≠ 0 by omega) hk'.2 ha hab.le, mul_pow]
    ring
  rw [hs]
  ring

lemma Ej_sym {N : ℕ} {b : ℝ} (hb : 0 < b) {j : ℕ} (hj : 1 ≤ j) (θ : ℝ) :
    Ej N (-b) b j θ = (N : ℝ) * (((N : ℝ) - 1) / 2) ^ (2 * j) := by
  have hab : -b < b := by linarith
  unfold Ej
  rw [Ymean_zero N hab]
  have hs : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (Ymean N k (-b) b ^ (2 * j) * Real.cos (k * θ)) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk' := Finset.mem_Ico.mp hk
    have h0 : Ymean N k (-b) b = 0 := by
      unfold Ymean
      rw [Eent_neg (show k ≠ 0 by omega) hk'.2 b]
      simp
    rw [h0, zero_pow (by omega : 2 * j ≠ 0)]
    ring
  rw [hs]
  ring

/-- **(2) CORNER**: `m ≥ 30`, `m³ ≤ (13/25)e^{2|a|}` (`λ(|a|)⁴ ≤ 0.52 m`), window CND ⇒ `P > 0` for the pair (`a + b ≥ 0`). -/
theorem pfun_pos_corner {m : ℕ} (hm : 30 ≤ m) (hcnd : WinCND (m + 1)) {a b : ℝ} (hab : a < b)
    (hsum : 0 ≤ a + b) (hcorner : (m : ℝ) ^ 3 ≤ 13 / 25 * Real.exp |a| ^ 2) (θ : ℝ) :
    0 < Pfun (m + 1) a b θ := by
  have hcnd' : ∀ c : ℝ, 0 ≤ c → ∀ u, c ≤ u → u ≤ b → ∀ y : Fin (m + 1) → ℝ, ∑ p, y p = 0 →
      0 ≤ qf (fun k => nuP (m + 1) k (Real.exp u)) y := by
    intro c hc u hu _ y hy
    exact hcnd (Real.exp u) (Real.one_le_exp (le_trans hc hu)) y hy
  have hN0 : ∀ j : ℕ, 0 ≤ ((m + 1 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) - 1) / 2) ^ (2 * j) := by
    intro j
    have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    positivity
  refine Pfun_pos_of_Ej (by omega) hab (fun j hj θ' => ?_) θ
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha] at hcorner
    exact WDG234C.corner_final m hm hab hcorner (hcnd' a ha) j θ'
  · rw [abs_of_neg ha] at hcorner
    rcases eq_or_lt_of_le (show -a ≤ b by linarith) with h | h
    · have hb : 0 < b := by linarith
      rw [show a = -b by linarith, Ej_sym hb hj θ']
      exact hN0 j
    · rw [Ej_neg_scale ha h j θ']
      have hc := WDG234C.corner_final m hm h hcorner (hcnd' (-a) (by linarith)) j θ'
      have hw0 : 0 ≤ (b + a) / (b - a) := div_nonneg (by linarith) (by linarith)
      have hw1 : (b + a) / (b - a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hwp : ((b + a) / (b - a)) ^ (2 * j) ≤ 1 := pow_le_one₀ hw0 hw1
      have := mul_nonneg (pow_nonneg hw0 (2 * j)) hc
      have := mul_nonneg (sub_nonneg.mpr hwp) (hN0 j)
      linarith

/-! ### (3) outer pairs and the length argument -/

/-- Outer short pair: `τ < 2 ln 3` and `L(b) = m/sinh(b/2) ≥ L0(m) = (2/3)(0.52 m)^{1/4}`. -/
def OuterPair (N : ℕ) (a b : ℝ) : Prop :=
  a < b ∧ 0 ≤ a + b ∧ b - a < 2 * Real.log 3 ∧
    (2 / 3 : ℝ) * ((13 / 25 : ℝ) * ((N : ℝ) - 1)) ^ (1 / 4 : ℝ) ≤ ((N : ℝ) - 1) / Real.sinh (b / 2)

/-- Named outer hypothesis (wDH side): `P > 0` on every outer short pair. -/
def OuterPos (N : ℕ) : Prop := ∀ a b : ℝ, OuterPair N a b → ∀ θ : ℝ, 0 < Pfun N a b θ

/-- **Length argument** (`τ_∞ < 2 ln 3`, factor 3/2 between the corner and outer interfaces): a short pair that is not in the
corner (`(13/25)e^{2|a|} < m³`) is outer. -/
lemma outer_of_not_corner {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hab : a < b) (hsum : 0 ≤ a + b)
    (hshort : b - a < 2 * Real.log 3) (hnc : 13 / 25 * Real.exp |a| ^ 2 < ((N : ℝ) - 1) ^ 3) :
    (2 / 3 : ℝ) * ((13 / 25 : ℝ) * ((N : ℝ) - 1)) ^ (1 / 4 : ℝ) ≤ ((N : ℝ) - 1) / Real.sinh (b / 2) := by
  set m : ℝ := (N : ℝ) - 1 with hmdef
  have hm : 0 < m := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hb : 0 < b := by linarith
  set Λ := ((13 / 25 : ℝ) * m) ^ (1 / 4 : ℝ) with hΛ
  have hΛpos : 0 < Λ := Real.rpow_pos_of_pos (by positivity) _
  have hΛ4 : Λ ^ 4 = 13 / 25 * m := by
    rw [hΛ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  set E := Real.exp (|a| / 2) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hE4 : Real.exp |a| ^ 2 = E ^ 4 := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  set B := Real.exp (b / 2) with hB
  have hBpos : 0 < B := Real.exp_pos _
  have hsinh : Real.sinh (b / 2) < B / 2 := by
    rw [Real.sinh_eq]
    have := Real.exp_pos (-(b / 2))
    linarith
  have hsinhpos : 0 < Real.sinh (b / 2) := Real.sinh_pos_iff.mpr (by linarith)
  -- `Λ E < m` (not corner)
  have hΛE : Λ * E < m := by
    by_contra hcon
    push_neg at hcon
    have h4 := pow_le_pow_left₀ hm.le hcon 4
    rw [mul_pow, hΛ4] at h4
    rw [hE4] at hnc
    have hm3 : 0 < m ^ 3 := by positivity
    nlinarith [hm3, h4, hnc, pow_pos hEpos 4]
  by_contra hcon
  push_neg at hcon
  -- `m < Λ B / 3`
  have h1 : m < (2 / 3) * Λ * Real.sinh (b / 2) := by
    rw [div_lt_iff₀ hsinhpos] at hcon
    linarith
  have h2 : m < Λ * B / 3 := by nlinarith
  have h3 : 3 * E < B := by nlinarith
  -- `B = E · exp((b − |a|)/2)` ⇒ `3 < exp((b − |a|)/2)`
  have hBE : B = E * Real.exp ((b - |a|) / 2) := by
    rw [hB, hE, ← Real.exp_add]
    congr 1
    ring
  have h4 : 3 < Real.exp ((b - |a|) / 2) := by
    rw [hBE] at h3
    nlinarith
  have h5 : Real.log 3 < (b - |a|) / 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4
  have h6 : a ≤ |a| := le_abs_self a
  linarith

/-- **ASSEMBLY (one N)**: `N ≥ 31`, window CND and the outer hypothesis ⇒ `PairPos N`. -/
theorem pairPos_of_parts {N : ℕ} (hN : 31 ≤ N) (hcnd : WinCND N) (hout : OuterPos N) : PairPos N := by
  intro a b hab hsum θ
  by_cases hlong : 2 * Real.log 3 ≤ b - a
  · exact pfun_pos_long (by omega) hab hlong θ
  by_cases hcor : ((N : ℝ) - 1) ^ 3 ≤ 13 / 25 * Real.exp |a| ^ 2
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have hm : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
    rw [hm] at hcor
    exact pfun_pos_corner (by omega) hcnd hab hsum hcor θ
  · push_neg at hlong hcor
    exact hout a b ⟨hab, hsum, hlong, outer_of_not_corner (by omega) hab hsum hlong hcor⟩ θ

end WDB234G

/-! READ-ONLY COPY of wDG's PD block (.oma/scratch/wDG/lean/CvxAll.lean lines 9–656, namespace WDG234P: Pd, pd_core_le), 8 Dec run 11. -/
section PdBlock
open Finset Real

namespace WDG234P

noncomputable def coef (N k : ℕ) (ρ : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (N - k), ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * ρ ^ (N - 1 - k - q)

lemma coef_pos {N k : ℕ} (hk : k < N) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < coef N k ρ := by
  unfold coef
  apply Finset.sum_pos'
  · intro q _; positivity
  · refine ⟨N - 1 - k, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · have h1 : N - 1 - k - (N - 1 - k) = 0 := by omega
      have h2 : k + (N - 1 - k) = N - 1 := by omega
      rw [h1, h2, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
      exact_mod_cast Nat.choose_pos (by omega)

lemma coef_mono {N k : ℕ} {ρ σ : ℝ} (hσ : 0 ≤ σ) (h : σ ≤ ρ) : coef N k σ ≤ coef N k ρ := by
  unfold coef
  refine Finset.sum_le_sum (fun q _ => ?_)
  have : σ ^ (N - 1 - k - q) ≤ ρ ^ (N - 1 - k - q) := pow_le_pow_left₀ hσ h _
  have hc : (0 : ℝ) ≤ ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left this hc

lemma coef_zero_strictMono {N : ℕ} (hN : 2 ≤ N) {ρ σ : ℝ} (hσ : 0 ≤ σ) (h : σ < ρ) :
    coef N 0 σ < coef N 0 ρ := by
  unfold coef
  apply Finset.sum_lt_sum
  · intro q _
    have : σ ^ (N - 1 - 0 - q) ≤ ρ ^ (N - 1 - 0 - q) := pow_le_pow_left₀ hσ h.le _
    have hc : (0 : ℝ) ≤ ((N - 1).choose q : ℝ) * ((N - 1).choose (0 + q) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left this hc
  · refine ⟨0, by simp; omega, ?_⟩
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, add_zero]
    exact pow_lt_pow_left₀ h hσ (by omega)

/-- The statement's `moment` (copied from statements/mo-234062.lean). -/
def moment {R : Type*} [CommSemiring R] {N : ℕ} (a r : Fin N → R) (k : ℕ) : R :=
  ∑ j : Fin N, ∑ q ∈ Finset.range (N - k),
    ((N - 1).choose q : R) * ((N - 1).choose (k + q) : R) * r j ^ (N - 1 - k - q) * a j ^ k

lemma moment_eq {N : ℕ} (a : Fin N → ℂ) (k : ℕ) :
    moment a (fun j => (Complex.normSq (a j) : ℂ)) k =
      ∑ j : Fin N, (coef N k (Complex.normSq (a j)) : ℂ) * a j ^ k := by
  unfold moment coef
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  push_cast; ring

/-- `|p - q|` on naturals. -/
def dd (p q : ℕ) : ℕ := (p - q) + (q - p)

lemma dd_self (p : ℕ) : dd p p = 0 := by simp [dd]

lemma dd_lt {N p q : ℕ} (hp : p < N) (hq : q < N) : dd p q < N := by unfold dd; omega

lemma dd_pos {p q : ℕ} (h : p ≠ q) : 1 ≤ dd p q := by unfold dd; omega

/-- monomial sum `Σ_{p<M} a p r^{2p+d}` and its first two derivatives. -/
noncomputable def mono (a : ℕ → ℝ) (d M : ℕ) (r : ℝ) : ℝ := ∑ p ∈ range M, a p * r ^ (2 * p + d)

noncomputable def mono1 (a : ℕ → ℝ) (d M : ℕ) (r : ℝ) : ℝ :=
  ∑ p ∈ range M, a p * (((2 * p + d : ℕ) : ℝ) * r ^ (2 * p + d - 1))

noncomputable def mono2 (a : ℕ → ℝ) (d M : ℕ) (r : ℝ) : ℝ :=
  ∑ p ∈ range M, a p * (((2 * p + d : ℕ) : ℝ) * (((2 * p + d - 1 : ℕ) : ℝ) * r ^ (2 * p + d - 1 - 1)))

lemma hasDerivAt_mono (a : ℕ → ℝ) (d M : ℕ) (r : ℝ) :
    HasDerivAt (mono a d M) (mono1 a d M r) r := by
  unfold mono mono1
  have h : ∀ p ∈ range M, HasDerivAt (fun y => a p * y ^ (2 * p + d))
      (a p * (((2 * p + d : ℕ) : ℝ) * r ^ (2 * p + d - 1))) r := fun p _ =>
    (hasDerivAt_pow (2 * p + d) r).const_mul (a p)
  exact HasDerivAt.fun_sum h

lemma hasDerivAt_mono1 (a : ℕ → ℝ) (d M : ℕ) (r : ℝ) :
    HasDerivAt (mono1 a d M) (mono2 a d M r) r := by
  unfold mono1 mono2
  have h : ∀ p ∈ range M, HasDerivAt (fun y => a p * (((2 * p + d : ℕ) : ℝ) * y ^ (2 * p + d - 1)))
      (a p * (((2 * p + d : ℕ) : ℝ) * (((2 * p + d - 1 : ℕ) : ℝ) * r ^ (2 * p + d - 1 - 1)))) r :=
    fun p _ => ((hasDerivAt_pow (2 * p + d - 1) r).const_mul _).const_mul (a p)
  exact HasDerivAt.fun_sum h

lemma r_mono1 (a : ℕ → ℝ) (d M : ℕ) (r : ℝ) :
    r * mono1 a d M r = ∑ p ∈ range M, a p * ((2 * p + d : ℕ) : ℝ) * r ^ (2 * p + d) := by
  unfold mono1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rcases Nat.eq_zero_or_pos (2 * p + d) with h0 | hpos
  · rw [h0]; simp
  · have : r * r ^ (2 * p + d - 1) = r ^ (2 * p + d) := mul_pow_sub_one (by omega) r
    rw [← this]; ring

lemma r2_mono2 (a : ℕ → ℝ) (d M : ℕ) (r : ℝ) :
    r ^ 2 * mono2 a d M r = ∑ p ∈ range M, a p * ((2 * p + d : ℕ) : ℝ) *
      (((2 * p + d : ℕ) : ℝ) - 1) * r ^ (2 * p + d) := by
  unfold mono2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rcases Nat.lt_or_ge (2 * p + d) 2 with hlt | hge
  · interval_cases h : (2 * p + d)
    · simp
    · simp
  · have hc : (((2 * p + d - 1 : ℕ) : ℝ)) = ((2 * p + d : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have : r ^ 2 * r ^ (2 * p + d - 1 - 1) = r ^ (2 * p + d) := by
      rw [← pow_add]; congr 1; omega
    rw [hc, ← this]; ring

/-- hypergeometric coefficients. -/
noncomputable def acoef (m d p : ℕ) : ℝ := (m.choose p : ℝ) * (m.choose (p + d) : ℝ)

lemma acoef_rec {m d p : ℕ} (hp : p + d + 1 ≤ m) :
    acoef m d (p + 1) * (((p : ℝ) + 1) * ((p : ℝ) + d + 1)) =
      acoef m d p * (((m : ℝ) - p) * ((m : ℝ) - p - d)) := by
  unfold acoef
  have h1 : (m.choose (p + 1) : ℝ) * ((p : ℝ) + 1) = (m.choose p : ℝ) * ((m : ℝ) - p) := by
    have := Nat.choose_succ_right_eq m p
    have h' : ((m.choose (p + 1) * (p + 1) : ℕ) : ℝ) = ((m.choose p * (m - p) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast [Nat.cast_sub (show p ≤ m by omega)] at h'
    linarith
  have h2 : (m.choose (p + d + 1) : ℝ) * ((p : ℝ) + d + 1) = (m.choose (p + d) : ℝ) * ((m : ℝ) - p - d) := by
    have := Nat.choose_succ_right_eq m (p + d)
    have h' : ((m.choose (p + d + 1) * (p + d + 1) : ℕ) : ℝ) = ((m.choose (p + d) * (m - (p + d)) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast [Nat.cast_sub (show p + d ≤ m by omega)] at h'
    linarith
  rw [show p + 1 + d = p + d + 1 by ring]
  calc (m.choose (p + 1) : ℝ) * (m.choose (p + d + 1) : ℝ) * (((p : ℝ) + 1) * ((p : ℝ) + d + 1))
      = ((m.choose (p + 1) : ℝ) * ((p : ℝ) + 1)) * ((m.choose (p + d + 1) : ℝ) * ((p : ℝ) + d + 1)) := by ring
    _ = ((m.choose p : ℝ) * ((m : ℝ) - p)) * ((m.choose (p + d) : ℝ) * ((m : ℝ) - p - d)) := by rw [h1, h2]
    _ = _ := by ring

/-- **The radial ODE** for `P = mono (acoef m d) d (m - d + 1)`. -/
theorem radial_ode {m d : ℕ} (hd : d ≤ m) (r : ℝ) :
    (1 - r ^ 2) * (r ^ 2 * mono2 (acoef m d) d (m - d + 1) r + r * mono1 (acoef m d) d (m - d + 1) r
      - (d : ℝ) ^ 2 * mono (acoef m d) d (m - d + 1) r)
      + 4 * m * r ^ 3 * mono1 (acoef m d) d (m - d + 1) r
      - 4 * (m : ℝ) ^ 2 * r ^ 2 * mono (acoef m d) d (m - d + 1) r = 0 := by
  set a := acoef m d
  set M' := m - d with hM'
  have e1 := r_mono1 a d (M' + 1) r
  have e2 := r2_mono2 a d (M' + 1) r
  have e3 : r ^ 3 * mono1 a d (M' + 1) r = r ^ 2 * (r * mono1 a d (M' + 1) r) := by ring
  rw [show 4 * (m : ℝ) * r ^ 3 * mono1 a d (M' + 1) r = 4 * m * (r ^ 3 * mono1 a d (M' + 1) r) by ring,
    e3, e2, e1]
  unfold mono
  -- T p - h p form
  set T : ℕ → ℝ := fun p => a p * (4 * (p : ℝ) * ((p : ℝ) + d)) * r ^ (2 * p + d) with hT
  set h : ℕ → ℝ := fun p => a p * (4 * ((m : ℝ) - p) * ((m : ℝ) - p - d)) * r ^ (2 * p + d) * r ^ 2 with hh
  have hpt : (1 - r ^ 2) * (∑ p ∈ range (M' + 1), a p * ((2 * p + d : ℕ) : ℝ) * (((2 * p + d : ℕ) : ℝ) - 1) *
        r ^ (2 * p + d) + ∑ p ∈ range (M' + 1), a p * ((2 * p + d : ℕ) : ℝ) * r ^ (2 * p + d)
        - (d : ℝ) ^ 2 * ∑ p ∈ range (M' + 1), a p * r ^ (2 * p + d))
      + 4 * m * (r ^ 2 * ∑ p ∈ range (M' + 1), a p * ((2 * p + d : ℕ) : ℝ) * r ^ (2 * p + d))
      - 4 * (m : ℝ) ^ 2 * r ^ 2 * ∑ p ∈ range (M' + 1), a p * r ^ (2 * p + d)
      = ∑ p ∈ range (M' + 1), (T p - h p) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [hT, hh]
    push_cast
    ring
  rw [hpt]
  -- telescoping: T (p+1) = h p, T 0 = 0, h M' = 0
  have hT0 : T 0 = 0 := by simp [hT]
  have hhM : h M' = 0 := by
    simp only [hh]
    have : ((m : ℝ) - (M' : ℕ) - d) = 0 := by
      rw [hM', Nat.cast_sub hd]; ring
    rw [this]; ring
  have hstep : ∀ p, p < M' → T (p + 1) = h p := by
    intro p hp
    simp only [hT, hh]
    have hrec := acoef_rec (m := m) (d := d) (p := p) (by omega)
    have hpow : r ^ (2 * (p + 1) + d) = r ^ (2 * p + d) * r ^ 2 := by
      rw [← pow_add]; congr 1; ring
    rw [hpow]
    push_cast
    linear_combination (4 * r ^ (2 * p + d) * r ^ 2) * hrec
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ' T, Finset.sum_range_succ h, hT0, hhM,
    Finset.sum_congr rfl (fun p hp => hstep p (Finset.mem_range.mp hp))]
  ring

/-! ## Part 3: `R_d(r) = P_d(r) (1-r²)^{-m}` and the radial PDE. -/

noncomputable def Pd (m d : ℕ) (r : ℝ) : ℝ := mono (acoef m d) d (m - d + 1) r
noncomputable def P1d (m d : ℕ) (r : ℝ) : ℝ := mono1 (acoef m d) d (m - d + 1) r
noncomputable def P2d (m d : ℕ) (r : ℝ) : ℝ := mono2 (acoef m d) d (m - d + 1) r

noncomputable def Rd (m d : ℕ) (r : ℝ) : ℝ := Pd m d r * (1 - r ^ 2) ^ (-(m : ℤ))

noncomputable def Rd1 (m d : ℕ) (r : ℝ) : ℝ :=
  P1d m d r * (1 - r ^ 2) ^ (-(m : ℤ)) + Pd m d r * (2 * m * r * (1 - r ^ 2) ^ (-(m : ℤ) - 1))

noncomputable def Rd2 (m d : ℕ) (r : ℝ) : ℝ :=
  P2d m d r * (1 - r ^ 2) ^ (-(m : ℤ)) + 2 * P1d m d r * (2 * m * r * (1 - r ^ 2) ^ (-(m : ℤ) - 1)) +
    Pd m d r * (2 * m * (1 - r ^ 2) ^ (-(m : ℤ) - 1) + 4 * m * (m + 1) * r ^ 2 * (1 - r ^ 2) ^ (-(m : ℤ) - 2))

lemma hasDerivAt_D (r : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * r)) r :=
  ((hasDerivAt_pow 2 r).const_sub 1).congr_deriv (by norm_num)

lemma hasDerivAt_Dzpow (n : ℤ) {r : ℝ} (hr : r ^ 2 < 1) :
    HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ n) (n * (1 - r ^ 2) ^ (n - 1) * (-(2 * r))) r := by
  have hD : (1 - r ^ 2) ≠ 0 := by linarith
  exact (hasDerivAt_zpow n (1 - r ^ 2) (Or.inl hD)).comp r (hasDerivAt_D r)

lemma hasDerivAt_Rd (m d : ℕ) {r : ℝ} (hr : r ^ 2 < 1) : HasDerivAt (Rd m d) (Rd1 m d r) r := by
  have h1 := hasDerivAt_mono (acoef m d) d (m - d + 1) r
  have h2 := hasDerivAt_Dzpow (-(m : ℤ)) hr
  show HasDerivAt (fun y => Pd m d y * (1 - y ^ 2) ^ (-(m : ℤ))) (Rd1 m d r) r
  exact (h1.mul h2).congr_deriv (by unfold Rd1 Pd P1d; push_cast; ring)

lemma hasDerivAt_Rd1 (m d : ℕ) {r : ℝ} (hr : r ^ 2 < 1) : HasDerivAt (Rd1 m d) (Rd2 m d r) r := by
  have hP := hasDerivAt_mono (acoef m d) d (m - d + 1) r
  have hP1 := hasDerivAt_mono1 (acoef m d) d (m - d + 1) r
  have hA := hasDerivAt_Dzpow (-(m : ℤ)) hr
  have hB := hasDerivAt_Dzpow (-(m : ℤ) - 1) hr
  have hx : HasDerivAt (fun x : ℝ => 2 * (m : ℝ) * x) (2 * m) r :=
    ((hasDerivAt_id r).const_mul (2 * (m : ℝ))).congr_deriv (by simp)
  have hC := hx.mul hB
  show HasDerivAt (fun y => P1d m d y * (1 - y ^ 2) ^ (-(m : ℤ)) +
      Pd m d y * (2 * m * y * (1 - y ^ 2) ^ (-(m : ℤ) - 1))) (Rd2 m d r) r
  have e : (-(m : ℤ) - 1 - 1) = -(m : ℤ) - 2 := by ring
  exact ((hP1.mul hA).add (hP.mul hC)).congr_deriv (by
    unfold Rd2 Pd P1d P2d; rw [e]; simp only [Pi.mul_apply]; push_cast; ring)

/-- **Radial PDE**: `(1-r²)² (r² R'' + r R' - d² R) = 4 m (m+1) r² R`. -/
lemma pde_Rd {m d : ℕ} (hd : d ≤ m) {r : ℝ} (hr : r ^ 2 < 1) :
    (1 - r ^ 2) ^ 2 * (r ^ 2 * Rd2 m d r + r * Rd1 m d r - (d : ℝ) ^ 2 * Rd m d r) =
      4 * m * (m + 1) * r ^ 2 * Rd m d r := by
  have hD : (1 - r ^ 2) ≠ 0 := by linarith
  have hode := radial_ode hd r
  set D := 1 - r ^ 2 with hDdef
  set Y := D ^ (-(m : ℤ)) with hY
  set Z := D ^ (-1 : ℤ) with hZ
  have hDZ : D * Z = 1 := by rw [hZ, zpow_neg_one]; exact mul_inv_cancel₀ hD
  have h1 : D ^ (-(m : ℤ) - 1) = Y * Z := by
    rw [hY, hZ, ← zpow_add₀ hD]; ring_nf
  have h2 : D ^ (-(m : ℤ) - 2) = Y * Z * Z := by
    rw [hY, hZ, mul_assoc, ← zpow_add₀ hD, ← zpow_add₀ hD]; ring_nf
  unfold Rd Rd1 Rd2
  rw [h1, h2]
  set P := Pd m d r
  set P1 := P1d m d r
  set P2 := P2d m d r
  have hode' : D * (r ^ 2 * P2 + r * P1 - (d : ℝ) ^ 2 * P) + 4 * m * r ^ 3 * P1 - 4 * (m : ℝ) ^ 2 * r ^ 2 * P = 0 :=
    hode
  linear_combination (Y * D) * hode' +
    (Y * (4 * m * r ^ 3 * P1 + 4 * m * r ^ 2 * P) * D + Y * 4 * m * (m + 1) * r ^ 4 * P * (D * Z + 1)) * hDZ

/-! ## Part 4: the maximum principle in polar coordinates. -/

/-- necessary second-order condition at a local minimum. -/
lemma second_deriv_nonneg {f f1 : ℝ → ℝ} {x0 f2 : ℝ}
    (hf : ∀ᶠ x in nhds x0, HasDerivAt f (f1 x) x) (hf1 : HasDerivAt f1 f2 x0)
    (hmin : IsLocalMin f x0) : 0 ≤ f2 := by
  by_contra h
  push_neg at h
  have hd : deriv f =ᶠ[nhds x0] f1 := hf.mono (fun x hx => hx.deriv)
  have hdd : deriv (deriv f) x0 = f2 := by rw [Filter.EventuallyEq.deriv_eq hd]; exact hf1.deriv
  have h0 : deriv f x0 = 0 := hmin.deriv_eq_zero
  have hc : ContinuousAt f x0 := hf.self_of_nhds.continuousAt
  have hmax := isLocalMax_of_deriv_deriv_neg (by rw [hdd]; exact h) h0 hc
  have hconst : f =ᶠ[nhds x0] fun _ => f x0 :=
    (hmin.and hmax).mono (fun x hx => le_antisymm hx.2 hx.1)
  have hd0 : deriv f =ᶠ[nhds x0] deriv (fun _ : ℝ => f x0) := hconst.deriv
  have : deriv (deriv f) x0 = 0 := by
    rw [Filter.EventuallyEq.deriv_eq hd0]; simp
  linarith

/-- The test function `U(r,θ) = Σ_{p,q<N} K_{|p-q|} R_{|p-q|}(r) cos(|p-q| θ)` (here `N = m + 1`). -/
noncomputable def U (m : ℕ) (K : ℕ → ℕ → ℝ) (r θ : ℝ) : ℝ :=
  ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1), K p q * Rd m (dd p q) r * Real.cos ((dd p q : ℝ) * θ)

lemma U_periodic (m : ℕ) (K : ℕ → ℕ → ℝ) (r θ : ℝ) :
    U m K r θ = U m K r (toIcoMod Real.two_pi_pos 0 θ) := by
  unfold U
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  congr 1
  have hsub := self_sub_toIcoMod_eq_mul Real.two_pi_pos 0 θ
  set n := toIcoDiv Real.two_pi_pos 0 θ
  have : (dd p q : ℝ) * θ = (dd p q : ℝ) * toIcoMod Real.two_pi_pos 0 θ + ((dd p q * n : ℤ) : ℝ) * (2 * π) := by
    push_cast; linear_combination (dd p q : ℝ) * hsub
  rw [this, Real.cos_add_int_mul_two_pi]

noncomputable def Uθ1 (m : ℕ) (K : ℕ → ℕ → ℝ) (r θ : ℝ) : ℝ :=
  ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
    K p q * Rd m (dd p q) r * (-Real.sin ((dd p q : ℝ) * θ) * (dd p q : ℝ))

noncomputable def Uθ2 (m : ℕ) (K : ℕ → ℕ → ℝ) (r θ : ℝ) : ℝ :=
  ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
    K p q * Rd m (dd p q) r * (-Real.cos ((dd p q : ℝ) * θ) * (dd p q : ℝ) * (dd p q : ℝ))

noncomputable def Ur1 (m : ℕ) (K : ℕ → ℕ → ℝ) (r θ : ℝ) : ℝ :=
  ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1), K p q * Rd1 m (dd p q) r * Real.cos ((dd p q : ℝ) * θ)

noncomputable def Ur2 (m : ℕ) (K : ℕ → ℕ → ℝ) (r θ : ℝ) : ℝ :=
  ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1), K p q * Rd2 m (dd p q) r * Real.cos ((dd p q : ℝ) * θ)

lemma hasDerivAt_Uθ (m : ℕ) (K : ℕ → ℕ → ℝ) (r θ : ℝ) :
    HasDerivAt (fun t => U m K r t) (Uθ1 m K r θ) θ := by
  unfold U Uθ1
  have h : ∀ p ∈ range (m + 1), HasDerivAt
      (fun t => ∑ q ∈ range (m + 1), K p q * Rd m (dd p q) r * Real.cos ((dd p q : ℝ) * t))
      (∑ q ∈ range (m + 1), K p q * Rd m (dd p q) r * (-Real.sin ((dd p q : ℝ) * θ) * (dd p q : ℝ))) θ := by
    intro p _
    have h' : ∀ q ∈ range (m + 1), HasDerivAt
        (fun t => K p q * Rd m (dd p q) r * Real.cos ((dd p q : ℝ) * t))
        (K p q * Rd m (dd p q) r * (-Real.sin ((dd p q : ℝ) * θ) * (dd p q : ℝ))) θ := by
      intro q _
      have hc : HasDerivAt (fun t => Real.cos ((dd p q : ℝ) * t)) (-Real.sin ((dd p q : ℝ) * θ) * ((dd p q : ℝ) * 1)) θ :=
        ((hasDerivAt_id θ).const_mul (dd p q : ℝ)).cos
      rw [mul_one] at hc
      exact hc.const_mul _
    exact HasDerivAt.fun_sum h'
  exact HasDerivAt.fun_sum h

lemma hasDerivAt_Uθ1 (m : ℕ) (K : ℕ → ℕ → ℝ) (r θ : ℝ) :
    HasDerivAt (fun t => Uθ1 m K r t) (Uθ2 m K r θ) θ := by
  unfold Uθ1 Uθ2
  have h : ∀ p ∈ range (m + 1), HasDerivAt
      (fun t => ∑ q ∈ range (m + 1), K p q * Rd m (dd p q) r * (-Real.sin ((dd p q : ℝ) * t) * (dd p q : ℝ)))
      (∑ q ∈ range (m + 1), K p q * Rd m (dd p q) r *
        (-Real.cos ((dd p q : ℝ) * θ) * (dd p q : ℝ) * (dd p q : ℝ))) θ := by
    intro p _
    have h' : ∀ q ∈ range (m + 1), HasDerivAt
        (fun t => K p q * Rd m (dd p q) r * (-Real.sin ((dd p q : ℝ) * t) * (dd p q : ℝ)))
        (K p q * Rd m (dd p q) r * (-Real.cos ((dd p q : ℝ) * θ) * (dd p q : ℝ) * (dd p q : ℝ))) θ := by
      intro q _
      have hs : HasDerivAt (fun t => Real.sin ((dd p q : ℝ) * t)) (Real.cos ((dd p q : ℝ) * θ) * ((dd p q : ℝ) * 1)) θ :=
        ((hasDerivAt_id θ).const_mul (dd p q : ℝ)).sin
      exact (((hs.neg).mul_const (dd p q : ℝ)).const_mul (K p q * Rd m (dd p q) r)).congr_deriv
        (by ring)
    exact HasDerivAt.fun_sum h'
  exact HasDerivAt.fun_sum h

lemma hasDerivAt_Ur (m : ℕ) (K : ℕ → ℕ → ℝ) {r : ℝ} (hr : r ^ 2 < 1) (θ : ℝ) :
    HasDerivAt (fun x => U m K x θ) (Ur1 m K r θ) r := by
  unfold U Ur1
  have h : ∀ p ∈ range (m + 1), HasDerivAt
      (fun x => ∑ q ∈ range (m + 1), K p q * Rd m (dd p q) x * Real.cos ((dd p q : ℝ) * θ))
      (∑ q ∈ range (m + 1), K p q * Rd1 m (dd p q) r * Real.cos ((dd p q : ℝ) * θ)) r := by
    intro p _
    have h' : ∀ q ∈ range (m + 1), HasDerivAt
        (fun x => K p q * Rd m (dd p q) x * Real.cos ((dd p q : ℝ) * θ))
        (K p q * Rd1 m (dd p q) r * Real.cos ((dd p q : ℝ) * θ)) r := fun q _ =>
      ((hasDerivAt_Rd m (dd p q) hr).const_mul (K p q)).mul_const _
    exact HasDerivAt.fun_sum h'
  exact HasDerivAt.fun_sum h

lemma hasDerivAt_Ur1 (m : ℕ) (K : ℕ → ℕ → ℝ) {r : ℝ} (hr : r ^ 2 < 1) (θ : ℝ) :
    HasDerivAt (fun x => Ur1 m K x θ) (Ur2 m K r θ) r := by
  unfold Ur1 Ur2
  have h : ∀ p ∈ range (m + 1), HasDerivAt
      (fun x => ∑ q ∈ range (m + 1), K p q * Rd1 m (dd p q) x * Real.cos ((dd p q : ℝ) * θ))
      (∑ q ∈ range (m + 1), K p q * Rd2 m (dd p q) r * Real.cos ((dd p q : ℝ) * θ)) r := by
    intro p _
    have h' : ∀ q ∈ range (m + 1), HasDerivAt
        (fun x => K p q * Rd1 m (dd p q) x * Real.cos ((dd p q : ℝ) * θ))
        (K p q * Rd2 m (dd p q) r * Real.cos ((dd p q : ℝ) * θ)) r := fun q _ =>
      ((hasDerivAt_Rd1 m (dd p q) hr).const_mul (K p q)).mul_const _
    exact HasDerivAt.fun_sum h'
  exact HasDerivAt.fun_sum h

lemma pde_U {m : ℕ} (K : ℕ → ℕ → ℝ) {r : ℝ} (hr : r ^ 2 < 1) (θ : ℝ) :
    (1 - r ^ 2) ^ 2 * (r ^ 2 * Ur2 m K r θ + r * Ur1 m K r θ + Uθ2 m K r θ) =
      4 * m * (m + 1) * r ^ 2 * U m K r θ := by
  unfold Ur2 Ur1 Uθ2 U
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (fun q hq => ?_))
  rw [Finset.mem_range] at hp hq
  have hd : dd p q ≤ m := by unfold dd; omega
  have := pde_Rd (m := m) (d := dd p q) hd hr
  linear_combination (K p q * Real.cos ((dd p q : ℝ) * θ)) * this

/-- **Maximum principle** for the test function `U` on the disk `r ≤ rs < 1`. -/
theorem max_principle {m : ℕ} (hm : 1 ≤ m) (K : ℕ → ℕ → ℝ) {rs : ℝ} (hrs0 : 0 < rs) (hrs1 : rs < 1)
    (hbd : ∀ θ, 0 ≤ U m K rs θ) (hctr : ∀ θ, 0 < U m K 0 θ) :
    ∀ r θ, 0 ≤ r → r ≤ rs → 0 ≤ U m K r θ := by
  have hcomp : IsCompact (Set.Icc 0 rs ×ˢ Set.Icc 0 (2 * π)) := isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc 0 rs ×ˢ Set.Icc 0 (2 * π)).Nonempty :=
    ⟨(0, 0), Set.mk_mem_prod ⟨le_rfl, hrs0.le⟩ ⟨le_rfl, by positivity⟩⟩
  have hsq : ∀ r, 0 ≤ r → r ≤ rs → r ^ 2 < 1 := fun r h0 h1 => by nlinarith
  have hcont : ContinuousOn (fun x : ℝ × ℝ => U m K x.1 x.2) (Set.Icc 0 rs ×ˢ Set.Icc 0 (2 * π)) := by
    unfold U
    apply continuousOn_finsetSum; intro p _
    apply continuousOn_finsetSum; intro q _
    intro x hx
    have hx1 : x.1 ^ 2 < 1 := hsq x.1 hx.1.1 hx.1.2
    have h1 : ContinuousAt (fun y : ℝ × ℝ => Rd m (dd p q) y.1) x :=
      (hasDerivAt_Rd m (dd p q) hx1).continuousAt.comp continuous_fst.continuousAt
    have h2 : ContinuousAt (fun y : ℝ × ℝ => Real.cos ((dd p q : ℝ) * y.2)) x :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd)).continuousAt
    exact ((continuousAt_const.mul h1).mul h2).continuousWithinAt
  obtain ⟨⟨r0, θ0⟩, hmem, hmin⟩ := hcomp.exists_isMinOn hne hcont
  rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hmem
  obtain ⟨⟨hr0a, hr0b⟩, ⟨hθa, hθb⟩⟩ := hmem
  have hmin' := isMinOn_iff.mp hmin
  have hminv : ∀ r θ, 0 ≤ r → r ≤ rs → U m K r0 θ0 ≤ U m K r θ := by
    intro r θ h0 h1
    rw [U_periodic m K r θ]
    have hI := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
    rw [zero_add] at hI
    exact hmin' (r, toIcoMod Real.two_pi_pos 0 θ) (Set.mk_mem_prod ⟨h0, h1⟩ ⟨hI.1, hI.2.le⟩)
  have hkey : 0 ≤ U m K r0 θ0 := by
    by_contra hneg
    push_neg at hneg
    have hr0ne0 : r0 ≠ 0 := by
      rintro rfl; have := hctr θ0; linarith
    have hr0nes : r0 ≠ rs := by
      rintro rfl; have := hbd θ0; linarith
    have hr0pos : 0 < r0 := lt_of_le_of_ne hr0a (Ne.symm hr0ne0)
    have hr0lt : r0 < rs := lt_of_le_of_ne hr0b hr0nes
    have hr0sq : r0 ^ 2 < 1 := hsq r0 hr0a hr0b
    -- θ direction
    have hθmin : IsLocalMin (fun t => U m K r0 t) θ0 :=
      Filter.Eventually.of_forall (fun t => hminv r0 t hr0a hr0b)
    have hg2 : 0 ≤ Uθ2 m K r0 θ0 :=
      second_deriv_nonneg (Filter.Eventually.of_forall (fun t => hasDerivAt_Uθ m K r0 t))
        (hasDerivAt_Uθ1 m K r0 θ0) hθmin
    -- r direction
    have hrmin : IsLocalMin (fun x => U m K x θ0) r0 := by
      filter_upwards [Icc_mem_nhds hr0pos hr0lt] with x hx
      exact hminv x θ0 hx.1 hx.2
    have hev : ∀ᶠ x in nhds r0, HasDerivAt (fun y => U m K y θ0) (Ur1 m K x θ0) x := by
      filter_upwards [Icc_mem_nhds hr0pos hr0lt] with x hx
      exact hasDerivAt_Ur m K (hsq x hx.1 (le_trans hx.2 le_rfl)) θ0
    have hf2 : 0 ≤ Ur2 m K r0 θ0 := second_deriv_nonneg hev (hasDerivAt_Ur1 m K hr0sq θ0) hrmin
    have hf1 : Ur1 m K r0 θ0 = 0 := hrmin.hasDerivAt_eq_zero (hasDerivAt_Ur m K hr0sq θ0)
    have hpde := pde_U (m := m) K hr0sq θ0
    rw [hf1] at hpde
    have hin : 0 ≤ r0 ^ 2 * Ur2 m K r0 θ0 + r0 * 0 + Uθ2 m K r0 θ0 := by
      have := mul_nonneg (sq_nonneg r0) hf2; linarith
    have hL : 0 ≤ (1 - r0 ^ 2) ^ 2 * (r0 ^ 2 * Ur2 m K r0 θ0 + r0 * 0 + Uθ2 m K r0 θ0) :=
      mul_nonneg (sq_nonneg _) hin
    have hm' : (0 : ℝ) < 4 * m * (m + 1) * r0 ^ 2 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      positivity
    have hR : 4 * m * (m + 1) * r0 ^ 2 * U m K r0 θ0 < 0 := mul_neg_of_pos_of_neg hm' hneg
    linarith
  intro r θ h0 h1
  exact le_trans hkey (hminv r θ h0 h1)

/-! ## Part 5: boundary data = Fejér kernel, centre value, the Fejér positivity, Theorem A. -/

lemma Pd_eq {m d : ℕ} (hd : d ≤ m) (r : ℝ) : Pd m d r = coef (m + 1) d (r ^ 2) * r ^ d := by
  unfold Pd mono acoef coef
  rw [show m + 1 - d = m - d + 1 by omega, Finset.sum_mul]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.mem_range] at hp
  rw [show m - d + 1 - 1 - p = m - (p + d) by omega, show m + 1 - 1 = m by omega,
    show d + (m - (p + d)) = m - p by omega, show m - d - (m - (p + d)) = p by omega,
    Nat.choose_symm (by omega : p + d ≤ m), Nat.choose_symm (by omega : p ≤ m)]
  rw [show 2 * p + d = 2 * p + d by rfl, pow_add, pow_mul]
  ring

lemma Pd_pos {m d : ℕ} (hd : d ≤ m) {r : ℝ} (hr : 0 < r) : 0 < Pd m d r := by
  rw [Pd_eq hd]
  exact mul_pos (coef_pos (by omega) (sq_nonneg r)) (pow_pos hr d)

lemma dd_le {m p q : ℕ} (hp : p < m + 1) (hq : q < m + 1) : dd p q ≤ m := by unfold dd; omega

/-! ## wDG run 2: the PD lemma for ARBITRARY test vectors (wDB's max principle with pair weights).
Only the even part of `|Σ w_p e^{ipθ}|²` matters for a real symmetric Toeplitz form, and it is the cosine polynomial
`Σ_{p,q} Re(conj w_p w_q) cos((p-q)θ) = |Σ w_p cos pθ|² + |Σ w_p sin pθ|² ≥ 0`. -/

lemma cos_dd (p q : ℕ) (θ : ℝ) :
    Real.cos ((dd p q : ℝ) * θ) = Real.cos ((p : ℝ) * θ) * Real.cos ((q : ℝ) * θ) +
      Real.sin ((p : ℝ) * θ) * Real.sin ((q : ℝ) * θ) := by
  rw [← Real.cos_sub]
  rcases le_total q p with hqp | hpq
  · have : (dd p q : ℝ) = (p : ℝ) - q := by
      unfold dd; rw [Nat.sub_eq_zero_of_le hqp, add_zero, Nat.cast_sub hqp]
    rw [this]; ring_nf
  · have : (dd p q : ℝ) = (q : ℝ) - p := by
      unfold dd; rw [Nat.sub_eq_zero_of_le hpq, zero_add, Nat.cast_sub hpq]
    rw [this, ← Real.cos_neg]; ring_nf

/-- `Σ_{p,q} Re(conj w_p w_q) C_p C_q = |Σ_p C_p w_p|² ≥ 0` for real `C`. -/
lemma re_quad_nonneg (M : ℕ) (w : ℕ → ℂ) (C : ℕ → ℝ) :
    0 ≤ ∑ p ∈ range M, ∑ q ∈ range M, (starRingEnd ℂ (w p) * w q).re * (C p * C q) := by
  have h : ∑ p ∈ range M, ∑ q ∈ range M, (starRingEnd ℂ (w p) * w q).re * (C p * C q) =
      (starRingEnd ℂ (∑ p ∈ range M, (C p : ℂ) * w p) * ∑ q ∈ range M, (C q : ℂ) * w q).re := by
    rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [map_mul, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [h, Complex.conj_mul']
  norm_cast
  positivity

/-- Pair weights `K_{pq} = Re(conj w_p w_q) / R_{|p-q|}(rs)`. -/
noncomputable def Kw (m : ℕ) (w : ℕ → ℂ) (rs : ℝ) (p q : ℕ) : ℝ :=
  (starRingEnd ℂ (w p) * w q).re / Rd m (dd p q) rs

/-- **PD lemma, core** (wDB's Fejér positivity generalised to every test vector): for `1 ≤ m`, `0 < rs < 1`,
`0 ≤ r ≤ rs`: `Σ_{p,q ≤ m} Re(conj w_p w_q) P_{|p-q|}(r)/P_{|p-q|}(rs) ≥ 0`. -/
theorem pd_core {m : ℕ} (hm : 1 ≤ m) {rs : ℝ} (hrs0 : 0 < rs) (hrs1 : rs < 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ rs) (w : ℕ → ℂ) :
    0 ≤ ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
      (starRingEnd ℂ (w p) * w q).re * (Pd m (dd p q) r / Pd m (dd p q) rs) := by
  have hDs : 0 < 1 - rs ^ 2 := by nlinarith
  have hD : 0 < 1 - r ^ 2 := by nlinarith
  have hRpos : ∀ p ∈ range (m + 1), ∀ q ∈ range (m + 1), 0 < Rd m (dd p q) rs := by
    intro p hp q hq
    rw [Finset.mem_range] at hp hq
    unfold Rd
    exact mul_pos (Pd_pos (dd_le hp hq) hrs0) (zpow_pos hDs _)
  by_cases hw : ∀ p ∈ range (m + 1), w p = 0
  · apply le_of_eq
    symm
    refine Finset.sum_eq_zero (fun p hp => Finset.sum_eq_zero (fun q _ => ?_))
    rw [hw p hp]; simp
  push_neg at hw
  obtain ⟨p0, hp0, hwp0⟩ := hw
  have hbd : ∀ θ, 0 ≤ U m (Kw m w rs) rs θ := by
    intro θ
    have e : U m (Kw m w rs) rs θ = ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
        (starRingEnd ℂ (w p) * w q).re * (Real.cos ((p : ℝ) * θ) * Real.cos ((q : ℝ) * θ)) +
        ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
        (starRingEnd ℂ (w p) * w q).re * (Real.sin ((p : ℝ) * θ) * Real.sin ((q : ℝ) * θ)) := by
      unfold U
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      unfold Kw
      rw [cos_dd, div_mul_cancel₀ _ (hRpos p hp q hq).ne']
      ring
    rw [e]
    exact add_nonneg (re_quad_nonneg _ w _) (re_quad_nonneg _ w _)
  have hctr : ∀ θ, 0 < U m (Kw m w rs) 0 θ := by
    intro θ
    unfold U
    have hterm : ∀ p ∈ range (m + 1), ∀ q ∈ range (m + 1),
        Kw m w rs p q * Rd m (dd p q) 0 * Real.cos ((dd p q : ℝ) * θ) =
          if p = q then Kw m w rs p p * Rd m 0 0 else 0 := by
      intro p hp q hq
      rw [Finset.mem_range] at hp hq
      split_ifs with h
      · subst h; simp [dd_self]
      · have hd1 : 1 ≤ dd p q := dd_pos h
        have : Rd m (dd p q) 0 = 0 := by
          unfold Rd; rw [Pd_eq (dd_le hp hq)]; simp [zero_pow (show dd p q ≠ 0 by omega)]
        rw [this]; ring
    rw [Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (hterm p hp))]
    simp only [Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_congr rfl (fun p hp => if_pos (Finset.mem_range.mp hp))]
    have hR0 : 0 < Rd m 0 0 := by
      unfold Rd; rw [Pd_eq (Nat.zero_le m)]
      simp only [pow_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        one_zpow]
      exact coef_pos (by omega) (le_refl _)
    have hnn : ∀ p ∈ range (m + 1), 0 ≤ Kw m w rs p p * Rd m 0 0 := by
      intro p hp
      have hRp := hRpos p hp p hp
      unfold Kw
      rw [dd_self] at hRp ⊢
      have hre : 0 ≤ (starRingEnd ℂ (w p) * w p).re := by
        rw [Complex.conj_mul']; norm_cast; positivity
      positivity
    have hpos : 0 < Kw m w rs p0 p0 * Rd m 0 0 := by
      have hRp := hRpos p0 hp0 p0 hp0
      unfold Kw
      rw [dd_self] at hRp ⊢
      have hn : 0 < ‖w p0‖ := norm_pos_iff.mpr hwp0
      have hre : 0 < (starRingEnd ℂ (w p0) * w p0).re := by
        rw [Complex.conj_mul']; norm_cast; positivity
      positivity
    exact Finset.sum_pos' hnn ⟨p0, hp0, hpos⟩
  have hU := max_principle hm (Kw m w rs) hrs0 hrs1 hbd hctr r 0 hr0 hr
  have e : U m (Kw m w rs) r 0 = ((1 - r ^ 2) ^ (-(m : ℤ)) / (1 - rs ^ 2) ^ (-(m : ℤ))) *
      ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
        (starRingEnd ℂ (w p) * w q).re * (Pd m (dd p q) r / Pd m (dd p q) rs) := by
    unfold U Kw Rd
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [mul_zero, Real.cos_zero, mul_one]
    have hP := Pd_pos (m := m) (dd_le (Finset.mem_range.mp hp) (Finset.mem_range.mp hq)) hrs0
    have hz1 : (1 - rs ^ 2) ^ (-(m : ℤ)) ≠ 0 := (zpow_pos hDs _).ne'
    field_simp
    try ring
  rw [e] at hU
  have hc : 0 < (1 - r ^ 2) ^ (-(m : ℤ)) / (1 - rs ^ 2) ^ (-(m : ℤ)) := div_pos (zpow_pos hD _) (zpow_pos hDs _)
  exact (mul_nonneg_iff_of_pos_left hc).mp hU

/-- The PD lemma up to `rs = 1` (limit `t → 1⁻`, as in wDB's `X_nonneg`). -/
theorem pd_core_le {m : ℕ} (hm : 1 ≤ m) {rs : ℝ} (hrs0 : 0 < rs) (hrs1 : rs ≤ 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ rs) (w : ℕ → ℂ) :
    0 ≤ ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
      (starRingEnd ℂ (w p) * w q).re * (Pd m (dd p q) r / Pd m (dd p q) rs) := by
  rcases hrs1.lt_or_eq with hlt | heq
  · exact pd_core hm hrs0 hlt hr0 hr w
  · subst heq
    rcases hr.lt_or_eq with hrlt | hreq
    · have hcont : ContinuousAt (fun t => ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
          (starRingEnd ℂ (w p) * w q).re * (Pd m (dd p q) r / Pd m (dd p q) t)) 1 := by
        have hsum : ∀ p ∈ range (m + 1), ContinuousAt (fun t => ∑ q ∈ range (m + 1),
            (starRingEnd ℂ (w p) * w q).re * (Pd m (dd p q) r / Pd m (dd p q) t)) 1 := by
          intro p hp
          have : ∀ q ∈ range (m + 1), ContinuousAt (fun t =>
              (starRingEnd ℂ (w p) * w q).re * (Pd m (dd p q) r / Pd m (dd p q) t)) 1 := by
            intro q hq
            rw [Finset.mem_range] at hp hq
            exact continuousAt_const.mul (continuousAt_const.div (hasDerivAt_mono _ _ _ 1).continuousAt
              (Pd_pos (dd_le hp hq) one_pos).ne')
          exact tendsto_finsetSum _ this
        exact tendsto_finsetSum _ hsum
      have hev : ∀ᶠ t in nhdsWithin 1 (Set.Iio 1), 0 ≤ ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
          (starRingEnd ℂ (w p) * w q).re * (Pd m (dd p q) r / Pd m (dd p q) t) := by
        filter_upwards [Ioo_mem_nhdsLT (show max r (1 / 2) < 1 by
          rcases le_total r (1 / 2) with h | h
          · rw [max_eq_right h]; norm_num
          · rw [max_eq_left h]; exact hrlt)] with t ht
        have ht1 : r ≤ t := le_trans (le_max_left _ _) ht.1.le
        have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right r (1 / 2)) ht.1.le)
        exact pd_core hm ht0 ht.2 hr0 ht1 w
      exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
    · rw [hreq]
      have h : ∀ p ∈ range (m + 1), ∀ q ∈ range (m + 1),
          (starRingEnd ℂ (w p) * w q).re * (Pd m (dd p q) 1 / Pd m (dd p q) 1) =
            (starRingEnd ℂ (w p) * w q).re * ((fun _ : ℕ => (1 : ℝ)) p * (fun _ : ℕ => (1 : ℝ)) q) := by
        intro p hp q hq
        rw [Finset.mem_range] at hp hq
        have := Pd_pos (m := m) (dd_le hp hq) one_pos
        rw [div_self this.ne']; simp
      rw [Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (h p hp))]
      exact re_quad_nonneg _ w (fun _ => 1)

end WDG234P
end PdBlock

/-! wDB run 11 (8 Dec): **WINDOW CND** `WinCND N` for every `N ≥ 2` (wDG's `hcnd`; dossier N14 (1) / N20): for `σ ≥ 1` and `Σ y = 0`,
`Σ_{p,q} y_p y_q ν_{|p−q|}(σ) ≥ 0`. Proof: wDG's PD lemma `WDG234P.pd_core_le` (inward ratios `φ_d(s')/φ_d(s)`, `s' ≤ s ≤ 1`) turned
outward by palindromy (`L_d(−u) = L_d(u) − m u`, `L_d(u) = log φ_d(e^u)`), so `h(t) = Σ y_p y_q φ_d(σe^t)/φ_d(σ) ≥ 0` for `t ≥ 0`;
`h(0) = (Σ y)² = 0` ⇒ `h'(0) = Σ y_p y_q (ν_d(σ) + m/2) ≥ 0`, and the constant `m/2` drops out on `Σ y = 0`. -/

namespace WDB234G

open Finset Real WDB234A WDB234Y WDB234P

/-- `L_d(u) = log φ_d(e^u) = (d/2)u + log Q_d(e^u)`. -/
noncomputable def Lg (N d : ℕ) (u : ℝ) : ℝ := (d : ℝ) / 2 * u + Real.log (coef N d (Real.exp u))

lemma hasDerivAt_Lg {N d : ℕ} (hd : d < N) (u : ℝ) :
    HasDerivAt (Lg N d) (nuP N d (Real.exp u) + ((N : ℝ) - 1) / 2) u := by
  have e : Lg N d = fun v => (d : ℝ) / 2 * v + Real.log (coef N d (Real.exp v)) := rfl
  rw [e]
  have hc : coef N d (Real.exp u) ≠ 0 := (coef_pos hd (Real.exp_pos u).le).ne'
  have h1 := (hasDerivAt_id' u).const_mul ((d : ℝ) / 2)
  have h2 := (hasDerivAt_coef_exp N d u).log hc
  refine (h1.add h2).congr_deriv ?_
  rw [nuP]
  ring

/-- Palindromy: `L_d(−u) = L_d(u) − m u`. -/
lemma Lg_neg {N d : ℕ} (hd : d < N) (u : ℝ) : Lg N d (-u) = Lg N d u - ((N : ℝ) - 1) * u := by
  unfold Lg
  have hpal := WDB234X.coef_palin hd (Real.exp_pos u)
  have he : 1 / Real.exp u = Real.exp (-u) := by rw [Real.exp_neg, one_div]
  rw [he] at hpal
  have hc := coef_pos hd (Real.exp_pos (-u)).le
  rw [hpal, Real.log_mul (pow_ne_zero _ (Real.exp_pos u).ne') hc.ne', Real.log_pow, Real.log_exp]
  have hcast : ((N - 1 - d : ℕ) : ℝ) = (N : ℝ) - 1 - d := by
    rw [Nat.cast_sub (show d ≤ N - 1 by omega), Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
  rw [hcast]
  ring

lemma coef_eqG (N k : ℕ) (x : ℝ) : WDG234P.coef N k x = coef N k x := rfl

lemma Pd_exp {m d : ℕ} (hd : d ≤ m) (u : ℝ) :
    WDG234P.Pd m d (Real.exp (u / 2)) = Real.exp (Lg (m + 1) d u) := by
  rw [WDG234P.Pd_eq hd, coef_eqG, Lg, Real.exp_add,
    Real.exp_log (coef_pos (by omega : d < m + 1) (Real.exp_pos u).le)]
  have h1 : Real.exp (u / 2) ^ 2 = Real.exp u := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : Real.exp (u / 2) ^ d = Real.exp ((d : ℝ) / 2 * u) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h1, h2]
  ring

/-- Inward PD (wDG's `pd_core_le`) for real vectors on `Fin (m+1)`: `u ≤ u0 ≤ 0`. -/
lemma pd_in {m : ℕ} (hm : 1 ≤ m) {u u0 : ℝ} (hu0 : u0 ≤ 0) (hu : u ≤ u0) (x : Fin (m + 1) → ℝ) :
    0 ≤ ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
      x p * x q * Real.exp (Lg (m + 1) (dd p.1 q.1) u - Lg (m + 1) (dd p.1 q.1) u0) := by
  have h := WDG234P.pd_core_le hm (Real.exp_pos (u0 / 2)) (by rw [Real.exp_le_one_iff]; linarith)
    (Real.exp_pos (u / 2)).le (Real.exp_le_exp.mpr (by linarith))
    (fun p => if h : p < m + 1 then ((x ⟨p, h⟩ : ℝ) : ℂ) else 0)
  convert h using 1
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  beta_reduce
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have hdd : WDG234P.dd p.1 q.1 = dd p.1 q.1 := rfl
  have hle : dd p.1 q.1 ≤ m := by unfold dd; omega
  rw [dif_pos p.2, dif_pos q.2, hdd, Pd_exp hle, Pd_exp hle, ← Real.exp_sub, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Outward PD: `v ≥ 0`, `t ≥ 0`: `Σ x_p x_q φ_d(e^{v+t})/φ_d(e^v) ≥ 0` (palindromy turns inward into outward). -/
lemma pd_out {m : ℕ} (hm : 1 ≤ m) {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) (x : Fin (m + 1) → ℝ) :
    0 ≤ ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
      x p * x q * Real.exp (Lg (m + 1) (dd p.1 q.1) (v + t) - Lg (m + 1) (dd p.1 q.1) v) := by
  have h := pd_in hm (u := -(v + t)) (u0 := -v) (by linarith) (by linarith) x
  have e : ∀ p q : Fin (m + 1),
      x p * x q * Real.exp (Lg (m + 1) (dd p.1 q.1) (-(v + t)) - Lg (m + 1) (dd p.1 q.1) (-v)) =
      Real.exp (-((m : ℝ) * t)) *
        (x p * x q * Real.exp (Lg (m + 1) (dd p.1 q.1) (v + t) - Lg (m + 1) (dd p.1 q.1) v)) := by
    intro p q
    have hd : dd p.1 q.1 < m + 1 := dd_lt p.2 q.2
    rw [Lg_neg hd, Lg_neg hd]
    have h2 : Lg (m + 1) (dd p.1 q.1) (v + t) - (((m + 1 : ℕ) : ℝ) - 1) * (v + t) -
        (Lg (m + 1) (dd p.1 q.1) v - (((m + 1 : ℕ) : ℝ) - 1) * v) =
        -((m : ℝ) * t) + (Lg (m + 1) (dd p.1 q.1) (v + t) - Lg (m + 1) (dd p.1 q.1) v) := by
      push_cast; ring
    rw [h2, Real.exp_add]
    ring
  simp_rw [e, ← Finset.mul_sum] at h
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp h

/-- **WINDOW CND** (wDG's `hcnd` for every `σ ≥ 1`, every `N ≥ 2`). -/
theorem winCND_holds {N : ℕ} (hN : 2 ≤ N) : WinCND N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  intro σ hσ y hy
  have hv0 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have hσv : Real.exp (Real.log σ) = σ := Real.exp_log (by linarith)
  have hd : HasDerivAt (fun t => ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
      y p * y q * Real.exp (Lg (m + 1) (dd p.1 q.1) (Real.log σ + t) - Lg (m + 1) (dd p.1 q.1) (Real.log σ)))
      (∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
        y p * y q * (nuP (m + 1) (dd p.1 q.1) σ + (((m + 1 : ℕ) : ℝ) - 1) / 2)) 0 := by
    refine HasDerivAt.fun_sum (fun p _ => HasDerivAt.fun_sum (fun q _ => ?_))
    have hdq : dd p.1 q.1 < m + 1 := dd_lt p.2 q.2
    have h2 := HasDerivAt.comp_const_add (Real.log σ) 0 (hasDerivAt_Lg hdq (Real.log σ + 0))
    have h3 := (h2.sub_const (Lg (m + 1) (dd p.1 q.1) (Real.log σ))).exp
    have h4 := h3.const_mul (y p * y q)
    refine h4.congr_deriv ?_
    rw [add_zero, hσv, sub_self, Real.exp_zero, one_mul]
  have hlim := hd.tendsto_slope_zero_right
  have hD : 0 ≤ ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
      y p * y q * (nuP (m + 1) (dd p.1 q.1) σ + (((m + 1 : ℕ) : ℝ) - 1) / 2) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hpos := pd_out hm hv0 ht'.le y
    have h0 : (∑ p : Fin (m + 1), ∑ q : Fin (m + 1), y p * y q *
        Real.exp (Lg (m + 1) (dd p.1 q.1) (Real.log σ + 0) - Lg (m + 1) (dd p.1 q.1) (Real.log σ))) = 0 := by
      simp only [add_zero, sub_self, Real.exp_zero, mul_one]
      rw [← Finset.sum_mul_sum, hy, mul_zero]
    rw [zero_add, h0, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht'.le) hpos
  have hsplit : ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
      y p * y q * (nuP (m + 1) (dd p.1 q.1) σ + (((m + 1 : ℕ) : ℝ) - 1) / 2) =
      qf (fun k => nuP (m + 1) k σ) y + (((m + 1 : ℕ) : ℝ) - 1) / 2 * (∑ p, y p) ^ 2 := by
    unfold qf
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    ring
  rw [hsplit, hy] at hD
  simpa using hD

end WDB234G

/-! wDB run 11 (8 Dec): **SCHUR REDUCTION** (wDH8.1) of the outer pairs. For a pair `a < b`, `a + b ≥ 0`, `τ = b − a`,
`Y_k = Ymean N k a b` (`Y_0 = m/2`), `D_k = Y_0 − Y_k`:
  `P(θ) = D_N(θ) + Q_τ(θ) + H(τ)`,  `H(s) = ½[N(e^{sY₀} − 1 − sY₀) + 2Σ(N−k)(e^{sY_k} − 1 − sY_k) cos kθ]`  (exact, `pfun_split`),
  `H'' (s) = ½ e^{sY₀}·[c₀t₀ + 2Σ c_k t_k cos kθ]`, `c_k = (N−k)Y_k²` (the coefficients of `E₁`), `t_k = e^{−sD_k}`;
  `D` is window-CND for the pair (`pair_cnd`, from `winCND_holds` by the mean value theorem), so `Toep(t) ⪰ 0` (`schoenberg`, proved:
  `B_pq = D_p + D_q − D_{|p−q|}` is PSD, Hadamard exponential series); then `E₁ ≥ 0` + CARATHÉODORY–FEJÉR (`CaraFejer`, classical,
  NOT in Mathlib — the only named hypothesis) give `H'' ≥ 0` on `[0, τ]`; `H(0) = H'(0) = 0` ⇒ `H(τ) ≥ 0` ⇒ `P ≥ D_N + Q_τ`. -/

namespace WDB234G

open Finset Real WDB234A WDB234Y WDB234P WDB234I

/-- **Carathéodory–Fejér** (classical, real symmetric form; via Fejér–Riesz): a PSD `n × n` Toeplitz section `t` and a nonnegative
cosine polynomial `c₀ + 2Σ c_k cos kφ` give `c₀t₀ + 2Σ c_k t_k cos kθ ≥ 0`. -/
def CaraFejer : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (t c : ℕ → ℝ), (∀ x : Fin n → ℝ, 0 ≤ qf t x) →
    (∀ φ : ℝ, 0 ≤ c 0 + 2 * ∑ k ∈ Ico 1 n, c k * Real.cos (k * φ)) →
    ∀ θ : ℝ, 0 ≤ c 0 * t 0 + 2 * ∑ k ∈ Ico 1 n, c k * t k * Real.cos (k * θ)

/-! ### Schoenberg (window) -/

lemma dot_mat {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) :
    dotProduct (star z) (M.mulVec z) = ∑ p, ∑ q, z p * z q * M p q := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))

lemma psd_quad {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef) (z : Fin N → ℝ) :
    0 ≤ ∑ p, ∑ q, z p * z q * M p q := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 z
  rwa [dot_mat] at h

lemma psd_of_quad {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hH : M.IsHermitian)
    (h : ∀ z : Fin N → ℝ, 0 ≤ ∑ p, ∑ q, z p * z q * M p q) : M.PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun z => by rw [dot_mat]; exact h z⟩

lemma psd_hpow {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.PosSemidef) (n : ℕ) :
    (Matrix.of fun p q => B p q ^ n).PosSemidef := by
  induction n with
  | zero =>
    refine psd_of_quad (Matrix.IsHermitian.ext fun p q => by simp) (fun z => ?_)
    simp only [Matrix.of_apply, pow_zero, mul_one]
    rw [← Finset.sum_mul_sum]
    exact mul_self_nonneg _
  | succ n ih =>
    have e : (Matrix.of fun p q => B p q ^ (n + 1)) = Matrix.hadamard (Matrix.of fun p q => B p q ^ n) B := by
      ext p q
      simp only [Matrix.of_apply, Matrix.hadamard_apply, pow_succ]
    rw [e]
    exact Matrix.PosSemidef.hadamard ih hB

lemma sum_ind {N : ℕ} (e0 : Fin N) (S : ℝ) (g : Fin N → ℝ) :
    ∑ p, (if p = e0 then S else 0) * g p = S * g e0 := by
  rw [Finset.sum_eq_single e0 (fun b _ hb => by rw [if_neg hb, zero_mul])
    (fun h => absurd (Finset.mem_univ e0) h), if_pos rfl]

/-- **SCHOENBERG (window)**: `D` CND on `Fin N` (`qf D y ≤ 0` for `Σ y = 0`), `D 0 = 0`, `r ≥ 0` ⇒ `Toep(e^{−rD}) ⪰ 0`. -/
theorem schoenberg {N : ℕ} {D : ℕ → ℝ} (hD0 : D 0 = 0)
    (hD : ∀ y : Fin N → ℝ, ∑ p, y p = 0 → qf D y ≤ 0) {r : ℝ} (hr : 0 ≤ r) (x : Fin N → ℝ) :
    0 ≤ qf (fun k => Real.exp (-(r * D k))) x := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [qf]
  set B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun p q => D p.1 + D q.1 - D (dd p.1 q.1) with hBdef
  have hB : B.PosSemidef := by
    refine psd_of_quad (Matrix.IsHermitian.ext fun p q => ?_) (fun z => ?_)
    · simp only [hBdef, Matrix.of_apply, star_trivial]
      rw [dd_swap]
      ring
    · set S := ∑ p, z p with hS
      set e0 : Fin N := ⟨0, hN⟩ with he0
      set y : Fin N → ℝ := fun p => z p - (if p = e0 then S else 0) with hy
      have hys : ∑ p, y p = 0 := by
        simp only [hy, Finset.sum_sub_distrib]
        rw [Finset.sum_ite_eq' Finset.univ e0 (fun _ => S), if_pos (Finset.mem_univ _)]
        ring
      have h1 := hD y hys
      have hq : ∀ p : Fin N, ∑ q, y q * D (dd p.1 q.1) = ∑ q, z q * D (dd p.1 q.1) - S * D p.1 := by
        intro p
        simp only [hy, sub_mul, Finset.sum_sub_distrib]
        rw [sum_ind e0 S (fun q => D (dd p.1 q.1))]
        have : dd p.1 (e0 : ℕ) = p.1 := by simp [he0, dd]
        rw [this]
      have e1 : qf D y = ∑ p, y p * ∑ q, y q * D (dd p.1 q.1) := by
        unfold qf
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun q _ => by ring)
      have e2 : ∑ p, y p * ∑ q, y q * D (dd p.1 q.1) =
          ∑ p, z p * (∑ q, z q * D (dd p.1 q.1) - S * D p.1) -
            S * (∑ q, z q * D (dd (e0 : ℕ) q.1) - S * D (e0 : ℕ)) := by
        simp_rw [hq]
        simp only [hy, sub_mul, Finset.sum_sub_distrib]
        rw [sum_ind e0 S (fun p => ∑ q, z q * D (dd p.1 q.1) - S * D p.1)]
      have h0 : ∑ q, z q * D (dd (e0 : ℕ) q.1) = ∑ q, z q * D q.1 := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        have : dd (e0 : ℕ) q.1 = q.1 := by simp [he0, dd]
        rw [this]
      have hd0 : D (e0 : ℕ) = 0 := by simpa [he0] using hD0
      have e3 : ∑ p, z p * (∑ q, z q * D (dd p.1 q.1) - S * D p.1) =
          ∑ p, z p * ∑ q, z q * D (dd p.1 q.1) - S * ∑ p, z p * D p.1 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun p _ => by ring)
      have hzB : ∑ p, ∑ q, z p * z q * B p q =
          2 * S * ∑ p, z p * D p.1 - ∑ p, z p * ∑ q, z q * D (dd p.1 q.1) := by
        have t1 : ∑ p, ∑ q, z p * z q * B p q =
            ∑ p, ∑ q, (z q * (z p * D p.1) + z p * (z q * D q.1) - z p * (z q * D (dd p.1 q.1))) := by
          refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
          simp only [hBdef, Matrix.of_apply]
          ring
        have t2 : ∀ p : Fin N, ∑ q, (z q * (z p * D p.1) + z p * (z q * D q.1) - z p * (z q * D (dd p.1 q.1))) =
            S * (z p * D p.1) + z p * ∑ q, z q * D q.1 - z p * ∑ q, z q * D (dd p.1 q.1) := by
          intro p
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hS, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        rw [t1, Finset.sum_congr rfl (fun p _ => t2 p), Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, ← hS]
        ring
      rw [e1, e2, e3, h0, hd0] at h1
      rw [hzB]
      linarith
  set z : Fin N → ℝ := fun p => x p * Real.exp (-(r * D p.1)) with hz
  have hexp : 0 ≤ ∑ p, ∑ q, z p * z q * Real.exp (r * B p q) := by
    have hs : HasSum (fun n : ℕ => ∑ p, ∑ q, z p * z q * ((r * B p q) ^ n / (n.factorial : ℝ)))
        (∑ p, ∑ q, z p * z q * Real.exp (r * B p q)) := by
      refine hasSum_sum (fun p _ => hasSum_sum (fun q _ => ?_))
      have h := NormedSpace.expSeries_div_hasSum_exp (r * B p q)
      rw [← congr_fun Real.exp_eq_exp_ℝ (r * B p q)] at h
      exact h.mul_left (z p * z q)
    refine hs.nonneg (fun n => ?_)
    have h1 := psd_quad (psd_hpow hB n) z
    have e : ∑ p, ∑ q, z p * z q * ((r * B p q) ^ n / (n.factorial : ℝ)) =
        r ^ n / (n.factorial : ℝ) * ∑ p, ∑ q, z p * z q * (Matrix.of fun p q => B p q ^ n) p q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      simp only [Matrix.of_apply]
      rw [mul_pow]
      ring
    rw [e]
    exact mul_nonneg (by positivity) h1
  have hfin : qf (fun k => Real.exp (-(r * D k))) x = ∑ p, ∑ q, z p * z q * Real.exp (r * B p q) := by
    unfold qf
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    simp only [hz, hBdef, Matrix.of_apply]
    rw [show -(r * D (dd p.1 q.1)) = -(r * D p.1) + -(r * D q.1) + r * (D p.1 + D q.1 - D (dd p.1 q.1)) by ring,
      Real.exp_add, Real.exp_add]
    ring
  rw [hfin]
  exact hexp

/-! ### pair CND (from `winCND_holds`) -/

lemma qf_add2 {N : ℕ} (A B : ℕ → ℝ) (x : Fin N → ℝ) :
    qf (fun k => A k + B k) x = qf A x + qf B x := by
  unfold qf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun q _ => by ring)

lemma qf_const {N : ℕ} (c : ℝ) (x : Fin N → ℝ) : qf (fun _ => c) x = c * (∑ p, x p) ^ 2 := by
  have h := qf_smul (N := N) c (fun _ => (1 : ℝ)) x
  rw [qf_ones] at h
  rw [← h]
  exact qf_congr (fun k _ => by ring) x

lemma nuP_zero_le {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ) : nuP N 0 σ ≤ ((N : ℝ) - 1) / 2 := by
  have hc := coef_pos (show 0 < N by omega) hσ.le
  have h1 := coefD_le N 0 (by omega) hσ.le
  have hr1 : coefD N 0 σ / coef N 0 σ ≤ (N : ℝ) - 1 - ((0 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hc]; linarith
  unfold nuP
  push_cast at hr1 ⊢
  linarith

/-- `qf(pent(σ)) y ≥ 0` for `Σ y = 0`, `σ ≥ 1` (window CND + `ν₀ ≤ m/2`). -/
lemma qf_pent_nonneg {N : ℕ} (hN : 2 ≤ N) {σ : ℝ} (hσ : 1 ≤ σ) (y : Fin N → ℝ) (hy : ∑ p, y p = 0) :
    0 ≤ qf (pent N σ) y := by
  have h1 := winCND_holds hN σ hσ y hy
  have e : qf (pent N σ) y = qf (fun k => nuP N k σ) y +
      qf (fun k => if k = 0 then ((N : ℝ) - 1) / 2 - nuP N 0 σ else 0) y := by
    rw [← qf_add2]
    refine qf_congr (fun k _ => ?_) y
    by_cases hk : k = 0
    · subst hk; rw [pent, if_pos rfl, if_pos rfl]; ring
    · rw [pent, if_neg hk, if_neg hk]; ring
  rw [e, qf_diag]
  have h2 := nuP_zero_le (N := N) (by omega) (show (0 : ℝ) < σ by linarith)
  have h3 : 0 ≤ (((N : ℝ) - 1) / 2 - nuP N 0 σ) * ∑ p, y p ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg (fun p _ => sq_nonneg _))
  linarith

/-- `u ↦ qf(E(u)) y` is nondecreasing on `[0, ∞)` for `Σ y = 0`. -/
lemma qfE_mono {N : ℕ} (hN : 2 ≤ N) (y : Fin N → ℝ) (hy : ∑ p, y p = 0) {u1 u2 : ℝ} (h0 : 0 ≤ u1)
    (h12 : u1 ≤ u2) : qf (fun k => Eent N k u1) y ≤ qf (fun k => Eent N k u2) y := by
  rcases eq_or_lt_of_le h12 with h | h
  · rw [h]
  have hd : ∀ t, HasDerivAt (fun s => qf (fun k => Eent N k s) y) (qf (pent N (Real.exp t)) y) t :=
    fun t => hasDerivAt_qf y (fun k hk => hasDerivAt_Eent hk t)
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun s => qf (fun k => Eent N k s) y)
    (fun t => qf (pent N (Real.exp t)) y) h (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => hd t)
  have hpos : 0 ≤ qf (pent N (Real.exp c)) y :=
    qf_pent_nonneg hN (Real.one_le_exp (by linarith [hc.1])) y hy
  have hcd' : qf (pent N (Real.exp c)) y =
      (qf (fun k => Eent N k u2) y - qf (fun k => Eent N k u1) y) / (u2 - u1) := hcd
  rw [hcd'] at hpos
  have := (div_nonneg_iff.mp hpos)
  rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
  · linarith
  · linarith

/-- **PAIR CND**: `D_k = Y_0 − Y_k` (`Y = Ymean`) is window-CND for every pair `a < b`, `a + b ≥ 0`. -/
lemma pair_cnd {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hab : a < b) (hsum : 0 ≤ a + b) (y : Fin N → ℝ)
    (hy : ∑ p, y p = 0) : qf (fun k => Ymean N 0 a b - Ymean N k a b) y ≤ 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have e1 : qf (fun k => Ymean N 0 a b - Ymean N k a b) y = - qf (fun k => Ymean N k a b) y := by
    have := qf_sub (fun _ => Ymean N 0 a b) (fun k => Ymean N k a b) y
    rw [← this, qf_const, hy]
    ring
  have e2 : qf (fun k => Ymean N k a b) y = (1 / (b - a)) * qf (fun k => Eent N k b - Eent N k a) y := by
    rw [← qf_smul]
    refine qf_congr (fun k _ => ?_) y
    unfold Ymean
    ring
  have hZ : 0 ≤ qf (fun k => Eent N k b - Eent N k a) y := by
    rcases le_or_gt 0 a with ha | ha
    · rw [← qf_sub]
      exact sub_nonneg.mpr (qfE_mono hN y hy ha hab.le)
    · -- `E_k(a) = E_k(−a)` for `k ≥ 1`; at `k = 0` the extra `m·(−a) ≥ 0` on the diagonal
      have e3 : qf (fun k => Eent N k b - Eent N k a) y =
          qf (fun k => Eent N k b - Eent N k (-a)) y +
            qf (fun k => if k = 0 then ((N : ℝ) - 1) * (-a) else 0) y := by
        rw [← qf_add2]
        refine qf_congr (fun k hk => ?_) y
        by_cases hk0 : k = 0
        · subst hk0
          rw [Eent_zero, Eent_zero, Eent_zero, if_pos rfl]
          ring
        · rw [if_neg hk0, Eent_neg hk0 hk a]
          ring
      rw [e3, qf_diag, ← qf_sub]
      have hm := qfE_mono hN y hy (show 0 ≤ -a by linarith) (show -a ≤ b by linarith)
      have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have h4 : 0 ≤ ((N : ℝ) - 1) * (-a) * ∑ p, y p ^ 2 :=
        mul_nonneg (mul_nonneg hN1 (by linarith)) (Finset.sum_nonneg (fun p _ => sq_nonneg _))
      linarith
  rw [e1, e2]
  have : 0 ≤ (1 / (b - a)) * qf (fun k => Eent N k b - Eent N k a) y := mul_nonneg (by positivity) hZ
  linarith

/-! ### Taylor / convexity -/

/-- `H(s)` (see the header). -/
noncomputable def Hs (N : ℕ) (Y : ℕ → ℝ) (θ s : ℝ) : ℝ :=
  ((N : ℝ) * (Real.exp (s * Y 0) - 1 - s * Y 0) +
    2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * ((Real.exp (s * Y k) - 1 - s * Y k) * Real.cos (k * θ))) / 2

noncomputable def H1s (N : ℕ) (Y : ℕ → ℝ) (θ s : ℝ) : ℝ :=
  ((N : ℝ) * (Y 0 * Real.exp (s * Y 0) - Y 0) +
    2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * ((Y k * Real.exp (s * Y k) - Y k) * Real.cos (k * θ))) / 2

noncomputable def H2s (N : ℕ) (Y : ℕ → ℝ) (θ s : ℝ) : ℝ :=
  ((N : ℝ) * (Y 0 ^ 2 * Real.exp (s * Y 0)) +
    2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * ((Y k ^ 2 * Real.exp (s * Y k)) * Real.cos (k * θ))) / 2

lemma hasDerivAt_Hs (N : ℕ) (Y : ℕ → ℝ) (θ s : ℝ) : HasDerivAt (Hs N Y θ) (H1s N Y θ s) s := by
  have hterm : ∀ y : ℝ, HasDerivAt (fun s => Real.exp (s * y) - 1 - s * y) (y * Real.exp (s * y) - y) s := by
    intro y
    have h1 := ((hasDerivAt_id' s).mul_const y).exp
    have h2 := (hasDerivAt_id' s).mul_const y
    exact ((h1.sub_const 1).sub h2).congr_deriv (by ring)
  have hsum : HasDerivAt (fun s => ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * ((Real.exp (s * Y k) - 1 - s * Y k) * Real.cos (k * θ)))
      (∑ k ∈ Ico 1 N, ((N : ℝ) - k) * ((Y k * Real.exp (s * Y k) - Y k) * Real.cos (k * θ))) s :=
    HasDerivAt.fun_sum (fun k _ => ((hterm (Y k)).mul_const (Real.cos (k * θ))).const_mul ((N : ℝ) - k))
  have e : Hs N Y θ = fun s => ((N : ℝ) * (Real.exp (s * Y 0) - 1 - s * Y 0) +
      2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * ((Real.exp (s * Y k) - 1 - s * Y k) * Real.cos (k * θ))) / 2 := rfl
  rw [e]
  exact ((((hterm (Y 0)).const_mul (N : ℝ)).add (hsum.const_mul 2)).div_const 2)

lemma hasDerivAt_H1s (N : ℕ) (Y : ℕ → ℝ) (θ s : ℝ) : HasDerivAt (H1s N Y θ) (H2s N Y θ s) s := by
  have hterm : ∀ y : ℝ, HasDerivAt (fun s => y * Real.exp (s * y) - y) (y ^ 2 * Real.exp (s * y)) s := by
    intro y
    have h1 := (((hasDerivAt_id' s).mul_const y).exp).const_mul y
    exact (h1.sub_const y).congr_deriv (by ring)
  have hsum : HasDerivAt (fun s => ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * ((Y k * Real.exp (s * Y k) - Y k) * Real.cos (k * θ)))
      (∑ k ∈ Ico 1 N, ((N : ℝ) - k) * ((Y k ^ 2 * Real.exp (s * Y k)) * Real.cos (k * θ))) s :=
    HasDerivAt.fun_sum (fun k _ => ((hterm (Y k)).mul_const (Real.cos (k * θ))).const_mul ((N : ℝ) - k))
  have e : H1s N Y θ = fun s => ((N : ℝ) * (Y 0 * Real.exp (s * Y 0) - Y 0) +
      2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * ((Y k * Real.exp (s * Y k) - Y k) * Real.cos (k * θ))) / 2 := rfl
  rw [e]
  exact ((((hterm (Y 0)).const_mul (N : ℝ)).add (hsum.const_mul 2)).div_const 2)

/-- `H(0) = H'(0) = 0`, `H'' ≥ 0` on `[0, τ]` ⇒ `H(τ) ≥ 0`. -/
theorem Hs_nonneg (N : ℕ) (Y : ℕ → ℝ) (θ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hG : ∀ s, 0 ≤ s → s ≤ τ → 0 ≤ H2s N Y θ s) : 0 ≤ Hs N Y θ τ := by
  have hH0 : Hs N Y θ 0 = 0 := by simp [Hs]
  have hH10 : H1s N Y θ 0 = 0 := by simp [H1s]
  have h1 : ∀ s, 0 < s → s ≤ τ → 0 ≤ H1s N Y θ s := by
    intro s hs hsτ
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (H1s N Y θ) (H2s N Y θ) hs
      (fun t _ => (hasDerivAt_H1s N Y θ t).continuousAt.continuousWithinAt)
      (fun t _ => hasDerivAt_H1s N Y θ t)
    have hg := hG c hc.1.le (by linarith [hc.2])
    rw [hcd, hH10, sub_zero, sub_zero] at hg
    have := (div_nonneg_iff.mp hg)
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith
  rcases eq_or_lt_of_le hτ with h | h
  · rw [← h, hH0]
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (Hs N Y θ) (H1s N Y θ) h
    (fun t _ => (hasDerivAt_Hs N Y θ t).continuousAt.continuousWithinAt)
    (fun t _ => hasDerivAt_Hs N Y θ t)
  have hg := h1 c hc.1 hc.2.le
  rw [hcd, hH0, sub_zero, sub_zero] at hg
  have := (div_nonneg_iff.mp hg)
  rcases this with ⟨h', _⟩ | ⟨_, h'⟩
  · exact h'
  · linarith

/-! ### the exact split `P = D_N + Q_τ + H(τ)` and the reduction -/

/-- `χ_τ(y) = ½(τy − 1 + e^{−τy})`. -/
noncomputable def chiT (τ y : ℝ) : ℝ := (τ * y - 1 + Real.exp (-(τ * y))) / 2

/-- `D_N(θ) + Q_τ(θ)` for the pair (`Y = Ymean`, `τ = b − a`). -/
noncomputable def DQ (N : ℕ) (a b θ : ℝ) : ℝ :=
  (N : ℝ) + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) +
    (N : ℝ) * chiT (b - a) (Ymean N 0 a b) +
    2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (chiT (b - a) (Ymean N k a b) * Real.cos (k * θ))

lemma cosh_split (τ y : ℝ) : Real.cosh (τ * y) = 1 + chiT τ y + (Real.exp (τ * y) - 1 - τ * y) / 2 := by
  rw [Real.cosh_eq, chiT]
  ring

lemma pfun_split {N : ℕ} {a b : ℝ} (hab : a < b) (θ : ℝ) :
    Pfun N a b θ = DQ N a b θ + Hs N (fun k => Ymean N k a b) θ (b - a) := by
  have hs : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (Real.cosh (Eent N k b - Eent N k a) * Real.cos (k * θ)) =
      ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) +
        ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (chiT (b - a) (Ymean N k a b) * Real.cos (k * θ)) +
        (∑ k ∈ Ico 1 N, ((N : ℝ) - k) *
          ((Real.exp ((b - a) * Ymean N k a b) - 1 - (b - a) * Ymean N k a b) * Real.cos (k * θ))) / 2 := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Z_eq_Ymean N k hab, cosh_split]
    ring
  unfold Pfun DQ Hs
  rw [Z_eq_Ymean N 0 hab, cosh_split, hs]
  ring

/-- **SCHUR REDUCTION** (wDH8.1, formal; Carathéodory–Fejér as the only named input): `E₁ ≥ 0` for the pair ⇒ `P ≥ D_N + Q_τ`. -/
theorem pfun_ge_DQ (hCF : CaraFejer) {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hab : a < b) (hsum : 0 ≤ a + b)
    (hE1 : ∀ φ : ℝ, 0 ≤ Ej N a b 1 φ) (θ : ℝ) : DQ N a b θ ≤ Pfun N a b θ := by
  rw [pfun_split hab θ]
  suffices h : 0 ≤ Hs N (fun k => Ymean N k a b) θ (b - a) by linarith
  refine Hs_nonneg N _ θ (sub_pos.mpr hab).le (fun s hs _ => ?_)
  set Y : ℕ → ℝ := fun k => Ymean N k a b with hY
  set D : ℕ → ℝ := fun k => Y 0 - Y k with hD
  have hD0 : D 0 = 0 := by simp [hD]
  have hcnd : ∀ y : Fin N → ℝ, ∑ p, y p = 0 → qf D y ≤ 0 := fun y hy => pair_cnd hN hab hsum y hy
  have ht := schoenberg hD0 hcnd hs
  have hc : ∀ φ : ℝ, 0 ≤ (N : ℝ) * Y 0 ^ 2 + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Y k ^ 2 * Real.cos (k * φ) := by
    intro φ
    have h := hE1 φ
    unfold Ej at h
    have e : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (Ymean N k a b ^ (2 * 1) * Real.cos (k * φ)) =
        ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Y k ^ 2 * Real.cos (k * φ) :=
      Finset.sum_congr rfl (fun k _ => by simp only [hY]; ring)
    rw [e] at h
    simpa [hY] using h
  have hcf := hCF N (by omega) (fun k => Real.exp (-(s * D k))) (fun k => if k = 0 then (N : ℝ) * Y 0 ^ 2 else ((N : ℝ) - k) * Y k ^ 2)
    ht (fun φ => by
      have e : ∑ k ∈ Ico 1 N, (if k = 0 then (N : ℝ) * Y 0 ^ 2 else ((N : ℝ) - k) * Y k ^ 2) * Real.cos (k * φ) =
          ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Y k ^ 2 * Real.cos (k * φ) :=
        Finset.sum_congr rfl (fun k hk => by rw [if_neg (by have := (Finset.mem_Ico.mp hk).1; omega)])
      simp only [if_pos rfl]
      rw [e]
      exact hc φ) θ
  have e2 : ∑ k ∈ Ico 1 N, (if k = 0 then (N : ℝ) * Y 0 ^ 2 else ((N : ℝ) - k) * Y k ^ 2) *
      Real.exp (-(s * D k)) * Real.cos (k * θ) =
      ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Y k ^ 2 * Real.exp (-(s * D k)) * Real.cos (k * θ) :=
    Finset.sum_congr rfl (fun k hk => by rw [if_neg (by have := (Finset.mem_Ico.mp hk).1; omega)])
  simp only [if_pos rfl, hD0, mul_zero, neg_zero, Real.exp_zero, mul_one] at hcf
  rw [e2] at hcf
  -- `H''(s) = ½ e^{sY₀} · (the Carathéodory–Fejér sum)`
  have e3 : H2s N Y θ s = Real.exp (s * Y 0) / 2 *
      ((N : ℝ) * Y 0 ^ 2 + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Y k ^ 2 * Real.exp (-(s * D k)) * Real.cos (k * θ)) := by
    have e4 : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (Y k ^ 2 * Real.exp (s * Y k) * Real.cos (k * θ)) =
        Real.exp (s * Y 0) * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Y k ^ 2 * Real.exp (-(s * D k)) * Real.cos (k * θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have : Real.exp (s * Y k) = Real.exp (s * Y 0) * Real.exp (-(s * D k)) := by
        rw [← Real.exp_add]; congr 1; simp only [hD]; ring
      rw [this]
      ring
    unfold H2s
    rw [e4]
    ring
  show 0 ≤ H2s N Y θ s
  rw [e3]
  exact mul_nonneg (by positivity) hcf

end WDB234G

/-! wDB run 11: BRIDGE from the draft site hypotheses (r11/hyps_body.lean.txt, copied verbatim as `H2site`, `H3site`) to the compiled
large-N chain: `CaraFejer → H2site`, `H3site → ∀ N ≥ 31, OuterAB N`, and `CaraFejer → H3site → LargeFrom 31`. -/

namespace WDB234G

open Finset Real WDB234A WDB234Y WDB234P WDB234I

lemma Ymean_inl {N k : ℕ} (hk0 : k ≠ 0) (a b : ℝ) :
    Ymean N k a b = ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) +
      Real.log (coef N k (Real.exp b)) - Real.log (coef N k (Real.exp a))) / (b - a) := by
  unfold Ymean
  rw [Eent_ne hk0, Eent_ne hk0]
  congr 1
  ring

end WDB234G

/-! wDB run 9 (8 Dec): **FRACTION-FREE LEVINSON CERTIFICATE FOR TOEPLITZ PSD** (O(N²) kernel check).
Integer symbol `C : ℕ → ℤ`; state `(Δ_{j−1}, Δ_j, A_j)` with `A_j = adj(T_{j+1})[:,0]`:
`B_j = Σ_{i≤j} A_j(i) C(j+1−i)`, `Δ_{j+1} = (Δ_j² − B_j²)/Δ_{j−1}`, `A_{j+1} = (Δ_j [A_j;0] − B_j [0; rev A_j])/Δ_{j−1}` (exact divisions,
checked). If all divisions are exact and `Δ_0..Δ_m > 0`, the Toeplitz form `Σ_{p,q≤m} x_p x_q C(|p−q|)` is ≥ 0.
Proof: forward Yule–Walker `T_{j+1} A_j = Δ_j e_0` by induction (shift structure), backward predictors by reflection, then
`Q_{n+1}(x) = t²Δ_nΔ_{n+1} + Q_n(z)` (`x = t·rev A_{n+1} + z`, `z_{n+1} = 0`). -/

namespace WDB234LV

open Finset

def dd (p q : ℕ) : ℕ := (p - q) + (q - p)

lemma dd_comm (p q : ℕ) : dd p q = dd q p := by unfold dd; omega

/-! ### Real part: Yule–Walker invariant ⇒ PSD -/

/-- `(T_{n+1} v)_k`. -/
noncomputable def tv (C : ℕ → ℝ) (n : ℕ) (v : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range (n + 1), C (dd k i) * v i

/-- Quadratic form on the first `n+1` coordinates. -/
noncomputable def Qf (C : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), x p * x q * C (dd p q)

/-- Hypotheses on real sequences `Dp j = Δ_{j−1}`, `D j = Δ_j`, `A j i`, `B j` (the casted integer recursion). -/
structure LevRel (C : ℕ → ℝ) (m : ℕ) (Dp D : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (B : ℕ → ℝ) : Prop where
  A0 : ∀ i, A 0 i = if i = 0 then 1 else 0
  D0 : D 0 = C 0
  Dp0 : Dp 0 = 1
  hB : ∀ j, j < m → B j = ∑ i ∈ range (j + 1), A j i * C (j + 1 - i)
  hDp : ∀ j, j < m → Dp (j + 1) = D j
  hD : ∀ j, j < m → Dp j * D (j + 1) = D j * D j - B j * B j
  hA : ∀ j, j < m → ∀ i, Dp j * A (j + 1) i =
    if i ≤ j + 1 then D j * (if i ≤ j then A j i else 0) - B j * (if 1 ≤ i then A j (j + 1 - i) else 0) else 0
  pos : ∀ j, j ≤ m → 0 < D j

lemma LevRel.Dp_pos {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel C m Dp D A B) : ∀ j, j ≤ m → 0 < Dp j := by
  intro j hj
  rcases j with _ | j
  · rw [h.Dp0]; norm_num
  · rw [h.hDp j (by omega)]; exact h.pos j (by omega)

lemma LevRel.supp {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel C m Dp D A B) : ∀ j, j ≤ m → ∀ i, j < i → A j i = 0 := by
  intro j
  induction j with
  | zero => intro _ i hi; rw [h.A0, if_neg (by omega)]
  | succ j ih =>
    intro hj i hi
    have e := h.hA j (by omega) i
    rw [if_neg (by omega)] at e
    have hp := h.Dp_pos j (by omega)
    rcases mul_eq_zero.mp e with h1 | h1
    · linarith
    · exact h1

lemma LevRel.lead {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel C m Dp D A B) : ∀ j, j ≤ m → A j 0 = Dp j := by
  intro j
  induction j with
  | zero => intro _; rw [h.A0, if_pos rfl, h.Dp0]
  | succ j ih =>
    intro hj
    have e := h.hA j (by omega) 0
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), ih (by omega), mul_zero, sub_zero] at e
    have hp := h.Dp_pos j (by omega)
    rw [h.hDp j (by omega)]
    have e2 : Dp j * A (j + 1) 0 = Dp j * D j := by rw [e]; ring
    exact mul_left_cancel₀ hp.ne' e2

/-- Reflection of a sum over `range (n+1)`. -/
lemma sum_reflect (n : ℕ) (f : ℕ → ℝ) : ∑ i ∈ range (n + 1), f (n - i) = ∑ i ∈ range (n + 1), f i := by
  have := Finset.sum_range_reflect f (n + 1)
  simpa using this

lemma dd_reflect {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ n) : dd k (n - i) = dd (n - k) i := by
  unfold dd; omega

/-- Forward Yule–Walker: `(T_{j+1} A_j)_k = Δ_j δ_{k0}` for `k ≤ j`. -/
lemma LevRel.yw {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel C m Dp D A B) : ∀ j, j ≤ m → ∀ k, k ≤ j → tv C j (A j) k = if k = 0 then D j else 0 := by
  intro j
  induction j with
  | zero =>
    intro _ k hk
    have hk0 : k = 0 := by omega
    subst hk0
    unfold tv
    rw [Finset.sum_range_one, h.A0, if_pos rfl, if_pos rfl, h.D0]
    simp [dd]
  | succ j ih =>
    intro hj k hk
    have hjm : j < m := by omega
    have hp := h.Dp_pos j (by omega)
    -- S1: the [A;0] part, S2: the [0; rev A] part
    have hS1 : ∑ i ∈ range (j + 2), C (dd k i) * (if i ≤ j then A j i else 0) =
        if k ≤ j then (if k = 0 then D j else 0) else B j := by
      rw [Finset.sum_range_succ, if_neg (by omega), mul_zero, add_zero]
      have e : ∑ i ∈ range (j + 1), C (dd k i) * (if i ≤ j then A j i else 0) = tv C j (A j) k := by
        unfold tv
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [if_pos (by simp at hi; omega)]
      rw [e]
      by_cases hkj : k ≤ j
      · rw [if_pos hkj]; exact ih (by omega) k hkj
      · rw [if_neg hkj]
        have hk' : k = j + 1 := by omega
        subst hk'
        unfold tv
        rw [h.hB j hjm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi' : i ≤ j := by simp at hi; omega
        rw [show dd (j + 1) i = j + 1 - i by unfold dd; omega]
        ring
    have hS2 : ∑ i ∈ range (j + 2), C (dd k i) * (if 1 ≤ i then A j (j + 1 - i) else 0) =
        if k = 0 then B j else (if k = j + 1 then D j else 0) := by
      have e1 := sum_reflect (j + 1) (fun i => C (dd k i) * (if 1 ≤ i then A j (j + 1 - i) else 0))
      beta_reduce at e1
      rw [← e1, Finset.sum_range_succ, if_neg (by omega), mul_zero, add_zero]
      have e2 : ∀ i ∈ range (j + 1), C (dd k (j + 1 - i)) * (if 1 ≤ j + 1 - i then A j (j + 1 - (j + 1 - i)) else 0) =
          C (dd k (j + 1 - i)) * A j i := by
        intro i hi
        have hi' : i ≤ j := by simp at hi; omega
        rw [if_pos (by omega), show j + 1 - (j + 1 - i) = i by omega]
      rw [Finset.sum_congr rfl e2]
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos rfl, h.hB j hjm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [show dd 0 (j + 1 - i) = j + 1 - i by unfold dd; omega]
        ring
      · rw [if_neg hk0]
        have e3 : ∀ i ∈ range (j + 1), C (dd k (j + 1 - i)) * A j i = C (dd (j + 1 - k) i) * A j i := by
          intro i hi
          have hi' : i ≤ j := by simp at hi; omega
          rw [dd_reflect (n := j + 1) (by omega) (by omega)]
        rw [Finset.sum_congr rfl e3]
        have := ih (by omega) (j + 1 - k) (by omega)
        unfold tv at this
        rw [this]
        by_cases hkj : k = j + 1
        · rw [if_pos (by omega), if_pos hkj]
        · rw [if_neg (by omega), if_neg hkj]
    -- combine
    have key : Dp j * tv C (j + 1) (A (j + 1)) k =
        D j * (if k ≤ j then (if k = 0 then D j else 0) else B j) -
          B j * (if k = 0 then B j else (if k = j + 1 then D j else 0)) := by
      rw [← hS1, ← hS2]
      unfold tv
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have e := h.hA j hjm i
      have hi' : i ≤ j + 1 := by simp at hi; omega
      rw [if_pos hi'] at e
      calc Dp j * (C (dd k i) * A (j + 1) i) = C (dd k i) * (Dp j * A (j + 1) i) := by ring
        _ = _ := by rw [e]; ring
    have hk2 : Dp j * tv C (j + 1) (A (j + 1)) k = Dp j * (if k = 0 then D (j + 1) else 0) := by
      rw [key]
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos (by omega), if_pos rfl, if_pos rfl, if_pos rfl, h.hD j hjm]
      · rw [if_neg hk0, if_neg hk0, if_neg hk0, mul_zero]
        by_cases hkj : k ≤ j
        · rw [if_pos hkj, if_neg (by omega)]; ring
        · rw [if_neg hkj, if_pos (by omega)]; ring
    exact mul_left_cancel₀ hp.ne' hk2

/-- Backward Yule–Walker for `b_n(i) = A_n(n − i)`. -/
lemma LevRel.yw_back {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel C m Dp D A B) (n : ℕ) (hn : n ≤ m) (k : ℕ) (hk : k ≤ n) :
    tv C n (fun i => A n (n - i)) k = if k = n then D n else 0 := by
  unfold tv
  have e1 := sum_reflect n (fun i => C (dd k i) * A n (n - i))
  beta_reduce at e1
  rw [← e1]
  have e2 : ∀ i ∈ range (n + 1), C (dd k (n - i)) * A n (n - (n - i)) = C (dd (n - k) i) * A n i := by
    intro i hi
    have hi' : i ≤ n := by simp at hi; omega
    rw [show n - (n - i) = i by omega, dd_reflect hk hi']
  rw [Finset.sum_congr rfl e2]
  have := h.yw n hn (n - k) (by omega)
  unfold tv at this
  rw [this]
  by_cases hkn : k = n
  · rw [if_pos (by omega), if_pos hkn]
  · rw [if_neg (by omega), if_neg hkn]

/-- **Levinson ⇒ PSD**: `Q_n(x) ≥ 0` for every `n ≤ m`. -/
theorem LevRel.psd {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel C m Dp D A B) : ∀ n, n ≤ m → ∀ x : ℕ → ℝ, 0 ≤ Qf C n x := by
  intro n
  induction n with
  | zero =>
    intro _ x
    unfold Qf
    simp only [Nat.zero_add, Finset.sum_range_one]
    have : C (dd 0 0) = D 0 := by rw [h.D0]; simp [dd]
    rw [this]
    exact mul_nonneg (mul_self_nonneg _) (h.pos 0 (by omega)).le
  | succ n ih =>
    intro hn x
    have hDn := h.pos n (by omega)
    have hDn1 := h.pos (n + 1) hn
    set b : ℕ → ℝ := fun i => A (n + 1) (n + 1 - i) with hb
    have hbl : b (n + 1) = D n := by
      simp only [hb, Nat.sub_self]
      rw [h.lead (n + 1) hn, h.hDp n (by omega)]
    have htb : ∀ p, p ≤ n + 1 → tv C (n + 1) b p = if p = n + 1 then D (n + 1) else 0 :=
      fun p hp => h.yw_back (n + 1) hn p hp
    set t : ℝ := x (n + 1) / D n with ht
    set z : ℕ → ℝ := fun i => x i - t * b i with hzdef
    have hx : ∀ i, x i = t * b i + z i := by intro i; simp only [hzdef]; ring
    have hz : z (n + 1) = 0 := by
      simp only [hzdef, hbl, ht]; field_simp; ring
    have last : ∀ g : ℕ → ℝ, ∑ p ∈ range (n + 2), g p * (if p = n + 1 then D (n + 1) else 0) = g (n + 1) * D (n + 1) := by
      intro g
      rw [Finset.sum_eq_single (n + 1)]
      · rw [if_pos rfl]
      · intro p _ hp; rw [if_neg hp, mul_zero]
      · intro hh; exact absurd (Finset.mem_range.mpr (by omega)) hh
    have hTb : ∀ g : ℕ → ℝ, ∑ p ∈ range (n + 2), g p * tv C (n + 1) b p = g (n + 1) * D (n + 1) := by
      intro g
      rw [← last g]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [htb p (by simp at hp; omega)]
    have hQb : Qf C (n + 1) b = D n * D (n + 1) := by
      unfold Qf
      have e : ∀ p ∈ range (n + 1 + 1), ∑ q ∈ range (n + 1 + 1), b p * b q * C (dd p q) = b p * tv C (n + 1) b p := by
        intro p _
        unfold tv
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun q _ => by ring)
      rw [Finset.sum_congr rfl e, hTb b, hbl]
    have hX1 : ∑ p ∈ range (n + 1 + 1), ∑ q ∈ range (n + 1 + 1), b p * z q * C (dd p q) = 0 := by
      rw [Finset.sum_comm]
      have e : ∀ q ∈ range (n + 1 + 1), ∑ p ∈ range (n + 1 + 1), b p * z q * C (dd p q) = z q * tv C (n + 1) b q := by
        intro q _
        unfold tv
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by rw [dd_comm]; ring)
      rw [Finset.sum_congr rfl e, hTb z, hz, zero_mul]
    have hX2 : ∑ p ∈ range (n + 1 + 1), ∑ q ∈ range (n + 1 + 1), z p * b q * C (dd p q) = 0 := by
      have e : ∀ p ∈ range (n + 1 + 1), ∑ q ∈ range (n + 1 + 1), z p * b q * C (dd p q) = z p * tv C (n + 1) b p := by
        intro p _
        unfold tv
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun q _ => by ring)
      rw [Finset.sum_congr rfl e, hTb z, hz, zero_mul]
    have hQz : Qf C (n + 1) z = Qf C n z := by
      unfold Qf
      rw [Finset.sum_range_succ]
      have e0 : ∑ q ∈ range (n + 1 + 1), z (n + 1) * z q * C (dd (n + 1) q) = 0 := by
        rw [hz]; simp
      rw [e0, add_zero]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_range_succ, hz, mul_zero, zero_mul, add_zero]
    have expand : Qf C (n + 1) x = t ^ 2 * Qf C (n + 1) b +
        t * ∑ p ∈ range (n + 1 + 1), ∑ q ∈ range (n + 1 + 1), b p * z q * C (dd p q) +
        t * ∑ p ∈ range (n + 1 + 1), ∑ q ∈ range (n + 1 + 1), z p * b q * C (dd p q) + Qf C (n + 1) z := by
      unfold Qf
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [hx p, hx q]
      ring
    rw [expand, hQb, hX1, hX2, hQz, mul_zero, add_zero, add_zero]
    have h1 := ih (by omega) z
    have h2 : 0 ≤ t ^ 2 * (D n * D (n + 1)) := mul_nonneg (sq_nonneg _) (mul_pos hDn hDn1).le
    linarith

/-! ### Integer (fraction-free) recursion and the decidable check -/

def levB (C : ℕ → ℤ) (A : ℕ → ℤ) (j : ℕ) : ℤ := ∑ i ∈ range (j + 1), A i * C (j + 1 - i)

def levNumA (C : ℕ → ℤ) (D : ℤ) (A : ℕ → ℤ) (j i : ℕ) : ℤ :=
  if i ≤ j + 1 then D * (if i ≤ j then A i else 0) - levB C A j * (if 1 ≤ i then A (j + 1 - i) else 0) else 0

/-- State `(Δ_{j−1}, Δ_j, A_j)` of the fraction-free Levinson recursion. -/
def levS (C : ℕ → ℤ) : ℕ → ℤ × ℤ × (ℕ → ℤ)
  | 0 => (1, C 0, fun i => if i = 0 then 1 else 0)
  | j + 1 =>
    let s := levS C j
    (s.2.1, (s.2.1 * s.2.1 - levB C s.2.2 j * levB C s.2.2 j) / s.1, fun i => levNumA C s.2.1 s.2.2 j i / s.1)

/-- Decidable Levinson check of order `m` (exact divisions + positive `Δ_0..Δ_m`). -/
def LevOK (C : ℕ → ℤ) (m : ℕ) : Prop :=
  (∀ j : Fin m, (levS C j.1).1 ∣ ((levS C j.1).2.1 * (levS C j.1).2.1 -
      levB C (levS C j.1).2.2 j.1 * levB C (levS C j.1).2.2 j.1) ∧
    ∀ i : Fin (j.1 + 2), (levS C j.1).1 ∣ levNumA C (levS C j.1).2.1 (levS C j.1).2.2 j.1 i.1) ∧
  ∀ j : Fin (m + 1), 0 < (levS C j.1).2.1

instance (C : ℕ → ℤ) (m : ℕ) : Decidable (LevOK C m) :=
  inferInstanceAs (Decidable ((∀ j : Fin m, (levS C j.1).1 ∣ ((levS C j.1).2.1 * (levS C j.1).2.1 -
      levB C (levS C j.1).2.2 j.1 * levB C (levS C j.1).2.2 j.1) ∧
    ∀ i : Fin (j.1 + 2), (levS C j.1).1 ∣ levNumA C (levS C j.1).2.1 (levS C j.1).2.2 j.1 i.1) ∧
  ∀ j : Fin (m + 1), 0 < (levS C j.1).2.1))

end WDB234LV

/-! wDB run 11 (8 Dec): **CARATHÉODORY–FEJÉR** (real symmetric form), proved without Fejér–Riesz:
(I) PD window ⇒ for every size a PSD Toeplitz EXTENSION (maximum-entropy Levinson: zero reflection coefficients beyond the
window; positivity inside the window from `Q_{p+1}(rev A_{p+1}) = Δ_pΔ_{p+1}`), (II) Fejér smoothing `F_M ≥ 0` + discrete
orthogonality of `cos` on `K` equispaced points ⇒ `c₀t₀ + 2Σ c_k(1 − k/(M+1))t_k cos kθ ≥ 0`, `M → ∞`, (III) `t + εδ₀`, `ε → 0`. -/

namespace WDB234LV

open Finset Real

/-! ### (I) Levinson relations with positivity of `Dp` only (copies of `supp`/`lead`/`yw`/`yw_back`) -/

structure LevRel0 (C : ℕ → ℝ) (m : ℕ) (Dp D : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (B : ℕ → ℝ) : Prop where
  A0 : ∀ i, A 0 i = if i = 0 then 1 else 0
  D0 : D 0 = C 0
  Dp0 : Dp 0 = 1
  hB : ∀ j, j < m → B j = ∑ i ∈ range (j + 1), A j i * C (j + 1 - i)
  hDp : ∀ j, j < m → Dp (j + 1) = D j
  hD : ∀ j, j < m → Dp j * D (j + 1) = D j * D j - B j * B j
  hA : ∀ j, j < m → ∀ i, Dp j * A (j + 1) i =
    if i ≤ j + 1 then D j * (if i ≤ j then A j i else 0) - B j * (if 1 ≤ i then A j (j + 1 - i) else 0) else 0
  dpos : ∀ j, j ≤ m → 0 < Dp j

lemma LevRel0.Dp_pos {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel0 C m Dp D A B) : ∀ j, j ≤ m → 0 < Dp j := h.dpos

lemma LevRel0.supp {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel0 C m Dp D A B) : ∀ j, j ≤ m → ∀ i, j < i → A j i = 0 := by
  intro j
  induction j with
  | zero => intro _ i hi; rw [h.A0, if_neg (by omega)]
  | succ j ih =>
    intro hj i hi
    have e := h.hA j (by omega) i
    rw [if_neg (by omega)] at e
    have hp := h.Dp_pos j (by omega)
    rcases mul_eq_zero.mp e with h1 | h1
    · linarith
    · exact h1

lemma LevRel0.lead {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel0 C m Dp D A B) : ∀ j, j ≤ m → A j 0 = Dp j := by
  intro j
  induction j with
  | zero => intro _; rw [h.A0, if_pos rfl, h.Dp0]
  | succ j ih =>
    intro hj
    have e := h.hA j (by omega) 0
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), ih (by omega), mul_zero, sub_zero] at e
    have hp := h.Dp_pos j (by omega)
    rw [h.hDp j (by omega)]
    have e2 : Dp j * A (j + 1) 0 = Dp j * D j := by rw [e]; ring
    exact mul_left_cancel₀ hp.ne' e2

/-- Reflection of a sum over `range (n+1)`. -/
lemma LevRel0.yw {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel0 C m Dp D A B) : ∀ j, j ≤ m → ∀ k, k ≤ j → tv C j (A j) k = if k = 0 then D j else 0 := by
  intro j
  induction j with
  | zero =>
    intro _ k hk
    have hk0 : k = 0 := by omega
    subst hk0
    unfold tv
    rw [Finset.sum_range_one, h.A0, if_pos rfl, if_pos rfl, h.D0]
    simp [dd]
  | succ j ih =>
    intro hj k hk
    have hjm : j < m := by omega
    have hp := h.Dp_pos j (by omega)
    -- S1: the [A;0] part, S2: the [0; rev A] part
    have hS1 : ∑ i ∈ range (j + 2), C (dd k i) * (if i ≤ j then A j i else 0) =
        if k ≤ j then (if k = 0 then D j else 0) else B j := by
      rw [Finset.sum_range_succ, if_neg (by omega), mul_zero, add_zero]
      have e : ∑ i ∈ range (j + 1), C (dd k i) * (if i ≤ j then A j i else 0) = tv C j (A j) k := by
        unfold tv
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [if_pos (by simp at hi; omega)]
      rw [e]
      by_cases hkj : k ≤ j
      · rw [if_pos hkj]; exact ih (by omega) k hkj
      · rw [if_neg hkj]
        have hk' : k = j + 1 := by omega
        subst hk'
        unfold tv
        rw [h.hB j hjm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi' : i ≤ j := by simp at hi; omega
        rw [show dd (j + 1) i = j + 1 - i by unfold dd; omega]
        ring
    have hS2 : ∑ i ∈ range (j + 2), C (dd k i) * (if 1 ≤ i then A j (j + 1 - i) else 0) =
        if k = 0 then B j else (if k = j + 1 then D j else 0) := by
      have e1 := sum_reflect (j + 1) (fun i => C (dd k i) * (if 1 ≤ i then A j (j + 1 - i) else 0))
      beta_reduce at e1
      rw [← e1, Finset.sum_range_succ, if_neg (by omega), mul_zero, add_zero]
      have e2 : ∀ i ∈ range (j + 1), C (dd k (j + 1 - i)) * (if 1 ≤ j + 1 - i then A j (j + 1 - (j + 1 - i)) else 0) =
          C (dd k (j + 1 - i)) * A j i := by
        intro i hi
        have hi' : i ≤ j := by simp at hi; omega
        rw [if_pos (by omega), show j + 1 - (j + 1 - i) = i by omega]
      rw [Finset.sum_congr rfl e2]
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos rfl, h.hB j hjm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [show dd 0 (j + 1 - i) = j + 1 - i by unfold dd; omega]
        ring
      · rw [if_neg hk0]
        have e3 : ∀ i ∈ range (j + 1), C (dd k (j + 1 - i)) * A j i = C (dd (j + 1 - k) i) * A j i := by
          intro i hi
          have hi' : i ≤ j := by simp at hi; omega
          rw [dd_reflect (n := j + 1) (by omega) (by omega)]
        rw [Finset.sum_congr rfl e3]
        have := ih (by omega) (j + 1 - k) (by omega)
        unfold tv at this
        rw [this]
        by_cases hkj : k = j + 1
        · rw [if_pos (by omega), if_pos hkj]
        · rw [if_neg (by omega), if_neg hkj]
    -- combine
    have key : Dp j * tv C (j + 1) (A (j + 1)) k =
        D j * (if k ≤ j then (if k = 0 then D j else 0) else B j) -
          B j * (if k = 0 then B j else (if k = j + 1 then D j else 0)) := by
      rw [← hS1, ← hS2]
      unfold tv
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have e := h.hA j hjm i
      have hi' : i ≤ j + 1 := by simp at hi; omega
      rw [if_pos hi'] at e
      calc Dp j * (C (dd k i) * A (j + 1) i) = C (dd k i) * (Dp j * A (j + 1) i) := by ring
        _ = _ := by rw [e]; ring
    have hk2 : Dp j * tv C (j + 1) (A (j + 1)) k = Dp j * (if k = 0 then D (j + 1) else 0) := by
      rw [key]
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos (by omega), if_pos rfl, if_pos rfl, if_pos rfl, h.hD j hjm]
      · rw [if_neg hk0, if_neg hk0, if_neg hk0, mul_zero]
        by_cases hkj : k ≤ j
        · rw [if_pos hkj, if_neg (by omega)]; ring
        · rw [if_neg hkj, if_pos (by omega)]; ring
    exact mul_left_cancel₀ hp.ne' hk2

/-- Backward Yule–Walker for `b_n(i) = A_n(n − i)`. -/
lemma LevRel0.yw_back {C : ℕ → ℝ} {m : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel0 C m Dp D A B) (n : ℕ) (hn : n ≤ m) (k : ℕ) (hk : k ≤ n) :
    tv C n (fun i => A n (n - i)) k = if k = n then D n else 0 := by
  unfold tv
  have e1 := sum_reflect n (fun i => C (dd k i) * A n (n - i))
  beta_reduce at e1
  rw [← e1]
  have e2 : ∀ i ∈ range (n + 1), C (dd k (n - i)) * A n (n - (n - i)) = C (dd (n - k) i) * A n i := by
    intro i hi
    have hi' : i ≤ n := by simp at hi; omega
    rw [show n - (n - i) = i by omega, dd_reflect hk hi']
  rw [Finset.sum_congr rfl e2]
  have := h.yw n hn (n - k) (by omega)
  unfold tv at this
  rw [this]
  by_cases hkn : k = n
  · rw [if_pos (by omega), if_pos hkn]
  · rw [if_neg (by omega), if_neg hkn]

lemma LevRel0.Qrev {C : ℕ → ℝ} {p : ℕ} {Dp D : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (h : LevRel0 C (p + 1) Dp D A B) :
    Qf C (p + 1) (fun i => A (p + 1) (p + 1 - i)) = D p * D (p + 1) := by
  have hbl : A (p + 1) (p + 1 - (p + 1)) = D p := by
    rw [Nat.sub_self, h.lead (p + 1) le_rfl, h.hDp p (by omega)]
  have htb : ∀ q, q ≤ p + 1 → tv C (p + 1) (fun i => A (p + 1) (p + 1 - i)) q =
      if q = p + 1 then D (p + 1) else 0 := fun q hq => h.yw_back (p + 1) le_rfl q hq
  unfold Qf
  have e : ∀ q ∈ range (p + 1 + 1), ∑ r ∈ range (p + 1 + 1),
      A (p + 1) (p + 1 - q) * A (p + 1) (p + 1 - r) * C (dd q r) =
      A (p + 1) (p + 1 - q) * tv C (p + 1) (fun i => A (p + 1) (p + 1 - i)) q := by
    intro q _
    unfold tv
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun r _ => by ring)
  rw [Finset.sum_congr rfl e, Finset.sum_eq_single (p + 1)]
  · rw [htb (p + 1) le_rfl, if_pos rfl, hbl]
  · intro q hq hqp
    rw [htb q (by simp at hq; omega), if_neg hqp, mul_zero]
  · intro hh
    exact absurd (Finset.mem_range.mpr (by omega)) hh

/-- PD of the leading sections of size `≤ n`. -/
def PDw (t : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ p, p < n → ∀ x : ℕ → ℝ, (∃ i, i ≤ p ∧ x i ≠ 0) → 0 < Qf t p x

/-- **Maximum-entropy extension**: a PD window of size `n` extends, for every `m`, to Levinson data with all `Δ_j > 0`. -/
theorem lev_ext {t : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hPD : PDw t n) :
    ∀ m, ∃ (C Dp D : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (B : ℕ → ℝ),
      (∀ k, k < n → C k = t k) ∧ LevRel C m Dp D A B := by
  intro m
  induction m with
  | zero =>
    have ht0 : 0 < t 0 := by
      have h := hPD 0 (by omega) (fun i => if i = 0 then 1 else 0) ⟨0, le_rfl, by simp⟩
      simpa [Qf, dd] using h
    refine ⟨t, fun _ => 1, fun _ => t 0, fun _ i => if i = 0 then 1 else 0, fun _ => 0,
      fun k _ => rfl, ?_⟩
    exact ⟨fun i => rfl, rfl, rfl, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega),
      fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega), fun j hj => by
        have : j = 0 := by omega
        subst this
        exact ht0⟩
  | succ m ih =>
    obtain ⟨C, Dp, D, A, B, hCt, h⟩ := ih
    have hDpm := h.Dp_pos m le_rfl
    have hDm := h.pos m le_rfl
    have hA0 : A m 0 = Dp m := h.lead m le_rfl
    set S := ∑ i ∈ range m, A m (i + 1) * C (m - i) with hS
    set cnew : ℝ := if m + 1 < n then t (m + 1) else -S / A m 0 with hcnew
    set C' : ℕ → ℝ := fun k => if k = m + 1 then cnew else C k with hC'
    set b : ℝ := ∑ i ∈ range (m + 1), A m i * C' (m + 1 - i) with hbdef
    set B' : ℕ → ℝ := fun j => if j = m then b else B j with hB'
    set D' : ℕ → ℝ := fun j => if j = m + 1 then (D m * D m - b * b) / Dp m else D j with hD'
    set Dp' : ℕ → ℝ := fun j => if j = m + 1 then D m else Dp j with hDp'
    set A' : ℕ → ℕ → ℝ := fun j i => if j = m + 1 then
      (if i ≤ m + 1 then D m * (if i ≤ m then A m i else 0) - b * (if 1 ≤ i then A m (m + 1 - i) else 0)
        else 0) / Dp m
      else A j i with hA'
    have hrel : LevRel0 C' (m + 1) Dp' D' A' B' := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        simp only [hA', if_neg (show (0 : ℕ) ≠ m + 1 by omega)]
        exact h.A0 i
      · simp only [hD', hC', if_neg (show (0 : ℕ) ≠ m + 1 by omega)]
        exact h.D0
      · simp only [hDp', if_neg (show (0 : ℕ) ≠ m + 1 by omega)]
        exact h.Dp0
      · intro j hj
        rcases Nat.lt_or_ge j m with hjm | hjm
        · simp only [hB', hA', if_neg (show j ≠ m by omega), if_neg (show j ≠ m + 1 by omega)]
          rw [h.hB j hjm]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          simp only [hC', if_neg (show j + 1 - i ≠ m + 1 by omega)]
        · obtain rfl : j = m := by omega
          simp only [hB', hA', if_pos rfl, if_neg (show j ≠ j + 1 by omega)]
          exact hbdef
      · intro j hj
        rcases Nat.lt_or_ge j m with hjm | hjm
        · simp only [hDp', hD', if_neg (show j + 1 ≠ m + 1 by omega), if_neg (show j ≠ m + 1 by omega)]
          exact h.hDp j hjm
        · obtain rfl : j = m := by omega
          simp only [hDp', hD', if_pos rfl, if_neg (show j ≠ j + 1 by omega)]
      · intro j hj
        rcases Nat.lt_or_ge j m with hjm | hjm
        · simp only [hDp', hD', hB', if_neg (show j ≠ m + 1 by omega),
            if_neg (show j + 1 ≠ m + 1 by omega), if_neg (show j ≠ m by omega)]
          exact h.hD j hjm
        · obtain rfl : j = m := by omega
          simp only [hDp', hD', hB', if_pos rfl, if_neg (show j ≠ j + 1 by omega)]
          rw [mul_div_cancel₀ _ hDpm.ne']
      · intro j hj i
        rcases Nat.lt_or_ge j m with hjm | hjm
        · simp only [hDp', hD', hB', hA', if_neg (show j ≠ m + 1 by omega),
            if_neg (show j + 1 ≠ m + 1 by omega), if_neg (show j ≠ m by omega)]
          exact h.hA j hjm i
        · obtain rfl : j = m := by omega
          simp only [hDp', hD', hB', hA', if_pos rfl, if_neg (show j ≠ j + 1 by omega)]
          rw [mul_div_cancel₀ _ hDpm.ne']
      · intro j hj
        rcases Nat.lt_or_ge j (m + 1) with hjm | hjm
        · simp only [hDp', if_neg (show j ≠ m + 1 by omega)]
          exact h.Dp_pos j (by omega)
        · obtain rfl : j = m + 1 := by omega
          simp only [hDp', if_pos rfl]
          exact hDm
    have hpos : 0 < D' (m + 1) := by
      by_cases hw : m + 1 < n
      · have hQ := hrel.Qrev
        have hb_ne : ∃ i, i ≤ m + 1 ∧ (fun i => A' (m + 1) (m + 1 - i)) i ≠ 0 := by
          refine ⟨m + 1, le_rfl, ?_⟩
          show A' (m + 1) (m + 1 - (m + 1)) ≠ 0
          rw [Nat.sub_self, hrel.lead (m + 1) le_rfl]
          simp only [hDp', if_pos rfl]
          exact hDm.ne'
        have hpd := hPD (m + 1) hw _ hb_ne
        have hCt' : Qf t (m + 1) (fun i => A' (m + 1) (m + 1 - i)) =
            Qf C' (m + 1) (fun i => A' (m + 1) (m + 1 - i)) := by
          unfold Qf
          refine Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (fun q hq => ?_))
          have hd : dd p q ≤ m + 1 := by
            simp only [Finset.mem_range] at hp hq
            unfold dd
            omega
          congr 1
          by_cases hdm : dd p q = m + 1
          · simp only [hC', hdm, if_pos rfl, hcnew, if_pos hw]
          · simp only [hC', if_neg hdm]
            exact (hCt _ (by omega)).symm
        rw [hCt', hQ] at hpd
        have hDm' : D' m = D m := by simp only [hD', if_neg (show m ≠ m + 1 by omega)]
        rw [hDm'] at hpd
        exact pos_of_mul_pos_right hpd hDm.le
      · have hb0 : b = 0 := by
          rw [hbdef, Finset.sum_range_succ']
          have e1 : ∑ i ∈ range m, A m (i + 1) * C' (m + 1 - (i + 1)) = S := by
            rw [hS]
            refine Finset.sum_congr rfl (fun i hi => ?_)
            simp only [hC', show m + 1 - (i + 1) = m - i by omega, if_neg (show m - i ≠ m + 1 by omega)]
          rw [e1, Nat.sub_zero]
          simp only [hC', if_pos rfl, hcnew, if_neg hw]
          rw [hA0]
          field_simp
          ring
        simp only [hD', if_pos rfl, hb0, mul_zero, sub_zero]
        exact div_pos (mul_pos hDm hDm) hDpm
    refine ⟨C', Dp', D', A', B', fun k hk => ?_, ?_⟩
    · simp only [hC']
      split_ifs with hkm
      · subst hkm
        simp only [hcnew, if_pos hk]
      · exact hCt k hk
    · exact ⟨hrel.A0, hrel.D0, hrel.Dp0, hrel.hB, hrel.hDp, hrel.hD, hrel.hA, fun j hj => by
        rcases Nat.lt_or_ge j (m + 1) with hjm | hjm
        · simp only [hD', if_neg (show j ≠ m + 1 by omega)]
          exact h.pos j (by omega)
        · obtain rfl : j = m + 1 := by omega
          exact hpos⟩

/-- PD window ⇒ every size has a PSD Toeplitz extension. -/
theorem psd_ext {t : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hPD : PDw t n) (M : ℕ) :
    ∃ C : ℕ → ℝ, (∀ k, k < n → C k = t k) ∧ ∀ x : ℕ → ℝ, 0 ≤ Qf C M x := by
  obtain ⟨C, Dp, D, A, B, hCt, h⟩ := lev_ext hn hPD M
  exact ⟨C, hCt, fun x => h.psd M le_rfl x⟩

/-! ### (II) Fejér smoothing and discrete orthogonality -/

lemma sum_dd_r (g : ℕ → ℝ) (N : ℕ) :
    ∑ p ∈ range N, ∑ q ∈ range N, g (dd p q) =
      (N : ℝ) * g 0 + 2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * g k := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hrow : ∑ q ∈ range (n + 1), g (dd n q) = g 0 + ∑ k ∈ Ico 1 (n + 1), g k := by
      rw [sum_range_succ]
      have h1 : dd n n = 0 := by simp [dd]
      rw [h1, add_comm]
      congr 1
      rw [← sum_range_reflect]
      rw [sum_Ico_eq_sum_range]
      refine sum_congr (by simp) (fun q hq => ?_)
      rw [mem_range] at hq
      congr 1; simp only [dd]; omega
    have hcol : ∀ p ∈ range n, g (dd p n) = g (n - p) := by
      intro p hp; rw [mem_range] at hp; congr 1; simp only [dd]; omega
    have hsplit : ∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1), g (dd p q) =
        ∑ p ∈ range n, ∑ q ∈ range n, g (dd p q) + ∑ p ∈ range n, g (dd p n) +
          ∑ q ∈ range (n + 1), g (dd n q) := by
      rw [sum_range_succ]
      congr 1
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun p _ => ?_)
      rw [sum_range_succ]
    have hcolsum : ∑ p ∈ range n, g (dd p n) = ∑ k ∈ Ico 1 (n + 1), g k := by
      rw [sum_congr rfl hcol, ← sum_range_reflect, sum_Ico_eq_sum_range]
      refine sum_congr (by simp) (fun q hq => ?_)
      rw [mem_range] at hq
      congr 1; omega
    rw [hsplit, ih, hcolsum, hrow]
    have hIco : ∑ k ∈ Ico 1 (n + 1), ((↑(n + 1) : ℝ) - k) * g k =
        ∑ k ∈ Ico 1 (n + 1), (((n : ℝ) - k) * g k + g k) := by
      refine sum_congr rfl (fun k _ => ?_); push_cast; ring
    rw [hIco, sum_add_distrib]
    have htop : ∑ k ∈ Ico 1 (n + 1), ((n : ℝ) - k) * g k = ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * g k := by
      by_cases hn : n = 0
      · subst hn; simp
      · rw [sum_Ico_succ_top (by omega : 1 ≤ n)]; simp
    rw [htop]
    push_cast
    ring

lemma cos_dd_r (p q : ℕ) (θ : ℝ) :
    Real.cos ((dd p q : ℝ) * θ) = Real.cos (p * θ) * Real.cos (q * θ) + Real.sin (p * θ) * Real.sin (q * θ) := by
  rcases le_total p q with h | h
  · have e : dd p q = q - p := by unfold dd; omega
    rw [e, Nat.cast_sub h, sub_mul, Real.cos_sub]
    ring
  · have e : dd p q = p - q := by unfold dd; omega
    rw [e, Nat.cast_sub h, sub_mul, Real.cos_sub]

/-- Fejér smoothing: `(M+1)C₀ + 2Σ_{l=1}^{M}(M+1−l)C_l cos lφ` is a sum of two Toeplitz forms. -/
lemma fejer_Qf (M : ℕ) (C : ℕ → ℝ) (φ : ℝ) :
    ((M + 1 : ℕ) : ℝ) * C 0 + 2 * ∑ l ∈ Ico 1 (M + 1), (((M + 1 : ℕ) : ℝ) - l) * (C l * Real.cos (l * φ)) =
      Qf C M (fun p => Real.cos (p * φ)) + Qf C M (fun p => Real.sin (p * φ)) := by
  have h := sum_dd_r (fun k => C k * Real.cos (k * φ)) (M + 1)
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h
  rw [← h]
  unfold Qf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [cos_dd_r]
  ring

/-- Orthogonality: `Σ_{j<K} cos(α − s·2πj/K) = 0` for `0 < s < K` (telescoping with `2 sin(h/2)`). -/
lemma orth_nat (K s : ℕ) (hs : 0 < s) (hsK : s < K) (α : ℝ) :
    ∑ j ∈ range K, Real.cos (α - s * (2 * π * j / K)) = 0 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  set h : ℝ := 2 * π * s / K with hh
  have hsin : 0 < Real.sin (h / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hh]; positivity
    · rw [hh]
      have : (s : ℝ) < K := by exact_mod_cast hsK
      rw [div_div, show 2 * π * (s : ℝ) / (K * 2) = π * ((s : ℝ) / K) by field_simp <;> ring]
      have h1 : (s : ℝ) / K < 1 := by rw [div_lt_one hK]; exact this
      nlinarith [Real.pi_pos]
  set g : ℕ → ℝ := fun j => Real.sin (α - j * h + h / 2) with hg
  have htel : ∀ j : ℕ, 2 * Real.sin (h / 2) * Real.cos (α - s * (2 * π * j / K)) = g j - g (j + 1) := by
    intro j
    have e : α - (s : ℝ) * (2 * π * j / K) = α - j * h := by rw [hh]; field_simp
    rw [e, hg]
    simp only
    push_cast
    have e2 : α - ((j : ℝ) + 1) * h + h / 2 = (α - j * h) - h / 2 := by ring
    rw [e2, Real.sin_sub, Real.sin_add]
    ring
  have hsum : 2 * Real.sin (h / 2) * ∑ j ∈ range K, Real.cos (α - s * (2 * π * j / K)) = g 0 - g K := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun j _ => htel j), Finset.sum_range_sub']
  have hgK : g K = g 0 := by
    simp only [hg]
    have e : α - (K : ℝ) * h + h / 2 = (α - 0 * h + h / 2) - (s : ℕ) * (2 * π) := by
      rw [hh]; field_simp; ring
    push_cast
    rw [e, Real.sin_sub_nat_mul_two_pi]
  rw [hgK, sub_self] at hsum
  have h2 : (2 * Real.sin (h / 2)) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hsum).resolve_left h2

/-- `Σ_{j<K} cos(k(θ − φ_j)) cos(l φ_j)` for `k, l` with `k + l < K` (`φ_j = 2πj/K`). -/
lemma orth_prod (K k l : ℕ) (hkl : k + l < K) (θ : ℝ) :
    ∑ j ∈ range K, Real.cos (k * (θ - 2 * π * j / K)) * Real.cos (l * (2 * π * j / K)) =
      if k = l then (if k = 0 then (K : ℝ) else (K : ℝ) / 2) * Real.cos (k * θ) else 0 := by
  have hpt : ∀ j : ℕ, Real.cos (k * (θ - 2 * π * j / K)) * Real.cos (l * (2 * π * j / K)) =
      (Real.cos (k * θ - ((k : ℝ) - l) * (2 * π * j / K)) +
        Real.cos (k * θ - ((k : ℝ) + l) * (2 * π * j / K))) / 2 := by
    intro j
    rw [Real.cos_sub, Real.cos_sub, mul_sub, Real.cos_sub]
    have e1 : ((k : ℝ) - l) * (2 * π * j / K) = k * (2 * π * j / K) - l * (2 * π * j / K) := by ring
    have e2 : ((k : ℝ) + l) * (2 * π * j / K) = k * (2 * π * j / K) + l * (2 * π * j / K) := by ring
    rw [e1, e2, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
    ring
  rw [Finset.sum_congr rfl (fun j _ => hpt j), ← Finset.sum_div, Finset.sum_add_distrib]
  -- second sum: `s = k + l`
  have hS2 : ∑ j ∈ range K, Real.cos (k * θ - ((k : ℝ) + l) * (2 * π * j / K)) =
      if k + l = 0 then (K : ℝ) * Real.cos (k * θ) else 0 := by
    split_ifs with h0
    · have hk : k = 0 := by omega
      have hl : l = 0 := by omega
      subst hk; subst hl
      simp
    · have := orth_nat K (k + l) (by omega) hkl (k * θ)
      push_cast at this
      exact this
  -- first sum: `s = k − l`
  have hS1 : ∑ j ∈ range K, Real.cos (k * θ - ((k : ℝ) - l) * (2 * π * j / K)) =
      if k = l then (K : ℝ) * Real.cos (k * θ) else 0 := by
    rcases lt_trichotomy k l with h | h | h
    · rw [if_neg (by omega)]
      have := orth_nat K (l - k) (by omega) (by omega) (-(k * θ))
      rw [← this]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Real.cos_neg]
      congr 1
      rw [Nat.cast_sub h.le]
      ring
    · subst h
      simp
    · rw [if_neg (by omega)]
      have := orth_nat K (k - l) (by omega) (by omega) (k * θ)
      rw [← this]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Nat.cast_sub h.le]
  rw [hS1, hS2]
  by_cases hkl' : k = l
  · subst hkl'
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [if_pos rfl, if_pos rfl, if_neg (by omega), if_neg hk0]
      ring
  · rw [if_neg hkl', if_neg hkl', if_neg (by omega)]
    simp

lemma cospoly_range (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ) (ψ : ℝ) :
    a 0 + 2 * ∑ k ∈ Ico 1 n, a k * Real.cos (k * ψ) =
      ∑ k ∈ range n, (if k = 0 then a 0 else 2 * a k) * Real.cos (k * ψ) := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n), if_pos rfl, Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, zero_add]
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [if_neg (by have := (Finset.mem_Ico.mp hk).1; omega)]
  ring

/-- **(II) for an extension**: `c₀t₀ + 2Σ c_k (1 − k/(M+1)) t_k cos kθ ≥ 0` whenever `Toep_{M+1}(C) ⪰ 0`, `C = t` on `[0, n)`. -/
theorem cf_smoothed {n M : ℕ} (hn : 1 ≤ n) (hnM : n ≤ M + 1) {t c C : ℕ → ℝ} (hCt : ∀ k, k < n → C k = t k)
    (hC : ∀ x : ℕ → ℝ, 0 ≤ Qf C M x) (hc : ∀ φ : ℝ, 0 ≤ c 0 + 2 * ∑ k ∈ Ico 1 n, c k * Real.cos (k * φ))
    (θ : ℝ) :
    0 ≤ c 0 * t 0 + 2 * ∑ k ∈ Ico 1 n, c k * ((((M + 1 : ℕ) : ℝ) - k) / ((M + 1 : ℕ) : ℝ)) * t k * Real.cos (k * θ) := by
  set K : ℕ := n + M + 1 with hK
  have hKpos : (0 : ℝ) < K := by positivity
  set a : ℕ → ℝ := fun k => if k = 0 then c 0 else 2 * c k with ha
  set bb : ℕ → ℝ := fun l => if l = 0 then ((M + 1 : ℕ) : ℝ) * C 0 else 2 * ((((M + 1 : ℕ) : ℝ) - l) * C l) with hbb
  -- pointwise nonnegativity
  have hE : ∀ ψ, 0 ≤ ∑ k ∈ range n, a k * Real.cos (k * ψ) := by
    intro ψ
    have := hc ψ
    rw [cospoly_range n hn c ψ] at this
    simpa only [ha] using this
  have hF : ∀ φ, 0 ≤ ∑ l ∈ range (M + 1), bb l * Real.cos (l * φ) := by
    intro φ
    have h1 := fejer_Qf M C φ
    have h2 := add_nonneg (hC (fun p => Real.cos (p * φ))) (hC (fun p => Real.sin (p * φ)))
    rw [← h1] at h2
    have e : ∑ l ∈ range (M + 1), bb l * Real.cos (l * φ) =
        ((M + 1 : ℕ) : ℝ) * C 0 + 2 * ∑ l ∈ Ico 1 (M + 1), (((M + 1 : ℕ) : ℝ) - l) * (C l * Real.cos (l * φ)) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M + 1), Finset.mul_sum]
      simp only [hbb, eq_self_iff_true, if_true, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl (fun l hl => ?_)
      rw [if_neg (by have := (Finset.mem_Ico.mp hl).1; omega)]
      ring
    rw [e]
    exact h2
  -- the discrete convolution
  have hconv : 0 ≤ ∑ j ∈ range K, (∑ k ∈ range n, a k * Real.cos (k * (θ - 2 * π * j / K))) *
      (∑ l ∈ range (M + 1), bb l * Real.cos (l * (2 * π * j / K))) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hE _) (hF _))
  have hval : ∑ j ∈ range K, (∑ k ∈ range n, a k * Real.cos (k * (θ - 2 * π * j / K))) *
      (∑ l ∈ range (M + 1), bb l * Real.cos (l * (2 * π * j / K))) =
      ∑ k ∈ range n, a k * bb k * ((if k = 0 then (K : ℝ) else (K : ℝ) / 2) * Real.cos (k * θ)) := by
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.sum_comm]
    have hk' : k < n := Finset.mem_range.mp hk
    rw [Finset.sum_eq_single k]
    · have e : ∑ j ∈ range K, a k * Real.cos (k * (θ - 2 * π * j / K)) * (bb k * Real.cos (k * (2 * π * j / K))) =
          a k * bb k * ∑ j ∈ range K, Real.cos (k * (θ - 2 * π * j / K)) * Real.cos (k * (2 * π * j / K)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [e, orth_prod K k k (by omega) θ, if_pos rfl]
    · intro l hl hlk
      have hl' : l < M + 1 := Finset.mem_range.mp hl
      have e : ∑ j ∈ range K, a k * Real.cos (k * (θ - 2 * π * j / K)) * (bb l * Real.cos (l * (2 * π * j / K))) =
          a k * bb l * ∑ j ∈ range K, Real.cos (k * (θ - 2 * π * j / K)) * Real.cos (l * (2 * π * j / K)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [e, orth_prod K k l (by omega) θ, if_neg (Ne.symm hlk), mul_zero]
    · intro hh
      exact absurd (Finset.mem_range.mpr (by omega)) hh
  rw [hval] at hconv
  -- identify the result
  have hres : ∑ k ∈ range n, a k * bb k * ((if k = 0 then (K : ℝ) else (K : ℝ) / 2) * Real.cos (k * θ)) =
      (K : ℝ) * ((M + 1 : ℕ) : ℝ) * (c 0 * t 0 + 2 * ∑ k ∈ Ico 1 n,
        c k * ((((M + 1 : ℕ) : ℝ) - k) / ((M + 1 : ℕ) : ℝ)) * t k * Real.cos (k * θ)) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
    simp only [ha, hbb, eq_self_iff_true, if_true, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, zero_add]
    rw [hCt 0 (by omega), mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hkn := (Finset.mem_Ico.mp hk).2
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hCt k hkn]
      have hM : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp <;> ring
  rw [hres] at hconv
  have hpos : (0 : ℝ) < (K : ℝ) * ((M + 1 : ℕ) : ℝ) := by positivity
  exact (mul_nonneg_iff_of_pos_left hpos).mp hconv

/-! ### (III) assembly: PD case, `M → ∞`, then `ε → 0` -/

/-- CF for a PD window (`PDw t n`). -/
theorem cf_pd {n : ℕ} (hn : 1 ≤ n) {t c : ℕ → ℝ} (hPD : PDw t n)
    (hc : ∀ φ : ℝ, 0 ≤ c 0 + 2 * ∑ k ∈ Ico 1 n, c k * Real.cos (k * φ)) (θ : ℝ) :
    0 ≤ c 0 * t 0 + 2 * ∑ k ∈ Ico 1 n, c k * t k * Real.cos (k * θ) := by
  set A := c 0 * t 0 + 2 * ∑ k ∈ Ico 1 n, c k * t k * Real.cos (k * θ) with hA
  set Bs := 2 * ∑ k ∈ Ico 1 n, (k : ℝ) * c k * t k * Real.cos (k * θ) with hBs
  have hM : ∀ M : ℕ, n ≤ M + 1 → 0 ≤ A - Bs / ((M + 1 : ℕ) : ℝ) := by
    intro M hnM
    obtain ⟨C, hCt, hC⟩ := psd_ext hn hPD M
    have h := cf_smoothed hn hnM hCt hC hc θ
    have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have e : c 0 * t 0 + 2 * ∑ k ∈ Ico 1 n, c k * ((((M + 1 : ℕ) : ℝ) - k) / ((M + 1 : ℕ) : ℝ)) * t k *
        Real.cos (k * θ) = A - Bs / ((M + 1 : ℕ) : ℝ) := by
      have hM0 : ((M + 1 : ℕ) : ℝ) ≠ 0 := hMpos.ne'
      have e1 : ∀ k ∈ Ico 1 n, c k * ((((M + 1 : ℕ) : ℝ) - k) / ((M + 1 : ℕ) : ℝ)) * t k * Real.cos (k * θ) =
          c k * t k * Real.cos (k * θ) - (k : ℝ) * c k * t k * Real.cos (k * θ) / ((M + 1 : ℕ) : ℝ) := by
        intro k _
        field_simp <;> ring
      rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, ← Finset.sum_div, hA, hBs]
      ring
    rw [e] at h
    exact h
  by_contra hneg
  push_neg at hneg
  obtain ⟨M, hM1⟩ := exists_nat_gt (n + |Bs| / (-A))
  have hnM : n ≤ M + 1 := by
    have : (n : ℝ) < M := by
      have := div_nonneg (abs_nonneg Bs) (show (0 : ℝ) ≤ -A by linarith)
      linarith
    have : n < M := by exact_mod_cast this
    omega
  have h := hM M hnM
  have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hB : Bs / ((M + 1 : ℕ) : ℝ) ≥ -|Bs| / ((M + 1 : ℕ) : ℝ) := by
    apply div_le_div_of_nonneg_right _ hMpos.le
    linarith [neg_abs_le Bs]
  have hlt : |Bs| / ((M + 1 : ℕ) : ℝ) < -A := by
    rw [div_lt_iff₀ hMpos]
    have h1 : |Bs| / (-A) < M := by
      have := div_nonneg (abs_nonneg Bs) (show (0 : ℝ) ≤ -A by linarith)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [div_lt_iff₀ (by linarith)] at h1
    push_cast
    nlinarith [abs_nonneg Bs]
  have : A - Bs / ((M + 1 : ℕ) : ℝ) < 0 := by
    have h2 : -|Bs| / ((M + 1 : ℕ) : ℝ) = -(|Bs| / ((M + 1 : ℕ) : ℝ)) := by ring
    linarith
  linarith

/-- Toeplitz quadratic form on `Fin n` (same as `WDB234P.qf`). -/
noncomputable def qfF {n : ℕ} (t : ℕ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ p : Fin n, ∑ q : Fin n, x p * x q * t (dd p.1 q.1)

lemma sum_ind_range {n p : ℕ} (hp : p < n) (g : ℕ → ℝ) :
    ∑ i ∈ range n, (if i ≤ p then g i else 0) = ∑ i ∈ range (p + 1), g i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Window PSD on `Fin n` ⇒ every leading section (range form) is PSD. -/
lemma Qf_nonneg_of_fin {n : ℕ} {t : ℕ → ℝ} (h : ∀ x : Fin n → ℝ, 0 ≤ qfF t x) {p : ℕ} (hp : p < n)
    (x : ℕ → ℝ) : 0 ≤ Qf t p x := by
  have hy := h (fun i => if i.1 ≤ p then x i.1 else 0)
  have e : qfF t (fun i : Fin n => if i.1 ≤ p then x i.1 else 0) = Qf t p x := by
    unfold qfF Qf
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin n, (if i ≤ p then x i else 0) *
      (if j.1 ≤ p then x j.1 else 0) * t (dd i j.1)) n]
    have e1 : ∀ i ∈ range n, ∑ j : Fin n, (if i ≤ p then x i else 0) * (if j.1 ≤ p then x j.1 else 0) * t (dd i j.1) =
        if i ≤ p then ∑ j ∈ range (p + 1), x i * x j * t (dd i j) else 0 := by
      intro i _
      rw [Fin.sum_univ_eq_sum_range (fun j => (if i ≤ p then x i else 0) * (if j ≤ p then x j else 0) * t (dd i j)) n]
      split_ifs with hi
      · rw [← sum_ind_range hp]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs <;> ring
      · simp
    rw [Finset.sum_congr rfl e1, sum_ind_range hp]
  rw [e] at hy
  exact hy

lemma Qf_add_diag (t : ℕ → ℝ) (ε : ℝ) (p : ℕ) (x : ℕ → ℝ) :
    Qf (fun k => t k + if k = 0 then ε else 0) p x = Qf t p x + ε * ∑ i ∈ range (p + 1), x i ^ 2 := by
  unfold Qf
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have e : ∑ j ∈ range (p + 1), x i * x j * (t (dd i j) + if dd i j = 0 then ε else 0) =
      ∑ j ∈ range (p + 1), x i * x j * t (dd i j) + ∑ j ∈ range (p + 1), x i * x j * (if dd i j = 0 then ε else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [e]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [dd]
    ring
  · intro j _ hji
    have : dd i j ≠ 0 := by unfold dd; omega
    simp [this]
  · intro hh
    exact absurd hi hh

/-- **CARATHÉODORY–FEJÉR** (real symmetric form, any `n ≥ 1`): `Toep_n(t) ⪰ 0` and `c₀ + 2Σ c_k cos kφ ≥ 0` for all `φ`
⇒ `c₀t₀ + 2Σ c_k t_k cos kθ ≥ 0` for all `θ`. -/
theorem cf_fin (n : ℕ) (hn : 1 ≤ n) (t c : ℕ → ℝ) (hpsd : ∀ x : Fin n → ℝ, 0 ≤ qfF t x)
    (hc : ∀ φ : ℝ, 0 ≤ c 0 + 2 * ∑ k ∈ Ico 1 n, c k * Real.cos (k * φ)) (θ : ℝ) :
    0 ≤ c 0 * t 0 + 2 * ∑ k ∈ Ico 1 n, c k * t k * Real.cos (k * θ) := by
  set A := c 0 * t 0 + 2 * ∑ k ∈ Ico 1 n, c k * t k * Real.cos (k * θ) with hA
  have hε : ∀ ε : ℝ, 0 < ε → 0 ≤ A + c 0 * ε := by
    intro ε hε
    have hPD : PDw (fun k => t k + if k = 0 then ε else 0) n := by
      intro p hp x ⟨i, hi, hxi⟩
      rw [Qf_add_diag]
      have h1 := Qf_nonneg_of_fin hpsd hp x
      have h2 : 0 < ∑ j ∈ range (p + 1), x j ^ 2 :=
        lt_of_lt_of_le (pow_pos (abs_pos.mpr hxi) 2 |>.trans_eq (sq_abs _))
          (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_range.mpr (by omega)))
      nlinarith [mul_pos hε h2]
    have h := cf_pd hn hPD hc θ
    simp only [eq_self_iff_true, if_true] at h
    have e : ∑ k ∈ Ico 1 n, c k * (t k + if k = 0 then ε else 0) * Real.cos (k * θ) =
        ∑ k ∈ Ico 1 n, c k * t k * Real.cos (k * θ) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [if_neg (by have := (Finset.mem_Ico.mp hk).1; omega), add_zero]
    rw [e] at h
    rw [hA]
    linarith
  by_contra hneg
  push_neg at hneg
  have hε0 : 0 < -A / (2 * (|c 0| + 1)) := div_pos (by linarith) (by positivity)
  have h := hε _ hε0
  have h2 : c 0 * (-A / (2 * (|c 0| + 1))) ≤ |c 0| * (-A / (2 * (|c 0| + 1))) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le
  have h3 : |c 0| * (-A / (2 * (|c 0| + 1))) < -A / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg (c 0)]
  linarith

end WDB234LV

/-! wDB run 11: **Carathéodory–Fejér discharged** (`WDB234LV.cf_fin`, max-entropy Levinson extension + Fejér smoothing):
the site step `H2site` holds UNCONDITIONALLY, and `H3site` (wDH's outer single pairs) alone gives the conclusion for all `N ≥ 31`. -/

namespace WDB234G

open Finset Real WDB234A WDB234P WDB234I

theorem caraFejer_holds : CaraFejer := by
  intro n hn t c hpsd hc θ
  exact WDB234LV.cf_fin n hn t c (fun x => hpsd x) hc θ

end WDB234G

/-! wDB run 11: the `w < 1` pairs are FREE (wDH8.2 (S)): the outer hypothesis is needed only for pairs `0 ≤ a < b` (paths `[a, b] ⊂ [0, ∞)`, `w = 1`).
For `a < 0 ≤ a + b`: `E₁(a,b) = w²E₁(−a,b) + (1 − w²)N(m/2)²` and `D_N + Q_τ(a,b) ≥ D_N + Q_{b+a}(−a,b)` (`χ_τ(wy) = χ_{wτ}(y)`, `χ_τ(m/2)` increasing in `τ`);
`a = −b`: `E₁ = N(m/2)²`, `D_N + Q_τ = D_N + Nχ_τ(m/2) > 0`. -/

namespace WDB234G

open Finset Real WDB234A WDB234Y WDB234P WDB234I

lemma chi_g_mono {x1 x2 : ℝ} (h0 : 0 ≤ x1) (h12 : x1 ≤ x2) :
    x1 - 1 + Real.exp (-x1) ≤ x2 - 1 + Real.exp (-x2) := by
  have h1 := Real.add_one_le_exp (-(x2 - x1))
  have h2 : Real.exp (-x2) = Real.exp (-x1) * Real.exp (-(x2 - x1)) := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-x1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 : 0 < Real.exp (-x1) := Real.exp_pos _
  rw [h2]
  nlinarith

end WDB234G

/-! wDB run 11 (11:35): H3 with a DIAGONAL-DOMINANCE ALTERNATIVE (manager/wDH 11:32): for each outer path `0 ≤ a < b`,
[`E₁ ≥ 0` and `D_N + Q_τ > 0` for all θ] OR `2Σ(N−k) cosh(τY_k) < N cosh(τ m/2)`; `P > 0` from either (Schur route / `Pfun_ge`),
and pairs with `a < 0` reduce to `(−a, b)` (w-scaling for the Schur alternative; `cosh(τ m/2)` increasing in `τ` for DD). -/

namespace WDB234G

open Finset Real WDB234A WDB234Y WDB234P WDB234I

def H2site1 : Prop :=
  ∀ N : ℕ, 31 ≤ N →
    let Q : ℕ → ℝ → ℝ := fun k x => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q)
    let Y : ℕ → ℝ → ℝ → ℝ := fun k a b =>
      ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (Q k (Real.exp b)) - Real.log (Q k (Real.exp a))) / (b - a)
    (∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
      (2 / 3 : ℝ) * ((13 / 25 : ℝ) * ((N : ℝ) - 1)) ^ (1 / 4 : ℝ) ≤ ((N : ℝ) - 1) / Real.sinh (b / 2) →
      (∀ θ : ℝ, 0 ≤ (N : ℝ) * (((N : ℝ) - 1) / 2) ^ 2 +
          2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (Y k a b ^ 2 * Real.cos (k * θ)) ∧
        0 < (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) +
          (N : ℝ) * ((b - a) * (((N : ℝ) - 1) / 2) - 1 + Real.exp (-((b - a) * (((N : ℝ) - 1) / 2)))) / 2 +
          2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) *
            (((b - a) * Y k a b - 1 + Real.exp (-((b - a) * Y k a b))) / 2 * Real.cos (k * θ))) ∨
        2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - a) * Y k a b) <
          (N : ℝ) * Real.cosh ((b - a) * (((N : ℝ) - 1) / 2))) →
    ∀ a : Fin N → ℂ,
      (∀ k : ℕ, 1 ≤ k → k < N → OMA.S_mo_234062.moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) →
      ∀ k : ℕ, 1 ≤ k → k < N → OMA.S_mo_234062.elementary a k = 0

def DDp (N : ℕ) (a b : ℝ) : Prop :=
  2 * ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - a) * Ymean N k a b) <
    (N : ℝ) * Real.cosh ((b - a) * (((N : ℝ) - 1) / 2))

lemma pfun_pos_of_DD {N : ℕ} {a b : ℝ} (hab : a < b) (h : DDp N a b) (θ : ℝ) : 0 < Pfun N a b θ := by
  have hge := Pfun_ge N a b θ
  have hs : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Real.cosh (Eent N k b - Eent N k a) =
      ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - a) * Ymean N k a b) :=
    Finset.sum_congr rfl (fun k _ => by rw [Z_eq_Ymean N k hab])
  rw [hs, Z_eq_Ymean N 0 hab, Ymean_zero N hab] at hge
  unfold DDp at h
  linarith

lemma ymean_neg_mul {N k : ℕ} (hk0 : k ≠ 0) (hk : k < N) {a b : ℝ} (ha : a < 0) (hlt : -a < b) :
    (b - a) * Ymean N k a b = (b - -a) * Ymean N k (-a) b := by
  have hab : a < b := by linarith
  rw [Ymean_neg hk0 hk ha hlt.le]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp
  ring

lemma DD_of_neg {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (ha : a < 0) (hlt : -a < b) (h : DDp N (-a) b) :
    DDp N a b := by
  unfold DDp at h ⊢
  have hs : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - a) * Ymean N k a b) =
      ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - -a) * Ymean N k (-a) b) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_Ico.mp hk
    rw [ymean_neg_mul (show k ≠ 0 by omega) hk'.2 ha hlt]
  rw [hs]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm : (0 : ℝ) ≤ ((N : ℝ) - 1) / 2 := by linarith
  have hx1 : 0 ≤ (b - -a) * (((N : ℝ) - 1) / 2) := mul_nonneg (by linarith) hm
  have hx2 : (b - -a) * (((N : ℝ) - 1) / 2) ≤ (b - a) * (((N : ℝ) - 1) / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hm
  have hc : Real.cosh ((b - -a) * (((N : ℝ) - 1) / 2)) ≤ Real.cosh ((b - a) * (((N : ℝ) - 1) / 2)) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hx1, abs_of_nonneg (le_trans hx1 hx2)]
    exact hx2
  have hNp : (0 : ℝ) ≤ N := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hc hNp]

/-- Schur alternative transported from `(−a, b)` to `(a, b)` (`a < 0`, `−a < b`). -/
lemma ab_of_neg {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (ha : a < 0) (hlt : -a < b)
    (h : ∀ θ : ℝ, 0 ≤ Ej N (-a) b 1 θ ∧ 0 < DQ N (-a) b θ) (θ : ℝ) :
    0 ≤ Ej N a b 1 θ ∧ 0 < DQ N a b θ := by
  have hab : a < b := by linarith
  obtain ⟨h1, h2⟩ := h θ
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hw0 : 0 ≤ (b + a) / (b - a) := div_nonneg (by linarith) (by linarith)
  have hw1 : (b + a) / (b - a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  constructor
  · rw [Ej_neg_scale ha hlt 1 θ]
    have hwp : ((b + a) / (b - a)) ^ (2 * 1) ≤ 1 := pow_le_one₀ hw0 hw1
    have hN0 : 0 ≤ (N : ℝ) * (((N : ℝ) - 1) / 2) ^ (2 * 1) :=
      mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
    have := mul_nonneg (pow_nonneg hw0 (2 * 1)) h1
    have := mul_nonneg (sub_nonneg.mpr hwp) hN0
    linarith
  · have hcmp : DQ N (-a) b θ ≤ DQ N a b θ := by
      unfold DQ
      rw [Ymean_zero N hab, Ymean_zero N hlt]
      have hs : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (chiT (b - a) (Ymean N k a b) * Real.cos (k * θ)) =
          ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (chiT (b - -a) (Ymean N k (-a) b) * Real.cos (k * θ)) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk' := Finset.mem_Ico.mp hk
        unfold chiT
        rw [ymean_neg_mul (show k ≠ 0 by omega) hk'.2 ha hlt]
      rw [hs]
      have hm : (0 : ℝ) ≤ ((N : ℝ) - 1) / 2 := by linarith
      have hmono : chiT (b - -a) (((N : ℝ) - 1) / 2) ≤ chiT (b - a) (((N : ℝ) - 1) / 2) := by
        unfold chiT
        have := chi_g_mono (x1 := (b - -a) * (((N : ℝ) - 1) / 2)) (x2 := (b - a) * (((N : ℝ) - 1) / 2))
          (mul_nonneg (by linarith) hm) (mul_le_mul_of_nonneg_right (by linarith) hm)
        linarith
      have hNp : (0 : ℝ) ≤ N := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hmono hNp]
    linarith

/-- `P > 0` for the symmetric pair `(−b, b)`. -/
lemma pfun_pos_sym {N : ℕ} (hN : 2 ≤ N) {b : ℝ} (hb : 0 < b) (θ : ℝ) : 0 < Pfun N (-b) b θ := by
  unfold Pfun
  have hs : ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * (Real.cosh (Eent N k b - Eent N k (-b)) * Real.cos (k * θ)) =
      ∑ k ∈ Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_Ico.mp hk
    rw [Eent_neg (show k ≠ 0 by omega) hk'.2 b, sub_self, Real.cosh_zero, one_mul]
  rw [hs, Eent_zero, Eent_zero]
  have hF := fejer_cos_nonneg N θ
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < ((N : ℝ) - 1) / 2 * b - ((N : ℝ) - 1) / 2 * -b := by nlinarith
  have hc : 1 < Real.cosh (((N : ℝ) - 1) / 2 * b - ((N : ℝ) - 1) / 2 * -b) :=
    Real.one_lt_cosh.mpr hpos.ne'
  nlinarith

/-- Outer hypothesis, new shape (paths `0 ≤ a`, Schur alternative OR diagonal dominance) ⇒ `OuterPos N`. -/
theorem outerPos_of_new {N : ℕ} (hN : 2 ≤ N)
    (h : ∀ a b : ℝ, 0 ≤ a → OuterPair N a b →
      (∀ θ : ℝ, 0 ≤ Ej N a b 1 θ ∧ 0 < DQ N a b θ) ∨ DDp N a b) : OuterPos N := by
  intro a b hp θ
  obtain ⟨hab, hsum, hshort, hL⟩ := hp
  rcases le_or_gt 0 a with ha | ha
  · rcases h a b ha ⟨hab, hsum, hshort, hL⟩ with hs | hd
    · exact lt_of_lt_of_le (hs θ).2 (pfun_ge_DQ caraFejer_holds hN hab hsum (fun φ => (hs φ).1) θ)
    · exact pfun_pos_of_DD hab hd θ
  · rcases eq_or_lt_of_le (show -a ≤ b by linarith) with he | hlt
    · have ha' : a = -b := by linarith
      subst ha'
      exact pfun_pos_sym hN (by linarith) θ
    · have hp' : OuterPair N (-a) b := ⟨hlt, by linarith, by linarith, hL⟩
      rcases h (-a) b (by linarith) hp' with hs | hd
      · have hab2 := ab_of_neg hN ha hlt hs
        exact lt_of_lt_of_le (hab2 θ).2 (pfun_ge_DQ caraFejer_holds hN hab hsum (fun φ => (hab2 φ).1) θ)
      · exact pfun_pos_of_DD hab (DD_of_neg hN ha hlt hd) θ

/-- Inline block of the new H2/H3 (with any `Y` agreeing with `Ymean`) ⇒ the predicate of `outerPos_of_new`. -/
lemma new_of_fun {N : ℕ} (Yf : ℕ → ℝ → ℝ → ℝ)
    (hYf : ∀ k a b, 1 ≤ k → k < N → Yf k a b = Ymean N k a b)
    (hout : ∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
      (2 / 3 : ℝ) * ((13 / 25 : ℝ) * ((N : ℝ) - 1)) ^ (1 / 4 : ℝ) ≤ ((N : ℝ) - 1) / Real.sinh (b / 2) →
      (∀ θ : ℝ, 0 ≤ (N : ℝ) * (((N : ℝ) - 1) / 2) ^ 2 +
          2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (Yf k a b ^ 2 * Real.cos (k * θ)) ∧
        0 < (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) +
          (N : ℝ) * ((b - a) * (((N : ℝ) - 1) / 2) - 1 + Real.exp (-((b - a) * (((N : ℝ) - 1) / 2)))) / 2 +
          2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) *
            (((b - a) * Yf k a b - 1 + Real.exp (-((b - a) * Yf k a b))) / 2 * Real.cos (k * θ))) ∨
        2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - a) * Yf k a b) <
          (N : ℝ) * Real.cosh ((b - a) * (((N : ℝ) - 1) / 2))) :
    ∀ a b : ℝ, 0 ≤ a → OuterPair N a b → (∀ θ : ℝ, 0 ≤ Ej N a b 1 θ ∧ 0 < DQ N a b θ) ∨ DDp N a b := by
  intro a b ha hp
  obtain ⟨hab, hsum, hshort, hL⟩ := hp
  have hY0 := Ymean_zero N hab
  have hY : ∀ k ∈ Finset.Ico 1 N, Yf k a b = Ymean N k a b := fun k hk =>
    hYf k a b (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  rcases hout a b ha hab hshort hL with hs | hd
  · left
    intro θ
    obtain ⟨h1, h2⟩ := hs θ
    constructor
    · have e : ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (Yf k a b ^ 2 * Real.cos (k * θ)) =
          ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (Ymean N k a b ^ (2 * 1) * Real.cos (k * θ)) :=
        Finset.sum_congr rfl (fun k hk => by rw [hY k hk])
      rw [e] at h1
      unfold Ej
      rw [hY0]
      simpa only [mul_one] using h1
    · have e : ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) *
          (((b - a) * Yf k a b - 1 + Real.exp (-((b - a) * Yf k a b))) / 2 * Real.cos (k * θ)) =
          ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (chiT (b - a) (Ymean N k a b) * Real.cos (k * θ)) :=
        Finset.sum_congr rfl (fun k hk => by rw [hY k hk, chiT])
      rw [e] at h2
      unfold DQ
      rw [hY0, chiT]
      linarith
  · right
    unfold DDp
    have e : ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - a) * Yf k a b) =
        ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - a) * Ymean N k a b) :=
      Finset.sum_congr rfl (fun k hk => by rw [hY k hk])
    rw [e] at hd
    exact hd

/-- **Step H2 (new shape) — PROVED.** -/
theorem H2site1_holds : H2site1 := by
  intro N hN Q Y hout a0 hyp
  have hN2 : 2 ≤ N := by omega
  have hOP : OuterPos N := by
    refine outerPos_of_new hN2 (new_of_fun Y (fun k a b hk1 hk => ?_) hout)
    rw [Ymean_inl (show k ≠ 0 by omega)]
    rfl
  exact concl_of_PairPos hN2 (pairPos_of_parts hN (winCND_holds hN2) hOP) a0 hyp

end WDB234G

theorem OMA.solution : OMA.R_mo_234062_R2.H2 := WDB234G.H2site1_holds
