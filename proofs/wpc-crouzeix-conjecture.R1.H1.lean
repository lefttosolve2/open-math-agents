import OMAReductions.R_wpc_crouzeix_conjecture_R1
import Mathlib

/-!
# Crouzeix's theorem for `2 × 2` matrices

`‖p(A)‖ ≤ 2 · sup_{W(A)} |p|` for every complex `2 × 2` matrix `A` and polynomial `p`.

Proof outline (self-contained, no conformal maps or contour integrals):

* Schur: `A` is unitarily similar to an upper triangular `T = [[λ₁, γ], [0, λ₂]]`; unitary
  similarity preserves the numerical range and the operator norm of `p(A)`.
* `γ = 0`: `p(T)` is diagonal, with entries `p(λᵢ)`, `λᵢ ∈ W(T)`.
* `λ₁ = λ₂`: `W(T)` contains the circle `λ + (γ/2)·𝕋`; a discrete (roots of unity)
  Carathéodory–Fejér argument bounds `[[q₀, q₁], [0, q₀]]` for `q(w) = p(λ + (γ/2) w)`.
* generic case: `W(T)` contains the ellipse `c + δ·(Rσ + R⁻¹σ̄)/2`, `|σ| = 1`, which is the image of
  the circles `|u| = R`, `|u| = R⁻¹` under the Joukowski map; `g(u) = p(c + δ(u + u⁻¹)/2)` is a
  Laurent polynomial with `g(±1) = p(λ₁), p(λ₂)`.  A Pick-type inequality for the kernel
  `∑ₙ (u v̄)ⁿ / (R²ⁿ + R⁻²ⁿ)` (proved in truncated form by discrete orthogonality on roots of unity)
  gives `E|x g(1) + y g(-1)|² + O|x g(1) - y g(-1)|² ≤ M² (E|x+y|² + O|x-y|²)` with
  `E = ∑_{n even} cₙ`, `O = ∑_{n odd} cₙ`, and the elementary comparison
  `R⁻²/4 ≤ O/E ≤ 4R⁻²` converts this to the bound `‖p(T)‖ ≤ 2M` in the eigenvector basis.
-/

open OMA.S_wpc_crouzeix_conjecture
open scoped Matrix.Norms.L2Operator BigOperators ComplexConjugate

namespace OMA.Crouzeix2

noncomputable section

/-- primitive `m`-th root of unity -/
def zeta (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

lemma zeta_prim {m : ℕ} (hm : m ≠ 0) : IsPrimitiveRoot (zeta m) m :=
  Complex.isPrimitiveRoot_exp m hm

lemma zeta_ne {m : ℕ} : zeta m ≠ 0 := Complex.exp_ne_zero _

lemma zeta_mul_conj {m : ℕ} (hm : m ≠ 0) : zeta m * conj (zeta m) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (zeta_prim hm).norm'_eq_one hm]
  simp

lemma zeta_conj {m : ℕ} (hm : m ≠ 0) : conj (zeta m) = (zeta m)⁻¹ :=
  eq_inv_of_mul_eq_one_right (zeta_mul_conj hm)

lemma rootsum {m : ℕ} (hm : m ≠ 0) (l : ℤ) (hl : |l| < m) :
    ∑ k ∈ Finset.range m, ((zeta m) ^ l) ^ k = if l = 0 then (m : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · have h1 : (zeta m) ^ l ≠ 1 := by
      intro h1
      rw [(zeta_prim hm).zpow_eq_one_iff_dvd] at h1
      exact h (Int.eq_zero_of_abs_lt_dvd h1 hl)
    rw [geom_sum_eq h1]
    have : ((zeta m) ^ l) ^ m = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, (zeta_prim hm).pow_eq_one]
      simp
    rw [this]; simp

lemma zpow_aux {z : ℂ} (hz : z ≠ 0) (k : ℕ) (j n : ℤ) :
    (z ^ k) ^ j * ((z⁻¹) ^ k) ^ n = (z ^ (j - n)) ^ k := by
  calc (z ^ k) ^ j * ((z⁻¹) ^ k) ^ n = z ^ ((k : ℤ) * j) * z ^ (-(k : ℤ) * n) := by
        rw [← zpow_natCast z k, ← zpow_mul, ← zpow_natCast z⁻¹ k, inv_zpow', ← zpow_mul]
    _ = z ^ ((j - n) * k) := by rw [← zpow_add₀ hz]; ring_nf
    _ = (z ^ (j - n)) ^ k := by rw [zpow_mul, zpow_natCast]

/-- single-mode orthogonality on the two circles of radii `R` and `R⁻¹`. -/
lemma mode {m : ℕ} (hm : m ≠ 0) {R : ℝ} (hR : 0 < R) (j n : ℤ) (hjn : |j - n| < m) :
    ∑ k ∈ Finset.range m,
      ((((R : ℂ) * zeta m ^ k) ^ j * conj (((R : ℂ) * zeta m ^ k) ^ n))
        + ((((R : ℂ)⁻¹ * zeta m ^ k) ^ j * conj (((R : ℂ)⁻¹ * zeta m ^ k) ^ n))))
      = if j = n then (m : ℂ) * ((R : ℂ) ^ (2 * n) + (R : ℂ) ^ (-(2 * n))) else 0 := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have key : ∀ k : ℕ, ((((R : ℂ) * zeta m ^ k) ^ j * conj (((R : ℂ) * zeta m ^ k) ^ n))
        + ((((R : ℂ)⁻¹ * zeta m ^ k) ^ j * conj (((R : ℂ)⁻¹ * zeta m ^ k) ^ n))))
      = ((R : ℂ) ^ (j + n) + (R : ℂ) ^ (-(j + n))) * ((zeta m) ^ (j - n)) ^ k := by
    intro k
    simp only [mul_zpow, map_mul, map_zpow₀, map_pow, zeta_conj hm, Complex.conj_ofReal, map_inv₀]
    rw [add_mul, zpow_add₀ hR', ← zpow_aux zeta_ne k j n, zpow_neg, zpow_add₀ hR']
    simp only [inv_zpow]
    ring
  rw [Finset.sum_congr rfl (fun k _ => key k), ← Finset.mul_sum, rootsum hm _ hjn]
  by_cases h : j = n
  · subst h; rw [if_pos rfl, if_pos (sub_self j), ← two_mul]; ring
  · have : j - n ≠ 0 := sub_ne_zero.mpr h
    simp [h, this]

/-- Laurent monomials as functions on `ℂˣ`. -/
def e (j : ℤ) : ℂˣ → ℂ := fun u => ((u ^ j : ℂˣ) : ℂ)

lemma e_apply (j : ℤ) (u : ℂˣ) : e j u = (u : ℂ) ^ j := by simp [e]

lemma e_mul (i j : ℤ) : e i * e j = e (i + j) := by
  funext u; simp [e, zpow_add]

/-- Laurent polynomials of degree at most `L` (in absolute value). -/
def Lam (L : ℕ) : Submodule ℂ (ℂˣ → ℂ) := Submodule.span ℂ (e '' {j : ℤ | |j| ≤ (L : ℤ)})

lemma e_mem {L : ℕ} {j : ℤ} (h : |j| ≤ (L : ℤ)) : e j ∈ Lam L :=
  Submodule.subset_span ⟨j, h, rfl⟩

lemma Lam_mono {a b : ℕ} (h : a ≤ b) : Lam a ≤ Lam b := by
  apply Submodule.span_mono
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j, le_trans (show |j| ≤ (a : ℤ) from hj) (by exact_mod_cast h), rfl⟩

lemma Lam_mul {a b : ℕ} {F G : ℂˣ → ℂ} (hF : F ∈ Lam a) (hG : G ∈ Lam b) :
    F * G ∈ Lam (a + b) := by
  have := Submodule.mul_mem_mul hF hG
  rw [Lam, Lam, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
  refine ⟨i + j, ?_, (e_mul i j).symm⟩
  have hi : |i| ≤ (a : ℤ) := hi
  have hj : |j| ≤ (b : ℤ) := hj
  show |i + j| ≤ ((a + b : ℕ) : ℤ)
  push_cast
  exact (abs_add_le i j).trans (add_le_add hi hj)

lemma one_mem_Lam : (1 : ℂˣ → ℂ) ∈ Lam 0 := by
  have : (1 : ℂˣ → ℂ) = e 0 := by funext u; simp [e]
  rw [this]; exact e_mem (by simp)

lemma pow_mem_Lam {F : ℂˣ → ℂ} (hF : F ∈ Lam 1) (i : ℕ) : F ^ i ∈ Lam i := by
  induction i with
  | zero => simpa using one_mem_Lam
  | succ i ih => rw [pow_succ]; exact Lam_mul ih hF

lemma comp_mem_Lam (p : Polynomial ℂ) {F : ℂˣ → ℂ} (hF : F ∈ Lam 1) :
    (fun u => p.eval (F u)) ∈ Lam p.natDegree := by
  have : (fun u => p.eval (F u)) = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • F ^ i := by
    funext u; rw [Polynomial.eval_eq_sum_range]; simp [Finset.sum_apply]
  rw [this]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Lam_mono ?_ (pow_mem_Lam hF i))
  have := Finset.mem_range.mp hi
  omega

/-- kernel coefficients -/
def cc (R : ℝ) (n : ℤ) : ℂ := ((R : ℂ) ^ (2 * n) + (R : ℂ) ^ (-(2 * n)))⁻¹

/-- kernel coefficients (real version) -/
def cR (R : ℝ) (n : ℤ) : ℝ := (R ^ (2 * n) + R ^ (-(2 * n)))⁻¹

lemma cc_eq (R : ℝ) (n : ℤ) : cc R n = ((cR R n : ℝ) : ℂ) := by
  simp [cc, cR]

lemma cc_conj (R : ℝ) (n : ℤ) : conj (cc R n) = cc R n := by
  rw [cc_eq, Complex.conj_ofReal]

lemma cc_mul {R : ℝ} (hR : 0 < R) (n : ℤ) :
    cc R n * ((R : ℂ) ^ (2 * n) + (R : ℂ) ^ (-(2 * n))) = 1 := by
  have h : (R : ℂ) ^ (2 * n) + (R : ℂ) ^ (-(2 * n)) = ((R ^ (2 * n) + R ^ (-(2 * n)) : ℝ) : ℂ) := by
    push_cast; rfl
  have h2 : (0 : ℝ) < R ^ (2 * n) + R ^ (-(2 * n)) := by positivity
  rw [cc, inv_mul_cancel₀]
  rw [h]; exact_mod_cast h2.ne'

/-- the (truncated) reproducing kernel combination for the points `1` and `-1`. -/
def vec (R : ℝ) (L : ℕ) (x y : ℂ) : ℂˣ → ℂ :=
  ∑ n ∈ Finset.Icc (-(L : ℤ)) L, (cc R n * conj (x + (-1) ^ n * y)) • e n

lemma vec_mem (R : ℝ) (L : ℕ) (x y : ℂ) : vec R L x y ∈ Lam L := by
  refine Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (e_mem ?_)
  rw [Finset.mem_Icc] at hn
  exact abs_le.mpr hn

lemma vec_conj (R : ℝ) (L : ℕ) (x y : ℂ) (u : ℂˣ) :
    conj (vec R L x y u) =
      ∑ n ∈ Finset.Icc (-(L : ℤ)) L, cc R n * (x + (-1) ^ n * y) * conj ((u : ℂ) ^ n) := by
  simp [vec, Finset.sum_apply, e_apply, map_sum, cc_conj, map_zpow₀]

lemma pair {m : ℕ} (hm : m ≠ 0) {R : ℝ} (hR : 0 < R) (L : ℕ) (hL : 2 * L < m) (x y : ℂ)
    (U U' : ℕ → ℂˣ) (hU : ∀ k, ((U k : ℂˣ) : ℂ) = (R : ℂ) * zeta m ^ k)
    (hU' : ∀ k, ((U' k : ℂˣ) : ℂ) = (R : ℂ)⁻¹ * zeta m ^ k)
    (H : ℂˣ → ℂ) (hH : H ∈ Lam L) :
    ∑ k ∈ Finset.range m, (H (U k) * conj (vec R L x y (U k))
        + H (U' k) * conj (vec R L x y (U' k)))
      = m * (x * H 1 + y * H (-1)) := by
  induction hH using Submodule.span_induction with
  | mem H h =>
    obtain ⟨j, hj, rfl⟩ := h
    have hj : |j| ≤ (L : ℤ) := hj
    calc ∑ k ∈ Finset.range m, (e j (U k) * conj (vec R L x y (U k))
          + e j (U' k) * conj (vec R L x y (U' k)))
        = ∑ k ∈ Finset.range m, ∑ n ∈ Finset.Icc (-(L : ℤ)) L,
            cc R n * (x + (-1) ^ n * y) *
            ((((R : ℂ) * zeta m ^ k) ^ j * conj (((R : ℂ) * zeta m ^ k) ^ n))
            + ((((R : ℂ)⁻¹ * zeta m ^ k) ^ j * conj (((R : ℂ)⁻¹ * zeta m ^ k) ^ n)))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [vec_conj, vec_conj, e_apply, e_apply, hU, hU', Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ n ∈ Finset.Icc (-(L : ℤ)) L, cc R n * (x + (-1) ^ n * y) *
            (if j = n then (m : ℂ) * ((R : ℂ) ^ (2 * n) + (R : ℂ) ^ (-(2 * n))) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [← Finset.mul_sum, mode hm hR j n ?_]
          rw [Finset.mem_Icc] at hn
          have h1 := abs_le.mp hj
          have h2 : (2 * (L : ℤ)) < m := by exact_mod_cast hL
          rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, hn.1, hn.2]
      _ = cc R j * (x + (-1) ^ j * y) * ((m : ℂ) * ((R : ℂ) ^ (2 * j) + (R : ℂ) ^ (-(2 * j)))) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro n _ hne; simp [Ne.symm hne]
          · intro hn; exact absurd (Finset.mem_Icc.mpr (abs_le.mp hj)) hn
      _ = m * (x * e j 1 + y * e j (-1)) := by
          have := cc_mul hR j
          simp only [e_apply, Units.val_one, one_zpow, Units.val_neg]
          linear_combination ((m : ℂ) * (x + (-1) ^ j * y)) * this
  | zero => simp
  | add F G _ _ hF hG =>
    simp only [Pi.add_apply]
    have : (m : ℂ) * (x * (F 1 + G 1) + y * (F (-1) + G (-1)))
        = m * (x * F 1 + y * F (-1)) + m * (x * G 1 + y * G (-1)) := by ring
    rw [this, ← hF, ← hG, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  | smul a F _ hF =>
    simp only [Pi.smul_apply, smul_eq_mul]
    have : (m : ℂ) * (x * (a * F 1) + y * (a * F (-1))) = a * (m * (x * F 1 + y * F (-1))) := by
      ring
    rw [this, ← hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

/-- the quadratic form given by the Gram matrix of the truncated kernels. -/
def Psi (R : ℝ) (L : ℕ) (x y : ℂ) : ℝ :=
  ∑ n ∈ Finset.Icc (-(L : ℤ)) L, cR R n * ‖x + (-1) ^ n * y‖ ^ 2

lemma vec_self (R : ℝ) (L : ℕ) (x y : ℂ) :
    x * vec R L x y 1 + y * vec R L x y (-1) = ((Psi R L x y : ℝ) : ℂ) := by
  simp only [vec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e_apply, Units.val_one, one_zpow,
    Units.val_neg, Psi]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Complex.conj_mul' (x + (-1) ^ n * y), cc_eq]
  ring

lemma re_bound (a b c : ℂ) (M : ℝ) (ha : ‖a‖ ≤ M) :
    (a * b * conj c).re ≤ (‖b‖ ^ 2 + M ^ 2 * ‖c‖ ^ 2) / 2 := by
  have h1 : (a * b * conj c).re ≤ ‖a * b * conj c‖ := Complex.re_le_norm _
  rw [norm_mul, norm_mul, RCLike.norm_conj] at h1
  have h2 : ‖a‖ * ‖b‖ * ‖c‖ ≤ M * ‖b‖ * ‖c‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) (norm_nonneg _)
  nlinarith [sq_nonneg (‖b‖ - M * ‖c‖)]

/-- The two-point Pick-type inequality for the ellipse, in truncated form. -/
lemma kernel {m : ℕ} (hm : m ≠ 0) {R : ℝ} (hR : 0 < R) (d L N : ℕ) (hN : d + L ≤ N)
    (hd : 2 * N < m)
    (U U' : ℕ → ℂˣ) (hU : ∀ k, ((U k : ℂˣ) : ℂ) = (R : ℂ) * zeta m ^ k)
    (hU' : ∀ k, ((U' k : ℂˣ) : ℂ) = (R : ℂ)⁻¹ * zeta m ^ k)
    (g : ℂˣ → ℂ) (hg : g ∈ Lam d) (M : ℝ)
    (hb : ∀ k, ‖g (U k)‖ ≤ M) (hb' : ∀ k, ‖g (U' k)‖ ≤ M) (x y : ℂ) :
    Psi R L (x * g 1) (y * g (-1)) ≤ M ^ 2 * Psi R N x y := by
  set v' := vec R L (x * g 1) (y * g (-1)) with hv'
  set v := vec R N x y with hv
  have h1 := pair hm hR L (by omega) (x * g 1) (y * g (-1)) U U' hU hU' v' (vec_mem _ _ _ _)
  rw [← hv', vec_self] at h1
  have hgv : g * v' ∈ Lam N := Lam_mono hN (Lam_mul hg (vec_mem _ _ _ _))
  have h2 := pair hm hR N hd x y U U' hU hU' (g * v') hgv
  have e2 : x * (g * v') 1 + y * (g * v') (-1) = ((Psi R L (x * g 1) (y * g (-1)) : ℝ) : ℂ) := by
    rw [← vec_self]; simp only [Pi.mul_apply]; ring
  rw [e2, ← hv] at h2
  have h3 := pair hm hR N hd x y U U' hU hU' v (vec_mem _ _ _ _)
  rw [← hv, vec_self] at h3
  have A1 : ∑ k ∈ Finset.range m, (‖v' (U k)‖ ^ 2 + ‖v' (U' k)‖ ^ 2)
      = m * Psi R L (x * g 1) (y * g (-1)) := by
    have := congrArg Complex.re h1
    simpa [Complex.mul_conj', ← Complex.ofReal_pow] using this
  have A3 : ∑ k ∈ Finset.range m, (‖v (U k)‖ ^ 2 + ‖v (U' k)‖ ^ 2)
      = m * Psi R N x y := by
    have := congrArg Complex.re h3
    simpa [Complex.mul_conj', ← Complex.ofReal_pow] using this
  have A2 : ∑ k ∈ Finset.range m, ((g (U k) * v' (U k) * conj (v (U k))).re
      + (g (U' k) * v' (U' k) * conj (v (U' k))).re)
      = m * Psi R L (x * g 1) (y * g (-1)) := by
    have := congrArg Complex.re h2
    rw [Complex.re_sum] at this
    simpa only [Pi.mul_apply, Complex.add_re, Complex.re_ofReal_mul, Complex.natCast_re,
      Complex.ofReal_re, Complex.natCast_im, Complex.ofReal_im, Complex.mul_re, mul_zero,
      sub_zero] using this
  have A4 : ∑ k ∈ Finset.range m, ((g (U k) * v' (U k) * conj (v (U k))).re
      + (g (U' k) * v' (U' k) * conj (v (U' k))).re)
      ≤ ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) * (‖v' (U k)‖ ^ 2 + ‖v' (U' k)‖ ^ 2)
          + (M ^ 2 / 2) * (‖v (U k)‖ ^ 2 + ‖v (U' k)‖ ^ 2)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have a := re_bound (g (U k)) (v' (U k)) (v (U k)) M (hb k)
    have b := re_bound (g (U' k)) (v' (U' k)) (v (U' k)) M (hb' k)
    linarith
  rw [A2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, A1, A3] at A4
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have : (m : ℝ) * Psi R L (x * g 1) (y * g (-1)) ≤ m * (M ^ 2 * Psi R N x y) := by
    linarith
  exact le_of_mul_le_mul_left this hm'

lemma cR_neg (R : ℝ) (n : ℤ) : cR R (-n) = cR R n := by
  simp [cR, add_comm]

lemma Icc_succ (L : ℕ) : Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ)
    = insert ((L : ℤ) + 1) (insert (-((L : ℤ) + 1)) (Finset.Icc (-(L : ℤ)) L)) := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_insert]
  push_cast
  omega

lemma Psi_succ (R : ℝ) (L : ℕ) (x y : ℂ) :
    Psi R (L + 1) x y = Psi R L x y
      + 2 * cR R ((L + 1 : ℕ) : ℤ) * ‖x + (-1) ^ ((L + 1 : ℕ) : ℤ) * y‖ ^ 2 := by
  rw [Psi, Icc_succ, Finset.sum_insert, Finset.sum_insert, cR_neg, ← Psi]
  · have : ((-1 : ℂ)) ^ (-((L : ℤ) + 1)) = (-1) ^ ((L : ℤ) + 1) := by
      rw [zpow_neg, ← inv_zpow, inv_neg_one]
    rw [this]; push_cast; ring_nf
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- even partial sums of the kernel coefficients -/
def SA (R : ℝ) (K : ℕ) : ℝ := 1 / 2 + 2 * ∑ k ∈ Finset.range K, cR R ((2 * k + 2 : ℕ) : ℤ)

/-- odd partial sums of the kernel coefficients -/
def SB (R : ℝ) (K : ℕ) : ℝ := 2 * ∑ k ∈ Finset.range (K + 1), cR R ((2 * k + 1 : ℕ) : ℤ)

lemma SA_succ (R : ℝ) (K : ℕ) : SA R (K + 1) = SA R K + 2 * cR R ((2 * K + 2 : ℕ) : ℤ) := by
  simp only [SA, Finset.sum_range_succ]; ring

lemma SB_succ (R : ℝ) (K : ℕ) : SB R (K + 1) = SB R K + 2 * cR R ((2 * K + 2 + 1 : ℕ) : ℤ) := by
  simp only [SB, Finset.sum_range_succ]
  rw [show 2 * (K + 1) + 1 = 2 * K + 2 + 1 by ring]; ring

lemma SA_zero (R : ℝ) : SA R 0 = 1 / 2 := by simp [SA]

lemma SB_zero (R : ℝ) : SB R 0 = 2 * cR R ((1 : ℕ) : ℤ) := by simp [SB]

lemma Psi_odd (R : ℝ) (K : ℕ) (x y : ℂ) :
    Psi R (2 * K + 1) x y = SA R K * ‖x + y‖ ^ 2 + SB R K * ‖x - y‖ ^ 2 := by
  induction K with
  | zero =>
    have h0 : Psi R 0 x y = 1 / 2 * ‖x + y‖ ^ 2 := by
      simp [Psi, cR]; norm_num
    rw [show 2 * 0 + 1 = 0 + 1 from rfl, Psi_succ, h0, SA_zero, SB_zero]
    simp [← sub_eq_add_neg]
  | succ K ih =>
    rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 1 + 1 from rfl, Psi_succ, Psi_succ, ih, SA_succ,
      SB_succ]
    have he : Even (((2 * K + 1 + 1 : ℕ) : ℤ)) := ⟨K + 1, by push_cast; ring⟩
    have ho : Odd (((2 * K + 1 + 1 + 1 : ℕ) : ℤ)) := ⟨K + 1, by push_cast; ring⟩
    rw [he.neg_one_zpow, ho.neg_one_zpow, one_mul, neg_one_mul, ← sub_eq_add_neg]
    ring

lemma cR_nat {R : ℝ} (hR : 0 < R) (n : ℕ) :
    cR R (n : ℤ) = (R ^ 2) ^ n / (((R ^ 2) ^ n) ^ 2 + 1) := by
  have h1 : R ^ (2 * (n : ℤ)) = (R ^ 2) ^ n := by
    rw [zpow_mul, zpow_ofNat, zpow_natCast]
  rw [cR, zpow_neg, h1]
  have : 0 < (R ^ 2) ^ n := by positivity
  field_simp

lemma cR_nonneg {R : ℝ} (hR : 0 < R) (n : ℤ) : 0 ≤ cR R n := by
  rw [cR]; positivity

lemma cR_step1 {R : ℝ} (hR : 1 < R) (n : ℕ) :
    cR R ((n + 1 : ℕ) : ℤ) ≤ 4 * (R ^ 2)⁻¹ * cR R (n : ℤ) := by
  have hR0 : 0 < R := by linarith
  rw [cR_nat hR0, cR_nat hR0, pow_succ (R ^ 2) n]
  have ht : 1 < R ^ 2 := by nlinarith
  have ha : 1 ≤ (R ^ 2) ^ n := one_le_pow₀ ht.le
  generalize (R ^ 2) ^ n = a at *
  generalize R ^ 2 = t at *
  have ht0 : 0 < t := by linarith
  have ha0 : 0 < a := by linarith
  have e : 4 * t⁻¹ * (a / (a ^ 2 + 1)) = (4 * a) / (t * (a ^ 2 + 1)) := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ a * t ^ 2 * (a ^ 2 - 1) := by
    apply mul_nonneg (by positivity); nlinarith
  nlinarith

lemma cR_step2 {R : ℝ} (hR : 1 < R) (n : ℕ) :
    cR R (n : ℤ) ≤ 4 * R ^ 2 * cR R ((n + 1 : ℕ) : ℤ) := by
  have hR0 : 0 < R := by linarith
  rw [cR_nat hR0, cR_nat hR0, pow_succ (R ^ 2) n]
  have ht : 1 < R ^ 2 := by nlinarith
  have ha : 1 ≤ (R ^ 2) ^ n := one_le_pow₀ ht.le
  generalize (R ^ 2) ^ n = a at *
  generalize R ^ 2 = t at *
  have ht0 : 0 < t := by linarith
  have ha0 : 0 < a := by linarith
  have e : 4 * t * (a * t / ((a * t) ^ 2 + 1)) = (4 * t ^ 2 * a) / ((a * t) ^ 2 + 1) := by ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ a * (4 * t ^ 2 - 1) := by
    apply mul_nonneg ha0.le; nlinarith
  have h2 : 0 ≤ a ^ 3 * t ^ 2 := by positivity
  nlinarith

lemma cR_le_pow {R : ℝ} (hR : 0 < R) (n : ℕ) : cR R (n : ℤ) ≤ ((R ^ 2)⁻¹) ^ n := by
  rw [cR_nat hR, inv_pow]
  have ha : 0 < (R ^ 2) ^ n := by positivity
  generalize (R ^ 2) ^ n = a at *
  rw [div_le_iff₀ (by positivity)]
  have : a⁻¹ * (a ^ 2 + 1) = a + a⁻¹ := by field_simp
  rw [this]
  have : 0 < a⁻¹ := by positivity
  linarith

lemma SB_le {R : ℝ} (hR : 1 < R) (K : ℕ) : SB R K ≤ 4 * (R ^ 2)⁻¹ * SA R K := by
  have hR0 : 0 < R := by linarith
  induction K with
  | zero =>
    rw [SA_zero, SB_zero]
    have := cR_le_pow hR0 1
    rw [pow_one] at this
    linarith
  | succ K ih =>
    rw [SA_succ, SB_succ]
    have := cR_step1 hR (2 * K + 2)
    linarith

lemma SA_le {R : ℝ} (hR : 1 < R) (K : ℕ) : SA R K ≤ 4 * R ^ 2 * SB R K := by
  have hR0 : 0 < R := by linarith
  induction K with
  | zero =>
    rw [SA_zero, SB_zero]
    have h := cR_step2 hR 0
    have h0 : cR R ((0 : ℕ) : ℤ) = 1 / 2 := by simp [cR]; norm_num
    rw [h0] at h
    have h1 : cR R ((0 + 1 : ℕ) : ℤ) = cR R ((1 : ℕ) : ℤ) := rfl
    rw [h1] at h
    have ht : 1 < R ^ 2 := by nlinarith
    have := cR_nonneg hR0 ((1 : ℕ) : ℤ)
    nlinarith
  | succ K ih =>
    rw [SA_succ, SB_succ]
    have := cR_step2 hR (2 * K + 2)
    linarith

lemma SA_mono {R : ℝ} (hR : 0 < R) : Monotone (SA R) :=
  monotone_nat_of_le_succ fun K => by
    rw [SA_succ]; have := cR_nonneg hR ((2 * K + 2 : ℕ) : ℤ); linarith

lemma SB_mono {R : ℝ} (hR : 0 < R) : Monotone (SB R) :=
  monotone_nat_of_le_succ fun K => by
    rw [SB_succ]; have := cR_nonneg hR ((2 * K + 2 + 1 : ℕ) : ℤ); linarith

lemma SB_bdd {R : ℝ} (hR : 1 < R) : BddAbove (Set.range (SB R)) := by
  have hR0 : 0 < R := by linarith
  have hθ0 : 0 < (R ^ 2)⁻¹ := by positivity
  have hθ1 : (R ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  refine ⟨2 * (1 - (R ^ 2)⁻¹)⁻¹, ?_⟩
  rintro _ ⟨K, rfl⟩
  rw [SB]
  have h1 : ∑ k ∈ Finset.range (K + 1), cR R ((2 * k + 1 : ℕ) : ℤ)
      ≤ ∑ k ∈ Finset.range (K + 1), ((R ^ 2)⁻¹) ^ k := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact (cR_le_pow hR0 (2 * k + 1)).trans
      (pow_le_pow_of_le_one hθ0.le hθ1.le (by omega))
  have h2 : ∑ k ∈ Finset.range (K + 1), ((R ^ 2)⁻¹) ^ k ≤ (1 - (R ^ 2)⁻¹)⁻¹ :=
    sum_le_hasSum _ (fun k _ => by positivity) (hasSum_geometric_of_lt_one hθ0.le hθ1)
  linarith

lemma SA_bdd {R : ℝ} (hR : 1 < R) : BddAbove (Set.range (SA R)) := by
  obtain ⟨C, hC⟩ := SB_bdd hR
  refine ⟨4 * R ^ 2 * C, ?_⟩
  rintro _ ⟨K, rfl⟩
  have h1 := SA_le hR K
  have h2 : SB R K ≤ C := hC ⟨K, rfl⟩
  have : (0 : ℝ) ≤ 4 * R ^ 2 := by positivity
  nlinarith

lemma chain {R : ℝ} (hR : 1 < R) (d : ℕ) (M P Q P' Q' : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hP' : 0 ≤ P') (hQ' : 0 ≤ Q')
    (h : ∀ K, SA R K * P + SB R K * Q ≤ M ^ 2 * (SA R (K + d) * P' + SB R (K + d) * Q')) :
    P + (R ^ 2)⁻¹ * Q ≤ 4 * M ^ 2 * (P' + (R ^ 2)⁻¹ * Q') := by
  have hR0 : 0 < R := by linarith
  have hA := tendsto_atTop_ciSup (SA_mono hR0) (SA_bdd hR)
  have hB := tendsto_atTop_ciSup (SB_mono hR0) (SB_bdd hR)
  generalize (⨆ K, SA R K) = E at hA
  generalize (⨆ K, SB R K) = O at hB
  have hA' : Filter.Tendsto (fun K => SA R (K + d)) Filter.atTop (nhds E) :=
    hA.comp (Filter.tendsto_add_atTop_nat d)
  have hB' : Filter.Tendsto (fun K => SB R (K + d)) Filter.atTop (nhds O) :=
    hB.comp (Filter.tendsto_add_atTop_nat d)
  have lim : E * P + O * Q ≤ M ^ 2 * (E * P' + O * Q') :=
    le_of_tendsto_of_tendsto' ((hA.mul_const P).add (hB.mul_const Q))
      (((hA'.mul_const P').add (hB'.mul_const Q')).const_mul (M ^ 2)) h
  have h1 : O ≤ 4 * (R ^ 2)⁻¹ * E :=
    le_of_tendsto_of_tendsto' hB (hA.const_mul _) (SB_le hR)
  have h2 : E ≤ 4 * R ^ 2 * O :=
    le_of_tendsto_of_tendsto' hA (hB.const_mul _) (SA_le hR)
  have h3 : 1 / 2 ≤ E := ge_of_tendsto' hA fun K => by
    have := SA_mono hR0 (Nat.zero_le K); rwa [SA_zero] at this
  have ht : 1 < R ^ 2 := by nlinarith
  have hθt : (R ^ 2)⁻¹ * R ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  generalize R ^ 2 = t at *
  have ht0 : 0 < t := by linarith
  have hθ0 : 0 < t⁻¹ := by positivity
  generalize t⁻¹ = θ at *
  have hE0 : 0 < E := by linarith
  have hO0 : 0 < O := by
    by_contra hneg
    have : 4 * t * O ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hneg)
    linarith
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  by_cases hc : θ * E ≤ O
  · have a1 : θ * E * Q ≤ O * Q := mul_le_mul_of_nonneg_right hc hQ
    have a2 : M ^ 2 * (O * Q') ≤ M ^ 2 * (4 * θ * E * Q') :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hQ') hM2
    have a3 : 0 ≤ M ^ 2 * (E * P') := mul_nonneg hM2 (mul_nonneg hE0.le hP')
    have : E * (P + θ * Q) ≤ E * (4 * M ^ 2 * (P' + θ * Q')) := by linarith
    exact le_of_mul_le_mul_left this hE0
  · have hc' : t * O ≤ E := by
      have := mul_le_mul_of_nonneg_left (not_le.mp hc).le ht0.le
      calc t * O ≤ t * (θ * E) := this
        _ = (θ * t) * E := by ring
        _ = E := by rw [hθt, one_mul]
    have a1 : t * O * P ≤ E * P := mul_le_mul_of_nonneg_right hc' hP
    have a2 : M ^ 2 * (E * P') ≤ M ^ 2 * (4 * t * O * P') :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hP') hM2
    have a3 : 0 ≤ M ^ 2 * (O * Q') := mul_nonneg hM2 (mul_nonneg hO0.le hQ')
    have e1 : t * O * (P + θ * Q) = t * O * P + (θ * t) * (O * Q) := by ring
    have e2 : t * O * (4 * M ^ 2 * (P' + θ * Q'))
        = 4 * (M ^ 2 * (t * O * P')) + 4 * (θ * t) * (M ^ 2 * (O * Q')) := by ring
    have : t * O * (P + θ * Q) ≤ t * O * (4 * M ^ 2 * (P' + θ * Q')) := by
      rw [e1, e2, hθt]; linarith
    exact le_of_mul_le_mul_left this (mul_pos ht0 hO0)

lemma clm_ofLp (A : Matrix (Fin 2) (Fin 2) ℂ)
    (u : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A u).ofLp i =
      A i 0 * u.ofLp 0 + A i 1 * u.ofLp 1 := by
  fin_cases i <;> simp [Matrix.toEuclideanCLM, Matrix.toLin_apply, Matrix.mulVec, dotProduct]

lemma mem_nr (T : Matrix (Fin 2) (Fin 2) ℂ) (u1 u2 : ℂ) (h : u1 * conj u1 + u2 * conj u2 = 1) :
    conj u1 * (T 0 0 * u1 + T 0 1 * u2) + conj u2 * (T 1 0 * u1 + T 1 1 * u2)
      ∈ numericalRange T := by
  refine ⟨WithLp.toLp 2 ![u1, u2], ?_, ?_⟩
  · have h1 : ‖(WithLp.toLp 2 ![u1, u2] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have := congrArg Complex.re h
      simpa [Complex.mul_conj', ← Complex.ofReal_pow] using this
    nlinarith [norm_nonneg (WithLp.toLp 2 ![u1, u2] : EuclideanSpace ℂ (Fin 2))]
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
    ring

lemma norm_le_of (P : Matrix (Fin 2) (Fin 2) ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x1 x2 : ℂ, ‖P 0 0 * x1 + P 0 1 * x2‖ ^ 2 + ‖P 1 0 * x1 + P 1 1 * x2‖ ^ 2
      ≤ K ^ 2 * (‖x1‖ ^ 2 + ‖x2‖ ^ 2)) : ‖P‖ ≤ K := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hK (fun u => ?_)
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P u‖ ^ 2 ≤ (K * ‖u‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, clm_ofLp, clm_ofLp, mul_pow,
      EuclideanSpace.norm_sq_eq u, Fin.sum_univ_two]
    exact h _ _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _)) two_ne_zero).mp hsq

lemma tri_pow (T : Matrix (Fin 2) (Fin 2) ℂ) (h : T 1 0 = 0) (n : ℕ) :
    (T ^ n) 1 0 = 0 ∧ (T ^ n) 0 0 = (T 0 0) ^ n ∧ (T ^ n) 1 1 = (T 1 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h]

lemma tri_aeval (T : Matrix (Fin 2) (Fin 2) ℂ) (h : T 1 0 = 0) (p : Polynomial ℂ) :
    (Polynomial.aeval T p) 1 0 = 0 ∧ (Polynomial.aeval T p) 0 0 = p.eval (T 0 0)
      ∧ (Polynomial.aeval T p) 1 1 = p.eval (T 1 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨h4, h5, h6⟩ := hq
    simp [h1, h2, h3, h4, h5, h6]
  | monomial n a =>
    obtain ⟨h1, h2, h3⟩ := tri_pow T h n
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, h1, h2, h3]

lemma tri_comm (T : Matrix (Fin 2) (Fin 2) ℂ) (h : T 1 0 = 0) (p : Polynomial ℂ) :
    (Polynomial.aeval T p) 0 1 * (T 1 1 - T 0 0)
      = T 0 1 * (p.eval (T 1 1) - p.eval (T 0 0)) := by
  have hc : Polynomial.aeval T p * T = T * Polynomial.aeval T p := by
    calc Polynomial.aeval T p * T = Polynomial.aeval T (p * Polynomial.X) := by simp
      _ = Polynomial.aeval T (Polynomial.X * p) := by rw [mul_comm]
      _ = T * Polynomial.aeval T p := by simp
  obtain ⟨h1, h2, h3⟩ := tri_aeval T h p
  have := congrFun (congrFun hc 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h2, h3] at this
  linear_combination this

lemma tri_pow_deriv (T : Matrix (Fin 2) (Fin 2) ℂ) (h : T 1 0 = 0) (heq : T 1 1 = T 0 0)
    (n : ℕ) : (T ^ n) 0 1 = T 0 1 * (n * (T 0 0) ^ (n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := tri_pow T h n
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, h2, heq]
    rcases n with _ | n
    · simp
    · simp [pow_succ]; ring

lemma tri_aeval_deriv (T : Matrix (Fin 2) (Fin 2) ℂ) (h : T 1 0 = 0) (heq : T 1 1 = T 0 0)
    (p : Polynomial ℂ) :
    (Polynomial.aeval T p) 0 1 = T 0 1 * p.derivative.eval (T 0 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial n a =>
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, tri_pow_deriv T h heq,
      Polynomial.derivative_monomial]
    ring

lemma polypair {m : ℕ} (hm : 2 ≤ m) (T : Polynomial ℂ) (hT : T.natDegree < m) (a b : ℂ) :
    ∑ k ∈ Finset.range m, T.eval (zeta m ^ k) * conj (b + a * zeta m ^ k)
      = m * (T.coeff 0 * conj b + T.coeff 1 * conj a) := by
  have hm0 : m ≠ 0 := by omega
  have key : ∀ k : ℕ, T.eval (zeta m ^ k) * conj (b + a * zeta m ^ k)
      = ∑ j ∈ Finset.range m, T.coeff j * (conj b * ((zeta m) ^ (j : ℤ)) ^ k
          + conj a * ((zeta m) ^ ((j : ℤ) - 1)) ^ k) := by
    intro k
    rw [Polynomial.eval_eq_sum_range' hT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (zeta m ^ k) ^ j = ((zeta m) ^ (j : ℤ)) ^ k := by
      rw [zpow_natCast, ← pow_mul, ← pow_mul, mul_comm]
    have h2 : (zeta m ^ k) ^ j * (zeta m)⁻¹ ^ k = ((zeta m) ^ ((j : ℤ) - 1)) ^ k := by
      rw [← zpow_aux zeta_ne k j 1, zpow_natCast, zpow_one]
    simp only [map_add, map_mul, map_pow, zeta_conj hm0]
    rw [← h1, ← h2]
    ring
  rw [Finset.sum_congr rfl (fun k _ => key k), Finset.sum_comm]
  have inner : ∀ j ∈ Finset.range m, ∑ k ∈ Finset.range m, T.coeff j *
      (conj b * ((zeta m) ^ (j : ℤ)) ^ k + conj a * ((zeta m) ^ ((j : ℤ) - 1)) ^ k)
      = T.coeff j * (conj b * (if j = 0 then (m : ℂ) else 0)
          + conj a * (if j = 1 then (m : ℂ) else 0)) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      rootsum hm0 _ (by rw [abs_lt]; constructor <;> omega),
      rootsum hm0 _ (by rw [abs_lt]; constructor <;> omega)]
    have e1 : ((j : ℤ) = 0) ↔ j = 0 := by omega
    have e2 : ((j : ℤ) - 1 = 0) ↔ j = 1 := by omega
    simp only [e1, e2]
  rw [Finset.sum_congr rfl inner]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega)]
  ring

lemma re_bound' (a b c : ℂ) (M : ℝ) (ha : ‖a‖ ≤ M) :
    (a * b * conj c).re ≤ (M ^ 2 * ‖b‖ ^ 2 + ‖c‖ ^ 2) / 2 := by
  have h1 : (a * b * conj c).re ≤ ‖a * b * conj c‖ := Complex.re_le_norm _
  rw [norm_mul, norm_mul, RCLike.norm_conj] at h1
  have h2 : ‖a‖ * ‖b‖ * ‖c‖ ≤ M * ‖b‖ * ‖c‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) (norm_nonneg _)
  nlinarith [sq_nonneg (M * ‖b‖ - ‖c‖)]

/-- The disk case: a Carathéodory–Fejér type bound for the first two Taylor coefficients. -/
lemma disc {m : ℕ} (hm : 2 ≤ m) (Q : Polynomial ℂ) (hQ : Q.natDegree + 1 < m) (M : ℝ)
    (hb : ∀ k, ‖Q.eval (zeta m ^ k)‖ ≤ M) (a b : ℂ) :
    ‖Q.coeff 0 * a + Q.coeff 1 * b‖ ^ 2 + ‖Q.coeff 0 * b‖ ^ 2
      ≤ M ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  set t0 := Q.coeff 0 * b with ht0
  set t1 := Q.coeff 0 * a + Q.coeff 1 * b with ht1
  set v : Polynomial ℂ := Polynomial.C a * Polynomial.X + Polynomial.C b with hv
  set V : Polynomial ℂ := Polynomial.C t1 * Polynomial.X + Polynomial.C t0 with hV
  have dv : v.natDegree ≤ 1 := Polynomial.natDegree_linear_le
  have dV : V.natDegree ≤ 1 := Polynomial.natDegree_linear_le
  have dT : (Q * v).natDegree < m := by
    have := Polynomial.natDegree_mul_le (p := Q) (q := v)
    omega
  have c0 : (Q * v).coeff 0 = t0 := by simp [hv, Polynomial.mul_coeff_zero, ht0]
  have c1 : (Q * v).coeff 1 = t1 := by
    rw [Polynomial.mul_coeff_one]; simp [hv, ht1]
  have h1 := polypair hm (Q * v) dT t1 t0
  rw [c0, c1] at h1
  have h2 := polypair hm V (by omega) t1 t0
  have h3 := polypair hm v (by omega) a b
  have ev : ∀ z : ℂ, v.eval z = b + a * z := by intro z; simp [hv]; ring
  have eV : ∀ z : ℂ, V.eval z = t0 + t1 * z := by intro z; simp [hV]; ring
  simp only [hV, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
    Polynomial.coeff_C_zero, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, mul_zero, mul_one,
    zero_add, add_zero] at h2
  simp only [hv, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
    Polynomial.coeff_C_zero, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, mul_zero, mul_one,
    zero_add, add_zero] at h3
  rw [← hV] at h2
  rw [← hv] at h3
  have A1 : ∑ k ∈ Finset.range m, ((Q * v).eval (zeta m ^ k) * conj (V.eval (zeta m ^ k))).re
      = m * (‖t0‖ ^ 2 + ‖t1‖ ^ 2) := by
    have := congrArg Complex.re h1
    rw [Complex.re_sum] at this
    simp only [eV]
    simpa [Complex.mul_conj', ← Complex.ofReal_pow] using this
  have A2 : ∑ k ∈ Finset.range m, ‖V.eval (zeta m ^ k)‖ ^ 2 = m * (‖t0‖ ^ 2 + ‖t1‖ ^ 2) := by
    have := congrArg Complex.re h2
    simp only [← eV] at this
    simpa [Complex.mul_conj', ← Complex.ofReal_pow] using this
  have A3 : ∑ k ∈ Finset.range m, ‖v.eval (zeta m ^ k)‖ ^ 2 = m * (‖b‖ ^ 2 + ‖a‖ ^ 2) := by
    have := congrArg Complex.re h3
    simp only [← ev] at this
    simpa [Complex.mul_conj', ← Complex.ofReal_pow] using this
  have A4 : ∑ k ∈ Finset.range m, ((Q * v).eval (zeta m ^ k) * conj (V.eval (zeta m ^ k))).re
      ≤ ∑ k ∈ Finset.range m, ((M ^ 2 / 2) * ‖v.eval (zeta m ^ k)‖ ^ 2
          + (1 / 2 : ℝ) * ‖V.eval (zeta m ^ k)‖ ^ 2) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have := re_bound' (Q.eval (zeta m ^ k)) (v.eval (zeta m ^ k)) (V.eval (zeta m ^ k)) M (hb k)
    rw [Polynomial.eval_mul]
    linarith
  rw [A1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, A2, A3] at A4
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have : (m : ℝ) * (‖t1‖ ^ 2 + ‖t0‖ ^ 2) ≤ m * (M ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) := by linarith
  exact le_of_mul_le_mul_left this hm'

lemma mem_nr' (T : Matrix (Fin 2) (Fin 2) ℂ) (h10 : T 1 0 = 0) (u1 u2 v1 v2 : ℂ)
    (hv1 : conj u1 = v1) (hv2 : conj u2 = v2) (h : u1 * v1 + u2 * v2 = 1) :
    T 0 0 * (v1 * u1) + T 0 1 * (v1 * u2) + T 1 1 * (v2 * u2) ∈ numericalRange T := by
  subst hv1 hv2
  convert mem_nr T u1 u2 h using 1
  rw [h10]; ring

/-- Boundary points of the ellipse belong to the numerical range. -/
lemma ellipse_mem (T : Matrix (Fin 2) (Fin 2) ℂ) (h10 : T 1 0 = 0) {R : ℝ} (hR : 1 < R)
    (σ ε : ℂ) (hσ : σ * conj σ = 1) (hε : ε * conj ε = 1)
    (hγ : T 0 1 = (T 0 0 - T 1 1) / 2 * ((R : ℂ) - (R : ℂ)⁻¹) * ε) :
    (T 0 0 + T 1 1) / 2 + (T 0 0 - T 1 1) / 2 * (((R : ℂ) * σ + (R : ℂ)⁻¹ * conj σ) / 2)
      ∈ numericalRange T := by
  set s' : ℝ := (Real.sqrt (2 * (R ^ 2 + 1)))⁻¹ with hs'
  have hs1 : s' ^ 2 * (2 * (R ^ 2 + 1)) = 1 := by
    rw [hs', inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  set s : ℂ := (s' : ℂ) with hsdef
  have hs : s ^ 2 * (2 * ((R : ℂ) ^ 2 + 1)) = 1 := by
    rw [hsdef]; exact_mod_cast hs1
  have hι : (R : ℂ) * (R : ℂ)⁻¹ = 1 := by
    apply mul_inv_cancel₀; exact_mod_cast (by linarith : R ≠ 0)
  have hsc : conj s = s := Complex.conj_ofReal _
  have key := mem_nr' T h10 (((R : ℂ) + σ) * s) (conj ε * ((R : ℂ) * σ - 1) * s)
    (((R : ℂ) + conj σ) * s) (ε * ((R : ℂ) * conj σ - 1) * s)
    (by simp [hsc]) (by simp [hsc])
    (by linear_combination s ^ 2 * (1 + (R : ℂ) ^ 2) * hσ
          + s ^ 2 * ((R : ℂ) ^ 2 * σ * conj σ - R * (σ + conj σ) + 1) * hε + hs)
  have eA : ((R : ℂ) + conj σ) * s * (((R : ℂ) + σ) * s)
      = s ^ 2 * ((R : ℂ) ^ 2 + 1 + R * (σ + conj σ)) := by
    linear_combination s ^ 2 * hσ
  have eC : ((R : ℂ) + conj σ) * s * (conj ε * ((R : ℂ) * σ - 1) * s)
      = s ^ 2 * conj ε * ((R : ℂ) ^ 2 * σ - conj σ) := by
    linear_combination s ^ 2 * conj ε * R * hσ
  have eB : ε * ((R : ℂ) * conj σ - 1) * s * (conj ε * ((R : ℂ) * σ - 1) * s)
      = s ^ 2 * ((R : ℂ) ^ 2 + 1 - R * (σ + conj σ)) := by
    linear_combination s ^ 2 * (R : ℂ) ^ 2 * hσ
      + s ^ 2 * ((R : ℂ) ^ 2 * σ * conj σ - R * (σ + conj σ) + 1) * hε
  rw [eA, eC, eB] at key
  convert key using 1
  rw [hγ]
  linear_combination (-((T 0 0 + T 1 1) / 2 + (T 0 0 - T 1 1) / 2 *
      (((R : ℂ) * σ + (R : ℂ)⁻¹ * conj σ) / 2))) * hs
    + (s ^ 2 * ((T 0 0 - T 1 1) / 2) * R * (σ + conj σ)) * hι
    - (s ^ 2 * ((T 0 0 - T 1 1) / 2) * ((R : ℂ) - (R : ℂ)⁻¹) * ((R : ℂ) ^ 2 * σ - conj σ)) * hε

lemma norm_id (a b : ℂ) (κ θ : ℝ) (hθ : 0 < θ) (hκ : κ = (1 - θ) / (1 + θ)) :
    ‖a + κ * b‖ ^ 2 + (1 - κ ^ 2) * ‖b‖ ^ 2
      = (‖a + b‖ ^ 2 + θ * ‖a - b‖ ^ 2) / (1 + θ) := by
  subst hκ
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  field_simp
  ring

lemma diag_mem0 (T : Matrix (Fin 2) (Fin 2) ℂ) : T 0 0 ∈ numericalRange T := by
  simpa using mem_nr T 1 0 (by simp)

lemma diag_mem1 (T : Matrix (Fin 2) (Fin 2) ℂ) : T 1 1 ∈ numericalRange T := by
  simpa using mem_nr T 0 1 (by simp)

/-- the normal (diagonal) case -/
lemma diag_case (T : Matrix (Fin 2) (Fin 2) ℂ) (h10 : T 1 0 = 0) (h01 : T 0 1 = 0)
    (p : Polynomial ℂ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ numericalRange T, ‖p.eval z‖ ≤ M) :
    ‖Polynomial.aeval T p‖ ≤ 2 * M := by
  obtain ⟨t10, t00, t11⟩ := tri_aeval T h10 p
  have t01 : (Polynomial.aeval T p) 0 1 = 0 := by
    by_cases heq : T 1 1 = T 0 0
    · rw [tri_aeval_deriv T h10 heq p, h01, zero_mul]
    · have := tri_comm T h10 p
      rw [h01, zero_mul] at this
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr heq)
  refine norm_le_of _ (2 * M) (by positivity) ?_
  intro x1 x2
  rw [t10, t00, t11, t01]
  simp only [zero_mul, zero_add, add_zero, norm_mul, mul_pow]
  have a := hM _ (diag_mem0 T)
  have b := hM _ (diag_mem1 T)
  have a2 : ‖p.eval (T 0 0)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a 2
  have b2 : ‖p.eval (T 1 1)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b 2
  have c1 := mul_le_mul_of_nonneg_right a2 (sq_nonneg ‖x1‖)
  have c2 := mul_le_mul_of_nonneg_right b2 (sq_nonneg ‖x2‖)
  have c3 := mul_nonneg (sq_nonneg M) (sq_nonneg ‖x1‖)
  have c4 := mul_nonneg (sq_nonneg M) (sq_nonneg ‖x2‖)
  nlinarith

lemma disc_mem (T : Matrix (Fin 2) (Fin 2) ℂ) (h10 : T 1 0 = 0) (heq : T 1 1 = T 0 0)
    (σ : ℂ) (hσ : σ * conj σ = 1) : T 0 0 + T 0 1 / 2 * σ ∈ numericalRange T := by
  set s' : ℝ := (Real.sqrt 2)⁻¹ with hs'
  have hs1 : s' ^ 2 * 2 = 1 := by
    rw [hs', inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set s : ℂ := (s' : ℂ) with hsdef
  have hs : s ^ 2 * 2 = 1 := by rw [hsdef]; exact_mod_cast hs1
  have hsc : conj s = s := Complex.conj_ofReal _
  have key := mem_nr' T h10 s (σ * s) s (conj σ * s) hsc (by simp [hsc])
    (by linear_combination s ^ 2 * hσ + hs)
  convert key using 1
  rw [heq]
  linear_combination (-(T 0 0) - T 0 1 / 2 * σ) * hs - T 0 0 * s ^ 2 * hσ

/-- the case of a double eigenvalue (the numerical range is a disk) -/
lemma disc_case (T : Matrix (Fin 2) (Fin 2) ℂ) (h10 : T 1 0 = 0) (heq : T 1 1 = T 0 0)
    (p : Polynomial ℂ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ numericalRange T, ‖p.eval z‖ ≤ M) :
    ‖Polynomial.aeval T p‖ ≤ 2 * M := by
  set Q : Polynomial ℂ :=
    p.comp (Polynomial.C (T 0 1 / 2) * Polynomial.X + Polynomial.C (T 0 0)) with hQ
  have hQeval : ∀ w, Q.eval w = p.eval (T 0 0 + T 0 1 / 2 * w) := by
    intro w; simp [hQ, Polynomial.eval_comp, add_comm]
  have hQ0 : Q.coeff 0 = p.eval (T 0 0) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hQeval]; simp
  have hQ1 : Q.coeff 1 = T 0 1 / 2 * p.derivative.eval (T 0 0) := by
    have : Q.derivative.coeff 0 = Q.coeff 1 := by simp [Polynomial.coeff_derivative]
    rw [← this, Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.derivative_comp]
    simp [Polynomial.eval_comp]
  have hdeg : Q.natDegree ≤ p.natDegree := by
    calc Q.natDegree ≤ p.natDegree *
          (Polynomial.C (T 0 1 / 2) * Polynomial.X + Polynomial.C (T 0 0)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ p.natDegree * 1 := Nat.mul_le_mul_left _ Polynomial.natDegree_linear_le
      _ = p.natDegree := mul_one _
  have hm0 : p.natDegree + 2 ≠ 0 := by omega
  have hb : ∀ k, ‖Q.eval (zeta (p.natDegree + 2) ^ k)‖ ≤ M := by
    intro k
    rw [hQeval]
    refine hM _ (disc_mem T h10 heq _ ?_)
    rw [map_pow, ← mul_pow, zeta_mul_conj hm0, one_pow]
  have key := disc (m := p.natDegree + 2) (by omega) Q (by omega) M hb
  obtain ⟨t10, t00, t11⟩ := tri_aeval T h10 p
  have t01 := tri_aeval_deriv T h10 heq p
  refine norm_le_of _ (2 * M) (by positivity) ?_
  intro x1 x2
  rw [t10, t00, t11, t01, heq, zero_mul, zero_add]
  have k := key (x1 / 2) x2
  rw [hQ0, hQ1] at k
  have e1 : p.eval (T 0 0) * x1 + T 0 1 * p.derivative.eval (T 0 0) * x2
      = 2 * (p.eval (T 0 0) * (x1 / 2) + T 0 1 / 2 * p.derivative.eval (T 0 0) * x2) := by ring
  rw [e1, norm_mul, mul_pow, Complex.norm_ofNat]
  rw [norm_div, Complex.norm_ofNat] at k
  have c1 := sq_nonneg ‖p.eval (T 0 0) * x2‖
  have c2 := mul_nonneg (sq_nonneg M) (sq_nonneg ‖x1‖)
  have c3 := mul_nonneg (sq_nonneg M) (sq_nonneg ‖x2‖)
  nlinarith

lemma F_mem (c δ : ℂ) : (fun u : ℂˣ => c + δ * (((u : ℂ) + (u : ℂ)⁻¹) / 2)) ∈ Lam 1 := by
  have : (fun u : ℂˣ => c + δ * (((u : ℂ) + (u : ℂ)⁻¹) / 2))
      = c • e 0 + (δ / 2) • e 1 + (δ / 2) • e (-1) := by
    funext u; simp [e_apply]; ring
  rw [this]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (e_mem (by simp)))
    (Submodule.smul_mem _ _ (e_mem (by simp)))) (Submodule.smul_mem _ _ (e_mem (by simp)))

lemma exists_R {s : ℝ} (hs : 0 < s) : ∃ R : ℝ, 1 < R ∧ R - R⁻¹ = s := by
  have h := Real.sq_sqrt (show 0 ≤ s ^ 2 + 4 by positivity)
  have h2 : 2 ≤ Real.sqrt (s ^ 2 + 4) := by
    rw [Real.le_sqrt' (by norm_num)]; nlinarith
  refine ⟨(s + Real.sqrt (s ^ 2 + 4)) / 2, by linarith, ?_⟩
  have hpos : 0 < (s + Real.sqrt (s ^ 2 + 4)) / 2 := by positivity
  generalize Real.sqrt (s ^ 2 + 4) = q at *
  generalize hRdef : (s + q) / 2 = R at *
  have hq : q = 2 * R - s := by linarith
  have : R * R - 1 = s * R := by rw [hq] at h; nlinarith
  field_simp
  linarith

lemma kappa_id {R : ℝ} (hR : 1 < R) :
    4 * ((1 - (R ^ 2)⁻¹) / (1 + (R ^ 2)⁻¹)) ^ 2
      = (1 - ((1 - (R ^ 2)⁻¹) / (1 + (R ^ 2)⁻¹)) ^ 2) * (R - R⁻¹) ^ 2 := by
  have : 0 < R := by linarith
  field_simp
  ring

lemma circ1 (c δ : ℂ) (r σ : ℂ) (hσ : σ * conj σ = 1) (u : ℂˣ) (hu : (u : ℂ) = r * σ) :
    c + δ * (((u : ℂ) + (u : ℂ)⁻¹) / 2) = c + δ * ((r * σ + r⁻¹ * conj σ) / 2) := by
  rw [hu, mul_inv, inv_eq_of_mul_eq_one_right hσ]

lemma circ2 (c δ : ℂ) (r σ : ℂ) (hσ : σ * conj σ = 1) (u : ℂˣ) (hu : (u : ℂ) = r⁻¹ * σ) :
    c + δ * (((u : ℂ) + (u : ℂ)⁻¹) / 2) = c + δ * ((r * conj σ + r⁻¹ * conj (conj σ)) / 2) := by
  rw [hu, mul_inv, inv_inv, inv_eq_of_mul_eq_one_right hσ, Complex.conj_conj]; ring

/-- the generic case: distinct eigenvalues, non-normal -/
lemma generic (T : Matrix (Fin 2) (Fin 2) ℂ) (h10 : T 1 0 = 0) (hne : T 0 0 ≠ T 1 1)
    (hγ0 : T 0 1 ≠ 0) (p : Polynomial ℂ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ numericalRange T, ‖p.eval z‖ ≤ M) :
    ‖Polynomial.aeval T p‖ ≤ 2 * M := by
  have hδ0 : (T 0 0 - T 1 1) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) two_ne_zero
  have hδn : 0 < ‖(T 0 0 - T 1 1) / 2‖ := norm_pos_iff.mpr hδ0
  have hγn : 0 < ‖T 0 1‖ := norm_pos_iff.mpr hγ0
  obtain ⟨R, hR, hRs⟩ := exists_R (div_pos hγn hδn)
  have hR0 : 0 < R := by linarith
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hTn : ‖T 0 1‖ = (R - R⁻¹) * ‖(T 0 0 - T 1 1) / 2‖ := by
    rw [hRs]; field_simp
  have hwn : ‖(T 0 0 - T 1 1) / 2 * ((R : ℂ) - (R : ℂ)⁻¹)‖ = ‖T 0 1‖ := by
    rw [norm_mul, show ((R : ℂ) - (R : ℂ)⁻¹) = ((R - R⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, hRs, Real.norm_of_nonneg (div_pos hγn hδn).le]
    field_simp
  have hw0 : (T 0 0 - T 1 1) / 2 * ((R : ℂ) - (R : ℂ)⁻¹) ≠ 0 := by
    rw [← norm_pos_iff, hwn]; exact hγn
  obtain ⟨ε, hε⟩ : ∃ ε : ℂ, T 0 1 = (T 0 0 - T 1 1) / 2 * ((R : ℂ) - (R : ℂ)⁻¹) * ε :=
    ⟨T 0 1 / ((T 0 0 - T 1 1) / 2 * ((R : ℂ) - (R : ℂ)⁻¹)),
      by rw [mul_div_assoc', mul_div_cancel_left₀ _ hw0]⟩
  have hεn : ε * conj ε = 1 := by
    have h1 : ‖ε‖ = 1 := by
      have := congrArg norm hε
      rw [norm_mul, hwn] at this
      have h2 : ‖T 0 1‖ * (‖ε‖ - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h hγn.ne'
      · linarith
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  have hell : ∀ σ : ℂ, σ * conj σ = 1 → ‖p.eval ((T 0 0 + T 1 1) / 2
      + (T 0 0 - T 1 1) / 2 * (((R : ℂ) * σ + (R : ℂ)⁻¹ * conj σ) / 2))‖ ≤ M :=
    fun σ hσ => hM _ (ellipse_mem T h10 hR σ ε hσ hεn hε)
  have hgmem : (fun u : ℂˣ => p.eval ((T 0 0 + T 1 1) / 2
      + (T 0 0 - T 1 1) / 2 * (((u : ℂ) + (u : ℂ)⁻¹) / 2))) ∈ Lam p.natDegree :=
    comp_mem_Lam p (F_mem _ _)
  generalize hgdef : (fun u : ℂˣ => p.eval ((T 0 0 + T 1 1) / 2
      + (T 0 0 - T 1 1) / 2 * (((u : ℂ) + (u : ℂ)⁻¹) / 2))) = g at hgmem
  have hg1 : g 1 = p.eval (T 0 0) := by
    rw [← hgdef]; simp only [Units.val_one, inv_one]; congr 1; ring
  have hg2 : g (-1) = p.eval (T 1 1) := by
    rw [← hgdef]; simp only [Units.val_neg, Units.val_one, inv_neg, inv_one]; congr 1; ring
  have G : ∀ x y : ℂ, ‖x * p.eval (T 0 0) + y * p.eval (T 1 1)‖ ^ 2
      + (R ^ 2)⁻¹ * ‖x * p.eval (T 0 0) - y * p.eval (T 1 1)‖ ^ 2
      ≤ 4 * M ^ 2 * (‖x + y‖ ^ 2 + (R ^ 2)⁻¹ * ‖x - y‖ ^ 2) := by
    intro x y
    refine chain hR p.natDegree M _ _ _ _ (by positivity) (by positivity) (by positivity)
      (by positivity) ?_
    intro K
    have hm : 2 * (2 * (K + p.natDegree) + 1) + 1 ≠ 0 := by omega
    have hζ : ∀ k : ℕ, (zeta (2 * (2 * (K + p.natDegree) + 1) + 1)) ^ k
        * conj ((zeta (2 * (2 * (K + p.natDegree) + 1) + 1)) ^ k) = 1 := by
      intro k; rw [map_pow, ← mul_pow, zeta_mul_conj hm, one_pow]
    have hk := kernel hm hR0 p.natDegree (2 * K + 1) (2 * (K + p.natDegree) + 1) (by omega)
      (by omega)
      (fun k => Units.mk0 ((R : ℂ) * zeta (2 * (2 * (K + p.natDegree) + 1) + 1) ^ k)
        (mul_ne_zero hRc (pow_ne_zero _ zeta_ne)))
      (fun k => Units.mk0 ((R : ℂ)⁻¹ * zeta (2 * (2 * (K + p.natDegree) + 1) + 1) ^ k)
        (mul_ne_zero (inv_ne_zero hRc) (pow_ne_zero _ zeta_ne)))
      (fun k => rfl) (fun k => rfl) g hgmem M ?_ ?_ x y
    · rw [Psi_odd, Psi_odd, hg1, hg2] at hk
      exact hk
    · intro k
      rw [← hgdef]
      simp only
      rw [circ1 _ _ (R : ℂ) _ (hζ k) _ rfl]
      exact hell _ (hζ k)
    · intro k
      rw [← hgdef]
      simp only
      rw [circ2 _ _ (R : ℂ) _ (hζ k) _ rfl]
      refine hell _ ?_
      rw [Complex.conj_conj, mul_comm]; exact hζ k
  obtain ⟨t10, t00, t11⟩ := tri_aeval T h10 p
  have tc := tri_comm T h10 p
  refine norm_le_of _ (2 * M) (by positivity) ?_
  intro x1 x2
  rw [t10, t00, t11, zero_mul, zero_add]
  have hθ0 : 0 < (R ^ 2)⁻¹ := by positivity
  have hθ1 : (R ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have kid := kappa_id hR
  generalize hκ : (1 - (R ^ 2)⁻¹) / (1 + (R ^ 2)⁻¹) = κ at kid
  have hκ0 : 0 < κ := by rw [← hκ]; apply div_pos <;> linarith
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ0.ne'
  have hD : T 1 1 - T 0 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hDn : ‖T 1 1 - T 0 0‖ = 2 * ‖(T 0 0 - T 1 1) / 2‖ := by
    rw [norm_div, Complex.norm_ofNat, ← norm_neg (T 1 1 - T 0 0), neg_sub]; ring
  obtain ⟨b, hb⟩ : ∃ b : ℂ, x2 = b * (T 1 1 - T 0 0) := ⟨x2 / (T 1 1 - T 0 0), by field_simp⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ, (κ : ℂ) * Y = b * T 0 1 := ⟨b * T 0 1 / κ, by field_simp⟩
  have hYn : κ * ‖Y‖ = ‖b‖ * ‖T 0 1‖ := by
    have := congrArg norm hY
    rwa [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0.le] at this
  have e2 : ∀ q : ℂ, ‖q * x2‖ ^ 2 = (1 - κ ^ 2) * ‖Y * q‖ ^ 2 := by
    intro q
    have hκ2 : κ ^ 2 ≠ 0 := by positivity
    have e : κ ^ 2 * ‖q * x2‖ ^ 2 = κ ^ 2 * ((1 - κ ^ 2) * ‖Y * q‖ ^ 2) := by
      rw [hb, norm_mul, norm_mul, norm_mul, hDn]
      calc κ ^ 2 * (‖q‖ * (‖b‖ * (2 * ‖(T 0 0 - T 1 1) / 2‖))) ^ 2
          = (4 * κ ^ 2) * (‖q‖ * ‖b‖ * ‖(T 0 0 - T 1 1) / 2‖) ^ 2 := by ring
        _ = ((1 - κ ^ 2) * (R - R⁻¹) ^ 2) * (‖q‖ * ‖b‖ * ‖(T 0 0 - T 1 1) / 2‖) ^ 2 := by rw [kid]
        _ = (1 - κ ^ 2) * (‖b‖ * ((R - R⁻¹) * ‖(T 0 0 - T 1 1) / 2‖)) ^ 2 * ‖q‖ ^ 2 := by ring
        _ = (1 - κ ^ 2) * (κ * ‖Y‖) ^ 2 * ‖q‖ ^ 2 := by rw [← hTn, hYn]
        _ = κ ^ 2 * ((1 - κ ^ 2) * (‖Y‖ * ‖q‖) ^ 2) := by ring
    exact mul_left_cancel₀ hκ2 e
  have e1 : p.eval (T 0 0) * x1 + (Polynomial.aeval T p) 0 1 * x2
      = (x1 - T 0 1 * b) * p.eval (T 0 0) + κ * (Y * p.eval (T 1 1)) := by
    rw [hb]
    linear_combination b * tc - p.eval (T 1 1) * hY
  have e3 : x1 = (x1 - T 0 1 * b) + κ * Y := by rw [hY]; ring
  have n1 := norm_id ((x1 - T 0 1 * b) * p.eval (T 0 0)) (Y * p.eval (T 1 1)) κ _ hθ0 hκ.symm
  have n2 := norm_id (x1 - T 0 1 * b) Y κ _ hθ0 hκ.symm
  have g1 := G (x1 - T 0 1 * b) Y
  have e4 := e2 1
  rw [one_mul, mul_one] at e4
  rw [e1, e2 (p.eval (T 1 1)), n1]
  rw [← e3, ← e4] at n2
  have h1θ : 0 < 1 + (R ^ 2)⁻¹ := by linarith
  calc _ ≤ (4 * M ^ 2 * (‖x1 - T 0 1 * b + Y‖ ^ 2 + (R ^ 2)⁻¹ * ‖x1 - T 0 1 * b - Y‖ ^ 2))
        / (1 + (R ^ 2)⁻¹) := div_le_div_of_nonneg_right g1 h1θ.le
    _ = (2 * M) ^ 2 * (‖x1‖ ^ 2 + ‖x2‖ ^ 2) := by rw [n2]; ring

lemma exists_eigvec (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (μ v1 v2 : ℂ), v1 * conj v1 + v2 * conj v2 = 1 ∧
      A 0 0 * v1 + A 0 1 * v2 = μ * v1 ∧ A 1 0 * v1 + A 1 1 * v2 = μ * v2 := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hev : Matrix.toLin' A v = μ • v := hv.apply_eq_smul
  have h0 := congrFun hev 0
  have h1 := congrFun hev 1
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul] at h0 h1
  have hn : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hv0 (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    rcases this with h | h
    · have := norm_pos_iff.mpr h; positivity
    · have := norm_pos_iff.mpr h; positivity
  have hs : ((Real.sqrt (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2))⁻¹) ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt hn.le]; field_simp
  generalize (Real.sqrt (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2))⁻¹ = s at hs
  have hsc : ((s : ℂ)) ^ 2 * (v 0 * conj (v 0) + v 1 * conj (v 1)) = 1 := by
    rw [Complex.mul_conj', Complex.mul_conj']; exact_mod_cast hs
  refine ⟨μ, s * v 0, s * v 1, ?_, ?_, ?_⟩
  · simp only [map_mul, Complex.conj_ofReal]
    linear_combination hsc
  · linear_combination (s : ℂ) * h0
  · linear_combination (s : ℂ) * h1

lemma schur (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, star U * U = 1 ∧ (star U * A * U) 1 0 = 0 := by
  obtain ⟨μ, v1, v2, hn, h0, h1⟩ := exists_eigvec A
  refine ⟨!![v1, -conj v2; v2, conj v1], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
      first
        | linear_combination hn
        | ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    linear_combination (-v2) * h0 + v1 * h1

lemma nr_conj (A U : Matrix (Fin 2) (Fin 2) ℂ) (hU : star U * U = 1) :
    numericalRange (star U * A * U) ⊆ numericalRange A := by
  rintro z ⟨u, hu, rfl⟩
  have hXs : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (star U)
      = ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U) := by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint]
  have h1 : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U)
      * Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U = 1 := by
    rw [← hXs, ← map_mul, hU, map_one]
  have hT : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (star U * A * U)
      = ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U)
        * Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A
        * Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U := by
    rw [map_mul, map_mul, hXs]
  rw [hT]
  generalize Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U = X at h1
  have hXX : (ContinuousLinearMap.adjoint X) (X u) = u := by
    have := congrArg (fun f => f u) h1
    simpa using this
  refine ⟨X u, ?_, ?_⟩
  · have h2 : inner ℂ (X u) (X u) = inner ℂ u u := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hXX]
    have h3 : ‖X u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h2]
    rw [hu] at h3
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h3
  · change _ = inner ℂ u (ContinuousLinearMap.adjoint X
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A (X u)))
    rw [ContinuousLinearMap.adjoint_inner_right]

lemma aeval_intertwine (A T U : Matrix (Fin 2) (Fin 2) ℂ) (h : A * U = U * T)
    (p : Polynomial ℂ) : Polynomial.aeval A p * U = U * Polynomial.aeval T p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul, mul_add, hp, hq]
  | monomial n a =>
    have hpow : A ^ n * U = U * T ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_assoc, hpow,
      Algebra.algebraMap_eq_smul_one]
    simp

lemma norm_conj_le (A U : Matrix (Fin 2) (Fin 2) ℂ) (hU : star U * U = 1) (p : Polynomial ℂ) :
    ‖Polynomial.aeval A p‖ ≤ ‖Polynomial.aeval (star U * A * U) p‖ := by
  have hU' : U * star U = 1 := mul_eq_one_comm.mp hU
  have h : A * U = U * (star U * A * U) := by
    rw [← mul_assoc, ← mul_assoc, hU', one_mul]
  have e : Polynomial.aeval A p = U * Polynomial.aeval (star U * A * U) p * star U := by
    rw [← aeval_intertwine A _ U h p, mul_assoc, hU', mul_one]
  have hUn : ‖U‖ = 1 := CStarRing.norm_of_mem_unitary ⟨hU, hU'⟩
  have hUsn : ‖star U‖ = 1 := by rw [norm_star, hUn]
  calc ‖Polynomial.aeval A p‖
      = ‖U * Polynomial.aeval (star U * A * U) p * star U‖ := by rw [← e]
    _ ≤ ‖U‖ * ‖Polynomial.aeval (star U * A * U) p‖ * ‖star U‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖Polynomial.aeval (star U * A * U) p‖ := by rw [hUn, hUsn]; ring

/-- Crouzeix's bound for upper triangular `2 × 2` matrices. -/
lemma tri (T : Matrix (Fin 2) (Fin 2) ℂ) (h10 : T 1 0 = 0) (p : Polynomial ℂ) (M : ℝ)
    (hM : ∀ z ∈ numericalRange T, ‖p.eval z‖ ≤ M) :
    ‖Polynomial.aeval T p‖ ≤ 2 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (diag_mem0 T))
  by_cases hγ : T 0 1 = 0
  · exact diag_case T h10 hγ p M hM0 hM
  by_cases hne : T 1 1 = T 0 0
  · exact disc_case T h10 hne p M hM0 hM
  · exact generic T h10 (Ne.symm hne) hγ p M hM0 hM

end

end OMA.Crouzeix2

theorem OMA.solution : OMA.R_wpc_crouzeix_conjecture_R1.H1 := by
  intro A p _ hbdd
  obtain ⟨U, hU, h10⟩ := OMA.Crouzeix2.schur A
  exact (OMA.Crouzeix2.norm_conj_le A U hU p).trans
    (OMA.Crouzeix2.tri _ h10 p _ fun z hz =>
      le_csSup hbdd ⟨z, OMA.Crouzeix2.nr_conj A U hU hz, rfl⟩)
