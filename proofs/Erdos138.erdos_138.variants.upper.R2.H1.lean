import OMAReductions.R_Erdos138_erdos_138_variants_upper_R2

/-!
# Generalized von Neumann theorem for 2-colorings and monochromatic k-APs

We prove hypothesis `H1` of `Erdos138.erdos_138.variants.upper.R2`:
for `k ≥ 3`, prime `q = P + 1` with `2 * M < q ≤ 4 * M` and `1024 * k * 2^k ≤ q`,
a 2-coloring `χ : ℕ → Fin 2`, and `δ ∈ [0, 1]`, if the balanced indicator
`F(x) = 1_{χ(x)=0} - δ` on `[1, M]` has Gowers `U^s` cube sum below the given threshold
(where `s = max 2 (if Odd k then k - 2 else k - 1)`), then `[1, M]` contains a nontrivial
monochromatic `k`-term arithmetic progression.

## Proof overview
1. **Discrete Fourier analysis on `ZMod q`:** Define `eChar q u = exp(2πi u.val / q)`,
   orthogonality (`sum_eChar`), Fourier inversion (`fourier_inversion`), Parseval (`parseval`),
   convolution (`dft_conv`), and the `L¹` Fourier bound for convolutions (`l1_dft_conv_le`).
2. **Gowers cubes:** Define `gowersCube m g` on `ZMod q`, prove the inductive splitting
   `gowersCube_succ`, nonnegativity (`gowersCube_nonneg`), monotonicity (`gowersCube_monotone`),
   and linear-phase invariance for `m ≥ 2` (`gowersCube_mul_linear`).
3. **Generalized von Neumann theorem:** Prove by induction on `d ≥ 1` (`gen_von_neumann`) that
   any `(d + 1)`-term arithmetic progression average of 1-bounded functions on `ZMod q` is
   controlled by the `U^d` norm of `g 0`, and deduce the unified phase-twisted bound
   (`ap_phase_bound`) for all nonempty subsets `J ⊆ Fin k` with `1 ≤ J.card ≤ s + 1`.
4. **Smoothed Fejér weights:** Choose `A = M / 4` and `L = M / (4 * k)`, and weight `(x, r)`
   by `K_M = 1_{[1, A]} * 1_{[0, A - 1]}` and `w = 1_{[1, L]} * 1_{[1, L]}`. Their supports
   enforce `r ≥ 2` and `x + j * r ∈ [1, M]` without wraparound mod `q`. Expanding
   `∏ (δ + F) + ∏ ((1 - δ) - F)` cancels the `|J| = k` term when `k` is odd; normalizing by
   `μ = max δ (1 - δ) ≥ 1 / 2` makes the total error strictly smaller than the main term
   `(δ^k + (1 - δ)^k) * A^2 * L^2`, yielding a monochromatic `k`-AP.
-/

-- Step Erdos138.erdos_138.variants.upper.R2.H1: hypothesis H1 of reduction Erdos138.erdos_138.variants.upper.R2
-- Credit: @josephabickel

namespace OMA.P_Erdos138_R2_H1

open scoped BigOperators Classical
open Finset

/- ## Section 1: Discrete Fourier analysis on `ZMod q` -/

private noncomputable def eChar (q : ℕ) (u : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((u.val : ℕ) : ℂ) / (q : ℂ))

private lemma eChar_zero (q : ℕ) : eChar q 0 = 1 := by
  simp [eChar]

private lemma norm_eChar (q : ℕ) (u : ZMod q) : ‖eChar q u‖ = 1 := by
  unfold eChar
  have h : (2 * Real.pi * Complex.I * ((u.val : ℕ) : ℂ) / (q : ℂ)) =
      (((2 * Real.pi * (u.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma eChar_add (q : ℕ) [NeZero q] (u v : ZMod q) :
    eChar q (u + v) = eChar q u * eChar q v := by
  unfold eChar
  rw [← Complex.exp_add]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hmod : (u + v).val + q * ((u.val + v.val) / q) = u.val + v.val := by
    rw [ZMod.val_add]
    have hdiv := Nat.mod_add_div (u.val + v.val) q
    omega
  have hcast : (((u + v).val : ℕ) : ℂ) =
      ((u.val : ℕ) : ℂ) + ((v.val : ℕ) : ℂ) -
        (q : ℂ) * (((u.val + v.val) / q : ℕ) : ℂ) := by
    have hc : (((u + v).val : ℕ) : ℂ) + (q : ℂ) * (((u.val + v.val) / q : ℕ) : ℂ) =
        ((u.val : ℕ) : ℂ) + ((v.val : ℕ) : ℂ) := by
      exact_mod_cast hmod
    linear_combination hc
  have hexp_eq :
      2 * Real.pi * Complex.I * (((u + v).val : ℕ) : ℂ) / (q : ℂ) =
        (2 * Real.pi * Complex.I * ((u.val : ℕ) : ℂ) / (q : ℂ) +
          2 * Real.pi * Complex.I * ((v.val : ℕ) : ℂ) / (q : ℂ)) -
        (((u.val + v.val) / q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]
    field_simp [hq0]
  rw [hexp_eq, Complex.exp_sub]
  have hone : Complex.exp ((((u.val + v.val) / q : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_nat_mul_two_pi_mul_I ((u.val + v.val) / q)
  rw [hone, div_one]

private lemma star_eChar (q : ℕ) [NeZero q] (u : ZMod q) :
    star (eChar q u) = eChar q (-u) := by
  have hmul1 : star (eChar q u) * eChar q u = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eChar]
    norm_num
  have hmul2 : eChar q (-u) * eChar q u = 1 := by
    rw [← eChar_add, neg_add_cancel, eChar_zero]
  have hne : eChar q u ≠ 0 := by
    intro h0
    have := norm_eChar q u
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_right_cancel₀ hne (hmul1.trans hmul2.symm)

private lemma eChar_ne_one {q : ℕ} [NeZero q] {ξ : ZMod q} (hξ : ξ ≠ 0) :
    eChar q ξ ≠ 1 := by
  intro heq
  unfold eChar at heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨n, hn⟩ := heq
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hval_pos : 0 < ξ.val := by
    by_contra h0
    have hv0 : ξ.val = 0 := by omega
    apply hξ
    exact (ZMod.val_eq_zero ξ).mp hv0
  have hval_lt : ξ.val < q := ZMod.val_lt ξ
  have hre : (2 * Real.pi * (ξ.val : ℝ) / (q : ℝ)) = (n : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hn
    have h1 : (2 * Real.pi * Complex.I * ((ξ.val : ℕ) : ℂ) / (q : ℂ)).im =
        2 * Real.pi * (ξ.val : ℝ) / (q : ℝ) := by
      have hrw : (2 * Real.pi * Complex.I * ((ξ.val : ℕ) : ℂ) / (q : ℂ)) =
          (((2 * Real.pi * (ξ.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hrw]
      simp
    have h2 : ((n : ℂ) * (2 * Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
      have hrw : (n : ℂ) * (2 * Real.pi * Complex.I) =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hrw]
      simp
    linarith
  have hdiv : ((ξ.val : ℝ) / (q : ℝ)) = (n : ℝ) := by
    apply mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    linarith [show 2 * Real.pi * ((ξ.val : ℝ) / (q : ℝ)) =
      2 * Real.pi * (ξ.val : ℝ) / (q : ℝ) by ring]
  have hgt0 : (0 : ℝ) < (n : ℝ) := by
    rw [← hdiv]
    positivity
  have hlt1 : (n : ℝ) < 1 := by
    rw [← hdiv, div_lt_one hqpos]
    exact_mod_cast hval_lt
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast hgt0
  have hn_lt : n < 1 := by exact_mod_cast hlt1
  omega

private lemma sum_eChar (q : ℕ) [NeZero q] (ξ : ZMod q) :
    ∑ x : ZMod q, eChar q (ξ * x) = if ξ = 0 then (q : ℂ) else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [eChar_zero, ZMod.card]
  · rw [if_neg hξ]
    have hshift : eChar q ξ * ∑ x : ZMod q, eChar q (ξ * x) = ∑ x : ZMod q, eChar q (ξ * x) := by
      rw [Finset.mul_sum]
      calc
        ∑ x : ZMod q, eChar q ξ * eChar q (ξ * x)
            = ∑ x : ZMod q, eChar q (ξ * (x + 1)) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [← eChar_add]
              congr 1
              ring
        _ = ∑ x : ZMod q, eChar q (ξ * x) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ (fun _ => rfl)
    have hsub : (eChar q ξ - 1) * ∑ x : ZMod q, eChar q (ξ * x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (eChar_ne_one hξ))

private noncomputable def dft {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (ξ : ZMod q) : ℂ :=
  ∑ x : ZMod q, f x * eChar q (-(ξ * x))

private noncomputable def conv {q : ℕ} [NeZero q] (f g : ZMod q → ℂ) (x : ZMod q) : ℂ :=
  ∑ y : ZMod q, f y * g (x - y)

private lemma fourier_inversion {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (x : ZMod q) :
    ((q : ℂ)⁻¹) * ∑ ξ : ZMod q, dft f ξ * eChar q (ξ * x) = f x := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsum :
      ∑ ξ : ZMod q, dft f ξ * eChar q (ξ * x) = (q : ℂ) * f x := by
    calc
      ∑ ξ : ZMod q, dft f ξ * eChar q (ξ * x)
          = ∑ ξ : ZMod q, ∑ y : ZMod q, f y * eChar q ((x - y) * ξ) := by
            refine Finset.sum_congr rfl (fun ξ _ => ?_)
            unfold dft
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [mul_assoc, ← eChar_add]
            congr 2
            ring
      _ = ∑ y : ZMod q, ∑ ξ : ZMod q, f y * eChar q ((x - y) * ξ) := Finset.sum_comm
      _ = ∑ y : ZMod q, f y * (if x - y = 0 then (q : ℂ) else 0) := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [← Finset.mul_sum, sum_eChar]
      _ = ∑ y : ZMod q, (if y = x then f y * (q : ℂ) else 0) := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases hy : y = x
            · subst hy; simp
            · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
              simp [hy, hne]
      _ = f x * (q : ℂ) := by
            rw [Finset.sum_ite_eq' Finset.univ x (fun y => f y * (q : ℂ))]
            simp
      _ = (q : ℂ) * f x := mul_comm _ _
  rw [hsum, inv_mul_cancel_left₀ hq0]

private lemma parseval {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ ξ : ZMod q, ‖dft f ξ‖ ^ 2 = (q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
  have hcomplex :
      ∑ ξ : ZMod q, dft f ξ * star (dft f ξ) = (q : ℂ) * ∑ x : ZMod q, f x * star (f x) := by
    calc
      ∑ ξ : ZMod q, dft f ξ * star (dft f ξ)
          = ∑ ξ : ZMod q, ∑ x : ZMod q, ∑ y : ZMod q,
              f x * star (f y) * eChar q ((y - x) * ξ) := by
            refine Finset.sum_congr rfl (fun ξ _ => ?_)
            unfold dft
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [star_mul', star_eChar]
            have he : eChar q (-(ξ * x)) * eChar q (- -(ξ * y)) = eChar q ((y - x) * ξ) := by
              rw [← eChar_add]
              congr 1
              ring
            calc
              f x * eChar q (-(ξ * x)) * (star (f y) * eChar q (- -(ξ * y)))
                  = f x * star (f y) * (eChar q (-(ξ * x)) * eChar q (- -(ξ * y))) := by ring
              _ = f x * star (f y) * eChar q ((y - x) * ξ) := by rw [he]
      _ = ∑ x : ZMod q, ∑ y : ZMod q, ∑ ξ : ZMod q,
            f x * star (f y) * eChar q ((y - x) * ξ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ x : ZMod q, ∑ y : ZMod q,
            f x * star (f y) * (if y - x = 0 then (q : ℂ) else 0) := by
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
            rw [← Finset.mul_sum, sum_eChar]
      _ = ∑ x : ZMod q, f x * star (f x) * (q : ℂ) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            have hite :
                ∑ y : ZMod q, f x * star (f y) * (if y - x = 0 then (q : ℂ) else 0) =
                  ∑ y : ZMod q, if y = x then f x * star (f y) * (q : ℂ) else 0 := by
              refine Finset.sum_congr rfl (fun y _ => ?_)
              by_cases hy : y = x
              · subst hy; simp
              · have hne : y - x ≠ 0 := sub_ne_zero.mpr hy
                simp [hy, hne]
            rw [hite, Finset.sum_ite_eq' Finset.univ x]
            simp
      _ = (q : ℂ) * ∑ x : ZMod q, f x * star (f x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero] at hre
  exact hre

private lemma dft_conv {q : ℕ} [NeZero q] (f g : ZMod q → ℂ) (ξ : ZMod q) :
    dft (conv f g) ξ = dft f ξ * dft g ξ := by
  unfold dft conv
  calc
    ∑ x : ZMod q, (∑ y : ZMod q, f y * g (x - y)) * eChar q (-(ξ * x))
        = ∑ x : ZMod q, ∑ y : ZMod q, f y * g (x - y) * eChar q (-(ξ * x)) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_mul _ _ _)
    _ = ∑ y : ZMod q, ∑ x : ZMod q, f y * g (x - y) * eChar q (-(ξ * x)) := Finset.sum_comm
    _ = ∑ y : ZMod q, ∑ z : ZMod q, (f y * eChar q (-(ξ * y))) * (g z * eChar q (-(ξ * z))) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          refine Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => ?_)
          change f y * g (x - y) * eChar q (-(ξ * x)) =
            (f y * eChar q (-(ξ * y))) * (g (x - y) * eChar q (-(ξ * (x - y))))
          have he : eChar q (-(ξ * x)) = eChar q (-(ξ * y)) * eChar q (-(ξ * (x - y))) := by
            rw [← eChar_add]
            congr 1
            ring
          rw [he]
          ring
    _ = (∑ y : ZMod q, f y * eChar q (-(ξ * y))) * (∑ z : ZMod q, g z * eChar q (-(ξ * z))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun y _ => by rw [Finset.mul_sum])

private lemma l1_dft_conv_le {q : ℕ} [NeZero q] (f g : ZMod q → ℂ) :
    ∑ ξ : ZMod q, ‖dft (conv f g) ξ‖ ≤
      (q : ℝ) * Real.sqrt (∑ x : ZMod q, ‖f x‖ ^ 2) * Real.sqrt (∑ x : ZMod q, ‖g x‖ ^ 2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset (ZMod q)))
    (fun ξ => ‖dft f ξ‖) (fun ξ => ‖dft g ξ‖)
  have h1 : ∑ ξ : ZMod q, ‖dft (conv f g) ξ‖ = ∑ ξ : ZMod q, ‖dft f ξ‖ * ‖dft g ξ‖ := by
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    rw [dft_conv, norm_mul]
  rw [h1]
  calc
    ∑ ξ : ZMod q, ‖dft f ξ‖ * ‖dft g ξ‖
        ≤ Real.sqrt (∑ ξ : ZMod q, ‖dft f ξ‖ ^ 2) * Real.sqrt (∑ ξ : ZMod q, ‖dft g ξ‖ ^ 2) := hcs
    _ = Real.sqrt ((q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2) *
          Real.sqrt ((q : ℝ) * ∑ x : ZMod q, ‖g x‖ ^ 2) := by
          rw [parseval f, parseval g]
    _ = (Real.sqrt (q : ℝ) * Real.sqrt (∑ x : ZMod q, ‖f x‖ ^ 2)) *
          (Real.sqrt (q : ℝ) * Real.sqrt (∑ x : ZMod q, ‖g x‖ ^ 2)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg q), Real.sqrt_mul (Nat.cast_nonneg q)]
    _ = (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) *
          Real.sqrt (∑ x : ZMod q, ‖f x‖ ^ 2) * Real.sqrt (∑ x : ZMod q, ‖g x‖ ^ 2) := by ring
    _ = (q : ℝ) * Real.sqrt (∑ x : ZMod q, ‖f x‖ ^ 2) * Real.sqrt (∑ x : ZMod q, ‖g x‖ ^ 2) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg q)]

/- ## Section 2: Gowers cubes, positivity, monotonicity, and phase invariance -/

private def conjIfOdd (k : ℕ) (z : ℂ) : ℂ :=
  if Even k then z else star z

private lemma conjIfOdd_succ (k : ℕ) (z : ℂ) :
    conjIfOdd (k + 1) z = star (conjIfOdd k z) := by
  unfold conjIfOdd
  by_cases h : Even k
  · have hodd : ¬ Even (k + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr h
    simp [h, hodd]
  · have hev : Even (k + 1) := by
      rw [Nat.even_add_one]
      exact h
    simp [h, hev]

private lemma conjIfOdd_mul (k : ℕ) (a b : ℂ) :
    conjIfOdd k (a * b) = conjIfOdd k a * conjIfOdd k b := by
  unfold conjIfOdd
  by_cases h : Even k
  · simp [h]
  · simp [h]

private noncomputable def cubeProd {q : ℕ} (m : ℕ) (g : ZMod q → ℂ)
    (x : ZMod q) (h : Fin m → ZMod q) : ℂ :=
  ∏ J : Finset (Fin m), conjIfOdd J.card (g (x + ∑ j ∈ J, h j))

private noncomputable def gowersCube {q : ℕ} [NeZero q] (m : ℕ) (g : ZMod q → ℂ) : ℂ :=
  ∑ x : ZMod q, ∑ h : Fin m → ZMod q, cubeProd m g x h

private lemma cubeProd_succ {q : ℕ} (m : ℕ) (g : ZMod q → ℂ)
    (x h0 : ZMod q) (h' : Fin m → ZMod q) :
    cubeProd (m + 1) g x (Fin.cons h0 h') =
      cubeProd m g x h' * star (cubeProd m g (x + h0) h') := by
  unfold cubeProd
  let e : Finset (Fin m) × Bool ≃ Finset (Fin (m + 1)) :=
    { toFun := fun p =>
        if p.2 then insert 0 (p.1.map (Fin.succEmb m)) else p.1.map (Fin.succEmb m)
      invFun := fun J => (Finset.univ.filter (fun i : Fin m => i.succ ∈ J), decide (0 ∈ J))
      left_inv := by
        rintro ⟨J', b⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
          refine ⟨?_, ?_⟩
          · ext j
            simp [Fin.succEmb]
          · simp [Fin.succEmb]
        · simp only [↓reduceIte, Prod.mk.injEq]
          refine ⟨?_, by simp⟩
          ext j
          simp [Fin.succEmb]
      right_inv := by
        intro J
        by_cases h0J : (0 : Fin (m + 1)) ∈ J
        · simp only [h0J, decide_true, ↓reduceIte]
          ext j
          refine Fin.cases ?_ ?_ j
          · simp [h0J]
          · intro i
            simp [Fin.succEmb]
        · simp only [h0J, decide_false, Bool.false_eq_true, ↓reduceIte]
          ext j
          refine Fin.cases ?_ ?_ j
          · simp [h0J]
          · intro i
            simp [Fin.succEmb] }
  rw [← Fintype.prod_equiv e
    (fun p => conjIfOdd (e p).card (g (x + ∑ j ∈ e p, Fin.cons h0 h' j)))
    (fun J => conjIfOdd J.card (g (x + ∑ j ∈ J, Fin.cons h0 h' j)))
    (fun _ => rfl)]
  rw [Fintype.prod_prod_type, Finset.prod_comm]
  rw [Fintype.prod_bool]
  rw [mul_comm, star_prod]
  congr 1
  · refine Finset.prod_congr rfl (fun J' _ => ?_)
    have heF : e (J', false) = J'.map (Fin.succEmb m) := rfl
    rw [heF, Finset.card_map, Finset.sum_map]
    simp [Fin.succEmb]
  · refine Finset.prod_congr rfl (fun J' _ => ?_)
    have heT : e (J', true) = insert 0 (J'.map (Fin.succEmb m)) := rfl
    have hnotmem : (0 : Fin (m + 1)) ∉ J'.map (Fin.succEmb m) := by simp [Fin.succEmb]
    rw [heT, Finset.card_insert_of_notMem hnotmem, Finset.card_map,
      Finset.sum_insert hnotmem, Finset.sum_map, conjIfOdd_succ]
    congr 2
    simp only [Fin.cons_zero]
    have hsum : ∑ i ∈ J', (Fin.cons (α := fun _ => ZMod q) h0 h') (Fin.succEmb m i) =
        ∑ i ∈ J', h' i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [Fin.succEmb]
    rw [hsum]
    ring

private lemma cubeProd_succ_diff {q : ℕ} (m : ℕ) (g : ZMod q → ℂ)
    (x h0 : ZMod q) (h' : Fin m → ZMod q) :
    cubeProd (m + 1) g x (Fin.cons h0 h') =
      cubeProd m (fun y => g y * star (g (y + h0))) x h' := by
  rw [cubeProd_succ]
  unfold cubeProd
  rw [star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun J' _ => ?_)
  rw [conjIfOdd_mul]
  congr 1
  · have hadd : x + ∑ j ∈ J', h' j + h0 = x + h0 + ∑ j ∈ J', h' j := by ring
    rw [hadd]
    unfold conjIfOdd
    by_cases he : Even J'.card <;> simp [he]

private lemma gowersCube_succ {q : ℕ} [NeZero q] (m : ℕ) (g : ZMod q → ℂ) :
    gowersCube (m + 1) g =
      ∑ h0 : ZMod q, gowersCube m (fun y => g y * star (g (y + h0))) := by
  unfold gowersCube
  have h1 :
      ∑ x : ZMod q, ∑ h : Fin (m + 1) → ZMod q, cubeProd (m + 1) g x h =
        ∑ x : ZMod q, ∑ p : ZMod q × (Fin m → ZMod q),
          cubeProd (m + 1) g x (Fin.cons p.1 p.2) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod q)) _ _
      (fun _ => rfl)).symm
  rw [h1]
  simp_rw [Fintype.sum_prod_type, cubeProd_succ_diff]
  exact Finset.sum_comm

private lemma gowersCube_succ_eq_sum_norm_sq {q : ℕ} [NeZero q] (m : ℕ) (g : ZMod q → ℂ) :
    gowersCube (m + 1) g =
      ∑ h' : Fin m → ZMod q, ((‖∑ x : ZMod q, cubeProd m g x h'‖ ^ 2 : ℝ) : ℂ) := by
  unfold gowersCube
  have h1 :
      ∑ x : ZMod q, ∑ h : Fin (m + 1) → ZMod q, cubeProd (m + 1) g x h =
        ∑ x : ZMod q, ∑ p : ZMod q × (Fin m → ZMod q),
          cubeProd (m + 1) g x (Fin.cons p.1 p.2) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod q)) _ _
      (fun _ => rfl)).symm
  rw [h1]
  simp_rw [Fintype.sum_prod_type, cubeProd_succ]
  calc
    ∑ x : ZMod q, ∑ h0 : ZMod q, ∑ h' : Fin m → ZMod q,
        cubeProd m g x h' * star (cubeProd m g (x + h0) h')
        = ∑ x : ZMod q, ∑ h' : Fin m → ZMod q, ∑ h0 : ZMod q,
            cubeProd m g x h' * star (cubeProd m g (x + h0) h') := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ h' : Fin m → ZMod q, ∑ x : ZMod q, ∑ h0 : ZMod q,
          cubeProd m g x h' * star (cubeProd m g (x + h0) h') := Finset.sum_comm
    _ = ∑ h' : Fin m → ZMod q,
          (∑ x : ZMod q, cubeProd m g x h') * star (∑ y : ZMod q, cubeProd m g y h') := by
          refine Finset.sum_congr rfl (fun h' _ => ?_)
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
    _ = ∑ h' : Fin m → ZMod q, ((‖∑ x : ZMod q, cubeProd m g x h'‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl (fun h' _ => ?_)
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma gowersCube_re_nonneg {q : ℕ} [NeZero q] (m : ℕ) (hm : 1 ≤ m) (g : ZMod q → ℂ) :
    0 ≤ (gowersCube m g).re := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [gowersCube_succ_eq_sum_norm_sq, Complex.re_sum]
  refine Finset.sum_nonneg (fun h' _ => ?_)
  simp only [Complex.ofReal_re]
  exact sq_nonneg _

private lemma gowersCube_monotone_step {q : ℕ} [NeZero q] (m : ℕ) (g : ZMod q → ℂ) :
    ((gowersCube m g).re) ^ 2 ≤ (q : ℝ) ^ m * (gowersCube (m + 1) g).re := by
  have hre : (gowersCube m g).re =
      ∑ h' : Fin m → ZMod q, (∑ x : ZMod q, cubeProd m g x h').re := by
    unfold gowersCube
    rw [Finset.sum_comm, Complex.re_sum]
  rw [hre, gowersCube_succ_eq_sum_norm_sq, Complex.re_sum]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m → ZMod q)))
    (f := fun h' => (∑ x : ZMod q, cubeProd m g x h').re)
  have hcard : ((Finset.univ : Finset (Fin m → ZMod q)).card : ℝ) = (q : ℝ) ^ m := by
    simp [ZMod.card]
  rw [hcard] at hcs
  refine le_trans hcs ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum (fun h' _ => ?_)
  simp only [Complex.ofReal_re]
  have hre_le : |(∑ x : ZMod q, cubeProd m g x h').re| ≤ ‖∑ x : ZMod q, cubeProd m g x h'‖ :=
    Complex.abs_re_le_norm _
  nlinarith [abs_nonneg (∑ x : ZMod q, cubeProd m g x h').re, sq_abs (∑ x : ZMod q, cubeProd m g x h').re]

private lemma gowersCube_monotone {q : ℕ} [NeZero q] {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s)
    (g : ZMod q → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hU : (gowersCube s g).re ≤ (q : ℝ) ^ (s + 1) * B ^ (2 ^ s)) :
    (gowersCube m g).re ≤ (q : ℝ) ^ (m + 1) * B ^ (2 ^ m) := by
  induction hms with
  | refl => exact hU
  | @step k hmk ih =>
    have hk1 : 1 ≤ k := le_trans hm hmk
    have hstep := gowersCube_monotone_step k g
    have hsq : ((gowersCube k g).re) ^ 2 ≤ ((q : ℝ) ^ (k + 1) * B ^ (2 ^ k)) ^ 2 := by
      calc
        ((gowersCube k g).re) ^ 2
            ≤ (q : ℝ) ^ k * (gowersCube (k + 1) g).re := hstep
        _ ≤ (q : ℝ) ^ k * ((q : ℝ) ^ (k + 2) * B ^ (2 ^ (k + 1))) :=
              mul_le_mul_of_nonneg_left hU (by positivity)
        _ = ((q : ℝ) ^ (k + 1) * B ^ (2 ^ k)) ^ 2 := by
              rw [pow_succ, mul_pow, ← pow_mul, ← pow_mul]
              ring
    have hk_le : (gowersCube k g).re ≤ (q : ℝ) ^ (k + 1) * B ^ (2 ^ k) := by
      have h0 : 0 ≤ (q : ℝ) ^ (k + 1) * B ^ (2 ^ k) := by positivity
      nlinarith [gowersCube_re_nonneg k hk1 g]
    exact ih hk_le

private lemma gowersCube_mul_const {q : ℕ} [NeZero q] (m : ℕ) (hm : 1 ≤ m) (g : ZMod q → ℂ)
    (lam : ℂ) (hlam : ‖lam‖ = 1) :
    gowersCube m (fun y => g y * lam) = gowersCube m g := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [gowersCube_succ, gowersCube_succ]
  refine Finset.sum_congr rfl (fun h0 _ => ?_)
  congr 1
  funext y
  have h1 : lam * star lam = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam]
    norm_num
  rw [star_mul']
  calc
    g y * lam * (star (g (y + h0)) * star lam)
        = g y * star (g (y + h0)) * (lam * star lam) := by ring
    _ = g y * star (g (y + h0)) := by rw [h1, mul_one]

private lemma gowersCube_mul_linear {q : ℕ} [NeZero q] (m : ℕ) (hm : 2 ≤ m)
    (g : ZMod q → ℂ) (α : ZMod q) :
    gowersCube m (fun y => g y * eChar q (α * y)) = gowersCube m g := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hm' : 1 ≤ m' := by omega
  rw [gowersCube_succ, gowersCube_succ]
  refine Finset.sum_congr rfl (fun h0 _ => ?_)
  have hfun :
      (fun y : ZMod q => g y * eChar q (α * y) * star (g (y + h0) * eChar q (α * (y + h0)))) =
        (fun y : ZMod q => (g y * star (g (y + h0))) * eChar q (-(α * h0))) := by
    funext y
    rw [star_mul', star_eChar]
    have he : eChar q (α * y) * eChar q (-(α * (y + h0))) = eChar q (-(α * h0)) := by
      rw [← eChar_add]
      congr 1
      ring
    calc
      g y * eChar q (α * y) * (star (g (y + h0)) * eChar q (-(α * (y + h0))))
          = g y * star (g (y + h0)) * (eChar q (α * y) * eChar q (-(α * (y + h0)))) := by ring
      _ = g y * star (g (y + h0)) * eChar q (-(α * h0)) := by rw [he]
  rw [hfun]
  exact gowersCube_mul_const m' hm' _ (eChar q (-(α * h0))) (norm_eChar q _)

private lemma gowersCube_smul_real {q : ℕ} [NeZero q] (m : ℕ) (c : ℝ) (g : ZMod q → ℂ) :
    gowersCube m (fun y => (c : ℂ) * g y) = ((c ^ (2 ^ m) : ℝ) : ℂ) * gowersCube m g := by
  unfold gowersCube
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  unfold cubeProd
  have hprod :
      ∏ J : Finset (Fin m), conjIfOdd J.card ((c : ℂ) * g (x + ∑ j ∈ J, h j)) =
        (∏ _J : Finset (Fin m), (c : ℂ)) *
          ∏ J : Finset (Fin m), conjIfOdd J.card (g (x + ∑ j ∈ J, h j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun J _ => ?_)
    rw [conjIfOdd_mul]
    congr 1
    unfold conjIfOdd
    by_cases he : Even J.card <;> simp [he]
  rw [hprod]
  congr 1
  simp [Finset.prod_const, Fintype.card_finset]

/- ## Section 3: Generalized von Neumann theorem on `ZMod q` -/

private lemma sum_pow_le_card_pow_mul_sum_pow {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ s, f i) ^ n ≤ (s.card : ℝ) ^ (n - 1) * ∑ i ∈ s, f i ^ n := by
  rcases eq_or_ne s.card 0 with h0 | hne
  · rw [Finset.card_eq_zero.mp h0]
    simp [zero_pow (by omega : n ≠ 0)]
  · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ n) := convexOn_pow n
    have hj := hconv.map_sum_le (t := s)
      (w := fun _ => (s.card : ℝ)⁻¹) (p := f)
      (fun _ _ => inv_nonneg.mpr (le_of_lt hcard_pos))
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcard_pos)])
      (fun i hi => Set.mem_Ici.mpr (hf i hi))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    rw [mul_pow, inv_pow] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (pow_nonneg (le_of_lt hcard_pos) n)
    have hcancel1 : (s.card : ℝ) ^ n * ((s.card : ℝ) ^ n)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero n (ne_of_gt hcard_pos))
    have hcancel2 : (s.card : ℝ) ^ n * (s.card : ℝ)⁻¹ = (s.card : ℝ) ^ (n - 1) := by
      have hpow : (s.card : ℝ) ^ n = (s.card : ℝ) ^ (n - 1) * (s.card : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hpow, mul_assoc, mul_inv_cancel₀ (ne_of_gt hcard_pos), mul_one]
    calc
      (∑ i ∈ s, f i) ^ n
          = (s.card : ℝ) ^ n * (((s.card : ℝ) ^ n)⁻¹ * (∑ i ∈ s, f i) ^ n) := by
            rw [← mul_assoc, hcancel1, one_mul]
      _ ≤ (s.card : ℝ) ^ n * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ^ n) := hmul
      _ = (s.card : ℝ) ^ (n - 1) * ∑ i ∈ s, f i ^ n := by rw [← mul_assoc, hcancel2]

private lemma gvn_pow_bound {q : ℕ} [Fact q.Prime] :
    ∀ (d : ℕ), 1 ≤ d →
      ∀ (c : Fin (d + 1) → ZMod q), Function.Injective c →
      ∀ (g : Fin (d + 1) → ZMod q → ℂ),
        (∀ i : Fin (d + 1), i ≠ 0 → ∀ y, ‖g i y‖ ≤ 1) →
        ‖∑ x : ZMod q, ∑ r : ZMod q, ∏ i : Fin (d + 1), g i (x + c i * r)‖ ^ (2 ^ d) ≤
          (q : ℝ) ^ (2 ^ (d + 1) - d - 1) * (gowersCube d (g 0)).re := by
  intro d
  induction d with
  | zero => intro h0; omega
  | succ d ih =>
    cases d with
    | zero =>
      intro _ c hc g hg
      -- Base case d = 1: two distinct shifts c 0 ≠ c 1
      have hc01 : c 0 ≠ c 1 := fun heq => by
        have := hc heq
        exact Fin.zero_ne_one this
      have hdiff : c 1 - c 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hc01)
      let e : ZMod q × ZMod q ≃ ZMod q × ZMod q :=
        { toFun := fun xr => (xr.1 + c 0 * xr.2, xr.1 + c 1 * xr.2)
          invFun := fun uv =>
            let r := (uv.2 - uv.1) * (c 1 - c 0)⁻¹
            (uv.1 - c 0 * r, r)
          left_inv := by
            rintro ⟨x, r⟩
            have hr : (x + c 1 * r - (x + c 0 * r)) * (c 1 - c 0)⁻¹ = r := by
              have hsub : x + c 1 * r - (x + c 0 * r) = (c 1 - c 0) * r := by ring
              rw [hsub, mul_comm (c 1 - c 0) r, mul_assoc, mul_inv_cancel₀ hdiff, mul_one]
            simp only [Prod.mk.injEq]
            refine ⟨?_, hr⟩
            rw [hr]
            ring
          right_inv := by
            rintro ⟨u, v⟩
            simp only [Prod.mk.injEq]
            refine ⟨by ring, ?_⟩
            have hstep : u - c 0 * ((v - u) * (c 1 - c 0)⁻¹) +
                c 1 * ((v - u) * (c 1 - c 0)⁻¹) =
                u + (v - u) * ((c 1 - c 0) * (c 1 - c 0)⁻¹) := by ring
            rw [hstep, mul_inv_cancel₀ hdiff, mul_one]
            ring }
      have hsum_eq :
          ∑ x : ZMod q, ∑ r : ZMod q, ∏ i : Fin 2, g i (x + c i * r) =
            (∑ u : ZMod q, g 0 u) * (∑ v : ZMod q, g 1 v) := by
        calc
          ∑ x : ZMod q, ∑ r : ZMod q, ∏ i : Fin 2, g i (x + c i * r)
              = ∑ p : ZMod q × ZMod q, g 0 (e p).1 * g 1 (e p).2 := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun r _ => ?_))
                simp [e, Fin.prod_univ_two]
          _ = ∑ uv : ZMod q × ZMod q, g 0 uv.1 * g 1 uv.2 :=
                Fintype.sum_equiv e _ (fun uv => g 0 uv.1 * g 1 uv.2) (fun _ => rfl)
          _ = (∑ u : ZMod q, g 0 u) * (∑ v : ZMod q, g 1 v) := by
                rw [Fintype.sum_prod_type, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun u _ => by rw [Finset.mul_sum])
      rw [hsum_eq, norm_mul, mul_pow]
      have hg1 : ‖∑ v : ZMod q, g 1 v‖ ≤ (q : ℝ) := by
        calc
          ‖∑ v : ZMod q, g 1 v‖ ≤ ∑ v : ZMod q, ‖g 1 v‖ := norm_sum_le _ _
          _ ≤ ∑ _v : ZMod q, (1 : ℝ) := Finset.sum_le_sum (fun v _ => hg 1 (by decide) v)
          _ = (q : ℝ) := by simp [ZMod.card]
      have hcube1 : (gowersCube 1 (g 0)).re = ‖∑ u : ZMod q, g 0 u‖ ^ 2 := by
        rw [gowersCube_succ_eq_sum_norm_sq 0 (g 0)]
        have htriv :
            ∑ h' : Fin 0 → ZMod q, ((‖∑ x : ZMod q, cubeProd 0 (g 0) x h'‖ ^ 2 : ℝ) : ℂ) =
              ((‖∑ x : ZMod q, g 0 x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Fintype.sum_unique]
          congr 3
          refine Finset.sum_congr rfl (fun x _ => ?_)
          unfold cubeProd conjIfOdd
          have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
          simp [hdef]
        rw [htriv, Complex.ofReal_re]
      rw [hcube1]
      have hsq : ‖∑ v : ZMod q, g 1 v‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
        nlinarith [norm_nonneg (∑ v : ZMod q, g 1 v)]
      have hpow_eq : (2 ^ 1 : ℕ) = 2 := by norm_num
      have hexp_eq : (2 ^ (1 + 1) - 1 - 1 : ℕ) = 2 := by norm_num
      rw [hpow_eq, hexp_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    | succ d' =>
      intro _ c hc g hg
      -- Inductive step from d = d' + 1 to d + 1 = d' + 2
      let d1 := d' + 1
      have hd1_pos : 1 ≤ d1 := by omega
      let cLast : ZMod q := c (Fin.last (d1 + 1))
      let gLast : ZMod q → ℂ := g (Fin.last (d1 + 1))
      let a : Fin (d1 + 1) → ZMod q := fun i => c i.castSucc - cLast
      have ha_inj : Function.Injective a := by
        intro i j hij
        have hc_eq : c i.castSucc = c j.castSucc := sub_left_injective hij
        exact Fin.castSucc_injective _ (hc hc_eq)
      have ha0_ne : a 0 ≠ 0 := by
        intro h0
        have hc_eq : c (0 : Fin (d1 + 1)).castSucc = c (Fin.last (d1 + 1)) := sub_eq_zero.mp h0
        have hfin := hc hc_eq
        have hval := congrArg Fin.val hfin
        simp [Fin.last] at hval
      let T : ℂ := ∑ x : ZMod q, ∑ r : ZMod q, ∏ i : Fin (d1 + 2), g i (x + c i * r)
      -- Re-index x = u - cLast * r
      have hT_eq :
          T = ∑ u : ZMod q, gLast u *
            ∑ r : ZMod q, ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r) := by
        dsimp only [T]
        rw [Finset.sum_comm]
        have hshift :
            ∑ r : ZMod q, ∑ x : ZMod q, ∏ i : Fin (d1 + 2), g i (x + c i * r) =
              ∑ r : ZMod q, ∑ u : ZMod q,
                gLast u * ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r) := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          refine Fintype.sum_equiv (Equiv.addRight (cLast * r)) _ _ (fun x => ?_)
          change ∏ i : Fin (d1 + 2), g i (x + c i * r) =
            gLast (x + cLast * r) * ∏ i : Fin (d1 + 1), g i.castSucc ((x + cLast * r) + a i * r)
          rw [Fin.prod_univ_castSucc, mul_comm]
          dsimp only [gLast]
          congr 1
          refine Finset.prod_congr rfl (fun i _ => ?_)
          congr 1
          dsimp only [a, cLast]
          ring
        rw [hshift, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
      -- Cauchy-Schwarz in u
      have hT_sq :
          ‖T‖ ^ 2 ≤ (q : ℝ) * ∑ u : ZMod q,
            ‖∑ r : ZMod q, ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r)‖ ^ 2 := by
        rw [hT_eq]
        have htri :
            ‖∑ u : ZMod q, gLast u *
                ∑ r : ZMod q, ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r)‖ ≤
              ∑ u : ZMod q, ‖∑ r : ZMod q, ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r)‖ := by
          calc
            ‖∑ u : ZMod q, gLast u *
                ∑ r : ZMod q, ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r)‖
                ≤ ∑ u : ZMod q, ‖gLast u *
                    ∑ r : ZMod q, ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r)‖ :=
                  norm_sum_le _ _
            _ ≤ ∑ u : ZMod q, ‖∑ r : ZMod q, ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r)‖ := by
                  refine Finset.sum_le_sum (fun u _ => ?_)
                  rw [norm_mul]
                  have hgl : ‖gLast u‖ ≤ 1 := hg (Fin.last (d1 + 1)) (by
                    intro h0
                    have hv := congrArg Fin.val h0
                    simp [Fin.last] at hv) u
                  nlinarith [norm_nonneg (∑ r : ZMod q, ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r))]
        have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod q)))
          (f := fun u => ‖∑ r : ZMod q, ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r)‖)
        simp only [Finset.card_univ, ZMod.card] at hcs
        have h0 : 0 ≤ ‖∑ u : ZMod q, gLast u *
            ∑ r : ZMod q, ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r)‖ := norm_nonneg _
        nlinarith
      -- Rewrite the RHS sum over u as sum over t of inner (d1+1)-term AP averages
      let g' : ZMod q → Fin (d1 + 1) → ZMod q → ℂ := fun t i y =>
        g i.castSucc y * star (g i.castSucc (y + a i * t))
      have hinner_eq :
          ((∑ u : ZMod q, ‖∑ r : ZMod q, ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r)‖ ^ 2 : ℝ) : ℂ) =
            ∑ t : ZMod q, ∑ u : ZMod q, ∑ r : ZMod q, ∏ i : Fin (d1 + 1), g' t i (u + a i * r) := by
        calc
          ((∑ u : ZMod q, ‖∑ r : ZMod q, ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r)‖ ^ 2 : ℝ) : ℂ)
              = ∑ u : ZMod q,
                  (∑ r : ZMod q, ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r)) *
                  star (∑ r' : ZMod q, ∏ i : Fin (d1 + 1), g i.castSucc (u + a i * r')) := by
                push_cast
                refine Finset.sum_congr rfl (fun u _ => ?_)
                rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                push_cast
                rfl
          _ = ∑ u : ZMod q, ∑ r : ZMod q, ∑ r' : ZMod q,
                ∏ i : Fin (d1 + 1),
                  g i.castSucc (u + a i * r) * star (g i.castSucc (u + a i * r')) := by
                refine Finset.sum_congr rfl (fun u _ => ?_)
                rw [star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun r' _ => ?_)
                rw [star_prod, ← Finset.prod_mul_distrib]
          _ = ∑ u : ZMod q, ∑ r : ZMod q, ∑ t : ZMod q,
                ∏ i : Fin (d1 + 1), g' t i (u + a i * r) := by
                refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun r _ => ?_))
                refine (Fintype.sum_equiv (Equiv.addLeft r) _ _ (fun t => ?_)).symm
                change ∏ i : Fin (d1 + 1), g' t i (u + a i * r) =
                  ∏ i : Fin (d1 + 1),
                    g i.castSucc (u + a i * r) * star (g i.castSucc (u + a i * (r + t)))
                refine Finset.prod_congr rfl (fun i _ => ?_)
                dsimp only [g']
                congr 2
                ring
          _ = ∑ t : ZMod q, ∑ u : ZMod q, ∑ r : ZMod q,
                ∏ i : Fin (d1 + 1), g' t i (u + a i * r) := by
                calc
                  ∑ u : ZMod q, ∑ r : ZMod q, ∑ t : ZMod q,
                      ∏ i : Fin (d1 + 1), g' t i (u + a i * r)
                      = ∑ u : ZMod q, ∑ t : ZMod q, ∑ r : ZMod q,
                          ∏ i : Fin (d1 + 1), g' t i (u + a i * r) :=
                        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
                  _ = ∑ t : ZMod q, ∑ u : ZMod q, ∑ r : ZMod q,
                        ∏ i : Fin (d1 + 1), g' t i (u + a i * r) := Finset.sum_comm
      have hT_sq_le :
          ‖T‖ ^ 2 ≤ (q : ℝ) * ∑ t : ZMod q,
            ‖∑ u : ZMod q, ∑ r : ZMod q, ∏ i : Fin (d1 + 1), g' t i (u + a i * r)‖ := by
        refine le_trans hT_sq (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
        have hre := congrArg Complex.re hinner_eq
        rw [Complex.ofReal_re, Complex.re_sum] at hre
        rw [hre]
        refine Finset.sum_le_sum (fun t _ => ?_)
        exact Complex.re_le_norm _
      -- Raise to the 2^d1 power and apply Jensen + IH
      have hpow_step :
          ‖T‖ ^ (2 ^ (d1 + 1)) ≤
            (q : ℝ) ^ (2 ^ d1) *
              ((q : ℝ) ^ (2 ^ d1 - 1) *
                ∑ t : ZMod q,
                  ‖∑ u : ZMod q, ∑ r : ZMod q, ∏ i : Fin (d1 + 1), g' t i (u + a i * r)‖ ^ (2 ^ d1)) := by
        have hpow_rw : ‖T‖ ^ (2 ^ (d1 + 1)) = (‖T‖ ^ 2) ^ (2 ^ d1) := by
          rw [← pow_mul, mul_comm, ← pow_succ]
        rw [hpow_rw]
        have h1 := pow_le_pow_left₀ (sq_nonneg ‖T‖) hT_sq_le (2 ^ d1)
        rw [mul_pow] at h1
        refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hj := sum_pow_le_card_pow_mul_sum_pow (s := (Finset.univ : Finset (ZMod q)))
          (f := fun t => ‖∑ u : ZMod q, ∑ r : ZMod q, ∏ i : Fin (d1 + 1), g' t i (u + a i * r)‖)
          (fun _ _ => norm_nonneg _) (2 ^ d1) (Nat.one_le_two_pow)
        simpa [ZMod.card] using hj
      have hih_sum :
          ∑ t : ZMod q,
            ‖∑ u : ZMod q, ∑ r : ZMod q, ∏ i : Fin (d1 + 1), g' t i (u + a i * r)‖ ^ (2 ^ d1) ≤
            (q : ℝ) ^ (2 ^ (d1 + 1) - d1 - 1) * (gowersCube (d1 + 1) (g 0)).re := by
        have hcube_sum :
            (gowersCube (d1 + 1) (g 0)).re = ∑ t : ZMod q, (gowersCube d1 (g' t 0)).re := by
          rw [gowersCube_succ, Complex.re_sum]
          refine (Fintype.sum_equiv (Equiv.mulLeft₀ (a 0) ha0_ne) _ _ (fun t => ?_)).symm
          dsimp only [Equiv.mulLeft₀]
          rfl
        rw [hcube_sum, Finset.mul_sum]
        refine Finset.sum_le_sum (fun t _ => ?_)
        refine ih hd1_pos a ha_inj (g' t) (fun i hi y => ?_)
        have hi_cast : i.castSucc ≠ 0 := by
          intro h0
          apply hi
          exact Fin.ext (by simpa using congrArg Fin.val h0)
        dsimp only [g']
        rw [norm_mul, norm_star]
        have h1 := hg i.castSucc hi_cast y
        have h2 := hg i.castSucc hi_cast (y + a i * t)
        exact mul_le_one₀ h1 (norm_nonneg _) h2
      have hcomb := le_trans hpow_step
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hih_sum (by positivity)) (by positivity))
      have hexp_nat :
          2 ^ d1 + (2 ^ d1 - 1) + (2 ^ (d1 + 1) - d1 - 1) = 2 ^ (d1 + 2) - (d1 + 1) - 1 := by
        have h2 : 1 ≤ 2 ^ d1 := Nat.one_le_two_pow
        have h2d : d1 + 1 ≤ 2 ^ (d1 + 1) := by
          have := Nat.lt_two_pow_self (n := d1 + 1)
          omega
        have hpow1 : 2 ^ (d1 + 1) = 2 ^ d1 + 2 ^ d1 := by ring
        have hpow2 : 2 ^ (d1 + 2) = 2 ^ (d1 + 1) + 2 ^ (d1 + 1) := by ring
        omega
      change ‖T‖ ^ (2 ^ (d1 + 1)) ≤
        (q : ℝ) ^ (2 ^ (d1 + 2) - (d1 + 1) - 1) * (gowersCube (d1 + 1) (g 0)).re
      refine le_trans hcomb ?_
      have hmul_eq :
          (q : ℝ) ^ (2 ^ d1) * ((q : ℝ) ^ (2 ^ d1 - 1) *
            ((q : ℝ) ^ (2 ^ (d1 + 1) - d1 - 1) * (gowersCube (d1 + 1) (g 0)).re)) =
          (q : ℝ) ^ (2 ^ (d1 + 2) - (d1 + 1) - 1) * (gowersCube (d1 + 1) (g 0)).re := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hexp_nat]
      exact le_of_eq hmul_eq

private lemma gen_von_neumann {q : ℕ} [Fact q.Prime]
    (d : ℕ) (hd : 1 ≤ d)
    (c : Fin (d + 1) → ZMod q) (hc : Function.Injective c)
    (g : Fin (d + 1) → ZMod q → ℂ)
    (hg : ∀ i : Fin (d + 1), i ≠ 0 → ∀ y, ‖g i y‖ ≤ 1)
    (B : ℝ) (hB : 0 ≤ B)
    (hU : (gowersCube d (g 0)).re ≤ (q : ℝ) ^ (d + 1) * B ^ (2 ^ d)) :
    ‖∑ x : ZMod q, ∑ r : ZMod q, ∏ i : Fin (d + 1), g i (x + c i * r)‖ ≤ (q : ℝ) ^ 2 * B := by
  have h1 := gvn_pow_bound d hd c hc g hg
  have hpow_nat : (2 ^ (d + 1) - d - 1) + (d + 1) = 2 * 2 ^ d := by
    have hle : d + 1 ≤ 2 ^ (d + 1) := by
      have := Nat.lt_two_pow_self (n := d + 1)
      omega
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    omega
  have h2 :
      ‖∑ x : ZMod q, ∑ r : ZMod q, ∏ i : Fin (d + 1), g i (x + c i * r)‖ ^ (2 ^ d) ≤
        ((q : ℝ) ^ 2 * B) ^ (2 ^ d) := by
    calc
      ‖∑ x : ZMod q, ∑ r : ZMod q, ∏ i : Fin (d + 1), g i (x + c i * r)‖ ^ (2 ^ d)
          ≤ (q : ℝ) ^ (2 ^ (d + 1) - d - 1) * (gowersCube d (g 0)).re := h1
      _ ≤ (q : ℝ) ^ (2 ^ (d + 1) - d - 1) * ((q : ℝ) ^ (d + 1) * B ^ (2 ^ d)) :=
            mul_le_mul_of_nonneg_left hU (by positivity)
      _ = ((q : ℝ) ^ 2 * B) ^ (2 ^ d) := by
            rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, hpow_nat]
  exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ d ≠ 0) (by positivity) h2

private lemma ap_phase_bound {q k s : ℕ} [Fact q.Prime]
    (hkq : k < q) (hs2 : 2 ≤ s)
    (G : ZMod q → ℂ) (hG : ∀ y, ‖G y‖ ≤ 1)
    (B : ℝ) (hB : 0 ≤ B)
    (hU : (gowersCube s G).re ≤ (q : ℝ) ^ (s + 1) * B ^ (2 ^ s))
    (J : Finset (Fin k)) (hJne : J.Nonempty) (hJle : J.card ≤ s + 1)
    (ξ η : ZMod q) :
    ‖∑ x : ZMod q, ∑ r : ZMod q,
      eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r)‖ ≤ (q : ℝ) ^ 2 * B := by
  by_cases hcard1 : J.card = 1
  · obtain ⟨j0, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hsum :
        ∑ x : ZMod q, ∑ r : ZMod q,
            eChar q (ξ * x + η * r) * ∏ j ∈ ({j0} : Finset (Fin k)), G (x + (j.val : ZMod q) * r) =
          (∑ y : ZMod q, G y * eChar q (ξ * y)) *
            (∑ r : ZMod q, eChar q ((η - ξ * (j0.val : ZMod q)) * r)) := by
      simp only [Finset.prod_singleton]
      rw [Finset.sum_comm]
      calc
        ∑ r : ZMod q, ∑ x : ZMod q, eChar q (ξ * x + η * r) * G (x + (j0.val : ZMod q) * r)
            = ∑ r : ZMod q, ∑ y : ZMod q,
                (G y * eChar q (ξ * y)) * eChar q ((η - ξ * (j0.val : ZMod q)) * r) := by
              refine Finset.sum_congr rfl (fun r _ => ?_)
              refine Fintype.sum_equiv (Equiv.addRight ((j0.val : ZMod q) * r)) _ _ (fun x => ?_)
              change eChar q (ξ * x + η * r) * G (x + (j0.val : ZMod q) * r) =
                G (x + (j0.val : ZMod q) * r) * eChar q (ξ * (x + (j0.val : ZMod q) * r)) *
                  eChar q ((η - ξ * (j0.val : ZMod q)) * r)
              have he : eChar q (ξ * x + η * r) =
                  eChar q (ξ * (x + (j0.val : ZMod q) * r)) *
                    eChar q ((η - ξ * (j0.val : ZMod q)) * r) := by
                rw [← eChar_add]
                congr 1
                ring
              rw [he]
              ring
        _ = (∑ y : ZMod q, G y * eChar q (ξ * y)) *
              (∑ r : ZMod q, eChar q ((η - ξ * (j0.val : ZMod q)) * r)) := by
              rw [Finset.sum_comm, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun y _ => (Finset.mul_sum _ _ _).symm)
    rw [hsum, sum_eChar]
    split_ifs with h0
    · rw [norm_mul, Complex.norm_natCast]
      have hU1 : (gowersCube 1 (fun y => G y * eChar q (ξ * y))).re ≤
          (q : ℝ) ^ 2 * B ^ 2 := by
        have hUs : (gowersCube s (fun y => G y * eChar q (ξ * y))).re ≤
            (q : ℝ) ^ (s + 1) * B ^ (2 ^ s) := by
          rw [gowersCube_mul_linear s hs2 G ξ]
          exact hU
        simpa using gowersCube_monotone (m := 1) (s := s) le_rfl (by omega)
          (fun y => G y * eChar q (ξ * y)) B hB hUs
      have hcube1 : (gowersCube 1 (fun y => G y * eChar q (ξ * y))).re =
          ‖∑ y : ZMod q, G y * eChar q (ξ * y)‖ ^ 2 := by
        rw [gowersCube_succ_eq_sum_norm_sq 0]
        have htriv :
            ∑ h' : Fin 0 → ZMod q,
                ((‖∑ x : ZMod q, cubeProd 0 (fun y => G y * eChar q (ξ * y)) x h'‖ ^ 2 : ℝ) : ℂ) =
              ((‖∑ x : ZMod q, G x * eChar q (ξ * x)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Fintype.sum_unique]
          congr 3
          refine Finset.sum_congr rfl (fun x _ => ?_)
          unfold cubeProd conjIfOdd
          have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
          simp [hdef]
        rw [htriv, Complex.ofReal_re]
      rw [hcube1] at hU1
      have hnorm : ‖∑ y : ZMod q, G y * eChar q (ξ * y)‖ ≤ (q : ℝ) * B := by
        have h0' : 0 ≤ (q : ℝ) * B := by positivity
        nlinarith [norm_nonneg (∑ y : ZMod q, G y * eChar q (ξ * y))]
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
    · simp only [mul_zero, norm_zero]
      positivity
  · -- Case J.card ≥ 2
    have hcard_ge2 : 2 ≤ J.card := by
      have := hJne.card_pos
      omega
    obtain ⟨d, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J.card ≠ 0)
    have hd1 : 1 ≤ d := by omega
    have hds : d ≤ s := by omega
    let eJ : Fin (d + 1) ≃ {j : Fin k // j ∈ J} :=
      (Fintype.equivFinOfCardEq (by simp [hd_eq])).symm
    let c : Fin (d + 1) → ZMod q := fun i => ((eJ i).1.val : ZMod q)
    have hc_inj : Function.Injective c := by
      intro i₁ i₂ heq
      have hlt1 : (eJ i₁).1.val < q := lt_trans (eJ i₁).1.isLt hkq
      have hlt2 : (eJ i₂).1.val < q := lt_trans (eJ i₂).1.isLt hkq
      have hval : (eJ i₁).1.val = (eJ i₂).1.val := by
        have h1 : (((eJ i₁).1.val : ZMod q)).val = (eJ i₁).1.val := ZMod.val_natCast_of_lt hlt1
        have h2 : (((eJ i₂).1.val : ZMod q)).val = (eJ i₂).1.val := ZMod.val_natCast_of_lt hlt2
        rw [← h1, ← h2]
        exact congrArg ZMod.val heq
      exact eJ.injective (Subtype.ext (Fin.ext hval))
    let i0 : Fin (d + 1) := ⟨0, by omega⟩
    let i1 : Fin (d + 1) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      simp [i0, i1] at this
    have hc01 : c i1 - c i0 ≠ 0 := sub_ne_zero.mpr (fun h => hi01 (hc_inj h.symm))
    let β : ZMod q := (η - ξ * c i0) * (c i1 - c i0)⁻¹
    let α : ZMod q := ξ - β
    have hαβ1 : α + β = ξ := sub_add_cancel ξ β
    have hαβ2 : α * c i0 + β * c i1 = η := by
      dsimp only [α, β]
      have h1 : (ξ - (η - ξ * c i0) * (c i1 - c i0)⁻¹) * c i0 +
          (η - ξ * c i0) * (c i1 - c i0)⁻¹ * c i1 =
          ξ * c i0 + (η - ξ * c i0) * ((c i1 - c i0) * (c i1 - c i0)⁻¹) := by ring
      rw [h1, mul_inv_cancel₀ hc01, mul_one]
      ring
    let g : Fin (d + 1) → ZMod q → ℂ := fun i y =>
      if i = i0 then G y * eChar q (α * y)
      else if i = i1 then G y * eChar q (β * y)
      else G y
    have hprod_eq : ∀ x r : ZMod q,
        eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r) =
          ∏ i : Fin (d + 1), g i (x + c i * r) := by
      intro x r
      have hJprod :
          ∏ j ∈ J, G (x + (j.val : ZMod q) * r) =
            ∏ i : Fin (d + 1), G (x + c i * r) := by
        rw [← Finset.prod_coe_sort J]
        exact (Fintype.prod_equiv eJ _ _ (fun _ => rfl)).symm
      rw [hJprod]
      have hphase :
          eChar q (ξ * x + η * r) =
            ∏ i : Fin (d + 1),
              if i = i0 then eChar q (α * (x + c i * r))
              else if i = i1 then eChar q (β * (x + c i * r))
              else 1 := by
        have hsplit :
            ∏ i : Fin (d + 1),
                (if i = i0 then eChar q (α * (x + c i * r))
                 else if i = i1 then eChar q (β * (x + c i * r))
                 else 1) =
              eChar q (α * (x + c i0 * r)) * eChar q (β * (x + c i1 * r)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
          simp only [↓reduceIte]
          congr 1
          have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase i0) _ hi1_mem]
          simp only [hi01.symm, ↓reduceIte]
          have hrest :
              ∏ i ∈ (Finset.univ.erase i0).erase i1,
                  (if i = i0 then eChar q (α * (x + c i * r))
                   else if i = i1 then eChar q (β * (x + c i * r))
                   else 1) = 1 := by
            refine Finset.prod_eq_one (fun i hi => ?_)
            simp only [Finset.mem_erase] at hi
            simp [hi.1, hi.2.1]
          rw [hrest, mul_one]
        rw [hsplit, ← eChar_add]
        congr 1
        calc
          ξ * x + η * r = (α + β) * x + (α * c i0 + β * c i1) * r := by rw [hαβ1, hαβ2]
          _ = α * (x + c i0 * r) + β * (x + c i1 * r) := by ring
      rw [hphase, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      dsimp only [g]
      split_ifs <;> ring
    have hsum_eq :
        ∑ x : ZMod q, ∑ r : ZMod q,
            eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r) =
          ∑ x : ZMod q, ∑ r : ZMod q, ∏ i : Fin (d + 1), g i (x + c i * r) := by
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun r _ => hprod_eq x r))
    rw [hsum_eq]
    have hg0 : g 0 = fun y => G y * eChar q (α * y) := by
      funext y
      have h0eq : (0 : Fin (d + 1)) = i0 := rfl
      simp [g, h0eq]
    have hUd : (gowersCube d (g 0)).re ≤ (q : ℝ) ^ (d + 1) * B ^ (2 ^ d) := by
      rw [hg0]
      have hUs : (gowersCube s (fun y => G y * eChar q (α * y))).re ≤
          (q : ℝ) ^ (s + 1) * B ^ (2 ^ s) := by
        rw [gowersCube_mul_linear s hs2 G α]
        exact hU
      exact gowersCube_monotone hd1 hds _ B hB hUs
    refine gen_von_neumann d hd1 c hc_inj g ?_ B hB hUd
    intro i _ y
    dsimp only [g]
    split_ifs
    · rw [norm_mul, norm_eChar, mul_one]; exact hG y
    · rw [norm_mul, norm_eChar, mul_one]; exact hG y
    · exact hG y

/- ## Section 4: Smoothed Fejér weights and weighted AP expansion -/

private lemma weighted_ap_subset_bound {q k s : ℕ} [Fact q.Prime]
    (hkq : k < q) (hs2 : 2 ≤ s)
    (KM w G : ZMod q → ℂ) (hG : ∀ y, ‖G y‖ ≤ 1)
    (B : ℝ) (hB : 0 ≤ B)
    (hU : (gowersCube s G).re ≤ (q : ℝ) ^ (s + 1) * B ^ (2 ^ s))
    (J : Finset (Fin k)) (hJne : J.Nonempty) (hJle : J.card ≤ s + 1) :
    ‖∑ x : ZMod q, ∑ r : ZMod q, KM x * w r * ∏ j ∈ J, G (x + (j.val : ZMod q) * r)‖ ≤
      (∑ ξ : ZMod q, ‖dft KM ξ‖) * (∑ η : ZMod q, ‖dft w η‖) * B := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hinv :
      ∑ x : ZMod q, ∑ r : ZMod q, KM x * w r * ∏ j ∈ J, G (x + (j.val : ZMod q) * r) =
        ((q : ℂ) ^ 2)⁻¹ * ∑ ξ : ZMod q, ∑ η : ZMod q,
          dft KM ξ * dft w η *
            ∑ x : ZMod q, ∑ r : ZMod q,
              eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r) := by
    have hstep :
        ∑ x : ZMod q, ∑ r : ZMod q, KM x * w r * ∏ j ∈ J, G (x + (j.val : ZMod q) * r) =
          ∑ x : ZMod q, ∑ r : ZMod q,
            ((q : ℂ) ^ 2)⁻¹ * ∑ ξ : ZMod q, ∑ η : ZMod q,
              dft KM ξ * dft w η *
                (eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r)) := by
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun r _ => ?_))
      rw [← fourier_inversion KM x, ← fourier_inversion w r]
      have hmul :
          ((q : ℂ)⁻¹ * ∑ ξ : ZMod q, dft KM ξ * eChar q (ξ * x)) *
            ((q : ℂ)⁻¹ * ∑ η : ZMod q, dft w η * eChar q (η * r)) *
            ∏ j ∈ J, G (x + (j.val : ZMod q) * r) =
          ((q : ℂ) ^ 2)⁻¹ *
            ((∑ ξ : ZMod q, dft KM ξ * eChar q (ξ * x)) *
              (∑ η : ZMod q, dft w η * eChar q (η * r)) *
              ∏ j ∈ J, G (x + (j.val : ZMod q) * r)) := by
        rw [← inv_pow]
        ring
      rw [hmul]
      congr 1
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun η _ => ?_)
      rw [eChar_add]
      ring
    rw [hstep]
    simp_rw [← Finset.mul_sum]
    congr 1
    calc
      ∑ x : ZMod q, ∑ r : ZMod q, ∑ ξ : ZMod q, ∑ η : ZMod q,
          dft KM ξ * dft w η *
            (eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r))
          = ∑ ξ : ZMod q, ∑ η : ZMod q, ∑ x : ZMod q, ∑ r : ZMod q,
              dft KM ξ * dft w η *
                (eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r)) := by
            calc
              ∑ x : ZMod q, ∑ r : ZMod q, ∑ ξ : ZMod q, ∑ η : ZMod q,
                  dft KM ξ * dft w η *
                    (eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r))
                  = ∑ x : ZMod q, ∑ ξ : ZMod q, ∑ r : ZMod q, ∑ η : ZMod q,
                      dft KM ξ * dft w η *
                        (eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r)) :=
                    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
              _ = ∑ ξ : ZMod q, ∑ x : ZMod q, ∑ r : ZMod q, ∑ η : ZMod q,
                    dft KM ξ * dft w η *
                      (eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r)) :=
                    Finset.sum_comm
              _ = ∑ ξ : ZMod q, ∑ x : ZMod q, ∑ η : ZMod q, ∑ r : ZMod q,
                    dft KM ξ * dft w η *
                      (eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r)) :=
                    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
              _ = ∑ ξ : ZMod q, ∑ η : ZMod q, ∑ x : ZMod q, ∑ r : ZMod q,
                    dft KM ξ * dft w η *
                      (eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r)) :=
                    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ ξ : ZMod q, ∑ η : ZMod q,
            dft KM ξ * dft w η *
              ∑ x : ZMod q, ∑ r : ZMod q,
                eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r) := by
            refine Finset.sum_congr rfl (fun ξ _ => Finset.sum_congr rfl (fun η _ => ?_))
            simp_rw [← Finset.mul_sum]
  rw [hinv, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc
    ((q : ℝ) ^ 2)⁻¹ *
        ‖∑ ξ : ZMod q, ∑ η : ZMod q,
          dft KM ξ * dft w η *
            ∑ x : ZMod q, ∑ r : ZMod q,
              eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r)‖
        ≤ ((q : ℝ) ^ 2)⁻¹ *
          ∑ ξ : ZMod q, ∑ η : ZMod q,
            ‖dft KM ξ * dft w η *
              ∑ x : ZMod q, ∑ r : ZMod q,
                eChar q (ξ * x + η * r) * ∏ j ∈ J, G (x + (j.val : ZMod q) * r)‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ((q : ℝ) ^ 2)⁻¹ *
          ∑ ξ : ZMod q, ∑ η : ZMod q, ‖dft KM ξ‖ * ‖dft w η‖ * ((q : ℝ) ^ 2 * B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum (fun ξ _ => Finset.sum_le_sum (fun η _ => ?_))
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left
            (ap_phase_bound hkq hs2 G hG B hB hU J hJne hJle ξ η) (by positivity)
    _ = (∑ ξ : ZMod q, ‖dft KM ξ‖) * (∑ η : ZMod q, ‖dft w η‖) * B := by
          have hfac :
              ∑ ξ : ZMod q, ∑ η : ZMod q, ‖dft KM ξ‖ * ‖dft w η‖ * ((q : ℝ) ^ 2 * B) =
                (q : ℝ) ^ 2 * ((∑ ξ : ZMod q, ‖dft KM ξ‖) * (∑ η : ZMod q, ‖dft w η‖) * B) := by
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun ξ _ => ?_)
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun η _ => by ring)
          rw [hfac, inv_mul_cancel_left₀ (pow_ne_zero 2 hq0)]

private lemma prod_add_expand {k : ℕ} (a : ℝ) (f : Fin k → ℝ) :
    ∏ j : Fin k, (a + f j) =
      ∑ J : Finset (Fin k), a ^ (k - J.card) * ∏ j ∈ J, f j := by
  have hcomm : ∏ j : Fin k, (a + f j) = ∏ j : Fin k, (f j + a) :=
    Finset.prod_congr rfl (fun j _ => add_comm a (f j))
  rw [hcomm, Finset.prod_add f (fun _ : Fin k => a) Finset.univ]
  have hpow : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by
    ext J
    simp
  rw [hpow]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  have hcompl : (Finset.univ \ J).card = k - J.card := by
    simp [Finset.card_sdiff, Finset.inter_univ]
  rw [Finset.prod_const, hcompl, mul_comm]

private lemma ind_sum_norm_sq {q : ℕ} [NeZero q] (P : ZMod q → Prop) [DecidablePred P] :
    ∑ x : ZMod q, ‖(if P x then (1 : ℂ) else 0)‖ ^ 2 =
      ((Finset.univ.filter P).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h : P x <;> simp [h]

private lemma conv_ind_nonneg_real {q : ℕ} [NeZero q] (P Q : ZMod q → Prop)
    [DecidablePred P] [DecidablePred Q] (x : ZMod q) :
    (conv (fun y => if P y then (1 : ℂ) else 0) (fun y => if Q y then (1 : ℂ) else 0) x).im = 0 ∧
      0 ≤ (conv (fun y => if P y then (1 : ℂ) else 0)
            (fun y => if Q y then (1 : ℂ) else 0) x).re := by
  unfold conv
  rw [Complex.im_sum, Complex.re_sum]
  refine ⟨Finset.sum_eq_zero (fun y _ => ?_), Finset.sum_nonneg (fun y _ => ?_)⟩
  · by_cases h1 : P y <;> by_cases h2 : Q (x - y) <;> simp [h1, h2]
  · by_cases h1 : P y <;> by_cases h2 : Q (x - y) <;> simp [h1, h2]

private lemma conv_ind_sum_re {q : ℕ} [NeZero q] (P Q : ZMod q → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ∑ x : ZMod q,
        (conv (fun y => if P y then (1 : ℂ) else 0)
          (fun y => if Q y then (1 : ℂ) else 0) x).re =
      ((Finset.univ.filter P).card : ℝ) * ((Finset.univ.filter Q).card : ℝ) := by
  unfold conv
  simp_rw [Complex.re_sum]
  rw [Finset.sum_comm]
  calc
    ∑ y : ZMod q, ∑ x : ZMod q,
        ((if P y then (1 : ℂ) else 0) * (if Q (x - y) then (1 : ℂ) else 0)).re
        = ∑ y : ZMod q, ∑ z : ZMod q,
            ((if P y then (1 : ℂ) else 0) * (if Q z then (1 : ℂ) else 0)).re := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
    _ = ∑ y : ZMod q, (if P y then (1 : ℝ) else 0) * ∑ z : ZMod q, (if Q z then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          by_cases h1 : P y <;> by_cases h2 : Q z <;> simp [h1, h2]
    _ = ((Finset.univ.filter P).card : ℝ) * ((Finset.univ.filter Q).card : ℝ) := by
          rw [← Finset.sum_mul, Finset.card_filter, Finset.card_filter]
          simp

private lemma card_filter_Icc_ZMod {q a b : ℕ} [NeZero q] (hb : b < q) :
    (Finset.univ.filter (fun x : ZMod q => a ≤ x.val ∧ x.val ≤ b)).card = b + 1 - a := by
  have himg :
      Finset.univ.filter (fun x : ZMod q => a ≤ x.val ∧ x.val ≤ b) =
        (Finset.Icc a b).image (fun n : ℕ => (n : ZMod q)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hx
      exact ⟨x.val, hx, ZMod.natCast_zmod_val x⟩
    · rintro ⟨n, ⟨hna, hnb⟩, rfl⟩
      have hlt : n < q := lt_of_le_of_lt hnb hb
      rw [ZMod.val_natCast_of_lt hlt]
      exact ⟨hna, hnb⟩
  rw [himg, Finset.card_image_of_injOn, Nat.card_Icc]
  intro n₁ hn₁ n₂ hn₂ heq
  simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
  have h1 : ((n₁ : ZMod q)).val = n₁ := ZMod.val_natCast_of_lt (lt_of_le_of_lt hn₁.2 hb)
  have h2 : ((n₂ : ZMod q)).val = n₂ := ZMod.val_natCast_of_lt (lt_of_le_of_lt hn₂.2 hb)
  rw [← h1, ← h2]
  exact congrArg ZMod.val heq

private lemma conv_ind_support_val {q a₁ b₁ a₂ b₂ : ℕ} [NeZero q]
    (hb : b₁ + b₂ < q) (x : ZMod q)
    (hpos : 0 < (conv (fun y => if a₁ ≤ y.val ∧ y.val ≤ b₁ then (1 : ℂ) else 0)
                      (fun y => if a₂ ≤ y.val ∧ y.val ≤ b₂ then (1 : ℂ) else 0) x).re) :
    a₁ + a₂ ≤ x.val ∧ x.val ≤ b₁ + b₂ := by
  unfold conv at hpos
  rw [Complex.re_sum] at hpos
  have hex : ∃ y : ZMod q,
      0 < ((if a₁ ≤ y.val ∧ y.val ≤ b₁ then (1 : ℂ) else 0) *
            (if a₂ ≤ (x - y).val ∧ (x - y).val ≤ b₂ then (1 : ℂ) else 0)).re := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ y : ZMod q,
        ((if a₁ ≤ y.val ∧ y.val ≤ b₁ then (1 : ℂ) else 0) *
          (if a₂ ≤ (x - y).val ∧ (x - y).val ≤ b₂ then (1 : ℂ) else 0)).re ≤ 0 :=
      Finset.sum_nonpos (fun y _ => hnone y)
    linarith
  obtain ⟨y, hy⟩ := hex
  have h1 : a₁ ≤ y.val ∧ y.val ≤ b₁ := by
    by_contra hc
    simp [hc] at hy
  have h2 : a₂ ≤ (x - y).val ∧ (x - y).val ≤ b₂ := by
    by_contra hc
    simp [hc] at hy
  have hx_eq : x = y + (x - y) := by ring
  have hval : x.val = y.val + (x - y).val := by
    conv_lhs => rw [hx_eq]
    rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Pure arithmetic comparison showing the Fejér error bound is strictly below the main term. -/
private lemma fejer_error_lt_main {q k M A L : ℕ} {μ ε B : ℝ}
    (hk : 3 ≤ k) (h4M : q ≤ 4 * M) (hM_large : 256 * k * 2 ^ k ≤ M)
    (hA_def : A = M / 4) (hL_def : L = M / (4 * k))
    (hμ_ge : (1 : ℝ) / 2 ≤ μ)
    (hε_def : ε = 1 / (4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k))
    (hB_def : B = ε / μ) :
    (2 : ℝ) ^ k * (2 * μ ^ k * ((q : ℝ) * (A : ℝ) * ((q : ℝ) * (L : ℝ)) * B)) <
      μ ^ k * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
  have hμ_pos : 0 < μ := by linarith
  have h2k_ge : 8 ≤ 2 ^ k := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have h256_k : 256 * k * 8 ≤ M := le_trans (Nat.mul_le_mul_left (256 * k) h2k_ge) hM_large
  have hA4 : 4 ≤ A := by
    have : 256 * 3 * 8 ≤ M := by nlinarith
    omega
  have hL4 : 4 ≤ L := by
    rw [hL_def]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hM_le_5A : (M : ℝ) ≤ 5 * (A : ℝ) := by
    have h1 : M < M / 4 * 4 + 4 := Nat.lt_div_mul_add (a := M) (b := 4) (by norm_num)
    have h3 : M ≤ 5 * A := by omega
    exact_mod_cast h3
  have hM_le_5kL : (M : ℝ) ≤ 5 * (k : ℝ) * (L : ℝ) := by
    have h1 : M < M / (4 * k) * (4 * k) + 4 * k := Nat.lt_div_mul_add (a := M) (b := 4 * k) (by omega)
    have hcomm : M / (4 * k) * (4 * k) = 4 * k * L := by rw [hL_def, mul_comm]
    have h3 : M ≤ 5 * k * L := by nlinarith
    exact_mod_cast h3
  have hq_le_4M : (q : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast h4M
  have hq2_le : (q : ℝ) ^ 2 ≤ 400 * (k : ℝ) * (A : ℝ) * (L : ℝ) := by
    have h1 : (q : ℝ) ^ 2 ≤ (4 * (M : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le_4M 2
    have h2 : (M : ℝ) * (M : ℝ) ≤ (5 * (A : ℝ)) * (5 * (k : ℝ) * (L : ℝ)) :=
      mul_le_mul hM_le_5A hM_le_5kL (Nat.cast_nonneg M) (by positivity)
    calc
      (q : ℝ) ^ 2 ≤ (4 * (M : ℝ)) ^ 2 := h1
      _ = 16 * ((M : ℝ) * (M : ℝ)) := by ring
      _ ≤ 16 * ((5 * (A : ℝ)) * (5 * (k : ℝ) * (L : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 400 * (k : ℝ) * (A : ℝ) * (L : ℝ) := by ring
  have hA_rpos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε_small : 4 * (2 : ℝ) ^ k * (q : ℝ) ^ 2 * ε < (A : ℝ) * (L : ℝ) := by
    have hden_pos : (0 : ℝ) < 4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k := by positivity
    rw [hε_def, one_div, mul_inv_lt_iff₀ hden_pos]
    have hnum : 4 * (2 : ℝ) ^ k * (q : ℝ) ^ 2 ≤
        1600 * (k : ℝ) * (2 : ℝ) ^ k * ((A : ℝ) * (L : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hq2_le (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ k)
      linarith [show 4 * (2 : ℝ) ^ k * (400 * (k : ℝ) * (A : ℝ) * (L : ℝ)) =
        1600 * (k : ℝ) * (2 : ℝ) ^ k * ((A : ℝ) * (L : ℝ)) by ring]
    have hk_lt : 1600 * (k : ℝ) < 4096 * ((k + 1 : ℕ) : ℝ) ^ 3 := by
      push_cast
      have hk0 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hsq : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      have hcube : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 3 := by nlinarith
      linarith
    have hstrict :
        1600 * (k : ℝ) * (2 : ℝ) ^ k * ((A : ℝ) * (L : ℝ)) <
          (A : ℝ) * (L : ℝ) * (4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k) := by
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ k * ((A : ℝ) * (L : ℝ)) := by positivity
      have hm := mul_lt_mul_of_pos_right hk_lt hpos2
      linarith [show 1600 * (k : ℝ) * ((2 : ℝ) ^ k * ((A : ℝ) * (L : ℝ))) =
          1600 * (k : ℝ) * (2 : ℝ) ^ k * ((A : ℝ) * (L : ℝ)) by ring,
        show 4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * ((2 : ℝ) ^ k * ((A : ℝ) * (L : ℝ))) =
          (A : ℝ) * (L : ℝ) * (4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k) by ring]
    exact lt_of_le_of_lt hnum hstrict
  have hB_le : B ≤ 2 * ε := by
    rw [hB_def, div_le_iff₀ hμ_pos]
    have hε_nonneg : 0 ≤ ε := by rw [hε_def]; positivity
    nlinarith
  have hstep1 :
      (2 : ℝ) ^ k * (2 * μ ^ k * ((q : ℝ) * (A : ℝ) * ((q : ℝ) * (L : ℝ)) * B)) ≤
        μ ^ k * (A : ℝ) * (L : ℝ) * (4 * (2 : ℝ) ^ k * (q : ℝ) ^ 2 * ε) := by
    have hcoeff_nonneg :
        0 ≤ (2 : ℝ) ^ k * (2 * μ ^ k * ((q : ℝ) * (A : ℝ) * ((q : ℝ) * (L : ℝ)))) := by
      positivity
    calc
      (2 : ℝ) ^ k * (2 * μ ^ k * ((q : ℝ) * (A : ℝ) * ((q : ℝ) * (L : ℝ)) * B))
          = (2 : ℝ) ^ k * (2 * μ ^ k * ((q : ℝ) * (A : ℝ) * ((q : ℝ) * (L : ℝ)))) * B := by ring
      _ ≤ (2 : ℝ) ^ k * (2 * μ ^ k * ((q : ℝ) * (A : ℝ) * ((q : ℝ) * (L : ℝ)))) * (2 * ε) :=
          mul_le_mul_of_nonneg_left hB_le hcoeff_nonneg
      _ = μ ^ k * (A : ℝ) * (L : ℝ) * (4 * (2 : ℝ) ^ k * (q : ℝ) ^ 2 * ε) := by ring
  have hpos_fac : 0 < μ ^ k * (A : ℝ) * (L : ℝ) := by positivity
  have hstep2 :
      μ ^ k * (A : ℝ) * (L : ℝ) * (4 * (2 : ℝ) ^ k * (q : ℝ) ^ 2 * ε) <
        μ ^ k * (A : ℝ) * (L : ℝ) * ((A : ℝ) * (L : ℝ)) :=
    mul_lt_mul_of_pos_left hε_small hpos_fac
  linarith [show μ ^ k * (A : ℝ) * (L : ℝ) * ((A : ℝ) * (L : ℝ)) =
    μ ^ k * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 by ring]

/-- Positivity of the Fejér-weighted monochromatic `k`-AP count under the `U^s` bound. -/
private lemma weighted_ap_sum_pos {q k M s A L : ℕ} [Fact q.Prime]
    (hk : 3 ≤ k) (hkq : k < q) (h4M : q ≤ 4 * M) (hM_large : 256 * k * 2 ^ k ≤ M)
    (hs_def : s = max 2 (if Odd k then k - 2 else k - 1))
    (hA_def : A = M / 4) (hL_def : L = M / (4 * k))
    (δ μ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hμ_def : μ = max δ (1 - δ))
    (hε_def : ε = 1 / (4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k))
    (F : ZMod q → ℝ) (hF_abs : ∀ y : ZMod q, |F y| ≤ μ)
    (hcube_lt : (gowersCube s (fun x : ZMod q => (F x : ℂ))).re <
      (q : ℝ) ^ (s + 1) * ε ^ (2 ^ s))
    (KM w : ZMod q → ℂ)
    (hKM_real : ∀ x : ZMod q, (KM x).im = 0 ∧ 0 ≤ (KM x).re)
    (hw_real : ∀ r : ZMod q, (w r).im = 0 ∧ 0 ≤ (w r).re)
    (hKM_sum : ∑ x : ZMod q, (KM x).re = (A : ℝ) ^ 2)
    (hw_sum : ∑ r : ZMod q, (w r).re = (L : ℝ) ^ 2)
    (hKM_l1 : ∑ ξ : ZMod q, ‖dft KM ξ‖ ≤ (q : ℝ) * (A : ℝ))
    (hw_l1 : ∑ η : ZMod q, ‖dft w η‖ ≤ (q : ℝ) * (L : ℝ)) :
    0 < ∑ x : ZMod q, ∑ r : ZMod q,
      (KM x).re * (w r).re *
        ((∏ j : Fin k, (δ + F (x + (j.val : ZMod q) * r))) +
         (∏ j : Fin k, ((1 - δ) + (-F (x + (j.val : ZMod q) * r))))) := by
  have hs2 : 2 ≤ s := by rw [hs_def]; exact le_max_left _ _
  have h2k_ge : 8 ≤ 2 ^ k := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hμ_ge : (1 : ℝ) / 2 ≤ μ := by
    rw [hμ_def]
    have h1 : δ ≤ max δ (1 - δ) := le_max_left _ _
    have h2 : 1 - δ ≤ max δ (1 - δ) := le_max_right _ _
    linarith
  have hμ_pos : 0 < μ := by linarith
  have hδ_le_μ : δ ≤ μ := by rw [hμ_def]; exact le_max_left _ _
  have h1δ_le_μ : 1 - δ ≤ μ := by rw [hμ_def]; exact le_max_right _ _
  let G : ZMod q → ℂ := fun y => ((F y / μ : ℝ) : ℂ)
  have hG_norm : ∀ y : ZMod q, ‖G y‖ ≤ 1 := by
    intro y
    dsimp only [G]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hμ_pos, div_le_one hμ_pos]
    exact hF_abs y
  set B : ℝ := ε / μ with hB_def
  have hB_nonneg : 0 ≤ B := by
    rw [hB_def, hε_def]
    positivity
  have hU_G : (gowersCube s G).re ≤ (q : ℝ) ^ (s + 1) * B ^ (2 ^ s) := by
    have hG_smul : G = fun y => ((μ⁻¹ : ℝ) : ℂ) * (F y : ℂ) := by
      funext y
      dsimp only [G]
      rw [div_eq_inv_mul]
      push_cast
      rfl
    rw [hG_smul, gowersCube_smul_real]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [inv_pow, hB_def, div_pow, div_eq_inv_mul]
    have hle := le_of_lt hcube_lt
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (pow_nonneg (le_of_lt hμ_pos) (2 ^ s)))
    linarith [show ((μ ^ 2 ^ s)⁻¹ * ((q : ℝ) ^ (s + 1) * ε ^ 2 ^ s)) =
      (q : ℝ) ^ (s + 1) * ((μ ^ 2 ^ s)⁻¹ * ε ^ 2 ^ s) by ring]
  let coeff : Finset (Fin k) → ℝ := fun J =>
    δ ^ (k - J.card) + (-1 : ℝ) ^ J.card * (1 - δ) ^ (k - J.card)
  have hS_expand :
      (∑ x : ZMod q, ∑ r : ZMod q,
        (KM x).re * (w r).re *
          ((∏ j : Fin k, (δ + F (x + (j.val : ZMod q) * r))) +
           (∏ j : Fin k, ((1 - δ) + (-F (x + (j.val : ZMod q) * r)))))) =
        ∑ J : Finset (Fin k),
          coeff J * μ ^ J.card *
            (∑ x : ZMod q, ∑ r : ZMod q,
              (KM x).re * (w r).re * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ)) := by
    have hpt : ∀ x r : ZMod q,
        (KM x).re * (w r).re *
          ((∏ j : Fin k, (δ + F (x + (j.val : ZMod q) * r))) +
           (∏ j : Fin k, ((1 - δ) + (-F (x + (j.val : ZMod q) * r))))) =
        ∑ J : Finset (Fin k),
          coeff J * μ ^ J.card *
            ((KM x).re * (w r).re * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ)) := by
      intro x r
      rw [prod_add_expand δ, prod_add_expand (1 - δ), ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      have hneg : ∏ j ∈ J, (-F (x + (j.val : ZMod q) * r)) =
          (-1 : ℝ) ^ J.card * ∏ j ∈ J, F (x + (j.val : ZMod q) * r) := by
        simp [Finset.prod_neg]
      have hdiv : μ ^ J.card * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ) =
          ∏ j ∈ J, F (x + (j.val : ZMod q) * r) := by
        rw [Finset.prod_div_distrib, Finset.prod_const,
          mul_div_cancel₀ _ (pow_ne_zero J.card (ne_of_gt hμ_pos))]
      rw [hneg]
      dsimp only [coeff]
      calc
        (KM x).re * (w r).re *
            (δ ^ (k - J.card) * ∏ j ∈ J, F (x + (j.val : ZMod q) * r) +
              (1 - δ) ^ (k - J.card) * ((-1 : ℝ) ^ J.card * ∏ j ∈ J, F (x + (j.val : ZMod q) * r)))
            = (δ ^ (k - J.card) + (-1 : ℝ) ^ J.card * (1 - δ) ^ (k - J.card)) *
                ((KM x).re * (w r).re * ∏ j ∈ J, F (x + (j.val : ZMod q) * r)) := by ring
        _ = (δ ^ (k - J.card) + (-1 : ℝ) ^ J.card * (1 - δ) ^ (k - J.card)) *
              ((KM x).re * (w r).re *
                (μ ^ J.card * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ))) := by rw [hdiv]
        _ = (δ ^ (k - J.card) + (-1 : ℝ) ^ J.card * (1 - δ) ^ (k - J.card)) * μ ^ J.card *
              ((KM x).re * (w r).re * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ)) := by ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hswap2 :
        ∑ r : ZMod q, ∑ x : ZMod q, ∑ J : Finset (Fin k),
            coeff J * μ ^ J.card *
              ((KM x).re * (w r).re * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ)) =
          ∑ J : Finset (Fin k), ∑ x : ZMod q, ∑ r : ZMod q,
            coeff J * μ ^ J.card *
              ((KM x).re * (w r).re * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ)) := by
      calc
        ∑ r : ZMod q, ∑ x : ZMod q, ∑ J : Finset (Fin k),
            coeff J * μ ^ J.card *
              ((KM x).re * (w r).re * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ))
            = ∑ r : ZMod q, ∑ J : Finset (Fin k), ∑ x : ZMod q,
                coeff J * μ ^ J.card *
                  ((KM x).re * (w r).re * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ)) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ J : Finset (Fin k), ∑ r : ZMod q, ∑ x : ZMod q,
              coeff J * μ ^ J.card *
                ((KM x).re * (w r).re * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ)) :=
              Finset.sum_comm
        _ = ∑ J : Finset (Fin k), ∑ x : ZMod q, ∑ r : ZMod q,
              coeff J * μ ^ J.card *
                ((KM x).re * (w r).re * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ)) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hswap2]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    simp_rw [← Finset.mul_sum]
  rw [hS_expand, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
  have hmain_eq :
      coeff ∅ * μ ^ (∅ : Finset (Fin k)).card *
          (∑ x : ZMod q, ∑ r : ZMod q,
            (KM x).re * (w r).re * ∏ j ∈ (∅ : Finset (Fin k)), (F (x + (j.val : ZMod q) * r) / μ)) =
        (δ ^ k + (1 - δ) ^ k) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
    simp only [coeff, Finset.card_empty, Nat.sub_zero, pow_zero, one_mul, mul_one, Finset.prod_empty]
    have hprod_sum :
        ∑ x : ZMod q, ∑ r : ZMod q, (KM x).re * (w r).re = (A : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
      calc
        ∑ x : ZMod q, ∑ r : ZMod q, (KM x).re * (w r).re
            = (∑ x : ZMod q, (KM x).re) * (∑ r : ZMod q, (w r).re) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
        _ = (A : ℝ) ^ 2 * (L : ℝ) ^ 2 := by rw [hKM_sum, hw_sum]
    rw [hprod_sum]
    ring
  rw [hmain_eq]
  have hterm_bound : ∀ J ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
      |coeff J * μ ^ J.card *
        (∑ x : ZMod q, ∑ r : ZMod q,
          (KM x).re * (w r).re * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ))| ≤
        2 * μ ^ k * ((q : ℝ) * (A : ℝ) * ((q : ℝ) * (L : ℝ)) * B) := by
    intro J hJ
    have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
    have hJle_k : J.card ≤ k := by simpa using Finset.card_le_univ J
    by_cases hJle : J.card ≤ s + 1
    · have hcoeff : |coeff J| * μ ^ J.card ≤ 2 * μ ^ k := by
        dsimp only [coeff]
        have htri : |δ ^ (k - J.card) + (-1 : ℝ) ^ J.card * (1 - δ) ^ (k - J.card)| ≤
            δ ^ (k - J.card) + (1 - δ) ^ (k - J.card) := by
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hδ0 _),
            abs_of_nonneg (pow_nonneg (show 0 ≤ 1 - δ by linarith) _),
            abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have h1 : δ ^ (k - J.card) ≤ μ ^ (k - J.card) := pow_le_pow_left₀ hδ0 hδ_le_μ _
        have h2 : (1 - δ) ^ (k - J.card) ≤ μ ^ (k - J.card) :=
          pow_le_pow_left₀ (by linarith) h1δ_le_μ _
        have hmul : (δ ^ (k - J.card) + (1 - δ) ^ (k - J.card)) * μ ^ J.card ≤ 2 * μ ^ k := by
          calc
            (δ ^ (k - J.card) + (1 - δ) ^ (k - J.card)) * μ ^ J.card
                ≤ (μ ^ (k - J.card) + μ ^ (k - J.card)) * μ ^ J.card :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 2 * (μ ^ (k - J.card) * μ ^ J.card) := by ring
            _ = 2 * μ ^ k := by rw [← pow_add, Nat.sub_add_cancel hJle_k]
        exact le_trans (mul_le_mul_of_nonneg_right htri (by positivity)) hmul
      have hreal_eq :
          ((∑ x : ZMod q, ∑ r : ZMod q,
              (KM x).re * (w r).re * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ) : ℝ) : ℂ) =
            ∑ x : ZMod q, ∑ r : ZMod q,
              KM x * w r * ∏ j ∈ J, G (x + (j.val : ZMod q) * r) := by
        push_cast
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun r _ => ?_))
        have hx : ((KM x).re : ℂ) = KM x := Complex.ext rfl (by simp [(hKM_real x).1])
        have hr : ((w r).re : ℂ) = w r := Complex.ext rfl (by simp [(hw_real r).1])
        rw [hx, hr]
        congr 1
        refine Finset.prod_congr rfl (fun j _ => ?_)
        dsimp only [G]
        push_cast
        rfl
      have hsum_abs :
          |∑ x : ZMod q, ∑ r : ZMod q,
              (KM x).re * (w r).re * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ)| ≤
            (q : ℝ) * (A : ℝ) * ((q : ℝ) * (L : ℝ)) * B := by
        have hnorm_eq :
            |∑ x : ZMod q, ∑ r : ZMod q,
                (KM x).re * (w r).re * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ)| =
              ‖∑ x : ZMod q, ∑ r : ZMod q,
                KM x * w r * ∏ j ∈ J, G (x + (j.val : ZMod q) * r)‖ := by
          rw [← hreal_eq, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm_eq]
        refine le_trans (weighted_ap_subset_bound hkq hs2 KM w G hG_norm B hB_nonneg hU_G J hJne hJle) ?_
        have h2 : 0 ≤ ∑ η : ZMod q, ‖dft w η‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hKM_l1 hw_l1 h2 (by positivity)) hB_nonneg
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hμ_pos) _)]
      exact mul_le_mul hcoeff hsum_abs (abs_nonneg _) (by positivity)
    · have hodd : Odd k := by
        by_contra hev
        have hs_eq : s = k - 1 := by
          rw [hs_def, if_neg hev]
          omega
        omega
      have hJk : J.card = k := by
        have hs_eq : s = max 2 (k - 2) := by rw [hs_def, if_pos hodd]
        omega
      have hcoeff0 : coeff J = 0 := by
        dsimp only [coeff]
        rw [hJk, Nat.sub_self, pow_zero, pow_zero, mul_one, Odd.neg_one_pow hodd]
        ring
      rw [hcoeff0, zero_mul, zero_mul, abs_zero]
      positivity
  have hmain : μ ^ k * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤
      (δ ^ k + (1 - δ) ^ k) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
    have hμk : μ ^ k ≤ δ ^ k + (1 - δ) ^ k := by
      rcases le_total δ (1 - δ) with hle | hle
      · have hμeq : μ = 1 - δ := by rw [hμ_def]; exact max_eq_right hle
        rw [hμeq]
        linarith [pow_nonneg hδ0 k]
      · have hμeq : μ = δ := by rw [hμ_def]; exact max_eq_left hle
        rw [hμeq]
        linarith [pow_nonneg (by linarith : 0 ≤ 1 - δ) k]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμk (sq_nonneg _)) (sq_nonneg _)
  have herr_abs :
      |∑ J ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
          coeff J * μ ^ J.card *
            (∑ x : ZMod q, ∑ r : ZMod q,
              (KM x).re * (w r).re * ∏ j ∈ J, (F (x + (j.val : ZMod q) * r) / μ))| ≤
        (2 : ℝ) ^ k * (2 * μ ^ k * ((q : ℝ) * (A : ℝ) * ((q : ℝ) * (L : ℝ)) * B)) := by
    calc
      |∑ J ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅, _|
          ≤ ∑ J ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
              |coeff J * μ ^ J.card * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _J ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
            2 * μ ^ k * ((q : ℝ) * (A : ℝ) * ((q : ℝ) * (L : ℝ)) * B) :=
          Finset.sum_le_sum hterm_bound
      _ = (((Finset.univ : Finset (Finset (Fin k))).erase ∅).card : ℝ) *
            (2 * μ ^ k * ((q : ℝ) * (A : ℝ) * ((q : ℝ) * (L : ℝ)) * B)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ k * (2 * μ ^ k * ((q : ℝ) * (A : ℝ) * ((q : ℝ) * (L : ℝ)) * B)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard_le : ((Finset.univ : Finset (Finset (Fin k))).erase ∅).card ≤ 2 ^ k := by
            have h1 := Finset.card_erase_le (s := (Finset.univ : Finset (Finset (Fin k)))) (a := ∅)
            simp only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h1
            exact h1
          exact_mod_cast hcard_le
  have herr_lt_main := fejer_error_lt_main hk h4M hM_large hA_def hL_def hμ_ge hε_def hB_def
  have herr_neg := neg_le_of_abs_le herr_abs
  linarith

private noncomputable def fejerKM (q A : ℕ) [NeZero q] : ZMod q → ℂ :=
  conv (fun y => if 1 ≤ y.val ∧ y.val ≤ A then (1 : ℂ) else 0)
       (fun y => if 0 ≤ y.val ∧ y.val ≤ A - 1 then (1 : ℂ) else 0)

private noncomputable def fejerW (q L : ℕ) [NeZero q] : ZMod q → ℂ :=
  conv (fun y => if 1 ≤ y.val ∧ y.val ≤ L then (1 : ℂ) else 0)
       (fun y => if 1 ≤ y.val ∧ y.val ≤ L then (1 : ℂ) else 0)

private lemma fejerKM_props {q A : ℕ} [NeZero q] (hA : 1 ≤ A) (hAq : A < q) :
    (∀ x, (fejerKM q A x).im = 0 ∧ 0 ≤ (fejerKM q A x).re) ∧
    (∑ x : ZMod q, (fejerKM q A x).re = (A : ℝ) ^ 2) ∧
    (∑ ξ : ZMod q, ‖dft (fejerKM q A) ξ‖ ≤ (q : ℝ) * (A : ℝ)) := by
  refine ⟨fun x => by unfold fejerKM; exact conv_ind_nonneg_real _ _ x, ?_, ?_⟩
  · unfold fejerKM
    rw [conv_ind_sum_re, card_filter_Icc_ZMod hAq, card_filter_Icc_ZMod (by omega)]
    have h1 : A + 1 - 1 = A := by omega
    have h2 : A - 1 + 1 - 0 = A := by omega
    rw [h1, h2, sq]
  · unfold fejerKM
    have hle := l1_dft_conv_le
      (fun y : ZMod q => if 1 ≤ y.val ∧ y.val ≤ A then (1 : ℂ) else 0)
      (fun y : ZMod q => if 0 ≤ y.val ∧ y.val ≤ A - 1 then (1 : ℂ) else 0)
    rw [ind_sum_norm_sq, ind_sum_norm_sq,
      card_filter_Icc_ZMod hAq, card_filter_Icc_ZMod (by omega)] at hle
    have h1 : A + 1 - 1 = A := by omega
    have h2 : A - 1 + 1 - 0 = A := by omega
    rw [h1, h2, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg A)] at hle
    exact hle

private lemma fejerW_props {q L : ℕ} [NeZero q] (hL : 1 ≤ L) (hLq : L < q) :
    (∀ r, (fejerW q L r).im = 0 ∧ 0 ≤ (fejerW q L r).re) ∧
    (∑ r : ZMod q, (fejerW q L r).re = (L : ℝ) ^ 2) ∧
    (∑ η : ZMod q, ‖dft (fejerW q L) η‖ ≤ (q : ℝ) * (L : ℝ)) := by
  refine ⟨fun r => by unfold fejerW; exact conv_ind_nonneg_real _ _ r, ?_, ?_⟩
  · unfold fejerW
    rw [conv_ind_sum_re, card_filter_Icc_ZMod hLq]
    have h1 : L + 1 - 1 = L := by omega
    rw [h1, sq]
  · unfold fejerW
    have hle := l1_dft_conv_le
      (fun y : ZMod q => if 1 ≤ y.val ∧ y.val ≤ L then (1 : ℂ) else 0)
      (fun y : ZMod q => if 1 ≤ y.val ∧ y.val ≤ L then (1 : ℂ) else 0)
    rw [ind_sum_norm_sq, card_filter_Icc_ZMod hLq] at hle
    have h1 : L + 1 - 1 = L := by omega
    rw [h1, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg L)] at hle
    exact hle

private lemma extract_mono_ap {q k M A L : ℕ} [NeZero q]
    (hk : 3 ≤ k) (h2M : 2 * M < q)
    (hA_def : A = M / 4) (hL_def : L = M / (4 * k))
    (hA_pos : 1 ≤ A) (hL_pos : 1 ≤ L)
    (χ : ℕ → Fin 2) (δ : ℝ)
    (F : ZMod q → ℝ)
    (hF_def : ∀ y : ZMod q, F y =
      if 1 ≤ y.val ∧ y.val ≤ M then (if χ y.val = 0 then 1 else 0) - δ else 0)
    (hS_pos : 0 < ∑ x : ZMod q, ∑ r : ZMod q,
      (fejerKM q A x).re * (fejerW q L r).re *
        ((∏ j : Fin k, (δ + F (x + (j.val : ZMod q) * r))) +
         (∏ j : Fin k, ((1 - δ) + (-F (x + (j.val : ZMod q) * r)))))) :
    ∃ b r : ℕ, 0 < r ∧ ∀ j < k,
      (1 ≤ b + j * r ∧ b + j * r ≤ M) ∧ χ (b + j * r) = χ b := by
  have h2A_lt : 2 * A < q := by omega
  have h4kL : 4 * k * L ≤ M := by rw [hL_def]; exact Nat.mul_div_le M (4 * k)
  have h2L_lt : 2 * L < q := by
    have : 2 * L ≤ M := by nlinarith
    omega
  have hKM_nonneg : ∀ x, 0 ≤ (fejerKM q A x).re := fun x => by
    unfold fejerKM; exact (conv_ind_nonneg_real _ _ x).2
  have hw_nonneg : ∀ r, 0 ≤ (fejerW q L r).re := fun r => by
    unfold fejerW; exact (conv_ind_nonneg_real _ _ r).2
  have hex : ∃ x r : ZMod q,
      0 < (fejerKM q A x).re * (fejerW q L r).re *
        ((∏ j : Fin k, (δ + F (x + (j.val : ZMod q) * r))) +
         (∏ j : Fin k, ((1 - δ) + (-F (x + (j.val : ZMod q) * r))))) := by
    by_contra hnone
    push Not at hnone
    have hle :
        ∑ x : ZMod q, ∑ r : ZMod q,
          (fejerKM q A x).re * (fejerW q L r).re *
            ((∏ j : Fin k, (δ + F (x + (j.val : ZMod q) * r))) +
             (∏ j : Fin k, ((1 - δ) + (-F (x + (j.val : ZMod q) * r))))) ≤ 0 :=
      Finset.sum_nonpos (fun x _ => Finset.sum_nonpos (fun r _ => hnone x r))
    linarith
  obtain ⟨x, r, hpos⟩ := hex
  have hKM_pos : 0 < (fejerKM q A x).re := by
    by_contra hle
    have h0 : (fejerKM q A x).re = 0 := le_antisymm (not_lt.mp hle) (hKM_nonneg x)
    simp [h0] at hpos
  have hw_pos : 0 < (fejerW q L r).re := by
    by_contra hle
    have h0 : (fejerW q L r).re = 0 := le_antisymm (not_lt.mp hle) (hw_nonneg r)
    simp [h0] at hpos
  have hx_b : 1 + 0 ≤ x.val ∧ x.val ≤ A + (A - 1) := by
    unfold fejerKM at hKM_pos
    exact conv_ind_support_val (a₁ := 1) (b₁ := A) (a₂ := 0) (b₂ := A - 1) (by omega) x hKM_pos
  have hr_b : 1 + 1 ≤ r.val ∧ r.val ≤ L + L := by
    unfold fejerW at hw_pos
    exact conv_ind_support_val (a₁ := 1) (b₁ := L) (a₂ := 1) (b₂ := L) (by omega) r hw_pos
  have hrange : ∀ j < k, (1 ≤ x.val + j * r.val ∧ x.val + j * r.val ≤ M) ∧
      (x + (j : ZMod q) * r).val = x.val + j * r.val := by
    intro j hj
    have hjr : j * r.val ≤ (k - 1) * (2 * L) := Nat.mul_le_mul (by omega) (by omega)
    have h2kL : (k - 1) * (2 * L) ≤ 2 * k * L := by
      have : k - 1 ≤ k := Nat.sub_le k 1
      nlinarith
    have h4A : 4 * A ≤ M := by omega
    have h4kL_eq : 2 * (2 * k * L) = 4 * k * L := by ring
    have h2A_2kL : 2 * A + 2 * k * L ≤ M := by omega
    have hsum_le : x.val + j * r.val ≤ M := by omega
    have hsum_lt : x.val + j * r.val < q := by omega
    refine ⟨⟨by omega, hsum_le⟩, ?_⟩
    have hcast : x + (j : ZMod q) * r = ((x.val + j * r.val : ℕ) : ZMod q) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast_of_lt hsum_lt]
  have hsum_prod_pos :
      0 < (∏ j : Fin k, (δ + F (x + (j.val : ZMod q) * r))) +
          (∏ j : Fin k, ((1 - δ) + (-F (x + (j.val : ZMod q) * r)))) := by
    have hmw : 0 < (fejerKM q A x).re * (fejerW q L r).re := mul_pos hKM_pos hw_pos
    nlinarith
  have hF_in : ∀ j : Fin k,
      δ + F (x + (j.val : ZMod q) * r) = (if χ (x.val + j.val * r.val) = 0 then 1 else 0) ∧
      (1 - δ) + (-F (x + (j.val : ZMod q) * r)) =
        (if χ (x.val + j.val * r.val) = 1 then 1 else 0) := by
    intro j
    obtain ⟨hmem, hval⟩ := hrange j.val j.isLt
    rw [hF_def, hval, if_pos hmem]
    match hχ : χ (x.val + j.val * r.val) with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
  have hmono :
      (∀ j : Fin k, χ (x.val + j.val * r.val) = 0) ∨
      (∀ j : Fin k, χ (x.val + j.val * r.val) = 1) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨j0, hj0⟩, ⟨j1, hj1⟩⟩ := hnot
    have hp0 : ∏ j : Fin k, (δ + F (x + (j.val : ZMod q) * r)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
      rw [(hF_in j0).1, if_neg hj0]
    have hp1 : ∏ j : Fin k, ((1 - δ) + (-F (x + (j.val : ZMod q) * r))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j1) ?_
      rw [(hF_in j1).2, if_neg hj1]
    linarith
  refine ⟨x.val, r.val, by omega, fun j hj => ?_⟩
  refine ⟨(hrange j hj).1, ?_⟩
  rcases hmono with h0 | h1
  · have ha := h0 ⟨j, hj⟩
    have hb := h0 ⟨0, by omega⟩
    simp only [zero_mul, add_zero] at hb
    rw [ha, hb]
  · have ha := h1 ⟨j, hj⟩
    have hb := h1 ⟨0, by omega⟩
    simp only [zero_mul, add_zero] at hb
    rw [ha, hb]

private lemma gowersCube_real_eq {P s : ℕ} (F : Fin (P + 1) → ℝ) :
    (gowersCube (q := P + 1) s (fun x : ZMod (P + 1) => (F x : ℂ))).re =
      ∑ x : Fin (P + 1), ∑ h : Fin s → Fin (P + 1),
        ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j) := by
  unfold gowersCube cubeProd
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have hprod :
      ∏ J : Finset (Fin s), conjIfOdd J.card ((F (x + ∑ j ∈ J, h j) : ℝ) : ℂ) =
        ((∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl (fun J _ => ?_)
    unfold conjIfOdd
    by_cases he : Even J.card <;> simp [he]
  rw [hprod, Complex.ofReal_re]
  refine Finset.prod_congr rfl (fun J _ => ?_)
  congr 1

end OMA.P_Erdos138_R2_H1

open scoped BigOperators Classical
open Finset
open OMA.P_Erdos138_R2_H1

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R2.H1 := by
  intro k M P hk hprime h2M h4M hP χ δ hδ0 hδ1 hcube
  have : Fact (P + 1).Prime := ⟨hprime⟩
  set s : ℕ := max 2 (if Odd k then k - 2 else k - 1) with hs_def
  set ε : ℝ := 1 / (4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k) with hε_def
  set μ : ℝ := max δ (1 - δ) with hμ_def
  set A : ℕ := M / 4 with hA_def
  set L : ℕ := M / (4 * k) with hL_def
  have h2k_ge : 8 ≤ 2 ^ k := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hM_large : 256 * k * 2 ^ k ≤ M := by nlinarith
  have hkq : k < P + 1 := by
    have : k ≤ k * 2 ^ k := Nat.le_mul_of_pos_right k (by positivity)
    nlinarith
  have h256k : 256 * k * 8 ≤ M := le_trans (Nat.mul_le_mul_left (256 * k) h2k_ge) hM_large
  have hA_pos : 1 ≤ A := by
    have : 256 * 3 * 8 ≤ M := by nlinarith
    omega
  have hL_pos : 1 ≤ L := by
    rw [hL_def]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hAq : A < P + 1 := by omega
  have hLq : L < P + 1 := by
    have h4kL : 4 * k * L ≤ M := Nat.mul_div_le M (4 * k)
    have : L ≤ M := by nlinarith
    omega
  let F : ZMod (P + 1) → ℝ := fun x =>
    if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 1 else 0) - δ else 0
  have hcube_lt : (gowersCube s (fun x : ZMod (P + 1) => (F x : ℂ))).re <
      ((P + 1 : ℕ) : ℝ) ^ (s + 1) * ε ^ (2 ^ s) := by
    rw [gowersCube_real_eq F]
    exact hcube
  have hF_abs : ∀ y : ZMod (P + 1), |F y| ≤ μ := by
    intro y
    have h1 : δ ≤ μ := le_max_left _ _
    have h2 : 1 - δ ≤ μ := le_max_right _ _
    have hμ0 : 0 ≤ μ := by linarith
    dsimp only [F]
    split_ifs
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · simp [hμ0]
  obtain ⟨hKM_real, hKM_sum, hKM_l1⟩ := fejerKM_props (q := P + 1) hA_pos hAq
  obtain ⟨hw_real, hw_sum, hw_l1⟩ := fejerW_props (q := P + 1) hL_pos hLq
  have hS_pos := weighted_ap_sum_pos (q := P + 1) hk hkq h4M hM_large hs_def hA_def hL_def
    δ μ ε hδ0 hδ1 hμ_def hε_def F hF_abs hcube_lt
    (fejerKM (P + 1) A) (fejerW (P + 1) L) hKM_real hw_real hKM_sum hw_sum hKM_l1 hw_l1
  exact extract_mono_ap hk h2M hA_def hL_def hA_pos hL_pos χ δ F (fun _ => rfl) hS_pos
