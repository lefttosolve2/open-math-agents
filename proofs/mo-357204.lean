import OMAStatements.S_mo_357204

/-!
# Proof of `OMA.S_mo_357204.main`

We prove the complete large-order asymptotics of $J_\nu(z)$ and $H_\nu^{(1)}(z)$ along rays
$\nu = r e^{i\theta}$ ($0 < \theta < \pi$, $\theta \neq \pi/2$) for fixed real $z > 0$:
1. Using `Complex.Gamma_add_one` and $|w + 1 + j| \ge |\operatorname{Im} w|$, every term of the
   $J_w(z)$ series after $m = 0$ is bounded by the tail of $\exp((z/2)^2 / |\operatorname{Im} w|)$,
   yielding $J_w(z) / ((z/2)^w / \Gamma(w+1)) \to 1$ as $|\operatorname{Im} w| \to \infty$.
2. For $\operatorname{Re} s \ge 1$, combining the integral lower bound on $\Gamma(\operatorname{Re} s)$
   over $[\operatorname{Re} s, \operatorname{Re} s + 1]$ with Euler's limit `Complex.GammaSeq_tendsto_Gamma`
   and a telescoping bound on $\sum_{j \ge 0} (\operatorname{Re} s + j)^{-2}$ yields an explicit
   lower bound on $\|\Gamma(s)\|$ of growth $\exp(\operatorname{Re} s \log \operatorname{Re} s - O(|s|))$.
3. Applying (2) to $\nu$ when $0 < \theta < \pi/2$ shows $|(z/2)^{-\nu} \Gamma(\nu)| \to \infty$
   while $J_\nu(z) \to 0$, refuting $H_\nu^{(1)}(z) \sim 2 J_\nu(z)$ on $(0, \pi/2)$ (and hence on
   $(\pi/3, \pi/2)$). Applying (2) to $1 - \nu$ and Euler's reflection formula when
   $\pi/2 < \theta < \pi$ gives $|\Gamma(\nu)| \le \exp(-r|\cos\theta|\log r + O(r))$, proving
   $H_\nu^{(1)}(z) \sim 2 J_\nu(z) \sim 2 (z/2)^\nu / \Gamma(\nu+1)$ on $(\pi/2, \pi)$.
-/

namespace OMA.P_mo_357204

open OMA.S_mo_357204
open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-! ### Part 1: Elementary real Gamma and Euler GammaSeq lower bounds -/

/-- For `σ ≥ 1`, `Real.Gamma σ ≥ Real.exp ((σ - 1) * Real.log σ - (σ + 1))`. -/
lemma real_Gamma_lower_bound {σ : ℝ} (hσ : 1 ≤ σ) :
    Real.exp ((σ - 1) * Real.log σ - (σ + 1)) ≤ Real.Gamma σ := by
  have hσ_pos : 0 < σ := by linarith
  rw [Real.Gamma_eq_integral hσ_pos]
  have hsub : Set.Icc σ (σ + 1) ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hσ_pos hx.1
  have hconv : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (σ - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent hσ_pos
  have hmono1 :
      ∫ x in Set.Icc σ (σ + 1), Real.exp (-x) * x ^ (σ - 1) ≤
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (σ - 1) := by
    refine setIntegral_mono_set hconv ?_ (Eventually.of_forall hsub)
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hx) _)
  have hconst_le :
      ∫ x in Set.Icc σ (σ + 1), (Real.exp (-(σ + 1)) * σ ^ (σ - 1)) ≤
        ∫ x in Set.Icc σ (σ + 1), Real.exp (-x) * x ^ (σ - 1) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hconv.mono_set hsub) measurableSet_Icc fun x hx => ?_
    have hexp : Real.exp (-(σ + 1)) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (by linarith [hx.2])
    have hrpow : σ ^ (σ - 1) ≤ x ^ (σ - 1) :=
      Real.rpow_le_rpow hσ_pos.le hx.1 (by linarith)
    exact mul_le_mul hexp hrpow (Real.rpow_nonneg hσ_pos.le _) (Real.exp_pos _).le
  have hconst_val :
      (∫ _x in Set.Icc σ (σ + 1), (Real.exp (-(σ + 1)) * σ ^ (σ - 1))) =
        Real.exp ((σ - 1) * Real.log σ - (σ + 1)) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    simp only [add_sub_cancel_left, one_mul]
    rw [Real.rpow_def_of_pos hσ_pos, ← Real.exp_add]
    congr 1
    ring
  linarith [hconst_val, hconst_le, hmono1]

/-- Finite sum bound `∑ j ∈ Finset.range (n + 1), 1 / (σ + j)^2 ≤ 1 / σ^2 + 1 / σ` for `σ > 0`. -/
lemma sum_inv_sq_le {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (1 / (σ + (j : ℝ)) ^ 2) ≤ 1 / σ ^ 2 + 1 / σ := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, add_zero]
  have htail :
      ∑ j ∈ Finset.range n, (1 / (σ + ((j + 1 : ℕ) : ℝ)) ^ 2) ≤ 1 / σ := by
    have hle :
        ∑ j ∈ Finset.range n, (1 / (σ + ((j + 1 : ℕ) : ℝ)) ^ 2) ≤
          ∑ j ∈ Finset.range n, (1 / (σ + (j : ℝ)) - 1 / (σ + ((j + 1 : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj0 : 0 < σ + (j : ℝ) := by positivity
      have hcast : σ + ((j + 1 : ℕ) : ℝ) = σ + (j : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hdiff :
          1 / (σ + (j : ℝ)) - 1 / (σ + (j : ℝ) + 1) =
            1 / ((σ + (j : ℝ)) * (σ + (j : ℝ) + 1)) := by
        field_simp
        ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    have htel :
        ∑ j ∈ Finset.range n, (1 / (σ + (j : ℝ)) - 1 / (σ + ((j + 1 : ℕ) : ℝ))) =
          1 / σ - 1 / (σ + (n : ℝ)) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        Finset.sum_range_sub' (fun k : ℕ => 1 / (σ + (k : ℝ))) n
    have hpos_n : 0 ≤ 1 / (σ + (n : ℝ)) := by positivity
    linarith [hle, htel, hpos_n]
  linarith

/-- Lower bound on `‖Complex.Gamma s‖` in terms of `Real.Gamma s.re` for `s.re > 0`. -/
lemma norm_Gamma_ge_exp_mul_real_Gamma {s : ℂ} (hs : 0 < s.re) :
    Real.exp (-(s.im ^ 2 / 2) * (1 / s.re ^ 2 + 1 / s.re)) * Real.Gamma s.re ≤
      ‖Complex.Gamma s‖ := by
  set σ : ℝ := s.re
  set t : ℝ := s.im
  set C : ℝ := Real.exp (-(t ^ 2 / 2) * (1 / σ ^ 2 + 1 / σ))
  have hseq :
      ∀ n : ℕ, 1 ≤ n →
        C * ‖Complex.GammaSeq (σ : ℂ) n‖ ≤ ‖Complex.GammaSeq s n‖ := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow_norm : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ σ :=
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos s
    have hpow_norm_re : ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ σ :=
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos (σ : ℂ)
    have hfac_ne : ∀ j : ℕ, s + (j : ℂ) ≠ 0 := by
      intro j h0
      have hre := congrArg Complex.re h0
      simp only [add_re, natCast_re, zero_re] at hre
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hprod_re :
        ‖∏ j ∈ Finset.range (n + 1), ((σ : ℂ) + (j : ℂ))‖ =
          ∏ j ∈ Finset.range (n + 1), (σ + (j : ℝ)) := by
      rw [norm_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hsum_pos : 0 ≤ σ + (j : ℝ) := by linarith [hs, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      rw [show (σ : ℂ) + (j : ℂ) = ((σ + (j : ℝ) : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_of_nonneg hsum_pos]
    have hprod_s :
        ‖∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))‖ =
          ∏ j ∈ Finset.range (n + 1), ‖s + (j : ℂ)‖ := norm_prod _ _
    have hprod_pos_re : 0 < ∏ j ∈ Finset.range (n + 1), (σ + (j : ℝ)) := by
      refine Finset.prod_pos fun j _ => ?_
      linarith [hs, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hprod_pos_s : 0 < ∏ j ∈ Finset.range (n + 1), ‖s + (j : ℂ)‖ := by
      refine Finset.prod_pos fun j _ => norm_pos_iff.mpr (hfac_ne j)
    have hfactor :
        ∀ j ∈ Finset.range (n + 1),
          Real.exp (-(t ^ 2 / 2) * (1 / (σ + (j : ℝ)) ^ 2)) * ‖s + (j : ℂ)‖ ≤
            σ + (j : ℝ) := by
      intro j _
      have hσj : 0 < σ + (j : ℝ) := by linarith [hs, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have hnorm_sq : ‖s + (j : ℂ)‖ ^ 2 = (σ + (j : ℝ)) ^ 2 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply, σ, t]
        ring
      have hexp_le : ‖s + (j : ℂ)‖ ≤
          (σ + (j : ℝ)) * Real.exp ((t ^ 2 / 2) * (1 / (σ + (j : ℝ)) ^ 2)) := by
        have h1 : 1 + t ^ 2 / (σ + (j : ℝ)) ^ 2 ≤ Real.exp (t ^ 2 / (σ + (j : ℝ)) ^ 2) := by
          linarith [Real.add_one_le_exp (t ^ 2 / (σ + (j : ℝ)) ^ 2)]
        have h2 : (σ + (j : ℝ)) ^ 2 + t ^ 2 ≤
            ((σ + (j : ℝ)) * Real.exp ((t ^ 2 / 2) * (1 / (σ + (j : ℝ)) ^ 2))) ^ 2 := by
          have hmul :
              ((σ + (j : ℝ)) * Real.exp ((t ^ 2 / 2) * (1 / (σ + (j : ℝ)) ^ 2))) ^ 2 =
                (σ + (j : ℝ)) ^ 2 * Real.exp (t ^ 2 / (σ + (j : ℝ)) ^ 2) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            congr 2
            field_simp
            ring
          rw [hmul]
          calc
            (σ + (j : ℝ)) ^ 2 + t ^ 2 = (σ + (j : ℝ)) ^ 2 * (1 + t ^ 2 / (σ + (j : ℝ)) ^ 2) := by
              field_simp
            _ ≤ (σ + (j : ℝ)) ^ 2 * Real.exp (t ^ 2 / (σ + (j : ℝ)) ^ 2) := by
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
        rw [← hnorm_sq] at h2
        exact le_of_sq_le_sq h2 (by positivity)
      calc
        Real.exp (-(t ^ 2 / 2) * (1 / (σ + (j : ℝ)) ^ 2)) * ‖s + (j : ℂ)‖
            ≤ Real.exp (-(t ^ 2 / 2) * (1 / (σ + (j : ℝ)) ^ 2)) *
                ((σ + (j : ℝ)) * Real.exp ((t ^ 2 / 2) * (1 / (σ + (j : ℝ)) ^ 2))) := by
              exact mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
        _ = (σ + (j : ℝ)) *
              (Real.exp (-(t ^ 2 / 2) * (1 / (σ + (j : ℝ)) ^ 2)) *
                Real.exp ((t ^ 2 / 2) * (1 / (σ + (j : ℝ)) ^ 2))) := by ring
        _ = σ + (j : ℝ) := by
              rw [← Real.exp_add]
              simp
    have hprod_bound :
        Real.exp (-(t ^ 2 / 2) * ∑ j ∈ Finset.range (n + 1), (1 / (σ + (j : ℝ)) ^ 2)) *
            ∏ j ∈ Finset.range (n + 1), ‖s + (j : ℂ)‖ ≤
          ∏ j ∈ Finset.range (n + 1), (σ + (j : ℝ)) := by
      have hsum_exp :
          ∏ j ∈ Finset.range (n + 1),
              Real.exp (-(t ^ 2 / 2) * (1 / (σ + (j : ℝ)) ^ 2)) =
            Real.exp (-(t ^ 2 / 2) * ∑ j ∈ Finset.range (n + 1), (1 / (σ + (j : ℝ)) ^ 2)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
      rw [← hsum_exp, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun j _ => by positivity) hfactor
    have hC_le :
        C ≤ Real.exp (-(t ^ 2 / 2) * ∑ j ∈ Finset.range (n + 1), (1 / (σ + (j : ℝ)) ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have hsum := sum_inv_sq_le hs n
      nlinarith [sq_nonneg t]
    have hprod_C :
        C * ∏ j ∈ Finset.range (n + 1), ‖s + (j : ℂ)‖ ≤
          ∏ j ∈ Finset.range (n + 1), (σ + (j : ℝ)) := by
      calc
        C * ∏ j ∈ Finset.range (n + 1), ‖s + (j : ℂ)‖
            ≤ Real.exp (-(t ^ 2 / 2) * ∑ j ∈ Finset.range (n + 1), (1 / (σ + (j : ℝ)) ^ 2)) *
                ∏ j ∈ Finset.range (n + 1), ‖s + (j : ℂ)‖ := by
              exact mul_le_mul_of_nonneg_right hC_le hprod_pos_s.le
        _ ≤ ∏ j ∈ Finset.range (n + 1), (σ + (j : ℝ)) := hprod_bound
    have hGs :
        ‖Complex.GammaSeq s n‖ =
          ((n : ℝ) ^ σ * (n.factorial : ℝ)) / ∏ j ∈ Finset.range (n + 1), ‖s + (j : ℂ)‖ := by
      rw [Complex.GammaSeq, norm_div, norm_mul, hpow_norm, Complex.norm_natCast, hprod_s]
    have hGre :
        ‖Complex.GammaSeq (σ : ℂ) n‖ =
          ((n : ℝ) ^ σ * (n.factorial : ℝ)) / ∏ j ∈ Finset.range (n + 1), (σ + (j : ℝ)) := by
      rw [Complex.GammaSeq, norm_div, norm_mul, hpow_norm_re, Complex.norm_natCast, hprod_re]
    rw [hGs, hGre]
    have hnum_nn : 0 ≤ (n : ℝ) ^ σ * (n.factorial : ℝ) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hprod_pos_re hprod_pos_s]
    calc
      (C * ((n : ℝ) ^ σ * (n.factorial : ℝ))) * ∏ j ∈ Finset.range (n + 1), ‖s + (j : ℂ)‖
          = ((n : ℝ) ^ σ * (n.factorial : ℝ)) * (C * ∏ j ∈ Finset.range (n + 1), ‖s + (j : ℂ)‖) := by
            ring
      _ ≤ ((n : ℝ) ^ σ * (n.factorial : ℝ)) * ∏ j ∈ Finset.range (n + 1), (σ + (j : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hprod_C hnum_nn
  have ht1 :
      Tendsto (fun n => C * ‖Complex.GammaSeq (σ : ℂ) n‖) atTop (𝓝 (C * ‖Complex.Gamma (σ : ℂ)‖)) :=
    (Complex.GammaSeq_tendsto_Gamma (σ : ℂ)).norm.const_mul C
  have ht2 : Tendsto (fun n => ‖Complex.GammaSeq s n‖) atTop (𝓝 ‖Complex.Gamma s‖) :=
    (Complex.GammaSeq_tendsto_Gamma s).norm
  have hlim : C * ‖Complex.Gamma (σ : ℂ)‖ ≤ ‖Complex.Gamma s‖ :=
    le_of_tendsto_of_tendsto ht1 ht2 (eventually_atTop.mpr ⟨1, hseq⟩)
  rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hs).le] at hlim
  exact hlim

/-- Combined lower bound on `‖Complex.Gamma s‖` when `1 ≤ s.re`. -/
lemma norm_Gamma_lower_bound {s : ℂ} (hs : 1 ≤ s.re) :
    Real.exp ((s.re - 1) * Real.log s.re - (s.re + 1) -
        (s.im ^ 2 / 2) * (1 / s.re ^ 2 + 1 / s.re)) ≤ ‖Complex.Gamma s‖ := by
  have hs_pos : 0 < s.re := by linarith
  have h1 := norm_Gamma_ge_exp_mul_real_Gamma hs_pos
  have h2 := real_Gamma_lower_bound hs
  calc
    Real.exp ((s.re - 1) * Real.log s.re - (s.re + 1) -
        (s.im ^ 2 / 2) * (1 / s.re ^ 2 + 1 / s.re))
        = Real.exp (-(s.im ^ 2 / 2) * (1 / s.re ^ 2 + 1 / s.re)) *
            Real.exp ((s.re - 1) * Real.log s.re - (s.re + 1)) := by
          rw [← Real.exp_add]
          congr 1
          ring
    _ ≤ Real.exp (-(s.im ^ 2 / 2) * (1 / s.re ^ 2 + 1 / s.re)) * Real.Gamma s.re := by
          exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ ≤ ‖Complex.Gamma s‖ := h1

/-! ### Part 2: Series asymptotic for `besselJ` -/

lemma im_ne_zero_add_nat {w : ℂ} (hw : w.im ≠ 0) (m : ℕ) : w + (m : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [add_im, natCast_im, add_zero, zero_im] at this
  exact hw this

lemma gamma_ne_zero_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) : Complex.Gamma w ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m h => ?_
  have := congrArg Complex.im h
  simp only [neg_im, natCast_im, neg_zero] at this
  exact hw this

lemma gamma_add_one_add_nat {w : ℂ} (hw : w.im ≠ 0) (m : ℕ) :
    Complex.Gamma (w + (m : ℂ) + 1) =
      (∏ j ∈ Finset.range m, (w + 1 + (j : ℂ))) * Complex.Gamma (w + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcast : w + ((m + 1 : ℕ) : ℂ) + 1 = (w + (m : ℂ) + 1) + 1 := by push_cast; ring
    have hne : w + (m : ℂ) + 1 ≠ 0 := by
      have him : (w + 1).im ≠ 0 := by simpa using hw
      simpa [add_assoc, add_comm (m : ℂ) 1] using im_ne_zero_add_nat him m
    rw [hcast, Complex.Gamma_add_one _ hne, ih, Finset.prod_range_succ]
    ring

def besselLead (w : ℂ) (z : ℝ) : ℂ :=
  ((z : ℂ) / 2) ^ w / Complex.Gamma (w + 1)

def besselRatioTerm (w : ℂ) (z : ℝ) (m : ℕ) : ℂ :=
  ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
    (((z : ℂ) / 2) ^ (2 * m) / ∏ j ∈ Finset.range m, (w + 1 + (j : ℂ)))

lemma besselLead_ne_zero {w : ℂ} (hw : w.im ≠ 0) {z : ℝ} (hz : 0 < z) :
    besselLead w z ≠ 0 := by
  have hz2 : (z : ℂ) / 2 ≠ 0 := by
    have : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
    exact div_ne_zero this two_ne_zero
  have hcp : ((z : ℂ) / 2) ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz2)
  have hg : Complex.Gamma (w + 1) ≠ 0 :=
    gamma_ne_zero_of_im_ne_zero (by simpa using hw)
  exact div_ne_zero hcp hg

lemma norm_besselRatioTerm_le {w : ℂ} (hw : w.im ≠ 0) {z : ℝ} (hz : 0 < z) (m : ℕ) :
    ‖besselRatioTerm w z m‖ ≤ ((z / 2) ^ 2 / |w.im|) ^ m / (m.factorial : ℝ) := by
  have him_pos : 0 < |w.im| := abs_pos.mpr hw
  have hprod_ge : |w.im| ^ m ≤ ‖∏ j ∈ Finset.range m, (w + 1 + (j : ℂ))‖ := by
    rw [norm_prod]
    calc
      |w.im| ^ m = ∏ _j ∈ Finset.range m, |w.im| := by simp
      _ ≤ ∏ j ∈ Finset.range m, ‖w + 1 + (j : ℂ)‖ := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg w.im) fun j _ => ?_
        simpa using Complex.abs_im_le_norm (w + 1 + (j : ℂ))
  have hprod_pos : 0 < |w.im| ^ m := pow_pos him_pos m
  have hpow2 : ‖((z : ℂ) / 2) ^ (2 * m)‖ = ((z / 2) ^ 2) ^ m := by
    rw [norm_pow, show (z : ℂ) / 2 = (((z / 2 : ℝ) : ℂ)) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_mul]
  rw [besselRatioTerm, norm_mul, norm_div, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast, hpow2]
  have hdiv : ((z / 2) ^ 2) ^ m / ‖∏ j ∈ Finset.range m, (w + 1 + (j : ℂ))‖ ≤
      ((z / 2) ^ 2) ^ m / |w.im| ^ m := by
    exact div_le_div_of_nonneg_left (by positivity) hprod_pos hprod_ge
  calc
    1 / (m.factorial : ℝ) * (((z / 2) ^ 2) ^ m / ‖∏ j ∈ Finset.range m, (w + 1 + (j : ℂ))‖)
        ≤ 1 / (m.factorial : ℝ) * (((z / 2) ^ 2) ^ m / |w.im| ^ m) := by
          exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = ((z / 2) ^ 2 / |w.im|) ^ m / (m.factorial : ℝ) := by
          rw [div_pow]; ring

lemma besselJ_div_lead_sub_one_norm_le {w : ℂ} (hw : w.im ≠ 0) {z : ℝ} (hz : 0 < z) :
    ‖besselJ w z / besselLead w z - 1‖ ≤ Real.exp ((z / 2) ^ 2 / |w.im|) - 1 := by
  set a : ℝ := (z / 2) ^ 2 / |w.im|
  have hsum_bound : Summable (fun m : ℕ => a ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial a
  have hsum_ratio : Summable (besselRatioTerm w z) :=
    hsum_bound.of_norm_bounded (norm_besselRatioTerm_le hw hz)
  have hz2 : (z : ℂ) / 2 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne') two_ne_zero
  have hterm :
      ∀ m : ℕ,
        ((-1 : ℂ) ^ m / ((m.factorial : ℂ) * Complex.Gamma (w + m + 1))) *
            ((z : ℂ) / 2) ^ (w + 2 * m) =
          besselLead w z * besselRatioTerm w z m := by
    intro m
    have hg : Complex.Gamma (w + 1) ≠ 0 :=
      gamma_ne_zero_of_im_ne_zero (by simpa using hw)
    have hprod_ne : ∏ j ∈ Finset.range m, (w + 1 + (j : ℂ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      have him : (w + 1).im ≠ 0 := by simpa using hw
      simpa [add_assoc] using im_ne_zero_add_nat him j
    have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [gamma_add_one_add_nat hw m]
    have hcp : ((z : ℂ) / 2) ^ (w + 2 * (m : ℂ)) =
        ((z : ℂ) / 2) ^ w * ((z : ℂ) / 2) ^ (2 * m) := by
      rw [Complex.cpow_add _ _ hz2, show (2 : ℂ) * (m : ℂ) = ((2 * m : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_natCast]
    rw [hcp, besselLead, besselRatioTerm]
    field_simp
  have hbessel_eq : besselJ w z = besselLead w z * ∑' m : ℕ, besselRatioTerm w z m := by
    rw [besselJ]
    simp_rw [hterm]
    exact tsum_mul_left
  have hlead_ne : besselLead w z ≠ 0 := besselLead_ne_zero hw hz
  have hdiv_eq : besselJ w z / besselLead w z - 1 = (∑' m : ℕ, besselRatioTerm w z m) - 1 := by
    rw [hbessel_eq, mul_div_cancel_left₀ _ hlead_ne]
  have hsplit := hsum_ratio.tsum_eq_zero_add
  have h0 : besselRatioTerm w z 0 = 1 := by simp [besselRatioTerm]
  have hsub_eq : besselJ w z / besselLead w z - 1 = ∑' m : ℕ, besselRatioTerm w z (m + 1) := by
    rw [hdiv_eq, hsplit, h0]
    ring
  rw [hsub_eq]
  have hsum_shift : Summable (fun m : ℕ => besselRatioTerm w z (m + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_ratio
  have hbound_shift : Summable (fun m : ℕ => a ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr hsum_bound
  have hnorm_tsum :
      ‖∑' m : ℕ, besselRatioTerm w z (m + 1)‖ ≤
        ∑' m : ℕ, a ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    calc
      ‖∑' m : ℕ, besselRatioTerm w z (m + 1)‖
          ≤ ∑' m : ℕ, ‖besselRatioTerm w z (m + 1)‖ := norm_tsum_le_tsum_norm hsum_shift.norm
      _ ≤ ∑' m : ℕ, a ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          exact hsum_shift.norm.tsum_le_tsum
            (fun m => norm_besselRatioTerm_le hw hz (m + 1)) hbound_shift
  have hexp_eq : ∑' m : ℕ, a ^ m / (m.factorial : ℝ) = Real.exp a := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hexp_shift :
      ∑' m : ℕ, a ^ (m + 1) / ((m + 1).factorial : ℝ) = Real.exp a - 1 := by
    have hs := hsum_bound.tsum_eq_zero_add
    rw [hexp_eq] at hs
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hs
    linarith
  linarith [hnorm_tsum, hexp_shift]

lemma besselJ_div_lead_tendsto_one
    {w : ℝ → ℂ} (hw_im : ∀ᶠ r in atTop, (w r).im ≠ 0)
    (hw_top : Tendsto (fun r => |(w r).im|) atTop atTop)
    {z : ℝ} (hz : 0 < z) :
    Tendsto (fun r => besselJ (w r) z / besselLead (w r) z) atTop (nhds 1) := by
  have hdiv_zero : Tendsto (fun r => (z / 2) ^ 2 / |(w r).im|) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hw_top
  have hexp_zero : Tendsto (fun r => Real.exp ((z / 2) ^ 2 / |(w r).im|) - 1) atTop (nhds 0) := by
    have h := (Real.continuous_exp.tendsto 0).comp hdiv_zero
    simpa using h.sub_const 1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_ hexp_zero
  filter_upwards [hw_im] with r hr
  exact besselJ_div_lead_sub_one_norm_le hr hz

/-! ### Part 3: Ray order properties and sector Gamma bounds -/

lemma rayOrder_re (r θ : ℝ) : (rayOrder r θ).re = r * Real.cos θ := by
  rw [rayOrder, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add, add_re, mul_re,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]

lemma rayOrder_im (r θ : ℝ) : (rayOrder r θ).im = r * Real.sin θ := by
  rw [rayOrder, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add, add_im, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one]

lemma norm_rayOrder {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖rayOrder r θ‖ = r := by
  rw [rayOrder, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    show Complex.I * (θ : ℂ) = ((θ : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma rayOrder_im_ne_zero {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (rayOrder r θ).im ≠ 0 := by
  rw [rayOrder_im]
  exact mul_ne_zero hr.ne' (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'

lemma tendsto_rayOrder_im {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    Tendsto (fun r : ℝ => |(rayOrder r θ).im|) atTop atTop := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have h1 : Tendsto (fun r : ℝ => r * Real.sin θ) atTop atTop :=
    tendsto_id.atTop_mul_const hsin
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [rayOrder_im, abs_of_nonneg (mul_nonneg hr hsin.le)]

/-- Helper: `r * (c * log r - A) - B → ∞` when `c > 0`. -/
lemma tendsto_r_mul_log_sub {c A B : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => r * (c * Real.log r - A) - B) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have ht := Real.tendsto_log_atTop.const_mul_atTop hc
  rw [Filter.tendsto_atTop_atTop] at ht
  obtain ⟨R₁, hR₁⟩ := ht (A + 1)
  refine ⟨max R₁ (max 1 (M + B)), fun r hr => ?_⟩
  have h1 : 1 ≤ c * Real.log r - A := by
    linarith [hR₁ r (le_trans (le_max_left _ _) hr)]
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr)
  have hMB : M + B ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr)
  nlinarith

/-- Helper: `exp (-(r * (c * log r - A) - B)) → 0` when `c > 0`. -/
lemma tendsto_exp_neg_r_mul_log_sub {c A B : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => Real.exp (-(r * (c * Real.log r - A) - B))) atTop (nhds 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_r_mul_log_sub hc)

/-- For `0 < θ < π/2`, `‖(z/2)^(-rayOrder r θ) * Γ(rayOrder r θ)‖ → ∞`. -/
lemma tendsto_cpow_neg_mul_Gamma_atTop {z θ : ℝ} (hz : 0 < z)
    (hθ0 : 0 < θ) (hθhalf : θ < Real.pi / 2) :
    Tendsto
      (fun r : ℝ => ‖((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)‖)
      atTop atTop := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθhalf⟩
  set A : ℝ :=
    Real.cos θ * (|Real.log (Real.cos θ)| + 1 + |Real.log (z / 2)|) +
      Real.sin θ ^ 2 / (2 * Real.cos θ) + 1
  set B : ℝ := 1 + |Real.log (Real.cos θ)| + Real.sin θ ^ 2 / (2 * Real.cos θ ^ 2)
  have hbound :
      ∀ᶠ r in atTop,
        Real.exp (r * (Real.cos θ * Real.log r - A) - B) ≤
          ‖((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)‖ := by
    filter_upwards [eventually_ge_atTop (max (1 / Real.cos θ) 1)] with r hr
    have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
    have hr_cos : 1 ≤ r * Real.cos θ := by
      have := le_trans (le_max_left _ _) hr
      rwa [div_le_iff₀ hcos] at this
    have hr_pos : 0 < r := by linarith
    have hσ_eq : (rayOrder r θ).re = r * Real.cos θ := rayOrder_re r θ
    have ht_eq : (rayOrder r θ).im = r * Real.sin θ := rayOrder_im r θ
    have hΓ := norm_Gamma_lower_bound (by rw [hσ_eq]; exact hr_cos)
    rw [hσ_eq, ht_eq] at hΓ
    have hcpow :
        ‖((z : ℂ) / 2) ^ (-(rayOrder r θ))‖ =
          Real.exp (-(r * Real.cos θ) * Real.log (z / 2)) := by
      rw [show (z : ℂ) / 2 = (((z / 2 : ℝ) : ℂ)) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, hσ_eq,
        Real.rpow_def_of_pos (by positivity)]
      congr 1; ring
    rw [norm_mul, hcpow]
    have hlog_prod : Real.log (r * Real.cos θ) = Real.log r + Real.log (Real.cos θ) :=
      Real.log_mul hr_pos.ne' hcos.ne'
    have hlog_le_r : Real.log r ≤ r := by linarith [Real.log_le_sub_one_of_pos hr_pos]
    have h_abs_c1 : -|Real.log (Real.cos θ)| ≤ Real.log (Real.cos θ) := neg_abs_le _
    have h_abs_c2 : -Real.log (Real.cos θ) ≤ |Real.log (Real.cos θ)| := neg_le_abs _
    have h_quad1 :
        (r * Real.sin θ) ^ 2 / 2 * (1 / (r * Real.cos θ) ^ 2) =
          Real.sin θ ^ 2 / (2 * Real.cos θ ^ 2) := by
      field_simp
    have h_quad2 :
        (r * Real.sin θ) ^ 2 / 2 * (1 / (r * Real.cos θ)) =
          r * (Real.sin θ ^ 2 / (2 * Real.cos θ)) := by
      field_simp
    have hexp_ineq :
        r * (Real.cos θ * Real.log r - A) - B ≤
          -(r * Real.cos θ) * Real.log (z / 2) +
            ((r * Real.cos θ - 1) * Real.log (r * Real.cos θ) - (r * Real.cos θ + 1) -
              ((r * Real.sin θ) ^ 2 / 2) * (1 / (r * Real.cos θ) ^ 2 + 1 / (r * Real.cos θ))) := by
      rw [hlog_prod]
      have hsum :
          ((r * Real.sin θ) ^ 2 / 2) * (1 / (r * Real.cos θ) ^ 2 + 1 / (r * Real.cos θ)) =
            Real.sin θ ^ 2 / (2 * Real.cos θ ^ 2) + r * (Real.sin θ ^ 2 / (2 * Real.cos θ)) := by
        rw [mul_add, h_quad1, h_quad2]
      rw [hsum]
      have hexpand :
          -(r * Real.cos θ) * Real.log (z / 2) +
              ((r * Real.cos θ - 1) * (Real.log r + Real.log (Real.cos θ)) - (r * Real.cos θ + 1) -
                (Real.sin θ ^ 2 / (2 * Real.cos θ ^ 2) + r * (Real.sin θ ^ 2 / (2 * Real.cos θ)))) =
            r * Real.cos θ * Real.log r + r * Real.cos θ * Real.log (Real.cos θ) -
              r * Real.cos θ - r * Real.cos θ * Real.log (z / 2) -
              r * (Real.sin θ ^ 2 / (2 * Real.cos θ)) - Real.log r - Real.log (Real.cos θ) -
              1 - Real.sin θ ^ 2 / (2 * Real.cos θ ^ 2) := by
        ring
      rw [hexpand]
      have hrc : 0 ≤ r * Real.cos θ := by positivity
      have h1 : -(r * Real.cos θ) * |Real.log (Real.cos θ)| ≤
          r * Real.cos θ * Real.log (Real.cos θ) := by nlinarith
      have h2 : -(r * Real.cos θ) * |Real.log (z / 2)| ≤
          -(r * Real.cos θ) * Real.log (z / 2) := by nlinarith [le_abs_self (Real.log (z / 2))]
      have h3 : -r ≤ -Real.log r := by linarith
      have h4 : -|Real.log (Real.cos θ)| ≤ -Real.log (Real.cos θ) := by
        linarith [le_abs_self (Real.log (Real.cos θ))]
      dsimp only [A, B]
      linarith
    calc
      Real.exp (r * (Real.cos θ * Real.log r - A) - B)
          ≤ Real.exp (-(r * Real.cos θ) * Real.log (z / 2) +
              ((r * Real.cos θ - 1) * Real.log (r * Real.cos θ) - (r * Real.cos θ + 1) -
                ((r * Real.sin θ) ^ 2 / 2) * (1 / (r * Real.cos θ) ^ 2 + 1 / (r * Real.cos θ)))) :=
            Real.exp_le_exp.mpr hexp_ineq
      _ = Real.exp (-(r * Real.cos θ) * Real.log (z / 2)) *
            Real.exp ((r * Real.cos θ - 1) * Real.log (r * Real.cos θ) - (r * Real.cos θ + 1) -
              ((r * Real.sin θ) ^ 2 / 2) * (1 / (r * Real.cos θ) ^ 2 + 1 / (r * Real.cos θ))) :=
            Real.exp_add _ _
      _ ≤ Real.exp (-(r * Real.cos θ) * Real.log (z / 2)) * ‖Complex.Gamma (rayOrder r θ)‖ := by
            exact mul_le_mul_of_nonneg_left hΓ (Real.exp_pos _).le
  exact tendsto_atTop_mono' atTop hbound
    (Real.tendsto_exp_atTop.comp (tendsto_r_mul_log_sub hcos))

/-- Lower bound `|Real.sinh w.im| ≤ ‖Complex.sin w‖` for all `w : ℂ`. -/
lemma abs_sinh_im_le_norm_sin (w : ℂ) : |Real.sinh w.im| ≤ ‖Complex.sin w‖ := by
  have hsq : |Real.sinh w.im| ^ 2 ≤ ‖Complex.sin w‖ ^ 2 := by
    rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (Complex.sin w).re = Real.sin w.re * Real.cosh w.im := by
      rw [Complex.sin_eq]
      simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sinh, add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
    have him : (Complex.sin w).im = Real.cos w.re * Real.sinh w.im := by
      rw [Complex.sin_eq]
      simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sinh, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
    rw [hre, him]
    have hcosh : Real.sinh w.im ^ 2 ≤ Real.cosh w.im ^ 2 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq w.im]
    calc
      Real.sinh w.im ^ 2 = (Real.sin w.re ^ 2 + Real.cos w.re ^ 2) * Real.sinh w.im ^ 2 := by
        rw [Real.sin_sq_add_cos_sq, one_mul]
      _ = Real.sin w.re ^ 2 * Real.sinh w.im ^ 2 + Real.cos w.re ^ 2 * Real.sinh w.im ^ 2 := by
        ring
      _ ≤ Real.sin w.re ^ 2 * Real.cosh w.im ^ 2 + Real.cos w.re ^ 2 * Real.sinh w.im ^ 2 := by
        gcongr
      _ = Real.sin w.re * Real.cosh w.im * (Real.sin w.re * Real.cosh w.im) +
            Real.cos w.re * Real.sinh w.im * (Real.cos w.re * Real.sinh w.im) := by
        ring
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- For `1 ≤ y`, `1 / 2 ≤ Real.sinh y`. -/
lemma one_half_le_sinh_of_one_le {y : ℝ} (hy : 1 ≤ y) : (1 / 2 : ℝ) ≤ Real.sinh y := by
  rw [Real.sinh_eq]
  have h1 : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

/-- For `π/2 < θ < π`, `‖rayOrder r θ * ((z/2)^(-rayOrder r θ) * Γ(rayOrder r θ))^2‖ → 0`. -/
lemma tendsto_ray_mul_cpow_neg_Gamma_sq_zero {z θ : ℝ} (hz : 0 < z)
    (hθhalf : Real.pi / 2 < θ) (hθπ : θ < Real.pi) :
    Tendsto
      (fun r : ℝ =>
        ‖rayOrder r θ * (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2‖)
      atTop (nhds 0) := by
  have hcos_neg : 0 < -Real.cos θ := by
    have h1 := Real.cos_pos_of_mem_Ioo (x := Real.pi - θ) ⟨by linarith, by linarith⟩
    rw [Real.cos_pi_sub] at h1
    exact h1
  set c : ℝ := -Real.cos θ
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθπ
  set A₁ : ℝ := c * (|Real.log c| + 1 + |Real.log (z / 2)|) + Real.sin θ ^ 2 / (2 * c)
  set B₁ : ℝ := 2 + Real.sin θ ^ 2 / (2 * c ^ 2)
  set A : ℝ := 2 * A₁ + 1
  set B : ℝ := 2 * B₁
  have hbound :
      ∀ᶠ r in atTop,
        ‖rayOrder r θ * (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2‖ ≤
          (2 * Real.pi) ^ 2 * Real.exp (-(r * (2 * c * Real.log r - A) - B)) := by
    filter_upwards
      [eventually_ge_atTop (max (max 1 (1 / c)) (1 / (Real.pi * Real.sin θ)))] with r hr
    have hr1 : 1 ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr)
    have hrc : 1 ≤ r * c := by
      have := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr)
      rwa [div_le_iff₀ hcos_neg] at this
    have hr_sin : 1 ≤ Real.pi * r * Real.sin θ := by
      have := le_trans (le_max_right _ _) hr
      rw [div_le_iff₀ (mul_pos Real.pi_pos hsin)] at this
      linarith
    have hr_pos : 0 < r := by linarith
    set ν := rayOrder r θ
    have hν_re : ν.re = -(r * c) := by rw [rayOrder_re]; simp only [c]; ring
    have hν_im : ν.im = r * Real.sin θ := rayOrder_im r θ
    have hμ_re : (1 - ν).re = 1 + r * c := by simp [hν_re]
    have hμ_im : (1 - ν).im = -(r * Real.sin θ) := by simp [hν_im]
    have hΓ1 : Real.exp ((1 + r * c - 1) * Real.log (1 + r * c) - (1 + r * c + 1) -
        ((-(r * Real.sin θ)) ^ 2 / 2) * (1 / (1 + r * c) ^ 2 + 1 / (1 + r * c))) ≤
        ‖Complex.Gamma (1 - ν)‖ := by
      have h := norm_Gamma_lower_bound (s := 1 - ν) (by rw [hμ_re]; linarith)
      rwa [hμ_re, hμ_im] at h
    have hlog_ge : Real.log (r * c) ≤ Real.log (1 + r * c) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_prod : Real.log (r * c) = Real.log r + Real.log c :=
      Real.log_mul hr_pos.ne' hcos_neg.ne'
    have hinv1 : 1 / (1 + r * c) ^ 2 ≤ 1 / (r * c) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hinv2 : 1 / (1 + r * c) ≤ 1 / (r * c) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h_quad1 :
        (r * Real.sin θ) ^ 2 / 2 * (1 / (r * c) ^ 2) = Real.sin θ ^ 2 / (2 * c ^ 2) := by
      field_simp
    have h_quad2 :
        (r * Real.sin θ) ^ 2 / 2 * (1 / (r * c)) = r * (Real.sin θ ^ 2 / (2 * c)) := by
      field_simp
    have hexp_1mν :
        r * (c * Real.log r - A₁) - B₁ + r * c * Real.log (z / 2) ≤
          (1 + r * c - 1) * Real.log (1 + r * c) - (1 + r * c + 1) -
            ((-(r * Real.sin θ)) ^ 2 / 2) * (1 / (1 + r * c) ^ 2 + 1 / (1 + r * c)) := by
      have hsub1 : (1 + r * c - 1) = r * c := by ring
      rw [hsub1]
      have hmono_log : r * c * Real.log (r * c) ≤ r * c * Real.log (1 + r * c) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      have hmono_quad :
          ((-(r * Real.sin θ)) ^ 2 / 2) * (1 / (1 + r * c) ^ 2 + 1 / (1 + r * c)) ≤
            ((r * Real.sin θ) ^ 2 / 2) * (1 / (r * c) ^ 2 + 1 / (r * c)) := by
        have hnn : 0 ≤ (r * Real.sin θ) ^ 2 / 2 := by positivity
        rw [neg_sq]
        exact mul_le_mul_of_nonneg_left (add_le_add hinv1 hinv2) hnn
      have hsum :
          ((r * Real.sin θ) ^ 2 / 2) * (1 / (r * c) ^ 2 + 1 / (r * c)) =
            Real.sin θ ^ 2 / (2 * c ^ 2) + r * (Real.sin θ ^ 2 / (2 * c)) := by
        rw [mul_add, h_quad1, h_quad2]
      have h_abs_c1 : -|Real.log c| ≤ Real.log c := neg_abs_le _
      have hrc_nn : 0 ≤ r * c := by positivity
      have h1 : -(r * c) * |Real.log c| ≤ r * c * Real.log c := by nlinarith
      have h2 : r * c * Real.log (z / 2) ≤ r * c * |Real.log (z / 2)| := by
        nlinarith [le_abs_self (Real.log (z / 2))]
      rw [hlog_prod] at hmono_log
      dsimp only [A₁, B₁]
      linarith
    have hsin_ge : (1 / 2 : ℝ) ≤ ‖Complex.sin ((Real.pi : ℂ) * ν)‖ := by
      have him_eq : ((Real.pi : ℂ) * ν).im = Real.pi * r * Real.sin θ := by
        simp [hν_im]; ring
      have h1 := one_half_le_sinh_of_one_le (y := Real.pi * r * Real.sin θ) hr_sin
      have h2 := abs_sinh_im_le_norm_sin ((Real.pi : ℂ) * ν)
      rw [him_eq, abs_of_nonneg (by linarith)] at h2
      linarith
    have hrefl := congrArg norm (Complex.Gamma_mul_Gamma_one_sub ν)
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hrefl
    have hΓ1_pos : 0 < ‖Complex.Gamma (1 - ν)‖ :=
      lt_of_lt_of_le (Real.exp_pos _) hΓ1
    have hsin_pos : 0 < ‖Complex.sin ((Real.pi : ℂ) * ν)‖ := by linarith
    have hΓ_bound :
        ‖Complex.Gamma ν‖ ≤ (2 * Real.pi) / ‖Complex.Gamma (1 - ν)‖ := by
      rw [le_div_iff₀ hΓ1_pos, hrefl, div_le_iff₀ hsin_pos]
      nlinarith [Real.pi_pos]
    have hcpow :
        ‖((z : ℂ) / 2) ^ (-ν)‖ = Real.exp (r * c * Real.log (z / 2)) := by
      rw [show (z : ℂ) / 2 = (((z / 2 : ℝ) : ℂ)) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, hν_re,
        Real.rpow_def_of_pos (by positivity)]
      congr 1; ring
    have hprod_le :
        ‖((z : ℂ) / 2) ^ (-ν) * Complex.Gamma ν‖ ≤
          (2 * Real.pi) * Real.exp (-(r * (c * Real.log r - A₁) - B₁)) := by
      rw [norm_mul, hcpow]
      have hlow :
          Real.exp (r * (c * Real.log r - A₁) - B₁ + r * c * Real.log (z / 2)) ≤
            ‖Complex.Gamma (1 - ν)‖ := le_trans (Real.exp_le_exp.mpr hexp_1mν) hΓ1
      have hdiv_Γ :
          (2 * Real.pi) / ‖Complex.Gamma (1 - ν)‖ ≤
            (2 * Real.pi) * Real.exp (-(r * (c * Real.log r - A₁) - B₁) - r * c * Real.log (z / 2)) := by
        have hpos_rhs : 0 < Real.exp (r * (c * Real.log r - A₁) - B₁ + r * c * Real.log (z / 2)) :=
          Real.exp_pos _
        calc
          (2 * Real.pi) / ‖Complex.Gamma (1 - ν)‖
              ≤ (2 * Real.pi) / Real.exp (r * (c * Real.log r - A₁) - B₁ + r * c * Real.log (z / 2)) :=
                div_le_div_of_nonneg_left (by positivity) hpos_rhs hlow
          _ = (2 * Real.pi) * Real.exp (-(r * (c * Real.log r - A₁) - B₁ + r * c * Real.log (z / 2))) := by
                rw [div_eq_mul_inv, ← Real.exp_neg]
          _ = (2 * Real.pi) * Real.exp (-(r * (c * Real.log r - A₁) - B₁) - r * c * Real.log (z / 2)) := by
                congr 2; ring
      calc
        Real.exp (r * c * Real.log (z / 2)) * ‖Complex.Gamma ν‖
            ≤ Real.exp (r * c * Real.log (z / 2)) * ((2 * Real.pi) / ‖Complex.Gamma (1 - ν)‖) :=
              mul_le_mul_of_nonneg_left hΓ_bound (Real.exp_pos _).le
        _ ≤ Real.exp (r * c * Real.log (z / 2)) *
              ((2 * Real.pi) * Real.exp (-(r * (c * Real.log r - A₁) - B₁) - r * c * Real.log (z / 2))) :=
              mul_le_mul_of_nonneg_left hdiv_Γ (Real.exp_pos _).le
        _ = (2 * Real.pi) *
              (Real.exp (r * c * Real.log (z / 2)) *
                Real.exp (-(r * (c * Real.log r - A₁) - B₁) - r * c * Real.log (z / 2))) := by ring
        _ = (2 * Real.pi) * Real.exp (-(r * (c * Real.log r - A₁) - B₁)) := by
              rw [← Real.exp_add]
              congr 2
              ring
    have hsq :
        ‖((z : ℂ) / 2) ^ (-ν) * Complex.Gamma ν‖ ^ 2 ≤
          (2 * Real.pi) ^ 2 * Real.exp (2 * (-(r * (c * Real.log r - A₁) - B₁))) := by
      have hle := pow_le_pow_left₀ (norm_nonneg _) hprod_le 2
      rw [mul_pow, ← Real.exp_nat_mul] at hle
      simpa using hle
    have hr_exp : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    rw [norm_mul, norm_pow, norm_rayOrder hr_pos.le θ]
    calc
      r * ‖((z : ℂ) / 2) ^ (-ν) * Complex.Gamma ν‖ ^ 2
          ≤ Real.exp r * ((2 * Real.pi) ^ 2 * Real.exp (2 * (-(r * (c * Real.log r - A₁) - B₁)))) := by
            exact mul_le_mul hr_exp hsq (sq_nonneg _) (Real.exp_pos _).le
      _ = (2 * Real.pi) ^ 2 *
            (Real.exp r * Real.exp (2 * (-(r * (c * Real.log r - A₁) - B₁)))) := by ring
      _ = (2 * Real.pi) ^ 2 * Real.exp (-(r * (2 * c * Real.log r - A) - B)) := by
            rw [← Real.exp_add]
            congr 2
            dsimp only [A, B]
            ring
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
  have h0 :
      Tendsto (fun r : ℝ => (2 * Real.pi) ^ 2 * Real.exp (-(r * (2 * c * Real.log r - A) - B)))
        atTop (nhds ((2 * Real.pi) ^ 2 * 0)) :=
    (tendsto_exp_neg_r_mul_log_sub (by linarith : 0 < 2 * c)).const_mul _
  simpa using h0

/-! ### Part 4: Algebraic decomposition of `hankelH1` and limit helpers -/

lemma I_mul_sin (w : ℂ) :
    Complex.I * Complex.sin w = (Complex.exp (Complex.I * w) - Complex.exp (-Complex.I * w)) / 2 := by
  rw [Complex.sin, show -w * Complex.I = -(Complex.I * w) by ring,
    show w * Complex.I = Complex.I * w by ring, show -Complex.I * w = -(Complex.I * w) by ring]
  linear_combination ((Complex.exp (-(Complex.I * w)) - Complex.exp (Complex.I * w)) / 2) * Complex.I_sq

lemma sin_ne_zero_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) : Complex.sin w ≠ 0 := by
  intro h0
  have h1 := abs_sinh_im_le_norm_sin w
  rw [h0, norm_zero] at h1
  have h2 : Real.sinh w.im = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
  exact hw (Real.sinh_eq_zero.mp h2)

lemma hankelH1_decomp {ν : ℂ} (hν_im : 0 < ν.im) (z : ℝ) :
    1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * ν) ≠ 0 ∧
      hankelH1 ν z =
        besselJ (-ν) z / (Complex.I * Complex.sin ((Real.pi : ℂ) * ν)) +
          (2 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * ν))) * besselJ ν z := by
  have hexp_norm : ‖Complex.exp (2 * Complex.I * (Real.pi : ℂ) * ν)‖ < 1 := by
    rw [Complex.norm_exp]
    have him : (2 * Complex.I * (Real.pi : ℂ) * ν).re = -(2 * Real.pi * ν.im) := by
      simp [mul_assoc]
    rw [him, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have h1m_ne : 1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * ν) ≠ 0 := by
    intro h0
    have heq : Complex.exp (2 * Complex.I * (Real.pi : ℂ) * ν) = 1 := sub_eq_zero.mp h0 |>.symm
    rw [heq, norm_one] at hexp_norm
    exact lt_irrefl 1 hexp_norm
  have hsin_eq :
      Complex.I * Complex.sin ((Real.pi : ℂ) * ν) =
        -(1 / 2 : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * ν) *
          (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * ν)) := by
    rw [I_mul_sin]
    have he1 :
        Complex.exp (-Complex.I * (Real.pi : ℂ) * ν) *
            Complex.exp (2 * Complex.I * (Real.pi : ℂ) * ν) =
          Complex.exp (Complex.I * ((Real.pi : ℂ) * ν)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have he2 :
        Complex.exp (-Complex.I * (Real.pi : ℂ) * ν) =
          Complex.exp (-Complex.I * ((Real.pi : ℂ) * ν)) := by
      congr 1; ring
    calc
      (Complex.exp (Complex.I * ((Real.pi : ℂ) * ν)) -
          Complex.exp (-Complex.I * ((Real.pi : ℂ) * ν))) / 2
          = -(1 / 2 : ℂ) * (Complex.exp (-Complex.I * (Real.pi : ℂ) * ν) -
              Complex.exp (Complex.I * ((Real.pi : ℂ) * ν))) := by
            rw [he2]; ring
      _ = -(1 / 2 : ℂ) * (Complex.exp (-Complex.I * (Real.pi : ℂ) * ν) * 1 -
            Complex.exp (-Complex.I * (Real.pi : ℂ) * ν) *
              Complex.exp (2 * Complex.I * (Real.pi : ℂ) * ν)) := by
            rw [mul_one, he1]
      _ = -(1 / 2 : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * ν) *
            (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * ν)) := by ring
  refine ⟨h1m_ne, ?_⟩
  have hexp_ne : Complex.exp (-Complex.I * (Real.pi : ℂ) * ν) ≠ 0 := Complex.exp_ne_zero _
  have hsin_ne : Complex.I * Complex.sin ((Real.pi : ℂ) * ν) ≠ 0 := by
    rw [hsin_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hexp_ne) h1m_ne
  rw [hankelH1, sub_div, sub_eq_add_neg]
  congr 1
  rw [neg_eq_iff_eq_neg]
  calc
    (Complex.exp (-Complex.I * (Real.pi : ℂ) * ν) * besselJ ν z) /
        (Complex.I * Complex.sin ((Real.pi : ℂ) * ν))
        = (Complex.exp (-Complex.I * (Real.pi : ℂ) * ν) * besselJ ν z) /
            (-(1 / 2 : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * ν) *
              (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * ν))) := by rw [hsin_eq]
    _ = -((2 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * ν))) * besselJ ν z) := by
          field_simp

lemma besselLead_neg_div_I_sin {ν : ℂ} (hν_im : ν.im ≠ 0) {z : ℝ} (_hz : 0 < z) :
    besselLead (-ν) z / (Complex.I * Complex.sin ((Real.pi : ℂ) * ν)) =
      (((z : ℂ) / 2) ^ (-ν) * Complex.Gamma ν) / (Complex.I * (Real.pi : ℂ)) := by
  have hπν_im : ((Real.pi : ℂ) * ν).im ≠ 0 := by
    simpa [mul_comm] using mul_ne_zero Real.pi_pos.ne' hν_im
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0 := sin_ne_zero_of_im_ne_zero hπν_im
  have hΓ_ne : Complex.Gamma ν ≠ 0 := gamma_ne_zero_of_im_ne_zero hν_im
  have hΓ1_ne : Complex.Gamma (1 - ν) ≠ 0 := by
    refine gamma_ne_zero_of_im_ne_zero ?_
    simpa using neg_ne_zero.mpr hν_im
  have hrefl := Complex.Gamma_mul_Gamma_one_sub ν
  have hπ_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [besselLead, show -ν + 1 = 1 - ν by ring]
  have hrefl' : Complex.Gamma ν * Complex.Gamma (1 - ν) * Complex.sin ((Real.pi : ℂ) * ν) =
      (Real.pi : ℂ) := by
    rw [hrefl, div_mul_cancel₀ _ hsin_ne]
  have hrel : Complex.Gamma (1 - ν) * Complex.sin ((Real.pi : ℂ) * ν) =
      (Real.pi : ℂ) / Complex.Gamma ν := by
    rw [eq_div_iff hΓ_ne]
    linear_combination hrefl'
  calc
    (((z : ℂ) / 2) ^ (-ν) / Complex.Gamma (1 - ν)) / (Complex.I * Complex.sin ((Real.pi : ℂ) * ν))
        = ((z : ℂ) / 2) ^ (-ν) / (Complex.I * (Complex.Gamma (1 - ν) * Complex.sin ((Real.pi : ℂ) * ν))) := by
          field_simp
    _ = ((z : ℂ) / 2) ^ (-ν) / (Complex.I * ((Real.pi : ℂ) / Complex.Gamma ν)) := by rw [hrel]
    _ = (((z : ℂ) / 2) ^ (-ν) * Complex.Gamma ν) / (Complex.I * (Real.pi : ℂ)) := by
          field_simp

lemma besselLead_neg_div_I_sin_div_two_besselLead {ν : ℂ} (hν_im : ν.im ≠ 0) {z : ℝ} (hz : 0 < z) :
    (besselLead (-ν) z / (Complex.I * Complex.sin ((Real.pi : ℂ) * ν))) / (2 * besselLead ν z) =
      (ν * (((z : ℂ) / 2) ^ (-ν) * Complex.Gamma ν) ^ 2) / (2 * Complex.I * (Real.pi : ℂ)) := by
  rw [besselLead_neg_div_I_sin hν_im hz, besselLead]
  have hν_ne : ν ≠ 0 := fun h0 => hν_im (by rw [h0]; simp)
  have hz2 : (z : ℂ) / 2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne') two_ne_zero
  have hcp : ((z : ℂ) / 2) ^ (-ν) = (((z : ℂ) / 2) ^ ν)⁻¹ := Complex.cpow_neg _ _
  have hcp_ne : ((z : ℂ) / 2) ^ ν ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz2)
  have hΓ_ne : Complex.Gamma ν ≠ 0 := gamma_ne_zero_of_im_ne_zero hν_im
  rw [Complex.Gamma_add_one ν hν_ne, hcp]
  field_simp

lemma not_tendsto_nhds_of_tendsto_norm_atTop {f : ℝ → ℂ} (hf : Tendsto (fun r => ‖f r‖) atTop atTop)
    (L : ℂ) : ¬ Tendsto f atTop (nhds L) := by
  intro hL
  exact not_tendsto_atTop_of_tendsto_nhds hL.norm hf

lemma tendsto_exp_two_pi_im_zero {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    Tendsto (fun r : ℝ => Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)) atTop (nhds 0) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have heq :
      (fun r : ℝ => ‖Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)‖) =
        fun r : ℝ => Real.exp (-(2 * Real.pi * Real.sin θ * r)) := by
    funext r
    rw [Complex.norm_exp]
    have hre : (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ).re = -(2 * Real.pi * Real.sin θ * r) := by
      have him := rayOrder_im r θ
      simp [mul_assoc, him]
      ring
    rw [hre]
  rw [heq]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (mul_pos (mul_pos two_pos Real.pi_pos) hsin))

end

end OMA.P_mo_357204

open OMA.S_mo_357204 OMA.P_mo_357204 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_357204.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `besselJ ν z / ((z/2)^ν / Γ(ν+1)) → 1` for `0 < θ < π`
    intro z hz θ hθ0 hθπ
    have hw_im : ∀ᶠ r in atTop, (rayOrder r θ).im ≠ 0 :=
      eventually_atTop.mpr ⟨1, fun r hr => rayOrder_im_ne_zero (by linarith) hθ0 hθπ⟩
    exact besselJ_div_lead_tendsto_one hw_im (tendsto_rayOrder_im hθ0 hθπ) hz
  · -- Part 2: Disproof for `0 < θ < π/2`
    intro z hz θ hθ0 hθhalf
    have hθπ : θ < Real.pi := lt_trans hθhalf (half_lt_self Real.pi_pos)
    have hw_im : ∀ᶠ r in atTop, (rayOrder r θ).im ≠ 0 :=
      eventually_atTop.mpr ⟨1, fun r hr => rayOrder_im_ne_zero (by linarith) hθ0 hθπ⟩
    have hw_neg_im : ∀ᶠ r in atTop, (-(rayOrder r θ)).im ≠ 0 := by
      filter_upwards [hw_im] with r hr
      simpa using neg_ne_zero.mpr hr
    have hw_neg_top : Tendsto (fun r => |(-(rayOrder r θ)).im|) atTop atTop := by
      simpa [abs_neg] using tendsto_rayOrder_im hθ0 hθπ
    have hRpos : Tendsto (fun r => besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z) atTop (nhds 1) :=
      besselJ_div_lead_tendsto_one hw_im (tendsto_rayOrder_im hθ0 hθπ) hz
    have hRneg : Tendsto (fun r => besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) atTop (nhds 1) :=
      besselJ_div_lead_tendsto_one hw_neg_im hw_neg_top hz
    have hE0 : Tendsto (fun r : ℝ => Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)) atTop (nhds 0) :=
      tendsto_exp_two_pi_im_zero hθ0 hθπ
    have hfrac2 :
        Tendsto (fun r : ℝ => (2 : ℂ) / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)))
          atTop (nhds 2) := by
      have hsub := tendsto_const_nhds (x := (1 : ℂ)) |>.sub hE0
      have hdiv := tendsto_const_nhds (x := (2 : ℂ)) |>.mul (hsub.inv₀ (by norm_num))
      simpa only [div_eq_mul_inv, sub_zero, inv_one, mul_one] using hdiv
    have hfrac1 :
        Tendsto (fun r : ℝ => (1 : ℂ) / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)))
          atTop (nhds 1) := by
      have hsub := tendsto_const_nhds (x := (1 : ℂ)) |>.sub hE0
      have hdiv := hsub.inv₀ (by norm_num)
      simpa only [one_div, sub_zero, inv_one] using hdiv
    have hbase_top :
        Tendsto (fun r : ℝ => ‖((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)‖)
          atTop atTop :=
      tendsto_cpow_neg_mul_Gamma_atTop hz hθ0 hθhalf
    have hlead_zero : Tendsto (fun r : ℝ => besselLead (rayOrder r θ) z) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hden_top :
          Tendsto (fun r : ℝ => r * ‖((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)‖)
            atTop atTop :=
        tendsto_id.atTop_mul_atTop₀ hbase_top
      have hinv_zero :
          Tendsto
            (fun r : ℝ =>
              (r * ‖((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)‖)⁻¹)
            atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hden_top
      refine hinv_zero.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hν_im : (rayOrder r θ).im ≠ 0 := rayOrder_im_ne_zero (by linarith) hθ0 hθπ
      have hν_ne : rayOrder r θ ≠ 0 := fun h0 => hν_im (by rw [h0]; simp)
      have hz2 : (z : ℂ) / 2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne') two_ne_zero
      have hcp_ne : ‖((z : ℂ) / 2) ^ rayOrder r θ‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hz2))
      have hΓ_ne : ‖Complex.Gamma (rayOrder r θ)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (gamma_ne_zero_of_im_ne_zero hν_im)
      have hr_ne : r ≠ 0 := by linarith
      rw [besselLead, Complex.Gamma_add_one _ hν_ne, Complex.cpow_neg]
      simp only [norm_div, norm_mul, norm_inv, norm_rayOrder (by linarith) θ]
      field_simp
    have hbessel_zero : Tendsto (fun r : ℝ => besselJ (rayOrder r θ) z) atTop (nhds 0) := by
      have hm := hRpos.mul hlead_zero
      rw [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [hw_im] with r hr
      exact div_mul_cancel₀ _ (besselLead_ne_zero hr hz)
    -- Subgoal 2a: `‖hankelH1 / (2 * besselJ)‖ → ∞`
    have hratio_top :
        Tendsto (fun r : ℝ => ‖hankelH1 (rayOrder r θ) z / (2 * besselJ (rayOrder r θ) z)‖)
          atTop atTop := by
      have hterm1_top :
          Tendsto
            (fun r : ℝ =>
              ‖(besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) /
                  (besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z) *
                ((rayOrder r θ *
                  (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2) /
                  (2 * Complex.I * (Real.pi : ℂ)))‖)
            atTop atTop := by
        have hc_tend :
            Tendsto
              (fun r : ℝ =>
                ‖(besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) /
                  (besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z)‖)
              atTop (nhds 1) := by
          have h := (hRneg.div hRpos (by norm_num)).norm
          simpa using h
        have hsq_top :
            Tendsto
              (fun r : ℝ =>
                ‖(rayOrder r θ *
                  (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2) /
                  (2 * Complex.I * (Real.pi : ℂ))‖)
              atTop atTop := by
          have hmul_top :
              Tendsto
                (fun r : ℝ =>
                  r * ‖((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)‖ ^ 2)
                atTop atTop :=
            tendsto_id.atTop_mul_atTop₀ (hbase_top.atTop_mul_atTop₀ hbase_top |>.congr (fun _ => (sq _).symm))
          have hscaled := hmul_top.atTop_mul_const (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)
          refine hscaled.congr' ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
          simp only [norm_mul, norm_inv, norm_pow, norm_rayOrder (by linarith) θ,
            Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
            Complex.norm_two, mul_one, div_eq_mul_inv]
        have hnorm_eq :
            (fun r : ℝ =>
              ‖(besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) /
                  (besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z) *
                ((rayOrder r θ *
                  (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2) /
                  (2 * Complex.I * (Real.pi : ℂ)))‖) =
              fun r : ℝ =>
                ‖(besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) /
                  (besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z)‖ *
                ‖(rayOrder r θ *
                  (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2) /
                  (2 * Complex.I * (Real.pi : ℂ))‖ := by
          funext r; exact norm_mul _ _
        rw [hnorm_eq]
        exact hc_tend.pos_mul_atTop (by norm_num) hsq_top
      have hfull_eq :
          ∀ᶠ r in atTop,
            hankelH1 (rayOrder r θ) z / (2 * besselJ (rayOrder r θ) z) =
              (besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) /
                  (besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z) *
                ((rayOrder r θ *
                  (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2) /
                  (2 * Complex.I * (Real.pi : ℂ))) +
                1 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)) := by
        have hne_ratio : ∀ᶠ r in atTop,
            besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z ≠ 0 :=
          hRpos.eventually_ne (by norm_num)
        filter_upwards [eventually_ge_atTop (1 : ℝ), hw_im, hne_ratio] with r hr hr_im hr_nz
        have hr_pos : 0 < r := by linarith
        have hsin_pos : 0 < (rayOrder r θ).im := by
          rw [rayOrder_im]
          exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
        obtain ⟨h1m, hH⟩ := hankelH1_decomp hsin_pos z
        have hb_ne : besselJ (rayOrder r θ) z ≠ 0 := by
          intro hb0
          apply hr_nz
          simp [hb0]
        have hLpos_ne : besselLead (rayOrder r θ) z ≠ 0 := besselLead_ne_zero hr_im hz
        have hLneg_ne : besselLead (-(rayOrder r θ)) z ≠ 0 :=
          besselLead_ne_zero (by simpa using neg_ne_zero.mpr hr_im) hz
        rw [hH, add_div]
        have h1 :
            (besselJ (-(rayOrder r θ)) z / (Complex.I * Complex.sin ((Real.pi : ℂ) * rayOrder r θ))) /
                (2 * besselJ (rayOrder r θ) z) =
              (besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) /
                  (besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z) *
                ((rayOrder r θ *
                  (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2) /
                  (2 * Complex.I * (Real.pi : ℂ))) := by
          rw [← besselLead_neg_div_I_sin_div_two_besselLead hr_im hz]
          field_simp
        have h2 :
            ((2 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ))) *
                  besselJ (rayOrder r θ) z) /
                (2 * besselJ (rayOrder r θ) z) =
              1 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)) := by
          field_simp
        rw [h1, h2]
      -- Use triangle inequality: `‖a‖ - ‖b‖ ≤ ‖a + b‖` with `‖b‖ → 1` and `‖a‖ → ∞`
      have hlower :
          ∀ᶠ r in atTop,
            ‖(besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) /
                  (besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z) *
                ((rayOrder r θ *
                  (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2) /
                  (2 * Complex.I * (Real.pi : ℂ)))‖ - 2 ≤
              ‖hankelH1 (rayOrder r θ) z / (2 * besselJ (rayOrder r θ) z)‖ := by
        have hbound_b :
            ∀ᶠ r in atTop,
              ‖1 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ))‖ ≤ 2 := by
          have hb_norm :
              Tendsto (fun r : ℝ => ‖1 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ))‖)
                atTop (nhds 1) := by
            simpa using hfrac1.norm
          exact hb_norm.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)) |>.mono
            fun _ h => le_of_lt h
        filter_upwards [hfull_eq, hbound_b] with r heq hb
        rw [heq]
        have htri := norm_sub_le_norm_add
          ((besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) /
              (besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z) *
            ((rayOrder r θ *
              (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2) /
              (2 * Complex.I * (Real.pi : ℂ))))
          (1 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)))
        -- `‖a‖ - ‖b‖ ≤ ‖a + b‖` via `norm_le_add_norm_add`
        have hrev :
            ‖(besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) /
                  (besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z) *
                ((rayOrder r θ *
                  (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2) /
                  (2 * Complex.I * (Real.pi : ℂ)))‖ ≤
              ‖(besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) /
                    (besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z) *
                  ((rayOrder r θ *
                    (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2) /
                    (2 * Complex.I * (Real.pi : ℂ))) +
                  1 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ))‖ +
                ‖1 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ))‖ := by
          simpa only [add_sub_cancel_right] using norm_sub_le
            (_ + 1 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)))
            (1 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)))
        linarith
      exact tendsto_atTop_mono' atTop hlower (hterm1_top.atTop_add (tendsto_const_nhds (x := (-2 : ℝ))))
    -- Subgoal 2b: `‖hankelH1 - 2 * besselJ‖ → ∞`
    have hdiff_top :
        Tendsto (fun r : ℝ => ‖hankelH1 (rayOrder r θ) z - 2 * besselJ (rayOrder r θ) z‖)
          atTop atTop := by
      have hterm1_top :
          Tendsto
            (fun r : ℝ =>
              ‖(besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) *
                ((((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) /
                  (Complex.I * (Real.pi : ℂ)))‖)
            atTop atTop := by
        have hc_tend :
            Tendsto (fun r : ℝ => ‖besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z‖)
              atTop (nhds 1) := by
          simpa using hRneg.norm
        have hscaled :
            Tendsto
              (fun r : ℝ =>
                ‖(((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) /
                  (Complex.I * (Real.pi : ℂ))‖)
              atTop atTop := by
          have hs := hbase_top.atTop_mul_const (by positivity : (0 : ℝ) < Real.pi⁻¹)
          refine hs.congr' (Eventually.of_forall fun r => ?_)
          simp only [norm_mul, norm_inv, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_eq_mul_inv]
        have hnorm_eq :
            (fun r : ℝ =>
              ‖(besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) *
                ((((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) /
                  (Complex.I * (Real.pi : ℂ)))‖) =
              fun r : ℝ =>
                ‖besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z‖ *
                ‖(((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) /
                  (Complex.I * (Real.pi : ℂ))‖ := by
          funext r; exact norm_mul _ _
        rw [hnorm_eq]
        exact hc_tend.pos_mul_atTop (by norm_num) hscaled
      have hrem_zero :
          Tendsto
            (fun r : ℝ =>
              (2 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)) - 2) *
                besselJ (rayOrder r θ) z)
            atTop (nhds 0) := by
        have h := (hfrac2.sub_const 2).mul hbessel_zero
        simpa using h
      have hfull_eq :
          ∀ᶠ r in atTop,
            hankelH1 (rayOrder r θ) z - 2 * besselJ (rayOrder r θ) z =
              (besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) *
                ((((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) /
                  (Complex.I * (Real.pi : ℂ))) +
                (2 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)) - 2) *
                  besselJ (rayOrder r θ) z := by
        filter_upwards [eventually_ge_atTop (1 : ℝ), hw_im] with r hr hr_im
        have hr_pos : 0 < r := by linarith
        have hsin_pos : 0 < (rayOrder r θ).im := by
          rw [rayOrder_im]
          exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
        obtain ⟨_, hH⟩ := hankelH1_decomp hsin_pos z
        have hLneg_ne : besselLead (-(rayOrder r θ)) z ≠ 0 :=
          besselLead_ne_zero (by simpa using neg_ne_zero.mpr hr_im) hz
        rw [hH]
        have h1 :
            besselJ (-(rayOrder r θ)) z / (Complex.I * Complex.sin ((Real.pi : ℂ) * rayOrder r θ)) =
              (besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) *
                ((((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) /
                  (Complex.I * (Real.pi : ℂ))) := by
          rw [← besselLead_neg_div_I_sin hr_im hz]
          field_simp
        rw [h1]
        ring
      have hlower :
          ∀ᶠ r in atTop,
            ‖(besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) *
                ((((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) /
                  (Complex.I * (Real.pi : ℂ)))‖ - 1 ≤
              ‖hankelH1 (rayOrder r θ) z - 2 * besselJ (rayOrder r θ) z‖ := by
        have hrem_bd :
            ∀ᶠ r in atTop,
              ‖(2 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)) - 2) *
                  besselJ (rayOrder r θ) z‖ ≤ 1 := by
          exact hrem_zero.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1)) |>.mono
            fun _ h => le_of_lt h
        filter_upwards [hfull_eq, hrem_bd] with r heq hbd
        rw [heq]
        have hrev :
            ‖(besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) *
                ((((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) /
                  (Complex.I * (Real.pi : ℂ)))‖ ≤
              ‖(besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) *
                  ((((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) /
                    (Complex.I * (Real.pi : ℂ))) +
                  (2 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)) - 2) *
                    besselJ (rayOrder r θ) z‖ +
                ‖(2 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)) - 2) *
                    besselJ (rayOrder r θ) z‖ := by
          simpa only [add_sub_cancel_right] using norm_sub_le
            (_ + (2 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)) - 2) *
                besselJ (rayOrder r θ) z)
            ((2 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)) - 2) *
                besselJ (rayOrder r θ) z)
        linarith
      exact tendsto_atTop_mono' atTop hlower (hterm1_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    refine ⟨hratio_top, hdiff_top, ?_, ?_⟩
    · exact not_tendsto_nhds_of_tendsto_norm_atTop hratio_top 1
    · exact not_tendsto_nhds_of_tendsto_norm_atTop hdiff_top 0
  · -- Part 3: Proof for `π/2 < θ < π`
    intro z hz θ hθhalf hθπ
    have hθ0 : 0 < θ := lt_trans (half_pos Real.pi_pos) hθhalf
    have hw_im : ∀ᶠ r in atTop, (rayOrder r θ).im ≠ 0 :=
      eventually_atTop.mpr ⟨1, fun r hr => rayOrder_im_ne_zero (by linarith) hθ0 hθπ⟩
    have hw_neg_im : ∀ᶠ r in atTop, (-(rayOrder r θ)).im ≠ 0 := by
      filter_upwards [hw_im] with r hr
      simpa using neg_ne_zero.mpr hr
    have hw_neg_top : Tendsto (fun r => |(-(rayOrder r θ)).im|) atTop atTop := by
      simpa [abs_neg] using tendsto_rayOrder_im hθ0 hθπ
    have hRpos : Tendsto (fun r => besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z) atTop (nhds 1) :=
      besselJ_div_lead_tendsto_one hw_im (tendsto_rayOrder_im hθ0 hθπ) hz
    have hRneg : Tendsto (fun r => besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) atTop (nhds 1) :=
      besselJ_div_lead_tendsto_one hw_neg_im hw_neg_top hz
    have hE0 : Tendsto (fun r : ℝ => Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)) atTop (nhds 0) :=
      tendsto_exp_two_pi_im_zero hθ0 hθπ
    have hfrac1 :
        Tendsto (fun r : ℝ => (1 : ℂ) / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)))
          atTop (nhds 1) := by
      have hsub := tendsto_const_nhds (x := (1 : ℂ)) |>.sub hE0
      have hdiv := hsub.inv₀ (by norm_num)
      simpa only [one_div, sub_zero, inv_one] using hdiv
    have hsq_zero :
        Tendsto
          (fun r : ℝ =>
            (rayOrder r θ *
              (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2) /
              (2 * Complex.I * (Real.pi : ℂ)))
          atTop (nhds 0) := by
      have hnorm0 := tendsto_ray_mul_cpow_neg_Gamma_sq_zero hz hθhalf hθπ
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0).div_const (2 * Complex.I * (Real.pi : ℂ))
    have hratio_one :
        Tendsto (fun r : ℝ => hankelH1 (rayOrder r θ) z / (2 * besselJ (rayOrder r θ) z))
          atTop (nhds 1) := by
      have hterm1_zero :
          Tendsto
            (fun r : ℝ =>
              (besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) /
                  (besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z) *
                ((rayOrder r θ *
                  (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2) /
                  (2 * Complex.I * (Real.pi : ℂ))))
            atTop (nhds 0) := by
        have hc := hRneg.div hRpos (by norm_num)
        simpa using hc.mul hsq_zero
      have hsum := hterm1_zero.add hfrac1
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      have hne_ratio : ∀ᶠ r in atTop,
          besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z ≠ 0 :=
        hRpos.eventually_ne (by norm_num)
      filter_upwards [eventually_ge_atTop (1 : ℝ), hw_im, hne_ratio] with r hr hr_im hr_nz
      have hr_pos : 0 < r := by linarith
      have hsin_pos : 0 < (rayOrder r θ).im := by
        rw [rayOrder_im]
        exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
      obtain ⟨_, hH⟩ := hankelH1_decomp hsin_pos z
      have hb_ne : besselJ (rayOrder r θ) z ≠ 0 := by
        intro hb0
        apply hr_nz
        simp [hb0]
      have hLpos_ne : besselLead (rayOrder r θ) z ≠ 0 := besselLead_ne_zero hr_im hz
      have hLneg_ne : besselLead (-(rayOrder r θ)) z ≠ 0 :=
        besselLead_ne_zero (by simpa using neg_ne_zero.mpr hr_im) hz
      rw [hH, add_div]
      have h1 :
          (besselJ (-(rayOrder r θ)) z / (Complex.I * Complex.sin ((Real.pi : ℂ) * rayOrder r θ))) /
              (2 * besselJ (rayOrder r θ) z) =
            (besselJ (-(rayOrder r θ)) z / besselLead (-(rayOrder r θ)) z) /
                (besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z) *
              ((rayOrder r θ *
                (((z : ℂ) / 2) ^ (-(rayOrder r θ)) * Complex.Gamma (rayOrder r θ)) ^ 2) /
                (2 * Complex.I * (Real.pi : ℂ))) := by
        rw [← besselLead_neg_div_I_sin_div_two_besselLead hr_im hz]
        field_simp
      have h2 :
          ((2 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ))) *
                besselJ (rayOrder r θ) z) /
              (2 * besselJ (rayOrder r θ) z) =
            1 / (1 - Complex.exp (2 * Complex.I * (Real.pi : ℂ) * rayOrder r θ)) := by
        field_simp
      rw [h1, h2]
    refine ⟨hratio_one, ?_⟩
    have hprod := hratio_one.mul hRpos
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    have hne_ratio : ∀ᶠ r in atTop,
        besselJ (rayOrder r θ) z / besselLead (rayOrder r θ) z ≠ 0 :=
      hRpos.eventually_ne (by norm_num)
    filter_upwards [hw_im, hne_ratio] with r hr_im hr_nz
    have hb_ne : besselJ (rayOrder r θ) z ≠ 0 := by
      intro hb0
      apply hr_nz
      simp [hb0]
    have hLpos_ne : besselLead (rayOrder r θ) z ≠ 0 := besselLead_ne_zero hr_im hz
    rw [besselLead]
    field_simp
