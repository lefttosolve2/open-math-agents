import OMAStatements.S_mo_295376
import Mathlib

namespace OMA.MO295376
open Complex Filter Topology OMA.S_mo_295376

noncomputable def ℓ : ℝ := Real.log 2

lemma ℓ_pos : 0 < ℓ := Real.log_pos (by norm_num)

lemma ℓ_lt_one : ℓ < 1 := by
  have := Real.log_two_lt_d9; unfold ℓ; linarith

lemma exp_neg_ℓ : Real.exp (-ℓ) = 1 / 2 := by
  rw [Real.exp_neg, ℓ, Real.exp_log (by norm_num)]; norm_num

noncomputable def eps (j : ℕ) : ℝ := Real.exp (-((j : ℝ) + 1) * ℓ)

noncomputable def lam (j : ℕ) : ℝ := Real.log (1 + eps j)

lemma eps_pos (j : ℕ) : 0 < eps j := Real.exp_pos _

lemma eps_le_half (j : ℕ) : eps j ≤ 1 / 2 := by
  rw [← exp_neg_ℓ, eps]
  apply Real.exp_le_exp.mpr
  have : (0:ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [ℓ_pos]

lemma lam_pos (j : ℕ) : 0 < lam j := Real.log_pos (by linarith [eps_pos j])

lemma lam_le_eps (j : ℕ) : lam j ≤ eps j := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + eps j by linarith [eps_pos j])
  unfold lam; linarith

lemma eps_sub_lam (j : ℕ) : |eps j - lam j| ≤ 2 * eps j ^ 2 := by
  have hx : |(-eps j)| < 1 := by
    rw [abs_neg, abs_of_pos (eps_pos j)]; linarith [eps_le_half j]
  have h := Real.abs_log_sub_add_sum_range_le hx 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add] at h
  rw [abs_neg, abs_of_pos (eps_pos j)] at h
  have h2 : eps j ^ 2 / (1 - eps j) ≤ 2 * eps j ^ 2 := by
    rw [div_le_iff₀ (by linarith [eps_le_half j])]
    nlinarith [eps_le_half j, eps_pos j]
  have : |eps j - lam j| = |(-eps j + Real.log (1 + eps j))| := by
    rw [lam, ← abs_neg]; ring_nf
  rw [this]; linarith

/-- first-order exponential bound -/
lemma exp_sub_one_le (x : ℂ) : ‖exp x - 1‖ ≤ ‖x‖ * Real.exp ‖x‖ := by
  have := norm_exp_sub_sum_le_norm_mul_exp x 1
  simpa using this

/-- second-order exponential bound -/
lemma exp_sub_one_sub_le (x : ℂ) : ‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have := norm_exp_sub_sum_le_norm_mul_exp x 2
  simp [Finset.sum_range_succ] at this
  simpa [sub_sub] using this

noncomputable def g (j : ℕ) (s : ℂ) : ℂ :=
  exp (-((j * ℓ : ℝ) : ℂ) * s) * (exp (-(lam j : ℂ) * s) - 1)

noncomputable def G (s : ℂ) : ℂ := ∑' j, g j s

lemma g_differentiable (j : ℕ) : Differentiable ℂ (g j) := by
  unfold g; fun_prop

lemma norm_g_le (j : ℕ) (s : ℂ) :
    ‖g j s‖ ≤ Real.exp (-(j * ℓ) * s.re) * (eps j * ‖s‖ * Real.exp ‖s‖) := by
  unfold g
  rw [norm_mul, Complex.norm_exp]
  have hre : (-((j * ℓ : ℝ) : ℂ) * s).re = -(j * ℓ) * s.re := by
    simp [Complex.mul_re]
  rw [hre]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h1 := exp_sub_one_le (-(lam j : ℂ) * s)
  have hn : ‖-(lam j : ℂ) * s‖ = lam j * ‖s‖ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lam_pos j)]
  rw [hn] at h1
  have hl := lam_le_eps j
  have he := eps_le_half j
  have hs := norm_nonneg s
  have h2 : Real.exp (lam j * ‖s‖) ≤ Real.exp ‖s‖ := by
    apply Real.exp_le_exp.mpr
    nlinarith [lam_pos j]
  calc ‖exp (-(lam j : ℂ) * s) - 1‖ ≤ lam j * ‖s‖ * Real.exp (lam j * ‖s‖) := h1
    _ ≤ eps j * ‖s‖ * Real.exp ‖s‖ := by
      apply mul_le_mul (by nlinarith) h2 (Real.exp_pos _).le (by nlinarith [eps_pos j])

/-- the open region where the series for `G` is shown to converge uniformly -/
def UR (R : ℝ) : Set ℂ := {w | -1 + 1 / R < w.re ∧ ‖w‖ < R}

lemma UR_open (R : ℝ) : IsOpen (UR R) := by
  unfold UR
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)

lemma G_diffOn_UR (R : ℝ) (hR : 1 ≤ R) : DifferentiableOn ℂ G (UR R) := by
  have hRpos : 0 < R := by linarith
  set q : ℝ := Real.exp (-ℓ / R)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by linarith [ℓ_pos]) hRpos
  apply differentiableOn_tsum_of_summable_norm
    (u := fun j => (R * Real.exp R / 2) * q ^ j)
  · exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  · intro j; exact (g_differentiable j).differentiableOn
  · exact UR_open R
  · intro j w hw
    obtain ⟨hw1, hw2⟩ := hw
    refine (norm_g_le j w).trans ?_
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have hexp : Real.exp (-(j * ℓ) * w.re) * eps j ≤ (1/2) * q ^ j := by
      rw [eps, ← Real.exp_add, ← exp_neg_ℓ, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : -(j * ℓ) * w.re ≤ (j * ℓ) * (1 - 1 / R) := by
        have := ℓ_pos
        nlinarith [mul_nonneg (mul_nonneg hj this.le) (by linarith : (0:ℝ) ≤ w.re + 1 - 1 / R)]
      have e : (j:ℝ) * ℓ * (1 - 1 / R) + -((j:ℝ) + 1) * ℓ = -ℓ + j * (-ℓ / R) := by
        field_simp; ring
      linarith
    have hwn := norm_nonneg w
    have h3 : ‖w‖ * Real.exp ‖w‖ ≤ R * Real.exp R :=
      mul_le_mul hw2.le (Real.exp_le_exp.mpr hw2.le) (Real.exp_pos _).le hRpos.le
    calc Real.exp (-(j * ℓ) * w.re) * (eps j * ‖w‖ * Real.exp ‖w‖)
        = (Real.exp (-(j * ℓ) * w.re) * eps j) * (‖w‖ * Real.exp ‖w‖) := by ring
      _ ≤ ((1/2) * q ^ j) * (R * Real.exp R) :=
          mul_le_mul hexp h3 (by positivity) (by positivity)
      _ = (R * Real.exp R / 2) * q ^ j := by ring

/-- the convex region of the identity theorem -/
def D : Set ℂ := {s | -1 < s.re ∧ 1 < s.im}

lemma D_open : IsOpen D :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)

lemma G_diffOn_D : DifferentiableOn ℂ G D := by
  intro s hs
  obtain ⟨hs1, _⟩ := hs
  set R : ℝ := 1 / (s.re + 1) + ‖s‖ + 1
  have hpos : 0 < s.re + 1 := by linarith
  have hR : 1 ≤ R := by have := norm_nonneg s; have := one_div_pos.mpr hpos; linarith
  have hsR : s ∈ UR R := by
    constructor
    · have h1 : 1 / R < s.re + 1 := by
        rw [div_lt_iff₀ (by linarith)]
        have : 1 < (s.re + 1) * (1 / (s.re + 1)) + (s.re + 1) * (‖s‖ + 1) := by
          rw [mul_one_div_cancel hpos.ne']; nlinarith [norm_nonneg s]
        nlinarith
      linarith
    · have := one_div_pos.mpr hpos; linarith
  exact ((G_diffOn_UR R hR).differentiableAt ((UR_open R).mem_nhds hsR)).differentiableWithinAt

/-- the counterexample shifts -/
noncomputable def δ0 : ℕ → Fin 1 → ℂ := fun n _ => by
  classical exact if ∃ j : ℕ, n = 2 ^ j then 1 / 2 else 0

lemma log_term (j : ℕ) : Real.log ((2:ℝ) ^ j + 1 / 2) = j * ℓ + lam j := by
  have h : (2:ℝ) ^ j + 1 / 2 = 2 ^ j * (1 + eps j) := by
    have : (2:ℝ) ^ j * eps j = 1 / 2 := by
      rw [eps, ← exp_neg_ℓ]
      have h2 : (2:ℝ) ^ j = Real.exp (j * ℓ) := by
        rw [Real.exp_nat_mul, ℓ, Real.exp_log (by norm_num)]
      rw [h2, ← Real.exp_add]; congr 1; ring
    linarith [this]
  rw [h, Real.log_mul (by positivity) (by linarith [eps_pos j]), Real.log_pow, lam, ℓ]

lemma inv_cpow_real (x : ℝ) (hx : 0 < x) (s : ℂ) :
    1 / ((x : ℂ)) ^ s = exp (-((Real.log x : ℝ) : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le,
    one_div, ← Complex.exp_neg]
  ring_nf

/-- the difference of the two Dirichlet series terms at `n + 1 = 2^j` is `g j s` -/
lemma diff_at_pow (j : ℕ) (s : ℂ) :
    1 / (((2 ^ j : ℕ) : ℂ) + 1 / 2) ^ s - 1 / (((2 ^ j : ℕ) : ℂ)) ^ s = g j s := by
  have e1 : (((2 ^ j : ℕ) : ℂ) + 1 / 2) = (((2:ℝ) ^ j + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (((2 ^ j : ℕ) : ℂ)) = (((2:ℝ) ^ j : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, inv_cpow_real _ (by positivity), inv_cpow_real _ (by positivity), log_term,
    Real.log_pow, g]
  rw [show (((j:ℝ) * ℓ + lam j : ℝ) : ℂ) = ((j * ℓ : ℝ) : ℂ) + (lam j : ℂ) by push_cast; ring]
  rw [show (((j:ℝ) * Real.log 2 : ℝ) : ℂ) = ((j * ℓ : ℝ) : ℂ) by rfl]
  rw [show -(((j * ℓ : ℝ) : ℂ) + (lam j : ℂ)) * s = -((j * ℓ : ℝ) : ℂ) * s + (-(lam j : ℂ) * s)
    by ring, Complex.exp_add]
  ring

lemma Pval_δ0 (n : ℕ) : Pval 1 δ0 n = (n : ℂ) + δ0 n 0 := by
  simp [Pval]

lemma summable_g (s : ℂ) (hs : -1 < s.re) : Summable (fun j => g j s) := by
  set R : ℝ := 1 / (s.re + 1) + ‖s‖ + 1
  have hpos : 0 < s.re + 1 := by linarith
  have hR : 1 ≤ R := by have := norm_nonneg s; have := one_div_pos.mpr hpos; linarith
  have hRpos : 0 < R := by linarith
  set q : ℝ := Real.exp (-ℓ / R)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by linarith [ℓ_pos]) hRpos
  have h1 : 1 / R < s.re + 1 := by
    rw [div_lt_iff₀ (by linarith)]
    have : 1 < (s.re + 1) * (1 / (s.re + 1)) + (s.re + 1) * (‖s‖ + 1) := by
      rw [mul_one_div_cancel hpos.ne']; nlinarith [norm_nonneg s]
    nlinarith
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left
    (‖s‖ * Real.exp ‖s‖ / 2))
  intro j
  refine (norm_g_le j s).trans ?_
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hexp : Real.exp (-(j * ℓ) * s.re) * eps j ≤ (1/2) * q ^ j := by
    rw [eps, ← Real.exp_add, ← exp_neg_ℓ, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : -(j * ℓ) * s.re ≤ (j * ℓ) * (1 - 1 / R) := by
      have := ℓ_pos
      nlinarith [mul_nonneg (mul_nonneg hj this.le) (by linarith : (0:ℝ) ≤ s.re + 1 - 1 / R)]
    have e : (j:ℝ) * ℓ * (1 - 1 / R) + -((j:ℝ) + 1) * ℓ = -ℓ + j * (-ℓ / R) := by
      field_simp; ring
    linarith
  calc Real.exp (-(j * ℓ) * s.re) * (eps j * ‖s‖ * Real.exp ‖s‖)
      = (Real.exp (-(j * ℓ) * s.re) * eps j) * (‖s‖ * Real.exp ‖s‖) := by ring
    _ ≤ ((1/2) * q ^ j) * (‖s‖ * Real.exp ‖s‖) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (‖s‖ * Real.exp ‖s‖ / 2) * q ^ j := by ring

lemma Z_eq (s : ℂ) (hs : 1 < s.re) : Z 1 δ0 s = riemannZeta s + G s := by
  set f : ℕ → ℂ := fun n => 1 / ((n + 1 : ℕ) + δ0 (n + 1) 0 : ℂ) ^ s - 1 / (((n + 1 : ℕ) : ℂ)) ^ s
  set e : ℕ → ℕ := fun j => 2 ^ j - 1
  have he : Function.Injective e := by
    intro a b hab
    simp only [e] at hab
    have h1 := Nat.one_le_two_pow (n := a)
    have h2 := Nat.one_le_two_pow (n := b)
    have : 2 ^ a = 2 ^ b := by omega
    exact Nat.pow_right_injective le_rfl this
  have hfe : ∀ j, f (e j) = g j s := by
    intro j
    have h1 := Nat.one_le_two_pow (n := j)
    have : e j + 1 = 2 ^ j := by simp only [e]; omega
    simp only [f, this]
    have hd : δ0 (2 ^ j) 0 = 1 / 2 := by
      simp only [δ0]; rw [if_pos ⟨j, rfl⟩]
    rw [hd, diff_at_pow]
  have hsupp : Function.support f ⊆ Set.range e := by
    intro n hn
    by_contra hne
    apply hn
    have hd : δ0 (n + 1) 0 = 0 := by
      simp only [δ0]
      rw [if_neg]
      rintro ⟨j, hj⟩
      exact hne ⟨j, by simp only [e]; omega⟩
    simp only [f, hd, add_zero, sub_self]
  have hfsum : Summable f := by
    rw [← he.summable_iff (fun x hx => Function.notMem_support.mp (fun h => hx (hsupp h)))]
    have : (f ∘ e) = fun j => g j s := funext hfe
    rw [this]; exact summable_g s (by linarith)
  have hzsum : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℂ)) ^ s) := by
    have := (Complex.summable_one_div_nat_cpow.mpr hs)
    exact (summable_nat_add_iff 1).mpr this
  have hz : riemannZeta s = ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ)) ^ s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]; push_cast; rfl
  have hG : G s = ∑' n, f n := by
    rw [G, ← he.tsum_eq hsupp]
    exact tsum_congr (fun j => (hfe j).symm)
  rw [hz, hG, ← hzsum.tsum_add hfsum]
  unfold Z
  apply tsum_congr
  intro n
  simp only [f, Pval_δ0]
  push_cast
  ring

noncomputable def s0 : ℂ := -1 + ((2 * Real.pi / ℓ : ℝ) : ℂ) * I

lemma s0_im : s0.im = 2 * Real.pi / ℓ := by simp [s0]

lemma s0_re : s0.re = -1 := by simp [s0]

lemma im_big : 1 < 2 * Real.pi / ℓ := by
  rw [lt_div_iff₀ ℓ_pos]; have := Real.pi_gt_three; have := ℓ_lt_one; linarith

lemma exp_shift (j : ℕ) (t : ℝ) :
    exp (-((j * ℓ : ℝ) : ℂ) * (s0 + t)) = ((Real.exp (j * ℓ * (1 - t)) : ℝ) : ℂ) := by
  have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast ℓ_pos.ne'
  have : -((j * ℓ : ℝ) : ℂ) * (s0 + t) =
      ((j * ℓ * (1 - t) : ℝ) : ℂ) + ((-(j:ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [s0]; push_cast; field_simp; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.ofReal_exp]

noncomputable def r (j : ℕ) (s : ℂ) : ℂ := exp (-(lam j : ℂ) * s) - 1 + (eps j : ℂ) * s

lemma norm_r_le (j : ℕ) (s : ℂ) :
    ‖r j s‖ ≤ (‖s‖ ^ 2 * Real.exp ‖s‖ + 2 * ‖s‖) * eps j ^ 2 := by
  set w : ℂ := -(lam j : ℂ) * s
  have hr : r j s = (exp w - 1 - w) + ((eps j - lam j : ℝ) : ℂ) * s := by
    simp only [r, w]; push_cast; ring
  have hw : ‖w‖ = lam j * ‖s‖ := by
    simp only [w]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lam_pos j)]
  have hl := lam_le_eps j
  have he := eps_le_half j
  have hl0 := lam_pos j
  have he0 := eps_pos j
  have hs := norm_nonneg s
  have h1 : ‖exp w - 1 - w‖ ≤ eps j ^ 2 * ‖s‖ ^ 2 * Real.exp ‖s‖ := by
    refine (exp_sub_one_sub_le w).trans ?_
    rw [hw]
    have a1 : (lam j * ‖s‖) ^ 2 ≤ eps j ^ 2 * ‖s‖ ^ 2 := by
      rw [mul_pow]; apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ hl0.le hl 2
    have a2 : Real.exp (lam j * ‖s‖) ≤ Real.exp ‖s‖ := Real.exp_le_exp.mpr (by nlinarith)
    calc (lam j * ‖s‖) ^ 2 * Real.exp (lam j * ‖s‖) ≤ (eps j ^ 2 * ‖s‖ ^ 2) * Real.exp ‖s‖ :=
          mul_le_mul a1 a2 (Real.exp_pos _).le (by positivity)
      _ = eps j ^ 2 * ‖s‖ ^ 2 * Real.exp ‖s‖ := by ring
  have h2 : ‖((eps j - lam j : ℝ) : ℂ) * s‖ ≤ 2 * eps j ^ 2 * ‖s‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (eps_sub_lam j) hs
  rw [hr]
  calc ‖(exp w - 1 - w) + ((eps j - lam j : ℝ) : ℂ) * s‖
      ≤ ‖exp w - 1 - w‖ + ‖((eps j - lam j : ℝ) : ℂ) * s‖ := norm_add_le _ _
    _ ≤ eps j ^ 2 * ‖s‖ ^ 2 * Real.exp ‖s‖ + 2 * eps j ^ 2 * ‖s‖ := add_le_add h1 h2
    _ = (‖s‖ ^ 2 * Real.exp ‖s‖ + 2 * ‖s‖) * eps j ^ 2 := by ring

noncomputable def Kstar : ℝ := (‖s0‖ + 1) ^ 2 * Real.exp (‖s0‖ + 1) + 2 * (‖s0‖ + 1)

lemma Kstar_nonneg : 0 ≤ Kstar := by unfold Kstar; positivity

lemma G_lower (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    1 / (2 * ℓ * t) - Kstar / 2 ≤ ‖G (s0 + t)‖ := by
  set s : ℂ := s0 + t with hsdef
  set q : ℝ := Real.exp (-ℓ * t) with hqdef
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hqdef, Real.exp_lt_one_iff]; nlinarith [ℓ_pos]
  have hqn : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  set E : ℕ → ℝ := fun j => Real.exp (j * ℓ * (1 - t))
  have hEeps : ∀ j : ℕ, E j * eps j = (1/2) * q ^ j := by
    intro j
    simp only [E, eps, hqdef]
    rw [← Real.exp_add, ← exp_neg_ℓ, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hEeps2 : ∀ j : ℕ, E j * eps j ^ 2 ≤ (1/4) * (1/2) ^ j := by
    intro j
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
    simp only [E, eps]
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    have : (1/4 : ℝ) * (1/2) ^ j = Real.exp (-ℓ + -ℓ + j * (-ℓ)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, exp_neg_ℓ]; ring
    rw [this]
    apply Real.exp_le_exp.mpr
    nlinarith [ℓ_pos, mul_nonneg (mul_nonneg hj ℓ_pos.le) ht0.le]
  have hsnorm : ‖s‖ ≤ ‖s0‖ + 1 := by
    rw [hsdef]
    calc ‖s0 + (t:ℂ)‖ ≤ ‖s0‖ + ‖(t:ℂ)‖ := norm_add_le _ _
      _ ≤ ‖s0‖ + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; linarith
  have hs1 : 1 ≤ ‖s‖ := by
    have : s.im = 2 * Real.pi / ℓ := by simp [hsdef, s0_im]
    have h := Complex.abs_im_le_norm s
    rw [this, abs_of_pos (by linarith [im_big])] at h
    linarith [im_big]
  have hK : ‖s‖ ^ 2 * Real.exp ‖s‖ + 2 * ‖s‖ ≤ Kstar := by
    unfold Kstar
    have hsn := norm_nonneg s
    have a1 : ‖s‖ ^ 2 ≤ (‖s0‖ + 1) ^ 2 := pow_le_pow_left₀ hsn hsnorm 2
    have a2 : Real.exp ‖s‖ ≤ Real.exp (‖s0‖ + 1) := Real.exp_le_exp.mpr hsnorm
    nlinarith [Real.exp_pos ‖s‖, mul_le_mul a1 a2 (Real.exp_pos _).le (by positivity)]
  -- split each term
  set a : ℕ → ℂ := fun j => (-(s / 2)) * (q : ℂ) ^ j
  set b : ℕ → ℂ := fun j => ((E j : ℝ) : ℂ) * r j s
  have hgab : ∀ j, g j s = a j + b j := by
    intro j
    simp only [g, a, b, hsdef, exp_shift, r]
    have h1 := hEeps j
    have h1c : ((E j : ℝ) : ℂ) * (eps j : ℂ) = (1/2) * (q : ℂ) ^ j := by
      rw [← Complex.ofReal_mul, h1]; push_cast; ring
    simp only [E] at h1c
    linear_combination (-(s0 + (t:ℂ))) * h1c
  have hbnorm : ∀ j, ‖b j‖ ≤ (Kstar / 4) * (1/2) ^ j := by
    intro j
    simp only [b]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hEpos : 0 < E j := Real.exp_pos _
    calc E j * ‖r j s‖ ≤ E j * ((‖s‖ ^ 2 * Real.exp ‖s‖ + 2 * ‖s‖) * eps j ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_r_le j s) hEpos.le
      _ ≤ E j * (Kstar * eps j ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK (by positivity)) hEpos.le
      _ = Kstar * (E j * eps j ^ 2) := by ring
      _ ≤ Kstar * ((1/4) * (1/2) ^ j) := mul_le_mul_of_nonneg_left (hEeps2 j) Kstar_nonneg
      _ = (Kstar / 4) * (1/2) ^ j := by ring
  have hgeo : HasSum (fun j : ℕ => (Kstar / 4) * (1/2 : ℝ) ^ j) (Kstar / 2) := by
    have e : Kstar / 2 = Kstar / 4 * 2 := by ring
    rw [e]; exact (hasSum_geometric_two).mul_left (Kstar / 4)
  have hasum : Summable a := (summable_geometric_of_norm_lt_one hqn).mul_left _
  have hbsum : Summable b := Summable.of_norm_bounded hgeo.summable hbnorm
  have hGs : G s = ∑' j, a j + ∑' j, b j := by
    rw [G, ← hasum.tsum_add hbsum]
    exact tsum_congr hgab
  have hA : ∑' j, a j = (-(s / 2)) * (1 - (q : ℂ))⁻¹ := by
    simp only [a]; rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hqn]
  have hB : ‖∑' j, b j‖ ≤ Kstar / 2 := tsum_of_norm_bounded hgeo hbnorm
  have hAn : ‖∑' j, a j‖ = ‖s‖ / 2 * (1 - q)⁻¹ := by
    rw [hA, norm_mul, norm_neg, norm_div, norm_inv]
    have : (1 - (q : ℂ)) = ((1 - q : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    simp
  have h1q : 1 - q ≤ ℓ * t := by
    have := Real.add_one_le_exp (-ℓ * t)
    rw [hqdef]; linarith
  have h1qpos : 0 < 1 - q := by linarith
  have hlow : 1 / (2 * ℓ * t) ≤ ‖s‖ / 2 * (1 - q)⁻¹ := by
    rw [inv_eq_one_div, div_mul_div_comm, mul_one]
    rw [div_le_div_iff₀ (by have := ℓ_pos; positivity) (by positivity)]
    nlinarith [ℓ_pos]
  have htri : ‖∑' j, a j‖ - ‖∑' j, b j‖ ≤ ‖G s‖ := by
    rw [hGs]
    have h := norm_sub_le (∑' j, a j + ∑' j, b j) (∑' j, b j)
    rw [add_sub_cancel_right] at h
    linarith
  rw [hAn] at htri
  linarith

end OMA.MO295376

open OMA.MO295376 Filter Topology Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295376.main) := by
  intro h
  have hcoef : ∀ n i, ((∏ j, (Polynomial.X + Polynomial.C (δ0 n j))).coeff i).im = 0 := by
    intro n i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    simp only [δ0]
    split_ifs <;> simp
  have hre : ∀ n j, -1 < (δ0 n j).re := by
    intro n j; simp only [δ0]; split_ifs <;> norm_num
  have hM : ∃ M : ℝ, 0 < M ∧ ∀ n j, ‖δ0 n j‖ < M := by
    refine ⟨1, one_pos, fun n j => ?_⟩
    simp only [δ0]; split_ifs <;> norm_num
  obtain ⟨-, F, hF, hFZ⟩ := h 1 le_rfl δ0 hcoef hre hM
  have hnotpole : ∀ s : ℂ, s.im ≠ 0 → s ∈ (OMA.S_mo_295376.poleSet 1)ᶜ := by
    intro s hs hp
    obtain ⟨j, -, rfl⟩ := hp
    apply hs; simp
  -- identity theorem on D
  have hDsub : ∀ s ∈ D, s.im ≠ 0 := fun s hs => by linarith [hs.2]
  have hFD : DifferentiableOn ℂ (fun s => F s - riemannZeta s) D := by
    intro s hs
    apply DifferentiableWithinAt.sub
    · exact (hF s (hnotpole s (hDsub s hs))).mono (fun x hx => hnotpole x (hDsub x hx))
    · apply (differentiableAt_riemannZeta _).differentiableWithinAt
      intro h1; have := hs.2; rw [h1] at this; norm_num at this
  have hconv : Convex ℝ D := by
    show Convex ℝ ({c : ℂ | -1 < c.re} ∩ {c : ℂ | 1 < c.im})
    exact (convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_im_gt 1)
  have hz0 : (2 + 2 * I : ℂ) ∈ D := by constructor <;> norm_num
  have hev : (fun s => F s - riemannZeta s) =ᶠ[𝓝 (2 + 2 * I)] G := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1:ℝ) < (2 + 2 * I : ℂ).re by norm_num)]
      with s hs
    have h1 := hFZ s (by simpa using hs)
    rw [h1, Z_eq s hs]; ring
  have hEq := (hFD.analyticOnNhd D_open).eqOn_of_preconnected_of_eventuallyEq
    (G_diffOn_D.analyticOnNhd D_open) hconv.isPreconnected hz0 hev
  -- limit along s0 + t
  set L : ℂ := F s0 - riemannZeta s0
  have hs0np : s0 ∈ (OMA.S_mo_295376.poleSet 1)ᶜ :=
    hnotpole s0 (by rw [s0_im]; linarith [im_big])
  have hpath : Tendsto (fun t : ℝ => s0 + (t : ℂ)) (𝓝[>] 0)
      (𝓝[(OMA.S_mo_295376.poleSet 1)ᶜ] s0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have : Tendsto (fun t : ℝ => s0 + (t : ℂ)) (𝓝 0) (𝓝 (s0 + ((0:ℝ) : ℂ))) :=
        (continuous_const.add Complex.continuous_ofReal).tendsto 0
      simp only [Complex.ofReal_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact Eventually.of_forall (fun t => hnotpole _ (by
        rw [show (s0 + (t:ℂ)).im = 2 * Real.pi / ℓ by simp [s0_im]]
        exact ne_of_gt (by linarith [im_big])))
  have hFt : Tendsto (fun t : ℝ => F (s0 + t)) (𝓝[>] 0) (𝓝 (F s0)) :=
    ((hF s0 hs0np).continuousWithinAt).tendsto.comp hpath
  have hZt : Tendsto (fun t : ℝ => riemannZeta (s0 + t)) (𝓝[>] 0) (𝓝 (riemannZeta s0)) := by
    have hc : ContinuousAt riemannZeta s0 := (differentiableAt_riemannZeta (by
      intro h1; have := congrArg Complex.re h1; rw [s0_re] at this; simp at this; linarith)).continuousAt
    exact hc.tendsto.comp (hpath.mono_right nhdsWithin_le_nhds)
  have hlim := hFt.sub hZt
  have hn : Tendsto (fun t : ℝ => ‖F (s0 + t) - riemannZeta (s0 + t)‖) (𝓝[>] 0) (𝓝 ‖L‖) :=
    hlim.norm
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ‖F (s0 + (t:ℂ)) - riemannZeta (s0 + (t:ℂ))‖ < ‖L‖ + 1 :=
    hn.eventually (gt_mem_nhds (by linarith))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < min (1/2) (1 / (2 * ℓ * (‖L‖ + 1 + Kstar / 2 + 1))) := by
    apply nhdsWithin_le_nhds
    exact gt_mem_nhds (lt_min (by norm_num) (by have := ℓ_pos; have := Kstar_nonneg; positivity))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, hb, hsm, ht0⟩ := (hbound.and (hsmall.and hpos)).exists
  have ht1 : t < 1 := by linarith [min_le_left (1/2 : ℝ) (1 / (2 * ℓ * (‖L‖ + 1 + Kstar / 2 + 1)))]
  have htD : s0 + (t : ℂ) ∈ D := by
    constructor
    · simp [s0_re]; linarith
    · simp [s0_im]; linarith [im_big]
  have heq : F (s0 + t) - riemannZeta (s0 + t) = G (s0 + t) := hEq htD
  rw [heq] at hb
  have hlow := G_lower t ht0 ht1
  have hts : t < 1 / (2 * ℓ * (‖L‖ + 1 + Kstar / 2 + 1)) := lt_of_lt_of_le hsm (min_le_right _ _)
  have hC : 0 < ‖L‖ + 1 + Kstar / 2 + 1 := by have := Kstar_nonneg; positivity
  have hℓ := ℓ_pos
  have h3 : ‖L‖ + 1 + Kstar / 2 + 1 < 1 / (2 * ℓ * t) := by
    rw [lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hts
    nlinarith
  linarith
