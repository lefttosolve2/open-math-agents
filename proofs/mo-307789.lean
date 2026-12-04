import OMAStatements.S_mo_307789
import Mathlib

/-!
Refutation of MathOverflow 307789's claim. On the slice `w₁ = w₂ = w`, `z₁ = z₂ = 0` one has, for
`Re w > 0`, `(U/V)(w) · ζ(2+4w) = ζ(2+3w)² · K(w)`, where `K(w) = ∏_p (1 + k_p(w))` converges
uniformly on `Re w > -3/8`, is holomorphic there and `K(-1/3) ≠ 0`. By the identity theorem (on the
convex set `Re w > -3/8, Im w > 0`) a holomorphic extension `F` would satisfy the same identity
there; letting `w → -1/3` the right side blows up (pole of `ζ` at `1`) while the left side stays
bounded. So `U/V` has a pole at `(w₁,w₂,z₁,z₂) = (-1/3,-1/3,0,0)`, inside the claimed region
(in general along `2w₁ + w₂ = -1`).
-/

namespace OMA.MO307789

open Filter Topology

/-- `a_p(w) = p^{-(1+w)}`. -/
noncomputable def a (p : Nat.Primes) (w : ℂ) : ℂ := (p : ℂ) ^ (-(1 + w))
/-- `c_p(w) = p^{-(1+2w)}`. -/
noncomputable def c (p : Nat.Primes) (w : ℂ) : ℂ := (p : ℂ) ^ (-(1 + 2 * w))

/-- numerator of `K_p - 1` -/
noncomputable def Nf (x y : ℂ) : ℂ :=
  x ^ 2 * (-1 + 3 * y + y ^ 2 - 2 * x * y ^ 2 + y ^ 3) - 2 * x * y ^ 2

noncomputable def kf (p : Nat.Primes) (w : ℂ) : ℂ :=
  Nf (a p w) (c p w) / ((1 - a p w) ^ 2 * (1 + c p w))

noncomputable def K (w : ℂ) : ℂ := ∏' p : Nat.Primes, (1 + kf p w)

lemma p_pos (p : Nat.Primes) : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos

lemma p_two (p : Nat.Primes) : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le

lemma norm_a (p : Nat.Primes) (w : ℂ) : ‖a p w‖ = ((p : ℕ) : ℝ) ^ (-(1 + w.re)) := by
  unfold a
  rw [show ((p : ℕ) : ℂ) = (((p : ℕ) : ℕ) : ℂ) from rfl, Complex.norm_natCast_cpow_of_pos p.2.pos]
  simp

lemma norm_c (p : Nat.Primes) (w : ℂ) : ‖c p w‖ = ((p : ℕ) : ℝ) ^ (-(1 + 2 * w.re)) := by
  unfold c
  rw [Complex.norm_natCast_cpow_of_pos p.2.pos]
  simp

noncomputable def ρ : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))

lemma ρ_lt_one : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

lemma rpow_le_ρ (p : Nat.Primes) {x : ℝ} (hx : 1 / 4 ≤ x) : ((p : ℕ) : ℝ) ^ (-x) ≤ ρ := by
  unfold ρ
  calc ((p : ℕ) : ℝ) ^ (-x) ≤ ((p : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [p_two p]) (by linarith)
    _ ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (p_two p) (by norm_num)

/-- uniform bound on `{w | -3/8 < w.re}` -/
noncomputable def ub (p : Nat.Primes) : ℝ := 10 / (1 - ρ) ^ 3 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))

lemma summable_ub : Summable ub := by
  have h := (Real.summable_nat_rpow.mpr (by norm_num : (-(9 / 8 : ℝ)) < -1)).comp_injective
    (Subtype.val_injective : Function.Injective (fun p : Nat.Primes => (p : ℕ)))
  exact h.mul_left (10 / (1 - ρ) ^ 3)

lemma D_bound (p : Nat.Primes) (w : ℂ) (hw : -3 / 8 < w.re) :
    (1 - ρ) ^ 3 ≤ ‖(1 - a p w) ^ 2 * (1 + c p w)‖ := by
  have hαρ : ‖a p w‖ ≤ ρ := by rw [norm_a]; exact rpow_le_ρ p (by linarith)
  have hγρ : ‖c p w‖ ≤ ρ := by rw [norm_c]; exact rpow_le_ρ p (by linarith)
  have hρ1 := ρ_lt_one
  have h1 : 1 - ‖a p w‖ ≤ ‖1 - a p w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (a p w); simpa using this
  have h2 : 1 - ‖c p w‖ ≤ ‖1 + c p w‖ := by
    have := norm_sub_le (1 + c p w) (c p w); simp at this; linarith
  rw [norm_mul, norm_pow]
  have h3 : 0 ≤ 1 - ρ := by linarith
  calc (1 - ρ) ^ 3 = (1 - ρ) ^ 2 * (1 - ρ) := by ring
    _ ≤ ‖1 - a p w‖ ^ 2 * ‖1 + c p w‖ := by
      apply mul_le_mul _ (by linarith) h3 (by positivity)
      exact pow_le_pow_left₀ h3 (by linarith) 2

lemma D_ne (p : Nat.Primes) (w : ℂ) (hw : -3 / 8 < w.re) : (1 - a p w) ^ 2 * (1 + c p w) ≠ 0 := by
  have h := D_bound p w hw
  have h3 : 0 < (1 - ρ) ^ 3 := by have := ρ_lt_one; positivity
  intro h0; rw [h0, norm_zero] at h; linarith

lemma kf_bound (p : Nat.Primes) (w : ℂ) (hw : -3 / 8 < w.re) : ‖kf p w‖ ≤ ub p := by
  set α := ‖a p w‖ with hαdef
  set γ := ‖c p w‖ with hγdef
  have hp1 : (1 : ℝ) ≤ (p : ℕ) := by linarith [p_two p]
  have hα : α ≤ ((p : ℕ) : ℝ) ^ (-(5 / 8 : ℝ)) := by
    rw [hαdef, norm_a]; exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hγ : γ ≤ ((p : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [hγdef, norm_c]; exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hαρ : α ≤ ρ := by rw [hαdef, norm_a]; exact rpow_le_ρ p (by linarith)
  have hγρ : γ ≤ ρ := by rw [hγdef, norm_c]; exact rpow_le_ρ p (by linarith)
  have hρ1 := ρ_lt_one
  have hα0 : 0 ≤ α := norm_nonneg _
  have hγ0 : 0 ≤ γ := norm_nonneg _
  set q1 := ((p : ℕ) : ℝ) ^ (-(5 / 8 : ℝ)) with hq1
  set q2 := ((p : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) with hq2
  have hq10 : 0 ≤ q1 := by positivity
  have hq20 : 0 ≤ q2 := by positivity
  have hq : q1 ≤ q2 * q2 := by
    rw [hq1, hq2, ← Real.rpow_add (p_pos p)]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  have hq' : q1 * (q2 * q2) = ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) := by
    rw [hq1, hq2, ← Real.rpow_add (p_pos p), ← Real.rpow_add (p_pos p)]
    norm_num
  have hM : ‖(-1 + 3 * c p w + c p w ^ 2 - 2 * a p w * c p w ^ 2 + c p w ^ 3 : ℂ)‖ ≤ 8 := by
    calc ‖(-1 + 3 * c p w + c p w ^ 2 - 2 * a p w * c p w ^ 2 + c p w ^ 3 : ℂ)‖
        ≤ ‖(-1 : ℂ)‖ + ‖3 * c p w‖ + ‖c p w ^ 2‖ + ‖2 * a p w * c p w ^ 2‖ + ‖c p w ^ 3‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ = 1 + 3 * γ + γ ^ 2 + 2 * α * γ ^ 2 + γ ^ 3 := by
          simp [norm_mul, norm_pow, hαdef, hγdef]
      _ ≤ 8 := by
          have : γ ≤ 1 := by linarith
          have : α ≤ 1 := by linarith
          have h1 : γ ^ 2 ≤ 1 := by nlinarith
          have h2 : γ ^ 3 ≤ 1 := by nlinarith
          have h3 : α * γ ^ 2 ≤ 1 := by nlinarith
          nlinarith
  have hN : ‖Nf (a p w) (c p w)‖ ≤ 8 * α ^ 2 + 2 * α * γ ^ 2 := by
    unfold Nf
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_pow]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]
    nlinarith [hM, sq_nonneg α]
  have hD := D_bound p w hw
  have h3 : 0 < (1 - ρ) ^ 3 := by have := ρ_lt_one; positivity
  unfold kf ub
  rw [norm_div]
  calc ‖Nf (a p w) (c p w)‖ / ‖(1 - a p w) ^ 2 * (1 + c p w)‖
      ≤ (8 * α ^ 2 + 2 * α * γ ^ 2) / (1 - ρ) ^ 3 :=
        div_le_div₀ (by positivity) hN h3 hD
    _ ≤ (10 * (q1 * (q2 * q2))) / (1 - ρ) ^ 3 := by
        gcongr
        have e1 : α ^ 2 ≤ q1 * (q2 * q2) := by
          calc α ^ 2 = α * α := by ring
            _ ≤ q1 * q1 := mul_le_mul hα hα hα0 hq10
            _ ≤ q1 * (q2 * q2) := mul_le_mul_of_nonneg_left hq hq10
        have e2 : α * γ ^ 2 ≤ q1 * (q2 * q2) := by
          calc α * γ ^ 2 = α * (γ * γ) := by ring
            _ ≤ q1 * (q2 * q2) := mul_le_mul hα (mul_le_mul hγ hγ hγ0 hq20) (by positivity) hq10
        nlinarith
    _ = 10 / (1 - ρ) ^ 3 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) := by
        rw [hq']; ring

lemma a_diff (p : Nat.Primes) : Differentiable ℂ (a p) := by
  intro w
  unfold a
  apply DifferentiableAt.const_cpow (by fun_prop)
  left; exact_mod_cast p.2.ne_zero

lemma c_diff (p : Nat.Primes) : Differentiable ℂ (c p) := by
  intro w
  unfold c
  apply DifferentiableAt.const_cpow (by fun_prop)
  left; exact_mod_cast p.2.ne_zero

lemma kf_diff (p : Nat.Primes) : DifferentiableOn ℂ (kf p) {w : ℂ | -3 / 8 < w.re} := by
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  have ha := a_diff p w
  have hc := c_diff p w
  have hD := D_ne p w hw
  unfold kf Nf
  fun_prop (disch := exact hD)

lemma kf_cont (p : Nat.Primes) : ContinuousOn (kf p) {w : ℂ | -3 / 8 < w.re} :=
  (kf_diff p).continuousOn

lemma S0_open : IsOpen {w : ℂ | -3 / 8 < w.re} := isOpen_lt continuous_const Complex.continuous_re

lemma K_diff : DifferentiableOn ℂ K {w : ℂ | -3 / 8 < w.re} := by
  have h := summable_ub.hasProdLocallyUniformlyOn_one_add S0_open
    (Eventually.of_forall (fun p w hw => kf_bound p w hw)) kf_cont
  exact h.differentiableOn (Eventually.of_forall fun t => by
    simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun p _ => (kf_diff p).const_add 1))
    S0_open

lemma cpow_real (p : Nat.Primes) (t : ℝ) :
    ((p : ℕ) : ℂ) ^ (t : ℂ) = ((((p : ℕ) : ℝ) ^ t : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (by positivity)]
  simp

lemma K_ne : K (-1 / 3) ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable
  · intro p
    set r : ℝ := ((p : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) with hr
    have hr0 : 0 < r := Real.rpow_pos_of_pos (p_pos p) _
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith [p_two p]) (by norm_num)
    have hc : c p (-1 / 3) = (r : ℂ) := by
      unfold c
      rw [show (-(1 + 2 * (-1 / 3 : ℂ))) = ((-(1 / 3 : ℝ) : ℝ) : ℂ) by push_cast; ring]
      exact cpow_real p _
    have ha : a p (-1 / 3) = ((r ^ 2 : ℝ) : ℂ) := by
      unfold a
      rw [show (-(1 + (-1 / 3 : ℂ))) = ((-(2 / 3 : ℝ) : ℝ) : ℂ) by push_cast; ring, cpow_real p]
      congr 1
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hD := D_ne p (-1 / 3) (by norm_num)
    unfold kf
    rw [ha, hc] at hD ⊢
    have e : (1 : ℂ) + Nf ((r ^ 2 : ℝ) : ℂ) (r : ℂ) / ((1 - ((r ^ 2 : ℝ) : ℂ)) ^ 2 * (1 + (r : ℂ))) =
        ((1 - r) * (1 + 2 * r) * (1 - r ^ 3) ^ 2 : ℝ) / ((1 - ((r ^ 2 : ℝ) : ℂ)) ^ 2 * (1 + (r : ℂ))) := by
      rw [eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD]
      unfold Nf
      push_cast
      ring
    rw [e]
    apply div_ne_zero _ hD
    have : (0 : ℝ) < (1 - r) * (1 + 2 * r) * (1 - r ^ 3) ^ 2 := by
      have h3 : 0 < 1 - r ^ 3 := by nlinarith [pow_lt_one₀ hr0.le hr1 (by norm_num : (3 : ℕ) ≠ 0)]
      have : 0 < 1 - r := by linarith
      positivity
    exact_mod_cast this.ne'
  · exact summable_ub.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => kf_bound p _ (by norm_num))

lemma summable_pow_primes {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(1 + σ))) :=
  (Real.summable_nat_rpow.mpr (by linarith : (-(1 + σ)) < -1)).comp_injective
    (Subtype.val_injective : Function.Injective (fun p : Nat.Primes => (p : ℕ)))

lemma U_eq (w : ℂ) : OMA.S_mo_307789.U w w 0 0 = ∏' p : Nat.Primes, (1 - 2 * a p w + c p w) := by
  unfold OMA.S_mo_307789.U
  congr 1
  funext p
  simp only [Complex.exp_zero, add_zero, a, c, Complex.cpow_neg, one_div]
  rw [show (1 + w + w) = 1 + 2 * w by ring]
  ring

lemma V_eq (w : ℂ) : OMA.S_mo_307789.V w w 0 0 =
    (∏' p : Nat.Primes, (1 - a p w)) * (∏' p : Nat.Primes, (1 - a p w)) *
      ∏' p : Nat.Primes, (1 - c p w)⁻¹ := by
  unfold OMA.S_mo_307789.V OMA.S_mo_307789.zetaPow
  simp only [Complex.exp_zero, add_zero, neg_neg, Complex.cpow_one, Complex.cpow_neg_one]
  rw [show (1 + w + w) = 1 + 2 * w by ring]
  rfl

lemma key_identity (G : ℂ → ℂ) (w : ℂ) (hw : 0 < w.re)
    (hG : G w = OMA.S_mo_307789.U w w 0 0 / OMA.S_mo_307789.V w w 0 0) :
    G w * riemannZeta (2 + 4 * w) = riemannZeta (2 + 3 * w) ^ 2 * K w := by
  have hp0 : ∀ p : Nat.Primes, ((p : ℕ) : ℂ) ≠ 0 := fun p => by exact_mod_cast p.2.ne_zero
  -- the zeta values
  have hz1 : riemannZeta (1 + w) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have hz2 : riemannZeta (1 + 2 * w) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have hE1 : HasProd (fun p : Nat.Primes => (1 - a p w)⁻¹) (riemannZeta (1 + w)) :=
    riemannZeta_eulerProduct_hasProd (by simp; linarith)
  have hE2 : HasProd (fun p : Nat.Primes => (1 - c p w)⁻¹) (riemannZeta (1 + 2 * w)) :=
    riemannZeta_eulerProduct_hasProd (by simp; linarith)
  have hE4 : HasProd (fun p : Nat.Primes => (1 - c p w ^ 2)⁻¹) (riemannZeta (2 + 4 * w)) := by
    have h := riemannZeta_eulerProduct_hasProd (s := 2 + 4 * w) (by simp; linarith)
    convert h using 3 with p
    unfold c
    rw [← Complex.cpow_nat_mul]
    congr 1
    push_cast; ring
  have hE3 : HasProd (fun p : Nat.Primes => (1 - a p w * c p w)⁻¹) (riemannZeta (2 + 3 * w)) := by
    have h := riemannZeta_eulerProduct_hasProd (s := 2 + 3 * w) (by simp; linarith)
    convert h using 3 with p
    unfold a c
    rw [← Complex.cpow_add _ _ (hp0 p)]
    congr 1
    ring
  have hA : HasProd (fun p : Nat.Primes => 1 - a p w) (riemannZeta (1 + w))⁻¹ := by
    simpa using hE1.inv₀ hz1
  have hC : HasProd (fun p : Nat.Primes => 1 - c p w) (riemannZeta (1 + 2 * w))⁻¹ := by
    simpa using hE2.inv₀ hz2
  -- U
  have hUm : Multipliable (fun p : Nat.Primes => 1 - 2 * a p w + c p w) := by
    have hs : Summable (fun p : Nat.Primes => ‖c p w - 2 * a p w‖) := by
      refine ((summable_pow_primes hw).mul_left 3).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      intro p
      have hp1 : (1 : ℝ) ≤ (p : ℕ) := by linarith [p_two p]
      have h1 : ‖c p w‖ ≤ ((p : ℕ) : ℝ) ^ (-(1 + w.re)) := by
        rw [norm_c]; exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      have h2 : ‖a p w‖ = ((p : ℕ) : ℝ) ^ (-(1 + w.re)) := norm_a p w
      calc ‖c p w - 2 * a p w‖ ≤ ‖c p w‖ + ‖2 * a p w‖ := norm_sub_le _ _
        _ = ‖c p w‖ + 2 * ‖a p w‖ := by simp
        _ ≤ 3 * ((p : ℕ) : ℝ) ^ (-(1 + w.re)) := by rw [h2]; linarith
    have := multipliable_one_add_of_summable hs
    convert this using 2 with p
    ring
  have hU : HasProd (fun p : Nat.Primes => 1 - 2 * a p w + c p w) (OMA.S_mo_307789.U w w 0 0) := by
    rw [U_eq]; exact hUm.hasProd
  have hK : HasProd (fun p : Nat.Primes => 1 + kf p w) (K w) := by
    have hs : Summable (fun p : Nat.Primes => ‖kf p w‖) :=
      summable_ub.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => kf_bound p w (by linarith))
    exact (multipliable_one_add_of_summable hs).hasProd
  -- combine
  have hL := ((((hU.mul hE1).mul hE1).mul hC).mul hE4)
  have hR := (hE3.mul hE3).mul hK
  have hLR : (fun p : Nat.Primes => (1 - 2 * a p w + c p w) * (1 - a p w)⁻¹ * (1 - a p w)⁻¹ *
      (1 - c p w) * (1 - c p w ^ 2)⁻¹) =
      (fun p : Nat.Primes => (1 - a p w * c p w)⁻¹ * (1 - a p w * c p w)⁻¹ * (1 + kf p w)) := by
    funext p
    have hD := D_ne p w (by linarith)
    have ha1 : 1 - a p w ≠ 0 := fun h => hD (by rw [h]; ring)
    have hc1 : 1 + c p w ≠ 0 := fun h => hD (by rw [h]; ring)
    have hcn : ‖c p w‖ < 1 := by
      rw [norm_c]; exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith [p_two p]) (by linarith)
    have han : ‖a p w‖ < 1 := by
      rw [norm_a]; exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith [p_two p]) (by linarith)
    have hc2 : 1 - c p w ≠ 0 := by
      intro h; have : c p w = 1 := by linear_combination -h
      rw [this, norm_one] at hcn; exact lt_irrefl _ hcn
    have hc3 : 1 - c p w ^ 2 ≠ 0 := by
      have : 1 - c p w ^ 2 = (1 - c p w) * (1 + c p w) := by ring
      rw [this]; exact mul_ne_zero hc2 hc1
    have hac : 1 - a p w * c p w ≠ 0 := by
      intro h; have h' : a p w * c p w = 1 := by linear_combination -h
      have : ‖a p w * c p w‖ < 1 := by
        rw [norm_mul]; nlinarith [norm_nonneg (a p w), norm_nonneg (c p w)]
      rw [h', norm_one] at this; exact lt_irrefl _ this
    unfold kf Nf
    field_simp
    ring
  rw [hLR] at hL
  have huniq := hL.unique hR
  rw [hG, V_eq, hA.tprod_eq, hE2.tprod_eq]
  rw [sq, ← huniq]
  field_simp

end OMA.MO307789

open Filter Topology OMA.MO307789 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307789.main) := by
  rintro ⟨F, hF, hFeq⟩
  set G : ℂ → ℂ := fun w => F (w, w, 0, 0) with hGdef
  have hG : DifferentiableOn ℂ G {w : ℂ | -1 / 2 < w.re} := by
    have hm : DifferentiableOn ℂ (fun w : ℂ => ((w, w, 0, 0) : ℂ × ℂ × ℂ × ℂ)) {w : ℂ | -1 / 2 < w.re} := by
      fun_prop
    refine hF.comp hm ?_
    intro w hw
    exact ⟨hw, hw⟩
  set S : Set ℂ := {w | -3 / 8 < w.re ∧ 0 < w.im} with hS
  have hSopen : IsOpen S := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const Complex.continuous_re
    · exact isOpen_lt continuous_const Complex.continuous_im
  have hSconv : Convex ℝ S := by
    apply Convex.inter
    · exact convex_halfSpace_re_gt _
    · exact convex_halfSpace_im_gt _
  set f1 : ℂ → ℂ := fun w => G w * riemannZeta (2 + 4 * w) with hf1
  set f2 : ℂ → ℂ := fun w => riemannZeta (2 + 3 * w) ^ 2 * K w with hf2
  have hf1an : AnalyticOnNhd ℂ f1 S := by
    apply DifferentiableOn.analyticOnNhd _ hSopen
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul
    · apply (hG w (by simp only [Set.mem_setOf_eq]; linarith [hw.1])).differentiableAt
      exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp only [Set.mem_setOf_eq]; linarith [hw.1])
    · apply DifferentiableAt.comp (𝕜 := ℂ) w (differentiableAt_riemannZeta ?_) (by fun_prop)
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith [hw.2]
  have hf2an : AnalyticOnNhd ℂ f2 S := by
    apply DifferentiableOn.analyticOnNhd _ hSopen
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul
    · apply DifferentiableAt.pow
      apply DifferentiableAt.comp (𝕜 := ℂ) w (differentiableAt_riemannZeta ?_) (by fun_prop)
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith [hw.2]
    · apply (K_diff w hw.1).differentiableAt
      exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw.1
  have hw0 : (1 + Complex.I) ∈ S := by simp [hS]; norm_num
  have hev : f1 =ᶠ[𝓝 (1 + Complex.I)] f2 := by
    have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hU.mem_nhds (by simp : (0 : ℝ) < (1 + Complex.I).re)] with w hw
    exact key_identity G w hw (hFeq w w 0 0 hw hw)
  have heq : Set.EqOn f1 f2 S :=
    hf1an.eqOn_of_preconnected_of_eventuallyEq hf2an hSconv.isPreconnected hw0 hev
  -- approach -1/3 along w_n = -1/3 + I/(n+1)
  set wn : ℕ → ℂ := fun n => (-1 / 3 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I with hwn
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hwn_re : ∀ n, (wn n).re = -1 / 3 := by intro n; simp [hwn]
  have hwn_im : ∀ n, (wn n).im = 1 / ((n : ℝ) + 1) := by
    intro n
    simp only [hwn, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    have : (-1 / 3 : ℂ).im = 0 := by simp
    rw [this, zero_add]
  have hwn_mem : ∀ n, wn n ∈ S := by
    intro n
    refine ⟨?_, ?_⟩
    · rw [hwn_re]; norm_num
    · rw [hwn_im]; exact hr n
  have hwn_lim : Tendsto wn atTop (𝓝 (-1 / 3)) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp h0
    have h2 := (h1.mul_const Complex.I).const_add (-1 / 3 : ℂ)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
    exact h2
  have hwn_ne : ∀ n, 2 + 3 * wn n ≠ 1 := by
    intro n h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, hwn_im] at this
    norm_num at this
    linarith [hr n]
  have hcont1 : ContinuousAt f1 (-1 / 3) := by
    apply ContinuousAt.mul
    · apply (hG (-1 / 3) (by norm_num)).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)) |>.continuousAt
    · apply ContinuousAt.comp (g := riemannZeta) ?_ (by fun_prop)
      apply (differentiableAt_riemannZeta _).continuousAt
      norm_num
  have hlim1 : Tendsto (fun n => f1 (wn n) * (1 + 3 * wn n) ^ 2) atTop (𝓝 (f1 (-1 / 3) * 0)) := by
    apply Tendsto.mul (hcont1.tendsto.comp hwn_lim)
    have : Tendsto (fun n => (1 + 3 * wn n) ^ 2) atTop (𝓝 ((1 + 3 * (-1 / 3 : ℂ)) ^ 2)) :=
      ((hwn_lim.const_mul 3).const_add 1).pow 2
    convert this using 2
    norm_num
  have hlim2 : Tendsto (fun n => f2 (wn n) * (1 + 3 * wn n) ^ 2) atTop (𝓝 (1 ^ 2 * K (-1 / 3))) := by
    have hs : Tendsto (fun n => 2 + 3 * wn n) atTop (𝓝[≠] 1) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall hwn_ne⟩
      have := (hwn_lim.const_mul 3).const_add 2
      convert this using 2
      norm_num
    have hres := (riemannZeta_residue_one.comp hs).pow 2
    have hK : Tendsto (fun n => K (wn n)) atTop (𝓝 (K (-1 / 3))) := by
      apply ((K_diff (-1 / 3) (by norm_num)).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))).continuousAt.tendsto.comp hwn_lim
    convert hres.mul hK using 1
    funext n
    simp only [hf2, Function.comp_apply]
    ring
  have hsame : (fun n => f1 (wn n) * (1 + 3 * wn n) ^ 2) = fun n => f2 (wn n) * (1 + 3 * wn n) ^ 2 := by
    funext n
    rw [heq (hwn_mem n)]
  rw [hsame] at hlim1
  have := tendsto_nhds_unique hlim1 hlim2
  simp at this
  exact K_ne this.symm
