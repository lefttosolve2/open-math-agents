import OMAStatements.S_oeis_a257949

/-!
Disproof of OEIS A257949 conjecture as stated: the function q * E'(q), with
E = exp of the exponent series, is not a finite linear combination of modular forms.

Idea. For real q = exp(-s) close to 1 the exponent series is at least 2 q^3 / (1 - q^2)^3
(pair consecutive terms of the alternating series), so E(q) grows like exp(c / s^3).
By the mean value theorem in the variable t = log q, some point of [-s-1, -s] has
|q E'(q)| at least |E(exp(-s))| - |E(exp(-s-1))|, i.e. super-polynomially large in 1/s.
A finite combination of modular forms for a congruence subgroup is bounded by
D * (1 / im tau)^K (ModularFormClass.exists_bound; negative weights give zero), which is
polynomial in 1/s at tau = i y. The two bounds contradict each other as s tends to 0.
-/

namespace OMA.A257949Aux

open OMA.S_oeis_a257949
open scoped MatrixGroups

lemma term_bound (k : ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (hR : R < 1) :
    ‖((-1 : ℂ) ^ k / (k + 1 : ℂ)) * (4 * z ^ (3 * (k + 1)) / (1 - z ^ (2 * (k + 1))) ^ 3)‖
      ≤ 4 * R ^ (3 * (k + 1)) / (1 - R) ^ 3 := by
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hR0 : 0 ≤ R := h0.trans hz
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz hR
  have hpow : ‖z‖ ^ (2 * (k + 1)) ≤ R :=
    (pow_le_of_le_one h0 hz1.le (by omega)).trans hz
  have hden : 1 - R ≤ ‖1 - z ^ (2 * (k + 1))‖ := by
    have := norm_sub_norm_le (1 : ℂ) (z ^ (2 * (k + 1)))
    rw [norm_one, norm_pow] at this
    linarith
  have h1R : 0 < 1 - R := by linarith
  have hk : ‖((-1 : ℂ) ^ k / (k + 1 : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
    have h1 : (1 : ℝ) ≤ ‖((k : ℂ) + 1)‖ := by
      have e : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_natCast]
      push_cast
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact div_le_one_of_le₀ h1 (by positivity)
  have h2 : ‖(4 * z ^ (3 * (k + 1)) / (1 - z ^ (2 * (k + 1))) ^ 3)‖
      ≤ 4 * R ^ (3 * (k + 1)) / (1 - R) ^ 3 := by
    rw [norm_div, norm_mul, norm_pow, norm_pow]
    have e4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [e4]
    apply div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
  rw [norm_mul]
  calc _ ≤ 1 * (4 * R ^ (3 * (k + 1)) / (1 - R) ^ 3) :=
        mul_le_mul hk h2 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma bound_eq (R : ℝ) (k : ℕ) :
    4 * R ^ (3 * (k + 1)) / (1 - R) ^ 3 = (4 * R ^ 3 / (1 - R) ^ 3) * (R ^ 3) ^ k := by
  rw [← pow_mul, show 3 * (k + 1) = 3 + 3 * k by ring, pow_add]
  ring

lemma summable_bound {R : ℝ} (h0 : 0 ≤ R) (h1 : R < 1) :
    Summable (fun k : ℕ => 4 * R ^ (3 * (k + 1)) / (1 - R) ^ 3) := by
  have hg : Summable (fun k : ℕ => (R ^ 3) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (pow_lt_one₀ h0 h1 (by norm_num))
  rw [show (fun k : ℕ => 4 * R ^ (3 * (k + 1)) / (1 - R) ^ 3)
      = fun k : ℕ => (4 * R ^ 3 / (1 - R) ^ 3) * (R ^ 3) ^ k from funext (bound_eq R)]
  exact hg.mul_left _

lemma hasSum_half :
    HasSum (fun k : ℕ => 4 * (1 / 2 : ℝ) ^ (3 * (k + 1)) / (1 - 1 / 2) ^ 3) (32 / 7) := by
  have hg := hasSum_geometric_of_lt_one (r := ((1 : ℝ) / 2) ^ 3) (by positivity) (by norm_num)
  rw [show (fun k : ℕ => 4 * (1 / 2 : ℝ) ^ (3 * (k + 1)) / (1 - 1 / 2) ^ 3)
      = fun k : ℕ => (4 * (1 / 2 : ℝ) ^ 3 / (1 - 1 / 2) ^ 3) * (((1 : ℝ) / 2) ^ 3) ^ k
      from funext (bound_eq (1 / 2))]
  have h := hg.mul_left (4 * (1 / 2 : ℝ) ^ 3 / (1 - 1 / 2) ^ 3)
  have e : 4 * (1 / 2 : ℝ) ^ 3 / (1 - 1 / 2) ^ 3 * (1 - ((1 : ℝ) / 2) ^ 3)⁻¹ = 32 / 7 := by
    norm_num
  rw [e] at h
  exact h

lemma norm_exponentSeries_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖exponentSeries z‖ ≤ 32 / 7 := by
  unfold exponentSeries
  exact tsum_of_norm_bounded hasSum_half (fun k => term_bound k hz (by norm_num))

lemma diff_exponentSeries {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℂ exponentSeries z := by
  set R : ℝ := (‖z‖ + 1) / 2 with hRdef
  have hzR : ‖z‖ < R := by rw [hRdef]; linarith
  have hR1 : R < 1 := by rw [hRdef]; linarith
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hzR.le
  have hD : DifferentiableOn ℂ (fun w : ℂ => ∑' k : ℕ, ((-1 : ℂ) ^ k / (k + 1 : ℂ)) *
      (4 * w ^ (3 * (k + 1)) / (1 - w ^ (2 * (k + 1))) ^ 3)) (Metric.ball (0 : ℂ) R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_bound hR0 hR1) ?_
      Metric.isOpen_ball ?_
    · intro k w hw
      have hw1 : ‖w‖ < 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hw; linarith
      have hne : (1 - w ^ (2 * (k + 1))) ^ 3 ≠ 0 := by
        apply pow_ne_zero
        intro h
        have h' : w ^ (2 * (k + 1)) = 1 := by linear_combination -h
        have h'' := congrArg norm h'
        rw [norm_pow, norm_one] at h''
        have : ‖w‖ ^ (2 * (k + 1)) < 1 := pow_lt_one₀ (norm_nonneg _) hw1 (by omega)
        linarith
      have hd1 : DifferentiableAt ℂ (fun x : ℂ => 4 * x ^ (3 * (k + 1))) w := by fun_prop
      have hd2 : DifferentiableAt ℂ (fun x : ℂ => (1 - x ^ (2 * (k + 1))) ^ 3) w := by fun_prop
      exact ((differentiableAt_const ((-1 : ℂ) ^ k / (k + 1 : ℂ))).mul
        (hd1.div hd2 hne)).differentiableWithinAt
    · intro k w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact term_bound k hw.le hR1
  have hmem : Metric.ball (0 : ℂ) R ∈ nhds z :=
    Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hzR)
  exact hD.differentiableAt hmem

noncomputable def treal (q : ℝ) : ℝ :=
  ∑' k : ℕ, ((-1 : ℝ) ^ k / (k + 1 : ℝ)) * (4 * q ^ (3 * (k + 1)) / (1 - q ^ (2 * (k + 1))) ^ 3)

lemma exponentSeries_ofReal (q : ℝ) : exponentSeries (q : ℂ) = (treal q : ℂ) := by
  rw [treal, Complex.ofReal_tsum]
  unfold exponentSeries
  congr 1
  funext k
  push_cast
  ring

noncomputable def gfun (x : ℝ) : ℝ := 4 * x ^ 3 / (1 - x ^ 2) ^ 3

lemma gfun_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) : gfun x ≤ gfun y := by
  unfold gfun
  have hy0 : 0 ≤ y := hx.trans hxy
  have h1 : 0 < 1 - y ^ 2 := by nlinarith
  have h2 : 1 - y ^ 2 ≤ 1 - x ^ 2 := by nlinarith
  apply div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)

lemma gfun_nonneg {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) : 0 ≤ gfun x := by
  unfold gfun
  have : 0 < 1 - x ^ 2 := by nlinarith
  positivity

lemma vterm_eq (q : ℝ) (k : ℕ) :
    ((-1 : ℝ) ^ k / (k + 1 : ℝ)) * (4 * q ^ (3 * (k + 1)) / (1 - q ^ (2 * (k + 1))) ^ 3)
      = (-1) ^ k / (k + 1 : ℝ) * gfun (q ^ (k + 1)) := by
  unfold gfun
  have e1 : q ^ (3 * (k + 1)) = (q ^ (k + 1)) ^ 3 := by rw [← pow_mul, mul_comm]
  have e2 : q ^ (2 * (k + 1)) = (q ^ (k + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [e1, e2]

lemma pair_nonneg (m : ℕ) (A B : ℝ) (hB : 0 ≤ B) (hBA : B ≤ A) :
    0 ≤ (-1 : ℝ) ^ (2 * m) / (((2 * m : ℕ) : ℝ) + 1) * A
      + (-1 : ℝ) ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) + 1) * B := by
  have ev : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have od : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [ev, od]
  have h1 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) + 1 := by positivity
  have h2 : ((2 * m : ℕ) : ℝ) + 1 ≤ ((2 * m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hA : 0 ≤ A := hB.trans hBA
  have h3 : B / (((2 * m + 1 : ℕ) : ℝ) + 1) ≤ A / (((2 * m : ℕ) : ℝ) + 1) :=
    div_le_div₀ hA hBA h1 h2
  have e : 1 / (((2 * m : ℕ) : ℝ) + 1) * A + -1 / (((2 * m + 1 : ℕ) : ℝ) + 1) * B
      = A / (((2 * m : ℕ) : ℝ) + 1) - B / (((2 * m + 1 : ℕ) : ℝ) + 1) := by ring
  rw [e]
  linarith

lemma treal_lower {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    2 * q ^ 3 / (1 - q ^ 2) ^ 3 ≤ treal q := by
  set v : ℕ → ℝ := fun k => ((-1 : ℝ) ^ k / (k + 1 : ℝ)) *
    (4 * q ^ (3 * (k + 1)) / (1 - q ^ (2 * (k + 1))) ^ 3) with hv
  have hsum : Summable v := by
    refine Summable.of_norm_bounded (summable_bound h0.le h1) (fun k => ?_)
    have hb := term_bound k (z := (q : ℂ)) (R := q)
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]) h1
    have e : ((v k : ℝ) : ℂ) = ((-1 : ℂ) ^ k / (k + 1 : ℂ)) *
        (4 * (q : ℂ) ^ (3 * (k + 1)) / (1 - (q : ℂ) ^ (2 * (k + 1))) ^ 3) := by
      simp only [hv]; push_cast; ring
    rw [← e, Complex.norm_real] at hb
    exact hb
  have he : Summable (fun j => v (2 * j)) :=
    hsum.comp_injective (i := fun j => 2 * j) (fun a b h => by simp only at h; omega)
  have ho : Summable (fun j => v (2 * j + 1)) :=
    hsum.comp_injective (i := fun j => 2 * j + 1) (fun a b h => by simp only at h; omega)
  have hpair : ∀ j, 0 ≤ v (2 * j) + v (2 * j + 1) := by
    intro j
    simp only [hv, vterm_eq]
    have hq1 : q ^ (2 * j + 1 + 1) ≤ q ^ (2 * j + 1) :=
      pow_le_pow_of_le_one h0.le h1.le (by omega)
    have hlt : q ^ (2 * j + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega)
    exact pair_nonneg j _ _ (gfun_nonneg (pow_nonneg h0.le _) (lt_of_le_of_lt hq1 hlt))
      (gfun_mono (pow_nonneg h0.le _) hq1 hlt)
  have hfirst : 2 * q ^ 3 / (1 - q ^ 2) ^ 3 ≤ v 0 + v 1 := by
    have e : v 0 + v 1 = 4 * q ^ 3 / (1 - q ^ 2) ^ 3 - 2 * q ^ 6 / (1 - q ^ 4) ^ 3 := by
      simp only [hv]; norm_num; ring
    rw [e]
    have hq2 : 0 < 1 - q ^ 2 := by nlinarith
    have hq4 : 1 - q ^ 2 ≤ 1 - q ^ 4 := by nlinarith
    have h6 : q ^ 6 ≤ q ^ 3 := pow_le_pow_of_le_one h0.le h1.le (by norm_num)
    have : 2 * q ^ 6 / (1 - q ^ 4) ^ 3 ≤ 2 * q ^ 3 / (1 - q ^ 2) ^ 3 :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) (by gcongr)
    have e2 : 4 * q ^ 3 / (1 - q ^ 2) ^ 3 = 2 * (2 * q ^ 3 / (1 - q ^ 2) ^ 3) := by ring
    linarith
  calc 2 * q ^ 3 / (1 - q ^ 2) ^ 3 ≤ v 0 + v 1 := hfirst
    _ = v (2 * 0) + v (2 * 0 + 1) := by norm_num
    _ ≤ ∑' j, (v (2 * j) + v (2 * j + 1)) := (he.add ho).le_tsum 0 (fun j _ => hpair j)
    _ = ∑' j, v (2 * j) + ∑' j, v (2 * j + 1) := he.tsum_add ho
    _ = ∑' k, v k := tsum_even_add_odd he ho
    _ = treal q := rfl

lemma modular_bound (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (n : ℕ) (w : Fin n → ℤ)
    (f : ∀ i : Fin n, ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (w i)) (c : Fin n → ℂ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ K : ℕ, ∀ τ : UpperHalfPlane, τ.im ≤ 1 →
      ‖∑ i : Fin n, c i * f i τ‖ ≤ D * (1 / τ.im) ^ K := by
  set K : ℕ := ∑ i, (w i).toNat with hK
  have hfi : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : UpperHalfPlane, τ.im ≤ 1 →
      ‖f i τ‖ ≤ C * (1 / τ.im) ^ K := by
    intro i
    by_cases hw : w i < 0
    · refine ⟨0, le_refl _, fun τ _ => ?_⟩
      rw [ModularForm.isZero_of_neg_weight hw (f i)]
      simp
    · replace hw : 0 ≤ w i := not_lt.mp hw
      obtain ⟨C0, hC0⟩ := ModularFormClass.exists_bound hw (f i)
      refine ⟨max C0 0, le_max_right _ _, fun τ hτ => ?_⟩
      have hy : 0 < τ.im := τ.im_pos
      have h1 : 1 ≤ 1 / τ.im := by rw [le_div_iff₀ hy]; linarith
      have hz : τ.im ^ (w i) = τ.im ^ ((w i).toNat) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hw]
      have hle : (w i).toNat ≤ K :=
        Finset.single_le_sum (f := fun j => (w j).toNat) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have hmax : max 1 (1 / τ.im ^ (w i)) ≤ (1 / τ.im) ^ K := by
        apply max_le (one_le_pow₀ h1)
        rw [hz, ← one_div_pow]
        exact pow_le_pow_right₀ h1 hle
      have hm0 : 0 ≤ max 1 (1 / τ.im ^ (w i)) := le_trans zero_le_one (le_max_left _ _)
      calc ‖f i τ‖ ≤ C0 * max 1 (1 / τ.im ^ (w i)) := hC0 τ
        _ ≤ max C0 0 * max 1 (1 / τ.im ^ (w i)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hm0
        _ ≤ max C0 0 * (1 / τ.im) ^ K := mul_le_mul_of_nonneg_left hmax (le_max_right _ _)
  choose C hC0 hC using hfi
  refine ⟨∑ i, ‖c i‖ * C i, Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (hC0 i)),
    K, fun τ hτ => ?_⟩
  calc ‖∑ i, c i * f i τ‖ ≤ ∑ i, ‖c i * f i τ‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖c i‖ * C i * (1 / τ.im) ^ K := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC i τ hτ) (norm_nonneg _)
    _ = (∑ i, ‖c i‖ * C i) * (1 / τ.im) ^ K := by rw [Finset.sum_mul]

lemma hasDerivAt_seriesQ_exp {t : ℝ} (ht : t < 0) :
    HasDerivAt (fun y : ℝ => seriesQ (Complex.exp (y : ℂ)))
      (fermionicQSeries (Complex.exp (t : ℂ))) t := by
  have hz : ‖Complex.exp (t : ℂ)‖ < 1 := by
    rw [Complex.norm_exp_ofReal]; exact Real.exp_lt_one_iff.mpr ht
  have h1 : DifferentiableAt ℂ seriesQ (Complex.exp (t : ℂ)) := by
    show DifferentiableAt ℂ (fun q => Complex.exp (exponentSeries q)) _
    exact (diff_exponentSeries hz).cexp
  have h2 : HasDerivAt (fun z : ℂ => seriesQ (Complex.exp z))
      (deriv seriesQ (Complex.exp (t : ℂ)) * Complex.exp (t : ℂ)) (t : ℂ) :=
    h1.hasDerivAt.comp (t : ℂ) (Complex.hasDerivAt_exp (t : ℂ))
  have h3 := h2.comp_ofReal
  unfold fermionicQSeries
  rw [mul_comm]
  exact h3

lemma exp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
  have e1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have e2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith [Real.exp_pos (-1)]

lemma lower_one_div {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    1 / s ≤ treal (Real.exp (-s)) := by
  set q := Real.exp (-s) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq2 : 1 - 2 * s ≤ q ^ 2 := by
    rw [hq, ← Real.exp_nat_mul]
    have := Real.add_one_le_exp ((2 : ℕ) * -s)
    push_cast at this ⊢
    linarith
  have hq3 : 1 - 3 * s ≤ q ^ 3 := by
    rw [hq, ← Real.exp_nat_mul]
    have := Real.add_one_le_exp ((3 : ℕ) * -s)
    push_cast at this ⊢
    linarith
  have hqq : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hpos : 0 < (1 - q ^ 2) ^ 3 := by
    have : 0 < 1 - q ^ 2 := by linarith
    positivity
  have hA : 1 / s ≤ 2 * q ^ 3 / (1 - q ^ 2) ^ 3 := by
    rw [div_le_div_iff₀ hs hpos]
    have h1 : (1 - q ^ 2) ^ 3 ≤ (2 * s) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hs2 : s * s ≤ 1 / 64 := by nlinarith
    have h2 : (2 * s) ^ 3 ≤ s := by nlinarith
    have h3 : s ≤ 2 * q ^ 3 * s := by nlinarith
    linarith
  exact hA.trans (treal_lower hq0 hq1)

lemma key_ineq (D : ℝ) (hD0 : 0 ≤ D) (K : ℕ)
    (hmod : ∀ τ : UpperHalfPlane, τ.im ≤ 1 →
      ‖fermionicQSeries (Complex.exp (2 * Real.pi * Complex.I * τ))‖ ≤ D * (1 / τ.im) ^ K)
    {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    Real.exp (1 / s) - Real.exp (32 / 7) ≤ D * (2 * Real.pi / s) ^ K := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hbound : ∀ t ∈ Set.Ico (-s - 1) (-s),
      ‖fermionicQSeries (Complex.exp (t : ℂ))‖ ≤ D * (2 * Real.pi / s) ^ K := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    have hy : 0 < -t / (2 * Real.pi) := by
      apply div_pos
      · linarith
      · positivity
    obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = -t / (2 * Real.pi) := ⟨_, rfl⟩
    have hy' : 0 < y := hydef ▸ hy
    let τ : UpperHalfPlane :=
      UpperHalfPlane.mk (Complex.I * (y : ℂ)) (by simpa using hy')
    have hτim : τ.im = y := by
      show (UpperHalfPlane.mk _ _).im = _
      rw [UpperHalfPlane.mk_im]
      simp
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) = Complex.exp (t : ℂ) := by
      congr 1
      show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ)) = t
      have hyc : (y : ℂ) = -(t : ℂ) / (2 * (Real.pi : ℂ)) := by
        rw [hydef]; push_cast; ring
      rw [hyc]
      calc 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (-(t : ℂ) / (2 * (Real.pi : ℂ))))
          = (Complex.I * Complex.I) * (2 * (Real.pi : ℂ) / (2 * (Real.pi : ℂ))) * (-(t : ℂ)) := by
            ring
        _ = t := by
            rw [Complex.I_mul_I, div_self (mul_ne_zero two_ne_zero hpi0)]; ring
    have hτ1 : τ.im ≤ 1 := by
      rw [hτim, hydef, div_le_one (by positivity)]
      linarith
    have hm := hmod τ hτ1
    rw [hexp] at hm
    refine hm.trans ?_
    apply mul_le_mul_of_nonneg_left _ hD0
    apply pow_le_pow_left₀ (by positivity)
    rw [hτim, hydef, one_div_div]
    exact div_le_div_of_nonneg_left (by positivity) hs (by linarith)
  have hMVT := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => seriesQ (Complex.exp (t : ℂ)))
    (f' := fun t : ℝ => fermionicQSeries (Complex.exp (t : ℂ)))
    (a := -s - 1) (b := -s) (C := D * (2 * Real.pi / s) ^ K)
    (fun x hx => (hasDerivAt_seriesQ_exp (by linarith [hx.2])).hasDerivWithinAt) hbound (-s)
    ⟨by linarith, le_refl _⟩
  have hlen : (-s - (-s - 1)) = 1 := by ring
  rw [hlen, mul_one] at hMVT
  have hb : ‖seriesQ (Complex.exp ((-s : ℝ) : ℂ))‖ = Real.exp (treal (Real.exp (-s))) := by
    unfold seriesQ
    rw [← Complex.ofReal_exp, exponentSeries_ofReal, Complex.norm_exp_ofReal]
  have ha : ‖seriesQ (Complex.exp ((-s - 1 : ℝ) : ℂ))‖ ≤ Real.exp (32 / 7) := by
    unfold seriesQ
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    apply (Complex.re_le_norm _).trans
    apply norm_exponentSeries_le
    rw [Complex.norm_exp_ofReal]
    have : Real.exp (-s - 1) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    linarith [exp_neg_one_le]
  have hlow := Real.exp_le_exp.mpr (lower_one_div hs hs8)
  have hsub := norm_sub_norm_le (seriesQ (Complex.exp ((-s : ℝ) : ℂ)))
    (seriesQ (Complex.exp ((-s - 1 : ℝ) : ℂ)))
  rw [hb] at hsub
  linarith

end OMA.A257949Aux

open OMA.S_oeis_a257949 OMA.A257949Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257949.main) := by
  intro hmain
  obtain ⟨Γ, hΓ, n, w, f, c, hEq⟩ := hmain
  have : Γ.FiniteIndex := hΓ.finiteIndex
  obtain ⟨D, hD0, K, hD⟩ := modular_bound Γ n w f c
  have hmod : ∀ τ : UpperHalfPlane, τ.im ≤ 1 →
      ‖fermionicQSeries (Complex.exp (2 * Real.pi * Complex.I * τ))‖ ≤ D * (1 / τ.im) ^ K := by
    intro τ hτ
    rw [hEq τ]
    exact hD τ hτ
  have hlim := Real.tendsto_exp_div_pow_atTop K
  obtain ⟨x, hx1, hx2⟩ := ((hlim.eventually_ge_atTop
    (Real.exp (32 / 7) + D * (2 * Real.pi) ^ K + 1)).and
    (Filter.eventually_ge_atTop (8 : ℝ))).exists
  have hx0 : 0 < x := by linarith
  have hk := key_ineq D hD0 K hmod (s := 1 / x) (by positivity)
    (by rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith)
  have e1 : 1 / (1 / x) = x := by field_simp
  have e2 : 2 * Real.pi / (1 / x) = 2 * Real.pi * x := by field_simp
  rw [e1, e2, mul_pow] at hk
  have hxK : 1 ≤ x ^ K := one_le_pow₀ (by linarith)
  have hxK0 : 0 < x ^ K := by positivity
  rw [le_div_iff₀ hxK0] at hx1
  have hE : 0 ≤ Real.exp (32 / 7) := (Real.exp_pos _).le
  have h3 := mul_le_mul_of_nonneg_left hxK hE
  have e3 : (Real.exp (32 / 7) + D * (2 * Real.pi) ^ K + 1) * x ^ K
      = Real.exp (32 / 7) * x ^ K + D * (2 * Real.pi) ^ K * x ^ K + x ^ K := by ring
  rw [e3] at hx1
  have e4 : D * ((2 * Real.pi) ^ K * x ^ K) = D * (2 * Real.pi) ^ K * x ^ K := by ring
  rw [e4] at hk
  linarith
