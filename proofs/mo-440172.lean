import OMAStatements.S_mo_440172
import Mathlib

namespace OMA.W260

open Polynomial

noncomputable def P (m : ℕ) (c : Fin (m + 1) → ℂ) : ℂ[X] := ∑ i, C (c i) * X ^ (i : ℕ)

noncomputable def I (p : ℂ[X]) : ℝ := ∫ x in (0:ℝ)..1, ‖p.eval (x : ℂ)‖

lemma eval_P (m : ℕ) (c : Fin (m + 1) → ℂ) (t : ℂ) :
    (P m c).eval t = ∑ i, c i * t ^ (i : ℕ) := by
  simp [P, eval_finsetSum]

lemma eval_dP (m : ℕ) (c : Fin (m + 1) → ℂ) (t : ℂ) :
    (derivative (P m c)).eval t = ∑ i, c i * (i : ℂ) * t ^ ((i : ℕ) - 1) := by
  simp [P, derivative_X_pow, eval_finsetSum, mul_assoc]

lemma cont_I (m : ℕ) : Continuous (fun c => I (P m c)) := by
  unfold I
  simp only [eval_P]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

lemma cont_dI (m : ℕ) : Continuous (fun c => I (derivative (P m c))) := by
  unfold I
  simp only [eval_dP]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

lemma P_smul (m : ℕ) (t : ℂ) (c : Fin (m + 1) → ℂ) : P m (t • c) = C t * P m c := by
  simp [P, Finset.mul_sum, mul_assoc]

lemma I_Cmul (t : ℂ) (q : ℂ[X]) : I (C t * q) = ‖t‖ * I q := by
  simp [I, eval_mul, intervalIntegral.integral_const_mul]

lemma coeff_P (m : ℕ) (c : Fin (m + 1) → ℂ) (k : Fin (m + 1)) : (P m c).coeff k = c k := by
  simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    have : (k : ℕ) ≠ b := fun h => hb (Fin.ext h).symm
    simp [this]
  · simp

lemma I_pos (p : ℂ[X]) (hp : p ≠ 0) : 0 < I p := by
  unfold I
  have : ∃ c ∈ Set.Icc (0:ℝ) 1, 0 < ‖p.eval (c : ℂ)‖ := by
    by_contra h
    simp only [not_exists, not_and, not_lt] at h
    apply hp
    apply eq_zero_of_infinite_isRoot
    have hinf : (Set.Icc (0:ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
    have := hinf.image (f := fun x : ℝ => (x : ℂ)) (Complex.ofReal_injective.injOn)
    apply this.mono
    rintro _ ⟨x, hx, rfl⟩
    have := h x hx
    simp only [Set.mem_ofPred_eq, IsRoot.def]
    exact norm_le_zero_iff.1 this
  apply intervalIntegral.integral_pos (by norm_num)
  · exact (Continuous.continuousOn (by fun_prop))
  · intro x _; positivity
  · exact this

set_option maxHeartbeats 2000000 in
lemma base (m : ℕ) : ∃ C0 : ℝ, ∀ c : Fin (m + 1) → ℂ,
    I (derivative (P m c)) ≤ C0 * I (P m c) := by
  have hS : (Metric.sphere (0 : Fin (m + 1) → ℂ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨c0, hc0, hmin⟩ := (isCompact_sphere (0 : Fin (m + 1) → ℂ) 1).exists_isMinOn hS
    (cont_I m).continuousOn
  obtain ⟨c1, hc1, hmax⟩ := (isCompact_sphere (0 : Fin (m + 1) → ℂ) 1).exists_isMaxOn hS
    (cont_dI m).continuousOn
  have hc0ne : c0 ≠ 0 := by
    intro h; rw [h] at hc0; simp at hc0
  have hP0 : P m c0 ≠ 0 := by
    intro h; apply hc0ne; funext k
    have := coeff_P m c0 k
    rw [h] at this; simpa using this.symm
  have hδ := I_pos _ hP0
  refine ⟨I (derivative (P m c1)) / I (P m c0), fun c => ?_⟩
  by_cases hc : c = 0
  · subst hc
    have : P m 0 = 0 := by simp [P]
    simp [this, I]
  have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
  set u : Fin (m + 1) → ℂ := ((‖c‖⁻¹ : ℝ) : ℂ) • c with hu
  have hu1 : u ∈ Metric.sphere (0 : Fin (m + 1) → ℂ) 1 := by
    simp only [mem_sphere_iff_norm, sub_zero, hu, norm_smul]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
  have hcu : c = ((‖c‖ : ℝ) : ℂ) • u := by
    rw [hu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne']; simp
  clear_value u
  have e1 : I (P m c) = ‖c‖ * I (P m u) := by
    conv_lhs => rw [hcu, P_smul, I_Cmul]
    simp
  have e2 : I (derivative (P m c)) = ‖c‖ * I (derivative (P m u)) := by
    conv_lhs => rw [hcu, P_smul, derivative_C_mul, I_Cmul]
    simp
  have h1 : I (P m c0) ≤ I (P m u) := hmin hu1
  have h2 : I (derivative (P m u)) ≤ I (derivative (P m c1)) := hmax hu1
  have hI0 : 0 ≤ I (derivative (P m c1)) := by
    unfold I; exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  rw [e1, e2, div_mul_eq_mul_div, le_div_iff₀ hδ]
  generalize I (derivative (P m c1)) = D at *
  generalize I (derivative (P m u)) = A at *
  generalize I (P m c0) = B at *
  generalize I (P m u) = E at *
  generalize ‖c‖ = r at *
  have := mul_le_mul (mul_le_mul_of_nonneg_left h2 hn.le) h1 hδ.le (mul_nonneg hn.le hI0)
  linarith

lemma rep (m : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ m) : P m (fun i => p.coeff i) = p := by
  conv_rhs => rw [as_sum_range' p (m + 1) (by omega)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => monomial i (coeff p i))]
  simp [P, C_mul_X_pow_eq_monomial]

lemma scaled (m : ℕ) : ∃ C0 : ℝ, ∀ p : ℂ[X], p.natDegree ≤ m → ∀ a b : ℝ, a < b →
    ∫ x in a..b, ‖(derivative p).eval (x : ℂ)‖ ≤
      C0 / (b - a) * ∫ x in a..b, ‖p.eval (x : ℂ)‖ := by
  obtain ⟨C0, hC0⟩ := base m
  refine ⟨C0, fun p hp a b hab => ?_⟩
  have hba : (b - a) ≠ 0 := sub_ne_zero.2 hab.ne'
  set q := p.comp (C (a : ℂ) + C ((b - a : ℝ) : ℂ) * X) with hq
  have hqd : q.natDegree ≤ m := by
    refine (natDegree_comp_le).trans ?_
    have : (C (a : ℂ) + C ((b - a : ℝ) : ℂ) * X).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans ?_
      simp only [natDegree_C, zero_le, max_le_iff, true_and]
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    calc p.natDegree * _ ≤ m * 1 := Nat.mul_le_mul hp this
      _ = m := by ring
  have key := hC0 (fun i => q.coeff i)
  rw [rep m q hqd] at key
  have e1 : I q = (b - a)⁻¹ * ∫ x in a..b, ‖p.eval (x : ℂ)‖ := by
    unfold I
    have : ∀ t : ℝ, ‖q.eval (t : ℂ)‖ = ‖p.eval (((b - a) * t + a : ℝ) : ℂ)‖ := by
      intro t; rw [hq, eval_comp]; simp; ring_nf
    simp_rw [this]
    rw [intervalIntegral.integral_comp_mul_add (fun t => ‖p.eval (t : ℂ)‖) hba a]
    simp
  have e2 : I (derivative q) = ∫ x in a..b, ‖(derivative p).eval (x : ℂ)‖ := by
    unfold I
    have : ∀ t : ℝ, ‖(derivative q).eval (t : ℂ)‖ =
        (b - a) * ‖(derivative p).eval (((b - a) * t + a : ℝ) : ℂ)‖ := by
      intro t; rw [hq, derivative_comp, eval_mul, eval_comp, norm_mul]
      congr 1
      · simp only [derivative_add, derivative_C, derivative_mul, derivative_X, zero_add, zero_mul,
          mul_one, eval_C]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hab)]
      · simp; ring_nf
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (fun t => ‖(derivative p).eval (t : ℂ)‖) hba a]
    simp [hba]
  rw [e1, e2] at key
  calc _ ≤ C0 * ((b - a)⁻¹ * ∫ x in a..b, ‖p.eval (x : ℂ)‖) := key
    _ = _ := by ring

end OMA.W260

open OMA.W260 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_440172.main := by
  intro U hU m _ K _ hUK f _ hpoly
  obtain ⟨C0, hC0⟩ := scaled m
  refine ⟨C0, fun a b ha hab hb y hy => ?_⟩
  obtain ⟨p, hpd, hp⟩ := hpoly y hy
  have hmem : ∀ x ∈ Set.uIcc a b, ((x : ℂ), y) ∈ U := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    exact hUK x ⟨ha.trans hx.1, hx.2.trans hb⟩ y hy
  have h1 : ∫ x in a..b, ‖deriv (fun z : ℂ => f (z, y)) (x : ℂ)‖ =
      ∫ x in a..b, ‖(derivative p).eval (x : ℂ)‖ := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hopen : IsOpen {z : ℂ | (z, y) ∈ U} := hU.preimage (by fun_prop)
    have hev : (fun z : ℂ => f (z, y)) =ᶠ[nhds (x : ℂ)] (fun z => p.eval z) := by
      filter_upwards [hopen.mem_nhds (hmem x hx)] with z hz
      exact hp z hz
    simp only
    rw [hev.deriv_eq, Polynomial.deriv]
  have h2 : ∫ x in a..b, ‖f ((x : ℂ), y)‖ = ∫ x in a..b, ‖p.eval (x : ℂ)‖ := by
    apply intervalIntegral.integral_congr
    intro x hx
    simp only
    rw [hp _ (hmem x hx)]
  rw [h1, h2]
  exact hC0 p hpd a b hab
