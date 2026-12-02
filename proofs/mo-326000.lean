import OMAStatements.S_mo_326000
import Mathlib

namespace W257
open Polynomial

lemma amp_zero_of_lt (σ : ℝ) {k j : ℕ} (h : k < j) : OMA.S_mo_326000.amplitude σ k j = 0 := by
  simp [OMA.S_mo_326000.amplitude, Nat.choose_eq_zero_of_lt h]

lemma amp_zero (σ : ℝ) (k : ℕ) : OMA.S_mo_326000.amplitude σ k 0 = 1 := by
  simp [OMA.S_mo_326000.amplitude]

lemma amp_rec (σ : ℝ) (hσ : 0 < σ) (k j : ℕ) :
    ((2*j+2)*(2*j+1) : ℝ) * OMA.S_mo_326000.amplitude σ k (j+1) =
      4 * ((j:ℝ) - k) * ((j:ℝ) + k + σ + 1/2) * OMA.S_mo_326000.amplitude σ k j := by
  rcases lt_or_ge j k with hjk | hjk
  · have hc : ((k.choose (j+1) : ℕ) : ℝ) * ((j:ℝ)+1) = (k.choose j) * ((k:ℝ) - j) := by
      have := Nat.choose_succ_right_eq k j
      rw [← Nat.cast_sub hjk.le]; exact_mod_cast this
    have hp : 0 < (ascPochhammer ℝ j).eval (1/2 : ℝ) := ascPochhammer_pos _ _ (by norm_num)
    simp only [OMA.S_mo_326000.amplitude, ascPochhammer_succ_eval, pow_succ]
    have h2 : (1/2 : ℝ) + j ≠ 0 := by positivity
    generalize (ascPochhammer ℝ j).eval ((k:ℝ) + σ + 1/2) = P
    generalize (ascPochhammer ℝ j).eval (1/2 : ℝ) = Q at hp ⊢
    have hQ : Q ≠ 0 := hp.ne'
    have h3 : (2*(j:ℝ)+1) ≠ 0 := by positivity
    have key : ∀ X : ℝ, (2*(j:ℝ)+2)*(2*j+1) * (X / (Q*(1/2+j))) = 4 * X * ((j:ℝ)+1) / Q := by
      intro X; field_simp; ring
    rw [key, mul_div_assoc', div_left_inj' hQ]
    linear_combination (-4) * (-1 : ℝ) ^ j * P * ((k:ℝ) + σ + 1/2 + j) * hc
  · rw [amp_zero_of_lt σ (by omega : k < j + 1)]
    rcases eq_or_lt_of_le hjk with h | h
    · subst h; ring
    · rw [amp_zero_of_lt σ h]; ring

lemma coeff_even (σ : ℝ) (k i : ℕ) :
    (OMA.S_mo_326000.phi σ k).coeff (2*i) = OMA.S_mo_326000.amplitude σ k i := by
  rw [OMA.S_mo_326000.phi, finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_monomial, if_pos rfl]
  · intro b _ hb
    rw [coeff_monomial, if_neg (by omega)]
  · intro hi
    rw [coeff_monomial, if_pos rfl]
    exact amp_zero_of_lt σ (by simp at hi; omega)

lemma coeff_odd (σ : ℝ) (k i : ℕ) :
    (OMA.S_mo_326000.phi σ k).coeff (2*i+1) = 0 := by
  rw [OMA.S_mo_326000.phi, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro b _
  rw [coeff_monomial, if_neg (by omega)]

lemma coeff_X2 (p : ℝ[X]) (m : ℕ) :
    (X^2 * derivative (derivative p)).coeff m = p.coeff m * ((m:ℝ) * ((m:ℝ) - 1)) := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · obtain ⟨i, rfl⟩ : ∃ i, m = i + 2 := ⟨m - 2, by omega⟩
    rw [coeff_derivative, coeff_derivative, show i + 2 - 2 + 1 + 1 = i + 2 by omega]
    push_cast [show i + 2 - 2 = i by omega]; ring
  · interval_cases m <;> simp

lemma coeff_X1 (p : ℝ[X]) (m : ℕ) :
    (X * derivative p).coeff m = p.coeff m * (m:ℝ) := by
  rcases m with _ | i
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma ode (σ : ℝ) (hσ : 0 < σ) (k : ℕ) :
    let y := OMA.S_mo_326000.phi σ k
    (1 - X^2) * derivative (derivative y) =
      C (2*σ+2) * (X * derivative y) - C (4 * (k:ℝ) * (k + σ + 1/2)) * y := by
  intro y
  ext m
  have e1 : (1 - X^2) * derivative (derivative y) =
      derivative (derivative y) - X^2 * derivative (derivative y) := by ring
  rw [e1, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X2, coeff_X1,
    coeff_derivative, coeff_derivative]
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m
  · have := amp_rec σ hσ k i
    rw [show 2 * i + 1 + 1 = 2 * (i+1) by ring, coeff_even, coeff_even]
    push_cast
    linear_combination this
  · rw [show 2 * i + 1 + 1 + 1 = 2 * (i+1) + 1 by ring, coeff_odd, coeff_odd]
    ring

lemma G_ge (σ : ℝ) (hσ : 0 < σ) (k : ℕ) (x : ℝ) :
    (4 * (k:ℝ) * (k + σ + 1/2)) ≤
      (C (4 * (k:ℝ) * (k + σ + 1/2)) * (OMA.S_mo_326000.phi σ k * OMA.S_mo_326000.phi σ k) +
        (1 - X * X) * (derivative (OMA.S_mo_326000.phi σ k) *
          derivative (OMA.S_mo_326000.phi σ k))).eval x := by
  have hode := ode σ hσ k
  simp only at hode
  set y := OMA.S_mo_326000.phi σ k with hy
  set lam : ℝ := 4 * (k:ℝ) * (k + σ + 1/2) with hlam
  set G := C lam * (y * y) + (1 - X * X) * (derivative y * derivative y) with hG
  have hDG : derivative G = (2 * C (2*σ+2) - 2) * X * (derivative y * derivative y) := by
    rw [hG]
    simp only [derivative_add, derivative_mul, derivative_sub, derivative_one, derivative_X,
      derivative_C]
    linear_combination (2 * derivative y) * hode
  have hy0 : y.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, show (0:ℕ) = 2*0 from rfl, hy, coeff_even, amp_zero]
  have hG0 : lam ≤ G.eval 0 := by
    simp only [hG, eval_add, eval_mul, eval_C, hy0, eval_sub, eval_one, eval_X]
    nlinarith [sq_nonneg ((derivative y).eval 0)]
  have hderiv : ∀ t, deriv (fun x => G.eval x) t =
      (4*σ+2) * t * ((derivative y).eval t * (derivative y).eval t) := by
    intro t; rw [Polynomial.deriv, hDG]; simp only [eval_mul, eval_sub, eval_C, eval_X, eval_ofNat]; ring
  rcases le_total 0 x with hx | hx
  · have hm : MonotoneOn (fun x => G.eval x) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) G.continuous.continuousOn
        G.differentiable.differentiableOn
      intro t ht
      rw [interior_Ici] at ht
      rw [hderiv]
      have : 0 < t := ht
      have := mul_self_nonneg ((derivative y).eval t)
      positivity
    exact hG0.trans (hm Set.self_mem_Ici hx hx)
  · have hm : AntitoneOn (fun x => G.eval x) (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic 0) G.continuous.continuousOn
        G.differentiable.differentiableOn
      intro t ht
      rw [interior_Iic] at ht
      rw [hderiv]
      have ht' : t < 0 := ht
      have : 0 ≤ (4*σ+2) * ((derivative y).eval t * (derivative y).eval t) := by
        have := mul_self_nonneg ((derivative y).eval t); positivity
      nlinarith
    exact hG0.trans (hm hx Set.self_mem_Iic hx)

end W257

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_326000.main := by
  intro σ hσ a b ha hab hb
  set ψ : ℝ[X] := (X - C a) * (X - C a) * ((X - C b) * (X - C b)) with hψ
  set q : ℝ[X] := derivative ψ * (1 - X * X) + C (2*σ) * X * ψ with hq
  have hψnn : ∀ x, 0 ≤ ψ.eval x := by
    intro x; simp only [hψ, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  obtain ⟨K, hK⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun x => |4 * ψ.eval x| + |(derivative q).eval x|) (by fun_prop)
  set K' := max K 1 with hK'
  have hK'pos : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Iψ := ∫ x in a..b, ψ.eval x with hIψ
  have hIψpos : 0 < Iψ := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (ψ.continuous.intervalIntegrable _ _) _ hab
    intro x hx
    simp only [hψ, eval_mul, eval_sub, eval_X, eval_C]
    have h1 : 0 < x - a := by linarith [hx.1]
    have h2 : x - b < 0 := by linarith [hx.2]
    have := mul_pos h1 h1
    have := mul_pos_of_neg_of_neg h2 h2
    positivity
  refine ⟨min (b - a) (2 * Iψ / K'), lt_min (by linarith) (by positivity), ?_⟩
  intro k _
  simp_rw [sq_abs]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    apply (min_le_left _ _).trans
    simp [OMA.S_mo_326000.phi, W257.amp_zero]
  apply (min_le_right _ _).trans
  have hode := W257.ode σ hσ k
  simp only at hode
  set y := OMA.S_mo_326000.phi σ k with hy
  set lam : ℝ := 4 * (k:ℝ) * (k + σ + 1/2) with hlam
  have hlam1 : 1 ≤ lam := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    rw [hlam]; nlinarith
  set G := C lam * (y * y) + (1 - X * X) * (derivative y * derivative y) with hG
  set P2 := C 2 * ψ * (1 - X * X) * y * derivative y - q * (y * y) with hP2
  have hid : C 2 * ψ * G = derivative P2 + (C (4 * lam) * ψ + derivative q) * (y * y) := by
    rw [hG, hP2, hq]
    simp only [derivative_add, derivative_mul, derivative_sub, derivative_one, derivative_X,
      derivative_C, map_mul]
    simp only [map_add, map_mul, map_ofNat] at hode ⊢
    linear_combination (-2 * ψ * y) * hode
  have hP2a : P2.eval a = 0 := by
    simp [hP2, hq, hψ]
  have hP2b : P2.eval b = 0 := by
    simp [hP2, hq, hψ]
  have hint0 : ∫ x in a..b, (derivative P2).eval x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => P2.hasDerivAt x)
      ((derivative P2).continuous.intervalIntegrable _ _), hP2a, hP2b, sub_zero]
  have hcont : ∀ p : ℝ[X], IntervalIntegrable (fun x => p.eval x) MeasureTheory.volume a b :=
    fun p => p.continuous.intervalIntegrable _ _
  -- step 1
  have s1 : ∫ x in a..b, (2 * lam) * ψ.eval x ≤ ∫ x in a..b, (C 2 * ψ * G).eval x := by
    apply intervalIntegral.integral_mono_on hab.le ((hcont ψ).const_mul _) (hcont _)
    intro x _
    have hg := W257.G_ge σ hσ k x
    simp only [eval_mul, eval_C]
    rw [← hG] at hg
    nlinarith [hψnn x]
  have s2 : ∫ x in a..b, (C 2 * ψ * G).eval x =
      ∫ x in a..b, (C (4 * lam) * ψ + derivative q).eval x * (y.eval x * y.eval x) := by
    have h2 : IntervalIntegrable (fun x => (C (4 * lam) * ψ + derivative q).eval x *
        (y.eval x * y.eval x)) MeasureTheory.volume a b := by
      simpa only [eval_mul] using hcont ((C (4 * lam) * ψ + derivative q) * (y * y))
    simp only [hid, eval_add, eval_mul (p := (C (4 * lam) * ψ + derivative q))]
    rw [intervalIntegral.integral_add (hcont _) (by simpa only [eval_mul, eval_add] using h2), hint0, zero_add]
    simp only [eval_mul]
  have s3 : ∫ x in a..b, (C (4 * lam) * ψ + derivative q).eval x * (y.eval x * y.eval x) ≤
      ∫ x in a..b, (lam * K') * (y.eval x * y.eval x) := by
    apply intervalIntegral.integral_mono_on hab.le
    · simpa only [eval_mul] using hcont ((C (4 * lam) * ψ + derivative q) * (y * y))
    · exact (continuous_const.mul (y.continuous.mul y.continuous)).intervalIntegrable _ _
    intro x hx
    have hb := hK x (Set.Icc_subset_uIcc hx)
    rw [Real.norm_eq_abs] at hb
    have hb' : |4 * ψ.eval x| + |(derivative q).eval x| ≤ K' :=
      (le_abs_self _).trans (hb.trans (le_max_left _ _))
    have hyy := mul_self_nonneg (y.eval x)
    apply mul_le_mul_of_nonneg_right _ hyy
    simp only [eval_add, eval_mul, eval_C]
    have e1 := le_abs_self ((derivative q).eval x)
    have e2 : 0 ≤ 4 * ψ.eval x := by linarith [hψnn x]
    rw [abs_of_nonneg e2] at hb'
    have e3 := abs_nonneg ((derivative q).eval x)
    nlinarith
  rw [intervalIntegral.integral_const_mul] at s1 s3
  have key := s1.trans (s2.le.trans s3)
  have hfin : 2 * Iψ ≤ K' * ∫ x in a..b, y.eval x * y.eval x := by
    have : lam * (2 * Iψ) ≤ lam * (K' * ∫ x in a..b, y.eval x * y.eval x) := by
      nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  rw [div_le_iff₀ hK'pos]
  simp_rw [pow_two]
  linarith
