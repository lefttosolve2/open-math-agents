import OMAStatements.S_mo_134011
import Mathlib

namespace OMA.P134011

open Set Real Polynomial OMA.S_mo_134011
open Topology

theorem coeff_dx (P : Bivar) (k : ℕ) : (dx P).coeff k = Polynomial.derivative (P.coeff k) := by
  rfl

theorem part2 : ∀ H P : Bivar, dx P + H * P.derivative = P * H.derivative ↔
      ∀ k : ℕ, (P.coeff k).derivative +
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, H.coeff ij.1 * (P.coeff (ij.2+1) * (ij.2+1)) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, P.coeff ij.1 * (H.coeff (ij.2+1) * (ij.2+1)) := by
  intro H P
  rw [Polynomial.ext_iff]
  constructor <;> intro hh k <;>
    simpa [Polynomial.coeff_mul, Polynomial.coeff_derivative, coeff_dx] using hh k

theorem part4 : ∀ N : ℕ, ∃ H P : Bivar, P ≠ 0 ∧ N < P.natDegree ∧
      dx P + H * P.derivative = P * H.derivative := by
  intro N
  have hd : dx (X ^ (N + 1) : Bivar) = 0 := by
    ext k : 1
    rw [coeff_dx, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  refine ⟨X ^ (N + 1), X ^ (N + 1), pow_ne_zero _ X_ne_zero, ?_, ?_⟩
  · rw [natDegree_X_pow]; omega
  · rw [hd, zero_add]

theorem part3 : ∀ H P : Bivar, 2 ≤ H.natDegree → P ≠ 0 →
      dx P + H * P.derivative = P * H.derivative → P.natDegree = H.natDegree := by
  intro H P hH hP heq
  have hH0 : H ≠ 0 := by
    rintro rfl
    simp at hH
  have hlH : H.coeff H.natDegree ≠ 0 := by
    exact Polynomial.leadingCoeff_ne_zero.mpr hH0
  have hlP : P.coeff P.natDegree ≠ 0 := by
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have hcastH : (((H.natDegree - 1 : ℕ) : ℝ[X]) + 1) = (H.natDegree : ℝ[X]) := by
    have : H.natDegree - 1 + 1 = H.natDegree := by omega
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ[X]) this
  have hHne : (H.natDegree : ℝ[X]) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr; omega
  rcases Nat.eq_zero_or_pos P.natDegree with hp | hp
  · exfalso
    have hPC : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp
    have hc : P.coeff 0 ≠ 0 := by
      rw [hp] at hlP; exact hlP
    have h1 := congrArg (fun Q : Bivar => Q.coeff (H.natDegree - 1)) heq
    simp only [Polynomial.coeff_add, coeff_dx] at h1
    have hz : P.coeff (H.natDegree - 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hdP : Polynomial.derivative P = 0 := by
      rw [hPC, Polynomial.derivative_C]
    rw [hz, hdP, mul_zero, Polynomial.coeff_zero, Polynomial.derivative_zero, zero_add] at h1
    rw [hPC, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega),
      hcastH] at h1
    exact (mul_ne_zero hc (mul_ne_zero hlH hHne)) h1.symm
  · have hcastP : (((P.natDegree - 1 : ℕ) : ℝ[X]) + 1) = (P.natDegree : ℝ[X]) := by
      have : P.natDegree - 1 + 1 = P.natDegree := by omega
      exact_mod_cast congrArg (Nat.cast : ℕ → ℝ[X]) this
    have h1 := congrArg (fun Q : Bivar => Q.coeff (H.natDegree + (P.natDegree - 1))) heq
    simp only [Polynomial.coeff_add, coeff_dx] at h1
    have hz : P.coeff (H.natDegree + (P.natDegree - 1)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hA : (H * Polynomial.derivative P).coeff (H.natDegree + (P.natDegree - 1))
        = H.coeff H.natDegree * (P.coeff P.natDegree * (P.natDegree : ℝ[X])) := by
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le le_rfl
        (Nat.le_sub_one_of_lt (Polynomial.natDegree_derivative_lt (by omega))),
        Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega), hcastP]
    have hidx : H.natDegree + (P.natDegree - 1) = P.natDegree + (H.natDegree - 1) := by omega
    have hB : (P * Polynomial.derivative H).coeff (H.natDegree + (P.natDegree - 1))
        = P.coeff P.natDegree * (H.coeff H.natDegree * (H.natDegree : ℝ[X])) := by
      rw [hidx, Polynomial.coeff_mul_add_eq_of_natDegree_le le_rfl
        (Nat.le_sub_one_of_lt (Polynomial.natDegree_derivative_lt (by omega))),
        Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega), hcastH]
    rw [hz, Polynomial.derivative_zero, zero_add, hA, hB] at h1
    have h2 : (P.coeff P.natDegree * H.coeff H.natDegree)
        * ((P.natDegree : ℝ[X]) - (H.natDegree : ℝ[X])) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (mul_ne_zero hlP hlH)
    · exact Nat.cast_injective (sub_eq_zero.mp h3)

theorem part1 : ∀ (h L : ℝ × ℝ → ℝ), ContDiff ℝ 1 h → ContDiff ℝ 1 L →
      ∀ (y : ℝ → ℝ), Continuous y → ∀ a b : ℝ, a < b →
      (∀ t ∈ Ioo a b, HasDerivAt y (h (t,y t)) t) →
      ((∀ t ∈ Ioo a b, fderiv ℝ L (t,y t) (1,h (t,y t)) =
        L (t,y t) * vertical h (t,y t)) ↔
       (∀ t ∈ Icc a b, L (t,y t) = L (a,y a) *
        exp (∫ s in a..t, vertical h (s,y s)))) := by
  intro h L hh hL y hy a b hab hy'
  have hγ : Continuous (fun s : ℝ => (s, y s)) := continuous_id.prodMk hy
  have hq : Continuous (fun s : ℝ => vertical h (s, y s)) := by
    unfold vertical
    exact (((hh.continuous_fderiv one_ne_zero).comp hγ).clm_apply continuous_const)
  have hQ : ∀ t : ℝ, HasDerivAt (fun t => ∫ s in a..t, vertical h (s, y s))
      (vertical h (t, y t)) t := by
    intro t
    exact intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
  have hℓ : ∀ t ∈ Ioo a b, HasDerivAt (fun t => L (t, y t))
      (fderiv ℝ L (t, y t) (1, h (t, y t))) t := by
    intro t ht
    exact ((hL.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hy' t ht))
  have hℓc : Continuous (fun t => L (t, y t)) := hL.continuous.comp hγ
  have hQc : Continuous (fun t => ∫ s in a..t, vertical h (s, y s)) :=
    continuous_iff_continuousAt.mpr fun t => (hQ t).continuousAt
  constructor
  · intro hode t ht
    have hΦ : ∀ s ∈ Ioo a b, HasDerivAt
        (fun t => L (t, y t) * exp (-(∫ s in a..t, vertical h (s, y s)))) 0 s := by
      intro s hs
      have h1 : HasDerivAt (fun t => L (t, y t) * exp (-(∫ s in a..t, vertical h (s, y s))))
          (fderiv ℝ L (s, y s) (1, h (s, y s)) * exp (-(∫ u in a..s, vertical h (u, y u)))
            + L (s, y s) * (exp (-(∫ u in a..s, vertical h (u, y u))) * -vertical h (s, y s))) s :=
        (hℓ s hs).mul ((hQ s).neg.exp)
      refine h1.congr_deriv ?_
      rw [hode s hs]
      ring
    have hΦc : Continuous (fun t => L (t, y t) * exp (-(∫ s in a..t, vertical h (s, y s)))) :=
      hℓc.mul (Real.continuous_exp.comp hQc.neg)
    have key : L (t, y t) * exp (-(∫ s in a..t, vertical h (s, y s))) = L (a, y a) := by
      rcases eq_or_lt_of_le ht.1 with hat | hat
      · rw [← hat]
        simp
      · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope
          (fun t => L (t, y t) * exp (-(∫ s in a..t, vertical h (s, y s)))) (fun _ => 0) hat
          hΦc.continuousOn (fun s hs => hΦ s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
        have hne : t - a ≠ 0 := sub_ne_zero.mpr hat.ne'
        have h0 : (L (t, y t) * exp (-(∫ s in a..t, vertical h (s, y s)))
            - L (a, y a) * exp (-(∫ s in a..a, vertical h (s, y s)))) / (t - a) = 0 := hc'.symm
        rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one,
          div_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · linarith
        · exact absurd h0 hne
    rw [← key, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · intro hsol t ht
    have h1 : HasDerivAt (fun t => L (a, y a) * exp (∫ s in a..t, vertical h (s, y s)))
        (L (a, y a) * (exp (∫ s in a..t, vertical h (s, y s)) * vertical h (t, y t))) t :=
      ((hQ t).exp).const_mul _
    have h2 : (fun t => L (t, y t)) =ᶠ[𝓝 t]
        (fun t => L (a, y a) * exp (∫ s in a..t, vertical h (s, y s))) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hsol s ⟨hs.1.le, hs.2.le⟩
    have h3 := h1.congr_of_eventuallyEq h2
    rw [(hℓ t ht).unique h3, hsol t ⟨ht.1.le, ht.2.le⟩]
    ring

end OMA.P134011

theorem OMA.solution : type_of% @OMA.S_mo_134011.main := by
  exact ⟨OMA.P134011.part1, OMA.P134011.part2, OMA.P134011.part3, OMA.P134011.part4⟩
