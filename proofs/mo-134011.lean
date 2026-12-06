import OMAStatements.S_mo_134011
import Mathlib

/-!
# MathOverflow 134011: polynomial solutions of the transport equation

1. Along a solution `y' = h(t, y)`, `φ(t) = L(t, y t)` has derivative `DL(1, h)` (chain rule). If this equals
   `L · h_y`, then `φ · exp(-∫ h_y)` has zero derivative on `(a, b)` and is continuous on `[a, b]`, so it is
   constant (mean value theorem). Conversely, the exponential formula forces the derivative.
2. Compare coefficients of `y^k`: `coeff (H * P') k = ∑ H_i P'_j` with `P'_j = P_{j+1} (j+1)`.
3. Let `m = deg_y H ≥ 2`, `n = deg_y P`. The coefficient of `y^(m+n-1)` gives `h_m p_n n = p_n h_m m`
   (the `x`-derivative term vanishes there), so `n = m`. If `n = 0`, the coefficient of `y^(m-1)`
   gives `p_0 h_m m = 0`, which is impossible.
4. `H = P = y^(N+1)` (independent of `x`) is a solution.
-/

namespace OMA.M134011

open Set Real Polynomial OMA.S_mo_134011

lemma coeff_dx (P : Bivar) (k : ℕ) : (dx P).coeff k = (P.coeff k).derivative := by
  rfl

lemma part2 (H P : Bivar) : dx P + H * P.derivative = P * H.derivative ↔
      ∀ k : ℕ, (P.coeff k).derivative +
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, H.coeff ij.1 * (P.coeff (ij.2+1) * (ij.2+1)) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, P.coeff ij.1 * (H.coeff (ij.2+1) * (ij.2+1)) := by
  rw [Polynomial.ext_iff]
  simp only [coeff_add, coeff_mul, coeff_derivative, coeff_dx]

lemma part3 (H P : Bivar) (hH : 2 ≤ H.natDegree) (hP : P ≠ 0)
    (hE : dx P + H * P.derivative = P * H.derivative) : P.natDegree = H.natDegree := by
  set m := H.natDegree with hm
  set n := P.natDegree with hn
  have hHm : H.coeff m ≠ 0 := by
    have : H ≠ 0 := by rintro rfl; simp [m] at hH
    exact leadingCoeff_ne_zero.mpr this
  have hPn : P.coeff n ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hHd : H.derivative.natDegree ≤ m - 1 := natDegree_derivative_le H
  have hPd : P.derivative.natDegree ≤ n - 1 := natDegree_derivative_le P
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exfalso
    have hP' : P.derivative = 0 := derivative_of_natDegree_zero h0
    have hc := congrArg (fun Q : Bivar => Q.coeff (0 + (m - 1))) hE
    simp only [hP', mul_zero, add_zero, coeff_dx] at hc
    have hz : P.coeff (0 + (m - 1)) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hz, derivative_zero, ← h0,
      coeff_mul_add_eq_of_natDegree_le le_rfl hHd, coeff_derivative] at hc
    have hm1 : ((m - 1 : ℕ) : Polynomial ℝ) + 1 = (m : Polynomial ℝ) := by
      rw [← Nat.cast_succ]; congr 1; omega
    rw [hm1] at hc
    have hmz : (m : Polynomial ℝ) ≠ 0 := by
      rw [Ne, Nat.cast_eq_zero]; omega
    have : P.coeff n * (H.coeff (m - 1 + 1) * (m : Polynomial ℝ)) ≠ 0 := by
      rw [show m - 1 + 1 = m by omega]
      exact mul_ne_zero hPn (mul_ne_zero hHm hmz)
    exact this hc.symm
  · have hc := congrArg (fun Q : Bivar => Q.coeff (m + (n - 1))) hE
    simp only [coeff_add, coeff_dx] at hc
    have hz : P.coeff (m + (n - 1)) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hz, derivative_zero, zero_add, coeff_mul_add_eq_of_natDegree_le le_rfl hPd,
      show m + (n - 1) = n + (m - 1) by omega, coeff_mul_add_eq_of_natDegree_le le_rfl hHd,
      coeff_derivative, coeff_derivative, show n - 1 + 1 = n by omega,
      show m - 1 + 1 = m by omega] at hc
    have hn1 : ((n - 1 : ℕ) : Polynomial ℝ) + 1 = (n : Polynomial ℝ) := by
      rw [← Nat.cast_succ]; congr 1; omega
    have hm1 : ((m - 1 : ℕ) : Polynomial ℝ) + 1 = (m : Polynomial ℝ) := by
      rw [← Nat.cast_succ]; congr 1; omega
    rw [hn1, hm1] at hc
    have key : (H.coeff m * P.coeff n) * (n : Polynomial ℝ) =
        (H.coeff m * P.coeff n) * (m : Polynomial ℝ) := by
      calc (H.coeff m * P.coeff n) * (n : Polynomial ℝ) = H.coeff m * (P.coeff n * n) := by ring
        _ = P.coeff n * (H.coeff m * m) := hc
        _ = _ := by ring
    have := mul_left_cancel₀ (mul_ne_zero hHm hPn) key
    exact_mod_cast this

lemma dx_X_pow (k : ℕ) : dx ((X : Bivar) ^ k) = 0 := by
  ext1 j
  rw [coeff_dx, coeff_X_pow]
  split_ifs <;> simp

lemma part4 (N : ℕ) : ∃ H P : Bivar, P ≠ 0 ∧ N < P.natDegree ∧
    dx P + H * P.derivative = P * H.derivative := by
  refine ⟨X ^ (N + 1), X ^ (N + 1), pow_ne_zero _ X_ne_zero, ?_, ?_⟩
  · rw [natDegree_X_pow]; omega
  · rw [dx_X_pow, zero_add, mul_comm]

lemma part1 (h L : ℝ × ℝ → ℝ) (hh : ContDiff ℝ 1 h) (hL : ContDiff ℝ 1 L)
    (y : ℝ → ℝ) (hyc : Continuous y) (a b : ℝ) (_hab : a < b)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (h (t, y t)) t) :
    ((∀ t ∈ Ioo a b, fderiv ℝ L (t, y t) (1, h (t, y t)) =
        L (t, y t) * vertical h (t, y t)) ↔
      (∀ t ∈ Icc a b, L (t, y t) = L (a, y a) *
        exp (∫ s in a..t, vertical h (s, y s)))) := by
  -- the integrand and its primitive
  set g : ℝ → ℝ := fun s => vertical h (s, y s) with hg
  have hgc : Continuous g := by
    have h1 : Continuous (fun z : ℝ × ℝ => fderiv ℝ h z) := hh.continuous_fderiv one_ne_zero
    have h2 : Continuous (fun z : ℝ × ℝ => vertical h z) :=
      h1.clm_apply continuous_const
    exact h2.comp (continuous_id.prodMk hyc)
  set I : ℝ → ℝ := fun t => ∫ s in a..t, g s with hI
  have hIder : ∀ t, HasDerivAt I (g t) t := fun t =>
    (hgc.integral_hasStrictDerivAt a t).hasDerivAt
  have hIa : I a = 0 := by simp [hI]
  set φ : ℝ → ℝ := fun t => L (t, y t) with hφ
  have hLd : Differentiable ℝ L := hL.differentiable one_ne_zero
  have hφc : Continuous φ := hL.continuous.comp (continuous_id.prodMk hyc)
  have hφder : ∀ t ∈ Ioo a b, HasDerivAt φ (fderiv ℝ L (t, y t) (1, h (t, y t))) t := by
    intro t ht
    have hγ : HasDerivAt (fun s => (s, y s)) ((1 : ℝ), h (t, y t)) t :=
      (hasDerivAt_id t).prodMk (hy t ht)
    exact (hLd (t, y t)).hasFDerivAt.comp_hasDerivAt t hγ
  constructor
  · intro hE t ht
    -- ψ = φ · exp(-I) is constant on [a, b]
    set ψ : ℝ → ℝ := fun s => φ s * exp (-I s) with hψ
    have hψc : Continuous ψ :=
      hφc.mul (continuous_exp.comp (continuous_neg.comp
        (continuous_iff_continuousAt.mpr fun s => (hIder s).continuousAt)))
    have hψder : ∀ s ∈ Ioo a b, HasDerivAt ψ 0 s := by
      intro s hs
      have h1 := (hφder s hs).mul ((hIder s).neg.exp)
      simp only [Pi.neg_apply] at h1
      have h0 : fderiv ℝ L (s, y s) (1, h (s, y s)) * exp (-I s) +
          φ s * (exp (-I s) * -g s) = 0 := by
        rw [hE s hs]; simp only [g, φ]; ring
      rw [h0] at h1
      exact h1
    rcases eq_or_lt_of_le ht.1 with hat | hat
    · subst hat; simp
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope ψ (fun _ => (0 : ℝ)) hat
        hψc.continuousOn (fun s hs => hψder s ⟨hs.1, hs.2.trans_le ht.2⟩)
      have hψeq : ψ t = ψ a := by
        have hne : t - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hat)
        field_simp at hc'
        linarith
      simp only [ψ, hIa, neg_zero, exp_zero, mul_one] at hψeq
      have : φ t = φ a * exp (I t) := by
        rw [← hψeq, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      simpa [φ, I, g] using this
  · intro hF t ht
    have hEq : φ =ᶠ[nhds t] fun s => L (a, y a) * exp (I s) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hF s (Ioo_subset_Icc_self hs)
    have h1 : HasDerivAt φ (L (a, y a) * (exp (I t) * g t)) t :=
      (((hIder t).exp).const_mul (L (a, y a))).congr_of_eventuallyEq hEq
    have h2 := (hφder t ht).unique h1
    rw [h2]
    have : φ t = L (a, y a) * exp (I t) := hF t (Ioo_subset_Icc_self ht)
    simp only [φ] at this
    rw [this]
    simp only [g]
    ring

theorem main_proof : type_of% @OMA.S_mo_134011.main :=
  ⟨fun h L hh hL y hyc a b hab hy => part1 h L hh hL y hyc a b hab hy,
   part2, part3, part4⟩

end OMA.M134011

theorem OMA.solution : type_of% @OMA.S_mo_134011.main := OMA.M134011.main_proof
