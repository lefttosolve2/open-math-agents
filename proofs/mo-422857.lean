import OMAStatements.S_mo_422857
import Mathlib


namespace OMA.MO422857

open Polynomial

/-- The polynomial `∑_{l ≤ n} a (n - l) X^l`. -/
noncomputable def poly (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ l ∈ Finset.range (n + 1), C (a (n - l)) * X ^ l

lemma eval_poly (n : ℕ) (a : ℕ → ℝ) (z : ℝ) :
    (poly n a).eval z = ∑ l ∈ Finset.range (n + 1), a (n - l) * z ^ l := by
  simp [poly, Polynomial.eval_finsetSum]

lemma coeff_poly (n : ℕ) (a : ℕ → ℝ) (k : ℕ) (hk : k ≤ n) :
    (poly n a).coeff k = a (n - k) := by
  simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hk'; simp at hk'; omega

lemma smooth_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2

lemma smooth_diff {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : Differentiable ℝ φ :=
  hφ.differentiable (by simp)

lemma deriv_poly_sum (n : ℕ) (a : ℕ → ℝ → ℝ) (ha : ∀ l, Differentiable ℝ (a l)) (z x : ℝ) :
    deriv (fun y => ∑ l ∈ Finset.range (n + 1), a (n - l) y * z ^ l) x
      = ∑ l ∈ Finset.range (n + 1), deriv (a (n - l)) x * z ^ l := by
  rw [deriv_fun_sum (fun i _ => ((ha (n - i)) x).mul_const _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [deriv_mul_const ((ha (n - i)) x)]

end OMA.MO422857

open OMA.MO422857 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_422857.main := by
  intro n u f g h hu hf hg hh _ e1 e2 e3 l hl1 hln x
  set q : ℝ → ℝ := fun x => 4 * u x - deriv (deriv u) x with hq
  have hfd : ∀ l, Differentiable ℝ (f l) := fun l => smooth_diff (hf l)
  have hgd : ∀ l, Differentiable ℝ (g l) := fun l => smooth_diff (hg l)
  have hhd : ∀ l, Differentiable ℝ (h l) := fun l => smooth_diff (hh l)
  -- coefficient relations
  have cf : ∀ k ≤ n, ∀ x, deriv (f k) x = 2 * (g k x - f k x) := by
    intro k hk x
    have hp : poly n (fun j => deriv (f j) x)
        = C 2 * (poly n (fun j => g j x) - poly n (fun j => f j x)) := by
      apply Polynomial.funext
      intro z
      simp only [eval_mul, eval_sub, eval_C, eval_poly]
      rw [← deriv_poly_sum n f hfd z x]
      exact e1 z x
    have := congrArg (fun P => Polynomial.coeff P (n - k)) hp
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub] at this
    rw [coeff_poly _ _ _ (by omega), coeff_poly _ _ _ (by omega),
      coeff_poly _ _ _ (by omega)] at this
    simpa [Nat.sub_sub_self hk] using this
  have cg : ∀ k < n, ∀ x, deriv (g (k + 1)) x = q x * f k x - h k x := by
    intro k hk x
    have hp : X * poly n (fun j => deriv (g j) x)
        = C (q x) * poly n (fun j => f j x) - poly n (fun j => h j x) := by
      apply Polynomial.funext
      intro z
      simp only [eval_mul, eval_sub, eval_C, eval_X, eval_poly]
      rw [← deriv_poly_sum n g hgd z x]
      exact e2 z x
    have := congrArg (fun P => Polynomial.coeff P (n - k)) hp
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
    simp only [hm, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_sub] at this
    rw [coeff_poly _ _ _ (by omega), coeff_poly _ _ _ (by omega),
      coeff_poly _ _ _ (by omega)] at this
    have h1 : n - m = k + 1 := by omega
    have h2 : n - (m + 1) = k := by omega
    rw [h1, h2] at this
    exact this
  have ch : ∀ k ≤ n, ∀ x, deriv (h k) x = 2 * h k x - 2 * q x * g k x := by
    intro k hk x
    have hp : poly n (fun j => deriv (h j) x)
        = C 2 * poly n (fun j => h j x) - C (2 * q x) * poly n (fun j => g j x) := by
      apply Polynomial.funext
      intro z
      simp only [eval_mul, eval_sub, eval_C, eval_poly]
      rw [← deriv_poly_sum n h hhd z x]
      rw [e3 z x]
    have := congrArg (fun P => Polynomial.coeff P (n - k)) hp
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub] at this
    rw [coeff_poly _ _ _ (by omega), coeff_poly _ _ _ (by omega),
      coeff_poly _ _ _ (by omega)] at this
    simpa [Nat.sub_sub_self hk] using this
  -- set k = l - 1
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set F := f (k + 1) with hF
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F := hf (k + 1)
  have hF1 := smooth_deriv hFs
  have hF2 := smooth_deriv hF1
  have hus := smooth_deriv hu
  have hus2 := smooth_deriv hus
  -- g (k+1) as a function
  have gk1 : g (k + 1) = fun x => F x + deriv F x / 2 := by
    funext y; have := cf (k + 1) hln y; rw [hF]; linarith
  have dg1 : ∀ y, deriv (g (k + 1)) y = deriv F y + deriv (deriv F) y / 2 := by
    intro y
    rw [gk1, deriv_fun_add (smooth_diff hFs y) ((smooth_diff hF1 y).div_const _),
      deriv_div_const]
  have dg1f : deriv (g (k + 1)) = fun y => deriv F y + deriv (deriv F) y / 2 := funext dg1
  have dg2 : ∀ y, deriv (deriv (g (k + 1))) y
      = deriv (deriv F) y + deriv (deriv (deriv F)) y / 2 := by
    intro y
    rw [dg1f, deriv_fun_add (smooth_diff hF1 y) ((smooth_diff hF2 y).div_const _),
      deriv_div_const]
  have hkf : h k = fun y => q y * f k y - deriv (g (k + 1)) y := by
    funext y; have := cg k (by omega) y; linarith
  have hqd : Differentiable ℝ q := by
    rw [hq]
    exact ((smooth_diff hu).const_mul 4).sub (smooth_diff hus2)
  have dq : ∀ y, deriv q y = 4 * deriv u y - deriv (deriv (deriv u)) y := by
    intro y
    rw [hq, deriv_fun_sub (((smooth_diff hu) y).const_mul 4) (smooth_diff hus2 y),
      deriv_const_mul _ ((smooth_diff hu) y)]
  have dg1d : Differentiable ℝ (deriv (g (k + 1))) := by
    rw [dg1f]; exact (smooth_diff hF1).add ((smooth_diff hF2).div_const _)
  have dh : ∀ y, deriv (h k) y
      = deriv q y * f k y + q y * deriv (f k) y - deriv (deriv (g (k + 1))) y := by
    intro y
    have hm : DifferentiableAt ℝ (fun y => q y * f k y) y := (hqd y).mul (hfd k y)
    rw [hkf, deriv_fun_sub hm (dg1d y), deriv_fun_mul (hqd y) (hfd k y)]
  have A := ch k (by omega) x
  have B := dh x
  have Cg := cg k (by omega) x
  have D := dg1 x
  have E := dg2 x
  have G := cf k (by omega) x
  have Q := dq x
  rw [← Q]
  linear_combination 2 * A - 2 * B + 4 * Cg - 4 * D + 2 * E + 2 * q x * G
