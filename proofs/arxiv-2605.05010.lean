import OMAStatements.S_arxiv_2605_05010
import Mathlib

-- Credit: @Oceanswave

namespace OMA.Sub6B56_Arxiv260505010

open OMA.S_arxiv_2605_05010

private lemma hd_pow2 {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun u => f u ^ 2) (2 * f t * f') t := by
  have h2 := (h.fun_mul h).congr_deriv (by ring : f' * f t + f t * f' = 2 * f t * f')
  have heq : (fun u => f u * f u) = (fun u => f u ^ 2) := funext fun u => (sq (f u)).symm
  rwa [heq] at h2

private lemma hd_pow3 {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun u => f u ^ 3) (3 * f t ^ 2 * f') t := by
  have h3 := ((hd_pow2 h).fun_mul h).congr_deriv
    (by ring : 2 * f t * f' * f t + f t ^ 2 * f' = 3 * f t ^ 2 * f')
  have heq : (fun u => f u ^ 2 * f u) = (fun u => f u ^ 3) := funext fun u => by ring
  rwa [heq] at h3

private lemma hd_pow4 {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun u => f u ^ 4) (4 * f t ^ 3 * f') t := by
  have h4 := (hd_pow2 (hd_pow2 h)).congr_deriv
    (by ring : 2 * f t ^ 2 * (2 * f t * f') = 4 * f t ^ 3 * f')
  have heq : (fun u => (f u ^ 2) ^ 2) = (fun u => f u ^ 4) := funext fun u => by ring
  rwa [heq] at h4

private lemma hd_pow6 {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun u => f u ^ 6) (6 * f t ^ 5 * f') t := by
  have h6 := (hd_pow3 (hd_pow2 h)).congr_deriv
    (by ring : 3 * (f t ^ 2) ^ 2 * (2 * f t * f') = 6 * f t ^ 5 * f')
  have heq : (fun u => (f u ^ 2) ^ 3) = (fun u => f u ^ 6) := funext fun u => by ring
  rwa [heq] at h6

private theorem main_proof : type_of% @OMA.S_arxiv_2605_05010.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y t hdom hx hy
    have hnum := (hd_pow2 hx).fun_add (hd_pow2 hy)
    have hden := (hasDerivAt_const t (1 : ℝ)).fun_add ((hx.const_mul 2).fun_mul hy)
    refine (hnum.fun_div hden hdom).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    ring
  · intro x y t hdom hx hy
    have hnum := hd_pow2 ((hd_pow2 hx).fun_add (hd_pow2 hy))
    have hden := (hasDerivAt_const t (1 : ℝ)).fun_add ((hx.const_mul 4).fun_mul hy)
    refine (hnum.fun_div hden hdom).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    ring
  · intro x y t hdom hx hy
    have hnum := (((hd_pow2 hx).fun_add (hd_pow2 hy)).fun_sub
      ((hd_pow4 hx).const_mul 4)).fun_add ((hd_pow6 hx).const_mul 4)
    have hden := hd_pow3 ((hasDerivAt_const t (-1 : ℝ)).fun_add ((hd_pow2 hx).const_mul 3))
    refine (hnum.fun_div hden (pow_ne_zero 3 hdom)).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    ring
  · intro x y t _ hx hy
    have hnum := (((hd_pow2 hx).fun_add (hd_pow2 hy)).fun_add
      ((hd_pow4 hx).const_mul 4)).fun_add ((hd_pow6 hx).const_mul 4)
    have hden := hd_pow3 ((hasDerivAt_const t (1 : ℝ)).fun_add ((hd_pow2 hx).const_mul 3))
    have hne : (1 + 3 * x t ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 (by nlinarith [sq_nonneg (x t)])
    refine (hnum.fun_div hden hne).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    ring
  · intro A B C D ω hD _ x y t _ hx hy
    have ht1 := (hd_pow2 ((hx.const_mul D).fun_add (hy.const_mul A))).const_mul 4
    have ht2 := ((hx.const_mul C).fun_sub (hy.const_mul B)).const_mul (8 * D)
    have ht3 := (hd_pow2 hy).mul_const (ω ^ 2)
    refine ((ht1.fun_add ht2).fun_add ht3).congr_deriv ?_
    have h4D : (4 * D : ℝ) ≠ 0 := by linarith
    have hcancel : 4 * D * ((4 * A ^ 2 + ω ^ 2) / (4 * D)) = 4 * A ^ 2 + ω ^ 2 :=
      mul_div_cancel₀ _ h4D
    linear_combination (-2 * (D * x t + A * y t) * y t - 2 * C * y t) * hcancel

end OMA.Sub6B56_Arxiv260505010

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05010.main :=
  OMA.Sub6B56_Arxiv260505010.main_proof
