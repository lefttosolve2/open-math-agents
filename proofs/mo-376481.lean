import OMAStatements.S_mo_376481
import Mathlib

open OMA.S_mo_376481 MvPolynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_376481.main := by
  constructor
  · intro h
    let g : MvPolynomial (Fin 2) ℝ := (X 0 - C (1 / 2)) ^ 2
    have hv (x y : ℝ) : eval ![x, y] g = (x - 1 / 2) ^ 2 := by simp [g]
    have hg := (h 0 1 0 1 (by norm_num) (by norm_num) g).mp
      (fun x y _ _ _ _ => by rw [hv]; positivity)
    obtain ⟨S, w, hw, he⟩ := hg
    let term (e : ℕ × ℕ × ℕ × ℕ) : ℝ :=
      w e * (1 / 2) ^ e.1 * (1 / 2) ^ e.2.1 * (1 / 2) ^ e.2.2.1 * (1 / 2) ^ e.2.2.2
    have hmid : ∑ e ∈ S, term e = 0 := by
      have he' := he (1 / 2) (1 / 2)
      rw [hv, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he'
      simpa only [term, sub_zero, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] using he'.symm
    have hnonneg (e : ℕ × ℕ × ℕ × ℕ) (he : e ∈ S) : 0 ≤ term e := by
      have hw' := hw e he
      unfold term
      positivity
    have hzero (e : ℕ × ℕ × ℕ × ℕ) (he : e ∈ S) : w e = 0 := by
      have hh := (sum_eq_zero_iff_of_nonneg hnonneg).mp hmid e he
      by_contra hn
      exact (show 0 < term e by
        have hw' : 0 < w e := (hw e he).lt_of_ne (Ne.symm hn)
        unfold term
        positivity).ne' hh
    have hz := he 0 0
    rw [hv, Finset.sum_eq_zero (fun e he => by simp [hzero e he])] at hz
    norm_num at hz
  · intro h
    let g : MvPolynomial (Fin 2) ℝ := X 0
    have hg : Rep (fun t => 0 < t) 0 1 0 1 g := by
      refine ⟨{(1, 0, 0, 0)}, fun _ => 1, fun _ _ => by norm_num, ?_⟩
      intro x y
      simp [g]
    have hc := (h 0 1 0 1 (by norm_num) (by norm_num) g).mpr hg
      0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp [g] at hc
