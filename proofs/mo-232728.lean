import OMAStatements.S_mo_232728
import Mathlib

open OMA.S_mo_232728

theorem OMA.solution : type_of% @OMA.S_mo_232728.main := by
  intro a ha
  have hsq : a ^ 2 ≠ 0 := pow_ne_zero _ ha
  have hx : ∀ b : ℝ, b ≠ 0 → deriv (fun x : ℝ => (x+b)/((x+b)^2+0^2)) 0 = -1/b^2 := by
    intro b hb
    have hn : (0 + b)^2 + (0 : ℝ)^2 ≠ 0 := by simpa using (pow_ne_zero 2 hb)
    have hd := (((hasDerivAt_id (0 : ℝ)).add_const b).fun_div
      ((((hasDerivAt_id (0 : ℝ)).add_const b).pow 2).add_const (0^2)) hn).deriv
    simp only [id_eq, Pi.pow_apply] at hd
    rw [hd]
    field_simp
    <;> ring
  have hy : ∀ b : ℝ, b ≠ 0 → deriv (fun y : ℝ => y/((0+b)^2+y^2)) 0 = 1/b^2 := by
    intro b hb
    have hn : (0 + b)^2 + (0 : ℝ)^2 ≠ 0 := by simpa using (pow_ne_zero 2 hb)
    have hd := ((hasDerivAt_id (0 : ℝ)).fun_div
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_add ((0+b)^2)) hn).deriv
    simp only [id_eq, Pi.pow_apply] at hd
    rw [hd]
    field_simp
    <;> ring
  have hdx : ∀ b : ℝ, b ≠ 0 → DifferentiableAt ℝ (fun x : ℝ => (x+b)/((x+b)^2+0^2)) 0 := by
    intro b hb
    apply DifferentiableAt.div (by fun_prop) (by fun_prop)
    simpa using (pow_ne_zero 2 hb)
  have hdy : ∀ b : ℝ, b ≠ 0 → DifferentiableAt ℝ (fun y : ℝ => y/((0+b)^2+y^2)) 0 := by
    intro b hb
    apply DifferentiableAt.div (by fun_prop) (by fun_prop)
    simpa using (pow_ne_zero 2 hb)
  constructor
  · simp [Fx, neg_div]
  constructor
  · simp [Fy]
  constructor
  · have hh := ((hdx a ha).hasDerivAt.add (hdx (-a) (neg_ne_zero.mpr ha)).hasDerivAt).deriv
    change deriv (fun x : ℝ => (x+a)/((x+a)^2+0^2) + (x+(-a))/((x+(-a))^2+0^2)) 0 = _ at hh
    rw [hx a ha, hx (-a) (neg_ne_zero.mpr ha)] at hh
    have hc : -1/a^2 + -1/(-a)^2 = -2/a^2 := by simp; ring
    rw [hc] at hh
    simpa [Fx, sub_eq_add_neg] using hh
  constructor
  · have heq : (fun y => Fx a 0 y) = (fun _ : ℝ => 0) := by
      funext y
      simp [Fx, neg_div]
    rw [heq]
    simp
  constructor
  · simp [Fy]
  constructor
  · have hh := ((hdy a ha).hasDerivAt.add (hdy (-a) (neg_ne_zero.mpr ha)).hasDerivAt).deriv
    change deriv (fun y : ℝ => y/((0+a)^2+y^2) + y/((0+(-a))^2+y^2)) 0 = _ at hh
    rw [hy a ha, hy (-a) (neg_ne_zero.mpr ha)] at hh
    have hc : 1/a^2 + 1/(-a)^2 = 2/a^2 := by simp; ring
    rw [hc] at hh
    simpa [Fy, sub_eq_add_neg] using hh
  · exact mul_ne_zero (div_ne_zero (by norm_num) hsq) (div_ne_zero (by norm_num) hsq)