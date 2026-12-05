import OMAStatements.S_mo_428304
import Mathlib.Tactic

open OMA.S_mo_428304 Polynomial Filter Set
open scoped Topology

namespace MehlerEvaluation

private lemma kernelDeriv (x y u : ℝ) (h : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (kernel x y) (kernel x y u * (numerator x y).eval u / denominator.eval u) u := by
  have hq : 0 < 1-u^2 := by nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < 1+u by linarith [h.1])]
  have hp : 1+u ≠ 0 := by linarith [h.1]
  have v := hasDerivAt_id u
  have one' := hasDerivAt_const u (1 : ℝ)
  have q := one'.sub (v.pow 2)
  have a := ((q.log hq.ne').neg).div_const 2
  have b := (((v.const_mul 2).mul_const x).mul_const y).div (one'.add v) hp
  have c := ((v.pow 2).mul_const ((x-y)^2)).div q hq.ne'
  have d := ((a.add b).sub c).exp
  convert d using 1 <;> try rfl
  change kernel x y u * (numerator x y).eval u / denominator.eval u = _
  simp [kernel, numerator, denominator, div_eq_mul_inv] <;>
    field_simp [hq.ne', hp] <;> ring

private noncomputable def weight (x y : ℝ) : ℕ → ℝ → ℝ
  | 0, u => kernel x y u
  | n+1, u => weight x y n u / denominator.eval u

private lemma weightDeriv (x y u : ℝ) (h : u ∈ Ioo (-1 : ℝ) 1) (n : ℕ) :
    HasDerivAt (weight x y n)
      (weight x y (n+1) u * ((numerator x y).eval u - (n : ℝ)*denominator.derivative.eval u)) u := by
  have hq : 0 < 1-u^2 := by nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < 1+u by linarith [h.1])]
  have hd : denominator.eval u ≠ 0 := by simp [denominator, hq.ne']
  induction n with
  | zero =>
    convert kernelDeriv x y u h using 1 <;> simp [weight] <;> ring
  | succ n ih =>
    convert ih.div (denominator.hasDerivAt u) hd using 1 <;> try rfl
    simp only [weight, Nat.cast_succ]
    field_simp
    ring

private lemma formula (x y : ℝ) (n : ℕ) : ∀ u ∈ Ioo (-1 : ℝ) 1,
    iteratedDeriv n (kernel x y) u = weight x y n u * (coeffPoly x y n).eval u := by
  induction n with
  | zero => simp [weight, coeffPoly]
  | succ n ih =>
    intro u hu
    have near : iteratedDeriv n (kernel x y) =ᶠ[𝓝 u]
        fun v => weight x y n v * (coeffPoly x y n).eval v :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) fun v hv => ih v hv
    rw [iteratedDeriv_succ, near.deriv_eq]
    change deriv (weight x y n * fun v => (coeffPoly x y n).eval v) u = _
    rw [((weightDeriv x y u hu n).mul ((coeffPoly x y n).hasDerivAt u)).deriv]
    have hq : 0 < 1-u^2 := by nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < 1+u by linarith [hu.1])]
    have hd : denominator.eval u ≠ 0 := by simp [denominator, hq.ne']
    simp only [coeffPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, weight]
    field_simp
    ring

private lemma weight_eq (x y u : ℝ) (n : ℕ) :
    weight x y n u = kernel x y u / (denominator.eval u)^n := by
  induction n with
  | zero => simp [weight]
  | succ n ih => rw [weight, ih, div_div, pow_succ]

end MehlerEvaluation
open MehlerEvaluation

theorem OMA.solution : type_of% @OMA.S_mo_428304.main := by
  intro s x y u hlo hhi
  rw [formula x y s u ⟨hlo,hhi⟩, weight_eq, div_pow]
  simp [denominator]
  ring
