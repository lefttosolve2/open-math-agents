import OMAStatements.S_mo_238861
open OMA.S_mo_238861
open Filter
open scoped Topology
namespace OMAAux_S_mo_238861
open Filter
open scoped Topology
theorem main_aux : ∀ (f g : ℝ → ℝ) (a : ℝ), DifferentiableAt ℝ f a →
    DifferentiableAt ℝ g a →
    (∀ x y, (f x*g y-f y*g x)/(x-y) = (f y*g x-f x*g y)/(y-x)) ∧
    Tendsto (fun x => (f x*g a-f a*g x)/(x-a)) (𝓝[≠] a)
      (𝓝 (deriv f a*g a-f a*deriv g a))  := by
  intro f g a hf hg
  constructor
  · intro x y
    have e1 : y - x = -(x - y) := by ring
    have e2 : f y*g x-f x*g y = -(f x*g y-f y*g x) := by ring
    rw [e1, e2, neg_div_neg_eq]
  · have h : HasDerivAt (fun x => f x*g a-f a*g x) (deriv f a*g a-f a*deriv g a) a :=
      (hf.hasDerivAt.mul_const (g a)).sub (hg.hasDerivAt.const_mul (f a))
    have := h.tendsto_slope
    refine this.congr fun x => ?_
    rw [slope_def_field]
    congr 1
    ring
end OMAAux_S_mo_238861

theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by exact @OMAAux_S_mo_238861.main_aux
