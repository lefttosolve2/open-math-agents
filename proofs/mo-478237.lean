import OMAStatements.S_mo_478237
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory OMA.S_mo_478237

theorem OMA.solution : type_of% @OMA.S_mo_478237.main := by
  intro X _ μ _ F t L K a b u v M c m A B hM hc hm ma mb angles ra rb slope ang par
    f g hf hg mf mg ea eb
  have ha := hm.trans_le ma
  have hb := hm.trans_le mb
  have root : c*|u-v| ≤ M*|L-K| := by
    rw [ra,zero_sub,abs_neg] at slope
    rw [rb,sub_zero] at ang
    exact slope.trans (ang.trans (mul_le_mul_of_nonneg_left angles hM))
  let C := (M^2/c)*|L-K|
  have point (x) : (f x-g x)^2 ≤ C^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    apply (abs_max_sub_max_le_abs _ _ _).trans
    apply (par x).trans
    unfold C
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left root hM]
  have hdiff : Integrable (fun x => (f x-g x)^2) μ := by
    refine Integrable.mono' (integrable_const (C^2)) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact point x)
  have bd := integral_mono hdiff (integrable_const (C^2)) point
  rw [integral_const,smul_eq_mul] at bd
  have eq : (fun x => (f x/A-g x/B)^2) = fun x =>
      ((f x-g x)^2+(B/A-1)*f x^2+(A/B-1)*g x^2)/(A*B) := by
    funext x
    field_simp
    ring
  have sum : Integrable (fun x => (f x-g x)^2+(B/A-1)*f x^2) μ := hdiff.add (hf.const_mul (B/A-1))
  rw [eq,integral_div,integral_add sum (hg.const_mul (A/B-1)),
    integral_add hdiff (hf.const_mul (B/A-1)),integral_const_mul,integral_const_mul,ea,eb]
  calc
    _ ≤ μ.real Set.univ*C^2/(A*B) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [show (B/A-1)*A^2 = B*A-A^2 by field_simp,
        show (A/B-1)*B^2 = A*B-B^2 by field_simp]
      nlinarith [sq_nonneg (A-B)]
    _ ≤ μ.real Set.univ*C^2/(m*m) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul ma mb hm.le ha.le)
    _ = _ := by unfold C; field_simp
