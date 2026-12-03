import OMAStatements.S_mo_396623
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_396623.main := by
  open MeasureTheory intervalIntegral in
  intro E _ _ _ f g φ D x t hφ hD hP hx hInt
  let F (s : ℝ) := φ (x s,t-s)
  have hF (s : ℝ) (hs : s ∈ Set.uIcc 0 t) :
      HasDerivAt F (D (x s,t-s) (g (x s),0)) s := by
    have ht : HasDerivAt (fun u : ℝ => t-u) (-1) s := by
      exact (hasDerivAt_id' s).const_sub t
    have hh := (hD (x s,t-s)).comp_hasDerivAt s ((hx s hs).prodMk ht)
    have he : (f (x s) + g (x s),(-1 : ℝ)) =
        (f (x s),(0 : ℝ)) + (g (x s),0) - (0,1) := by ext <;> simp
    rw [he,map_sub,map_add,hP] at hh
    simpa [F,Function.comp_def] using hh
  have hh := integral_eq_sub_of_hasDerivAt hF hInt
  simp only [F,sub_zero,sub_self,hφ] at hh
  exact (eq_add_of_sub_eq hh.symm).trans (add_comm _ _)
