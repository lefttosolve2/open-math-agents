import OMAStatements.S_mo_141868
import Mathlib

/-!
First part: the pullback of the pushed-forward curve is the curve `v` itself, so its derivative is
`dv`. Second part: by the chain rule along `s ↦ (s, D s x)`, the function `s ↦ u (s, D s x)` has
derivative `du (1, V) = du (1, 0) + du (0, V)`; this function is `s ↦ v s x`, whose derivative is
`dv`, and derivatives are unique. Third part: direct computation with `D t x = x + d t` and
`u t x = x - d t`; if `-w` were continuous then so would be `w`, and `-w + w` is the zero function.
-/

theorem OMA.solution : type_of% @OMA.S_mo_141868.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ push v dv hv hdv _ pullback
    have hp : pullback = v := by
      funext t
      exact (push t).symm_apply_apply (v t)
    refine ⟨?_, ?_⟩
    · intro t
      rw [hp]
      exact hv t
    · have hd : deriv pullback = dv := by
        funext t
        rw [hp]
        exact (hv t).deriv
      rw [hd]
      exact hdv
  · intro _ _ _ _ D V u v du dv huv hD hu hv hc
    have key : ∀ t x, du t x (1, 0) + du t x (0, V t x) = dv t x := by
      intro t x
      have h1 : HasDerivAt (fun s : ℝ => (s, D s x)) ((1 : ℝ), V t x) t :=
        (hasDerivAt_id' t).prodMk (hD t x)
      have h2 : HasDerivAt (fun s : ℝ => u (s, D s x)) (du t x (1, V t x)) t :=
        (hu t x).comp_hasDerivAt t h1
      have h3 : (fun s : ℝ => u (s, D s x)) = fun s => v s x := by
        funext s
        exact huv s x
      rw [h3] at h2
      have h4 : du t x (1, V t x) = dv t x := h2.unique (hv t x)
      have h5 : du t x (1, 0) + du t x (0, V t x) = du t x (1, V t x) := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      rw [h5]
      exact h4
    exact ⟨key, fun x => (hc x).congr (fun t => (key t x).symm)⟩
  · intro d w hd0 hd hw _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      show x + d 0 = x
      rw [hd0, add_zero]
    · intro t x
      show x + d t - d t = x
      ring
    · intro t x
      exact (hd t).const_add x
    · intro t x
      exact (hd t).const_sub x
    · intro t x
      exact (hasDerivAt_id' x).sub_const (d t)
    · intro hc
      exact hw (hc.neg.congr (fun t => neg_neg (w t)))
    · exact continuous_const.congr (fun t => (neg_add_cancel (w t)).symm)
