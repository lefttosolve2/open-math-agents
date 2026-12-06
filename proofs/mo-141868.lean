import OMAStatements.S_mo_141868
import Mathlib

/-!
# Proof of OMA.S_mo_141868.main

Proves all three parts of `OMA.S_mo_141868.main`:
1. The pullback `(push t).symm (push t (v t))` equals `v t` identically, so it
   retains the derivative `dv` and its continuity.
2. Applying the chain rule (`HasFDerivAt.comp_hasDerivAt`) to `u (s, D s x) = v s x`
   yields `du t x (1, 0) + du t x (0, V t x) = dv t x`, whose continuity in `t`
   follows from continuity of `dv · x` even when the two summands are
   individually discontinuous.
3. Translating by any differentiable path `d` with discontinuous derivative `w`
   (`D t x = x + d t`, `u t x = x - d t`) gives an explicit realization where both
   `∂_t u = -w` and the velocity `V = w` are discontinuous yet their sum `-w + w = 0`
   is continuous.
-/

theorem OMA.solution : type_of% @OMA.S_mo_141868.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ K push v dv hv hdv u pullback
    have hp : pullback = v := funext fun t => (push t).symm_apply_apply (v t)
    rw [hp]
    refine ⟨hv, ?_⟩
    have hderiv : deriv v = dv := funext fun t => (hv t).deriv
    rw [hderiv]
    exact hdv
  · intro X E _ _ D V u v du dv huv hD hu hv hdv
    have heq : ∀ t x, du t x (1, 0) + du t x (0, V t x) = dv t x := by
      intro t x
      have hcomp : HasDerivAt (fun s => u (s, D s x)) (du t x (1, V t x)) t :=
        (hu t x).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hD t x))
      have hfun : (fun s => u (s, D s x)) = fun s => v s x := funext fun s => huv s x
      rw [hfun] at hcomp
      have huniq : du t x (1, V t x) = dv t x := hcomp.unique (hv t x)
      have hsplit : ((1 : ℝ), V t x) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), V t x) := by
        ext <;> simp
      rw [hsplit, (du t x).map_add] at huniq
      exact huniq
    refine ⟨heq, fun x => ?_⟩
    simp_rw [heq _ x]
    exact hdv x
  · intro d w hd0 hd hw_ncont D u
    refine ⟨fun x => by simp [D, hd0], fun t x => by simp [u, D], ?_, ?_, ?_, ?_, ?_⟩
    · intro t x
      exact (hd t).const_add x
    · intro t x
      exact (hd t).const_sub x
    · intro t x
      exact (hasDerivAt_id x).sub_const (d t)
    · intro hneg
      apply hw_ncont
      have h : w = -(fun t => -w t) := by
        ext t
        simp
      rw [h]
      exact hneg.neg
    · simpa [neg_add_cancel] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
