import OMAStatements.S_mo_141868
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_141868.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ K push v dv hv hdv u pullback
    have hpb : pullback = v := funext fun t => (push t).symm_apply_apply (v t)
    rw [hpb]
    refine ⟨hv, ?_⟩
    have hd : deriv v = dv := funext fun t => (hv t).deriv
    rw [hd]
    exact hdv
  · intro X E _ _ D V u v du dv hcomp hD hu hv hdvc
    have key : ∀ t x, du t x (1, 0) + du t x (0, V t x) = dv t x := by
      intro t x
      have h1 : HasDerivAt (fun s => (s, D s x)) ((1 : ℝ), V t x) t :=
        (hasDerivAt_id t).prodMk (hD t x)
      have h2 := (hu t x).comp_hasDerivAt t h1
      have h3 : HasDerivAt (fun s => v s x) (du t x (1, V t x)) t := by
        have he : (u ∘ fun s => (s, D s x)) = fun s => v s x := by
          funext s
          exact hcomp s x
        rw [he] at h2
        exact h2
      have := h3.unique (hv t x)
      rw [← this, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    refine ⟨key, fun x => ?_⟩
    simp_rw [key]
    exact hdvc x
  · intro d w hd0 hdw hw D u
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      show x + d 0 = x
      rw [hd0, add_zero]
    · intro t x
      show x + d t - d t = x
      ring
    · intro t x
      exact (hdw t).const_add x
    · intro t x
      exact (hdw t).const_sub x
    · intro t x
      exact (hasDerivAt_id x).sub_const (d t)
    · intro h
      apply hw
      exact (continuous_neg.comp h).congr (fun t => by simp)
    · simp only [neg_add_cancel]
      exact continuous_const