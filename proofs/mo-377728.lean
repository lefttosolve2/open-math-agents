import OMAStatements.S_mo_377728
import Mathlib
open OMA.S_mo_377728
noncomputable section

private def plane : E2 →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin 3 =>
      if h : i.val < 2 then EuclideanSpace.proj (⟨i.val, h⟩ : Fin 2)
      else 0))

private lemma plane_apply (u : E2) :
    plane u = WithLp.toLp 2 ![u 0, u 1, 0] := by
  ext i
  fin_cases i <;> simp [plane, ContinuousLinearMap.pi]

private lemma plane_inner (u v : E2) :
    inner ℝ (plane u) (plane v) = inner ℝ u v := by
  simp [plane_apply, PiLp.inner_apply, Fin.sum_univ_succ]

private def normal : E2 → E3 := fun _ => EuclideanSpace.single 2 1

private lemma second_zero (p u v : E2) : second plane normal p u v = 0 := by
  change -inner ℝ ((fderiv ℝ (fun _ : E2 => EuclideanSpace.single 2 1) p) u)
    ((fderiv ℝ (plane : E2 → E3) p) v) = 0
  rw [(hasFDerivAt_const (EuclideanSpace.single 2 1 : E3) p).fderiv]
  simp

 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377728.main) := by
  intro claim
  have inj : Function.Injective (plane : E2 → E3) := by
    intro u v h
    have h0 := congrArg (fun x : E3 => x 0) h
    have h1 := congrArg (fun x : E3 => x 1) h
    ext i
    fin_cases i <;> simpa [plane_apply] using (by assumption)
  have iso : ∀ p u v, inner ℝ (fderiv ℝ plane p u) (fderiv ℝ plane p v) = inner ℝ u v := by
    intros
    simpa using plane_inner _ _
  have unit : ∀ p, ‖normal p‖ = 1 := by
    intro p
    simp [normal]
  have orth : ∀ p u, inner ℝ (normal p) (fderiv ℝ plane p u) = 0 := by
    intro p u
    simp [normal, plane_apply, EuclideanSpace.inner_single_left]
  have minimal : ∀ p, ∑ i : Fin 2, second plane normal p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
    intro p
    simp [second_zero]
  obtain ⟨r, hr, h⟩ := claim plane normal plane.contDiff contDiff_const inj iso unit orth minimal 0 (second_zero 0)
  let q : E2 := EuclideanSpace.single 0 (r / 2)
  have hdist : dist q 0 < r := by
    simp [q, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr]
    linarith
  have heq := h q hdist (second_zero q)
  have hc := congrArg (fun x : E2 => x 0) heq
  have hc' : r / 2 = 0 := by
    simpa [q, PiLp.single_apply] using hc
  linarith
end
