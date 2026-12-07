import OMAStatements.S_mo_302090

namespace OMA.S_mo_302090.Proof

open MeasureTheory

private lemma fderiv_sub_comp {n m : ℕ} {f : E n → ℝ} (hf : Differentiable ℝ f)
    (L : E m →L[ℝ] E n) (x : E n) (θ u : E m) :
    fderiv ℝ (fun a => f (x - L a)) θ u = -(fderiv ℝ f (x - L θ) (L u)) := by
  have h1 : HasFDerivAt (fun a => x - L a) (-L) θ := by
    have hconst : HasFDerivAt (fun _ : E m => x) (0 : E m →L[ℝ] E n) θ := hasFDerivAt_const x θ
    have hL : HasFDerivAt L L θ := L.hasFDerivAt
    have hsub := hconst.sub hL
    rw [zero_sub] at hsub
    exact hsub
  have h2 : HasFDerivAt f (fderiv ℝ f (x - L θ)) (x - L θ) := (hf (x - L θ)).hasFDerivAt
  have hcomp : HasFDerivAt (fun a => f (x - L a)) ((fderiv ℝ f (x - L θ)).comp (-L)) θ :=
    h2.comp θ h1
  rw [hcomp.fderiv]
  simp

private lemma parameterForm_eq_spatialForm {n m : ℕ} {f : E n → ℝ} (hf : Differentiable ℝ f)
    (L : E m →L[ℝ] E n) (θ u v : E m) :
    parameterForm f L θ u v = spatialForm f (L u) (L v) := by
  unfold parameterForm spatialForm
  have hpt : (fun x : E n =>
      fderiv ℝ (fun a => f (x - L a)) θ u *
        fderiv ℝ (fun a => f (x - L a)) θ v / f (x - L θ)) =
      (fun x : E n =>
        fderiv ℝ f (x - L θ) (L u) * fderiv ℝ f (x - L θ) (L v) / f (x - L θ)) := by
    ext x
    rw [fderiv_sub_comp hf L x θ u, fderiv_sub_comp hf L x θ v, neg_mul_neg]
  rw [hpt]
  exact integral_sub_right_eq_self
    (fun y : E n => fderiv ℝ f y (L u) * fderiv ℝ f y (L v) / f y) (L θ)

end OMA.S_mo_302090.Proof

theorem OMA.solution : type_of% @OMA.S_mo_302090.main := by
  refine ⟨fun n m f hf L θ u v =>
    OMA.S_mo_302090.Proof.parameterForm_eq_spatialForm hf L θ u v, ?_⟩
  intro n f hf b hint θ
  have hterm : ∀ i : Fin n,
      OMA.S_mo_302090.parameterForm f (ContinuousLinearMap.id ℝ (OMA.S_mo_302090.E n))
        θ (b i) (b i) =
        ∫ x : OMA.S_mo_302090.E n, (fderiv ℝ f x (b i)) ^ 2 / f x := by
    intro i
    rw [OMA.S_mo_302090.Proof.parameterForm_eq_spatialForm hf]
    unfold OMA.S_mo_302090.spatialForm
    simp only [ContinuousLinearMap.id_apply, sq]
  simp_rw [hterm]
  rw [← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint i)]
  congr 1
  ext x
  rw [Finset.sum_div]
