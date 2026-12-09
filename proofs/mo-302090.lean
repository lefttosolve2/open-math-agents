import OMAStatements.S_mo_302090
import Mathlib

open OMA.S_mo_302090

theorem OMA.solution : type_of% @OMA.S_mo_302090.main := by
  have key : ∀ (n m : ℕ) (f : E n → ℝ), Differentiable ℝ f →
      ∀ (L : E m →L[ℝ] E n) (θ u v : E m),
        parameterForm f L θ u v = spatialForm f (L u) (L v) := by
    intro n m f hf L θ u v
    have hd : ∀ x : E n, ∀ w, fderiv ℝ (fun a => f (x - L a)) θ w = -(fderiv ℝ f (x - L θ) (L w)) := by
      intro x w
      have h := (hf (x - L θ)).hasFDerivAt.comp θ ((hasFDerivAt_const x θ).sub L.hasFDerivAt)
      rw [show (fun a => f (x - L a)) = f ∘ ((fun _ => x) - ⇑L) from rfl, h.fderiv]
      simp
    unfold parameterForm spatialForm
    simp only [hd, neg_mul_neg]
    exact MeasureTheory.integral_sub_right_eq_self (fun x => fderiv ℝ f x (L u) * fderiv ℝ f x (L v) / f x) (L θ)
  refine ⟨key, ?_⟩
  intro n f hf b hint θ
  rw [Finset.sum_congr rfl (fun i _ => key n n f hf (ContinuousLinearMap.id ℝ _) θ (b i) (b i))]
  unfold spatialForm
  have e : (fun x : E n => (∑ i, (fderiv ℝ f x (b i)) ^ 2) / f x) =
      fun x => ∑ i, fderiv ℝ f x (ContinuousLinearMap.id ℝ _ (b i)) * fderiv ℝ f x (ContinuousLinearMap.id ℝ _ (b i)) / f x := by
    funext x; rw [Finset.sum_div]; congr 1; funext i; simp [sq]
  rw [e, MeasureTheory.integral_finset_sum]
  intro i _
  simpa [sq] using hint i
