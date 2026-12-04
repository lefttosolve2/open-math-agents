import OMAStatements.S_mo_105044
import Mathlib

/-!
Pointwise, contracting the time part of a form by a horizontal vector V gives
eta((0,1), (V,0), ...), while the time part of the contraction by (V,0) gives eta((V,0), (0,1), ...):
these differ by a swap of two arguments, hence by a sign. The contraction is a continuous linear map,
so it commutes with the interval integral of the continuous integrand.
-/

theorem OMA.solution : type_of% @OMA.S_mo_105044.main := by
  intro E _ _ _ M _ _ _ n ω X hω x
  have hsw : ∀ (a b : E × ℝ) (w : Fin n → E × ℝ),
      Matrix.vecCons b (Matrix.vecCons a w) ∘ Equiv.swap 0 1 = Matrix.vecCons a (Matrix.vecCons b w) := by
    intro a b w
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · rw [Function.comp_apply, Equiv.swap_apply_left]
      simp
    · rw [Function.comp_apply, Fin.succ_zero_eq_one', Equiv.swap_apply_right]
      simp
    · have h0 : i.succ.succ ≠ 0 := Fin.succ_ne_zero _
      have h1 : i.succ.succ ≠ 1 := fun h =>
        Fin.succ_ne_zero i (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one'.symm))
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0 h1]
      simp only [Matrix.cons_val_succ]
  have stepA : ∀ (V : E) (η : OMA.S_mo_105044.Form (E × ℝ) (n + 2)),
      OMA.S_mo_105044.contract V (OMA.S_mo_105044.timePart η) =
        -(OMA.S_mo_105044.timePart (OMA.S_mo_105044.contract (V, (0 : ℝ)) η)) := by
    intro V η
    ext m
    have hL : OMA.S_mo_105044.contract V (OMA.S_mo_105044.timePart η) m =
        η (Matrix.vecCons ((0 : E), (1 : ℝ))
          (⇑(ContinuousLinearMap.inl ℝ E ℝ) ∘ Matrix.vecCons V m)) := rfl
    have hR : (-(OMA.S_mo_105044.timePart (OMA.S_mo_105044.contract (V, (0 : ℝ)) η))) m =
        -η (Matrix.vecCons (V, (0 : ℝ)) (Matrix.vecCons ((0 : E), (1 : ℝ))
          (⇑(ContinuousLinearMap.inl ℝ E ℝ) ∘ m))) := rfl
    have hc : ⇑(ContinuousLinearMap.inl ℝ E ℝ) ∘ Matrix.vecCons V m =
        Matrix.vecCons (V, (0 : ℝ)) (⇑(ContinuousLinearMap.inl ℝ E ℝ) ∘ m) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [hL, hR, hc, ← hsw]
    exact η.toAlternatingMap.map_swap _ (zero_ne_one : (0 : Fin (n + 2)) ≠ 1)
  have hint : IntervalIntegrable (fun t => OMA.S_mo_105044.timePart (ω x t))
      MeasureTheory.volume (0 : ℝ) 1 :=
    ((OMA.S_mo_105044.timePart (E := E) (n := n + 1)).continuous.comp (hω x)).intervalIntegrable 0 1
  have stepB : ∀ V : E, OMA.S_mo_105044.contract V (OMA.S_mo_105044.homotopy (ω x)) =
      -OMA.S_mo_105044.homotopy (fun t => OMA.S_mo_105044.contract (V, (0 : ℝ)) (ω x t)) := by
    intro V
    unfold OMA.S_mo_105044.homotopy
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hint]
    calc _ = ∫ t in (0 : ℝ)..1,
          -(OMA.S_mo_105044.timePart (OMA.S_mo_105044.contract (V, (0 : ℝ)) (ω x t))) :=
          intervalIntegral.integral_congr (fun t _ => stepA V (ω x t))
      _ = _ := intervalIntegral.integral_neg
  exact stepB _
