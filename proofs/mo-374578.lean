import OMAStatements.S_mo_374578
import Mathlib

-- Problem: mo-374578
-- Upstream: https://mathoverflow.net/questions/374578
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_374578
open OMA.S_mo_374578

variable {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedRing A] [NormedAlgebra ℝ A]

lemma action (F : P → A → P) (m : A →L[ℝ] A →L[ℝ] A)
    (h : ContDiff ℝ 2 (Function.uncurry F))
    (e : ∀ p, F p 1 = p) (r : ∀ g, m g 1 = g) (l : ∀ g, m 1 g = g)
    (a : ∀ p g k, F (F p g) k = F p (m g k)) (X Y : A) (p : P) :
    lieBracketVF (fundRight F X) (fundRight F Y) p =
      fundRight F (m X Y - m Y X) p := by
  have hf : ContDiff ℝ 2 (F p) :=
    h.comp (contDiff_const (c := p) |>.prodMk contDiff_id)
  have df := hf.differentiable (by norm_num)
  have dd : ContDiff ℝ 1 (fderiv ℝ (F p)) := hf.fderiv_right (by norm_num)
  have step (U V : A) :
      fderiv ℝ (fundRight F V) p (fundRight F U p) =
        fderiv ℝ (F p) 1 (m U V) + fderiv ℝ (fderiv ℝ (F p)) 1 U V := by
    have hv : ContDiff ℝ 1 (fundRight F V) :=
      h.fderiv_apply (f := F) contDiff_const contDiff_const (by norm_num)
    have eq : fundRight F V ∘ F p = fun g => fderiv ℝ (F p) g (m.flip V g) := by
      funext g
      have he : F (F p g) = F p ∘ m g := funext (a p g)
      unfold fundRight
      rw [Function.comp_apply, he, ((df (m g 1)).hasFDerivAt.comp 1 (m g).hasFDerivAt).fderiv, r]
      rfl
    have hh := ((hv.differentiable one_ne_zero _).hasFDerivAt.comp 1 (df 1).hasFDerivAt)
    rw [eq, e] at hh
    have hh' := ((dd.differentiable one_ne_zero 1).hasFDerivAt.clm_apply
      (m.flip V).hasFDerivAt)
    have z := congrArg (fun T : A →L[ℝ] P => T U) (hh.unique hh')
    change _ = _ + fderiv ℝ (fderiv ℝ (F p)) 1 U (m 1 V) at z
    rw [l] at z
    exact z
  have sym := (hf.contDiffAt (x := 1)).isSymmSndFDerivAt (by simp)
  unfold lieBracketVF
  rw [step, step, sym.eq X Y, add_sub_add_right_eq_sub]
  exact (map_sub (fderiv ℝ (F p) 1) _ _).symm

lemma principal (b : P) (g X : A) :
    fundRight principalRightAction X (b,g) = (0,g * X) := by
  have H := (hasFDerivAt_const (𝕜 := ℝ) b (1 : A)).prodMk
    (ContinuousLinearMap.mul ℝ A g).hasFDerivAt
  exact congrArg (fun T : A →L[ℝ] P × A => T X) H.fderiv

lemma vert {v : P × A} : v ∈ verticalSubspace ↔ v.1 = 0 := Iff.rfl

lemma onto (b : P) (g : Aˣ) (v : P × A) (hv : v ∈ verticalSubspace) :
    ∃ X : A, fundRight principalRightAction X (b,(g : A)) = v := by
  refine ⟨↑g⁻¹ * v.2, ?_⟩
  rw [principal, ← mul_assoc, Units.mul_inv, one_mul]
  exact Prod.ext (vert.mp hv).symm rfl

lemma dv (V : P × A → P × A) (h : ContDiff ℝ 1 V) (v : IsVerticalVF V)
    (u w : P × A) : fderiv ℝ V u w ∈ verticalSubspace := by
  have H := (h.differentiable one_ne_zero u).hasFDerivAt.fst
  rw [show (fun x => (V x).1) = fun _ => 0 from funext fun x => vert.mp (v x)] at H
  exact congrArg (fun T : P × A →L[ℝ] P => T w)
    (H.unique (hasFDerivAt_const (0 : P) u))

end OMA.Aux_mo_374578

open OMA.S_mo_374578 OMA.Aux_mo_374578

theorem OMA.solution : type_of% @OMA.S_mo_374578.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P A _ _ _ _ F h e a X Y p
    exact action F (ContinuousLinearMap.mul ℝ A) h e (mul_one) (one_mul) a X Y p
  · intro P A _ _ _ _ F h e a X Y p
    let G : P → A → P := fun q g => F g q
    have hg : ContDiff ℝ 2 (Function.uncurry G) :=
      h.comp (contDiff_snd.prodMk contDiff_fst)
    have H := action G (ContinuousLinearMap.mul ℝ A).flip hg e one_mul mul_one
      (fun q g k => a k g q) X Y p
    change _ = fderiv ℝ (G p) 1 (Y * X - X * Y) at H
    rw [← neg_sub, map_neg] at H
    refine ⟨H, ?_⟩
    change lieBracketVF (-(fundLeft F X)) (-(fundLeft F Y)) p = _
    unfold lieBracketVF
    simp only [fderiv_neg, Pi.neg_apply, neg_apply, map_neg, neg_neg]
    exact H
  · intro B A _ _ _ _ _
    have inj (b : B) (g : Aˣ) : Function.Injective (fun X : A =>
        fundRight principalRightAction X (b,(g : A))) := by
      intro X Y h
      simpa [principal, ← mul_assoc] using
        congrArg (fun v : B × A => (↑g⁻¹ : A) * v.2) h
    refine ⟨principal, ?_, ?_, ?_, ?_, ?_⟩
    · intro X ⟨b,g⟩
      rw [vert, principal]
    · intro b g
      refine ⟨inj b g, ?_⟩
      intro v hv
      obtain ⟨X,hX⟩ := onto b g v hv
      exact ⟨X,hX,fun Y hY => inj b g (hY.trans hX.symm)⟩
    · intro V W f h k v w
      exact ⟨fun u => Submodule.add_mem _ (v u) (w u),
        fun u => Submodule.smul_mem _ _ (v u),
        fun u => Submodule.sub_mem _ (dv W k w u _) (dv V h v u _)⟩
    · intro X Y h
      exact inj 0 1 (congrFun h (0,1))
    · refine ⟨fun _ => (0,1), contDiff_const, fun _ => vert.mpr rfl, ?_⟩
      intro X h
      have z := congrArg Prod.snd (congrFun h (0,0))
      simp [principal] at z
  · intro B A _ _ _ _ ω h b g u H
    let L : A → B × A := fun X => fundRight principalRightAction X u
    have hl (X : A) : ω u (L X) = X := h b g X
    have vl (X : A) : L X ∈ verticalSubspace := by
      unfold L u
      rw [vert, principal]
    have fix (v : B × A) (hv : v ∈ verticalSubspace) : L (ω u v) = v := by
      obtain ⟨X,rfl⟩ := onto b g v hv
      change L (ω u (L X)) = L X
      rw [hl]
    have hor (x : B × A) : x - L (ω u x) ∈ H := by
      change ω u _ = 0
      rw [map_sub, hl, sub_self]
    refine ⟨eq_bot_iff.mpr ?_, eq_top_iff.mpr ?_, ?_⟩
    · intro v hv
      have z : ω u v = 0 := hv.2
      have t := fix v hv.1
      rw [z] at t
      change v = 0
      rw [← t]
      exact map_zero (fderiv ℝ (principalRightAction u) 1)
    · intro x _
      exact Submodule.mem_sup.mpr ⟨_, vl (ω u x), _, hor x, add_sub_cancel ..⟩
    · intro X XV XH
      refine ⟨vl _, hor _, (add_sub_cancel ..).symm, ?_⟩
      intro v y hv hy he
      change ω u y = 0 at hy
      have t : v = XV := by
        change v = L (ω u (X u))
        rw [he, map_add, hy, add_zero, fix v hv]
      exact ⟨t, by unfold XH; rw [he, t, add_sub_cancel_left]⟩
  · norm_num [jordanNegId]
  · intro M h
    have a := congrFun (congrFun h 0) 0
    have b := congrFun (congrFun h 0) 1
    have c := congrFun (congrFun h 1) 0
    norm_num [matMul2, jordanNegId] at a b c
    have z : M 1 0 = 0 := by
      linear_combination M 0 1 * c - M 1 0 * b
    rw [z] at a
    nlinarith [sq_nonneg (M 0 0)]
