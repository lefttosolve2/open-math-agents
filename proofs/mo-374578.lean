import OMAStatements.S_mo_374578
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_374578 ContinuousLinearMap

namespace OMA.P_mo_374578

variable {P A B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedRing A] [NormedAlgebra ℝ A]

theorem action (Φ : P → A → P) (m : A →L[ℝ] A →L[ℝ] A)
    (hs : ContDiff ℝ 2 (fun q : P × A => Φ q.1 q.2))
    (hu : ∀ p, Φ p 1 = p) (hm : ∀ x, m 1 x = x) (hm' : ∀ x, m x 1 = x)
    (ha : ∀ p g h, Φ (Φ p g) h = Φ p (m g h))
    (X Y : A) (p : P) :
    lieBracketVF (fundRight Φ X) (fundRight Φ Y) p = fundRight Φ (m X Y - m Y X) p := by
  have horbit (q : P) : ContDiff ℝ 2 (Φ q) :=
    hs.comp (contDiff_const.prodMk contDiff_id)
  have hv (Z : A) : Differentiable ℝ (fundRight Φ Z) :=
    (hs.fderiv_apply (g := fun _ => 1) (k := fun _ => Z)
      contDiff_const contDiff_const (n := 1) (by norm_num)).differentiable one_ne_zero
  have hd (Z W : A) :
      fderiv ℝ (fundRight Φ W) p (fundRight Φ Z p) =
        fderiv ℝ (Φ p) 1 (m Z W) + fderiv ℝ (fderiv ℝ (Φ p)) 1 Z W := by
    have he : (fun g => fundRight Φ W (Φ p g)) = fun g => fderiv ℝ (Φ p) g (m g W) := by
      funext g
      have hh : Φ (Φ p g) = Φ p ∘ m g := funext (ha p g)
      unfold fundRight
      rw [hh, (((horbit p).differentiable (by norm_num) (m g 1)).hasFDerivAt.comp
        1 (m g).hasFDerivAt).fderiv]
      simp [hm']
    have h₁ := (hv W (Φ p 1)).hasFDerivAt.comp 1
      ((horbit p).differentiable (by norm_num) 1).hasFDerivAt
    have h₂ := (((horbit p).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero 1).hasFDerivAt.clm_apply (m.flip W).hasFDerivAt
    have hc := h₁.fderiv
    change fderiv ℝ (fun g => fundRight Φ W (Φ p g)) 1 = _ at hc
    rw [he] at hc
    rw [show fderiv ℝ (fun g => fderiv ℝ (Φ p) g (m g W)) 1 = _ from
      (by simpa only [flip_apply] using h₂.fderiv)] at hc
    have h := (DFunLike.congr_fun hc Z).symm
    simpa [fundRight, hu, hm] using h
  have hsym := ((horbit p).contDiffAt (x := (1 : A))).isSymmSndFDerivAt (by simp)
  rw [lieBracketVF, hd X Y, hd Y X, hsym.eq X Y, fundRight, map_sub]
  abel

theorem principal (b : B) (g X : A) :
    fundRight principalRightAction X (b, g) = (0, g * X) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) b (1 : A)).prodMk ((ContinuousLinearMap.mul ℝ A g).hasFDerivAt (x := 1))
  exact DFunLike.congr_fun h.fderiv X

theorem vertical (v : B × A) : v ∈ verticalSubspace ↔ v.1 = 0 := Iff.rfl

theorem recover (b : B) (g : Aˣ) (v : B × A) (hv : v ∈ verticalSubspace) :
    fundRight principalRightAction ((↑g⁻¹ : A) * v.2) (b, (g : A)) = v := by
  rw [principal, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  exact Prod.ext ((vertical v).mp hv).symm rfl

theorem principal_inj (b : B) (g : Aˣ) :
    Function.Injective (fun X : A => fundRight principalRightAction X (b, (g : A))) := by
  intro x y h
  have hh := congrArg (fun v : B × A => (↑g⁻¹ : A) * v.2) h
  simpa only [principal, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using hh

theorem deriv_vertical (V : B × A → B × A) (hd : ContDiff ℝ 1 V) (hv : IsVerticalVF V)
    (u w : B × A) : (fderiv ℝ V u w).1 = 0 := by
  have h := (ContinuousLinearMap.fst ℝ B A).hasFDerivAt.comp u
    (hd.differentiable one_ne_zero u).hasFDerivAt
  have he : (fun x => (V x).1) = fun _ => (0 : B) := funext fun x => (vertical _).mp (hv x)
  have hh := h.fderiv
  change fderiv ℝ (fun x => (V x).1) u = _ at hh
  rw [he, fderiv_const_apply] at hh
  exact (DFunLike.congr_fun hh w).symm

end OMA.P_mo_374578

open OMA.P_mo_374578

theorem OMA.solution : type_of% @OMA.S_mo_374578.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P A _ _ _ _ Φ hs hu ha X Y p
    exact action Φ (ContinuousLinearMap.mul ℝ A) hs hu (by simp [mul_apply']) (by simp [mul_apply']) ha X Y p
  · intro M A _ _ _ _ Ψ hs hu ha X Y p
    let Φ := fun p g => Ψ g p
    have h : lieBracketVF (fundLeft Ψ X) (fundLeft Ψ Y) p =
        -fundLeft Ψ (algBracket X Y) p := by
      have hs' : ContDiff ℝ 2 (fun q : M × A => Φ q.1 q.2) :=
        hs.comp (contDiff_snd.prodMk contDiff_fst)
      have hh := action Φ (ContinuousLinearMap.mul ℝ A).flip hs' hu
        (by simp [mul_apply']) (by simp [mul_apply']) (fun p g h => ha h g p) X Y p
      change lieBracketVF (fundLeft Ψ X) (fundLeft Ψ Y) p =
        fderiv ℝ (fun g => Ψ g p) 1 (Y * X - X * Y) at hh
      simpa [algBracket, fundLeft, map_sub, neg_sub] using hh
    refine ⟨h, ?_⟩
    change lieBracketVF (fun q => -fundLeft Ψ X q) (fun q => -fundLeft Ψ Y q) p =
      -fundLeft Ψ (algBracket X Y) p
    simpa only [lieBracketVF, fderiv_fun_neg, neg_apply, map_neg, neg_neg] using h
  · intro B A _ _ _ _ _
    refine ⟨principal, fun X u => (vertical _).mpr (by rw [principal]), ?_, ?_, ?_⟩
    · intro b g
      exact ⟨principal_inj b g, fun v hv => ⟨_, recover b g v hv,
        fun x hx => principal_inj b g (hx.trans (recover b g v hv).symm)⟩⟩
    · intro V W f hd he hv hw
      refine ⟨fun u => ?_, fun u => ?_, fun u => ?_⟩
      · exact Submodule.add_mem _ (hv u) (hw u)
      · exact Submodule.smul_mem _ _ (hv u)
      · exact (vertical _).mpr (by simp [lieBracketVF, deriv_vertical V hd hv, deriv_vertical W he hw])
    · refine ⟨fun x y h => principal_inj (0 : B) (1 : Aˣ) (congrFun h _),
        fun _ => (0, 1), contDiff_const, fun _ => (vertical _).mpr rfl, ?_⟩
      intro x h
      have hh := congrArg Prod.snd (congrFun h ((0 : B), (0 : A)))
      exact (one_ne_zero : (1 : A) ≠ 0) (by simpa [principal] using hh)
  · intro B A _ _ _ _ ω hw b g
    let u : B × A := (b, (g : A))
    let R := fun x : A => fundRight principalRightAction x u
    have hR (x : A) : ω u (R x) = x := hw b g x
    have hV (x : A) : R x ∈ verticalSubspace := (vertical _).mpr (by simp [R, u, principal])
    have hVR (v : B × A) (hv : v ∈ verticalSubspace) : R (ω u v) = v := by
      rw [← recover b g v hv] at ⊢
      change R (ω u (R _)) = R _
      rw [hR]
    have hH (v : B × A) : v - R (ω u v) ∈ LinearMap.ker (ω u).toLinearMap := by
      change ω u (v - R (ω u v)) = 0
      rw [map_sub, hR, sub_self]
    refine ⟨le_antisymm (fun v hv => ?_) bot_le, le_antisymm le_top (fun v _ => ?_), ?_⟩
    · have hh : ω u v = 0 := hv.2
      rw [← hVR v hv.1, hh]
      simp [R, u, principal]
    · have hh := Submodule.add_mem_sup (hV (ω u v)) (hH v)
      rwa [show R (ω u v) + (v - R (ω u v)) = v by abel] at hh
    · intro X
      refine ⟨hV _, hH _, by abel, ?_⟩
      intro v h hv hh he
      have hz : ω u h = 0 := hh
      have hω : ω u (X u) = ω u v := by rw [he, map_add, hz, add_zero]
      change v = R (ω u (X u)) ∧ h = X u - R (ω u (X u))
      rw [hω, hVR v hv, he]
      exact ⟨rfl, by abel⟩
  · refine ⟨by norm_num [jordanNegId], ?_⟩
    intro M h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    norm_num [matMul2, jordanNegId] at h00 h01 h10
    have hn : M 0 0 + M 1 1 ≠ 0 := by
      intro hz
      have he : (0 : ℝ) = 1 := by linear_combination h01 - M 0 1 * hz
      exact zero_ne_one he
    have hzero : M 1 0 = 0 := (mul_eq_zero.mp (show M 1 0 * (M 0 0 + M 1 1) = 0 by
      linear_combination h10)).resolve_right hn
    rw [hzero, mul_zero, add_zero] at h00
    nlinarith [sq_nonneg (M 0 0)]
