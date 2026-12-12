import OMAStatements.S_mo_374578

namespace OMA.P_mo_374578

open OMA.S_mo_374578

/-! ### Section 1: General `C²` right-action homomorphism and left-action anti-homomorphism -/

private lemma fundRight_eq_unc {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedRing A] [NormedAlgebra ℝ A] (Φ : P → A → P)
    (hΦ : ContDiff ℝ 2 (fun q : P × A => Φ q.1 q.2)) (X : A) (p : P) :
    fundRight Φ X p = fderiv ℝ (fun q : P × A => Φ q.1 q.2) (p, 1) (0, X) := by
  have h1 : HasFDerivAt (fun g : A => (p, g)) (ContinuousLinearMap.inr ℝ P A) 1 :=
    (hasFDerivAt_const (𝕜 := ℝ) p (1 : A)).prodMk (hasFDerivAt_id (1 : A))
  have h2 : HasFDerivAt (fun q : P × A => Φ q.1 q.2)
      (fderiv ℝ (fun q : P × A => Φ q.1 q.2) (p, 1)) (p, 1) :=
    (hΦ.differentiable (by norm_num) (p, 1)).hasFDerivAt
  have hcomp : HasFDerivAt (Φ p)
      ((fderiv ℝ (fun q : P × A => Φ q.1 q.2) (p, 1)).comp (ContinuousLinearMap.inr ℝ P A)) 1 :=
    h2.comp (1 : A) h1
  unfold fundRight
  rw [hcomp.fderiv]
  rfl

private lemma differentiableAt_fundRight {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedRing A] [NormedAlgebra ℝ A] (Φ : P → A → P)
    (hΦ : ContDiff ℝ 2 (fun q : P × A => Φ q.1 q.2)) (X : A) (p : P) :
    DifferentiableAt ℝ (fundRight Φ X) p := by
  have heq : fundRight Φ X = fun q =>
      (ContinuousLinearMap.apply ℝ P ((0 : P), X))
        (fderiv ℝ (fun r : P × A => Φ r.1 r.2) (q, 1)) := by
    funext q
    exact fundRight_eq_unc Φ hΦ X q
  rw [heq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ (fun r : P × A => Φ r.1 r.2)) (p, 1) :=
    ((hΦ.contDiffAt (x := (p, 1))).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hin : DifferentiableAt ℝ (fun q : P => (q, (1 : A))) p :=
    differentiableAt_id.prodMk (differentiableAt_const (1 : A))
  exact (ContinuousLinearMap.apply ℝ P ((0 : P), X)).differentiableAt.comp p (hfd.comp p hin)

private lemma fderiv_fundRight_apply {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedRing A] [NormedAlgebra ℝ A] (Φ : P → A → P)
    (hΦ : ContDiff ℝ 2 (fun q : P × A => Φ q.1 q.2))
    (h1 : ∀ p : P, Φ p 1 = p)
    (hmul : ∀ (p : P) (g h : A), Φ (Φ p g) h = Φ p (g * h))
    (X Y : A) (p : P) :
    fderiv ℝ (fundRight Φ Y) p (fundRight Φ X p) =
      fderiv ℝ (fderiv ℝ (Φ p)) 1 X Y + fundRight Φ (X * Y) p := by
  have hF : ContDiff ℝ 2 (Φ p) :=
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  have heq : (fun g : A => fundRight Φ Y (Φ p g)) =
      fun g : A => fderiv ℝ (Φ p) g (g * Y) := by
    funext g
    have hmul_g : HasFDerivAt (fun h : A => g * h) (ContinuousLinearMap.mul ℝ A g) 1 :=
      (ContinuousLinearMap.mul ℝ A g).hasFDerivAt
    have hFg : HasFDerivAt (Φ p) (fderiv ℝ (Φ p) g) (g * 1) := by
      rw [mul_one]
      exact (hF.differentiable (by norm_num) g).hasFDerivAt
    have hcomp : HasFDerivAt (Φ (Φ p g))
        ((fderiv ℝ (Φ p) g).comp (ContinuousLinearMap.mul ℝ A g)) 1 := by
      have hfun : Φ (Φ p g) = (Φ p) ∘ (fun h : A => g * h) := by
        funext h; exact hmul p g h
      rw [hfun]
      exact hFg.comp (1 : A) hmul_g
    unfold fundRight
    rw [hcomp.fderiv]
    rfl
  have hLHS : HasFDerivAt (fun g : A => fundRight Φ Y (Φ p g))
      ((fderiv ℝ (fundRight Φ Y) p).comp (fderiv ℝ (Φ p) 1)) 1 := by
    have hY : HasFDerivAt (fundRight Φ Y) (fderiv ℝ (fundRight Φ Y) p) (Φ p 1) := by
      rw [h1 p]
      exact (differentiableAt_fundRight Φ hΦ Y p).hasFDerivAt
    exact hY.comp (1 : A) (hF.differentiable (by norm_num) 1).hasFDerivAt
  have hRHS : HasFDerivAt (fun g : A => fderiv ℝ (Φ p) g (g * Y))
      ((fderiv ℝ (Φ p) 1).comp ((ContinuousLinearMap.mul ℝ A).flip Y) +
        ((fderiv ℝ (fderiv ℝ (Φ p)) 1).flip (1 * Y))) 1 := by
    have hfd : HasFDerivAt (fderiv ℝ (Φ p)) (fderiv ℝ (fderiv ℝ (Φ p)) 1) 1 :=
      ((hF.contDiffAt (x := (1 : A))).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num) |>.hasFDerivAt
    have hmulY : HasFDerivAt (fun g : A => g * Y) ((ContinuousLinearMap.mul ℝ A).flip Y) 1 :=
      ((ContinuousLinearMap.mul ℝ A).flip Y).hasFDerivAt
    exact hfd.clm_apply hmulY
  rw [heq] at hLHS
  have huniq := congrArg (fun L => L X) (hLHS.unique hRHS)
  simpa [fundRight, one_mul, add_comm] using huniq

private lemma part1a (P A : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedRing A] [NormedAlgebra ℝ A] (Φ : P → A → P)
    (hΦ : ContDiff ℝ 2 (fun q : P × A => Φ q.1 q.2))
    (h1 : ∀ p : P, Φ p 1 = p)
    (hmul : ∀ (p : P) (g h : A), Φ (Φ p g) h = Φ p (g * h))
    (X Y : A) (p : P) :
    lieBracketVF (fundRight Φ X) (fundRight Φ Y) p = fundRight Φ (algBracket X Y) p := by
  have hXY := fderiv_fundRight_apply Φ hΦ h1 hmul X Y p
  have hYX := fderiv_fundRight_apply Φ hΦ h1 hmul Y X p
  have hF : ContDiff ℝ 2 (Φ p) := hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hsymm : fderiv ℝ (fderiv ℝ (Φ p)) 1 X Y = fderiv ℝ (fderiv ℝ (Φ p)) 1 Y X :=
    ((hF.contDiffAt (x := (1 : A))).isSymmSndFDerivAt (by simp)).eq X Y
  unfold lieBracketVF algBracket
  rw [hXY, hYX, hsymm, add_sub_add_left_eq_sub]
  unfold fundRight
  rw [map_sub]

private lemma fundLeft_eq_unc {M A : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedRing A] [NormedAlgebra ℝ A] (Ψ : A → M → M)
    (hΨ : ContDiff ℝ 2 (fun q : A × M => Ψ q.1 q.2)) (X : A) (p : M) :
    fundLeft Ψ X p = fderiv ℝ (fun q : A × M => Ψ q.1 q.2) (1, p) (X, 0) := by
  have h1 : HasFDerivAt (fun g : A => (g, p)) (ContinuousLinearMap.inl ℝ A M) 1 :=
    (hasFDerivAt_id (1 : A)).prodMk (hasFDerivAt_const (𝕜 := ℝ) p (1 : A))
  have h2 : HasFDerivAt (fun q : A × M => Ψ q.1 q.2)
      (fderiv ℝ (fun q : A × M => Ψ q.1 q.2) (1, p)) (1, p) :=
    (hΨ.differentiable (by norm_num) (1, p)).hasFDerivAt
  have hcomp : HasFDerivAt (fun g => Ψ g p)
      ((fderiv ℝ (fun q : A × M => Ψ q.1 q.2) (1, p)).comp (ContinuousLinearMap.inl ℝ A M)) 1 := by
    have h := h2.comp (1 : A) h1
    exact h
  unfold fundLeft
  rw [hcomp.fderiv]
  rfl

private lemma differentiableAt_fundLeft {M A : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedRing A] [NormedAlgebra ℝ A] (Ψ : A → M → M)
    (hΨ : ContDiff ℝ 2 (fun q : A × M => Ψ q.1 q.2)) (X : A) (p : M) :
    DifferentiableAt ℝ (fundLeft Ψ X) p := by
  have heq : fundLeft Ψ X = fun q =>
      (ContinuousLinearMap.apply ℝ M (X, (0 : M)))
        (fderiv ℝ (fun r : A × M => Ψ r.1 r.2) (1, q)) := by
    funext q
    exact fundLeft_eq_unc Ψ hΨ X q
  rw [heq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ (fun r : A × M => Ψ r.1 r.2)) (1, p) :=
    ((hΨ.contDiffAt (x := (1, p))).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hin : DifferentiableAt ℝ (fun q : M => ((1 : A), q)) p :=
    (differentiableAt_const (1 : A)).prodMk differentiableAt_id
  exact (ContinuousLinearMap.apply ℝ M (X, (0 : M))).differentiableAt.comp p (hfd.comp p hin)

private lemma fderiv_fundLeft_apply {M A : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedRing A] [NormedAlgebra ℝ A] (Ψ : A → M → M)
    (hΨ : ContDiff ℝ 2 (fun q : A × M => Ψ q.1 q.2))
    (h1 : ∀ p : M, Ψ 1 p = p)
    (hmul : ∀ (g h : A) (p : M), Ψ g (Ψ h p) = Ψ (g * h) p)
    (X Y : A) (p : M) :
    fderiv ℝ (fundLeft Ψ Y) p (fundLeft Ψ X p) =
      fderiv ℝ (fderiv ℝ (fun h => Ψ h p)) 1 X Y + fundLeft Ψ (Y * X) p := by
  have hG : ContDiff ℝ 2 (fun h : A => Ψ h p) :=
    hΨ.comp (contDiff_id.prodMk contDiff_const)
  have heq : (fun h : A => fundLeft Ψ Y (Ψ h p)) =
      fun h : A => fderiv ℝ (fun g => Ψ g p) h (Y * h) := by
    funext h
    have hmul_h : HasFDerivAt (fun g : A => g * h) ((ContinuousLinearMap.mul ℝ A).flip h) 1 :=
      ((ContinuousLinearMap.mul ℝ A).flip h).hasFDerivAt
    have hGh : HasFDerivAt (fun g => Ψ g p) (fderiv ℝ (fun g => Ψ g p) h) (1 * h) := by
      rw [one_mul]
      exact (hG.differentiable (by norm_num) h).hasFDerivAt
    have hcomp : HasFDerivAt (fun g => Ψ g (Ψ h p))
        ((fderiv ℝ (fun g => Ψ g p) h).comp ((ContinuousLinearMap.mul ℝ A).flip h)) 1 := by
      have hfun : (fun g => Ψ g (Ψ h p)) = (fun g => Ψ g p) ∘ (fun g => g * h) := by
        funext g; exact hmul g h p
      rw [hfun]
      exact hGh.comp (1 : A) hmul_h
    unfold fundLeft
    rw [hcomp.fderiv]
    rfl
  have hLHS : HasFDerivAt (fun h : A => fundLeft Ψ Y (Ψ h p))
      ((fderiv ℝ (fundLeft Ψ Y) p).comp (fderiv ℝ (fun h => Ψ h p) 1)) 1 := by
    have hY : HasFDerivAt (fundLeft Ψ Y) (fderiv ℝ (fundLeft Ψ Y) p) (Ψ 1 p) := by
      rw [h1 p]
      exact (differentiableAt_fundLeft Ψ hΨ Y p).hasFDerivAt
    exact hY.comp (1 : A) (hG.differentiable (by norm_num) 1).hasFDerivAt
  have hRHS : HasFDerivAt (fun h : A => fderiv ℝ (fun g => Ψ g p) h (Y * h))
      ((fderiv ℝ (fun g => Ψ g p) 1).comp (ContinuousLinearMap.mul ℝ A Y) +
        ((fderiv ℝ (fderiv ℝ (fun g => Ψ g p)) 1).flip (Y * 1))) 1 := by
    have hfd : HasFDerivAt (fderiv ℝ (fun g => Ψ g p))
        (fderiv ℝ (fderiv ℝ (fun g => Ψ g p)) 1) 1 :=
      ((hG.contDiffAt (x := (1 : A))).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num) |>.hasFDerivAt
    have hmulY : HasFDerivAt (fun h : A => Y * h) (ContinuousLinearMap.mul ℝ A Y) 1 :=
      (ContinuousLinearMap.mul ℝ A Y).hasFDerivAt
    exact hfd.clm_apply hmulY
  rw [heq] at hLHS
  have huniq := congrArg (fun L => L X) (hLHS.unique hRHS)
  simpa [fundLeft, mul_one, add_comm] using huniq

private lemma part1b (M A : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedRing A] [NormedAlgebra ℝ A] (Ψ : A → M → M)
    (hΨ : ContDiff ℝ 2 (fun q : A × M => Ψ q.1 q.2))
    (h1 : ∀ p : M, Ψ 1 p = p)
    (hmul : ∀ (g h : A) (p : M), Ψ g (Ψ h p) = Ψ (g * h) p)
    (X Y : A) (p : M) :
    lieBracketVF (fundLeft Ψ X) (fundLeft Ψ Y) p = -fundLeft Ψ (algBracket X Y) p ∧
    lieBracketVF (negFundLeft Ψ X) (negFundLeft Ψ Y) p = negFundLeft Ψ (algBracket X Y) p := by
  have hXY := fderiv_fundLeft_apply Ψ hΨ h1 hmul X Y p
  have hYX := fderiv_fundLeft_apply Ψ hΨ h1 hmul Y X p
  have hG : ContDiff ℝ 2 (fun h : A => Ψ h p) := hΨ.comp (contDiff_id.prodMk contDiff_const)
  have hsymm : fderiv ℝ (fderiv ℝ (fun h => Ψ h p)) 1 X Y =
      fderiv ℝ (fderiv ℝ (fun h => Ψ h p)) 1 Y X :=
    ((hG.contDiffAt (x := (1 : A))).isSymmSndFDerivAt (by simp)).eq X Y
  have hanti : lieBracketVF (fundLeft Ψ X) (fundLeft Ψ Y) p =
      -fundLeft Ψ (algBracket X Y) p := by
    unfold lieBracketVF algBracket
    rw [hXY, hYX, hsymm, add_sub_add_left_eq_sub]
    unfold fundLeft
    rw [map_sub, neg_sub]
  refine ⟨hanti, ?_⟩
  unfold lieBracketVF negFundLeft
  have hnegX : fderiv ℝ (fun q => -fundLeft Ψ X q) p = -fderiv ℝ (fundLeft Ψ X) p :=
    ((differentiableAt_fundLeft Ψ hΨ X p).hasFDerivAt.neg).fderiv
  have hnegY : fderiv ℝ (fun q => -fundLeft Ψ Y q) p = -fderiv ℝ (fundLeft Ψ Y) p :=
    ((differentiableAt_fundLeft Ψ hΨ Y p).hasFDerivAt.neg).fderiv
  rw [hnegX, hnegY]
  have hlin : (-fderiv ℝ (fundLeft Ψ Y) p) (-fundLeft Ψ X p) -
      (-fderiv ℝ (fundLeft Ψ X) p) (-fundLeft Ψ Y p) =
      fderiv ℝ (fundLeft Ψ Y) p (fundLeft Ψ X p) -
      fderiv ℝ (fundLeft Ψ X) p (fundLeft Ψ Y p) := by
    simp [map_neg]
  rw [hlin]
  exact hanti

/-! ### Section 2: Principal bundle vertical fiber vs. vertical vector fields -/

private lemma fundRight_principal {B A : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedRing A] [NormedAlgebra ℝ A] (b : B) (g X : A) :
    fundRight (principalRightAction (B := B) (A := A)) X (b, g) = (0, g * X) := by
  have h : HasFDerivAt (principalRightAction (b, g))
      ((0 : A →L[ℝ] B).prod (ContinuousLinearMap.mul ℝ A g)) 1 :=
    (hasFDerivAt_const (𝕜 := ℝ) b (1 : A)).prodMk (ContinuousLinearMap.mul ℝ A g).hasFDerivAt
  unfold fundRight
  rw [h.fderiv]
  rfl

private lemma part2 (B A : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedRing A] [NormedAlgebra ℝ A] [Nontrivial A] :
    (∀ (b : B) (g X : A),
      fundRight (principalRightAction (B := B) (A := A)) X (b, g) = (0, g * X)) ∧
    (∀ X : A, IsVerticalVF (fundRight (principalRightAction (B := B) (A := A)) X)) ∧
    (∀ (b : B) (g : Aˣ),
      Function.Injective (fun X : A =>
        fundRight (principalRightAction (B := B) (A := A)) X (b, (g : A))) ∧
      ∀ v ∈ verticalSubspace (B := B) (A := A),
        ∃! X : A, fundRight (principalRightAction (B := B) (A := A)) X (b, (g : A)) = v) ∧
    (∀ (V₁ V₂ : B × A → B × A) (f : B × A → ℝ),
      ContDiff ℝ 1 V₁ → ContDiff ℝ 1 V₂ →
      IsVerticalVF V₁ → IsVerticalVF V₂ →
      IsVerticalVF (V₁ + V₂) ∧
      IsVerticalVF (fun u => f u • V₁ u) ∧
      IsVerticalVF (lieBracketVF V₁ V₂)) ∧
    (Function.Injective (fun X : A =>
      fundRight (principalRightAction (B := B) (A := A)) X) ∧
     ∃ Y : B × A → B × A,
      ContDiff ℝ 2 Y ∧ IsVerticalVF Y ∧
      ∀ X : A, Y ≠ fundRight (principalRightAction (B := B) (A := A)) X) := by
  have hval : ∀ (b : B) (g X : A),
      fundRight (principalRightAction (B := B) (A := A)) X (b, g) = (0, g * X) :=
    fun b g X => fundRight_principal b g X
  have hvert : ∀ X : A, IsVerticalVF (fundRight (principalRightAction (B := B) (A := A)) X) := by
    intro X ⟨b, g⟩
    rw [hval b g X]
    rfl
  have hbij : ∀ (b : B) (g : Aˣ),
      Function.Injective (fun X : A =>
        fundRight (principalRightAction (B := B) (A := A)) X (b, (g : A))) ∧
      ∀ v ∈ verticalSubspace (B := B) (A := A),
        ∃! X : A, fundRight (principalRightAction (B := B) (A := A)) X (b, (g : A)) = v := by
    intro b g
    have hinj : Function.Injective (fun X : A =>
        fundRight (principalRightAction (B := B) (A := A)) X (b, (g : A))) := by
      intro X₁ X₂ h
      dsimp only at h
      rw [hval, hval] at h
      have h2 : (g : A) * X₁ = (g : A) * X₂ := congrArg Prod.snd h
      have h3 := congrArg (fun a : A => ((g⁻¹ : Aˣ) : A) * a) h2
      simpa [← mul_assoc] using h3
    refine ⟨hinj, fun v hv => ?_⟩
    have hv1 : v.1 = 0 := hv
    refine ⟨(g⁻¹ : Aˣ) * v.2, ?_, ?_⟩
    · dsimp only
      rw [hval]
      ext
      · exact hv1.symm
      · simp [← mul_assoc]
    · intro X hX
      apply hinj
      dsimp only
      rw [hX, hval]
      ext
      · exact hv1
      · simp [← mul_assoc]
  have hsubalg : ∀ (V₁ V₂ : B × A → B × A) (f : B × A → ℝ),
      ContDiff ℝ 1 V₁ → ContDiff ℝ 1 V₂ →
      IsVerticalVF V₁ → IsVerticalVF V₂ →
      IsVerticalVF (V₁ + V₂) ∧
      IsVerticalVF (fun u => f u • V₁ u) ∧
      IsVerticalVF (lieBracketVF V₁ V₂) := by
    intro V₁ V₂ f hV₁ hV₂ hv₁ hv₂
    refine ⟨fun u => (verticalSubspace (B := B) (A := A)).add_mem (hv₁ u) (hv₂ u),
            fun u => (verticalSubspace (B := B) (A := A)).smul_mem (f u) (hv₁ u), ?_⟩
    intro u
    have hf1 : ∀ (V : B × A → B × A), ContDiff ℝ 1 V → IsVerticalVF V →
        ∀ w : B × A, (fderiv ℝ V u w).1 = 0 := by
      intro V hV hv w
      have hfst : HasFDerivAt (fun q : B × A => (V q).1)
          ((ContinuousLinearMap.fst ℝ B A).comp (fderiv ℝ V u)) u :=
        (ContinuousLinearMap.fst ℝ B A).hasFDerivAt.comp u (hV.differentiable one_ne_zero u).hasFDerivAt
      have hzero : HasFDerivAt (fun q : B × A => (V q).1) (0 : (B × A) →L[ℝ] B) u := by
        have hfun : (fun q : B × A => (V q).1) = fun _ => (0 : B) := funext fun q => hv q
        rw [hfun]
        exact hasFDerivAt_const (𝕜 := ℝ) (0 : B) u
      have huniq := congrArg (fun L => L w) (hfst.unique hzero)
      exact huniq
    change (fderiv ℝ V₂ u (V₁ u) - fderiv ℝ V₁ u (V₂ u)).1 = 0
    rw [Prod.fst_sub, hf1 V₂ hV₂ hv₂ (V₁ u), hf1 V₁ hV₁ hv₁ (V₂ u), sub_self]
  have hglob_inj : Function.Injective (fun X : A =>
      fundRight (principalRightAction (B := B) (A := A)) X) := by
    intro X₁ X₂ h
    have h1 := congrArg (fun F => F ((0 : B), (1 : A))) h
    dsimp only at h1
    rw [hval, hval, one_mul, one_mul] at h1
    exact congrArg Prod.snd h1
  have hnot_surj : ∃ Y : B × A → B × A,
      ContDiff ℝ 2 Y ∧ IsVerticalVF Y ∧
      ∀ X : A, Y ≠ fundRight (principalRightAction (B := B) (A := A)) X := by
    refine ⟨fun u => ((0 : B), u.2 * u.2),
      contDiff_const.prodMk (contDiff_snd.mul contDiff_snd),
      fun _ => rfl, ?_⟩
    intro X hEq
    have h1 := congrArg (fun F => F ((0 : B), (1 : A))) hEq
    have h2 := congrArg (fun F => F ((0 : B), (2 : ℝ) • (1 : A))) hEq
    rw [hval] at h1 h2
    have hX1 : (1 : A) = X := by
      have := congrArg Prod.snd h1
      simpa using this
    have hX2 : ((2 : ℝ) • (1 : A)) * ((2 : ℝ) • (1 : A)) = ((2 : ℝ) • (1 : A)) * X :=
      congrArg Prod.snd h2
    rw [← hX1, smul_mul_smul_comm, smul_mul_assoc, one_mul] at hX2
    have hsub : ((2 : ℝ) * (2 : ℝ) - (2 : ℝ)) • (1 : A) = 0 := by
      rw [sub_smul, hX2, sub_self]
    have h2ne : ((2 : ℝ) * (2 : ℝ) - (2 : ℝ)) ≠ 0 := by norm_num
    have h10 : (1 : A) = 0 := (smul_eq_zero.mp hsub).resolve_left h2ne
    exact one_ne_zero h10
  exact ⟨hval, hvert, hbij, hsubalg, hglob_inj, hnot_surj⟩

/-! ### Section 3: Connection splitting `T_u P = V_u P ⊕ H_u P` and `X = X^V + X^H` -/

private lemma part3 (B A : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedRing A] [NormedAlgebra ℝ A]
    (ω : B × A → (B × A →L[ℝ] A)) (hω : IsPrincipalConnection ω)
    (b : B) (g : Aˣ) :
    let u : B × A := (b, (g : A))
    let Hu : Submodule ℝ (B × A) := LinearMap.ker (ω u).toLinearMap
    verticalSubspace (B := B) (A := A) ⊓ Hu = ⊥ ∧
    verticalSubspace (B := B) (A := A) ⊔ Hu = ⊤ ∧
    ∀ X : B × A → B × A,
      let XV : B × A := fundRight principalRightAction (ω u (X u)) u
      let XH : B × A := X u - XV
      XV ∈ verticalSubspace (B := B) (A := A) ∧
      XH ∈ Hu ∧
      X u = XV + XH ∧
      ∀ (v h : B × A),
        v ∈ verticalSubspace (B := B) (A := A) → h ∈ Hu → X u = v + h →
        v = XV ∧ h = XH := by
  intro u Hu
  have hval : ∀ Z : A, fundRight (principalRightAction (B := B) (A := A)) Z u = (0, (g : A) * Z) :=
    fun Z => fundRight_principal b (g : A) Z
  have hrepr : ∀ v ∈ verticalSubspace (B := B) (A := A),
      v = fundRight (principalRightAction (B := B) (A := A)) ((g⁻¹ : Aˣ) * v.2) u := by
    intro v hv
    rw [hval]
    ext
    · exact hv
    · simp [← mul_assoc]
  have hinf : verticalSubspace (B := B) (A := A) ⊓ Hu = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hvV, hvH⟩
    have hv_eq := hrepr v hvV
    have hωv : ω u v = 0 := hvH
    have hZ0 : (g⁻¹ : Aˣ) * v.2 = 0 := by
      have := hω b g ((g⁻¹ : Aˣ) * v.2)
      rw [← hv_eq, hωv] at this
      exact this.symm
    rw [hv_eq, hval, hZ0, mul_zero]
    rfl
  have hdecomp : ∀ w : B × A,
      let wV : B × A := fundRight principalRightAction (ω u w) u
      let wH : B × A := w - wV
      wV ∈ verticalSubspace (B := B) (A := A) ∧ wH ∈ Hu ∧ w = wV + wH := by
    intro w wV wH
    have hwV : wV ∈ verticalSubspace (B := B) (A := A) := by
      change (fundRight principalRightAction (ω u w) u).1 = 0
      rw [hval]
    have hwH : wH ∈ Hu := by
      change ω u (w - fundRight principalRightAction (ω u w) u) = 0
      rw [map_sub, hω b g (ω u w), sub_self]
    exact ⟨hwV, hwH, by dsimp [wH]; abel⟩
  have hsup : verticalSubspace (B := B) (A := A) ⊔ Hu = ⊤ := by
    rw [eq_top_iff]
    intro w _
    rcases hdecomp w with ⟨hwV, hwH, hw_eq⟩
    rw [hw_eq]
    exact Submodule.add_mem_sup hwV hwH
  refine ⟨hinf, hsup, fun X => ?_⟩
  intro XV XH
  rcases hdecomp (X u) with ⟨hXV, hXH, hsum⟩
  refine ⟨hXV, hXH, hsum, fun v h hvV hhH hvh => ?_⟩
  have hdiff_V : v - XV ∈ verticalSubspace (B := B) (A := A) :=
    (verticalSubspace (B := B) (A := A)).sub_mem hvV hXV
  have hdiff_H : v - XV ∈ Hu := by
    have heq : v - XV = XH - h := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm XH XV]
      exact hvh.symm.trans hsum
    rw [heq]
    exact Hu.sub_mem hXH hhH
  have hbot : v - XV ∈ verticalSubspace (B := B) (A := A) ⊓ Hu := ⟨hdiff_V, hdiff_H⟩
  rw [hinf] at hbot
  have hv_eq : v = XV := sub_eq_zero.mp hbot
  have hh_eq : h = XH := by
    have h1 : XV + h = XV + XH := by
      calc XV + h = v + h := by rw [hv_eq]
        _ = X u := hvh.symm
        _ = XV + XH := hsum
    exact add_left_cancel h1
  exact ⟨hv_eq, hh_eq⟩

/-! ### Section 4: Non-surjectivity of `exp : 𝔰𝔩(2, ℝ) → SL(2, ℝ)` -/

private lemma part4 :
    jordanNegId 0 0 * jordanNegId 1 1 - jordanNegId 0 1 * jordanNegId 1 0 = 1 ∧
    ∀ M : Fin 2 → Fin 2 → ℝ, matMul2 M M ≠ jordanNegId := by
  constructor
  · simp [jordanNegId]
  · intro M hM
    have h00 : M 0 0 * M 0 0 + M 0 1 * M 1 0 = -1 := by
      have := congrFun (congrFun hM 0) 0
      simpa [matMul2, jordanNegId] using this
    have h01 : M 0 0 * M 0 1 + M 0 1 * M 1 1 = 1 := by
      have := congrFun (congrFun hM 0) 1
      simpa [matMul2, jordanNegId] using this
    have h10 : M 1 0 * M 0 0 + M 1 1 * M 1 0 = 0 := by
      have := congrFun (congrFun hM 1) 0
      simpa [matMul2, jordanNegId] using this
    have h11 : M 1 0 * M 0 1 + M 1 1 * M 1 1 = -1 := by
      have := congrFun (congrFun hM 1) 1
      simpa [matMul2, jordanNegId] using this
    have htr : (M 0 0 + M 1 1) * M 0 1 = 1 := by linarith
    have htr_ne : M 0 0 + M 1 1 ≠ 0 := left_ne_zero_of_mul_eq_one htr
    have h10' : (M 0 0 + M 1 1) * M 1 0 = 0 := by linarith
    have hc0 : M 1 0 = 0 := (mul_eq_zero.mp h10').resolve_left htr_ne
    rw [hc0, mul_zero, add_zero] at h00
    nlinarith [sq_nonneg (M 0 0)]

end OMA.P_mo_374578

theorem OMA.solution : type_of% @OMA.S_mo_374578.main :=
  ⟨OMA.P_mo_374578.part1a,
   OMA.P_mo_374578.part1b,
   OMA.P_mo_374578.part2,
   OMA.P_mo_374578.part3,
   OMA.P_mo_374578.part4⟩
