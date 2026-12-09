import OMAStatements.S_mo_371988

open OMA.S_mo_371988

namespace MO371988

lemma d2 {n : ℕ}
    (Φ : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (x : Fin n → ℝ)
    (hΦ : DifferentiableAt ℝ Φ x) (u v w : Fin n → ℝ) :
    fderiv ℝ (fun y => Φ y v w) x u = fderiv ℝ Φ x u v w := by
  have h1 : HasFDerivAt (fun y => Φ y v) ((fderiv ℝ Φ x).flip v) x := by
    simpa using hΦ.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have h2 : HasFDerivAt (fun y => Φ y v w) (((fderiv ℝ Φ x).flip v).flip w) x := by
    simpa using h1.clm_apply (hasFDerivAt_const w x)
  rw [h2.fderiv]
  simp

lemma symm_deriv {n : ℕ}
    (Φ : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (hΦ : Differentiable ℝ Φ)
    (hs : ∀ x u v, Φ x u v = Φ x v u) (x u v w : Fin n → ℝ) :
    fderiv ℝ Φ x u v w = fderiv ℝ Φ x u w v := by
  rw [← d2 Φ x (hΦ x), ← d2 Φ x (hΦ x)]
  have : (fun y => Φ y v w) = (fun y => Φ y w v) := by
    funext y; exact hs y v w
  rw [this]

lemma sum_basis {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (w : Fin n → ℝ) :
    ∑ j, L (fun k => if j = k then (1 : ℝ) else 0) * w j = L w := by
  have := LinearMap.pi_apply_eq_sum_univ (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) w
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
  rw [this]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

lemma forward {n : ℕ} (Φ : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (hΦ : ContDiff ℝ 1 Φ) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hfΦ : ∀ x, fderiv ℝ (fderiv ℝ f) x = Φ x) :
    (∀ x u v, Φ x u v = Φ x v u) ∧
        ∀ x u v w, fderiv ℝ Φ x u v w = fderiv ℝ Φ x v u w := by
  have hfun : fderiv ℝ (fderiv ℝ f) = Φ := funext hfΦ
  have hD1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD2 : ContDiff ℝ 2 (fderiv ℝ f) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨hD1.differentiable (by norm_num), by simp, ?_⟩
    rw [hfun]; exact hΦ
  constructor
  · intro x u v
    have h := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    rw [← hfΦ x]
    exact h u v
  · intro x u v w
    have h := (hD2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    have := h u v
    rw [hfun] at this
    exact congrArg (fun T : (Fin n → ℝ) →L[ℝ] ℝ => T w) this

end MO371988

theorem OMA.solution : type_of% @OMA.S_mo_371988.main := by
  intro n Φ hΦ
  constructor
  · rintro ⟨f, hf, hfΦ⟩
    exact MO371988.forward Φ hΦ f hf hfΦ
  · rintro ⟨hs, h3⟩
    have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
    have h4 := MO371988.symm_deriv Φ hΦd hs
    let e : Fin n → (Fin n → ℝ) := fun j k => if j = k then (1 : ℝ) else 0
    let ω : Fin n → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) := fun j x => Φ x (e j)
    have hωd : ∀ j, ContDiff ℝ 1 (ω j) := fun j => by
      exact (ContinuousLinearMap.apply ℝ ((Fin n → ℝ) →L[ℝ] ℝ) (e j)).contDiff.comp hΦ
    have hωf : ∀ j a v, fderiv ℝ (ω j) a v = fderiv ℝ Φ a v (e j) := by
      intro j a v
      have h : HasFDerivAt ((ContinuousLinearMap.apply ℝ ((Fin n → ℝ) →L[ℝ] ℝ) (e j)) ∘ Φ)
          ((ContinuousLinearMap.apply ℝ ((Fin n → ℝ) →L[ℝ] ℝ) (e j)).comp (fderiv ℝ Φ a)) a :=
        HasFDerivAt.comp (f := Φ) (g := ContinuousLinearMap.apply ℝ ((Fin n → ℝ) →L[ℝ] ℝ) (e j)) a
          (ContinuousLinearMap.apply ℝ ((Fin n → ℝ) →L[ℝ] ℝ) (e j)).hasFDerivAt
          (hΦd a).hasFDerivAt
      have h2 : ω j = (ContinuousLinearMap.apply ℝ ((Fin n → ℝ) →L[ℝ] ℝ) (e j)) ∘ Φ := rfl
      rw [h2, h.fderiv]
      simp
    have hωc : ∀ j a v w, fderiv ℝ (ω j) a v w = fderiv ℝ (ω j) a w v := by
      intro j a v w
      rw [hωf, hωf]
      calc fderiv ℝ Φ a v (e j) w = fderiv ℝ Φ a (e j) v w := h3 a v (e j) w
        _ = fderiv ℝ Φ a (e j) w v := h4 a (e j) v w
        _ = fderiv ℝ Φ a w (e j) v := h3 a (e j) w v
    have hprim : ∀ j, ∃ g : (Fin n → ℝ) → ℝ, ∀ a, HasFDerivAt g (ω j a) a := by
      intro j
      obtain ⟨g, hg⟩ := Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric (convex_univ)
        isOpen_univ ((hωd j).differentiable (by norm_num)).differentiableOn
        (fun a _ x y => hωc j a x y)
      exact ⟨g, fun a => hg a (Set.mem_univ a)⟩
    choose g hg using hprim
    have hgd : ∀ j, ContDiff ℝ 1 (g j) := by
      intro j
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiff_succ_iff_fderiv]
      refine ⟨fun a => (hg j a).differentiableAt, by simp, ?_⟩
      have h : fderiv ℝ (g j) = ω j := funext fun a => (hg j a).fderiv
      rw [h]
      exact (hωd j).of_le (by norm_num)
    let η : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) :=
      fun x => ∑ j, g j x • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)
    have hη : ∀ a, HasFDerivAt η
        (∑ j, (ω j a).smulRight (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) a := by
      intro a
      exact HasFDerivAt.fun_sum (u := Finset.univ)
        (fun j _ => (hg j a).smul_const (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ))
    have hηv : ∀ a v w,
        (∑ j, (ω j a).smulRight (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) v w
          = Φ a v w := by
      intro a v w
      have h : (∑ j, (ω j a).smulRight (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) v w
          = ∑ j, Φ a v (e j) * w j := by
        simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [ω, hs a (e j) v]
      rw [h]
      exact MO371988.sum_basis (Φ a v) w
    have hηc : ∀ a v w, fderiv ℝ η a v w = fderiv ℝ η a w v := by
      intro a v w
      rw [(hη a).fderiv, hηv, hηv, hs]
    have hηd : ContDiff ℝ 1 η := by
      exact ContDiff.sum fun j _ => (hgd j).smul contDiff_const
    obtain ⟨f, hf⟩ := Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric (convex_univ)
      isOpen_univ (hηd.differentiable (by norm_num)).differentiableOn
      (fun a _ x y => hηc a x y)
    have hfd : fderiv ℝ f = η := funext fun a => (hf a (Set.mem_univ a)).fderiv
    refine ⟨f, ?_, ?_⟩
    · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
      refine ⟨fun a => (hf a (Set.mem_univ a)).differentiableAt, by simp, ?_⟩
      rw [hfd]; exact hηd
    · intro x
      rw [hfd, (hη x).fderiv]
      exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => hηv x v w
