import OMAStatements.S_mo_332031

namespace OMA.S_mo_332031.Pf

open OMA.S_mo_332031

universe u

/-- Restriction of an operator-valued bounded bilinear action to an invariant closed subspace. -/
noncomputable def restrictAct {𝕜 : Type} [RCLike 𝕜] {E : Type u} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (l : E →L[𝕜] X →L[𝕜] X) (Y : Submodule 𝕜 X) (hY : ∀ a, ∀ y ∈ Y, l a y ∈ Y) :
    E →L[𝕜] Y →L[𝕜] Y :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun a (y : Y) => (⟨l a y, hY a y y.2⟩ : Y))
      (fun a a' y => by ext; simp)
      (fun c a y => by ext; simp)
      (fun a y y' => by ext; simp)
      (fun c a y => by ext; simp))
    ‖l‖ (fun a y => l.le_opNorm₂ a y)

end OMA.S_mo_332031.Pf

open OMA.S_mo_332031 OMA.S_mo_332031.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_332031.main := by
  intro 𝕜 _ A _ _ _ _ _ I hI hIc hIcon hQcon X _ _ _ l r hbim D hD
  obtain ⟨hlm, hrm, hlr⟩ := hbim
  -- Step 1: restrict to `I` and use contractibility of `I`.
  let lI : I →L[𝕜] X →L[𝕜] X := l.comp I.subtypeL
  let rI : I →L[𝕜] X →L[𝕜] X := r.comp I.subtypeL
  have hbimI : IsBimodule (idealMul I hI) lI rI :=
    ⟨fun a b x => hlm a b x, fun a b x => hrm a b x, fun a b x => hlr a b x⟩
  have hDI : IsDerivation (idealMul I hI) lI rI (D.comp I.subtypeL) := fun a b => hD a b
  obtain ⟨x1, hx1⟩ := hIcon X lI rI hbimI _ hDI
  -- Step 2: subtract the inner derivation.
  let D0 : A →L[𝕜] X := D - (l.flip x1 - r.flip x1)
  have hD0 : ∀ a, D0 a = D a - (l a x1 - r a x1) := fun a => by simp [D0]
  have hD0I : ∀ i ∈ I, D0 i = 0 := fun i hi => by
    rw [hD0]
    have := hx1 ⟨i, hi⟩
    simp only [lI, rI, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at this
    rw [this]; simp
  have hD0der : ∀ a b, D0 (a * b) = l a (D0 b) + r b (D0 a) := by
    intro a b
    simp only [hD0, hD a b, hlm, hrm, map_sub]
    rw [hlr a b x1]
    abel
  -- Step 3: the closed subspace annihilated by `I`.
  let Y : Submodule 𝕜 X :=
    { carrier := {y | ∀ i ∈ I, l i y = 0 ∧ r i y = 0}
      add_mem' := fun {y y'} hy hy' i hi => by
        simp [(hy i hi).1, (hy i hi).2, (hy' i hi).1, (hy' i hi).2]
      zero_mem' := fun i _ => by simp
      smul_mem' := fun c y hy i hi => by
        simp [(hy i hi).1, (hy i hi).2] }
  have hmemY : ∀ y, y ∈ Y ↔ ∀ i ∈ I, l i y = 0 ∧ r i y = 0 := fun y => Iff.rfl
  have hYc : IsClosed (Y : Set X) := by
    have : (Y : Set X) = ⋂ i ∈ I, ({y | l i y = 0} ∩ {y | r i y = 0}) := by
      ext y
      simp only [SetLike.mem_coe, hmemY, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [this]
    exact isClosed_biInter fun i _ =>
      (isClosed_eq (l i).continuous continuous_const).inter
        (isClosed_eq (r i).continuous continuous_const)
  have : CompleteSpace Y := hYc.completeSpace_coe
  have hlY : ∀ a, ∀ y ∈ Y, l a y ∈ Y := by
    intro a y hy i hi
    refine ⟨?_, ?_⟩
    · rw [← hlm, ((hmemY y).1 hy (i * a) (hI a i hi).2).1]
    · rw [hlr, ((hmemY y).1 hy i hi).2, map_zero]
  have hrY : ∀ a, ∀ y ∈ Y, r a y ∈ Y := by
    intro a y hy i hi
    refine ⟨?_, ?_⟩
    · rw [← hlr, ((hmemY y).1 hy i hi).1, map_zero]
    · rw [← hrm, ((hmemY y).1 hy (a * i) (hI a i hi).1).2]
  have hD0Y : ∀ a, D0 a ∈ Y := by
    intro a i hi
    refine ⟨?_, ?_⟩
    · have h := hD0der i a
      rw [hD0I (i * a) (hI a i hi).2, hD0I i hi, map_zero, add_zero] at h
      exact h.symm
    · have h := hD0der a i
      rw [hD0I (a * i) (hI a i hi).1, hD0I i hi, map_zero, zero_add] at h
      exact h.symm
  -- Step 4: descend to `A ⧸ I`.
  let lY := restrictAct l Y hlY
  let rY := restrictAct r Y hrY
  let D0Y : A →L[𝕜] Y := D0.codRestrict Y hD0Y
  have hlYk : I ≤ (lY : A →ₗ[𝕜] Y →L[𝕜] Y).ker := by
    intro i hi
    rw [LinearMap.mem_ker]
    ext y
    exact ((hmemY y).1 y.2 i hi).1
  have hrYk : I ≤ (rY : A →ₗ[𝕜] Y →L[𝕜] Y).ker := by
    intro i hi
    rw [LinearMap.mem_ker]
    ext y
    exact ((hmemY y).1 y.2 i hi).2
  have hDYk : I ≤ (D0Y : A →ₗ[𝕜] Y).ker := by
    intro i hi
    rw [LinearMap.mem_ker]
    ext
    exact hD0I i hi
  let lQ := I.liftQL lY hlYk
  let rQ := I.liftQL rY hrYk
  let DQ := I.liftQL D0Y hDYk
  have hbimQ : IsBimodule (quotMul I hI) lQ rQ := by
    refine ⟨?_, ?_, ?_⟩
    · intro q q' y
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I q
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I q'
      apply Subtype.ext
      exact hlm a b y
    · intro q q' y
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I q
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I q'
      apply Subtype.ext
      exact hrm a b y
    · intro q q' y
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I q
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I q'
      apply Subtype.ext
      exact hlr a b y
  have hDQ : IsDerivation (quotMul I hI) lQ rQ DQ := by
    intro q q'
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I q
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I q'
    apply Subtype.ext
    exact hD0der a b
  obtain ⟨y0, hy0⟩ := hQcon Y lQ rQ hbimQ DQ hDQ
  -- Step 5: combine the two implementers.
  refine ⟨(y0 : X) + x1, fun a => ?_⟩
  have h := congrArg Subtype.val (hy0 (Submodule.Quotient.mk a))
  change D0 a = l a y0 - r a y0 at h
  rw [hD0] at h
  rw [map_add, map_add]
  have h' : D a = (l a y0 - r a y0) + (l a x1 - r a x1) := by
    rw [← h]; abel
  rw [h']
  abel
