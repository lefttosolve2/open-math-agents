import OMAStatements.S_mo_337224
import Mathlib

/-!
The automorphism `a` conjugates the entries of the second and third factor. Transposing the
second and third `sl` summands intertwines the adjoint action of `bar g` with that of `g`, and
on the two tensor summands the twists match since `bar (bar A) = A`. This change of coordinates
`C` turns an intertwiner for case A into one for case B and back.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337224.main := by
  have barmul : ∀ A B : OMA.S_mo_337224.M,
      OMA.S_mo_337224.bar (A * B) = OMA.S_mo_337224.bar A * OMA.S_mo_337224.bar B := by
    intro A B
    exact Matrix.map_mul
  have barbar : ∀ A : OMA.S_mo_337224.M, OMA.S_mo_337224.bar (OMA.S_mo_337224.bar A) = A := by
    intro A
    ext i j
    simp [OMA.S_mo_337224.bar]
  have barstar : ∀ A : OMA.S_mo_337224.M,
      star (OMA.S_mo_337224.bar A) = OMA.S_mo_337224.bar (star A) := by
    intro A
    ext i j
    simp [OMA.S_mo_337224.bar]
  have bt : ∀ A : OMA.S_mo_337224.M, (OMA.S_mo_337224.bar A).transpose = star A := by
    intro A
    ext i j
    simp [OMA.S_mo_337224.bar]
  have barone : OMA.S_mo_337224.bar 1 = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have barmem : ∀ A : OMA.S_mo_337224.SU,
      OMA.S_mo_337224.bar A.val ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
    intro A
    obtain ⟨h1, h2⟩ := Matrix.mem_specialUnitaryGroup_iff.mp A.property
    rw [Matrix.mem_unitaryGroup_iff] at h1
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, barstar, ← barmul]
    refine ⟨by rw [h1, barone], ?_⟩
    rw [OMA.S_mo_337224.bar, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h2, map_one]
  let c : OMA.S_mo_337224.SU ≃* OMA.S_mo_337224.SU :=
    { toFun := fun A => ⟨OMA.S_mo_337224.bar A.val, barmem A⟩
      invFun := fun A => ⟨OMA.S_mo_337224.bar A.val, barmem A⟩
      left_inv := fun A => Subtype.ext (barbar A.val)
      right_inv := fun A => Subtype.ext (barbar A.val)
      map_mul' := fun A B => Subtype.ext (barmul A.val B.val) }
  let a : OMA.S_mo_337224.H ≃* OMA.S_mo_337224.H :=
    MulEquiv.prodCongr (MulEquiv.refl _) (MulEquiv.prodCongr c c)
  have aa : ∀ g, a (a g) = g := fun g =>
    Prod.ext rfl (Prod.ext (Subtype.ext (barbar _)) (Subtype.ext (barbar _)))
  let tf : OMA.S_mo_337224.sl → OMA.S_mo_337224.sl := fun X =>
    ⟨X.val.transpose, by
      change X.val.transpose.trace = 0
      rw [Matrix.trace_transpose]
      exact X.property⟩
  let τ : OMA.S_mo_337224.sl ≃ₗ[ℂ] OMA.S_mo_337224.sl :=
    { toFun := tf
      invFun := tf
      map_add' := fun X Y => Subtype.ext (Matrix.transpose_add X.val Y.val)
      map_smul' := fun r X => Subtype.ext (Matrix.transpose_smul r X.val)
      left_inv := fun X => Subtype.ext (Matrix.transpose_transpose X.val)
      right_inv := fun X => Subtype.ext (Matrix.transpose_transpose X.val) }
  have keyid : ∀ (g : OMA.S_mo_337224.SU) (X : OMA.S_mo_337224.sl),
      τ (OMA.S_mo_337224.adj (c g) X) = OMA.S_mo_337224.adj g (τ X) := by
    intro g X
    apply Subtype.ext
    change (OMA.S_mo_337224.bar g.val * X.val * star (OMA.S_mo_337224.bar g.val)).transpose =
      g.val * X.val.transpose * star g.val
    rw [barstar, Matrix.transpose_mul, Matrix.transpose_mul, bt, star_star, bt, mul_assoc]
  let C : OMA.S_mo_337224.W ≃ₗ[ℂ] OMA.S_mo_337224.W :=
    LinearEquiv.prodCongr (LinearEquiv.refl ℂ OMA.S_mo_337224.sl)
      (LinearEquiv.prodCongr τ (LinearEquiv.prodCongr τ
        (LinearEquiv.refl ℂ (OMA.S_mo_337224.T × OMA.S_mo_337224.T))))
  have key : ∀ g w, C (OMA.S_mo_337224.branching false (a g) w) =
      OMA.S_mo_337224.branching true g (C w) := by
    intro g w
    refine Prod.ext rfl (Prod.ext (keyid g.2.1 w.2.1)
      (Prod.ext (keyid g.2.2 w.2.2.1) (Prod.ext rfl ?_)))
    change OMA.S_mo_337224.ten _ (OMA.S_mo_337224.bar (OMA.S_mo_337224.bar g.2.1.val))
        (OMA.S_mo_337224.bar (OMA.S_mo_337224.bar g.2.2.val)) _ =
      OMA.S_mo_337224.ten _ g.2.1.val g.2.2.val _
    rw [barbar, barbar]
    rfl
  refine ⟨a, fun g => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro G _ i
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨a g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨a g, congrArg i (aa g)⟩
  · intro G V _ _ _ i ρ
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e.trans C, fun g v => ?_⟩
      change C (e (ρ (i (a g)) v)) = OMA.S_mo_337224.branching true g (C (e v))
      rw [he, key]
    · rintro ⟨e, he⟩
      refine ⟨e.trans C.symm, fun g v => ?_⟩
      change C.symm (e (ρ (i g) v)) = OMA.S_mo_337224.branching false g (C.symm (e v))
      have h1 := he (a g) v
      rw [aa] at h1
      have h2 := key (a g) (C.symm (e v))
      rw [aa, LinearEquiv.apply_symm_apply] at h2
      rw [LinearEquiv.symm_apply_eq, h2, h1]
