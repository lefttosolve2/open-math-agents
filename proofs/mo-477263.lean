import OMAStatements.S_mo_477263

open scoped Manifold
open OMA.S_mo_477263

private theorem shear_apply (t : ℝ) (v : Plane) : shear t v = (v.1 + t * v.2, v.2) := rfl

private theorem mem_horizontal (v : Plane) : v ∈ horizontal ↔ v.2 = 0 := Iff.rfl

theorem OMA.solution : type_of% @OMA.S_mo_477263.main := by
  have hsmooth : ContDiff ℝ ⊤ (fun p : ℝ × Plane => shear p.1 p.2) := by
    simp only [shear_apply]
    fun_prop
  refine ⟨hsmooth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold tangentAction
    fun_prop
  · unfold lineAction
    fun_prop
  · unfold includeHorizontal
    fun_prop
  · unfold quotientProjection
    fun_prop
  · intro x
    simp [shear_apply]
  · intro s t x
    simp only [shear_apply, Prod.mk.injEq, and_true]
    ring
  · intro s t h
    simpa [shear_apply] using congrArg Prod.fst h
  · intro t p
    change (shear t p.1, mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (shear t) p.1 p.2) =
      (shear t p.1, shear t p.2)
    rw [mfderiv_eq_fderiv, (shear t).hasFDerivAt.fderiv]
    rfl
  · intro p q h
    apply Prod.ext
    · exact congrArg (fun z : TangentCoords => z.1) h
    · exact congrArg (fun z : TangentCoords => z.2.1) h
  · intro p
    exact ⟨(p.1, (0, p.2)), rfl⟩
  · intro x v
    rw [mem_horizontal]
    constructor
    · intro hv
      exact ⟨v.1, Prod.ext rfl (Prod.ext rfl hv.symm)⟩
    · rintro ⟨u, hu⟩
      exact (congrArg (fun z : TangentCoords => z.2.2) hu).symm
  · intro x v
    simp [quotientProjection, mem_horizontal]
  · intro t p
    simp [includeHorizontal, lineAction, tangentAction, shear_apply]
  · intro t p
    simp [quotientProjection, lineAction, tangentAction, shear_apply]
  · rintro ⟨C, hC, hInv⟩
    let decomposition := Submodule.prodEquivOfIsCompl horizontal (C 0) (hC 0)
    obtain ⟨⟨a, b⟩, hab⟩ := decomposition.surjective (0, 1)
    change (a : Plane) + (b : Plane) = ((0 : ℝ), (1 : ℝ)) at hab
    have ha : (a : Plane).2 = 0 := (mem_horizontal a).mp a.property
    have hb : (b : Plane).2 = 1 := by
      simpa [ha] using congrArg Prod.snd hab
    have hfix : shear 1 (0 : Plane) = 0 := by simp [shear_apply]
    have hb' : shear 1 (b : Plane) ∈ C 0 := by
      simpa only [hfix] using hInv 1 0 b b.property
    have hshift : shear 1 (b : Plane) - (b : Plane) = (1, 0) := by
      apply Prod.ext
      · change (shear 1 (b : Plane)).1 - (b : Plane).1 = 1
        rw [shear_apply, hb]
        ring
      · change (shear 1 (b : Plane)).2 - (b : Plane).2 = 0
        simp [shear_apply]
    have hd : ((1 : ℝ), (0 : ℝ)) ∈ C 0 :=
      hshift ▸ (C 0).sub_mem hb' b.property
    have hzero := Submodule.disjoint_def.mp (hC 0).disjoint (1, 0)
      ((mem_horizontal (1, 0)).mpr rfl) hd
    exact one_ne_zero (congrArg Prod.fst hzero)
