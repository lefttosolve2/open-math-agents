import OMAStatements.S_mo_152223

open OMA.S_mo_152223 Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_152223.main := by
  classical
  intro X _
  let o : Disk := ⟨0, by simp⟩
  let polar := homeomorphUnitSphereProd ℂ
  let switch : {x : Disk // x ≠ o} ≃ₜ
      {z : ({0}ᶜ : Set ℂ) // ‖(z : ℂ)‖ ≤ 1} := {
    toFun := fun x => ⟨⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩, mem_closedBall_zero_iff.mp x.1.2⟩
    invFun := fun z => ⟨⟨z.1.1, mem_closedBall_zero_iff.mpr z.2⟩, fun h => z.1.2 (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let restrictPolar := polar.subtype (p := fun z : ({0}ᶜ : Set ℂ) => ‖(z : ℂ)‖ ≤ 1)
    (q := fun z : sphere (0 : ℂ) 1 × Ioi (0 : ℝ) => z.2.1 ≤ 1) (fun z => by simp [polar, homeomorphUnitSphereProd_apply_snd_coe])
  let unpack : {z : sphere (0 : ℂ) 1 × Ioi (0 : ℝ) // z.2.1 ≤ 1} ≃ₜ Cylinder := {
    toFun := fun z => (z.1.1, ⟨z.1.2.1, z.1.2.2, z.2⟩)
    invFun := fun z => ⟨(z.1, ⟨z.2.1, z.2.2.1⟩), z.2.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let model := switch.trans (restrictPolar.trans unpack)
  constructor
  · rintro ⟨h⟩
    have ht : T2Space X := h.isEmbedding.t2Space
    refine ⟨h.symm.compactSpace, ht, h.symm o, ?_⟩
    exact ⟨(h.subtype (p := fun x => x ≠ h.symm o) (q := fun y => y ≠ o)
      (fun x => not_congr (h.eq_symm_apply (x := x) (y := o)))).trans model⟩
  · rintro ⟨hc, ht, p, ⟨h⟩⟩
    letI := hc
    letI := ht
    let source := OnePoint.equivOfIsEmbeddingOfRangeEq p
      (Subtype.val : {x : X // x ≠ p} → X) Topology.IsEmbedding.subtypeVal (by ext; simp)
    let target := OnePoint.equivOfIsEmbeddingOfRangeEq o
      (Subtype.val : {x : Disk // x ≠ o} → Disk) Topology.IsEmbedding.subtypeVal (by ext; simp)
    exact ⟨source.symm.trans ((h.trans model.symm).onePointCongr.trans target)⟩
