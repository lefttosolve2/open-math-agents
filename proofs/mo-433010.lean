import OMAStatements.S_mo_433010

open Set

theorem OMA.solution : type_of% @OMA.S_mo_433010.main := by
  intro A _
  dsimp only
  have heq : range (fun f : A →ₙ+* ZMod 2 => (f : A → ZMod 2)) =
      {f | f 0 = 0} ∩
      (⋂ a : A, ⋂ b : A, {f | f (a + b) = f a + f b}) ∩
      (⋂ a : A, ⋂ b : A, {f | f (a * b) = f a * f b}) := by
    ext f
    simp only [mem_range, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨⟨map_zero f, map_add f⟩, map_mul f⟩
    · rintro ⟨⟨hz, ha⟩, hm⟩
      exact ⟨{ toFun := f, map_zero' := hz, map_add' := ha, map_mul' := hm }, rfl⟩
  have hadd : Continuous (fun z : ZMod 2 × ZMod 2 => z.1 + z.2) := continuous_of_discreteTopology
  have hmul : Continuous (fun z : ZMod 2 × ZMod 2 => z.1 * z.2) := continuous_of_discreteTopology
  have hA (a b : A) : Continuous (fun f : A → ZMod 2 => f a + f b) := by
    change Continuous ((fun z : ZMod 2 × ZMod 2 => z.1 + z.2) ∘ (fun f : A → ZMod 2 => (f a, f b)))
    exact hadd.comp ((continuous_apply a).prodMk (continuous_apply b))
  have hM (a b : A) : Continuous (fun f : A → ZMod 2 => f a * f b) := by
    change Continuous ((fun z : ZMod 2 × ZMod 2 => z.1 * z.2) ∘ (fun f : A → ZMod 2 => (f a, f b)))
    exact hmul.comp ((continuous_apply a).prodMk (continuous_apply b))
  have hc : IsClosed (range (fun f : A →ₙ+* ZMod 2 => (f : A → ZMod 2))) := by
    rw [heq]
    exact ((isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (continuous_apply (a + b)) (hA a b))).inter
      (isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (continuous_apply (a * b)) (hM a b))
  refine ⟨hc, hc.isCompact, ?_⟩
  intro f g h
  ext a
  have he : f a = 0 ↔ g a = 0 := Set.ext_iff.mp h a
  have hbin (x : ZMod 2) : x = 0 ∨ x = 1 := by
    have h := x.val_lt
    have hv : x.val = 0 ∨ x.val = 1 := by omega
    rcases hv with hv | hv
    · exact Or.inl (by simpa [hv] using (ZMod.natCast_zmod_val x).symm)
    · exact Or.inr (by simpa [hv] using (ZMod.natCast_zmod_val x).symm)
  rcases hbin (f a) with hf | hf
  · exact hf.trans (he.mp hf).symm
  · rcases hbin (g a) with hg | hg
    · exact False.elim (one_ne_zero (hf.symm.trans (he.mpr hg)))
    · exact hf.trans hg.symm
