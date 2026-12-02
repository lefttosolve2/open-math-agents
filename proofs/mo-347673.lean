import OMAStatements.S_mo_347673

open NormedSpace Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_347673.main := by
  intro K _ X _ _ _ hsurj
  apply (isEmbedding_inclusionInDoubleDualWeak K X).isCompact_iff.mpr
  rw [Set.image_image]
  have hcomp :
      (inclusionInDoubleDualWeak K X) ∘ (toWeakSpace K X) =
        StrongDual.toWeakDual ∘ inclusionInDoubleDual K X := rfl
  change IsCompact (((inclusionInDoubleDualWeak K X) ∘ (toWeakSpace K X)) '' closedBall 0 1)
  rw [hcomp, Set.image_comp]
  have hn (x : X) : dist (inclusionInDoubleDual K X x) 0 = dist x 0 := by
    have he := (inclusionInDoubleDualLi (E := X) K).isometry.dist_eq x 0
    change dist (inclusionInDoubleDual K X x) (inclusionInDoubleDual K X 0) = dist x 0 at he
    rw [map_zero] at he
    exact he
  have himage : inclusionInDoubleDual K X '' closedBall (0:X) 1 =
      closedBall (0 : StrongDual K (StrongDual K X)) 1 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change dist (inclusionInDoubleDual K X x) 0 ≤ 1
      exact (hn x).trans_le (mem_closedBall.mp hx)
    · intro hy
      obtain ⟨x,rfl⟩ := hsurj y
      refine ⟨x,?_, rfl⟩
      change dist (inclusionInDoubleDual K X x) 0 ≤ 1 at hy
      exact mem_closedBall.mpr ((hn x).symm.trans_le hy)
  rw [himage, LinearEquiv.image_eq_preimage_symm]
  exact WeakDual.isCompact_closedBall _ _
