import OMAStatements.S_mo_44771

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_44771.main := by
  intro C _ _ M N A f g _ _
  let e := factorThruImage (biprod.desc f g)
  let k := biprod.lift (pullback.fst f g) (-pullback.snd f g)
  have hk : k ≫ e = 0 := by
    apply (cancel_mono (image.ι (biprod.desc f g))).mp
    simp [k, e, Category.assoc, biprod.lift_desc, pullback.condition]
  have kernelLimit : IsLimit (KernelFork.ofι k hk) := by
    refine Fork.IsLimit.mk _ (fun s => pullback.lift (s.ι ≫ biprod.fst)
      (-(s.ι ≫ biprod.snd)) ?_) ?_ ?_
    · have hz : s.ι ≫ biprod.desc f g = 0 := by
        calc
          s.ι ≫ biprod.desc f g = (s.ι ≫ e) ≫ image.ι (biprod.desc f g) := by
            exact ((Category.assoc _ _ _).trans
              (congrArg (s.ι ≫ ·) (image.fac (biprod.desc f g)))).symm
          _ = 0 := by rw [KernelFork.condition s, zero_comp]
      have hsum : (s.ι ≫ biprod.fst) ≫ f + (s.ι ≫ biprod.snd) ≫ g = 0 := by
        rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← biprod.desc_eq]
        exact hz
      rw [Preadditive.neg_comp]
      exact eq_neg_iff_add_eq_zero.mpr hsum
    · intro s
      apply biprod.hom_ext
      · simp only [Fork.ι_ofι, k, Category.assoc, biprod.lift_fst, pullback.lift_fst]
      · rw [Fork.ι_ofι, Category.assoc, show k ≫ biprod.snd = -pullback.snd f g from
          biprod.lift_snd _ _, Preadditive.comp_neg, pullback.lift_snd, neg_neg]
    · intro s m hm
      change m ≫ k = s.ι at hm
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        simpa [k, Category.assoc] using congrArg (· ≫ biprod.fst) hm
      · rw [pullback.lift_snd]
        simpa [k, Category.assoc] using congrArg (fun n => -(n ≫ biprod.snd)) hm
  have cokernelColimit := Abelian.epiIsCokernelOfKernel _ kernelLimit
  have comm : pullback.fst f g ≫ (biprod.inl ≫ e) =
      pullback.snd f g ≫ (biprod.inr ≫ e) := by
    apply (cancel_mono (image.ι (biprod.desc f g))).mp
    simpa [e, Category.assoc] using pullback.condition (f := f) (g := g)
  let descent (s : PushoutCocone (pullback.fst f g) (pullback.snd f g)) :=
    CokernelCofork.IsColimit.desc' cokernelColimit (biprod.desc s.inl s.inr) (by
      simp [k, biprod.lift_desc, s.condition])
  have fac (s : PushoutCocone (pullback.fst f g) (pullback.snd f g)) :
      e ≫ (descent s).val = biprod.desc s.inl s.inr := (descent s).property
  apply IsPushout.of_isColimit' ⟨comm⟩
  refine PushoutCocone.IsColimit.mk comm (fun s => (descent s).val) ?_ ?_ ?_
  · intro s
    simp [Category.assoc, fac]
  · intro s
    simp [Category.assoc, fac]
  · intro s m hm hn
    apply (cancel_epi e).mp
    rw [fac]
    apply biprod.hom_ext'
    · simpa [Category.assoc] using hm
    · simpa [Category.assoc] using hn
