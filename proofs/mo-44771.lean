import OMAStatements.S_mo_44771

-- Problem: Sum of subobjects
-- Upstream: formal-conjectures statements/mo-44771.lean:0 (declaration OMA.S_mo_44771.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Write `t, l` for the pullback projections, `π : M ⊞ N ⟶ I` for `factorThruImage (desc f g)`,
so `π ≫ ι = desc f g` with `ι` the (mono) image inclusion.
* The square commutes: after `ι` both sides are `t ≫ f = l ≫ g`.
* `lift t (-l)` is a kernel of `desc f g`: it is `lift t l ≫ e` and `desc f g = e ≫ desc f (-g)`
  for the involution `e = 𝟙 ⊞ (-𝟙)`, and `lift t l` is a kernel of `desc f (-g)`
  (`Abelian.isLimitPullbackToBiproduct`).
* Hence it is a kernel of the epimorphism `π` (`isKernelOfComp`), so `π` is its cokernel
  (`Abelian.epiIsCokernelOfKernel`).
* `desc (inl ≫ π) (inr ≫ π) = π`, so the cokernel cofork of the square is colimiting, i.e. the
  square is a pushout (`CommSq.isColimitEquivIsColimitCokernelCofork`).
-/

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_44771.main := by
  intro C _ _ M N A f g _ _
  set t := pullback.fst f g
  set l := pullback.snd f g
  set h := biprod.desc f g with hh
  set π := factorThruImage h
  have hπι : π ≫ image.ι h = h := image.fac h
  -- commutativity
  have sq : CommSq t l (biprod.inl ≫ π) (biprod.inr ≫ π) := ⟨by
    rw [← cancel_mono (image.ι h)]
    simp only [Category.assoc, hπι, hh, biprod.inl_desc, biprod.inr_desc]
    exact pullback.condition⟩
  -- the involution
  let e : M ⊞ N ⟶ M ⊞ N := biprod.map (𝟙 M) (-𝟙 N)
  have hee : e ≫ e = 𝟙 _ := by
    apply biprod.hom_ext' <;> simp [e]
  have heh : e ≫ biprod.desc f (-g) = h := by
    apply biprod.hom_ext' <;> simp [e, hh]
  have hk : biprod.lift t (-l) = biprod.lift t l ≫ e := by
    apply biprod.hom_ext <;> simp [e]
  have i₀ := Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct f g
  have hkz : biprod.lift t (-l) ≫ h = 0 := by
    rw [hk, Category.assoc, ← heh, ← Category.assoc (e), hee, Category.id_comp]
    exact (Abelian.PullbackToBiproductIsKernel.pullbackToBiproductFork f g).condition.trans
      (by simp)
  -- `lift t (-l)` is a kernel of `h`
  have hsz : ∀ s : KernelFork h, (Fork.ι s ≫ e) ≫ biprod.desc f (-g) = 0 := fun s => by
    rw [Category.assoc, heh]; exact KernelFork.condition s
  let lift : ∀ s : KernelFork h, s.pt ⟶ pullback f g := fun s =>
    i₀.lift (KernelFork.ofι (Fork.ι s ≫ e) (hsz s))
  have liftι : ∀ s : KernelFork h, lift s ≫ biprod.lift t l = Fork.ι s ≫ e := fun s =>
    i₀.fac (KernelFork.ofι (Fork.ι s ≫ e) (hsz s)) WalkingParallelPair.zero
  have iK : IsLimit (KernelFork.ofι (biprod.lift t (-l)) hkz) := by
    refine Fork.IsLimit.mk (KernelFork.ofι (biprod.lift t (-l)) hkz) lift (fun s => ?_)
      (fun s m hm => ?_)
    · change lift s ≫ biprod.lift t (-l) = Fork.ι s
      rw [hk, ← Category.assoc, liftι, Category.assoc, hee, Category.comp_id]
    · change m ≫ biprod.lift t (-l) = Fork.ι s at hm
      apply Fork.IsLimit.hom_ext i₀
      change m ≫ biprod.lift t l = lift s ≫ biprod.lift t l
      rw [liftι]
      calc m ≫ biprod.lift t l = m ≫ (biprod.lift t l ≫ e) ≫ e := by
            rw [Category.assoc, hee, Category.comp_id]
        _ = (m ≫ biprod.lift t (-l)) ≫ e := by rw [← hk, Category.assoc]
        _ = Fork.ι s ≫ e := by rw [hm]
  -- hence a kernel of `π`
  have hkπ : biprod.lift t (-l) ≫ π = 0 := by
    rw [← cancel_mono (image.ι h), Category.assoc, hπι, hkz, zero_comp]
  have iKπ := isKernelOfComp (image.ι h) h iK hkπ hπι
  have cK := Abelian.epiIsCokernelOfKernel _ iKπ
  -- the cokernel cofork of the square
  have hdesc : biprod.desc (biprod.inl ≫ π) (biprod.inr ≫ π) = π := by
    apply biprod.hom_ext' <;> simp
  have cK' : IsColimit sq.cokernelCofork :=
    IsColimit.ofIsoColimit cK (Cofork.ext (Iso.refl _) (by simp [hdesc]))
  exact IsPushout.of_isColimit' sq ((sq.isColimitEquivIsColimitCokernelCofork).symm cK')
