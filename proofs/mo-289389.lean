import OMAStatements.S_mo_289389

namespace OMA.P_mo_289389

open OMA.S_mo_289389

/-! ## Section 1: Basic Extensionality & Group Action Utilities -/

private theorem t1ContMap_ext {X Y : T1Space} {f g : T1ContMap X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f1 hf1 =>
    cases g with
    | mk g1 hg1 =>
      have hfg : f1 = g1 := funext h
      subst hfg
      rfl

private theorem natTrans_ext {C : PointedCat} {F G : ModuliFunctor C}
    {α β : NatTrans F G} (h : ∀ T ξ, α.app T ξ = β.app T ξ) : α = β := by
  cases α with
  | mk a ha =>
    cases β with
    | mk b hb =>
      have hab : a = b := funext fun T => funext fun ξ => h T ξ
      subst hab
      rfl

private theorem sameOrbit_refl (S : T1GSpace) (x : S.carrier) : SameOrbit S x x :=
  ⟨S.gOne, S.act_one x⟩

private theorem sameOrbit_symm (S : T1GSpace) {x y : S.carrier} (h : SameOrbit S x y) :
    SameOrbit S y x := by
  rcases h with ⟨g, hg⟩
  refine ⟨S.gInv g, ?_⟩
  rw [← hg, ← S.act_mul, S.gInv_mul, S.act_one]

private theorem sameOrbit_trans (S : T1GSpace) {x y z : S.carrier}
    (h1 : SameOrbit S x y) (h2 : SameOrbit S y z) : SameOrbit S x z := by
  rcases h1 with ⟨g1, hg1⟩
  rcases h2 with ⟨g2, hg2⟩
  refine ⟨S.gMul g2 g1, ?_⟩
  rw [S.act_mul, hg1, hg2]

private theorem quot_sameOrbit_eq_iff (S : T1GSpace) (x y : S.carrier) :
    Quot.mk (SameOrbit S) x = Quot.mk (SameOrbit S) y ↔ SameOrbit S x y := by
  constructor
  · intro h
    let P : Quot (SameOrbit S) → Prop :=
      Quot.lift (SameOrbit S x) fun a b hab =>
        propext ⟨fun hxa => sameOrbit_trans S hxa hab,
          fun hxb => sameOrbit_trans S hxb (sameOrbit_symm S hab)⟩
    have hx : P (Quot.mk (SameOrbit S) x) := sameOrbit_refl S x
    rw [h] at hx
    exact hx
  · exact Quot.sound

private theorem inOrbitClosure_self (S : T1GSpace) (x : S.carrier) : InOrbitClosure S x x :=
  fun _ _ h => S.act_one x ▸ h S.gOne

private theorem inOrbitClosure_closed (S : T1GSpace) (x : S.carrier) :
    S.IsClosed (InOrbitClosure S x) := by
  let ι := { Z : S.carrier → Prop // S.IsClosed Z ∧ ∀ g : S.G, Z (S.act g x) }
  have hcl : S.IsClosed (fun y => ∀ i : ι, i.val y) :=
    S.closed_sInter ι (fun i => i.val) (fun i => i.property.1)
  have hEq : InOrbitClosure S x = (fun y => ∀ i : ι, i.val y) :=
    funext fun y => propext
      ⟨fun hy i => hy i.val i.property.1 i.property.2,
       fun hy Z hZ hgx => hy ⟨Z, hZ, hgx⟩⟩
  rw [hEq]
  exact hcl

private theorem inOrbitClosure_ginv (S : T1GSpace) (x : S.carrier) :
    IsGInvariantSet S (InOrbitClosure S x) := by
  intro g y hy Z hZ hgx
  have hZ' : S.IsClosed (fun w => Z (S.act g w)) := S.act_continuous g Z hZ
  have hgx' : ∀ h : S.G, Z (S.act g (S.act h x)) := fun h => by
    rw [← S.act_mul]
    exact hgx (S.gMul g h)
  exact hy (fun w => Z (S.act g w)) hZ' hgx'

/-! ## Section 2: Part 1 — Good Quotient ⟹ Categorical Quotient, S-Equivalence, & Corepresentability -/

private theorem goodQuotient_isCategorical (S : T1GSpace) (Y : T1Space)
    (π : T1ContMap S.toT1Space Y) (hg : IsGoodQuotient S Y π) :
    IsCategoricalQuotient S Y π := by
  rcases hg with ⟨hπinv, hπsurj, hπquot, _, hπsep⟩
  refine ⟨hπinv, fun Z f hfinv => ?_⟩
  have hfactor : ∀ x₁ x₂ : S.carrier, π.toFun x₁ = π.toFun x₂ → f.toFun x₁ = f.toFun x₂ := by
    intro x₁ x₂ hπ
    exact Classical.byContradiction fun hne => by
      let Z₁ : S.carrier → Prop := fun x => f.toFun x = f.toFun x₁
      let Z₂ : S.carrier → Prop := fun x => f.toFun x = f.toFun x₂
      have hZ₁ : S.IsClosed Z₁ := f.continuous (fun z => z = f.toFun x₁) (Z.closed_singleton (f.toFun x₁))
      have hZ₂ : S.IsClosed Z₂ := f.continuous (fun z => z = f.toFun x₂) (Z.closed_singleton (f.toFun x₂))
      have hI₁ : IsGInvariantSet S Z₁ := fun g x hx => (hfinv g x).trans hx
      have hI₂ : IsGInvariantSet S Z₂ := fun g x hx => (hfinv g x).trans hx
      have hdisj : ∀ x, ¬ (Z₁ x ∧ Z₂ x) := fun x ⟨h1, h2⟩ => hne (h1.symm.trans h2)
      exact hπsep Z₁ Z₂ hZ₁ hI₁ hZ₂ hI₂ hdisj x₁ x₂ rfl rfl hπ
  let gFun : Y.carrier → Z.carrier := fun y => f.toFun (Classical.choose (hπsurj y))
  have hcomp : ∀ x : S.carrier, gFun (π.toFun x) = f.toFun x := fun x =>
    hfactor (Classical.choose (hπsurj (π.toFun x))) x (Classical.choose_spec (hπsurj (π.toFun x)))
  let g : T1ContMap Y Z :=
    { toFun := gFun
      continuous := fun U hU => by
        rw [hπquot]
        have hEq : (fun x => U (gFun (π.toFun x))) = (fun x => U (f.toFun x)) :=
          funext fun x => congrArg U (hcomp x)
        rw [hEq]
        exact f.continuous U hU }
  refine ⟨g, hcomp, fun g' hg' => ?_⟩
  apply t1ContMap_ext
  intro y
  rcases hπsurj y with ⟨x, hx⟩
  rw [← hx]
  exact (hg' x).trans (hcomp x).symm

private theorem goodQuotient_sEquiv (S : T1GSpace) (Y : T1Space)
    (π : T1ContMap S.toT1Space Y) (hg : IsGoodQuotient S Y π) (x₁ x₂ : S.carrier) :
    π.toFun x₁ = π.toFun x₂ ↔ SEquiv S x₁ x₂ := by
  rcases hg with ⟨hπinv, _, _, _, hπsep⟩
  constructor
  · intro hπ
    exact Classical.byContradiction fun hnot => by
      have hdisj : ∀ z, ¬ (InOrbitClosure S x₁ z ∧ InOrbitClosure S x₂ z) :=
        fun z hz => hnot ⟨z, hz⟩
      exact hπsep (InOrbitClosure S x₁) (InOrbitClosure S x₂)
        (inOrbitClosure_closed S x₁) (inOrbitClosure_ginv S x₁)
        (inOrbitClosure_closed S x₂) (inOrbitClosure_ginv S x₂)
        hdisj x₁ x₂ (inOrbitClosure_self S x₁) (inOrbitClosure_self S x₂) hπ
  · rintro ⟨z, hz₁, hz₂⟩
    have h1 : π.toFun z = π.toFun x₁ :=
      hz₁ (fun x => π.toFun x = π.toFun x₁)
        (π.continuous (fun y => y = π.toFun x₁) (Y.closed_singleton (π.toFun x₁)))
        (fun g => hπinv g x₁)
    have h2 : π.toFun z = π.toFun x₂ :=
      hz₂ (fun x => π.toFun x = π.toFun x₂)
        (π.continuous (fun y => y = π.toFun x₂) (Y.closed_singleton (π.toFun x₂)))
        (fun g => hπinv g x₂)
    exact h1.symm.trans h2

private theorem goodQuotient_corepresents (S : T1GSpace) (M : ModuliFunctor T1TopCat)
    (P : GITPresentation S M) (Y : T1Space) (π : T1ContMap S.toT1Space Y)
    (hg : IsGoodQuotient S Y π) :
    Corepresents M Y (P.liftMap π hg.1) := by
  have hcat := goodQuotient_isCategorical S Y π hg
  intro Z Ψ
  rcases hcat.2 Z (P.evalMap Ψ) (P.evalMap_inv Ψ) with ⟨g, hgcomp, hguniq⟩
  refine ⟨g, ?_, ?_⟩
  · have heval : P.evalMap (natComp (yonedaPost g) (P.liftMap π hg.1)) = P.evalMap Ψ := by
      rw [P.eval_natComp g (P.liftMap π hg.1), P.eval_lift π hg.1]
      exact t1ContMap_ext hgcomp
    have hnat : natComp (yonedaPost g) (P.liftMap π hg.1) = Ψ := by
      rw [← P.lift_eval (natComp (yonedaPost g) (P.liftMap π hg.1)), ← P.lift_eval Ψ]
      congr 1
    intro T ξ
    rw [hnat]
  · intro g' hg'
    have hnat' : natComp (yonedaPost g') (P.liftMap π hg.1) = Ψ := natTrans_ext hg'
    have heval' : T1TopCat.comp g' π = P.evalMap Ψ := by
      have h1 := congrArg P.evalMap hnat'
      rw [P.eval_natComp g' (P.liftMap π hg.1), P.eval_lift π hg.1] at h1
      exact h1
    exact hguniq g' fun x => congrArg (fun m => m.toFun x) heval'

/-! ## Section 3: Part 2 — Exact Characterization (Coarse Moduli Space ⟺ Geometric Quotient) -/

private theorem part2_coarse_iff (S : T1GSpace) (M : ModuliFunctor T1TopCat)
    (P : GITPresentation S M) (Y : T1Space) (π : T1ContMap S.toT1Space Y)
    (hg : IsGoodQuotient S Y π) :
    (IsCoarseModuliSpace M Y (P.liftMap π hg.1) ↔ IsGeometricQuotient S Y π) ∧
    (IsCoarseModuliSpace M Y (P.liftMap π hg.1) ↔
      ∀ x₁ x₂ : S.carrier, SEquiv S x₁ x₂ → SameOrbit S x₁ x₂) := by
  have hcorep : Corepresents M Y (P.liftMap π hg.1) := goodQuotient_corepresents S M P Y π hg
  have hsurj_pt : ∀ u : T1ContMap ptSpace Y, ∃ ξ : M.obj ptSpace, (P.liftMap π hg.1).app ptSpace ξ = u := by
    intro u
    rcases hg.2.1 (u.toFun ()) with ⟨x, hx⟩
    refine ⟨P.pointOf x, t1ContMap_ext fun t => ?_⟩
    cases t
    exact (P.lift_point π hg.1 x).trans hx
  have hinj_iff : (∀ ξ₁ ξ₂ : M.obj ptSpace,
      (P.liftMap π hg.1).app ptSpace ξ₁ = (P.liftMap π hg.1).app ptSpace ξ₂ → ξ₁ = ξ₂) ↔
      (∀ x₁ x₂ : S.carrier, π.toFun x₁ = π.toFun x₂ → SameOrbit S x₁ x₂) := by
    constructor
    · intro hinj x₁ x₂ hπ
      have hmap : (P.liftMap π hg.1).app ptSpace (P.pointOf x₁) =
          (P.liftMap π hg.1).app ptSpace (P.pointOf x₂) := by
        apply t1ContMap_ext
        intro t
        cases t
        rw [P.lift_point π hg.1 x₁, P.lift_point π hg.1 x₂, hπ]
      exact (P.pointOf_eq_iff x₁ x₂).mp (hinj _ _ hmap)
    · intro hfib ξ₁ ξ₂ hmap
      rcases P.pointOf_surj ξ₁ with ⟨x₁, rfl⟩
      rcases P.pointOf_surj ξ₂ with ⟨x₂, rfl⟩
      have hπ : π.toFun x₁ = π.toFun x₂ := by
        have h1 := congrArg (fun m => m.toFun ()) hmap
        rw [P.lift_point π hg.1 x₁, P.lift_point π hg.1 x₂] at h1
        exact h1
      exact (P.pointOf_eq_iff x₁ x₂).mpr (hfib x₁ x₂ hπ)
  have h1 : IsCoarseModuliSpace M Y (P.liftMap π hg.1) ↔ IsGeometricQuotient S Y π := by
    constructor
    · rintro ⟨_, hinj, _⟩
      refine ⟨hg, fun x₁ x₂ => ⟨hinj_iff.mp hinj x₁ x₂, ?_⟩⟩
      rintro ⟨g, rfl⟩
      exact (hg.1 g x₁).symm
    · rintro ⟨_, hfib⟩
      exact ⟨hcorep, hinj_iff.mpr (fun x₁ x₂ hπ => (hfib x₁ x₂).mp hπ), hsurj_pt⟩
  have h2 : IsCoarseModuliSpace M Y (P.liftMap π hg.1) ↔
      ∀ x₁ x₂ : S.carrier, SEquiv S x₁ x₂ → SameOrbit S x₁ x₂ := by
    rw [h1]
    constructor
    · rintro ⟨_, hfib⟩ x₁ x₂ hseq
      exact (hfib x₁ x₂).mp ((goodQuotient_sEquiv S Y π hg x₁ x₂).mpr hseq)
    · intro hseq
      refine ⟨hg, fun x₁ x₂ => ⟨fun hπ => hseq x₁ x₂ ((goodQuotient_sEquiv S Y π hg x₁ x₂).mp hπ), ?_⟩⟩
      rintro ⟨g, rfl⟩
      exact (hg.1 g x₁).symm
  exact ⟨h1, h2⟩

/-! ## Section 4: Canonical `GITPresentation` of `orbitModuliFunctor S` -/

private def ptConstMap (X : T1Space) (x : X.carrier) : T1ContMap ptSpace X where
  toFun := fun _ => x
  continuous := fun _ _ => trivial

private def gActContMap (S : T1GSpace) (g : S.G) : T1ContMap S.toT1Space S.toT1Space where
  toFun := S.act g
  continuous := S.act_continuous g

private def orbitUnivFamily (S : T1GSpace) : (orbitModuliFunctor S).obj S.toT1Space :=
  ⟨Quot.mk (SameOrbit S), fun _ hZ _ => hZ⟩

private def orbitLiftMap (S : T1GSpace) {Z : T1Space} (f : T1ContMap S.toT1Space Z)
    (hf : IsGInvariantMap S f.toFun) :
    NatTrans (orbitModuliFunctor S) (repFunctor T1TopCat Z) where
  app := fun T ξ =>
    { toFun := fun t => Quot.lift f.toFun (fun x y hxy => by
        rcases hxy with ⟨g, hg⟩
        rw [← hg, hf g x]) (ξ.val t)
      continuous := fun U hU => by
        let Z' : S.carrier → Prop := fun x => U (f.toFun x)
        have hZ' : S.IsClosed Z' := f.continuous U hU
        have hI' : IsGInvariantSet S Z' := fun g x hx => by
          change U (f.toFun (S.act g x))
          rw [hf g x]
          exact hx
        have hT := ξ.property Z' hZ' hI'
        have hEq : (fun t => U (Quot.lift f.toFun (fun x y hxy => by
            rcases hxy with ⟨g, hg⟩; rw [← hg, hf g x]) (ξ.val t))) =
            (fun t => Quot.lift (fun x => Z' x)
              (fun x y hxy => propext
                ⟨(fun hx => match hxy with | ⟨g, hg⟩ => hg ▸ hI' g x hx),
                 (fun hy => by
                   rcases hxy with ⟨g, hg⟩
                   have h1 : S.act (S.gInv g) y = x := by
                     rw [← hg, ← S.act_mul, S.gInv_mul, S.act_one]
                   exact h1 ▸ hI' (S.gInv g) y hy)⟩) (ξ.val t)) := by
          funext t
          induction ξ.val t using Quot.ind with
          | _ x => rfl
        rw [hEq]
        exact hT }
  naturality := fun _ _ => rfl

private def orbitGITPresentation (S : T1GSpace) :
    GITPresentation S (orbitModuliFunctor S) where
  univFamily := orbitUnivFamily S
  evalMap := fun Ψ => Ψ.app S.toT1Space (orbitUnivFamily S)
  evalMap_inv := fun Ψ g x => by
    have hmap : (orbitModuliFunctor S).map (gActContMap S g) (orbitUnivFamily S) =
        orbitUnivFamily S := by
      apply Subtype.ext
      funext y
      exact (Quot.sound ⟨g, rfl⟩ : Quot.mk (SameOrbit S) y = Quot.mk (SameOrbit S) (S.act g y)).symm
    have hnat := Ψ.naturality (gActContMap S g) (orbitUnivFamily S)
    rw [hmap] at hnat
    exact (congrArg (fun m => m.toFun x) hnat).symm
  liftMap := fun f hf => orbitLiftMap S f hf
  eval_lift := fun _ _ => rfl
  lift_eval := fun Ψ => by
    apply natTrans_ext
    intro T ξ
    apply t1ContMap_ext
    intro t
    dsimp only [orbitLiftMap]
    induction hq : ξ.val t using Quot.ind with
    | _ x =>
      dsimp only
      have hfam : (orbitModuliFunctor S).map (ptConstMap T t) ξ =
          (orbitModuliFunctor S).map (ptConstMap S.toT1Space x) (orbitUnivFamily S) := by
        apply Subtype.ext
        funext u
        cases u
        exact hq
      have h1 := congrArg (fun m => m.toFun ()) (Ψ.naturality (ptConstMap T t) ξ)
      have h2 := congrArg (fun m => m.toFun ()) (Ψ.naturality (ptConstMap S.toT1Space x) (orbitUnivFamily S))
      rw [hfam] at h1
      exact h2.symm.trans h1
  eval_natComp := fun _ _ => rfl
  pointOf := fun x => ⟨fun _ => Quot.mk (SameOrbit S) x, fun _ _ _ => trivial⟩
  pointOf_surj := fun ξ => by
    induction hq : ξ.val () using Quot.ind with
    | _ x =>
      refine ⟨x, Subtype.ext (funext fun u => ?_)⟩
      cases u
      exact hq.symm
  pointOf_eq_iff := fun x₁ x₂ => by
    constructor
    · intro h
      have h1 : Quot.mk (SameOrbit S) x₁ = Quot.mk (SameOrbit S) x₂ :=
        congrArg (fun ξ => ξ.val ()) h
      exact (quot_sameOrbit_eq_iff S x₁ x₂).mp h1
    · intro h
      apply Subtype.ext
      funext u
      cases u
      exact Quot.sound h
  lift_point := fun _ _ _ => rfl

/-! ## Section 5: Part 3 — Zariski Counterexample (`affineLineGSpace`) -/

private theorem affineLine_ginv_closed_contains_none (Z : Option Int → Prop)
    (hZ : optIntClosed Z) (hinv : IsGInvariantSet affineLineGSpace Z)
    (x : Option Int) (hx : Z x) : Z none := by
  cases x with
  | none => exact hx
  | some z0 =>
    rcases hZ with huniv | ⟨N, hN⟩
    · exact huniv none
    · have hbig : Z (some (Int.ofNat N)) := by
        have h1 : affineLineGSpace.act (Int.ofNat N - z0) (some z0) = some (Int.ofNat N) := by
          dsimp only [affineLineGSpace]
          apply congrArg some
          rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero]
        exact h1 ▸ hinv (Int.ofNat N - z0) (some z0) hx
      have hlt : (Int.ofNat N).natAbs < N := hN (Int.ofNat N) hbig
      exact False.elim (Nat.lt_irrefl N hlt)

private theorem affineLine_goodQuotient :
    IsGoodQuotient affineLineGSpace ptSpace (toPtMap affineLineGSpace.toT1Space) := by
  refine ⟨fun _ _ => rfl, fun y => ⟨none, by cases y; rfl⟩, ?_, ?_, ?_⟩
  · intro U
    exact ⟨fun hU => (toPtMap affineLineGSpace.toT1Space).continuous U hU, fun _ => trivial⟩
  · intro _ _ _
    trivial
  · intro Z₁ Z₂ hZ₁ hI₁ hZ₂ hI₂ hdisj x₁ x₂ hx₁ hx₂ _
    exact hdisj none ⟨affineLine_ginv_closed_contains_none Z₁ hZ₁ hI₁ x₁ hx₁,
      affineLine_ginv_closed_contains_none Z₂ hZ₂ hI₂ x₂ hx₂⟩

private theorem affineLine_not_geometric :
    ¬ IsGeometricQuotient affineLineGSpace ptSpace (toPtMap affineLineGSpace.toT1Space) := by
  rintro ⟨_, hfib⟩
  rcases (hfib none (some 0)).mp rfl with ⟨g, hg⟩
  cases hg

/-! ## Section 6: Part 4 — Stable Locus, S-Equivalence Functor, & Uniqueness -/

private theorem stableOrbit_sameOrbit (x₁ x₂ : Int) :
    SameOrbit stableOrbitGSpace x₁ x₂ := by
  refine ⟨x₂ - x₁, ?_⟩
  change (x₂ - x₁) + x₁ = x₂
  rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero]

private theorem stableOrbit_geometric :
    IsGeometricQuotient stableOrbitGSpace ptSpace (toPtMap stableOrbitGSpace.toT1Space) := by
  refine ⟨⟨fun _ _ => rfl, fun y => ⟨(0 : Int), by cases y; rfl⟩,
      fun U => ⟨fun hU => (toPtMap stableOrbitGSpace.toT1Space).continuous U hU, fun _ => trivial⟩,
      fun _ _ _ => trivial,
      fun Z₁ Z₂ _ hI₁ _ hI₂ hdisj x₁ x₂ hx₁ hx₂ _ => ?_⟩,
    fun x₁ x₂ => ⟨fun _ => stableOrbit_sameOrbit x₁ x₂, fun _ => rfl⟩⟩
  rcases stableOrbit_sameOrbit x₁ x₂ with ⟨g, hg⟩
  exact hdisj x₂ ⟨hg ▸ hI₁ g x₁ hx₁, hx₂⟩

private theorem affineLine_inOrbitClosure_none (x : Option Int) :
    InOrbitClosure affineLineGSpace x none := by
  intro Z hZ hgx
  cases x with
  | none => exact hgx affineLineGSpace.gOne
  | some z0 =>
    rcases hZ with huniv | ⟨N, hN⟩
    · exact huniv none
    · have hbig : Z (some (Int.ofNat N)) := by
        have h1 : affineLineGSpace.act (Int.ofNat N - z0) (some z0) = some (Int.ofNat N) := by
          dsimp only [affineLineGSpace]
          apply congrArg some
          rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero]
        exact h1 ▸ hgx (Int.ofNat N - z0)
      have hlt : (Int.ofNat N).natAbs < N := hN (Int.ofNat N) hbig
      exact False.elim (Nat.lt_irrefl N hlt)

private theorem affineLine_all_sEquiv (x₁ x₂ : Option Int) :
    SEquiv affineLineGSpace x₁ x₂ :=
  ⟨none, affineLine_inOrbitClosure_none x₁, affineLine_inOrbitClosure_none x₂⟩

private theorem affineLine_sEquiv_coarse :
    ∃ Φ : NatTrans (sEquivModuliFunctor affineLineGSpace) (repFunctor T1TopCat ptSpace),
      IsCoarseModuliSpace (sEquivModuliFunctor affineLineGSpace) ptSpace Φ := by
  let Φ : NatTrans (sEquivModuliFunctor affineLineGSpace) (repFunctor T1TopCat ptSpace) :=
    { app := fun T _ => toPtMap T
      naturality := fun _ _ => rfl }
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro Z Ψ
    let ξ0 : (sEquivModuliFunctor affineLineGSpace).obj ptSpace :=
      ⟨fun _ => Quot.mk (SEquiv affineLineGSpace) none, fun _ _ => trivial⟩
    have huniq_fam : ∀ (T : T1Space) (ξ : (sEquivModuliFunctor affineLineGSpace).obj T),
        ξ = (sEquivModuliFunctor affineLineGSpace).map (toPtMap T) ξ0 := by
      intro T ξ
      apply Subtype.ext
      funext t
      induction ξ.val t using Quot.ind with
      | _ x => exact Quot.sound (affineLine_all_sEquiv x none)
    let g : T1ContMap ptSpace Z := Ψ.app ptSpace ξ0
    refine ⟨g, fun T ξ => ?_, fun g' hg' => ?_⟩
    · rw [huniq_fam T ξ, Ψ.naturality (toPtMap T) ξ0]
      rfl
    · have h1 := hg' ptSpace ξ0
      apply t1ContMap_ext
      intro u
      cases u
      exact congrArg (fun m => m.toFun ()) h1
  · intro ξ₁ ξ₂ _
    apply Subtype.ext
    funext u
    cases u
    induction ξ₁.val () using Quot.ind with
    | _ x₁ =>
      induction ξ₂.val () using Quot.ind with
      | _ x₂ => exact Quot.sound (affineLine_all_sEquiv x₁ x₂)
  · intro u
    refine ⟨⟨fun _ => Quot.mk (SEquiv affineLineGSpace) none, fun _ _ => trivial⟩, ?_⟩
    apply t1ContMap_ext
    intro t
    cases t
    cases u.toFun ()
    rfl

private theorem corepresents_unique_iso (C : PointedCat) (M : ModuliFunctor C)
    (Y₁ Y₂ : C.Obj) (Φ₁ : NatTrans M (repFunctor C Y₁)) (Φ₂ : NatTrans M (repFunctor C Y₂))
    (h1 : Corepresents M Y₁ Φ₁) (h2 : Corepresents M Y₂ Φ₂) :
    Nonempty (CatIso C Y₁ Y₂) := by
  rcases h1 Y₂ Φ₂ with ⟨g₁₂, hg₁₂, _⟩
  rcases h2 Y₁ Φ₁ with ⟨g₂₁, hg₂₁, _⟩
  rcases h1 Y₁ Φ₁ with ⟨id₁, hid₁, huniq₁⟩
  rcases h2 Y₂ Φ₂ with ⟨id₂, hid₂, huniq₂⟩
  have hid₁_eq : C.id Y₁ = id₁ := huniq₁ (C.id Y₁) fun T ξ => C.id_comp (Φ₁.app T ξ)
  have hid₂_eq : C.id Y₂ = id₂ := huniq₂ (C.id Y₂) fun T ξ => C.id_comp (Φ₂.app T ξ)
  have hleft : C.comp g₂₁ g₁₂ = id₁ := huniq₁ (C.comp g₂₁ g₁₂) fun T ξ =>
    (C.comp_assoc g₂₁ g₁₂ (Φ₁.app T ξ)).trans ((congrArg (C.comp g₂₁) (hg₁₂ T ξ)).trans (hg₂₁ T ξ))
  have hright : C.comp g₁₂ g₂₁ = id₂ := huniq₂ (C.comp g₁₂ g₂₁) fun T ξ =>
    (C.comp_assoc g₁₂ g₂₁ (Φ₂.app T ξ)).trans ((congrArg (C.comp g₁₂) (hg₂₁ T ξ)).trans (hg₁₂ T ξ))
  exact ⟨⟨g₁₂, g₂₁, hleft.trans hid₁_eq.symm, hright.trans hid₂_eq.symm⟩⟩

/-! ## Main Theorem Assembly -/

private theorem main_proof : type_of% @OMA.S_mo_289389.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    exact ⟨goodQuotient_isCategorical, goodQuotient_sEquiv, goodQuotient_corepresents⟩
  · -- Part 2
    exact part2_coarse_iff
  · -- Part 3
    refine ⟨affineLine_goodQuotient, affineLine_not_geometric,
      orbitGITPresentation affineLineGSpace, affineLine_goodQuotient,
      goodQuotient_corepresents affineLineGSpace (orbitModuliFunctor affineLineGSpace)
        (orbitGITPresentation affineLineGSpace) ptSpace (toPtMap affineLineGSpace.toT1Space)
        affineLine_goodQuotient, ?_⟩
    intro hcoarse
    exact affineLine_not_geometric
      ((part2_coarse_iff affineLineGSpace (orbitModuliFunctor affineLineGSpace)
        (orbitGITPresentation affineLineGSpace) ptSpace (toPtMap affineLineGSpace.toT1Space)
        affineLine_goodQuotient).1.mp hcoarse)
  · -- Part 4
    let Pst := orbitGITPresentation stableOrbitGSpace
    have hcoarse_st : IsCoarseModuliSpace (orbitModuliFunctor stableOrbitGSpace) ptSpace
        (Pst.liftMap (toPtMap stableOrbitGSpace.toT1Space) stableOrbit_geometric.1.1) :=
      (part2_coarse_iff stableOrbitGSpace (orbitModuliFunctor stableOrbitGSpace) Pst
        ptSpace (toPtMap stableOrbitGSpace.toT1Space) stableOrbit_geometric.1).1.mpr
        stableOrbit_geometric
    exact ⟨⟨stableOrbit_geometric, ⟨_, hcoarse_st⟩⟩,
      affineLine_sEquiv_coarse,
      corepresents_unique_iso⟩

end OMA.P_mo_289389

theorem OMA.solution : type_of% @OMA.S_mo_289389.main :=
  OMA.P_mo_289389.main_proof
