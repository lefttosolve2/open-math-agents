import OMAStatements.S_mo_405535

namespace OMA.P_mo_405535

open OMA.S_mo_405535

/-!
# Proof of Canonical Geometric Morphism `π_G : Sh(G₀) → B(G)` for Groupoids (mo-405535)
-/

section DiscreteGroupoid

private lemma groupoid_cancel_right (G : SmallGroupoid) {x y g : G.G₁}
    (hx : G.d₀ x = G.d₁ g) (hy : G.d₀ y = G.d₁ g)
    (heq : G.comp x g hx = G.comp y g hy) : x = y := by
  have hxa : G.comp (G.comp x g hx) (G.inv g) ((G.d₀_comp _ _ _).trans (G.d₁_inv g).symm) = x := by
    rw [G.comp_assoc x g (G.inv g) hx (G.d₁_inv g).symm]
    simpa [G.comp_inv_right g, hx] using G.comp_id_right x
  have hya : G.comp (G.comp y g hy) (G.inv g) ((G.d₀_comp _ _ _).trans (G.d₁_inv g).symm) = y := by
    rw [G.comp_assoc y g (G.inv g) hy (G.d₁_inv g).symm]
    simpa [G.comp_inv_right g, hy] using G.comp_id_right y
  rw [← hxa, ← hya]
  congr 1

private lemma groupoid_inv_id (G : SmallGroupoid) (a : G.G₀) :
    G.inv (G.id a) = G.id a := by
  have h1 := G.comp_inv_left (G.id a)
  have h2 := G.comp_id_right (G.inv (G.id a))
  have h3 : G.d₀ (G.inv (G.id a)) = a := (G.d₀_inv (G.id a)).trans (G.d₁_id a)
  have h4 : G.comp (G.inv (G.id a)) (G.id a) (G.d₀_inv (G.id a)) = G.inv (G.id a) := by
    simpa [G.d₀_id, h3] using h2
  rw [h4] at h1
  simpa [G.d₀_id] using h1

private lemma groupoid_inv_inv (G : SmallGroupoid) (g : G.G₁) :
    G.inv (G.inv g) = g := by
  refine groupoid_cancel_right G (G.d₀_inv (G.inv g)) (G.d₁_inv g).symm ?_
  rw [G.comp_inv_left (G.inv g), G.comp_inv_right g, G.d₀_inv g]

private lemma groupoid_inv_comp (G : SmallGroupoid) (k h : G.G₁) (ek : G.d₀ k = G.d₁ h) :
    G.inv (G.comp k h ek) =
      G.comp (G.inv h) (G.inv k) ((G.d₀_inv h).trans (ek.symm.trans (G.d₁_inv k).symm)) := by
  have hleft := G.comp_inv_left (G.comp k h ek)
  have hright :
      G.comp (G.comp (G.inv h) (G.inv k)
        ((G.d₀_inv h).trans (ek.symm.trans (G.d₁_inv k).symm)))
        (G.comp k h ek)
        ((G.d₀_comp _ _ _).trans ((G.d₀_inv k).trans (G.d₁_comp k h ek).symm)) =
      G.id (G.d₀ h) := by
    rw [G.comp_assoc (G.inv h) (G.inv k) (G.comp k h ek)
      ((G.d₀_inv h).trans (ek.symm.trans (G.d₁_inv k).symm))
      ((G.d₀_inv k).trans (G.d₁_comp k h ek).symm)]
    have hstep :
        G.comp (G.inv k) (G.comp k h ek)
          ((G.d₀_inv k).trans (G.d₁_comp k h ek).symm) = h := by
      rw [← G.comp_assoc (G.inv k) k h (G.d₀_inv k) ek]
      have := G.comp_inv_left k
      simpa [this, ek] using G.comp_id_left h
    simpa [hstep] using G.comp_inv_left h
  refine groupoid_cancel_right G (G.d₀_inv _)
    ((G.d₀_comp _ _ _).trans ((G.d₀_inv k).trans (G.d₁_comp k h ek).symm)) ?_
  rw [hleft, hright, G.d₀_comp]

private lemma bundleHom_ext {G₀ : Type} {X Y : BundleOver G₀} {f g : BundleHom X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [BundleHom.mk.injEq]
  funext x
  exact h x

private lemma gActionHom_ext {G : SmallGroupoid} {X Y : GAction G} {f g : GActionHom X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f₁ hf₁ =>
    cases g with
    | mk g₁ hg₁ =>
      have hfg : f₁ = g₁ := bundleHom_ext h
      subst hfg
      rfl

private lemma sigma_directImage_ext {G : SmallGroupoid} {X : BundleOver G.G₀}
    {a b : G.G₀} (e : a = b) (s₁ : DirectImageFiber G X a) (s₂ : DirectImageFiber G X b)
    (h : ∀ g (hg₁ : G.d₁ g = a) (hg₂ : G.d₁ g = b), s₁.1 ⟨g, hg₁⟩ = s₂.1 ⟨g, hg₂⟩) :
    (⟨a, s₁⟩ : Sigma (DirectImageFiber G X)) = ⟨b, s₂⟩ := by
  subst e
  congr 1
  apply Subtype.ext
  funext g
  exact h g.1 g.2 g.2

def shriekAdj (G : SmallGroupoid) (X : BundleOver G.G₀) (Y : GAction G) :
    GActionHom (piLowerShriek G X) Y ≃ BundleHom X (piStar G Y) where
  toFun Φ :=
    ⟨fun x => Φ.toFun ⟨(G.id (X.proj x), x), (G.d₀_id (X.proj x)).symm⟩,
     fun x => (Φ.proj_comp _).trans (G.d₁_id (X.proj x))⟩
  invFun f :=
    ⟨⟨fun p => Y.act p.1.1 (f.toFun p.1.2) ((f.proj_comp p.1.2).trans p.2),
      fun p => Y.proj_act p.1.1 (f.toFun p.1.2) ((f.proj_comp p.1.2).trans p.2)⟩,
     fun g p hp => by
       dsimp only
       exact Y.act_comp g p.1.1 (f.toFun p.1.2) hp.symm ((f.proj_comp p.1.2).trans p.2)⟩
  left_inv Φ := by
    apply gActionHom_ext
    intro p
    cases p with
    | mk q hq =>
      cases q with
      | mk g x =>
        dsimp only
        have hstep := Φ.map_act g ⟨(G.id (X.proj x), x), (G.d₀_id (X.proj x)).symm⟩
          ((G.d₁_id (X.proj x)).trans hq)
        rw [← hstep]
        congr 1
        apply Subtype.ext
        apply Prod.ext
        · change G.comp g (G.id (X.proj x)) _ = g
          have h1 := G.comp_id_right g
          simpa [hq] using h1
        · rfl
  right_inv f := by
    apply bundleHom_ext
    intro x
    dsimp only
    have h1 := Y.act_id (f.toFun x)
    have h2 : Y.proj (f.toFun x) = X.proj x := f.proj_comp x
    exact (by simpa [h2] using h1 : Y.act (G.id (X.proj x)) (f.toFun x) _ = f.toFun x)

def starAdj (G : SmallGroupoid) (Y : GAction G) (X : BundleOver G.G₀) :
    GActionHom Y (piLowerStar G X) ≃ BundleHom (piStar G Y) X where
  toFun Ψ :=
    ⟨fun y => (Ψ.toFun y).2.1 ⟨G.id (Y.proj y), (G.d₁_id (Y.proj y)).trans (Ψ.proj_comp y).symm⟩,
     fun y => ((Ψ.toFun y).2.2 _).trans (G.d₀_id (Y.proj y))⟩
  invFun f :=
    ⟨⟨fun y => ⟨Y.proj y,
        ⟨fun g => f.toFun (Y.act (G.inv g.1) y (g.2.symm.trans (G.d₀_inv g.1).symm)),
         fun g => (f.proj_comp _).trans ((Y.proj_act _ _ _).trans (G.d₁_inv g.1))⟩⟩,
      fun _ => rfl⟩,
     fun h y hy => by
       dsimp only
       refine sigma_directImage_ext (Y.proj_act h y hy) _ _ fun g hg₁ hg₂ => ?_
       dsimp only
       congr 1
       have hinv_comp : G.inv (G.comp (G.inv h) g ((G.d₀_inv h).trans hg₂.symm)) =
           G.comp (G.inv g) h ((G.d₀_inv g).trans hg₂) := by
         rw [groupoid_inv_comp G (G.inv h) g ((G.d₀_inv h).trans hg₂.symm)]
         have hii := groupoid_inv_inv G h
         simp [hii]
       have hact := Y.act_comp (G.inv g) h y ((G.d₀_inv g).trans hg₂) hy
       rw [← hact]
       congr 1
       exact hinv_comp.symm⟩
  left_inv Ψ := by
    apply gActionHom_ext
    intro y
    dsimp only
    refine sigma_directImage_ext (Ψ.proj_comp y).symm _ _ fun g hg₁ hg₂ => ?_
    dsimp only
    have hact := Ψ.map_act (G.inv g) y (hg₁.symm.trans (G.d₀_inv g).symm)
    have hproj : Y.proj (Y.act (G.inv g) y (hg₁.symm.trans (G.d₀_inv g).symm)) = G.d₀ g :=
      (Y.proj_act _ _ _).trans (G.d₁_inv g)
    have heval : ∀ (z : (piLowerStar G X).carrier) (hz : z = Ψ.toFun (Y.act (G.inv g) y
        (hg₁.symm.trans (G.d₀_inv g).symm)))
        (hd : G.d₁ (G.id (Y.proj (Y.act (G.inv g) y (hg₁.symm.trans (G.d₀_inv g).symm)))) = z.1),
        z.2.1 ⟨G.id (Y.proj (Y.act (G.inv g) y (hg₁.symm.trans (G.d₀_inv g).symm))), hd⟩ =
        (Ψ.toFun y).2.1 ⟨g, hg₂⟩ := by
      intro z hz hd
      have hz' : z = (piLowerStar G X).act (G.inv g) (Ψ.toFun y)
          ((Ψ.proj_comp y).trans (hg₁.symm.trans (G.d₀_inv g).symm)) := hz.trans hact
      subst hz'
      dsimp only [piLowerStar]
      refine congrArg (Ψ.toFun y).2.1 (Subtype.ext ?_)
      have hii := groupoid_inv_inv G g
      have hid := G.comp_id_right g
      simpa [hii, hproj] using hid
    exact heval (Ψ.toFun (Y.act (G.inv g) y (hg₁.symm.trans (G.d₀_inv g).symm))) rfl _
  right_inv f := by
    apply bundleHom_ext
    intro y
    dsimp only
    have hinv := groupoid_inv_id G (Y.proj y)
    have hid := Y.act_id y
    exact congrArg f.toFun
      (by simpa [hinv] using hid : Y.act (G.inv (G.id (Y.proj y))) y _ = y)

lemma discrete_part (G : SmallGroupoid) :
    (∃ e : ∀ (X : BundleOver G.G₀) (Y : GAction G),
        GActionHom (piLowerShriek G X) Y ≃ BundleHom X (piStar G Y),
      (∀ {X₁ X₂ : BundleOver G.G₀} (u : BundleHom X₁ X₂) (Y : GAction G)
          (Φ : GActionHom (piLowerShriek G X₂) Y) (x : X₁.carrier),
        (e X₁ Y ⟨⟨fun p => Φ.toFun ⟨(p.1.1, u.toFun p.1.2), (u.proj_comp p.1.2).trans p.2⟩,
          fun p => Φ.proj_comp _⟩,
          fun g p hp => by
            dsimp only
            exact Φ.map_act g ⟨(p.1.1, u.toFun p.1.2), (u.proj_comp p.1.2).trans p.2⟩ hp⟩).toFun x =
        (e X₂ Y Φ).toFun (u.toFun x)) ∧
      (∀ (X : BundleOver G.G₀) {Y₁ Y₂ : GAction G} (v : GActionHom Y₁ Y₂)
          (Φ : GActionHom (piLowerShriek G X) Y₁) (x : X.carrier),
        (e X Y₂ ⟨⟨fun p => v.toFun (Φ.toFun p),
          fun p => (v.proj_comp _).trans (Φ.proj_comp p)⟩,
          fun g p hp => by
            dsimp only
            rw [Φ.map_act, v.map_act]⟩).toFun x =
        v.toFun ((e X Y₁ Φ).toFun x))) ∧
    (∃ e : ∀ (Y : GAction G) (X : BundleOver G.G₀),
        GActionHom Y (piLowerStar G X) ≃ BundleHom (piStar G Y) X,
      (∀ {Y₁ Y₂ : GAction G} (v : GActionHom Y₁ Y₂) (X : BundleOver G.G₀)
          (Ψ : GActionHom Y₂ (piLowerStar G X)) (y : Y₁.carrier),
        (e Y₁ X ⟨⟨fun y => Ψ.toFun (v.toFun y),
          fun y => (Ψ.proj_comp _).trans (v.proj_comp y)⟩,
          fun g y hy => by
            dsimp only
            rw [v.map_act, Ψ.map_act]⟩).toFun y =
        (e Y₂ X Ψ).toFun (v.toFun y)) ∧
      (∀ (Y : GAction G) {X₁ X₂ : BundleOver G.G₀} (u : BundleHom X₁ X₂)
          (Ψ : GActionHom Y (piLowerStar G X₁)) (y : Y.carrier),
        (e Y X₂ ⟨⟨fun y => ⟨(Ψ.toFun y).1,
            ⟨fun g => u.toFun ((Ψ.toFun y).2.1 g),
              fun g => (u.proj_comp _).trans ((Ψ.toFun y).2.2 g)⟩⟩,
          fun y => Ψ.proj_comp y⟩,
          fun g y hy => by
            dsimp only
            have h := Ψ.map_act g y hy
            change (⟨(Ψ.toFun (Y.act g y hy)).1,
                ⟨fun k => u.toFun ((Ψ.toFun (Y.act g y hy)).2.1 k), _⟩⟩ :
                (piLowerStar G X₂).carrier) = _
            rw [h]
            rfl⟩).toFun y =
        u.toFun ((e Y X₁ Ψ).toFun y))) := by
  constructor
  · refine ⟨shriekAdj G, ?_, ?_⟩
    · intro X₁ X₂ u Y Φ x
      dsimp only [shriekAdj]
      refine congrArg Φ.toFun (Subtype.ext (Prod.ext (congrArg G.id (u.proj_comp x).symm) rfl))
    · intro X Y₁ Y₂ v Φ x
      rfl
  · refine ⟨starAdj G, ?_, ?_⟩
    · intro Y₁ Y₂ v X Ψ y
      dsimp only [starAdj]
      refine congrArg (Ψ.toFun (v.toFun y)).2.1 (Subtype.ext ?_)
      exact congrArg G.id (v.proj_comp y).symm
    · intro Y X₁ X₂ u Ψ y
      rfl

end DiscreteGroupoid

section TopologicalGroupDirectImage

private lemma contGSetHom_ext {G : Type} [Group G] [TopologicalSpace G]
    {Y Z : ContGSet G} {f g : ContGSetHom G Y Z}
    (h : ∀ y, f.toFun y = g.toFun y) : f = g := by
  cases f; cases g
  simp only [ContGSetHom.mk.injEq]
  funext y
  exact h y

def topStarAdj (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Y : ContGSet G) (X : Type) :
    ContGSetHom G Y (piLowerStarTop G X) ≃ (piStarTop G Y → X) where
  toFun Ψ y := (Ψ.toFun y).1 1
  invFun f :=
    ⟨fun y => ⟨fun g => f (Y.smul g⁻¹ y), by
      rw [isOpen_iff_mem_nhds]
      intro h hh
      have hopen : IsOpen ((fun k : G => h⁻¹ * k) ⁻¹' { u : G | Y.smul u y = y }) :=
        (Y.isOpen_stab y).preimage (continuous_const.mul continuous_id)
      refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
      · change Y.smul (h⁻¹ * h) y = y
        rw [inv_mul_cancel, Y.one_smul]
      · intro k hk g
        change f (Y.smul (k⁻¹ * g)⁻¹ y) = f (Y.smul g⁻¹ y)
        have hku : Y.smul (h⁻¹ * k) y = y := hk
        have h1 : Y.smul k y = Y.smul h y := by
          have := congrArg (Y.smul h) hku
          rw [← Y.mul_smul, mul_inv_cancel_left] at this
          exact this
        have h2 : f (Y.smul (h⁻¹ * g)⁻¹ y) = f (Y.smul g⁻¹ y) := hh g
        rw [mul_inv_rev, inv_inv, Y.mul_smul] at h2 ⊢
        rw [h1]
        exact h2⟩,
     fun h y => by
       apply Subtype.ext
       funext g
       change f (Y.smul g⁻¹ (Y.smul h y)) = f (Y.smul (h⁻¹ * g)⁻¹ y)
       rw [← Y.mul_smul, mul_inv_rev, inv_inv]⟩
  left_inv Ψ := by
    apply contGSetHom_ext
    intro y
    apply Subtype.ext
    funext g
    change (Ψ.toFun (Y.smul g⁻¹ y)).1 1 = (Ψ.toFun y).1 g
    rw [Ψ.map_smul]
    change (Ψ.toFun y).1 ((g⁻¹)⁻¹ * 1) = (Ψ.toFun y).1 g
    simp
  right_inv f := by
    funext y
    exact congrArg f ((congrArg (fun g => Y.smul g y) inv_one).trans (Y.one_smul y))

lemma top_direct_image_part (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ∃ e : ∀ (Y : ContGSet G) (X : Type),
        ContGSetHom G Y (piLowerStarTop G X) ≃ (piStarTop G Y → X),
      (∀ {Y₁ Y₂ : ContGSet G} (v : ContGSetHom G Y₁ Y₂) (X : Type)
          (Ψ : ContGSetHom G Y₂ (piLowerStarTop G X)) (y : Y₁.carrier),
        e Y₁ X ⟨fun y => Ψ.toFun (v.toFun y),
          fun g y => by rw [v.map_smul, Ψ.map_smul]⟩ y =
        e Y₂ X Ψ (v.toFun y)) ∧
      (∀ (Y : ContGSet G) {X₁ X₂ : Type} (u : X₁ → X₂)
          (Ψ : ContGSetHom G Y (piLowerStarTop G X₁)) (y : Y.carrier),
        e Y X₂ ⟨fun y => ⟨fun g => u ((Ψ.toFun y).1 g), by
            rw [isOpen_iff_mem_nhds]
            intro h hh
            have hopen : IsOpen ((fun k : G => h⁻¹ * k) ⁻¹'
                { m : G | ∀ g : G, (Ψ.toFun y).1 (m⁻¹ * g) = (Ψ.toFun y).1 g }) :=
              (Ψ.toFun y).2.preimage (continuous_const.mul continuous_id)
            refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
            · change ∀ g, (Ψ.toFun y).1 ((h⁻¹ * h)⁻¹ * g) = (Ψ.toFun y).1 g
              simp
            · intro k hk g
              change u ((Ψ.toFun y).1 (k⁻¹ * g)) = u ((Ψ.toFun y).1 g)
              have hk' : ∀ g', (Ψ.toFun y).1 ((h⁻¹ * k)⁻¹ * g') = (Ψ.toFun y).1 g' := hk
              have h1 := hk' (h⁻¹ * g)
              have h2 : u ((Ψ.toFun y).1 (h⁻¹ * g)) = u ((Ψ.toFun y).1 g) := hh g
              rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc h h⁻¹, mul_inv_cancel,
                one_mul] at h1
              exact (congrArg u h1).trans h2⟩,
          fun g y => by
            apply Subtype.ext
            funext k
            exact congrArg (fun f => u (f.1 k)) (Ψ.map_smul g y)⟩ y =
        u (e Y X₁ Ψ y)) :=
  ⟨topStarAdj G, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

end TopologicalGroupDirectImage

section NonEssentialCounterexample

private abbrev CantorGroup : Type := ℕ → Bool

private instance instGroupCantor : Group CantorGroup where
  one := fun _ => false
  mul f g := fun n => xor (f n) (g n)
  inv f := f
  mul_assoc f g h := by
    funext n
    change xor (xor (f n) (g n)) (h n) = xor (f n) (xor (g n) (h n))
    cases f n <;> cases g n <;> cases h n <;> rfl
  one_mul f := by
    funext n
    change xor false (f n) = f n
    cases f n <;> rfl
  mul_one f := by
    funext n
    change xor (f n) false = f n
    cases f n <;> rfl
  inv_mul_cancel f := by
    funext n
    change xor (f n) (f n) = false
    cases f n <;> rfl

private instance instTopBool : TopologicalSpace Bool := ⊥

private instance instDiscreteBool : DiscreteTopology Bool := ⟨rfl⟩

private instance instTopCantor : TopologicalSpace CantorGroup :=
  Pi.topologicalSpace

private instance instTopGroupCantor : IsTopologicalGroup CantorGroup where
  continuous_mul := by
    refine continuous_pi fun n => ?_
    have hc1 : Continuous (fun p : CantorGroup × CantorGroup => p.1 n) :=
      (continuous_apply n).comp continuous_fst
    have hc2 : Continuous (fun p : CantorGroup × CantorGroup => p.2 n) :=
      (continuous_apply n).comp continuous_snd
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => xor p.1 p.2)).comp
      (hc1.prodMk hc2)
  continuous_inv := continuous_id

private def coordAction (n : ℕ) : ContGSet CantorGroup where
  carrier := Bool
  smul g b := xor (g n) b
  one_smul b := by cases b <;> rfl
  mul_smul g h b := by
    change xor (xor (g n) (h n)) b = xor (g n) (xor (h n) b)
    cases g n <;> cases h n <;> cases b <;> rfl
  isOpen_stab b := by
    have hset : { g : CantorGroup | xor (g n) b = b } =
        (fun g : CantorGroup => g n) ⁻¹' {false} := by
      ext g
      cases g n <;> cases b <;> simp
    rw [hset]
    exact (isOpen_discrete _).preimage (continuous_apply n)

lemma not_essential_counterexample :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G),
      ¬ ∃ (L : Type → ContGSet G),
        ∀ (X : Type) (Y : ContGSet G), Nonempty (ContGSetHom G (L X) Y ≃ (X → piStarTop G Y)) := by
  refine ⟨CantorGroup, instGroupCantor, instTopCantor, instTopGroupCantor, ?_⟩
  rintro ⟨L, hL⟩
  obtain ⟨e₀⟩ := hL PUnit (coordAction 0)
  have hne : Nonempty (L PUnit).carrier := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h1 : e₀.symm (fun _ => false) = e₀.symm (fun _ => true) :=
      contGSetHom_ext fun y => IsEmpty.elim hempty y
    have h2 : (fun _ : PUnit => false) = (fun _ : PUnit => true) := e₀.symm.injective h1
    have h3 : false = true := congrFun h2 PUnit.unit
    exact Bool.false_ne_true h3
  obtain ⟨y⟩ := hne
  have hopen : IsOpen { g : CantorGroup | (L PUnit).smul g y = y } := (L PUnit).isOpen_stab y
  have h1mem : (1 : CantorGroup) ∈ { g : CantorGroup | (L PUnit).smul g y = y } :=
    (L PUnit).one_smul y
  rw [isOpen_pi_iff] at hopen
  obtain ⟨s, u, hsu, hsub⟩ := hopen (1 : CantorGroup) h1mem
  let m : ℕ := s.sup id + 1
  let em : CantorGroup := fun k => decide (k = m)
  have hem_mem : em ∈ { g : CantorGroup | (L PUnit).smul g y = y } := by
    refine hsub ?_
    intro i hi
    have hlt : i < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hne_im : i ≠ m := Nat.ne_of_lt hlt
    have hem_i : em i = (1 : CantorGroup) i := by
      simp [em, hne_im]
      rfl
    rw [hem_i]
    exact (hsu i hi).2
  have hstab : (L PUnit).smul em y = y := hem_mem
  obtain ⟨em_equiv⟩ := hL PUnit (coordAction m)
  let φ : ContGSetHom CantorGroup (L PUnit) (coordAction m) := em_equiv.symm (fun _ => false)
  have hφ : φ.toFun y = xor (em m) (φ.toFun y) := by
    have := φ.map_smul em y
    rw [hstab] at this
    exact this
  have hemm : em m = true := by simp [em]
  rw [hemm] at hφ
  cases hb : φ.toFun y <;> simp [hb] at hφ

end NonEssentialCounterexample

end OMA.P_mo_405535

theorem OMA.solution : type_of% @OMA.S_mo_405535.main :=
  ⟨OMA.P_mo_405535.discrete_part,
   OMA.P_mo_405535.top_direct_image_part,
   OMA.P_mo_405535.not_essential_counterexample⟩
