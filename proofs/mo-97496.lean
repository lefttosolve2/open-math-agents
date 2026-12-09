/-
Constructive proof for MathOverflow #97496.
-/

import OMAStatements.S_mo_97496

open OMA.S_mo_97496

private def ambiFrobenius {C D : SmallCat.{0}} (L : CatFunctor C D) (R : CatFunctor D C)
    (adjLR : Adjunction L R) (adjRL : Adjunction R L) : FrobeniusMonad C where
  F := L.comp R
  η := adjLR.unit
  η_nat f := adjLR.unit_nat f
  μ x := R.map (adjLR.counit (L.obj x))
  μ_nat f := by
    dsimp [CatFunctor.comp]
    rw [← R.map_comp, adjLR.counit_nat, R.map_comp]
  μ_η_left x := by
    dsimp [CatFunctor.comp]
    exact adjLR.triangle_right (L.obj x)
  μ_η_right x := by
    dsimp [CatFunctor.comp]
    rw [← R.map_comp, adjLR.triangle_left, R.map_id]
  μ_assoc x := by
    dsimp [CatFunctor.comp]
    rw [← R.map_comp, ← R.map_comp, adjLR.counit_nat]
  ε := adjRL.counit
  ε_nat f := adjRL.counit_nat f
  δ x := R.map (adjRL.unit (L.obj x))
  δ_nat f := by
    dsimp [CatFunctor.comp]
    rw [← R.map_comp, ← R.map_comp, adjRL.unit_nat]
  δ_ε_left x := by
    dsimp [CatFunctor.comp]
    exact adjRL.triangle_left (L.obj x)
  δ_ε_right x := by
    dsimp [CatFunctor.comp]
    rw [← R.map_comp, adjRL.triangle_right, R.map_id]
  δ_coassoc x := by
    dsimp [CatFunctor.comp]
    rw [← R.map_comp, ← R.map_comp, adjRL.unit_nat]
  frob_left x := by
    dsimp [CatFunctor.comp]
    rw [← R.map_comp, ← R.map_comp, adjLR.counit_nat]
  frob_right x := by
    dsimp [CatFunctor.comp]
    rw [← R.map_comp, ← R.map_comp, ← adjRL.unit_nat]

private def relBoolFunctor : CatFunctor relCat relCat where
  obj X := Bool × X
  map R p q := p.1 = q.1 ∧ R p.2 q.2
  map_id X := by
    funext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    exact propext
      ⟨fun ⟨hb, hx⟩ => by cases hb; cases hx; rfl,
       fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  map_comp R S := by
    funext ⟨b₁, x₁⟩ ⟨b₃, x₃⟩
    exact propext
      ⟨fun ⟨hb, x₂, hR, hS⟩ => ⟨(b₁, x₂), ⟨rfl, hR⟩, ⟨hb, hS⟩⟩,
       fun ⟨⟨b₂, x₂⟩, ⟨hb1, hR⟩, ⟨hb2, hS⟩⟩ => ⟨hb1.trans hb2, x₂, hR, hS⟩⟩

private def relBoolFrobenius : FrobeniusMonad relCat where
  F := relBoolFunctor
  η _ x p := x = p.2
  η_nat R := by
    funext x ⟨b, y⟩
    exact propext
      ⟨fun ⟨x', hR, hx⟩ => ⟨(b, x), rfl, rfl, hx ▸ hR⟩,
       fun ⟨⟨b', x'⟩, hx, hb, hR⟩ => ⟨y, hx ▸ hR, rfl⟩⟩
  μ _ p q := p.1 = p.2.1 ∧ p.2.1 = q.1 ∧ p.2.2 = q.2
  μ_nat R := by
    funext ⟨b₁, b₂, x⟩ ⟨c, y⟩
    refine propext ⟨?_, ?_⟩
    · rintro ⟨⟨b₁', b₂', x'⟩, ⟨hb1, hb2, hR⟩, hc1, hc2, hx⟩
      dsimp at hb1 hb2 hc1 hc2 hx hR
      subst hb1 hb2 hc1 hc2 hx
      exact ⟨(b₁, x), ⟨rfl, rfl, rfl⟩, ⟨rfl, hR⟩⟩
    · rintro ⟨⟨c', x'⟩, ⟨h1, h2, hx⟩, hb, hR⟩
      dsimp at h1 h2 hx hb hR
      subst h1 h2 hx hb
      exact ⟨(b₁, b₁, y), ⟨rfl, rfl, hR⟩, rfl, rfl, rfl⟩
  μ_η_left _ := by
    funext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    exact propext
      ⟨fun ⟨⟨c₁, c₂, x'⟩, hx, h1, h2, h3⟩ => by
         cases hx; cases h1; cases h2; cases h3; rfl,
       fun h => by cases h; exact ⟨(b₁, b₁, x₁), rfl, rfl, rfl, rfl⟩⟩
  μ_η_right _ := by
    funext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    exact propext
      ⟨fun ⟨⟨c₁, c₂, x'⟩, ⟨hb, hx⟩, h1, h2, h3⟩ => by
         cases hb; cases hx; cases h1; cases h2; cases h3; rfl,
       fun h => by cases h; exact ⟨(b₁, b₁, x₁), ⟨rfl, rfl⟩, rfl, rfl, rfl⟩⟩
  μ_assoc _ := by
    funext ⟨b₁, b₂, b₃, x⟩ ⟨c, y⟩
    refine propext ⟨?_, ?_⟩
    · rintro ⟨⟨c₁, c₂, z⟩, ⟨hb1, h23, h2c, hx⟩, h12, h2c', hz⟩
      dsimp at hb1 h23 h2c hx h12 h2c' hz
      subst hb1 h23 h2c hx h12 h2c' hz
      exact ⟨(b₁, b₁, x), ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · rintro ⟨⟨c₁, c₂, z⟩, ⟨h12, h2c1, hx⟩, hc12, hc2, hz⟩
      dsimp at h12 h2c1 hx hc12 hc2 hz
      cases hx
      subst h12 h2c1 hc12 hc2 hz
      exact ⟨(b₁, b₁, x), ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  ε _ p x := p.2 = x
  ε_nat R := by
    funext ⟨b, x⟩ y
    exact propext
      ⟨fun ⟨⟨b', y'⟩, ⟨_, hR⟩, hy⟩ => ⟨x, rfl, hy ▸ hR⟩,
       fun ⟨x', hx, hR⟩ => ⟨(b, y), ⟨rfl, hx ▸ hR⟩, rfl⟩⟩
  δ _ p q := p.1 = q.1 ∧ p.1 = q.2.1 ∧ p.2 = q.2.2
  δ_nat R := by
    funext ⟨b, x⟩ ⟨c₁, c₂, y⟩
    exact propext
      ⟨fun ⟨⟨b', y'⟩, ⟨hb, hR⟩, hc1, hc2, hy⟩ =>
         ⟨(b, b, x), ⟨rfl, rfl, rfl⟩, hb.trans hc1, hb.trans hc2, hy ▸ hR⟩,
       fun ⟨⟨b₁, b₂, x'⟩, ⟨hb1, hb2, hx⟩, hc1, hc2, hR⟩ =>
         ⟨(b, y), ⟨rfl, hx ▸ hR⟩, hb1.trans hc1, hb2.trans hc2, rfl⟩⟩
  δ_ε_left _ := by
    funext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    exact propext
      ⟨fun ⟨⟨c₁, c₂, x'⟩, ⟨h1, h2, hx⟩, h3⟩ => by
         cases h1; cases h2; cases hx; cases h3; rfl,
       fun h => by cases h; exact ⟨(b₁, b₁, x₁), ⟨rfl, rfl, rfl⟩, rfl⟩⟩
  δ_ε_right _ := by
    funext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    exact propext
      ⟨fun ⟨⟨c₁, c₂, x'⟩, ⟨h1, h2, hx⟩, ⟨h3, h4⟩⟩ => by
         cases h1; cases h2; cases hx; cases h3; cases h4; rfl,
       fun h => by cases h; exact ⟨(b₁, b₁, x₁), ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  δ_coassoc _ := by
    funext ⟨b, x⟩ ⟨c₁, c₂, c₃, y⟩
    refine propext ⟨?_, ?_⟩
    · rintro ⟨⟨d₁, d₂, z⟩, ⟨h1, h2, hx⟩, hc1, hc2, hc3, hz⟩
      dsimp at h1 h2 hx hc1 hc2 hc3 hz
      subst h1 h2 hx hc1 hc2 hc3 hz
      exact ⟨(b, b, x), ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · rintro ⟨⟨d₁, d₂, z⟩, ⟨h1, h2, hx⟩, hc1, hc2, hz⟩
      dsimp at h1 h2 hx hc1 hc2 hz
      cases hz
      subst h1 h2 hx hc1 hc2
      exact ⟨(b, b, x), ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  frob_left _ := by
    funext ⟨a₁, a₂, x⟩ ⟨b₁, b₂, y⟩
    refine propext ⟨?_, ?_⟩
    · rintro ⟨⟨c₁, c₂, c₃, z⟩, ⟨h1, h2, h3, hx⟩, h4, h5, hz⟩
      dsimp at h1 h2 h3 hx h4 h5 hz
      cases hz
      subst h1 h2 h3 hx h4 h5
      exact ⟨(a₁, x), ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · rintro ⟨⟨c, z⟩, ⟨h1, h2, hx⟩, hb1, hb2, hz⟩
      dsimp at h1 h2 hx hb1 hb2 hz
      subst h1 h2 hx hb1 hb2 hz
      exact ⟨(a₁, a₁, a₁, x), ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  frob_right _ := by
    funext ⟨a₁, a₂, x⟩ ⟨b₁, b₂, y⟩
    refine propext ⟨?_, ?_⟩
    · rintro ⟨⟨c₁, c₂, c₃, z⟩, ⟨h1, h2, hx⟩, hb1, h3, h4, hz⟩
      dsimp at h1 h2 hx hb1 h3 h4 hz
      cases hx
      subst h1 h2 hb1 h3 h4 hz
      exact ⟨(a₁, x), ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · rintro ⟨⟨c, z⟩, ⟨h1, h2, hx⟩, hb1, hb2, hz⟩
      dsimp at h1 h2 hx hb1 hb2 hz
      subst h1 h2 hx hb1 hb2 hz
      exact ⟨(a₁, a₁, a₁, x), ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private def frobAlgEquiv (C : SmallCat.{0}) : FrobeniusMonad C ≃ EndFrobeniusAlg C where
  toFun M :=
    { carrier := M.F
      unit := ⟨M.η, M.η_nat⟩
      mul := ⟨M.μ, M.μ_nat⟩
      counit := ⟨M.ε, M.ε_nat⟩
      comul := ⟨M.δ, M.δ_nat⟩
      mul_unit_left := M.μ_η_left
      mul_unit_right := M.μ_η_right
      mul_assoc := M.μ_assoc
      comul_counit_left := M.δ_ε_left
      comul_counit_right := M.δ_ε_right
      comul_coassoc := M.δ_coassoc
      frob_left := M.frob_left
      frob_right := M.frob_right }
  invFun A :=
    { F := A.carrier
      η := A.unit.app
      η_nat := A.unit.nat
      μ := A.mul.app
      μ_nat := A.mul.nat
      μ_η_left := A.mul_unit_left
      μ_η_right := A.mul_unit_right
      μ_assoc := A.mul_assoc
      ε := A.counit.app
      ε_nat := A.counit.nat
      δ := A.comul.app
      δ_nat := A.comul.nat
      δ_ε_left := A.comul_counit_left
      δ_ε_right := A.comul_counit_right
      δ_coassoc := A.comul_coassoc
      frob_left := A.frob_left
      frob_right := A.frob_right }
  left_inv M := by cases M; rfl
  right_inv A := by
    cases A with
    | mk carrier unit mul counit comul _ _ _ _ _ _ _ _ =>
      cases unit; cases mul; cases counit; cases comul; rfl

private theorem modal_interaction (W : Type) (R : W → W → Prop)
    (hrefl : ∀ w, R w w) (hsym : ∀ w v, R w v → R v w)
    (htrans : ∀ u v w, R u v → R v w → R u w) :
    (∀ P w, P w → modalDiamond R P w) ∧
    (∀ P w, modalDiamond R (modalDiamond R P) w → modalDiamond R P w) ∧
    (∀ P w, modalBox R P w → P w) ∧
    (∀ P w, modalBox R P w → modalBox R (modalBox R P) w) ∧
    (∀ P Q, (∀ w, modalDiamond R P w → Q w) ↔ (∀ w, P w → modalBox R Q w)) ∧
    (∀ P Q w, modalDiamond R (fun v => P v ∧ modalBox R Q v) w ↔
      modalDiamond R P w ∧ modalBox R Q w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun P w hp => ⟨w, hrefl w, hp⟩
  · exact fun P w ⟨v, h1, u, h2, hp⟩ => ⟨u, htrans w v u h1 h2, hp⟩
  · exact fun P w hb => hb w (hrefl w)
  · exact fun P w hb v h1 u h2 => hb u (htrans w v u h1 h2)
  · intro P Q
    exact ⟨fun h w hp v hrv => h v ⟨w, hsym w v hrv, hp⟩,
           fun h w ⟨v, hrv, hp⟩ => h v hp w (hsym w v hrv)⟩
  · intro P Q w
    constructor
    · rintro ⟨v, hrv, hp, hq⟩
      exact ⟨⟨v, hrv, hp⟩, fun u hru => hq u (htrans v w u (hsym w v hrv) hru)⟩
    · rintro ⟨⟨v, hrv, hp⟩, hq⟩
      exact ⟨v, hrv, hp, fun u hvu => hq u (htrans w v u hrv hvu)⟩

theorem OMA.solution : type_of% @OMA.S_mo_97496.main :=
  ⟨fun _ _ L R adjLR adjRL => ⟨ambiFrobenius L R adjLR adjRL, rfl⟩,
   ⟨relBoolFrobenius, (false, Unit.unit), (true, Unit.unit),
     fun h => Bool.noConfusion (congrArg Prod.fst h)⟩,
   fun C => ⟨frobAlgEquiv C⟩,
   modal_interaction⟩
