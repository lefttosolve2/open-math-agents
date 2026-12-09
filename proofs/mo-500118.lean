import OMAStatements.S_mo_500118

namespace OMA.P_mo_500118

open OMA.S_mo_500118

universe u

private lemma hcompCell_congr (D : DoubleCat.{u}) {A B C A' B' C' : D.Obj}
    {M : D.HHom A B} {M' : D.HHom A' B'} {N : D.HHom B C} {N' : D.HHom B' C'}
    {α₁ α₂ : D.Cell M M'} {β₁ β₂ : D.Cell N N'}
    (hα : α₁ = α₂) (hβ : β₁ = β₂)
    (h₁ : D.tgtV α₁ = D.srcV β₁) (h₂ : D.tgtV α₂ = D.srcV β₂) :
    D.hcompCell α₁ β₁ h₁ = D.hcompCell α₂ β₂ h₂ := by
  subst hα; subst hβ; rfl

private lemma castCell_cid (D : DoubleCat.{u}) {A B : D.Obj}
    {M₁ M₂ : D.HHom A B} (hM : M₁ = M₂) :
    castCell D hM hM (D.cid M₁) = D.cid M₂ := by
  cases hM; rfl

private lemma castCell_rfl (D : DoubleCat.{u}) {A B A' B' : D.Obj}
    {M : D.HHom A B} {N : D.HHom A' B'} (α : D.Cell M N) :
    castCell D rfl rfl α = α := rfl

private lemma castCell_trans (D : DoubleCat.{u}) {A B A' B' : D.Obj}
    {M₁ M₂ M₃ : D.HHom A B} {N₁ N₂ N₃ : D.HHom A' B'}
    (hM₁ : M₁ = M₂) (hM₂ : M₂ = M₃) (hN₁ : N₁ = N₂) (hN₂ : N₂ = N₃)
    (α : D.Cell M₁ N₁) :
    castCell D hM₂ hN₂ (castCell D hM₁ hN₁ α) =
      castCell D (hM₁.trans hM₂) (hN₁.trans hN₂) α := by
  cases hM₁; cases hM₂; cases hN₁; cases hN₂; rfl

private lemma castCell_inj (D : DoubleCat.{u}) {A B A' B' : D.Obj}
    {M₁ M₂ : D.HHom A B} {N₁ N₂ : D.HHom A' B'}
    (hM : M₁ = M₂) (hN : N₁ = N₂) {α β : D.Cell M₁ N₁}
    (h : castCell D hM hN α = castCell D hM hN β) : α = β := by
  cases hM; cases hN; exact h

private lemma srcV_castCell (D : DoubleCat.{u}) {A B A' B' : D.Obj}
    {M₁ M₂ : D.HHom A B} {N₁ N₂ : D.HHom A' B'}
    (hM : M₁ = M₂) (hN : N₁ = N₂) (α : D.Cell M₁ N₁) :
    D.srcV (castCell D hM hN α) = D.srcV α := by
  cases hM; cases hN; rfl

private lemma tgtV_castCell (D : DoubleCat.{u}) {A B A' B' : D.Obj}
    {M₁ M₂ : D.HHom A B} {N₁ N₂ : D.HHom A' B'}
    (hM : M₁ = M₂) (hN : N₁ = N₂) (α : D.Cell M₁ N₁) :
    D.tgtV (castCell D hM hN α) = D.tgtV α := by
  cases hM; cases hN; rfl

private lemma isGlobular_castCell (D : DoubleCat.{u}) {A B : D.Obj}
    {M₁ M₂ N₁ N₂ : D.HHom A B}
    (hM : M₁ = M₂) (hN : N₁ = N₂) {α : D.Cell M₁ N₁}
    (hα : IsGlobular α) : IsGlobular (castCell D hM hN α) := by
  cases hM; cases hN; exact hα

private lemma castCell_vcompCell (D : DoubleCat.{u}) {A B A' B' A'' B'' : D.Obj}
    {M₁ M₂ : D.HHom A B} {M₁' M₂' : D.HHom A' B'} {M₁'' M₂'' : D.HHom A'' B''}
    (hM : M₁ = M₂) (hM' : M₁' = M₂') (hM'' : M₁'' = M₂'')
    (β : D.Cell M₁' M₁'') (α : D.Cell M₁ M₁') :
    castCell D hM hM'' (D.vcompCell β α) =
      D.vcompCell (castCell D hM' hM'' β) (castCell D hM hM' α) := by
  cases hM; cases hM'; cases hM''; rfl

private lemma castCell_hcompCell (D : DoubleCat.{u}) {A B C A' B' C' : D.Obj}
    {M₁ M₂ : D.HHom A B} {M₁' M₂' : D.HHom A' B'}
    {N₁ N₂ : D.HHom B C} {N₁' N₂' : D.HHom B' C'}
    (hM : M₁ = M₂) (hM' : M₁' = M₂') (hN : N₁ = N₂) (hN' : N₁' = N₂')
    (α : D.Cell M₁ M₁') (β : D.Cell N₁ N₁')
    (h : D.tgtV α = D.srcV β)
    (h' : D.tgtV (castCell D hM hM' α) = D.srcV (castCell D hN hN' β)) :
    castCell D (by rw [hM, hN]) (by rw [hM', hN']) (D.hcompCell α β h) =
      D.hcompCell (castCell D hM hM' α) (castCell D hN hN' β) h' := by
  cases hM; cases hM'; cases hN; cases hN'; rfl

private lemma isGlobular_cid (D : DoubleCat.{u}) {A B : D.Obj} (M : D.HHom A B) :
    IsGlobular (D.cid M) :=
  ⟨D.srcV_cid M, D.tgtV_cid M⟩

private lemma isGlobular_vcompCell (D : DoubleCat.{u}) {A B : D.Obj}
    {M M' M'' : D.HHom A B} {β : D.Cell M' M''} {α : D.Cell M M'}
    (hβ : IsGlobular β) (hα : IsGlobular α) : IsGlobular (D.vcompCell β α) := by
  constructor
  · rw [D.srcV_vcompCell, hβ.1, hα.1, D.vid_vcomp]
  · rw [D.tgtV_vcompCell, hβ.2, hα.2, D.vid_vcomp]

private lemma isGlobular_cmap {E B : DoubleCat.{u}} (F : StrictDoubleFunctor E B)
    {A B₁ : E.Obj} {M N : E.HHom A B₁} {α : E.Cell M N}
    (hα : IsGlobular α) : IsGlobular (F.cmap α) := by
  constructor
  · rw [F.srcV_cmap, hα.1, F.vmap_vid]
  · rw [F.tgtV_cmap, hα.2, F.vmap_vid]

-- Part 1: Universal characterization of Beck-Chevalley cell in any framed bicategory
private lemma bc_globular (E : FramedBicategory.{u}) (sq : VerticalSquare E.toDoubleCat) :
    IsGlobular (beckChevalleyCell E sq) := by
  dsimp [beckChevalleyCell]
  constructor
  · rw [E.srcV_hcompCell, E.srcV_vcompCell, (E.companion sq.g).srcV_eta,
        (E.conjoint sq.q).srcV_eps, E.vid_vcomp]
  · rw [E.tgtV_hcompCell, E.tgtV_vcompCell, (E.conjoint sq.f).tgtV_eta,
        (E.companion sq.p).tgtV_eps, E.vid_vcomp]

private lemma bc_factorization (E : FramedBicategory.{u}) (sq : VerticalSquare E.toDoubleCat) :
    E.vcompCell (bcCounitCell E sq) (beckChevalleyCell E sq) = bcBoundaryCell E sq := by
  dsimp [bcCounitCell, beckChevalleyCell, bcBoundaryCell]
  have h12 : E.tgtV (E.vcompCell (E.companion sq.g).eps
                (E.vcompCell (E.companion sq.g).eta (E.conjoint sq.q).eps)) =
             E.srcV (E.vcompCell (E.conjoint sq.f).eps
                (E.vcompCell (E.conjoint sq.f).eta (E.companion sq.p).eps)) := by
    rw [E.tgtV_vcompCell, E.tgtV_vcompCell, (E.companion sq.g).tgtV_eps,
        (E.companion sq.g).tgtV_eta, (E.conjoint sq.q).tgtV_eps, E.vid_vcomp,
        E.srcV_vcompCell, E.srcV_vcompCell, (E.conjoint sq.f).srcV_eps,
        (E.conjoint sq.f).srcV_eta, (E.companion sq.p).srcV_eps, E.vid_vcomp, sq.comm]
  rw [E.interchange _ _ _ _ _ _ h12]
  have hL : E.vcompCell (E.companion sq.g).eps
              (E.vcompCell (E.companion sq.g).eta (E.conjoint sq.q).eps) =
            E.vcompCell (E.hunitCell sq.g) (E.conjoint sq.q).eps := by
    rw [← E.vcompCell_assoc, (E.companion sq.g).vcomp_eps_eta]
  have hR : E.vcompCell (E.conjoint sq.f).eps
              (E.vcompCell (E.conjoint sq.f).eta (E.companion sq.p).eps) =
            E.vcompCell (E.hunitCell sq.f) (E.companion sq.p).eps := by
    rw [← E.vcompCell_assoc, (E.conjoint sq.f).vcomp_eps_eta]
  exact hcompCell_congr E.toDoubleCat hL hR _ _

private lemma bc_unique (E : FramedBicategory.{u}) (sq : VerticalSquare E.toDoubleCat)
    (α : E.Cell (E.hcomp (E.conjoint sq.q).obj (E.companion sq.p).obj)
                (E.hcomp (E.companion sq.g).obj (E.conjoint sq.f).obj))
    (hα : IsGlobular α)
    (hfac : E.vcompCell (bcCounitCell E sq) α = bcBoundaryCell E sq) :
    α = beckChevalleyCell E sq := by
  have hcart : IsCartesianCell E.toDoubleCat (bcCounitCell E sq) := by
    dsimp [bcCounitCell]
    exact E.hcomp_cartesian (E.companion sq.g).eps (E.conjoint sq.f).eps _
      (E.companion sq.g).eps_cartesian (E.conjoint sq.f).eps_cartesian
  have hsrc : E.srcV (bcBoundaryCell E sq) =
      E.vcomp (E.srcV (bcCounitCell E sq)) (E.vid sq.B) := by
    dsimp [bcBoundaryCell, bcCounitCell]
    rw [E.srcV_hcompCell, E.srcV_vcompCell, E.srcV_hunitCell, (E.conjoint sq.q).srcV_eps,
        E.srcV_hcompCell, (E.companion sq.g).srcV_eps]
  have htgt : E.tgtV (bcBoundaryCell E sq) =
      E.vcomp (E.tgtV (bcCounitCell E sq)) (E.vid sq.A) := by
    dsimp [bcBoundaryCell, bcCounitCell]
    rw [E.tgtV_hcompCell, E.tgtV_vcompCell, E.tgtV_hunitCell, (E.companion sq.p).tgtV_eps,
        E.tgtV_hcompCell, (E.conjoint sq.f).tgtV_eps]
  obtain ⟨δ, _, huniq⟩ := hcart (bcBoundaryCell E sq) (E.vid sq.B) (E.vid sq.A) hsrc htgt
  have h1 : α = δ := huniq α ⟨hα.1, hα.2, hfac⟩
  have h2 : beckChevalleyCell E sq = δ :=
    huniq (beckChevalleyCell E sq) ⟨(bc_globular E sq).1, (bc_globular E sq).2, bc_factorization E sq⟩
  exact h1.trans h2.symm

-- Part 4: Strict preservation of Beck-Chevalley cell under framing-preserving strict double functor
private lemma bc_preserves (E B : FramedBicategory.{u})
    (F : StrictDoubleFunctor E.toDoubleCat B.toDoubleCat)
    (hF : PreservesFraming F) (sq : VerticalSquare E.toDoubleCat) :
    castCell B.toDoubleCat
      ((F.hmap_hcomp _ _).trans (by rw [hF.conj_obj, hF.comp_obj]; rfl))
      ((F.hmap_hcomp _ _).trans (by rw [hF.comp_obj, hF.conj_obj]; rfl))
      (F.cmap (beckChevalleyCell E sq)) =
      beckChevalleyCell B (mapSquare F sq) := by
  dsimp [beckChevalleyCell, mapSquare]
  have hmidF : B.tgtV (F.cmap (E.vcompCell (E.companion sq.g).eta (E.conjoint sq.q).eps)) =
               B.srcV (F.cmap (E.vcompCell (E.conjoint sq.f).eta (E.companion sq.p).eps)) := by
    rw [F.tgtV_cmap, F.srcV_cmap]
    congr 1
    rw [E.tgtV_vcompCell, (E.companion sq.g).tgtV_eta, (E.conjoint sq.q).tgtV_eps,
        E.srcV_vcompCell, (E.conjoint sq.f).srcV_eta, (E.companion sq.p).srcV_eps, sq.comm]
  rw [← castCell_trans B.toDoubleCat (F.hmap_hcomp _ _) (by rw [hF.conj_obj, hF.comp_obj]) (F.hmap_hcomp _ _) (by rw [hF.comp_obj, hF.conj_obj])]
  rw [F.cmap_hcompCell _ _ _ hmidF]
  have hmidB : B.tgtV (castCell B.toDoubleCat (hF.conj_obj sq.q) (hF.comp_obj sq.g)
                 (F.cmap (E.vcompCell (E.companion sq.g).eta (E.conjoint sq.q).eps))) =
               B.srcV (castCell B.toDoubleCat (hF.comp_obj sq.p) (hF.conj_obj sq.f)
                 (F.cmap (E.vcompCell (E.conjoint sq.f).eta (E.companion sq.p).eps))) := by
    rw [tgtV_castCell, srcV_castCell]; exact hmidF
  rw [castCell_hcompCell B.toDoubleCat (hF.conj_obj sq.q) (hF.comp_obj sq.g)
        (hF.comp_obj sq.p) (hF.conj_obj sq.f) _ _ hmidF hmidB]
  have hL : castCell B.toDoubleCat (hF.conj_obj sq.q) (hF.comp_obj sq.g)
              (F.cmap (E.vcompCell (E.companion sq.g).eta (E.conjoint sq.q).eps)) =
            B.vcompCell (B.companion (F.vmap sq.g)).eta (B.conjoint (F.vmap sq.q)).eps := by
    rw [F.cmap_vcompCell,
        castCell_vcompCell B.toDoubleCat (hF.conj_obj sq.q) (F.hmap_hunit sq.B) (hF.comp_obj sq.g),
        hF.comp_eta, hF.conj_eps]
  have hR : castCell B.toDoubleCat (hF.comp_obj sq.p) (hF.conj_obj sq.f)
              (F.cmap (E.vcompCell (E.conjoint sq.f).eta (E.companion sq.p).eps)) =
            B.vcompCell (B.conjoint (F.vmap sq.f)).eta (B.companion (F.vmap sq.p)).eps := by
    rw [F.cmap_vcompCell,
        castCell_vcompCell B.toDoubleCat (hF.comp_obj sq.p) (F.hmap_hunit sq.A) (hF.conj_obj sq.f),
        hF.conj_eta, hF.comp_eps]
  exact hcompCell_congr B.toDoubleCat hL hR _ _

-- Part 5 helper: Every globular isomorphism is F_1-cartesian
private lemma isGlobularFibrationCartesian_of_iso {E B : DoubleCat.{u}}
    (F : StrictDoubleFunctor E B) {A B₁ : E.Obj} {M N : E.HHom A B₁}
    (θ : E.Cell M N) (hθ : IsGlobularIso θ) :
    IsGlobularFibrationCartesian F θ := by
  rcases hθ with ⟨hθg, θinv, hθinvg, hlinv, hrinv⟩
  refine ⟨hθg, fun {K} γ δB hγ _ hfac => ?_⟩
  refine ⟨E.vcompCell θinv γ, ⟨isGlobular_vcompCell E hθinvg hγ, ?_, ?_⟩, ?_⟩
  · calc
      F.cmap (E.vcompCell θinv γ)
          = B.vcompCell (F.cmap θinv) (F.cmap γ) := F.cmap_vcompCell θinv γ
      _ = B.vcompCell (F.cmap θinv) (B.vcompCell (F.cmap θ) δB) := by rw [hfac]
      _ = B.vcompCell (B.vcompCell (F.cmap θinv) (F.cmap θ)) δB := by rw [← B.vcompCell_assoc]
      _ = B.vcompCell (F.cmap (E.vcompCell θinv θ)) δB := by rw [← F.cmap_vcompCell]
      _ = B.vcompCell (B.cid (F.hmap M)) δB := by rw [hlinv, F.cmap_cid]
      _ = δB := B.cid_vcompCell δB
  · rw [← E.vcompCell_assoc, hrinv, E.cid_vcompCell]
  · intro δ' ⟨_, _, hcomp⟩
    calc
      δ' = E.vcompCell (E.cid M) δ' := (E.cid_vcompCell δ').symm
      _ = E.vcompCell (E.vcompCell θinv θ) δ' := by rw [hlinv]
      _ = E.vcompCell θinv (E.vcompCell θ δ') := E.vcompCell_assoc θinv θ δ'
      _ = E.vcompCell θinv γ := by rw [hcomp]

-- Part 5: Lifting a Beck-Chevalley cell along a globular cell fibration
private lemma bc_fibration_lift (E B : FramedBicategory.{u})
    (F : StrictDoubleFunctor E.toDoubleCat B.toDoubleCat)
    (hF : PreservesFraming F) (hFib : IsGlobularCellFibration F)
    (sq : VerticalSquare E.toDoubleCat) :
    ∃ (M : E.HHom sq.B sq.A)
      (hM : F.hmap M = B.hcomp (B.conjoint (F.vmap sq.q)).obj (B.companion (F.vmap sq.p)).obj)
      (α : E.Cell M (E.hcomp (E.companion sq.g).obj (E.conjoint sq.f).obj)),
      IsGlobularFibrationCartesian F α ∧
      castCell B.toDoubleCat hM
        ((F.hmap_hcomp _ _).trans (by rw [hF.comp_obj, hF.conj_obj]; rfl))
        (F.cmap α) = beckChevalleyCell B (mapSquare F sq) ∧
      (∃! (κ : E.Cell (E.hcomp (E.conjoint sq.q).obj (E.companion sq.p).obj) M),
        IsGlobular κ ∧
        castCell B.toDoubleCat
          ((F.hmap_hcomp _ _).trans (by rw [hF.conj_obj, hF.comp_obj]))
          hM (F.cmap κ) =
          B.cid (B.hcomp (B.conjoint (F.vmap sq.q)).obj (B.companion (F.vmap sq.p)).obj) ∧
        E.vcompCell α κ = beckChevalleyCell E sq) ∧
      (∀ (κ : E.Cell (E.hcomp (E.conjoint sq.q).obj (E.companion sq.p).obj) M),
        IsGlobular κ →
        castCell B.toDoubleCat
          ((F.hmap_hcomp _ _).trans (by rw [hF.conj_obj, hF.comp_obj]))
          hM (F.cmap κ) =
          B.cid (B.hcomp (B.conjoint (F.vmap sq.q)).obj (B.companion (F.vmap sq.p)).obj) →
        E.vcompCell α κ = beckChevalleyCell E sq →
        (IsGlobularFibrationCartesian F (beckChevalleyCell E sq) ↔ IsGlobularIso κ)) ∧
      (IsGlobularIso (beckChevalleyCell E sq) →
        IsGlobularFibrationCartesian F (beckChevalleyCell E sq)) := by
  let S := E.hcomp (E.conjoint sq.q).obj (E.companion sq.p).obj
  let T := E.hcomp (E.companion sq.g).obj (E.conjoint sq.f).obj
  let SB := B.hcomp (B.conjoint (F.vmap sq.q)).obj (B.companion (F.vmap sq.p)).obj
  let TB := B.hcomp (B.companion (F.vmap sq.g)).obj (B.conjoint (F.vmap sq.f)).obj
  have hS : F.hmap S = SB := (F.hmap_hcomp _ _).trans (by rw [hF.conj_obj, hF.comp_obj])
  have hT : F.hmap T = TB := (F.hmap_hcomp _ _).trans (by rw [hF.comp_obj, hF.conj_obj])
  let β : B.Cell SB TB := beckChevalleyCell B (mapSquare F sq)
  have hβg : IsGlobular β := bc_globular B (mapSquare F sq)
  let β' : B.Cell SB (F.hmap T) := castCell B.toDoubleCat rfl hT.symm β
  have hβ'g : IsGlobular β' := isGlobular_castCell B.toDoubleCat rfl hT.symm hβg
  obtain ⟨M, hM, α, hαcart, hαimg⟩ := hFib β' hβ'g
  have hαBC : castCell B.toDoubleCat hM hT (F.cmap α) = β := by
    have h1 := congrArg (castCell B.toDoubleCat rfl hT) hαimg
    rw [castCell_trans, castCell_trans] at h1
    simpa [castCell_rfl] using h1
  let δB : B.Cell (F.hmap S) (F.hmap M) := castCell B.toDoubleCat hS.symm hM.symm (B.cid SB)
  have hδBg : IsGlobular δB := isGlobular_castCell B.toDoubleCat hS.symm hM.symm (isGlobular_cid B.toDoubleCat SB)
  have hδB_cast : castCell B.toDoubleCat hS hM δB = B.cid SB := by
    dsimp [δB]
    rw [castCell_trans]
    rfl
  have hbc_eq : B.vcompCell (F.cmap α) δB = F.cmap (beckChevalleyCell E sq) := by
    apply castCell_inj B.toDoubleCat hS hT
    rw [castCell_vcompCell B.toDoubleCat hS hM hT, hαBC, hδB_cast, B.vcompCell_cid]
    exact (bc_preserves E B F hF sq).symm
  obtain ⟨κ₀, ⟨hκ₀g, hκ₀map, hκ₀comp⟩, hκ₀uniq⟩ :=
    hαcart.2 (beckChevalleyCell E sq) δB (bc_globular E sq) hδBg hbc_eq
  refine ⟨M, hM, α, hαcart, hαBC, ?_, ?_, fun hiso => isGlobularFibrationCartesian_of_iso F _ hiso⟩
  · refine ⟨κ₀, ⟨hκ₀g, ?_, hκ₀comp⟩, ?_⟩
    · rw [hκ₀map]; exact hδB_cast
    · intro κ ⟨hκg, hκcast, hκcomp⟩
      apply hκ₀uniq κ
      refine ⟨hκg, ?_, hκcomp⟩
      apply castCell_inj B.toDoubleCat hS hM
      exact hκcast.trans hδB_cast.symm
  · intro κ hκg hκcast hκcomp
    have hκmap : F.cmap κ = δB := by
      apply castCell_inj B.toDoubleCat hS hM
      exact hκcast.trans hδB_cast.symm
    let δBinv : B.Cell (F.hmap M) (F.hmap S) := castCell B.toDoubleCat hM.symm hS.symm (B.cid SB)
    have hδBinvg : IsGlobular δBinv :=
      isGlobular_castCell B.toDoubleCat hM.symm hS.symm (isGlobular_cid B.toDoubleCat SB)
    have hδB_lr : B.vcompCell δB δBinv = B.cid (F.hmap M) := by
      apply castCell_inj B.toDoubleCat hM hM
      rw [castCell_vcompCell B.toDoubleCat hM hS hM, hδB_cast]
      have hinv : castCell B.toDoubleCat hM hS δBinv = B.cid SB := by
        dsimp [δBinv]; rw [castCell_trans]; rfl
      rw [hinv, B.cid_vcompCell, castCell_cid]
    have hδB_rl : B.vcompCell δBinv δB = B.cid (F.hmap S) := by
      apply castCell_inj B.toDoubleCat hS hS
      rw [castCell_vcompCell B.toDoubleCat hS hM hS, hδB_cast]
      have hinv : castCell B.toDoubleCat hM hS δBinv = B.cid SB := by
        dsimp [δBinv]; rw [castCell_trans]; rfl
      rw [hinv, B.cid_vcompCell, castCell_cid]
    constructor
    · intro hbcCart
      have hfac_inv : B.vcompCell (F.cmap (beckChevalleyCell E sq)) δBinv = F.cmap α := by
        rw [← hκcomp, F.cmap_vcompCell, B.vcompCell_assoc, hκmap, hδB_lr, B.vcompCell_cid]
      obtain ⟨κinv, ⟨hκinvg, hκinvmap, hκinvcomp⟩, _⟩ :=
        hbcCart.2 α δBinv hαcart.1 hδBinvg hfac_inv
      refine ⟨hκg, κinv, hκinvg, ?_, ?_⟩
      · -- E.vcompCell κinv κ = E.cid S
        have hcomp1 : E.vcompCell (beckChevalleyCell E sq) (E.vcompCell κinv κ) =
            beckChevalleyCell E sq := by
          rw [← E.vcompCell_assoc, hκinvcomp, hκcomp]
        have hmap1 : F.cmap (E.vcompCell κinv κ) = B.cid (F.hmap S) := by
          rw [F.cmap_vcompCell, hκinvmap, hκmap, hδB_rl]
        obtain ⟨u, _, hu⟩ :=
          hbcCart.2 (beckChevalleyCell E sq) (B.cid (F.hmap S))
            (bc_globular E sq) (isGlobular_cid B.toDoubleCat (F.hmap S))
            (B.vcompCell_cid (F.cmap (beckChevalleyCell E sq)))
        have h1 : E.vcompCell κinv κ = u :=
          hu _ ⟨isGlobular_vcompCell E.toDoubleCat hκinvg hκg, hmap1, hcomp1⟩
        have h2 : E.cid S = u :=
          hu _ ⟨isGlobular_cid E.toDoubleCat S, F.cmap_cid S, E.vcompCell_cid _⟩
        exact h1.trans h2.symm
      · -- E.vcompCell κ κinv = E.cid M
        have hcomp2 : E.vcompCell α (E.vcompCell κ κinv) = α := by
          rw [← E.vcompCell_assoc, hκcomp, hκinvcomp]
        have hmap2 : F.cmap (E.vcompCell κ κinv) = B.cid (F.hmap M) := by
          rw [F.cmap_vcompCell, hκmap, hκinvmap, hδB_lr]
        obtain ⟨u, _, hu⟩ :=
          hαcart.2 α (B.cid (F.hmap M)) hαcart.1 (isGlobular_cid B.toDoubleCat (F.hmap M))
            (B.vcompCell_cid (F.cmap α))
        have h1 : E.vcompCell κ κinv = u :=
          hu _ ⟨isGlobular_vcompCell E.toDoubleCat hκg hκinvg, hmap2, hcomp2⟩
        have h2 : E.cid M = u :=
          hu _ ⟨isGlobular_cid E.toDoubleCat M, F.cmap_cid M, E.vcompCell_cid _⟩
        exact h1.trans h2.symm
    · intro hκiso
      rcases hκiso with ⟨_, κinv, hκinvg, hlinv, hrinv⟩
      refine ⟨bc_globular E sq, fun {K} γ σB hγ hσBg hfac => ?_⟩
      let σB' : B.Cell (F.hmap K) (F.hmap M) := B.vcompCell (F.cmap κ) σB
      have hσB'g : IsGlobular σB' := isGlobular_vcompCell B.toDoubleCat (isGlobular_cmap F hκg) hσBg
      have hfac' : B.vcompCell (F.cmap α) σB' = F.cmap γ := by
        dsimp [σB']
        rw [← B.vcompCell_assoc, ← F.cmap_vcompCell, hκcomp, hfac]
      obtain ⟨σ', ⟨hσ'g, hσ'map, hσ'comp⟩, hσ'uniq⟩ := hαcart.2 γ σB' hγ hσB'g hfac'
      refine ⟨E.vcompCell κinv σ', ⟨isGlobular_vcompCell E.toDoubleCat hκinvg hσ'g, ?_, ?_⟩, ?_⟩
      · calc
          F.cmap (E.vcompCell κinv σ')
              = B.vcompCell (F.cmap κinv) (F.cmap σ') := F.cmap_vcompCell κinv σ'
          _ = B.vcompCell (F.cmap κinv) (B.vcompCell (F.cmap κ) σB) := by rw [hσ'map]
          _ = B.vcompCell (B.vcompCell (F.cmap κinv) (F.cmap κ)) σB := by rw [← B.vcompCell_assoc]
          _ = B.vcompCell (F.cmap (E.vcompCell κinv κ)) σB := by rw [← F.cmap_vcompCell]
          _ = B.vcompCell (B.cid (F.hmap S)) σB := by rw [hlinv, F.cmap_cid]
          _ = σB := B.cid_vcompCell σB
      · rw [← hκcomp, E.vcompCell_assoc, ← E.vcompCell_assoc κ κinv σ', hrinv, E.cid_vcompCell, hσ'comp]
      · intro σ₂ ⟨hσ₂g, hσ₂map, hσ₂comp⟩
        have h1 : E.vcompCell κ σ₂ = σ' := by
          apply hσ'uniq (E.vcompCell κ σ₂)
          refine ⟨isGlobular_vcompCell E.toDoubleCat hκg hσ₂g, ?_, ?_⟩
          · rw [F.cmap_vcompCell, hσ₂map]
          · rw [← E.vcompCell_assoc, hκcomp, hσ₂comp]
        calc
          σ₂ = E.vcompCell (E.cid S) σ₂ := (E.cid_vcompCell σ₂).symm
          _ = E.vcompCell (E.vcompCell κinv κ) σ₂ := by rw [hlinv]
          _ = E.vcompCell κinv (E.vcompCell κ σ₂) := E.vcompCell_assoc κinv κ σ₂
          _ = E.vcompCell κinv σ' := by rw [h1]

-- Part 6: Concrete non-degenerate positive witness Z2SquareDC
private lemma z2_all_cartesian {A B A' B' : Z2SquareDC.Obj}
    {M : Z2SquareDC.HHom A B} {N : Z2SquareDC.HHom A' B'} (α : Z2SquareDC.Cell M N) :
    IsCartesianCell Z2SquareDC α := by
  intro X Y K γ u v hsrc htgt
  rcases α with ⟨⟨a1, a2⟩, ha⟩
  rcases γ with ⟨⟨g1, g2⟩, hg⟩
  dsimp [Z2SquareDC] at hsrc htgt ha hg
  have hcond : xor v K = xor M u := by
    subst hsrc; subst htgt
    cases M <;> cases N <;> cases K <;> cases a1 <;> cases a2 <;> cases u <;> cases v <;>
      first | rfl | contradiction
  refine ⟨⟨(u, v), hcond⟩, ⟨rfl, rfl, ?_⟩, ?_⟩
  · apply Subtype.ext
    dsimp [Z2SquareDC]
    rw [hsrc, htgt]
  · intro δ ⟨h1, h2, _⟩
    rcases δ with ⟨⟨d1, d2⟩, hd⟩
    apply Subtype.ext
    dsimp [Z2SquareDC] at h1 h2
    subst h1; subst h2; rfl

private def z2Companion {A B : Z2SquareDC.Obj} (f : Z2SquareDC.VHom A B) :
    Companion Z2SquareDC f where
  obj := f
  eta := ⟨(false, f), by cases f <;> rfl⟩
  eps := ⟨(f, false), by cases f <;> rfl⟩
  srcV_eta := rfl
  tgtV_eta := rfl
  srcV_eps := rfl
  tgtV_eps := rfl
  vcomp_eps_eta := by
    apply Subtype.ext
    cases f <;> rfl
  eps_cartesian := z2_all_cartesian _

private def z2Conjoint {A B : Z2SquareDC.Obj} (f : Z2SquareDC.VHom A B) :
    Conjoint Z2SquareDC f where
  obj := f
  eta := ⟨(f, false), by cases f <;> rfl⟩
  eps := ⟨(false, f), by cases f <;> rfl⟩
  srcV_eta := rfl
  tgtV_eta := rfl
  srcV_eps := rfl
  tgtV_eps := rfl
  vcomp_eps_eta := by
    apply Subtype.ext
    cases f <;> rfl
  eps_cartesian := z2_all_cartesian _

-- Part 7: Concrete non-degenerate negative witness BoolCellDC → TermDC
private lemma boolCell_all_cartesian {A B A' B' : BoolCellDC.Obj}
    {M : BoolCellDC.HHom A B} {N : BoolCellDC.HHom A' B'} (α : BoolCellDC.Cell M N) :
    IsCartesianCell BoolCellDC α := by
  intro X Y K γ u v _ _
  refine ⟨xor α γ, ⟨rfl, rfl, ?_⟩, ?_⟩
  · dsimp [BoolCellDC]; cases α <;> cases γ <;> rfl
  · intro δ ⟨_, _, hcomp⟩
    dsimp [BoolCellDC] at hcomp
    cases α <;> cases γ <;> cases δ <;> first | rfl | contradiction

private def boolCellCompanion {A B : BoolCellDC.Obj} (f : BoolCellDC.VHom A B) :
    Companion BoolCellDC f where
  obj := PUnit.unit
  eta := false
  eps := false
  srcV_eta := rfl
  tgtV_eta := rfl
  srcV_eps := rfl
  tgtV_eps := rfl
  vcomp_eps_eta := rfl
  eps_cartesian := boolCell_all_cartesian false

private def boolCellConjoint {A B : BoolCellDC.Obj} (f : BoolCellDC.VHom A B) :
    Conjoint BoolCellDC f where
  obj := PUnit.unit
  eta := false
  eps := false
  srcV_eta := rfl
  tgtV_eta := rfl
  srcV_eps := rfl
  tgtV_eps := rfl
  vcomp_eps_eta := rfl
  eps_cartesian := boolCell_all_cartesian false

private lemma boolCellToTerm_isFib : IsGlobularCellFibration boolCellToTerm := by
  intro A B₁ M_B N β _
  refine ⟨PUnit.unit, rfl, false, ?_, rfl⟩
  exact isGlobularFibrationCartesian_of_iso boolCellToTerm false
    ⟨⟨rfl, rfl⟩, false, ⟨rfl, rfl⟩, rfl, rfl⟩

end OMA.P_mo_500118

open OMA.S_mo_500118 OMA.P_mo_500118 in
theorem OMA.solution : type_of% @OMA.S_mo_500118.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) Universal characterization of Beck-Chevalley cell in any framed bicategory
  · intro E sq
    exact ⟨bc_globular E sq, bc_factorization E sq, bc_unique E sq⟩
  -- (2) Pushed-forward diagram in B_1 via F_1 projecting to F_0 square
  · intro E B F sq
    refine ⟨isGlobular_cmap F (bc_globular E sq), ?_, (mapSquare F sq).comm⟩
    rw [← F.cmap_vcompCell, bc_factorization E sq]
  -- (3) Unique recovery in E_1 when F is locally faithful on globular 2-cells
  · intro E B F sq hFaith α hα hmap
    exact hFaith α (beckChevalleyCell E sq) hα (bc_globular E sq) hmap
  -- (4) Strict preservation of Beck-Chevalley cell under framing-preserving strict double functor
  · intro E B F hF sq
    exact bc_preserves E B F hF sq
  -- (5) Lifting a Beck-Chevalley cell along a globular cell fibration F : E → B
  · intro E B F hF hFib sq
    exact bc_fibration_lift E B F hF hFib sq
  -- (6) Concrete non-degenerate positive witness: Z2SquareDC
  · refine ⟨@z2Companion, @z2Conjoint, fun α β h _ _ => z2_all_cartesian _, ?_⟩
    let Z2FB : FramedBicategory.{0} :=
      ⟨Z2SquareDC, @z2Companion, @z2Conjoint, fun α β h _ _ => z2_all_cartesian _⟩
    let sq : VerticalSquare Z2SquareDC :=
      { P := PUnit.unit, A := PUnit.unit, B := PUnit.unit, C := PUnit.unit
        p := true, q := false, f := false, g := true, comm := rfl }
    refine ⟨sq, ?_, (by intro h; cases h), ?_⟩
    · intro X a b hcomm
      dsimp [Z2SquareDC, sq] at hcomm
      refine ⟨b, ⟨?_, ?_⟩, ?_⟩
      · dsimp [Z2SquareDC, sq]; cases a <;> cases b <;> first | rfl | contradiction
      · dsimp [Z2SquareDC, sq]; cases b <;> rfl
      · intro u ⟨_, hu2⟩
        dsimp [Z2SquareDC, sq] at hu2
        cases u <;> cases b <;> first | rfl | contradiction
    · refine ⟨bc_globular Z2FB sq, beckChevalleyCell Z2FB sq, bc_globular Z2FB sq, ?_, ?_⟩
      · apply Subtype.ext; rfl
      · apply Subtype.ext; rfl
  -- (7) Concrete non-degenerate negative witness: BoolCellDC → TermDC
  · refine ⟨@boolCellCompanion, @boolCellConjoint, fun α β h _ _ => boolCell_all_cartesian _,
      boolCellToTerm_isFib, ?_⟩
    let BCFB : FramedBicategory.{0} :=
      ⟨BoolCellDC, @boolCellCompanion, @boolCellConjoint, fun α β h _ _ => boolCell_all_cartesian _⟩
    let sq : VerticalSquare BoolCellDC :=
      { P := PUnit.unit, A := PUnit.unit, B := PUnit.unit, C := PUnit.unit
        p := PUnit.unit, q := PUnit.unit, f := PUnit.unit, g := PUnit.unit, comm := rfl }
    refine ⟨sq, true, ⟨rfl, rfl⟩, ?_, rfl⟩
    intro h; cases h

