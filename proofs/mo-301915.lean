import OMAStatements.S_mo_301915
import Mathlib

namespace OMA.S_mo_301915.Proof

open CategoryTheory Limits Simplicial

/-- Embed a simplicial set `A` as a bisimplicial set constant in the first simplicial direction:
`(constBisimp A)_{m, n} = A_n`. -/
private def constBisimp : SSet.{0} ⥤ SimplicialObject SSet.{0} where
  obj A :=
    { obj := fun Δ => (Functor.const SimplexCategoryᵒᵖ).obj (A.obj Δ)
      map := fun f => (Functor.const SimplexCategoryᵒᵖ).map (A.map f)
      map_id := fun Δ => by ext; simp
      map_comp := fun f g => by ext; simp }
  map {A B} φ :=
    { app := fun Δ => (Functor.const SimplexCategoryᵒᵖ).map (φ.app Δ)
      naturality := fun Δ₁ Δ₂ f => by
        ext Δ' x
        exact congrArg (fun t => t x) (φ.naturality f) }
  map_id A := by ext; rfl
  map_comp φ ψ := by ext; rfl

/-- The diagonal of `constBisimp A` is naturally isomorphic to `A`. -/
private def diagConstBisimpIso : constBisimp ⋙ diag ≅ 𝟭 SSet.{0} :=
  NatIso.ofComponents
    (fun A => NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp [diag, constBisimp]))
    (by intros; ext; rfl)

/-- If `f : A ⟶ B` is levelwise surjective, then `constBisimp.map f` induces a surjection
on homology at every level `n` and degree `k`. -/
private lemma constBisimp_surjective {A B : SSet.{0}} (f : A ⟶ B)
    (hf : ∀ Δ, Function.Surjective (f.app Δ)) (n k : ℕ) :
    Function.Surjective
      (SSet.homologyMap ((constBisimp.map f).app (Opposite.op ⦋n⦌)) (AddCommGrpCat.of ℤ) k) := by
  classical
  have hsurj := hf (Opposite.op ⦋n⦌)
  let s : B.obj (Opposite.op ⦋n⦌) → A.obj (Opposite.op ⦋n⦌) := Function.surjInv hsurj
  have hs : ∀ b, f.app (Opposite.op ⦋n⦌) (s b) = b := Function.surjInv_eq hsurj
  let g : (constBisimp.obj B).obj (Opposite.op ⦋n⦌) ⟶ (constBisimp.obj A).obj (Opposite.op ⦋n⦌) :=
    (Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom s)
  have hcomp : g ≫ (constBisimp.map f).app (Opposite.op ⦋n⦌) = 𝟙 _ := by
    ext Δ b
    exact hs b
  intro y
  refine ⟨SSet.homologyMap g (AddCommGrpCat.of ℤ) k y, ?_⟩
  have hmap : SSet.homologyMap g (AddCommGrpCat.of ℤ) k ≫
      SSet.homologyMap ((constBisimp.map f).app (Opposite.op ⦋n⦌)) (AddCommGrpCat.of ℤ) k = 𝟙 _ := by
    rw [← SSet.homologyMap_comp, hcomp, SSet.homologyMap_id]
  exact congrArg (fun φ => φ y) hmap

/-- If `f : A ⟶ B` is levelwise injective and `A` is levelwise nonempty, then `constBisimp.map f`
induces an injection on homology at every level `n` and degree `k`. -/
private lemma constBisimp_injective {A B : SSet.{0}} (f : A ⟶ B)
    (hf : ∀ Δ, Function.Injective (f.app Δ)) (hne : ∀ Δ, Nonempty (A.obj Δ)) (n k : ℕ) :
    Function.Injective
      (SSet.homologyMap ((constBisimp.map f).app (Opposite.op ⦋n⦌)) (AddCommGrpCat.of ℤ) k) := by
  classical
  have hinj := hf (Opposite.op ⦋n⦌)
  let _ : Nonempty (A.obj (Opposite.op ⦋n⦌)) := hne (Opposite.op ⦋n⦌)
  let r : B.obj (Opposite.op ⦋n⦌) → A.obj (Opposite.op ⦋n⦌) :=
    Function.invFun (f.app (Opposite.op ⦋n⦌))
  have hr : ∀ a, r (f.app (Opposite.op ⦋n⦌) a) = a := Function.leftInverse_invFun hinj
  let g : (constBisimp.obj B).obj (Opposite.op ⦋n⦌) ⟶ (constBisimp.obj A).obj (Opposite.op ⦋n⦌) :=
    (Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom r)
  have hcomp : (constBisimp.map f).app (Opposite.op ⦋n⦌) ≫ g = 𝟙 _ := by
    ext Δ a
    exact hr a
  intro x₁ x₂ hx
  have hmap : SSet.homologyMap ((constBisimp.map f).app (Opposite.op ⦋n⦌)) (AddCommGrpCat.of ℤ) k ≫
      SSet.homologyMap g (AddCommGrpCat.of ℤ) k = 𝟙 _ := by
    rw [← SSet.homologyMap_comp, hcomp, SSet.homologyMap_id]
  have h1 := congrArg (fun φ => φ x₁) hmap
  have h2 := congrArg (fun φ => φ x₂) hmap
  dsimp at h1 h2
  rw [← h1, ← h2, hx]

/-- Helper: `Δ[1].map θ` preserves constant simplices. -/
private lemma stdSimplex_map_const (k : Fin 2) {Δ₁ Δ₂ : SimplexCategoryᵒᵖ} (θ : Δ₁ ⟶ Δ₂) :
    Δ[1].map θ (SSet.stdSimplex.const 1 k Δ₁) = SSet.stdSimplex.const 1 k Δ₂ := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  ext i
  rfl

/-- Equivalence relation on simplices of `Δ[1]` identifying the two constant simplices. -/
private def circleRel (Δ : SimplexCategoryᵒᵖ) (x y : Δ[1].obj Δ) : Prop :=
  x = y ∨ (x = SSet.stdSimplex.const 1 0 Δ ∨ x = SSet.stdSimplex.const 1 1 Δ) ∧
    (y = SSet.stdSimplex.const 1 0 Δ ∨ y = SSet.stdSimplex.const 1 1 Δ)

private def circleSetoid (Δ : SimplexCategoryᵒᵖ) : Setoid (Δ[1].obj Δ) where
  r := circleRel Δ
  iseqv :=
    { refl := fun x => Or.inl rfl
      symm := fun h => h.elim (fun e => Or.inl e.symm) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)
      trans := fun h1 h2 => by
        rcases h1 with rfl | ⟨hx, _⟩
        · exact h2
        · rcases h2 with rfl | ⟨_, hz⟩
          · exact Or.inr ⟨hx, by assumption⟩
          · exact Or.inr ⟨hx, hz⟩ }

/-- The simplicial circle `Δ[1] / ∂Δ[1]` obtained by identifying the two vertices of `Δ[1]`. -/
private def circleSSet : SSet.{0} where
  obj Δ := Quotient (circleSetoid Δ)
  map {Δ₁ Δ₂} θ := TypeCat.ofHom <|
    Quotient.lift (fun x => Quotient.mk (circleSetoid Δ₂) (Δ[1].map θ x)) (by
      intro x y hxy
      apply Quotient.sound
      rcases hxy with rfl | ⟨hx, hy⟩
      · exact Or.inl rfl
      · right
        constructor
        · rcases hx with rfl | rfl
          · left; exact stdSimplex_map_const 0 θ
          · right; exact stdSimplex_map_const 1 θ
        · rcases hy with rfl | rfl
          · left; exact stdSimplex_map_const 0 θ
          · right; exact stdSimplex_map_const 1 θ)
  map_id Δ := by
    ext q
    refine Quotient.inductionOn q (fun x => ?_)
    change Quotient.mk _ (Δ[1].map (𝟙 Δ) x) = Quotient.mk _ x
    simp
  map_comp θ₁ θ₂ := by
    ext q
    refine Quotient.inductionOn q (fun x => ?_)
    change Quotient.mk _ (Δ[1].map (θ₁ ≫ θ₂) x) = Quotient.mk _ (Δ[1].map θ₂ (Δ[1].map θ₁ x))
    simp

/-- The levelwise surjective quotient map `Δ[1] ⟶ Δ[1]/∂Δ[1]`. -/
private def circleProj : Δ[1] ⟶ circleSSet where
  app Δ := TypeCat.ofHom (Quotient.mk (circleSetoid Δ))
  naturality _ _ _ := by ext x; rfl

/-- Cone operator on 0-simplices of `Δ[1]`, sending `v` to the edge `(0, v)`. -/
private def cone0 (v : Δ[1] _⦋0⦌) : Δ[1] _⦋1⦌ :=
  SSet.stdSimplex.edge 1 0 (v 0) (Fin.zero_le _)

/-- Cone operator on 1-simplices of `Δ[1]`, sending `(a, b)` to the 2-simplex `(0, a, b)`. -/
private def cone1 (e : Δ[1] _⦋1⦌) : Δ[1] _⦋2⦌ :=
  SSet.stdSimplex.objMk ⟨![0, e 0, e 1], by
    rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact Fin.zero_le _
    · exact e.down.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)⟩

/-- `Δ[1]` has trivial `H_1(-, ℤ)` via the cone homotopy to vertex `0`. -/
private lemma isZero_homology_delta1_one :
    IsZero ((Δ[1] : SSet.{0}).homology (AddCommGrpCat.of ℤ) 1) := by
  let K := (Δ[1] : SSet.{0}).chainComplex (AddCommGrpCat.of ℤ)
  have hIso : K.homology 1 ≅ (K.sc' 2 1 0).homology :=
    ShortComplex.homologyMapIso (K.isoSc' 2 1 0 (by simp) (by simp))
  refine IsZero.of_iso ?_ hIso
  rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.exact_iff_epi_toCycles]
  let h₁ : K.X 1 ⟶ K.X 2 :=
    Sigma.desc (fun e => (Δ[1] : SSet.{0}).ιChainComplex (cone1 e))
  let h₀ : K.X 0 ⟶ K.X 1 :=
    Sigma.desc (fun v => (Δ[1] : SSet.{0}).ιChainComplex (cone0 v))
  have hhom : h₁ ≫ K.d 2 1 + K.d 1 0 ≫ h₀ = 𝟙 (K.X 1) := by
    apply SSet.chainComplex_hom_ext
    intro e
    rw [Preadditive.comp_add, Category.comp_id]
    have h1 : (Δ[1] : SSet.{0}).ιChainComplex e ≫ h₁ ≫ K.d 2 1 =
        (Δ[1] : SSet.{0}).ιChainComplex (Δ[1].δ (0 : Fin 3) (cone1 e)) -
        (Δ[1] : SSet.{0}).ιChainComplex (Δ[1].δ (1 : Fin 3) (cone1 e)) +
        (Δ[1] : SSet.{0}).ιChainComplex (Δ[1].δ (2 : Fin 3) (cone1 e)) := by
      have hdesc : (Δ[1] : SSet.{0}).ιChainComplex e ≫ h₁ =
          (Δ[1] : SSet.{0}).ιChainComplex (cone1 e) := Sigma.ι_desc _ e
      rw [← Category.assoc, hdesc, SSet.ιChainComplex_d, Fin.sum_univ_three]
      simp [sub_eq_add_neg]
    have h2 : (Δ[1] : SSet.{0}).ιChainComplex e ≫ K.d 1 0 ≫ h₀ =
        (Δ[1] : SSet.{0}).ιChainComplex (cone0 (Δ[1].δ (0 : Fin 2) e)) -
        (Δ[1] : SSet.{0}).ιChainComplex (cone0 (Δ[1].δ (1 : Fin 2) e)) := by
      have hd : (Δ[1] : SSet.{0}).ιChainComplex e ≫ K.d 1 0 =
          ∑ (i : Fin 2), (-1 : ℤ) ^ i.val • (Δ[1] : SSet.{0}).ιChainComplex (Δ[1].δ i e) :=
        SSet.ιChainComplex_d (X := (Δ[1] : SSet.{0})) (R := AddCommGrpCat.of ℤ) (n := 0) e
      rw [← Category.assoc, hd, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
        neg_smul, Preadditive.add_comp, Preadditive.neg_comp]
      have hd0 : (Δ[1] : SSet.{0}).ιChainComplex (Δ[1].δ (0 : Fin 2) e) ≫ h₀ =
          (Δ[1] : SSet.{0}).ιChainComplex (cone0 (Δ[1].δ (0 : Fin 2) e)) := Sigma.ι_desc _ _
      have hd1 : (Δ[1] : SSet.{0}).ιChainComplex (Δ[1].δ (1 : Fin 2) e) ≫ h₀ =
          (Δ[1] : SSet.{0}).ιChainComplex (cone0 (Δ[1].δ (1 : Fin 2) e)) := Sigma.ι_desc _ _
      rw [hd0, hd1, sub_eq_add_neg]
    have hd0c : Δ[1].δ (0 : Fin 3) (cone1 e) = e := by
      ext i : 1; fin_cases i <;> rfl
    have hd1c : Δ[1].δ (1 : Fin 3) (cone1 e) = cone0 (Δ[1].δ (0 : Fin 2) e) := by
      ext i : 1; fin_cases i <;> rfl
    have hd2c : Δ[1].δ (2 : Fin 3) (cone1 e) = cone0 (Δ[1].δ (1 : Fin 2) e) := by
      ext i : 1; fin_cases i <;> rfl
    rw [h1, h2, hd0c, hd1c, hd2c]
    abel
  let h₁' : (K.sc' 2 1 0).X₂ ⟶ (K.sc' 2 1 0).X₁ := h₁
  let h₀' : (K.sc' 2 1 0).X₃ ⟶ (K.sc' 2 1 0).X₂ := h₀
  have hhom' : h₁' ≫ (K.sc' 2 1 0).f + (K.sc' 2 1 0).g ≫ h₀' = 𝟙 (K.sc' 2 1 0).X₂ := hhom
  have hsplit : ((K.sc' 2 1 0).iCycles ≫ h₁') ≫
      (K.sc' 2 1 0).toCycles = 𝟙 (K.sc' 2 1 0).cycles := by
    rw [← cancel_mono (K.sc' 2 1 0).iCycles, Category.assoc, Category.assoc,
      (K.sc' 2 1 0).toCycles_i, Category.id_comp]
    have h := congrArg ((K.sc' 2 1 0).iCycles ≫ ·) hhom'
    rw [Preadditive.comp_add, (K.sc' 2 1 0).iCycles_g_assoc, zero_comp, add_zero,
      Category.comp_id] at h
    exact h
  exact epi_of_epi_fac hsplit

/-- The circle `Δ[1]/∂Δ[1]` has non-trivial `H_1(-, ℤ)`. -/
private lemma not_isZero_homology_circle_one :
    ¬ IsZero (circleSSet.homology (AddCommGrpCat.of ℤ) 1) := by
  let K := circleSSet.chainComplex (AddCommGrpCat.of ℤ)
  let e : Δ[1] _⦋1⦌ := SSet.stdSimplex.edge 1 0 1 (by decide)
  let eq : circleSSet _⦋1⦌ := Quotient.mk (circleSetoid _) e
  -- `eq` is a 1-cycle
  have hcycle : circleSSet.ιChainComplex eq ≫ (K.sc' 2 1 0).g = 0 := by
    change circleSSet.ιChainComplex eq ≫ K.d 1 0 = 0
    rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
    have hδ : circleSSet.δ (0 : Fin 2) eq = circleSSet.δ (1 : Fin 2) eq := by
      apply Quotient.sound
      right
      constructor
      · right; ext i : 1; fin_cases i; rfl
      · left; ext i : 1; fin_cases i; rfl
    simp [hδ]
  -- Define a 1-cocycle `ψ : K.X 1 ⟶ ℤ` sending `[edge 0 1] ↦ 1` and `[const] ↦ 0`.
  let w : circleSSet _⦋1⦌ → (AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ) :=
    Quotient.lift (fun x : Δ[1] _⦋1⦌ => if x 0 = x 1 then 0 else 𝟙 (AddCommGrpCat.of ℤ)) (by
      intro x y hxy
      rcases hxy with rfl | ⟨hx, hy⟩
      · rfl
      · have hx' : x 0 = x 1 := by rcases hx with rfl | rfl <;> rfl
        have hy' : y 0 = y 1 := by rcases hy with rfl | rfl <;> rfl
        simp [hx', hy'])
  let ψ : K.X 1 ⟶ AddCommGrpCat.of ℤ := Sigma.desc w
  have hcocycle : K.d 2 1 ≫ ψ = 0 := by
    apply SSet.chainComplex_hom_ext
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    have hd : circleSSet.ιChainComplex (Quotient.mk (circleSetoid _) x) ≫ K.d 2 1 =
        ∑ (i : Fin 3), (-1 : ℤ) ^ i.val • circleSSet.ιChainComplex
          (circleSSet.δ i (Quotient.mk (circleSetoid _) x)) :=
      SSet.ιChainComplex_d (X := circleSSet) (R := AddCommGrpCat.of ℤ) (n := 1)
        (Quotient.mk (circleSetoid _) x)
    rw [comp_zero, ← Category.assoc, hd, Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
      even_two, Even.neg_pow, one_pow, Preadditive.add_comp, Preadditive.neg_comp]
    have hdesc : ∀ (y : Δ[1] _⦋1⦌),
        circleSSet.ιChainComplex (Quotient.mk (circleSetoid _) y) ≫ ψ =
          if y 0 = y 1 then 0 else 𝟙 (AddCommGrpCat.of ℤ) := fun y => Sigma.ι_desc w _
    change (circleSSet.ιChainComplex (Quotient.mk _ (Δ[1].δ (0 : Fin 3) x)) ≫ ψ) +
      -(circleSSet.ιChainComplex (Quotient.mk _ (Δ[1].δ (1 : Fin 3) x)) ≫ ψ) +
      (circleSSet.ιChainComplex (Quotient.mk _ (Δ[1].δ (2 : Fin 3) x)) ≫ ψ) = 0
    rw [hdesc, hdesc, hdesc]
    have h01 : x 0 ≤ x 1 := x.down.toOrderHom.monotone (by decide : (0 : Fin 3) ≤ 1)
    have h12 : x 1 ≤ x 2 := x.down.toOrderHom.monotone (by decide : (1 : Fin 3) ≤ 2)
    have ha : (Δ[1].δ (0 : Fin 3) x) 0 = x 1 ∧ (Δ[1].δ (0 : Fin 3) x) 1 = x 2 := ⟨rfl, rfl⟩
    have hb : (Δ[1].δ (1 : Fin 3) x) 0 = x 0 ∧ (Δ[1].δ (1 : Fin 3) x) 1 = x 2 := ⟨rfl, rfl⟩
    have hc : (Δ[1].δ (2 : Fin 3) x) 0 = x 0 ∧ (Δ[1].δ (2 : Fin 3) x) 1 = x 1 := ⟨rfl, rfl⟩
    rw [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
    generalize x 0 = a, x 1 = b, x 2 = c at h01 h12 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  -- Descend `ψ` to `(K.sc' 2 1 0).homology ⟶ ℤ` and evaluate on the cycle `eq`
  let ψ' : (K.sc' 2 1 0).X₂ ⟶ AddCommGrpCat.of ℤ := ψ
  have hcocycle' : (K.sc' 2 1 0).f ≫ ψ' = 0 := hcocycle
  let φ : (K.sc' 2 1 0).homology ⟶ AddCommGrpCat.of ℤ :=
    (K.sc' 2 1 0).descHomology ((K.sc' 2 1 0).iCycles ≫ ψ')
      (by rw [(K.sc' 2 1 0).toCycles_i_assoc, hcocycle'])
  let z : AddCommGrpCat.of ℤ ⟶ (K.sc' 2 1 0).homology :=
    (K.sc' 2 1 0).liftCycles (circleSSet.ιChainComplex eq) hcycle ≫ (K.sc' 2 1 0).homologyπ
  have hcomp : z ≫ φ = 𝟙 (AddCommGrpCat.of ℤ) := by
    dsimp only [z, φ]
    rw [Category.assoc, (K.sc' 2 1 0).π_descHomology]
    have hl : (K.sc' 2 1 0).liftCycles (circleSSet.ιChainComplex eq) hcycle ≫
        (K.sc' 2 1 0).iCycles ≫ ψ' = circleSSet.ιChainComplex eq ≫ ψ :=
      (K.sc' 2 1 0).liftCycles_i_assoc (circleSSet.ιChainComplex eq) hcycle ψ'
    rw [hl]
    have : circleSSet.ιChainComplex eq ≫ ψ = w eq := Sigma.ι_desc w eq
    rw [this]
    change (if e 0 = e 1 then 0 else 𝟙 (AddCommGrpCat.of ℤ)) = 𝟙 (AddCommGrpCat.of ℤ)
    have hne : e 0 ≠ e 1 := by decide
    simp [hne]
  intro hzero
  have hIso : K.homology 1 ≅ (K.sc' 2 1 0).homology :=
    ShortComplex.homologyMapIso (K.isoSc' 2 1 0 (by simp) (by simp))
  have hzeroS : IsZero (K.sc' 2 1 0).homology := hzero.of_iso hIso.symm
  have hz0 : z = 0 := hzeroS.eq_of_tgt z 0
  rw [hz0, zero_comp] at hcomp
  have h10 : (0 : ℤ) = (1 : ℤ) :=
    congrArg (fun f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => f (1 : ℤ)) hcomp
  norm_num at h10

/-- Refutation of the surjectivity claim using `constBisimp.map circleProj`. -/
private lemma not_surjective_claim :
    ¬ ∀ (X Y : SimplicialObject SSet.{0}) (f : X ⟶ Y),
      (∀ (n k : ℕ), Function.Surjective
        (SSet.homologyMap (f.app (Opposite.op ⦋n⦌)) (AddCommGrpCat.of ℤ) k)) →
      ∀ (k : ℕ), Function.Surjective
        (SSet.homologyMap (diag.map f) (AddCommGrpCat.of ℤ) k) := by
  intro hall
  have hsurj_diag := hall (constBisimp.obj Δ[1]) (constBisimp.obj circleSSet)
    (constBisimp.map circleProj)
    (constBisimp_surjective circleProj (fun _ => Quotient.mk_surjective)) 1
  have hzero_dom : IsZero ((diag.obj (constBisimp.obj Δ[1])).homology (AddCommGrpCat.of ℤ) 1) :=
    isZero_homology_delta1_one.of_iso
      ((SSet.homologyFunctor (AddCommGrpCat.of ℤ) 1).mapIso (diagConstBisimpIso.app Δ[1]))
  have hzero_cod :
      IsZero ((diag.obj (constBisimp.obj circleSSet)).homology (AddCommGrpCat.of ℤ) 1) := by
    rw [IsZero.iff_id_eq_zero]
    ext y
    obtain ⟨x, rfl⟩ := hsurj_diag y
    have hx : x = 0 := by
      have h0 := hzero_dom.eq_of_tgt (𝟙 _) 0
      exact congrArg (fun φ => φ x) h0
    simp [hx]
  exact not_isZero_homology_circle_one
    (hzero_cod.of_iso
      ((SSet.homologyFunctor (AddCommGrpCat.of ℤ) 1).mapIso (diagConstBisimpIso.app circleSSet)).symm)

/-- Constant simplicial set on `Bool` embedded into `Δ[1]` as the two vertices `0` and `1`. -/
private abbrev boolSSet : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool

private def boolToDelta1 : boolSSet ⟶ Δ[1] where
  app Δ := TypeCat.ofHom (fun (b : Bool) =>
    if b then SSet.stdSimplex.const 1 1 Δ else SSet.stdSimplex.const 1 0 Δ)
  naturality Δ₁ Δ₂ θ := by
    ext (b : Bool)
    cases b
    · exact (stdSimplex_map_const 0 θ).symm
    · exact (stdSimplex_map_const 1 θ).symm

/-- Refutation of the injectivity claim using `constBisimp.map boolToDelta1`. -/
private lemma not_injective_claim :
    ¬ ∀ (X Y : SimplicialObject SSet.{0}) (f : X ⟶ Y),
      (∀ (n k : ℕ), Function.Injective
        (SSet.homologyMap (f.app (Opposite.op ⦋n⦌)) (AddCommGrpCat.of ℤ) k)) →
      ∀ (k : ℕ), Function.Injective
        (SSet.homologyMap (diag.map f) (AddCommGrpCat.of ℤ) k) := by
  intro hall
  have hinj_level : ∀ Δ, Function.Injective (boolToDelta1.app Δ) := by
    intro Δ b₁ b₂ h
    cases b₁ <;> cases b₂
    · rfl
    · exfalso
      have h0 := congrArg (fun x : Δ[1].obj Δ => x.down.toOrderHom (0 : Fin (Δ.unop.len + 1))) h
      exact Fin.zero_ne_one h0
    · exfalso
      have h0 := congrArg (fun x : Δ[1].obj Δ => x.down.toOrderHom (0 : Fin (Δ.unop.len + 1))) h
      exact Fin.zero_ne_one h0.symm
    · rfl
  have hinj_diag := hall (constBisimp.obj boolSSet) (constBisimp.obj Δ[1])
    (constBisimp.map boolToDelta1)
    (constBisimp_injective boolToDelta1 hinj_level (fun _ => ⟨false⟩)) 0
  -- Transfer injectivity to `boolToDelta1` on `H_0`
  have hinj_base : Function.Injective (SSet.homologyMap boolToDelta1 (AddCommGrpCat.of ℤ) 0) := by
    let eA : (diag.obj (constBisimp.obj boolSSet)).homology (AddCommGrpCat.of ℤ) 0 ≅
        boolSSet.homology (AddCommGrpCat.of ℤ) 0 :=
      (SSet.homologyFunctor (AddCommGrpCat.of ℤ) 0).mapIso (diagConstBisimpIso.app boolSSet)
    let eB : (diag.obj (constBisimp.obj Δ[1])).homology (AddCommGrpCat.of ℤ) 0 ≅
        (Δ[1] : SSet.{0}).homology (AddCommGrpCat.of ℤ) 0 :=
      (SSet.homologyFunctor (AddCommGrpCat.of ℤ) 0).mapIso (diagConstBisimpIso.app Δ[1])
    have hnat : eA.inv ≫ SSet.homologyMap (diag.map (constBisimp.map boolToDelta1))
          (AddCommGrpCat.of ℤ) 0 ≫ eB.hom =
        SSet.homologyMap boolToDelta1 (AddCommGrpCat.of ℤ) 0 := by
      rw [Iso.inv_comp_eq]
      change SSet.homologyMap (diag.map (constBisimp.map boolToDelta1)) (AddCommGrpCat.of ℤ) 0 ≫
          SSet.homologyMap (diagConstBisimpIso.hom.app Δ[1]) (AddCommGrpCat.of ℤ) 0 =
        SSet.homologyMap (diagConstBisimpIso.hom.app boolSSet) (AddCommGrpCat.of ℤ) 0 ≫
          SSet.homologyMap boolToDelta1 (AddCommGrpCat.of ℤ) 0
      rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
      congr 1
    rw [← hnat]
    have h1 : Function.Injective eA.inv :=
      (AddCommGrpCat.mono_iff_injective eA.inv).mp inferInstance
    have h2 : Function.Injective eB.hom :=
      (AddCommGrpCat.mono_iff_injective eB.hom).mp inferInstance
    exact h2.comp (hinj_diag.comp h1)
  -- Construct two distinct homology classes in `H_0(boolSSet, ℤ)` with the same image in `H_0(Δ[1], ℤ)`
  let z₀ : AddCommGrpCat.of ℤ ⟶ boolSSet.homology (AddCommGrpCat.of ℤ) 0 :=
    (boolSSet.chainComplex (AddCommGrpCat.of ℤ)).liftCycles
        (k := boolSSet.ιChainComplex (false : boolSSet _⦋0⦌)) 0 (by simp) (by simp) ≫
      (boolSSet.chainComplex (AddCommGrpCat.of ℤ)).homologyπ 0
  let z₁ : AddCommGrpCat.of ℤ ⟶ boolSSet.homology (AddCommGrpCat.of ℤ) 0 :=
    (boolSSet.chainComplex (AddCommGrpCat.of ℤ)).liftCycles
        (k := boolSSet.ιChainComplex (true : boolSSet _⦋0⦌)) 0 (by simp) (by simp) ≫
      (boolSSet.chainComplex (AddCommGrpCat.of ℤ)).homologyπ 0
  have hsame : z₀ ≫ SSet.homologyMap boolToDelta1 (AddCommGrpCat.of ℤ) 0 =
      z₁ ≫ SSet.homologyMap boolToDelta1 (AddCommGrpCat.of ℤ) 0 := by
    rw [← cancel_mono ((Δ[1] : SSet.{0}).homology₀Iso (AddCommGrpCat.of ℤ)).hom]
    have hpush : ∀ b : boolSSet _⦋0⦌,
        ((boolSSet.chainComplex (AddCommGrpCat.of ℤ)).liftCycles
          (k := boolSSet.ιChainComplex b) 0 (by simp) (by simp) ≫
          (boolSSet.chainComplex (AddCommGrpCat.of ℤ)).homologyπ 0) ≫
          SSet.homologyMap boolToDelta1 (AddCommGrpCat.of ℤ) 0 ≫
          ((Δ[1] : SSet.{0}).homology₀Iso (AddCommGrpCat.of ℤ)).hom =
        Sigma.ι (fun (_ : SSet.π₀ Δ[1]) => AddCommGrpCat.of ℤ)
          (SSet.π₀.mk (boolToDelta1.app (Opposite.op ⦋0⦌) b)) := by
      intro b
      calc ((boolSSet.chainComplex (AddCommGrpCat.of ℤ)).liftCycles
            (k := boolSSet.ιChainComplex b) 0 (by simp) (by simp) ≫
            (boolSSet.chainComplex (AddCommGrpCat.of ℤ)).homologyπ 0) ≫
            SSet.homologyMap boolToDelta1 (AddCommGrpCat.of ℤ) 0 ≫
            ((Δ[1] : SSet.{0}).homology₀Iso (AddCommGrpCat.of ℤ)).hom
          = ((boolSSet.chainComplex (AddCommGrpCat.of ℤ)).liftCycles
              (k := boolSSet.ιChainComplex b) 0 (by simp) (by simp) ≫
              HomologicalComplex.cyclesMap (SSet.chainComplexMap boolToDelta1 (AddCommGrpCat.of ℤ)) 0) ≫
              ((Δ[1] : SSet.{0}).chainComplex (AddCommGrpCat.of ℤ)).homologyπ 0 ≫
              ((Δ[1] : SSet.{0}).homology₀Iso (AddCommGrpCat.of ℤ)).hom := by
            rw [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc, ← Category.assoc]
        _ = ((Δ[1] : SSet.{0}).chainComplex (AddCommGrpCat.of ℤ)).liftCycles
              (k := (Δ[1] : SSet.{0}).ιChainComplex (boolToDelta1.app (Opposite.op ⦋0⦌) b))
              0 (by simp) (by simp) ≫
              ((Δ[1] : SSet.{0}).chainComplex (AddCommGrpCat.of ℤ)).homologyπ 0 ≫
              ((Δ[1] : SSet.{0}).homology₀Iso (AddCommGrpCat.of ℤ)).hom := by
            rw [HomologicalComplex.liftCycles_comp_cyclesMap]
            simp [SSet.ι_chainComplexMap_f]
        _ = Sigma.ι (fun (_ : SSet.π₀ Δ[1]) => AddCommGrpCat.of ℤ)
              (SSet.π₀.mk (boolToDelta1.app (Opposite.op ⦋0⦌) b)) :=
            SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom
              (X := (Δ[1] : SSet.{0})) (R := AddCommGrpCat.of ℤ)
              (boolToDelta1.app (Opposite.op ⦋0⦌) b)
    calc (z₀ ≫ SSet.homologyMap boolToDelta1 (AddCommGrpCat.of ℤ) 0) ≫
            ((Δ[1] : SSet.{0}).homology₀Iso (AddCommGrpCat.of ℤ)).hom
        = z₀ ≫ SSet.homologyMap boolToDelta1 (AddCommGrpCat.of ℤ) 0 ≫
            ((Δ[1] : SSet.{0}).homology₀Iso (AddCommGrpCat.of ℤ)).hom := Category.assoc _ _ _
      _ = Sigma.ι (fun (_ : SSet.π₀ Δ[1]) => AddCommGrpCat.of ℤ)
            (SSet.π₀.mk (boolToDelta1.app (Opposite.op ⦋0⦌) (false : boolSSet _⦋0⦌))) :=
          hpush false
      _ = Sigma.ι (fun (_ : SSet.π₀ Δ[1]) => AddCommGrpCat.of ℤ)
            (SSet.π₀.mk (boolToDelta1.app (Opposite.op ⦋0⦌) (true : boolSSet _⦋0⦌))) := by
          congr 1
          let e : Δ[1] _⦋1⦌ := SSet.stdSimplex.edge 1 0 1 (by decide)
          have h0 : Δ[1].δ (0 : Fin 2) e = SSet.stdSimplex.const 1 1 (Opposite.op ⦋0⦌) := by
            ext i : 1; fin_cases i; rfl
          have h1 : Δ[1].δ (1 : Fin 2) e = SSet.stdSimplex.const 1 0 (Opposite.op ⦋0⦌) := by
            ext i : 1; fin_cases i; rfl
          change SSet.π₀.mk (SSet.stdSimplex.const 1 0 (Opposite.op ⦋0⦌)) =
            SSet.π₀.mk (SSet.stdSimplex.const 1 1 (Opposite.op ⦋0⦌))
          rw [← h0, ← h1]
          exact SSet.π₀.sound (SSet.Edge.mk' e)
      _ = z₁ ≫ SSet.homologyMap boolToDelta1 (AddCommGrpCat.of ℤ) 0 ≫
            ((Δ[1] : SSet.{0}).homology₀Iso (AddCommGrpCat.of ℤ)).hom := (hpush true).symm
      _ = (z₁ ≫ SSet.homologyMap boolToDelta1 (AddCommGrpCat.of ℤ) 0) ≫
            ((Δ[1] : SSet.{0}).homology₀Iso (AddCommGrpCat.of ℤ)).hom := (Category.assoc _ _ _).symm
  have hz_eq : z₀ (1 : ℤ) = z₁ (1 : ℤ) := by
    apply hinj_base
    exact congrArg (fun φ : AddCommGrpCat.of ℤ ⟶ (Δ[1] : SSet.{0}).homology (AddCommGrpCat.of ℤ) 0 =>
      φ (1 : ℤ)) hsame
  -- Distinguish `z₀ (1)` and `z₁ (1)` using a map `π₀ boolSSet → Bool`
  let πBool : SSet.π₀ boolSSet → Bool :=
    SSet.π₀.lift (id : boolSSet _⦋0⦌ → Bool) (fun _ _ e => e.src_eq.symm.trans e.tgt_eq)
  let eval : (∐ (fun (_ : SSet.π₀ boolSSet) => AddCommGrpCat.of ℤ)) ⟶ AddCommGrpCat.of ℤ :=
    Sigma.desc (fun c => if πBool c then 𝟙 (AddCommGrpCat.of ℤ) else 0)
  have hdist := congrArg
    (fun x => ((boolSSet.homology₀Iso (AddCommGrpCat.of ℤ)).hom ≫ eval) x) hz_eq
  have heval : ∀ b : Bool,
      (((boolSSet.chainComplex (AddCommGrpCat.of ℤ)).liftCycles
        (k := boolSSet.ιChainComplex (b : boolSSet _⦋0⦌)) 0 (by simp) (by simp) ≫
        (boolSSet.chainComplex (AddCommGrpCat.of ℤ)).homologyπ 0) ≫
        (boolSSet.homology₀Iso (AddCommGrpCat.of ℤ)).hom ≫ eval) (1 : ℤ) =
      if b = true then (1 : ℤ) else (0 : ℤ) := by
    intro b
    have hcomp : ((boolSSet.chainComplex (AddCommGrpCat.of ℤ)).liftCycles
        (k := boolSSet.ιChainComplex (b : boolSSet _⦋0⦌)) 0 (by simp) (by simp) ≫
        (boolSSet.chainComplex (AddCommGrpCat.of ℤ)).homologyπ 0) ≫
        (boolSSet.homology₀Iso (AddCommGrpCat.of ℤ)).hom ≫ eval =
      if b = true then 𝟙 (AddCommGrpCat.of ℤ) else 0 := by
      rw [Category.assoc]
      rw [SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom_assoc]
      have hd : Sigma.ι (fun (_ : SSet.π₀ boolSSet) => AddCommGrpCat.of ℤ)
            (SSet.π₀.mk (b : boolSSet _⦋0⦌)) ≫ eval =
          if πBool (SSet.π₀.mk (b : boolSSet _⦋0⦌)) = true then 𝟙 (AddCommGrpCat.of ℤ) else 0 :=
        Sigma.ι_desc _ _
      rw [hd]
      have hpb : πBool (SSet.π₀.mk (b : boolSSet _⦋0⦌)) = b := rfl
      rw [hpb]
    rw [hcomp]
    cases b <;> rfl
  change (z₀ ≫ (boolSSet.homology₀Iso (AddCommGrpCat.of ℤ)).hom ≫ eval) (1 : ℤ) =
    (z₁ ≫ (boolSSet.homology₀Iso (AddCommGrpCat.of ℤ)).hom ≫ eval) (1 : ℤ) at hdist
  have h0 : (z₀ ≫ (boolSSet.homology₀Iso (AddCommGrpCat.of ℤ)).hom ≫ eval) (1 : ℤ) = 0 :=
    heval false
  have h1 : (z₁ ≫ (boolSSet.homology₀Iso (AddCommGrpCat.of ℤ)).hom ≫ eval) (1 : ℤ) = 1 :=
    heval true
  rw [h0, h1] at hdist
  norm_num at hdist

end OMA.S_mo_301915.Proof

theorem OMA.solution : type_of% @OMA.S_mo_301915.main :=
  ⟨OMA.S_mo_301915.Proof.not_surjective_claim, OMA.S_mo_301915.Proof.not_injective_claim⟩

