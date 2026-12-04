import OMAStatements.S_mo_248753

/-!
Disproof of `OMA.S_mo_248753.main`.

We construct a small triangulated category `D = K^b(Rep_{F_2}(K_2))` (the bounded homotopy
category of finite-dimensional representations of the Kronecker quiver `0 ⇉ 1` over `F_2`),
whose Hom-sets `X ⟶ Y` are all finite. We define a triangulated subcategory `P` as the
kernel of the totalization functor `Tot : D ⥤ K(Mod F_2[t])` sending `(X₀ ⇉[f, g] X₁)` to
`Cone(t • f - g : F_2[t] ⊗ X₀ ⟶ F_2[t] ⊗ X₁)`. In the Verdier quotient `P.trW.Localization`,
the endomorphism monoid of `S₁ = (0 ⇉ F_2)` contains infinitely many distinct powers `τ^k`
(mapping to `t^k • 𝟙` in `K(Mod F_2[t])`), whereas every Hom-set of any congruence quotient
`CategoryTheory.Quotient r` of `D` is finite. Hence no equivalence
`CategoryTheory.Quotient r ≌ P.trW.Localization` can exist.
-/

namespace OMA.P_mo_248753

open CategoryTheory Pretriangulated Limits ZeroObject

/-! ### 1. Category of finite-dimensional `ZMod 2`-vector spaces in `Type 0` -/

structure FinF2 : Type where
  dim : ℕ

structure FinF2Hom (X Y : FinF2) : Type where
  mat : Matrix (Fin Y.dim) (Fin X.dim) (ZMod 2)

lemma FinF2Hom.ext {X Y : FinF2} {f g : FinF2Hom X Y} (h : f.mat = g.mat) : f = g := by
  cases f; cases g; cases h; rfl

instance : CategoryStruct.{0, 0} FinF2 where
  Hom := FinF2Hom
  id X := ⟨(1 : Matrix (Fin X.dim) (Fin X.dim) (ZMod 2))⟩
  comp f g := ⟨g.mat * f.mat⟩

lemma finF2_hom_ext {X Y : FinF2} {f g : X ⟶ Y} (h : f.mat = g.mat) : f = g :=
  FinF2Hom.ext h

instance : Category.{0, 0} FinF2 where
  id_comp f := by apply FinF2Hom.ext; exact Matrix.mul_one f.mat
  comp_id f := by apply FinF2Hom.ext; exact Matrix.one_mul f.mat
  assoc f g h := by apply FinF2Hom.ext; exact (Matrix.mul_assoc h.mat g.mat f.mat).symm

instance (X Y : FinF2) : Add (X ⟶ Y) := ⟨fun f g => ⟨f.mat + g.mat⟩⟩
instance (X Y : FinF2) : Zero (X ⟶ Y) := ⟨⟨0⟩⟩
instance (X Y : FinF2) : Neg (X ⟶ Y) := ⟨fun f => ⟨-f.mat⟩⟩
instance (X Y : FinF2) : Sub (X ⟶ Y) := ⟨fun f g => ⟨f.mat - g.mat⟩⟩
instance (X Y : FinF2) : SMul ℕ (X ⟶ Y) := ⟨fun n f => ⟨n • f.mat⟩⟩
instance (X Y : FinF2) : SMul ℤ (X ⟶ Y) := ⟨fun n f => ⟨n • f.mat⟩⟩

instance (X Y : FinF2) : AddCommGroup (X ⟶ Y) where
  add_assoc a b c := by apply FinF2Hom.ext; exact add_assoc a.mat b.mat c.mat
  zero_add a := by apply FinF2Hom.ext; exact zero_add a.mat
  add_zero a := by apply FinF2Hom.ext; exact add_zero a.mat
  nsmul := (· • ·)
  nsmul_zero a := by apply FinF2Hom.ext; exact zero_smul ℕ a.mat
  nsmul_succ n a := by apply FinF2Hom.ext; exact succ_nsmul a.mat n
  neg_add_cancel a := by apply FinF2Hom.ext; exact neg_add_cancel a.mat
  zsmul := (· • ·)
  zsmul_zero' a := by apply FinF2Hom.ext; exact zero_smul ℤ a.mat
  zsmul_succ' n a := by
    apply FinF2Hom.ext
    exact (inferInstance : AddCommGroup (Matrix (Fin Y.dim) (Fin X.dim) (ZMod 2))).zsmul_succ' n a.mat
  zsmul_neg' n a := by
    apply FinF2Hom.ext
    exact (inferInstance : AddCommGroup (Matrix (Fin Y.dim) (Fin X.dim) (ZMod 2))).zsmul_neg' n a.mat
  add_comm a b := by apply FinF2Hom.ext; exact add_comm a.mat b.mat
  sub_eq_add_neg a b := by apply FinF2Hom.ext; exact sub_eq_add_neg a.mat b.mat

instance (X Y : FinF2) : Finite (X ⟶ Y) :=
  Finite.of_injective FinF2Hom.mat fun _ _ h => FinF2Hom.ext h

instance : Preadditive FinF2 where
  homGroup X Y := inferInstance
  add_comp _ _ _ f g h := by apply FinF2Hom.ext; exact Matrix.mul_add h.mat f.mat g.mat
  comp_add _ _ _ f g h := by apply FinF2Hom.ext; exact Matrix.add_mul g.mat h.mat f.mat

lemma finF2_isZero_zero : Limits.IsZero (⟨0⟩ : FinF2) :=
  { unique_to := fun Y =>
      ⟨{ default := 0, uniq := fun f => by apply FinF2Hom.ext; funext i j; exact Fin.elim0 j }⟩
    unique_from := fun X =>
      ⟨{ default := 0, uniq := fun f => by apply FinF2Hom.ext; funext i; exact Fin.elim0 i }⟩ }

instance : Limits.HasZeroObject FinF2 :=
  ⟨⟨0⟩, finF2_isZero_zero⟩

noncomputable def finF2Bicone (X Y : FinF2) : Limits.BinaryBicone X Y where
  pt := ⟨X.dim + Y.dim⟩
  fst := ⟨Matrix.of fun i j => if j.val = i.val then 1 else 0⟩
  snd := ⟨Matrix.of fun i j => if X.dim + i.val = j.val then 1 else 0⟩
  inl := ⟨Matrix.of fun i j => if i.val = j.val then 1 else 0⟩
  inr := ⟨Matrix.of fun i j => if i.val = X.dim + j.val then 1 else 0⟩
  inl_fst := by
    apply FinF2Hom.ext; funext i j
    dsimp only [CategoryStruct.comp, CategoryStruct.id]
    change (Matrix.of (fun (i : Fin X.dim) (j : Fin (X.dim + Y.dim)) => if j.val = i.val then (1 : ZMod 2) else 0) *
      Matrix.of (fun (i : Fin (X.dim + Y.dim)) (j : Fin X.dim) => if i.val = j.val then (1 : ZMod 2) else 0)) i j =
      (1 : Matrix (Fin X.dim) (Fin X.dim) (ZMod 2)) i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
    · simp only [Fin.ext_iff]
      split_ifs <;> simp_all
    · intro k _ hk
      have hne : k.val ≠ j.val := fun h => hk (Fin.ext h)
      simp [hne]
    · intro h; exfalso; exact h (Finset.mem_univ _)
  inl_snd := by
    apply FinF2Hom.ext; funext i j
    dsimp only [CategoryStruct.comp]
    change (Matrix.of (fun (i : Fin Y.dim) (j : Fin (X.dim + Y.dim)) => if X.dim + i.val = j.val then (1 : ZMod 2) else 0) *
      Matrix.of (fun (i : Fin (X.dim + Y.dim)) (j : Fin X.dim) => if i.val = j.val then (1 : ZMod 2) else 0)) i j = 0
    simp only [Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs <;> [omega; simp; simp; simp]
  inr_fst := by
    apply FinF2Hom.ext; funext i j
    dsimp only [CategoryStruct.comp]
    change (Matrix.of (fun (i : Fin X.dim) (j : Fin (X.dim + Y.dim)) => if j.val = i.val then (1 : ZMod 2) else 0) *
      Matrix.of (fun (i : Fin (X.dim + Y.dim)) (j : Fin Y.dim) => if i.val = X.dim + j.val then (1 : ZMod 2) else 0)) i j = 0
    simp only [Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs <;> [omega; simp; simp; simp]
  inr_snd := by
    apply FinF2Hom.ext; funext i j
    dsimp only [CategoryStruct.comp, CategoryStruct.id]
    change (Matrix.of (fun (i : Fin Y.dim) (j : Fin (X.dim + Y.dim)) => if X.dim + i.val = j.val then (1 : ZMod 2) else 0) *
      Matrix.of (fun (i : Fin (X.dim + Y.dim)) (j : Fin Y.dim) => if i.val = X.dim + j.val then (1 : ZMod 2) else 0)) i j =
      (1 : Matrix (Fin Y.dim) (Fin Y.dim) (ZMod 2)) i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single ⟨X.dim + j.val, by omega⟩]
    · simp only [Fin.ext_iff]
      split_ifs <;> simp_all
    · intro k _ hk
      have hne : k.val ≠ X.dim + j.val := fun h => hk (Fin.ext h)
      simp [hne]
    · intro h; exfalso; exact h (Finset.mem_univ _)

lemma finF2Bicone_total (X Y : FinF2) :
    (finF2Bicone X Y).fst ≫ (finF2Bicone X Y).inl +
      (finF2Bicone X Y).snd ≫ (finF2Bicone X Y).inr = 𝟙 (finF2Bicone X Y).pt := by
  apply FinF2Hom.ext; funext i j
  dsimp only [finF2Bicone, CategoryStruct.comp, CategoryStruct.id]
  change (∑ x : Fin X.dim, (if i.val = x.val then (1 : ZMod 2) else 0) *
      (if j.val = x.val then 1 else 0)) +
    (∑ x : Fin Y.dim, (if i.val = X.dim + x.val then (1 : ZMod 2) else 0) *
      (if X.dim + x.val = j.val then 1 else 0)) =
    if i = j then 1 else 0
  by_cases hi : i.val < X.dim
  · have hs1 : ∑ x : Fin X.dim, (if i.val = x.val then (1 : ZMod 2) else 0) *
        (if j.val = x.val then 1 else 0) = if i.val = j.val then 1 else 0 := by
      rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · simp only [Fin.val_mk, ite_true, one_mul]
        by_cases hij : i.val = j.val <;> simp [hij, eq_comm]
      · intro k _ hk
        have hne : i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
        simp [hne]
      · intro h; exfalso; exact h (Finset.mem_univ _)
    have hs2 : ∑ x : Fin Y.dim, (if i.val = X.dim + x.val then (1 : ZMod 2) else 0) *
        (if X.dim + x.val = j.val then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp
    rw [hs1, hs2, add_zero]
    by_cases h1 : i.val = j.val
    · rw [if_pos h1, if_pos (Fin.ext h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (congrArg Fin.val h))]
  · have hi_lt : i.val < X.dim + Y.dim := i.isLt
    have hs1 : ∑ x : Fin X.dim, (if i.val = x.val then (1 : ZMod 2) else 0) *
        (if j.val = x.val then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hlt := k.isLt
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp
    have hs2 : ∑ x : Fin Y.dim, (if i.val = X.dim + x.val then (1 : ZMod 2) else 0) *
        (if X.dim + x.val = j.val then 1 else 0) = if i.val = j.val then 1 else 0 := by
      rw [Finset.sum_eq_single ⟨i.val - X.dim, by omega⟩]
      · have hx : X.dim + (⟨i.val - X.dim, by omega⟩ : Fin Y.dim).val = i.val := by
          simp only [Fin.val_mk]; omega
        rw [if_pos hx.symm, one_mul, hx]
      · intro k _ hk
        have hne : i.val ≠ X.dim + k.val := fun h => hk (Fin.ext (by simp only [Fin.val_mk]; omega))
        simp [hne]
      · intro h; exfalso; exact h (Finset.mem_univ _)
    rw [hs1, hs2, zero_add]
    by_cases h1 : i.val = j.val
    · rw [if_pos h1, if_pos (Fin.ext h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (congrArg Fin.val h))]

instance : Limits.HasBinaryBiproducts FinF2 where
  has_binary_biproduct X Y :=
    ⟨⟨finF2Bicone X Y,
      { isLimit :=
          { lift := fun s =>
              let f1 : s.pt ⟶ X := s.π.app ⟨.left⟩
              let f2 : s.pt ⟶ Y := s.π.app ⟨.right⟩
              f1 ≫ (finF2Bicone X Y).inl + f2 ≫ (finF2Bicone X Y).inr
            fac := fun s j => by
              rcases j with ⟨_ | _⟩
              · erw [Preadditive.add_comp, Category.assoc, Category.assoc,
                  (finF2Bicone X Y).inl_fst, (finF2Bicone X Y).inr_fst,
                  Category.comp_id, Limits.comp_zero, add_zero]
              · erw [Preadditive.add_comp, Category.assoc, Category.assoc,
                  (finF2Bicone X Y).inl_snd, (finF2Bicone X Y).inr_snd,
                  Category.comp_id, Limits.comp_zero, zero_add]
            uniq := fun s m hm => by
              have hl : m ≫ (finF2Bicone X Y).fst = s.π.app ⟨.left⟩ := hm ⟨.left⟩
              have hr : m ≫ (finF2Bicone X Y).snd = s.π.app ⟨.right⟩ := hm ⟨.right⟩
              let f1 : s.pt ⟶ X := s.π.app ⟨.left⟩
              let f2 : s.pt ⟶ Y := s.π.app ⟨.right⟩
              have htot : (finF2Bicone X Y).fst ≫ (finF2Bicone X Y).inl +
                  (finF2Bicone X Y).snd ≫ (finF2Bicone X Y).inr = 𝟙 (finF2Bicone X Y).toCone.pt :=
                finF2Bicone_total X Y
              dsimp only
              change m = f1 ≫ (finF2Bicone X Y).inl + f2 ≫ (finF2Bicone X Y).inr
              rw [← Category.comp_id m, ← htot]
              erw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hl, hr]
              rfl }
        isColimit :=
          { desc := fun s =>
              let g1 : X ⟶ s.pt := s.ι.app ⟨.left⟩
              let g2 : Y ⟶ s.pt := s.ι.app ⟨.right⟩
              (finF2Bicone X Y).fst ≫ g1 + (finF2Bicone X Y).snd ≫ g2
            fac := fun s j => by
              rcases j with ⟨_ | _⟩
              · erw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
                  (finF2Bicone X Y).inl_fst, (finF2Bicone X Y).inl_snd,
                  Category.id_comp, Limits.zero_comp, add_zero]
              · erw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
                  (finF2Bicone X Y).inr_fst, (finF2Bicone X Y).inr_snd,
                  Category.id_comp, Limits.zero_comp, zero_add]
            uniq := fun s m hm => by
              have hl : (finF2Bicone X Y).inl ≫ m = s.ι.app ⟨.left⟩ := hm ⟨.left⟩
              have hr : (finF2Bicone X Y).inr ≫ m = s.ι.app ⟨.right⟩ := hm ⟨.right⟩
              let g1 : X ⟶ s.pt := s.ι.app ⟨.left⟩
              let g2 : Y ⟶ s.pt := s.ι.app ⟨.right⟩
              have htot : (finF2Bicone X Y).fst ≫ (finF2Bicone X Y).inl +
                  (finF2Bicone X Y).snd ≫ (finF2Bicone X Y).inr = 𝟙 (finF2Bicone X Y).toCocone.pt :=
                finF2Bicone_total X Y
              dsimp only
              change m = (finF2Bicone X Y).fst ≫ g1 + (finF2Bicone X Y).snd ≫ g2
              rw [← Category.id_comp m, ← htot]
              erw [Preadditive.add_comp, Category.assoc, Category.assoc, hl, hr]
              rfl } }⟩⟩

/-! ### 2. Kronecker representations `V` and bounded homotopy category `D = K^b(V)` -/

abbrev V : Type := Limits.WalkingParallelPair ⥤ FinF2

instance (X Y : V) : Finite (X ⟶ Y) := by
  let emb : (X ⟶ Y) →
      (X.obj .zero ⟶ Y.obj .zero) × (X.obj .one ⟶ Y.obj .one) :=
    fun f => (f.app .zero, f.app .one)
  refine Finite.of_injective emb ?_
  intro f g h
  apply NatTrans.ext
  funext j
  rcases j with _ | _
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

abbrev K : Type := HomotopyCategory V (ComplexShape.up ℤ)

noncomputable def B : ObjectProperty K :=
  fun X => ∃ (a b : ℤ) (Y : CochainComplex V ℤ),
    Nonempty (X ≅ (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj Y) ∧
    ∀ n : ℤ, (n < a ∨ b < n) → Limits.IsZero (Y.X n)

noncomputable def zeroComplex : CochainComplex V ℤ where
  X _ := 0
  d _ _ := 0

lemma zeroComplex_isZero : Limits.IsZero ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj zeroComplex) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  have hid : (𝟙 zeroComplex : zeroComplex ⟶ zeroComplex) = 0 := by
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    exact (Limits.isZero_zero V).eq_of_src _ _
  rw [← (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map_id, hid, Functor.map_zero]

lemma B_containsZero : B.ContainsZero := by
  refine ⟨(HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj zeroComplex,
    zeroComplex_isZero, 0, -1, zeroComplex, ⟨Iso.refl _⟩, fun n _ => ?_⟩
  exact Limits.isZero_zero V

lemma B_isStableUnderShift : B.IsStableUnderShift ℤ := by
  constructor
  intro k
  constructor
  intro X hX
  rcases hX with ⟨a, b, Y, ⟨e⟩, hab⟩
  refine ⟨a - k, b - k, Y⟦k⟧,
    ⟨(shiftFunctor K k).mapIso e ≪≫
      ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).commShiftIso k).symm.app Y⟩,
    fun n hn => ?_⟩
  exact hab (n + k) (by omega)

lemma pretriangulated_isIso_of_isZero₃ {C : Type*} [Category C] [Limits.HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {T : Triangle C} (hT : T ∈ distinguishedTriangles)
    (hZ : Limits.IsZero T.obj₃) : IsIso T.mor₁ := by
  have hTrot : T.rotate ∈ distinguishedTriangles :=
    (Pretriangulated.rotate_distinguished_triangle T).mp hT
  have hCrot : (contractibleTriangle T.obj₂).rotate ∈ distinguishedTriangles :=
    (Pretriangulated.rotate_distinguished_triangle _).mp
      (Pretriangulated.contractible_distinguished T.obj₂)
  let hmor : T.rotate.obj₂ ⟶ (contractibleTriangle T.obj₂).rotate.obj₂ := 0
  have hcomm1 : T.rotate.mor₁ ≫ hmor =
      𝟙 T.rotate.obj₁ ≫ (contractibleTriangle T.obj₂).rotate.mor₁ := by
    change T.mor₂ ≫ (0 : T.obj₃ ⟶ 0) = 𝟙 T.obj₂ ≫ (0 : T.obj₂ ⟶ 0)
    simp
  obtain ⟨c, hc2, hc3⟩ := Pretriangulated.complete_distinguished_triangle_morphism
    T.rotate (contractibleTriangle T.obj₂).rotate hTrot hCrot (𝟙 T.rotate.obj₁) hmor hcomm1
  have hc2_zero : IsZero ((contractibleTriangle T.obj₂).rotate.obj₂) := by
    change IsZero (0 : C)
    exact Limits.isZero_zero C
  have h0iso : IsIso hmor :=
    Limits.IsZero.isIso hZ hc2_zero hmor
  have hc_iso : IsIso c := Pretriangulated.isIso₃_of_isIso₁₂
    ({ hom₁ := 𝟙 T.rotate.obj₁, hom₂ := hmor, hom₃ := c
       comm₁ := hcomm1, comm₂ := hc2, comm₃ := hc3 } :
      T.rotate ⟶ (contractibleTriangle T.obj₂).rotate)
    hTrot hCrot (inferInstance : IsIso (𝟙 T.rotate.obj₁)) h0iso
  have hceq : c = (shiftFunctor C (1 : ℤ)).map T.mor₁ := by
    have hc3' : (-(shiftFunctor C (1 : ℤ)).map T.mor₁) ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 T.obj₂) =
        c ≫ (-(shiftFunctor C (1 : ℤ)).map (𝟙 T.obj₂)) := hc3
    rw [(shiftFunctor C (1 : ℤ)).map_id, Preadditive.neg_comp, Category.comp_id] at hc3'
    erw [Preadditive.comp_neg, Category.comp_id] at hc3'
    exact (neg_inj.mp hc3').symm
  haveI : IsIso ((shiftFunctor C (1 : ℤ)).map T.mor₁) := by
    rw [← hceq]; exact hc_iso
  exact isIso_of_reflects_iso T.mor₁ (shiftFunctor C (1 : ℤ))

lemma mappingCone_isZero_at {C : Type*} [Category C] [Preadditive C]
    [Limits.HasBinaryBiproducts C] {F G : CochainComplex C ℤ} (φ : F ⟶ G) (n : ℤ)
    (hF : Limits.IsZero (F.X (n + 1))) (hG : Limits.IsZero (G.X n)) :
    Limits.IsZero ((CochainComplex.mappingCone φ).X n) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine CochainComplex.mappingCone.ext_from φ (n + 1) n rfl ?_ ?_
  · rw [Limits.comp_zero]; exact hF.eq_of_src _ _
  · rw [Limits.comp_zero]; exact hG.eq_of_src _ _

lemma B_isTriangulatedClosed₂ : B.IsTriangulatedClosed₂ := by
  constructor
  intro T hT h1 h3
  rcases h1 with ⟨a1, b1, Y1, ⟨e1⟩, hab1⟩
  rcases h3 with ⟨a3, b3, Y3, ⟨e3⟩, hab3⟩
  have hT_inv : T.invRotate ∈ Pretriangulated.distinguishedTriangles := by
    rw [Pretriangulated.rotate_distinguished_triangle]
    exact Pretriangulated.isomorphic_distinguished T hT T.invRotate.rotate
      ((Pretriangulated.triangleRotation K).counitIso.app T)
  let e3s : T.obj₃⟦(-1 : ℤ)⟧ ≅ (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj (Y3⟦(-1 : ℤ)⟧) :=
    (shiftFunctor K (-1 : ℤ)).mapIso e3 ≪≫
      ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).commShiftIso (-1 : ℤ)).symm.app Y3
  let u : (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj (Y3⟦(-1 : ℤ)⟧) ⟶
      (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj Y1 :=
    e3s.inv ≫ T.invRotate.mor₁ ≫ e1.hom
  obtain ⟨φ, hφ⟩ := (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map_surjective u
  let Tcone := CochainComplex.mappingCone.triangleh φ
  have hTcone : Tcone ∈ Pretriangulated.distinguishedTriangles :=
    ⟨_, _, φ, ⟨Iso.refl _⟩⟩
  have hcomm1 : T.invRotate.mor₁ ≫ e1.hom = e3s.hom ≫ Tcone.mor₁ := by
    change T.invRotate.mor₁ ≫ e1.hom = e3s.hom ≫ (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map φ
    rw [hφ]
    dsimp [u]
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rfl
  obtain ⟨c, hc2, hc3⟩ := Pretriangulated.complete_distinguished_triangle_morphism
    T.invRotate Tcone hT_inv hTcone e3s.hom e1.hom hcomm1
  have hc_iso : IsIso c := Pretriangulated.isIso₃_of_isIso₁₂
    ({ hom₁ := e3s.hom, hom₂ := e1.hom, hom₃ := c, comm₁ := hcomm1, comm₂ := hc2, comm₃ := hc3 } :
      T.invRotate ⟶ Tcone)
    hT_inv hTcone (Iso.isIso_hom e3s) (Iso.isIso_hom e1)
  refine ⟨Tcone.obj₃, ⟨min (a3 + 1 - 1) a1, max (b3 + 1 - 1) b1,
      CochainComplex.mappingCone φ, ⟨Iso.refl _⟩, fun n hn => ?_⟩,
    ⟨@asIso _ _ _ _ c hc_iso⟩⟩
  have h3s : Limits.IsZero ((Y3⟦(-1 : ℤ)⟧).X (n + 1)) :=
    hab3 ((n + 1) + (-1 : ℤ)) (by omega)
  have h1s : Limits.IsZero (Y1.X n) := hab1 n (by omega)
  exact mappingCone_isZero_at φ n h3s h1s

noncomputable instance : B.IsTriangulated :=
  ObjectProperty.IsTriangulated.mk
    (toContainsZero := B_containsZero)
    (toIsStableUnderShift := B_isStableUnderShift)
    (toIsTriangulatedClosed₂ := B_isTriangulatedClosed₂)

abbrev D : Type := B.FullSubcategory

instance (X Y : D) : Finite (X ⟶ Y) := by
  rcases X.property with ⟨a, b, YX, ⟨eX⟩, hab⟩
  rcases Y.property with ⟨_, _, YY, ⟨eY⟩, _⟩
  let emb : (YX ⟶ YY) → ∀ n : Finset.Icc a b, (YX.X n.1 ⟶ YY.X n.1) :=
    fun f n => f.f n.1
  have hinj : Function.Injective emb := by
    intro f g hfg
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    apply NatTrans.ext
    funext j
    by_cases hn : a ≤ n ∧ n ≤ b
    · exact congrArg (fun α => α.app j) (congrFun hfg ⟨n, Finset.mem_Icc.mpr hn⟩)
    · have hz : Limits.IsZero (YX.X n) := hab n (by omega)
      exact congrArg (fun α => α.app j) (hz.eq_of_src (f.f n) (g.f n))
  have : Finite (YX ⟶ YY) := Finite.of_injective emb hinj
  let qmap : (YX ⟶ YY) →
      ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj YX ⟶
        (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj YY) :=
    (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map
  have hsurj : Function.Surjective qmap :=
    (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map_surjective
  have hfinQ : Finite ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj YX ⟶
      (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj YY) :=
    Finite.of_surjective qmap hsurj
  have hfinK : Finite (X.obj ⟶ Y.obj) :=
    Finite.of_equiv
      ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj YX ⟶
        (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj YY)
      { toFun := fun g => eX.hom ≫ g ≫ eY.inv
        invFun := fun g => eX.inv ≫ g ≫ eY.hom
        left_inv := fun g => by simp
        right_inv := fun g => by simp }
  exact Finite.of_equiv (X.obj ⟶ Y.obj)
    { toFun := fun f => ⟨f⟩
      invFun := fun f => f.hom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### 3. Base change and Totalization functor to `K(Mod F_2[t])` -/

abbrev R : Type := Polynomial (ZMod 2)
abbrev ModR : Type 1 := ModuleCat.{0} R

noncomputable def baseChange : FinF2 ⥤ ModR where
  obj X := ModuleCat.of R (Fin X.dim → R)
  map {X Y} A := ModuleCat.ofHom ((A.mat.map (algebraMap (ZMod 2) R)).mulVecLin)
  map_id X := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => ?_)
    change ((1 : Matrix (Fin X.dim) (Fin X.dim) (ZMod 2)).map (algebraMap (ZMod 2) R)).mulVec v i = v i
    simp [Matrix.map_one]
  map_comp {X Y Z} A B := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => ?_)
    change ((B.mat * A.mat).map (algebraMap (ZMod 2) R)).mulVec v i =
      (B.mat.map (algebraMap (ZMod 2) R)).mulVec ((A.mat.map (algebraMap (ZMod 2) R)).mulVec v) i
    simp [Matrix.map_mul, Matrix.mulVec_mulVec]

instance : baseChange.Additive where
  map_add {X Y A B} := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => ?_)
    change ((A.mat + B.mat).map (algebraMap (ZMod 2) R)).mulVec v i =
      (A.mat.map (algebraMap (ZMod 2) R)).mulVec v i +
        (B.mat.map (algebraMap (ZMod 2) R)).mulVec v i
    rw [Matrix.map_add]
    · erw [Matrix.add_mulVec, Pi.add_apply]
    · exact map_add _

noncomputable abbrev evalZeroMod : CochainComplex V ℤ ⥤ CochainComplex ModR ℤ :=
  (((evaluation Limits.WalkingParallelPair FinF2).obj .zero) ⋙ baseChange).mapHomologicalComplex _

noncomputable abbrev evalOneMod : CochainComplex V ℤ ⥤ CochainComplex ModR ℤ :=
  (((evaluation Limits.WalkingParallelPair FinF2).obj .one) ⋙ baseChange).mapHomologicalComplex _

noncomputable def evalLeftNat : evalZeroMod ⟶ evalOneMod where
  app X :=
    { f := fun n => baseChange.map ((X.X n).map .left)
      comm' := fun i j _ => by
        dsimp [evalZeroMod, evalOneMod]
        rw [Functor.mapHomologicalComplex_obj_d, Functor.mapHomologicalComplex_obj_d]
        dsimp
        erw [← baseChange.map_comp, ← baseChange.map_comp]
        exact congrArg baseChange.map ((X.d i j).naturality .left) }
  naturality X Y f := by
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    dsimp [evalZeroMod, evalOneMod]
    rw [Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_map_f]
    dsimp
    erw [← baseChange.map_comp, ← baseChange.map_comp]
    exact congrArg baseChange.map ((f.f n).naturality .left).symm

noncomputable def evalRightNat : evalZeroMod ⟶ evalOneMod where
  app X :=
    { f := fun n => baseChange.map ((X.X n).map .right)
      comm' := fun i j _ => by
        dsimp [evalZeroMod, evalOneMod]
        rw [Functor.mapHomologicalComplex_obj_d, Functor.mapHomologicalComplex_obj_d]
        dsimp
        erw [← baseChange.map_comp, ← baseChange.map_comp]
        exact congrArg baseChange.map ((X.d i j).naturality .right) }
  naturality X Y f := by
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    dsimp [evalZeroMod, evalOneMod]
    rw [Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_map_f]
    dsimp
    erw [← baseChange.map_comp, ← baseChange.map_comp]
    exact congrArg baseChange.map ((f.f n).naturality .right).symm

noncomputable def totDiff (X : CochainComplex V ℤ) : evalZeroMod.obj X ⟶ evalOneMod.obj X :=
  (Polynomial.X : R) • evalLeftNat.app X - evalRightNat.app X

lemma totDiff_naturality {X Y : CochainComplex V ℤ} (f : X ⟶ Y) :
    totDiff X ≫ evalOneMod.map f = evalZeroMod.map f ≫ totDiff Y := by
  dsimp [totDiff]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
    evalLeftNat.naturality, evalRightNat.naturality]

noncomputable abbrev totConeObj (X : CochainComplex V ℤ) : CochainComplex ModR ℤ :=
  CochainComplex.mappingCone (totDiff X)

noncomputable def totConeMap {X Y : CochainComplex V ℤ} (f : X ⟶ Y) :
    totConeObj X ⟶ totConeObj Y :=
  CochainComplex.mappingCone.map (totDiff X) (totDiff Y) (evalZeroMod.map f) (evalOneMod.map f)
    (totDiff_naturality f)

lemma totConeMap_inl_v {X Y : CochainComplex V ℤ} (f : X ⟶ Y) (i j : ℤ) (hij : i + -1 = j) :
    (CochainComplex.mappingCone.inl (totDiff X)).v i j hij ≫ (totConeMap f).f j =
      (evalZeroMod.map f).f i ≫ (CochainComplex.mappingCone.inl (totDiff Y)).v i j hij := by
  dsimp only [totConeMap, CochainComplex.mappingCone.map]
  rw [CochainComplex.mappingCone.desc_f _ _ _ _ j i (by omega)]
  rw [Preadditive.comp_add, ← Category.assoc ((CochainComplex.mappingCone.inl (totDiff X)).v i j hij),
    ← Category.assoc ((CochainComplex.mappingCone.inl (totDiff X)).v i j hij)]
  rw [CochainComplex.mappingCone.inl_v_fst_v, Category.id_comp,
    CochainComplex.mappingCone.inl_v_snd_v, Limits.zero_comp, add_zero]
  erw [CochainComplex.HomComplex.Cochain.comp_v _ _ rfl i i j (add_zero i) hij,
    CochainComplex.HomComplex.Cochain.ofHom_v]

lemma totConeMap_inr_f {X Y : CochainComplex V ℤ} (f : X ⟶ Y) (n : ℤ) :
    (CochainComplex.mappingCone.inr (totDiff X)).f n ≫ (totConeMap f).f n =
      (evalOneMod.map f).f n ≫ (CochainComplex.mappingCone.inr (totDiff Y)).f n := by
  dsimp only [totConeMap, CochainComplex.mappingCone.map]
  rw [CochainComplex.mappingCone.desc_f _ _ _ _ n (n + 1) rfl]
  rw [Preadditive.comp_add, ← Category.assoc ((CochainComplex.mappingCone.inr (totDiff X)).f n),
    ← Category.assoc ((CochainComplex.mappingCone.inr (totDiff X)).f n)]
  rw [CochainComplex.mappingCone.inr_f_fst_v, Limits.zero_comp,
    CochainComplex.mappingCone.inr_f_snd_v, Category.id_comp, zero_add]
  rfl

lemma totCone_homotopy {X Y : CochainComplex V ℤ} {f g : X ⟶ Y} (h : Homotopy f g) :
    Nonempty (Homotopy (totConeMap f) (totConeMap g)) := by
  let h0 : Homotopy (evalZeroMod.map f) (evalZeroMod.map g) :=
    (((evaluation Limits.WalkingParallelPair FinF2).obj .zero) ⋙
      baseChange).mapHomotopy h
  let h1 : Homotopy (evalOneMod.map f) (evalOneMod.map g) :=
    (((evaluation Limits.WalkingParallelPair FinF2).obj .one) ⋙
      baseChange).mapHomotopy h
  have hcomm : ∀ i j : ℤ,
      (totDiff X).f i ≫ h1.hom i j = h0.hom i j ≫ (totDiff Y).f j := by
    intro i j
    dsimp [totDiff, h0, h1, evalZeroMod, evalOneMod, Functor.mapHomotopy, evalLeftNat, evalRightNat]
    erw [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul]
    congr 1
    · congr 1
      erw [← baseChange.map_comp, ← baseChange.map_comp]
      exact congrArg baseChange.map ((h.hom i j).naturality .left)
    · erw [← baseChange.map_comp, ← baseChange.map_comp]
      exact congrArg baseChange.map ((h.hom i j).naturality .right)
  let hom : ∀ i j : ℤ, (totConeObj X).X i ⟶ (totConeObj Y).X j := fun i j =>
    if j + 1 = i then
      - ((CochainComplex.mappingCone.fst (totDiff X)).1.v i (i + 1) rfl ≫
          h0.hom (i + 1) (j + 1) ≫
          (CochainComplex.mappingCone.inl (totDiff Y)).v (j + 1) j (by omega)) +
        ((CochainComplex.mappingCone.snd (totDiff X)).v i i (add_zero i) ≫
          h1.hom i j ≫
          (CochainComplex.mappingCone.inr (totDiff Y)).f j)
    else 0
  refine ⟨{ hom := hom, zero := fun i j hij => ?_, comm := fun i => ?_ }⟩
  · change ¬ (j + 1 = i) at hij
    dsimp [hom]
    rw [if_neg hij]
  · have hinl : ∀ a b c : ℤ, (hab : b + 1 = a) → (hc : c + 1 = b) →
        (CochainComplex.mappingCone.inl (totDiff X)).v a b (by omega) ≫ hom b c =
          - (h0.hom a b ≫ (CochainComplex.mappingCone.inl (totDiff Y)).v b c (by omega)) := by
      intro a b c hab hc
      subst hab; subst hc
      dsimp [hom]
      rw [if_pos rfl]
      simp only [Preadditive.comp_add, Preadditive.comp_neg]
      rw [← Category.assoc ((CochainComplex.mappingCone.inl (totDiff X)).v (c + 1 + 1) (c + 1) (by omega)),
        CochainComplex.mappingCone.inl_v_fst_v, Category.id_comp,
        ← Category.assoc ((CochainComplex.mappingCone.inl (totDiff X)).v (c + 1 + 1) (c + 1) (by omega)),
        CochainComplex.mappingCone.inl_v_snd_v, Limits.zero_comp, add_zero]
    have hinr : ∀ a b : ℤ, (hab : b + 1 = a) →
        (CochainComplex.mappingCone.inr (totDiff X)).f a ≫ hom a b =
          h1.hom a b ≫ (CochainComplex.mappingCone.inr (totDiff Y)).f b := by
      intro a b hab
      subst hab
      dsimp [hom]
      rw [if_pos (by omega)]
      simp only [Preadditive.comp_add, Preadditive.comp_neg]
      rw [← Category.assoc ((CochainComplex.mappingCone.inr (totDiff X)).f (b + 1)),
        CochainComplex.mappingCone.inr_f_fst_v, Limits.zero_comp, neg_zero, zero_add,
        ← Category.assoc ((CochainComplex.mappingCone.inr (totDiff X)).f (b + 1)),
        CochainComplex.mappingCone.inr_f_snd_v, Category.id_comp]
    refine CochainComplex.mappingCone.ext_from (totDiff X) (i + 1) i rfl ?_ ?_
    · rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from by simp [ComplexShape.up_Rel])]
      simp only [Preadditive.comp_add]
      rw [← Category.assoc _ ((totConeObj X).d i (i + 1)) (hom (i + 1) i),
        CochainComplex.mappingCone.inl_v_d (totDiff X) (i + 1) i (i + 2) (by omega) (by omega),
        Preadditive.sub_comp, Category.assoc, hinr (i + 1) i rfl,
        Category.assoc ((evalZeroMod.obj X).d (i + 1) (i + 2)),
        hinl (i + 2) (i + 1) i (by omega) rfl,
        ← Category.assoc _ (hom i (i - 1)) ((totConeObj Y).d (i - 1) i),
        hinl (i + 1) i (i - 1) rfl (by omega),
        Preadditive.neg_comp, Category.assoc (h0.hom (i + 1) i),
        CochainComplex.mappingCone.inl_v_d (totDiff Y) i (i - 1) (i + 1) (by omega) (by omega),
        Preadditive.comp_sub, neg_sub]
      rw [← Category.assoc (h0.hom (i + 1) i) ((totDiff Y).f i),
        ← Category.assoc ((totDiff X).f (i + 1)) (h1.hom (i + 1) i),
        hcomm (i + 1) i, totConeMap_inl_v f (i + 1) i (by omega),
        totConeMap_inl_v g (i + 1) i (by omega)]
      have hcomm0 := h0.comm (i + 1)
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (i + 1) (i + 2) from by simp [ComplexShape.up_Rel]; omega),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from by simp [ComplexShape.up_Rel])] at hcomm0
      have h0eq : (evalZeroMod.map f).f (i + 1) =
          (evalZeroMod.obj X).d (i + 1) (i + 2) ≫ h0.hom (i + 2) (i + 1) +
            h0.hom (i + 1) i ≫ (evalZeroMod.obj Y).d i (i + 1) + (evalZeroMod.map g).f (i + 1) :=
        hcomm0
      rw [h0eq]
      simp only [Preadditive.add_comp, Preadditive.comp_neg, Category.assoc]
      abel
    · rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from by simp [ComplexShape.up_Rel])]
      simp only [Preadditive.comp_add]
      rw [← Category.assoc _ ((totConeObj X).d i (i + 1)) (hom (i + 1) i),
        CochainComplex.mappingCone.inr_f_d (totDiff X) i (i + 1),
        Category.assoc ((evalOneMod.obj X).d i (i + 1)), hinr (i + 1) i rfl,
        ← Category.assoc _ (hom i (i - 1)) ((totConeObj Y).d (i - 1) i),
        hinr i (i - 1) (by omega), Category.assoc (h1.hom i (i - 1)),
        CochainComplex.mappingCone.inr_f_d (totDiff Y) (i - 1) i,
        totConeMap_inr_f f i, totConeMap_inr_f g i]
      have hcomm1 := h1.comm i
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from by simp [ComplexShape.up_Rel])] at hcomm1
      rw [hcomm1]
      simp only [Preadditive.add_comp, Category.assoc]

noncomputable def totFunctorRaw : CochainComplex V ℤ ⥤ HomotopyCategory ModR (ComplexShape.up ℤ) where
  obj X := (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).obj (totConeObj X)
  map f := (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).map (totConeMap f)
  map_id X := by
    have hid : totConeMap (𝟙 X) = 𝟙 (totConeObj X) := by
      refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
      refine CochainComplex.mappingCone.ext_from (totDiff X) (n + 1) n rfl ?_ ?_
      · rw [totConeMap_inl_v]; simp
      · rw [totConeMap_inr_f]; simp
    rw [hid, (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).map_id]
  map_comp f g := by
    have hcomp : totConeMap (f ≫ g) = totConeMap f ≫ totConeMap g := by
      refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
      refine CochainComplex.mappingCone.ext_from (totDiff _) (n + 1) n rfl ?_ ?_
      · rw [HomologicalComplex.comp_f, totConeMap_inl_v, Functor.map_comp, HomologicalComplex.comp_f,
          Category.assoc, ← totConeMap_inl_v, ← Category.assoc, ← totConeMap_inl_v, Category.assoc]
      · rw [HomologicalComplex.comp_f, totConeMap_inr_f, Functor.map_comp, HomologicalComplex.comp_f,
          Category.assoc, ← totConeMap_inr_f, ← Category.assoc, ← totConeMap_inr_f, Category.assoc]
    rw [hcomp, (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).map_comp]

noncomputable def Tot : K ⥤ HomotopyCategory ModR (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift _ totFunctorRaw (fun _ _ _ _ h =>
    HomotopyCategory.eq_of_homotopy _ _ (totCone_homotopy h.some).some)

lemma Tot_obj_eq (X : CochainComplex V ℤ) :
    Tot.obj ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj X) =
      (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).obj (totConeObj X) := rfl

lemma Tot_map_eq {X Y : CochainComplex V ℤ} (f : X ⟶ Y) :
    Tot.map ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).map f) =
      (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).map (totConeMap f) := rfl

lemma totConeMap_zero (X Y : CochainComplex V ℤ) :
    totConeMap (0 : X ⟶ Y) = 0 := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  refine CochainComplex.mappingCone.ext_from (totDiff X) (n + 1) n rfl ?_ ?_
  · rw [totConeMap_inl_v]; simp
  · rw [totConeMap_inr_f]; simp

instance : Tot.PreservesZeroMorphisms where
  map_zero X Y := by
    change Tot.map ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).map (0 : X.as ⟶ Y.as)) = 0
    rw [Tot_map_eq, totConeMap_zero, Functor.map_zero]
    rfl

lemma mappingCone_id_decomp {C : Type*} [Category C] [Preadditive C]
    [Limits.HasBinaryBiproducts C] {F G : CochainComplex C ℤ} (φ : F ⟶ G) (n : ℤ) :
    (CochainComplex.mappingCone.fst φ).1.v n (n + 1) rfl ≫
        (CochainComplex.mappingCone.inl φ).v (n + 1) n (by omega) +
      (CochainComplex.mappingCone.snd φ).v n n (add_zero n) ≫
        (CochainComplex.mappingCone.inr φ).f n = 𝟙 ((CochainComplex.mappingCone φ).X n) := by
  refine CochainComplex.mappingCone.ext_from φ (n + 1) n rfl ?_ ?_
  · simp only [Preadditive.comp_add, Category.comp_id, ← Category.assoc]
    rw [CochainComplex.mappingCone.inl_v_fst_v, Category.id_comp,
      CochainComplex.mappingCone.inl_v_snd_v, Limits.zero_comp, add_zero]
  · simp only [Preadditive.comp_add, Category.comp_id, ← Category.assoc]
    rw [CochainComplex.mappingCone.inr_f_fst_v, Limits.zero_comp, zero_add,
      CochainComplex.mappingCone.inr_f_snd_v, Category.id_comp]

private lemma baseChange_tot_nat {A B : V} (η : A ⟶ B) :
    baseChange.map (η.app .zero) ≫
        ((Polynomial.X : R) • baseChange.map (B.map .left) - baseChange.map (B.map .right)) =
      ((Polynomial.X : R) • baseChange.map (A.map .left) - baseChange.map (A.map .right)) ≫
        baseChange.map (η.app .one) := by
  rw [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp,
    ← baseChange.map_comp, ← baseChange.map_comp, ← baseChange.map_comp, ← baseChange.map_comp,
    (η.naturality .left).symm, (η.naturality .right).symm]

lemma totConeObj_mappingCone_iso {X Y : CochainComplex V ℤ} (φ : X ⟶ Y) :
    Nonempty (totConeObj (CochainComplex.mappingCone φ) ≅ CochainComplex.mappingCone (totConeMap φ)) := by
  let M := CochainComplex.mappingCone φ
  let L := totConeObj M
  let R := CochainComplex.mappingCone (totConeMap φ)
  let inlM0 (k : ℤ) : (evalZeroMod.obj X).X (k + 1) ⟶ (evalZeroMod.obj M).X k :=
    baseChange.map ((CochainComplex.mappingCone.inl φ).v (k + 1) k (by omega) |>.app .zero)
  let inrM0 (k : ℤ) : (evalZeroMod.obj Y).X k ⟶ (evalZeroMod.obj M).X k :=
    baseChange.map ((CochainComplex.mappingCone.inr φ).f k |>.app .zero)
  let fstM0 (k : ℤ) : (evalZeroMod.obj M).X k ⟶ (evalZeroMod.obj X).X (k + 1) :=
    baseChange.map ((CochainComplex.mappingCone.fst φ).1.v k (k + 1) rfl |>.app .zero)
  let sndM0 (k : ℤ) : (evalZeroMod.obj M).X k ⟶ (evalZeroMod.obj Y).X k :=
    baseChange.map ((CochainComplex.mappingCone.snd φ).v k k (add_zero k) |>.app .zero)
  let inlM1 (k : ℤ) : (evalOneMod.obj X).X (k + 1) ⟶ (evalOneMod.obj M).X k :=
    baseChange.map ((CochainComplex.mappingCone.inl φ).v (k + 1) k (by omega) |>.app .one)
  let inrM1 (k : ℤ) : (evalOneMod.obj Y).X k ⟶ (evalOneMod.obj M).X k :=
    baseChange.map ((CochainComplex.mappingCone.inr φ).f k |>.app .one)
  let fstM1 (k : ℤ) : (evalOneMod.obj M).X k ⟶ (evalOneMod.obj X).X (k + 1) :=
    baseChange.map ((CochainComplex.mappingCone.fst φ).1.v k (k + 1) rfl |>.app .one)
  let sndM1 (k : ℤ) : (evalOneMod.obj M).X k ⟶ (evalOneMod.obj Y).X k :=
    baseChange.map ((CochainComplex.mappingCone.snd φ).v k k (add_zero k) |>.app .one)
  have hM0_decomp : ∀ k, fstM0 k ≫ inlM0 k + sndM0 k ≫ inrM0 k = 𝟙 ((evalZeroMod.obj M).X k) := by
    intro k
    dsimp [fstM0, inlM0, sndM0, inrM0, evalZeroMod]
    erw [← baseChange.map_comp, ← baseChange.map_comp, ← baseChange.map_add, ← baseChange.map_id]
    congr 1
    exact congrArg (fun f : M.X k ⟶ M.X k => f.app .zero) (mappingCone_id_decomp φ k)
  have hM1_decomp : ∀ k, fstM1 k ≫ inlM1 k + sndM1 k ≫ inrM1 k = 𝟙 ((evalOneMod.obj M).X k) := by
    intro k
    dsimp [fstM1, inlM1, sndM1, inrM1, evalOneMod]
    erw [← baseChange.map_comp, ← baseChange.map_comp, ← baseChange.map_add, ← baseChange.map_id]
    congr 1
    exact congrArg (fun f : M.X k ⟶ M.X k => f.app .one) (mappingCone_id_decomp φ k)
  let iX0 (n : ℤ) := inlM0 (n + 1) ≫ (CochainComplex.mappingCone.inl (totDiff M)).v (n + 1) n (by omega)
  let iY0 (n : ℤ) := inrM0 (n + 1) ≫ (CochainComplex.mappingCone.inl (totDiff M)).v (n + 1) n (by omega)
  let iX1 (n : ℤ) := inlM1 n ≫ (CochainComplex.mappingCone.inr (totDiff M)).f n
  let iY1 (n : ℤ) := inrM1 n ≫ (CochainComplex.mappingCone.inr (totDiff M)).f n
  let pX0 (n : ℤ) := (CochainComplex.mappingCone.fst (totDiff M)).1.v n (n + 1) rfl ≫ fstM0 (n + 1)
  let pY0 (n : ℤ) := (CochainComplex.mappingCone.fst (totDiff M)).1.v n (n + 1) rfl ≫ sndM0 (n + 1)
  let pX1 (n : ℤ) := (CochainComplex.mappingCone.snd (totDiff M)).v n n (add_zero n) ≫ fstM1 n
  let pY1 (n : ℤ) := (CochainComplex.mappingCone.snd (totDiff M)).v n n (add_zero n) ≫ sndM1 n
  let jX0 (n : ℤ) := (CochainComplex.mappingCone.inl (totDiff X)).v (n + 1 + 1) (n + 1) (by omega) ≫
    (CochainComplex.mappingCone.inl (totConeMap φ)).v (n + 1) n (by omega)
  let jX1 (n : ℤ) := (CochainComplex.mappingCone.inr (totDiff X)).f (n + 1) ≫
    (CochainComplex.mappingCone.inl (totConeMap φ)).v (n + 1) n (by omega)
  let jY0 (n : ℤ) := (CochainComplex.mappingCone.inl (totDiff Y)).v (n + 1) n (by omega) ≫
    (CochainComplex.mappingCone.inr (totConeMap φ)).f n
  let jY1 (n : ℤ) := (CochainComplex.mappingCone.inr (totDiff Y)).f n ≫
    (CochainComplex.mappingCone.inr (totConeMap φ)).f n
  let qX0 (n : ℤ) := (CochainComplex.mappingCone.fst (totConeMap φ)).1.v n (n + 1) rfl ≫
    (CochainComplex.mappingCone.fst (totDiff X)).1.v (n + 1) (n + 1 + 1) (by omega)
  let qX1 (n : ℤ) := (CochainComplex.mappingCone.fst (totConeMap φ)).1.v n (n + 1) rfl ≫
    (CochainComplex.mappingCone.snd (totDiff X)).v (n + 1) (n + 1) (add_zero _)
  let qY0 (n : ℤ) := (CochainComplex.mappingCone.snd (totConeMap φ)).v n n (add_zero n) ≫
    (CochainComplex.mappingCone.fst (totDiff Y)).1.v n (n + 1) rfl
  let qY1 (n : ℤ) := (CochainComplex.mappingCone.snd (totConeMap φ)).v n n (add_zero n) ≫
    (CochainComplex.mappingCone.snd (totDiff Y)).v n n (add_zero n)
  let hom_f : ℤ → (n : ℤ) → L.X n ⟶ R.X n := fun _ n =>
    -(pX0 n ≫ jX0 n) + pY0 n ≫ jY0 n + pX1 n ≫ jX1 n + pY1 n ≫ jY1 n
  let homF : ∀ n : ℤ, L.X n ⟶ R.X n := fun n => hom_f 0 n
  let invF : ∀ n : ℤ, R.X n ⟶ L.X n := fun n =>
    -(qX0 n ≫ iX0 n) + qY0 n ≫ iY0 n + qX1 n ≫ iX1 n + qY1 n ≫ iY1 n
  have L_ext : ∀ (n : ℤ) {Z : ModR} {u v : L.X n ⟶ Z},
      iX0 n ≫ u = iX0 n ≫ v → iY0 n ≫ u = iY0 n ≫ v →
      iX1 n ≫ u = iX1 n ≫ v → iY1 n ≫ u = iY1 n ≫ v → u = v := by
    intro n Z u v h1 h2 h3 h4
    refine CochainComplex.mappingCone.ext_from (totDiff M) (n + 1) n rfl ?_ ?_
    · rw [← Category.id_comp ((CochainComplex.mappingCone.inl (totDiff M)).v (n + 1) n (by omega) ≫ u),
        ← Category.id_comp ((CochainComplex.mappingCone.inl (totDiff M)).v (n + 1) n (by omega) ≫ v),
        ← hM0_decomp (n + 1)]
      simp only [Preadditive.add_comp, Category.assoc]
      congr 1
      · congr 1 <;> exact h1
      · congr 1 <;> exact h2
    · rw [← Category.id_comp ((CochainComplex.mappingCone.inr (totDiff M)).f n ≫ u),
        ← Category.id_comp ((CochainComplex.mappingCone.inr (totDiff M)).f n ≫ v),
        ← hM1_decomp n]
      simp only [Preadditive.add_comp, Category.assoc]
      congr 1
      · congr 1 <;> exact h3
      · congr 1 <;> exact h4
  have R_ext : ∀ (n : ℤ) {Z : ModR} {u v : R.X n ⟶ Z},
      jX0 n ≫ u = jX0 n ≫ v → jX1 n ≫ u = jX1 n ≫ v →
      jY0 n ≫ u = jY0 n ≫ v → jY1 n ≫ u = jY1 n ≫ v → u = v := by
    intro n Z u v h1 h2 h3 h4
    refine CochainComplex.mappingCone.ext_from (totConeMap φ) (n + 1) n rfl ?_ ?_
    · refine CochainComplex.mappingCone.ext_from (totDiff X) (n + 1 + 1) (n + 1) (by omega) ?_ ?_
      · dsimp [jX0] at h1; simpa [Category.assoc] using h1
      · dsimp [jX1] at h2; simpa [Category.assoc] using h2
    · refine CochainComplex.mappingCone.ext_from (totDiff Y) (n + 1) n rfl ?_ ?_
      · dsimp [jY0] at h3; simpa [Category.assoc] using h3
      · dsimp [jY1] at h4; simpa [Category.assoc] using h4
  have hi_p_self : ∀ n,
      iX0 n ≫ pX0 n = 𝟙 _ ∧ iX0 n ≫ pY0 n = 0 ∧ iX0 n ≫ pX1 n = 0 ∧ iX0 n ≫ pY1 n = 0 ∧
      iY0 n ≫ pX0 n = 0 ∧ iY0 n ≫ pY0 n = 𝟙 _ ∧ iY0 n ≫ pX1 n = 0 ∧ iY0 n ≫ pY1 n = 0 ∧
      iX1 n ≫ pX0 n = 0 ∧ iX1 n ≫ pY0 n = 0 ∧ iX1 n ≫ pX1 n = 𝟙 _ ∧ iX1 n ≫ pY1 n = 0 ∧
      iY1 n ≫ pX0 n = 0 ∧ iY1 n ≫ pY0 n = 0 ∧ iY1 n ≫ pX1 n = 0 ∧ iY1 n ≫ pY1 n = 𝟙 _ := by
    intro n
    have hinl0 : inlM0 (n + 1) ≫ fstM0 (n + 1) = 𝟙 _ := by
      dsimp [inlM0, fstM0]; erw [← baseChange.map_comp, ← baseChange.map_id]; congr 1
      exact congrArg (fun f : X.X (n + 1 + 1) ⟶ X.X (n + 1 + 1) => f.app .zero)
        (CochainComplex.mappingCone.inl_v_fst_v φ (n + 1 + 1) (n + 1) (by omega))
    have hinl0s : inlM0 (n + 1) ≫ sndM0 (n + 1) = 0 := by
      dsimp [inlM0, sndM0]; erw [← baseChange.map_comp, ← baseChange.map_zero]; congr 1
      exact congrArg (fun f : X.X (n + 1 + 1) ⟶ Y.X (n + 1) => f.app .zero)
        (CochainComplex.mappingCone.inl_v_snd_v φ (n + 1 + 1) (n + 1) (by omega))
    have hinr0f : inrM0 (n + 1) ≫ fstM0 (n + 1) = 0 := by
      dsimp [inrM0, fstM0]; erw [← baseChange.map_comp, ← baseChange.map_zero]; congr 1
      exact congrArg (fun f : Y.X (n + 1) ⟶ X.X (n + 1 + 1) => f.app .zero)
        (CochainComplex.mappingCone.inr_f_fst_v φ (n + 1) (n + 1 + 1) (by omega))
    have hinr0s : inrM0 (n + 1) ≫ sndM0 (n + 1) = 𝟙 _ := by
      dsimp [inrM0, sndM0]; erw [← baseChange.map_comp, ← baseChange.map_id]; congr 1
      exact congrArg (fun f : Y.X (n + 1) ⟶ Y.X (n + 1) => f.app .zero)
        (CochainComplex.mappingCone.inr_f_snd_v φ (n + 1))
    have hinl1 : inlM1 n ≫ fstM1 n = 𝟙 _ := by
      dsimp [inlM1, fstM1]; erw [← baseChange.map_comp, ← baseChange.map_id]; congr 1
      exact congrArg (fun f : X.X (n + 1) ⟶ X.X (n + 1) => f.app .one)
        (CochainComplex.mappingCone.inl_v_fst_v φ (n + 1) n rfl)
    have hinl1s : inlM1 n ≫ sndM1 n = 0 := by
      dsimp [inlM1, sndM1]; erw [← baseChange.map_comp, ← baseChange.map_zero]; congr 1
      exact congrArg (fun f : X.X (n + 1) ⟶ Y.X n => f.app .one)
        (CochainComplex.mappingCone.inl_v_snd_v φ (n + 1) n (by omega))
    have hinr1f : inrM1 n ≫ fstM1 n = 0 := by
      dsimp [inrM1, fstM1]; erw [← baseChange.map_comp, ← baseChange.map_zero]; congr 1
      exact congrArg (fun f : Y.X n ⟶ X.X (n + 1) => f.app .one)
        (CochainComplex.mappingCone.inr_f_fst_v φ n (n + 1) rfl)
    have hinr1s : inrM1 n ≫ sndM1 n = 𝟙 _ := by
      dsimp [inrM1, sndM1]; erw [← baseChange.map_comp, ← baseChange.map_id]; congr 1
      exact congrArg (fun f : Y.X n ⟶ Y.X n => f.app .one)
        (CochainComplex.mappingCone.inr_f_snd_v φ n)
    dsimp only [iX0, iY0, iX1, iY1, pX0, pY0, pX1, pY1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Category.assoc]
      try rw [← Category.assoc ((CochainComplex.mappingCone.inl (totDiff M)).v (n + 1) n _),
        CochainComplex.mappingCone.inl_v_fst_v, Category.id_comp]
      try rw [← Category.assoc ((CochainComplex.mappingCone.inl (totDiff M)).v (n + 1) n _),
        CochainComplex.mappingCone.inl_v_snd_v, Limits.zero_comp, Limits.comp_zero]
      try rw [← Category.assoc ((CochainComplex.mappingCone.inr (totDiff M)).f n),
        CochainComplex.mappingCone.inr_f_fst_v, Limits.zero_comp, Limits.comp_zero]
      try rw [← Category.assoc ((CochainComplex.mappingCone.inr (totDiff M)).f n),
        CochainComplex.mappingCone.inr_f_snd_v, Category.id_comp]
      try simp [hinl0, hinl0s, hinr0f, hinr0s, hinl1, hinl1s, hinr1f, hinr1s]
  have hj_q_self : ∀ n,
      jX0 n ≫ qX0 n = 𝟙 _ ∧ jX0 n ≫ qY0 n = 0 ∧ jX0 n ≫ qX1 n = 0 ∧ jX0 n ≫ qY1 n = 0 ∧
      jY0 n ≫ qX0 n = 0 ∧ jY0 n ≫ qY0 n = 𝟙 _ ∧ jY0 n ≫ qX1 n = 0 ∧ jY0 n ≫ qY1 n = 0 ∧
      jX1 n ≫ qX0 n = 0 ∧ jX1 n ≫ qY0 n = 0 ∧ jX1 n ≫ qX1 n = 𝟙 _ ∧ jX1 n ≫ qY1 n = 0 ∧
      jY1 n ≫ qX0 n = 0 ∧ jY1 n ≫ qY0 n = 0 ∧ jY1 n ≫ qX1 n = 0 ∧ jY1 n ≫ qY1 n = 𝟙 _ := by
    intro n
    dsimp only [jX0, jY0, jX1, jY1, qX0, qY0, qX1, qY1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Category.assoc]
      try rw [← Category.assoc ((CochainComplex.mappingCone.inl (totConeMap φ)).v (n + 1) n _),
        CochainComplex.mappingCone.inl_v_fst_v, Category.id_comp]
      try rw [← Category.assoc ((CochainComplex.mappingCone.inl (totConeMap φ)).v (n + 1) n _),
        CochainComplex.mappingCone.inl_v_snd_v, Limits.zero_comp, Limits.comp_zero]
      try rw [← Category.assoc ((CochainComplex.mappingCone.inr (totConeMap φ)).f n),
        CochainComplex.mappingCone.inr_f_fst_v, Limits.zero_comp, Limits.comp_zero]
      try rw [← Category.assoc ((CochainComplex.mappingCone.inr (totConeMap φ)).f n),
        CochainComplex.mappingCone.inr_f_snd_v, Category.id_comp]
      try rw [CochainComplex.mappingCone.inl_v_fst_v]
      try rw [CochainComplex.mappingCone.inl_v_snd_v]
      try rw [CochainComplex.mappingCone.inr_f_fst_v]
      try rw [CochainComplex.mappingCone.inr_f_snd_v]
      try simp
  have hcomm_hom : ∀ n n' : ℤ, homF n ≫ R.d n n' = L.d n n' ≫ homF n' := by
    intro n n'
    by_cases hnn : n + 1 = n'
    · subst hnn
      have hom_i : ∀ k,
          iX0 k ≫ homF k = - jX0 k ∧ iY0 k ≫ homF k = jY0 k ∧
          iX1 k ≫ homF k = jX1 k ∧ iY1 k ≫ homF k = jY1 k := by
        intro k
        have hs := hi_p_self k
        dsimp [homF, hom_f]
        simp only [Preadditive.comp_add, Preadditive.comp_neg, ← Category.assoc]
        refine ⟨by simp [hs], by simp [hs], by simp [hs], by simp [hs]⟩
      have hd_M0 : ∀ k,
          inlM0 k ≫ (evalZeroMod.obj M).d k (k + 1) =
            (evalZeroMod.map φ).f (k + 1) ≫ inrM0 (k + 1) -
              (evalZeroMod.obj X).d (k + 1) (k + 1 + 1) ≫ inlM0 (k + 1) := by
        intro k
        dsimp only [inlM0, inrM0]
        change baseChange.map (((CochainComplex.mappingCone.inl φ).v (k + 1) k (by omega)).app .zero) ≫
            baseChange.map ((M.d k (k + 1)).app .zero) =
          baseChange.map ((φ.f (k + 1)).app .zero) ≫
              baseChange.map (((CochainComplex.mappingCone.inr φ).f (k + 1)).app .zero) -
            baseChange.map ((X.d (k + 1) (k + 1 + 1)).app .zero) ≫
              baseChange.map (((CochainComplex.mappingCone.inl φ).v (k + 1 + 1) (k + 1) (by omega)).app .zero)
        erw [← baseChange.map_comp, ← baseChange.map_comp, ← baseChange.map_comp, ← baseChange.map_sub]
        congr 1
        exact congrArg (fun u : X.X (k + 1) ⟶ M.X (k + 1) => u.app .zero)
          (CochainComplex.mappingCone.inl_v_d φ (k + 1) k (k + 1 + 1) (by omega) (by omega))
      have hd_M0_inr : ∀ k,
          inrM0 k ≫ (evalZeroMod.obj M).d k (k + 1) =
            (evalZeroMod.obj Y).d k (k + 1) ≫ inrM0 (k + 1) := by
        intro k
        dsimp only [inrM0]
        change baseChange.map (((CochainComplex.mappingCone.inr φ).f k).app .zero) ≫
            baseChange.map ((M.d k (k + 1)).app .zero) =
          baseChange.map ((Y.d k (k + 1)).app .zero) ≫
            baseChange.map (((CochainComplex.mappingCone.inr φ).f (k + 1)).app .zero)
        erw [← baseChange.map_comp, ← baseChange.map_comp]
        congr 1
        exact congrArg (fun u : Y.X k ⟶ M.X (k + 1) => u.app .zero)
          (CochainComplex.mappingCone.inr_f_d φ k (k + 1))
      have hd_M1 : ∀ k,
          inlM1 k ≫ (evalOneMod.obj M).d k (k + 1) =
            (evalOneMod.map φ).f (k + 1) ≫ inrM1 (k + 1) -
              (evalOneMod.obj X).d (k + 1) (k + 1 + 1) ≫ inlM1 (k + 1) := by
        intro k
        dsimp only [inlM1, inrM1]
        change baseChange.map (((CochainComplex.mappingCone.inl φ).v (k + 1) k (by omega)).app .one) ≫
            baseChange.map ((M.d k (k + 1)).app .one) =
          baseChange.map ((φ.f (k + 1)).app .one) ≫
              baseChange.map (((CochainComplex.mappingCone.inr φ).f (k + 1)).app .one) -
            baseChange.map ((X.d (k + 1) (k + 1 + 1)).app .one) ≫
              baseChange.map (((CochainComplex.mappingCone.inl φ).v (k + 1 + 1) (k + 1) (by omega)).app .one)
        erw [← baseChange.map_comp, ← baseChange.map_comp, ← baseChange.map_comp, ← baseChange.map_sub]
        congr 1
        exact congrArg (fun u : X.X (k + 1) ⟶ M.X (k + 1) => u.app .one)
          (CochainComplex.mappingCone.inl_v_d φ (k + 1) k (k + 1 + 1) (by omega) (by omega))
      have hd_M1_inr : ∀ k,
          inrM1 k ≫ (evalOneMod.obj M).d k (k + 1) =
            (evalOneMod.obj Y).d k (k + 1) ≫ inrM1 (k + 1) := by
        intro k
        dsimp only [inrM1]
        change baseChange.map (((CochainComplex.mappingCone.inr φ).f k).app .one) ≫
            baseChange.map ((M.d k (k + 1)).app .one) =
          baseChange.map ((Y.d k (k + 1)).app .one) ≫
            baseChange.map (((CochainComplex.mappingCone.inr φ).f (k + 1)).app .one)
        erw [← baseChange.map_comp, ← baseChange.map_comp]
        congr 1
        exact congrArg (fun u : Y.X k ⟶ M.X (k + 1) => u.app .one)
          (CochainComplex.mappingCone.inr_f_d φ k (k + 1))
      have htot_inl : ∀ k, inlM0 k ≫ (totDiff M).f k = (totDiff X).f (k + 1) ≫ inlM1 k := by
        intro k
        dsimp [inlM0, inlM1, totDiff, evalZeroMod, evalOneMod, evalLeftNat, evalRightNat]
        exact baseChange_tot_nat ((CochainComplex.mappingCone.inl φ).v (k + 1) k (by omega))
      have htot_inr : ∀ k, inrM0 k ≫ (totDiff M).f k = (totDiff Y).f k ≫ inrM1 k := by
        intro k
        dsimp [inrM0, inrM1, totDiff, evalZeroMod, evalOneMod, evalLeftNat, evalRightNat]
        exact baseChange_tot_nat ((CochainComplex.mappingCone.inr φ).f k)
      refine L_ext n ?_ ?_ ?_ ?_
      · rw [← Category.assoc, (hom_i n).1, ← Category.assoc,
          (show iX0 n ≫ L.d n (n + 1) = (totDiff X).f (n + 1 + 1) ≫ iX1 (n + 1) -
            (evalZeroMod.map φ).f (n + 1 + 1) ≫ iY0 (n + 1) +
            (evalZeroMod.obj X).d (n + 1 + 1) (n + 1 + 1 + 1) ≫ iX0 (n + 1) by
            dsimp [iX0, iX1, iY0]
            rw [Category.assoc, CochainComplex.mappingCone.inl_v_d (totDiff M) (n + 1) n (n + 1 + 1) (by omega) (by omega),
              Preadditive.comp_sub, ← Category.assoc (inlM0 (n + 1)), htot_inl (n + 1),
              ← Category.assoc (inlM0 (n + 1)), hd_M0 (n + 1), Preadditive.sub_comp,
              Category.assoc, Category.assoc]
            abel)]
        simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc,
          (hom_i (n + 1)).1, (hom_i (n + 1)).2.1, (hom_i (n + 1)).2.2.1]
        dsimp [jX0, jX1, jY0]
        rw [Preadditive.neg_comp, Category.assoc,
          CochainComplex.mappingCone.inl_v_d (totConeMap φ) (n + 1) n (n + 1 + 1) (by omega) (by omega),
          Preadditive.comp_sub, ← Category.assoc ((CochainComplex.mappingCone.inl (totDiff X)).v (n + 1 + 1) (n + 1) _),
          totConeMap_inl_v φ (n + 1 + 1) (n + 1) (by omega),
          ← Category.assoc ((CochainComplex.mappingCone.inl (totDiff X)).v (n + 1 + 1) (n + 1) _),
          CochainComplex.mappingCone.inl_v_d (totDiff X) (n + 1 + 1) (n + 1) (n + 1 + 1 + 1) (by omega) (by omega),
          Preadditive.sub_comp, Category.assoc, Category.assoc,
          Preadditive.comp_neg, Category.assoc]
        abel
      · rw [← Category.assoc, (hom_i n).2.1, ← Category.assoc,
          (show iY0 n ≫ L.d n (n + 1) = (totDiff Y).f (n + 1) ≫ iY1 (n + 1) -
            (evalZeroMod.obj Y).d (n + 1) (n + 1 + 1) ≫ iY0 (n + 1) by
            dsimp [iY0, iY1]
            rw [Category.assoc, CochainComplex.mappingCone.inl_v_d (totDiff M) (n + 1) n (n + 1 + 1) (by omega) (by omega),
              Preadditive.comp_sub, ← Category.assoc (inrM0 (n + 1)), htot_inr (n + 1),
              ← Category.assoc (inrM0 (n + 1)), hd_M0_inr (n + 1), Category.assoc, Category.assoc])]
        simp only [Preadditive.sub_comp, Category.assoc, (hom_i (n + 1)).2.1, (hom_i (n + 1)).2.2.2]
        dsimp [jY0, jY1]
        rw [Category.assoc, CochainComplex.mappingCone.inr_f_d (totConeMap φ) n (n + 1),
          ← Category.assoc ((CochainComplex.mappingCone.inl (totDiff Y)).v (n + 1) n _),
          CochainComplex.mappingCone.inl_v_d (totDiff Y) (n + 1) n (n + 1 + 1) (by omega) (by omega),
          Preadditive.sub_comp, Category.assoc, Category.assoc]
      · rw [← Category.assoc, (hom_i n).2.2.1, ← Category.assoc,
          (show iX1 n ≫ L.d n (n + 1) = (evalOneMod.map φ).f (n + 1) ≫ iY1 (n + 1) -
            (evalOneMod.obj X).d (n + 1) (n + 1 + 1) ≫ iX1 (n + 1) by
            dsimp [iX1, iY1]
            rw [Category.assoc, CochainComplex.mappingCone.inr_f_d (totDiff M) n (n + 1),
              ← Category.assoc (inlM1 n), hd_M1 n, Preadditive.sub_comp, Category.assoc, Category.assoc])]
        simp only [Preadditive.sub_comp, Category.assoc, (hom_i (n + 1)).2.2.1, (hom_i (n + 1)).2.2.2]
        dsimp [jX1, jY1]
        rw [Category.assoc, CochainComplex.mappingCone.inl_v_d (totConeMap φ) (n + 1) n (n + 1 + 1) (by omega) (by omega),
          Preadditive.comp_sub, ← Category.assoc ((CochainComplex.mappingCone.inr (totDiff X)).f (n + 1)),
          totConeMap_inr_f φ (n + 1),
          ← Category.assoc ((CochainComplex.mappingCone.inr (totDiff X)).f (n + 1)),
          CochainComplex.mappingCone.inr_f_d (totDiff X) (n + 1) (n + 1 + 1),
          Category.assoc, Category.assoc]
      · rw [← Category.assoc, (hom_i n).2.2.2, ← Category.assoc,
          (show iY1 n ≫ L.d n (n + 1) = (evalOneMod.obj Y).d n (n + 1) ≫ iY1 (n + 1) by
            dsimp [iY1]
            rw [Category.assoc, CochainComplex.mappingCone.inr_f_d (totDiff M) n (n + 1),
              ← Category.assoc (inrM1 n), hd_M1_inr n, Category.assoc])]
        simp only [Category.assoc, (hom_i (n + 1)).2.2.2]
        dsimp [jY1]
        rw [Category.assoc, CochainComplex.mappingCone.inr_f_d (totConeMap φ) n (n + 1),
          ← Category.assoc ((CochainComplex.mappingCone.inr (totDiff Y)).f n),
          CochainComplex.mappingCone.inr_f_d (totDiff Y) n (n + 1), Category.assoc]
    · have hrel : ¬ (ComplexShape.up ℤ).Rel n n' := hnn
      rw [R.shape n n' hrel, L.shape n n' hrel, Limits.comp_zero, Limits.zero_comp]
  have h_hom_inv : ∀ n, homF n ≫ invF n = 𝟙 (L.X n) := by
    intro n
    have hs := hi_p_self n
    have hq := hj_q_self n
    refine L_ext n ?_ ?_ ?_ ?_ <;>
    · dsimp [homF, hom_f, invF]
      simp only [Preadditive.comp_add, Preadditive.comp_neg, Preadditive.add_comp,
        Preadditive.neg_comp, ← Category.assoc, Category.comp_id]
      simp [hs, hq, ← Category.assoc]
      exact (Category.comp_id _).symm
  have h_inv_hom : ∀ n, invF n ≫ homF n = 𝟙 (R.X n) := by
    intro n
    have hs := hi_p_self n
    have hq := hj_q_self n
    refine R_ext n ?_ ?_ ?_ ?_ <;>
    · dsimp [homF, hom_f, invF]
      simp only [Preadditive.comp_add, Preadditive.comp_neg, Preadditive.add_comp,
        Preadditive.neg_comp, ← Category.assoc, Category.comp_id]
      simp [hs, hq, ← Category.assoc]
      exact (Category.comp_id _).symm
  have hcomm_inv : ∀ n n' : ℤ, invF n ≫ L.d n n' = R.d n n' ≫ invF n' := by
    intro n n'
    calc
      invF n ≫ L.d n n' = invF n ≫ L.d n n' ≫ 𝟙 (L.X n') := by rw [Category.comp_id]
      _ = invF n ≫ (L.d n n' ≫ homF n') ≫ invF n' := by rw [← h_hom_inv n', Category.assoc]
      _ = (invF n ≫ homF n) ≫ R.d n n' ≫ invF n' := by rw [← hcomm_hom n n', Category.assoc, Category.assoc]
      _ = R.d n n' ≫ invF n' := by rw [h_inv_hom n, Category.id_comp]
  exact ⟨{ hom := { f := homF, comm' := fun n n' _ => hcomm_hom n n' }
           inv := { f := invF, comm' := fun n n' _ => hcomm_inv n n' }
           hom_inv_id := HomologicalComplex.hom_ext _ _ h_hom_inv
           inv_hom_id := HomologicalComplex.hom_ext _ _ h_inv_hom }⟩

lemma cone_inl_comp_pair_smul {C : Type*} [Category C] [Preadditive C]
    [Limits.HasBinaryBiproducts C] {F G : CochainComplex C ℤ} (φ : F ⟶ G)
    {n n1 : ℤ} (hn : n + 1 = n1) {Z : C}
    (r : ℤ) (a : G.X n ⟶ Z) (b : F.X n1 ⟶ Z) :
    (CochainComplex.mappingCone.inl φ).v n1 n (by omega) ≫
      (r • ((CochainComplex.mappingCone.fst φ).1.v n n1 hn ≫ b) +
        (CochainComplex.mappingCone.snd φ).v n n (add_zero n) ≫ a) = r • b := by
  subst hn
  simp only [Preadditive.comp_add, Linear.comp_smul, ← Category.assoc]
  rw [CochainComplex.mappingCone.inl_v_fst_v, Category.id_comp,
    CochainComplex.mappingCone.inl_v_snd_v, Limits.zero_comp, add_zero]

lemma cone_inr_comp_pair_smul {C : Type*} [Category C] [Preadditive C]
    [Limits.HasBinaryBiproducts C] {F G : CochainComplex C ℤ} (φ : F ⟶ G)
    {n n1 : ℤ} (hn : n + 1 = n1) {Z : C}
    (r : ℤ) (a : G.X n ⟶ Z) (b : F.X n1 ⟶ Z) :
    (CochainComplex.mappingCone.inr φ).f n ≫
      (r • ((CochainComplex.mappingCone.fst φ).1.v n n1 hn ≫ b) +
        (CochainComplex.mappingCone.snd φ).v n n (add_zero n) ≫ a) = a := by
  subst hn
  simp only [Preadditive.comp_add, Linear.comp_smul, ← Category.assoc]
  rw [CochainComplex.mappingCone.inr_f_fst_v, Limits.zero_comp, smul_zero, zero_add,
    CochainComplex.mappingCone.inr_f_snd_v, Category.id_comp]

lemma totConeObj_shift_iso (X : CochainComplex V ℤ) (k : ℤ) :
    Nonempty (totConeObj (X⟦k⟧) ≅ (totConeObj X)⟦k⟧) := by
  let S := totConeObj (X⟦k⟧)
  let T := (totConeObj X)⟦k⟧
  let sgn : ℤ := k.negOnePow
  have hsgn2 : sgn * sgn = 1 := by
    rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [sgn, h]
  let isoObj (n : ℤ) : (totConeObj (X⟦k⟧)).X n ⟶ ((totConeObj X)⟦k⟧).X n :=
    sgn • ((CochainComplex.mappingCone.fst (totDiff (X⟦k⟧))).1.v n (n + 1) rfl ≫
        (CochainComplex.mappingCone.inl (totDiff X)).v (n + 1 + k) (n + k) (by omega)) +
      ((CochainComplex.mappingCone.snd (totDiff (X⟦k⟧))).v n n (add_zero n) ≫
        (CochainComplex.mappingCone.inr (totDiff X)).f (n + k))
  let invObj (n : ℤ) : ((totConeObj X)⟦k⟧).X n ⟶ (totConeObj (X⟦k⟧)).X n :=
    sgn • ((CochainComplex.mappingCone.fst (totDiff X)).1.v (n + k) (n + 1 + k) (by omega) ≫
        (CochainComplex.mappingCone.inl (totDiff (X⟦k⟧))).v (n + 1) n (by omega)) +
      ((CochainComplex.mappingCone.snd (totDiff X)).v (n + k) (n + k) (add_zero _) ≫
        (CochainComplex.mappingCone.inr (totDiff (X⟦k⟧))).f n)
  have hL_fwd : ∀ m : ℤ, (CochainComplex.mappingCone.inl (totDiff (X⟦k⟧))).v (m + 1) m (by omega) ≫ isoObj m =
      sgn • (CochainComplex.mappingCone.inl (totDiff X)).v (m + 1 + k) (m + k) (by omega) :=
    fun m => cone_inl_comp_pair_smul (totDiff (X⟦k⟧)) rfl sgn _ _
  have hR_fwd : ∀ m : ℤ, (CochainComplex.mappingCone.inr (totDiff (X⟦k⟧))).f m ≫ isoObj m =
      (CochainComplex.mappingCone.inr (totDiff X)).f (m + k) :=
    fun m => cone_inr_comp_pair_smul (totDiff (X⟦k⟧)) rfl sgn _ _
  have hL_bwd : ∀ m : ℤ, (CochainComplex.mappingCone.inl (totDiff X)).v (m + 1 + k) (m + k) (by omega) ≫ invObj m =
      sgn • (CochainComplex.mappingCone.inl (totDiff (X⟦k⟧))).v (m + 1) m (by omega) :=
    fun m => cone_inl_comp_pair_smul (totDiff X) (n := m + k) (n1 := m + 1 + k) (by omega) sgn _ _
  have hR_bwd : ∀ m : ℤ, (CochainComplex.mappingCone.inr (totDiff X)).f (m + k) ≫ invObj m =
      (CochainComplex.mappingCone.inr (totDiff (X⟦k⟧))).f m :=
    fun m => cone_inr_comp_pair_smul (totDiff X) (n := m + k) (n1 := m + 1 + k) (by omega) sgn _ _
  have hd0_shift : ∀ m : ℤ,
      (evalZeroMod.obj (X⟦k⟧)).d m (m + 1) =
        sgn • (evalZeroMod.obj X).d (m + k) (m + 1 + k) := by
    intro m
    dsimp [evalZeroMod, sgn]
    change baseChange.map ((k.negOnePow • X.d (m + k) (m + 1 + k)).app .zero) = _
    rcases Int.units_eq_one_or k.negOnePow with hk | hk
    · rw [hk, one_smul, Units.val_one, one_smul]; rfl
    · rw [hk, Units.neg_smul, one_smul, Units.val_neg, Units.val_one, neg_smul, one_smul]
      change baseChange.map (-((X.d (m + k) (m + 1 + k)).app .zero)) = -baseChange.map _
      exact baseChange.map_neg
  have hd1_shift : ∀ m : ℤ,
      (evalOneMod.obj (X⟦k⟧)).d m (m + 1) =
        sgn • (evalOneMod.obj X).d (m + k) (m + 1 + k) := by
    intro m
    dsimp [evalOneMod, sgn]
    change baseChange.map ((k.negOnePow • X.d (m + k) (m + 1 + k)).app .one) = _
    rcases Int.units_eq_one_or k.negOnePow with hk | hk
    · rw [hk, one_smul, Units.val_one, one_smul]; rfl
    · rw [hk, Units.neg_smul, one_smul, Units.val_neg, Units.val_one, neg_smul, one_smul]
      change baseChange.map (-((X.d (m + k) (m + 1 + k)).app .one)) = -baseChange.map _
      exact baseChange.map_neg
  have htot_shift : ∀ m : ℤ, (totDiff (X⟦k⟧)).f m = (totDiff X).f (m + k) := fun m => rfl
  have h_comm : ∀ n n' : ℤ, isoObj n ≫ T.d n n' = S.d n n' ≫ isoObj n' := by
    intro n n'
    by_cases hnn : n + 1 = n'
    · subst hnn
      refine CochainComplex.mappingCone.ext_from (totDiff (X⟦k⟧)) (n + 1) n rfl ?_ ?_
      · rw [← Category.assoc, hL_fwd n]
        erw [Linear.smul_comp]
        change sgn • (_ ≫ T.d n (n + 1)) = _ ≫ S.d n (n + 1) ≫ isoObj (n + 1)
        dsimp only [S, totConeObj]
        rw [← Category.assoc ((CochainComplex.mappingCone.inl (totDiff (X⟦k⟧))).v (n + 1) n (by omega)),
          CochainComplex.mappingCone.inl_v_d (totDiff (X⟦k⟧)) (n + 1) n (n + 1 + 1) (by omega) (by omega),
          Preadditive.sub_comp, Category.assoc, hR_fwd (n + 1), Category.assoc, hL_fwd (n + 1),
          htot_shift (n + 1)]
        erw [hd0_shift (n + 1), Linear.smul_comp, Linear.comp_smul, smul_smul, hsgn2, one_smul]
        dsimp only [T, totConeObj]
        change sgn • (_ ≫ (k.negOnePow • (CochainComplex.mappingCone (totDiff X)).d (n + k) (n + 1 + k))) = _
        rcases Int.units_eq_one_or k.negOnePow with hk | hk
        · have hsgn : sgn = 1 := by simp [sgn, hk]
          rw [hk, hsgn, one_smul, one_smul]
          erw [CochainComplex.mappingCone.inl_v_d (totDiff X) (n + 1 + k) (n + k) ((n + 1 + 1) + k) (by omega) (by omega)]
          rfl
        · have hsgn : sgn = -1 := by simp [sgn, hk]
          erw [hk, hsgn, Units.neg_smul, one_smul, Preadditive.comp_neg, neg_smul, one_smul, neg_neg]
          erw [CochainComplex.mappingCone.inl_v_d (totDiff X) (n + 1 + k) (n + k) ((n + 1 + 1) + k) (by omega) (by omega)]
          rfl
      · rw [← Category.assoc, hR_fwd n]
        change _ ≫ T.d n (n + 1) = _ ≫ S.d n (n + 1) ≫ isoObj (n + 1)
        dsimp only [S, totConeObj]
        rw [← Category.assoc ((CochainComplex.mappingCone.inr (totDiff (X⟦k⟧))).f n),
          CochainComplex.mappingCone.inr_f_d (totDiff (X⟦k⟧)) n (n + 1), Category.assoc, hR_fwd (n + 1)]
        erw [hd1_shift n, Linear.smul_comp]
        dsimp only [T, totConeObj]
        change _ ≫ (k.negOnePow • (CochainComplex.mappingCone (totDiff X)).d (n + k) (n + 1 + k)) = _
        rcases Int.units_eq_one_or k.negOnePow with hk | hk
        · have hsgn : sgn = 1 := by simp [sgn, hk]
          rw [hk, one_smul]
          rw [hsgn, one_smul]
          erw [CochainComplex.mappingCone.inr_f_d (totDiff X) (n + k) (n + 1 + k)]
          rfl
        · have hsgn : sgn = -1 := by simp [sgn, hk]
          erw [hk, Units.neg_smul, one_smul, Preadditive.comp_neg]
          rw [hsgn, neg_smul, one_smul]
          erw [CochainComplex.mappingCone.inr_f_d (totDiff X) (n + k) (n + 1 + k)]
          rfl
    · have hrel : ¬ (ComplexShape.up ℤ).Rel n n' := hnn
      rw [T.shape n n' hrel, S.shape n n' hrel, Limits.comp_zero, Limits.zero_comp]
  have h_hi : ∀ n, isoObj n ≫ invObj n = 𝟙 (S.X n) := by
    intro n
    refine CochainComplex.mappingCone.ext_from (totDiff (X⟦k⟧)) (n + 1) n rfl ?_ ?_
    · rw [← Category.assoc, hL_fwd n]
      erw [Linear.smul_comp, hL_bwd n]
      rw [smul_smul, hsgn2, one_smul, Category.comp_id]
    · rw [← Category.assoc, hR_fwd n]
      erw [hR_bwd n]
      rw [Category.comp_id]
  have h_ih : ∀ n, invObj n ≫ isoObj n = 𝟙 (T.X n) := by
    intro n
    dsimp only [T, totConeObj]
    refine CochainComplex.mappingCone.ext_from (totDiff X) (n + 1 + k) (n + k) (by omega) ?_ ?_
    · erw [← Category.assoc, hL_bwd n, Linear.smul_comp, hL_fwd n, Category.comp_id]
      erw [smul_smul, hsgn2, one_smul]
    · erw [← Category.assoc, hR_bwd n, hR_fwd n, Category.comp_id]
  have h_comm_inv : ∀ n n' : ℤ, invObj n ≫ S.d n n' = T.d n n' ≫ invObj n' := by
    intro n n'
    calc
      invObj n ≫ S.d n n' = invObj n ≫ S.d n n' ≫ (isoObj n' ≫ invObj n') := by
        rw [h_hi n', Category.comp_id]
      _ = (invObj n ≫ isoObj n) ≫ T.d n n' ≫ invObj n' := by
        rw [← Category.assoc (S.d n n'), ← h_comm n n', Category.assoc, Category.assoc]
      _ = T.d n n' ≫ invObj n' := by rw [h_ih n, Category.id_comp]
  exact ⟨{ hom := { f := isoObj, comm' := fun n n' _ => h_comm n n' }
           inv := { f := invObj, comm' := fun n n' _ => h_comm_inv n n' }
           hom_inv_id := HomologicalComplex.hom_ext _ _ h_hi
           inv_hom_id := HomologicalComplex.hom_ext _ _ h_ih }⟩

/-! ### 4. Triangulated subcategory `P` and infinite `End` in `P.trW.Localization` -/

noncomputable def P : ObjectProperty D :=
  fun X => Limits.IsZero (Tot.obj X.obj)

lemma P_containsZero : P.ContainsZero := by
  refine ⟨0, Limits.isZero_zero D, ?_⟩
  exact Tot.map_isZero (B.ι.map_isZero (Limits.isZero_zero D))

lemma P_shift (k : ℤ) {X : D} (hX : P X) : P (X⟦k⟧) := by
  rcases X.property with ⟨_, _, Y, ⟨e⟩, _⟩
  obtain ⟨eTot⟩ := totConeObj_shift_iso Y k
  have hiso0 : (B.ι.obj ((shiftFunctor D k).obj X)) ≅ (shiftFunctor K k).obj (B.ι.obj X) :=
    (B.ι.commShiftIso k).app X
  have hiso1 : (shiftFunctor K k).obj (B.ι.obj X) ≅
      (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj (Y⟦k⟧) :=
    (shiftFunctor K k).mapIso e ≪≫
      ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).commShiftIso k).symm.app Y
  have hiso2 : Tot.obj ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj (Y⟦k⟧)) ≅
      (Tot.obj ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj Y))⟦k⟧ :=
    (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).mapIso eTot ≪≫
      ((HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).commShiftIso k).app (totConeObj Y)
  have hiso3 : (Tot.obj ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj Y))⟦k⟧ ≅
      (Tot.obj X.obj)⟦k⟧ :=
    (shiftFunctor (HomotopyCategory ModR (ComplexShape.up ℤ)) k).mapIso (Tot.mapIso e).symm
  exact Limits.IsZero.of_iso
    ((shiftFunctor (HomotopyCategory ModR (ComplexShape.up ℤ)) k).map_isZero hX)
    (Tot.mapIso (hiso0 ≪≫ hiso1) ≪≫ hiso2 ≪≫ hiso3)

lemma P_isStableUnderShift : P.IsStableUnderShift ℤ := by
  constructor
  intro k
  constructor
  intro X hX
  exact P_shift k hX

lemma P_isTriangulatedClosed₂ : P.IsTriangulatedClosed₂ := by
  constructor
  intro T hT h1 h3
  have hTK : B.ι.mapTriangle.obj T ∈ Pretriangulated.distinguishedTriangles :=
    B.ι.map_distinguished T hT
  have hT_K : (B.ι.mapTriangle.obj T).invRotate ∈ Pretriangulated.distinguishedTriangles := by
    rw [Pretriangulated.rotate_distinguished_triangle]
    exact Pretriangulated.isomorphic_distinguished (B.ι.mapTriangle.obj T) hTK
      (B.ι.mapTriangle.obj T).invRotate.rotate
      ((Pretriangulated.triangleRotation K).counitIso.app (B.ι.mapTriangle.obj T))
  let X1 : CochainComplex V ℤ := ((B.ι.mapTriangle.obj T).invRotate.obj₁).as
  let X2 : CochainComplex V ℤ := ((B.ι.mapTriangle.obj T).invRotate.obj₂).as
  let u : (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj X1 ⟶
      (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj X2 :=
    (B.ι.mapTriangle.obj T).invRotate.mor₁
  obtain ⟨φ, hφ⟩ := (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map_surjective u
  let Tcone := CochainComplex.mappingCone.triangleh φ
  have hTcone : Tcone ∈ Pretriangulated.distinguishedTriangles := ⟨_, _, φ, ⟨Iso.refl _⟩⟩
  have hcomm1 : (B.ι.mapTriangle.obj T).invRotate.mor₁ ≫ 𝟙 _ = 𝟙 _ ≫ Tcone.mor₁ := by
    change u ≫ 𝟙 _ = 𝟙 _ ≫ (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map φ
    rw [hφ, Category.comp_id]
    exact (Category.id_comp u).symm
  obtain ⟨c, hc2, hc3⟩ := Pretriangulated.complete_distinguished_triangle_morphism
    (B.ι.mapTriangle.obj T).invRotate Tcone hT_K hTcone (𝟙 _) (𝟙 _) hcomm1
  have hc_iso : IsIso c := Pretriangulated.isIso₃_of_isIso₁₂
    ({ hom₁ := 𝟙 _, hom₂ := 𝟙 _, hom₃ := c, comm₁ := hcomm1, comm₂ := hc2, comm₃ := hc3 } :
      (B.ι.mapTriangle.obj T).invRotate ⟶ Tcone)
    hT_K hTcone (inferInstance : IsIso (𝟙 _)) (inferInstance : IsIso (𝟙 _))
  have hcone_iso : T.obj₂.obj ≅ (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj (CochainComplex.mappingCone φ) :=
    @asIso _ _ _ _ c hc_iso
  obtain ⟨eTot⟩ := totConeObj_mappingCone_iso φ
  have hTot_cone : Tot.obj T.obj₂.obj ≅
      (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).obj (CochainComplex.mappingCone (totConeMap φ)) :=
    Tot.mapIso hcone_iso ≪≫ (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).mapIso eTot
  have hz3 : Limits.IsZero (Tot.obj ((shiftFunctor K (-1 : ℤ)).obj T.obj₃.obj)) := by
    have hiso : (T.obj₃⟦(-1 : ℤ)⟧).obj ≅ (shiftFunctor K (-1 : ℤ)).obj T.obj₃.obj :=
      (B.ι.commShiftIso (-1 : ℤ)).app T.obj₃
    exact Limits.IsZero.of_iso (P_shift (-1) h3) (Tot.mapIso hiso).symm
  have hz1 : Limits.IsZero (Tot.obj T.obj₁.obj) := h1
  have hTtot : CochainComplex.mappingCone.triangleh (totConeMap φ) ∈
      Pretriangulated.distinguishedTriangles := ⟨_, _, totConeMap φ, ⟨Iso.refl _⟩⟩
  have hzero_cone : Limits.IsZero ((CochainComplex.mappingCone.triangleh (totConeMap φ)).obj₃) := by
    let f1 : (CochainComplex.mappingCone.triangleh (totConeMap φ)).obj₁ ⟶
        (0 : HomotopyCategory ModR (ComplexShape.up ℤ)) := 0
    let f2 : (CochainComplex.mappingCone.triangleh (totConeMap φ)).obj₂ ⟶
        (0 : HomotopyCategory ModR (ComplexShape.up ℤ)) := 0
    have hiso1 : IsIso f1 := Limits.IsZero.isIso hz3 (Limits.isZero_zero _) f1
    have hiso2 : IsIso f2 := Limits.IsZero.isIso hz1 (Limits.isZero_zero _) f2
    have hcomm0 : (CochainComplex.mappingCone.triangleh (totConeMap φ)).mor₁ ≫ f2 =
        f1 ≫ (contractibleTriangle (0 : HomotopyCategory ModR (ComplexShape.up ℤ))).mor₁ := by
      dsimp [f1, f2]
      erw [Limits.comp_zero]
    obtain ⟨d, hd2, hd3⟩ := Pretriangulated.complete_distinguished_triangle_morphism
      (CochainComplex.mappingCone.triangleh (totConeMap φ)) (contractibleTriangle 0)
      hTtot (Pretriangulated.contractible_distinguished 0) f1 f2 hcomm0
    have hd_iso : IsIso d := Pretriangulated.isIso₃_of_isIso₁₂
      ({ hom₁ := f1, hom₂ := f2, hom₃ := d, comm₁ := hcomm0, comm₂ := hd2, comm₃ := hd3 } :
        CochainComplex.mappingCone.triangleh (totConeMap φ) ⟶ contractibleTriangle 0)
      hTtot (Pretriangulated.contractible_distinguished 0) hiso1 hiso2
    exact Limits.IsZero.of_iso (Limits.isZero_zero _) (@asIso _ _ _ _ d hd_iso)
  exact ⟨T.obj₂, Limits.IsZero.of_iso hzero_cone hTot_cone, ⟨Iso.refl _⟩⟩

noncomputable instance : P.IsTriangulated :=
  ObjectProperty.IsTriangulated.mk
    (toContainsZero := P_containsZero)
    (toIsStableUnderShift := P_isStableUnderShift)
    (toIsTriangulatedClosed₂ := P_isTriangulatedClosed₂)

lemma P_trW_isInvertedBy : P.trW.IsInvertedBy (B.ι ⋙ Tot) := by
  intro X Y f hf
  rcases hf with ⟨Z, g, h, hT, hPZ⟩
  have hT_K : B.ι.mapTriangle.obj (Triangle.mk f g h) ∈ Pretriangulated.distinguishedTriangles :=
    B.ι.map_distinguished (Triangle.mk f g h) hT
  let u : (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj X.obj.as ⟶
      (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj Y.obj.as :=
    B.ι.map f
  obtain ⟨φ, hφ⟩ := (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map_surjective u
  let Tcone := CochainComplex.mappingCone.triangleh φ
  have hTcone : Tcone ∈ Pretriangulated.distinguishedTriangles := ⟨_, _, φ, ⟨Iso.refl _⟩⟩
  have hcomm1 : (B.ι.mapTriangle.obj (Triangle.mk f g h)).mor₁ ≫ 𝟙 _ = 𝟙 _ ≫ Tcone.mor₁ := by
    change u ≫ 𝟙 _ = 𝟙 _ ≫ (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map φ
    rw [hφ, Category.comp_id]
    exact (Category.id_comp u).symm
  obtain ⟨c, hc2, hc3⟩ := Pretriangulated.complete_distinguished_triangle_morphism
    (B.ι.mapTriangle.obj (Triangle.mk f g h)) Tcone hT_K hTcone (𝟙 _) (𝟙 _) hcomm1
  have hc_iso : IsIso c := Pretriangulated.isIso₃_of_isIso₁₂
    ({ hom₁ := 𝟙 _, hom₂ := 𝟙 _, hom₃ := c, comm₁ := hcomm1, comm₂ := hc2, comm₃ := hc3 } :
      B.ι.mapTriangle.obj (Triangle.mk f g h) ⟶ Tcone)
    hT_K hTcone (inferInstance : IsIso (𝟙 _)) (inferInstance : IsIso (𝟙 _))
  obtain ⟨eTot⟩ := totConeObj_mappingCone_iso φ
  have hZ_tot : Limits.IsZero ((CochainComplex.mappingCone.triangleh (totConeMap φ)).obj₃) := by
    have hz1 : Limits.IsZero (Tot.obj ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj (CochainComplex.mappingCone φ))) :=
      Limits.IsZero.of_iso hPZ (Tot.mapIso (@asIso _ _ _ _ c hc_iso).symm)
    exact Limits.IsZero.of_iso hz1 ((HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).mapIso eTot).symm
  have hTtot : CochainComplex.mappingCone.triangleh (totConeMap φ) ∈
      Pretriangulated.distinguishedTriangles := ⟨_, _, totConeMap φ, ⟨Iso.refl _⟩⟩
  have hiso_tot : IsIso ((HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).map (totConeMap φ)) :=
    pretriangulated_isIso_of_isZero₃ hTtot hZ_tot
  change IsIso (Tot.map u)
  rw [← hφ]
  erw [Tot_map_eq]
  exact hiso_tot

noncomputable def TotBar : P.trW.Localization ⥤ HomotopyCategory ModR (ComplexShape.up ℤ) :=
  Localization.Construction.lift (B.ι ⋙ Tot) P_trW_isInvertedBy

lemma TotBar_fac_obj (X : D) : TotBar.obj (P.trW.Q.obj X) = Tot.obj X.obj := rfl

lemma TotBar_fac_map {X Y : D} (f : X ⟶ Y) :
    TotBar.map (P.trW.Q.map f) = Tot.map (B.ι.map f) := by
  have h := Functor.congr_hom (Localization.Construction.fac (B.ι ⋙ Tot) P_trW_isInvertedBy) f
  dsimp [TotBar] at h ⊢
  have h' : (Localization.Construction.lift (B.ι ⋙ Tot) P_trW_isInvertedBy).map (P.trW.Q.map f) =
      eqToHom (rfl : Tot.obj (B.ι.obj X) = Tot.obj (B.ι.obj X)) ≫ Tot.map (B.ι.map f) ≫
      eqToHom (rfl : Tot.obj (B.ι.obj Y) = Tot.obj (B.ι.obj Y)) := h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h'
  exact h'

noncomputable def constComplex (A : V) : CochainComplex V ℤ where
  X n := if n = 0 then A else 0
  d _ _ := 0
  shape _ _ _ := rfl

lemma constComplex_isZero (A : V) {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((constComplex A).X n) := by
  dsimp [constComplex]
  rw [if_neg hn]
  exact Limits.isZero_zero V

noncomputable def constComplexMap {A A' : V} (f : A ⟶ A') :
    constComplex A ⟶ constComplex A' where
  f n := if hn : n = 0 then eqToHom (by simp [constComplex, hn]) ≫ f ≫
      eqToHom (by simp [constComplex, hn]) else 0
  comm' _ _ _ := by simp [constComplex]

noncomputable def S1_V : V where
  obj := fun | .zero => ⟨0⟩ | .one => ⟨1⟩
  map := fun {x y} f => match f with
    | .id _ => 𝟙 _
    | .left => 0
    | .right => 0
  map_id := fun x => by cases x <;> rfl
  map_comp := fun {x y z} f g => by
    change Limits.WalkingParallelPairHom x y at f
    change Limits.WalkingParallelPairHom y z at g
    cases f with
    | id =>
      cases g <;> (change _ = 𝟙 _ ≫ _; rw [Category.id_comp]; rfl)
    | left =>
      cases g with
      | id => change _ = _ ≫ 𝟙 _; rw [Category.comp_id]; rfl
    | right =>
      cases g with
      | id => change _ = _ ≫ 𝟙 _; rw [Category.comp_id]; rfl

noncomputable def P0_V : V where
  obj := fun | .zero => ⟨1⟩ | .one => ⟨2⟩
  map := fun {x y} f => match f with
    | .id _ => 𝟙 _
    | .left => ⟨![![1], ![0]]⟩
    | .right => ⟨![![0], ![1]]⟩
  map_id := fun x => by cases x <;> rfl
  map_comp := fun {x y z} f g => by
    change Limits.WalkingParallelPairHom x y at f
    change Limits.WalkingParallelPairHom y z at g
    cases f with
    | id =>
      cases g <;> (change _ = 𝟙 _ ≫ _; rw [Category.id_comp]; rfl)
    | left =>
      cases g with
      | id => change _ = _ ≫ 𝟙 _; rw [Category.comp_id]; rfl
    | right =>
      cases g with
      | id => change _ = _ ≫ 𝟙 _; rw [Category.comp_id]; rfl

noncomputable def s_V : S1_V ⟶ P0_V where
  app := fun | .zero => 0 | .one => ⟨![![1], ![0]]⟩
  naturality := fun {x y} f => by
    change Limits.WalkingParallelPairHom x y at f
    cases f <;> simp [S1_V, P0_V] <;> apply FinF2Hom.ext <;> funext i j <;> exact Fin.elim0 j

noncomputable def b_V : S1_V ⟶ P0_V where
  app := fun | .zero => 0 | .one => ⟨![![0], ![1]]⟩
  naturality := fun {x y} f => by
    change Limits.WalkingParallelPairHom x y at f
    cases f <;> simp [S1_V, P0_V] <;> apply FinF2Hom.ext <;> funext i j <;> exact Fin.elim0 j

noncomputable def S1_ch : CochainComplex V ℤ := constComplex S1_V
noncomputable def P0_ch : CochainComplex V ℤ := constComplex P0_V
noncomputable def s_ch : S1_ch ⟶ P0_ch := constComplexMap s_V
noncomputable def b_ch : S1_ch ⟶ P0_ch := constComplexMap b_V

noncomputable def S1_D : D :=
  ⟨(HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj S1_ch,
    0, 0, S1_ch, ⟨Iso.refl _⟩, fun n hn => constComplex_isZero S1_V (by omega)⟩

noncomputable def P0_D : D :=
  ⟨(HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj P0_ch,
    0, 0, P0_ch, ⟨Iso.refl _⟩, fun n hn => constComplex_isZero P0_V (by omega)⟩

noncomputable def s_D : S1_D ⟶ P0_D :=
  ⟨(HomotopyCategory.quotient V (ComplexShape.up ℤ)).map s_ch⟩

noncomputable def b_D : S1_D ⟶ P0_D :=
  ⟨(HomotopyCategory.quotient V (ComplexShape.up ℤ)).map b_ch⟩

lemma evalZeroMod_S1_isZero (m : ℤ) :
    Limits.IsZero ((evalZeroMod.obj S1_ch).X m) := by
  by_cases hm : m = 0
  · subst hm
    exact baseChange.map_isZero (by simpa [S1_ch, constComplex, S1_V] using finF2_isZero_zero)
  · exact (((evaluation Limits.WalkingParallelPair FinF2).obj .zero) ⋙
      baseChange).map_isZero (constComplex_isZero S1_V hm)

lemma evalOneMod_S1_isZero {m : ℤ} (hm : m ≠ 0) :
    Limits.IsZero ((evalOneMod.obj S1_ch).X m) :=
  (((evaluation Limits.WalkingParallelPair FinF2).obj .one) ⋙
    baseChange).map_isZero (constComplex_isZero S1_V hm)

lemma evalZeroMod_P0_isZero {m : ℤ} (hm : m ≠ 0) :
    Limits.IsZero ((evalZeroMod.obj P0_ch).X m) :=
  (((evaluation Limits.WalkingParallelPair FinF2).obj .zero) ⋙
    baseChange).map_isZero (constComplex_isZero P0_V hm)

lemma evalOneMod_P0_isZero {m : ℤ} (hm : m ≠ 0) :
    Limits.IsZero ((evalOneMod.obj P0_ch).X m) :=
  (((evaluation Limits.WalkingParallelPair FinF2).obj .one) ⋙
    baseChange).map_isZero (constComplex_isZero P0_V hm)

lemma totConeObj_S1_zero_at {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((totConeObj S1_ch).X n) :=
  mappingCone_isZero_at (totDiff S1_ch) n (evalZeroMod_S1_isZero (n + 1)) (evalOneMod_S1_isZero hn)

lemma totConeObj_P0_zero_at {n : ℤ} (hn1 : n ≠ -1) (hn0 : n ≠ 0) :
    Limits.IsZero ((totConeObj P0_ch).X n) :=
  mappingCone_isZero_at (totDiff P0_ch) n
    (evalZeroMod_P0_isZero (by omega)) (evalOneMod_P0_isZero hn0)

noncomputable def e_S1_one :
    (evalOneMod.obj S1_ch).X 0 ≅ ModuleCat.of R (Fin 1 → R) :=
  eqToIso rfl

noncomputable def e_P0_zero :
    (evalZeroMod.obj P0_ch).X 0 ≅ ModuleCat.of R (Fin 1 → R) :=
  eqToIso rfl

noncomputable def e_P0_one :
    (evalOneMod.obj P0_ch).X 0 ≅ ModuleCat.of R (Fin 2 → R) :=
  eqToIso rfl

noncomputable def s1_lin : ModuleCat.of R (Fin 1 → R) ⟶ ModuleCat.of R (Fin 2 → R) :=
  baseChange.map (s_V.app .one)

noncomputable def b1_lin : ModuleCat.of R (Fin 1 → R) ⟶ ModuleCat.of R (Fin 2 → R) :=
  baseChange.map (b_V.app .one)

noncomputable def d0_lin : ModuleCat.of R (Fin 1 → R) ⟶ ModuleCat.of R (Fin 2 → R) :=
  (Polynomial.X : R) • baseChange.map (P0_V.map .left) - baseChange.map (P0_V.map .right)

noncomputable def p1_lin : ModuleCat.of R (Fin 2 → R) ⟶ ModuleCat.of R (Fin 1 → R) :=
  ModuleCat.ofHom
    { toFun := fun v _ => v 0 + Polynomial.X * v 1
      map_add' := fun u v => by ext _; dsimp; ring
      map_smul' := fun r v => by ext _; dsimp; ring }

noncomputable def p2_lin : ModuleCat.of R (Fin 2 → R) ⟶ ModuleCat.of R (Fin 1 → R) :=
  ModuleCat.ofHom
    { toFun := fun v _ => - v 1
      map_add' := fun u v => by ext _; dsimp; ring
      map_smul' := fun r v => by ext _; dsimp; ring }

@[simp]
lemma s1_lin_apply (v : ModuleCat.of R (Fin 1 → R)) (i : Fin 2) :
    (ModuleCat.Hom.hom s1_lin) v i = if i = 0 then v 0 else 0 := by
  dsimp [s1_lin, baseChange, s_V]
  fin_cases i
  · change (∑ j : Fin 1, Polynomial.C ((![![(1 : ZMod 2)], ![0]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 0 j) * v j) = v 0
    rw [Fin.sum_univ_one]
    rw [show (![![(1 : ZMod 2)], ![0]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 0 0 = 1 from rfl, map_one, one_mul]
  · change (∑ j : Fin 1, Polynomial.C ((![![(1 : ZMod 2)], ![0]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 1 j) * v j) = 0
    rw [Fin.sum_univ_one]
    rw [show (![![(1 : ZMod 2)], ![0]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 1 0 = 0 from rfl, map_zero, zero_mul]

@[simp]
lemma b1_lin_apply (v : ModuleCat.of R (Fin 1 → R)) (i : Fin 2) :
    (ModuleCat.Hom.hom b1_lin) v i = if i = 0 then 0 else v 0 := by
  dsimp [b1_lin, baseChange, b_V]
  fin_cases i
  · change (∑ j : Fin 1, Polynomial.C ((![![(0 : ZMod 2)], ![1]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 0 j) * v j) = 0
    rw [Fin.sum_univ_one]
    rw [show (![![(0 : ZMod 2)], ![1]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 0 0 = 0 from rfl, map_zero, zero_mul]
  · change (∑ j : Fin 1, Polynomial.C ((![![(0 : ZMod 2)], ![1]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 1 j) * v j) = v 0
    rw [Fin.sum_univ_one]
    rw [show (![![(0 : ZMod 2)], ![1]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 1 0 = 1 from rfl, map_one, one_mul]

@[simp]
lemma d0_lin_apply (v : ModuleCat.of R (Fin 1 → R)) (i : Fin 2) :
    (ModuleCat.Hom.hom d0_lin) v i = if i = 0 then Polynomial.X * v 0 else - v 0 := by
  let L0 : ModuleCat.of R (Fin 1 → R) ⟶ ModuleCat.of R (Fin 2 → R) := baseChange.map (P0_V.map .left)
  let R0 : ModuleCat.of R (Fin 1 → R) ⟶ ModuleCat.of R (Fin 2 → R) := baseChange.map (P0_V.map .right)
  have hd : d0_lin = (Polynomial.X : R) • L0 - R0 := rfl
  rw [hd, ModuleCat.hom_sub, ModuleCat.hom_smul]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  dsimp [L0, R0, baseChange, P0_V]
  fin_cases i
  · change Polynomial.X * (∑ j : Fin 1, Polynomial.C ((![![(1 : ZMod 2)], ![0]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 0 j) * v j) -
        ∑ j : Fin 1, Polynomial.C ((![![(0 : ZMod 2)], ![1]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 0 j) * v j =
      Polynomial.X * v 0
    rw [Fin.sum_univ_one, Fin.sum_univ_one,
      show (![![(1 : ZMod 2)], ![0]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 0 0 = 1 from rfl,
      show (![![(0 : ZMod 2)], ![1]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 0 0 = 0 from rfl]
    simp
  · change Polynomial.X * (∑ j : Fin 1, Polynomial.C ((![![(1 : ZMod 2)], ![0]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 1 j) * v j) -
        ∑ j : Fin 1, Polynomial.C ((![![(0 : ZMod 2)], ![1]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 1 j) * v j =
      - v 0
    rw [Fin.sum_univ_one, Fin.sum_univ_one,
      show (![![(1 : ZMod 2)], ![0]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 1 0 = 0 from rfl,
      show (![![(0 : ZMod 2)], ![1]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) 1 0 = 1 from rfl]
    simp

lemma s1_p1 : s1_lin ≫ p1_lin = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => ?_)
  fin_cases i
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, p1_lin, ModuleCat.hom_ofHom,
    LinearMap.coe_mk, AddHom.coe_mk, ModuleCat.hom_id, LinearMap.id_apply]
  erw [s1_lin_apply, s1_lin_apply]
  simp

lemma s1_p2 : s1_lin ≫ p2_lin = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => ?_)
  fin_cases i
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, p2_lin, ModuleCat.hom_ofHom,
    LinearMap.coe_mk, AddHom.coe_mk, ModuleCat.hom_zero, LinearMap.zero_apply]
  erw [s1_lin_apply]
  simp
  rfl

lemma d0_p1 : d0_lin ≫ p1_lin = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => ?_)
  fin_cases i
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, p1_lin, ModuleCat.hom_ofHom,
    LinearMap.coe_mk, AddHom.coe_mk, ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [d0_lin_apply, d0_lin_apply]
  change (if (0 : Fin 2) = 0 then Polynomial.X * v 0 else - v 0) +
      Polynomial.X * (if (1 : Fin 2) = 0 then Polynomial.X * v 0 else - v 0) = 0
  simp

lemma d0_p2 : d0_lin ≫ p2_lin = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => ?_)
  fin_cases i
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, p2_lin, ModuleCat.hom_ofHom,
    LinearMap.coe_mk, AddHom.coe_mk, ModuleCat.hom_id, LinearMap.id_apply]
  rw [d0_lin_apply]
  simp

lemma p1_s1_add_p2_d0 : p1_lin ≫ s1_lin + p2_lin ≫ d0_lin = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => ?_)
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
    Pi.add_apply, p1_lin, p2_lin, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk,
    ModuleCat.hom_id, LinearMap.id_apply]
  let v1 : ModuleCat.of R (Fin 1 → R) := fun _ => v 0 + Polynomial.X * v 1
  let v2 : ModuleCat.of R (Fin 1 → R) := fun _ => - v 1
  change (ModuleCat.Hom.hom s1_lin) v1 i + (ModuleCat.Hom.hom d0_lin) v2 i = v i
  rw [s1_lin_apply, d0_lin_apply]
  fin_cases i <;> simp [v1, v2]

private lemma comp_eq_comp_of_obj_eq {C : Type*} [Category C]
    {X Y A A' B B' : C} (hA : A = A') (hB : B = B')
    (p1 : X = A) (p2 : X = A') (q1 : B = Y) (q2 : B' = Y)
    (f : A ⟶ B) (f' : A' ⟶ B') (hf : HEq f f') :
    eqToHom p1 ≫ f ≫ eqToHom q1 = eqToHom p2 ≫ f' ≫ eqToHom q2 := by
  subst hA; subst hB; cases hf; rfl

private lemma evalOne_constComplexMap_zero {A B : V} (f : A ⟶ B)
    (hA : (evalOneMod.obj (constComplex A)).X 0 = baseChange.obj (A.obj .one))
    (hB : (evalOneMod.obj (constComplex B)).X 0 = baseChange.obj (B.obj .one)) :
    (evalOneMod.map (constComplexMap f)).f 0 =
      eqToHom hA ≫ baseChange.map (f.app .one) ≫ eqToHom hB.symm := by
  let F := (evaluation Limits.WalkingParallelPair FinF2).obj .one ⋙ baseChange
  have pA : (constComplex A).X 0 = A := by simp [constComplex]
  have pB : B = (constComplex B).X 0 := by simp [constComplex]
  have hf : (constComplexMap f).f 0 = eqToHom pA ≫ f ≫ eqToHom pB := by
    dsimp [constComplexMap]
  have hgen : ∀ {X Y : V} (hX : X = A) (hY : B = Y),
      F.map (eqToHom hX ≫ f ≫ eqToHom hY) =
        eqToHom (congrArg F.obj hX) ≫ baseChange.map (f.app .one) ≫ eqToHom (congrArg F.obj hY) := by
    intro X Y hX hY; subst hX; subst hY; simp [F]
  rw [Functor.mapHomologicalComplex_map_f]
  change F.map ((constComplexMap f).f 0) = _
  rw [hf, hgen]
  exact comp_eq_comp_of_obj_eq rfl rfl (congrArg F.obj pA) hA (congrArg F.obj pB) hB.symm _ _ HEq.rfl

lemma evalOne_s_ch_eq :
    (evalOneMod.map s_ch).f 0 = e_S1_one.hom ≫ s1_lin ≫ e_P0_one.inv := by
  dsimp only [s_ch, S1_ch, P0_ch, e_S1_one, e_P0_one, eqToIso]
  rw [evalOne_constComplexMap_zero s_V rfl rfl]
  exact comp_eq_comp_of_obj_eq rfl rfl _ _ _ _ _ _ (by dsimp only [s1_lin]; exact HEq.rfl)

lemma evalOne_b_ch_eq :
    (evalOneMod.map b_ch).f 0 = e_S1_one.hom ≫ b1_lin ≫ e_P0_one.inv := by
  dsimp only [b_ch, S1_ch, P0_ch, e_S1_one, e_P0_one, eqToIso]
  rw [evalOne_constComplexMap_zero b_V rfl rfl]
  exact comp_eq_comp_of_obj_eq rfl rfl _ _ _ _ _ _ (by dsimp only [b1_lin]; exact HEq.rfl)

lemma totDiff_P0_eq :
    (totDiff P0_ch).f 0 = e_P0_zero.hom ≫ d0_lin ≫ e_P0_one.inv := by
  dsimp [totDiff, evalLeftNat, evalRightNat, e_P0_zero, e_P0_one, d0_lin, eqToIso]
  erw [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]
  rfl

lemma s_D_mem_trW : P.trW s_D := by
  let M : CochainComplex ModR ℤ := CochainComplex.mappingCone (totConeMap s_ch)
  have hM_zero : ∀ {n : ℤ}, n ≠ -1 → n ≠ 0 → Limits.IsZero (M.X n) := by
    intro n hn1 hn0
    exact mappingCone_isZero_at (totConeMap s_ch) n
      (totConeObj_S1_zero_at (by omega)) (totConeObj_P0_zero_at hn1 hn0)
  let snd_0 : M.X 0 ⟶ ModuleCat.of R (Fin 2 → R) :=
    (CochainComplex.mappingCone.snd (totConeMap s_ch)).v 0 0 rfl ≫
      (CochainComplex.mappingCone.snd (totDiff P0_ch)).v 0 0 rfl ≫ e_P0_one.hom
  let inj_S1 : ModuleCat.of R (Fin 1 → R) ⟶ M.X (-1) :=
    e_S1_one.inv ≫ (CochainComplex.mappingCone.inr (totDiff S1_ch)).f 0 ≫
      (CochainComplex.mappingCone.inl (totConeMap s_ch)).v 0 (-1) rfl
  let inj_P0 : ModuleCat.of R (Fin 1 → R) ⟶ M.X (-1) :=
    e_P0_zero.inv ≫ (CochainComplex.mappingCone.inl (totDiff P0_ch)).v 0 (-1) rfl ≫
      (CochainComplex.mappingCone.inr (totConeMap s_ch)).f (-1)
  let inv_d : M.X 0 ⟶ M.X (-1) := snd_0 ≫ (p1_lin ≫ inj_S1 + p2_lin ≫ inj_P0)
  have h_inj_S1_d : inj_S1 ≫ M.d (-1) 0 =
      s1_lin ≫ e_P0_one.inv ≫ (CochainComplex.mappingCone.inr (totDiff P0_ch)).f 0 ≫
        (CochainComplex.mappingCone.inr (totConeMap s_ch)).f 0 := by
    dsimp [inj_S1]
    rw [Category.assoc, Category.assoc, CochainComplex.mappingCone.inl_v_d (totConeMap s_ch) 0 (-1) 1 rfl (by omega)]
    rw [Preadditive.comp_sub, Preadditive.comp_sub]
    have hzero : (totConeObj S1_ch).d 0 1 = 0 := (totConeObj_S1_zero_at (by omega)).eq_of_tgt _ _
    rw [hzero, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero, sub_zero]
    rw [← Category.assoc ((CochainComplex.mappingCone.inr (totDiff S1_ch)).f 0),
      totConeMap_inr_f s_ch 0, Category.assoc, evalOne_s_ch_eq, Category.assoc,
      ← Category.assoc e_S1_one.inv e_S1_one.hom, e_S1_one.inv_hom_id, Category.id_comp, Category.assoc]
  have h_inj_P0_d : inj_P0 ≫ M.d (-1) 0 =
      d0_lin ≫ e_P0_one.inv ≫ (CochainComplex.mappingCone.inr (totDiff P0_ch)).f 0 ≫
        (CochainComplex.mappingCone.inr (totConeMap s_ch)).f 0 := by
    dsimp [inj_P0]
    rw [Category.assoc, Category.assoc, CochainComplex.mappingCone.inr_f_d (totConeMap s_ch) (-1) 0]
    rw [← Category.assoc ((CochainComplex.mappingCone.inl (totDiff P0_ch)).v 0 (-1) rfl),
      CochainComplex.mappingCone.inl_v_d (totDiff P0_ch) 0 (-1) 1 rfl (by omega)]
    have hzero : (evalZeroMod.obj P0_ch).d 0 1 = 0 := (evalZeroMod_P0_isZero (by omega)).eq_of_tgt _ _
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
      hzero, Limits.zero_comp, Limits.comp_zero, sub_zero]
    rw [totDiff_P0_eq, Category.assoc, ← Category.assoc e_P0_zero.inv e_P0_zero.hom,
      e_P0_zero.inv_hom_id, Category.id_comp, Category.assoc]
  have h_snd0_d : inv_d ≫ M.d (-1) 0 = 𝟙 (M.X 0) := by
    refine CochainComplex.mappingCone.ext_to (totConeMap s_ch) 0 1 rfl ?_ ?_
    · exact (totConeObj_S1_zero_at (by omega)).eq_of_tgt _ _
    · rw [Category.id_comp]
      refine CochainComplex.mappingCone.ext_to (totDiff P0_ch) 0 1 rfl ?_ ?_
      · exact (evalZeroMod_P0_isZero (by omega)).eq_of_tgt _ _
      · dsimp [inv_d]
        simp only [Category.assoc, Preadditive.add_comp, h_inj_S1_d, h_inj_P0_d, Preadditive.comp_add]
        rw [← Category.assoc ((CochainComplex.mappingCone.inr (totConeMap s_ch)).f 0),
          CochainComplex.mappingCone.inr_f_snd_v, Category.id_comp,
          CochainComplex.mappingCone.inr_f_snd_v, Category.comp_id]
        have hs : snd_0 ≫ (p1_lin ≫ s1_lin + p2_lin ≫ d0_lin) ≫ e_P0_one.inv =
            (CochainComplex.mappingCone.snd (totConeMap s_ch)).v 0 0 rfl ≫
              (CochainComplex.mappingCone.snd (totDiff P0_ch)).v 0 0 rfl := by
          rw [p1_s1_add_p2_d0, Category.id_comp]
          dsimp [snd_0]
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [← hs]
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  have h_d_inv_d : M.d (-1) 0 ≫ inv_d = 𝟙 (M.X (-1)) := by
    refine CochainComplex.mappingCone.ext_from (totConeMap s_ch) 0 (-1) rfl ?_ ?_
    · rw [Category.comp_id]
      refine CochainComplex.mappingCone.ext_from (totDiff S1_ch) 1 0 rfl ?_ ?_
      · exact (evalZeroMod_S1_isZero 1).eq_of_src _ _
      · dsimp [M]
        rw [← Category.assoc ((CochainComplex.mappingCone.inl (totConeMap s_ch)).v 0 (-1) rfl),
          CochainComplex.mappingCone.inl_v_d (totConeMap s_ch) 0 (-1) 1 rfl (by omega),
          Preadditive.sub_comp, Preadditive.comp_sub]
        have hzero : (totConeObj S1_ch).d 0 1 = 0 := (totConeObj_S1_zero_at (by omega)).eq_of_tgt _ _
        rw [hzero, Limits.zero_comp, Limits.zero_comp, Limits.comp_zero, sub_zero, Category.assoc]
        rw [← Category.assoc ((CochainComplex.mappingCone.inr (totDiff S1_ch)).f 0),
          totConeMap_inr_f s_ch 0, Category.assoc, evalOne_s_ch_eq, Category.assoc, Category.assoc]
        dsimp [inv_d, snd_0]
        rw [← Category.assoc ((CochainComplex.mappingCone.inr (totConeMap s_ch)).f 0),
          ← Category.assoc ((CochainComplex.mappingCone.inr (totConeMap s_ch)).f 0),
          CochainComplex.mappingCone.inr_f_snd_v, Category.id_comp,
          ← Category.assoc ((CochainComplex.mappingCone.inr (totDiff P0_ch)).f 0),
          ← Category.assoc ((CochainComplex.mappingCone.inr (totDiff P0_ch)).f 0),
          CochainComplex.mappingCone.inr_f_snd_v, Category.id_comp,
          ← Category.assoc e_P0_one.inv e_P0_one.hom, e_P0_one.inv_hom_id, Category.id_comp,
          Preadditive.comp_add,
          ← Category.assoc s1_lin p1_lin, s1_p1, Category.id_comp,
          ← Category.assoc s1_lin p2_lin, s1_p2, Limits.zero_comp, add_zero]
        dsimp [inj_S1]
        rw [← Category.assoc e_S1_one.hom e_S1_one.inv, e_S1_one.hom_inv_id, Category.id_comp]
    · rw [Category.comp_id]
      refine CochainComplex.mappingCone.ext_from (totDiff P0_ch) 0 (-1) rfl ?_ ?_
      · dsimp [M]
        rw [← Category.assoc ((CochainComplex.mappingCone.inr (totConeMap s_ch)).f (-1)),
          CochainComplex.mappingCone.inr_f_d (totConeMap s_ch) (-1) 0]
        dsimp only [totConeObj]
        rw [← Category.assoc ((CochainComplex.mappingCone.inl (totDiff P0_ch)).v 0 (-1) rfl),
          ← Category.assoc ((CochainComplex.mappingCone.inl (totDiff P0_ch)).v 0 (-1) rfl),
          CochainComplex.mappingCone.inl_v_d (totDiff P0_ch) 0 (-1) 1 rfl (by omega),
          Preadditive.sub_comp]
        have hzero : (evalZeroMod.obj P0_ch).d 0 1 = 0 := (evalZeroMod_P0_isZero (by omega)).eq_of_tgt _ _
        rw [hzero, Limits.zero_comp, Limits.zero_comp, sub_zero, Category.assoc,
          totDiff_P0_eq, Category.assoc, Category.assoc]
        dsimp [inv_d, snd_0]
        rw [← Category.assoc ((CochainComplex.mappingCone.inr (totConeMap s_ch)).f 0),
          ← Category.assoc ((CochainComplex.mappingCone.inr (totConeMap s_ch)).f 0),
          CochainComplex.mappingCone.inr_f_snd_v, Category.id_comp,
          ← Category.assoc ((CochainComplex.mappingCone.inr (totDiff P0_ch)).f 0),
          ← Category.assoc ((CochainComplex.mappingCone.inr (totDiff P0_ch)).f 0),
          CochainComplex.mappingCone.inr_f_snd_v, Category.id_comp,
          Category.assoc d0_lin, Iso.inv_hom_id_assoc, Preadditive.comp_add,
          ← Category.assoc d0_lin p1_lin, d0_p1, Limits.zero_comp, zero_add,
          ← Category.assoc d0_lin p2_lin, d0_p2, Category.id_comp]
        dsimp [inj_P0]
        rw [← Category.assoc e_P0_zero.hom e_P0_zero.inv, e_P0_zero.hom_inv_id, Category.id_comp]
      · exact (evalOneMod_P0_isZero (by omega)).eq_of_src _ _
  have hiso_d : IsIso (M.d (-1) 0) := ⟨inv_d, h_d_inv_d, h_snd0_d⟩
  let H_contr : Homotopy (𝟙 M) 0 :=
    { hom := fun i j =>
        if hij : i = 0 ∧ j = -1 then
          eqToHom (by rw [hij.1]) ≫ inv_d ≫ eqToHom (by rw [hij.2])
        else 0
      zero := fun i j hij => by
        change ¬ (j + 1 = i) at hij
        rw [dif_neg (fun h => hij (by omega))]
      comm := fun i => by
        by_cases hi1 : i = -1
        · subst hi1
          rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from by simp [ComplexShape.up_Rel]),
            prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) from by simp [ComplexShape.up_Rel])]
          rw [dif_pos ⟨rfl, rfl⟩, dif_neg (by omega)]
          simp [h_d_inv_d]
        · by_cases hi0 : i = 0
          · subst hi0
            rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from by simp [ComplexShape.up_Rel]),
              prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from by simp [ComplexShape.up_Rel])]
            rw [dif_neg (by omega), dif_pos ⟨rfl, rfl⟩]
            simp [h_snd0_d]
          · exact (hM_zero hi1 hi0).eq_of_src _ _ }
  have hM_zero_K : Limits.IsZero ((HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).obj M) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    rw [← (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).map_id]
    exact HomotopyCategory.eq_of_homotopy _ _ H_contr
  let C_D : D :=
    ⟨(HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj (CochainComplex.mappingCone s_ch),
      -1, 0, CochainComplex.mappingCone s_ch, ⟨Iso.refl _⟩, fun n hn => mappingCone_isZero_at s_ch n
        (constComplex_isZero S1_V (by omega)) (constComplex_isZero P0_V (by omega))⟩
  let Tcone := CochainComplex.mappingCone.triangleh s_ch
  have hTcone : Tcone ∈ Pretriangulated.distinguishedTriangles :=
    ⟨S1_ch, P0_ch, s_ch, ⟨Iso.refl _⟩⟩
  let g_D : P0_D ⟶ C_D := ⟨Tcone.mor₂⟩
  let h_D : C_D ⟶ S1_D⟦(1 : ℤ)⟧ := ⟨Tcone.mor₃ ≫ (B.ι.commShiftIso (1 : ℤ)).inv.app S1_D⟩
  have hT_D : Triangle.mk s_D g_D h_D ∈ Pretriangulated.distinguishedTriangles := by
    change B.ι.mapTriangle.obj (Triangle.mk s_D g_D h_D) ∈ Pretriangulated.distinguishedTriangles
    let homT : Tcone ⟶ B.ι.mapTriangle.obj (Triangle.mk s_D g_D h_D) :=
      { hom₁ := 𝟙 _
        hom₂ := 𝟙 _
        hom₃ := 𝟙 _
        comm₁ := by
          change Tcone.mor₁ ≫ 𝟙 _ = 𝟙 _ ≫ B.ι.map s_D
          dsimp [Tcone, s_D, S1_D, P0_D]
          rw [Category.comp_id, Category.id_comp]
          rfl
        comm₂ := by
          change Tcone.mor₂ ≫ 𝟙 _ = 𝟙 _ ≫ B.ι.map g_D
          dsimp [g_D]
          erw [Category.comp_id, Category.id_comp]
        comm₃ := by
          change Tcone.mor₃ ≫ (shiftFunctor K (1 : ℤ)).map (𝟙 _) =
            𝟙 _ ≫ B.ι.map h_D ≫ (B.ι.commShiftIso (1 : ℤ)).hom.app S1_D
          dsimp [h_D]
          rw [(shiftFunctor K (1 : ℤ)).map_id]
          erw [Category.comp_id, Category.id_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id] }
    let invT : B.ι.mapTriangle.obj (Triangle.mk s_D g_D h_D) ⟶ Tcone :=
      { hom₁ := 𝟙 _
        hom₂ := 𝟙 _
        hom₃ := 𝟙 _
        comm₁ := by
          change B.ι.map s_D ≫ 𝟙 _ = 𝟙 _ ≫ Tcone.mor₁
          dsimp [Tcone, s_D, S1_D, P0_D]
          rw [Category.comp_id, Category.id_comp]
          rfl
        comm₂ := by
          change B.ι.map g_D ≫ 𝟙 _ = 𝟙 _ ≫ Tcone.mor₂
          dsimp [g_D]
          erw [Category.comp_id, Category.id_comp]
        comm₃ := by
          change (B.ι.map h_D ≫ (B.ι.commShiftIso (1 : ℤ)).hom.app S1_D) ≫
              (shiftFunctor K (1 : ℤ)).map (𝟙 _) =
            𝟙 _ ≫ Tcone.mor₃
          dsimp [h_D]
          rw [(shiftFunctor K (1 : ℤ)).map_id]
          erw [Category.comp_id, Category.id_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id] }
    refine Pretriangulated.isomorphic_distinguished Tcone hTcone _
      { hom := invT
        inv := homT
        hom_inv_id := by
          ext
          · change 𝟙 Tcone.obj₁ ≫ 𝟙 Tcone.obj₁ = 𝟙 Tcone.obj₁; exact Category.id_comp _
          · change 𝟙 Tcone.obj₂ ≫ 𝟙 Tcone.obj₂ = 𝟙 Tcone.obj₂; exact Category.id_comp _
          · change 𝟙 Tcone.obj₃ ≫ 𝟙 Tcone.obj₃ = 𝟙 Tcone.obj₃; exact Category.id_comp _
        inv_hom_id := by
          ext
          · change 𝟙 Tcone.obj₁ ≫ 𝟙 Tcone.obj₁ = 𝟙 Tcone.obj₁; exact Category.id_comp _
          · change 𝟙 Tcone.obj₂ ≫ 𝟙 Tcone.obj₂ = 𝟙 Tcone.obj₂; exact Category.id_comp _
          · change 𝟙 Tcone.obj₃ ≫ 𝟙 Tcone.obj₃ = 𝟙 Tcone.obj₃; exact Category.id_comp _ }
  obtain ⟨eTot⟩ := totConeObj_mappingCone_iso s_ch
  have hPC : P C_D :=
    Limits.IsZero.of_iso hM_zero_K ((HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).mapIso eTot)
  exact ⟨C_D, g_D, h_D, hT_D, hPC⟩

noncomputable def scaleComplex (r : R) (X : CochainComplex ModR ℤ) : X ⟶ X where
  f n := r • 𝟙 (X.X n)
  comm' i j _ := by simp

@[simp]
lemma scaleComplex_one (X : CochainComplex ModR ℤ) :
    scaleComplex (1 : R) X = 𝟙 X := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  simp [scaleComplex]

@[simp]
lemma scaleComplex_mul (r₁ r₂ : R) (X : CochainComplex ModR ℤ) :
    scaleComplex r₁ X ≫ scaleComplex r₂ X = scaleComplex (r₁ * r₂) X := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  dsimp [scaleComplex]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm]

lemma scaleComplex_naturality {X Y : CochainComplex ModR ℤ} (r : R) (φ : X ⟶ Y) :
    scaleComplex r X ≫ φ = φ ≫ scaleComplex r Y := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  simp [scaleComplex]

lemma totConeMap_b_homotopy :
    Nonempty (Homotopy (totConeMap b_ch) (scaleComplex (Polynomial.X : R) (totConeObj S1_ch) ≫ totConeMap s_ch)) := by
  let h_lin : (evalOneMod.obj S1_ch).X 0 ⟶ (evalZeroMod.obj P0_ch).X 0 :=
    e_S1_one.hom ≫ 𝟙 (ModuleCat.of R (Fin 1 → R)) ≫ e_P0_zero.inv
  have h_eq_d0 : b1_lin = - d0_lin + (Polynomial.X : R) • s1_lin := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => ?_)
    simp only [ModuleCat.hom_add, ModuleCat.hom_neg, ModuleCat.hom_smul,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;>
    · erw [b1_lin_apply, d0_lin_apply, s1_lin_apply]
      simp
  refine ⟨{
    hom := fun i j =>
      if hij : i = 0 ∧ j = -1 then
        - (eqToHom (by rw [hij.1]) ≫
            (CochainComplex.mappingCone.snd (totDiff S1_ch)).v 0 0 rfl ≫
            h_lin ≫
            (CochainComplex.mappingCone.inl (totDiff P0_ch)).v 0 (-1) rfl ≫
            eqToHom (by rw [hij.2]))
      else 0
    zero := fun i j hij => by
      change ¬ (j + 1 = i) at hij
      rw [dif_neg (fun h => hij (by omega))]
    comm := fun i => by
      by_cases hi : i = 0
      · subst hi
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from by simp [ComplexShape.up_Rel]),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from by simp [ComplexShape.up_Rel])]
        rw [dif_neg (by omega), dif_pos ⟨rfl, rfl⟩]
        have hzero : (totConeObj S1_ch).d 0 1 = 0 := (totConeObj_S1_zero_at (by omega)).eq_of_tgt _ _
        rw [hzero, Limits.zero_comp, zero_add]
        refine CochainComplex.mappingCone.ext_from (totDiff S1_ch) 1 0 rfl ?_ ?_
        · exact (evalZeroMod_S1_isZero 1).eq_of_src _ _
        · rw [Preadditive.comp_add, totConeMap_inr_f b_ch 0,
            HomologicalComplex.comp_f,
            ← Category.assoc ((CochainComplex.mappingCone.inr (totDiff S1_ch)).f 0)
              ((scaleComplex Polynomial.X (totConeObj S1_ch)).f 0),
            show ((CochainComplex.mappingCone.inr (totDiff S1_ch)).f 0 ≫
              (scaleComplex Polynomial.X (totConeObj S1_ch)).f 0) =
              (Polynomial.X : R) • (CochainComplex.mappingCone.inr (totDiff S1_ch)).f 0 by
              simp [scaleComplex],
            Linear.smul_comp, totConeMap_inr_f s_ch 0]
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Preadditive.neg_comp,
            Preadditive.comp_neg, Category.assoc]
          rw [← Category.assoc ((CochainComplex.mappingCone.inr (totDiff S1_ch)).f 0),
            CochainComplex.mappingCone.inr_f_snd_v, Category.id_comp]
          rw [CochainComplex.mappingCone.inl_v_d (totDiff P0_ch) 0 (-1) 1 rfl (by omega),
            Preadditive.comp_sub]
          have hzeroP : (evalZeroMod.obj P0_ch).d 0 1 = 0 := (evalZeroMod_P0_isZero (by omega)).eq_of_tgt _ _
          rw [hzeroP, Limits.zero_comp, Limits.comp_zero, sub_zero]
          rw [evalOne_b_ch_eq, evalOne_s_ch_eq, ← Category.assoc _ ((totDiff P0_ch).f 0), totDiff_P0_eq]
          dsimp [h_lin]
          simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
          rw [h_eq_d0]
          simp only [Preadditive.add_comp, Preadditive.neg_comp, Preadditive.comp_add,
            Preadditive.comp_neg, Linear.smul_comp, Linear.comp_smul]
      · exact (totConeObj_S1_zero_at hi).eq_of_src _ _ }⟩

noncomputable def endPow {C : Type*} [Category C] {X : C} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | k + 1 => endPow f k ≫ f

lemma functor_map_endPow {C D' : Type*} [Category C] [Category D'] (F : C ⥤ D')
    {X : C} (f : X ⟶ X) (k : ℕ) :
    F.map (endPow f k) = endPow (F.map f) k := by
  induction k with
  | zero => exact F.map_id X
  | succ k ih => simp [endPow, F.map_comp, ih]

lemma end_Q_S1_infinite : Infinite (P.trW.Q.obj S1_D ⟶ P.trW.Q.obj S1_D) := by
  have hiso_s : IsIso (P.trW.Q.map s_D) :=
    Localization.inverts P.trW.Q P.trW s_D s_D_mem_trW
  let τ : P.trW.Q.obj S1_D ⟶ P.trW.Q.obj S1_D :=
    P.trW.Q.map b_D ≫ inv (P.trW.Q.map s_D)
  let φ_X : (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).obj (totConeObj S1_ch) ⟶
      (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).obj (totConeObj S1_ch) :=
    (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).map (scaleComplex Polynomial.X (totConeObj S1_ch))
  have hb_eq : Tot.map (B.ι.map b_D) =
      (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).map (totConeMap b_ch) :=
    Tot_map_eq b_ch
  have hs_eq : Tot.map (B.ι.map s_D) =
      (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).map (totConeMap s_ch) :=
    Tot_map_eq s_ch
  have hTot_b : Tot.map (B.ι.map b_D) = φ_X ≫ Tot.map (B.ι.map s_D) := by
    refine hb_eq.trans ?_
    refine (HomotopyCategory.eq_of_homotopy _ _ totConeMap_b_homotopy.some).trans ?_
    dsimp [φ_X]
    rw [(HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).map_comp]
    exact congrArg (φ_X ≫ ·) hs_eq.symm
  have hTot_s_iso : IsIso (Tot.map (B.ι.map s_D)) :=
    P_trW_isInvertedBy s_D s_D_mem_trW
  have hTotBar_τ : TotBar.map τ = φ_X := by
    have h1 : TotBar.map τ ≫ Tot.map (B.ι.map s_D) = φ_X ≫ Tot.map (B.ι.map s_D) :=
      (congrArg (TotBar.map τ ≫ ·) (TotBar_fac_map s_D).symm).trans
        ((TotBar.map_comp _ _).symm.trans
          ((congrArg TotBar.map (by dsimp [τ]; rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])).trans
            ((TotBar_fac_map b_D).trans hTot_b)))
    haveI : IsIso (Tot.map (B.ι.map s_D)) := hTot_s_iso
    exact (cancel_mono (Tot.map (B.ι.map s_D))).mp h1
  have hTotBar_pow : ∀ k : ℕ, TotBar.map (endPow τ k) =
      (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).map
        (scaleComplex (Polynomial.X ^ k) (totConeObj S1_ch)) := by
    intro k
    induction k with
    | zero =>
      dsimp [endPow]
      refine (TotBar.map_id _).trans ?_
      rw [pow_zero, scaleComplex_one, (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).map_id]
      rfl
    | succ k ih =>
      dsimp [endPow]
      refine (TotBar.map_comp _ _).trans ?_
      have h' : TotBar.map (endPow τ k) ≫ TotBar.map τ =
          (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).map
            (scaleComplex (Polynomial.X ^ k) (totConeObj S1_ch)) ≫ φ_X := by
        rw [ih, hTotBar_τ]
        rfl
      refine h'.trans ?_
      dsimp [φ_X]
      rw [← (HomotopyCategory.quotient ModR (ComplexShape.up ℤ)).map_comp,
        scaleComplex_mul, pow_succ]
  refine Infinite.of_injective (fun k => endPow τ k) fun k l hkl => ?_
  have hmap := congrArg TotBar.map hkl
  rw [hTotBar_pow k, hTotBar_pow l] at hmap
  let h : Homotopy (scaleComplex (Polynomial.X ^ k) (totConeObj S1_ch))
      (scaleComplex (Polynomial.X ^ l) (totConeObj S1_ch)) :=
    HomotopyCategory.homotopyOfEq _ _ hmap
  have hc := h.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from by simp [ComplexShape.up_Rel]),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from by simp [ComplexShape.up_Rel])] at hc
  have hd01 : (totConeObj S1_ch).d 0 1 = 0 := (totConeObj_S1_zero_at (by omega)).eq_of_tgt _ _
  have hdm10 : (totConeObj S1_ch).d (-1) 0 = 0 := (totConeObj_S1_zero_at (by omega)).eq_of_src _ _
  rw [hd01, hdm10, Limits.zero_comp, Limits.comp_zero, zero_add, zero_add] at hc
  have h_inr := congrArg (fun u =>
    e_S1_one.inv ≫ (CochainComplex.mappingCone.inr (totDiff S1_ch)).f 0 ≫
      u ≫ (CochainComplex.mappingCone.snd (totDiff S1_ch)).v 0 0 rfl ≫ e_S1_one.hom) hc
  dsimp [scaleComplex] at h_inr
  simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id,
    ← Category.assoc ((CochainComplex.mappingCone.inr (totDiff S1_ch)).f 0),
    CochainComplex.mappingCone.inr_f_snd_v, e_S1_one.inv_hom_id] at h_inr
  have hval := congrArg (fun f : ModuleCat.of R (Fin 1 → R) ⟶ ModuleCat.of R (Fin 1 → R) =>
    f (fun _ => (1 : R)) 0) h_inr
  simp only [ModuleCat.hom_smul, Pi.smul_apply, ModuleCat.hom_id, LinearMap.id_coe, id_eq,
    smul_eq_mul, mul_one] at hval
  have hdeg := congrArg Polynomial.natDegree hval
  simpa using hdeg

end OMA.P_mo_248753

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248753.main) := by
  intro hmain
  obtain ⟨r, ⟨e⟩⟩ := hmain OMA.P_mo_248753.D OMA.P_mo_248753.P
  let F := (CategoryTheory.Quotient.functor r) ⋙ e.functor
  have hfull : F.Full := CategoryTheory.Functor.Full.comp
    (CategoryTheory.Quotient.functor r) e.functor
  let X0 := e.inverse.obj (OMA.P_mo_248753.P.trW.Q.obj OMA.P_mo_248753.S1_D)
  let X : OMA.P_mo_248753.D := X0.as
  let iX : F.obj X ≅ OMA.P_mo_248753.P.trW.Q.obj OMA.P_mo_248753.S1_D :=
    e.counitIso.app (OMA.P_mo_248753.P.trW.Q.obj OMA.P_mo_248753.S1_D)
  have hfin_Q : Finite (F.obj X ⟶ F.obj X) :=
    Finite.of_surjective F.map hfull.map_surjective
  have hfin_S1 : Finite (OMA.P_mo_248753.P.trW.Q.obj OMA.P_mo_248753.S1_D ⟶
      OMA.P_mo_248753.P.trW.Q.obj OMA.P_mo_248753.S1_D) :=
    Finite.of_equiv (F.obj X ⟶ F.obj X)
      { toFun := fun g => iX.inv ≫ g ≫ iX.hom
        invFun := fun g => iX.hom ≫ g ≫ iX.inv
        left_inv := fun g => by simp
        right_inv := fun g => by simp }
  exact @not_finite _ OMA.P_mo_248753.end_Q_S1_infinite hfin_S1
