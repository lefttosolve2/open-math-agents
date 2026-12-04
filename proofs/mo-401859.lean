import OMAStatements.S_mo_401859

namespace OMA.X_mo_401859

open CategoryTheory CategoryTheory.Limits

abbrev Nn := ℕ →₀ ℚ

noncomputable def V : Bool → ModuleCat.{0} ℚ
  | false => ModuleCat.of ℚ PUnit
  | true => ModuleCat.of ℚ Nn

def B : Type := InducedCategory (ModuleCat.{0} ℚ) V

noncomputable instance : SmallCategory B :=
  inferInstanceAs (Category (InducedCategory (ModuleCat.{0} ℚ) V))

noncomputable instance : Preadditive B :=
  inferInstanceAs (Preadditive (InducedCategory (ModuleCat.{0} ℚ) V))

def oF : B := (false : Bool)
def oT : B := (true : Bool)

noncomputable def eN : Nn ≃ₗ[ℚ] Nn × Nn :=
  (Finsupp.domLCongr Equiv.natSumNatEquivNat.symm).trans (Finsupp.sumFinsuppLEquivProdFinsupp ℚ)

noncomputable def mk {X Y : B} (f : V X →ₗ[ℚ] V Y) : X ⟶ Y :=
  InducedCategory.homMk (ModuleCat.ofHom f)

lemma hom_ext' {X Y : B} {f g : X ⟶ Y}
    (h : ∀ x, (InducedCategory.homEquiv f).hom x = (InducedCategory.homEquiv g).hom x) : f = g := by
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact h

lemma id_oF_eq_zero : (𝟙 oF) = 0 := by
  apply hom_ext'
  intro x
  exact Subsingleton.elim (α := PUnit) _ _

lemma isZero_oF : IsZero oF := by
  rw [IsZero.iff_id_eq_zero]
  exact id_oF_eq_zero

lemma id_oT_ne_zero : (𝟙 oT) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : oT ⟶ oT =>
    ((InducedCategory.homEquiv f).hom (Finsupp.single 0 1 : Nn))) h
  change (Finsupp.single 0 1 : Nn) = 0 at h1
  exact Finsupp.single_ne_zero.2 one_ne_zero h1


lemma B_cases (X : B) : X = oF ∨ X = oT :=
  Bool.rec (motive := fun b : Bool => (b : B) = oF ∨ (b : B) = oT) (Or.inl rfl) (Or.inr rfl) X

noncomputable def bFF : BinaryBicone oF oF where
  pt := oF
  fst := 0
  snd := 0
  inl := 0
  inr := 0
  inl_fst := by rw [id_oF_eq_zero]; simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by rw [id_oF_eq_zero]; simp

noncomputable def bFT : BinaryBicone oF oT where
  pt := oT
  fst := 0
  snd := 𝟙 oT
  inl := 0
  inr := 𝟙 oT
  inl_fst := by rw [id_oF_eq_zero]; simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp

noncomputable def bTF : BinaryBicone oT oF where
  pt := oT
  fst := 𝟙 oT
  snd := 0
  inl := 𝟙 oT
  inr := 0
  inl_fst := by simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by rw [id_oF_eq_zero]; simp

noncomputable def bTT : BinaryBicone oT oT where
  pt := oT
  fst := mk ((LinearMap.fst ℚ Nn Nn).comp eN.toLinearMap)
  snd := mk ((LinearMap.snd ℚ Nn Nn).comp eN.toLinearMap)
  inl := mk (eN.symm.toLinearMap.comp (LinearMap.inl ℚ Nn Nn))
  inr := mk (eN.symm.toLinearMap.comp (LinearMap.inr ℚ Nn Nn))
  inl_fst := by
    apply hom_ext'
    intro x
    change (eN (eN.symm (x, 0))).1 = x
    rw [LinearEquiv.apply_symm_apply]
  inl_snd := by
    apply hom_ext'
    intro x
    change (eN (eN.symm (x, 0))).2 = 0
    simp
  inr_fst := by
    apply hom_ext'
    intro x
    change (eN (eN.symm (0, x))).1 = 0
    simp
  inr_snd := by
    apply hom_ext'
    intro x
    change (eN (eN.symm (0, x))).2 = x
    rw [LinearEquiv.apply_symm_apply]

lemma tFF : bFF.fst ≫ bFF.inl + bFF.snd ≫ bFF.inr = 𝟙 bFF.pt := by
  have h : (0 : oF ⟶ oF) ≫ (0 : oF ⟶ oF) + (0 : oF ⟶ oF) ≫ (0 : oF ⟶ oF) = 𝟙 oF := by
    rw [id_oF_eq_zero, comp_zero, add_zero]
  exact h

lemma tFT : bFT.fst ≫ bFT.inl + bFT.snd ≫ bFT.inr = 𝟙 bFT.pt := by
  have h : (0 : oT ⟶ oF) ≫ (0 : oF ⟶ oT) + 𝟙 oT ≫ 𝟙 oT = 𝟙 oT := by simp
  exact h

lemma tTF : bTF.fst ≫ bTF.inl + bTF.snd ≫ bTF.inr = 𝟙 bTF.pt := by
  have h : 𝟙 oT ≫ 𝟙 oT + (0 : oT ⟶ oF) ≫ (0 : oF ⟶ oT) = 𝟙 oT := by simp
  exact h

lemma tTT : bTT.fst ≫ bTT.inl + bTT.snd ≫ bTT.inr = 𝟙 bTT.pt := by
  apply hom_ext'
  intro x
  change eN.symm ((eN x).1, 0) + eN.symm (0, (eN x).2) = x
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]
  exact eN.symm_apply_apply x


instance : HasBinaryBiproducts B where
  has_binary_biproduct X Y := by
    rcases B_cases X with rfl | rfl <;> rcases B_cases Y with rfl | rfl
    · exact hasBinaryBiproduct_of_total bFF tFF
    · exact hasBinaryBiproduct_of_total bFT tFT
    · exact hasBinaryBiproduct_of_total bTF tTF
    · exact hasBinaryBiproduct_of_total bTT tTT

instance : HasZeroObject B := ⟨⟨oF, isZero_oF⟩⟩

instance : HasFiniteBiproducts B := by
  have : HasFiniteProducts B := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

lemma absorb (X : B) : Nonempty (X ⊞ oT ≅ oT) := by
  rcases B_cases X with rfl | rfl
  · exact ⟨(biprod.uniqueUpToIso oF oT (isBinaryBilimitOfTotal bFT tFT)).symm⟩
  · exact ⟨(biprod.uniqueUpToIso oT oT (isBinaryBilimitOfTotal bTT tTT)).symm⟩

def A : Type := InducedCategory B (fun _ : Unit => oF)

noncomputable instance : SmallCategory A :=
  inferInstanceAs (Category (InducedCategory B (fun _ : Unit => oF)))

noncomputable instance : Preadditive A :=
  inferInstanceAs (Preadditive (InducedCategory B (fun _ : Unit => oF)))

noncomputable def Fi : A ⥤ B := inducedFunctor (fun _ : Unit => oF)

instance : Fi.Full := InducedCategory.full _
instance : Fi.Faithful := InducedCategory.faithful _
instance : Fi.Additive := ⟨fun {_ _ _ _} => rfl⟩

lemma isZero_A (X : A) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  apply InducedCategory.hom_ext
  exact id_oF_eq_zero

noncomputable def bA (X Y : A) : BinaryBicone X Y where
  pt := X
  fst := 0
  snd := 0
  inl := 0
  inr := 0
  inl_fst := (isZero_A X).eq_of_src _ _
  inl_snd := (isZero_A X).eq_of_src _ _
  inr_fst := (isZero_A Y).eq_of_src _ _
  inr_snd := (isZero_A Y).eq_of_src _ _

instance : HasBinaryBiproducts A where
  has_binary_biproduct X Y :=
    hasBinaryBiproduct_of_total (bA X Y) ((isZero_A X).eq_of_src _ _)

instance : HasZeroObject A := ⟨⟨(() : Unit), isZero_A _⟩⟩

instance : HasFiniteBiproducts A := by
  have : HasFiniteProducts A := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

open OMA.S_mo_401859

lemma K0A_sub : Subsingleton (K0 A) := by
  constructor
  intro x y
  induction x using Quotient.inductionOn with
  | h p =>
  induction y using Quotient.inductionOn with
  | h q =>
  exact Quotient.sound ⟨p.1, ⟨(isZero_A _).iso (isZero_A _)⟩⟩

lemma K0B_sub : Subsingleton (K0 B) := by
  constructor
  intro x y
  induction x using Quotient.inductionOn with
  | h p =>
  induction y using Quotient.inductionOn with
  | h q =>
  obtain ⟨e1⟩ := absorb (p.1 ⊞ q.2)
  obtain ⟨e2⟩ := absorb (q.1 ⊞ p.2)
  exact Quotient.sound ⟨oT, ⟨e1.trans e2.symm⟩⟩

theorem X_main :
    ∃ (A B : Type) (_ : SmallCategory A) (_ : SmallCategory B)
      (_ : Preadditive A) (_ : Preadditive B)
      (_ : HasZeroObject A) (_ : HasZeroObject B)
      (_ : HasBinaryBiproducts A) (_ : HasBinaryBiproducts B)
      (_ : HasFiniteBiproducts A) (_ : HasFiniteBiproducts B)
      (F : A ⥤ B) (_ : F.Full) (_ : F.Faithful) (_ : F.Additive),
      Function.Bijective (K0Map F) ∧
      ∃ C : ChainComplex B ℤ,
        ∀ D : ChainComplex A ℤ,
          IsEmpty (HomotopyEquiv C ((F.mapHomologicalComplex _).obj D)) := by
  refine ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Fi,
    inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · haveI := K0A_sub
    have := K0B_sub
    refine ⟨fun x y _ => Subsingleton.elim x y, fun y => ?_⟩
    exact ⟨Quotient.mk _ (((() : Unit) : A), ((() : Unit) : A)), Subsingleton.elim _ _⟩
  · refine ⟨(HomologicalComplex.single B (ComplexShape.down ℤ) 0).obj oT, fun D => ⟨fun e => ?_⟩⟩
    have hc := e.homotopyHomInvId.comm 0
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by simp)] at hc
    simp only [HomologicalComplex.single_obj_d, zero_comp, comp_zero, add_zero, zero_add,
      HomologicalComplex.comp_f, HomologicalComplex.id_f] at hc
    have hz : IsZero (((Fi.mapHomologicalComplex (ComplexShape.down ℤ)).obj D).X 0) :=
      isZero_oF
    rw [hz.eq_of_src (e.inv.f 0) 0, comp_zero] at hc
    apply id_oT_ne_zero
    have hzC : IsZero (((HomologicalComplex.single B (ComplexShape.down ℤ) 0).obj oT).X 0) := by
      rw [IsZero.iff_id_eq_zero]
      exact hc.symm
    exact (IsZero.iff_id_eq_zero _).1
      (hzC.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 oT).symm)

end OMA.X_mo_401859

theorem OMA.solution : type_of% @OMA.S_mo_401859.main := OMA.X_mo_401859.X_main
