import OMAStatements.S_mo_45152
import Mathlib

-- Problem: mo-45152
-- Upstream: https://mathoverflow.net/questions/45152
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex CochainComplex
open scoped ZeroObject
noncomputable section


namespace OMA.Aux_mo_45152

noncomputable section

open OMA.S_mo_45152 Category ComplexShape

abbrev V := ModuleCat.{0} ℚ
abbrev R : V := ModuleCat.of ℚ ℚ
abbrev oneTerm {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    (i : ℤ) (A : C) := (HomologicalComplex.single C (up ℤ) i).obj A

/-- The two-term complex with identity differential in degrees i and i + 1. -/
abbrev disk (i : ℤ) : B :=
  HomologicalComplex.double (𝟙 R) (show (up ℤ).Rel i (i + 1) from rfl)

def diskEquiv (i : ℤ) (K : B) : (disk i ⟶ K) ≃ (R ⟶ K.X i) :=
  (HomologicalComplex.evalCompCoyonedaCorepresentableByDoubleId
    (show (up ℤ).Rel i (i + 1) from rfl) (by omega) R).homEquiv

lemma diskEquiv_apply (i : ℤ) {K : B} (f : disk i ⟶ K) :
    diskEquiv i K f =
      (HomologicalComplex.doubleXIso₀ (𝟙 R) (show (up ℤ).Rel i (i+1) from rfl)).inv
        ≫ f.f i := rfl

abbrev X : B := oneTerm (C := V) 0 R
abbrev Y : B := oneTerm (C := V) (-2) R

def a : X ⟶ disk (-1) :=
  mkHomFromSingle
    (doubleXIso₁ (𝟙 R) (show (up ℤ).Rel (-1) 0 from rfl) (by decide)).inv
    (fun j _ => by rw [double_d_eq_zero₀ _ _ _ _ (by decide)]; simp)

def b : disk (-1) ⟶ disk (-2) :=
  (diskEquiv (-1) _).symm
    (doubleXIso₁ (𝟙 R) (show (up ℤ).Rel (-2) (-1) from rfl) (by decide)).inv

def c : disk (-2) ⟶ Y :=
  (diskEquiv (-2) _).symm (singleObjXSelf (up ℤ) (-2) R).inv

lemma ab : a ≫ b = 0 := by
  apply from_single_hom_ext
  exact (isZero_double_X (𝟙 R) (show (up ℤ).Rel (-2) (-1) from rfl) 0
    (by decide) (by decide)).eq_of_tgt _ _

lemma bc : b ≫ c = 0 := by
  apply (diskEquiv (-1) Y).injective
  exact (isZero_single_obj_X (up ℤ) (-2) R (-1) (by decide)).eq_of_tgt _ _

/-- The outer complex consists of the two disks followed by their last cokernel. -/
abbrev rowX (i : ℤ) : B :=
  if i = -2 then disk (-1) else if i = -1 then disk (-2) else if i = 0 then Y else 0

def rowD (i : ℤ) : rowX i ⟶ rowX (i + 1) := by
  by_cases h : i = -2
  · subst i
    exact b
  by_cases h' : i = -1
  · subst i
    exact c
  exact 0

lemma rowD_eq_zero (i : ℤ) (h : i ≠ -2) (h' : i ≠ -1) : rowD i = 0 := by
  simp [rowD, h, h']

lemma rowD_sq (i : ℤ) : rowD i ≫ rowD (i + 1) = 0 := by
    by_cases h : i = -2
    · subst i
      exact bc
    by_cases h' : i = -1
    · subst i
      change rowD (-1) ≫ rowD 0 = 0
      rw [rowD_eq_zero 0 (by decide) (by decide)]
      exact comp_zero
    rw [rowD_eq_zero _ h h', zero_comp]

abbrev row : CochainComplex B ℤ := CochainComplex.of rowX rowD rowD_sq

lemma row_d_next (i : ℤ) : row.d i (i + 1) = rowD i :=
  CochainComplex.of_d rowX rowD i

def sourceMap : oneTerm (C := B) (-2) X ⟶ row :=
  mkHomFromSingle (show X ⟶ row.X (-2) from a) (by
    intro j hj
    have : j = -1 := hj.symm
    subst j
    change a ≫ row.d (-2) ((-2 : ℤ) + 1) = 0
    rw [row_d_next]
    exact ab)

lemma row_bounded : bounded (q.obj row) := by
  refine ⟨-2, 0, fun i hi => ?_⟩
  change IsZero (rowX i)
  simpa [rowX, show i ≠ -2 by omega, show i ≠ -1 by omega, show i ≠ 0 by omega]
    using (isZero_zero B)

abbrev tailX (n i : ℤ) : B := if n ≤ i then row.X i else 0

def tailXI {n i : ℤ} (h : n ≤ i) : tailX n i ≅ row.X i :=
  eqToIso (if_pos h)

def tailD (n i : ℤ) : tailX n i ⟶ tailX n (i + 1) :=
  if h : n ≤ i then
    (tailXI h).hom ≫ row.d i (i + 1) ≫ (tailXI (show n ≤ i + 1 by omega)).inv
  else 0

lemma tailD_pos {n i : ℤ} (h : n ≤ i) :
    tailD n i = (tailXI h).hom ≫ row.d i (i + 1) ≫
      (tailXI (show n ≤ i + 1 by omega)).inv := dif_pos h

lemma tailD_neg {n i : ℤ} (h : ¬ n ≤ i) : tailD n i = 0 := dif_neg h

abbrev tail (n : ℤ) : CochainComplex B ℤ :=
  CochainComplex.of (tailX n) (tailD n) (by
    intro i
    by_cases h : n ≤ i
    · rw [tailD_pos h, tailD_pos (show n ≤ i + 1 by omega)]
      simp [reassoc_of% (rowD_sq i)]
    · rw [tailD_neg h, zero_comp])

lemma tail_d_next (n i : ℤ) : (tail n).d i (i + 1) = tailD n i :=
  CochainComplex.of_d (tailX n) (tailD n) i

lemma tail_bounded (n : ℤ) : bounded (q.obj (tail n)) := by
  obtain ⟨lo, hi, h⟩ := row_bounded
  refine ⟨lo, hi, fun i hi' => ?_⟩
  change IsZero (tailX n i)
  by_cases hn : n ≤ i
  · have hh : IsZero (row.X i) := h i hi'
    simpa only [tailX, if_pos hn] using hh
  · simpa only [tailX, if_neg hn] using isZero_zero B

def tailIn (n : ℤ) : tail (n + 1) ⟶ tail n :=
  CochainComplex.ofHom
    (fun i => if h : n + 1 ≤ i then (tailXI h).hom ≫ (tailXI (show n ≤ i by omega)).inv else 0)
    (by
      intro i
      rw [tail_d_next, tail_d_next]
      by_cases h : n + 1 ≤ i
      · rw [dif_pos h, dif_pos (show n + 1 ≤ i + 1 by omega),
          tailD_pos (show n ≤ i by omega), tailD_pos h]
        simp
      · rw [dif_neg h, tailD_neg h, zero_comp, zero_comp])

def tailOut (n : ℤ) : tail n ⟶ oneTerm (C := B) n (row.X n) :=
  mkHomToSingle (eqToHom (if_pos (le_refl n))) (by
    intro j hj
    have h : j + 1 = n := hj
    subst n
    rw [tail_d_next, tailD_neg (show ¬ j + 1 ≤ j by omega), zero_comp])

/-- Successive brutal truncations have stalk quotients and split in each degree. -/
abbrev tailSequence (n : ℤ) : ShortComplex (CochainComplex B ℤ) :=
  ShortComplex.mk (tailIn n) (tailOut n) (by
    apply to_single_hom_ext
    simp only [comp_f, zero_f_apply, tailIn, dif_neg (show ¬ n + 1 ≤ n by omega), zero_comp])

def tailSplitting (n i : ℤ) :
    ((tailSequence n).map (eval B (up ℤ) i)).Splitting := by
  by_cases h : n + 1 ≤ i
  · let e : (tail (n+1)).X i ≅ (tail n).X i :=
      tailXI h ≪≫ (tailXI (show n ≤ i by omega)).symm
    have hz := isZero_single_obj_X (up ℤ) n (row.X n) i (by omega)
    have hf : ((tailSequence n).map (eval B (up ℤ) i)).f = e.hom := by
      change (tailIn n).f i = _
      simp only [tailIn, dif_pos h, e, Iso.trans_hom, Iso.symm_hom]
    refine ⟨e.inv, 0, ?_, ?_, ?_⟩
    · rw [hf]
      exact e.hom_inv_id
    · exact hz.eq_of_src _ _
    · rw [hf, comp_zero, add_zero]
      exact e.inv_hom_id
  by_cases hi : i = n
  · subst i
    let e : (tail n).X n ≅ (oneTerm (C := B) n (row.X n)).X n :=
      eqToIso (if_pos (le_refl n)) ≪≫ (singleObjXSelf (up ℤ) n (row.X n)).symm
    have hz : IsZero ((tail (n+1)).X n) := by
      change IsZero (tailX (n+1) n)
      simpa only [tailX, if_neg h] using isZero_zero B
    have hg : ((tailSequence n).map (eval B (up ℤ) n)).g = e.hom := by
      change (tailOut n).f n = _
      rw [tailOut, mkHomToSingle_f]
      rfl
    refine ⟨0, e.inv, hz.eq_of_src _ _, ?_, ?_⟩
    · rw [hg]
      exact e.inv_hom_id
    · rw [hg, zero_comp, zero_add]
      exact e.hom_inv_id
  · have hz₁ : IsZero ((tail (n+1)).X i) := by
      change IsZero (tailX (n+1) i)
      simpa only [tailX, if_neg h] using isZero_zero B
    have hz₂ : IsZero ((tail n).X i) := by
      change IsZero (tailX n i)
      simpa only [tailX, if_neg (show ¬ n ≤ i by omega)] using isZero_zero B
    have hz₃ := isZero_single_obj_X (up ℤ) n (row.X n) i hi
    exact ⟨0, 0, hz₁.eq_of_src _ _, hz₃.eq_of_src _ _, hz₂.eq_of_src _ _⟩

def tailToRow (n : ℤ) : tail n ⟶ row :=
  CochainComplex.ofHom
    (fun i => if h : n ≤ i then (tailXI h).hom else 0)
    (by
      intro i
      rw [tail_d_next]
      by_cases h : n ≤ i
      · rw [dif_pos h, dif_pos (show n ≤ i+1 by omega), tailD_pos h]
        simp
      · rw [dif_neg h, tailD_neg h, zero_comp, zero_comp])

instance : IsIso (tailToRow (-2)) := by
  have : ∀ i : ℤ, IsIso ((tailToRow (-2)).f i) := fun i => by
    change IsIso (if h : -2 ≤ i then (tailXI h).hom else
      (0 : (tail (-2)).X i ⟶ row.X i))
    by_cases h : (-2 : ℤ) ≤ i
    · rw [dif_pos h]
      infer_instance
    · rw [dif_neg h]
      apply IsZero.isIso
      · simpa only [tailX, if_neg h] using isZero_zero B
      · change IsZero (rowX i)
        simpa only [rowX, if_neg (show i ≠ -2 by omega),
          if_neg (show i ≠ -1 by omega), if_neg (show i ≠ 0 by omega)] using isZero_zero B
  exact HomologicalComplex.Hom.isIso_of_components (tailToRow (-2))

instance : IsIso (tailOut 0) := by
  have : ∀ i : ℤ, IsIso ((tailOut 0).f i) := fun i => by
    by_cases hi : i = 0
    · subst i
      rw [tailOut, mkHomToSingle_f]
      infer_instance
    · apply IsZero.isIso
      · change IsZero (tailX 0 i)
        by_cases h : 0 ≤ i
        · simpa only [tailX, if_pos h, rowX, if_neg (show i ≠ -2 by omega),
            if_neg (show i ≠ -1 by omega), if_neg hi] using isZero_zero B
        · simpa only [tailX, if_neg h] using isZero_zero B
      · exact isZero_single_obj_X _ _ _ _ hi
  exact HomologicalComplex.Hom.isIso_of_components (tailOut 0)

abbrev rowObj : Kb := ⟨q.obj row, row_bounded⟩
abbrev tailObj (n : ℤ) : Kb := ⟨q.obj (tail n), tail_bounded n⟩
def tailMap (n : ℤ) : tailObj (n+1) ⟶ tailObj n :=
  ObjectProperty.homMk (q.map (tailIn n))

abbrev G := cones (0 : (0 : B) ⟶ disk (-1)) (0 : (0 : B) ⟶ disk (-2))
abbrev P := G.triangEnvelope

lemma zeroStalk : IsZero (stalk 0 (0 : B)) := by
  rw [IsZero.iff_id_eq_zero]
  apply bounded.ι.map_injective
  rw [CategoryTheory.Functor.map_id bounded.ι, Functor.map_zero bounded.ι]
  exact (IsZero.iff_id_eq_zero _).mp
    (q.map_isZero ((HomologicalComplex.single B (up ℤ) 0).map_isZero (isZero_zero B)))

lemma stalk_mem₁ : G (stalk 0 (disk (-1))) := by
  refine Or.inl ⟨𝟙 _, 0, ?_⟩
  apply (Triangle.distinguished_iff_of_isZero₁ _ zeroStalk).2
  exact inferInstanceAs (IsIso (𝟙 (stalk 0 (disk (-1)))))

lemma stalk_mem₂ : G (stalk 0 (disk (-2))) := by
  refine Or.inr ⟨𝟙 _, 0, ?_⟩
  apply (Triangle.distinguished_iff_of_isZero₁ _ zeroStalk).2
  exact inferInstanceAs (IsIso (𝟙 (stalk 0 (disk (-2)))))

lemma stalk_shift_mem (n : ℤ) (A : B) (h : P (stalk 0 A)) : P (stalk n A) := by
  let e : (stalk 0 A)⟦-n⟧ ≅ stalk n A :=
    ObjectProperty.isoMk bounded ((bounded.ι.commShiftIso (-n)).app _ ≪≫
      ((HomotopyCategory.singleFunctors B).shiftIso (-n) n 0 (by omega)).app A)
  exact P.prop_of_iso e (P.le_shift (-n) _ h)

lemma tailMap_mem (n : ℤ) (hn : P (stalk n (row.X n))) : P.trW (tailMap n) := by
  let T := CochainComplex.trianglehOfDegreewiseSplit (tailSequence n) (tailSplitting n)
  have hT : T ∈ distTriang H :=
    (HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit T).2
      ⟨_, _, ⟨Iso.refl _⟩⟩
  obtain ⟨Z, g, h, hZ⟩ := distinguished_cocone_triangle (tailMap n)
  let U := Triangle.mk (tailMap n) g h
  have hU : bounded.ι.mapTriangle.obj U ∈ distTriang H := hZ
  let e₀ : Z.obj ≅ (stalk n (row.X n)).obj :=
    Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ T hU hT
      (Iso.refl _) (Iso.refl _) (by
        change q.map (tailIn n) ≫ 𝟙 _ = 𝟙 _ ≫ q.map (tailIn n)
        simp))
  let e : Z ≅ stalk n (row.X n) := ObjectProperty.isoMk bounded e₀
  exact ObjectProperty.trW.mk P hZ (P.prop_of_iso e.symm hn)

lemma diskEquiv_symm_f (i : ℤ) {K : B} (f : R ⟶ K.X i) :
    ((diskEquiv i K).symm f).f i =
      (doubleXIso₀ (𝟙 R) (show (up ℤ).Rel i (i+1) from rfl)).hom ≫ f := by
  exact mkHomFromDouble_f₀ (show (up ℤ).Rel i (i+1) from rfl) (by omega)
    f (f ≫ K.d i (i+1)) (by simp) (by simp)

lemma diskEquiv_comp (i : ℤ) {K L : B} (f : disk i ⟶ K) (g : K ⟶ L) :
    diskEquiv i L (f ≫ g) = diskEquiv i K f ≫ g.f i := by
  simp only [diskEquiv_apply, comp_f]
  exact (Category.assoc _ _ _).symm

instance : IsIso (b.f (-1)) := by
  unfold b
  rw [diskEquiv_symm_f]
  infer_instance

instance : IsIso (c.f (-2)) := by
  unfold c
  rw [diskEquiv_symm_f]
  infer_instance

lemma row_eval_zero (i n : ℤ) (hi : i = -1 ∨ i = -2)
    (hn₁ : i ≠ -1 ∨ (n ≠ -2 ∧ n ≠ -1))
    (hn₂ : i ≠ -2 ∨ (n ≠ -1 ∧ n ≠ 0)) : IsZero ((row.X n).X i) := by
  by_cases h : n = -2
  · subst n
    have h₁ : i ≠ -1 := hn₁.resolve_right (by simp)
    exact isZero_double_X _ (show (up ℤ).Rel (-1) 0 from rfl) _ h₁ (by omega)
  by_cases h' : n = -1
  · subst n
    have h₁ : i ≠ -1 := hn₁.resolve_right (by simp)
    have h₂ : i ≠ -2 := hn₂.resolve_right (by simp)
    exact isZero_double_X _ (show (up ℤ).Rel (-2) (-1) from rfl) _ h₂ h₁
  by_cases h'' : n = 0
  · subst n
    exact isZero_single_obj_X _ _ _ _ (hn₂.resolve_right (by simp))
  have hz : row.X n = 0 := by simp only [rowX, if_neg h, if_neg h', if_neg h'']
  rw [hz]
  exact (eval V (up ℤ) i).map_isZero (isZero_zero B)

/-- Evaluation at the first degree of either disk gives an exact complex. -/
lemma row_factor (i n : ℤ) (hi : i = -1 ∨ i = -2)
    (f : R ⟶ (row.X n).X i) (hf : f ≫ (row.d n (n + 1)).f i = 0) :
    ∃ g : R ⟶ (row.X (n - 1)).X i, g ≫ (row.d (n - 1) n).f i = f := by
  by_cases h : i = -1 ∧ n = -2
  · obtain ⟨rfl, rfl⟩ := h
    change f ≫ (row.d (-2) ((-2 : ℤ) + 1)).f (-1) = 0 at hf
    rw [row_d_next] at hf
    have hf' : f = 0 := (cancel_mono (b.f (-1))).1 (hf.trans (by simp))
    exact ⟨0, by rw [zero_comp, hf']⟩
  by_cases h' : i = -1 ∧ n = -1
  · obtain ⟨rfl, rfl⟩ := h'
    refine ⟨f ≫ inv (b.f (-1)), ?_⟩
    change (f ≫ inv (b.f (-1))) ≫ (row.d (-2) ((-2 : ℤ) + 1)).f (-1) = f
    rw [row_d_next]
    change (f ≫ inv (b.f (-1))) ≫ b.f (-1) = f
    simp
  by_cases h'' : i = -2 ∧ n = -1
  · obtain ⟨rfl, rfl⟩ := h''
    change f ≫ (row.d (-1) ((-1 : ℤ) + 1)).f (-2) = 0 at hf
    rw [row_d_next] at hf
    have hf' : f = 0 := (cancel_mono (c.f (-2))).1 (hf.trans (by simp))
    exact ⟨0, by rw [zero_comp, hf']⟩
  by_cases h''' : i = -2 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h'''
    refine ⟨f ≫ inv (c.f (-2)), ?_⟩
    change (f ≫ inv (c.f (-2))) ≫ (row.d (-1) ((-1 : ℤ) + 1)).f (-2) = f
    rw [row_d_next]
    change (f ≫ inv (c.f (-2))) ≫ c.f (-2) = f
    simp
  exact ⟨0, (row_eval_zero i n hi (by omega) (by omega)).eq_of_tgt _ _⟩

lemma row_from_stalk (i n : ℤ) (hi : i = -1 ∨ i = -2)
    (f : oneTerm (C := B) n (disk i) ⟶ row) : q.map f = 0 := by
  let e := singleObjXSelf (up ℤ) n (disk i)
  let u := e.inv ≫ f.f n
  have hu : u ≫ row.d n (n+1) = 0 := by
    change e.inv ≫ f.f n ≫ row.d n (n+1) = 0
    rw [f.comm n (n+1)]
    simp
  obtain ⟨v, hv⟩ := row_factor i n hi (diskEquiv i _ u) (by
    rw [← diskEquiv_comp, hu, diskEquiv_apply, zero_f_apply, comp_zero])
  let g : disk i ⟶ row.X (n-1) := (diskEquiv i _).symm v
  have hg : g ≫ row.d (n-1) n = u := by
    apply (diskEquiv i _).injective
    rw [diskEquiv_comp, Equiv.apply_symm_apply]
    exact hv
  let k : ∀ p q, (up ℤ).Rel q p → ((oneTerm (C := B) n (disk i)).X p ⟶ row.X q) :=
    fun p j _ => if hp : p = n then
      ((oneTerm (C := B) n (disk i)).XIsoOfEq hp).hom ≫
        e.hom ≫ g ≫
          (if hj : n-1 = j then (row.XIsoOfEq hj).hom else 0)
    else 0
  rw [HomotopyCategory.quotient_map_eq_zero_iff]
  have hf : f = Homotopy.nullHomotopicMap' k := by
    apply from_single_hom_ext
    rw [Homotopy.nullHomotopicMap'_f (show (up ℤ).Rel (n-1) n by change n-1+1=n; omega)
      (show (up ℤ).Rel n (n+1) from rfl)]
    rw [show (oneTerm (C := B) n (disk i)).d n (n+1) = 0 from rfl, zero_comp, zero_add]
    change f.f n = k n (n-1) (by change n-1+1=n; omega) ≫ row.d (n-1) n
    simp only [k, dif_pos rfl, XIsoOfEq_rfl, Iso.refl_hom, id_comp, comp_id, Category.assoc, hg, u,
      Iso.hom_inv_id_assoc]
  exact ⟨hf ▸ Homotopy.nullHomotopy' k⟩

lemma sourceMap_nonzero : q.map sourceMap ≠ 0 := by
  intro h
  obtain ⟨h⟩ := (HomotopyCategory.quotient_map_eq_zero_iff sourceMap).mp h
  have hc := h.comm (-2)
  rw [dNext_eq _ (show (up ℤ).Rel (-2) (-1) from rfl),
    prevD_eq _ (show (up ℤ).Rel (-3) (-2) from rfl)] at hc
  have hz : row.d (-3) (-2) = 0 := by
    change row.d (-3) ((-3 : ℤ) + 1) = 0
    rw [row_d_next]
    exact rowD_eq_zero _ (by decide) (by decide)
  rw [hz] at hc
  have ha : sourceMap.f (-2) = 0 := by simpa using hc
  unfold sourceMap at ha
  rw [mkHomFromSingle_f] at ha
  have ha' : a = 0 := (cancel_epi (singleObjXSelf (up ℤ) (-2) X).hom).1
    (ha.trans (by simp))
  have he := congrArg (fun f : X ⟶ disk (-1) => f.f 0) ha'
  change a.f 0 = 0 at he
  unfold a at he
  rw [mkHomFromSingle_f] at he
  let e := singleObjXSelf (up ℤ) 0 R
  let d := doubleXIso₁ (𝟙 R) (show (up ℤ).Rel (-1) 0 from rfl) (by decide)
  have he' : e.hom ≫ d.inv = 0 := he
  have hh := congrArg (fun f => e.inv ≫ f ≫ d.hom) he'
  have hid : (𝟙 R : R ⟶ R) = 0 := by simpa using hh
  exact (show (1 : ℚ) ≠ 0 by decide) (congrArg (fun f : R ⟶ R => f 1) hid)

abbrev shiftedRow : ObjectProperty Kb :=
  (show ObjectProperty Kb from fun A => A = rowObj).shiftClosure ℤ

abbrev vanishes := shiftedRow.leftOrthogonal

instance : vanishes.IsStableUnderRetracts where
  of_retract r h A f hA := by
    have hz := h (r.r ≫ f) hA
    simpa using congrArg (fun g => r.i ≫ g) hz

lemma row_from_stalk_obj (i n : ℤ) (hi : i = -1 ∨ i = -2)
    (f : stalk n (disk i) ⟶ rowObj) : f = 0 := by
  apply bounded.ι.map_injective
  obtain ⟨g, hg⟩ := q.map_surjective (bounded.ι.map f)
  rw [← hg, Functor.map_zero]
  exact row_from_stalk i n hi g

lemma disk_vanishes (i : ℤ) (hi : i = -1 ∨ i = -2) :
    vanishes (stalk 0 (disk i)) := by
  intro A f hA
  obtain ⟨W, m, e, rfl⟩ := hA
  apply (cancel_mono e.hom).1
  rw [zero_comp]
  let adj : CategoryTheory.shiftFunctor Kb (-m) ⊣ CategoryTheory.shiftFunctor Kb m :=
    (shiftEquiv' Kb (-m) m (by omega)).toAdjunction
  obtain ⟨g, hg⟩ := (adj.homEquiv (stalk 0 (disk i)) rowObj).surjective (f ≫ e.hom)
  let d : (stalk 0 (disk i))⟦-m⟧ ≅ stalk m (disk i) :=
    ObjectProperty.isoMk bounded ((bounded.ι.commShiftIso (-m)).app _ ≪≫
      ((HomotopyCategory.singleFunctors B).shiftIso (-m) m 0 (by omega)).app (disk i))
  have hg₀ : g = 0 := by
    apply (cancel_epi d.inv).1
    rw [comp_zero]
    exact row_from_stalk_obj i m hi (d.inv ≫ g)
  rw [← hg, hg₀, Adjunction.homEquiv_unit]
  simp

/-- The two generators and their shifts have no maps to the outer complex. -/
lemma row_orthogonal : P.rightOrthogonal rowObj := by
  have hp : P ≤ vanishes := by
    refine (ObjectProperty.triangEnvelope_le_iff (Q := vanishes) G).2 ?_
    intro C hC
    rcases hC with ⟨g, h, hT⟩ | ⟨g, h, hT⟩
    · have : IsIso g := (Triangle.distinguished_iff_of_isZero₁ _ zeroStalk).1 hT
      exact vanishes.prop_of_iso (asIso g) (disk_vanishes (-1) (Or.inl rfl))
    · have : IsIso g := (Triangle.distinguished_iff_of_isZero₁ _ zeroStalk).1 hT
      exact vanishes.prop_of_iso (asIso g) (disk_vanishes (-2) (Or.inr rfl))
  intro A f hA
  exact hp _ hA f ⟨rowObj, 0, (shiftFunctorZero Kb ℤ).symm.app rowObj, rfl⟩

def sourceObjMap : stalk (-2) X ⟶ rowObj := ObjectProperty.homMk (q.map sourceMap)

lemma sourceObjMap_nonzero : sourceObjMap ≠ 0 := by
  intro h
  apply sourceMap_nonzero
  have hh := congrArg (fun f => bounded.ι.map f) h
  rw [Functor.map_zero] at hh
  exact hh

def startIso : (stalk 0 X)⟦(2 : ℤ)⟧ ≅ stalk (-2) X :=
  ObjectProperty.isoMk bounded ((bounded.ι.commShiftIso (2 : ℤ)).app _ ≪≫
    ((HomotopyCategory.singleFunctors B).shiftIso 2 (-2) 0 (by decide)).app X)

def endIso : tailObj 0 ≅ stalk 0 Y :=
  ObjectProperty.isoMk bounded (q.mapIso (asIso (tailOut 0)))

def rowIso : tailObj (-2) ≅ rowObj :=
  ObjectProperty.isoMk bounded (q.mapIso (asIso (tailToRow (-2))))

lemma localized_tail₁ : IsIso (P.trW.Q.map (tailMap (-2))) :=
  P.trW.Q_inverts _ (tailMap_mem (-2) (stalk_shift_mem (-2) _
    (G.le_triangEnvelope _ stalk_mem₁)))

lemma localized_tail₂ : IsIso (P.trW.Q.map (tailMap (-1))) :=
  P.trW.Q_inverts _ (tailMap_mem (-1) (stalk_shift_mem (-1) _
    (G.le_triangEnvelope _ stalk_mem₂)))

end

end OMA.Aux_mo_45152

theorem OMA.solution : type_of% @OMA.S_mo_45152.main := by
  open OMA.Aux_mo_45152 OMA.S_mo_45152 in
  refine ⟨disk (-1), disk (-2), X, Y, ?_⟩
  open OMA.Aux_mo_45152 OMA.S_mo_45152 in
  let L := P.trW.Q
  open OMA.Aux_mo_45152 OMA.S_mo_45152 in
  have : IsIso (L.map (tailMap (-2))) := localized_tail₁
  open OMA.Aux_mo_45152 OMA.S_mo_45152 in
  have : IsIso (L.map (tailMap (-1))) := localized_tail₂
  open OMA.Aux_mo_45152 OMA.S_mo_45152 in
  let e : L.obj (stalk 0 Y) ≅ L.obj rowObj :=
    (L.mapIso endIso).symm ≪≫ asIso (L.map (tailMap (-1))) ≪≫
      asIso (L.map (tailMap (-2))) ≪≫ L.mapIso rowIso
  open OMA.Aux_mo_45152 OMA.S_mo_45152 in
  refine ⟨(L.mapIso startIso).hom ≫ L.map sourceObjMap ≫ e.inv, ?_⟩
  open OMA.Aux_mo_45152 OMA.S_mo_45152 in
  intro h
  have hz : L.map sourceObjMap = 0 := by
    simpa using congrArg (fun f => (L.mapIso startIso).inv ≫ f ≫ e.hom) h
  apply sourceObjMap_nonzero
  apply (ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated
    row_orthogonal L (stalk (-2) X)).injective
  simpa only [Functor.map_zero] using hz
