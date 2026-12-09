import OMAStatements.S_mo_336297

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace Disproof336297

open OMA.S_mo_336297 ZeroObject

universe w

/-! ### 1. The 10-point Alexandrov poset `TenPt` and its open-set lattice -/

inductive TenPt : Type
  | p (b : Bool) : TenPt
  | t (l : Fin 4) : TenPt
  | m (i : Fin 4) : TenPt
  deriving DecidableEq

def leTenB : TenPt → TenPt → Bool
  | .p b, .p b' => b == b'
  | .p _, .t _ => true
  | .p _, .m _ => true
  | .t l, .t l' => l == l'
  | .t l, .m i => l != i
  | .m i, .m i' => i == i'
  | _, _ => false

instance : PartialOrder TenPt where
  le x y := leTenB x y = true
  le_refl x := by cases x <;> simp [leTenB]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [leTenB]
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp_all [leTenB]

lemma leTen_iff (a b : TenPt) : (a ≤ b) ↔ leTenB a b = true := Iff.rfl

instance : TopologicalSpace TenPt where
  IsOpen s := ∀ x y : TenPt, x ≤ y → y ∈ s → x ∈ s
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hs ht x y hxy h := ⟨hs x y hxy h.1, ht x y hxy h.2⟩
  isOpen_sUnion _ hS x y hxy := fun ⟨s, hs, hy⟩ => ⟨s, hs, hS s hs x y hxy hy⟩

def prinOpen (x : TenPt) : Opens TenPt :=
  ⟨{y : TenPt | y ≤ x}, fun _ _ hab hbx => le_trans hab hbx⟩

lemma mem_prinOpen_iff (x y : TenPt) : y ∈ prinOpen x ↔ y ≤ x := Iff.rfl

lemma mem_iff_prinOpen_le (U : Opens TenPt) (x : TenPt) : x ∈ U ↔ prinOpen x ≤ U :=
  ⟨fun hx y hy => U.isOpen y x hy hx, fun h => h (le_refl x)⟩

lemma prinOpen_m_inj {i j : Fin 4} (h : prinOpen (.m i) = prinOpen (.m j)) : i = j := by
  have hm : TenPt.m i ∈ prinOpen (.m j) := by rw [← h]; exact le_refl (TenPt.m i)
  have hle : leTenB (.m i) (.m j) = true := hm
  simpa [leTenB] using hle

def W0 : Opens TenPt := prinOpen (.p false) ⊔ prinOpen (.p true)
def pairT (r s : Fin 4) : Opens TenPt := prinOpen (.t r) ⊔ prinOpen (.t s)
def V01 : Opens TenPt := prinOpen (.m 0) ⊔ prinOpen (.m 1)
def V012 : Opens TenPt := V01 ⊔ prinOpen (.m 2)

lemma prinOpen_p_inter : prinOpen (.p false) ⊓ prinOpen (.p true) = ⊥ := by
  refine SetLike.ext fun x => ?_
  cases x with
  | p b => cases b <;> simp [mem_prinOpen_iff, leTen_iff, leTenB]
  | t l => simp [mem_prinOpen_iff, leTen_iff, leTenB]
  | m i => simp [mem_prinOpen_iff, leTen_iff, leTenB]

lemma prinOpen_t_inter {r s : Fin 4} (hrs : r ≠ s) :
    prinOpen (.t r) ⊓ prinOpen (.t s) = W0 := by
  refine SetLike.ext fun x => ?_
  cases x with
  | p b => cases b <;> simp [W0, mem_prinOpen_iff, leTen_iff, leTenB]
  | t l =>
    simp only [Opens.mem_inf, mem_prinOpen_iff, leTen_iff, W0, Opens.mem_sup, leTenB]
    constructor
    · rintro ⟨hr, hs⟩
      have h1 : l = r := by simpa using hr
      have h2 : l = s := by simpa using hs
      exact False.elim (hrs (h1.symm.trans h2))
    · rintro (h | h) <;> simp at h
  | m i => simp [W0, mem_prinOpen_iff, leTen_iff, leTenB]

lemma fin4_compl_pair :
    ∀ i j : Fin 4, i ≠ j →
      ∃ r s : Fin 4, r ≠ s ∧ ∀ l : Fin 4, (l ≠ i ∧ l ≠ j) ↔ (l = r ∨ l = s) := by
  decide

lemma fin4_compl_triple :
    ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ∃ l₀ : Fin 4, ∀ l : Fin 4, (l ≠ i ∧ l ≠ j ∧ l ≠ k) ↔ l = l₀ := by
  decide

lemma prinOpen_m_inter_eq_pairT {i j : Fin 4} (hij : i ≠ j) :
    ∃ (r s : Fin 4), r ≠ s ∧ prinOpen (.m i) ⊓ prinOpen (.m j) = pairT r s := by
  obtain ⟨r, s, hrs, hcompl⟩ := fin4_compl_pair i j hij
  refine ⟨r, s, hrs, ?_⟩
  refine SetLike.ext fun x => ?_
  cases x with
  | p b => simp [pairT, mem_prinOpen_iff, leTen_iff, leTenB]
  | t l => simpa [pairT, mem_prinOpen_iff, leTen_iff, leTenB] using hcompl l
  | m k =>
    simp only [Opens.mem_inf, pairT, Opens.mem_sup, mem_prinOpen_iff, leTen_iff, leTenB,
      beq_iff_eq, Bool.false_eq_true, or_self, iff_false, not_and]
    intro hki hkj
    exact hij (hki.symm.trans hkj)

lemma prinOpen_m_triple_inter {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ l : Fin 4, prinOpen (.m i) ⊓ prinOpen (.m j) ⊓ prinOpen (.m k) = prinOpen (.t l) := by
  obtain ⟨l₀, hcompl⟩ := fin4_compl_triple i j k hij hik hjk
  refine ⟨l₀, ?_⟩
  refine SetLike.ext fun x => ?_
  cases x with
  | p b => simp [mem_prinOpen_iff, leTen_iff, leTenB]
  | t l => simpa [mem_prinOpen_iff, leTen_iff, leTenB, and_assoc] using hcompl l
  | m q =>
    simp only [Opens.mem_inf, mem_prinOpen_iff, leTen_iff, leTenB, beq_iff_eq,
      Bool.false_eq_true, iff_false, not_and]
    intro hq _
    exact hij (hq.1.symm.trans hq.2)

lemma V01_inter_U2_eq :
    V01 ⊓ prinOpen (.m 2) =
      (prinOpen (.m 0) ⊓ prinOpen (.m 2)) ⊔ (prinOpen (.m 1) ⊓ prinOpen (.m 2)) := by
  refine SetLike.ext fun x => ?_
  simp only [V01, Opens.mem_inf, Opens.mem_sup]
  tauto

lemma V012_inter_U3_eq :
    V012 ⊓ prinOpen (.m 3) = pairT 0 1 ⊔ prinOpen (.t 2) := by
  refine SetLike.ext fun x => ?_
  cases x with
  | p b => simp [V012, V01, pairT, mem_prinOpen_iff, leTen_iff, leTenB]
  | t l =>
    have hfin : ∀ l : Fin 4, ((l ≠ 0 ∨ l ≠ 1) ∨ l ≠ 2) ∧ l ≠ 3 ↔ (l = 0 ∨ l = 1) ∨ l = 2 := by
      decide
    simpa [V012, V01, pairT, mem_prinOpen_iff, leTen_iff, leTenB] using hfin l
  | m k =>
    have hfin : ∀ k : Fin 4, ¬ (((k = 0 ∨ k = 1) ∨ k = 2) ∧ k = 3) := by decide
    simpa [V012, V01, pairT, mem_prinOpen_iff, leTen_iff, leTenB] using hfin k

lemma V012_sup_U3_eq_top : V012 ⊔ prinOpen (.m 3) = ⊤ := by
  refine SetLike.ext fun x => ?_
  simp only [Opens.mem_top, iff_true]
  cases x with
  | p b => exact Or.inr ((mem_prinOpen_iff _ _).mpr (by simp [leTen_iff, leTenB]))
  | t l =>
    fin_cases l
    · exact Or.inr ((mem_prinOpen_iff _ _).mpr (by simp [leTen_iff, leTenB]))
    · exact Or.inr ((mem_prinOpen_iff _ _).mpr (by simp [leTen_iff, leTenB]))
    · exact Or.inr ((mem_prinOpen_iff _ _).mpr (by simp [leTen_iff, leTenB]))
    · exact Or.inl (Or.inl (Or.inl ((mem_prinOpen_iff _ _).mpr (by simp [leTen_iff, leTenB]))))
  | m i =>
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl (le_refl (TenPt.m 0))))
    · exact Or.inl (Or.inl (Or.inr (le_refl (TenPt.m 1))))
    · exact Or.inl (Or.inr (le_refl (TenPt.m 2)))
    · exact Or.inr (le_refl (TenPt.m 3))

def Umax : OpenCover TenPt :=
  ⟨Set.range (fun i : Fin 4 => prinOpen (.m i)), by
    apply le_antisymm le_top
    intro x _
    have hmem : x ∈ V012 ⊔ prinOpen (.m 3) := by rw [V012_sup_U3_eq_top]; trivial
    rw [Opens.mem_sSup]
    rcases hmem with ((h0 | h1) | h2) | h3
    · exact ⟨prinOpen (.m 0), ⟨0, rfl⟩, h0⟩
    · exact ⟨prinOpen (.m 1), ⟨1, rfl⟩, h1⟩
    · exact ⟨prinOpen (.m 2), ⟨2, rfl⟩, h2⟩
    · exact ⟨prinOpen (.m 3), ⟨3, rfl⟩, h3⟩⟩

def uMaxElem (i : Fin 4) : Umax.1 := ⟨prinOpen (.m i), ⟨i, rfl⟩⟩

lemma uMaxElem_surj (u : Umax.1) : ∃ i : Fin 4, u = uMaxElem i := by
  rcases u with ⟨_, i, rfl⟩
  exact ⟨i, rfl⟩

lemma exists_refinement_to_Umax (U : OpenCover TenPt) :
    ∃ (ρ : Umax.1 → U.1), ∀ u : Umax.1, u.1 ≤ (ρ u).1 := by
  have hpick : ∀ i : Fin 4, ∃ v : U.1, prinOpen (.m i) ≤ v.1 := by
    intro i
    have hm : TenPt.m i ∈ sSup U.1 := by rw [U.2]; trivial
    rw [Opens.mem_sSup] at hm
    obtain ⟨V, hVU, hmV⟩ := hm
    exact ⟨⟨V, hVU⟩, (mem_iff_prinOpen_le V (.m i)).mp hmV⟩
  choose ρi hρi using hpick
  refine ⟨fun u => ρi (uMaxElem_surj u).choose, fun u => ?_⟩
  calc u.1 = (uMaxElem (uMaxElem_surj u).choose).1 :=
        congrArg Subtype.val (uMaxElem_surj u).choose_spec
    _ ≤ (ρi (uMaxElem_surj u).choose).1 := hρi _

lemma opens_pi_eq_iInf {α : Type} [HasProductsOfShape α (Opens TenPt)] (f : α → Opens TenPt) :
    (∏ᶜ f : Opens TenPt) = ⨅ a, f a := by
  apply le_antisymm
  · exact le_iInf fun a => leOfHom (Pi.π f a)
  · exact leOfHom (Pi.lift fun a => homOfLE (iInf_le f a))

lemma cech_pi_eq_of_proj {ι : Type} (F : ι → AddCommGrpCat.{w})
    (x y : (∏ᶜ F : AddCommGrpCat.{w})) (h : ∀ a, Pi.π F a x = Pi.π F a y) : x = y := by
  let iso := Limits.limit.isoLimitCone (AddCommGrpCat.HasLimit.productLimitCone.{0, w} F)
  apply iso.addCommGroupIsoToAddEquiv.injective
  funext a
  exact h a

abbrev Pair4 := { p : Fin 4 × Fin 4 // p.1 < p.2 }

lemma card_Pair4 : Fintype.card Pair4 = 6 := by decide

lemma pair_prod_eq_inf (x : Fin 2 → Umax.1) :
    (∏ᶜ (Subtype.val ∘ x) : Opens TenPt) = (x 0).1 ⊓ (x 1).1 := by
  rw [opens_pi_eq_iInf]
  apply le_antisymm
  · exact le_inf (iInf_le _ 0) (iInf_le _ 1)
  · refine le_iInf fun a => ?_
    fin_cases a
    · exact inf_le_left
    · exact inf_le_right

/-! ### 2. Abstract Čech cohomology lower bound for any presheaf `P` vanishing on `Umax` -/

section AbstractCech

variable (P : (Opens TenPt)ᵒᵖ ⥤ AddCommGrpCat.{1})

lemma P_map_map {A B C : Opens TenPt} (hAB : A ≤ B) (hBC : B ≤ C) (v : P.obj (op C)) :
    P.map (homOfLE hAB).op (P.map (homOfLE hBC).op v) =
      P.map (homOfLE (hAB.trans hBC)).op v := by
  have h : P.map (homOfLE hBC).op ≫ P.map (homOfLE hAB).op =
      P.map (homOfLE (hAB.trans hBC)).op := by
    rw [← P.map_comp]
    rfl
  exact ConcreteCategory.congr_hom h v

noncomputable abbrev cechCosimp (U : OpenCover TenPt) : CosimplicialObject AddCommGrpCat.{1} :=
  (FormalCoproduct.cosimplicialObjectFunctor
    (FormalCoproduct.mk U.1 (Subtype.val : U.1 → Opens TenPt)).cech).obj P

noncomputable abbrev cechComplex (U : OpenCover TenPt) : CochainComplex AddCommGrpCat.{1} ℕ :=
  (cechComplexFunctor (A := AddCommGrpCat.{1}) (Subtype.val : U.1 → Opens TenPt)).obj P

noncomputable abbrev cechC (U : OpenCover TenPt) (n : ℕ) : AddCommGrpCat.{1} :=
  (cechComplex P U).X n

noncomputable def cechProj {U : OpenCover TenPt} {n : ℕ} (x : Fin (n + 1) → U.1) :
    cechC P U n ⟶ P.obj (op (∏ᶜ (Subtype.val ∘ x))) :=
  Pi.π (fun i : ((FormalCoproduct.mk U.1 (Subtype.val : U.1 → Opens TenPt)).cech.rightOp.obj
      (SimplexCategory.mk n)).unop.I =>
    P.obj (op (((FormalCoproduct.mk U.1 (Subtype.val : U.1 → Opens TenPt)).cech.rightOp.obj
      (SimplexCategory.mk n)).unop.obj i))) x

lemma cechC_ext {U : OpenCover TenPt} {n : ℕ} (α β : cechC P U n)
    (h : ∀ x : Fin (n + 1) → U.1, cechProj P x α = cechProj P x β) : α = β :=
  cech_pi_eq_of_proj _ α β h

lemma cechProj_congr {U : OpenCover TenPt} {n : ℕ} {x y : Fin (n + 1) → U.1}
    (hxy : x = y) (α : cechC P U n) (W : Opens TenPt)
    (hx : W ≤ ∏ᶜ (Subtype.val ∘ x)) (hy : W ≤ ∏ᶜ (Subtype.val ∘ y)) :
    P.map (homOfLE hx).op (cechProj P x α) = P.map (homOfLE hy).op (cechProj P y α) := by
  subst hxy
  rfl

noncomputable def cechCosimpMap {U V : OpenCover TenPt}
    (τ : V.1 → U.1) (hτ : ∀ v : V.1, v.1 ≤ (τ v).1) :
    cechCosimp P U ⟶ cechCosimp P V :=
  Functor.whiskerRight
    (FormalCoproduct.cechFunctor.map (refinementFP τ hτ)).rightOp
    ((FormalCoproduct.evalOp.{0} (Opens TenPt) AddCommGrpCat.{1}).obj P)

noncomputable def cechRefinementChainMap {U V : OpenCover TenPt}
    (τ : V.1 → U.1) (hτ : ∀ v : V.1, v.1 ≤ (τ v).1) :
    cechComplex P U ⟶ cechComplex P V :=
  (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{1}).map (cechCosimpMap P τ hτ)

lemma cechRefinementChainMap_proj {U V : OpenCover TenPt}
    (τ : V.1 → U.1) (hτ : ∀ v : V.1, v.1 ≤ (τ v).1) (n : ℕ)
    (y : Fin (n + 1) → V.1) (α : cechC P U n) :
    cechProj P y ((cechRefinementChainMap P τ hτ).f n α) =
      P.map (homOfLE (by
        rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
        exact le_iInf fun a => (iInf_le _ a).trans (hτ (y a)))).op
        (cechProj P (τ ∘ y) α) := by
  have hmor : (cechRefinementChainMap P τ hτ).f n ≫ cechProj P y =
      cechProj P (τ ∘ y) ≫ P.map (homOfLE (by
        rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
        exact le_iInf fun a => (iInf_le _ a).trans (hτ (y a)))).op := by
    let y' : ((FormalCoproduct.mk V.1 (Subtype.val : V.1 → Opens TenPt)).cech.rightOp.obj
        (SimplexCategory.mk n)).unop.I := y
    have hl := limit.lift_π
      (Fan.mk (cechC P U n) fun i =>
        Pi.π (fun j : ((FormalCoproduct.mk U.1 (Subtype.val : U.1 → Opens TenPt)).cech.rightOp.obj
            (SimplexCategory.mk n)).unop.I =>
          P.obj (op (((FormalCoproduct.mk U.1 (Subtype.val : U.1 → Opens TenPt)).cech.rightOp.obj
            (SimplexCategory.mk n)).unop.obj j)))
          (((FormalCoproduct.cechFunctor.map (refinementFP τ hτ)).rightOp.app
            (SimplexCategory.mk n)).unop.f i) ≫
        P.map (((FormalCoproduct.cechFunctor.map (refinementFP τ hτ)).rightOp.app
          (SimplexCategory.mk n)).unop.φ i).op)
      (Discrete.mk y')
    exact hl.trans (by
      dsimp [cechProj, Fan.mk, refinementFP, FormalCoproduct.powerMap, FormalCoproduct.cechFunctor]
      congr 2)
  exact ConcreteCategory.congr_hom hmor α

lemma cech_X0_Umax_subsingleton
    (hU : ∀ i : Fin 4, Subsingleton (P.obj (op (prinOpen (.m i))))) :
    Subsingleton (cechC P Umax 0) := by
  refine ⟨fun x y => cechC_ext P x y fun a => ?_⟩
  obtain ⟨j, hj⟩ := uMaxElem_surj (a 0)
  have hprod : (∏ᶜ (Subtype.val ∘ a) : Opens TenPt) = prinOpen (.m j) := by
    rw [opens_pi_eq_iInf]
    apply le_antisymm
    · exact (iInf_le _ 0).trans (by change (a 0).1 ≤ _; rw [hj]; exact le_refl _)
    · exact le_iInf fun k => by
        fin_cases k
        change prinOpen (.m j) ≤ (a 0).1
        rw [hj]
        exact le_refl _
  have : Subsingleton (P.obj (op (∏ᶜ (Subtype.val ∘ a)))) := by
    rw [hprod]
    exact hU j
  exact Subsingleton.elim _ _

lemma cech_cosimp_δ_proj (U : OpenCover TenPt) (x : Fin 3 → U.1) (j : Fin 3) :
    (cechCosimp P U).δ j ≫ cechProj P x =
      cechProj P (x ∘ Fin.succAbove j) ≫
        P.map (homOfLE (by
          rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
          exact le_iInf fun a => iInf_le _ (Fin.succAbove j a))).op := by
  let FU := (FormalCoproduct.mk U.1 (Subtype.val : U.1 → Opens TenPt)).cech.rightOp
  let x' : (FU.obj (SimplexCategory.mk 2)).unop.I := x
  have hl := limit.lift_π
    (Fan.mk (cechC P U 1) fun i =>
      Pi.π (fun k : (FU.obj (SimplexCategory.mk 1)).unop.I =>
        P.obj (op ((FU.obj (SimplexCategory.mk 1)).unop.obj k)))
        ((FU.map (SimplexCategory.δ j)).unop.f i) ≫
      P.map ((FU.map (SimplexCategory.δ j)).unop.φ i).op)
    (Discrete.mk x')
  exact hl.trans (by
    dsimp [cechProj, FU, Fan.mk, FormalCoproduct.mapPower, FormalCoproduct.cech]
    congr 2)

lemma cech_d12_proj (U : OpenCover TenPt) (α : cechC P U 1) (x : Fin 3 → U.1) :
    cechProj P x ((cechComplex P U).d 1 2 α) =
      P.map (homOfLE (by
        rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
        exact le_iInf fun a => iInf_le _ (Fin.succAbove 0 a))).op
        (cechProj P (x ∘ Fin.succAbove 0) α) -
      P.map (homOfLE (by
        rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
        exact le_iInf fun a => iInf_le _ (Fin.succAbove 1 a))).op
        (cechProj P (x ∘ Fin.succAbove 1) α) +
      P.map (homOfLE (by
        rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
        exact le_iInf fun a => iInf_le _ (Fin.succAbove 2 a))).op
        (cechProj P (x ∘ Fin.succAbove 2) α) := by
  have hd : (cechComplex P U).d 1 2 =
      (cechCosimp P U).δ 0 - (cechCosimp P U).δ 1 + (cechCosimp P U).δ 2 := by
    change AlgebraicTopology.AlternatingCofaceMapComplex.objD (cechCosimp P U) 1 = _
    rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow, sub_eq_add_neg]
    rfl
  let px : (cechCosimp P U).obj (SimplexCategory.mk 2) ⟶ P.obj (op (∏ᶜ (Subtype.val ∘ x))) :=
    cechProj P x
  have hmor0 : ((cechCosimp P U).δ 0 - (cechCosimp P U).δ 1 + (cechCosimp P U).δ 2) ≫ px =
      cechProj P (x ∘ Fin.succAbove 0) ≫ P.map (homOfLE (by
        rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
        exact le_iInf fun a => iInf_le _ (Fin.succAbove 0 a))).op -
      cechProj P (x ∘ Fin.succAbove 1) ≫ P.map (homOfLE (by
        rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
        exact le_iInf fun a => iInf_le _ (Fin.succAbove 1 a))).op +
      cechProj P (x ∘ Fin.succAbove 2) ≫ P.map (homOfLE (by
        rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
        exact le_iInf fun a => iInf_le _ (Fin.succAbove 2 a))).op := by
    rw [Preadditive.add_comp, Preadditive.sub_comp]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· - ·) (cech_cosimp_δ_proj P U x 0) (cech_cosimp_δ_proj P U x 1))
      (cech_cosimp_δ_proj P U x 2)
  have hmor : (cechComplex P U).d 1 2 ≫ cechProj P x = _ :=
    (congrArg (· ≫ cechProj P x) hd).trans hmor0
  exact ConcreteCategory.congr_hom hmor α

lemma cech_kill_through_uMax
    (hU : ∀ i : Fin 4, Subsingleton (P.obj (op (prinOpen (.m i)))))
    {A C : Opens TenPt} (u : Umax.1)
    (hAu : A ≤ u.1) (huC : u.1 ≤ C) (v : P.obj (op C)) :
    P.map (homOfLE (hAu.trans huC)).op v = 0 := by
  rw [← P_map_map P hAu huC]
  obtain ⟨j, hj⟩ := uMaxElem_surj u
  have : Subsingleton (P.obj (op u.1)) := by rw [hj]; exact hU j
  have hz0 : P.map (homOfLE huC).op v = 0 := Subsingleton.elim _ _
  rw [hz0, map_zero]

lemma cechRefinementChainMap_Umax_eq_on_cycles
    (hU : ∀ i : Fin 4, Subsingleton (P.obj (op (prinOpen (.m i)))))
    (U : OpenCover TenPt) (σ₁ σ₂ : Umax.1 → U.1)
    (h₁ : ∀ u : Umax.1, u.1 ≤ (σ₁ u).1) (h₂ : ∀ u : Umax.1, u.1 ≤ (σ₂ u).1)
    (α : cechC P U 1) (hα : (cechComplex P U).d 1 2 α = 0) :
    (cechRefinementChainMap P σ₁ h₁).f 1 α = (cechRefinementChainMap P σ₂ h₂).f 1 α := by
  apply cechC_ext P
  intro y
  rw [cechRefinementChainMap_proj P σ₁ h₁ 1 y α, cechRefinementChainMap_proj P σ₂ h₂ 1 y α]
  let t₁ : Fin 3 → U.1 := ![σ₁ (y 0), σ₂ (y 0), σ₂ (y 1)]
  have ht₁_le : (∏ᶜ (Subtype.val ∘ y) : Opens TenPt) ≤ ∏ᶜ (Subtype.val ∘ t₁) := by
    rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
    refine le_iInf fun a => ?_
    fin_cases a
    · exact (iInf_le _ 0).trans (h₁ (y 0))
    · exact (iInf_le _ 0).trans (h₂ (y 0))
    · exact (iInf_le _ 1).trans (h₂ (y 1))
  have hd₁ : P.map (homOfLE ht₁_le).op (cechProj P t₁ ((cechComplex P U).d 1 2 α)) = 0 := by
    rw [hα, map_zero, map_zero]
  rw [cech_d12_proj P U α t₁, map_add, map_sub,
    P_map_map P, P_map_map P, P_map_map P] at hd₁
  have hkill₁ :
      P.map (homOfLE (ht₁_le.trans (by
        rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
        exact le_iInf fun a => iInf_le _ (Fin.succAbove 2 a)))).op
        (cechProj P (t₁ ∘ Fin.succAbove 2) α) = 0 := by
    have hfac : (∏ᶜ (Subtype.val ∘ y) : Opens TenPt) ≤ (y 0).1 :=
      leOfHom (Pi.π (Subtype.val ∘ y) 0)
    have hfac2 : (y 0).1 ≤ ∏ᶜ (Subtype.val ∘ (t₁ ∘ Fin.succAbove 2)) := by
      rw [opens_pi_eq_iInf]
      refine le_iInf fun a => ?_
      fin_cases a
      · exact h₁ (y 0)
      · exact h₂ (y 0)
    exact cech_kill_through_uMax P hU (y 0) hfac hfac2 _
  rw [hkill₁, add_zero, sub_eq_zero] at hd₁
  let t₂ : Fin 3 → U.1 := ![σ₁ (y 0), σ₁ (y 1), σ₂ (y 1)]
  have ht₂_le : (∏ᶜ (Subtype.val ∘ y) : Opens TenPt) ≤ ∏ᶜ (Subtype.val ∘ t₂) := by
    rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
    refine le_iInf fun a => ?_
    fin_cases a
    · exact (iInf_le _ 0).trans (h₁ (y 0))
    · exact (iInf_le _ 1).trans (h₁ (y 1))
    · exact (iInf_le _ 1).trans (h₂ (y 1))
  have hd₂ : P.map (homOfLE ht₂_le).op (cechProj P t₂ ((cechComplex P U).d 1 2 α)) = 0 := by
    rw [hα, map_zero, map_zero]
  rw [cech_d12_proj P U α t₂, map_add, map_sub,
    P_map_map P, P_map_map P, P_map_map P] at hd₂
  have hkill₂ :
      P.map (homOfLE (ht₂_le.trans (by
        rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
        exact le_iInf fun a => iInf_le _ (Fin.succAbove 0 a)))).op
        (cechProj P (t₂ ∘ Fin.succAbove 0) α) = 0 := by
    have hfac : (∏ᶜ (Subtype.val ∘ y) : Opens TenPt) ≤ (y 1).1 :=
      leOfHom (Pi.π (Subtype.val ∘ y) 1)
    have hfac2 : (y 1).1 ≤ ∏ᶜ (Subtype.val ∘ (t₂ ∘ Fin.succAbove 0)) := by
      rw [opens_pi_eq_iInf]
      refine le_iInf fun a => ?_
      fin_cases a
      · exact h₁ (y 1)
      · exact h₂ (y 1)
    exact cech_kill_through_uMax P hU (y 1) hfac hfac2 _
  rw [hkill₂, zero_sub, neg_add_eq_zero] at hd₂
  have e_t1_0 : t₁ ∘ Fin.succAbove 0 = σ₂ ∘ y := by funext a; fin_cases a <;> rfl
  have e_t1_1 : t₁ ∘ Fin.succAbove 1 = t₂ ∘ Fin.succAbove 1 := by funext a; fin_cases a <;> rfl
  have e_t2_2 : t₂ ∘ Fin.succAbove 2 = σ₁ ∘ y := by funext a; fin_cases a <;> rfl
  have hstep1 := cechProj_congr P e_t2_2.symm α (∏ᶜ (Subtype.val ∘ y))
    (by rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
        exact le_iInf fun a => (iInf_le _ a).trans (h₁ (y a)))
    (ht₂_le.trans (by rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
                      exact le_iInf fun a => iInf_le _ (Fin.succAbove 2 a)))
  have hstep2 := cechProj_congr P e_t1_1.symm α (∏ᶜ (Subtype.val ∘ y))
    (ht₂_le.trans (by rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
                      exact le_iInf fun a => iInf_le _ (Fin.succAbove 1 a)))
    (ht₁_le.trans (by rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
                      exact le_iInf fun a => iInf_le _ (Fin.succAbove 1 a)))
  have hstep3 := cechProj_congr P e_t1_0 α (∏ᶜ (Subtype.val ∘ y))
    (ht₁_le.trans (by rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
                      exact le_iInf fun a => iInf_le _ (Fin.succAbove 0 a)))
    (by rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
        exact le_iInf fun a => (iInf_le _ a).trans (h₂ (y a)))
  exact hstep1.trans (hd₂.symm.trans (hstep2.trans (hd₁.symm.trans hstep3)))

omit P in
lemma homologyMap_one_eq_of_eq_on_cycles {K L : CochainComplex AddCommGrpCat.{1} ℕ}
    (f₁ f₂ : K ⟶ L) (h : ∀ α : K.X 1, K.d 1 2 α = 0 → f₁.f 1 α = f₂.f 1 α) :
    HomologicalComplex.homologyMap f₁ 1 = HomologicalComplex.homologyMap f₂ 1 := by
  let n1 : (ComplexShape.up ℕ).next 1 = 2 := (ComplexShape.up ℕ).next_eq' (by simp)
  apply (cancel_epi (K.homologyπ 1)).mp
  change ShortComplex.homologyπ (K.sc 1) ≫
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ 1).map f₁) =
    ShortComplex.homologyπ (K.sc 1) ≫
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ 1).map f₂)
  rw [ShortComplex.homologyπ_naturality, ShortComplex.homologyπ_naturality]
  congr 1
  apply (cancel_mono (L.sc 1).iCycles).mp
  rw [ShortComplex.cyclesMap_i, ShortComplex.cyclesMap_i]
  ext z
  have hz : K.d 1 2 ((K.sc 1).iCycles z) = 0 := by
    have heq : K.d 1 ((ComplexShape.up ℕ).next 1) ((K.sc 1).iCycles z) = 0 :=
      ConcreteCategory.congr_hom (K.sc 1).iCycles_g z
    have hcast : ∀ (k : ℕ) (hk : k = 2) (v : K.X 1), K.d 1 k v = 0 → K.d 1 2 v = 0 := by
      rintro _ rfl _ hv; exact hv
    exact hcast _ n1 _ heq
  exact h ((K.sc 1).iCycles z) hz

lemma cechRefinementHom_Umax_eq
    (hU : ∀ i : Fin 4, Subsingleton (P.obj (op (prinOpen (.m i)))))
    (U : OpenCover TenPt) (σ₁ σ₂ : Umax.1 → U.1)
    (h₁ : ∀ u : Umax.1, u.1 ≤ (σ₁ u).1) (h₂ : ∀ u : Umax.1, u.1 ≤ (σ₂ u).1) :
    cechRefinementHom P σ₁ h₁ 1 = cechRefinementHom P σ₂ h₂ 1 :=
  homologyMap_one_eq_of_eq_on_cycles
    (cechRefinementChainMap P σ₁ h₁) (cechRefinementChainMap P σ₂ h₂)
    (cechRefinementChainMap_Umax_eq_on_cycles P hU U σ₁ σ₂ h₁ h₂)

lemma cechCosimpMap_comp {U V W : OpenCover TenPt}
    (τ : V.1 → U.1) (hτ : ∀ v, v.1 ≤ (τ v).1)
    (ρ : W.1 → V.1) (hρ : ∀ w, w.1 ≤ (ρ w).1) :
    cechCosimpMap P τ hτ ≫ cechCosimpMap P ρ hρ =
      cechCosimpMap P (τ ∘ ρ) (fun w => (hρ w).trans (hτ (ρ w))) := by
  apply NatTrans.ext
  funext n
  change ((FormalCoproduct.evalOp.{0} (Opens TenPt) AddCommGrpCat.{1}).obj P).map
      (FormalCoproduct.powerMap (refinementFP τ hτ) (ToType n)).op ≫
    ((FormalCoproduct.evalOp.{0} (Opens TenPt) AddCommGrpCat.{1}).obj P).map
      (FormalCoproduct.powerMap (refinementFP ρ hρ) (ToType n)).op =
    ((FormalCoproduct.evalOp.{0} (Opens TenPt) AddCommGrpCat.{1}).obj P).map
      (FormalCoproduct.powerMap
        (refinementFP (τ ∘ ρ) (fun w => (hρ w).trans (hτ (ρ w)))) (ToType n)).op
  rw [← Functor.map_comp, ← op_comp, ← FormalCoproduct.powerMap_comp]
  rfl

lemma cechCosimpMap_id (U : OpenCover TenPt) :
    cechCosimpMap P (U := U) (V := U) id (fun _ => le_refl _) = 𝟙 (cechCosimp P U) := by
  apply NatTrans.ext
  funext n
  have hid : refinementFP (U := U) (V := U) id (fun _ => le_refl _) = 𝟙 _ := rfl
  change ((FormalCoproduct.evalOp.{0} (Opens TenPt) AddCommGrpCat.{1}).obj P).map
      (FormalCoproduct.powerMap (refinementFP (U := U) (V := U) id (fun _ => le_refl _))
        (ToType n)).op = 𝟙 _
  rw [hid, FormalCoproduct.powerMap_id, op_id]
  exact CategoryTheory.Functor.map_id _ _

lemma cechRefinementChainMap_comp {U V W : OpenCover TenPt}
    (τ : V.1 → U.1) (hτ : ∀ v, v.1 ≤ (τ v).1)
    (ρ : W.1 → V.1) (hρ : ∀ w, w.1 ≤ (ρ w).1) :
    cechRefinementChainMap P τ hτ ≫ cechRefinementChainMap P ρ hρ =
      cechRefinementChainMap P (τ ∘ ρ) (fun w => (hρ w).trans (hτ (ρ w))) :=
  ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{1}).map_comp
    (cechCosimpMap P τ hτ) (cechCosimpMap P ρ hρ)).symm.trans
    (congrArg (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{1}).map
      (cechCosimpMap_comp P τ hτ ρ hρ))

lemma cechRefinementChainMap_id (U : OpenCover TenPt) :
    cechRefinementChainMap P (U := U) (V := U) id (fun _ => le_refl _) =
      𝟙 (cechComplex P U) :=
  (congrArg (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{1}).map
    (cechCosimpMap_id P U)).trans
    ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{1}).map_id (cechCosimp P U))

lemma cechRefinementHom_comp {U V W : OpenCover TenPt}
    (τ : V.1 → U.1) (hτ : ∀ v, v.1 ≤ (τ v).1)
    (ρ : W.1 → V.1) (hρ : ∀ w, w.1 ≤ (ρ w).1) (n : ℕ) :
    cechRefinementHom P τ hτ n ≫ cechRefinementHom P ρ hρ n =
      cechRefinementHom P (τ ∘ ρ) (fun w => (hρ w).trans (hτ (ρ w))) n := by
  change HomologicalComplex.homologyMap (cechRefinementChainMap P τ hτ) n ≫
      HomologicalComplex.homologyMap (cechRefinementChainMap P ρ hρ) n =
    HomologicalComplex.homologyMap
      (cechRefinementChainMap P (τ ∘ ρ) (fun w => (hρ w).trans (hτ (ρ w)))) n
  rw [← HomologicalComplex.homologyMap_comp, cechRefinementChainMap_comp P]

lemma cechRefinementHom_id (U : OpenCover TenPt) (n : ℕ) :
    cechRefinementHom (U := U) (V := U) P id (fun _ => le_refl _) n =
      𝟙 (cechCoverH U P n) := by
  change HomologicalComplex.homologyMap
      (cechRefinementChainMap P (U := U) (V := U) id (fun _ => le_refl _)) n = 𝟙 _
  rw [cechRefinementChainMap_id P, HomologicalComplex.homologyMap_id]

noncomputable def cechProjUmax
    (hU : ∀ i : Fin 4, Subsingleton (P.obj (op (prinOpen (.m i))))) :
    cechCohomology TenPt P 1 →+ (cechCoverH Umax P 1 : Type 1) :=
  let ρ : (U : OpenCover TenPt) → Umax.1 → U.1 := fun U =>
    (exists_refinement_to_Umax U).choose
  let hρ : ∀ (U : OpenCover TenPt) (u : Umax.1), u.1 ≤ (ρ U u).1 := fun U =>
    (exists_refinement_to_Umax U).choose_spec
  let raw : DirectSum (OpenCover TenPt) (fun U => (cechCoverH U P 1 : Type 1)) →+
      (cechCoverH Umax P 1 : Type 1) :=
    DirectSum.toAddMonoid (fun U => (cechRefinementHom P (ρ U) (hρ U) 1).hom)
  QuotientAddGroup.lift (cechRelSubgroup TenPt P 1) raw (by
    intro z hz
    change z ∈ AddSubgroup.closure _ at hz
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨U, V, τ, hτ, x, rfl⟩
      rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
      simp only [raw, DirectSum.toAddMonoid_of]
      have h1 := cechRefinementHom_comp P τ hτ (ρ V) (hρ V) 1
      have h2 := cechRefinementHom_Umax_eq P hU U (ρ U) (τ ∘ ρ V) (hρ U)
        (fun w => (hρ V w).trans (hτ (ρ V w)))
      exact ConcreteCategory.congr_hom (h2.trans h1.symm) x
    · exact raw.ker.zero_mem
    · intro _ _ _ _ ha hb; exact raw.ker.add_mem ha hb
    · intro _ _ ha; exact raw.ker.neg_mem ha)

lemma cechProjUmax_surjective
    (hU : ∀ i : Fin 4, Subsingleton (P.obj (op (prinOpen (.m i))))) :
    Function.Surjective (cechProjUmax P hU) := by
  intro y
  refine ⟨QuotientAddGroup.mk
    (DirectSum.of (fun U : OpenCover TenPt => (cechCoverH U P 1 : Type 1)) Umax y), ?_⟩
  dsimp only [cechProjUmax]
  rw [QuotientAddGroup.lift_mk, DirectSum.toAddMonoid_of]
  have h1 := cechRefinementHom_Umax_eq P hU Umax (exists_refinement_to_Umax Umax).choose id
    (exists_refinement_to_Umax Umax).choose_spec (fun _ => le_refl _)
  have h2 := cechRefinementHom_id P Umax 1
  exact ConcreteCategory.congr_hom (h1.trans h2) y

noncomputable def makeCocycleVal
    (nz : ∀ (i j : Fin 4), i ≠ j → P.obj (op (prinOpen (.m i) ⊓ prinOpen (.m j))))
    (c : Pair4 → Bool) (i j : Fin 4) (W : Opens TenPt)
    (hW : W = prinOpen (.m i) ⊓ prinOpen (.m j)) : P.obj (op W) :=
  if hlt : i < j then
    if c ⟨(i, j), hlt⟩ then
      P.map (homOfLE (le_of_eq hW)).op (nz i j (ne_of_lt hlt))
    else 0
  else if hgt : j < i then
    if c ⟨(j, i), hgt⟩ then
      - P.map (homOfLE (le_of_eq (hW.trans (inf_comm (prinOpen (.m i)) (prinOpen (.m j)))))).op
          (nz j i (ne_of_lt hgt))
    else 0
  else 0

lemma makeCocycleVal_congr
    (nz : ∀ (i j : Fin 4), i ≠ j → P.obj (op (prinOpen (.m i) ⊓ prinOpen (.m j))))
    (c : Pair4 → Bool) {i₁ i₂ j₁ j₂ : Fin 4} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (W : Opens TenPt) (hW₁ : W = prinOpen (.m i₁) ⊓ prinOpen (.m j₁))
    (hW₂ : W = prinOpen (.m i₂) ⊓ prinOpen (.m j₂)) :
    makeCocycleVal P nz c i₁ j₁ W hW₁ = makeCocycleVal P nz c i₂ j₂ W hW₂ := by
  subst hi; subst hj; rfl

noncomputable def makeCocycleFun
    (nz : ∀ (i j : Fin 4), i ≠ j → P.obj (op (prinOpen (.m i) ⊓ prinOpen (.m j))))
    (c : Pair4 → Bool) (x : Fin 2 → Umax.1) :
    P.obj (op (∏ᶜ (Subtype.val ∘ x))) :=
  makeCocycleVal P nz c (uMaxElem_surj (x 0)).choose (uMaxElem_surj (x 1)).choose _
    ((pair_prod_eq_inf x).trans
      (congrArg₂ (· ⊓ ·)
        (congrArg Subtype.val (uMaxElem_surj (x 0)).choose_spec)
        (congrArg Subtype.val (uMaxElem_surj (x 1)).choose_spec)))

noncomputable def makeCocycle
    (nz : ∀ (i j : Fin 4), i ≠ j → P.obj (op (prinOpen (.m i) ⊓ prinOpen (.m j))))
    (c : Pair4 → Bool) : cechC P Umax 1 :=
  let F := fun x :
      ((FormalCoproduct.mk Umax.1 (Subtype.val : Umax.1 → Opens TenPt)).cech.rightOp.obj
        (SimplexCategory.mk 1)).unop.I =>
    P.obj (op (((FormalCoproduct.mk Umax.1 (Subtype.val : Umax.1 → Opens TenPt)).cech.rightOp.obj
      (SimplexCategory.mk 1)).unop.obj x))
  let iso := Limits.limit.isoLimitCone (AddCommGrpCat.HasLimit.productLimitCone.{0, 1} F)
  iso.inv (fun x => makeCocycleFun P nz c x)

lemma makeCocycle_proj
    (nz : ∀ (i j : Fin 4), i ≠ j → P.obj (op (prinOpen (.m i) ⊓ prinOpen (.m j))))
    (c : Pair4 → Bool) (i j : Fin 4) :
    let x : Fin 2 → Umax.1 := ![uMaxElem i, uMaxElem j]
    cechProj P x (makeCocycle P nz c) =
      if hlt : i < j then
        if c ⟨(i, j), hlt⟩ then
          P.map (homOfLE (le_of_eq (by rw [pair_prod_eq_inf]; rfl))).op (nz i j (ne_of_lt hlt))
        else 0
      else if hgt : j < i then
        if c ⟨(j, i), hgt⟩ then
          - P.map (homOfLE (le_of_eq (by rw [pair_prod_eq_inf, inf_comm]; rfl))).op
            (nz j i (ne_of_lt hgt))
        else 0
      else 0 := by
  intro x
  let F := fun y :
      ((FormalCoproduct.mk Umax.1 (Subtype.val : Umax.1 → Opens TenPt)).cech.rightOp.obj
        (SimplexCategory.mk 1)).unop.I =>
    P.obj (op (((FormalCoproduct.mk Umax.1 (Subtype.val : Umax.1 → Opens TenPt)).cech.rightOp.obj
      (SimplexCategory.mk 1)).unop.obj y))
  let x' : ((FormalCoproduct.mk Umax.1 (Subtype.val : Umax.1 → Opens TenPt)).cech.rightOp.obj
      (SimplexCategory.mk 1)).unop.I := x
  have hpi : (Limits.limit.isoLimitCone (AddCommGrpCat.HasLimit.productLimitCone.{0, 1} F)).inv ≫
      Pi.π F x' =
      (AddCommGrpCat.HasLimit.productLimitCone.{0, 1} F).cone.π.app (Discrete.mk x') :=
    Limits.limit.isoLimitCone_inv_π _ (Discrete.mk x')
  have hval : cechProj P x (makeCocycle P nz c) = makeCocycleFun P nz c x :=
    ConcreteCategory.congr_hom hpi (fun y => makeCocycleFun P nz c y)
  have hi' : (uMaxElem_surj (x 0)).choose = i :=
    prinOpen_m_inj (congrArg Subtype.val (uMaxElem_surj (x 0)).choose_spec).symm
  have hj' : (uMaxElem_surj (x 1)).choose = j :=
    prinOpen_m_inj (congrArg Subtype.val (uMaxElem_surj (x 1)).choose_spec).symm
  rw [hval]
  exact makeCocycleVal_congr P nz c hi' hj' _ _ (by rw [pair_prod_eq_inf]; rfl)

lemma makeCocycle_is_cycle
    (hT : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      Subsingleton (P.obj (op (prinOpen (.m i) ⊓ prinOpen (.m j) ⊓ prinOpen (.m k)))))
    (nz : ∀ (i j : Fin 4), i ≠ j → P.obj (op (prinOpen (.m i) ⊓ prinOpen (.m j))))
    (c : Pair4 → Bool) :
    (cechComplex P Umax).d 1 2 (makeCocycle P nz c) = 0 := by
  apply cechC_ext P
  intro x
  rw [map_zero, cech_d12_proj P Umax (makeCocycle P nz c) x]
  obtain ⟨i, hi⟩ := uMaxElem_surj (x 0)
  obtain ⟨j, hj⟩ := uMaxElem_surj (x 1)
  obtain ⟨k, hk⟩ := uMaxElem_surj (x 2)
  have hx : x = ![uMaxElem i, uMaxElem j, uMaxElem k] := by
    funext a; fin_cases a <;> assumption
  subst hx
  by_cases hij : i = j
  · subst hij
    have h01 : ![uMaxElem i, uMaxElem i, uMaxElem k] ∘ Fin.succAbove 0 =
        ![uMaxElem i, uMaxElem i, uMaxElem k] ∘ Fin.succAbove 1 := by
      funext a; fin_cases a <;> rfl
    have h21 : ![uMaxElem i, uMaxElem i, uMaxElem k] ∘ Fin.succAbove 2 =
        ![uMaxElem i, uMaxElem i] := by
      funext a; fin_cases a <;> rfl
    have hz2 : cechProj P (![uMaxElem i, uMaxElem i, uMaxElem k] ∘ Fin.succAbove 2)
        (makeCocycle P nz c) = 0 := by
      rw [h21, makeCocycle_proj]; simp
    rw [hz2, map_zero, add_zero, sub_eq_zero]
    exact cechProj_congr P h01 (makeCocycle P nz c) _ _ _
  · by_cases hjk : j = k
    · subst hjk
      have h01 : ![uMaxElem i, uMaxElem j, uMaxElem j] ∘ Fin.succAbove 0 =
          ![uMaxElem j, uMaxElem j] := by
        funext a; fin_cases a <;> rfl
      have h12 : ![uMaxElem i, uMaxElem j, uMaxElem j] ∘ Fin.succAbove 1 =
          ![uMaxElem i, uMaxElem j, uMaxElem j] ∘ Fin.succAbove 2 := by
        funext a; fin_cases a <;> rfl
      have hz0 : cechProj P (![uMaxElem i, uMaxElem j, uMaxElem j] ∘ Fin.succAbove 0)
          (makeCocycle P nz c) = 0 := by
        rw [h01, makeCocycle_proj]; simp
      rw [hz0, map_zero, zero_sub, neg_add_eq_zero]
      exact cechProj_congr P h12 (makeCocycle P nz c) _ _ _
    · by_cases hik : i = k
      · subst hik
        let tri : Fin 3 → Umax.1 := ![uMaxElem i, uMaxElem j, uMaxElem i]
        have h01 : tri ∘ Fin.succAbove 0 = ![uMaxElem j, uMaxElem i] := by
          funext a; fin_cases a <;> rfl
        have h11 : tri ∘ Fin.succAbove 1 = ![uMaxElem i, uMaxElem i] := by
          funext a; fin_cases a <;> rfl
        have h21 : tri ∘ Fin.succAbove 2 = ![uMaxElem i, uMaxElem j] := by
          funext a; fin_cases a <;> rfl
        have hz1 : cechProj P (tri ∘ Fin.succAbove 1) (makeCocycle P nz c) = 0 := by
          rw [h11, makeCocycle_proj]; simp
        rw [hz1, map_zero, sub_zero]
        have hle0 : (∏ᶜ (Subtype.val ∘ tri) : Opens TenPt) ≤
            ∏ᶜ (Subtype.val ∘ ![uMaxElem j, uMaxElem i]) := by
          rw [opens_pi_eq_iInf, pair_prod_eq_inf]
          exact le_inf (iInf_le _ 1) (iInf_le _ 0)
        have hle2 : (∏ᶜ (Subtype.val ∘ tri) : Opens TenPt) ≤
            ∏ᶜ (Subtype.val ∘ ![uMaxElem i, uMaxElem j]) := by
          rw [opens_pi_eq_iInf, pair_prod_eq_inf]
          exact le_inf (iInf_le _ 0) (iInf_le _ 1)
        have h01' := cechProj_congr P h01 (makeCocycle P nz c) (∏ᶜ (Subtype.val ∘ tri))
          (by rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
              exact le_iInf fun a => iInf_le _ (Fin.succAbove 0 a)) hle0
        have h21' := cechProj_congr P h21 (makeCocycle P nz c) (∏ᶜ (Subtype.val ∘ tri))
          (by rw [opens_pi_eq_iInf, opens_pi_eq_iInf]
              exact le_iInf fun a => iInf_le _ (Fin.succAbove 2 a)) hle2
        rw [h01', h21', makeCocycle_proj, makeCocycle_proj]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
          simp only [hlt, hnot, ↓reduceDIte]
          cases c ⟨(i, j), hlt⟩
          · simp
          · simp only [↓reduceIte, map_neg]
            rw [P_map_map P, P_map_map P, neg_add_cancel]
        · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
          simp only [hgt, hnot, ↓reduceDIte]
          cases c ⟨(j, i), hgt⟩
          · simp
          · simp only [↓reduceIte, map_neg]
            rw [P_map_map P, P_map_map P, add_neg_cancel]
      · have hprod :
            (∏ᶜ (Subtype.val ∘ ![uMaxElem i, uMaxElem j, uMaxElem k]) : Opens TenPt) =
              prinOpen (.m i) ⊓ prinOpen (.m j) ⊓ prinOpen (.m k) := by
          rw [opens_pi_eq_iInf]
          apply le_antisymm
          · exact le_inf (le_inf (iInf_le _ 0) (iInf_le _ 1)) (iInf_le _ 2)
          · refine le_iInf fun a => ?_
            fin_cases a
            · exact inf_le_left.trans inf_le_left
            · exact inf_le_left.trans inf_le_right
            · exact inf_le_right
        have : Subsingleton
            (P.obj (op (∏ᶜ (Subtype.val ∘ ![uMaxElem i, uMaxElem j, uMaxElem k])))) := by
          rw [hprod]
          exact hT i j k hij hik hjk
        exact Subsingleton.elim _ _

noncomputable def cechH1UmaxIso :
    cechCoverH Umax P 1 ≅
      AddCommGrpCat.of
        (AddMonoidHom.ker ((cechComplex P Umax).sc' 0 1 2).g.hom ⧸
          AddMonoidHom.range ((cechComplex P Umax).sc' 0 1 2).abToCycles) :=
  ((cechComplex P Umax).homologyIsoSc' 0 1 2
    ((ComplexShape.up ℕ).prev_eq' (by simp))
    ((ComplexShape.up ℕ).next_eq' (by simp))).trans
    ((cechComplex P Umax).sc' 0 1 2).abHomologyIso

lemma cech_no_surjection_from_small
    (hU : ∀ i : Fin 4, Subsingleton (P.obj (op (prinOpen (.m i)))))
    (hT : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      Subsingleton (P.obj (op (prinOpen (.m i) ⊓ prinOpen (.m j) ⊓ prinOpen (.m k)))))
    (hNZ : ∀ i j : Fin 4, i ≠ j → ∃ z : P.obj (op (prinOpen (.m i) ⊓ prinOpen (.m j))), z ≠ 0)
    {M : Type 1} (hFinM : Finite M) (hcardM : Nat.card M ≤ 32)
    (g : M → cechCohomology TenPt P 1) (hgsurj : Function.Surjective g) : False := by
  let nz : ∀ (i j : Fin 4), i ≠ j → P.obj (op (prinOpen (.m i) ⊓ prinOpen (.m j))) :=
    fun i j hij => (hNZ i j hij).choose
  have hnz : ∀ (i j : Fin 4) (hij : i ≠ j), nz i j hij ≠ 0 :=
    fun i j hij => (hNZ i j hij).choose_spec
  let emb : (Pair4 → Bool) → (cechCoverH Umax P 1 : Type 1) :=
    fun c => (cechH1UmaxIso P).inv
      (QuotientAddGroup.mk ⟨makeCocycle P nz c, makeCocycle_is_cycle P hT nz c⟩)
  have hemb : Function.Injective emb := by
    intro c₁ c₂ hEq
    have hq :
        (QuotientAddGroup.mk ⟨makeCocycle P nz c₁, makeCocycle_is_cycle P hT nz c₁⟩ :
          AddMonoidHom.ker ((cechComplex P Umax).sc' 0 1 2).g.hom ⧸
            AddMonoidHom.range ((cechComplex P Umax).sc' 0 1 2).abToCycles) =
        QuotientAddGroup.mk ⟨makeCocycle P nz c₂, makeCocycle_is_cycle P hT nz c₂⟩ :=
      (cechH1UmaxIso P).addCommGroupIsoToAddEquiv.symm.injective hEq
    rw [QuotientAddGroup.eq] at hq
    obtain ⟨z, hz⟩ := hq
    have : Subsingleton ((cechComplex P Umax).sc' 0 1 2).X₁ := cech_X0_Umax_subsingleton P hU
    have hz0 : z = 0 := Subsingleton.elim z 0
    rw [hz0, map_zero] at hz
    have hmc : makeCocycle P nz c₁ = makeCocycle P nz c₂ :=
      neg_add_eq_zero.mp (congrArg Subtype.val hz).symm
    funext ⟨⟨i, j⟩, hij⟩
    have hproj := congrArg (cechProj P ![uMaxElem i, uMaxElem j]) hmc
    rw [makeCocycle_proj, makeCocycle_proj] at hproj
    simp only [hij, ↓reduceDIte] at hproj
    have hprodEq : (∏ᶜ (Subtype.val ∘ ![uMaxElem i, uMaxElem j]) : Opens TenPt) =
        prinOpen (.m i) ⊓ prinOpen (.m j) := by
      rw [pair_prod_eq_inf]; rfl
    have hne : P.map (homOfLE (le_of_eq hprodEq)).op (nz i j (ne_of_lt hij)) ≠ 0 := by
      intro h0
      have hback := congrArg (P.map (homOfLE (le_of_eq hprodEq.symm)).op) h0
      rw [map_zero, P_map_map P] at hback
      have hid : P.map (homOfLE (le_refl (prinOpen (.m i) ⊓ prinOpen (.m j)))).op = 𝟙 _ :=
        P.map_id _
      have hpt := ConcreteCategory.congr_hom hid (nz i j (ne_of_lt hij))
      exact hnz i j (ne_of_lt hij) (hpt.symm.trans hback)
    cases hc1 : c₁ ⟨(i, j), hij⟩ <;> cases hc2 : c₂ ⟨(i, j), hij⟩ <;> simp_all
  have hcomp_surj : Function.Surjective ((cechProjUmax P hU) ∘ g) :=
    (cechProjUmax_surjective P hU).comp hgsurj
  have hlift : ∀ c : Pair4 → Bool, ∃ y : M, ((cechProjUmax P hU) ∘ g) y = emb c :=
    fun c => hcomp_surj (emb c)
  choose s hs using hlift
  have hs_inj : Function.Injective s := fun c₁ c₂ h =>
    hemb (by rw [← hs c₁, ← hs c₂, h])
  have h64 : Nat.card (Pair4 → Bool) ≤ Nat.card M :=
    Nat.card_le_card_of_injective s hs_inj
  have hcard64 : Nat.card (Pair4 → Bool) = 64 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, card_Pair4]
    norm_num
  omega

end AbstractCech

/-! ### 3. The sheaf `F0` of locally constant `ZMod 2`-valued functions on `TenPt` -/

abbrev LCZ2 (U : Opens TenPt) : Type :=
  { s : U → ZMod 2 // ∀ (x y : U), x.1 ≤ y.1 → s x = s y }

instance (U : Opens TenPt) : AddCommGroup (LCZ2 U) where
  zero := ⟨0, fun _ _ _ => rfl⟩
  add a b := ⟨a.1 + b.1, fun x y hxy => by simp [a.2 x y hxy, b.2 x y hxy]⟩
  neg a := ⟨-a.1, fun x y hxy => by simp [a.2 x y hxy]⟩
  sub a b := ⟨a.1 - b.1, fun x y hxy => by simp [a.2 x y hxy, b.2 x y hxy]⟩
  nsmul n a := ⟨n • a.1, fun x y hxy => by simp [a.2 x y hxy]⟩
  zsmul z a := ⟨z • a.1, fun x y hxy => by simp [a.2 x y hxy]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  nsmul_zero _ := Subtype.ext (zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := Subtype.ext (zero_zsmul _)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)

lemma card_LCZ2_of_conn (U : Opens TenPt) (x₀ : TenPt) (hx₀ : x₀ ∈ U)
    (hconn : ∀ y : U, ∀ s : LCZ2 U, s.1 y = s.1 ⟨x₀, hx₀⟩) :
    Finite (LCZ2 U) ∧ Nat.card (LCZ2 U) = 2 := by
  let e : LCZ2 U ≃ ZMod 2 :=
    { toFun := fun s => s.1 ⟨x₀, hx₀⟩
      invFun := fun c => ⟨fun _ => c, fun _ _ _ => rfl⟩
      left_inv := fun s => Subtype.ext (funext fun y => (hconn y s).symm)
      right_inv := fun _ => rfl }
  exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e, Nat.card_zmod]⟩

def F0Presheaf : (Opens TenPt)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (LCZ2 U.unop)
  map f := AddCommGrpCat.ofHom
    { toFun := fun s => ⟨fun x => s.1 ⟨x.1, f.unop.le x.2⟩, fun _ _ hxy => s.2 _ _ hxy⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma F0Presheaf_isSheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology TenPt) F0Presheaf := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget (Opens.grothendieckTopology TenPt) F0Presheaf
    (CategoryTheory.forget AddCommGrpCat.{0}), CategoryTheory.isSheaf_iff_isSheaf_of_type]
  intro U S hS a ha
  have hprin : ∀ x : U, S.arrows (homOfLE ((mem_iff_prinOpen_le U x.1).mp x.2)) := by
    intro x
    obtain ⟨V, f, hf, hxV⟩ := hS x.1 x.2
    exact S.downward_closed hf (homOfLE ((mem_iff_prinOpen_le V x.1).mp hxV))
  let sFun : U → ZMod 2 := fun x =>
    (a (homOfLE ((mem_iff_prinOpen_le U x.1).mp x.2)) (hprin x)).1 ⟨x.1, le_refl x.1⟩
  have hsLC : ∀ (x y : U), x.1 ≤ y.1 → sFun x = sFun y := by
    intro x y hxy
    have hcomp := ha
      (homOfLE (fun z hz => le_trans hz hxy) : prinOpen x.1 ⟶ prinOpen y.1)
      (𝟙 (prinOpen x.1)) (hprin y) (hprin x) rfl
    have hpt := congrFun (congrArg Subtype.val hcomp) ⟨x.1, le_refl x.1⟩
    change (a (homOfLE ((mem_iff_prinOpen_le U y.1).mp y.2)) (hprin y)).1 ⟨x.1, hxy⟩ =
      (a (homOfLE ((mem_iff_prinOpen_le U x.1).mp x.2)) (hprin x)).1 ⟨x.1, le_refl x.1⟩ at hpt
    exact hpt.symm.trans ((a (homOfLE ((mem_iff_prinOpen_le U y.1).mp y.2)) (hprin y)).2
      ⟨x.1, hxy⟩ ⟨y.1, le_refl y.1⟩ hxy)
  refine ⟨⟨sFun, hsLC⟩, ?_, ?_⟩
  · intro V f hf
    apply Subtype.ext
    funext ⟨x, hxV⟩
    have hxU : x ∈ U := f.le hxV
    have hle : prinOpen x ≤ V := (mem_iff_prinOpen_le V x).mp hxV
    have hcomp := ha (homOfLE hle) (𝟙 (prinOpen x)) hf (hprin ⟨x, hxU⟩) rfl
    have hpt := congrFun (congrArg Subtype.val hcomp) ⟨x, le_refl x⟩
    exact hpt.symm
  · intro s' hs'
    apply Subtype.ext
    funext ⟨x, hxU⟩
    have hcomp := hs' (homOfLE ((mem_iff_prinOpen_le U x).mp hxU)) (hprin ⟨x, hxU⟩)
    exact congrFun (congrArg Subtype.val hcomp) ⟨x, le_refl x⟩

def F0 : Sheaf (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0} :=
  ⟨F0Presheaf, F0Presheaf_isSheaf⟩

/-! ### 4. Projectivity of principal opens and sheaf comparisons -/

noncomputable abbrev genSheaf (U : Opens TenPt) :
    Sheaf (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0} :=
  (presheafToSheaf (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0}).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)

noncomputable def homGenSheafEquiv (U : Opens TenPt)
    (G : Sheaf (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0}) :
    (genSheaf U ⟶ G) ≃+ G.obj.obj (op U) where
  toFun φ :=
    (((sheafificationAdjunction (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0}).homAddEquiv
      _ G φ).app (op U)) (FreeAbelianGroup.of (𝟙 U))
  invFun s :=
    ((sheafificationAdjunction (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0}).homAddEquiv
      _ G).symm
      { app := fun V => AddCommGrpCat.ofHom
          (FreeAbelianGroup.lift (fun (f : V.unop ⟶ U) => G.obj.map f.op s))
        naturality := fun V W g => by
          apply AddCommGrpCat.hom_ext
          apply FreeAbelianGroup.lift_ext
          intro f
          change FreeAbelianGroup.lift (fun h : W.unop ⟶ U => G.obj.map h.op s)
              (FreeAbelianGroup.map (fun h : V.unop ⟶ U => g.unop ≫ h)
                (FreeAbelianGroup.of f)) =
            G.obj.map g (FreeAbelianGroup.lift (fun h : V.unop ⟶ U => G.obj.map h.op s)
              (FreeAbelianGroup.of f))
          rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of,
            FreeAbelianGroup.lift_apply_of, op_comp, G.obj.map_comp]
          rfl }
  left_inv φ := by
    apply ((sheafificationAdjunction (Opens.grothendieckTopology TenPt)
      AddCommGrpCat.{0}).homAddEquiv _ G).injective
    rw [AddEquiv.apply_symm_apply]
    apply NatTrans.ext
    funext V
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift_ext
    intro f
    set ψ := (sheafificationAdjunction (Opens.grothendieckTopology TenPt)
      AddCommGrpCat.{0}).homAddEquiv _ G φ
    have hnat := ψ.naturality f.op
    have hpt := ConcreteCategory.congr_hom hnat (FreeAbelianGroup.of (𝟙 U))
    change ψ.app V (FreeAbelianGroup.of (f ≫ 𝟙 U)) =
      G.obj.map f.op (ψ.app (op U) (FreeAbelianGroup.of (𝟙 U))) at hpt
    rw [Category.comp_id] at hpt
    change FreeAbelianGroup.lift
        (fun h : V.unop ⟶ U => G.obj.map h.op (ψ.app (op U) (FreeAbelianGroup.of (𝟙 U))))
        (FreeAbelianGroup.of f) = ψ.app V (FreeAbelianGroup.of f)
    rw [FreeAbelianGroup.lift_apply_of]
    exact hpt.symm
  right_inv s := by
    dsimp only
    rw [AddEquiv.apply_symm_apply]
    change FreeAbelianGroup.lift (fun h : U ⟶ U => G.obj.map h.op s) (FreeAbelianGroup.of (𝟙 U)) =
      s
    rw [FreeAbelianGroup.lift_apply_of, op_id, G.obj.map_id]
    rfl
  map_add' φ₁ φ₂ := by
    rw [map_add]
    rfl

lemma homGenSheafEquiv_comp (U : Opens TenPt)
    {G H : Sheaf (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0}}
    (φ : genSheaf U ⟶ G) (e : G ⟶ H) :
    homGenSheafEquiv U H (φ ≫ e) = e.hom.app (op U) (homGenSheafEquiv U G φ) := by
  change (((sheafificationAdjunction (Opens.grothendieckTopology TenPt)
      AddCommGrpCat.{0}).homEquiv _ H (φ ≫ e)).app (op U)) (FreeAbelianGroup.of (𝟙 U)) =
    e.hom.app (op U) ((((sheafificationAdjunction (Opens.grothendieckTopology TenPt)
      AddCommGrpCat.{0}).homEquiv _ G φ).app (op U)) (FreeAbelianGroup.of (𝟙 U)))
  rw [Adjunction.homEquiv_naturality_right]
  rfl

/-- `constantSheaf (ULift ℤ)` is isomorphic to `genSheaf ⊤`, giving `F0.H 2 ≃+ F0.H' 2 ⊤`. -/
noncomputable def constZIsoGenTop :
    (constantSheaf (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ULift ℤ)) ≅ genSheaf ⊤ :=
  (presheafToSheaf (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0}).mapIso
    (NatIso.ofComponents
      (fun U =>
        let toF : ULift ℤ →+ FreeAbelianGroup (U.unop ⟶ ⊤) :=
          { toFun := fun n => n.down • FreeAbelianGroup.of (homOfLE (le_top : U.unop ≤ ⊤))
            map_zero' := zero_zsmul _
            map_add' := fun a b => add_zsmul _ a.down b.down }
        let invF : FreeAbelianGroup (U.unop ⟶ ⊤) →+ ULift ℤ :=
          FreeAbelianGroup.lift (fun _ => ULift.up (1 : ℤ))
        AddEquiv.toAddCommGrpIso
          { toFun := toF
            invFun := invF
            left_inv := fun ⟨n⟩ => by
              apply ULift.ext
              change (invF (n • FreeAbelianGroup.of (homOfLE le_top))).down = n
              rw [map_zsmul]
              simp [invF]
            right_inv := fun x => by
              have hcomp : toF.comp invF = AddMonoidHom.id _ := by
                apply FreeAbelianGroup.lift_ext
                intro f
                have hf : f = homOfLE (le_top : U.unop ≤ ⊤) := Subsingleton.elim _ _
                subst hf
                simp [toF, invF]
              exact DFunLike.congr_fun hcomp x
            map_add' := toF.map_add })
      (fun {U V} f => by
        ext ⟨n⟩
        change n • FreeAbelianGroup.of (homOfLE (le_top : V.unop ≤ ⊤)) =
          FreeAbelianGroup.map (fun h : U.unop ⟶ ⊤ => f.unop ≫ h)
            (n • FreeAbelianGroup.of (homOfLE (le_top : U.unop ≤ ⊤)))
        rw [map_zsmul, FreeAbelianGroup.map_of_apply]
        have h : (homOfLE le_top : V.unop ⟶ ⊤) = f.unop ≫ homOfLE le_top :=
          Subsingleton.elim _ _
        rw [h]))

lemma subsingleton_sheaf_bot
    (G : Sheaf (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0}) :
    Subsingleton (G.obj.obj (op ⊥)) := by
  have hS : (⊥ : Sieve (⊥ : Opens TenPt)) ∈ Opens.grothendieckTopology TenPt ⊥ :=
    fun x hx => False.elim hx
  have hsh := (CategoryTheory.isSheaf_iff_isSheaf_of_type (Opens.grothendieckTopology TenPt)
    (G.obj ⋙ CategoryTheory.forget AddCommGrpCat.{0})).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget (Opens.grothendieckTopology TenPt) G.obj
      (CategoryTheory.forget AddCommGrpCat.{0})).mp G.property)
  have hfor := hsh (⊥ : Sieve (⊥ : Opens TenPt)) hS
  refine ⟨fun s₁ s₂ => ?_⟩
  exact hfor.isSeparatedFor (fun _ _ h => False.elim h) s₁ s₂
    (fun _ _ h => False.elim h) (fun _ _ h => False.elim h)

noncomputable def evalPrinOpenIsoStalk (x : TenPt)
    (G : Sheaf (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0}) :
    G.obj.obj (op (prinOpen x)) ≅ TopCat.Presheaf.stalk (X := TopCat.of TenPt) G.obj x :=
  let hx0 : x ∈ prinOpen x := le_refl x
  let c : Cocone ((OpenNhds.inclusion (X := TopCat.of TenPt) x).op ⋙ G.obj) :=
    { pt := G.obj.obj (op (prinOpen x))
      ι :=
        { app := fun V =>
            G.obj.map (homOfLE ((mem_iff_prinOpen_le V.unop.1 x).mp V.unop.2)).op
          naturality := fun V W f => by
            dsimp
            rw [Category.comp_id]
            let g₁ : op (V.unop.1 : Opens TenPt) ⟶ op (W.unop.1 : Opens TenPt) :=
              ((OpenNhds.inclusion (X := TopCat.of TenPt) x).map f.unop).op
            let g₂ : op (W.unop.1 : Opens TenPt) ⟶ op (prinOpen x) :=
              (homOfLE ((mem_iff_prinOpen_le W.unop.1 x).mp W.unop.2)).op
            change G.obj.map g₁ ≫ G.obj.map g₂ = _
            rw [← G.obj.map_comp]
            congr 1 } }
  { hom := TopCat.Presheaf.germ (X := TopCat.of TenPt) G.obj (prinOpen x) x hx0
    inv := colimit.desc ((OpenNhds.inclusion (X := TopCat.of TenPt) x).op ⋙ G.obj) c
    hom_inv_id := by
      have h := colimit.ι_desc c (op (⟨prinOpen x, hx0⟩ : OpenNhds (X := TopCat.of TenPt) x))
      exact h.trans (G.obj.map_id _)
    inv_hom_id := by
      apply colimit.hom_ext
      intro V
      dsimp only [Functor.whiskeringLeft_obj_obj, TopCat.Presheaf.germ]
      have h1 := colimit.ι_desc_assoc c V
        (colimit.ι ((OpenNhds.inclusion (X := TopCat.of TenPt) x).op ⋙ G.obj)
          (op (⟨prinOpen x, hx0⟩ : OpenNhds (X := TopCat.of TenPt) x)))
      change colimit.ι ((OpenNhds.inclusion (X := TopCat.of TenPt) x).op ⋙ G.obj) V ≫
          colimit.desc ((OpenNhds.inclusion (X := TopCat.of TenPt) x).op ⋙ G.obj) c ≫
            colimit.ι ((OpenNhds.inclusion (X := TopCat.of TenPt) x).op ⋙ G.obj)
              (op (⟨prinOpen x, hx0⟩ : OpenNhds (X := TopCat.of TenPt) x)) =
        colimit.ι ((OpenNhds.inclusion (X := TopCat.of TenPt) x).op ⋙ G.obj) V ≫ 𝟙 _
      rw [h1, Category.comp_id]
      let f : (⟨prinOpen x, hx0⟩ : OpenNhds (X := TopCat.of TenPt) x) ⟶ V.unop :=
        homOfLE ((mem_iff_prinOpen_le V.unop.1 x).mp V.unop.2)
      exact colimit.w ((OpenNhds.inclusion (X := TopCat.of TenPt) x).op ⋙ G.obj) f.op }

lemma projective_genSheaf_prinOpen (x : TenPt) : Projective (genSheaf (prinOpen x)) where
  factors {G H} f e _ := by
    let G' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of TenPt) := G
    let H' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of TenPt) := H
    let e' : G' ⟶ H' := e
    have hEpi' : Epi e' := inferInstanceAs (Epi e)
    have hS : (ShortComplex.mk e' (0 : H' ⟶ 0) (by simp)).Exact := by
      rw [ShortComplex.exact_iff_epi _ rfl]
      exact hEpi'
    have hStalk :
        ((ShortComplex.mk e' (0 : H' ⟶ 0) (by simp)).map
          (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of TenPt) ⋙
            TopCat.Presheaf.stalkFunctor (X := TopCat.of TenPt) AddCommGrpCat.{0} x)).Exact :=
      (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (X := TopCat.of TenPt) _).mp hS x
    have hEpiStalk :
        Epi ((TopCat.Presheaf.stalkFunctor (X := TopCat.of TenPt) AddCommGrpCat.{0} x).map
          e.hom) := by
      have hg0 : ((ShortComplex.mk e' (0 : H' ⟶ 0) (by simp)).map
          (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of TenPt) ⋙
            TopCat.Presheaf.stalkFunctor (X := TopCat.of TenPt) AddCommGrpCat.{0} x)).g = 0 := by
        dsimp only [ShortComplex.map]
        exact CategoryTheory.Functor.map_zero
          (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of TenPt) ⋙
            TopCat.Presheaf.stalkFunctor (X := TopCat.of TenPt) AddCommGrpCat.{0} x) H' 0
      exact (ShortComplex.exact_iff_epi _ hg0).mp hStalk
    let eG : G.obj.obj (op (prinOpen x)) ≅
        (TopCat.Presheaf.stalkFunctor (X := TopCat.of TenPt) AddCommGrpCat.{0} x).obj G.obj :=
      evalPrinOpenIsoStalk x G
    let eH : H.obj.obj (op (prinOpen x)) ≅
        (TopCat.Presheaf.stalkFunctor (X := TopCat.of TenPt) AddCommGrpCat.{0} x).obj H.obj :=
      evalPrinOpenIsoStalk x H
    have hnat :
        e.hom.app (op (prinOpen x)) ≫ eH.hom =
          eG.hom ≫
            (TopCat.Presheaf.stalkFunctor (X := TopCat.of TenPt) AddCommGrpCat.{0} x).map e.hom :=
      (TopCat.Presheaf.stalkFunctor_map_germ (X := TopCat.of TenPt)
        (prinOpen x) x (le_refl x) e.hom).symm
    have hSurjStalk : Function.Surjective
        ((TopCat.Presheaf.stalkFunctor (X := TopCat.of TenPt) AddCommGrpCat.{0} x).map e.hom) :=
      (AddCommGrpCat.epi_iff_surjective _).mp hEpiStalk
    have hSurj : Function.Surjective (e.hom.app (op (prinOpen x))) := by
      intro b
      obtain ⟨a, ha⟩ := hSurjStalk (eH.hom b)
      refine ⟨eG.inv a, ?_⟩
      have h1 : eH.hom (e.hom.app (op (prinOpen x)) (eG.inv a)) =
          (TopCat.Presheaf.stalkFunctor (X := TopCat.of TenPt) AddCommGrpCat.{0} x).map e.hom
            (eG.hom (eG.inv a)) :=
        ConcreteCategory.congr_hom hnat (eG.inv a)
      have h2 : eG.hom (eG.inv a) = a := Iso.inv_hom_id_apply eG a
      have h3 : eH.hom (e.hom.app (op (prinOpen x)) (eG.inv a)) = eH.hom b :=
        h1.trans ((congrArg ((TopCat.Presheaf.stalkFunctor (X := TopCat.of TenPt)
          AddCommGrpCat.{0} x).map e.hom) h2).trans ha)
      exact (Iso.hom_inv_id_apply eH _).symm.trans
        ((congrArg eH.inv h3).trans (Iso.hom_inv_id_apply eH b))
    obtain ⟨s, hs⟩ := hSurj (homGenSheafEquiv (prinOpen x) H f)
    refine ⟨(homGenSheafEquiv (prinOpen x) G).symm s, ?_⟩
    apply (homGenSheafEquiv (prinOpen x) H).injective
    rw [homGenSheafEquiv_comp, AddEquiv.apply_symm_apply, hs]

/-! ### 5. Cardinality helpers for exact sequences in `AddCommGrpCat` -/

lemma subsingleton_biprod {A B : AddCommGrpCat.{w}} (hA : Subsingleton A) (hB : Subsingleton B) :
    Subsingleton (A ⊞ B : AddCommGrpCat.{w}) := by
  have : Subsingleton (A × B) := inferInstance
  exact Equiv.subsingleton
    (AddCommGrpCat.biprodIsoProd A B).addCommGroupIsoToAddEquiv.toEquiv

lemma card_eq_card_range_mul_card_ker {A B : AddCommGrpCat.{w}} (f : A ⟶ B) :
    Nat.card A = Nat.card f.hom.range * Nat.card f.hom.ker := by
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f.hom.ker.toSubgroup
  have heq := (QuotientAddGroup.quotientKerEquivRange f.hom).toEquiv
  change Nat.card A = Nat.card (A ⧸ f.hom.ker) * Nat.card f.hom.ker at hlag
  rw [Nat.card_congr heq] at hlag
  exact hlag

lemma eq_zero_of_card_ker_eq {A B : AddCommGrpCat.{w}} (f : A ⟶ B) (hFin : Finite A)
    (hcard : Nat.card f.hom.ker = Nat.card A) : f = 0 := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype f.hom.ker := Fintype.ofFinite _
  have hc : Fintype.card f.hom.ker = Fintype.card A := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]
  have hsurj : Function.Surjective (Subtype.val : f.hom.ker → A) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hc⟩).2
  ext z
  obtain ⟨⟨w, hw⟩, rfl⟩ := hsurj z
  exact hw

lemma finite_of_shortComplex_exact {S : ShortComplex AddCommGrpCat.{w}} (hex : S.Exact)
    (h1 : Finite S.X₁) (h3 : Finite S.X₃) : Finite S.X₂ := by
  have hrk : S.f.hom.range = S.g.hom.ker := S.ab_exact_iff_range_eq_ker.mp hex
  have hFinKer : Finite S.g.hom.ker := by
    rw [← hrk]
    exact Finite.of_surjective (fun a : S.X₁ => (⟨S.f a, ⟨a, rfl⟩⟩ : S.f.hom.range))
      (fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩)
  have hFinQuot : Finite (S.X₂ ⧸ S.g.hom.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange S.g.hom).toEquiv.symm
  have hsec : ∀ q : S.X₂ ⧸ S.g.hom.ker, ∃ b : S.X₂, QuotientAddGroup.mk b = q :=
    QuotientAddGroup.mk_surjective
  choose sec hsec_eq using hsec
  refine Finite.of_surjective
    (fun p : (S.X₂ ⧸ S.g.hom.ker) × S.g.hom.ker => sec p.1 + p.2.1) ?_
  intro b
  have hmem : b - sec (QuotientAddGroup.mk b) ∈ S.g.hom.ker := by
    have hq : (QuotientAddGroup.mk (sec (QuotientAddGroup.mk b)) : S.X₂ ⧸ S.g.hom.ker) =
        QuotientAddGroup.mk b := hsec_eq _
    rw [QuotientAddGroup.eq] at hq
    simpa [sub_eq_add_neg, add_comm] using hq
  exact ⟨(QuotientAddGroup.mk b, ⟨b - sec (QuotientAddGroup.mk b), hmem⟩), add_sub_cancel _ _⟩

lemma card_le_mul_of_exact {S : ShortComplex AddCommGrpCat.{w}} (hex : S.Exact)
    (h1 : Finite S.X₁) (h3 : Finite S.X₃) :
    Finite S.X₂ ∧ Nat.card S.X₂ ≤ Nat.card S.X₁ * Nat.card S.X₃ := by
  have hFinB : Finite S.X₂ := finite_of_shortComplex_exact hex h1 h3
  refine ⟨hFinB, ?_⟩
  have hrk : S.f.hom.range = S.g.hom.ker := S.ab_exact_iff_range_eq_ker.mp hex
  have hlag := card_eq_card_range_mul_card_ker S.g
  have hle1 : Nat.card S.g.hom.ker ≤ Nat.card S.X₁ := by
    rw [← hrk]
    exact Nat.card_le_card_of_surjective (fun a : S.X₁ => (⟨S.f a, ⟨a, rfl⟩⟩ : S.f.hom.range))
      (fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩)
  have hle2 : Nat.card S.g.hom.range ≤ Nat.card S.X₃ :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [hlag, Nat.mul_comm]
  exact Nat.mul_le_mul hle1 hle2

lemma card_of_exact_four {A B C D : AddCommGrpCat.{w}}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (hfinj : Function.Injective f)
    (hrk1 : f.hom.range = g.hom.ker)
    (hrk2 : g.hom.range = h.hom.ker)
    (hhsurj : Function.Surjective h)
    (_hFinA : Finite A) (_hFinB : Finite B) (hFinC : Finite C) :
    Finite D ∧ Nat.card A * Nat.card C = Nat.card B * Nat.card D := by
  have hFinD : Finite D := Finite.of_surjective h hhsurj
  refine ⟨hFinD, ?_⟩
  have hA : Nat.card A = Nat.card g.hom.ker := by
    rw [← hrk1]
    exact Nat.card_congr (Equiv.ofBijective (fun a : A => (⟨f a, ⟨a, rfl⟩⟩ : f.hom.range))
      ⟨fun a₁ a₂ heq => hfinj (congrArg Subtype.val heq),
       fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩)
  have hB : Nat.card B = Nat.card g.hom.range * Nat.card g.hom.ker :=
    card_eq_card_range_mul_card_ker g
  have hC : Nat.card C = Nat.card D * Nat.card h.hom.ker := by
    have hlag := card_eq_card_range_mul_card_ker h
    have hrD : Nat.card h.hom.range = Nat.card D :=
      Nat.card_congr (Equiv.ofBijective (Subtype.val : h.hom.range → D)
        ⟨Subtype.val_injective, fun d => let ⟨c, hc⟩ := hhsurj d; ⟨⟨d, ⟨c, hc⟩⟩, rfl⟩⟩)
    rw [hrD] at hlag
    exact hlag
  rw [← hrk2] at hC
  rw [hA, hB, hC]
  ring

lemma card_biprod {A B : AddCommGrpCat.{w}} (hA : Finite A) (hB : Finite B) :
    Finite (A ⊞ B : AddCommGrpCat.{w}) ∧
      Nat.card (A ⊞ B : AddCommGrpCat.{w}) = Nat.card A * Nat.card B := by
  have e := (AddCommGrpCat.biprodIsoProd A B).addCommGroupIsoToAddEquiv.toEquiv
  exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e, Nat.card_prod]⟩

/-! ### 6. Explicit `H⁰`, `H¹`, `H²` calculations for `F0` on `TenPt` (parametric in `HasExt`) -/

section Cohomology

variable [HasExt.{1} (Sheaf (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0})]

noncomputable def H0Equiv (U : Opens TenPt) : F0.H' 0 U ≃+ LCZ2 U :=
  Abelian.Ext.addEquiv₀.trans (homGenSheafEquiv U F0)

noncomputable def H2EquivH'Top : F0.H 2 ≃+ F0.H' 2 ⊤ where
  toFun x := (Abelian.Ext.mk₀ constZIsoGenTop.inv).comp x (zero_add 2)
  invFun y := (Abelian.Ext.mk₀ constZIsoGenTop.hom).comp y (zero_add 2)
  left_inv x := by
    dsimp only
    exact (Abelian.Ext.mk₀_comp_mk₀_assoc constZIsoGenTop.hom constZIsoGenTop.inv x).trans
      (by rw [Iso.hom_inv_id, Abelian.Ext.mk₀_id_comp])
  right_inv y := by
    dsimp only
    let y' : Abelian.Ext (genSheaf ⊤) F0 2 := y
    exact (Abelian.Ext.mk₀_comp_mk₀_assoc constZIsoGenTop.inv constZIsoGenTop.hom y').trans
      (by rw [Iso.inv_hom_id, Abelian.Ext.mk₀_id_comp])
  map_add' x y := Abelian.Ext.comp_add _ x y (zero_add 2)

lemma subsingleton_H'_bot (n : ℕ) : Subsingleton (F0.H' n ⊥) := by
  have h0 : (𝟙 (genSheaf ⊥) : genSheaf ⊥ ⟶ genSheaf ⊥) = 0 := by
    apply (homGenSheafEquiv ⊥ (genSheaf ⊥)).injective
    have := subsingleton_sheaf_bot (genSheaf ⊥)
    exact Subsingleton.elim _ _
  have hz : ∀ z : Abelian.Ext (genSheaf ⊥) F0 n, z = 0 := fun z => by
    rw [← Abelian.Ext.mk₀_id_comp z, h0, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

lemma subsingleton_H'_prinOpen_succ (x : TenPt) (n : ℕ) :
    Subsingleton (F0.H' (n + 1) (prinOpen x)) := by
  have := projective_genSheaf_prinOpen x
  exact Abelian.Ext.subsingleton_of_projective (genSheaf (prinOpen x)) F0 n

lemma card_H0_prinOpen (x : TenPt) :
    Finite (F0.H' 0 (prinOpen x)) ∧ Nat.card (F0.H' 0 (prinOpen x)) = 2 := by
  obtain ⟨_, hC⟩ := card_LCZ2_of_conn (prinOpen x) x (le_refl x)
    (fun y s => s.2 y ⟨x, le_refl x⟩ y.2)
  exact ⟨Finite.of_equiv _ (H0Equiv (prinOpen x)).toEquiv.symm,
    by rw [Nat.card_congr (H0Equiv (prinOpen x)).toEquiv, hC]⟩

lemma card_H0_W0 : Finite (F0.H' 0 W0) ∧ Nat.card (F0.H' 0 W0) = 4 := by
  have hf : TenPt.p false ∈ W0 := Or.inl (le_refl (TenPt.p false))
  have ht : TenPt.p true ∈ W0 := Or.inr (le_refl (TenPt.p true))
  let e : LCZ2 W0 ≃ ZMod 2 × ZMod 2 :=
    { toFun := fun s => (s.1 ⟨.p false, hf⟩, s.1 ⟨.p true, ht⟩)
      invFun := fun c =>
        ⟨fun y => match y.1 with
          | .p false => c.1
          | .p true => c.2
          | .t _ => 0
          | .m _ => 0,
         fun x y hxy => by
          rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
          cases x <;> cases y <;>
            simp [W0, Opens.mem_sup, mem_prinOpen_iff, leTen_iff, leTenB] at hx hy hxy ⊢
          subst hxy; rfl⟩
      left_inv := fun s => by
        apply Subtype.ext; funext ⟨y, hy⟩
        cases y with
        | p b => cases b <;> rfl
        | t l =>
          exfalso; rcases hy with h | h <;> simp [mem_prinOpen_iff, leTen_iff, leTenB] at h
        | m i =>
          exfalso; rcases hy with h | h <;> simp [mem_prinOpen_iff, leTen_iff, leTenB] at h
      right_inv := fun ⟨_, _⟩ => rfl }
  have hLC : Finite (LCZ2 W0) ∧ Nat.card (LCZ2 W0) = 4 :=
    ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]⟩
  have := hLC.1
  exact ⟨Finite.of_equiv _ (H0Equiv W0).toEquiv.symm,
    by rw [Nat.card_congr (H0Equiv W0).toEquiv, hLC.2]⟩

lemma subsingleton_H'_W0_succ (n : ℕ) : Subsingleton (F0.H' (n + 1) W0) := by
  let S := Opens.mayerVietorisSquare (prinOpen (.p false)) (prinOpen (.p true))
  have hex := (S.sequence_exact F0 n (n + 1) rfl).exact' 2 3 4
  have h1 : Subsingleton (F0.H' n S.X₁) := by
    change Subsingleton (F0.H' n (prinOpen (.p false) ⊓ prinOpen (.p true)))
    rw [prinOpen_p_inter]
    exact subsingleton_H'_bot n
  have h2 : Subsingleton (F0.H' (n + 1) S.X₂ ⊞ F0.H' (n + 1) S.X₃ : AddCommGrpCat.{1}) :=
    subsingleton_biprod (subsingleton_H'_prinOpen_succ (.p false) n)
      (subsingleton_H'_prinOpen_succ (.p true) n)
  obtain ⟨hFin, hcard⟩ :=
    card_le_mul_of_exact hex (@Finite.of_subsingleton _ h1) (@Finite.of_subsingleton _ h2)
  have h1c : Nat.card (F0.H' n S.X₁) = 1 := @Nat.card_unique _ ⟨0⟩ h1
  have h2c : Nat.card (F0.H' (n + 1) S.X₂ ⊞ F0.H' (n + 1) S.X₃ : AddCommGrpCat.{1}) = 1 :=
    @Nat.card_unique _ ⟨0⟩ h2
  change Nat.card (F0.H' (n + 1) W0) ≤
    Nat.card (F0.H' n S.X₁) *
      Nat.card (F0.H' (n + 1) S.X₂ ⊞ F0.H' (n + 1) S.X₃ : AddCommGrpCat.{1}) at hcard
  rw [h1c, h2c, mul_one] at hcard
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  have : Finite (F0.H' (n + 1) W0) := hFin
  have hlt : 1 < Nat.card (F0.H' (n + 1) W0) := Finite.one_lt_card_iff_nontrivial.mpr hns
  omega

lemma card_H0_pairT (r s : Fin 4) :
    Finite (F0.H' 0 (pairT r s)) ∧ Nat.card (F0.H' 0 (pairT r s)) = 2 := by
  have hp : TenPt.p false ∈ pairT r s :=
    Or.inl ((mem_prinOpen_iff _ _).mpr (by simp [leTen_iff, leTenB]))
  obtain ⟨_, hC⟩ := card_LCZ2_of_conn (pairT r s) (.p false) hp (fun ⟨y, hy⟩ u => by
    rcases hy with hy | hy
    · have h1 := u.2 ⟨y, Or.inl hy⟩ ⟨.t r, Or.inl (le_refl (TenPt.t r))⟩ hy
      have h2 := u.2 ⟨.p false, hp⟩ ⟨.t r, Or.inl (le_refl (TenPt.t r))⟩
        (by simp [leTen_iff, leTenB])
      exact h1.trans h2.symm
    · have h1 := u.2 ⟨y, Or.inr hy⟩ ⟨.t s, Or.inr (le_refl (TenPt.t s))⟩ hy
      have h2 := u.2 ⟨.p false, hp⟩ ⟨.t s, Or.inr (le_refl (TenPt.t s))⟩
        (by simp [leTen_iff, leTenB])
      exact h1.trans h2.symm)
  exact ⟨Finite.of_equiv _ (H0Equiv (pairT r s)).toEquiv.symm,
    by rw [Nat.card_congr (H0Equiv (pairT r s)).toEquiv, hC]⟩

lemma toBiprod_zero_injective (U V : Opens TenPt) :
    Function.Injective ((Opens.mayerVietorisSquare U V).toBiprod F0 0) := by
  let S := Opens.mayerVietorisSquare U V
  intro x y hxy
  have h1 := congrArg (fun z => (AddCommGrpCat.biprodIsoProd
    ((F0.cohomologyPresheaf 0).obj (op S.X₂))
    ((F0.cohomologyPresheaf 0).obj (op S.X₃))).hom z) hxy
  rw [S.toBiprod_apply, S.toBiprod_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at h1
  have hfst : ((F0.cohomologyPresheaf 0).map (homOfLE le_sup_left : U ⟶ U ⊔ V).op) x =
      ((F0.cohomologyPresheaf 0).map (homOfLE le_sup_left : U ⟶ U ⊔ V).op) y :=
    congrArg Prod.fst h1
  have hsnd : ((F0.cohomologyPresheaf 0).map (homOfLE le_sup_right : V ⟶ U ⊔ V).op) x =
      ((F0.cohomologyPresheaf 0).map (homOfLE le_sup_right : V ⟶ U ⊔ V).op) y :=
    congrArg Prod.snd h1
  have hnat : ∀ (W : Opens TenPt) (hW : W ≤ U ⊔ V) (z : F0.H' 0 (U ⊔ V)),
      H0Equiv W (((F0.cohomologyPresheaf 0).map (homOfLE hW).op) z) =
        (F0.obj.map (homOfLE hW).op) (H0Equiv (U ⊔ V) z) := by
    intro W hW z
    let z' : Abelian.Ext (genSheaf (U ⊔ V)) F0 0 := z
    let gW : genSheaf W ⟶ genSheaf (U ⊔ V) :=
      (presheafToSheaf (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0}).map
        (Functor.whiskerRight (yoneda.map (homOfLE hW)) AddCommGrpCat.free)
    let w' : Abelian.Ext (genSheaf W) F0 0 := (Abelian.Ext.mk₀ gW).comp z' (zero_add 0)
    have hpre : Abelian.Ext.addEquiv₀ w' = gW ≫ Abelian.Ext.addEquiv₀ z' := by
      apply (Abelian.Ext.mk₀_bijective (X := genSheaf W) (Y := F0)).injective
      rw [Abelian.Ext.mk₀_addEquiv₀_apply, ← Abelian.Ext.mk₀_comp_mk₀,
          Abelian.Ext.mk₀_addEquiv₀_apply]
    change homGenSheafEquiv W F0 (Abelian.Ext.addEquiv₀ w') =
      (F0.obj.map (homOfLE hW).op) (homGenSheafEquiv (U ⊔ V) F0 (Abelian.Ext.addEquiv₀ z'))
    rw [hpre]
    set φ := Abelian.Ext.addEquiv₀ z'
    change (((sheafificationAdjunction (Opens.grothendieckTopology TenPt)
        AddCommGrpCat.{0}).homEquiv _ F0 (gW ≫ φ)).app (op W)) (FreeAbelianGroup.of (𝟙 W)) =
      (F0.obj.map (homOfLE hW).op) ((((sheafificationAdjunction (Opens.grothendieckTopology TenPt)
        AddCommGrpCat.{0}).homEquiv _ F0 φ).app (op (U ⊔ V))) (FreeAbelianGroup.of (𝟙 (U ⊔ V))))
    have hmap :
        (sheafificationAdjunction (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0}).homEquiv
          _ F0 (gW ≫ φ) =
          Functor.whiskerRight (yoneda.map (homOfLE hW)) AddCommGrpCat.free ≫
            ((sheafificationAdjunction (Opens.grothendieckTopology TenPt)
              AddCommGrpCat.{0}).homEquiv _ F0 φ) :=
      Adjunction.homEquiv_naturality_left _ _ _
    rw [hmap]
    set ψ := (sheafificationAdjunction (Opens.grothendieckTopology TenPt)
      AddCommGrpCat.{0}).homEquiv _ F0 φ
    have hn := ConcreteCategory.congr_hom (ψ.naturality (homOfLE hW).op)
      (FreeAbelianGroup.of (𝟙 (U ⊔ V)))
    change ψ.app (op W) (FreeAbelianGroup.of (homOfLE hW ≫ 𝟙 (U ⊔ V))) =
      (F0.obj.map (homOfLE hW).op) (ψ.app (op (U ⊔ V)) (FreeAbelianGroup.of (𝟙 (U ⊔ V)))) at hn
    rw [Category.comp_id] at hn
    change ψ.app (op W) (FreeAbelianGroup.of (𝟙 W ≫ homOfLE hW)) =
      (F0.obj.map (homOfLE hW).op) (ψ.app (op (U ⊔ V)) (FreeAbelianGroup.of (𝟙 (U ⊔ V))))
    rw [Category.id_comp]
    exact hn
  apply (H0Equiv (U ⊔ V)).injective
  apply Subtype.ext
  funext ⟨z, hz⟩
  rcases hz with hzU | hzV
  · have := congrArg (H0Equiv U) hfst
    rw [hnat U le_sup_left x, hnat U le_sup_left y] at this
    exact congrFun (congrArg Subtype.val this) ⟨z, hzU⟩
  · have := congrArg (H0Equiv V) hsnd
    rw [hnat V le_sup_right x, hnat V le_sup_right y] at this
    exact congrFun (congrArg Subtype.val this) ⟨z, hzV⟩

lemma card_H1_pairT {r s : Fin 4} (hrs : r ≠ s) :
    Finite (F0.H' 1 (pairT r s)) ∧ Nat.card (F0.H' 1 (pairT r s)) = 2 := by
  let S := Opens.mayerVietorisSquare (prinOpen (.t r)) (prinOpen (.t s))
  have hex := S.sequence_exact F0 0 1 rfl
  have hrk1 : (S.toBiprod F0 0).hom.range = (S.fromBiprod F0 0).hom.ker :=
    ShortComplex.ab_exact_iff_range_eq_ker.mp (hex.exact' 0 1 2)
  have hrk2 : (S.fromBiprod F0 0).hom.range = (S.δ F0 0 1 rfl).hom.ker :=
    ShortComplex.ab_exact_iff_range_eq_ker.mp (hex.exact' 1 2 3)
  have hsub : Subsingleton (F0.H' 1 S.X₂ ⊞ F0.H' 1 S.X₃ : AddCommGrpCat.{1}) :=
    subsingleton_biprod (subsingleton_H'_prinOpen_succ (.t r) 0)
      (subsingleton_H'_prinOpen_succ (.t s) 0)
  have hsurj : Function.Surjective (S.δ F0 0 1 rfl) := by
    intro y
    exact (ShortComplex.ab_exact_iff _).mp (hex.exact' 2 3 4) y
      (@Subsingleton.elim _ hsub _ _)
  have hA := card_H0_pairT r s
  have hBr := card_H0_prinOpen (.t r)
  have hBs := card_H0_prinOpen (.t s)
  have hB := card_biprod hBr.1 hBs.1
  have hC : Finite (F0.H' 0 S.X₁) ∧ Nat.card (F0.H' 0 S.X₁) = 4 := by
    change Finite (F0.H' 0 (prinOpen (.t r) ⊓ prinOpen (.t s))) ∧
      Nat.card (F0.H' 0 (prinOpen (.t r) ⊓ prinOpen (.t s))) = 4
    rw [prinOpen_t_inter hrs]
    exact card_H0_W0
  obtain ⟨hFinD, hEq⟩ := card_of_exact_four (S.toBiprod F0 0) (S.fromBiprod F0 0)
    (S.δ F0 0 1 rfl) (toBiprod_zero_injective _ _) hrk1 hrk2 hsurj hA.1 hB.1 hC.1
  refine ⟨hFinD, ?_⟩
  change Nat.card (F0.H' 0 (pairT r s)) * Nat.card (F0.H' 0 S.X₁) =
    Nat.card (F0.H' 0 (prinOpen (.t r)) ⊞ F0.H' 0 (prinOpen (.t s)) : AddCommGrpCat.{1}) *
      Nat.card (F0.H' 1 (pairT r s)) at hEq
  rw [hA.2, hC.2, hB.2, hBr.2, hBs.2] at hEq
  omega

lemma card_H1_m_inter {i j : Fin 4} (hij : i ≠ j) :
    Finite (F0.H' 1 (prinOpen (.m i) ⊓ prinOpen (.m j))) ∧
      Nat.card (F0.H' 1 (prinOpen (.m i) ⊓ prinOpen (.m j))) = 2 := by
  obtain ⟨r, s, hrs, heq⟩ := prinOpen_m_inter_eq_pairT hij
  rw [heq]
  exact card_H1_pairT hrs

lemma subsingleton_H1_m_triple_inter {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Subsingleton (F0.H' 1 (prinOpen (.m i) ⊓ prinOpen (.m j) ⊓ prinOpen (.m k))) := by
  obtain ⟨l, heq⟩ := prinOpen_m_triple_inter hij hik hjk
  rw [heq]
  exact subsingleton_H'_prinOpen_succ (.t l) 0

lemma card_H2_V01 : Finite (F0.H' 2 V01) ∧ Nat.card (F0.H' 2 V01) ≤ 2 := by
  let S := Opens.mayerVietorisSquare (prinOpen (.m 0)) (prinOpen (.m 1))
  have hex := (S.sequence_exact F0 1 2 rfl).exact' 2 3 4
  have h1 := card_H1_m_inter (by decide : (0 : Fin 4) ≠ 1)
  have hsub : Subsingleton (F0.H' 2 S.X₂ ⊞ F0.H' 2 S.X₃ : AddCommGrpCat.{1}) :=
    subsingleton_biprod (subsingleton_H'_prinOpen_succ (.m 0) 1)
      (subsingleton_H'_prinOpen_succ (.m 1) 1)
  obtain ⟨hFin, hle⟩ := card_le_mul_of_exact hex h1.1 (@Finite.of_subsingleton _ hsub)
  refine ⟨hFin, ?_⟩
  have h2c : Nat.card (F0.H' 2 S.X₂ ⊞ F0.H' 2 S.X₃ : AddCommGrpCat.{1}) = 1 :=
    @Nat.card_unique _ ⟨0⟩ hsub
  change Nat.card (F0.H' 2 V01) ≤
    Nat.card (F0.H' 1 (prinOpen (.m 0) ⊓ prinOpen (.m 1))) *
      Nat.card (F0.H' 2 S.X₂ ⊞ F0.H' 2 S.X₃ : AddCommGrpCat.{1}) at hle
  rw [h2c, mul_one] at hle
  exact hle.trans (le_of_eq h1.2)

lemma card_H1_V01_inter_U2 :
    Finite (F0.H' 1 (V01 ⊓ prinOpen (.m 2))) ∧
      Nat.card (F0.H' 1 (V01 ⊓ prinOpen (.m 2))) ≤ 4 := by
  rw [V01_inter_U2_eq]
  let A := prinOpen (.m 0) ⊓ prinOpen (.m 2)
  let B := prinOpen (.m 1) ⊓ prinOpen (.m 2)
  let S := Opens.mayerVietorisSquare A B
  have hex := S.sequence_exact F0 0 1 rfl
  have hrk_left : (S.toBiprod F0 0).hom.range = (S.fromBiprod F0 0).hom.ker :=
    ShortComplex.ab_exact_iff_range_eq_ker.mp (hex.exact' 0 1 2)
  have hrk_mid : (S.fromBiprod F0 0).hom.range = (S.δ F0 0 1 rfl).hom.ker :=
    ShortComplex.ab_exact_iff_range_eq_ker.mp (hex.exact' 1 2 3)
  have hAB : A ⊓ B = prinOpen (.t 3) := by
    refine SetLike.ext fun x => ?_
    cases x with
    | p b => simp [A, B, mem_prinOpen_iff, leTen_iff, leTenB]
    | t l =>
      have hfin : ∀ l : Fin 4, (l ≠ 0 ∧ l ≠ 2) ∧ (l ≠ 1 ∧ l ≠ 2) ↔ l = 3 := by decide
      simpa [A, B, mem_prinOpen_iff, leTen_iff, leTenB] using hfin l
    | m k =>
      have hfin : ∀ k : Fin 4, ¬ ((k = 0 ∧ k = 2) ∧ (k = 1 ∧ k = 2)) := by decide
      simpa [A, B, mem_prinOpen_iff, leTen_iff, leTenB] using hfin k
  have hA0 : Finite (F0.H' 0 A) ∧ Nat.card (F0.H' 0 A) = 2 := by
    obtain ⟨r, s, _, hr⟩ := prinOpen_m_inter_eq_pairT (by decide : (0 : Fin 4) ≠ 2)
    have hrA : A = pairT r s := hr
    rw [hrA]; exact card_H0_pairT r s
  have hB0 : Finite (F0.H' 0 B) ∧ Nat.card (F0.H' 0 B) = 2 := by
    obtain ⟨r, s, _, hr⟩ := prinOpen_m_inter_eq_pairT (by decide : (1 : Fin 4) ≠ 2)
    have hrB : B = pairT r s := hr
    rw [hrB]; exact card_H0_pairT r s
  have hAB0 : Finite (F0.H' 0 (A ⊓ B)) ∧ Nat.card (F0.H' 0 (A ⊓ B)) = 2 := by
    rw [hAB]; exact card_H0_prinOpen (.t 3)
  have hAUB0 : Finite (F0.H' 0 (A ⊔ B)) ∧ Nat.card (F0.H' 0 (A ⊔ B)) = 2 := by
    have hp : TenPt.p false ∈ A ⊔ B :=
      Or.inl ⟨(mem_prinOpen_iff _ _).mpr (by simp [leTen_iff, leTenB]),
        (mem_prinOpen_iff _ _).mpr (by simp [leTen_iff, leTenB])⟩
    obtain ⟨_, hC⟩ := card_LCZ2_of_conn (A ⊔ B) (.p false) hp (fun ⟨y, hy⟩ u => by
      have h3 : TenPt.t 3 ∈ A ⊔ B :=
        Or.inl ⟨(mem_prinOpen_iff _ _).mpr (by simp [leTen_iff, leTenB]),
          (mem_prinOpen_iff _ _).mpr (by simp [leTen_iff, leTenB])⟩
      cases y with
      | p b =>
        have e1 := u.2 ⟨.p b, hy⟩ ⟨.t 3, h3⟩ (by simp [leTen_iff, leTenB])
        have e2 := u.2 ⟨.p false, hp⟩ ⟨.t 3, h3⟩ (by simp [leTen_iff, leTenB])
        exact e1.trans e2.symm
      | t l =>
        exact (u.2 ⟨.p false, hp⟩ ⟨.t l, hy⟩ (by simp [leTen_iff, leTenB])).symm
      | m k =>
        exfalso
        have hfin : ∀ k : Fin 4, ¬ ((k = 0 ∧ k = 2) ∨ (k = 1 ∧ k = 2)) := by decide
        exact hfin k (by simpa [A, B, mem_prinOpen_iff, leTen_iff, leTenB] using hy))
    exact ⟨Finite.of_equiv _ (H0Equiv (A ⊔ B)).toEquiv.symm,
      by rw [Nat.card_congr (H0Equiv (A ⊔ B)).toEquiv, hC]⟩
  have hBip0 := card_biprod hA0.1 hB0.1
  have hkerδ : Nat.card (S.δ F0 0 1 rfl).hom.ker = 2 := by
    rw [← hrk_mid]
    have hlag := card_eq_card_range_mul_card_ker (S.fromBiprod F0 0)
    have hk : Nat.card (S.fromBiprod F0 0).hom.ker = 2 := by
      rw [← hrk_left]
      have heq2 : F0.H' 0 (A ⊔ B) ≃ (S.toBiprod F0 0).hom.range :=
        Equiv.ofBijective (fun a => ⟨S.toBiprod F0 0 a, ⟨a, rfl⟩⟩)
          ⟨fun a₁ a₂ h => toBiprod_zero_injective A B (congrArg Subtype.val h),
           fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
      rw [← Nat.card_congr heq2, hAUB0.2]
    change Nat.card (F0.H' 0 A ⊞ F0.H' 0 B : AddCommGrpCat.{1}) =
      Nat.card (S.fromBiprod F0 0).hom.range * Nat.card (S.fromBiprod F0 0).hom.ker at hlag
    rw [hBip0.2, hA0.2, hB0.2, hk] at hlag
    omega
  have hδ0 : S.δ F0 0 1 rfl = 0 :=
    eq_zero_of_card_ker_eq (S.δ F0 0 1 rfl) hAB0.1 (hkerδ.trans hAB0.2.symm)
  have hA1 := card_H1_m_inter (by decide : (0 : Fin 4) ≠ 2)
  have hB1 := card_H1_m_inter (by decide : (1 : Fin 4) ≠ 2)
  have hBip1 := card_biprod hA1.1 hB1.1
  have hInj : Function.Injective (S.toBiprod F0 1) := by
    intro x y hxy
    have hsub : S.toBiprod F0 1 (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨z, hz⟩ := (ShortComplex.ab_exact_iff _).mp (hex.exact' 2 3 4) (x - y) hsub
    have hz0 : S.δ F0 0 1 rfl z = 0 := by rw [hδ0]; rfl
    exact sub_eq_zero.mp (hz.symm.trans hz0)
  have hFinBip1 : Finite (F0.H' 1 S.X₂ ⊞ F0.H' 1 S.X₃ : AddCommGrpCat.{1}) := hBip1.1
  exact ⟨Finite.of_injective _ hInj,
    (Nat.card_le_card_of_injective _ hInj).trans (by
      change Nat.card (F0.H' 1 A ⊞ F0.H' 1 B : AddCommGrpCat.{1}) ≤ 4
      rw [hBip1.2, hA1.2, hB1.2])⟩

lemma card_H2_V012 : Finite (F0.H' 2 V012) ∧ Nat.card (F0.H' 2 V012) ≤ 8 := by
  let S := Opens.mayerVietorisSquare V01 (prinOpen (.m 2))
  have hex := (S.sequence_exact F0 1 2 rfl).exact' 2 3 4
  have h1 := card_H1_V01_inter_U2
  have h2 := card_H2_V01
  have hsub2 := subsingleton_H'_prinOpen_succ (.m 2) 1
  have hBip := card_biprod h2.1 (@Finite.of_subsingleton _ hsub2)
  obtain ⟨hFin, hle⟩ := card_le_mul_of_exact hex h1.1 hBip.1
  refine ⟨hFin, ?_⟩
  have hu : Nat.card (F0.H' 2 (prinOpen (.m 2))) = 1 := @Nat.card_unique _ ⟨0⟩ hsub2
  change Nat.card (F0.H' 2 V012) ≤
    Nat.card (F0.H' 1 (V01 ⊓ prinOpen (.m 2))) *
      Nat.card (F0.H' 2 V01 ⊞ F0.H' 2 (prinOpen (.m 2)) : AddCommGrpCat.{1}) at hle
  rw [hBip.2, hu, mul_one] at hle
  exact hle.trans (Nat.mul_le_mul h1.2 h2.2)

lemma card_H1_V012_inter_U3 :
    Finite (F0.H' 1 (V012 ⊓ prinOpen (.m 3))) ∧
      Nat.card (F0.H' 1 (V012 ⊓ prinOpen (.m 3))) ≤ 4 := by
  rw [V012_inter_U3_eq]
  let A := pairT 0 1
  let B := prinOpen (.t 2)
  let S := Opens.mayerVietorisSquare A B
  have hex := S.sequence_exact F0 0 1 rfl
  have hrk_left : (S.toBiprod F0 0).hom.range = (S.fromBiprod F0 0).hom.ker :=
    ShortComplex.ab_exact_iff_range_eq_ker.mp (hex.exact' 0 1 2)
  have hrk_mid : (S.fromBiprod F0 0).hom.range = (S.δ F0 0 1 rfl).hom.ker :=
    ShortComplex.ab_exact_iff_range_eq_ker.mp (hex.exact' 1 2 3)
  have hex_right := hex.exact' 2 3 4
  have hrk_right : (S.δ F0 0 1 rfl).hom.range = (S.toBiprod F0 1).hom.ker :=
    ShortComplex.ab_exact_iff_range_eq_ker.mp hex_right
  have hAB : A ⊓ B = W0 := by
    refine SetLike.ext fun x => ?_
    cases x with
    | p b => cases b <;> simp [A, B, pairT, W0, mem_prinOpen_iff, leTen_iff, leTenB]
    | t l =>
      have hfin : ∀ l : Fin 4, ¬ ((l = 0 ∨ l = 1) ∧ l = 2) := by decide
      simpa [A, B, pairT, W0, mem_prinOpen_iff, leTen_iff, leTenB] using hfin l
    | m k => simp [A, B, pairT, W0, mem_prinOpen_iff, leTen_iff, leTenB]
  have hA0 := card_H0_pairT 0 1
  have hB0 := card_H0_prinOpen (.t 2)
  have hAB0 : Finite (F0.H' 0 (A ⊓ B)) ∧ Nat.card (F0.H' 0 (A ⊓ B)) = 4 := by
    rw [hAB]; exact card_H0_W0
  have hAUB0 : Finite (F0.H' 0 (A ⊔ B)) ∧ Nat.card (F0.H' 0 (A ⊔ B)) = 2 := by
    have hp : TenPt.p false ∈ A ⊔ B :=
      Or.inr ((mem_prinOpen_iff _ _).mpr (by simp [leTen_iff, leTenB]))
    obtain ⟨_, hC⟩ := card_LCZ2_of_conn (A ⊔ B) (.p false) hp (fun ⟨y, hy⟩ u => by
      have ht2 : TenPt.t 2 ∈ A ⊔ B := Or.inr (le_refl (TenPt.t 2))
      cases y with
      | p b =>
        have e1 := u.2 ⟨.p b, hy⟩ ⟨.t 2, ht2⟩ (by simp [leTen_iff, leTenB])
        have e2 := u.2 ⟨.p false, hp⟩ ⟨.t 2, ht2⟩ (by simp [leTen_iff, leTenB])
        exact e1.trans e2.symm
      | t l => exact (u.2 ⟨.p false, hp⟩ ⟨.t l, hy⟩ (by simp [leTen_iff, leTenB])).symm
      | m k => exfalso; simp [A, B, pairT, mem_prinOpen_iff, leTen_iff, leTenB] at hy)
    exact ⟨Finite.of_equiv _ (H0Equiv (A ⊔ B)).toEquiv.symm,
      by rw [Nat.card_congr (H0Equiv (A ⊔ B)).toEquiv, hC]⟩
  have hBip0 := card_biprod hA0.1 hB0.1
  have hkerδ : Nat.card (S.δ F0 0 1 rfl).hom.ker = 2 := by
    rw [← hrk_mid]
    have hlag := card_eq_card_range_mul_card_ker (S.fromBiprod F0 0)
    have hk : Nat.card (S.fromBiprod F0 0).hom.ker = 2 := by
      rw [← hrk_left]
      have heq2 : F0.H' 0 (A ⊔ B) ≃ (S.toBiprod F0 0).hom.range :=
        Equiv.ofBijective (fun a => ⟨S.toBiprod F0 0 a, ⟨a, rfl⟩⟩)
          ⟨fun a₁ a₂ h => toBiprod_zero_injective A B (congrArg Subtype.val h),
           fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
      rw [← Nat.card_congr heq2, hAUB0.2]
    change Nat.card (F0.H' 0 A ⊞ F0.H' 0 B : AddCommGrpCat.{1}) =
      Nat.card (S.fromBiprod F0 0).hom.range * Nat.card (S.fromBiprod F0 0).hom.ker at hlag
    rw [hBip0.2, hA0.2, hB0.2, hk] at hlag
    omega
  have hrangeδ : Nat.card (S.δ F0 0 1 rfl).hom.range = 2 := by
    have hlag := card_eq_card_range_mul_card_ker (S.δ F0 0 1 rfl)
    change Nat.card (F0.H' 0 (A ⊓ B)) =
      Nat.card (S.δ F0 0 1 rfl).hom.range * Nat.card (S.δ F0 0 1 rfl).hom.ker at hlag
    rw [hAB0.2, hkerδ] at hlag
    omega
  have hA1 := card_H1_pairT (by decide : (0 : Fin 4) ≠ 1)
  have hsubB1 := subsingleton_H'_prinOpen_succ (.t 2) 0
  have hBip1 := card_biprod hA1.1 (@Finite.of_subsingleton _ hsubB1)
  have hFinH1 : Finite (F0.H' 1 (A ⊔ B)) :=
    finite_of_shortComplex_exact hex_right hAB0.1 hBip1.1
  refine ⟨hFinH1, ?_⟩
  have hlag := card_eq_card_range_mul_card_ker (S.toBiprod F0 1)
  have hFinBip1 : Finite (F0.H' 1 S.X₂ ⊞ F0.H' 1 S.X₃ : AddCommGrpCat.{1}) := hBip1.1
  have hleR : Nat.card (S.toBiprod F0 1).hom.range ≤ 2 := by
    refine (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ?_
    have hu : Nat.card (F0.H' 1 B) = 1 := @Nat.card_unique _ ⟨0⟩ hsubB1
    change Nat.card (F0.H' 1 A ⊞ F0.H' 1 B : AddCommGrpCat.{1}) ≤ 2
    rw [hBip1.2, hA1.2, hu, mul_one]
  change Nat.card (F0.H' 1 (A ⊔ B)) =
    Nat.card (S.toBiprod F0 1).hom.range * Nat.card (S.toBiprod F0 1).hom.ker at hlag
  rw [hlag, ← hrk_right, hrangeδ]
  omega

lemma card_H2_F0_le_32 : Finite (F0.H 2) ∧ Nat.card (F0.H 2) ≤ 32 := by
  let S := Opens.mayerVietorisSquare V012 (prinOpen (.m 3))
  have hex := (S.sequence_exact F0 1 2 rfl).exact' 2 3 4
  have h1 := card_H1_V012_inter_U3
  have h2 := card_H2_V012
  have hsub3 := subsingleton_H'_prinOpen_succ (.m 3) 1
  have hBip := card_biprod h2.1 (@Finite.of_subsingleton _ hsub3)
  obtain ⟨hFinTop, hleTop⟩ := card_le_mul_of_exact hex h1.1 hBip.1
  have hle32 : Nat.card (F0.H' 2 ⊤) ≤ 32 := by
    have heq : S.X₄ = ⊤ := V012_sup_U3_eq_top
    rw [← heq]
    refine hleTop.trans ?_
    have hu : Nat.card (F0.H' 2 (prinOpen (.m 3))) = 1 := @Nat.card_unique _ ⟨0⟩ hsub3
    change Nat.card (F0.H' 1 (V012 ⊓ prinOpen (.m 3))) *
      Nat.card (F0.H' 2 V012 ⊞ F0.H' 2 (prinOpen (.m 3)) : AddCommGrpCat.{1}) ≤ 32
    rw [hBip.2, hu, mul_one]
    exact (Nat.mul_le_mul h1.2 h2.2).trans (by norm_num)
  have : Finite (F0.H' 2 ⊤) := V012_sup_U3_eq_top ▸ hFinTop
  exact ⟨Finite.of_equiv _ H2EquivH'Top.toEquiv.symm,
    by rw [Nat.card_congr H2EquivH'Top.toEquiv]; exact hle32⟩

lemma exists_nonzeroH1 (i j : Fin 4) (hij : i ≠ j) :
    ∃ z : (F0.cohomologyPresheaf 1).obj (op (prinOpen (.m i) ⊓ prinOpen (.m j))), z ≠ 0 := by
  have := (card_H1_m_inter hij).1
  have hc := (card_H1_m_inter hij).2
  have hnt : Nontrivial (F0.H' 1 (prinOpen (.m i) ⊓ prinOpen (.m j))) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hc]; decide)
  exact exists_ne (0 : F0.H' 1 (prinOpen (.m i) ⊓ prinOpen (.m j)))

lemma no_surjection_H2_to_cech :
    ¬ ∃ (g : F0.H 2 →+ cechCohomology TenPt (F0.cohomologyPresheaf 1) 1),
        Function.Surjective g := by
  rintro ⟨g, hgsurj⟩
  obtain ⟨hFin, hle32⟩ := card_H2_F0_le_32
  exact cech_no_surjection_from_small (F0.cohomologyPresheaf 1)
    (fun i => subsingleton_H'_prinOpen_succ (.m i) 0)
    (fun i j k hij hik hjk => subsingleton_H1_m_triple_inter hij hik hjk)
    (fun i j hij => exists_nonzeroH1 i j hij)
    hFin hle32 g hgsurj

end Cohomology

/-! ### 7. Final refutation of `OMA.S_mo_336297.main` -/

theorem disproof_main :
    ¬ (∀ (X : Type) [TopologicalSpace X]
        (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}),
        letI : HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
          HasExt.standard _
        ∃ (f : cechCohomology X F.obj 2 →+ F.H 2)
          (g : F.H 2 →+ cechCohomology X (F.cohomologyPresheaf 1) 1),
          Function.Injective f ∧ Function.Surjective g ∧
          ∀ y : F.H 2, g y = 0 ↔ ∃ x : cechCohomology X F.obj 2, f x = y) := by
  intro hmain
  let _ : HasExt.{1} (Sheaf (Opens.grothendieckTopology TenPt) AddCommGrpCat.{0}) :=
    HasExt.standard _
  obtain ⟨_, g, _, hgsurj, _⟩ := hmain TenPt F0
  exact no_surjection_H2_to_cech ⟨g, hgsurj⟩

end Disproof336297

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336297.main) :=
  Disproof336297.disproof_main
