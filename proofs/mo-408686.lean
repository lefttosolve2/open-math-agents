import OMAStatements.S_mo_408686
import Mathlib

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

namespace CE408686

abbrev Z0 : ModuleCat.{0} ℤ := ModuleCat.of ℤ PUnit.{1}

def X3 (A B C : ModuleCat.{0} ℤ) : ℤ → ModuleCat.{0} ℤ
  | Int.ofNat 0 => A
  | Int.ofNat 1 => B
  | Int.ofNat 2 => C
  | _ => Z0

def d3 {A B C : ModuleCat.{0} ℤ} (f : A ⟶ B) (g : B ⟶ C) :
    ∀ n : ℤ, X3 A B C n ⟶ X3 A B C (n + 1)
  | Int.ofNat 0 => f
  | Int.ofNat 1 => g
  | Int.ofNat (_+2) => 0
  | Int.negSucc _ => 0

def K3 {A B C : ModuleCat.{0} ℤ} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0) :
    CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (X3 A B C) (d3 f g) (fun n => by
    match n with
    | Int.ofNat 0 => exact w
    | Int.ofNat 1 => exact comp_zero
    | Int.ofNat (_+2) => exact zero_comp
    | Int.negSucc _ => exact zero_comp)

lemma dK {A B C : ModuleCat.{0} ℤ} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0) (n : ℤ) :
    (K3 f g w).d n (n + 1) = d3 f g n := by
  simp only [K3, CochainComplex.of_d]

lemma d01 {A B C : ModuleCat.{0} ℤ} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0) :
    (K3 f g w).d 0 1 = f := dK f g w 0

lemma d12 {A B C : ModuleCat.{0} ℤ} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0) :
    (K3 f g w).d 1 2 = g := dK f g w 1

def p3 {A B C A' B' C' : ModuleCat.{0} ℤ} (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') :
    ∀ n : ℤ, X3 A B C n ⟶ X3 A' B' C' n
  | Int.ofNat 0 => a
  | Int.ofNat 1 => b
  | Int.ofNat 2 => c
  | Int.ofNat (_+3) => 0
  | Int.negSucc _ => 0

def F3 {A B C A' B' C' : ModuleCat.{0} ℤ} {f : A ⟶ B} {g : B ⟶ C} {w : f ≫ g = 0}
    {f' : A' ⟶ B'} {g' : B' ⟶ C'} {w' : f' ≫ g' = 0}
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (h1 : a ≫ f' = f ≫ b) (h2 : b ≫ g' = g ≫ c) :
    K3 f g w ⟶ K3 f' g' w' where
  f := p3 a b c
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [dK, dK]
    match i with
    | Int.ofNat 0 => exact h1
    | Int.ofNat 1 => exact h2
    | Int.ofNat 2 => exact comp_zero.trans zero_comp.symm
    | Int.ofNat (_+3) => exact zero_comp.trans zero_comp.symm
    | Int.negSucc _ => exact comp_zero.trans zero_comp.symm

lemma isZ : IsZero Z0 := ModuleCat.isZero_of_subsingleton _

lemma z3 (A B C : ModuleCat.{0} ℤ) (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) :
    IsZero (X3 A B C n) := by
  match n, h0, h1, h2 with
  | Int.ofNat 0, h0, _, _ => exact absurd rfl h0
  | Int.ofNat 1, _, h1, _ => exact absurd rfl h1
  | Int.ofNat 2, _, _, h2 => exact absurd rfl h2
  | Int.ofNat (_+3), _, _, _ => exact isZ
  | Int.negSucc _, _, _, _ => exact isZ

lemma z2 (A B : ModuleCat.{0} ℤ) (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    IsZero (X3 A B Z0 n) := by
  by_cases h2 : n = 2
  · subst h2
    exact isZ
  · exact z3 A B Z0 n h0 h1 h2

lemma z1 (A : ModuleCat.{0} ℤ) (n : ℤ) (h0 : n ≠ 0) : IsZero (X3 A Z0 Z0 n) := by
  by_cases h1 : n = 1
  · subst h1
    exact isZ
  · exact z2 A Z0 n h0 h1

lemma injZ {X : ModuleCat.{0} ℤ} (h : IsZero X) : CategoryTheory.Injective X :=
  ⟨fun _ _ _ => ⟨0, h.eq_of_tgt _ _⟩⟩

lemma injD (A : Type) [AddCommGroup A] (h : ∀ n : ℤ, n ≠ 0 → ∀ a : A, ∃ b : A, n • b = a) :
    CategoryTheory.Injective (ModuleCat.of ℤ A) := by
  classical
  choose f hf using h
  letI : DivisibleBy A ℤ :=
    { div := fun a n => if hn : n = 0 then 0 else f n hn a
      div_zero := fun a => dif_pos rfl
      div_cancel := fun {n} a hn => by
        show n • (if hn : n = 0 then 0 else f n hn a) = a
        rw [dif_neg hn]
        exact hf n hn a }
  have : Module.Injective ℤ A := by
    apply Module.Baer.injective
    apply Module.Baer.of_divisible
  apply Module.injective_object_of_injective_module

abbrev Zs : AddSubgroup ℚ := (Int.castAddHom ℚ).range
abbrev Az : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
abbrev Bq : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℚ
abbrev Cq : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℚ ⧸ Zs)

def u : Az ⟶ Bq := ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap
def v : Bq ⟶ Cq := ModuleCat.ofHom (QuotientAddGroup.mk' Zs).toIntLinearMap

lemma uv : u ≫ v = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun n => ?_)
  show ((Int.castAddHom ℚ n : ℚ) : ℚ ⧸ Zs) = 0
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨n, rfl⟩

lemma injQ : CategoryTheory.Injective Bq :=
  injD ℚ (fun n hn a => ⟨a / n, by
    rw [zsmul_eq_mul]
    exact mul_div_cancel₀ a (Int.cast_ne_zero.mpr hn)⟩)

lemma injC : CategoryTheory.Injective Cq :=
  injD (ℚ ⧸ Zs) (fun n hn a => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective Zs a
    refine ⟨QuotientAddGroup.mk' Zs (x / n), ?_⟩
    rw [← map_zsmul, zsmul_eq_mul, mul_div_cancel₀ x (Int.cast_ne_zero.mpr hn)])

lemma monou : Mono u := (ModuleCat.mono_iff_injective u).2 Int.cast_injective

lemma epiv : Epi v := (ModuleCat.epi_iff_surjective v).2 (QuotientAddGroup.mk'_surjective Zs)

lemma exT (a : Az ⟶ Bq) (b : Bq ⟶ Cq) (ha : a = u) (hb : b = v) (w : a ≫ b = 0) :
    (ShortComplex.mk a b w).Exact := by
  subst ha hb
  refine (ShortComplex.moduleCat_exact_iff _).2 (fun (x : ℚ) hx => ?_)
  have h' : x ∈ Zs := (QuotientAddGroup.eq_zero_iff x).1 hx
  exact h'

abbrev cI : CochainComplex (ModuleCat.{0} ℤ) ℤ := K3 u v uv
abbrev cM : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  K3 (0 : Az ⟶ Z0) (0 : Z0 ⟶ Z0) zero_comp
abbrev cE : CochainComplex (ModuleCat.{0} ℤ) ℤ := K3 v (0 : Cq ⟶ Z0) comp_zero

def cf : cM ⟶ cE := F3 u 0 0 (by rw [uv, zero_comp]) (by simp)
def cg : cI ⟶ cM := F3 (𝟙 Az) 0 0 (by simp) (by simp)

lemma zI (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) : IsZero (cI.X n) :=
  z3 Az Bq Cq n h0 h1 h2

lemma zM (n : ℤ) (h0 : n ≠ 0) : IsZero (cM.X n) := z1 Az n h0

lemma zE (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) : IsZero (cE.X n) := z2 Bq Cq n h0 h1

lemma ez (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (j : ℤ) (h : IsZero (K.X j)) :
    K.ExactAt j :=
  ShortComplex.exact_of_isZero_X₂ _ h

lemma ee (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (i j k : ℤ) (hi : i + 1 = j)
    (hk : j + 1 = k) (h : IsZero (K.X k)) (e : Epi (K.d i j)) : K.ExactAt j := by
  rw [K.exactAt_iff' i j k (by rw [CochainComplex.prev]; omega)
    (by rw [CochainComplex.next]; exact hk)]
  exact (ShortComplex.exact_iff_epi _ (h.eq_of_tgt _ _)).2 e

lemma hIex (j : ℤ) : cI.ExactAt j := by
  by_cases h0 : j = 0
  · subst h0
    rw [cI.exactAt_iff' (-1) 0 1 (by simp) (by simp)]
    refine (ShortComplex.exact_iff_mono _
      ((zI (-1) (by omega) (by omega) (by omega)).eq_of_src _ _)).2 ?_
    show Mono (cI.d 0 1)
    rw [show cI.d 0 1 = u from d01 _ _ _]
    exact monou
  by_cases h1 : j = 1
  · subst h1
    rw [cI.exactAt_iff' 0 1 2 (by simp) (by simp)]
    exact exT (cI.d 0 1) (cI.d 1 2) (d01 _ _ _) (d12 _ _ _) (cI.d_comp_d 0 1 2)
  by_cases h2 : j = 2
  · subst h2
    refine ee cI 1 2 3 rfl rfl (zI 3 (by omega) (by omega) (by omega)) ?_
    rw [show cI.d 1 2 = v from d12 _ _ _]
    exact epiv
  exact ez _ _ (zI j h0 h1 h2)

lemma hq : QuasiIso cf := by
  refine ⟨fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi
    rw [quasiIsoAt_iff' cf (-1) 0 1 (by simp) (by simp)]
    have hf1 : cM.d (-1) 0 = 0 := (zM (-1) (by omega)).eq_of_src _ _
    have hg1 : cM.d 0 1 = 0 := (zM 1 (by omega)).eq_of_tgt _ _
    have hf2 : cE.d (-1) 0 = 0 := (zE (-1) (by omega) (by omega)).eq_of_src _ _
    have w : cf.f 0 ≫ cE.d 0 1 = 0 := by rw [cf.comm 0 1, hg1, zero_comp]
    have ex : (ShortComplex.mk (cf.f 0) (cE.d 0 1) w).Exact :=
      exT (cf.f 0) (cE.d 0 1) rfl (d01 _ _ _) w
    haveI : Mono (ShortComplex.mk (cf.f 0) (cE.d 0 1) w).f := monou
    have hc := ex.fIsKernel
    let γ : ShortComplex.LeftHomologyMapData
        ((shortComplexFunctor' (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) (-1) 0 1).map cf)
        (ShortComplex.LeftHomologyData.ofZeros _ hf1 hg1)
        (ShortComplex.LeftHomologyData.ofIsLimitKernelFork _ hf2
          (KernelFork.ofι (cf.f 0) w) hc) :=
      { φK := 𝟙 _
        φH := 𝟙 _
        commi := rfl
        commf' := (zM (-1) (by omega)).eq_of_src _ _
        commπ := rfl }
    refine γ.quasiIso_iff.2 ?_
    change IsIso (𝟙 (cM.X 0))
    infer_instance
  · rw [quasiIsoAt_iff_exactAt cf i (ez _ _ (zM i hi))]
    by_cases h1 : i = 1
    · subst h1
      refine ee cE 0 1 2 rfl rfl isZ ?_
      rw [show cE.d 0 1 = v from d01 _ _ _]
      exact epiv
    · exact ez _ _ (zE i hi h1)

def sh : ∀ j : ℤ, X3 Az Bq Cq (j + 1) ⟶ X3 Bq Cq Z0 j
  | Int.ofNat 0 => 𝟙 Bq
  | Int.ofNat 1 => -(𝟙 Cq : Cq ⟶ Cq)
  | Int.ofNat (_+2) => 0
  | Int.negSucc _ => 0

def hm (i j : ℤ) : cI.X i ⟶ cE.X j :=
  if h : j + 1 = i then eqToHom (by subst h; rfl) ≫ sh j else 0

lemma hm_eq (k : ℤ) : hm (k + 1) k = sh k :=
  (dif_pos rfl).trans (Category.id_comp (sh k))

lemma hkey (j : ℤ) :
    p3 (𝟙 Az) (0 : Bq ⟶ Z0) (0 : Cq ⟶ Z0) (j + 1) ≫
        p3 u (0 : Z0 ⟶ Cq) (0 : Z0 ⟶ Z0) (j + 1) =
      d3 u v (j + 1) ≫ sh (j + 1) + sh j ≫ d3 v (0 : Cq ⟶ Z0) j := by
  by_cases h0 : j = 0
  · subst h0
    show (0 : Bq ⟶ Z0) ≫ (0 : Z0 ⟶ Cq) = v ≫ (-(𝟙 Cq)) + 𝟙 Bq ≫ v
    simp
  by_cases h1 : j = -1
  · subst h1
    show 𝟙 Az ≫ u = u ≫ 𝟙 Bq + (0 : Az ⟶ Z0) ≫ (0 : Z0 ⟶ Bq)
    simp
  exact (zE (j + 1) (by omega) (by omega)).eq_of_tgt _ _

def hot : Homotopy (cg ≫ cf) 0 where
  hom := hm
  zero i j h := dif_neg h
  comm i := by
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by omega⟩
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (j+1) (j+1+1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel j (j+1) from rfl),
      hm_eq, hm_eq, show cI.d (j+1) (j+1+1) = d3 u v (j+1) from dK _ _ _ _,
      show cE.d j (j+1) = d3 v (0 : Cq ⟶ Z0) j from dK _ _ _ _,
      HomologicalComplex.zero_f, add_zero]
    exact hkey j

lemma no_split (t : Bq ⟶ Az) (ht : u ≫ t = 𝟙 Az) : False := by
  let τ : ℚ →+ ℤ := t.hom.toAddMonoidHom
  have h0 := congrArg (fun φ : Az ⟶ Az => φ.hom (1 : ℤ)) ht
  have h1 : τ ((1 : ℤ) : ℚ) = 1 := h0
  rw [Int.cast_one] at h1
  have h2 : τ 1 = τ (1/2) + τ (1/2) := by
    rw [← map_add]
    norm_num
  omega

abbrev QQ := HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

end CE408686

open CE408686 in
theorem OMA.solution : type_of% @OMA.S_mo_408686.main := by
  intro h
  have hIinj : ∀ j : ℤ, 0 < j → CategoryTheory.Injective (cI.X j) := by
    intro j hj
    by_cases h1 : j = 1
    · subst h1
      exact injQ
    by_cases h2 : j = 2
    · subst h2
      exact injC
    exact injZ (zI j (by omega) h1 h2)
  have hEinj : ∀ j : ℤ, CategoryTheory.Injective (cE.X j) := by
    intro j
    by_cases h0 : j = 0
    · subst h0
      exact injQ
    by_cases h1 : j = 1
    · subst h1
      exact injC
    exact injZ (zE j h0 h1)
  have hinj := (h ℤ cI cM cE cf hIex
    ⟨0, fun j hj => zI j (by omega) (by omega) (by omega), hIinj⟩ zM
    (fun j hj => zE j (by omega) (by omega)) hEinj hq 0).1
  have h0 : QQ.map cg ≫ QQ.map cf = 0 := by
    rw [← Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ hot, Functor.map_zero]
  have heq : QQ.map cg ≫ (shiftFunctorZero (HomotopyCategory (ModuleCat.{0} ℤ)
      (ComplexShape.up ℤ)) ℤ).inv.app (QQ.obj cM) = 0 := by
    apply hinj
    show (QQ.map cg ≫ (shiftFunctorZero (HomotopyCategory (ModuleCat.{0} ℤ)
      (ComplexShape.up ℤ)) ℤ).inv.app (QQ.obj cM)) ≫ (QQ.map cf)⟦(0 : ℤ)⟧' =
        0 ≫ (QQ.map cf)⟦(0 : ℤ)⟧'
    have nat := (shiftFunctorZero (HomotopyCategory (ModuleCat.{0} ℤ)
      (ComplexShape.up ℤ)) ℤ).inv.naturality (QQ.map cf)
    rw [Functor.id_map] at nat
    rw [zero_comp, Category.assoc]
    erw [← nat, ← Category.assoc, h0, zero_comp]
  have hg : QQ.map cg = 0 :=
    (cancel_mono ((shiftFunctorZero (HomotopyCategory (ModuleCat.{0} ℤ)
      (ComplexShape.up ℤ)) ℤ).inv.app (QQ.obj cM))).1 (heq.trans zero_comp.symm)
  have K := HomotopyCategory.homotopyOfEq cg 0 (hg.trans (Functor.map_zero _ _ _).symm)
  have c0 := K.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl),
    show cM.d (-1) 0 = 0 from (zM (-1) (by omega)).eq_of_src _ _,
    comp_zero, add_zero, HomologicalComplex.zero_f, add_zero,
    show cI.d 0 1 = u from d01 _ _ _] at c0
  exact no_split (K.hom 1 0) c0.symm
