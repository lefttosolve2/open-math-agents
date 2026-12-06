import OMAStatements.S_mo_238770
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import Mathlib.RingTheory.Localization.Away.Basic

namespace Mathoverflow238770

private abbrev qgM {G : Type} [Group G] {H : Subgroup G} (g : G) : G ⧸ H := QuotientGroup.mk g
private abbrev qMk {α : Type} (s : Setoid α) (a : α) : Quotient s := Quotient.mk s a
private abbrev sqM := @Submodule.Quotient.mk
private abbrev mId (G : Type) [MulOneClass G] : G →* G := MonoidHom.id G
private abbrev lAw {R : Type} [CommSemiring R] (x : R) := Localization.Away x
private abbrev sdL := @SemidirectProduct.inl
private abbrev sdR := @SemidirectProduct.inr
private abbrev sdH := @SemidirectProduct.rightHom
private abbrev sEl := @Subsingleton.elim
private abbrev chS := @Classical.choose_spec
private abbrev cBj := @CategoryTheory.ConcreteCategory.isIso_iff_bijective
private abbrev sbE := @Subtype.ext
private noncomputable abbrev cCh := @Classical.choose
private abbrev rOH := @Rep.ofHom
private abbrev lmE := @LinearMap.ext
private abbrev lmI := @LinearMap.id
private abbrev fEx := @Fin.ext
private abbrev fCs := @Fin.cons
private abbrev pEx := @Prod.ext
private abbrev qEx := @Quotient.exact
private abbrev qSd := @Quotient.sound
private abbrev cmD := @commutatorElement_def
private noncomputable abbrev iChD := @groupHomology.inhomogeneousChains.d
private noncomputable abbrev iCcD := @inhomogeneousCochains.d
private abbrev qaL := @QuotientAddGroup.lift
private noncomputable abbrev mBj := @MulEquiv.ofBijective
private abbrev sqE := @Submodule.Quotient.eq
private abbrev mRf := @MulEquiv.refl
private abbrev eRf := @Equiv.refl
private abbrev nPr := @Nat.pair
private abbrev nUp := @Nat.unpair
private abbrev pSA := @Pi.smul_apply
private abbrev pMS := @Pi.mulSingle
private noncomputable abbrev gHo := @groupHomology
private noncomputable abbrev gHm := @groupHomology.map
private noncomputable abbrev gCm := @groupCohomology.map
private noncomputable abbrev cMk := @groupCohomology.cocyclesMk
private noncomputable abbrev iCh := @groupHomology.inhomogeneousChains
private abbrev fIn := @Function.Injective
private noncomputable abbrev iCc := @groupCohomology.inhomogeneousCochains
private noncomputable abbrev iCy := @groupHomology.iCycles
private abbrev fSj := @Function.Surjective
private abbrev fBj := @Function.Bijective
private abbrev mMI := @ModuleCat.mono_iff_injective
private abbrev fIL := @Finsupp.induction_linear
private abbrev sCl := @Subgroup.closure
private noncomputable abbrev fDC := @Finsupp.domLCongr
private noncomputable abbrev aOB := @AddEquiv.ofBijective
private abbrev cAg := @congrArg
private abbrev rIE := @Representation.IntertwiningMap.ext
private abbrev fSE := @Fintype.sum_equiv
private abbrev sCM := @Subgroup.commutator_mem_commutator
private abbrev eSN := @Equiv.swap_apply_of_ne_of_ne
private abbrev nCC := @Nat.card_congr
private abbrev fCI := @Finset.card_insert_of_notMem
private abbrev sLI := @SemidirectProduct.inl_injective
private abbrev sRJ := @SemidirectProduct.inr_injective
private abbrev fOf := @FreeGroup.of
private abbrev sCz := @Subgroup.centralizer
private abbrev zIC := @ZMod.intCast_zmod_eq_zero_iff_dvd
private abbrev zNV := @ZMod.natCast_zmod_val
private abbrev sSC := @Subgroup.subset_closure
private abbrev fSS := @Finset.sum_eq_single
private abbrev fSC := @Finset.sum_congr
private abbrev sMQ := @Submodule.Quotient.mk_surjective
private abbrev aLA := @IsLocalization.Away.algebraMap_isUnit
private abbrev fSU := @Fin.sum_univ_succ
private abbrev qLR := @QuotientGroup.leftRel
private abbrev fEl := @False.elim
private abbrev sEX := @SemidirectProduct.ext
private abbrev sMC := @Subgroup.mem_centralizer_iff
private abbrev fCR := @Fintype.card_congr
private abbrev cDn := @ComplexShape.down
private abbrev aGp := @alternatingGroup
private abbrev fsE := @Finsupp.ext
private abbrev mhE := @MonoidHom.ext
private abbrev qMp := @Quotient.map'
private abbrev fCE := @Finset.card_erase_of_mem
private noncomputable abbrev iZy := @groupCohomology.iCocycles
private abbrev mtI {α} : fIn (@Multiplicative.toAdd α) := Multiplicative.toAdd.injective
private abbrev lMA := @LinearMap.sum_apply
private abbrev hDD := @groupHomology.inhomogeneousChains.d_def
private abbrev cDD := @groupCohomology.inhomogeneousCochains.d_def
private lemma lcf {R : Type} [CommRing R] {M N : ModuleCat R}
    {f g : M ⟶ N} (h : f = g) (x : M) : f.hom x = g.hom x :=
  LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) x

/-- A group homomorphism induces an isomorphism on integral group homology in every degree. -/
def IsIntegralHomologyEquiv {G K : Type} [Group G] [Group K] (f : G →* K) : Prop :=
  ∀ n : ℕ, CategoryTheory.IsIso (groupHomology.map (A := Rep.trivial ℤ G ℤ)
    (B := Rep.trivial ℤ K ℤ) f (CategoryTheory.CategoryStruct.id _) n)

/-- A group homomorphism induces an isomorphism on integral group cohomology in every degree. -/
def IsIntegralCohomologyEquiv {G K : Type} [Group G] [Group K] (f : G →* K) : Prop :=
  ∀ n : ℕ, CategoryTheory.IsIso (groupCohomology.map (A := Rep.trivial ℤ K ℤ)
    (B := Rep.trivial ℤ G ℤ) f (CategoryTheory.CategoryStruct.id _) n)

/-- A group is perfect if it coincides with its commutator subgroup. -/
def IsPerfectGroup (G : Type) [Group G] : Prop :=
  commutator G = ⊤

section
open CategoryTheory
open Finsupp (lhom_ext' lmapDomain lmapDomain_apply lsingle lsingle_apply lsum lsum_single
  mapDomain_single single single_add finsetSum_apply coe_smul ext_iff)
open groupHomology (chainsMap chainsMap_f_single iCycles_mk)
open groupCohomology (iCocycles_mk)
open LinearMap (congr_fun ext_ring range)
open Fin (contractNth val_succ val_zero)
open Finset (mem_filter mem_singleton sum_add_distrib sum_const sum_neg_distrib univ smul_sum
  mem_insert)
open Nat (card card_eq_fintype_card)
open Limits (IsZero)
open MonoidHom (fst snd)
private noncomputable abbrev a0 (k G : Type) [CommRing k] [Group G] : Rep k G := Rep.trivial k G k
private noncomputable def a8 (k G : Type) [CommRing k] [Group G] (n : ℕ) :
    ((Fin (n + 1) → G) →₀ k) →ₗ[k] ((Fin n → G) →₀ k) := (iChD (a0 k G) n).hom
private lemma cj {k G : Type} [CommRing k] [Group G] (n : ℕ)
    (g : Fin (n + 1) → G) (a : k) :
    a8 k G n (single g a) = single (fun i => g i.succ) a + Finset.univ.sum fun j : Fin (n + 1) =>
          (-1 : k) ^ ((j : ℕ) + 1) • single (contractNth j (· * ·) g) a := by
  simpa [a8] using groupHomology.inhomogeneousChains.d_single (A := a0 k G) n g a
private lemma e2 (k G : Type) [CommRing k] [Group G] :
    a8 k G 0 = 0 := by
  refine Finsupp.lhom_ext fun g a => ?_
  rw [cj, Fin.sum_univ_one]; simp [sEl (fun i : Fin 0 => g i.succ) (contractNth 0 (· * ·) g)]
private lemma cd (k G : Type) [CommRing k] [Group G] (n : ℕ)
    (x : (Fin (n + 2) → G) →₀ k) :
    a8 k G n (a8 k G (n + 1) x) = 0 := by
  have h := groupHomology.inhomogeneousChains.d_comp_d (a0 k G) n; exact lcf (h) x
private noncomputable def a7 (k : Type) [CommRing k] {G K : Type} [Group G] [Group K]
    (f : G →* K) (n : ℕ) :
    ((Fin n → G) →₀ k) →ₗ[k] ((Fin n → K) →₀ k) := lmapDomain k k (f ∘ ·)
private lemma bZ {k : Type} [CommRing k] {G K : Type} [Group G] [Group K]
    (f : G →* K) (n : ℕ) (g : Fin n → G) (a : k) :
    a7 k f n (single g a) = single (f ∘ g) a := mapDomain_single
private lemma cU (k : Type) [CommRing k] {G K : Type} [Group G] [Group K]
    (f : G →* K) (n : ℕ) :
    ((chainsMap (A := a0 k G) (B := a0 k K) f (𝟙 _)).f n).hom = a7 k f n := by
  refine Finsupp.lhom_ext fun g a => ?_
  have h := chainsMap_f_single (A := a0 k G) (B := a0 k K) f (𝟙 _) n g a
  rw [a7, lmapDomain_apply, mapDomain_single]; exact h
private lemma aI (k : Type) [CommRing k] {G K : Type} [Group G] [Group K]
    (f : G →* K) (n : ℕ) (x : (Fin (n + 1) → G) →₀ k) :
    a8 k K n (a7 k f (n + 1) x) = a7 k f n (a8 k G n x) := by
  have h := (chainsMap (A := a0 k G) (B := a0 k K) f (𝟙 _)).comm (n + 1) n; have h' := lcf (h) x
  simpa [a8, hDD, cU] using h'
private def A1 (k G : Type) [CommRing k] [Group G] :
    (n : ℕ) → ((Fin n → G) →₀ k) → Prop
  | 0, _ => True
  | n + 1, x => a8 k G n x = 0
private def Aa (k G : Type) [CommRing k] [Group G] (n : ℕ)
    (x : (Fin n → G) →₀ k) : Prop := ∃ y : (Fin (n + 1) → G) →₀ k, a8 k G n y = x
private lemma dz {k G : Type} [CommRing k] [Group G] {n : ℕ}
    {x : (Fin n → G) →₀ k} (hx : Aa k G n x) :
    A1 k G n x := by
  rcases n with _ | n
  · trivial
  · rcases hx with ⟨y, rfl⟩
    exact cd k G n y
private lemma af {k : Type} [CommRing k] {G K : Type} [Group G] [Group K]
    (f : G →* K) {n : ℕ} {x : (Fin n → G) →₀ k} (hx : A1 k G n x) :
    A1 k K n (a7 k f n x) := by
  rcases n with _ | n
  · trivial
  · change a8 k K n (a7 k f (n + 1) x) = 0; rw [aI, hx, map_zero]
private noncomputable def a6 {k G : Type} [CommRing k] [Group G] :
    (n : ℕ) → (x : (Fin n → G) →₀ k) → A1 k G n x → gHo (a0 k G) n
  | 0, x, _ =>
      groupHomology.π (a0 k G) 0 (groupHomology.cyclesMk 0 ((cDn ℕ).next 0) rfl x
          (by rw [(iCh (a0 k G)).shape 0 _ (by simp)]; rfl))
  | n + 1, x, hx =>
      groupHomology.π (a0 k G) (n + 1) (groupHomology.cyclesMk (n + 1) n (by simp) x
          (by rw [hDD]; exact hx))
private lemma di {k G : Type} [CommRing k] [Group G] (n : ℕ)
    (z : groupHomology.cycles (a0 k G) n) :
    A1 k G n (iCy (a0 k G) n z) := by
  rcases n with _ | n
  · trivial
  · have hz := lcf (((iCh (a0 k G)).iCycles_d (n + 1) n)) z; rw [hDD] at hz; exact hz
private lemma ae {k G : Type} [CommRing k] [Group G] (n : ℕ)
    (u : gHo (a0 k G) n) :
    ∃ (x : (Fin n → G) →₀ k) (hx : A1 k G n x), a6 n x hx = u := by
  induction u using groupHomology_induction_on with
  | h z =>
    refine ⟨iCy (a0 k G) n z, di n z, ?_⟩
    have fa : fIn (iCy (a0 k G) n) := (mMI _).mp inferInstance; rcases n with _ | n <;>
    · dsimp [a6]; congr 1; apply fa; exact iCycles_mk _ _ _
private lemma bg {k : Type} [CommRing k]
    (S : ShortComplex (ModuleCat k)) (z : S.cycles) :
    S.homologyπ z = 0 ↔ ∃ y : S.X₁, S.f y = S.iCycles z := by
  have fa := S.π_moduleCatCyclesIso_hom_apply z
  have fb : fIn S.moduleCatHomologyIso.hom := (mMI _).mp inferInstance
  have h1 : S.homologyπ z = 0 ↔ S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom z) = 0 :=
    ⟨fun h => by rw [← fa, h, map_zero], fun h => fb (by rw [fa, h, map_zero])⟩
  rw [h1]
  have hq : S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom z) = 0 ↔
      S.moduleCatCyclesIso.hom z ∈ range S.moduleCatToCycles := Submodule.Quotient.mk_eq_zero _
  exact hq.trans ⟨fun ⟨y, hy⟩ => ⟨y, cAg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, sbE hy⟩⟩
private lemma a5 {k G : Type} [CommRing k] [Group G] (n : ℕ)
    (x : (Fin n → G) →₀ k) (hx : A1 k G n x) :
    a6 n x hx = 0 ↔ Aa k G n x := by
  let C := iCh (a0 k G); have fa : (cDn ℕ).prev n = n + 1 := by simp
  have fd : ∀ z : groupHomology.cycles (a0 k G) n, groupHomology.π (a0 k G) n z = 0 ↔
        ∃ y : (Fin (n + 1) → G) →₀ k, a8 k G n y = iCy (a0 k G) n z := by
    intro z; have fb := bg (C.sc n) z; change groupHomology.π (a0 k G) n z = 0 ↔ _ at fb; rw [fb]
    let e : (C.sc n).X₁ ≅ C.X (n + 1) := C.XIsoOfEq fa
    refine ⟨fun ⟨y, hy⟩ => ⟨e.hom y, ?_⟩, fun ⟨y, hy⟩ => ⟨e.inv y, ?_⟩⟩
    · have hd : C.d (n + 1) n (e.hom y) = (C.sc n).f y := by
        dsimp [HomologicalComplex.sc, HomologicalComplex.sc', e]
        exact lcf ((C.XIsoOfEq_hom_comp_d fa n)) y
      have fe : a8 k G n (e.hom y) = (C.sc n).f y := by
        have fc : C.d (n + 1) n = iChD (a0 k G) n := hDD (a0 k G) n; rw [fc] at hd; exact hd
      exact fe.trans hy
    · have hd : (C.sc n).f (e.inv y) = C.d (n + 1) n y := by
        dsimp [HomologicalComplex.sc, HomologicalComplex.sc', e]
        exact lcf ((C.XIsoOfEq_inv_comp_d fa n)) y
      rw [hd, hDD]; exact hy
  rcases n with _ | n <;>
  · dsimp [a6]; rw [fd, iCycles_mk]; rfl
private lemma cC {k G : Type} [CommRing k] [Group G] (n : ℕ)
    (x y : (Fin n → G) →₀ k) (hx : A1 k G n x) (hy : A1 k G n y)
    (hxy : A1 k G n (x + y)) :
    a6 n (x + y) hxy = a6 n x hx + a6 n y hy := by
  have fa : fIn (iCy (a0 k G) n) := (mMI _).mp inferInstance; rcases n with _ | n <;>
  · dsimp [a6]; rw [← (groupHomology.π (a0 k G) _).hom.map_add]; congr 1; apply fa
    rw [(iCy (a0 k G) _).hom.map_add, iCycles_mk, iCycles_mk, iCycles_mk]
private lemma ao {k G : Type} [CommRing k] [Group G] (n : ℕ)
    (x y : (Fin n → G) →₀ k) (hx : A1 k G n x) (hy : A1 k G n y)
    (hxy : A1 k G n (x - y)) :
    a6 n (x - y) hxy = a6 n x hx - a6 n y hy := by
  have fa : fIn (iCy (a0 k G) n) := (mMI _).mp inferInstance; rcases n with _ | n <;>
  · dsimp [a6]; rw [← (groupHomology.π (a0 k G) _).hom.map_sub]; congr 1; apply fa
    rw [(iCy (a0 k G) _).hom.map_sub, iCycles_mk, iCycles_mk, iCycles_mk]
private lemma bC {k G : Type} [CommRing k] [Group G] (n : ℕ)
    (r : k) (x : (Fin n → G) →₀ k) (hx : A1 k G n x)
    (fb : A1 k G n (r • x)) :
    a6 n (r • x) fb = r • a6 n x hx := by
  have fa : fIn (iCy (a0 k G) n) := (mMI _).mp inferInstance; rcases n with _ | n <;>
  · dsimp [a6]; rw [← (groupHomology.π (a0 k G) _).hom.map_smul]; congr 1; apply fa
    rw [(iCy (a0 k G) _).hom.map_smul, iCycles_mk, iCycles_mk]
private lemma ad {k : Type} [CommRing k] {G K : Type} [Group G] [Group K]
    (f : G →* K) (n : ℕ) (x : (Fin n → G) →₀ k) (hx : A1 k G n x) :
    gHm (A := a0 k G) (B := a0 k K) f (𝟙 _) n (a6 n x hx) = a6 n (a7 k f n x) (af f hx) := by
  have fa : fIn (iCy (a0 k K) n) := (mMI _).mp inferInstance
  have hstep : ∀ (m : ℕ) (hm : (cDn ℕ).next n = m) (h1 : (iCh (a0 k G)).d n m x = 0)
      (h2 : (iCh (a0 k K)).d n m (a7 k f n x) = 0), gHm (A := a0 k G) (B := a0 k K) f (𝟙 _) n
        (groupHomology.π (a0 k G) n (groupHomology.cyclesMk n m hm x h1)) =
      groupHomology.π (a0 k K) n (groupHomology.cyclesMk n m hm (a7 k f n x) h2) := by
    intro m hm h1 h2
    have fb := lcf ((groupHomology.π_map (A := a0 k G) (B := a0 k K) f (𝟙 _) n))
      (groupHomology.cyclesMk n m hm x h1)
    refine fb.trans (cAg (groupHomology.π (a0 k K) n) (fa ?_))
    have hc := lcf ((HomologicalComplex.cyclesMap_i (chainsMap
        (A := a0 k G) (B := a0 k K) f (𝟙 _)) n))
      (groupHomology.cyclesMk n m hm x h1)
    refine hc.trans ?_
    change (chainsMap (A := a0 k G) (B := a0 k K) f (𝟙 _)).f n
      (iCy (a0 k G) n (groupHomology.cyclesMk n m hm x h1)) = iCy (a0 k K) n
        (groupHomology.cyclesMk n m hm (a7 k f n x) h2)
    rw [iCycles_mk, iCycles_mk]; exact congr_fun (cU k f n) x
  rcases n with _ | n
  · exact hstep _ rfl _ _
  · exact hstep n (by simp) _ _
private def Al (k : Type) [CommRing k] {G K : Type} [Group G] [Group K]
    (f : G →* K) (n : ℕ) : Prop := (∀ x : (Fin n → G) →₀ k, A1 k G n x →
    Aa k K n (a7 k f n x) → Aa k G n x) ∧ (∀ y : (Fin n → K) →₀ k, A1 k K n y →
    ∃ x : (Fin n → G) →₀ k, A1 k G n x ∧ Aa k K n (a7 k f n x - y))
private lemma aC (k : Type) [CommRing k] {G K : Type}
    [Group G] [Group K] (f : G →* K) (n : ℕ) :
    IsIso (gHm (A := a0 k G) (B := a0 k K) f (𝟙 _) n) ↔ Al k f n := by
  rw [cBj]; constructor
  · rintro ⟨fc, fb⟩; refine ⟨fun x hx hfx => ?_, fun y hy => ?_⟩
    · rw [← a5 n x hx]; apply fc
      rw [(gHm (A := a0 k G) (B := a0 k K) f (𝟙 _) n).hom.map_zero, ad, a5]; exact hfx
    · obtain ⟨u, hu⟩ := fb (a6 n y hy); obtain ⟨x, hx, rfl⟩ := ae n u; rw [ad] at hu
      have hsub : A1 k K n (a7 k f n x - y) := by
        rcases n with _ | n
        · trivial
        · change a8 k K n _ = 0; rw [map_sub, aI, hx, hy, map_zero, sub_zero]
      refine ⟨x, hx, ?_⟩
      rw [← a5 n _ hsub, ao n _ _ (af f hx) hy hsub, hu, sub_self]
  · rintro ⟨h1, h2⟩; refine ⟨fun u v huv => ?_, fun w => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := ae n u; obtain ⟨y, hy, rfl⟩ := ae n v
      have hsub : A1 k G n (x - y) := by
        rcases n with _ | n
        · trivial
        · change a8 k G n _ = 0; rw [map_sub, hx, hy, sub_zero]
      rw [← sub_eq_zero, ← ao n x y hx hy hsub, a5]; apply h1 _ hsub
      have fa : gHm (A := a0 k G) (B := a0 k K) f (𝟙 _) n (a6 n (x - y) hsub) = 0 := by
        rw [ao n x y hx hy hsub, (gHm (A := a0 k G) (B := a0 k K) f (𝟙 _) n).hom.map_sub,
          huv, sub_self]
      rw [ad, a5] at fa; exact fa
    · obtain ⟨y, hy, rfl⟩ := ae n w; obtain ⟨x, hx, fd⟩ := h2 y hy; refine ⟨a6 n x hx, ?_⟩
      have hsub : A1 k K n (a7 k f n x - y) := dz fd
      rw [ad, ← sub_eq_zero, ← ao n _ _ (af f hx) hy hsub, a5]; exact fd
private lemma b0 (k : Type) [CommRing k] {G K : Type}
    [Group G] [Group K] (f : G →* K) :
    IsIso (gHm (A := a0 k G) (B := a0 k K) f (𝟙 _) 0) := by
  rw [aC]; have fa : ∀ (H : Type) [Group H] (z : (Fin 0 → H) →₀ k), Aa k H 0 z ↔ z = 0 := by
    intro H _ z; simp [Aa, e2, eq_comm]
  refine ⟨fun x _ hfx => ?_, fun y _ => ?_⟩
  · rw [fa] at hfx ⊢; refine fsE fun g => ?_
    have hg : g = Fin.elim0 := sEl _ _; subst hg; have h0 := Finsupp.ext_iff.mp hfx (f ∘ Fin.elim0)
    have fb : (a7 k f 0 x) (f ∘ Fin.elim0) = x Fin.elim0 := by
      rw [a7, lmapDomain_apply, Finsupp.mapDomain_apply (fun a b _ => sEl a b)]
    simpa [fb] using h0
  · refine ⟨single Fin.elim0 (y Fin.elim0), trivial, (fa K _).mpr ?_⟩
    rw [bZ, sub_eq_zero]; refine fsE fun g => ?_
    simp [sEl g Fin.elim0, sEl (f ∘ Fin.elim0) Fin.elim0]
private noncomputable def cE (k G : Type) [CommRing k] [Group G] [Fintype G] (n : ℕ) :
    ((Fin n → G) →₀ k) →ₗ[k] ((Fin (n + 1) → G) →₀ k) := lsum k fun g =>
    Finset.univ.sum fun x : G => lsingle (fCs x g)
private lemma dX {G : Type} [Group G] {n : ℕ} (x : G) (g : Fin (n + 1) → G) :
    contractNth 0 (· * ·) (fCs x g) = fCs (x * g 0) (fun i => g i.succ) := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [contractNth]
private lemma dY {G : Type} [Group G] {n : ℕ} (x : G) (g : Fin (n + 1) → G)
    (j : Fin (n + 1)) :
    contractNth j.succ (· * ·) (fCs x g) = fCs x (contractNth j (· * ·) g) := by
  ext i; refine Fin.cases ?_ (fun r => ?_) i
  · simp [contractNth]
  · simp only [contractNth, Fin.cons_succ, val_succ, add_lt_add_iff_right]
    by_cases h1 : (r : ℕ) < (j : ℕ)
    · rw [if_pos h1, if_pos h1]; rfl
    · rw [if_neg h1, if_neg h1]; by_cases h2 : (r : ℕ) = (j : ℕ)
      · have h2' : (r : ℕ) + 1 = (j : ℕ) + 1 := by omega
        rw [if_pos h2, if_pos h2']; rfl
      · have h2' : (r : ℕ) + 1 ≠ (j : ℕ) + 1 := by omega
        rw [if_neg h2, if_neg h2']
private lemma ef {k G : Type} [CommRing k] [Group G] [Fintype G] (n : ℕ)
    (c : (Fin (n + 1) → G) →₀ k) :
    a8 k G (n + 1) (cE k G (n + 1) c) + cE k G n (a8 k G n c) = (Fintype.card G : k) • c := by
  have fa : ∀ (g : Fin (n + 1) → G) (a : k), a8 k G (n + 1) (cE k G (n + 1) (single g a)) +
        cE k G n (a8 k G n (single g a)) = (Fintype.card G : k) • single g a := by
    intro g a
    simp only [cE, lsum_single, lMA, lsingle_apply, map_sum, cj, map_add, map_smul, Fin.cons_succ]
    rw [sum_add_distrib]; have fc : (∑ _x : G, single g a) = (Fintype.card G : k) • single g a := by
      simp [sum_const, Nat.cast_smul_eq_nsmul]
    rw [fc, add_assoc]
    suffices hcancel : (∑ x : G, ∑ j : Fin (n + 2), (-1 : k) ^ ((j : ℕ) + 1) •
            single (contractNth j (· * ·) (fCs x g)) a) +
        ((∑ x : G, single (fCs x (fun i => g i.succ)) a) +
          ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) •
            ∑ x : G, single (fCs x (contractNth j (· * ·) g)) a) = 0 by
      rw [hcancel, add_zero]
    have fb : (∑ x : G, ∑ j : Fin (n + 2), (-1 : k) ^ ((j : ℕ) + 1) •
            single (contractNth j (· * ·) (fCs x g)) a) =
        -(∑ x : G, single (fCs x (fun i => g i.succ)) a) -
          ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) •
            ∑ x : G, single (fCs x (contractNth j (· * ·) g)) a := by
      conv_lhs => rw [fSC rfl fun x _ => fSU _]
      simp_rw [dX, dY]
      rw [sum_add_distrib]
      have h0 : (∑ x : G, (-1 : k) ^ (((0 : Fin (n + 2)) : ℕ) + 1) •
          single (fCs (x * g 0) (fun i => g i.succ) : Fin (n + 1) → G) a) =
          -(∑ y : G, single (fCs y (fun i => g i.succ) : Fin (n + 1) → G) a) := by
        simp only [val_zero, zero_add, pow_one, neg_one_smul, sum_neg_distrib, neg_inj]
        exact fSE (Equiv.mulRight (g 0)) _ _ (fun _ => rfl)
      have hs : (∑ x : G, ∑ j : Fin (n + 1), (-1 : k) ^ ((j.succ : ℕ) + 1) •
          single (fCs x (contractNth j (· * ·) g) : Fin (n + 1) → G) a) =
          -(∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) •
            ∑ x : G, single (fCs x (contractNth j (· * ·) g) : Fin (n + 1) → G) a) := by
        rw [Finset.sum_comm, ← sum_neg_distrib]; refine fSC rfl fun j _ => ?_
        rw [smul_sum, ← sum_neg_distrib]; refine fSC rfl fun x _ => ?_
        rw [val_succ, pow_succ (-1 : k), mul_neg_one, neg_smul]
      rw [h0, hs, sub_eq_add_neg]
    rw [fb]; abel
  induction c using fIL with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, smul_add] at hu hv ⊢
    calc
      _ = (a8 k G (n + 1) (cE k G (n + 1) u) + cE k G n (a8 k G n u)) +
          (a8 k G (n + 1) (cE k G (n + 1) v) + cE k G n (a8 k G n v)) := by abel
      _ = _ := by rw [hu, hv]
  | single g a => exact fa g a
private lemma c7 {k G : Type} [CommRing k] [Group G] [Finite G]
    (n : ℕ) (u : gHo (a0 k G) (n + 1)) :
    (card G : k) • u = 0 := by
  cases nonempty_fintype G
  rw [card_eq_fintype_card]; obtain ⟨c, hc, rfl⟩ := ae (n + 1) u
  have fa : A1 k G (n + 1) ((Fintype.card G : k) • c) := by
    change a8 k G n _ = 0; rw [map_smul, hc, smul_zero]
  rw [← bC (n + 1) _ c hc fa, a5]; refine ⟨cE k G (n + 1) c, ?_⟩
  have h := ef n c; change a8 k G n c = 0 at hc; simpa [hc] using h
private lemma aN {k G : Type} [CommRing k] [Group G] [Finite G]
    (hu : IsUnit (card G : k)) (n : ℕ) :
    IsZero (gHo (a0 k G) (n + 1)) := by
  rw [Limits.IsZero.iff_id_eq_zero]; ext x; obtain ⟨u, hu'⟩ := hu; have h0 := c7 n x
  rw [← hu'] at h0; simpa using cAg ((↑u⁻¹ : k) • ·) h0
private noncomputable def a4 (k : Type) [CommRing k] {a : Type} :
    (a →₀ ℤ) →+ (a →₀ k) := Finsupp.mapRange.addMonoidHom (Int.castAddHom k)
private lemma aU (k G : Type) [CommRing k] [Group G] (n : ℕ)
    (x : (Fin (n + 1) → G) →₀ ℤ) :
    a8 k G n (a4 k x) = a4 k (a8 ℤ G n x) := by
  induction x using fIL with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single g a =>
    simp only [a4, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
      Int.coe_castAddHom, cj, map_add, map_sum]
    congr 1; refine fSC rfl fun j _ => ?_
    rcases neg_one_pow_eq_or ℤ ((j : ℕ) + 1) with hp | hp
    · have hpk : (-1 : k) ^ ((j : ℕ) + 1) = 1 := by simpa using cAg (Int.cast (R := k)) hp
      rw [hp, hpk, one_smul, one_smul, Finsupp.mapRange_single]
    · have hpk : (-1 : k) ^ ((j : ℕ) + 1) = -1 := by simpa using cAg (Int.cast (R := k)) hp
      rw [hp, hpk, neg_one_smul, neg_one_smul]
      ext u; by_cases hu : u = contractNth j (· * ·) g <;> simp [hu]
private lemma aR (k : Type) [CommRing k] {G K : Type} [Group G] [Group K]
    (f : G →* K) (n : ℕ) (x : (Fin n → G) →₀ ℤ) :
    a7 k f n (a4 k x) = a4 k (a7 ℤ f n x) := by
  induction x using fIL with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single g a => simp [a4, bZ]
private lemma bh {h : Type} {m : ℕ} (_hm : 0 < m)
    (x : h →₀ lAw (m : ℤ)) :
    ∃ (t : ℕ) (e : h →₀ ℤ), ((m : lAw (m : ℤ)) ^ t) • x = a4 _ e := by
  classical
  induction x using Finsupp.induction with
  | zero => exact ⟨0, 0, by simp⟩
  | single_add a b f haf _ ih =>
    obtain ⟨c, g, d⟩ := ih; obtain ⟨⟨n, s⟩, fa⟩ := IsLocalization.surj (Submonoid.powers (m : ℤ)) b
    obtain ⟨k, hk⟩ := s.2; refine ⟨c + k, (m ^ c : ℤ) • single a n + (m ^ k : ℤ) • g, ?_⟩
    have fb : (m : lAw (m : ℤ)) ^ k * b = (n : lAw (m : ℤ)) := by
      have h1 : b * (algebraMap ℤ (lAw (m : ℤ))) s.1 = (algebraMap ℤ (lAw (m : ℤ))) n := fa
      rw [← hk] at h1; simpa [mul_comm] using h1
    rw [map_add]; ext i
    simp only [coe_smul, Finsupp.coe_add, pSA, Pi.add_apply, smul_eq_mul, mul_add, pow_add]; congr 1
    · by_cases hi : a = i
      · subst hi; simp [mul_assoc, fb, a4]
      · simp [hi, a4]
    · have hfi := Finsupp.ext_iff.mp d i; simp only [coe_smul, pSA, smul_eq_mul] at hfi
      rw [mul_comm ((m : lAw (m : ℤ)) ^ c), mul_assoc, hfi]; simp [a4]
private lemma dl {d : Type} (N : Submodule ℤ (d →₀ ℤ)) :
    Module.Free ℤ N := by
  classical
  let r : d → d → Prop := WellOrderingRel; have fp : IsWellFounded d r := inferInstance
  have fy : IsWellOrder d r := inferInstance
  let Ni : d → Submodule ℤ (d →₀ ℤ) := fun i =>
    { carrier := {x | x ∈ N ∧ ∀ j, r i j → x j = 0}
      add_mem' := fun {a b} ha hb =>
        ⟨N.add_mem ha.1 hb.1, fun j hj => by simp [ha.2 j hj, hb.2 j hj]⟩
      zero_mem' := ⟨N.zero_mem, fun _ _ => rfl⟩
      smul_mem' := fun c {a} ha => ⟨N.smul_mem c ha.1, fun j hj => by simp [ha.2 j hj]⟩ }
  let fh : ∀ i : d, (d →₀ ℤ) →ₗ[ℤ] ℤ := fun i => Finsupp.lapply i
  let Ii : d → Ideal ℤ := fun i => Submodule.map (fh i) (Ni i)
  let fc : d → ℤ := fun i => Submodule.IsPrincipal.generator (Ii i)
  let S : Type := {i : d // fc i ≠ 0}
  have hex : ∀ s : S, ∃ v : d →₀ ℤ, v ∈ Ni s.1 ∧ v s.1 = fc s.1 := fun s =>
    Submodule.IsPrincipal.generator_mem (Ii s.1)
  choose v hv hvi using hex
  let fb : S → N := fun s => ⟨v s, (hv s).1⟩
  have fv : LinearIndependent ℤ fb := by
    rw [linearIndependent_iff']; intro t c fj s hs; by_contra fw
    have hne : (t.filter fun u => c u ≠ 0).Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs, fw⟩⟩
    let U := t.filter fun u => c u ≠ 0
    obtain ⟨m, fl, hmmax⟩ : ∃ m ∈ U, ∀ u ∈ U, ¬ r m.1 u.1 := by
      have fk : ∀ (W : Finset S), W.Nonempty → ∃ m ∈ W, ∀ u ∈ W, ¬ r m.1 u.1 := fun W =>
        Finset.induction_on W (fun h => absurd rfl h.ne_empty) fun a w _ ihw _ => by
          rcases w.eq_empty_or_nonempty with rfl | hw
          · exact ⟨a, Finset.mem_singleton_self a,
              fun u hu => by rw [Finset.mem_singleton.mp hu]; exact irrefl_of r a.1⟩
          · obtain ⟨b, hbw, hb⟩ := ihw hw; rcases @trichotomous d r _ b.1 a.1 with hba | heq | hab
            · refine ⟨a, Finset.mem_insert_self a w, fun u hu => ?_⟩
              rcases Finset.mem_insert.mp hu with rfl | huw
              · exact irrefl_of r u.1
              · exact fun hau => hb u huw (IsTrans.trans _ _ _ hba hau)
            · refine ⟨b, Finset.mem_insert_of_mem hbw, fun u hu => ?_⟩
              rcases Finset.mem_insert.mp hu with rfl | huw
              · rw [heq]; exact irrefl_of r u.1
              · exact hb u huw
            · refine ⟨b, Finset.mem_insert_of_mem hbw, fun u hu => ?_⟩
              rcases Finset.mem_insert.mp hu with rfl | huw
              · exact asymm_of r hab
              · exact hb u huw
      exact fk U hne
    have fd : (∑ u ∈ t, c u • v u) m.1 = 0 := by
      have h0 : ((∑ u ∈ t, c u • fb u : N) : d →₀ ℤ) = ∑ u ∈ t, c u • v u := by simp [fb]
      rw [fj] at h0; simpa using cAg (fun f : d →₀ ℤ => f m.1) h0.symm
    have ff : (∑ u ∈ t, c u • v u) m.1 = c m * fc m.1 := by
      rw [finsetSum_apply, fSS m]
      · simp [hvi m]
      · intro u fr hum; by_cases fm : c u = 0
        · simp [fm]
        · have fs : u ∈ U := Finset.mem_filter.mpr ⟨fr, fm⟩
          rcases @trichotomous d r _ u.1 m.1 with hum' | heq | hmu
          · simp [(hv u).2 m.1 hum']
          · exact absurd (sbE heq) hum
          · exact absurd hmu (hmmax u fs)
      · intro ft; exact absurd (Finset.mem_of_mem_filter m fl) ft
    rw [ff] at fd; rcases mul_eq_zero.mp fd with fx | hgm
    · exact (Finset.mem_filter.mp fl).2 fx
    · exact m.2 hgm
  have fa : ∀ (A : Finset d), A.Nonempty → ∃ m ∈ A, ∀ j ∈ A, ¬ r m j := by
    intro A; refine Finset.induction_on A (fun hA => absurd rfl hA.ne_empty) fun a w _ ihw _ => ?_
    rcases w.eq_empty_or_nonempty with rfl | hw
    · exact ⟨a, Finset.mem_singleton_self a,
        fun u hu => by rw [Finset.mem_singleton.mp hu]; exact irrefl_of r a⟩
    · obtain ⟨b, hbw, hb⟩ := ihw hw; rcases @trichotomous d r _ b a with hba | heq | hab
      · refine ⟨a, Finset.mem_insert_self a w, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huw
        · exact irrefl_of r u
        · exact fun hau => hb u huw (IsTrans.trans _ _ _ hba hau)
      · subst heq; refine ⟨b, Finset.mem_insert_self b w, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huw
        · exact irrefl_of r u
        · exact hb u huw
      · refine ⟨b, Finset.mem_insert_of_mem hbw, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huw
        · exact asymm_of r hab
        · exact hb u huw
  have fe : Submodule.span ℤ (Set.range fb) = ⊤ := by
    rw [eq_top_iff]
    have hstep : ∀ (i : d) (z : N), (∀ j ∈ (z : d →₀ ℤ).support, r j i) →
        z ∈ Submodule.span ℤ (Set.range fb) := by
      intro i
      refine fp.wf.induction (C := fun i => ∀ z : N,
        (∀ j ∈ (z : d →₀ ℤ).support, r j i) → z ∈ Submodule.span ℤ (Set.range fb))
        i fun i ih z hz => ?_
      by_cases hz0 : (z : d →₀ ℤ) = 0
      · have : z = 0 := sbE hz0; rw [this]; exact Submodule.zero_mem _
      · have hne : (z : d →₀ ℤ).support.Nonempty := Finsupp.support_nonempty_iff.mpr hz0
        obtain ⟨m, hm, hmmax⟩ := fa _ hne; have fu : r m i := hz m hm
        have hzNi : (z : d →₀ ℤ) ∈ Ni m := by
          refine ⟨z.2, fun j hmj => ?_⟩
          by_contra hj0; exact hmmax j (Finsupp.mem_support_iff.mpr hj0) hmj
        have fg : (z : d →₀ ℤ) m ∈ Ii m := ⟨z.1, hzNi, rfl⟩
        obtain ⟨q, hq⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd (Ii m)).mp fg
        have hq' : (z : d →₀ ℤ) m = fc m * q := hq
        have hgm : fc m ≠ 0 := fun hg0 => Finsupp.mem_support_iff.mp hm (by rw [hq', hg0, zero_mul])
        let sm : S := ⟨m, hgm⟩; let z' : N := z - q • fb sm
        have hz' : z' ∈ Submodule.span ℤ (Set.range fb) := by
          refine ih m fu z' fun j hj => ?_
          have hj0 : (z' : d →₀ ℤ) j ≠ 0 := Finsupp.mem_support_iff.mp hj
          rcases @trichotomous d r _ j m with hjm | heq | hmj
          · exact hjm
          · exfalso; apply hj0; rw [heq]; change (z : d →₀ ℤ) m - q * v sm m = 0
            rw [hvi sm, hq']; ring
          · exfalso; apply hj0; have fo : (z : d →₀ ℤ) j = 0 := hzNi.2 j hmj
            have fq : v sm j = 0 := (hv sm).2 j hmj; change (z : d →₀ ℤ) j - q * v sm j = 0
            simp [fo, fq]
        have fi : q • fb sm ∈ Submodule.span ℤ (Set.range fb) :=
          Submodule.smul_mem _ q (Submodule.subset_span ⟨sm, rfl⟩)
        simpa [z'] using Submodule.add_mem _ hz' fi
    intro z _; by_cases hz0 : (z : d →₀ ℤ) = 0
    · rw [show z = 0 from sbE hz0]; exact Submodule.zero_mem _
    · obtain ⟨m, hm, hmmax⟩ := fa _ (Finsupp.support_nonempty_iff.mpr hz0)
      have hzNi : (z : d →₀ ℤ) ∈ Ni m := ⟨z.2, fun j hmj => by
        by_contra hj0; exact hmmax j (Finsupp.mem_support_iff.mpr hj0) hmj⟩
      obtain ⟨q, hq⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd (Ii m)).mp ⟨z.1, hzNi, rfl⟩
      have hq' : (z : d →₀ ℤ) m = fc m * q := hq
      have hgm : fc m ≠ 0 := fun hg0 => Finsupp.mem_support_iff.mp hm (by rw [hq', hg0, zero_mul])
      let sm : S := ⟨m, hgm⟩; let z' : N := z - q • fb sm
      have hz' : z' ∈ Submodule.span ℤ (Set.range fb) := by
        refine hstep m z' fun j hj => ?_
        have hj0 := Finsupp.mem_support_iff.mp hj
        rcases @trichotomous d r _ j m with hjm | heq | hmj
        · exact hjm
        · exfalso; apply hj0; rw [heq]; change (z : d →₀ ℤ) m - q * v sm m = 0
          rw [hvi sm, hq']; ring
        · exfalso; apply hj0; change (z : d →₀ ℤ) j - q * v sm j = 0
          simp [hzNi.2 j hmj, (hv sm).2 j hmj]
      simpa [z'] using Submodule.add_mem _ hz'
        (Submodule.smul_mem _ q (Submodule.subset_span ⟨sm, rfl⟩))
  exact Module.Free.of_basis (Module.Basis.mk fv fe.ge)
private lemma dc {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] (f : M →ₗ[ℤ] N) :
    ∃ s : range f →ₗ[ℤ] M, ∀ y : range f, f (s y) = y.1 := by
  let b := Module.Free.chooseBasis ℤ N
  let R' : Submodule ℤ (Module.Free.ChooseBasisIndex ℤ N →₀ ℤ) :=
    Submodule.map b.repr.toLinearMap (range f)
  have : Module.Free ℤ R' := dl R'
  have e : range f ≃ₗ[ℤ] R' := LinearEquiv.ofBijective
      ((b.repr.toLinearMap.comp (range f).subtype).codRestrict R' fun y => ⟨y.1, y.2, rfl⟩)
      ⟨fun x y hxy => sbE (b.repr.injective (cAg Subtype.val hxy)),
       fun ⟨_, w, hw, hzw⟩ => ⟨⟨w, hw⟩, sbE hzw⟩⟩
  have : Module.Free ℤ (range f) := Module.Free.of_equiv e.symm
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict lmI
    f.surjective_rangeRestrict
  exact ⟨s, fun y => cAg Subtype.val (congr_fun hs y)⟩
private def Ap (k G K : Type) [CommRing k] : ℕ → Type
  | 0 => (Fin 0 → K) →₀ k
  | n + 1 => ((Fin n → G) →₀ k) × ((Fin (n + 1) → K) →₀ k)
private noncomputable instance coneRingAddCommGroup (k G K : Type) [CommRing k] :
    ∀ n : ℕ, AddCommGroup (Ap k G K n)
  | 0 => inferInstanceAs (AddCommGroup ((Fin 0 → K) →₀ k))
  | n + 1 => inferInstanceAs (AddCommGroup (((Fin n → G) →₀ k) × ((Fin (n + 1) → K) →₀ k)))
private noncomputable instance coneRingModule (k G K : Type) [CommRing k] :
    ∀ n : ℕ, Module k (Ap k G K n)
  | 0 => inferInstanceAs (Module k ((Fin 0 → K) →₀ k))
  | n + 1 => inferInstanceAs (Module k (((Fin n → G) →₀ k) × ((Fin (n + 1) → K) →₀ k)))
private abbrev Af (G K : Type) (n : ℕ) : Type := Ap ℤ G K n
private noncomputable def eo (k : Type) [CommRing k] {G K : Type} [Group G] [Group K]
    (f : G →* K) : (n : ℕ) → Ap k G K (n + 1) →ₗ[k] Ap k G K n
  | 0 => (a7 k f 0).coprod (a8 k K 0)
  | n + 1 =>
      LinearMap.prod (-(a8 k G n).comp (LinearMap.fst k _ _))
        ((a7 k f (n + 1)).coprod (a8 k K (n + 1)))
private noncomputable abbrev aK {G K : Type} [Group G] [Group K] (f : G →* K) (n : ℕ) :
    Af G K (n + 1) →ₗ[ℤ] Af G K n := eo ℤ f n
private lemma dL {G K : Type} [Group G] [Group K] (f : G →* K) (n : ℕ)
    (z : Af G K (n + 2)) :
    aK f n (aK f (n + 1) z) = 0 := by
  rcases z with ⟨x, y⟩
  rcases n with _ | n
  · change a7 ℤ f 0 (-a8 ℤ G 0 x) + a8 ℤ K 0 (a7 ℤ f 1 x + a8 ℤ K 1 y) = 0
    rw [map_neg, map_add, aI, cd, add_zero, neg_add_cancel]
  · apply pEx
    · change -a8 ℤ G n (-a8 ℤ G (n + 1) x) = 0; rw [map_neg, neg_neg, cd]
    · change a7 ℤ f (n + 1) (-a8 ℤ G (n + 1) x) +
        a8 ℤ K (n + 1) (a7 ℤ f (n + 2) x + a8 ℤ K (n + 2) y) = 0
      rw [map_neg, map_add, aI, cd, add_zero, neg_add_cancel]
private lemma dd {G K : Type} [Group G] [Group K] {f : G →* K}
    (hf : IsIntegralHomologyEquiv f) :
    fSj (aK f 0) ∧ ∀ n : ℕ, ∀ z : Af G K (n + 1),
        aK f n z = 0 → ∃ w : Af G K (n + 2), aK f (n + 1) w = z := by
  have hq : ∀ n, Al ℤ f n := fun n => (aC ℤ f n).mp (hf n)
  refine ⟨fun y => ?_, fun n ⟨x, y⟩ hz => ?_⟩
  · obtain ⟨x, _, w, hw⟩ := (hq 0).2 y trivial; refine ⟨(x, -w), ?_⟩
    change a7 ℤ f 0 x + a8 ℤ K 0 (-w) = y; let y' : (Fin 0 → K) →₀ ℤ := y
    have fa : a8 ℤ K 0 w = a7 ℤ f 0 x - y' := hw; change a7 ℤ f 0 x + a8 ℤ K 0 (-w) = y'
    rw [map_neg, fa]; abel
  · rcases n with _ | n
    · change a7 ℤ f 0 x + a8 ℤ K 0 y = 0 at hz
      have hbd : Aa ℤ K 0 (a7 ℤ f 0 x) :=
        ⟨-y, by rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]; exact hz⟩
      obtain ⟨u, hu⟩ := (hq 0).1 x trivial hbd; have hcy : A1 ℤ K 1 (y + a7 ℤ f 1 u) := by
        change a8 ℤ K 0 _ = 0; rw [map_add, aI, hu, add_comm, hz]
      obtain ⟨v, _, w, hw⟩ := (hq 1).2 (y + a7 ℤ f 1 u) hcy; refine ⟨(-u + v, -w), pEx ?_ ?_⟩
      · change -a8 ℤ G 0 (-u + v) = x; simp only [e2, LinearMap.zero_apply, neg_zero] at hu ⊢
        exact hu
      · change a7 ℤ f 1 (-u + v) + a8 ℤ K 1 (-w) = y; rw [map_add, map_neg, map_neg, hw]; abel
    · have hx : a8 ℤ G n x = 0 := neg_eq_zero.mp (cAg Prod.fst hz)
      have hy : a7 ℤ f (n + 1) x + a8 ℤ K (n + 1) y = 0 := cAg Prod.snd hz
      have hbd : Aa ℤ K (n + 1) (a7 ℤ f (n + 1) x) := ⟨-y, by
          rw [(a8 ℤ K (n + 1)).map_neg, neg_eq_iff_add_eq_zero]; exact (add_comm _ _).trans hy⟩
      obtain ⟨u, hu⟩ := (hq (n + 1)).1 x hx hbd; have hu' : a8 ℤ G (n + 1) u = x := hu
      have hcy : A1 ℤ K (n + 2) (y + a7 ℤ f (n + 2) u) := by
        change a8 ℤ K (n + 1) _ = 0; rw [map_add, aI, hu']; exact (add_comm _ _).trans hy
      obtain ⟨v, hv, w, hw⟩ := (hq (n + 2)).2 (y + a7 ℤ f (n + 2) u) hcy
      refine ⟨(-u + v, -w), pEx ?_ ?_⟩
      · change -a8 ℤ G (n + 1) (-u + v) = x; change a8 ℤ G (n + 1) v = 0 at hv
        rw [map_add, map_neg, hu, hv, add_zero, neg_neg]
      · change a7 ℤ f (n + 2) (-u + v) + a8 ℤ K (n + 2) (-w) = y; rw [map_add, map_neg, map_neg, hw]
        abel
private lemma bK {G K : Type} [Group G] [Group K] {f : G →* K}
    (hf : IsIntegralHomologyEquiv f) :
    ∃ (h : ∀ n : ℕ, Af G K n →ₗ[ℤ] Af G K (n + 1)), (∀ z : Af G K 0, aK f 0 (h 0 z) = z) ∧
      (∀ (n : ℕ) (z : Af G K (n + 1)), aK f (n + 1) (h (n + 1) z) + h n (aK f n z) = z) := by
  obtain ⟨fa, hex⟩ := dd hf
  have fc : ∀ n : ℕ, Module.Free ℤ (Af G K n) := fun n => by
    cases n with
    | zero => exact inferInstanceAs (Module.Free ℤ ((Fin 0 → K) →₀ ℤ))
    | succ m => exact inferInstanceAs
        (Module.Free ℤ (((Fin m → G) →₀ ℤ) × ((Fin (m + 1) → K) →₀ ℤ)))
  have hsec : ∀ n : ℕ, ∃ s : range (aK f n) →ₗ[ℤ] Af G K (n + 1),
        ∀ y, aK f n (s y) = y.1 := fun n => letI := fc n
    dc (aK f n)
  choose s hs using hsec
  let h0 : Af G K 0 →ₗ[ℤ] Af G K 1 := (s 0).comp (LinearMap.id.codRestrict _ fun z => fa z)
  have fe : ∀ z, aK f 0 (h0 z) = z := fun z => hs 0 ⟨z, fa z⟩
  have fb : ∀ (n : ℕ) (z : Af G K (n + 1)),
      z - s n ⟨aK f n z, ⟨z, rfl⟩⟩ ∈ range (aK f (n + 1)) := by
    intro n z; apply hex n; rw [map_sub, hs n, sub_self]
  let p : ∀ n : ℕ, Af G K (n + 1) →ₗ[ℤ] range (aK f n) := fun n => (aK f n).rangeRestrict
  let h : ∀ n : ℕ, Af G K n →ₗ[ℤ] Af G K (n + 1)
    | 0 => h0
    | n + 1 => (s (n + 1)).comp ((lmI - (s n).comp (p n)).codRestrict _ (fb n))
  refine ⟨h, fe, fun n z => ?_⟩
  rcases n with _ | n
  · have h1 := hs 1 ⟨_, fb 0 z⟩; change aK f 1 (h 1 z) = z - s 0 (p 0 z) at h1
    change aK f 1 (h 1 z) + s 0 (p 0 z) = z; rw [h1, sub_add_cancel]
  · have h1 := hs (n + 2) ⟨_, fb (n + 1) z⟩
    change aK f (n + 2) (h (n + 2) z) = z - s (n + 1) (p (n + 1) z) at h1
    have fd : p n (aK f (n + 1) z) = 0 := sbE (dL f n z)
    have h2 : h (n + 1) (aK f (n + 1) z) = s (n + 1) (p (n + 1) z) := by
      refine cAg (s (n + 1)) (sbE ?_)
      change aK f (n + 1) z - s n (p n (aK f (n + 1) z)) = aK f (n + 1) z
      rw [fd, (s n).map_zero, sub_zero]
    exact (congrArg₂ (· + ·) h1 h2).trans (sub_add_cancel z _)
private lemma bj (k : Type) [CommRing k]
    {G K : Type} [Group G] [Group K] {f : G →* K} (hf : IsIntegralHomologyEquiv f) (n : ℕ) :
    IsIso (gCm (A := a0 k K) (B := a0 k G) f (𝟙 _) n) := by
  obtain ⟨h, fC, fs⟩ := bK hf
  let ev : ∀ {q : Type}, (q → k) → (q →₀ ℤ) →ₗ[ℤ] k := fun p => lsum ℤ fun g =>
      { toFun := fun a => (a : k) * p g
        map_add' := fun a b => by push_cast; ring
        map_smul' := fun r a => by simp [zsmul_eq_mul, mul_assoc] }
  let fb : ∀ (H : Type) [Group H] (m : ℕ), ((Fin m → H) → k) → ((Fin (m + 1) → H) → k) :=
    fun H _ m p => iCcD (a0 k H) m p
  have fa : ∀ {q : Type} (p : q → k) (g : q), ev p (single g 1) = p g := by intro q p g; simp [ev]
  have fc : ∀ {q : Type} (F : (q →₀ ℤ) →ₗ[ℤ] k) (c : q →₀ ℤ),
      F c = ev (fun g => F (single g 1)) c := fun F =>
    congr_fun (lhom_ext' fun g => ext_ring (by simp [ev]))
  have ff : ∀ (H : Type) [Group H] (m : ℕ) (p : (Fin m → H) → k)
      (c : (Fin (m + 1) → H) →₀ ℤ), ev p (a8 ℤ H m c) = ev (fb H m p) c := fun H _ m p =>
    congr_fun ((lhom_ext' fun g => ext_ring (by
      change ev p (a8 ℤ H m (single g 1)) = ev (fb H m p) (single g 1)
      rw [fa, cj, map_add, map_sum, fa]
      have fJ : ((a0 k H).ρ (g 0)) (p fun i => g i.succ) = p fun i => g i.succ := rfl
      dsimp only [fb]; rw [inhomogeneousCochains.d_hom_apply, fJ]; congr 1
      refine fSC rfl fun j _ => ?_
      rcases neg_one_pow_eq_or ℤ ((j : ℕ) + 1) with hp | hp
      · have hpk : (-1 : k) ^ ((j : ℕ) + 1) = 1 := by simpa using cAg (Int.cast (R := k)) hp
        simp [hp, hpk, fa]
      · have hpk : (-1 : k) ^ ((j : ℕ) + 1) = -1 := by simpa using cAg (Int.cast (R := k)) hp
        simp [hp, hpk, fa])
      : (ev p).comp (a8 ℤ H m) = ev (fb H m p)))
  have fj : ∀ (m : ℕ) (l : (Fin m → K) → k) (c : (Fin m → G) →₀ ℤ),
      ev l (a7 ℤ f m c) = ev (fun g => l (f ∘ g)) c := fun m l =>
    congr_fun ((lhom_ext' fun g => ext_ring (by
      change ev l (a7 ℤ f m (single g 1)) = ev _ (single g 1); rw [bZ, fa, fa])) :
      (ev l).comp (a7 ℤ f m) = ev (fun g => l (f ∘ g)))
  have fk : ∀ {q : Type} (c : q →₀ ℤ), ev (0 : q → k) c = 0 := fun _ => by simp [ev]
  have fp : ∀ (l : (Fin n → K) → k), fb K n l = 0 → (match n with
        | 0 => (fun g : Fin 0 → G => l (f ∘ g)) = 0
        | m + 1 => ∃ β : (Fin m → G) → k, fb G m β = fun g => l (f ∘ g)) → (match n with
        | 0 => l = 0
        | m + 1 => ∃ γ : (Fin m → K) → k, fb K m γ = l) := by
    rcases n with _ | m
    · intro l _ h0; funext g; have h1 := congrFun h0 Fin.elim0
      simpa [sEl g Fin.elim0, sEl (f ∘ Fin.elim0) Fin.elim0] using h1
    · intro l o ⟨β, fM⟩; let L : Af G K (m + 1) →ₗ[ℤ] k := (ev β).coprod (ev l)
      have hLd : ∀ w : Af G K (m + 2), L (aK f (m + 1) w) = 0 := by
        rintro ⟨x, y⟩; change ev β (-a8 ℤ G m x) + ev l (a7 ℤ f (m + 1) x + a8 ℤ K (m + 1) y) = 0
        rw [map_neg, map_add, ff, fj, ff, fM, o, fk, add_zero, neg_add_cancel]
      rcases m with _ | m'
      · refine ⟨fun g => L (h 0 (single g 1)), funext fun g => ?_⟩
        have hstep := cAg L (fs 0 (0, single g 1)); rw [map_add, hLd, zero_add] at hstep
        have hd0 : aK f 0 (0, single g 1) = a8 ℤ K 0 (single g 1) := by
          change a7 ℤ f 0 0 + _ = _; simp
        have hL1 : L (0, single g 1) = ev l (single g 1) := by change ev β 0 + _ = _; simp
        rw [hd0, hL1, fa] at hstep; have fx := fc (L.comp (h 0)) (a8 ℤ K 0 (single g 1))
        rw [ff, fa] at fx; exact fx.symm.trans hstep
      · refine ⟨fun g => L (h (m' + 1) (0, single g 1)), funext fun g => ?_⟩
        have hstep := cAg L (fs (m' + 1) (0, single g 1)); rw [map_add, hLd, zero_add] at hstep
        have hdm : aK f (m' + 1) (0, single g 1) = (0, a8 ℤ K (m' + 1) (single g 1)) := by
          apply pEx
          · change -a8 ℤ G m' 0 = 0; simp
          · change a7 ℤ f (m' + 1) 0 + _ = _; simp
        have hL1 : L (0, single g 1) = ev l (single g 1) := by change ev β 0 + _ = _; simp
        rw [hdm, hL1, fa] at hstep
        have fw := fc ((L.comp (h (m' + 1))).comp (LinearMap.inr ℤ _ _))
          (a8 ℤ K (m' + 1) (single g 1))
        rw [ff, fa] at fw; exact fw.symm.trans hstep
  let fe : ∀ (H : Type) [Group H] (m : ℕ), ((Fin m → H) → k) → Prop
    | _, _, 0, p => p = 0
    | H, _, m + 1, p => ∃ γ : (Fin m → H) → k, fb H m γ = p
  have fm : ∀ (q : (Fin n → G) → k), fb G n q = 0 → ∃ l : (Fin n → K) → k, fb K n l = 0 ∧
        fe G n ((fun g => l (f ∘ g)) - q) := by
    intro q fI; let L : Af G K (n + 1) →ₗ[ℤ] k := (ev q).coprod 0
    have hLd : ∀ w : Af G K (n + 2), L (aK f (n + 1) w) = 0 := by
      rintro ⟨x, y⟩; change ev q (-a8 ℤ G n x) + 0 = 0; rw [add_zero, map_neg, ff, fI, fk, neg_zero]
    rcases n with _ | m
    · let l : (Fin 0 → K) → k := fun g => L (h 0 (single g 1))
      have fy : ∀ c : (Fin 0 → K) →₀ ℤ, L (h 0 c) = ev l c := fc (L.comp (h 0))
      refine ⟨l, funext fun g => ?_, sub_eq_zero.mpr (funext fun g => ?_)⟩
      · rw [← fa (fb K 0 l) g, ← ff, ← fy]; have hstep := cAg L (fs 0 (0, single g 1))
        rw [map_add, hLd, zero_add] at hstep
        have hd0 : aK f 0 (0, single g 1) = a8 ℤ K 0 (single g 1) := by
          change a7 ℤ f 0 0 + _ = _; simp
        have hL1 : L (0, single g 1) = 0 := by change ev q 0 + 0 = 0; simp
        rw [hd0, hL1] at hstep; exact hstep
      · rw [← fa (fun u => l (f ∘ u)) g, ← fj 0 l, ← fy]
        have hstep := cAg L (fs 0 (single g 1, 0)); rw [map_add, hLd, zero_add] at hstep
        have hd0 : aK f 0 (single g 1, 0) = a7 ℤ f 0 (single g 1) := by
          change _ + a8 ℤ K 0 0 = _; simp
        have hL1 : L (single g 1, 0) = q g := by
          change ev q (single g 1) + 0 = q g; rw [add_zero, fa]
        rw [hd0, hL1] at hstep; exact hstep
    · let l : (Fin (m + 1) → K) → k := fun g => L (h (m + 1) (0, single g 1))
      let β : (Fin m → G) → k := fun g => L (h (m + 1) (single g 1, 0))
      have fo : ∀ (u : (Fin m → G) →₀ ℤ) (v : (Fin (m + 1) → K) →₀ ℤ),
          L (h (m + 1) (u, v)) = ev β u + ev l v := fun u v => by
        have fz : (u, v) = (u, 0) + (0, v) := pEx (add_zero u).symm (zero_add v).symm
        calc L (h (m + 1) (u, v)) = L (h (m + 1) (u, 0) + h (m + 1) (0, v)) :=
                cAg L ((cAg (h (m + 1)) fz).trans ((h (m + 1)).map_add (u, 0) (0, v)))
          _ = L (h (m + 1) (u, 0)) + L (h (m + 1) (0, v)) := L.map_add _ _
          _ = ev β u + ev l v := congrArg₂ (· + ·)
                (fc ((L.comp (h (m + 1))).comp (LinearMap.inl ℤ _ _)) u)
                (fc ((L.comp (h (m + 1))).comp (LinearMap.inr ℤ _ _)) v)
      refine ⟨l, funext fun g => ?_, β, funext fun g => ?_⟩
      · rw [← fa (fb K (m + 1) l) g, ← ff]; have hstep := cAg L (fs (m + 1) (0, single g 1))
        rw [map_add, hLd, zero_add] at hstep
        have hdm : aK f (m + 1) (0, single g 1) = (0, a8 ℤ K (m + 1) (single g 1)) := by
          apply pEx
          · change -a8 ℤ G m 0 = 0; simp
          · change a7 ℤ f (m + 1) 0 + _ = _; simp
        have hL1 : L (0, single g 1) = 0 := by change ev q 0 + 0 = 0; simp
        rw [hdm, hL1] at hstep; rw [fo, map_zero, zero_add] at hstep; exact hstep
      · have hstep := cAg L (fs (m + 1) (single g 1, 0)); rw [map_add, hLd, zero_add] at hstep
        have hdm : aK f (m + 1) (single g 1, 0) = (-a8 ℤ G m (single g 1),
              a7 ℤ f (m + 1) (single g 1)) := by
          apply pEx; · rfl
          · change _ + a8 ℤ K (m + 1) 0 = _; simp
        have hL1 : L (single g 1, 0) = ev q (single g 1) := by
          change ev q (single g 1) + 0 = _; exact add_zero _
        rw [hdm, hL1] at hstep; rw [fo, (ev β).map_neg, ff, fj, fa, fa, fa] at hstep
        have fr : -fb G m β g + l (f ∘ g) = q g := hstep; change fb G m β g = l (f ∘ g) - q g
        rw [← fr]; abel
  rw [cBj]
  have fh : ∀ (H : Type) [Group H] (p : (Fin n → H) → k) (fG : fb H n p = 0),
      groupCohomology.π (a0 k H) n (cMk p fG) = 0 ↔ fe H n p := by
    intro H _ p fG; let C := iCc (a0 k H); have ft := bg (C.sc n) (cMk p fG)
    change groupCohomology.π (a0 k H) n _ = 0 ↔ _ at ft; rw [ft]
    change (∃ y : (C.sc n).X₁, (C.sc n).f y = iZy (a0 k H) n (cMk p fG)) ↔ _; rw [iCocycles_mk]
    rcases n with _ | m
    · have hp : (ComplexShape.up ℕ).prev 0 = 0 := by simp
      refine ⟨fun ⟨y, hy⟩ => ?_, fun h0 => ⟨0, by rw [h0]; exact ((C.sc 0).f).hom.map_zero⟩⟩
      let e : (C.sc 0).X₁ ≅ C.X 0 := C.XIsoOfEq hp
      have hd : C.d 0 0 (e.hom y) = (C.sc 0).f y := lcf ((C.XIsoOfEq_hom_comp_d hp 0)) y
      have h0 : C.d 0 0 (e.hom y) = 0 := by rw [C.shape 0 0 (by simp)]; rfl
      exact hy.symm.trans (hd.symm.trans h0)
    · have hp : (ComplexShape.up ℕ).prev (m + 1) = m := by simp
      let e : (C.sc (m + 1)).X₁ ≅ C.X m := C.XIsoOfEq hp
      refine ⟨fun ⟨y, hy⟩ => ⟨e.hom y, ?_⟩, fun ⟨γ, fK⟩ => ⟨e.inv γ, ?_⟩⟩
      · have hd : C.d m (m + 1) (e.hom y) = (C.sc (m + 1)).f y :=
          lcf ((C.XIsoOfEq_hom_comp_d hp (m + 1))) y
        have fB : fb H m (e.hom y) = (C.sc (m + 1)).f y := by rw [cDD] at hd; exact hd
        exact fB.trans hy
      · have hd : (C.sc (m + 1)).f (e.inv γ) = C.d m (m + 1) γ :=
          lcf ((C.XIsoOfEq_inv_comp_d hp (m + 1))) γ
        rw [hd, cDD]; exact fK
  have fl : ∀ (l : (Fin n → K) → k) (o : fb K n l = 0) (fH : fb G n (fun g => l (f ∘ g)) = 0),
      gCm (A := a0 k K) (B := a0 k G) f (𝟙 _) n (groupCohomology.π (a0 k K) n (cMk l o)) =
      groupCohomology.π (a0 k G) n (cMk (fun g => l (f ∘ g)) fH) := by
    intro l o fH
    have fA := lcf ((groupCohomology.π_map (A := a0 k K) (B := a0 k G) f (𝟙 _) n)) (cMk l o)
    refine fA.trans (cAg (groupCohomology.π (a0 k G) n) (((mMI (iZy (a0 k G) n)).mp
        inferInstance) ?_))
    have hc := lcf ((HomologicalComplex.cyclesMap_i (groupCohomology.cochainsMap
        (A := a0 k K) (B := a0 k G) f (𝟙 _)) n))
      (cMk l o)
    refine hc.trans ?_
    change (groupCohomology.cochainsMap (A := a0 k K) (B := a0 k G) f (𝟙 _)).f n
      (iZy (a0 k K) n (cMk l o)) = iZy (a0 k G) n (cMk (fun g => l (f ∘ g)) fH)
    rw [iCocycles_mk, iCocycles_mk]; rfl
  have fd : ∀ (l : (Fin n → K) → k), fb K n l = 0 → fb G n (fun g => l (f ∘ g)) = 0 := by
    intro l o
    have fq := lcf (((groupCohomology.cochainsMap (A := a0 k K) (B := a0 k G) f (𝟙 _)).comm
        n (n + 1))) l
    have h2 : fb G n (fun g => l (f ∘ g)) = fun g => fb K n l (f ∘ g) := by
      rw [cDD, cDD] at fq; exact fq
    rw [h2, o]; rfl
  have fg : ∀ (H : Type) [Group H] (u : groupCohomology (a0 k H) n),
      ∃ (p : (Fin n → H) → k) (fG : fb H n p = 0), groupCohomology.π (a0 k H) n (cMk p fG) = u := by
    intro H _ u
    induction u using groupCohomology_induction_on with
    | h z =>
      have hz : fb H n (iZy (a0 k H) n z) = 0 := by
        have h1 := lcf (((iCc (a0 k H)).iCycles_d n (n + 1))) z; simpa [cDD, fb] using h1
      refine ⟨_, hz, ?_⟩
      congr 1; apply (mMI (iZy (a0 k H) n)).mp inferInstance; exact iCocycles_mk _ hz
  have fi : ∀ (H : Type) [Group H] (fF fD : (Fin n → H) → k)
      (h1 : fb H n fF = 0) (h2 : fb H n fD = 0) (h12 : fb H n (fF - fD) = 0),
      groupCohomology.π (a0 k H) n (cMk (fF - fD) h12) = groupCohomology.π (a0 k H) n (cMk fF h1) -
        groupCohomology.π (a0 k H) n (cMk fD h2) := by
    intro H _ fF fD h1 h2 h12; rw [← (groupCohomology.π (a0 k H) n).hom.map_sub]; congr 1
    apply (mMI (iZy (a0 k H) n)).mp inferInstance
    rw [(iZy (a0 k H) n).hom.map_sub, iCocycles_mk, iCocycles_mk, iCocycles_mk]
  refine ⟨fun u v huv => ?_, fun w => ?_⟩
  · obtain ⟨t, h1, rfl⟩ := fg K u; obtain ⟨s, h2, rfl⟩ := fg K v
    have h12 : fb K n (t - s) = 0 := by
      change (iCcD (a0 k K) n).hom (t - s) = 0
      rw [map_sub]; exact sub_eq_zero.mpr (h1.trans h2.symm)
    rw [← sub_eq_zero, ← fi K t s h1 h2 h12, fh]; have hpb : fe G n (fun g => (t - s) (f ∘ g)) := by
      rw [← fh G _ (fd _ h12), ← fl _ h12 (fd _ h12), fi K t s h1 h2 h12,
        (gCm (A := a0 k K) (B := a0 k G) f (𝟙 _) n).hom.map_sub, huv, sub_self]
    have hout := fp (t - s) h12; rcases n with _ | m <;> exact hout hpb
  · obtain ⟨q, fI, rfl⟩ := fg G w; obtain ⟨l, o, fu⟩ := fm q fI
    refine ⟨groupCohomology.π (a0 k K) n (cMk l o), ?_⟩
    rw [fl l o (fd l o)]; have fv : fb G n ((fun g => l (f ∘ g)) - q) = 0 := by
      change (iCcD (a0 k G) n).hom _ = 0
      rw [map_sub]; exact sub_eq_zero.mpr ((fd l o).trans fI.symm)
    rw [← sub_eq_zero, ← fi G _ q (fd l o) fI fv, fh]; exact fu
end

/-- Every integral group homology equivalence is an integral group cohomology equivalence. -/
theorem isIntegralCohomologyEquiv_of_isIntegralHomologyEquiv
    {G K : Type} [Group G] [Group K] {f : G →* K} (hf : IsIntegralHomologyEquiv f) :
    IsIntegralCohomologyEquiv f := by
  exact fun n => bj ℤ hf n

section
open CategoryTheory
open Finsupp (domLCongr_single lhom_ext' lmapDomain lmapDomain_apply lsingle lsingle_apply lsum
  lsum_single mapDomain mapDomain_single single single_add smul_single coe_sub coe_smul
  mapDomain_comp ext_iff)
open LinearMap (congr_fun ext_ring ker range toSpanSingleton toSpanSingleton_apply mem_ker
  mem_range)
open LinearEquiv (apply_symm_apply symm_apply_apply)
open Quotient (inductionOn inductionOn₂ lift_mk)
open Fin (castSucc contractNth last lt_def val_castSucc val_fin_lt val_last val_succ val_zero)
open Finset (card_univ mem_univ sum_add_distrib sum_const sum_eq_zero sum_neg_distrib univ
  smul_sum)
open Nat (card card_eq_fintype_card unpair_pair pair_unpair Coprime)
open Subgroup (closure_induction mem_top)
open SemidirectProduct (range_inl_eq_ker_rightHom)
open Equiv (Perm symm_apply_eq prodCongr sumCongr)
open ZMod (val_one)
open List (ofFn)
open Limits (IsZero)
open MulAut (conj)
open MonoidHom (fst snd)
private lemma eu {m : ℕ} (hm : 0 < m) :
    fIn (Int.cast : ℤ → lAw (m : ℤ)) := by
  intro a b hab
  have h : (algebraMap ℤ (lAw (m : ℤ))) a = (algebraMap ℤ (lAw (m : ℤ))) b := by simpa using hab
  obtain ⟨⟨c, k, fa⟩, hc⟩ := (IsLocalization.eq_iff_exists
    (Submonoid.powers (m : ℤ)) (lAw (m : ℤ))).mp h
  dsimp at fa hc; rw [← fa] at hc
  have fb : (m : ℤ) ^ k ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hm.ne')
  exact mul_left_cancel₀ fb hc
private lemma bl {b : Type} {m : ℕ} (hm : 0 < m) :
    fIn (a4 (lAw (m : ℤ)) : (b →₀ ℤ) →+ _) := by
  intro x y hxy; ext a; exact eu hm (by simpa [a4] using Finsupp.ext_iff.mp hxy a)
private lemma aY {G : Type} [Group G] {m : ℕ} (hm : 0 < m) (n : ℕ)
    (x : (Fin n → G) →₀ ℤ) :
    Aa (lAw (m : ℤ)) G n (a4 _ x) ↔ ∃ t : ℕ, Aa ℤ G n (((m : ℤ) ^ t) • x) := by
  let R := lAw (m : ℤ)
  have fa : ∀ {d : Type} (t : ℕ) (z : d →₀ ℤ),
      ((m : R) ^ t) • a4 R z = a4 R (((m : ℤ) ^ t) • z) := by
    intro d t z; ext a; change (m : R) ^ t * ((z a : ℤ) : R) = ((((m : ℤ) ^ t * z a : ℤ)) : R)
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  constructor
  · rintro ⟨y, hy⟩; obtain ⟨t, c, b⟩ := bh hm y; refine ⟨t, c, bl hm ?_⟩
    rw [← aU, ← b, map_smul, hy, fa]
  · rintro ⟨t, c, b⟩; have hu : IsUnit ((m : R) ^ t) := by simpa using (aLA (S := R) (m : ℤ)).pow t
    obtain ⟨u, hmu⟩ := hu; refine ⟨(↑u⁻¹ : R) • a4 R c, ?_⟩
    have fb : (↑u : R) = (m : R) ^ t := hmu; rw [map_smul, aU, b, ← fa, ← fb]
    ext g; simp [← mul_assoc]; rfl
private lemma eN {G : Type} [Group G] {m : ℕ} (hm : 0 < m) (n : ℕ)
    (fb : ∀ u : gHo (a0 ℤ G) (n + 1), (m : ℤ) • u = 0) :
    IsZero (gHo (a0 (lAw (m : ℤ)) G) (n + 1)) := by
  let R := lAw (m : ℤ); rw [Limits.IsZero.iff_id_eq_zero]; ext u
  obtain ⟨c, hc, rfl⟩ := ae (n + 1) u; obtain ⟨t, d, e⟩ := bh hm c; have b : A1 ℤ G (n + 1) d := by
    change a8 ℤ G n d = 0; apply bl hm
    rw [← aU, ← e, map_smul, show a8 R G n c = 0 from hc, smul_zero, map_zero]
  have h0 := fb (a6 (n + 1) d b); have fc : A1 ℤ G (n + 1) ((m : ℤ) • d) := by
    change a8 ℤ G n _ = 0; rw [map_smul, show a8 ℤ G n d = 0 from b, smul_zero]
  have fd : a6 (k := ℤ) (n + 1) ((m : ℤ) • d) fc = 0 := by
    rw [bC (k := ℤ) (n + 1) (m : ℤ) d b fc]
    have fe : ∀ (a : ℕ) (w : gHo (a0 ℤ G) (n + 1)),
        (toSpanSingleton ℤ _ w) (a : ℤ) = (a : ℤ) • w := fun a w => by
      have h1 := map_zsmul (toSpanSingleton ℤ _ w).toAddMonoidHom (a : ℤ) (1 : ℤ)
      let M : Module ℤ (gHo (a0 ℤ G) (n + 1)) := inferInstance
      have hw : (toSpanSingleton ℤ _ w).toAddMonoidHom 1 = w :=
        @MulAction.one_smul ℤ _ _ M.toMulAction w
      rw [zsmul_one, hw] at h1; exact h1
    have h2 : (toSpanSingleton ℤ _ (a6 (k := ℤ) (n + 1) d b)) (m : ℤ) = 0 := (fe m _).trans h0
    simpa only [toSpanSingleton_apply] using h2
  rw [a5] at fd; obtain ⟨y, hy⟩ := (aY hm (n + 1) d).mpr ⟨1, by simpa using fd⟩
  obtain ⟨v, ff⟩ : IsUnit ((m : R) ^ t) := by simpa using (aLA (S := R) (m : ℤ)).pow t
  change a6 (n + 1) c hc = 0; rw [a5]; refine ⟨(↑v⁻¹ : R) • y, ?_⟩
  have fa : (↑v : R) = (m : R) ^ t := ff; rw [map_smul, hy, ← e, ← fa]; ext g; simp [← mul_assoc]
private lemma dt {G K : Type} [Group G] [Group K] (f : G →* K)
    {d c : ℕ} (l : 0 < d) (k : 0 < c) (fc : Coprime d c) (n : ℕ)
    (h1 : IsIso (gHm (A := a0 (lAw (d : ℤ)) G) (B := a0 (lAw (d : ℤ)) K) f (𝟙 _) n))
    (h2 : IsIso (gHm (A := a0 (lAw (c : ℤ)) G) (B := a0 (lAw (c : ℤ)) K) f (𝟙 _) n)) :
    IsIso (gHm (A := a0 ℤ G) (B := a0 ℤ K) f (𝟙 _) n) := by
  have fa : ∀ a b : ℕ, ∃ u v : ℤ, u * ((d : ℤ) ^ a) + v * ((c : ℤ) ^ b) = 1 := by
    intro a b; have hc : Coprime (d ^ a) (c ^ b) := (fc.pow_left a).pow_right b
    refine ⟨Nat.gcdA (d ^ a) (c ^ b), Nat.gcdB (d ^ a) (c ^ b), ?_⟩
    have hg := Nat.gcd_eq_gcd_ab (d ^ a) (c ^ b); rw [hc.gcd_eq_one] at hg
    push_cast at hg ⊢
    linarith
  have fe := (aC (lAw (d : ℤ)) f n).mp h1; have fd := (aC (lAw (c : ℤ)) f n).mp h2
  have fb : ∀ (m : ℕ) {H : Type} [Group H] {x : (Fin n → H) →₀ ℤ},
      A1 ℤ H n x → A1 (lAw (m : ℤ)) H n (a4 _ x) := by
    intro m H _ x hx; rcases n with _ | n'
    · trivial
    · change a8 _ H n' _ = 0; rw [aU, show a8 ℤ H n' x = 0 from hx, map_zero]
  rw [aC]; refine ⟨fun x hx hfx => ?_, fun y hy => ?_⟩
  · have hpart : ∀ (m : ℕ) (hm : 0 < m), Al (lAw (m : ℤ)) f n →
        ∃ a : ℕ, Aa ℤ G n (((m : ℤ) ^ a) • x) := by
      intro m hm hq; rw [← aY hm n x]; apply hq.1 _ (fb m hx); rw [aR, aY hm n]
      exact ⟨0, by simpa using hfx⟩
    obtain ⟨a, ft, fp⟩ := hpart d l fe; obtain ⟨b, fs, fo⟩ := hpart c k fd
    obtain ⟨p, q, hpq⟩ := fa a b; refine ⟨p • ft + q • fs, ?_⟩
    rw [map_add, map_smul, map_smul, fp, fo, smul_smul, smul_smul, ← add_smul, hpq, one_smul]
  · have hpart : ∀ (m : ℕ) (hm : 0 < m), Al (lAw (m : ℤ)) f n →
        ∃ (a : ℕ) (x : (Fin n → G) →₀ ℤ), A1 ℤ G n x ∧
          Aa ℤ K n (a7 ℤ f n x - ((m : ℤ) ^ a) • y) := by
      intro m hm hq; let R := lAw (m : ℤ); obtain ⟨xR, ff, wR, fg⟩ := hq.2 (a4 R y) (fb m hy)
      obtain ⟨h, i, j⟩ := bh hm xR; obtain ⟨e, s, fm⟩ := bh hm wR
      refine ⟨h + e, ((m : ℤ) ^ e) • i, ?_, ((m : ℤ) ^ h) • s, ?_⟩
      · rcases n with _ | n'
        · trivial
        · change a8 ℤ G n' _ = 0; apply bl hm
          have hsc : a4 R (((m : ℤ) ^ e) • a8 ℤ G n' i) = ((m : R) ^ e) • a4 R (a8 ℤ G n' i) := by
            ext g; change (((((m : ℤ) ^ e * a8 ℤ G n' i g : ℤ)) : R)) =
              (m : R) ^ e * ((a8 ℤ G n' i g : ℤ) : R)
            rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
          rw [map_smul, hsc, ← aU, ← j, map_smul,
            show a8 R G n' xR = 0 from ff, smul_zero, smul_zero, map_zero]
      · apply bl hm
        have hsc : ∀ {α : Type} (t : ℕ) (z : α →₀ ℤ),
            a4 R (((m : ℤ) ^ t) • z) = ((m : R) ^ t) • a4 R z := by
          intro α t z; ext g
          change (((((m : ℤ) ^ t * z g : ℤ)) : R)) = (m : R) ^ t * ((z g : ℤ) : R)
          rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
        rw [← aU]
        calc a8 R K n (a4 R (((m : ℤ) ^ h) • s))
            = ((m : R) ^ h) • a8 R K n (((m : R) ^ e) • wR) := by rw [hsc, map_smul, fm]
          _ = ((m : R) ^ e) • a7 R f n (((m : R) ^ h) • xR) - ((m : R) ^ (h + e)) • a4 R y := by
              rw [map_smul, fg, (a7 R f n).map_smul]; ext g
              simp only [coe_smul, coe_sub, pSA, Pi.sub_apply, smul_eq_mul, pow_add]; ring
          _ = a4 R (a7 ℤ f n (((m : ℤ) ^ e) • i) - ((m : ℤ) ^ (h + e)) • y) := by
              rw [j, aR, map_sub, map_smul, hsc, hsc]
    obtain ⟨a, r, fj, fr, fl⟩ := hpart d l fe; obtain ⟨b, o, fi, fq, fk⟩ := hpart c k fd
    obtain ⟨p, q, hpq⟩ := fa a b; refine ⟨p • r + q • o, ?_, p • fr + q • fq, ?_⟩
    · rcases n with _ | n'
      · trivial
      · change a8 ℤ G n' _ = 0
        rw [map_add, map_smul, map_smul, show a8 ℤ G n' r = 0 from fj, show a8 ℤ G n' o = 0 from fi,
          smul_zero, smul_zero, add_zero]
    · rw [map_add, map_smul, map_smul, fl, fk, map_add, map_smul, map_smul,
        smul_sub, smul_sub, smul_smul, smul_smul]
      have fh : y = (p * (d : ℤ) ^ a) • y + (q * (c : ℤ) ^ b) • y := by
        rw [← add_smul, hpq, one_smul]
      conv_rhs => rw [fh]
      abel
private lemma cQ (k : Type) [CommRing k]
    {G K : Type} [Group G] [Group K] {f : G →* K} (hf : IsIntegralHomologyEquiv f) (n : ℕ) :
    IsIso (gHm (A := a0 k G) (B := a0 k K) f (𝟙 _) n) := by
  obtain ⟨h, fk, fj⟩ := bK hf; let Aq : ℕ → Type := Ap k G K
  let dK : ∀ m : ℕ, Aq (m + 1) →ₗ[k] Aq m := eo k f
  let fa : ∀ {b : Type} {M : Type} [AddCommGroup M] [Module k M],
      ((b →₀ ℤ) →ₗ[ℤ] M) → ((b →₀ k) →ₗ[k] M) := fun {_} {M} _ _ L =>
      lsum k fun a => toSpanSingleton k M (L (single a 1))
  let fc : ∀ m : ℕ, Af G K m →ₗ[ℤ] Aq m
    | 0 => (a4 k).toIntLinearMap
    | _ + 1 => LinearMap.prod ((a4 k).toIntLinearMap.comp (LinearMap.fst ℤ _ _))
        ((a4 k).toIntLinearMap.comp (LinearMap.snd ℤ _ _))
  let hK : ∀ m : ℕ, Aq m →ₗ[k] Aq (m + 1)
    | 0 => fa ((fc 1).comp (h 0))
    | m + 1 =>
        (fa ((fc (m + 2)).comp ((h (m + 1)).comp (LinearMap.inl ℤ _ _)))).coprod
          (fa ((fc (m + 2)).comp ((h (m + 1)).comp (LinearMap.inr ℤ _ _))))
  have fb : ∀ {b : Type} {M : Type} [AddCommGroup M] [Module k M]
      (L : (b →₀ ℤ) →ₗ[ℤ] M) (c : b →₀ ℤ), fa L (a4 k c) = L c := by
    intro b M _ _ L c
    induction c using fIL with
    | zero => simp
    | add u v hu hv => simp [map_add, hu, hv]
    | single a r =>
      have hr : L (single a r) = r • L (single a 1) := by rw [← L.map_smul]; simp
      rw [hr]; simp [fa, a4, Int.cast_smul_eq_zsmul]
  have fd : ∀ (m : ℕ) (z : Af G K m), hK m (fc m z) = fc (m + 1) (h m z) := by
    intro m z; rcases m with _ | m
    · exact fb _ z
    · rcases z with ⟨u, v⟩
      exact (congrArg₂ (· + ·) (fb ((fc (m + 2)).comp ((h (m + 1)).comp (LinearMap.inl ℤ _ _))) u)
        (fb ((fc (m + 2)).comp ((h (m + 1)).comp (LinearMap.inr ℤ _ _))) v)).trans
        (by
          exact (((fc (m + 2)).comp (h (m + 1))).map_add (u, 0) (0, v)).symm.trans
            (cAg (fun p => fc (m + 2) (h (m + 1) p)) (pEx (add_zero u) (zero_add v))))
  have fe : ∀ (m : ℕ) (z : Af G K (m + 1)), dK m (fc (m + 1) z) = fc m (aK f m z) := by
    intro m ⟨u, v⟩; rcases m with _ | m
    · change a7 k f 0 (a4 k u) + a8 k K 0 (a4 k v) = a4 k (a7 ℤ f 0 u + a8 ℤ K 0 v)
      rw [aR, aU, map_add]
    · apply pEx
      · change -a8 k G m (a4 k u) = a4 k (-a8 ℤ G m u); rw [aU, map_neg]
      · change a7 k f (m + 1) (a4 k u) + a8 k K (m + 1) (a4 k v) =
          a4 k (a7 ℤ f (m + 1) u + a8 ℤ K (m + 1) v)
        rw [aR, aU, map_add]
  have fl : ∀ z : Aq 0, dK 0 (hK 0 z) = z := by
    have heq : (dK 0).comp (hK 0) = (lmI : ((Fin 0 → K) →₀ k) →ₗ[k] _) := by
      refine lhom_ext' fun g => ext_ring ?_
      have hg : single g (1 : k) = a4 k (single g 1) := by simp [a4]
      change dK 0 (hK 0 (single g (1 : k))) = single g (1 : k)
      rw [hg]; exact (cAg (dK 0) (fd 0 _)).trans ((fe 0 _).trans (cAg (fc 0) (fk _)))
    exact fun z => congr_fun heq z
  have fi : ∀ (m : ℕ) (z : Aq (m + 1)), dK (m + 1) (hK (m + 1) z) + hK m (dK m z) = z := by
    intro m z
    let fg : Aq (m + 1) →ₗ[k] Aq (m + 1) := (dK (m + 1)).comp (hK (m + 1)) + (hK m).comp (dK m)
    have fh : ∀ w : Af G K (m + 1), fg (fc (m + 1) w) = fc (m + 1) w := fun w => by
      change dK (m + 1) (hK (m + 1) (fc (m + 1) w)) + hK m (dK m (fc (m + 1) w)) = _
      rw [fd (m + 1), fe (m + 1), fe m, fd m]
      exact ((fc (m + 1)).map_add _ _).symm.trans (cAg (fc (m + 1)) (fj m w))
    let ff : (((Fin m → G) →₀ k) × ((Fin (m + 1) → K) →₀ k)) →ₗ[k]
        (((Fin m → G) →₀ k) × ((Fin (m + 1) → K) →₀ k)) := fg
    have hl : ff.comp (LinearMap.inl k _ _) = LinearMap.inl k _ _ := lhom_ext' fun g => ext_ring (by
        have hg : fc (m + 1) (single g 1, 0) =
            (single g (1 : k), (0 : (Fin (m + 1) → K) →₀ k)) := by
          exact pEx (by change a4 k (single g 1) = _; ext u; simp [a4])
            (by change a4 k 0 = 0; exact map_zero _)
        have h1 : ff (fc (m + 1) (single g 1, 0)) = fc (m + 1) (single g 1, 0) := fh _
        rw [hg] at h1; exact h1)
    have hr : ff.comp (LinearMap.inr k _ _) = LinearMap.inr k _ _ := lhom_ext' fun g => ext_ring (by
        have hg : fc (m + 1) (0, single g 1) = ((0 : (Fin m → G) →₀ k), single g (1 : k)) := by
          exact pEx (by change a4 k 0 = 0; exact map_zero _)
            (by change a4 k (single g 1) = _; ext u; simp [a4])
        have h1 : ff (fc (m + 1) (0, single g 1)) = fc (m + 1) (0, single g 1) := fh _
        rw [hg] at h1; exact h1)
    rcases z with ⟨u, v⟩
    change ff (u, v) = (u, v)
    have h1 : ff ((u, 0) + (0, v)) = (u, 0) + (0, v) := (ff.map_add _ _).trans (congrArg₂ (· + ·)
        (congr_fun hl u) (congr_fun hr v))
    simpa using h1
  rw [aC]; rcases n with _ | m
  · exact (aC k f 0).mp (b0 k f)
  · refine ⟨fun x hx ⟨y, hy⟩ => ?_, fun y hy => ?_⟩
    · let z : Aq (m + 2) := (x, -y)
      have hz : dK (m + 1) z = 0 := by
        apply pEx
        · change -a8 k G m x = 0; rw [show a8 k G m x = 0 from hx, neg_zero]
        · change a7 k f (m + 1) x + a8 k K (m + 1) (-y) = 0; rw [map_neg, hy, add_neg_cancel]
      have hw := fi (m + 1) z; rw [hz, map_zero, add_zero] at hw
      let w : ((Fin (m + 2) → G) →₀ k) × ((Fin (m + 3) → K) →₀ k) := hK (m + 2) z; refine ⟨-w.1, ?_⟩
      have h1 : -a8 k G (m + 1) w.1 = x := cAg Prod.fst hw; rwa [map_neg]
    · let z : Aq (m + 1) := (0, y)
      have hz : dK m z = 0 := by
        rcases m with _ | m'
        · change a7 k f 0 0 + a8 k K 0 y = 0; rw [map_zero, zero_add]; exact hy
        · apply pEx
          · change -a8 k G m' 0 = 0; simp
          · change a7 k f (m' + 1) 0 + a8 k K (m' + 1) y = 0; rw [map_zero, zero_add]; exact hy
      have hw := fi m z; rw [hz, map_zero, add_zero] at hw
      let w : ((Fin (m + 1) → G) →₀ k) × ((Fin (m + 2) → K) →₀ k) := hK (m + 1) z
      refine ⟨w.1, ?_, -w.2, ?_⟩
      · have h1 : -a8 k G m w.1 = 0 := cAg Prod.fst hw; exact neg_eq_zero.mp h1
      · have h2 : a7 k f (m + 1) w.1 + a8 k K (m + 1) w.2 = y := cAg Prod.snd hw
        rw [map_neg, ← h2]; abel
private def aS {G : Type} [Group G] (w : G) {n : ℕ} (g : Fin n → G)
    (p : Fin (n + 1)) : Fin (n + 1) → G := fun i => if hi : (i : ℕ) < (p : ℕ) then
      g ⟨i.1, Nat.lt_of_lt_of_le hi (Nat.lt_succ_iff.mp p.2)⟩
    else if hpeq : (i : ℕ) = (p : ℕ) then w⁻¹
    else w * g ⟨i.1 - 1, by omega⟩ * w⁻¹
private noncomputable def c4 (k : Type) [CommRing k] {G : Type} [Group G] (w : G)
    (n : ℕ) : ((Fin n → G) →₀ k) →ₗ[k] ((Fin (n + 1) → G) →₀ k) := lsum k fun g =>
    Finset.univ.sum fun p : Fin (n + 1) => (-1 : k) ^ (p : ℕ) • lsingle (aS w g p)
private lemma dZ {k : Type} [CommRing k] {G : Type} [Group G] (w : G)
    (n : ℕ) (c : (Fin (n + 1) → G) →₀ k) :
    a8 k G (n + 1) (c4 k w (n + 1) c) + c4 k w n (a8 k G n c) =
      a7 k (conj w).toMonoidHom (n + 1) c - c := by
  have fo : ∀ (g : Fin (n + 1) → G) (a : k), a8 k G (n + 1) (c4 k w (n + 1) (single g a)) +
        c4 k w n (a8 k G n (single g a)) = single ((conj w).toMonoidHom ∘ g) a - single g a := by
    intro g a; simp only [c4, lsum_single, lMA, LinearMap.smul_apply,
      lsingle_apply, map_sum, map_smul, cj, map_add, smul_add, sum_add_distrib, smul_sum]
    have fv : (∑ p : Fin (n + 2), (-1 : k) ^ (p : ℕ) •
          single (fun i : Fin (n + 1) => aS w g p i.succ) a) = single ((conj w).toMonoidHom ∘ g) a -
          ∑ q : Fin (n + 1), (-1 : k) ^ (q : ℕ) • single (aS w (fun i => g i.succ) q) a := by
      rw [fSU]; have h0 : (fun i : Fin (n + 1) => aS w g 0 i.succ) = (conj w).toMonoidHom ∘ g := by
        ext i; simp [aS, MulAut.conj_apply]
      have ft : ∀ q : Fin (n + 1), (fun i : Fin (n + 1) => aS w g q.succ i.succ) =
            aS w (fun i => g i.succ) q := by
        intro q; ext i; dsimp only [aS]; rcases lt_trichotomy (i : ℕ) (q : ℕ) with h | h | h
        · rw [dif_pos (by simp; omega), dif_pos h]; rfl
        · rw [dif_neg (by simp; omega), dif_pos (by simp; omega), dif_neg (by omega), dif_pos h]
        · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by omega),
            dif_neg (by omega)]
          exact cAg (fun t => w * g t * w⁻¹) (fEx (by dsimp; omega))
      simp only [val_zero, pow_zero, one_smul, h0, val_succ, ft, sub_eq_add_neg]; congr 1
      rw [← sum_neg_distrib]; refine fSC rfl fun q _ => ?_
      rw [pow_succ (-1 : k), mul_neg_one, neg_smul]
    have fd : ∀ {m : ℕ} (u : Fin (m + 1) → G) (j : Fin (m + 1)) (i : Fin m),
        (i : ℕ) < (j : ℕ) → contractNth j (· * ·) u i = u i.castSucc := fun _ _ _ h => if_pos h
    have fg : ∀ {m : ℕ} (u : Fin (m + 1) → G) (j : Fin (m + 1)) (i : Fin m),
        (i : ℕ) = (j : ℕ) → contractNth j (· * ·) u i = u i.castSucc * u i.succ :=
      fun _ _ _ h => (if_neg (by omega)).trans (if_pos h)
    have fe : ∀ {m : ℕ} (u : Fin (m + 1) → G) (j : Fin (m + 1)) (i : Fin m),
        (j : ℕ) < (i : ℕ) → contractNth j (· * ·) u i = u i.succ :=
      fun _ _ _ h => (if_neg (by omega)).trans (if_neg (by omega))
    have fb : ∀ {m : ℕ} (u : Fin m → G) (p i : Fin (m + 1)) (h : (i : ℕ) < (p : ℕ)),
        aS w u p i = u ⟨i.1, by omega⟩ := fun _ _ _ h => dif_pos h
    have ff : ∀ {m : ℕ} (u : Fin m → G) (p i : Fin (m + 1)), (i : ℕ) = (p : ℕ) →
        aS w u p i = w⁻¹ := fun _ _ _ h => (dif_neg (by omega)).trans (dif_pos h)
    have fc : ∀ {m : ℕ} (u : Fin m → G) (p i : Fin (m + 1)) (h : (p : ℕ) < (i : ℕ)),
        aS w u p i = w * u ⟨i.1 - 1, by omega⟩ * w⁻¹ :=
      fun _ _ _ h => (dif_neg (by omega)).trans (dif_neg (by omega))
    have fm : ∀ q : Fin (n + 1), contractNth q.castSucc (· * ·) (aS w g q.castSucc) =
          contractNth q.castSucc (· * ·) (aS w g q.succ) := by
      intro q; ext i; rcases lt_trichotomy (i : ℕ) (q : ℕ) with h | h | h
      · rw [fd _ _ _ (by simp; omega), fd _ _ _ (by simp; omega),
          fb _ _ _ (by simp; omega), fb _ _ _ (by simp; omega)]
      · rw [fg _ _ _ (by simp; omega), fg _ _ _ (by simp; omega),
          ff _ _ _ (by simp; omega), fc _ _ _ (by simp; omega),
          fb _ _ _ (by simp; omega), ff _ _ _ (by simp; omega)]
        rw [← mul_assoc, inv_mul_cancel_left]; rfl
      · rw [fe _ _ _ (by simp; omega), fe _ _ _ (by simp; omega),
          fc _ _ _ (by simp; omega), fc _ _ _ (by simp; omega)]
    have fu : contractNth (last (n + 1)) (· * ·) (aS w g (last (n + 1))) = g := by
      ext i; rw [fd _ _ _ (by simp [val_last]; omega), fb _ _ _ (by simp [val_last]; omega)]; rfl
    have fp : ∀ (j q : Fin (n + 1)), (j : ℕ) < (q : ℕ) →
        contractNth j.castSucc (· * ·) (aS w g q.succ) = aS w (contractNth j (· * ·) g) q := by
      intro j q hjq; ext i; rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
      · rw [fd _ _ _ (by simp; omega), fb _ _ _ (by simp; omega),
          fb _ _ _ (by omega), fd _ _ _ (by dsimp; omega)]; rfl
      · rw [fg _ _ _ (by simp; omega), fb _ _ _ (by simp; omega),
          fb _ _ _ (by simp; omega), fb _ _ _ (by omega), fg _ _ _ (by dsimp; omega)]
        rfl
      · rw [fe _ _ _ (by simp; omega)]
        rcases lt_trichotomy (i : ℕ) (q : ℕ) with hiq | hiq | hiq
        · rw [fb _ _ _ (by simp; omega), fb _ _ _ hiq, fe _ _ _ (by dsimp; omega)]; rfl
        · rw [ff _ _ _ (by simp; omega), ff _ _ _ hiq]
        · rw [fc _ _ _ (by simp; omega), fc _ _ _ hiq, fe _ _ _ (by dsimp; omega)]
          exact cAg (fun t => w * g t * w⁻¹) (fEx (by dsimp [val_succ]; omega))
    have fq : ∀ (j q : Fin (n + 1)), (q : ℕ) ≤ (j : ℕ) →
        contractNth j.succ (· * ·) (aS w g q.castSucc) = aS w (contractNth j (· * ·) g) q := by
      intro j q hqj; ext i; rcases lt_trichotomy (i : ℕ) (q : ℕ) with hiq | hiq | hiq
      · rw [fd _ _ _ (by simp; omega), fb _ _ _ (by simp; omega),
          fb _ _ _ hiq, fd _ _ _ (by dsimp; omega)]; rfl
      · rw [fd _ _ _ (by simp; omega), ff _ _ _ (by simp; omega), ff _ _ _ hiq]
      · rw [fc _ _ _ hiq]; rcases lt_trichotomy (i : ℕ) ((j : ℕ) + 1) with hij | hij | hij
        · rw [fd _ _ _ (by simp; omega), fc _ _ _ (by simp; omega), fd _ _ _ (by dsimp; omega)]; rfl
        · rw [fg _ _ _ (by simp; omega), fc _ _ _ (by simp; omega),
            fc _ _ _ (by simp; omega), fg _ _ _ (by dsimp; omega)]
          have fA : g ⟨i.castSucc.1 - 1, by omega⟩ = g (⟨i.1 - 1, by omega⟩ : Fin n).castSucc := rfl
          have fz : g ⟨i.succ.1 - 1, by simp; omega⟩ = g (⟨i.1 - 1, by omega⟩ : Fin n).succ :=
            cAg g (fEx (by dsimp; omega))
          rw [fA, fz]; group
        · rw [fe _ _ _ (by simp; omega), fc _ _ _ (by simp; omega), fe _ _ _ (by dsimp; omega)]
          exact cAg (fun t => w * g t * w⁻¹) (fEx (by dsimp [val_succ]; omega))
    let fa : Fin (n + 2) → Fin (n + 2) → ((Fin (n + 1) → G) →₀ k) := fun p j =>
      (-1 : k) ^ (p : ℕ) • ((-1 : k) ^ ((j : ℕ) + 1) • single (contractNth j (· * ·) (aS w g p)) a)
    have fr : (∑ p : Fin (n + 2), ∑ j : Fin (n + 2), fa p j) = -single g a -
          ∑ j : Fin (n + 1), ∑ q : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) • ((-1 : k) ^ (q : ℕ) •
              single (aS w (contractNth j (· * ·) g) q) a) := by
      have fw : ∀ p j : Fin (n + 2),
          (j = p) ∨ ((j : ℕ) + 1 = (p : ℕ)) ∨ ((j : ℕ) + 1 < (p : ℕ)) ∨ ((p : ℕ) < (j : ℕ)) := by
        intro p j; by_cases h1 : j = p
        · exact Or.inl h1
        · have hne : (j : ℕ) ≠ (p : ℕ) := fun h => h1 (fEx h)
          omega
      have fi : (∑ p : Fin (n + 2), fa p p) +
          (∑ q : Fin (n + 1), fa q.succ q.castSucc) = -single g a := by
        rw [Fin.sum_univ_castSucc (f := fun p : Fin (n + 2) => fa p p),
          add_comm _ (fa (last (n + 1)) (last (n + 1))), add_assoc, ← sum_add_distrib]
        have fs : (∑ q : Fin (n + 1), (fa q.castSucc q.castSucc + fa q.succ q.castSucc)) = 0 := by
          refine sum_eq_zero fun q _ => ?_
          dsimp [fa]; rw [fm q, smul_smul, smul_smul, ← pow_add, ← pow_add,
            show (q : ℕ) + 1 + ((q : ℕ) + 1) = ((q : ℕ) + ((q : ℕ) + 1)) + 1 by omega,
            pow_succ (-1 : k), mul_neg_one, neg_smul, add_neg_cancel]
        rw [fs, add_zero]; dsimp [fa]
        rw [fu, smul_smul, ← pow_add, show (n + 1) + (n + 1 + 1) = 2 * (n + 1) + 1 by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_smul]
      have fj : (∑ j : Fin (n + 1), ∑ q : Fin (n + 1),
            if (j : ℕ) < (q : ℕ) then fa q.succ j.castSucc
            else fa q.castSucc j.succ) = -(∑ j : Fin (n + 1), ∑ q : Fin (n + 1),
            (-1 : k) ^ ((j : ℕ) + 1) • ((-1 : k) ^ (q : ℕ) •
              single (aS w (contractNth j (· * ·) g) q) a)) := by
        rw [← sum_neg_distrib]; refine fSC rfl fun j _ => ?_
        rw [← sum_neg_distrib]; refine fSC rfl fun q _ => ?_
        by_cases hjq : (j : ℕ) < (q : ℕ)
        · simp only [hjq, ↓reduceIte, fa, fp j q hjq, smul_smul, ← pow_add, val_succ, val_castSucc]
          rw [show (q : ℕ) + 1 + ((j : ℕ) + 1) = ((j : ℕ) + 1 + (q : ℕ)) + 1 by omega,
            pow_succ (-1 : k), mul_neg_one, neg_smul]
        · have hqj : (q : ℕ) ≤ (j : ℕ) := not_lt.mp hjq
          simp only [hjq, ↓reduceIte, fa, fq j q hqj, smul_smul, ← pow_add, val_succ, val_castSucc]
          rw [show (q : ℕ) + ((j : ℕ) + 1 + 1) = ((j : ℕ) + 1 + (q : ℕ)) + 1 by omega,
            pow_succ (-1 : k), mul_neg_one, neg_smul]
      have fh : (∑ p : Fin (n + 2), ∑ j : Fin (n + 2), fa p j) =
          ((∑ p : Fin (n + 2), fa p p) + (∑ q : Fin (n + 1), fa q.succ q.castSucc)) +
          (∑ j : Fin (n + 1), ∑ q : Fin (n + 1), if (j : ℕ) < (q : ℕ) then fa q.succ j.castSucc
            else fa q.castSucc j.succ) := by
        have h1 : (∑ p : Fin (n + 2), ∑ j : Fin (n + 2), fa p j) = (∑ p : Fin (n + 2), fa p p) +
              (∑ p : Fin (n + 2), ∑ j : Fin (n + 2), if j = p then 0 else fa p j) := by
          rw [← sum_add_distrib]; refine fSC rfl fun p _ => ?_
          have hp : fa p p = ∑ j : Fin (n + 2), if j = p then fa p j else 0 := by simp
          rw [hp, ← sum_add_distrib]; refine fSC rfl fun j _ => by by_cases h : j = p <;> simp [h]
        rw [h1, add_assoc]; congr 1
        have h2 : (∑ q : Fin (n + 1), fa q.succ q.castSucc) + (∑ j : Fin (n + 1), ∑ q : Fin (n + 1),
              if (j : ℕ) < (q : ℕ) then fa q.succ j.castSucc
              else fa q.castSucc j.succ) = (∑ j : Fin (n + 1), ∑ q : Fin (n + 1),
              if (j : ℕ) ≤ (q : ℕ) then fa q.succ j.castSucc else 0) +
            (∑ j : Fin (n + 1), ∑ q : Fin (n + 1),
              if (q : ℕ) ≤ (j : ℕ) then fa q.castSucc j.succ else 0) := by
          have hl : ∀ j : Fin (n + 1), fa j.succ j.castSucc + (∑ q : Fin (n + 1),
                  if (j : ℕ) < (q : ℕ) then fa q.succ j.castSucc
                  else fa q.castSucc j.succ) =
              (∑ q : Fin (n + 1), if (j : ℕ) ≤ (q : ℕ) then fa q.succ j.castSucc else 0) +
              (∑ q : Fin (n + 1), if (q : ℕ) ≤ (j : ℕ) then fa q.castSucc j.succ else 0) := by
            intro j
            have fy : fa j.succ j.castSucc =
                ∑ q : Fin (n + 1), if q = j then fa q.succ j.castSucc else 0 := by simp
            rw [fy, ← sum_add_distrib, ← sum_add_distrib]; refine fSC rfl fun q _ => ?_
            by_cases heq : q = j
            · subst heq; simp
            · have hne : (q : ℕ) ≠ (j : ℕ) := fun h => heq (fEx h)
              by_cases hjq : (j : ℕ) < (q : ℕ)
              · have h1 : (j : ℕ) ≤ (q : ℕ) := le_of_lt hjq
                have h2 : ¬ (q : ℕ) ≤ (j : ℕ) := not_le.mpr hjq; simp [heq, hjq, h1, h2]
              · have h1 : ¬ (j : ℕ) ≤ (q : ℕ) := by omega
                have h2 : (q : ℕ) ≤ (j : ℕ) := by omega
                simp [heq, hjq, h1, h2]
          rw [← sum_add_distrib, ← sum_add_distrib]; exact fSC rfl fun j _ => hl j
        rw [h2]
        have fk : (∑ p : Fin (n + 2), ∑ j : Fin (n + 2), if (j : ℕ) < (p : ℕ) then fa p j else 0) =
            ∑ j : Fin (n + 1), ∑ q : Fin (n + 1),
              if (j : ℕ) ≤ (q : ℕ) then fa q.succ j.castSucc else 0 := by
          rw [Finset.sum_comm, Fin.sum_univ_castSucc]
          have hlast0 : (∑ p : Fin (n + 2),
              if (last (n + 1) : ℕ) < (p : ℕ) then fa p (last (n + 1)) else 0) = 0 :=
            sum_eq_zero fun p _ => if_neg (by simp [val_last]; omega)
          rw [hlast0, add_zero]; refine fSC rfl fun j _ => ?_
          rw [fSU]
          have hzero0 : (if (j.castSucc : ℕ) < (0 : Fin (n + 2)).1 then
              fa 0 j.castSucc else 0) = 0 := if_neg (Nat.not_lt_zero _)
          rw [hzero0, zero_add]; refine fSC rfl fun q _ => ?_
          simp only [val_castSucc, val_succ, Nat.lt_succ_iff]
        have fl : (∑ p : Fin (n + 2), ∑ j : Fin (n + 2), if (p : ℕ) < (j : ℕ) then fa p j else 0) =
            ∑ j : Fin (n + 1), ∑ q : Fin (n + 1),
              if (q : ℕ) ≤ (j : ℕ) then fa q.castSucc j.succ else 0 := by
          rw [Finset.sum_comm, fSU]
          have hzero0 : (∑ p : Fin (n + 2),
              if (p : ℕ) < (0 : Fin (n + 2)).1 then fa p 0 else 0) = 0 :=
            sum_eq_zero fun p _ => if_neg (Nat.not_lt_zero _)
          rw [hzero0, zero_add]; refine fSC rfl fun j _ => ?_
          rw [Fin.sum_univ_castSucc]
          have hlast0 : (if (last (n + 1) : ℕ) < (j.succ : ℕ) then
              fa (last (n + 1)) j.succ else 0) = 0 := if_neg (by simp [val_last, val_succ]; omega)
          rw [hlast0, add_zero]; refine fSC rfl fun q _ => ?_
          simp only [val_castSucc, val_succ, Nat.lt_succ_iff]
        rw [← fk, ← fl, ← sum_add_distrib]; refine fSC rfl fun p _ => ?_
        rw [← sum_add_distrib]; refine fSC rfl fun j _ => ?_
        by_cases heq : j = p
        · subst heq; simp
        · have hne : (j : ℕ) ≠ (p : ℕ) := fun h => heq (fEx h)
          rcases lt_or_gt_of_ne hne with hlt | fx
          · simp [heq, hlt, not_lt.mpr (le_of_lt hlt)]
          · simp [heq, fx, not_lt.mpr (le_of_lt fx)]
      rw [fh, fi, fj, sub_eq_add_neg]
    rw [fv]; change (single ((conj w).toMonoidHom ∘ g) a - _) +
      (∑ p : Fin (n + 2), ∑ j : Fin (n + 2), fa p j) + _ = _
    rw [fr]; abel
  induction c using fIL with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add] at hu hv ⊢
    calc
      _ = (a8 k G (n + 1) (c4 k w (n + 1) u) + c4 k w n (a8 k G n u)) +
          (a8 k G (n + 1) (c4 k w (n + 1) v) + c4 k w n (a8 k G n v)) := by abel
      _ = _ := by rw [hu, hv]; abel
  | single g a => rw [bZ]; exact fo g a
private lemma ci (k : Type) [CommRing k] {G : Type} [Group G]
    (w : G) (n : ℕ) :
    gHm (A := a0 k G) (B := a0 k G) (conj w).toMonoidHom (𝟙 _) n = 𝟙 _ := by
  ext u; obtain ⟨c, hc, rfl⟩ := ae n u; rw [ad]; change _ = a6 n c hc; rcases n with _ | m
  · have heq : a7 k (conj w).toMonoidHom 0 c = c :=
      congr_fun ((lhom_ext' fun g => ext_ring (by
        change a7 k _ 0 (single g 1) = single g 1; rw [bZ, sEl ((conj w).toMonoidHom ∘ g) g]))
        : a7 k (conj w).toMonoidHom 0 = lmI) c
    simp_rw [heq]
  · have fa : A1 k G (m + 1) (a7 k (conj w).toMonoidHom (m + 1) c - c) := by
      change a8 k G m _ = 0; rw [map_sub, aI, show a8 k G m c = 0 from hc, map_zero, sub_zero]
    rw [← sub_eq_zero, ← ao (m + 1) _ c (af _ hc) hc fa, a5]; refine ⟨c4 k w (m + 1) c, ?_⟩
    have h := dZ w m c; rw [show a8 k G m c = 0 from hc, map_zero, add_zero] at h; exact h
private lemma bT (k : Type) [CommRing k] {G : Type} [Group G]
    (a b : G →* G)
    (ff : ∀ F : Finset G, ∃ w : G, ∀ g ∈ F, w * a g * w⁻¹ = b g) (n : ℕ)
    (u : gHo (a0 k G) (n + 1)) :
    gHm (A := a0 k G) (B := a0 k G) b (𝟙 _) (n + 1) u =
      gHm (A := a0 k G) (B := a0 k G) a (𝟙 _) (n + 1) u := by
  classical
  obtain ⟨c, hc, rfl⟩ := ae (n + 1) u
  let F : Finset G := c.support.biUnion fun g => Finset.univ.image g
  obtain ⟨w, hw⟩ := ff F
  have fg : a7 k b (n + 1) c = a7 k ((conj w).toMonoidHom.comp a) (n + 1) c := by
    have fb : ∀ g ∈ c.support, b ∘ g = ((conj w).toMonoidHom.comp a) ∘ g := by
      intro g hg; ext i
      have fd : g i ∈ F := Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩
      simpa [MulAut.conj_apply] using (hw (g i) fd).symm
    rw [a7, a7, lmapDomain_apply, lmapDomain_apply, mapDomain, mapDomain]
    refine fSC rfl fun g hg => by dsimp only; rw [fb g hg]
  have fe : ∀ {A B C : Type} [Group A] [Group B] [Group C] (f : A →* B) (g : B →* C)
      (r : ℕ) (x : (Fin r → A) →₀ k),
      a7 k (g.comp f) r x = a7 k g r (a7 k f r x) := fun f g _ x => by
    rw [a7, a7, a7, lmapDomain_apply, lmapDomain_apply, lmapDomain_apply, ← mapDomain_comp]; rfl
  have fc : gHm (A := a0 k G) (B := a0 k G) ((conj w).toMonoidHom.comp a) (𝟙 _) (n + 1) =
      gHm (A := a0 k G) (B := a0 k G) a (𝟙 _) (n + 1) ≫ gHm (A := a0 k G) (B := a0 k G)
          (conj w).toMonoidHom (𝟙 _) (n + 1) := by
    ext v; obtain ⟨x, hx, rfl⟩ := ae (n + 1) v; change gHm _ _ _ _ = gHm _ _ _ (gHm _ _ _ _)
    rw [ad, ad, ad]; simp_rw [fe]
  rw [ad]
  have fa : a6 (n + 1) (a7 k b (n + 1) c) (af b hc) =
      a6 (n + 1) (a7 k ((conj w).toMonoidHom.comp a) (n + 1) c) (af _ hc) := by
    simp_rw [fg]
  rw [fa, ← ad, fc, ci, Category.comp_id]
private lemma aT (k : Type) [CommRing k] {A B C : Type} [Group A] [Group B] [Group C]
    (f : A →* B) (g : B →* C) (n : ℕ) :
    gHm (A := a0 k A) (B := a0 k C) (g.comp f) (𝟙 _) n = gHm (A := a0 k A) (B := a0 k B) f (𝟙 _) n ≫
        gHm (A := a0 k B) (B := a0 k C) g (𝟙 _) n := by
  ext u; obtain ⟨c, hc, rfl⟩ := ae n u; change gHm _ _ _ _ = gHm _ _ _ (gHm _ _ _ _)
  rw [ad, ad, ad]; have fa : a7 k (g.comp f) n c = a7 k g n (a7 k f n c) := by
    rw [a7, a7, a7, lmapDomain_apply, lmapDomain_apply, lmapDomain_apply, ← mapDomain_comp]; rfl
  simp_rw [fa]
private lemma cm (k : Type) [CommRing k] (n : ℕ) :
    IsZero (gHo (a0 k PUnit) (n + 1)) := aN (by simp) n
private lemma eg (k : Type) [CommRing k] {A B : Type} [Group A] [Group B]
    (n : ℕ) (u : gHo (a0 k A) (n + 1)) :
    gHm (A := a0 k A) (B := a0 k B) (1 : A →* B) (𝟙 _) (n + 1) u = 0 := by
  have hf : (1 : A →* B) = (1 : PUnit →* B).comp (1 : A →* PUnit) := rfl; rw [hf, aT]
  let a := gHm (A := a0 k PUnit) (B := a0 k B) 1 (𝟙 _) (n + 1)
  change a (gHm (A := a0 k A) (B := a0 k PUnit) 1 (𝟙 _) (n + 1) u) = 0
  have h0 : gHm (A := a0 k A) (B := a0 k PUnit) 1 (𝟙 _) (n + 1) u = 0 := lcf (
      ((Limits.IsZero.iff_id_eq_zero _).mp (cm k n))) _
  rw [h0]; exact a.hom.map_zero
private lemma bD {k G : Type} [CommRing k] [Group G] {n : ℕ}
    (hz : IsZero (gHo (a0 k G) n))
    (u : gHo (a0 k G) n) : u = 0 := lcf (((Limits.IsZero.iff_id_eq_zero _).mp hz)) u
private abbrev A3 (k G : Type) [CommRing k] := fun n : ℕ => (Fin (n + 1) → G) →₀ k
private def ai {a : Type} {n : ℕ} (j : Fin (n + 2)) (u : Fin (n + 2) → a) :
    Fin (n + 1) → a := fun i => u (j.succAbove i)
private noncomputable def aG (k G : Type) [CommRing k] (n : ℕ) :
    A3 k G (n + 1) →ₗ[k] A3 k G n := lsum k fun u => Finset.univ.sum fun j : Fin (n + 2) =>
      (-1 : k) ^ (j : ℕ) • lsingle (ai j u)
private noncomputable def bE (k G : Type) [CommRing k] :
    A3 k G 0 →ₗ[k] k := lsum k fun _ => lmI
private lemma cb {k G : Type} [CommRing k] (n : ℕ) (u : Fin (n + 2) → G) (a : k) :
    aG k G n (single u a) = ∑ j : Fin (n + 2), (-1 : k) ^ (j : ℕ) • single (ai j u) a := by
  simp [aG]
private lemma e4 (k G : Type) [CommRing k] (x : A3 k G 1) :
    bE k G (aG k G 0 x) = 0 := by
  induction x using fIL with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single u a =>
    rw [cb, Fin.sum_univ_two]
    simp only [val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul, map_add,
      map_neg, bE, lsum_single, LinearMap.id_apply, add_neg_cancel]
private lemma dC (k G : Type) [CommRing k] (n : ℕ) (x : A3 k G (n + 2)) :
    aG k G n (aG k G (n + 1) x) = 0 := by
  induction x using fIL with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single u a =>
    simp only [cb, map_sum, map_smul, smul_sum, smul_smul, ← pow_add]
    let t : Fin (n + 3) → Fin (n + 2) → A3 k G n := fun j i =>
      (-1 : k) ^ ((j : ℕ) + (i : ℕ)) • single (ai i (ai j u)) a
    change (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), t j i) = 0
    have fa : ∀ (p q : Fin (n + 2)), (p : ℕ) ≤ (q : ℕ) →
        ai p (ai q.succ u) = ai q (ai p.castSucc u) := by
      intro p q hpq; ext r; dsimp [ai, Fin.succAbove]; by_cases h1 : r.castSucc < p
      · have h2 : r.castSucc.castSucc < q.succ := by
          simp only [lt_def, val_castSucc, val_succ] at h1 ⊢; omega
        have h3 : r.castSucc < q := by simp only [lt_def, val_castSucc] at h1 ⊢; omega
        have h4 : r.castSucc.castSucc < p.castSucc := by
          simp only [lt_def, val_castSucc] at h1 ⊢; omega
        rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4]
      · have h4 : ¬ r.castSucc.castSucc < p.castSucc := by
          simp only [lt_def, val_castSucc] at h1 ⊢; omega
        by_cases h3 : r.castSucc < q
        · have h2 : r.succ.castSucc < q.succ := by
            simp only [lt_def, val_castSucc, val_succ] at h3 ⊢; omega
          rw [if_neg h1, if_pos h2, if_pos h3, if_neg h4]; exact cAg u (fEx (by simp))
        · have h2 : ¬ r.succ.castSucc < q.succ := by
            simp only [lt_def, val_castSucc, val_succ] at h3 ⊢; omega
          have fe : ¬ r.succ.castSucc < p.castSucc := by
            simp only [lt_def, val_castSucc, val_succ] at h1 ⊢; omega
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg fe]
    have fc : (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), if (i : ℕ) < (j : ℕ) then t j i else 0) =
        ∑ q : Fin (n + 2), ∑ p : Fin (n + 2), if (p : ℕ) ≤ (q : ℕ) then t q.succ p else 0 := by
      rw [fSU]
      have h0 : (∑ i : Fin (n + 2), if (i : ℕ) < (0 : Fin (n + 3)).1 then t 0 i else 0) = 0 :=
        sum_eq_zero fun i _ => if_neg (Nat.not_lt_zero _)
      rw [h0, zero_add]; refine fSC rfl fun q _ => fSC rfl fun p _ => ?_
      simp only [val_succ, Nat.lt_succ_iff]
    have fd : (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), if (j : ℕ) ≤ (i : ℕ) then t j i else 0) =
        ∑ p : Fin (n + 2), ∑ q : Fin (n + 2), if (p : ℕ) ≤ (q : ℕ) then t p.castSucc q else 0 := by
      rw [Fin.sum_univ_castSucc]
      have hl : (∑ i : Fin (n + 2),
          if (last (n + 2) : ℕ) ≤ (i : ℕ) then t (last (n + 2)) i else 0) = 0 :=
        sum_eq_zero fun i _ => if_neg (not_le.mpr i.2)
      rw [hl, add_zero]; refine fSC rfl fun p _ => fSC rfl fun q _ => ?_
      simp only [val_castSucc]
    have fb : (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), t j i) =
        (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), if (i : ℕ) < (j : ℕ) then t j i else 0) +
        (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), if (j : ℕ) ≤ (i : ℕ) then t j i else 0) := by
      rw [← sum_add_distrib]; refine fSC rfl fun j _ => ?_
      rw [← sum_add_distrib]; refine fSC rfl fun i _ => ?_
      by_cases h : (i : ℕ) < (j : ℕ)
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    rw [fb, fc, fd, Finset.sum_comm (f := fun (p q : Fin (n + 2)) =>
        if (p : ℕ) ≤ (q : ℕ) then t p.castSucc q else 0), ← sum_add_distrib]
    refine sum_eq_zero fun q _ => ?_
    rw [← sum_add_distrib]; refine sum_eq_zero fun p _ => ?_
    by_cases hpq : (p : ℕ) ≤ (q : ℕ)
    · simp only [hpq, ↓reduceIte, t, fa p q hpq, val_succ, val_castSucc]
      rw [show (q : ℕ) + 1 + (p : ℕ) = ((p : ℕ) + (q : ℕ)) + 1 by omega,
        pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
    · simp [hpq]
private noncomputable def d4 (k G : Type) [CommRing k] [One G] (n : ℕ) :
    A3 k G n →ₗ[k] A3 k G (n + 1) := lsum k fun u => lsingle (fCs 1 u)
private lemma cR {k G : Type} [CommRing k] [One G] (x : A3 k G 0) :
    aG k G 0 (d4 k G 0 x) + single (fun _ => 1) (bE k G x) = x := by
  induction x using fIL with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, single_add] at ha hb ⊢
    calc
      _ = (aG k G 0 (d4 k G 0 a) + single (fun _ => 1) (bE k G a)) +
          (aG k G 0 (d4 k G 0 b) + single (fun _ => 1) (bE k G b)) := by abel
      _ = _ := by rw [ha, hb]
  | single u a =>
    simp only [d4, bE, lsum_single, lsingle_apply, LinearMap.id_apply]; rw [cb, Fin.sum_univ_two]
    have h0 : ai 0 (fCs (1 : G) u) = u := by ext i; simp [ai]
    have h1 : ai 1 (fCs (1 : G) u) = fun _ : Fin 1 => (1 : G) := by ext i; rw [Fin.eq_zero i]; rfl
    simp only [val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul, h0, h1]; abel
private lemma c8 {k G : Type} [CommRing k] [One G] (n : ℕ)
    (x : A3 k G (n + 1)) :
    aG k G (n + 1) (d4 k G (n + 1) x) + d4 k G n (aG k G n x) = x := by
  induction x using fIL with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add] at ha hb ⊢
    calc
      _ = (aG k G (n + 1) (d4 k G (n + 1) a) + d4 k G n (aG k G n a)) +
          (aG k G (n + 1) (d4 k G (n + 1) b) + d4 k G n (aG k G n b)) := by abel
      _ = _ := by rw [ha, hb]
  | single u a =>
    simp only [d4, lsum_single, lsingle_apply, cb, map_sum, map_smul]; rw [fSU]
    have h0 : ai 0 (fCs (1 : G) u) = u := by ext i; simp [ai]
    have hs : ∀ j : Fin (n + 2), ai j.succ (fCs (1 : G) u) = fCs (1 : G) (ai j u) := by
      intro j; ext i; refine Fin.cases rfl (fun r => ?_) i
      change fCs (α := fun _ => G) (1 : G) u (j.succ.succAbove r.succ) = u (j.succAbove r)
      simp only [Fin.succAbove]; by_cases h : r.castSucc < j
      · have hs : r.succ.castSucc < j.succ := by
          simp only [lt_def, val_castSucc, val_succ] at h ⊢; omega
        rw [if_pos hs, if_pos h]; rfl
      · have hs : ¬ r.succ.castSucc < j.succ := by
          simp only [lt_def, val_castSucc, val_succ] at h ⊢; omega
        rw [if_neg hs, if_neg h]; rfl
    simp only [val_zero, pow_zero, one_smul, h0, val_succ, hs, pow_succ, mul_neg_one,
      neg_smul, sum_neg_distrib]
    abel
private def ag {N E : Type} [Group N] [Group E] (a : N →* E) (n : ℕ) :
    Setoid (Fin (n + 1) → E) where
  r u v := ∃ x : N, ∀ i, a x * u i = v i
  iseqv := ⟨fun u => ⟨1, fun i => by simp⟩,
     fun ⟨x, hx⟩ => ⟨x⁻¹, fun i => by rw [← hx i, ← mul_assoc, ← map_mul, inv_mul_cancel,
       map_one, one_mul]⟩,
     fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨y * x, fun i => by rw [map_mul, mul_assoc, hx i, hy i]⟩⟩
private abbrev Ae {N E : Type} [Group N] [Group E] (a : N →* E) (n : ℕ) : Type := Quotient (ag a n)
private abbrev A2 (k : Type) [CommRing k] {N E : Type} [Group N] [Group E]
    (a : N →* E) (n : ℕ) : Type := Ae a n →₀ k
private noncomputable def aD (k : Type) [CommRing k] {N E : Type} [Group N] [Group E]
    (a : N →* E) (n : ℕ) : A2 k a (n + 1) →ₗ[k] A2 k a n := lsum k fun q =>
    Finset.univ.sum fun j : Fin (n + 2) => (-1 : k) ^ (j : ℕ) • lsingle
        (qMp (s₁ := ag a (n + 1)) (s₂ := ag a n) (ai j) (fun _ _ ⟨x, hx⟩ => ⟨x, fun _ => hx _⟩) q)
private noncomputable def bo (k : Type) [CommRing k] {N E : Type} [Group N] [Group E]
    (a : N →* E) : A2 k a 0 →ₗ[k] k := lsum k fun _ => lmI
private noncomputable def cx (k : Type) [CommRing k] {N E : Type} [Group N] [Group E]
    (a : N →* E) (n : ℕ) : A3 k E n →ₗ[k] A2 k a n := lmapDomain k k (qMk (ag a n))
private lemma dm (k : Type) [CommRing k] {N E : Type} [Group N] [Group E]
    (c : N →* E) (n : ℕ) (x : A3 k E (n + 1)) :
    aD k c n (cx k c (n + 1) x) = cx k c n (aG k E n x) := by
  induction x using fIL with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single u a => simp [cx, aD, cb, -Finsupp.single_mul]
private lemma ed (k : Type) [CommRing k] {N E : Type} [Group N] [Group E]
    (c : N →* E) (n : ℕ) (x : A2 k c (n + 2)) :
    aD k c n (aD k c (n + 1) x) = 0 := by
  induction x using fIL with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single q a =>
    refine inductionOn q fun u => ?_
    have hq : single (qMk (ag c (n + 2)) u) a = cx k c (n + 2) (single u a) := by simp [cx]
    rw [hq, dm, dm, dC, map_zero]
private lemma eV (k : Type) [CommRing k] {N E : Type} [Group N] [Group E]
    (c : N →* E) (x : A2 k c 1) :
    bo k c (aD k c 0 x) = 0 := by
  induction x using fIL with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single q a =>
    refine inductionOn q fun u => ?_
    have hq : single (qMk (ag c 1) u) a = cx k c 1 (single u a) := by simp [cx]
    rw [hq, dm]; have h : ∀ z, bo k c (cx k c 0 z) = bE k E z := by
      intro z
      induction z using fIL with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single v b => simp [cx, bo, bE]
    rw [h, e4]
private def b4 (G : Type) [Group G] (n : ℕ) :
    Ae (mId G) n ≃ (Fin n → G) where
  toFun := Quotient.lift (fun u (i : Fin n) => (u i.castSucc)⁻¹ * u i.succ) fun u v ⟨x, hx⟩ => by
      ext i; rw [← hx i.castSucc, ← hx i.succ]; group
  invFun g := qMk _ (fun i : Fin (n + 1) =>
    (ofFn fun j : Fin n => if (j : ℕ) < (i : ℕ) then g j else 1).prod)
  left_inv q := inductionOn q fun u => qSd <| by
    refine ⟨u 0, fun i => ?_⟩
    dsimp only [MonoidHom.id_apply]
    induction i using Fin.induction with
    | zero =>
      have h1 : (ofFn fun j : Fin n => if (j : ℕ) < 0 then (u j.castSucc)⁻¹ * u j.succ else 1) =
          List.replicate n (1 : G) := by
        apply List.ext_getElem (by simp); intro m hm1 hm2; simp
      change u 0 * (ofFn fun j : Fin n =>
        if (j : ℕ) < 0 then (u j.castSucc)⁻¹ * u j.succ else 1).prod = u 0
      rw [h1, List.prod_replicate, one_pow, mul_one]
    | succ r ih =>
      have fd : ∀ (a b : Fin n → G) (hr : ∀ j : Fin n,
          b j = if j = r then a j * ((u r.castSucc)⁻¹ * u r.succ) else a j)
          (hafter : ∀ j : Fin n, (r : ℕ) < (j : ℕ) → a j = 1),
          (ofFn b).prod = (ofFn a).prod * ((u r.castSucc)⁻¹ * u r.succ) := by
        intro a b hr hafter; have hsplit1 := List.take_append_drop (r : ℕ) (ofFn a)
        have hsplit2 := List.take_append_drop (r : ℕ) (ofFn b)
        rw [← hsplit1, ← hsplit2, List.prod_append, List.prod_append]
        have htake : (ofFn b).take (r : ℕ) = (ofFn a).take (r : ℕ) := by
          apply List.ext_getElem (by simp); intro m hm1 hm2
          have hmr : m < (r : ℕ) := by simp at hm1; omega
          have hne : (⟨m, by omega⟩ : Fin n) ≠ r := by
            intro h; rw [Fin.ext_iff] at h; dsimp at h; omega
          simp [hr, hne]
        have fc : ((ofFn a).drop (r : ℕ)).prod = a r := by
          have hd : (ofFn a).drop (r : ℕ) = a r :: List.replicate (n - ((r : ℕ) + 1)) 1 := by
            apply List.ext_getElem (by simp; omega)
            intro m hm1 hm2; rcases m with _ | m
            · simp
            · simp [hafter ⟨(r : ℕ) + (m + 1), by simp at hm1; omega⟩ (by dsimp; omega)]
          simp [hd]
        have fb : ((ofFn b).drop (r : ℕ)).prod = a r * ((u r.castSucc)⁻¹ * u r.succ) := by
          have hd : (ofFn b).drop (r : ℕ) = (a r * ((u r.castSucc)⁻¹ * u r.succ)) ::
                List.replicate (n - ((r : ℕ) + 1)) 1 := by
            apply List.ext_getElem (by simp; omega)
            intro m hm1 hm2; rcases m with _ | m
            · simp [hr]
            · have hne : (⟨(r : ℕ) + (m + 1), by simp at hm1; omega⟩ : Fin n) ≠ r := by
                intro h; rw [Fin.ext_iff] at h; dsimp at h; omega
              rw [List.getElem_drop, List.getElem_ofFn, hr, if_neg hne,
                hafter ⟨(r : ℕ) + (m + 1), by simp at hm1; omega⟩ (by dsimp; omega)]; simp
          simp [hd]
        rw [htake, fc, fb, mul_assoc]
      change u 0 * (ofFn fun j : Fin n =>
        if (j : ℕ) < (r : ℕ) + 1 then (u j.castSucc)⁻¹ * u j.succ else 1).prod = u r.succ
      rw [fd (fun j => if (j : ℕ) < (r : ℕ) then (u j.castSucc)⁻¹ * u j.succ else 1)
        (fun j => if (j : ℕ) < (r : ℕ) + 1 then (u j.castSucc)⁻¹ * u j.succ else 1)
        (fun j => by
          by_cases hj : j = r
          · subst hj; simp
          · have hne : (j : ℕ) ≠ (r : ℕ) := fun h => hj (fEx h)
            by_cases hlt : (j : ℕ) < (r : ℕ)
            · have hlt' : (j : ℕ) < (r : ℕ) + 1 := by omega
              simp [hj, hlt, hlt']
            · have hlt' : ¬ (j : ℕ) < (r : ℕ) + 1 := by omega
              simp [hj, hlt, hlt'])
        (fun j hj => if_neg (not_lt.mpr (le_of_lt hj))), ← mul_assoc]
      have fe : u 0 * (ofFn fun j : Fin n =>
          if (j : ℕ) < (r : ℕ) then (u j.castSucc)⁻¹ * u j.succ else 1).prod = u r.castSucc := ih
      rw [fe, mul_inv_cancel_left]
  right_inv g := by
    ext r; dsimp only
    let fa : ℕ → G := fun m => (ofFn fun j : Fin n => if (j : ℕ) < m then g j else 1).prod
    change (fa (r : ℕ))⁻¹ * fa ((r : ℕ) + 1) = g r
    suffices hstep : fa ((r : ℕ) + 1) = fa (r : ℕ) * g r by
      rw [hstep, inv_mul_cancel_left]
    have hsplit1 := List.take_append_drop (r : ℕ)
      (ofFn fun j : Fin n => if (j : ℕ) < (r : ℕ) then g j else 1)
    have hsplit2 := List.take_append_drop (r : ℕ)
      (ofFn fun j : Fin n => if (j : ℕ) < (r : ℕ) + 1 then g j else 1)
    dsimp [fa]; rw [← hsplit1, ← hsplit2, List.prod_append, List.prod_append]
    have htake : (ofFn fun j : Fin n => if (j : ℕ) < (r : ℕ) + 1 then g j else 1).take (r : ℕ) =
        (ofFn fun j : Fin n => if (j : ℕ) < (r : ℕ) then g j else 1).take (r : ℕ) := by
      apply List.ext_getElem (by simp); intro m hm1 hm2
      have hmr : m < (r : ℕ) := by simp at hm1; omega
      simp only [List.getElem_take, List.getElem_ofFn]; rw [if_pos (by omega), if_pos (by omega)]
    have fg : (ofFn fun j : Fin n => if (j : ℕ) < (r : ℕ) then g j else 1).drop (r : ℕ) =
        List.replicate (n - (r : ℕ)) (1 : G) := by
      apply List.ext_getElem (by simp); intro m hm1 hm2
      simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_replicate]
      exact if_neg (by omega)
    have ff : (ofFn fun j : Fin n => if (j : ℕ) < (r : ℕ) + 1 then g j else 1).drop
        (r : ℕ) = g r :: List.replicate (n - ((r : ℕ) + 1)) (1 : G) := by
      apply List.ext_getElem (by simp; omega)
      intro m hm1 hm2; rcases m with _ | m
      · simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_cons_zero, add_zero]
        exact if_pos (by omega)
      · simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_cons_succ,
          List.getElem_replicate]
        exact if_neg (by omega)
    rw [htake, fg, ff]; simp
private noncomputable def a9 (k G : Type) [CommRing k] [Group G] (n : ℕ) :
    A2 k (mId G) n ≃ₗ[k] ((Fin n → G) →₀ k) := fDC (b4 G n)
private lemma ap (k G : Type) [CommRing k] [Group G] (n : ℕ)
    (x : A2 k (mId G) (n + 1)) :
    a9 k G n (aD k (mId G) n x) = a8 k G n (a9 k G (n + 1) x) := by
  induction x using fIL with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single q a =>
    refine inductionOn q fun u => ?_
    simp only [a9, domLCongr_single, aD, lsum_single,
      lMA, LinearMap.smul_apply, lsingle_apply, map_sum, map_smul, cj]
    rw [fSU]; simp only [val_zero, pow_zero, one_smul, val_succ]; congr 1
    refine fSC rfl fun j _ => ?_
    congr 2; ext i; dsimp [b4, ai, contractNth, Fin.succAbove]; by_cases h1 : (i : ℕ) < (j : ℕ)
    · have ha : i.castSucc.castSucc < j.succ := by simp only [lt_def, val_castSucc, val_succ]; omega
      have hb : i.castSucc.succ < j.succ := by simp only [lt_def, val_castSucc, val_succ]; omega
      rw [if_pos h1, if_pos ha, if_pos hb]
    · by_cases h2 : (i : ℕ) = (j : ℕ)
      · have ha : i.castSucc.castSucc < j.succ := by
          simp only [lt_def, val_castSucc, val_succ]; omega
        have hb : ¬ i.castSucc.succ < j.succ := by simp only [lt_def, val_castSucc, val_succ]; omega
        have fa : u i.castSucc.succ = u i.succ.castSucc := cAg u (fEx (by simp))
        rw [if_neg h1, if_pos h2, if_pos ha, if_neg hb]; rw [fa]; group
      · have ha : ¬ i.castSucc.castSucc < j.succ := by
          simp only [lt_def, val_castSucc, val_succ]; omega
        have hb : ¬ i.castSucc.succ < j.succ := by simp only [lt_def, val_castSucc, val_succ]; omega
        rw [if_neg h1, if_neg h2, if_neg ha, if_neg hb]
private noncomputable def aO (k : Type) [CommRing k]
    {B D A C : Type} [Group B] [Group D] [Group A] [Group C]
    (b : B →* D) (a : A →* C) (fN : B →* A) (fE : D →* C)
    (fa : ∀ x, fE (b x) = a (fN x)) (n : ℕ) :
    A2 k b n →ₗ[k] A2 k a n := lmapDomain k k <| qMp (fun u i => fE (u i)) fun u v ⟨x, hx⟩ =>
      ⟨fN x, fun i => by rw [← fa, ← map_mul, hx]⟩
private lemma c1 (k : Type) [CommRing k]
    {B D A C : Type} [Group B] [Group D] [Group A] [Group C]
    (c : B →* D) (d : A →* C) (fN : B →* A) (fE : D →* C)
    (fa : ∀ x, fE (c x) = d (fN x)) (n : ℕ) (z : A2 k c (n + 1)) :
    aD k d n (aO k c d fN fE fa (n + 1) z) = aO k c d fN fE fa n (aD k c n z) := by
  induction z using fIL with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single q a =>
    refine inductionOn q fun u => ?_
    simp [aO, aD, -Finsupp.single_mul]; rfl
private lemma aM (k : Type) [CommRing k] {G K : Type} [Group G] [Group K]
    (f : G →* K) (n : ℕ) (z : A2 k (mId G) n) :
    a9 k K n (aO k (mId G) (mId K) f f (fun _ => rfl) n z) = a7 k f n (a9 k G n z) := by
  induction z using fIL with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single q a =>
    refine inductionOn q fun u => ?_
    simp only [aO, lmapDomain_apply, mapDomain_single, Quotient.map'_mk'', a9, domLCongr_single, bZ]
    congr 1; ext i; dsimp [b4]; rw [map_mul, map_inv]
private lemma bY (k : Type) [CommRing k] {N E : Type} [Group N] [Group E]
    (d : N →* E) (fU : fIn d) :
    let F : ∀ n, A2 k (mId N) n →ₗ[k] A2 k d n := aO k (mId N) d (mId N) d (fun _ => rfl)
    ∃ (G : ∀ n, A2 k d n →ₗ[k] A2 k (mId N) n) (sN : ∀ n, A2 k (mId N) n →ₗ[k] A2 k (mId N) (n + 1))
      (sE : ∀ n, A2 k d n →ₗ[k] A2 k d (n + 1)), (∀ z, bo k (mId N) (G 0 z) = bo k d z) ∧
      (∀ n z, aD k (mId N) n (G (n + 1) z) = G n (aD k d n z)) ∧
      (∀ z, G 0 (F 0 z) - z = aD k (mId N) 0 (sN 0 z)) ∧ (∀ n z, G (n + 1) (F (n + 1) z) - z =
        aD k (mId N) (n + 1) (sN (n + 1) z) + sN n (aD k (mId N) n z)) ∧
      (∀ z, F 0 (G 0 z) - z = aD k d 0 (sE 0 z)) ∧ (∀ n z, F (n + 1) (G (n + 1) z) - z =
        aD k d (n + 1) (sE (n + 1) z) + sE n (aD k d n z)) := by
  classical
  let fr := Quotient (ag d 0)
  have fy : ∀ c : fr, ∃ e : E, qMk (ag d 0) (fun _ => e) = c := fun c => inductionOn c fun u =>
      ⟨u 0, @qSd _ (ag d 0) _ _ ⟨1, fun i => by
        rw [Fin.eq_zero i, map_one, one_mul]⟩⟩
  choose rep hrep_spec using fy
  have fQ : ∀ e : E, ∃ x : N, d x * rep (qMk (ag d 0) (fun _ => e)) = e := by
    intro e
    have hq : qMk (ag d 0) (fun _ => rep (qMk (ag d 0) (fun _ => e))) =
        qMk (ag d 0) (fun _ => e) := hrep_spec _
    obtain ⟨x, hx⟩ := qEx hq; exact ⟨x, hx 0⟩
  choose ρ fS using fQ
  have g : ∀ (x : N) (e : E), ρ (d x * e) = x * ρ e := by
    intro x e
    have hc : qMk (ag d 0) (fun _ => d x * e) = qMk (ag d 0) (fun _ => e) :=
      (@qSd _ (ag d 0) _ _ ⟨x, fun _ => rfl⟩).symm
    have h1 := fS (d x * e); rw [hc] at h1
    have h2 : d (x * ρ e) * rep (qMk (ag d 0) (fun _ => e)) = d x * e := by
      rw [map_mul, mul_assoc, fS e]
    exact fU (mul_right_cancel (h1.trans h2.symm))
  let G : ∀ n, A2 k d n →ₗ[k] A2 k (mId N) n := fun n => lmapDomain k k <|
      qMp (fun u i => ρ (u i)) fun u v ⟨x, hx⟩ =>
        ⟨x, fun i => by change x * ρ (u i) = ρ (v i); rw [← hx i, g]⟩
  have fT : ∀ x : N, ρ (d x) = x * ρ 1 := fun x => by simpa using g x 1
  have fi : ∀ {A : Type} (S : ∀ n, Setoid (Fin (n + 1) → A))
      (hS_face : ∀ n (j : Fin (n + 2)) {u v}, S (n + 1) u v → S n (ai j u) (ai j v))
      (l : A → A)
      (hS_join : ∀ n (p : Fin (n + 1)) {u v : Fin (n + 1) → A}, S n u v →
        S (n + 1) (fun i : Fin (n + 2) =>
          if hi : (i : ℕ) ≤ (p : ℕ) then u ⟨i.1, by omega⟩ else l (u ⟨i.1 - 1, by omega⟩))
        (fun i : Fin (n + 2) =>
          if hi : (i : ℕ) ≤ (p : ℕ) then v ⟨i.1, by omega⟩ else l (v ⟨i.1 - 1, by omega⟩))),
      ∃ s : ∀ n, (Quotient (S n) →₀ k) →ₗ[k] (Quotient (S (n + 1)) →₀ k),
        let dQ : ∀ n, (Quotient (S (n + 1)) →₀ k) →ₗ[k] (Quotient (S n) →₀ k) := fun n =>
          lsum k fun q => ∑ j : Fin (n + 2), (-1 : k) ^ (j : ℕ) •
            lsingle (qMp (s₁ := S (n + 1)) (s₂ := S n) (ai j) (fun _ _ h => hS_face n j h) q)
        let o : ∀ n, (Quotient (S n) →₀ k) →ₗ[k] (Quotient (S n) →₀ k) := fun n =>
          lmapDomain k k (qMp (s₁ := S n) (s₂ := S n) (fun u i => l (u i)) fun u v huv => by
              have h0 := hS_face n 0 (hS_join n 0 huv)
              have he1 : ai 0 (fun i : Fin (n + 2) =>
                  if hi : (i : ℕ) ≤ (0 : Fin (n + 1)).1 then u ⟨i.1, by omega⟩
                  else l (u ⟨i.1 - 1, by omega⟩)) = fun i => l (u i) := by
                ext i; simp [ai]
              have he2 : ai 0 (fun i : Fin (n + 2) =>
                  if hi : (i : ℕ) ≤ (0 : Fin (n + 1)).1 then v ⟨i.1, by omega⟩
                  else l (v ⟨i.1 - 1, by omega⟩)) = fun i => l (v i) := by
                ext i; simp [ai]
              rwa [he1, he2] at h0)
        (∀ z, o 0 z - z = dQ 0 (s 0 z)) ∧
        (∀ n z, o (n + 1) z - z = dQ (n + 1) (s (n + 1) z) + s n (dQ n z)) := by
    intro A S hS_face l hS_join
    let fc : ∀ {n} (p : Fin (n + 1)) (u : Fin (n + 1) → A), Fin (n + 2) → A :=
      fun p u i => if hi : (i : ℕ) ≤ (p : ℕ) then u ⟨i.1, by omega⟩ else l (u ⟨i.1 - 1, by omega⟩)
    let s : ∀ n, (Quotient (S n) →₀ k) →ₗ[k] (Quotient (S (n + 1)) →₀ k) := fun n =>
      lsum k fun q => ∑ p : Fin (n + 1), (-1 : k) ^ (p : ℕ) •
        lsingle (qMp (s₁ := S n) (s₂ := S (n + 1)) (fc p) (fun _ _ h => hS_join n p h) q)
    let dQ : ∀ n, (Quotient (S (n + 1)) →₀ k) →ₗ[k] (Quotient (S n) →₀ k) := fun n =>
      lsum k fun q => ∑ j : Fin (n + 2), (-1 : k) ^ (j : ℕ) •
        lsingle (qMp (s₁ := S (n + 1)) (s₂ := S n) (ai j) (fun _ _ h => hS_face n j h) q)
    let o : ∀ n, (Quotient (S n) →₀ k) →ₗ[k] (Quotient (S n) →₀ k) := fun n =>
      lmapDomain k k (qMp (s₁ := S n) (s₂ := S n) (fun u i => l (u i)) fun u v huv => by
          have h0 := hS_face n 0 (hS_join n 0 huv)
          have he1 : ai 0 (fun i : Fin (n + 2) =>
              if hi : (i : ℕ) ≤ (0 : Fin (n + 1)).1 then u ⟨i.1, by omega⟩
              else l (u ⟨i.1 - 1, by omega⟩)) = fun i => l (u i) := by ext i; simp [ai]
          have he2 : ai 0 (fun i : Fin (n + 2) =>
              if hi : (i : ℕ) ≤ (0 : Fin (n + 1)).1 then v ⟨i.1, by omega⟩
              else l (v ⟨i.1 - 1, by omega⟩)) = fun i => l (v i) := by ext i; simp [ai]
          rwa [he1, he2] at h0)
    refine ⟨s, fun z => ?_, fun n z => ?_⟩
    · change o 0 z - z = dQ 0 (s 0 z)
      induction z using fIL with
      | zero => simp only [map_zero, sub_zero]
      | add a b ha hb => rw [map_add, map_add, map_add, ← ha, ← hb]; abel
      | single q a =>
        refine inductionOn q fun u => ?_
        have fI : ai 0 (fc 0 u) = fun i => l (u i) := by ext i; rw [Fin.eq_zero i]; simp [ai, fc]
        have fH : ai 1 (fc 0 u) = u := by ext i; rw [Fin.eq_zero i]; simp [ai, fc]
        have hrhs : dQ 0 (s 0 (single (qMk (S 0) u) a)) = ∑ j : Fin 2, (-1 : k) ^ (j : ℕ) •
              single (qMk (S 0) (ai j (fc 0 u))) a := by
          simp [s, dQ, -Finsupp.single_mul, Fin.sum_univ_two]
        rw [hrhs, Fin.sum_univ_two, val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
          neg_one_smul, fI, fH]
        have w : o 0 (single (qMk (S 0) u) a) = single (qMk (S 0) fun i => l (u i)) a := by simp [o]
        rw [w]; abel
    · change o (n + 1) z - z = dQ (n + 1) (s (n + 1) z) + s n (dQ n z)
      induction z using fIL with
      | zero => simp only [map_zero, sub_zero, add_zero]
      | add a b ha hb =>
        have fC : dQ (n + 1) (s (n + 1) (a + b)) + s n (dQ n (a + b)) =
            (dQ (n + 1) (s (n + 1) a) + s n (dQ n a)) +
            (dQ (n + 1) (s (n + 1) b) + s n (dQ n b)) := by
          simp only [map_add]; abel
        rw [fC, ← ha, ← hb, map_add]; abel
      | single q a =>
        refine inductionOn q fun u => ?_
        let tm : Fin (n + 2) → Fin (n + 3) → (Quotient (S (n + 1)) →₀ k) := fun p j =>
          (-1 : k) ^ ((p : ℕ) + (j : ℕ)) • single (qMk (S (n + 1)) (ai j (fc p u))) a
        have hrhs : dQ (n + 1) (s (n + 1) (single (qMk (S (n + 1)) u) a)) +
            s n (dQ n (single (qMk (S (n + 1)) u) a)) =
            (∑ p : Fin (n + 2), ∑ j : Fin (n + 3), tm p j) +
            (∑ j : Fin (n + 2), ∑ r : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + (r : ℕ)) •
              single (qMk (S (n + 1)) (fc r (ai j u))) a) := by
          simp only [dQ, s, lsum_single, lMA, LinearMap.smul_apply,
            lsingle_apply, map_sum, map_smul, Quotient.map'_mk'', smul_sum,
            smul_smul, ← pow_add]; rfl
        have w : o (n + 1) (single (qMk (S (n + 1)) u) a) =
            single (qMk (S (n + 1)) fun i => l (u i)) a := by simp [o]
        rw [w, hrhs]
        have ff : ∀ {m} (a : Fin (m + 2)) (b : Fin (m + 1)),
            b.castSucc < a → a.succAbove b = b.castSucc := fun _ _ h => if_pos h
        have fg : ∀ {m} (a : Fin (m + 2)) (b : Fin (m + 1)),
            ¬ b.castSucc < a → a.succAbove b = b.succ := fun _ _ h => if_neg h
        have fa : ∀ {m} (p : Fin (m + 1)) (v : Fin (m + 1) → A) (t : Fin (m + 2))
            (ht : (t : ℕ) ≤ (p : ℕ)), fc p v t = v ⟨t.1, by omega⟩ := fun p v t ht => dif_pos ht
        have fb : ∀ {m} (p : Fin (m + 1)) (v : Fin (m + 1) → A) (t : Fin (m + 2))
            (ht : ¬ (t : ℕ) ≤ (p : ℕ)), fc p v t = l (v ⟨t.1 - 1, by omega⟩) :=
          fun p v t ht => dif_neg ht
        have fq : ∀ p : Fin (n + 1), ai p.succ.castSucc (fc p.castSucc u) =
              ai p.succ.castSucc (fc p.succ u) := by
          intro p; ext i; dsimp only [ai]; by_cases h : i.castSucc < p.succ.castSucc
          · have h0 : (i : ℕ) ≤ (p : ℕ) := by simp only [lt_def, val_castSucc, val_succ] at h; omega
            rw [ff _ _ h, fa _ _ _ (by simp; omega), fa _ _ _ (by simp; omega)]
          · have h0 : (p : ℕ) < (i : ℕ) := by simp only [lt_def, val_castSucc, val_succ] at h; omega
            rw [fg _ _ h, fb _ _ _ (by simp; omega), fb _ _ _ (by simp; omega)]
        have fj : ai 0 (fc 0 u) = fun i => l (u i) := by ext i; simp [ai, fc]
        have fm : ai (last (n + 2)) (fc (last (n + 1)) u) = u := by
          ext i; dsimp only [ai]; rw [ff _ _ (by simp only [lt_def, val_castSucc, val_last]; omega),
            fa _ _ _ (by simp only [val_castSucc, val_last]; omega)]; rfl
        have fd : ∀ {m} (a : Fin (m + 2)) (v : Fin (m + 2) → A) (b : Fin (m + 1)),
            (b : ℕ) < (a : ℕ) → ai a v b = v b.castSucc :=
          fun a v b h => cAg v (ff a b (by simp only [lt_def, val_castSucc]; exact h))
        have fe : ∀ {m} (a : Fin (m + 2)) (v : Fin (m + 2) → A) (b : Fin (m + 1)),
            ¬ (b : ℕ) < (a : ℕ) → ai a v b = v b.succ :=
          fun a v b h => cAg v (fg a b (by simp only [lt_def, val_castSucc]; exact h))
        have fk : ∀ (j : Fin (n + 2)) (q : Fin (n + 1)), (j : ℕ) ≤ (q : ℕ) →
            ai j.castSucc (fc q.succ u) = fc q (ai j u) := by
          intro j q fP; ext i; by_cases h1 : (i : ℕ) ≤ (q : ℕ)
          · by_cases hij : (i : ℕ) < (j : ℕ)
            · rw [fd _ _ _ (by simp only [val_castSucc, val_fin_lt]; exact hij), fa _ _ _
              (by simp; omega),
                fa _ _ _ h1, fd _ _ _ (by dsimp; exact hij)]; rfl
            · rw [fe _ _ _ (by simp; omega), fa _ _ _ (by simp; omega),
                fa _ _ _ h1, fe _ _ _ (by dsimp; omega)]; rfl
          · rw [fe _ _ _ (by simp; omega), fb _ _ _ (by simp; omega),
              fb _ _ _ h1, fe _ _ _ (by dsimp; omega)]
            exact cAg (fun t => l (u t)) (fEx (by dsimp; omega))
        have fl : ∀ (j : Fin (n + 2)) (q : Fin (n + 1)), (q : ℕ) < (j : ℕ) →
            ai j.succ (fc q.castSucc u) = fc q (ai j u) := by
          intro j q fK; ext i; by_cases h1 : (i : ℕ) ≤ (q : ℕ)
          · rw [fd _ _ _ (by simp; omega), fa _ _ _ (by simp; omega),
              fa _ _ _ h1, fd _ _ _ (by dsimp; omega)]; rfl
          · by_cases hij : (i : ℕ) < (j : ℕ) + 1
            · rw [fd _ _ _ (by simp; omega), fb _ _ _ (by simp; omega),
                fb _ _ _ h1, fd _ _ _ (by dsimp; omega)]; rfl
            · rw [fe _ _ _ (by simp; omega), fb _ _ _ (by simp; omega),
                fb _ _ _ h1, fe _ _ _ (by dsimp; omega)]
              exact cAg (fun t => l (u t)) (fEx (by dsimp; omega))
        have fh : (∑ p : Fin (n + 2), ∑ j : Fin (n + 3), tm p j) =
            (∑ p : Fin (n + 2), tm p p.castSucc) + (∑ p : Fin (n + 2), tm p p.succ) +
            (∑ j : Fin (n + 2), ∑ q : Fin (n + 1),
              if (j : ℕ) ≤ (q : ℕ) then tm q.succ j.castSucc else tm q.castSucc j.succ) := by
          have fB : (∑ p : Fin (n + 2), ∑ j : Fin (n + 3), tm p j) =
              (∑ p : Fin (n + 2), tm p p.castSucc) + (∑ p : Fin (n + 2), tm p p.succ) +
              (∑ p : Fin (n + 2), ∑ j : Fin (n + 3), if (j : ℕ) < (p : ℕ) then tm p j else 0) +
              (∑ p : Fin (n + 2), ∑ j : Fin (n + 3),
                if (p : ℕ) + 1 < (j : ℕ) then tm p j else 0) := by
            have fx : ∀ p : Fin (n + 2), (∑ j : Fin (n + 3), tm p j) =
                tm p p.castSucc + tm p p.succ +
                (∑ j : Fin (n + 3), if (j : ℕ) < (p : ℕ) then tm p j else 0) +
                (∑ j : Fin (n + 3), if (p : ℕ) + 1 < (j : ℕ) then tm p j else 0) := by
              intro p
              have hc : tm p p.castSucc =
                  ∑ j : Fin (n + 3), if j = p.castSucc then tm p j else 0 := by simp
              have hs : tm p p.succ = ∑ j : Fin (n + 3), if j = p.succ then tm p j else 0 := by simp
              rw [hc, hs, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
              refine fSC rfl fun j _ => ?_
              by_cases h1 : j = p.castSucc
              · subst h1
                have h2 : p.castSucc ≠ p.succ := fun h => by rw [Fin.ext_iff] at h; simp at h
                have h3 : ¬ (p.castSucc : ℕ) < (p : ℕ) := by simp
                have h4 : ¬ (p : ℕ) + 1 < (p.castSucc : ℕ) := by simp
                rw [if_pos rfl, if_neg h2, if_neg h3, if_neg h4]; abel
              · by_cases h2 : j = p.succ
                · subst h2; have h3 : ¬ (p.succ : ℕ) < (p : ℕ) := by simp
                  have h4 : ¬ (p : ℕ) + 1 < (p.succ : ℕ) := by simp
                  rw [if_neg h1, if_pos rfl, if_neg h3, if_neg h4]; abel
                · have fO : (j : ℕ) ≠ (p : ℕ) := fun h => h1 (fEx h)
                  have fM : (j : ℕ) ≠ (p : ℕ) + 1 := fun h => h2 (fEx h)
                  by_cases h3 : (j : ℕ) < (p : ℕ)
                  · have h4 : ¬ (p : ℕ) + 1 < (j : ℕ) := by omega
                    rw [if_neg h1, if_neg h2, if_pos h3, if_neg h4]; abel
                  · have h4 : (p : ℕ) + 1 < (j : ℕ) := by omega
                    rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; abel
            simp_rw [fx, sum_add_distrib]
          rw [fB, add_assoc (_ + _)]; congr 1
          have hA : (∑ p : Fin (n + 2), ∑ j : Fin (n + 3),
              if (j : ℕ) < (p : ℕ) then tm p j else 0) = ∑ j : Fin (n + 2), ∑ q : Fin (n + 1),
                if (j : ℕ) ≤ (q : ℕ) then tm q.succ j.castSucc else 0 := by
            rw [Finset.sum_comm, Fin.sum_univ_castSucc]
            have hl : (∑ p : Fin (n + 2),
                if (last (n + 2) : ℕ) < (p : ℕ) then tm p (last (n + 2)) else 0) = 0 :=
              sum_eq_zero fun p _ => if_neg (by simp [val_last])
            rw [hl, add_zero]; refine fSC rfl fun j _ => ?_
            rw [fSU, if_neg (by simp), zero_add]; refine fSC rfl fun q _ => ?_
            simp only [val_castSucc, val_succ, Nat.lt_succ_iff]
          have hB : (∑ p : Fin (n + 2), ∑ j : Fin (n + 3),
              if (p : ℕ) + 1 < (j : ℕ) then tm p j else 0) = ∑ j : Fin (n + 2), ∑ q : Fin (n + 1),
                if (q : ℕ) < (j : ℕ) then tm q.castSucc j.succ else 0 := by
            rw [Finset.sum_comm, fSU]
            have h0 : (∑ p : Fin (n + 2),
                if (p : ℕ) + 1 < (0 : Fin (n + 3)).1 then tm p 0 else 0) = 0 :=
              sum_eq_zero fun p _ => if_neg (Nat.not_lt_zero _)
            rw [h0, zero_add]; refine fSC rfl fun j _ => ?_
            rw [Fin.sum_univ_castSucc, if_neg (by simp [val_last, val_succ]; omega), add_zero]
            refine fSC rfl fun q _ => ?_
            simp only [val_castSucc, val_succ, Nat.succ_lt_succ_iff]
          rw [hA, hB, ← sum_add_distrib]; refine fSC rfl fun j _ => ?_
          rw [← sum_add_distrib]; refine fSC rfl fun q _ => ?_
          by_cases h : (j : ℕ) ≤ (q : ℕ)
          · simp [h, not_lt.mpr h]
          · simp [h, not_le.mp h]
        have fs : (∑ p : Fin (n + 2), tm p p.castSucc) + (∑ p : Fin (n + 2), tm p p.succ) =
            single (qMk (S (n + 1)) fun i => l (u i)) a - single (qMk (S (n + 1)) u) a := by
          rw [fSU (f := fun p : Fin (n + 2) => tm p p.castSucc),
            Fin.sum_univ_castSucc (f := fun p : Fin (n + 2) => tm p p.succ)]
          have fA : (∑ q : Fin (n + 1), tm q.succ q.succ.castSucc) +
              (∑ q : Fin (n + 1), tm q.castSucc q.castSucc.succ) = 0 := by
            rw [← sum_add_distrib]; refine sum_eq_zero fun q _ => ?_
            have fJ : q.castSucc.succ = q.succ.castSucc := by ext; simp
            dsimp only [tm]; rw [fJ, fq q]
            have he : ((q.succ : ℕ) + (q.succ.castSucc : ℕ)) =
                ((q.castSucc : ℕ) + (q.succ.castSucc : ℕ)) + 1 := by simp; omega
            rw [he, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
          have fo : tm 0 (0 : Fin (n + 2)).castSucc =
              single (qMk (S (n + 1)) fun i => l (u i)) a := by
            simp [tm, fj, -Finsupp.single_mul]
          have fp : tm (last (n + 1)) (last (n + 1)).succ = -single (qMk (S (n + 1)) u) a := by
            dsimp only [tm]; have fG : (last (n + 1)).succ = last (n + 2) := by ext; simp
            have he : (last (n + 1) : ℕ) + (last (n + 2) : ℕ) = 2 * (n + 1) + 1 := by
              simp [val_last]; omega
            rw [fG, fm, he, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_smul]
          rw [fo, fp]
          calc _ = single (qMk (S (n + 1)) fun i => l (u i)) a +
              ((∑ q : Fin (n + 1), tm q.succ q.succ.castSucc) +
                (∑ q : Fin (n + 1), tm q.castSucc q.castSucc.succ)) +
              (-single (qMk (S (n + 1)) u) a) := by abel
            _ = _ := by rw [fA, add_zero, sub_eq_add_neg]
        have fz : (∑ j : Fin (n + 2), ∑ q : Fin (n + 1),
            if (j : ℕ) ≤ (q : ℕ) then tm q.succ j.castSucc else tm q.castSucc j.succ) =
            -(∑ j : Fin (n + 2), ∑ q : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + (q : ℕ)) •
                single (qMk (S (n + 1)) (fc q (ai j u))) a) := by
          rw [← sum_neg_distrib]; refine fSC rfl fun j _ => ?_
          rw [← sum_neg_distrib]; refine fSC rfl fun q _ => ?_
          by_cases h : (j : ℕ) ≤ (q : ℕ)
          · simp only [h, ↓reduceIte, tm, fk j q h, val_succ, val_castSucc]
            rw [show (q : ℕ) + 1 + (j : ℕ) = ((j : ℕ) + (q : ℕ)) + 1 by omega,
              pow_succ, mul_neg_one, neg_smul]
          · simp only [h, ↓reduceIte, tm, fl j q (not_le.mp h), val_succ, val_castSucc]
            rw [show (q : ℕ) + ((j : ℕ) + 1) = ((j : ℕ) + (q : ℕ)) + 1 by omega,
              pow_succ, mul_neg_one, neg_smul]
        rw [fh, fs, fz]; abel
  obtain ⟨sN, fu, ft⟩ := fi (ag (mId N)) (fun _ _ _ _ ⟨x, hx⟩ => ⟨x, fun i => hx _⟩)
    (fun y => ρ (d y))
    (fun n p u v ⟨x, hx⟩ => ⟨x, fun i => by
      dsimp only; split_ifs
      · exact hx _
      · change x * ρ (d (u _)) = ρ (d (v _)); rw [← hx _, MonoidHom.id_apply, map_mul, g]⟩)
  obtain ⟨sE, fw, fv⟩ := fi (ag d) (fun _ _ _ _ ⟨x, hx⟩ => ⟨x, fun i => hx _⟩) (fun e => d (ρ e))
    (fun n p u v ⟨x, hx⟩ => ⟨x, fun i => by
      dsimp only; split_ifs
      · exact hx _
      · rw [← hx _, g, map_mul]⟩)
  intro F
  have fD : ∀ n z, G n (F n z) = lmapDomain k k (qMp (s₁ := ag (mId N) n) (s₂ := ag (mId N) n)
        (fun u i => ρ (d (u i)))
        fun u v ⟨x, hx⟩ => ⟨x, fun i => by
          change x * ρ (d (u i)) = ρ (d (v i))
          rw [← hx i, MonoidHom.id_apply, map_mul, g]⟩) z := by
    intro n z
    induction z using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single q a => refine inductionOn q fun u => ?_; simp [F, G, aO]
  have fF : ∀ n z, F n (G n z) = lmapDomain k k (qMp (s₁ := ag d n) (s₂ := ag d n)
        (fun u i => d (ρ (u i)))
        fun u v ⟨x, hx⟩ => ⟨x, fun i => by dsimp only; rw [← hx i, g, map_mul]⟩) z := by
    intro n z
    induction z using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single q a => refine inductionOn q fun u => ?_; simp [F, G, aO]
  refine ⟨G, sN, sE, ?_, ?_, fun z => by rw [fD]; exact fu z,
    fun n z => by rw [fD]; exact ft n z, fun z => by rw [fF]; exact fw z,
    fun n z => by rw [fF]; exact fv n z⟩
  · intro z
    induction z using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single q a => refine inductionOn q fun u => ?_; simp [G, bo]
  · intro n z
    induction z using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single q a =>
      refine inductionOn q fun u => ?_
      simp [G, aD, -Finsupp.single_mul]; rfl
private lemma cG (k : Type) [CommRing k] {N E : Type} [Group N] [Group E]
    (c : N →* E) (d : fIn c) (z : A2 k c 0)
    (hz : bo k c z = 0) : ∃ w : A2 k c 1, aD k c 0 w = z := by
  obtain ⟨G, _, sE, fa, _, _, _, fd, _⟩ := bY k c d; let zN : A2 k (mId N) 0 := G 0 z
  have ff : bo k (mId N) zN = 0 := by rw [fa, hz]
  have fb : zN = 0 := by
    have fg : Subsingleton (Ae (mId N) 0) := ⟨fun a b => inductionOn₂ a b fun u v =>
        @qSd _ (ag (mId N) 0) _ _ ⟨v 0 * (u 0)⁻¹, fun i => by
          rw [Fin.eq_zero i]; change v 0 * (u 0)⁻¹ * u 0 = v 0; group⟩⟩
    ext q; have fc : bo k (mId N) zN = zN q := by
      have heq : zN = single q (zN q) := by ext q'; rw [sEl q' q]; simp
      conv_lhs => rw [heq]
      simp [bo]
    rw [← fc, ff]; rfl
  refine ⟨-sE 0 z, ?_⟩
  have h := fd z; change _ - z = aD k c 0 (sE 0 z) at h; change _ = z
  have fe : aO k (mId N) c (mId N) c (fun _ => rfl) 0 zN = 0 := by rw [fb, map_zero]
  rw [map_neg, ← h, fe, zero_sub, neg_neg]
private lemma cl (k : Type) [CommRing k] {N E : Type} [Group N] [Group E]
    (a : N →* E) (b : fIn a) (n : ℕ) (z : A2 k a (n + 1))
    (hz : aD k a n z = 0) :
    ∃ (c : (Fin (n + 1) → N) →₀ k) (w : A2 k a (n + 2)), A1 k N (n + 1) c ∧
      z = aO k (mId N) a (mId N) a (fun _ => rfl) (n + 1) ((a9 k N (n + 1)).symm c) +
          aD k a (n + 1) w := by
  obtain ⟨G, _, sE, _, fb, _, _, _, fa⟩ := bY k a b
  let c : (Fin (n + 1) → N) →₀ k := a9 k N (n + 1) (G (n + 1) z); have hc : A1 k N (n + 1) c := by
    change a8 k N n c = 0; rw [← ap, fb, hz, map_zero, map_zero]
  refine ⟨c, -sE (n + 1) z, hc, ?_⟩
  rw [symm_apply_apply, map_neg]; have h := fa n z; rw [hz, map_zero, add_zero] at h
  have h' : aO k (mId N) a (mId N) a (fun _ => rfl) (n + 1)
      (G (n + 1) z) - z = aD k a (n + 1) (sE (n + 1) z) := h
  rw [← h']; abel
private lemma c5 (k : Type) [CommRing k] {N E : Type} [Group N] [Group E]
    (a : N →* E) (d : fIn a) (n : ℕ)
    (fa : IsZero (gHo (a0 k N) (n + 1)))
    (z : A2 k a (n + 1)) (hz : aD k a n z = 0) :
    ∃ w : A2 k a (n + 2), aD k a (n + 1) w = z := by
  obtain ⟨c, w, hc, rfl⟩ := cl k a d n z hz; have fb : a6 (n + 1) c hc = 0 := bD fa _
  obtain ⟨b, rfl⟩ := (a5 (n + 1) c hc).mp fb
  refine ⟨aO k (mId N) a (mId N) a (fun _ => rfl) (n + 2) ((a9 k N (n + 2)).symm b) + w, ?_⟩
  rw [map_add, c1]; congr 1
  have hd : aD k (mId N) (n + 1) ((a9 k N (n + 2)).symm b) =
      (a9 k N (n + 1)).symm (a8 k N (n + 1) b) := (a9 k N (n + 1)).injective (by simp [ap])
  rw [hd]
private noncomputable def c9 {N E P : Type} [Group N] [Group E] [Group P]
    (a : N →* E) (q : E →* P) (hq : fSj q) (hex : q.ker = a.range)
    (n : ℕ) (p : P) : Ae a n → Ae a n :=
  let e := cCh (hq p)
  qMp (fun u i => e * u i) fun u v ⟨x, hx⟩ => by
    have hker : e * a x * e⁻¹ ∈ q.ker := by
      change q (e * a x * e⁻¹) = 1
      have b : q (a x) = 1 := MonoidHom.mem_ker.mp (hex.symm ▸ ⟨x, rfl⟩); simp [b]
    obtain ⟨y, hy⟩ := hex ▸ hker
    refine ⟨y, fun i => by
      dsimp only; rw [hy, mul_assoc (e * a x) e⁻¹ (e * u i), inv_mul_cancel_left, mul_assoc, hx i]⟩
private lemma bQ {N E P : Type} [Group N] [Group E] [Group P]
    (a : N →* E) (q : E →* P) (hq : fSj q) (hex : q.ker = a.range)
    (n : ℕ) (e : E) (u : Fin (n + 1) → E) :
    c9 a q hq hex n (q e) (qMk _ u) = qMk _ (fun i => e * u i) := by
  let e' := cCh (hq (q e)); have fa : q e' = q e := chS (hq (q e))
  have hker : e * e'⁻¹ ∈ q.ker := by change q (e * e'⁻¹) = 1; simp [fa]
  obtain ⟨x, hx⟩ := hex ▸ hker; exact qSd ⟨x, fun i => by rw [hx, mul_assoc, inv_mul_cancel_left]⟩
private lemma cH {N E P : Type} [Group N] [Group E] [Group P]
    (a : N →* E) (q : E →* P) (hq : fSj q) (hex : q.ker = a.range)
    (n : ℕ) (z : Ae a n) : c9 a q hq hex n 1 z = z := inductionOn z fun u => by
    simpa using bQ a q hq hex n 1 u
private lemma bU {N E P : Type} [Group N] [Group E] [Group P]
    (c : N →* E) (q : E →* P) (hq : fSj q) (hex : q.ker = c.range)
    (n : ℕ) (b a : P) (z : Ae c n) :
    c9 c q hq hex n (b * a) z = c9 c q hq hex n b (c9 c q hq hex n a z) := inductionOn z fun u => by
    obtain ⟨f, rfl⟩ := hq b; obtain ⟨d, rfl⟩ := hq a; rw [← map_mul, bQ, bQ, bQ]; simp [mul_assoc]
private lemma eW {N E P : Type} [Group N] [Group E] [Group P]
    (a : N →* E) (q : E →* P) (hq : fSj q) (hex : q.ker = a.range)
    (n : ℕ) {p : P} {z : Ae a n} (h : c9 a q hq hex n p z = z) : p = 1 := by
  refine inductionOn z (fun u hu => ?_) h
  obtain ⟨e, rfl⟩ := hq p; rw [bQ] at hu; obtain ⟨x, hx⟩ := qEx hu
  have h0 : a x * (e * u 0) = u 0 := hx 0; have he : e = a x⁻¹ := by
    apply mul_right_cancel (b := u 0)
    calc e * u 0 = (a x)⁻¹ * (a x * (e * u 0)) := (inv_mul_cancel_left _ _).symm
      _ = a x⁻¹ * u 0 := by rw [h0, map_inv]
  rw [he]; exact MonoidHom.mem_ker.mp (hex.symm ▸ ⟨x⁻¹, rfl⟩)
private noncomputable def aa (k : Type) [CommRing k]
    {N E P : Type} [Group N] [Group E] [Group P]
    (a : N →* E) (q : E →* P) (hq : fSj q) (hex : q.ker = a.range)
    (n : ℕ) (p : P) : A2 k a n →ₗ[k] A2 k a n := lmapDomain k k (c9 a q hq hex n p)
private lemma bp (k : Type) [CommRing k]
    {N E P : Type} [Group N] [Group E] [Group P]
    (d : N →* E) (q : E →* P) (hq : fSj q) (hex : q.ker = d.range)
    (n : ℕ) (p : P) (c : A2 k d (n + 1)) :
    aD k d n (aa k d q hq hex (n + 1) p c) = aa k d q hq hex n p (aD k d n c) := by
  obtain ⟨e, rfl⟩ := hq p
  induction c using fIL with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single z a =>
    refine inductionOn z fun u => ?_
    simp only [aa, lmapDomain_apply, mapDomain_single, bQ,
      aD, lsum_single, lMA, LinearMap.smul_apply,
      lsingle_apply, map_sum, map_smul, Quotient.map'_mk'']
    refine fSC rfl fun j _ => ?_
    rfl
private noncomputable def aj (k : Type) [CommRing k] {N E : Type} [Group N] [Group E]
    (a : N →* E) (n : ℕ) : A2 k a n →ₗ[k] A2 k (mId E) n :=
  aO k a (mId E) a (mId E) (fun _ => rfl) n
private lemma cI (k : Type) [CommRing k]
    {N E P : Type} [Group N] [Group E] [Group P]
    (d : N →* E) (q : E →* P) (hq : fSj q) (hex : q.ker = d.range)
    (n : ℕ) (p : P) (c : A2 k d n) :
    aj k d n (aa k d q hq hex n p c) = aj k d n c := by
  obtain ⟨e, rfl⟩ := hq p
  induction c using fIL with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single z a =>
    refine inductionOn z fun u => ?_
    simp only [aa, aj, aO, lmapDomain_apply, mapDomain_single, bQ, Quotient.map'_mk'']; congr 1
    exact (@qSd _ (ag (mId E) n) _ _ ⟨e, fun _ => rfl⟩).symm
private noncomputable def ck (k : Type) [CommRing k]
    {N E P : Type} [Group N] [Group E] [Group P]
    (d : N →* E) (q : E →* P) (hq : fSj q) (hex : q.ker = d.range)
    (n : ℕ) {M : Type} [AddCommGroup M] [Module k M]
    (fd : P → M →ₗ[k] M)
    (_hactM_one : ∀ x, fd 1 x = x)
    (fe : ∀ f e x, fd (f * e) x = fd f (fd e x))
    (val : Ae d n → M) :
    {L : A2 k d n →ₗ[k] M // (∀ p c, L (aa k d q hq hex n p c) = fd p (L c)) ∧
      (∃ base : Ae d n → Ae d n, ∀ z, ∃ p : P, z = c9 d q hq hex n p (base z) ∧
          L (single z 1) = fd p (val (base z)))} := by
  classical
  let fa : Setoid (Ae d n) := ⟨fun a b => ∃ p : P, c9 d q hq hex n p a = b,
     ⟨fun a => ⟨1, cH d q hq hex n a⟩, fun ⟨p, hp⟩ => ⟨p⁻¹, by rw [← hp, ← bU, inv_mul_cancel, cH]⟩,
      fun ⟨f, h1⟩ ⟨e, h2⟩ => ⟨e * f, by rw [bU, h1, h2]⟩⟩⟩
  have fg : ∀ o : Quotient fa, ∃ z : Ae d n, qMk fa z = o :=
    fun o => inductionOn o fun z => ⟨z, rfl⟩
  choose rep hrep_spec using fg
  let base : Ae d n → Ae d n := fun z => rep (qMk fa z)
  have ff : ∀ z : Ae d n, ∃ p : P, c9 d q hq hex n p (base z) = z := fun z =>
    qEx (hrep_spec (qMk fa z))
  choose coord hcoord_spec using ff
  have fb : ∀ (p : P) (z : Ae d n), base (c9 d q hq hex n p z) = base z := fun p z =>
    cAg rep (qSd ⟨p⁻¹, by rw [← bU, inv_mul_cancel, cH]⟩)
  have fc : ∀ (p : P) (z : Ae d n), coord (c9 d q hq hex n p z) = p * coord z := by
    intro p z; have h1 := hcoord_spec (c9 d q hq hex n p z); rw [fb] at h1
    have h2 : c9 d q hq hex n (p * coord z) (base z) = c9 d q hq hex n p z := by
      rw [bU, hcoord_spec z]
    have h3 : c9 d q hq hex n ((p * coord z)⁻¹ * coord (c9 d q hq hex n p z))
        (base z) = base z := by
      rw [bU, h1, ← h2, ← bU, inv_mul_cancel, cH]
    exact (inv_mul_eq_one.mp (eW d q hq hex n h3)).symm
  let L : A2 k d n →ₗ[k] M := lsum k fun z => toSpanSingleton k M (fd (coord z) (val (base z)))
  refine ⟨L, ?_, base, fun z => ⟨coord z, (hcoord_spec z).symm, by simp [L]⟩⟩
  intro p c
  induction c using fIL with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single z a => simp [L, aa, fb, fc, fe]
private lemma eC (k : Type) [CommRing k]
    {N E P : Type} [Group N] [Group E] [Group P]
    (f : N →* E) (q : E →* P) (hq : fSj q) (hex : q.ker = f.range)
    (n : ℕ) (c : A2 k f n) :
    aj k f n c = 0 ↔ c ∈ Submodule.span k {w | ∃ (p : P) (z : Ae f n),
          w = aa k f q hq hex n p (single z 1) - single z 1} := by
  classical
  let K := Submodule.span k {w : A2 k f n | ∃ (p : P) (z : Ae f n),
      w = aa k f q hq hex n p (single z 1) - single z 1}
  constructor
  · intro hc; let fa : Ae f n → Ae (mId E) n := qMp id fun u v ⟨x, hx⟩ => ⟨f x, hx⟩
    have fb : ∀ o : Ae (mId E) n, ∃ z : Ae f n, fa z = o :=
      fun o => inductionOn o fun u => ⟨qMk _ u, rfl⟩
    choose sec hsec using fb
    have fc : ∀ z : Ae f n, ∃ p : P, z = c9 f q hq hex n p (sec (fa z)) := by
      intro z
      have heq : ∀ a b : Ae f n, fa a = fa b → ∃ p : P, b = c9 f q hq hex n p a := fun a b =>
        inductionOn₂ a b fun u v huv => by
          obtain ⟨e, he⟩ := qEx (s := ag (mId E) n) huv
          refine ⟨q e, Eq.symm ((bQ f q hq hex n e u).trans ?_)⟩
          exact @qSd _ (ag f n) _ _ ⟨1, fun i => by
            rw [map_one, one_mul]; exact he i⟩
      exact heq (sec (fa z)) z (hsec (fa z))
    have fd : ∀ d : A2 k f n, d - lmapDomain k k sec (aj k f n d) ∈ K := by
      intro d
      induction d using fIL with
      | zero => simp
      | add a b ha hb =>
        have : (a + b) - lmapDomain k k sec (aj k f n (a + b)) =
            (a - lmapDomain k k sec (aj k f n a)) + (b - lmapDomain k k sec (aj k f n b)) := by
          simp only [map_add]; abel
        rw [this]; exact K.add_mem ha hb
      | single z a =>
        obtain ⟨p, hp⟩ := fc z
        have heq : lmapDomain k k sec (aj k f n (single z a)) = single (sec (fa z)) a := by
          refine inductionOn z fun u => ?_
          simp [aj, aO, fa]
        rw [heq]
        have h1 : single z a - single (sec (fa z)) a =
            a • (aa k f q hq hex n p (single (sec (fa z)) 1) - single (sec (fa z)) 1) := by
          simp only [aa, lmapDomain_apply, mapDomain_single, smul_sub,
            smul_single, smul_eq_mul, mul_one]
          rw [← hp]
        rw [h1]; exact K.smul_mem a (Submodule.subset_span ⟨p, sec (fa z), rfl⟩)
    have hm := fd c; simpa [hc] using hm
  · intro hc
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [map_add, hx, hy])
      (fun r x _ hx => by simp [map_smul, hx]) hc
    rintro _ ⟨p, z, rfl⟩; rw [map_sub, cI, sub_self]
private noncomputable def d8 (k : Type) [CommRing k]
    {D A C B P : Type} [Group D] [Group A] [Group C] [Group B] [Group P]
    (a : D →* A) (e : A →* P) (f : fSj e) (d : e.ker = a.range)
    (b : C →* B) (g : B →* P) (i : fSj g) (h : g.ker = b.range)
    {n m : ℕ} (L : A2 k a n →ₗ[k] A2 k b m)
    (hL : ∀ p c, L (aa k a e f d n p c) = aa k b g i h m p (L c)) :
    {Lbar : A2 k (mId A) n →ₗ[k] A2 k (mId B) m // ∀ c, Lbar (aj k a n c) = aj k b m (L c)} := by
  classical
  let sec : Ae (mId A) n → Ae a n := fun o => qMk _ (cCh (Quotient.exists_rep o))
  have hsec : ∀ o, aj k a n (single (sec o) 1) = single o 1 := by
    intro o; have hr := chS (Quotient.exists_rep o)
    simp only [sec, aj, aO, lmapDomain_apply, mapDomain_single, Quotient.map'_mk'']
    exact cAg (fun x => single x (1 : k)) hr
  let Lbar : A2 k (mId A) n →ₗ[k] A2 k (mId B) m := (aj k b m).comp (L.comp (lmapDomain k k sec))
  refine ⟨Lbar, fun c => ?_⟩
  have hker : aj k a n (lmapDomain k k sec (aj k a n c) - c) = 0 := by
    rw [map_sub, sub_eq_zero]
    refine congr_fun ((lhom_ext' fun o => ext_ring (by
      simpa using hsec o)) :
      (aj k a n).comp (lmapDomain k k sec) = lmI) _
  have fb := (eC k a e f d n _).mp hker
  have fa : aj k b m (L (lmapDomain k k sec (aj k a n c) - c)) = 0 := by
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [map_add, hx, hy])
      (fun r x _ hx => by simp [map_smul, hx]) fb
    rintro _ ⟨p, z, rfl⟩; rw [L.map_sub, map_sub, hL, cI, sub_self]
  rw [map_sub, map_sub, sub_eq_zero] at fa; exact fa
private lemma b7 (k : Type) [CommRing k]
    {N E P : Type} [Group N] [Group E] [Group P]
    (o : N →* E) (q : E →* P) (fW : fIn o)
    (hq : fSj q) (hex : q.ker = o.range)
    (fr : ∀ j : ℕ, IsZero (gHo (a0 k N) (j + 1))) (n : ℕ) :
    IsIso (gHm (A := a0 k E) (B := a0 k P) q (𝟙 _) n) := by
  let fa : PUnit →* P := 1; have fi : fIn fa := fun a b _ => sEl a b
  have fb : fSj (mId P) := fun p => ⟨p, rfl⟩
  have fc : (mId P).ker = fa.range := by ext p; simp [fa]
  have fp : ∀ j : ℕ, IsZero (gHo (a0 k PUnit) (j + 1)) := fun j => cm k j
  let G : ∀ r, A2 k o r →ₗ[k] A2 k fa r := aO k o fa (1 : N →* PUnit) q
      (fun x => MonoidHom.mem_ker.mp (hex.symm ▸ ⟨x, rfl⟩))
  have fT : ∀ r p c, G r (aa k o q hq hex r p c) = aa k fa (mId P) fb fc r p (G r c) := by
    intro r p c; obtain ⟨e, rfl⟩ := hq p
    induction c using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single z a =>
      refine inductionOn z fun u => ?_
      simp only [G, aO, aa, lmapDomain_apply, mapDomain_single, bQ, Quotient.map'_mk'']
      have fF := bQ fa (mId P) fb fc r (q e) (fun i => q (u i))
      simp only [MonoidHom.id_apply] at fF; rw [fF]; simp [map_mul]
  have fV : ∃ H : ∀ r, A2 k fa r →ₗ[k] A2 k o r, (∀ r p c, H r (aa k fa (mId P) fb fc r p c) =
        aa k o q hq hex r p (H r c)) ∧ (∀ c, bo k o (H 0 c) = bo k fa c) ∧
      (∀ r c, aD k o r (H (r + 1) c) = H r (aD k fa r c)) := by
    have fl : ∀ r c, aa k o q hq hex r 1 c = c := fun _ c => by
      induction c using fIL with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single z a => simp [aa, cH]
    have fk : ∀ r fJ fI c, aa k o q hq hex r (fJ * fI) c =
        aa k o q hq hex r fJ (aa k o q hq hex r fI c) := fun _ _ _ c => by
      induction c using fIL with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single z a => simp [aa, bU]
    let z0 : A2 k o 0 := single (qMk _ fun _ => (1 : E)) 1
    let fB := ck k fa (mId P) fb fc 0 (aa k o q hq hex 0) (fl 0) (fk 0) (fun _ => z0)
    have fg : ∀ c, bo k o (fB.1 c) = bo k fa c := by
      rcases fB.2.2 with ⟨base, hbase⟩
      intro c
      induction c using fIL with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single z a =>
        have ha : single z a = a • single z (1 : k) := by simp
        obtain ⟨p, _, hLz⟩ := hbase z
        have fj : ∀ w, bo k o (aa k o q hq hex 0 p w) = bo k o w := fun w => by
          induction w using fIL with
          | zero => simp
          | add u v hu hv => simp [map_add, hu, hv]
          | single y b => simp [aa, bo]
        rw [ha, map_smul, map_smul, map_smul, hLz, fj]; simp [z0, bo]
    let fx : ∀ (m : ℕ) (prev : Σ' L : A2 k fa m →ₗ[k] A2 k o m,
          (∀ p c, L (aa k fa (mId P) fb fc m p c) = aa k o q hq hex m p (L c)) ∧ match m with
          | 0 => ∀ c, bo k o (L c) = bo k fa c
          | m' + 1 => ∀ x, aD k o m' (L (aD k fa (m' + 1) x)) = 0),
        {L' : A2 k fa (m + 1) →ₗ[k] A2 k o (m + 1) //
          (∀ p c, L' (aa k fa (mId P) fb fc (m + 1) p c) = aa k o q hq hex (m + 1) p (L' c)) ∧
          (∀ c, aD k o m (L' c) = prev.1 (aD k fa m c))} := fun m prev => by
      have fs : ∀ z : Ae fa (m + 1), ∃ w : A2 k o (m + 1),
            aD k o m w = prev.1 (aD k fa m (single z 1)) := fun z => by
        rcases m with _ | m'
        · exact cG k o fW _ (by rw [prev.2.2, eV])
        · exact c5 k o fW m' (fr m') _ (prev.2.2 _)
      let lf := ck k fa (mId P) fb fc (m + 1) (aa k o q hq hex (m + 1)) (fl (m + 1)) (fk (m + 1))
        (fun z => cCh (fs z))
      refine ⟨lf.1, lf.2.1, fun c => ?_⟩
      rcases lf.2.2 with ⟨base, hbase⟩
      induction c using fIL with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single z a =>
        have ha : single z a = a • single z (1 : k) := by simp
        obtain ⟨p, hzp, hLz⟩ := hbase z; rw [ha, map_smul, map_smul, map_smul, map_smul, hLz, bp,
          chS (fs (base z)), ← prev.2.1, ← bp]
        simp only [aa, lmapDomain_apply, mapDomain_single, ← hzp]
    let fm : ∀ r : ℕ, Σ' L : A2 k fa r →ₗ[k] A2 k o r, (∀ p c, L (aa k fa (mId P) fb fc r p c) =
            aa k o q hq hex r p (L c)) ∧ match r with
          | 0 => ∀ c, bo k o (L c) = bo k fa c
          | m' + 1 => ∀ x, aD k o m' (L (aD k fa (m' + 1) x)) = 0 :=
      Nat.rec ⟨fB.1, fB.2.1, fg⟩ fun m prev =>
        let st := fx m prev
        ⟨st.1, st.2.1, fun x => by rw [st.2.2, ed, map_zero]⟩
    exact ⟨fun r => (fm r).1, fun r => (fm r).2.1, fg, fun r => (fx r (fm r)).2.2⟩
  obtain ⟨H, fM, fO, fQ⟩ := fV
  have fy : ∀ {D C : Type} [Group D] [Group C] (d : D →* C) (l : C →* P) (fK : fIn d)
      (g : fSj l) (f : l.ker = d.range)
      (fU : ∀ j, IsZero (gHo (a0 k D) (j + 1)))
      (T : ∀ r, A2 k d r →ₗ[k] A2 k d r)
      (hT_eq : ∀ r p c, T r (aa k d l g f r p c) = aa k d l g f r p (T r c))
      (hT_aug : ∀ c, bo k d (T 0 c) = bo k d c)
      (hT_d : ∀ r c, aD k d r (T (r + 1) c) = T r (aD k d r c)),
      ∃ s : ∀ r, A2 k d r →ₗ[k] A2 k d (r + 1), (∀ r p c, s r (aa k d l g f r p c) =
          aa k d l g f (r + 1) p (s r c)) ∧ (∀ c, T 0 c - c = aD k d 0 (s 0 c)) ∧
        (∀ r c, T (r + 1) c - c = aD k d (r + 1) (s (r + 1) c) + s r (aD k d r c)) := by
    intro D C _ _ d l fK g f fU T hT_eq hT_aug hT_d
    have fu : ∀ r c, aa k d l g f r 1 c = c := fun r c => by
      induction c using fIL with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single z a => simp [aa, cH]
    have ft : ∀ r fJ fI c, aa k d l g f r (fJ * fI) c = aa k d l g f r fJ (aa k d l g f r fI c) :=
      fun r fJ fI c => by
        induction c using fIL with
        | zero => simp
        | add a b ha hb => simp [map_add, ha, hb]
        | single z a => simp [aa, bU]
    have fG : ∀ z : Ae d 0, ∃ w, aD k d 0 w = T 0 (single z 1) - single z 1 := fun z =>
      cG k d fK _ (by rw [map_sub, hT_aug, sub_self])
    let fo := ck k d l g f 0 (aa k d l g f 1) (fu 1) (ft 1) (fun z => cCh (fG z))
    have ff : ∀ c, T 0 c - c = aD k d 0 (fo.1 c) := by
      rcases fo.2.2 with ⟨base, hbase⟩
      intro c
      induction c using fIL with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add] at ha hb ⊢
        calc _ = (T 0 a - a) + (T 0 b - b) := by abel
          _ = _ := by rw [ha, hb]
      | single z a =>
        have ha : single z a = a • single z (1 : k) := by simp
        obtain ⟨p, hzp, hLz⟩ := hbase z
        have hzb : single z (1 : k) = aa k d l g f 0 p (single (base z) 1) := by simp [aa, ← hzp]
        rw [ha, map_smul, map_smul, map_smul, ← smul_sub, hLz, bp,
          chS (fG (base z)), map_sub, ← hT_eq, ← hzb]
    let fq : ∀ (m : ℕ) (prev : Σ' s : A2 k d m →ₗ[k] A2 k d (m + 1),
          (∀ p c, s (aa k d l g f m p c) = aa k d l g f (m + 1) p (s c)) ∧
          ∀ x, T m (aD k d m x) - aD k d m x = aD k d m (s (aD k d m x))),
        {s' : A2 k d (m + 1) →ₗ[k] A2 k d (m + 2) // (∀ p c, s' (aa k d l g f (m + 1) p c) =
            aa k d l g f (m + 2) p (s' c)) ∧ (∀ c, T (m + 1) c - c =
            aD k d (m + 1) (s' c) + prev.1 (aD k d m c))} := fun m prev => by
      have hl : ∀ z : Ae d (m + 1), ∃ w, aD k d (m + 1) w = T (m + 1) (single z 1) - single z 1 -
              prev.1 (aD k d m (single z 1)) := fun z => c5 k d fK m (fU m) _
          (by rw [map_sub, map_sub, hT_d, ← prev.2.2, sub_self])
      let lf := ck k d l g f (m + 1) (aa k d l g f (m + 2))
        (fu (m + 2)) (ft (m + 2)) (fun z => cCh (hl z))
      refine ⟨lf.1, lf.2.1, fun c => ?_⟩
      rcases lf.2.2 with ⟨base, hbase⟩
      induction c using fIL with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add] at ha hb ⊢
        calc _ = (T (m + 1) a - a) + (T (m + 1) b - b) := by abel
          _ = _ := by rw [ha, hb]; abel
      | single z a =>
        have ha : single z a = a • single z (1 : k) := by simp
        obtain ⟨p, hzp, hLz⟩ := hbase z
        have hzb : single z (1 : k) = aa k d l g f (m + 1) p (single (base z) 1) := by
          simp [aa, ← hzp]
        rw [ha, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub, ← smul_add,
          hLz, bp, chS (hl (base z)), hzb, hT_eq, bp, prev.2.1, map_sub, map_sub, sub_add_cancel]
    let fh : ∀ r : ℕ, Σ' s : A2 k d r →ₗ[k] A2 k d (r + 1), (∀ p c, s (aa k d l g f r p c) =
            aa k d l g f (r + 1) p (s c)) ∧
          ∀ x, T r (aD k d r x) - aD k d r x = aD k d r (s (aD k d r x)) :=
      Nat.rec ⟨fo.1, fo.2.1, fun x => ff _⟩ fun m prev =>
        let st := fq m prev
        ⟨st.1, st.2.1, fun x => by
          have h := st.2.2 (aD k d (m + 1) x); rwa [ed, map_zero, add_zero] at h⟩
    exact ⟨fun r => (fh r).1, fun r => (fh r).2.1, ff, fun r => (fq r (fh r)).2.2⟩
  have fP : ∀ c, bo k fa (G 0 c) = bo k o c := by
    intro c
    induction c using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single z a => refine inductionOn z fun u => ?_; simp [G, aO, bo]
  obtain ⟨sE, fw, _, fD⟩ := fy o q fW hq hex fr (fun r => (H r).comp (G r))
    (fun r p c => by simp [fT, fM])
    (fun c => by simp [fO, fP])
    (fun r c => by simp [fQ, c1, G])
  obtain ⟨sP, fv, _, fC⟩ := fy fa (mId P) fi fb fc fp (fun r => (G r).comp (H r))
    (fun r p c => by simp [fM, fT])
    (fun c => by simp [fP, fO])
    (fun r c => by simp [c1, G, fQ])
  rcases n with _ | m
  · exact b0 k q
  · rw [aC]; let F := fun r => d8 k fa (mId P) fb fc o q hq hex (H r) (fM r)
    let fA := fun r => d8 k o q hq hex o q hq hex (sE r) (fw r)
    let fz := fun r => d8 k fa (mId P) fb fc fa (mId P) fb fc (sP r) (fv r)
    have fe : ∀ {D C : Type} [Group D] [Group C] (d : D →* C) (r : ℕ), fSj (aj k d r) := by
      intro D C _ _ d r c
      induction c using fIL with
      | zero => exact ⟨0, by simp⟩
      | add a b ha hb =>
        rcases ha with ⟨a', rfl⟩; rcases hb with ⟨b', rfl⟩
        exact ⟨a' + b', map_add _ _ _⟩
      | single z a =>
        exact inductionOn z fun u => ⟨single (qMk _ u) a, by
          simp [aj, aO]⟩
    have fd : ∀ {D C : Type} [Group D] [Group C] (d : D →* C) (r : ℕ) (c : A2 k d (r + 1)),
        aD k (mId C) r (aj k d (r + 1) c) = aj k d r (aD k d r c) :=
      fun d r c => c1 k d (mId _) d (mId _) (fun _ => rfl) r c
    have t : ∀ r c, aj k fa r (G r c) = aO k (mId E) (mId P) q q (fun _ => rfl) r (aj k o r c) := by
      intro r c
      induction c using fIL with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single z a => refine inductionOn z fun u => ?_; simp [aj, G, aO]
    have fS : ∀ r c, aD k (mId E) r ((F (r + 1)).1 c) = (F r).1 (aD k (mId P) r c) := by
      intro r c; obtain ⟨c', rfl⟩ := fe fa (r + 1) c; rw [(F (r + 1)).2, fd, fQ, ← (F r).2, fd]
    refine ⟨fun x hx ⟨y, hy⟩ => ?_, fun y hy => ?_⟩
    · let xO := (a9 k E (m + 1)).symm x; let yO := (a9 k P (m + 2)).symm y
      have fH : aD k (mId E) m xO = 0 := by
        apply (a9 k E m).injective; rw [ap, apply_symm_apply, map_zero]; exact hx
      have hyO : aD k (mId P) (m + 1) yO = aO k (mId E) (mId P) q q (fun _ => rfl) (m + 1) xO := by
        apply (a9 k P (m + 1)).injective; rw [ap, aM, apply_symm_apply, apply_symm_apply, hy]
      obtain ⟨x', hx'⟩ := fe o (m + 1) xO; have h1 := cAg (aj k o (m + 1)) (fD m x')
      simp only [map_sub, map_add, LinearMap.comp_apply] at h1
      rw [← (F (m + 1)).2, t, hx', ← hyO, ← fS,
        show aj k o (m + 1) (aD k o (m + 1) (sE (m + 1) x')) =
          aD k (mId E) (m + 1) ((fA (m + 1)).1 xO) by
          rw [← hx', (fA (m + 1)).2, fd],
        ← (fA m).2, show aj k o m (aD k o m x') = 0 by rw [← fd, hx', fH], map_zero, add_zero] at h1
      refine ⟨a9 k E (m + 2) ((F (m + 2)).1 yO - (fA (m + 1)).1 xO), ?_⟩
      rw [← ap, map_sub, ← h1]
      have : aD k (mId E) (m + 1) ((F (m + 2)).1 yO) -
          (aD k (mId E) (m + 1) ((F (m + 2)).1 yO) - xO) = xO := by abel
      rw [this, apply_symm_apply]
    · let yO := (a9 k P (m + 1)).symm y
      have hyO : aD k (mId P) m yO = 0 := by
        apply (a9 k P m).injective; rw [ap, apply_symm_apply, map_zero]; exact hy
      let xO := (F (m + 1)).1 yO
      refine ⟨a9 k E (m + 1) xO, ?_, a9 k P (m + 2) ((fz (m + 1)).1 yO), ?_⟩
      · change a8 k E m _ = 0; rw [← ap, fS, hyO, map_zero, map_zero]
      · obtain ⟨y', hy'⟩ := fe fa (m + 1) yO; have h1 := cAg (aj k fa (m + 1)) (fC m y')
        simp only [map_sub, map_add, LinearMap.comp_apply] at h1
        rw [t, ← (F (m + 1)).2, hy', show aj k fa (m + 1) (aD k fa (m + 1) (sP (m + 1) y')) =
            aD k (mId P) (m + 1) ((fz (m + 1)).1 yO) by
            rw [← hy', (fz (m + 1)).2, fd],
          ← (fz m).2, show aj k fa m (aD k fa m y') = 0 by rw [← fd, hy', hyO],
          map_zero, add_zero] at h1
        rw [← ap, ← h1, map_sub, aM, apply_symm_apply]
private lemma de {B : Type} [Group B] (n : ℕ)
    (fq : ∀ j : ℕ, j < n → IsZero (gHo (a0 ℤ B) (j + 1)))
    (w : gHo (a0 ℤ (B × B)) (n + 1)) :
    w = gHm (A := a0 ℤ B) (B := a0 ℤ (B × B)) (MonoidHom.inl B B) (𝟙 _) (n + 1)
          (gHm (A := a0 ℤ (B × B)) (B := a0 ℤ B) (fst B B) (𝟙 _) (n + 1) w) +
        gHm (A := a0 ℤ B) (B := a0 ℤ (B × B)) (MonoidHom.inr B B) (𝟙 _) (n + 1)
          (gHm (A := a0 ℤ (B × B)) (B := a0 ℤ B) (snd B B) (𝟙 _) (n + 1) w) := by
  let d : B →* B × B := MonoidHom.inl B B; let q : B × B →* B := snd B B
  have g : fIn d := fun a b h => cAg Prod.fst h
  have hq : fSj q := fun b => ⟨(1, b), rfl⟩
  have hex : q.ker = d.range := by
    ext ⟨a, b⟩
    simp only [MonoidHom.mem_ker, MonoidHom.mem_range, d, q, MonoidHom.inl_apply, Prod.mk.injEq]
    exact ⟨fun hb => ⟨a, rfl, hb.symm⟩, fun ⟨x, _, hb⟩ => hb.symm⟩
  let fa : B × B →* B × B := (MonoidHom.inr B B).comp (snd B B)
  let T : ∀ r, A2 ℤ d r →ₗ[ℤ] A2 ℤ d r := aO ℤ d d 1 fa (fun _ => rfl)
  have fl : ∀ r p c, T r (aa ℤ d q hq hex r p c) = aa ℤ d q hq hex r p (T r c) := by
    intro r p c
    induction c using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single z a =>
      refine inductionOn z fun u => ?_
      have hp : p = q (1, p) := rfl
      conv_lhs => rw [hp]
      conv_rhs => rw [hp]
      simp only [T, aO, aa, lmapDomain_apply, mapDomain_single, bQ, Quotient.map'_mk'']
      have fK : (fun i => fa ((1, p) * u i)) = fun i => (1, p) * fa (u i) :=
        funext fun i => by rw [map_mul]; rfl
      exact cAg (fun w => single (qMk (ag d r) w) a) fK
  have fs : ∀ c, bo ℤ d (T 0 c) = bo ℤ d c := by
    intro c
    induction c using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single z a => refine inductionOn z fun u => ?_; simp [T, aO, bo]
  have fk : ∀ r c, aa ℤ d q hq hex r 1 c = c := fun r c => by
    induction c using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single z a => simp [aa, cH]
  have fj : ∀ r f e c, aa ℤ d q hq hex r (f * e) c =
      aa ℤ d q hq hex r f (aa ℤ d q hq hex r e c) := fun r f e c => by
    induction c using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single z a => simp [aa, bU]
  have fv : ∀ r : ℕ, r ≤ n → ∃ s : ∀ i ≤ r, A2 ℤ d i →ₗ[ℤ] A2 ℤ d (i + 1),
        (∀ i (hi : i ≤ r) p c, s i hi (aa ℤ d q hq hex i p c) =
          aa ℤ d q hq hex (i + 1) p (s i hi c)) ∧
        (∀ (h0 : 0 ≤ r) c, T 0 c - c = aD ℤ d 0 (s 0 h0 c)) ∧
        (∀ j (hj : j + 1 ≤ r) c, T (j + 1) c - c =
          aD ℤ d (j + 1) (s (j + 1) hj c) + s j (Nat.le_of_succ_le hj) (aD ℤ d j c)) := by
    intro r hr
    induction r with
    | zero =>
      have hl : ∀ z : Ae d 0, ∃ v, aD ℤ d 0 v = T 0 (single z 1) - single z 1 := fun z =>
        cG ℤ d g _ (by rw [map_sub, fs, sub_self])
      let lf := ck ℤ d q hq hex 0 (aa ℤ d q hq hex 1) (fk 1) (fj 1) (fun z => cCh (hl z))
      refine ⟨fun i hi => by cases Nat.eq_zero_of_le_zero hi; exact lf.1,
        fun i hi => by cases Nat.eq_zero_of_le_zero hi; exact lf.2.1,
        fun _ c => ?_, fun j hj => by omega⟩
      obtain ⟨base, hbase⟩ := lf.2.2
      induction c using fIL with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add] at ha hb ⊢
        calc _ = (T 0 a - a) + (T 0 b - b) := by abel
          _ = _ := by rw [ha, hb]
      | single z a =>
        have ha : single z a = a • single z (1 : ℤ) := by simp
        obtain ⟨p, hzp, hLz⟩ := hbase z
        have hzb : single z (1 : ℤ) = aa ℤ d q hq hex 0 p (single (base z) 1) := by simp [aa, ← hzp]
        rw [ha, map_smul, map_smul, map_smul, ← smul_sub, hLz, bp,
          chS (hl (base z)), map_sub, ← fl, ← hzb]
    | succ m ih =>
      obtain ⟨s, hs_eq, hs0, hsj⟩ := ih (Nat.le_of_succ_le hr)
      have fJ : m < n := Nat.lt_of_succ_le hr; have fe : m ≤ m := le_refl m
      have hl : ∀ z : Ae d (m + 1), ∃ v, aD ℤ d (m + 1) v = T (m + 1) (single z 1) - single z 1 -
              s m fe (aD ℤ d m (single z 1)) := by
        intro z; apply c5 ℤ d g m (fq m fJ)
        rw [map_sub, map_sub, show aD ℤ d m (T (m + 1) _) = T m (aD ℤ d m _) from
          c1 ℤ d d _ _ _ m _]
        rcases m with _ | m'
        · rw [← hs0 (Nat.zero_le 0), sub_self]
        · have hp := hsj m' (le_refl _) (aD ℤ d (m' + 1) (single z 1))
          rw [ed, map_zero, add_zero] at hp; rw [← hp, sub_self]
      let lf := ck ℤ d q hq hex (m + 1) (aa ℤ d q hq hex (m + 2))
        (fk (m + 2)) (fj (m + 2)) (fun z => cCh (hl z))
      let s' : ∀ i ≤ m + 1, A2 ℤ d i →ₗ[ℤ] A2 ℤ d (i + 1) := fun i hi => if h : i ≤ m then s i h
        else (show i = m + 1 by omega) ▸ lf.1
      refine ⟨s', fun i hi p c => ?_, fun h0 c => ?_, fun j hj c => ?_⟩
      · dsimp only [s']; split_ifs with h
        · exact hs_eq i h p c
        · cases (show i = m + 1 by omega); exact lf.2.1 p c
      · dsimp only [s']; rw [dif_pos (Nat.zero_le m)]; exact hs0 (Nat.zero_le m) c
      · by_cases fA : j + 1 ≤ m
        · dsimp only [s']; rw [dif_pos fA, dif_pos (Nat.le_of_succ_le fA)]; exact hsj j fA c
        · have fB : j = m := by omega
          subst fB; have fz : ¬ j + 1 ≤ j := by omega
          have fx : s' (j + 1) hj = lf.1 := by simp [s', fz]
          have fG : s' j (Nat.le_of_succ_le hj) = s j fe := by simp [s']
          rw [fx, fG]; rcases lf.2.2 with ⟨base, hbase⟩
          induction c using fIL with
          | zero => simp
          | add a b ha hb =>
            simp only [map_add] at ha hb ⊢
            calc _ = (T (j + 1) a - a) + (T (j + 1) b - b) := by abel
              _ = _ := by rw [ha, hb]; abel
          | single z a =>
            have ha : single z a = a • single z (1 : ℤ) := by simp
            obtain ⟨p, hzp, hLz⟩ := hbase z
            have hzb : single z (1 : ℤ) = aa ℤ d q hq hex (j + 1) p (single (base z) 1) := by
              simp [aa, ← hzp]
            rw [ha, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub, ← smul_add,
              hLz, bp, chS (hl (base z)), hzb, fl, bp, hs_eq j fe, map_sub, map_sub, sub_add_cancel]
  obtain ⟨s, hs_eq, hs0, hsj⟩ := fv n (le_refl n); let sn := s n (le_refl n)
  let fH := d8 ℤ d q hq hex d q hq hex sn (hs_eq n (le_refl n))
  suffices hsurj_ker : ∃ u : gHo (a0 ℤ B) (n + 1), w - gHm (A := a0 ℤ B) (B := a0 ℤ (B × B))
            (MonoidHom.inr B B) (𝟙 _) (n + 1)
            (gHm (A := a0 ℤ (B × B)) (B := a0 ℤ B) (snd B B) (𝟙 _) (n + 1) w) =
        gHm (A := a0 ℤ B) (B := a0 ℤ (B × B)) (MonoidHom.inl B B) (𝟙 _) (n + 1) u by
    obtain ⟨u, hu⟩ := hsurj_ker
    have fu : w = gHm (A := a0 ℤ B) (B := a0 ℤ (B × B)) (MonoidHom.inl B B) (𝟙 _) (n + 1) u +
        gHm (A := a0 ℤ B) (B := a0 ℤ (B × B)) (MonoidHom.inr B B) (𝟙 _) (n + 1)
          (gHm (A := a0 ℤ (B × B)) (B := a0 ℤ B) (snd B B) (𝟙 _) (n + 1) w) := eq_add_of_sub_eq hu
    have fm := cAg (gHm (A := a0 ℤ (B × B)) (B := a0 ℤ B) (fst B B) (𝟙 _) (n + 1)) fu
    rw [map_add] at fm
    have fp : gHm (A := a0 ℤ B) (B := a0 ℤ (B × B)) (MonoidHom.inl B B) (𝟙 _) (n + 1) ≫
        gHm (A := a0 ℤ (B × B)) (B := a0 ℤ B) (fst B B) (𝟙 _) (n + 1) = 𝟙 _ := by
      rw [← aT]; exact groupHomology.map_id (n + 1)
    have fo : ∀ v : gHo (a0 ℤ B) (n + 1), gHm (A := a0 ℤ (B × B)) (B := a0 ℤ B)
          (fst B B) (𝟙 _) (n + 1)
          (gHm (A := a0 ℤ B) (B := a0 ℤ (B × B)) (MonoidHom.inr B B) (𝟙 _) (n + 1) v) = 0 := by
      intro v; have hc := aT ℤ (MonoidHom.inr B B) (fst B B) (n + 1)
      have h1 : (fst B B).comp (MonoidHom.inr B B) = 1 := rfl; rw [h1] at hc
      exact (lcf (hc.symm) v).trans (eg ℤ n v)
    have fg : gHm (A := a0 ℤ (B × B)) (B := a0 ℤ B) (fst B B) (𝟙 _) (n + 1)
        (gHm (A := a0 ℤ B) (B := a0 ℤ (B × B)) (MonoidHom.inl B B) (𝟙 _) (n + 1) u) = u :=
      lcf (fp) u
    rw [fg, fo, add_zero] at fm; rwa [fm]
  obtain ⟨z, hz, rfl⟩ := ae (n + 1) w; let zO := (a9 ℤ (B × B) (n + 1)).symm z
  have fI : aD ℤ (mId (B × B)) n zO = 0 := by
    apply (a9 ℤ (B × B) n).injective; rw [ap, apply_symm_apply, map_zero]; exact hz
  have ff : ∃ z' : A2 ℤ d (n + 1), aj ℤ d (n + 1) z' = zO := by
    induction zO using fIL with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      rcases ha with ⟨a', rfl⟩; rcases hb with ⟨b', rfl⟩; exact ⟨a' + b', map_add _ _ _⟩
    | single o a => exact inductionOn o fun v => ⟨single (qMk _ v) a, by simp [aj, aO]⟩
  obtain ⟨z', hz'⟩ := ff; let fw : A2 ℤ d (n + 1) := z' - T (n + 1) z' + sn (aD ℤ d n z')
  have fD : aD ℤ d n fw = 0 := by
    dsimp [fw, sn]
    rw [map_add, map_sub, show aD ℤ d n (T (n + 1) z') = T n (aD ℤ d n z') from c1 ℤ d d _ _ _ n z']
    rcases n with _ | m
    · rw [← hs0 (le_refl 0) (aD ℤ d 0 z')]; abel
    · have hp := hsj m (le_refl _) (aD ℤ d (m + 1) z'); rw [ed, map_zero, add_zero] at hp
      have : aD ℤ d (m + 1) (s (m + 1) (le_refl _) (aD ℤ d (m + 1) z')) =
          T (m + 1) (aD ℤ d (m + 1) z') - aD ℤ d (m + 1) z' := hp.symm
      rw [this]; abel
  obtain ⟨cB, bO, fF, fi⟩ := cl ℤ d g n fw fD; refine ⟨a6 (n + 1) cB fF, ?_⟩
  rw [ad, ad, ad]
  have fb : A1 ℤ (B × B) (n + 1)
      (z - a7 ℤ (MonoidHom.inr B B) (n + 1) (a7 ℤ (snd B B) (n + 1) z)) := by
    change a8 ℤ (B × B) n _ = 0
    rw [map_sub, aI, aI, show a8 ℤ (B × B) n z = 0 from hz, map_zero, map_zero, sub_zero]
  rw [← ao (n + 1) z _ hz (af _ (af _ hz)) fb]
  have fh : A1 ℤ (B × B) (n + 1)
      ((z - a7 ℤ (MonoidHom.inr B B) (n + 1) (a7 ℤ (snd B B) (n + 1) z)) -
        a7 ℤ (MonoidHom.inl B B) (n + 1) cB) := by
    change a8 ℤ (B × B) n _ = 0; rw [map_sub, show a8 ℤ (B × B) n _ = 0 from fb, aI,
      show a8 ℤ B n cB = 0 from fF, map_zero, sub_zero]
  rw [← sub_eq_zero, ← ao (n + 1) _ _ fb (af _ fF) fh, a5]
  refine ⟨a9 ℤ (B × B) (n + 2) (aj ℤ d (n + 2) bO), ?_⟩
  have fc := cAg (aj ℤ d (n + 1)) fi; have fy : aj ℤ d (n + 1) (sn (aD ℤ d n z')) = 0 := by
    rw [← fH.2]; have hd : aj ℤ d n (aD ℤ d n z') = aD ℤ (mId (B × B)) n zO := by
      rw [← hz']; exact (c1 ℤ d (mId (B × B)) d _ _ n z').symm
    rw [hd, fI, map_zero]
  have fr : ∀ x : A2 ℤ d (n + 1), aj ℤ d (n + 1) (T (n + 1) x) =
      aO ℤ (mId (B × B)) (mId (B × B)) fa fa
        (fun _ => rfl) (n + 1) (aj ℤ d (n + 1) x) := fun x => by
    induction x using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single o a => refine inductionOn o fun v => ?_; simp [aj, T, aO]
  have ft : aj ℤ d (n + 1) (aO ℤ (mId B) d (mId B) d (fun _ => rfl) (n + 1)
        ((a9 ℤ B (n + 1)).symm cB)) = aO ℤ (mId B) (mId (B × B)) d d (fun _ => rfl) (n + 1)
        ((a9 ℤ B (n + 1)).symm cB) := by
    generalize (a9 ℤ B (n + 1)).symm cB = y
    induction y using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single o a => refine inductionOn o fun v => ?_; simp [aj, aO]
  dsimp [fw] at fc; rw [map_add, map_sub, fr z', hz', fy, add_zero, map_add, ft,
    show aj ℤ d (n + 1) (aD ℤ d (n + 1) bO) = aD ℤ (mId (B × B)) (n + 1) (aj ℤ d (n + 2) bO) from
      (c1 ℤ d (mId (B × B)) d _ _ (n + 1) bO).symm] at fc
  have fC := cAg (a9 ℤ (B × B) (n + 1)) fc
  rw [map_sub, map_add, apply_symm_apply, aM, apply_symm_apply, aM, apply_symm_apply, ap] at fC
  have fd : a7 ℤ fa (n + 1) z = a7 ℤ (MonoidHom.inr B B) (n + 1) (a7 ℤ (snd B B) (n + 1) z) := by
    rw [a7, a7, a7, lmapDomain_apply, lmapDomain_apply, lmapDomain_apply, ← mapDomain_comp]; rfl
  rw [fd] at fC; change a8 ℤ (B × B) (n + 1) _ = _
  calc a8 ℤ (B × B) (n + 1) (a9 ℤ (B × B) (n + 2) (aj ℤ d (n + 2) bO)) = a7 ℤ d (n + 1) cB +
          a8 ℤ (B × B) (n + 1) (a9 ℤ (B × B) (n + 2) (aj ℤ d (n + 2) bO)) -
          a7 ℤ d (n + 1) cB := by abel
    _ = _ := by rw [← fC]
private def bb (g : Perm (ℕ × ℕ)) (N : ℕ) : Prop := ∀ k m : ℕ, N ≤ k → g (k, m) = (k, m)
private lemma du {g : Perm (ℕ × ℕ)} {M N : ℕ}
    (hg : bb g M) (h : M ≤ N) : bb g N := fun k m hk => hg k m (le_trans h hk)
private lemma dU {g : Perm (ℕ × ℕ)} {N k m : ℕ}
    (hg : bb g N) (hk : k < N) : (g (k, m)).1 < N := by
  by_contra fb; have fa := hg (g (k, m)).1 (g (k, m)).2 (not_lt.mp fb)
  have heq : (k, m) = g (k, m) := g.injective (by simpa using fa.symm)
  have fc : k = (g (k, m)).1 := cAg Prod.fst heq; omega
private lemma dD {g : Perm (ℕ × ℕ)} {N : ℕ}
    (hg : bb g N) : bb g⁻¹ N := fun k m hk => g.injective (by simpa using (hg k m hk).symm)
private def ac : Subgroup (Perm (ℕ × ℕ)) where
  carrier := {g | ∃ N : ℕ, bb g N}
  mul_mem' := by
    rintro a b ⟨Na, ha⟩ ⟨Nb, hb⟩; refine ⟨max Na Nb, fun k m hk => ?_⟩
    change a (b (k, m)) = (k, m)
    rw [hb k m (le_trans (le_max_right _ _) hk), ha k m (le_trans (le_max_left _ _) hk)]
  one_mem' := ⟨0, fun _ _ _ => rfl⟩
  inv_mem' := by rintro a ⟨Na, ha⟩; exact ⟨Na, dD ha⟩
private abbrev aF (r s : ℕ) : ℕ := nPr r s
private abbrev am (m : ℕ) : ℕ × ℕ := nUp m
private def d5 (P : ℕ → Bool) (g : Perm (ℕ × ℕ)) : Perm (ℕ × ℕ) where
  toFun p :=
    let rs := am p.2
    if P rs.1 then
      let q := g (p.1, rs.2)
      (q.1, aF rs.1 q.2)
    else p
  invFun p :=
    let rs := am p.2
    if P rs.1 then
      let q := g.symm (p.1, rs.2)
      (q.1, aF rs.1 q.2)
    else p
  left_inv p := by
    dsimp only; by_cases h : P (am p.2).1
    · simp [h, aF, am, unpair_pair, pair_unpair]
    · simp [h]
  right_inv p := by
    dsimp only; by_cases h : P (am p.2).1
    · simp [h, aF, am, unpair_pair, pair_unpair]
    · simp [h]
private lemma aP (P : ℕ → Bool) {g : Perm (ℕ × ℕ)} {N : ℕ}
    (hg : bb g N) : bb (d5 P g) N := by
  intro k m hk; dsimp [d5]; split_ifs
  · rw [hg k (am m).2 hk]; simp [aF, am, pair_unpair]
  · rfl
private def dE (P : ℕ → Bool) : ac →* ac where
  toFun g := ⟨d5 P g.1, let ⟨N, hN⟩ := g.2; ⟨N, aP P hN⟩⟩
  map_one' := by
    apply sbE; apply Equiv.ext; rintro ⟨k, m⟩
    change (if P (am m).1 = true then (k, aF (am m).1 ((am m).2)) else (k, m)) = (k, m)
    split_ifs <;> simp [aF, am, pair_unpair]
  map_mul' a b := by
    apply sbE; apply Equiv.ext; rintro ⟨k, m⟩; dsimp [d5]; by_cases h : P (am m).1 <;>
      simp [h, aF, am, unpair_pair]
private def bV : ac →* ac := dE (fun _ => true)
private def aw : ac →* ac := dE (fun r => match r with | 0 => true | _ + 1 => false)
private def ah : ac →* ac := dE (fun r => match r with | 0 => false | _ + 1 => true)
private lemma e5 (a b : ac) :
    aw a * ah b = ah b * aw a := by
  apply sbE; apply Equiv.ext; rintro ⟨k, m⟩
  change (aw a).1 ((ah b).1 (k, m)) = (ah b).1 ((aw a).1 (k, m))
  have hs0 : ∀ (x : ac) (k' m' : ℕ), (aw x).1 (k', m') = if (nUp m').1 = 0 then
        ((x.1 (k', (nUp m').2)).1, nPr 0 (x.1 (k', (nUp m').2)).2)
      else (k', m') := fun x k' m' => by
    change (if (match (nUp m').1 with | 0 => true | _ + 1 => false) = true then
      ((x.1 (k', (nUp m').2)).1, nPr (nUp m').1 (x.1 (k', (nUp m').2)).2) else (k', m')) = _
    rcases (nUp m').1 with _ | _ <;> simp
  have hs1 : ∀ (x : ac) (k' m' : ℕ), (ah x).1 (k', m') = if 1 ≤ (nUp m').1 then
        ((x.1 (k', (nUp m').2)).1, nPr (nUp m').1 (x.1 (k', (nUp m').2)).2)
      else (k', m') := fun x k' m' => by
    change (if (match (nUp m').1 with | 0 => false | _ + 1 => true) = true then
      ((x.1 (k', (nUp m').2)).1, nPr (nUp m').1 (x.1 (k', (nUp m').2)).2) else (k', m')) = _
    rcases (nUp m').1 with _ | _ <;> simp
  rw [hs1, hs0]; rcases h : (nUp m).1 with _ | r <;> simp [hs0, hs1, h, unpair_pair]
private lemma cD (a : ac) :
    aw a * ah a = bV a := by
  apply sbE; apply Equiv.ext; rintro ⟨k, m⟩
  change (aw a).1 ((ah a).1 (k, m)) = ((a.1 (k, (nUp m).2)).1, nPr (nUp m).1 (a.1 (k, (nUp m).2)).2)
  have hs0 : ∀ (k' m' : ℕ), (aw a).1 (k', m') = if (nUp m').1 = 0 then
        ((a.1 (k', (nUp m').2)).1, nPr 0 (a.1 (k', (nUp m').2)).2)
      else (k', m') := fun k' m' => by
    change (if (match (nUp m').1 with | 0 => true | _ + 1 => false) = true then
      ((a.1 (k', (nUp m').2)).1, nPr (nUp m').1 (a.1 (k', (nUp m').2)).2) else (k', m')) = _
    rcases (nUp m').1 with _ | _ <;> simp
  have fa : (ah a).1 (k, m) = if (match (nUp m).1 with | 0 => false | _ + 1 => true) = true then
        ((a.1 (k, (nUp m).2)).1, nPr (nUp m).1 (a.1 (k, (nUp m).2)).2)
      else (k, m) := rfl
  rw [fa]; rcases h : (nUp m).1 with _ | r <;> simp [hs0, h, unpair_pair]
private def ez (N : ℕ) : Fin (N + 1) × ℕ ≃ ℕ where
  toFun p := p.2 * (N + 1) + p.1.1
  invFun m := (⟨m % (N + 1), Nat.mod_lt m (Nat.succ_pos N)⟩, m / (N + 1))
  left_inv := fun ⟨⟨i, hi⟩, q⟩ => by
    have h1 : (q * (N + 1) + i) % (N + 1) = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    have h2 : (q * (N + 1) + i) / (N + 1) = q := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos N), Nat.div_eq_of_lt hi, zero_add]
    ext <;> simp [h1, h2]
  right_inv m := by
    dsimp
    linarith [Nat.div_add_mod m (N + 1)]
private def eX : ℕ ⊕ ℕ ≃ ℕ where
  toFun
    | Sum.inl a => 2 * a
    | Sum.inr a => 2 * a + 1
  invFun m := if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr (m / 2)
  left_inv x := by
    rcases x with a | a
    · simp
    · change (if (2 * a + 1) % 2 = 0 then Sum.inl _ else Sum.inr ((2 * a + 1) / 2)) = Sum.inr a
      rw [if_neg (by omega)]; congr 1; omega
  right_inv m := by dsimp; by_cases h : m % 2 = 0 <;> simp [h] <;> omega
private def cq (N : ℕ) : (Fin (N + 1) × ℕ × ℕ) ⊕ ℕ ≃ ℕ := (sumCongr
    ((Equiv.prodAssoc (Fin (N + 1)) ℕ ℕ).symm.trans
      (((ez N).prodCongr (eRf ℕ)).trans Nat.pairEquiv))
    (eRf ℕ)).trans eX
private def bm (N : ℕ) : Perm (ℕ × ℕ) where
  toFun p := if hk : p.1 < N + 1 then (p.1, aF 0 p.2) else if p.1 = N + 1 then
      match (cq N).symm p.2 with
      | Sum.inl (i, r, s) => (i.1, aF (r + 1) s)
      | Sum.inr m => (N + 1, m)
    else p
  invFun p := if hk : p.1 < N + 1 then match (am p.2).1 with
      | 0 => (p.1, (am p.2).2)
      | r + 1 => (N + 1, cq N (Sum.inl (⟨p.1, hk⟩, r, (am p.2).2)))
    else if p.1 = N + 1 then (N + 1, cq N (Sum.inr p.2))
    else p
  left_inv := fun ⟨k, m⟩ => by
    dsimp only; by_cases hk : k < N + 1
    · simp [hk, aF, am, unpair_pair]
    · by_cases heq : k = N + 1
      · subst heq; simp only [hk, ↓reduceDIte, ↓reduceIte]
        rcases h : (cq N).symm m with ⟨i, r, s⟩ | t
        · simp only [i.2, ↓reduceDIte, aF, am, unpair_pair]
          exact pEx rfl ((symm_apply_eq (cq N)).mp h).symm
        · have hnlt : ¬ N + 1 < N + 1 := Nat.lt_irrefl _; simp only [hnlt, ↓reduceDIte, ↓reduceIte]
          exact pEx rfl ((symm_apply_eq (cq N)).mp h).symm
      · simp [hk, heq]
  right_inv := fun ⟨k, m⟩ => by
    dsimp only; by_cases hk : k < N + 1
    · simp only [hk, ↓reduceDIte]; rcases hr : (am m).1 with _ | r
      · simp only [hk, ↓reduceDIte]; refine pEx rfl ?_
        have hp := pair_unpair m; change aF (am m).1 (am m).2 = m at hp; rwa [hr] at hp
      · have hnlt : ¬ N + 1 < N + 1 := Nat.lt_irrefl _
        simp only [hnlt, ↓reduceDIte, ↓reduceIte, Equiv.symm_apply_apply]; refine pEx rfl ?_
        have hp := pair_unpair m; change aF (am m).1 (am m).2 = m at hp; rwa [hr] at hp
    · by_cases heq : k = N + 1
      · subst heq; simp
      · simp [hk, heq]
private def cn (N : ℕ) : ac := ⟨bm N, N + 2, fun k m hk => by
    have h1 : ¬ k < N + 1 := by omega
    have h2 : k ≠ N + 1 := by omega
    dsimp only [bm, Equiv.coe_fn_mk]; rw [dif_neg h1, if_neg h2]⟩
private lemma cV (N : ℕ) (g : ac)
    (hg : bb g.1 (N + 1)) :
    cn N * g * (cn N)⁻¹ = aw g := by
  apply sbE; apply Equiv.ext; rintro ⟨k, m⟩
  change bm N (g.1 ((bm N).symm (k, m))) = (aw g).1 (k, m); by_cases hk : k < N + 1
  · rcases hr : (am m).1 with _ | r
    · have hinv : (bm N).symm (k, m) = (k, (am m).2) := by
        dsimp only [bm, Equiv.coe_fn_symm_mk]; rw [dif_pos hk, hr]
      rw [hinv]; have hlt : (g.1 (k, (am m).2)).1 < N + 1 := dU hg hk
      dsimp only [bm, Equiv.coe_fn_mk]; rw [dif_pos hlt]
      have hrhs : (aw g).1 (k, m) =
          if (match (am m).1 with | 0 => true | _ + 1 => false) = true then
            ((g.1 (k, (am m).2)).1, aF (am m).1 (g.1 (k, (am m).2)).2)
          else (k, m) := rfl
      rw [hrhs, hr]; rfl
    · have hinv : (bm N).symm (k, m) = (N + 1, cq N (Sum.inl (⟨k, hk⟩, r, (am m).2))) := by
        dsimp only [bm, Equiv.coe_fn_symm_mk]; rw [dif_pos hk, hr]
      rw [hinv, hg (N + 1) _ (le_refl _)]; dsimp only [bm, Equiv.coe_fn_mk]
      rw [dif_neg (Nat.lt_irrefl _), if_pos rfl, Equiv.symm_apply_apply]
      have hrhs : (aw g).1 (k, m) =
          if (match (am m).1 with | 0 => true | _ + 1 => false) = true then
            ((g.1 (k, (am m).2)).1, aF (am m).1 (g.1 (k, (am m).2)).2)
          else (k, m) := rfl
      rw [hrhs, hr]; simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]; refine ⟨trivial, ?_⟩
      have hp := pair_unpair m; change aF (am m).1 (am m).2 = m at hp; rwa [hr] at hp
  · by_cases heq : k = N + 1
    · subst heq
      have hinv : (bm N).symm (N + 1, m) = (N + 1, cq N (Sum.inr m)) := by
        dsimp only [bm, Equiv.coe_fn_symm_mk]; rw [dif_neg hk, if_pos rfl]
      rw [hinv, hg (N + 1) _ (le_refl _)]; dsimp only [bm, Equiv.coe_fn_mk]
      rw [dif_neg hk, if_pos rfl, Equiv.symm_apply_apply]
      exact (aP (fun r => match r with | 0 => true | _ + 1 => false) hg (N + 1) m (le_refl _)).symm
    · have hinv : (bm N).symm (k, m) = (k, m) := by
        dsimp only [bm, Equiv.coe_fn_symm_mk]; rw [dif_neg hk, if_neg heq]
      have fa : N + 1 ≤ k := by omega
      have fb : bm N (k, m) = (k, m) := by
        dsimp only [bm, Equiv.coe_fn_mk]; rw [dif_neg hk, if_neg heq]
      rw [hinv, hg k m fa, fb]
      exact (aP (fun r => match r with | 0 => true | _ + 1 => false) hg k m fa).symm
private def bL (N : ℕ) : ℕ × Fin (N + 1) × ℕ ≃ ℕ := (prodCongr (eRf ℕ) (ez N)).trans Nat.pairEquiv
private def bc (N : ℕ) : {p : ℕ × ℕ // p.1 < N + 2} ≃ ℤ × Fin (N + 1) × ℕ where
  toFun q := if hk : q.1.1 < N + 1 then
      let rs := am q.1.2
      (Int.ofNat rs.1, ⟨q.1.1, hk⟩, rs.2)
    else
      let fa := (bL N).symm q.1.2
      (Int.negSucc fa.1, fa.2.1, fa.2.2)
  invFun z := match z.1 with
    | Int.ofNat r => ⟨(z.2.1.1, aF r z.2.2), Nat.lt_succ_of_lt z.2.1.2⟩
    | Int.negSucc t => ⟨(N + 1, bL N (t, z.2.1, z.2.2)), Nat.lt_succ_self _⟩
  left_inv := fun ⟨⟨k, m⟩, hlt⟩ => by
    ext : 1; dsimp only; by_cases hk : k < N + 1
    · simp [hk, aF, am, pair_unpair]
    · have heq : k = N + 1 := by omega
      subst heq; simp
  right_inv := fun ⟨z, i, s⟩ => by
    rcases z with r | t
    · simp [i.2, aF, am, unpair_pair]
    · simp
private def bR (N : ℕ) : Perm {p : ℕ × ℕ // p.1 < N + 2} := (bc N).trans
    (((Equiv.subRight (1 : ℤ)).prodCongr (eRf (Fin (N + 1) × ℕ))).trans (bc N).symm)
private def bz (N : ℕ) : Perm (ℕ × ℕ) := (bR N).extendDomain (eRf _)
private lemma dj (N : ℕ) {p : ℕ × ℕ} (hp : p.1 < N + 2) :
    bz N p = (bR N ⟨p, hp⟩).1 := by
  exact Equiv.Perm.extendDomain_apply_subtype (bR N) (eRf {q : ℕ × ℕ // q.1 < N + 2}) hp
private lemma ep (N : ℕ) {p : ℕ × ℕ} (hp : p.1 < N + 2) :
    (bz N).symm p = ((bR N).symm ⟨p, hp⟩).1 := by
  change (bz N)⁻¹ p = _; have hinv : (bz N)⁻¹ = ((bR N)⁻¹).extendDomain (eRf _) := by simp [bz]
  rw [hinv]
  exact Equiv.Perm.extendDomain_apply_subtype (bR N)⁻¹ (eRf {q : ℕ × ℕ // q.1 < N + 2}) hp
private lemma dM (N : ℕ) {p : ℕ × ℕ} (hp : N + 2 ≤ p.1) :
    bz N p = p := Equiv.Perm.extendDomain_apply_not_subtype (bR N) (eRf _) (by omega)
private def cM (N : ℕ) : ac := ⟨bz N, N + 2, fun _ _ hk => dM N hk⟩
private lemma cy (N : ℕ) (g : ac)
    (hg : bb g.1 (N + 1)) :
    cM N * ah g * (cM N)⁻¹ = bV g := by
  apply sbE; apply Equiv.ext; rintro ⟨k, m⟩
  change bz N ((ah g).1 ((bz N).symm (k, m))) = (bV g).1 (k, m); by_cases hlt : k < N + 2
  · rw [ep N hlt]; set q : {p : ℕ × ℕ // p.1 < N + 2} := ⟨(k, m), hlt⟩
    rcases hbq : bc N q with ⟨z, i, s⟩
    have hq : q = (bc N).symm (z, i, s) := (Equiv.eq_symm_apply (bc N)).mpr hbq
    have fe : (bR N).symm q = (bc N).symm (z + 1, i, s) := by simp [hq, bR]
    rw [fe]; rcases z with r | t
    · have hz1 : (Int.ofNat r : ℤ) + 1 = Int.ofNat (r + 1) := rfl; rw [hz1]
      change bz N ((ah g).1 (i.1, aF (r + 1) s)) = (bV g).1 q.1
      have hact : (ah g).1 (i.1, aF (r + 1) s) =
          ((g.1 (i.1, s)).1, aF (r + 1) (g.1 (i.1, s)).2) := by
        simp [ah, dE, d5, aF, am, unpair_pair]
      rw [hact]; have hgi : (g.1 (i.1, s)).1 < N + 1 := dU hg i.2
      have fa : (g.1 (i.1, s)).1 < N + 2 := Nat.lt_succ_of_lt hgi
      rw [dj N (p := ((g.1 (i.1, s)).1, aF (r + 1) (g.1 (i.1, s)).2)) fa]
      have hbelt : bc N ⟨((g.1 (i.1, s)).1, aF (r + 1) (g.1 (i.1, s)).2), fa⟩ =
          (Int.ofNat (r + 1), ⟨(g.1 (i.1, s)).1, hgi⟩, (g.1 (i.1, s)).2) := by
        dsimp only [bc, Equiv.coe_fn_mk]; rw [dif_pos hgi]; simp [aF, am, unpair_pair]
      have fc : (Int.ofNat (r + 1) : ℤ) - 1 = Int.ofNat r := by
        change ((r : ℤ) + 1) - 1 = (r : ℤ); ring
      dsimp only [bR, Equiv.trans_apply]; rw [hbelt]
      change ((bc N).symm (Int.ofNat (r + 1) - 1, ⟨(g.1 (i.1, s)).1, hgi⟩, (g.1 (i.1, s)).2)).1 = _
      rw [fc, hq]; simp [bc, bV, dE, d5, aF, am, unpair_pair]
    · rcases t with _ | t
      · have hz1 : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl; rw [hz1]
        change bz N ((ah g).1 (i.1, aF 0 s)) = (bV g).1 q.1
        have hact : (ah g).1 (i.1, aF 0 s) = (i.1, aF 0 s) := by
          simp [ah, dE, d5, aF, am, unpair_pair]
        rw [hact, dj N (p := (i.1, aF 0 s)) (Nat.lt_succ_of_lt i.2)]
        have hbelt : bc N ⟨(i.1, aF 0 s), Nat.lt_succ_of_lt i.2⟩ = (Int.ofNat 0, i, s) := by
          dsimp only [bc, Equiv.coe_fn_mk]; rw [dif_pos i.2]; simp [aF, am, unpair_pair]
        dsimp only [bR, Equiv.trans_apply]; rw [hbelt]
        change ((bc N).symm (Int.negSucc 0, i, s)).1 = _; rw [hq]
        exact (aP (fun _ => true) hg (N + 1) (bL N (0, i, s)) (le_refl _)).symm
      · have hz1 : Int.negSucc (t + 1) + 1 = Int.negSucc t := rfl; rw [hz1]
        change bz N ((ah g).1 (N + 1, bL N (t, i, s))) = (bV g).1 q.1
        have hfix1 := aP (fun r => match r with | 0 => false | _ + 1 => true) hg (N + 1)
          (bL N (t, i, s)) (le_refl _)
        change (ah g).1 _ = _ at hfix1
        rw [hfix1, dj N (p := (N + 1, bL N (t, i, s))) (Nat.lt_succ_self (N + 1))]
        have hbelt : bc N ⟨(N + 1, bL N (t, i, s)), Nat.lt_succ_self _⟩ =
            (Int.negSucc t, i, s) := by
          dsimp only [bc, Equiv.coe_fn_mk]; rw [dif_neg (Nat.lt_irrefl _)]; simp
        dsimp only [bR, Equiv.trans_apply]; rw [hbelt]
        change ((bc N).symm (Int.negSucc (t + 1), i, s)).1 = _; rw [hq]
        exact (aP (fun _ => true) hg (N + 1) (bL N (t + 1, i, s)) (le_refl _)).symm
  · have fd : N + 2 ≤ k := by omega
    have fb : N + 1 ≤ k := by omega
    have hinv : (bz N).symm (k, m) = (k, m) := dD (fun a b hab => dM N hab) k m fd
    have hfix1 : (ah g).1 (k, m) = (k, m) :=
      aP (fun r => match r with | 0 => false | _ + 1 => true) hg k m fb
    rw [hinv, hfix1, dM N (p := (k, m)) fd]; exact (aP (fun _ => true) hg k m fb).symm
private lemma dn (N : ℕ) (g : ac)
    (hg : bb g.1 (N + 1)) :
    ((cn N)⁻¹ * cM N * cn N) * ((cn N)⁻¹ * ah g * cn N) *
      ((cn N)⁻¹ * cM N * cn N)⁻¹ * ((cn N)⁻¹ * ah g * cn N)⁻¹ = g := by
  have fa : cM N * ah g * (cM N)⁻¹ * (ah g)⁻¹ = aw g := by
    rw [cy N g hg, ← cD g]
    group
  have hw := cV N g hg
  have fb : ((cn N)⁻¹ * cM N * cn N) * ((cn N)⁻¹ * ah g * cn N) *
      ((cn N)⁻¹ * cM N * cn N)⁻¹ * ((cn N)⁻¹ * ah g * cn N)⁻¹ =
      (cn N)⁻¹ * (cM N * ah g * (cM N)⁻¹ * (ah g)⁻¹) * cn N := by
    group
  rw [fb, fa, ← hw]
  group
private lemma er (a b : ℕ) (hab : a ≠ b) :
    (cM 0) ^ a ≠ (cM 0) ^ b := by
  intro heq; have fa : ∀ n : ℕ, ((cM 0) ^ n).1 (0, aF n 0) = (0, aF 0 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ]; change ((cM 0) ^ n).1 (bz 0 (0, aF (n + 1) 0)) = _
      have hstep : bz 0 (0, aF (n + 1) 0) = (0, aF n 0) := by
        rw [dj 0 (p := (0, aF (n + 1) 0)) (by omega : 0 < 2)]
        have hb : bc 0 ⟨(0, aF (n + 1) 0), by omega⟩ = (Int.ofNat (n + 1), ⟨0, by omega⟩, 0) := by
          dsimp only [bc, Equiv.coe_fn_mk]; rw [dif_pos (by omega : 0 < 1)]
          simp [aF, am, unpair_pair]
        have hs : (Int.ofNat (n + 1) : ℤ) - 1 = Int.ofNat n := by
          change ((n : ℤ) + 1) - 1 = (n : ℤ); ring
        dsimp only [bR, Equiv.trans_apply]; rw [hb]
        change ((bc 0).symm (Int.ofNat (n + 1) - 1, ⟨0, by omega⟩, 0)).1 = _
        rw [hs]; rfl
      rw [hstep, ih]
  have h1 := fa a; have h2 := fa b; rw [heq] at h1
  have fb := ((cM 0) ^ b).1.injective (h1.trans h2.symm)
  have hp : aF a 0 = aF b 0 := cAg Prod.snd fb; have ha := cAg (fun m => (nUp m).1) hp
  exact hab (by simpa [aF, unpair_pair] using ha)
private noncomputable def cJ (S : Type) [Group S] [Countable S] :
    S →* ac :=
  let f : S → ℕ := cCh (exists_injective_nat S); have hf : fIn f := chS (exists_injective_nat S)
  let fa : ∀ m : ℕ, (∃ x : S, f x = m) → S := fun _ h => cCh h
  { toFun := fun s =>
      ⟨{ toFun := fun p => by
           classical
           exact if p.1 = 0 then if h : ∃ x : S, f x = p.2 then (0, f (s * fa p.2 h)) else p
           else p
         invFun := fun p => by
           classical
           exact if p.1 = 0 then if h : ∃ x : S, f x = p.2 then (0, f (s⁻¹ * fa p.2 h)) else p
           else p
         left_inv := fun ⟨k, m⟩ => by
           classical
           dsimp only; by_cases hk : k = 0
           · subst hk; by_cases h : ∃ x : S, f x = m
             · have hx : f (fa m h) = m := chS h
               have h' : ∃ y : S, f y = f (s * fa m h) := ⟨s * fa m h, rfl⟩
               have hy : fa (f (s * fa m h)) h' = s * fa m h := hf (chS h'); simp [h, h', hy, hx]
             · simp [h]
           · simp [hk]
         right_inv := fun ⟨k, m⟩ => by
           classical
           dsimp only; by_cases hk : k = 0
           · subst hk; by_cases h : ∃ x : S, f x = m
             · have hx : f (fa m h) = m := chS h
               have h' : ∃ y : S, f y = f (s⁻¹ * fa m h) := ⟨s⁻¹ * fa m h, rfl⟩
               have hy : fa (f (s⁻¹ * fa m h)) h' = s⁻¹ * fa m h := hf (chS h')
               simp [h, h', hy, hx]
             · simp [h]
           · simp [hk] }, 1, fun k m hk => by
         classical
         have fb : k ≠ 0 := by omega
         simp [fb]⟩
    map_one' := by
      classical
      apply sbE; apply Equiv.ext; rintro ⟨k, m⟩; dsimp only; by_cases hk : k = 0
      · subst hk; by_cases h : ∃ x : S, f x = m
        · have hx : f (fa m h) = m := chS h; simp [h, hx]
        · simp [h]
      · simp [hk]
    map_mul' := fun s t => by
      classical
      apply sbE; apply Equiv.ext; rintro ⟨k, m⟩
      dsimp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]; by_cases hk : k = 0
      · subst hk; by_cases h : ∃ x : S, f x = m
        · have h' : ∃ y : S, f y = f (t * fa m h) := ⟨t * fa m h, rfl⟩
          have hy : fa (f (t * fa m h)) h' = t * fa m h := hf (chS h'); simp [h, h', hy, mul_assoc]
        · simp [h]
      · simp [hk] }
private lemma e6 (S : Type) [Group S] [Countable S] :
    fIn (cJ S) := by
  classical
  intro s t fc; set f : S → ℕ := cCh (exists_injective_nat S)
  have hf : fIn f := chS (exists_injective_nat S); have h1 : ∃ x : S, f x = f 1 := ⟨1, rfl⟩
  have hd : cCh h1 = (1 : S) := hf (chS h1); have fb := cAg (fun g : ac => (g.1 (0, f 1)).2) fc
  have fa : ∀ u : S, ((cJ S u).1 (0, f 1)).2 = f u := fun u => by
    dsimp only [cJ, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
    rw [if_pos rfl, dif_pos h1]; change f (u * cCh h1) = f u; rw [hd, mul_one]
  rw [fa s, fa t] at fb; exact hf fb
private noncomputable def bn (S : Type) [Group S] [Countable S] :
    ℕ → Subgroup ac
  | 0 => sCl (Set.range (cJ S) ∪ Set.range cn ∪ Set.range cM)
  | t + 1 => sCl ((bn S t : Set ac) ∪ aw '' (bn S t : Set ac) ∪ ah '' (bn S t : Set ac))
private lemma e0 (S : Type) [Group S] [Countable S] :
    Monotone (bn S) := monotone_nat_of_le_succ fun _ _ hx => sSC (Or.inl (Or.inl hx))
private lemma cW {G : Type} [Group G] {A : Set G} (hA : A.Countable) :
    (sCl A : Set G).Countable := by
  let W : ℕ → Set G := Nat.rec ({1} ∪ A ∪ (·⁻¹) '' A) fun _ U => Set.image2 (· * ·) U U
  have hW : ∀ n, (W n).Countable := Nat.rec
    (((Set.countable_singleton 1).union hA).union (hA.image _))
    fun _ ih => Set.Countable.image2 ih ih _
  have fb : ∀ n, (1 : G) ∈ W n :=
    Nat.rec (Or.inl (Or.inl rfl)) fun _ ih => ⟨1, ih, 1, ih, mul_one 1⟩
  have fa : Monotone W := monotone_nat_of_le_succ fun m u hu => ⟨u, hu, 1, fb m, mul_one u⟩
  refine (Set.countable_iUnion hW).mono fun g hg =>
    closure_induction (fun x hx => Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inr hx)⟩)
      (Set.mem_iUnion.mpr ⟨0, fb 0⟩)
      (fun x y _ _ hx hy => by
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx; obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨max a b + 1,
          x, fa (le_max_left a b) ha, y, fa (le_max_right a b) hb, rfl⟩)
      (fun x _ hx => by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        have hinv : ∀ m y, y ∈ W m → y⁻¹ ∈ W m := fun m => by
          induction m with
          | zero =>
            rintro y ((rfl | fc) | ⟨z, hz, rfl⟩)
            · exact Or.inl (Or.inl inv_one)
            · exact Or.inr ⟨y, fc, rfl⟩
            · rw [inv_inv]; exact Or.inl (Or.inr hz)
          | succ m ihm =>
            rintro y ⟨u, hu, v, hv, rfl⟩
            exact ⟨v⁻¹, ihm v hv, u⁻¹, ihm u hu, (mul_inv_rev u v).symm⟩
        exact Set.mem_iUnion.mpr ⟨n, hinv n x hn⟩) hg
private lemma dp (S : Type) [Group S] [Countable S] (t : ℕ) :
    Set.Countable (bn S t : Set ac) := Nat.rec (cW <|
      ((Set.countable_range _).union (Set.countable_range _)).union (Set.countable_range _))
    (fun _ ih => cW <| (ih.union (ih.image _)).union (ih.image _)) t
private noncomputable def aV (S : Type) [Group S] [Countable S] :
    Subgroup ac := ⨆ t : ℕ, bn S t
private noncomputable abbrev A5 (S : Type) [Group S] [Countable S] : Type := aV S
private lemma aQ {S : Type} [Group S] [Countable S]
    {g : ac} :
    g ∈ aV S ↔ ∃ t : ℕ, g ∈ bn S t := Subgroup.mem_iSup_of_directed (e0 S).directed_le
private instance acyclicHull_countable (S : Type) [Group S] [Countable S] :
    Countable (A5 S) := by
  have hc : (aV S : Set ac).Countable := by
    have heq : (aV S : Set ac) = ⋃ t : ℕ, (bn S t : Set ac) := by ext g; simp [aQ]
    rw [heq]; exact Set.countable_iUnion (dp S)
  exact hc.to_subtype
private lemma e7 (S : Type) [Group S] [Countable S] (N : ℕ) :
    cn N ∈ aV S := aQ.mpr ⟨0, sSC (Or.inl (Or.inr ⟨N, rfl⟩))⟩
private lemma dq (S : Type) [Group S] [Countable S] (N : ℕ) :
    cM N ∈ aV S := aQ.mpr ⟨0, sSC (Or.inr ⟨N, rfl⟩)⟩
private lemma dG {S : Type} [Group S] [Countable S] {g : ac}
    (hg : g ∈ aV S) : aw g ∈ aV S := by
  obtain ⟨t, ht⟩ := aQ.mp hg; exact aQ.mpr ⟨t + 1, sSC (Or.inl (Or.inr ⟨g, ht, rfl⟩))⟩
private lemma dH {S : Type} [Group S] [Countable S] {g : ac}
    (hg : g ∈ aV S) : ah g ∈ aV S := by
  obtain ⟨t, ht⟩ := aQ.mp hg; exact aQ.mpr ⟨t + 1, sSC (Or.inr ⟨g, ht, rfl⟩)⟩
private lemma eO {S : Type} [Group S] [Countable S] {g : ac}
    (hg : g ∈ aV S) : bV g ∈ aV S := by
  rw [← cD g]; exact (aV S).mul_mem (dG hg) (dH hg)
private instance acyclicHull_infinite (S : Type) [Group S] [Countable S] :
    Infinite (A5 S) := Infinite.of_injective
    (fun n : ℕ => (⟨cM 0, dq S 0⟩ : A5 S) ^ n)
    fun a b hab => by by_contra fa; exact er a b fa (cAg Subtype.val hab)
private noncomputable def dN (S : Type) [Group S] [Countable S] :
    A5 S →* A5 S where
  toFun g := ⟨aw g.1, dG g.2⟩
  map_one' := sbE (map_one aw)
  map_mul' a b := sbE (map_mul aw a.1 b.1)
private noncomputable def dr (S : Type) [Group S] [Countable S] :
    A5 S →* A5 S where
  toFun g := ⟨ah g.1, dH g.2⟩
  map_one' := sbE (map_one ah)
  map_mul' a b := sbE (map_mul ah a.1 b.1)
private noncomputable def eP (S : Type) [Group S] [Countable S] :
    A5 S →* A5 S where
  toFun g := ⟨bV g.1, eO g.2⟩
  map_one' := sbE (map_one bV)
  map_mul' a b := sbE (map_mul bV a.1 b.1)
private noncomputable def el (S : Type) [Group S] [Countable S] :
    A5 S × A5 S →* A5 S where
  toFun p := dN S p.1 * dr S p.2
  map_one' := by simp
  map_mul' p q := by
    apply sbE
    change aw (p.1.1 * q.1.1) * ah (p.2.1 * q.2.1) = (aw p.1.1 * ah p.2.1) * (aw q.1.1 * ah q.2.1)
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (aw q.1.1), e5 q.1.1 p.2.1]; group
private noncomputable def b5 (S : Type) [Group S] [Countable S] :
    S →* A5 S where
  toFun s := ⟨cJ S s, aQ.mpr ⟨0, sSC (Or.inl (Or.inl ⟨s, rfl⟩))⟩⟩
  map_one' := sbE (map_one (cJ S))
  map_mul' a b := sbE (map_mul (cJ S) a b)
private lemma bH (S : Type) [Group S] [Countable S] :
    fIn (b5 S) := fun _ _ h => e6 S (cAg Subtype.val h)
private lemma cc (S : Type) [Group S] [Countable S]
    (b : A5 S) : ∃ x y : A5 S, x * y * x⁻¹ * y⁻¹ = b := by
  obtain ⟨N, hN⟩ := b.1.2; have fa : bb b.1.1 (N + 1) := du hN (Nat.le_succ N)
  let w : A5 S := ⟨cn N, e7 S N⟩; let u : A5 S := ⟨cM N, dq S N⟩
  refine ⟨w⁻¹ * u * w, w⁻¹ * dr S b * w, sbE ?_⟩
  exact dn N b.1 fa
private lemma cX (S : Type) [Group S] [Countable S] :
    IsPerfectGroup (A5 S) := by
  rw [IsPerfectGroup, eq_top_iff]; intro b _; obtain ⟨x, y, rfl⟩ := cc S b
  have hm := sCM (mem_top x) (mem_top y); rwa [cmD] at hm
private lemma bk (k : Type) [CommRing k]
    {N P : Type} [Group N] [Group P] [Finite P] (f : P →* MulAut N)
    (hu : IsUnit (card P : k)) (n : ℕ) :
    let d : N →* N ⋊[f] P := sdL; let l := gHm (A := a0 k N) (B := a0 k (N ⋊[f] P)) d (𝟙 _) (n + 1)
    let actP : P → gHo (a0 k N) (n + 1) → gHo (a0 k N) (n + 1) :=
      fun p => gHm (A := a0 k N) (B := a0 k N) (f p).toMonoidHom (𝟙 _) (n + 1)
    (∀ u : gHo (a0 k N) (n + 1), (∀ p : P, actP p u = u) → l u = 0 → u = 0) ∧
    (∀ w : gHo (a0 k (N ⋊[f] P)) (n + 1), ∃ u : gHo (a0 k N) (n + 1),
        (∀ p : P, actP p u = u) ∧ l u = w) := by
  classical
  cases nonempty_fintype P
  rw [card_eq_fintype_card] at hu; obtain ⟨uP, fD⟩ := hu; let fb : k := ↑uP⁻¹
  have fh : fb * (Fintype.card P : k) = 1 := by
    change (↑uP⁻¹ : k) * _ = 1; rw [← fD]; exact Units.inv_mul uP
  let E := N ⋊[f] P; let d : N →* E := sdL; let q : E →* P := sdH; have fY : fIn d := sLI
  have hq : fSj q := fun p => ⟨sdR p, rfl⟩
  have hex : q.ker = d.range := SemidirectProduct.range_inl_eq_ker_rightHom.symm
  let ρ : E → N := fun e => e.left
  have fV : ∀ (x : N) (e : E), ρ (d x * e) = x * ρ e := fun x e => by
    change x * (f 1) e.left = x * e.left; rw [map_one, MulAut.one_apply]
  have fW : ∀ (p : P) (e : E), ρ (sdR p * e) = f p (ρ e) := fun p e => by
    change 1 * (f p) e.left = (f p) e.left; exact one_mul _
  have fX : ∀ x : N, ρ (d x) = x := fun _ => rfl
  let F : ∀ r, A2 k (mId N) r →ₗ[k] A2 k d r := aO k (mId N) d (mId N) d (fun _ => rfl)
  let G : ∀ r, A2 k d r →ₗ[k] A2 k (mId N) r := fun r => lmapDomain k k <|
      qMp (fun v i => ρ (v i)) fun fU fT ⟨x, hx⟩ =>
        ⟨x, fun i => by change x * ρ (fU i) = ρ (fT i); rw [← hx i, fV]⟩
  have fK : ∀ r c, G r (F r c) = c := by
    intro r c
    induction c using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single z a =>
      refine inductionOn z fun v => ?_
      simp [F, G, aO, fX]
  have fJ : ∀ r c, aD k (mId N) r (G (r + 1) c) = G r (aD k d r c) := by
    intro r c
    induction c using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single z a =>
      refine inductionOn z fun v => ?_
      simp [G, aD, -Finsupp.single_mul]; rfl
  have fj : ∀ r p c, G r (aa k d q hq hex r p c) =
      aO k (mId N) (mId N) (f p).toMonoidHom (f p).toMonoidHom (fun _ => rfl) r (G r c) := by
    intro r p c; have hp : p = q (sdR p) := rfl
    induction c using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single z a =>
      refine inductionOn z fun v => ?_
      conv_lhs => rw [hp]
      simp only [aa, G, aO, lmapDomain_apply, mapDomain_single, bQ, Quotient.map'_mk'', fW]; rfl
  let fc : ∀ r, Ae (mId E) r → A2 k d r := fun r => Quotient.lift
      (fun v => fb • ∑ p : P, aa k d q hq hex r p (single (qMk _ v) 1))
      fun fU fT ⟨e, he⟩ => by
        congr 1
        have hstep : ∀ p : P, aa k d q hq hex r p (single (qMk (ag d r) fT) 1) =
            aa k d q hq hex r (p * q e) (single (qMk (ag d r) fU) 1) := by
          intro p; have hv : qMk (ag d r) fT = c9 d q hq hex r (q e) (qMk (ag d r) fU) := by
            rw [bQ]; exact @qSd _ (ag d r) _ _ ⟨1, fun i => by simp [← he i]⟩
          simp [aa, hv, bU]
        simp_rw [hstep]
        exact (fSE (Equiv.mulRight (q e)) _ _ fun _ => rfl).symm
  let av : ∀ r, A2 k (mId E) r →ₗ[k] A2 k d r := fun r =>
    lsum k fun o => toSpanSingleton k _ (fc r o)
  have fm : ∀ r c, aD k d r (av (r + 1) c) = av r (aD k (mId E) r c) := by
    intro r c
    induction c using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single o a =>
      refine inductionOn o fun v => ?_
      have ha : single (qMk (ag (mId E) (r + 1)) v) a = a • single (qMk _ v) 1 := by simp
      rw [ha, map_smul, map_smul, map_smul, map_smul]; congr 1
      have fv : aD k d r (av (r + 1) (single (qMk (ag (mId E) (r + 1)) v) 1)) =
          fb • ∑ p : P, aa k d q hq hex r p (∑ j : Fin (r + 2), (-1 : k) ^ (j : ℕ) •
              single (qMk (ag d r) (ai j v)) 1) := by
        simp only [av, fc, lsum_single, toSpanSingleton_apply, one_smul,
          lift_mk, map_smul, map_sum, bp]
        congr 1; refine fSC rfl fun p _ => ?_
        simp only [aD, lsum_single, lMA, LinearMap.smul_apply,
          lsingle_apply, map_sum, map_smul, Quotient.map'_mk'']
      have ft : av r (aD k (mId E) r (single (qMk (ag (mId E) (r + 1)) v) 1)) =
          ∑ j : Fin (r + 2), (-1 : k) ^ (j : ℕ) • (fb • ∑ p : P, aa k d q hq hex r p
              (single (qMk (ag d r) (ai j v)) 1)) := by
        simp [aD, av, fc]
      rw [fv, ft]; simp_rw [map_sum, map_smul, smul_sum]
      rw [Finset.sum_comm]; refine fSC rfl fun j _ => fSC rfl fun p _ => smul_comm _ _ _
  have fi : ∀ r c, aj k d r (av r c) = c := by
    intro r c
    induction c using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single o a =>
      refine inductionOn o fun v => ?_
      have ha : single (qMk (ag (mId E) r) v) a = a • single (qMk _ v) 1 := by simp
      rw [ha, map_smul, map_smul]; congr 1
      simp only [av, fc, lsum_single, toSpanSingleton_apply, one_smul,
        lift_mk, map_smul, map_sum, cI]
      have hpr : aj k d r (single (qMk _ v) 1) = single (qMk _ v) 1 := by simp [aj, aO]
      rw [hpr, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul, fh, one_smul]
  have fl : ∀ r c, G r (av r (aj k d r (F r c))) = fb • ∑ p : P, aO k (mId N) (mId N)
        (f p).toMonoidHom (f p).toMonoidHom (fun _ => rfl) r c := by
    intro r c
    induction c using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb, sum_add_distrib, smul_add]
    | single z a =>
      refine inductionOn z fun v => ?_
      have ha : single (qMk (ag (mId N) r) v) a = a • single (qMk _ v) 1 := by simp
      rw [ha]; simp only [map_smul, ← smul_sum, smul_comm fb a]
      refine cAg (fun w : A2 k (mId N) r => a • w) ?_
      have h1 : G r (av r (aj k d r (F r (single (qMk (ag (mId N) r) v) 1)))) =
          G r (fb • ∑ p : P, aa k d q hq hex r p (single (qMk (ag d r) (fun i => d (v i))) 1)) := by
        simp [F, aj, aO, av, fc]
      have fM : ∀ u, F r (single (qMk (ag (mId N) r) u) 1) =
          single (qMk (ag d r) (fun i => d (u i))) 1 := fun u => by
        simp [F, aO]
      have fr : (∑ p : P, G r (aa k d q hq hex r p (single (qMk (ag d r) fun i => d (v i)) 1))) =
          ∑ p : P, aO k (mId N) (mId N) (f p).toMonoidHom (f p).toMonoidHom (fun _ => rfl) r
            (single (qMk (ag (mId N) r) v) 1) := fSC rfl fun p _ => by rw [← fM, fj, fK]
      rw [h1, map_smul, map_sum, fr]
  let fa : ∀ r, ((Fin r → E) →₀ k) →ₗ[k] ((Fin r → N) →₀ k) := fun r => (a9 k N r).toLinearMap.comp
      ((G r).comp ((av r).comp (a9 k E r).symm.toLinearMap))
  have ff : ∀ r c, a8 k N r (fa (r + 1) c) = fa r (a8 k E r c) := by
    intro r c; dsimp [fa]; rw [← ap, fJ, fm]; congr 3; apply (a9 k E r).injective; simp [ap]
  have fe : ∀ r c, fa r (a7 k d r c) = fb • ∑ p : P, a7 k (f p).toMonoidHom r c := by
    intro r c; dsimp [fa]
    have fH : (a9 k E r).symm (a7 k d r c) = aj k d r (F r ((a9 k N r).symm c)) := by
      apply (a9 k E r).injective
      rw [apply_symm_apply, ← apply_symm_apply (a9 k N r) c, ← aM k d r, symm_apply_apply]; congr 1
      generalize (a9 k N r).symm c = y
      induction y using fIL with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single z a => refine inductionOn z fun v => ?_; simp [aj, F, aO]
    rw [fH, fl, map_smul, map_sum]; congr 1; refine fSC rfl fun p _ => ?_
    exact (aM k (f p).toMonoidHom r _).trans (cAg _ (apply_symm_apply _ c))
  have fo : ∀ r p c, a7 k (f p).toMonoidHom r (fa r c) = fa r c := by
    intro r p c; dsimp only [fa, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← aM k (f p).toMonoidHom r, ← fj]; congr 2
    generalize (a9 k E r).symm c = y
    induction y using fIL with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single o a =>
      refine inductionOn o fun v => ?_
      have ha : single (qMk (ag (mId E) r) v) a = a • single (qMk _ v) 1 := by simp
      rw [ha, map_smul, map_smul]; congr 1
      simp only [av, fc, lsum_single, toSpanSingleton_apply, one_smul, lift_mk, map_smul, map_sum]
      congr 1
      have hmul : ∀ p' : P, aa k d q hq hex r p (aa k d q hq hex r p' (single (qMk _ v) 1)) =
          aa k d q hq hex r (p * p') (single (qMk _ v) 1) := fun p' => by simp [aa, bU]
      simp_rw [hmul]
      exact fSE (Equiv.mulLeft p) _ _ fun _ => rfl
  intro ι' l actP; refine ⟨fun u hinv hmu => ?_, fun w => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := ae (n + 1) u; rw [ad, a5] at hmu; obtain ⟨b, hb⟩ := hmu
    have h1 := cAg (fa (n + 1)) hb; rw [← ff, fe] at h1
    have fd : a6 (n + 1) (fb • ∑ p : P, a7 k (f p).toMonoidHom (n + 1) c)
        (by change a8 k N n _ = 0; simp [map_smul, map_sum, aI, show a8 k N n c = 0 from hc]) =
        a6 (n + 1) c hc := by
      have fF : ∀ (s : Finset P), a6 (n + 1) (∑ p ∈ s, a7 k (f p).toMonoidHom (n + 1) c)
            (by change a8 k N n _ = 0; simp [map_sum, aI, show a8 k N n c = 0 from hc]) =
          (s.card : k) • a6 (n + 1) c hc := by
        intro s
        induction s using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_smul]
          rw [a5]; exact ⟨0, map_zero _⟩
        | insert p s hps ihs =>
          have fB : A1 k N (n + 1) (∑ p' ∈ s, a7 k (f p').toMonoidHom (n + 1) c) := by
            change a8 k N n _ = 0; simp [map_sum, aI, show a8 k N n c = 0 from hc]
          have fy : A1 k N (n + 1) (a7 k (f p).toMonoidHom (n + 1) c) := af _ hc
          have fI : A1 k N (n + 1) (a7 k (f p).toMonoidHom (n + 1) c +
                ∑ p' ∈ s, a7 k (f p').toMonoidHom (n + 1) c) := by
            change a8 k N n _ = 0
            rw [map_add, show a8 k N n _ = 0 from fy, show a8 k N n _ = 0 from fB, add_zero]
          have fp : ∑ p' ∈ insert p s, a7 k (f p').toMonoidHom (n + 1) c =
              a7 k (f p).toMonoidHom (n + 1) c +
                ∑ p' ∈ s, a7 k (f p').toMonoidHom (n + 1) c := Finset.sum_insert hps
          simp_rw [fp]
          have fG : a6 (n + 1) (a7 k (f p).toMonoidHom (n + 1) c) fy = a6 (n + 1) c hc :=
            (ad (f p).toMonoidHom (n + 1) c hc).symm.trans (hinv p)
          rw [cC (n + 1) _ _ fy fB fI, fG, ihs,
            fCI hps, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          exact add_comm _ _
      rw [bC (n + 1) fb _
        (by change a8 k N n _ = 0; simp [map_sum, aI, show a8 k N n c = 0 from hc]),
        fF univ, card_univ, smul_smul, fh, one_smul]
    rw [← fd, a5]; exact ⟨fa (n + 2) b, h1⟩
  · obtain ⟨y, hy, rfl⟩ := ae (n + 1) w; let cN := fa (n + 1) y
    have fO : A1 k N (n + 1) cN := by
      change a8 k N n cN = 0; rw [ff, show a8 k E n y = 0 from hy, map_zero]
    let yO := (a9 k E (n + 1)).symm y; have fC : aD k (mId E) n yO = 0 := by
      apply (a9 k E n).injective; rw [ap, apply_symm_apply, map_zero]; exact hy
    have fk : aD k d n (av (n + 1) yO) = 0 := by rw [fm, fC, map_zero]
    obtain ⟨fP, bO, fS, fx⟩ := cl k d fY n (av (n + 1) yO) fk; let g := a6 (n + 1) fP fS
    have fQ : l g = a6 (n + 1) y hy := by
      have hpr := cAg (aj k d (n + 1)) fx
      have fw : aj k d (n + 1) (aD k d (n + 1) bO) = aD k (mId E) (n + 1) (aj k d (n + 2) bO) :=
        (c1 k d (mId E) d (mId E) (fun _ => rfl) (n + 1) bO).symm
      rw [fi, map_add, fw] at hpr; have fA := cAg (a9 k E (n + 1)) hpr
      have fz : a9 k E (n + 1) (aj k d (n + 1) (F (n + 1) ((a9 k N (n + 1)).symm fP))) =
          a7 k d (n + 1) fP := by
        rw [← apply_symm_apply (a9 k N (n + 1)) fP, ← aM, symm_apply_apply]; congr 1
        generalize (a9 k N (n + 1)).symm fP = t
        induction t using fIL with
        | zero => simp
        | add a b ha hb => simp [map_add, ha, hb]
        | single z a => refine inductionOn z fun v => ?_; simp [aj, F, aO]
      rw [apply_symm_apply, map_add, fz, ap] at fA; dsimp [l, g]; rw [ad]
      have fs : A1 k E (n + 1) (a7 k d (n + 1) fP - y) := by
        change a8 k E n _ = 0; rw [map_sub, aI, show a8 k N n fP = 0 from fS,
          show a8 k E n y = 0 from hy, map_zero, sub_zero]
      rw [← sub_eq_zero, ← ao (n + 1) _ y (af _ fS) hy fs, a5]
      refine ⟨-a9 k E (n + 2) (aj k d (n + 2) bO), ?_⟩
      rw [map_neg, fA]; abel
    have fg : ∀ p : P, l (actP p g) = l g := by
      intro p; have fq : d.comp (f p).toMonoidHom = (conj (sdR p : E)).toMonoidHom.comp d := by
        ext x : 1; apply sEX
        · change (f p) x = (1 * (f p) x) * (f (p * 1)) ((f p⁻¹) (1 : N)⁻¹); simp
        · change (1 : P) = p * 1 * p⁻¹; group
      have hc := (aT k (f p).toMonoidHom d (n + 1)).symm.trans
        (fq ▸ aT k d (conj (sdR p : E)).toMonoidHom (n + 1))
      rw [ci, Category.comp_id] at hc; exact lcf (hc) g
    refine ⟨fb • ∑ p : P, actP p g, fun m => ?_, ?_⟩
    · have fu : ∀ m, actP m (fb • ∑ p : P, actP p g) =
          fb • ∑ p : P, actP m (actP p g) := fun m => by
        dsimp [actP]
        let f0 := (gHm (A := a0 k N) (B := a0 k N) (f m).toMonoidHom (𝟙 _) (n + 1)).hom
        exact (f0.map_smul _ _).trans (cAg (fb • ·) (map_sum f0 _ _))
      rw [fu]; congr 1
      have hmul : ∀ p : P, actP m (actP p g) = actP (m * p) g := fun p => by
        dsimp [actP]
        have fZ : (f m).toMonoidHom.comp (f p).toMonoidHom = (f (m * p)).toMonoidHom := by
          ext x; simp
        have hc := fZ ▸ (aT k (f p).toMonoidHom (f m).toMonoidHom (n + 1)).symm; exact lcf (hc) g
      simp_rw [hmul]
      exact fSE (Equiv.mulLeft m) _ _ fun _ => rfl
    · dsimp [l]; rw [(gHm (A := a0 k N) (B := a0 k E) d (𝟙 _) (n + 1)).hom.map_smul,
        map_sum (gHm (A := a0 k N) (B := a0 k E) d (𝟙 _) (n + 1)).hom]
      simp_rw [show ∀ p : P, (gHm (A := a0 k N) (B := a0 k E) d (𝟙 _) (n + 1)).hom
          (actP p g) = l g from fun p => fg p]
      rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul, fh, one_smul, fQ]
private def aJ {N S Q : Type} [Group N] [Group S] [Group Q]
    (ρ : S →* MulAut N) (π : Q →* S) : N ⋊[ρ.comp π] Q →* N ⋊[ρ] S :=
  SemidirectProduct.map (mId N) π (fun _ => rfl)
private lemma cr (k : Type) [CommRing k]
    {N S Q : Type} [Group N] [Group S] [Group Q] [Finite S] [Finite Q]
    (ρ : S →* MulAut N) {π : Q →* S} (a : fSj π)
    (fj : IsUnit (card S : k)) (fk : IsUnit (card Q : k)) (n : ℕ) :
    IsIso (gHm (A := a0 k (N ⋊[ρ.comp π] Q)) (B := a0 k (N ⋊[ρ] S)) (aJ ρ π) (𝟙 _) n) := by
  rcases n with _ | m
  · exact b0 k _
  · obtain ⟨fi, ff⟩ := bk k (ρ.comp π) fk m; obtain ⟨fg, fe⟩ := bk k ρ fj m
    have fa : ∀ u : gHo (a0 k N) (m + 1), gHm (A := a0 k (N ⋊[ρ.comp π] Q)) (B := a0 k (N ⋊[ρ] S))
          (aJ ρ π) (𝟙 _) (m + 1)
          (gHm (A := a0 k N) (B := a0 k (N ⋊[ρ.comp π] Q)) sdL (𝟙 _) (m + 1) u) =
        gHm (A := a0 k N) (B := a0 k (N ⋊[ρ] S)) sdL (𝟙 _) (m + 1) u := by
      intro u; have fh : (aJ ρ π).comp sdL = (sdL : N →* N ⋊[ρ] S) := by ext x <;> simp [aJ]
      have hc := fh ▸ (aT k sdL (aJ ρ π) (m + 1)).symm; exact lcf (hc) u
    have fb : ∀ u : gHo (a0 k N) (m + 1), (∀ q : Q, gHm (A := a0 k N) (B := a0 k N)
          ((ρ.comp π) q).toMonoidHom (𝟙 _) (m + 1) u = u) ↔
        (∀ s : S, gHm (A := a0 k N) (B := a0 k N) (ρ s).toMonoidHom (𝟙 _) (m + 1) u = u) :=
      fun u => ⟨fun h s => let ⟨q, hq⟩ := a s; hq ▸ h q, fun h q => h (π q)⟩
    rw [cBj]; refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · obtain ⟨u, fd, fc⟩ := ff (x - y); rw [← sub_eq_zero, ← fc]
      have h0 : gHm (A := a0 k N) (B := a0 k (N ⋊[ρ] S)) sdL (𝟙 _) (m + 1) u = 0 := by
        rw [← fa, fc, (gHm (A := a0 k (N ⋊[ρ.comp π] Q))
            (B := a0 k (N ⋊[ρ] S)) (aJ ρ π) (𝟙 _) (m + 1)).hom.map_sub, hxy, sub_self]
      rw [fg u ((fb u).mp fd) h0]; exact (gHm _ _ (m + 1)).hom.map_zero
    · obtain ⟨u, _, rfl⟩ := fe z
      refine ⟨gHm (A := a0 k N) (B := a0 k (N ⋊[ρ.comp π] Q)) sdL (𝟙 _) (m + 1) u, fa u⟩
private lemma co {S : Type} [Group S] [Countable S]
    (F : Finset (A5 S)) :
    ∃ N : ℕ, ∀ g ∈ F, bb g.1.1 (N + 1) := by
  classical
  let bd : A5 S → ℕ := fun g => cCh g.1.2
  exact ⟨F.sup bd, fun g hg => du (chS g.1.2)
    (le_trans (Finset.le_sup (f := bd) hg) (Nat.le_succ _))⟩
private lemma bJ (S : Type) [Group S] [Countable S] :
    ∀ n : ℕ, IsZero (gHo (a0 ℤ (A5 S)) (n + 1)) := by
  let B := A5 S; intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Limits.IsZero.iff_id_eq_zero]; ext z; change z = 0
    have e : gHm (A := a0 ℤ B) (B := a0 ℤ B) (dN S) (𝟙 _) (n + 1) z = z := by
      have h := bT ℤ (mId B) (dN S) (fun F => by
          obtain ⟨N, hN⟩ := co F; exact ⟨⟨cn N, e7 S N⟩, fun g hg => sbE (cV N g.1 (hN g hg))⟩)
        n z
      simpa using h
    have d : gHm (A := a0 ℤ B) (B := a0 ℤ B) (eP S) (𝟙 _) (n + 1) z =
        gHm (A := a0 ℤ B) (B := a0 ℤ B) (dr S) (𝟙 _) (n + 1) z := bT ℤ (dr S) (eP S)
        (fun F => by
          obtain ⟨N, hN⟩ := co F; exact ⟨⟨cM N, dq S N⟩, fun g hg => sbE (cy N g.1 (hN g hg))⟩)
        n z
    let fb : B →* B × B := MonoidHom.prod (mId B) (mId B)
    let w := gHm (A := a0 ℤ B) (B := a0 ℤ (B × B)) fb (𝟙 _) (n + 1) z
    have fa : ∀ {C E D : Type} [Group C] [Group E] [Group D]
        (b : C →* E) (a : E →* D) (c : C →* D), a.comp b = c → ∀ u : gHo (a0 ℤ C) (n + 1),
          gHm (A := a0 ℤ E) (B := a0 ℤ D) a (𝟙 _) (n + 1)
            (gHm (A := a0 ℤ C) (B := a0 ℤ E) b (𝟙 _) (n + 1) u) =
          gHm (A := a0 ℤ C) (B := a0 ℤ D) c (𝟙 _) (n + 1) u := by
      intro C E D _ _ _ b a c hf u; subst hf; exact lcf ((aT ℤ b a (n + 1)).symm) u
    have fd : gHm (A := a0 ℤ (B × B)) (B := a0 ℤ B) (fst B B) (𝟙 _) (n + 1) w = z := by
      simpa using fa fb (fst B B) (mId B) rfl z
    have fc : gHm (A := a0 ℤ (B × B)) (B := a0 ℤ B) (snd B B) (𝟙 _) (n + 1) w = z := by
      simpa using fa fb (snd B B) (mId B) rfl z
    have hw := de n ih w; rw [fd, fc] at hw
    have i := cAg (gHm (A := a0 ℤ (B × B)) (B := a0 ℤ B) (el S) (𝟙 _) (n + 1)) hw
    rw [(gHm (A := a0 ℤ (B × B)) (B := a0 ℤ B) (el S) (𝟙 _) (n + 1)).hom.map_add,
      fa fb (el S) (eP S) (mhE fun x => sbE (cD x.1)) z, fa (MonoidHom.inl B B) (el S) (dN S)
        (mhE fun x => by simp [el]) z, fa (MonoidHom.inr B B) (el S) (dr S)
        (mhE fun x => by simp [el]) z, e, d] at i
    exact (add_eq_right.mp i.symm)
private lemma cp (S : Type) [Group S] [Countable S] :
    IsIntegralHomologyEquiv (1 : PUnit →* A5 S) := by
  intro n; rcases n with _ | m
  · exact b0 ℤ _
  · rw [cBj]; have h1 := cm ℤ m; have h2 := bJ S m
    exact ⟨fun a b _ => (bD h1 a).trans (bD h1 b).symm,
      fun b => ⟨0, (bD h2 _).trans (bD h2 b).symm⟩⟩
private lemma c2 (k : Type) [CommRing k]
    (S : Type) [Group S] [Countable S] (n : ℕ) :
    IsZero (gHo (a0 k (A5 S)) (n + 1)) := by
  have : IsIso (gHm (A := a0 k PUnit) (B := a0 k (A5 S)) (1 : PUnit →* A5 S) (𝟙 _) (n + 1)) :=
    cQ k (cp S) (n + 1)
  exact (cm k n).of_iso (asIso (gHm (A := a0 k PUnit) (B := a0 k (A5 S)) 1 (𝟙 _) (n + 1))).symm
end

/-- Every countable group embeds into a countable infinite perfect `ℤ`-acyclic group in which
every element is a single commutator. -/
theorem exists_countable_perfect_acyclic_overgroup (S : Type) [Group S] [Countable S] :
    ∃ (B : Type) (_ : Group B),
      Countable B ∧ Infinite B ∧
      (∀ b : B, ∃ x y : B, x * y * x⁻¹ * y⁻¹ = b) ∧
      IsPerfectGroup B ∧
      (∀ n : ℕ, Subsingleton (groupHomology (Rep.trivial ℤ B ℤ) (n + 1))) ∧
      ∃ (j : S →* B), Function.Injective j := by
  exact ⟨A5 S, inferInstance, inferInstance, inferInstance, cc S, cX S,
   fun n => ⟨fun a b => (bD (bJ S n) a).trans (bD (bJ S n) b).symm⟩, b5 S, bH S⟩

section
open CategoryTheory
open Finsupp (domLCongr_single lmapDomain lmapDomain_apply lsingle lsingle_apply lsum lsum_single
  mapDomain mapDomain_single single single_add single_apply single_zero ext_iff)
open Function (LeftInverse RightInverse)
open groupHomology (chainsMap chainsMap_f_single map_comp chainsMap_id chainsMap_f)
open HomologicalComplex (homologyMap homologyMap_comp homologyMap_id)
open LinearMap (congr_fun ext_ring ker range mem_ker mem_range)
open LinearEquiv (apply_symm_apply symm_apply_apply)
open Quotient (inductionOn inductionOn₂ lift_mk)
open Fin (castSucc contractNth lt_def val_castSucc val_succ val_zero)
open Nat (card Coprime)
open Subgroup (closure_induction mem_top)
open SemidirectProduct (mul_right range_inl_eq_ker_rightHom)
open Equiv (Perm)
open ModuleCat (hom_ext ofHom)
open List (ofFn)
open FreeGroup (of)
open Limits (IsZero)
open MonoidHom (fst snd)
open QuotientGroup (leftRel_apply)
private inductive Ac {S L R : Type} [Group S] [Group L] [Group R]
    (iL : S →* L) (iR : S →* R) : FreeGroup (L ⊕ R) → FreeGroup (L ⊕ R) → Prop
  | oneL : Ac iL iR (fOf (Sum.inl 1)) 1
  | oneR : Ac iL iR (fOf (Sum.inr 1)) 1
  | mulL (a b : L) : Ac iL iR (fOf (Sum.inl a) * fOf (Sum.inl b)) (fOf (Sum.inl (a * b)))
  | mulR (a b : R) : Ac iL iR (fOf (Sum.inr a) * fOf (Sum.inr b)) (fOf (Sum.inr (a * b)))
  | amalgam (s : S) : Ac iL iR (fOf (Sum.inl (iL s))) (fOf (Sum.inr (iR s)))
private abbrev Ah {S L R : Type} [Group S] [Group L] [Group R]
    (iL : S →* L) (iR : S →* R) : Type := (conGen (Ac iL iR)).Quotient
private def aA {S L R : Type} [Group S] [Group L] [Group R]
    (iL : S →* L) (iR : S →* R) : L →* Ah iL iR where
  toFun a := (conGen (Ac iL iR)).mk' (fOf (Sum.inl a))
  map_one' := (Con.eq _).mpr (ConGen.Rel.of _ _ Ac.oneL)
  map_mul' a b := ((Con.eq _).mpr (ConGen.Rel.of _ _ (Ac.mulL a b))).symm
private def aW {S L R : Type} [Group S] [Group L] [Group R]
    (iL : S →* L) (iR : S →* R) : R →* Ah iL iR where
  toFun b := (conGen (Ac iL iR)).mk' (fOf (Sum.inr b))
  map_one' := (Con.eq _).mpr (ConGen.Rel.of _ _ Ac.oneR)
  map_mul' a b := ((Con.eq _).mpr (ConGen.Rel.of _ _ (Ac.mulR a b))).symm
private lemma b8 {S L R : Type} [Group S] [Group L] [Group R]
    (iL : S →* L) (iR : S →* R) (s : S) :
    aA iL iR (iL s) = aW iL iR (iR s) := (Con.eq _).mpr (ConGen.Rel.of _ _ (Ac.amalgam s))
private def da {S L R Q : Type} [Group S] [Group L] [Group R] [Group Q]
    {iL : S →* L} {iR : S →* R} (fL : L →* Q) (fR : R →* Q)
    (h : ∀ s : S, fL (iL s) = fR (iR s)) : Ah iL iR →* Q :=
  (conGen (Ac iL iR)).lift (FreeGroup.lift (Sum.elim fL fR)) <| Con.conGen_le.mpr fun _ _ hr => by
      cases hr with
      | oneL => simp
      | oneR => simp
      | mulL a b => simp
      | mulR a b => simp
      | amalgam s => simp [h s]
private lemma eD {S L R Q : Type} [Group S] [Group L] [Group R] [Group Q]
    {iL : S →* L} {iR : S →* R} (fL : L →* Q) (fR : R →* Q)
    (h : ∀ s, fL (iL s) = fR (iR s)) (a : L) :
    da fL fR h (aA iL iR a) = fL a := by
  simp [da, aA]
private lemma eE {S L R Q : Type} [Group S] [Group L] [Group R] [Group Q]
    {iL : S →* L} {iR : S →* R} (fL : L →* Q) (fR : R →* Q)
    (h : ∀ s, fL (iL s) = fR (iR s)) (b : R) :
    da fL fR h (aW iL iR b) = fR b := by
  simp [da, aW]
private instance amalgam_countable {S L R : Type} [Group S] [Group L] [Group R]
    [Countable L] [Countable R] (iL : S →* L) (iR : S →* R) :
    Countable (Ah iL iR) := by
  have : Countable (FreeGroup (L ⊕ R)) := Function.Surjective.countable Quot.mk_surjective
  exact Function.Surjective.countable Quot.mk_surjective
private structure A4 {S G : Type} [Group S] [Group G] (i : S →* G) where
  rep : G → G
  rem : G → S
  spec : ∀ g : G, rep g * i (rem g) = g
  rep_one : rep 1 = 1
  rep_mul : ∀ (g : G) (s : S), rep (g * i s) = rep g
private noncomputable def cv {S G : Type} [Group S] [Group G]
    {i : S →* G} (hi : fIn i) : A4 i := by
  classical
  let H : Subgroup G := i.range; let fb : Setoid G := qLR H
  have hex : ∀ c : Quotient fb, ∃ g : G, qMk fb g = c := fun c => inductionOn c fun g => ⟨g, rfl⟩
  choose ch hch using hex
  let c0 : Quotient fb := qMk fb 1
  let rep : G → G := fun g => if qMk fb g = c0 then 1 else ch (qMk fb g)
  have fa : ∀ g : G, qMk fb (rep g) = qMk fb g := by
    intro g; dsimp only [rep]; split_ifs with h
    · exact h.symm
    · exact hch _
  have fc : ∀ g : G, ∃ s : S, rep g * i s = g := by
    intro g; have hm : (rep g)⁻¹ * g ∈ H := QuotientGroup.leftRel_apply.mp (qEx (fa g))
    obtain ⟨s, hs⟩ := hm; exact ⟨s, by rw [hs, mul_inv_cancel_left]⟩
  choose rem hrem using fc
  have _ := hi; refine ⟨rep, rem, hrem, by simp [rep, c0], fun g s => ?_⟩
  have hq : qMk fb (g * i s) = qMk fb g :=
    qSd (QuotientGroup.leftRel_apply.mpr ⟨s⁻¹, by simp [mul_assoc]⟩)
  simp [rep, hq]
private lemma ds {S G : Type} [Group S] [Group G] {i : S →* G}
    (hi : fIn i) (T : A4 i) : T.rem 1 = 1 :=
  hi (by have h := T.spec 1; rw [T.rep_one, one_mul] at h; simpa using h)
private lemma ce {S G : Type} [Group S] [Group G] {i : S →* G}
    (hi : fIn i) (T : A4 i) (g : G) (s : S) :
    T.rem (g * i s) = T.rem g * s := by
  apply hi; have h1 := T.spec (g * i s); rw [T.rep_mul] at h1
  have h2 : T.rep g * i (T.rem g * s) = g * i s := by rw [map_mul, ← mul_assoc, T.spec]
  exact mul_left_cancel (h1.trans h2.symm)
private lemma cz {S G : Type} [Group S] [Group G] {i : S →* G}
    (T : A4 i) (g : G) : T.rep g = 1 ↔ ∃ s : S, g = i s := by
  constructor
  · intro h; exact ⟨T.rem g, by have hs := T.spec g; rwa [h, one_mul] at hs |> Eq.symm⟩
  · rintro ⟨s, rfl⟩; have h := T.rep_mul 1 s; rw [one_mul, T.rep_one] at h; exact h
private lemma aH {S G : Type} [Group S] [Group G] {i : S →* G}
    (T : A4 i) (g : G) : T.rep (T.rep g) = T.rep g := by
  have h := T.rep_mul (T.rep g) (T.rem g); rw [T.spec] at h; exact h.symm
private def A9 {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (TL : A4 iL) (TR : A4 iR) :
    List (L ⊕ R) → Prop
  | [] => True
  | [Sum.inl a] => TL.rep a = a ∧ a ≠ 1
  | [Sum.inr b] => TR.rep b = b ∧ b ≠ 1
  | Sum.inl a :: Sum.inr b :: rest => TL.rep a = a ∧ a ≠ 1 ∧ A9 TL TR (Sum.inr b :: rest)
  | Sum.inr b :: Sum.inl a :: rest => TR.rep b = b ∧ b ≠ 1 ∧ A9 TL TR (Sum.inl a :: rest)
  | Sum.inl _ :: Sum.inl _ :: _ => False
  | Sum.inr _ :: Sum.inr _ :: _ => False
private abbrev Ad {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (TL : A4 iL) (TR : A4 iR) : Type :=
  {w : List (L ⊕ R) // A9 TL TR w} × S
private lemma cY {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} {TL : A4 iL} {TR : A4 iR}
    {a : L} {w : List (L ⊕ R)} (fc : TL.rep a = a) (fb : a ≠ 1)
    (hw : A9 TL TR w) (fa : ∀ x rest, w ≠ Sum.inl x :: rest) :
    A9 TL TR (Sum.inl a :: w) := by
  rcases w with _ | ⟨x | y, rest⟩
  · exact ⟨fc, fb⟩
  · exact absurd rfl (fa x rest)
  · exact ⟨fc, fb, hw⟩
private lemma cZ {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} {TL : A4 iL} {TR : A4 iR}
    {b : R} {w : List (L ⊕ R)} (fb : TR.rep b = b) (hb2 : b ≠ 1)
    (hw : A9 TL TR w) (fa : ∀ y rest, w ≠ Sum.inr y :: rest) :
    A9 TL TR (Sum.inr b :: w) := by
  rcases w with _ | ⟨x | y, rest⟩
  · exact ⟨fb, hb2⟩
  · exact ⟨fb, hb2, hw⟩
  · exact absurd rfl (fa y rest)
private noncomputable def b9 {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (TL : A4 iL) (TR : A4 iR) (a : L) :
    Ad TL TR → Ad TL TR
  | (⟨[], _⟩, s) => letI := Classical.propDecidable (TL.rep (iL s * a) = 1)
    if h1 : TL.rep (iL s * a) = 1 then (⟨[], trivial⟩, TL.rem (iL s * a))
    else (⟨[Sum.inl (TL.rep (iL s * a))], ⟨aH TL _, h1⟩⟩, TL.rem (iL s * a))
  | (⟨Sum.inl x :: rest, hw⟩, s) => letI := Classical.propDecidable (TL.rep (x * iL s * a) = 1)
    have fa : A9 TL TR rest ∧ ∀ x' r', rest ≠ Sum.inl x' :: r' := by
      rcases rest with _ | ⟨x' | y', r'⟩
      · exact ⟨trivial, fun _ _ h => by cases h⟩
      · exact fEl hw
      · exact ⟨hw.2.2, fun _ _ h => by cases h⟩
    if h1 : TL.rep (x * iL s * a) = 1 then (⟨rest, fa.1⟩, TL.rem (x * iL s * a))
    else (⟨Sum.inl (TL.rep (x * iL s * a)) :: rest, cY (aH TL _) h1 fa.1 fa.2⟩,
      TL.rem (x * iL s * a))
  | (⟨Sum.inr y :: rest, hw⟩, s) => letI := Classical.propDecidable (TL.rep (iL s * a) = 1)
    if h1 : TL.rep (iL s * a) = 1 then (⟨Sum.inr y :: rest, hw⟩, TL.rem (iL s * a))
    else (⟨Sum.inl (TL.rep (iL s * a)) :: Sum.inr y :: rest, ⟨aH TL _, h1, hw⟩⟩, TL.rem (iL s * a))
private lemma dO {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (fc : fIn iL)
    (TL : A4 iL) (TR : A4 iR) (nf : Ad TL TR) :
    b9 TL TR 1 nf = nf := by
  rcases nf with ⟨⟨w, hw⟩, s⟩
  have fa : TL.rep (iL s) = 1 := (cz TL _).mpr ⟨s, rfl⟩
  have fb : TL.rem (iL s) = s := by simpa [ds fc TL] using ce fc TL 1 s
  rcases w with _ | ⟨x | y, rest⟩
  · simp [b9, fa, fb]
  · have hx : TL.rep x = x ∧ x ≠ 1 := by
      rcases rest with _ | ⟨_ | _, _⟩
      · exact hw
      · exact fEl hw
      · exact ⟨hw.1, hw.2.1⟩
    have fd : TL.rep (x * iL s) = x := by rw [TL.rep_mul, hx.1]
    have hrem : TL.rem (x * iL s) = s := by
      rw [ce fc TL]
      have h0 : TL.rem x = 1 := fc (by
        have h := TL.spec x; rw [hx.1] at h; simpa using h)
      rw [h0, one_mul]
    simp [b9, fd, hx.2, hrem]
  · simp [b9, fa, fb]
private lemma em {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (fb : fIn iL)
    (TL : A4 iL) (TR : A4 iR) (a b : L) (nf : Ad TL TR) :
    b9 TL TR b (b9 TL TR a nf) = b9 TL TR (a * b) nf := by
  classical
  have hstep : ∀ g : L, (TL.rep g = 1 → iL (TL.rem g) * b = g * b) ∧
      (TL.rep g ≠ 1 → TL.rep g * iL (TL.rem g) * b = g * b) := fun g =>
    ⟨fun h => by have hs := TL.spec g; rw [h, one_mul] at hs; rw [hs], fun _ => by rw [TL.spec]⟩
  have _ := fb; rcases nf with ⟨⟨w, hw⟩, s⟩
  rcases w with _ | ⟨x | y, rest⟩
  · dsimp only [b9]; by_cases h1 : TL.rep (iL s * a) = 1
    · rw [dif_pos h1]; dsimp only [b9]; simp_rw [(hstep _).1 h1, mul_assoc]
    · rw [dif_neg h1]; dsimp only [b9]; simp_rw [(hstep _).2 h1, mul_assoc]
  · dsimp only [b9]; by_cases h1 : TL.rep (x * iL s * a) = 1
    · rw [dif_pos h1]
      have fa : iL (TL.rem (x * iL s * a)) * b = x * iL s * (a * b) := by
        rw [(hstep _).1 h1, mul_assoc]
      rcases rest with _ | ⟨x' | y', r'⟩
      · dsimp only [b9]; simp_rw [fa]
      · exact fEl hw
      · dsimp only [b9]; simp_rw [fa]
    · rw [dif_neg h1]; dsimp only [b9]; simp_rw [(hstep _).2 h1, mul_assoc]
  · dsimp only [b9]; by_cases h1 : TL.rep (iL s * a) = 1
    · rw [dif_pos h1]; dsimp only [b9]; simp_rw [(hstep _).1 h1, mul_assoc]
    · rw [dif_neg h1]; dsimp only [b9]; simp_rw [(hstep _).2 h1, mul_assoc]
private noncomputable def ba {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (TL : A4 iL) (TR : A4 iR) (b : R) :
    Ad TL TR → Ad TL TR
  | (⟨[], _⟩, s) => letI := Classical.propDecidable (TR.rep (iR s * b) = 1)
    if h1 : TR.rep (iR s * b) = 1 then (⟨[], trivial⟩, TR.rem (iR s * b))
    else (⟨[Sum.inr (TR.rep (iR s * b))], ⟨aH TR _, h1⟩⟩, TR.rem (iR s * b))
  | (⟨Sum.inl x :: rest, hw⟩, s) => letI := Classical.propDecidable (TR.rep (iR s * b) = 1)
    if h1 : TR.rep (iR s * b) = 1 then (⟨Sum.inl x :: rest, hw⟩, TR.rem (iR s * b))
    else (⟨Sum.inr (TR.rep (iR s * b)) :: Sum.inl x :: rest, ⟨aH TR _, h1, hw⟩⟩, TR.rem (iR s * b))
  | (⟨Sum.inr y :: rest, hw⟩, s) => letI := Classical.propDecidable (TR.rep (y * iR s * b) = 1)
    have fa : A9 TL TR rest ∧ ∀ y' r', rest ≠ Sum.inr y' :: r' := by
      rcases rest with _ | ⟨x' | y', r'⟩
      · exact ⟨trivial, fun _ _ h => by cases h⟩
      · exact ⟨hw.2.2, fun _ _ h => by cases h⟩
      · exact fEl hw
    if h1 : TR.rep (y * iR s * b) = 1 then (⟨rest, fa.1⟩, TR.rem (y * iR s * b))
    else (⟨Sum.inr (TR.rep (y * iR s * b)) :: rest, cZ (aH TR _) h1 fa.1 fa.2⟩,
      TR.rem (y * iR s * b))
private lemma dP {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (fc : fIn iR)
    (TL : A4 iL) (TR : A4 iR) (nf : Ad TL TR) :
    ba TL TR 1 nf = nf := by
  rcases nf with ⟨⟨w, hw⟩, s⟩
  have fa : TR.rep (iR s) = 1 := (cz TR _).mpr ⟨s, rfl⟩
  have fb : TR.rem (iR s) = s := by simpa [ds fc TR] using ce fc TR 1 s
  rcases w with _ | ⟨x | y, rest⟩
  · simp [ba, fa, fb]
  · simp [ba, fa, fb]
  · have hy : TR.rep y = y ∧ y ≠ 1 := by
      rcases rest with _ | ⟨_ | _, _⟩
      · exact hw
      · exact ⟨hw.1, hw.2.1⟩
      · exact fEl hw
    have fd : TR.rep (y * iR s) = y := by rw [TR.rep_mul, hy.1]
    have hrem : TR.rem (y * iR s) = s := by
      rw [ce fc TR]
      have h0 : TR.rem y = 1 := fc (by
        have h := TR.spec y; rw [hy.1] at h; simpa using h)
      rw [h0, one_mul]
    simp [ba, fd, hy.2, hrem]
private lemma en {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (TL : A4 iL) (TR : A4 iR)
    (a b : R) (nf : Ad TL TR) :
    ba TL TR b (ba TL TR a nf) = ba TL TR (a * b) nf := by
  classical
  have hstep : ∀ g : R, (TR.rep g = 1 → iR (TR.rem g) * b = g * b) ∧
      (TR.rep g ≠ 1 → TR.rep g * iR (TR.rem g) * b = g * b) := fun g =>
    ⟨fun h => by have hs := TR.spec g; rw [h, one_mul] at hs; rw [hs], fun _ => by rw [TR.spec]⟩
  rcases nf with ⟨⟨w, hw⟩, s⟩
  rcases w with _ | ⟨x | y, rest⟩
  · dsimp only [ba]; by_cases h1 : TR.rep (iR s * a) = 1
    · rw [dif_pos h1]; dsimp only [ba]; simp_rw [(hstep _).1 h1, mul_assoc]
    · rw [dif_neg h1]; dsimp only [ba]; simp_rw [(hstep _).2 h1, mul_assoc]
  · dsimp only [ba]; by_cases h1 : TR.rep (iR s * a) = 1
    · rw [dif_pos h1]; dsimp only [ba]; simp_rw [(hstep _).1 h1, mul_assoc]
    · rw [dif_neg h1]; dsimp only [ba]; simp_rw [(hstep _).2 h1, mul_assoc]
  · dsimp only [ba]; by_cases h1 : TR.rep (y * iR s * a) = 1
    · rw [dif_pos h1]
      have fa : iR (TR.rem (y * iR s * a)) * b = y * iR s * (a * b) := by
        rw [(hstep _).1 h1, mul_assoc]
      rcases rest with _ | ⟨x' | y', r'⟩
      · dsimp only [ba]; simp_rw [fa]
      · dsimp only [ba]; simp_rw [fa]
      · exact fEl hw
    · rw [dif_neg h1]; dsimp only [ba]; simp_rw [(hstep _).2 h1, mul_assoc]
private lemma dR {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (fc : fIn iL)
    (TL : A4 iL) (TR : A4 iR) (t : S) (nf : Ad TL TR) :
    b9 TL TR (iL t) nf = (nf.1, nf.2 * t) := by
  have heq : b9 TL TR (iL t) (nf.1, nf.2) = b9 TL TR 1 (nf.1, nf.2 * t) := by
    rcases nf with ⟨⟨w, hw⟩, s⟩
    have hm : iL s * iL t = iL (s * t) * 1 := by rw [mul_one, map_mul]
    rcases w with _ | ⟨x | y, rest⟩
    · exact cAg (fun (g : L) => (letI := Classical.propDecidable (TL.rep g = 1)
        if h1 : TL.rep g = 1 then (⟨[], trivial⟩, TL.rem g)
        else (⟨[Sum.inl (TL.rep g)], ⟨aH TL g, h1⟩⟩, TL.rem g) : Ad TL TR)) hm
    · have fb : x * iL s * iL t = x * iL (s * t) * 1 := by rw [mul_one, map_mul, mul_assoc]
      have fa : A9 TL TR rest ∧ ∀ x' r', rest ≠ Sum.inl x' :: r' := by
        rcases rest with _ | ⟨_ | _, _⟩
        · exact ⟨trivial, fun _ _ h => by cases h⟩
        · exact fEl hw
        · exact ⟨hw.2.2, fun _ _ h => by cases h⟩
      exact cAg (fun (g : L) => (letI := Classical.propDecidable (TL.rep g = 1)
        if h1 : TL.rep g = 1 then (⟨rest, fa.1⟩, TL.rem g)
        else (⟨Sum.inl (TL.rep g) :: rest, cY (aH TL g) h1 fa.1 fa.2⟩, TL.rem g) : Ad TL TR)) fb
    · exact cAg (fun (g : L) => (letI := Classical.propDecidable (TL.rep g = 1)
        if h1 : TL.rep g = 1 then (⟨Sum.inr y :: rest, hw⟩, TL.rem g)
        else (⟨Sum.inl (TL.rep g) :: Sum.inr y :: rest,
          ⟨aH TL g, h1, hw⟩⟩, TL.rem g) : Ad TL TR)) hm
  rw [heq, dO fc]
private lemma eR {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (fc : fIn iR)
    (TL : A4 iL) (TR : A4 iR) (t : S) (nf : Ad TL TR) :
    ba TL TR (iR t) nf = (nf.1, nf.2 * t) := by
  have heq : ba TL TR (iR t) (nf.1, nf.2) = ba TL TR 1 (nf.1, nf.2 * t) := by
    rcases nf with ⟨⟨w, hw⟩, s⟩
    have hm : iR s * iR t = iR (s * t) * 1 := by rw [mul_one, map_mul]
    rcases w with _ | ⟨x | y, rest⟩
    · exact cAg (fun (g : R) => (letI := Classical.propDecidable (TR.rep g = 1)
        if h1 : TR.rep g = 1 then (⟨[], trivial⟩, TR.rem g)
        else (⟨[Sum.inr (TR.rep g)], ⟨aH TR g, h1⟩⟩, TR.rem g) : Ad TL TR)) hm
    · exact cAg (fun (g : R) => (letI := Classical.propDecidable (TR.rep g = 1)
        if h1 : TR.rep g = 1 then (⟨Sum.inl x :: rest, hw⟩, TR.rem g)
        else (⟨Sum.inr (TR.rep g) :: Sum.inl x :: rest,
          ⟨aH TR g, h1, hw⟩⟩, TR.rem g) : Ad TL TR)) hm
    · have fb : y * iR s * iR t = y * iR (s * t) * 1 := by rw [mul_one, map_mul, mul_assoc]
      have fa : A9 TL TR rest ∧ ∀ y' r', rest ≠ Sum.inr y' :: r' := by
        rcases rest with _ | ⟨_ | _, _⟩
        · exact ⟨trivial, fun _ _ h => by cases h⟩
        · exact ⟨hw.2.2, fun _ _ h => by cases h⟩
        · exact fEl hw
      exact cAg (fun (g : R) => (letI := Classical.propDecidable (TR.rep g = 1)
        if h1 : TR.rep g = 1 then (⟨rest, fa.1⟩, TR.rem g)
        else (⟨Sum.inr (TR.rep g) :: rest, cZ (aH TR g) h1 fa.1 fa.2⟩, TR.rem g) : Ad TL TR)) fb
  rw [heq, dP fc]
private noncomputable def cK {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (fa : fIn iL) (fd : fIn iR)
    (TL : A4 iL) (TR : A4 iR) :
    Ah iL iR →* (Perm (Ad TL TR))ᵐᵒᵖ :=
  let fc : L →* (Perm (Ad TL TR))ᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op
        { toFun := b9 TL TR a
          invFun := b9 TL TR a⁻¹
          left_inv := fun nf => by rw [em fa, mul_inv_cancel, dO fa]
          right_inv := fun nf => by rw [em fa, inv_mul_cancel, dO fa] }
      map_one' := MulOpposite.unop_injective (Equiv.ext (dO fa TL TR))
      map_mul' := fun a b =>
        MulOpposite.unop_injective (Equiv.ext fun nf => (em fa TL TR a b nf).symm) }
  let fb : R →* (Perm (Ad TL TR))ᵐᵒᵖ :=
    { toFun := fun b => MulOpposite.op
        { toFun := ba TL TR b
          invFun := ba TL TR b⁻¹
          left_inv := fun nf => by rw [en, mul_inv_cancel, dP fd]
          right_inv := fun nf => by rw [en, inv_mul_cancel, dP fd] }
      map_one' := MulOpposite.unop_injective (Equiv.ext (dP fd TL TR))
      map_mul' := fun a b =>
        MulOpposite.unop_injective (Equiv.ext fun nf => (en TL TR a b nf).symm) }
  da fc fb fun s => by
    apply MulOpposite.unop_injective; apply Equiv.ext; intro nf
    change b9 TL TR (iL s) nf = ba TL TR (iR s) nf; rw [dR fa, eR fd]
private noncomputable def ax {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (fb : fIn iL) (fa : fIn iR)
    (TL : A4 iL) (TR : A4 iR) (m : Ah iL iR) : Ad TL TR :=
  (cK fb fa TL TR m).unop (⟨[], trivial⟩, 1)
private lemma b6 {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (fb : fIn iL) (fa : fIn iR)
    (TL : A4 iL) (TR : A4 iR) (m : Ah iL iR) (a : L) :
    ax fb fa TL TR (m * aA iL iR a) = b9 TL TR a (ax fb fa TL TR m) := by
  simp [ax, map_mul, cK, eD]
private lemma bu {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (fb : fIn iL) (fa : fIn iR)
    (TL : A4 iL) (TR : A4 iR) (m : Ah iL iR) (b : R) :
    ax fb fa TL TR (m * aW iL iR b) = ba TL TR b (ax fb fa TL TR m) := by
  simp [ax, map_mul, cK, eE]
private def aE {S L R : Type} [Group S] [Group L] [Group R]
    (iL : S →* L) (iR : S →* R) : List (L ⊕ R) → Ah iL iR
  | [] => 1
  | Sum.inl a :: rest => aE iL iR rest * aA iL iR a
  | Sum.inr b :: rest => aE iL iR rest * aW iL iR b
private def bA {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (TL : A4 iL) (TR : A4 iR)
    (nf : Ad TL TR) : Ah iL iR := aE iL iR nf.1.1 * aA iL iR (iL nf.2)
private lemma d2 {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (fb : fIn iL) (fa : fIn iR) :
    fIn (aA iL iR) := by
  let TL := cv fb; let TR := cv fa
  suffices hker : ∀ a : L, aA iL iR a = 1 → a = 1 from
    fun a b hab => eq_of_mul_inv_eq_one (hker _ (by rw [map_mul, map_inv, hab, mul_inv_cancel]))
  intro a ha; have h1 := cAg (ax fb fa TL TR) ha
  have h0 : ax fb fa TL TR 1 = (⟨[], trivial⟩, 1) := by simp [ax]
  have hL : ax fb fa TL TR (aA iL iR a) = b9 TL TR a (⟨[], trivial⟩, 1) := by
    simpa [h0] using b6 fb fa TL TR 1 a
  rw [hL, h0] at h1; have fc : iL (1 : S) * a = a := by rw [map_one, one_mul]
  dsimp only [b9] at h1; by_cases hr : TL.rep a = 1
  · have hr' : TL.rep (iL (1 : S) * a) = 1 := by rwa [fc]
    rw [dif_pos hr', fc] at h1
    have hs := TL.spec a; rw [hr, one_mul, (Prod.mk.inj h1).2, map_one] at hs; exact hs.symm
  · have hr' : TL.rep (iL (1 : S) * a) ≠ 1 := by rwa [fc]
    rw [dif_neg hr'] at h1
    cases Subtype.mk.inj (Prod.mk.inj h1).1
private lemma d3 {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (fb : fIn iL) (fa : fIn iR) :
    fIn (aW iL iR) := by
  let TL := cv fb; let TR := cv fa
  suffices hker : ∀ b : R, aW iL iR b = 1 → b = 1 from
    fun a b hab => eq_of_mul_inv_eq_one (hker _ (by rw [map_mul, map_inv, hab, mul_inv_cancel]))
  intro b hb; have h1 := cAg (ax fb fa TL TR) hb
  have h0 : ax fb fa TL TR 1 = (⟨[], trivial⟩, 1) := by simp [ax]
  have hR : ax fb fa TL TR (aW iL iR b) = ba TL TR b (⟨[], trivial⟩, 1) := by
    simpa [h0] using bu fb fa TL TR 1 b
  rw [hR, h0] at h1; have fc : iR (1 : S) * b = b := by rw [map_one, one_mul]
  dsimp only [ba] at h1; by_cases hr : TR.rep b = 1
  · have hr' : TR.rep (iR (1 : S) * b) = 1 := by rwa [fc]
    rw [dif_pos hr', fc] at h1
    have hs := TR.spec b; rw [hr, one_mul, (Prod.mk.inj h1).2, map_one] at hs; exact hs.symm
  · have hr' : TR.rep (iR (1 : S) * b) ≠ 1 := by rwa [fc]
    rw [dif_neg hr'] at h1
    cases Subtype.mk.inj (Prod.mk.inj h1).1
private lemma ew {S L R : Type} [Group S] [Group L] [Group R]
    {iL : S →* L} {iR : S →* R} (fc : fIn iL) (fe : fIn iR)
    (TL : A4 iL) (TR : A4 iR) :
    LeftInverse (bA TL TR) (ax fc fe TL TR) ∧ RightInverse (bA TL TR) (ax fc fe TL TR) := by
  have fb : ∀ (nf : Ad TL TR) (a : L), bA TL TR (b9 TL TR a nf) = bA TL TR nf * aA iL iR a := by
    classical
    rintro ⟨⟨w, hw⟩, s⟩ a
    have hsp : ∀ g : L, aA iL iR (TL.rep g) * aA iL iR (iL (TL.rem g)) =
        aA iL iR g := fun g => by rw [← map_mul, TL.spec]
    rcases w with _ | ⟨x | y, rest⟩
    · dsimp [b9, bA, aE]; by_cases h1 : TL.rep (iL s * a) = 1
      · simp only [h1, ↓reduceDIte, one_mul]
        have hs := hsp (iL s * a); rwa [h1, map_one, one_mul, map_mul] at hs
      · simp only [h1, ↓reduceDIte, one_mul]; have hs := hsp (iL s * a); rwa [map_mul] at hs
    · dsimp only [b9]; by_cases h1 : TL.rep (x * iL s * a) = 1
      · rw [dif_pos h1]; dsimp only [bA, aE]; have hs := hsp (x * iL s * a)
        rw [h1, map_one, one_mul, map_mul, map_mul] at hs; rw [hs]; simp only [mul_assoc]
      · rw [dif_neg h1]; dsimp only [bA, aE]; have hs := hsp (x * iL s * a)
        rw [map_mul, map_mul] at hs; simp only [← hs, mul_assoc]
    · dsimp only [b9]; by_cases h1 : TL.rep (iL s * a) = 1
      · simp only [h1, ↓reduceDIte, bA, aE, mul_assoc]
        have hs := hsp (iL s * a); rw [h1, map_one, one_mul, map_mul] at hs; rw [hs]
      · simp only [h1, ↓reduceDIte, bA, aE, mul_assoc]
        have hs := hsp (iL s * a); rw [map_mul] at hs; rw [hs]
  have fa : ∀ (nf : Ad TL TR) (b : R), bA TL TR (ba TL TR b nf) = bA TL TR nf * aW iL iR b := by
    rintro ⟨⟨w, hw⟩, s⟩ b
    have hsp : ∀ g : R, aW iL iR (TR.rep g) * aA iL iR (iL (TR.rem g)) =
        aW iL iR g := fun g => by rw [b8, ← map_mul, TR.spec]
    rcases w with _ | ⟨x | y, rest⟩
    · dsimp only [ba]; by_cases h1 : TR.rep (iR s * b) = 1
      · simp only [h1, ↓reduceDIte, bA, aE, one_mul]
        have hs := hsp (iR s * b); rw [h1, map_one, one_mul, map_mul, ← b8] at hs; exact hs
      · simp only [h1, ↓reduceDIte, bA, aE, one_mul]
        have hs := hsp (iR s * b); rw [map_mul, ← b8] at hs; exact hs
    · dsimp only [ba]; by_cases h1 : TR.rep (iR s * b) = 1
      · simp only [h1, ↓reduceDIte, bA, aE, mul_assoc]
        have hs := hsp (iR s * b); rw [h1, map_one, one_mul, map_mul, ← b8] at hs; rw [hs]
      · simp only [h1, ↓reduceDIte, bA, aE, mul_assoc]
        have hs := hsp (iR s * b); rw [map_mul, ← b8] at hs; rw [hs]
    · dsimp only [ba]; by_cases h1 : TR.rep (y * iR s * b) = 1
      · rw [dif_pos h1]; dsimp only [bA, aE]; have hs := hsp (y * iR s * b)
        rw [h1, map_one, one_mul, map_mul, map_mul, ← b8] at hs; rw [hs]; simp only [mul_assoc]
      · rw [dif_neg h1]; dsimp only [bA, aE]; have hs := hsp (y * iR s * b)
        rw [map_mul, map_mul, ← b8] at hs; simp only [← hs, mul_assoc]
  have fd : ∀ (y : FreeGroup (L ⊕ R)) (mx : Ah iL iR), bA TL TR (ax fc fe TL TR mx) = mx →
      bA TL TR (ax fc fe TL TR (mx * (conGen (Ac iL iR)).mk' y)) =
        mx * (conGen (Ac iL iR)).mk' y := by
    intro y
    refine FreeGroup.induction_on (C := fun y => ∀ mx : Ah iL iR,
        bA TL TR (ax fc fe TL TR mx) = mx →
        bA TL TR (ax fc fe TL TR (mx * (conGen (Ac iL iR)).mk' y)) = mx * (conGen (Ac iL iR)).mk' y)
      y (fun mx ihx => by rwa [map_one, mul_one])
      (fun g mx ihx => by
        rcases g with a | b
        · have he : (conGen (Ac iL iR)).mk' (fOf (Sum.inl a)) = aA iL iR a := rfl
          rw [he, b6, fb, ihx]
        · have he : (conGen (Ac iL iR)).mk' (fOf (Sum.inr b)) = aW iL iR b := rfl
          rw [he, bu, fa, ihx])
      (fun g _ mx ihx => by
        rcases g with a | b
        · have he : (conGen (Ac iL iR)).mk' (fOf (Sum.inl a))⁻¹ = aA iL iR a⁻¹ := by
            rw [map_inv]; exact (map_inv (aA iL iR) a).symm
          rw [he, b6, fb, ihx]
        · have he : (conGen (Ac iL iR)).mk' (fOf (Sum.inr b))⁻¹ = aW iL iR b⁻¹ := by
            rw [map_inv]; exact (map_inv (aW iL iR) b).symm
          rw [he, bu, fa, ihx])
      (fun u v ihu ihv mx ihx => by
        rw [map_mul, ← mul_assoc]; exact ihv _ (ihu mx ihx))
  refine ⟨fun m => ?_, fun ⟨⟨w, hw⟩, s⟩ => ?_⟩
  · refine (conGen (Ac iL iR)).induction_on m fun x => ?_
    have h0 := fd x 1 (by simp [ax, bA, aE]); rwa [one_mul] at h0
  · have ff : ∀ (v : List (L ⊕ R)) (hv : A9 TL TR v),
        ax fc fe TL TR (aE iL iR v) = (⟨v, hv⟩, 1) := by
      intro v
      induction v with
      | nil => intro _; simp [aE, ax]
      | cons g rest ih =>
        intro hv; rcases g with a | b
        · have fh : iL (1 : S) * a = a := by rw [map_one, one_mul]
          rcases rest with _ | ⟨x | y, r'⟩
          · have h1 := b6 fc fe TL TR (aE iL iR []) a; rw [ih trivial] at h1; refine h1.trans ?_
            have hrem1 : TL.rem a = 1 := fc (by have h := TL.spec a; rw [hv.1] at h; simpa using h)
            have hne : TL.rep (iL (1 : S) * a) ≠ 1 := by rw [fh, hv.1]; exact hv.2
            dsimp only [b9]; rw [dif_neg hne]; simp_rw [fh, hv.1, hrem1]
          · exact fEl hv
          · have h1 := b6 fc fe TL TR (aE iL iR (Sum.inr y :: r')) a
            rw [ih hv.2.2] at h1; refine h1.trans ?_
            have hrem1 : TL.rem a = 1 := fc (by have h := TL.spec a; rw [hv.1] at h; simpa using h)
            have hne : TL.rep (iL (1 : S) * a) ≠ 1 := by rw [fh, hv.1]; exact hv.2.1
            dsimp only [b9]; rw [dif_neg hne]; simp_rw [fh, hv.1, hrem1]
        · have fg : iR (1 : S) * b = b := by rw [map_one, one_mul]
          rcases rest with _ | ⟨x | y, r'⟩
          · have h1 := bu fc fe TL TR (aE iL iR []) b; rw [ih trivial] at h1; refine h1.trans ?_
            have hrem1 : TR.rem b = 1 := fe (by have h := TR.spec b; rw [hv.1] at h; simpa using h)
            have hne : TR.rep (iR (1 : S) * b) ≠ 1 := by rw [fg, hv.1]; exact hv.2
            dsimp only [ba]; rw [dif_neg hne]; simp_rw [fg, hv.1, hrem1]
          · have h1 := bu fc fe TL TR (aE iL iR (Sum.inl x :: r')) b
            rw [ih hv.2.2] at h1; refine h1.trans ?_
            have hrem1 : TR.rem b = 1 := fe (by have h := TR.spec b; rw [hv.1] at h; simpa using h)
            have hne : TR.rep (iR (1 : S) * b) ≠ 1 := by rw [fg, hv.1]; exact hv.2.1
            dsimp only [ba]; rw [dif_neg hne]; simp_rw [fg, hv.1, hrem1]
          · exact fEl hv
    dsimp [bA]; rw [b6, ff w hw, dR fc]; simp
private lemma dS (k : Type) [CommRing k] {S L R : Type}
    [Group S] [Group L] [Group R] {iL : S →* L} {iR : S →* R}
    (fs : fIn iL) (fw : fIn iR) :
    let M := Ah iL iR; let HL : Subgroup M := (aA iL iR).range
    let HR : Subgroup M := (aW iL iR).range; let HS : Subgroup M := ((aA iL iR).comp iL).range
    let QL := M ⧸ HL; let QR := M ⧸ HR; let QS := M ⧸ HS
    let pSL : QS → QL := qMp id fun _ _ h => QuotientGroup.leftRel_apply.mpr <| by
        obtain ⟨s, hs⟩ := QuotientGroup.leftRel_apply.mp h; exact ⟨iL s, hs⟩
    let pSR : QS → QR := qMp id fun _ _ h => QuotientGroup.leftRel_apply.mpr <| by
        obtain ⟨s, hs⟩ := QuotientGroup.leftRel_apply.mp h; exact ⟨iR s, by rw [← b8]; exact hs⟩
    let j : (QS →₀ k) →ₗ[k] (QL →₀ k) × (QR →₀ k) :=
      LinearMap.prod (lmapDomain k k pSL) (-(lmapDomain k k pSR))
    let f : (QL →₀ k) × (QR →₀ k) →ₗ[k] k := (lsum k fun _ => lmI).coprod (lsum k fun _ => lmI)
    fIn j ∧ fSj f ∧ range j = ker f := by
  classical
  intro M HL HR HS QL QR QS pSL pSR j f; let TL := cv fs; let TR := cv fw; let fe := ax fs fw TL TR
  obtain ⟨fr, fv⟩ := ew fs fw TL TR
  let fa : QS → {w : List (L ⊕ R) // A9 TL TR w} :=
    Quotient.lift (fun m => (fe m).1) fun d e hm => by
      obtain ⟨s, hs⟩ := QuotientGroup.leftRel_apply.mp hm; have l : e = d * aA iL iR (iL s) := by
        have fJ : aA iL iR (iL s) = d⁻¹ * e := hs; rw [fJ, mul_inv_cancel_left]
      dsimp only [fe]; rw [l, b6, dR fs]
  let fc : {w : List (L ⊕ R) // A9 TL TR w} → QS := fun w => qgM (aE iL iR w.1)
  have fh : ∀ w, fa (fc w) = w := fun w => by
    have h1 : aE iL iR w.1 = bA TL TR (w, 1) := by simp [bA]
    change (fe (aE iL iR w.1)).1 = w; rw [h1]; exact cAg Prod.fst (fv (w, 1))
  have fb : ∀ q, fc (fa q) = q := fun q => inductionOn q fun m => by
      change qgM (aE iL iR (fe m).1.1) = qgM m; apply QuotientGroup.eq.mpr; rw [MonoidHom.mem_range]
      refine ⟨(fe m).2, ?_⟩
      have hm : aE iL iR (fe m).1.1 * aA iL iR (iL (fe m).2) = m := fr m
      change aA iL iR (iL (fe m).2) = (aE iL iR (fe m).1.1)⁻¹ * m
      exact (inv_mul_cancel_left (aE iL iR (fe m).1.1) _).symm.trans
        (cAg ((aE iL iR (fe m).1.1)⁻¹ * ·) hm)
  let ff : {w : List (L ⊕ R) // A9 TL TR w} → {w : List (L ⊕ R) // A9 TL TR w}
    | ⟨Sum.inl _ :: rest, hw⟩ =>
      ⟨rest, by rcases rest with _ | ⟨_ | _, _⟩ <;> [exact trivial; exact fEl hw; exact hw.2.2]⟩
    | w => w
  let fd : {w : List (L ⊕ R) // A9 TL TR w} → {w : List (L ⊕ R) // A9 TL TR w}
    | ⟨Sum.inr _ :: rest, hw⟩ =>
      ⟨rest, by rcases rest with _ | ⟨_ | _, _⟩ <;> [exact trivial; exact hw.2.2; exact fEl hw]⟩
    | w => w
  let fm : QL → {w : List (L ⊕ R) // A9 TL TR w} :=
    Quotient.lift (fun m => ff (fe m).1) fun d e hm => by
      obtain ⟨a, ha⟩ := QuotientGroup.leftRel_apply.mp hm; have l : e = d * aA iL iR a := by
        change aA iL iR a = d⁻¹ * e at ha; rw [ha, mul_inv_cancel_left]
      dsimp only [fe]; rw [l, b6]; rcases h : ax fs fw TL TR d with ⟨⟨w, hw⟩, s⟩
      rcases w with _ | ⟨x | y, rest⟩
      · dsimp only [b9]; split_ifs <;> rfl
      · dsimp only [b9]; split_ifs
        · rcases rest with _ | ⟨_ | _, _⟩
          · rfl
          · exact fEl hw
          · rfl
        · rfl
      · dsimp only [b9]; split_ifs <;> rfl
  let fi : QR → {w : List (L ⊕ R) // A9 TL TR w} :=
    Quotient.lift (fun m => fd (fe m).1) fun d e hm => by
      obtain ⟨b, hb⟩ := QuotientGroup.leftRel_apply.mp hm; have l : e = d * aW iL iR b := by
        change aW iL iR b = d⁻¹ * e at hb; rw [hb, mul_inv_cancel_left]
      dsimp only [fe]; rw [l, bu]; rcases h : ax fs fw TL TR d with ⟨⟨w, hw⟩, s⟩
      rcases w with _ | ⟨x | y, rest⟩
      · dsimp only [ba]; split_ifs <;> rfl
      · dsimp only [ba]; split_ifs <;> rfl
      · dsimp only [ba]; split_ifs
        · rcases rest with _ | ⟨_ | _, _⟩
          · rfl
          · rfl
          · exact fEl hw
        · rfl
  have fA : ∀ u v : M, v⁻¹ = (u * v)⁻¹ * u := fun u v => by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have fz : ∀ u v w : M, (v * w)⁻¹ = (u * v * w)⁻¹ * u := fun u v w => by
    rw [mul_assoc]; exact fA u (v * w)
  have fl : ∀ i g : QL, fm i = fm g → i = g := fun i g => inductionOn₂ i g fun d e heq => by
      have hred : ∀ m : M, (qgM m : QL) = qgM (aE iL iR (ff (fe m).1).1) := fun m => by
        conv_lhs => rw [← fr m]
        dsimp only [bA, fe]; rcases h : ax fs fw TL TR m with ⟨⟨w, hw⟩, s⟩
        rcases w with _ | ⟨x | y, rest⟩
        · exact QuotientGroup.eq.mpr ⟨(iL s)⁻¹, by
            rw [map_inv]; exact fA (aE iL iR []) _⟩
        · have fM : (ff ⟨Sum.inl x :: rest, hw⟩).1 = rest := by
            rcases rest with _ | ⟨_ | _, _⟩
            · rfl
            · exact fEl hw
            · rfl
          exact QuotientGroup.eq.mpr ⟨(x * iL s)⁻¹, by
            rw [fM, map_inv, map_mul]; exact fz (aE iL iR rest) _ _⟩
        · exact QuotientGroup.eq.mpr ⟨(iL s)⁻¹, by
            rw [map_inv]; exact fA (aE iL iR (Sum.inr y :: rest)) _⟩
      exact (hred d).trans ((cAg (fun w => qgM (aE iL iR w.1)) heq).trans (hred e).symm)
  have fk : ∀ i g : QR, fi i = fi g → i = g := fun i g => inductionOn₂ i g fun d e heq => by
      have hred : ∀ m : M, (qgM m : QR) = qgM (aE iL iR (fd (fe m).1).1) := fun m => by
        conv_lhs => rw [← fr m]
        dsimp only [bA, fe]; rcases h : ax fs fw TL TR m with ⟨⟨w, hw⟩, s⟩
        rcases w with _ | ⟨x | y, rest⟩
        · exact QuotientGroup.eq.mpr ⟨(iR s)⁻¹, by
            rw [map_inv, ← b8]; exact fA (aE iL iR []) _⟩
        · exact QuotientGroup.eq.mpr ⟨(iR s)⁻¹, by
            rw [map_inv, ← b8]; exact fA (aE iL iR (Sum.inl x :: rest)) _⟩
        · have hdr : (fd ⟨Sum.inr y :: rest, hw⟩).1 = rest := by
            rcases rest with _ | ⟨_ | _, _⟩
            · rfl
            · rfl
            · exact fEl hw
          exact QuotientGroup.eq.mpr ⟨(y * iR s)⁻¹, by
            rw [hdr, map_inv, map_mul, ← b8]; exact fz (aE iL iR rest) _ _⟩
      exact (hred d).trans ((cAg (fun w => qgM (aE iL iR w.1)) heq).trans (hred e).symm)
  have fj : ∀ q : QS, fm (pSL q) = ff (fa q) := fun q => inductionOn q fun _ => rfl
  have fg : ∀ q : QS, fi (pSR q) = fd (fa q) := fun q => inductionOn q fun _ => rfl
  have fD : fIn j := by
    intro p o fO; rw [← sub_eq_zero]; set c := p - o
    have hc : j c = 0 := by rw [map_sub, fO, sub_self]
    by_contra fP; have fK : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr fP
    obtain ⟨q, hq, fq⟩ := Finset.exists_max_image c.support (fun u => (fa u).1.length) fK
    have fQ : (lmapDomain k k pSL c) (pSL q) = 0 := Finsupp.ext_iff.mp (cAg Prod.fst hc) (pSL q)
    have fG : (lmapDomain k k pSR c) (pSR q) = 0 :=
      Finsupp.ext_iff.mp (neg_eq_zero.mp (cAg Prod.snd hc)) (pSR q)
    rcases hw : (fa q).1 with _ | ⟨x | y, rest⟩
    · have honly : (lmapDomain k k pSR c) (pSR q) = c q := by
        rw [lmapDomain_apply, mapDomain, Finsupp.sum_apply, Finsupp.sum, fSS q]
        · simp
        · intro u hu huq; rw [single_apply, if_neg]; intro hpeq
          have hwR : fd (fa u) = fd (fa q) := by
            have h1 : fi (pSR u) = fi (pSR q) := cAg fi hpeq; simpa [fg] using h1
          have hlen := fq u hu; rw [hw] at hlen; rcases hwu : (fa u).1 with _ | _
          · apply huq; rw [← fb u, ← fb q]; congr 1; exact sbE (hwu.trans hw.symm)
          · simp [hwu] at hlen
        · exact fun h => absurd hq h
      exact Finsupp.mem_support_iff.mp hq (honly.symm.trans fG)
    · have honly : (lmapDomain k k pSR c) (pSR q) = c q := by
        rw [lmapDomain_apply, mapDomain, Finsupp.sum_apply, Finsupp.sum, fSS q]
        · simp
        · intro u hu huq; rw [single_apply, if_neg]; intro hpeq
          have hwR : (fd (fa u)).1 = (fd (fa q)).1 := cAg Subtype.val (by
              have h1 := cAg fi hpeq; exact (fg u).symm.trans (h1.trans (fg q)))
          have hdq : (fd (fa q)).1 = Sum.inl x :: rest := by
            rcases hq' : fa q with ⟨wq, hwq⟩; rw [hq'] at hw; subst hw; rfl
          rw [hdq] at hwR; have hlen : (fa u).1.length ≤ (fa q).1.length := fq u hu
          rcases hq' : fa u with ⟨wu, hwu⟩
          rw [hq'] at hwR hlen; rcases wu with _ | ⟨x' | y', r'⟩
          · cases hwR
          · dsimp [ff, fd] at hwR; apply huq; rw [← fb u, ← fb q]
            exact cAg fc (sbE (by rw [hq', hw]; exact hwR))
          · dsimp [fd] at hwR; change (Sum.inr y' :: r').length ≤ (fa q).1.length at hlen
            rw [hwR, hw] at hlen; simp at hlen
        · exact fun h => absurd hq h
      exact Finsupp.mem_support_iff.mp hq (honly.symm.trans fG)
    · have honly : (lmapDomain k k pSL c) (pSL q) = c q := by
        rw [lmapDomain_apply, mapDomain, Finsupp.sum_apply, Finsupp.sum, fSS q]
        · simp
        · intro u hu huq; rw [single_apply, if_neg]; intro hpeq
          have fu : (ff (fa u)).1 = (ff (fa q)).1 := cAg Subtype.val (by
              have h1 := cAg fm hpeq; exact (fj u).symm.trans (h1.trans (fj q)))
          have hdq : (ff (fa q)).1 = Sum.inr y :: rest := by
            rcases hq' : fa q with ⟨wq, hwq⟩; rw [hq'] at hw; subst hw; rfl
          rw [hdq] at fu; have hlen : (fa u).1.length ≤ (fa q).1.length := fq u hu
          rcases hq' : fa u with ⟨wu, hwu⟩
          rw [hq'] at fu hlen; rcases wu with _ | ⟨x' | y', r'⟩
          · cases fu
          · dsimp [ff] at fu; change (Sum.inl x' :: r').length ≤ (fa q).1.length at hlen
            rw [fu, hw] at hlen; simp at hlen
          · dsimp [ff] at fu; apply huq; rw [← fb u, ← fb q]
            exact cAg fc (sbE (by rw [hq', hw]; exact fu))
        · exact fun h => absurd hq h
      exact Finsupp.mem_support_iff.mp hq (honly.symm.trans fQ)
  have fy : fSj f := fun a => ⟨(single (qgM 1) a, 0), by simp [f]⟩
  have fx : range j = ker f := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩; rw [mem_ker]
      induction c using fIL with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single q a => simp [j, f, map_neg]
    · have ft : ∀ (n : ℕ) (w : {w : List (L ⊕ R) // A9 TL TR w}), w.1.length = n → ∀ a : k,
          (single (pSL (fc w)) a, (0 : QR →₀ k)) - (single (qgM 1 : QL) a, 0) ∈ range j ∧
          ((0 : QL →₀ k), single (pSR (fc w)) a) - (single (qgM 1 : QL) a, 0) ∈ range j := by
        intro n
        induction n with
        | zero =>
          rintro ⟨w, hw⟩ hlen a
          cases List.eq_nil_of_length_eq_zero hlen
          have fF : pSL (fc ⟨[], hw⟩) = qgM 1 := rfl; refine ⟨by simp [fF], ?_⟩
          refine ⟨-single (fc ⟨[], hw⟩) a, ?_⟩
          apply pEx <;> simp [j, map_neg, fF]
        | succ m ih =>
          rintro ⟨w, hw⟩ hlen a; rcases w with _ | ⟨x | y, rest⟩
          · cases hlen
          · have hr : A9 TL TR rest := by
              rcases rest with _ | ⟨_ | _, _⟩ <;> [exact trivial; exact fEl hw; exact hw.2.2]
            obtain ⟨fI, _⟩ := ih ⟨rest, hr⟩ (by simpa using hlen) a
            have fC : pSL (fc ⟨Sum.inl x :: rest, hw⟩) = pSL (fc ⟨rest, hr⟩) := by
              apply fl; change ff (fa (fc ⟨Sum.inl x :: rest, hw⟩)) = ff (fa (fc ⟨rest, hr⟩))
              rw [fh, fh]; rcases rest with _ | ⟨_ | _, _⟩
              · rfl
              · exact fEl hw
              · rfl
            refine ⟨by rwa [fC], ?_⟩
            have hstep : ((0 : QL →₀ k), single (pSR (fc ⟨Sum.inl x :: rest, hw⟩)) a) -
                (single (pSL (fc ⟨rest, hr⟩)) a, 0) ∈ range j := by
              refine ⟨-single (fc ⟨Sum.inl x :: rest, hw⟩) a, ?_⟩
              apply pEx <;> simp [j, map_neg, fC]
            have hadd := (range j).add_mem hstep fI; rwa [sub_add_sub_cancel] at hadd
          · have hr : A9 TL TR rest := by
              rcases rest with _ | ⟨_ | _, _⟩ <;> [exact trivial; exact hw.2.2; exact fEl hw]
            obtain ⟨_, fH⟩ := ih ⟨rest, hr⟩ (by simpa using hlen) a
            have fB : pSR (fc ⟨Sum.inr y :: rest, hw⟩) = pSR (fc ⟨rest, hr⟩) := by
              apply fk; change fd (fa (fc ⟨Sum.inr y :: rest, hw⟩)) = fd (fa (fc ⟨rest, hr⟩))
              rw [fh, fh]; rcases rest with _ | ⟨_ | _, _⟩
              · rfl
              · rfl
              · exact fEl hw
            have hstep : (single (pSL (fc ⟨Sum.inr y :: rest, hw⟩)) a, (0 : QR →₀ k)) -
                (0, single (pSR (fc ⟨rest, hr⟩)) a) ∈ range j := by
              refine ⟨single (fc ⟨Sum.inr y :: rest, hw⟩) a, ?_⟩
              apply pEx <;> simp [j, fB]
            have hadd := (range j).add_mem hstep fH; rw [sub_add_sub_cancel] at hadd
            exact ⟨hadd, by rwa [fB]⟩
      rintro ⟨u, v⟩ huv; have hred : (u, v) - (single (qgM 1 : QL) (f (u, v)), 0) ∈ range j := by
        clear huv; have fp : (u, v) = (u, 0) + (0, v) := by simp
        rw [fp, map_add, single_add]
        have fo : ((u, (0 : QR →₀ k)) + (0, v)) - (single (qgM 1) (f (u, 0)) +
              single (qgM 1) (f (0, v)), 0) = ((u, 0) - (single (qgM 1) (f (u, 0)), 0)) +
            ((0, v) - (single (qgM 1) (f (0, v)), 0)) := by
          refine pEx (by ext; simp; abel) (by ext; simp)
        rw [fo]; clear fp fo; refine (range j).add_mem ?_ ?_
        · induction u using fIL with
          | zero =>
            have h0 : f (0, 0) = 0 := map_zero f
            rw [h0, single_zero, sub_self]; exact (range j).zero_mem
          | add x y hx hy =>
            have hxy : ((x + y, (0 : QR →₀ k)) - (single (qgM 1) (f (x + y, 0)), (0 : QR →₀ k))) =
              ((x, 0) - (single (qgM 1) (f (x, 0)), 0)) +
              ((y, 0) - (single (qgM 1) (f (y, 0)), 0)) := by
              have h1 : ((x + y, (0 : QR →₀ k))) = (x, 0) + (y, 0) := by simp
              rw [h1, map_add, single_add]; refine pEx (by ext; simp; abel) (by ext; simp)
            have hx' : ((x, (0 : QR →₀ k)) - (single (qgM 1) (f (x, 0)), (0 : QR →₀ k))) ∈
                range j := hx
            have hy' : ((y, (0 : QR →₀ k)) - (single (qgM 1) (f (y, 0)), (0 : QR →₀ k))) ∈
                range j := hy
            rw [hxy]; exact (range j).add_mem hx' hy'
          | single qL a =>
            refine inductionOn qL fun m => ?_
            have hq : (qgM m : QL) = pSL (fc (fa (qgM m))) := by rw [fb]; rfl
            have he : f (single (qgM m) a, 0) = a := by simp [f]
            rw [he]; simpa only [← hq] using (ft _ (fa (qgM m)) rfl a).1
        · induction v using fIL with
          | zero =>
            have h0 : f (0, 0) = 0 := map_zero f
            rw [h0, single_zero, sub_self]; exact (range j).zero_mem
          | add x y hx hy =>
            have hxy : (((0 : QL →₀ k), x + y) - (single (qgM 1) (f (0, x + y)), (0 : QR →₀ k))) =
              ((0, x) - (single (qgM 1) (f (0, x)), 0)) +
              ((0, y) - (single (qgM 1) (f (0, y)), 0)) := by
              have h1 : (((0 : QL →₀ k), x + y)) = (0, x) + (0, y) := by simp
              rw [h1, map_add, single_add]; refine pEx (by ext; simp; abel) (by ext; simp)
            have hx' : (((0 : QL →₀ k), x) - (single (qgM 1) (f (0, x)), (0 : QR →₀ k))) ∈
                range j := hx
            have hy' : (((0 : QL →₀ k), y) - (single (qgM 1) (f (0, y)), (0 : QR →₀ k))) ∈
                range j := hy
            rw [hxy]; exact (range j).add_mem hx' hy'
          | single qR a =>
            refine inductionOn qR fun m => ?_
            have hq : (qgM m : QR) = pSR (fc (fa (qgM m))) := by rw [fb]; rfl
            have he : f (0, single (qgM m) a) = a := by simp [f]
            rw [he]; simpa only [← hq] using (ft _ (fa (qgM m)) rfl a).2
      simpa [LinearMap.mem_ker.mp huv] using hred
  exact ⟨fD, fy, fx⟩
private noncomputable def an (k : Type) [CommRing k] {G H : Type} [Group G] [Group H]
    (d : H →* G) : Rep k G := Rep.of
    { toFun := fun g => lmapDomain k k (qMp (s₁ := qLR d.range)
          (s₂ := qLR d.range) (fun x => g * x) fun x y hxy => by
          rw [leftRel_apply] at hxy ⊢; simpa [mul_assoc] using hxy)
      map_one' := by
        refine Finsupp.lhom_ext fun q a => inductionOn q fun x => ?_
        simp
      map_mul' := fun c b => by
        refine Finsupp.lhom_ext fun q a => inductionOn q fun x => ?_
        simp [mul_assoc] }
private noncomputable def aX (k : Type) [CommRing k] {G H : Type}
    [Group G] [Group H] (a : H →* G) :
    a0 k H ⟶ Rep.res a (an k a) := rOH
    ⟨lsingle (qgM 1 : G ⧸ a.range), fun h =>
      ext_ring <| by
        have hq : (qgM (a h * 1) : G ⧸ a.range) = qgM 1 :=
          qSd (QuotientGroup.leftRel_apply.mpr ⟨h⁻¹, by simp⟩)
        change single (qgM (1 : G) : G ⧸ a.range) (1 : k) =
          mapDomain (fun q : G ⧸ a.range => qMp (fun g => a h * g) _ q) (single (qgM 1) 1)
        simp only [mapDomain_single, Quotient.map'_mk'', hq]⟩
private noncomputable def eA (k : Type) [CommRing k] {G B A : Type}
    [Group G] [Group B] [Group A] (b : B →* G) (a : A →* G) (c : B →* A)
    (fa : a.comp c = b) : an k b ⟶ an k a := rOH
    ⟨lmapDomain k k (qMp id fun x y hxy => by
      obtain ⟨h, hh⟩ := QuotientGroup.leftRel_apply.mp hxy
      refine QuotientGroup.leftRel_apply.mpr ⟨c h, ?_⟩
      change a (c h) = x⁻¹ * y; rwa [show a (c h) = b h from DFunLike.congr_fun fa h]), fun g => by
      ext q; refine inductionOn q fun x => ?_
      simp⟩
private noncomputable def eB (k : Type) [CommRing k] {G H : Type} [Group G] [Group H]
    (a : H →* G) : an k a ⟶ a0 k G := rOH
    ⟨lsum k fun _ => lmI, fun g => by
      ext q; refine inductionOn q fun x => ?_
      simp⟩
private def bB {G H : Type} [Group G] [Group H] (d : H →* G) (n : ℕ) :
    (G ⧸ d.range) × (Fin n → G) ≃ Ae d n where
  toFun p := Quotient.lift (fun m => qMk (ag d n) fun i : Fin (n + 1) =>
        m⁻¹ * (ofFn fun j : Fin n => if (j : ℕ) < (i : ℕ) then p.2 j else 1).prod)
      (fun b a hm => by
        obtain ⟨h, hh⟩ := QuotientGroup.leftRel_apply.mp hm; have c : a⁻¹ = d h⁻¹ * b⁻¹ := by
          have : a = b * d h := by change d h = b⁻¹ * a at hh; rw [hh, mul_inv_cancel_left]
          rw [this, mul_inv_rev, map_inv]
        exact qSd ⟨h⁻¹, fun i => by dsimp only; rw [c, mul_assoc]⟩)
      p.1
  invFun := Quotient.lift (fun u => (qgM (u 0)⁻¹, fun i : Fin n => (u i.castSucc)⁻¹ * u i.succ))
    (fun u v ⟨h, hh⟩ => pEx (qSd <| QuotientGroup.leftRel_apply.mpr ⟨h⁻¹, by simp [← hh 0]⟩)
      (funext fun i => by simp [← hh, mul_assoc]))
  left_inv := fun ⟨q, g⟩ => inductionOn q fun m => by
    apply pEx
    · have hl : (ofFn fun j : Fin n => if (j : ℕ) < 0 then g j else 1) =
          List.replicate n 1 := List.ext_getElem (by simp) fun _ _ _ => by simp
      change qgM (m⁻¹ * (ofFn fun j : Fin n => if (j : ℕ) < 0 then g j else 1).prod)⁻¹ = qgM m
      rw [hl, List.prod_replicate, one_pow, mul_one, inv_inv]
    · have hid := (b4 G n).right_inv g; ext i; have hi := congrFun hid i; dsimp [b4] at hi
      simpa [mul_assoc] using hi
  right_inv z := inductionOn z fun u => by
    dsimp only; have hid := (b4 G n).left_inv (qMk (ag (mId G) n) u); obtain ⟨g0, fb⟩ := qEx hid
    have fa : g0 = u 0 := by
      have h0 : g0 * (ofFn fun j : Fin n =>
          if (j : ℕ) < 0 then (u j.castSucc)⁻¹ * u j.succ else 1).prod = u 0 := fb 0
      have hl : (ofFn fun j : Fin n => if (j : ℕ) < 0 then (u j.castSucc)⁻¹ * u j.succ else 1) =
          List.replicate n 1 := List.ext_getElem (by simp) fun _ _ _ => by simp
      rwa [hl, List.prod_replicate, one_pow, mul_one] at h0
    refine qSd ⟨1, fun i => ?_⟩
    rw [map_one, one_mul, inv_inv, ← fa]; exact fb i
private noncomputable def aL (k : Type) [CommRing k] {G H : Type}
    [Group G] [Group H] (a : H →* G) (n : ℕ) :
    ((Fin n → G) →₀ (G ⧸ a.range →₀ k)) ≃ₗ[k] A2 k a n := (Finsupp.curryLinearEquiv k).symm.trans
    ((fDC (Equiv.prodComm _ _)).trans (fDC (bB a n)))
private lemma bX (k : Type) [CommRing k] {G H : Type}
    [Group G] [Group H] (b : H →* G) (n : ℕ)
    (c : (Fin (n + 1) → G) →₀ (G ⧸ b.range →₀ k)) :
    aL k b n ((iChD (an k b) n).hom c) = aD k b n (aL k b (n + 1) c) := by
  let fd : ((Fin (n + 1) → G) →₀ (G ⧸ b.range →₀ k)) →ₗ[k] ((Fin n → G) →₀ (G ⧸ b.range →₀ k)) :=
    (iChD (an k b) n).hom
  change aL k b n (fd c) = aD k b n (aL k b (n + 1) c)
  have fb : ∀ (g : Fin (n + 1) → G) (m : G) (a : k), aL k b n (fd (single g (single (qgM m) a))) =
      aD k b n (aL k b (n + 1) (single g (single (qgM m) a))) := by
    intro g m a
    have ff : ∀ {r : ℕ} (v : Fin r → G) (x : G), aL k b r
          (single v (single (qgM x : G ⧸ b.range) a)) =
        single (bB b r (qgM x, v)) a := fun {r} v x => by
      let fe : ((Fin r → G) × (G ⧸ b.range) →₀ k) ≃ₗ[k] ((Fin r → G) →₀ (G ⧸ b.range →₀ k)) :=
        Finsupp.curryLinearEquiv k
      have hs : fe.symm (single v (single (qgM x : G ⧸ b.range) a)) =
          single (v, (qgM x : G ⧸ b.range)) a := fe.injective (by simp [fe])
      have h1 : aL k b r (single v (single (qgM x : G ⧸ b.range) a)) =
          fDC (R := k) (M := k) (bB b r) (fDC (R := k) (M := k) (Equiv.prodComm _ _)
              (fe.symm (single v (single (qgM x) a)))) := rfl
      rw [h1, hs]; simp
    let eL : ((Fin n → G) →₀ (G ⧸ b.range →₀ k)) →ₗ[k] A2 k b n := (aL k b n).toLinearMap
    let t0 : (Fin n → G) →₀ (G ⧸ b.range →₀ k) := single (fun i => g i.succ)
        ((an k b).ρ (g 0)⁻¹ (single (qgM m) a))
    let tj : Fin (n + 1) → ((Fin n → G) →₀ (G ⧸ b.range →₀ k)) := fun j =>
      (-1 : k) ^ ((j : ℕ) + 1) • single (contractNth j (· * ·) g) (single (qgM m) a)
    have fg : (iChD (an k b) n).hom (single g (single (qgM m) a)) = t0 + ∑ j : Fin (n + 1), tj j :=
      groupHomology.inhomogeneousChains.d_single (k := k) (A := an k b) n g (single (qgM m) a)
    refine (cAg eL fg).trans ?_
    rw [eL.map_add, map_sum]
    have d : (an k b).ρ (g 0)⁻¹ (single (qgM m) a) = single (qgM ((g 0)⁻¹ * m)) a := by
      change mapDomain _ (single (qgM m) a) = _; rw [mapDomain_single]; rfl
    have fh : ∀ x, eL x = aL k b n x := fun _ => rfl
    simp only [t0, tj, map_smul, fh, d, ff, aD, lsum_single,
      lMA, LinearMap.smul_apply, lsingle_apply]
    conv_rhs => rw [fSU]
    simp only [val_zero, pow_zero, one_smul, val_succ]
    let u : Fin (n + 2) → G := fun i =>
      m⁻¹ * (ofFn fun j : Fin (n + 1) => if (j : ℕ) < (i : ℕ) then g j else 1).prod
    have fc : ∀ (i : Fin (n + 1)),
        (ofFn fun j : Fin (n + 1) => if (j : ℕ) < (i : ℕ) + 1 then g j else 1).prod =
        g 0 * (ofFn fun j : Fin n => if (j : ℕ) < (i : ℕ) then g j.succ else 1).prod := by
      intro i; rw [List.ofFn_succ, List.prod_cons]; simp
    refine congrArg₂ (· + ·) ?_ ?_
    · refine cAg (fun z => single z a) ?_
      change qMk (ag b n) _ = qMk (ag b n) (ai 0 u); congr 1; ext i; dsimp [ai, u]
      rw [mul_inv_rev, inv_inv, mul_assoc, ← fc i]; rfl
    · refine fSC rfl fun j _ => ?_
      congr 2; apply (bB b n).symm.injective; rw [Equiv.symm_apply_apply]; symm
      change (qgM (u ((j.succ).succAbove 0))⁻¹,
        fun i : Fin n => (ai j.succ u i.castSucc)⁻¹ * ai j.succ u i.succ) = _
      apply pEx
      · have h0 : j.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
        have hl : (ofFn fun r : Fin (n + 1) => if (r : ℕ) < 0 then g r else 1) =
            List.replicate (n + 1) 1 := List.ext_getElem (by simp) fun _ _ _ => by
            simp only [List.getElem_ofFn, Nat.not_lt_zero, ↓reduceIte, List.getElem_replicate]
        dsimp only [u]; rw [h0, val_zero, hl, List.prod_replicate, one_pow, mul_one, inv_inv]
      · have fa : ∀ r : Fin (n + 1), (u r.castSucc)⁻¹ * u r.succ = g r := fun r => by
          have hr := congrFun ((b4 G (n + 1)).right_inv g) r; dsimp only [b4] at hr
          simp only [u, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel_right]; exact hr
        ext i; dsimp [ai, contractNth, Fin.succAbove]; by_cases h1 : (i : ℕ) < (j : ℕ)
        · have ha : i.castSucc.castSucc < j.succ := by
            simp only [lt_def, val_castSucc, val_succ]; omega
          have hb : i.castSucc.succ < j.succ := by simp only [lt_def, val_castSucc, val_succ]; omega
          rw [if_pos ha, if_pos hb, if_pos h1]; exact fa i.castSucc
        · by_cases h2 : (i : ℕ) = (j : ℕ)
          · have ha : i.castSucc.castSucc < j.succ := by
              simp only [lt_def, val_castSucc, val_succ]; omega
            have hb : ¬ i.castSucc.succ < j.succ := by
              simp only [lt_def, val_castSucc, val_succ]; omega
            rw [if_pos ha, if_neg hb, if_neg h1, if_pos h2]
            calc (u i.castSucc.castSucc)⁻¹ * u i.succ.succ
                = ((u i.castSucc.castSucc)⁻¹ * u i.castSucc.succ) *
                    ((u i.succ.castSucc)⁻¹ * u i.succ.succ) := by
                      have fi : i.castSucc.succ = i.succ.castSucc := by ext; simp
                      rw [fi]; group
              _ = g i.castSucc * g i.succ := by rw [fa, fa]
          · have ha : ¬ i.castSucc.castSucc < j.succ := by
              simp only [lt_def, val_castSucc, val_succ]; omega
            have hb : ¬ i.castSucc.succ < j.succ := by
              simp only [lt_def, val_castSucc, val_succ]; omega
            rw [if_neg ha, if_neg hb, if_neg h1, if_neg h2]; exact fa i.succ
  induction c using fIL with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single g f => induction f using fIL with
    | zero => rw [single_zero, map_zero, map_zero, map_zero, map_zero]
    | add u v hu hv => rw [single_add, map_add, map_add, hu, hv, map_add, map_add]
    | single q a => exact inductionOn q fun m => fb g m a
private lemma dA (k : Type) [CommRing k] {G H : Type} [Group G] [Group H]
    (e : H →* G) (o : fIn e) (n : ℕ) :
    IsIso (gHm (A := a0 k H) (B := an k e) e (aX k e) n) := by
  let F : ∀ r, A2 k (mId H) r →ₗ[k] A2 k e r := aO k (mId H) e (mId H) e (fun _ => rfl)
  obtain ⟨Gr, sH, sG, _, fq, fh, fg, fj, fi⟩ := bY k e o; let eH := a9 k H; let eG := aL k e
  let fa := chainsMap (A := a0 k H) (B := an k e) e (aX k e)
  have fc : ∀ r (x : (Fin r → H) →₀ k), eG r ((fa.f r).hom x) = F r ((eH r).symm x) := by
    intro r x; let cf : ((Fin r → H) →₀ k) →ₗ[k] ((Fin r → G) →₀ (G ⧸ e.range →₀ k)) := (fa.f r).hom
    change eG r (cf x) = F r ((eH r).symm x)
    induction x using fIL with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
    | single g a =>
      have fp : cf (single g a) = single (e ∘ g) (single (qgM 1) a) := by
        exact chainsMap_f_single e (aX k e) r g a
      rw [fp]
      let ff : ((Fin r → G) × (G ⧸ e.range) →₀ k) ≃ₗ[k] ((Fin r → G) →₀ (G ⧸ e.range →₀ k)) :=
        Finsupp.curryLinearEquiv k
      have fe : ff.symm (single (e ∘ g) (single (qgM (1 : G) : G ⧸ e.range) a)) =
          single (e ∘ g, (qgM (1 : G) : G ⧸ e.range)) a := ff.injective (by simp [ff])
      have h1 : eG r (single (e ∘ g) (single (qgM 1) a)) = fDC (R := k) (M := k) (bB e r)
            (fDC (R := k) (M := k) (Equiv.prodComm _ _)
              (ff.symm (single (e ∘ g) (single (qgM 1) a)))) := rfl
      rw [h1, fe]
      have h2 : (eH r).symm (single g a) = single (qMk (ag (mId H) r)
            fun i => (ofFn fun j : Fin r => if (j : ℕ) < (i : ℕ) then g j else 1).prod) a := by
        simp [eH, a9, b4]
      rw [h2]; simp only [F, aO, domLCongr_single, Equiv.prodComm_apply,
        Prod.swap_prod_mk, bB, Equiv.coe_fn_mk, lift_mk, inv_one, one_mul,
        lmapDomain_apply, mapDomain_single, Quotient.map'_mk'']
      congr 1; apply qSd; refine ⟨1, fun i => ?_⟩
      rw [map_one, one_mul]; dsimp only
      have fm : (ofFn fun j : Fin r => if (j : ℕ) < (i : ℕ) then (e ∘ g) j else 1) =
          List.map e (ofFn fun j : Fin r => if (j : ℕ) < (i : ℕ) then g j else 1) :=
        List.ext_getElem (by simp) fun j _ _ => by simp; split_ifs <;> simp
      rw [fm, map_list_prod]
  have fd : ∀ {C : ChainComplex (ModuleCat k) ℕ} (l : C ⟶ C) (s : ∀ r, C.X r ⟶ C.X (r + 1))
      (hs0 : l.f 0 = s 0 ≫ C.d 1 0 + 𝟙 (C.X 0))
      (hsn : ∀ r, l.f (r + 1) = s (r + 1) ≫ C.d (r + 2) (r + 1) + C.d (r + 1) r ≫ s r + 𝟙 _),
      Homotopy l (𝟙 C) := fun {C} l s hs0 hsn =>
    { hom := fun i j => if h : i + 1 = j then s i ≫ eqToHom (by rw [h]) else 0
      zero := fun i j hij => dif_neg hij
      comm := fun r => by
        rcases r with _ | m
        · rw [Homotopy.prevD_chainComplex, Homotopy.dNext_zero_chainComplex, dif_pos rfl,
            eqToHom_refl, Category.comp_id]
          exact hs0.trans (by simp)
        · rw [Homotopy.prevD_chainComplex, Homotopy.dNext_succ_chainComplex, dif_pos rfl,
            dif_pos rfl, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id, hsn m,
            add_comm (s (m + 1) ≫ _)]; rfl }
  let fb : iCh (an k e) ⟶ iCh (a0 k H) :=
    { f := fun r => ofHom ((eH r).toLinearMap.comp ((Gr r).comp (eG r).toLinearMap))
      comm' := fun i j (hij : j + 1 = i) => by
        subst hij; apply hom_ext; apply lmE; intro c; have hcd1 := lcf ((hDD (an k e) j)) c
        have fk := lcf ((hDD (a0 k H) j)) (eH (j + 1) (Gr (j + 1) (eG (j + 1) c)))
        exact ((cAg (fun z => eH j (Gr j (eG j z))) hcd1).trans
          ((cAg (fun z => eH j (Gr j z)) (bX k e j c)).trans ((cAg (eH j) (fq j _).symm).trans
              ((ap k H j _).trans fk.symm)))).symm }
  have h1 : Homotopy (fa ≫ fb) (𝟙 _) := fd _
      (fun r => ofHom ((eH (r + 1)).toLinearMap.comp ((sH r).comp (eH r).symm.toLinearMap)))
      (by apply hom_ext; apply lmE; intro x
          have hcd := lcf ((hDD (a0 k H) 0)) (eH 1 (sH 0 ((eH 0).symm x)))
          change eH 0 (Gr 0 (eG 0 ((fa.f 0).hom x))) = ((iCh (a0 k H)).d (0 + 1) 0).hom
              (eH 1 (sH 0 ((eH 0).symm x))) + x
          have hd0 : (iChD (a0 k H) 0).hom (eH 1 (sH 0 ((eH 0).symm x))) =
              eH 0 (aD k (mId H) 0 (sH 0 ((eH 0).symm x))) := (ap k H 0 _).symm
          rw [hcd, fc, hd0, ← fh, map_sub, apply_symm_apply]; abel)
      (fun r => by
        apply hom_ext; apply lmE; intro x
        have hcd1 := lcf ((hDD (a0 k H) (r + 1))) (eH (r + 2) (sH (r + 1) ((eH (r + 1)).symm x)))
        have hcd0 := lcf ((hDD (a0 k H) r)) x
        change eH (r + 1) (Gr (r + 1) (eG (r + 1) ((fa.f (r + 1)).hom x))) =
          ((iCh (a0 k H)).d (r + 1 + 1) (r + 1)).hom
            (eH (r + 2) (sH (r + 1) ((eH (r + 1)).symm x))) + eH (r + 1) (sH r ((eH r).symm
            (((iCh (a0 k H)).d (r + 1) r).hom x))) + x
        rw [hcd1, hcd0]
        have hd : (eH r).symm (a8 k H r x) = aD k (mId H) r ((eH (r + 1)).symm x) :=
          (eH r).injective (by simp [eH, ap])
        have fo : (iChD (a0 k H) (r + 1)).hom (eH (r + 2) (sH (r + 1) ((eH (r + 1)).symm x))) =
            eH (r + 1) (aD k (mId H) (r + 1) (sH (r + 1) ((eH (r + 1)).symm x))) :=
          (ap k H (r + 1) _).symm
        have hd0 : (eH r).symm ((iChD (a0 k H) r).hom x) =
            aD k (mId H) r ((eH (r + 1)).symm x) := hd
        rw [fc, fo, hd0, ← map_add, ← fg, map_sub, apply_symm_apply]; abel)
  have h2 : Homotopy (fb ≫ fa) (𝟙 _) := fd _
      (fun r => ofHom ((eG (r + 1)).symm.toLinearMap.comp ((sG r).comp (eG r).toLinearMap)))
      (by apply hom_ext; apply lmE; intro (x : (Fin 0 → G) →₀ (G ⧸ e.range →₀ k))
          have hcd := lcf ((hDD (an k e) 0)) ((eG 1).symm (sG 0 (eG 0 x)))
          let d0 : (Fin 0 → G) →₀ (G ⧸ e.range →₀ k) := (iChD (an k e) 0).hom
              ((eG 1).symm (sG 0 (eG 0 x)))
          have hstep : eG 0 ((fa.f 0).hom (eH 0 (Gr 0 (eG 0 x)))) = eG 0 (d0 + x) := by
            rw [map_add, fc, symm_apply_apply, bX, apply_symm_apply, ← fj]; dsimp only [F]; abel
          have fl : (((iCh (an k e)).d 1 0).hom
              ((eG 1).symm (sG 0 (eG 0 x))) : (Fin 0 → G) →₀ (G ⧸ e.range →₀ k)) = d0 := hcd
          exact ((eG 0).injective hstep).trans (cAg (· + x) fl.symm))
      (fun r => by
        apply hom_ext; apply lmE; intro (x : (Fin (r + 1) → G) →₀ (G ⧸ e.range →₀ k))
        let d1 : (Fin (r + 1) → G) →₀ (G ⧸ e.range →₀ k) := (iChD (an k e) (r + 1)).hom
            ((eG (r + 2)).symm (sG (r + 1) (eG (r + 1) x)))
        let d0 : (Fin r → G) →₀ (G ⧸ e.range →₀ k) := (iChD (an k e) r).hom x
        have hstep : eG (r + 1) ((fa.f (r + 1)).hom (eH (r + 1) (Gr (r + 1) (eG (r + 1) x)))) =
            eG (r + 1) (d1 + (eG (r + 1)).symm (sG r (eG r d0)) + x) := by
          rw [map_add, map_add, fc, symm_apply_apply, bX, apply_symm_apply, apply_symm_apply,
            bX]; dsimp only [eG, F]
          rw [← fi]; abel
        have hcd1 : (((iCh (an k e)).d (r + 2) (r + 1)).hom
            ((eG (r + 2)).symm (sG (r + 1) (eG (r + 1) x))) :
            (Fin (r + 1) → G) →₀ (G ⧸ e.range →₀ k)) = d1 := lcf ((hDD (an k e) (r + 1))) _
        have hcd0 : (((iCh (an k e)).d (r + 1) r).hom x : (Fin r → G) →₀ (G ⧸ e.range →₀ k)) = d0 :=
          lcf ((hDD (an k e) r)) x
        exact ((eG (r + 1)).injective hstep).trans (by rw [← hcd1, ← hcd0]; rfl))
  change IsIso (homologyMap fa n)
  exact ⟨homologyMap fb n, (homologyMap_comp fa fb n).symm.trans ((h1.homologyMap_eq n).trans
        (homologyMap_id _ n)), (homologyMap_comp fb fa n).symm.trans
      ((h2.homologyMap_eq n).trans (homologyMap_id _ n))⟩
private lemma dB {k G : Type} [CommRing k] [Group G]
    {C E D : Rep k G} (f : C ⟶ E) (g : E ⟶ D) (fe : f ≫ g = 0)
    (fa : fIn f.hom.toLinearMap) (fc : fSj g.hom.toLinearMap)
    (hex : ker g.hom.toLinearMap = range f.hom.toLinearMap) :
    (ShortComplex.mk f g fe).ShortExact :=
  have hc : ∀ {A B : Rep k G} (c : A ⟶ B) (x : G) (v : A),
      c.hom.toLinearMap (A.ρ x v) = B.ρ x (c.hom.toLinearMap v) := fun c x v =>
    congr_fun (c.hom.isIntertwining' x) v
  { exact := ShortComplex.exact_of_f_is_kernel _ <| Limits.KernelFork.IsLimit.ofι _ fe
        (fun {W} s hs => by
          classical
          have hm : ∀ y : W, ∃ x : C, f.hom.toLinearMap x = s.hom.toLinearMap y := fun y => by
            have hk : s.hom.toLinearMap y ∈ ker g.hom.toLinearMap :=
              congr_fun (cAg (fun c : W ⟶ D => c.hom.toLinearMap) hs) y
            rwa [hex] at hk
          let fn : W → C := fun y => cCh (hm y)
          have fb : ∀ y, f.hom.toLinearMap (fn y) = s.hom.toLinearMap y := fun y => chS (hm y)
          exact rOH
            ⟨{ toFun := fn
               map_add' := fun a b => fa (by rw [map_add, fb, fb, fb, map_add])
               map_smul' := fun r a => fa (by
                 change f.hom.toLinearMap (fn (r • a)) = f.hom.toLinearMap (r • fn a)
                 rw [fb, map_smul, map_smul, fb]) }, fun x => lmE fun y => fa (by
               change f.hom.toLinearMap (fn (W.ρ x y)) = f.hom.toLinearMap (C.ρ x (fn y))
               rw [fb, hc s x y, ← fb, ← hc f x (fn y)])⟩)
        (fun {W} s hs => by
          classical
          ext y; have hm : ∃ x : C, f.hom.toLinearMap x = s.hom.toLinearMap y := by
            have hk : s.hom.toLinearMap y ∈ ker g.hom.toLinearMap :=
              congr_fun (cAg (fun c : W ⟶ D => c.hom.toLinearMap) hs) y
            rwa [hex] at hk
          exact chS hm)
        (fun {W} s hs m hm => by
          classical
          ext y; apply fa
          have h1 : f.hom.toLinearMap (m.hom.toLinearMap y) = s.hom.toLinearMap y :=
            congr_fun (cAg (fun c : W ⟶ E => c.hom.toLinearMap) hm) y
          have fd : ∃ x : C, f.hom.toLinearMap x = s.hom.toLinearMap y := by
            have hk : s.hom.toLinearMap y ∈ ker g.hom.toLinearMap :=
              congr_fun (cAg (fun c : W ⟶ D => c.hom.toLinearMap) hs) y
            rwa [hex] at hk
          exact h1.trans (chS fd).symm)
    mono_f := (Rep.mono_iff_injective f).mpr fa
    epi_g := (Rep.epi_iff_surjective g).mpr fc }
private lemma e8 {k M : Type} [CommRing k] [Group M] {A B X : Rep k M}
    (iA : A ⟶ X) (iB : B ⟶ X) (pA : X ⟶ A) (pB : X ⟶ B)
    (hs : pA ≫ iA + pB ≫ iB = 𝟙 X) (r : ℕ) (y : gHo X r) :
    y = gHm (mId M) iA r (gHm (mId M) pA r y) + gHm (mId M) iB r (gHm (mId M) pB r y) := by
  have ha : ∀ b a : X ⟶ X, chainsMap (mId M) (b + a) = chainsMap (mId M) b + chainsMap (mId M) a :=
    fun b a => HomologicalComplex.hom_ext _ _ fun d => hom_ext <| Finsupp.lhom_ext fun g x => by
        have h : (b + a).hom x = b.hom x + a.hom x := rfl
        simp [chainsMap_f, Finsupp.mapRange.linearMap_apply, h]
  have hF := cAg ((HomologicalComplex.homologyFunctor (ModuleCat k)
    (cDn ℕ) r).map) (((ha _ _).symm.trans (cAg (chainsMap (mId M)) hs)).trans chainsMap_id)
  rw [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_id] at hF
  exact (lcf (((congrArg₂ (· + ·)
    (groupHomology.map_id_comp pA iA r) (groupHomology.map_id_comp pB iB r)).symm.trans hF)) y).symm
private lemma cA (k : Type) [CommRing k] {S L R : Type}
    [Group S] [Group L] [Group R] {iL : S →* L} {iR : S →* R}
    (fx : fIn iL) (fF : fIn iR)
    (fy : L →* S) (fA : fy.comp iL = mId S)
    (hR : ∀ j : ℕ, IsZero (gHo (a0 k R) (j + 1))) (n : ℕ) :
    let mS := gHm (A := a0 k S) (B := a0 k L) iL (𝟙 _) (n + 1)
    let mL := gHm (A := a0 k L) (B := a0 k (Ah iL iR)) (aA iL iR) (𝟙 _) (n + 1)
    fIn mS ∧ fSj mL ∧ ∀ x : gHo (a0 k L) (n + 1), mL x = 0 ↔ ∃ u, mS u = x := by
  let M := Ah iL iR; let jL : L →* M := aA iL iR; let jR : R →* M := aW iL iR
  let jS : S →* M := jL.comp iL; have fK : fIn jL := d2 fx fF; have fQ : fIn jR := d3 fx fF
  have fP : fIn jS := fK.comp fx; have ft : jR.comp iR = jS := by ext s; exact (b8 iL iR s).symm
  let QL := M ⧸ jL.range; let QR := M ⧸ jR.range; let QS := M ⧸ jS.range; let fW := (an k jL).ρ
  let fV := (an k jR).ρ; let E : Rep k M := an k jS
  let D : Rep k M := Rep.of
    { toFun := fun g : M => LinearMap.prodMap (fW g) (fV g)
      map_one' := by ext <;> simp [map_one]
      map_mul' := fun fZ fY => by ext <;> simp [map_mul] }
  let F : Rep k M := a0 k M; let pL : E ⟶ an k jL := eA k jS jL iL rfl
  let pR : E ⟶ an k jR := eA k jS jR iR ft
  let fq : an k jL ⟶ D := rOH ⟨LinearMap.inl k (QL →₀ k) (QR →₀ k), fun g =>
      lmE fun a => pEx rfl (map_zero (fV g)).symm⟩
  let fI : an k jR ⟶ D := rOH ⟨LinearMap.inr k (QL →₀ k) (QR →₀ k), fun g =>
      lmE fun b => pEx (map_zero (fW g)).symm rfl⟩
  let ff : D ⟶ an k jL := rOH ⟨LinearMap.fst k (QL →₀ k) (QR →₀ k), fun _ => lmE fun _ => rfl⟩
  let fw : D ⟶ an k jR := rOH ⟨LinearMap.snd k (QL →₀ k) (QR →₀ k), fun _ => lmE fun _ => rfl⟩
  have fc : ∀ {U V : Rep k M} (φ : U ⟶ V) (g : M) (u : U),
      φ.hom.toLinearMap (U.ρ g u) = V.ρ g (φ.hom.toLinearMap u) := fun φ g u =>
    congr_fun (φ.hom.isIntertwining' g) u
  let c : E ⟶ D := rOH ⟨LinearMap.prod pL.hom.toLinearMap (-pR.hom.toLinearMap), fun g =>
      lmE fun x => pEx (fc pL g x)
        (by have h :=
          cAg Neg.neg (fc pR g x); exact h.trans (map_neg (fV g) (pR.hom.toLinearMap x)).symm)⟩
  let fk := eB k jL; let fs := eB k jR
  let d : D ⟶ F := rOH ⟨fk.hom.toLinearMap.coprod fs.hom.toLinearMap, fun g => lmE fun ⟨a, b⟩ => by
        change fk.hom.toLinearMap (fW g a) + fs.hom.toLinearMap (fV g b) =
          fk.hom.toLinearMap a + fs.hom.toLinearMap b
        rw [fc fk g a, fc fs g b]; rfl⟩
  obtain ⟨fr, fm, fo⟩ := dS k fx fF; have fl : c ≫ d = 0 := by
    ext x; have fC : c.hom.toLinearMap x ∈ ker d.hom.toLinearMap := fo ▸ ⟨x, rfl⟩; exact fC
  let SC : ShortComplex (Rep k M) := ShortComplex.mk c d fl
  have fv : SC.ShortExact := dB c d fl fr fm fo.symm
  have : ∀ r, IsIso (gHm jS (aX k jS) r) := fun r => dA k jS fP r
  have : ∀ r, IsIso (gHm jL (aX k jL) r) := fun r => dA k jL fK r
  have : ∀ r, IsIso (gHm jR (aX k jR) r) := fun r => dA k jR fQ r
  let fp := fun r => gHm (A := a0 k S) (B := E) jS (aX k jS) r
  let fg := fun r => gHm (A := a0 k L) (B := an k jL) jL (aX k jL) r
  let fM := fun r => gHm (A := a0 k R) (B := an k jR) jR (aX k jR) r
  have fj : ∀ r, IsZero (gHo (an k jR) (r + 1)) := fun r => (hR r).of_iso (asIso (fM (r + 1))).symm
  have t : ∀ r (y : gHo D r), y = gHm (A := an k jL) (B := D) (mId M) fq r
            (gHm (A := D) (B := an k jL) (mId M) ff r y) + gHm (A := an k jR) (B := D) (mId M) fI r
            (gHm (A := D) (B := an k jR) (mId M) fw r y) := e8 fq fI ff fw
      (Rep.hom_ext (rIE (lmE fun p => pEx (add_zero p.1) (zero_add p.2))))
  have fb : ∀ r, fp r ≫ gHm (A := E) (B := an k jL) (mId M) pL r =
        gHm (A := a0 k S) (B := a0 k L) iL (𝟙 _) r ≫ fg r := fun r => by
    have h1 := (map_comp (A := a0 k S) (B := E) (C := an k jL) jS (mId M) (aX k jS) pL r).symm
    have h2 := map_comp (A := a0 k S) (B := a0 k L) (C := an k jL) iL jL (𝟙 (a0 k S)) (aX k jL) r
    refine h1.trans (Eq.trans ?_ h2)
    have fT : (mId M).comp jS = jL.comp iL := mhE fun _ => rfl
    have : ∀ (o m : S →* M) (_ : o = m) (l : a0 k S ⟶ Rep.res o (an k jL))
        (e : a0 k S ⟶ Rep.res m (an k jL)), (∀ a, l.hom.toLinearMap a = e.hom.toLinearMap a) →
        gHm o l r = gHm m e r := by
      rintro f _ rfl l e h; congr 1; exact Rep.hom_ext (rIE (lmE h))
    exact this _ _ fT _ _ fun a => by
      change mapDomain _ (single (qgM 1) a) = single (qgM 1) a; rw [mapDomain_single]; rfl
  have fe : ∀ r, fg r ≫ gHm (A := an k jL) (B := F) (mId M) fk r =
        gHm (A := a0 k L) (B := F) jL (𝟙 _) r := fun r => by
    dsimp only [fg]; rw [← map_comp]; have heq : (mId M).comp jL = jL := mhE fun _ => rfl
    have : ∀ (o m : L →* M) (_ : o = m) (l : a0 k L ⟶ Rep.res o F)
        (e : a0 k L ⟶ Rep.res m F), (∀ a : k, l.hom.toLinearMap a = e.hom.toLinearMap a) →
        gHm o l r = gHm m e r := by
      rintro f _ rfl l e h; congr 1; exact Rep.hom_ext (rIE (lmE h))
    exact this _ _ heq _ _ fun a => by
      change (lsum k fun _ : QL => (lmI : k →ₗ[k] k)) (single (qgM 1) a) = a
      rw [lsum_single, LinearMap.id_apply]
  have fa : ∀ {U V W : Rep k M} (φ : U ⟶ V) (ψ : V ⟶ W) (r : ℕ), gHm (mId M) (φ ≫ ψ) r =
        gHm (mId M) φ r ≫ gHm (mId M) ψ r := fun φ ψ r => groupHomology.map_id_comp φ ψ r
  have fi : ∀ r, fIn (gHm (A := a0 k S) (B := a0 k L) iL (𝟙 _) r) := by
    intro r u v huv
    have hcomp : gHm (A := a0 k S) (B := a0 k L) iL (𝟙 _) r ≫
        gHm (A := a0 k L) (B := a0 k S) fy (𝟙 _) r = 𝟙 _ := by
      rw [← aT, fA]; exact groupHomology.map_id _
    have h1 := cAg (gHm (A := a0 k L) (B := a0 k S) fy (𝟙 _) r) huv
    exact (lcf (hcomp) u).symm.trans (h1.trans (lcf (hcomp) v))
  have q : ∀ r, fIn (gHm (A := E) (B := D) (mId M) c r) := by
    intro r a b hab; have fO : c ≫ ff = pL := by ext x; rfl
    have h1 := cAg (gHm (A := D) (B := an k jL) (mId M) ff r) hab; have hcomp := fa c ff r
    have h2 : gHm (A := E) (B := an k jL) (mId M) pL r a =
        gHm (A := E) (B := an k jL) (mId M) pL r b := by
      rw [← fO, hcomp]; exact h1
    obtain ⟨u, rfl⟩ := ((cBj (fp r)).mp inferInstance).2 a
    obtain ⟨v, rfl⟩ := ((cBj (fp r)).mp inferInstance).2 b
    have h3 : fg r (gHm (A := a0 k S) (B := a0 k L) iL (𝟙 _) r u) =
        fg r (gHm (A := a0 k S) (B := a0 k L) iL (𝟙 _) r v) := by
      have ha := lcf ((fb r)) u; have hb := lcf ((fb r)) v; exact ha.symm.trans (h2.trans hb)
    have huv := fi r (((cBj (fg r)).mp inferInstance).1 h3); rw [huv]
  have fU := (ShortComplex.moduleCat_exact_iff _).mp
    (groupHomology.mapShortComplex₁_exact fv (i := n + 1) (j := n) rfl)
  have fH := (ShortComplex.moduleCat_exact_iff _).mp
    (groupHomology.mapShortComplex₂_exact fv (n + 1))
  have fG := (ShortComplex.moduleCat_exact_iff _).mp
    (groupHomology.mapShortComplex₃_exact fv (i := n + 1) (j := n) rfl)
  have fd : ∀ y : gHo D (n + 1), y = gHm (mId M) fq (n + 1) (gHm (mId M) ff (n + 1) y) := by
    intro y
    have h0 : gHm (A := D) (B := an k jR) (mId M) fw (n + 1) y = 0 := lcf (((fj n).eq_of_tgt
        (gHm (A := D) (B := an k jR) (mId M) fw (n + 1)) 0)) y
    have hy := t (n + 1) y; rw [h0, map_zero, add_zero] at hy; exact hy
  have fh : ∀ w : gHo (a0 k L) (n + 1), gHm (mId M) d (n + 1)
        (gHm (mId M) fq (n + 1) (fg (n + 1) w)) =
      gHm (A := a0 k L) (B := F) jL (𝟙 _) (n + 1) w := by
    intro w; have h1 : fq ≫ d = fk := by apply Rep.hom_ext; ext x; exact add_zero _
    have h2 := lcf ((fa fq d (n + 1))) (fg (n + 1) w); have h3 := lcf ((fe (n + 1))) w
    rw [h1] at h2; exact h2.symm.trans h3
  refine ⟨fi (n + 1), fun z => ?_, fun x => ?_⟩
  · have fX : groupHomology.δ fv (n + 1) n rfl z = 0 := by
      apply q n; refine Eq.trans ?_ (map_zero (gHm (A := E) (B := D) (mId M) c n).hom).symm
      exact lcf ((groupHomology.mapShortComplex₁ fv (i := n + 1) (j := n) rfl).zero) z
    obtain ⟨y, hy⟩ := fG z fX; change gHm (A := D) (B := F) (mId M) d (n + 1) y = z at hy
    rw [fd y] at hy
    obtain ⟨w, hw⟩ := ((cBj (fg (n + 1))).mp inferInstance).2 (gHm (mId M) ff (n + 1) y)
    rw [← hw, fh] at hy; exact ⟨w, hy⟩
  · constructor
    · intro fJ; rw [← fh x] at fJ; obtain ⟨a, ha⟩ := fH _ fJ
      change gHm (A := E) (B := D) (mId M) c (n + 1) a = _ at ha
      obtain ⟨u, rfl⟩ := ((cBj (fp (n + 1))).mp inferInstance).2 a; refine ⟨u, ?_⟩
      apply ((cBj (fg (n + 1))).mp inferInstance).1
      have h1 := cAg (gHm (A := D) (B := an k jL) (mId M) ff (n + 1)) ha
      have hpr1 : c ≫ ff = pL := by ext; rfl
      have fB : fq ≫ ff = 𝟙 _ := by ext; rfl
      have fD : gHm (mId M) ff (n + 1) (gHm (mId M) c (n + 1) (fp (n + 1) u)) =
          fg (n + 1) (gHm (A := a0 k S) (B := a0 k L) iL (𝟙 _) (n + 1) u) := by
        have hc := lcf ((fa c ff (n + 1))) (fp (n + 1) u); rw [hpr1] at hc
        exact hc.symm.trans (lcf ((fb (n + 1))) u)
      have fz : gHm (mId M) ff (n + 1) (gHm (mId M) fq (n + 1) (fg (n + 1) x)) = fg (n + 1) x := by
        have hc := lcf ((fa fq ff (n + 1))) (fg (n + 1) x)
        have fS : gHm (A := an k jL) (B := an k jL) (mId M) (𝟙 _) (n + 1) = 𝟙 _ :=
          groupHomology.map_id (n + 1); rw [fB, fS] at hc
        exact hc.symm
      exact fD.symm.trans (h1.trans fz)
    · rintro ⟨u, rfl⟩; rw [← fh]
      have fu : gHm (mId M) fq (n + 1) (fg (n + 1) (gHm (A := a0 k S) (B := a0 k L)
            iL (𝟙 _) (n + 1) u)) = gHm (A := E) (B := D) (mId M) c (n + 1) (fp (n + 1) u) := by
        rw [fd (gHm (mId M) c (n + 1) (fp (n + 1) u))]; congr 1
        have hpr1 : c ≫ ff = pL := by ext; rfl
        have hc := lcf ((fa c ff (n + 1))) (fp (n + 1) u); rw [hpr1] at hc
        exact (lcf ((fb (n + 1))) u).symm.trans hc
      rw [fu]; exact lcf ((groupHomology.mapShortComplex₂ SC (n + 1)).zero) (fp (n + 1) u)
private noncomputable def bM (N S : Type) [Group N] [Group S] [Countable S]
    (ρ : S →* MulAut N) : Type := Ah (sdR : S →* N ⋊[ρ] S) (b5 S)
private noncomputable def c6 (N S Q : Type) [Group N] [Group S] [Group Q]
    [Countable S] (ρ : S →* MulAut N) : Type := bM N S ρ × Q
private noncomputable instance splitAmalgamM_group (N S : Type) [Group N] [Group S] [Countable S]
    (ρ : S →* MulAut N) : Group (bM N S ρ) := inferInstanceAs (Group (Ah _ _))
private noncomputable instance splitAmalgamK_group (N S Q : Type) [Group N] [Group S] [Group Q]
    [Countable S] (ρ : S →* MulAut N) : Group (c6 N S Q ρ) := inferInstanceAs (Group (bM N S ρ × Q))
private noncomputable def bv {N S Q : Type} [Group N] [Group S] [Group Q] [Countable S]
    (ρ : S →* MulAut N) (π : Q →* S) :
    N ⋊[ρ.comp π] Q →* c6 N S Q ρ := MonoidHom.prod
    ((aA (sdR : S →* N ⋊[ρ] S) (b5 S)).comp (aJ ρ π))
    sdH
private lemma e1 {N S Q : Type} [Group N] [Group S] [Group Q] [Countable S]
    (ρ : S →* MulAut N) (π : Q →* S) :
    fIn (bv ρ π) := by
  have fa : fIn (aA (sdR : S →* N ⋊[ρ] S) (b5 S)) := d2 sRJ (bH S); intro a b hab
  have hq : a.right = b.right := cAg Prod.snd hab
  have hl : aJ ρ π a = aJ ρ π b := fa (cAg Prod.fst hab)
  have hx : a.left = b.left := cAg (fun e => e.left) hl
  exact sEX hx hq
private lemma cF
    {N S Q : Type} [Group N] [Group S] [Group Q] [Finite N] [Finite S] [Finite Q]
    (ρ : S →* MulAut N)
    (fm : Coprime (card N) (card S))
    (fo : Coprime (card N) (card Q))
    {π : Q →* S} (g : fSj π) :
    IsIntegralHomologyEquiv (bv ρ π) := by
  let d : ℕ := card N; let c : ℕ := card S * card Q; have f : 0 < d := Nat.card_pos
  have e : 0 < c := Nat.mul_pos Nat.card_pos Nat.card_pos; have fg : Coprime d c := fm.mul_right fo
  let D := lAw (d : ℤ); let C := lAw (c : ℤ)
  have fj : IsUnit (card N : D) := by simpa [d] using aLA (S := D) (d : ℤ)
  have fb : IsUnit ((card S : C) * (card Q : C)) := by simpa [c] using aLA (S := C) (c : ℤ)
  have fh : IsUnit (card S : C) := isUnit_of_mul_isUnit_left fb
  have fi : IsUnit (card Q : C) := isUnit_of_mul_isUnit_right fb; let M := bM N S ρ
  let K := c6 N S Q ρ; let E := N ⋊[ρ.comp π] Q; let L := N ⋊[ρ] S
  let jL : L →* M := aA (sdR : S →* L) (b5 S); intro n; refine dt (bv ρ π) f e fg n ?_ ?_
  · have fa : ∀ j, IsZero (gHo (a0 D N) (j + 1)) := fun j => aN fj j
    have fq : ∀ r, IsIso (gHm (A := a0 D L) (B := a0 D S) sdH (𝟙 _) r) := fun r => b7 D sdL sdH
        sLI (fun s => ⟨sdR s, rfl⟩)
        SemidirectProduct.range_inl_eq_ker_rightHom.symm fa r
    have fe : ∀ j, IsZero (gHo (a0 D M) (j + 1)) := by
      intro j
      obtain ⟨_, hsurjL, hkerL⟩ := cA D (iL := (sdR : S →* L)) (iR := b5 S) sRJ (bH S)
        sdH (by ext s; rfl)
        (c2 D S) j
      rw [Limits.IsZero.iff_id_eq_zero]; ext z; obtain ⟨x, rfl⟩ := hsurjL z
      refine (hkerL x).mpr ⟨gHm (A := a0 D L) (B := a0 D S) sdH (𝟙 _) (j + 1) x, ?_⟩
      apply ((cBj (gHm (A := a0 D L) (B := a0 D S) sdH (𝟙 _) (j + 1))).mp inferInstance).1
      have hc : gHm (A := a0 D S) (B := a0 D L) sdR (𝟙 _) (j + 1) ≫ gHm (A := a0 D L) (B := a0 D S)
            sdH (𝟙 _) (j + 1) = 𝟙 _ := by
        rw [← aT]; exact groupHomology.map_id (j + 1)
      exact lcf (hc) (gHm (A := a0 D L) (B := a0 D S) sdH (𝟙 _) (j + 1) x)
    have fk : IsIso (gHm (A := a0 D K) (B := a0 D Q) (snd M Q) (𝟙 _) n) :=
      b7 D (MonoidHom.inl M Q) (snd M Q) (fun _ _ h => cAg Prod.fst h) (fun q => ⟨(1, q), rfl⟩)
        (by ext ⟨a, b⟩; exact ⟨fun h => ⟨a, pEx rfl h.symm⟩, fun ⟨x,
          hx⟩ => (Prod.mk.inj hx).2.symm⟩)
        fe n
    have fr : IsIso (gHm (A := a0 D E) (B := a0 D Q) sdH (𝟙 _) n) := b7 D sdL sdH
        sLI (fun q => ⟨sdR q, rfl⟩)
        SemidirectProduct.range_inl_eq_ker_rightHom.symm fa n
    have hfac : gHm (A := a0 D E) (B := a0 D K) (bv ρ π) (𝟙 _) n ≫
        gHm (A := a0 D K) (B := a0 D Q) (snd M Q) (𝟙 _) n = gHm (A := a0 D E) (B := a0 D Q)
          sdH (𝟙 _) n := (aT D (bv ρ π) (snd M Q) n).symm
    have : IsIso (gHm (A := a0 D E) (B := a0 D K) (bv ρ π) (𝟙 _) n ≫
        gHm (A := a0 D K) (B := a0 D Q) (snd M Q) (𝟙 _) n) := by
      rw [hfac]; infer_instance
    exact IsIso.of_isIso_comp_right (gHm (A := a0 D E) (B := a0 D K) (bv ρ π) (𝟙 _) n)
      (gHm (A := a0 D K) (B := a0 D Q) (snd M Q) (𝟙 _) n)
  · have fd : ∀ j, IsZero (gHo (a0 C Q) (j + 1)) := fun j => aN fi j
    have fc : ∀ j, IsZero (gHo (a0 C S) (j + 1)) := fun j => aN fh j
    have fl : IsIso (gHm (A := a0 C K) (B := a0 C M) (fst M Q) (𝟙 _) n) :=
      b7 C (MonoidHom.inr M Q) (fst M Q) (fun _ _ h => cAg Prod.snd h) (fun a => ⟨(a, 1), rfl⟩)
        (by ext ⟨a, b⟩; exact ⟨fun h => ⟨b, pEx h.symm rfl⟩, fun ⟨x,
          hx⟩ => (Prod.mk.inj hx).1.symm⟩)
        fd n
    have fp : IsIso (gHm (A := a0 C E) (B := a0 C L) (aJ ρ π) (𝟙 _) n) := cr C ρ g fh fi n
    have ff : IsIso (gHm (A := a0 C L) (B := a0 C M) jL (𝟙 _) n) := by
      rcases n with _ | m
      · exact b0 C jL
      · obtain ⟨_, hsurjL, hkerL⟩ := cA C (iL := (sdR : S →* L)) (iR := b5 S) sRJ (bH S)
          sdH (by ext s; rfl)
          (c2 C S) m
        rw [cBj]; refine ⟨fun a b hab => ?_, hsurjL⟩
        rw [← sub_eq_zero]
        have h0 : gHm (A := a0 C L) (B := a0 C M) jL (𝟙 _) (m + 1) (a - b) = 0 := by
          rw [(gHm (A := a0 C L) (B := a0 C M) jL (𝟙 _) (m + 1)).hom.map_sub, hab, sub_self]
        obtain ⟨u, hu⟩ := (hkerL (a - b)).mp h0; rw [← hu, show u = 0 from bD (fc m) u]
        exact (gHm (A := a0 C S) (B := a0 C L) sdR (𝟙 _) (m + 1)).hom.map_zero
    have hfac : gHm (A := a0 C E) (B := a0 C K) (bv ρ π) (𝟙 _) n ≫
        gHm (A := a0 C K) (B := a0 C M) (fst M Q) (𝟙 _) n = gHm (A := a0 C E) (B := a0 C L)
          (aJ ρ π) (𝟙 _) n ≫ gHm (A := a0 C L) (B := a0 C M) jL (𝟙 _) n :=
      (aT C (bv ρ π) (fst M Q) n).symm.trans (aT C (aJ ρ π) jL n)
    have : IsIso (gHm (A := a0 C E) (B := a0 C K) (bv ρ π) (𝟙 _) n ≫
        gHm (A := a0 C K) (B := a0 C M) (fst M Q) (𝟙 _) n) := by
      rw [hfac]; infer_instance
    exact IsIso.of_isIso_comp_right (gHm (A := a0 C E) (B := a0 C K) (bv ρ π) (𝟙 _) n)
      (gHm (A := a0 C K) (B := a0 C M) (fst M Q) (𝟙 _) n)
private lemma bW {A B : Type} [Group A] [Group B] (f : A →* B) {a : A}
    (ha : a ∈ commutator A) : f a ∈ commutator B := by
  rw [commutator_eq_closure] at ha
  refine closure_induction ?_ (by rw [map_one]; exact (commutator B).one_mem)
    (fun u v _ _ hu hv => by rw [map_mul]; exact (commutator B).mul_mem hu hv)
    (fun u _ hu => by rw [map_inv]; exact (commutator B).inv_mem hu) ha
  rintro _ ⟨x, _, y, _, rfl⟩; rw [map_commutatorElement]; exact sCM (mem_top _) (mem_top _)
private lemma e9 {A B : Type} [Group A] [Group B]
    (hA : IsPerfectGroup A) (hB : IsPerfectGroup B) : IsPerfectGroup (A × B) := by
  rw [IsPerfectGroup, eq_top_iff]; rintro ⟨a, b⟩ _
  have ha : (a, (1 : B)) ∈ commutator (A × B) := bW (MonoidHom.inl A B) (by rw [hA]; trivial)
  have hb : ((1 : A), b) ∈ commutator (A × B) := bW (MonoidHom.inr A B) (by rw [hB]; trivial)
  simpa using (commutator (A × B)).mul_mem ha hb
private lemma cs {N P : Type} [Group N] [Group P] (c : P →* MulAut N)
    (hP : IsPerfectGroup P)
    (hN : sCl {x : N | ∃ (y : N) (p : P), y⁻¹ * c p y = x} = ⊤) :
    IsPerfectGroup (N ⋊[c] P) := by
  have fa : ∀ x : N, (sdL x : N ⋊[c] P) ∈ commutator (N ⋊[c] P) := by
    have fc : ∀ x : N, x ∈ sCl {x : N | ∃ (y : N) (p : P), y⁻¹ * c p y = x} :=
      fun x => by rw [hN]; trivial
    intro x
    refine closure_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_mul]; exact (commutator _).mul_mem ha hb)
      (fun a _ ha => by rw [map_inv]; exact (commutator _).inv_mem ha) (fc x)
    rintro _ ⟨y, p, rfl⟩; have hm := sCM (mem_top (sdL y⁻¹ : N ⋊[c] P)) (mem_top (sdR p : N ⋊[c] P))
    rw [cmD] at hm
    have fb : (sdL y⁻¹ : N ⋊[c] P) * sdR p * (sdL y⁻¹)⁻¹ * (sdR p)⁻¹ =
        sdL (y⁻¹ * c p y) := by ext <;> simp
    rwa [fb] at hm
  rw [IsPerfectGroup, eq_top_iff]; intro e _
  have fd : e = sdL e.left * sdR e.right := by ext <;> simp
  rw [fd]; exact (commutator _).mul_mem (fa e.left) (bW (sdR : P →* N ⋊[c] P) (by rw [hP]; trivial))
private lemma dI {N S Q : Type} [Group N] [Group S] [Group Q] [Countable S]
    (ρ : S →* MulAut N) (hQ : IsPerfectGroup Q)
    (hN : sCl {x : N | ∃ (y : N) (s : S), y⁻¹ * ρ s y = x} = ⊤) :
    IsPerfectGroup (c6 N S Q ρ) := by
  refine e9 ?_ hQ
  let jL := aA (sdR : S →* N ⋊[ρ] S) (b5 S); let jR := aW (sdR : S →* N ⋊[ρ] S) (b5 S)
  let CM := commutator (Ah (sdR : S →* N ⋊[ρ] S) (b5 S))
  have fa : ∀ b : A5 S, jR b ∈ CM := fun b => bW jR (by rw [cX S]; trivial)
  have fb : ∀ a : N ⋊[ρ] S, jL a ∈ CM := by
    intro a; have fe : a = sdL a.left * sdR a.right := by ext <;> simp
    rw [fe, map_mul]; refine CM.mul_mem ?_ ?_
    · have fd : a.left ∈ sCl {x : N | ∃ (y : N) (s : S), y⁻¹ * ρ s y = x} := by rw [hN]; trivial
      refine closure_induction ?_ (by rw [map_one, map_one]; exact CM.one_mem)
        (fun u v _ _ hu hv => by rw [map_mul, map_mul]; exact CM.mul_mem hu hv)
        (fun u _ hu => by rw [map_inv, map_inv]; exact CM.inv_mem hu) fd
      rintro _ ⟨y, s, rfl⟩
      have hm : jL (sdL y⁻¹) * jR (b5 S s) * (jL (sdL y⁻¹))⁻¹ * (jR (b5 S s))⁻¹ ∈ CM := by
        have h := sCM (mem_top (jL (sdL y⁻¹))) (mem_top (jR (b5 S s))); rwa [cmD] at h
      have fc : jL (sdL y⁻¹) * jR (b5 S s) * (jL (sdL y⁻¹))⁻¹ * (jR (b5 S s))⁻¹ =
          jL (sdL (y⁻¹ * ρ s y)) := by
        have ff : jR (b5 S s) = jL (sdR s) := (b8 (sdR : S →* N ⋊[ρ] S) (b5 S) s).symm; rw [ff]
        simp only [← map_inv, ← map_mul]; congr 1; ext <;> simp
      rwa [fc] at hm
    · rw [b8]; exact fa (b5 S a.right)
  rw [IsPerfectGroup, eq_top_iff]; intro m _; change m ∈ CM; refine Con.induction_on m fun w => ?_
  refine FreeGroup.induction_on (C := fun w => (conGen (Ac _ _)).mk' w ∈ CM) w CM.one_mem
    (fun g => by rcases g with a | b <;> [exact fb a; exact fa b])
    (fun _ ih => by rw [map_inv]; exact CM.inv_mem ih)
    (fun _ _ ihu ihv => by rw [map_mul]; exact CM.mul_mem ihu ihv)
end

/-- Coprime split-amalgamation construction: for `gcd(|N|, |S| · |Q|) = 1` and `ρ : S →* MulAut N`,
every surjective `π : Q →* S` yields an injective integral homology and cohomology equivalence
`N ⋊[ρ.comp π] Q →* K` into one countable infinite group `K` (perfect when `Q` is and `[N,S]=N`). -/
theorem coprime_split_amalgamation_homology_equiv
    (N S Q : Type) [Group N] [Group S] [Group Q] [Finite N] [Finite S] [Finite Q]
    (ρ : S →* MulAut N)
    (hNS : Nat.Coprime (Nat.card N) (Nat.card S))
    (hNQ : Nat.Coprime (Nat.card N) (Nat.card Q)) :
    ∃ (K : Type) (_ : Group K),
      Countable K ∧ Infinite K ∧
      ((IsPerfectGroup Q ∧
          Subgroup.closure {x : N | ∃ (y : N) (s : S), y⁻¹ * ρ s y = x} = ⊤) →
        IsPerfectGroup K) ∧
      ∀ (π : Q →* S), Function.Surjective π →
        ∃ (f : N ⋊[ρ.comp π] Q →* K),
          Function.Injective f ∧ IsIntegralHomologyEquiv f ∧ IsIntegralCohomologyEquiv f := by
  have : Infinite (bM N S ρ) := Infinite.of_injective
      (aW (SemidirectProduct.inr : S →* N ⋊[ρ] S) (b5 S))
      (d3 SemidirectProduct.inr_injective (bH S))
  have : Nonempty Q := ⟨1⟩
  have : Finite (N ⋊[ρ] S) := Finite.of_equiv (N × S) SemidirectProduct.equivProd.symm
  have : Countable (bM N S ρ) :=
    inferInstanceAs (Countable (Ah (SemidirectProduct.inr : S →* N ⋊[ρ] S) (b5 S)))
  have : Infinite (c6 N S Q ρ) := inferInstanceAs (Infinite (bM N S ρ × Q))
  have : Countable (c6 N S Q ρ) := inferInstanceAs (Countable (bM N S ρ × Q))
  refine ⟨c6 N S Q ρ, inferInstance, inferInstance, inferInstance,
    fun ⟨hQ, hN⟩ => dI ρ hQ hN, fun π hπ => ?_⟩
  have fa := cF ρ hNS hNQ hπ
  exact ⟨bv ρ π, e1 ρ π, fa, isIntegralCohomologyEquiv_of_isIntegralHomologyEquiv fa⟩

section
open CategoryTheory
open Finsupp (domLCongr_single lhom_ext' lmapDomain lmapDomain_apply lsingle lsingle_apply lsum
  lsum_single mapDomain_single single single_add single_apply single_eq_same single_zero
  smul_single finsetSum_apply coe_finsetSum coe_sub coe_smul mapDomain_add ext_iff)
open LinearMap (congr_fun ext_ring ker range toSpanSingleton toSpanSingleton_apply mem_ker
  mem_range)
open LinearEquiv (apply_symm_apply)
open Multiplicative (ofAdd toAdd)
open Quotient (inductionOn₂)
open Finset (card_univ mem_univ sum_add_distrib sum_const sum_eq_zero sum_sub_distrib smul_sum)
open Fintype (card_prod)
open Nat (card card_eq_fintype_card Coprime)
open Subgroup (mem_center_iff)
open SemidirectProduct (equivProd range_inl_eq_ker_rightHom)
open List (ofFn)
open MonoidHom (fst snd)
private abbrev A0 (m : ℕ) : Type := Multiplicative (ZMod m)
private def aZ (m : ℕ) : A0 m := ofAdd (1 : ZMod m)
private noncomputable def au (m : ℕ) [NeZero m] (r : ℕ) :
    (A0 m →₀ ℤ) →ₗ[ℤ] (A0 m →₀ ℤ) := if r % 2 = 0 then
    lsum ℤ fun x => lsingle (x * aZ m) - lsingle x
  else lsum ℤ fun x => ∑ t : A0 m, lsingle (x * t)
private noncomputable def bq (m : ℕ) : (A0 m →₀ ℤ) →ₗ[ℤ] ℤ := lsum ℤ fun _ => lmI
private noncomputable def aq (m : ℕ) (g : A0 m) :
    (A0 m →₀ ℤ) →ₗ[ℤ] (A0 m →₀ ℤ) := lmapDomain ℤ ℤ (fun x => g * x)
private lemma az {b M : Type} [AddCommGroup M] (f g : (b →₀ ℤ) →ₗ[ℤ] M)
    (h : ∀ a, f (single a 1) = g (single a 1)) (c : b →₀ ℤ) : f c = g c :=
  congr_fun (lhom_ext' fun a => ext_ring (h a)) c
private lemma bN (m : ℕ) [NeZero m] (r : ℕ) (g : A0 m) (c : A0 m →₀ ℤ) :
    au m r (aq m g c) = aq m g (au m r c) :=
  az ((au m r).comp (aq m g)) ((aq m g).comp (au m r)) (fun x => by
    change au m r (aq m g (single x 1)) = aq m g (au m r (single x 1)); by_cases hr : r % 2 = 0
    · simp [au, aq, hr, map_sub, mul_assoc]
    · simp [au, aq, hr, map_sum, mul_assoc]) c
private lemma cw (m : ℕ) [NeZero m] (r : ℕ) (c : A0 m →₀ ℤ) :
    au m r (au m (r + 1) c) = 0 := by
  induction c using fIL with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single x a =>
    by_cases hr : r % 2 = 0
    · have hr1 : (r + 1) % 2 ≠ 0 := by omega
      simp only [au, hr, hr1, ↓reduceIte, lsum_single, lMA,
        lsingle_apply, map_sum, LinearMap.sub_apply, sum_sub_distrib, sub_eq_zero]
      exact fSE (Equiv.mulRight (aZ m)) (fun t : A0 m => single (x * t * aZ m) a)
        (fun y : A0 m => single (x * y) a)
        (fun t => by simp [mul_assoc])
    · have hr1 : (r + 1) % 2 = 0 := by omega
      simp only [au, hr, hr1, ↓reduceIte, lsum_single, LinearMap.sub_apply,
        lsingle_apply, map_sub, lMA, sub_eq_zero]
      exact fSE (Equiv.mulLeft (aZ m)) (fun t : A0 m => single (x * aZ m * t) a)
        (fun y : A0 m => single (x * y) a)
        (fun t => by simp [mul_assoc])
private lemma ea (m : ℕ) [NeZero m] (c : A0 m →₀ ℤ) :
    bq m (au m 0 c) = 0 := az ((bq m).comp (au m 0)) 0 (fun x => by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, au, Nat.zero_mod, ↓reduceIte,
      lsum_single, LinearMap.sub_apply, lsingle_apply, map_sub, bq, LinearMap.id_apply, sub_self]) c
private noncomputable def ar (m : ℕ) [NeZero m] (r : ℕ) :
    (A0 m →₀ ℤ) →ₗ[ℤ] (A0 m →₀ ℤ) := if r % 2 = 0 then
    lsum ℤ fun x => ∑ j ∈ Finset.range (toAdd x).val, lsingle (ofAdd (j : ZMod m))
  else lsum ℤ fun x => if x = ofAdd ((m - 1 : ℕ) : ZMod m) then lsingle 1 else 0
private lemma f5 (m : ℕ) [NeZero m] (k : ℕ) :
    au m 0 (∑ j ∈ Finset.range k, single (ofAdd (j : ZMod m)) (1 : ℤ)) =
    single (ofAdd (k : ZMod m)) 1 - single 1 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, map_add, ih]
    have hm : ofAdd (k : ZMod m) * aZ m = ofAdd ((k + 1 : ℕ) : ZMod m) := mtI (by simp [aZ])
    simp only [au, Nat.zero_mod, ↓reduceIte, lsum_single, LinearMap.sub_apply, lsingle_apply, hm]
    abel
private lemma c3 (m : ℕ) [NeZero m] (c : A0 m →₀ ℤ) :
    au m 0 (ar m 0 c) + single 1 (bq m c) = c := by
  refine az ((au m 0).comp (ar m 0) + (lsingle 1).comp (bq m)) lmI (fun x => ?_) c
  change au m 0 (ar m 0 (single x 1)) + single 1 (bq m (single x 1)) = single x 1
  have hh : ar m 0 (single x 1) = ∑ j ∈ Finset.range (toAdd x).val,
        single (ofAdd (j : ZMod m)) 1 := by simp [ar]
  have ha : bq m (single x 1) = 1 := by simp [bq]
  rw [hh, ha, f5, zNV, ofAdd_toAdd, sub_add_cancel]
private lemma br (m : ℕ) [NeZero m] (r : ℕ) (c : A0 m →₀ ℤ) :
    au m (r + 1) (ar m (r + 1) c) + ar m r (au m r c) = c := by
  have fh : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  refine az ((au m (r + 1)).comp (ar m (r + 1)) + (ar m r).comp (au m r)) lmI (fun x => ?_) c
  change au m (r + 1) (ar m (r + 1) (single x 1)) + ar m r (au m r (single x 1)) = single x 1
  have fc : (∑ t : A0 m, single t (1 : ℤ)) =
      ∑ j ∈ Finset.range m, single (ofAdd (j : ZMod m)) 1 := by
    symm
    refine Finset.sum_bij (fun j _ => ofAdd (j : ZMod m)) (fun _ _ => mem_univ _)
      (fun a ha b hb hab => by
        have hv := cAg (fun y : A0 m => (toAdd y).val) hab
        change ((a : ZMod m)).val = ((b : ZMod m)).val at hv
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at hv)
      (fun t _ => ⟨(toAdd t).val, Finset.mem_range.mpr (toAdd t).val_lt, by simp⟩)
      (fun _ _ => rfl)
  by_cases hr : r % 2 = 0
  · have hr1 : (r + 1) % 2 ≠ 0 := by omega
    let k := (toAdd x).val; have fj : k < m := (toAdd x).val_lt
    have fd : x = ofAdd (k : ZMod m) := by simp [k]
    have fa : x = ofAdd ((m - 1 : ℕ) : ZMod m) ↔ k = m - 1 := ⟨fun h => by
        have hv := cAg (fun y : A0 m => (toAdd y).val) h
        change k = ((m - 1 : ℕ) : ZMod m).val at hv
        rwa [ZMod.val_natCast_of_lt (by omega)] at hv, fun hk => by rw [fd, hk]⟩
    by_cases fi : k = m - 1
    · have fg : x = ofAdd ((m - 1 : ℕ) : ZMod m) := fa.mpr fi
      have h1 : au m (r + 1) (ar m (r + 1) (single x 1)) =
          ∑ j ∈ Finset.range m, single (ofAdd (j : ZMod m)) 1 := by
        rw [← fc]; simp [ar, au, hr1, fg]
      have fe : x * aZ m = 1 := mtI <| by
        change toAdd x + 1 = 0; rw [fg]; have : ((m - 1 + 1 : ℕ) : ZMod m) = 0 := by
          rw [show m - 1 + 1 = m by omega]; exact ZMod.natCast_self m
        simpa using this
      have h2 : ar m r (au m r (single x 1)) = -(∑ j ∈ Finset.range (m - 1),
            single (ofAdd (j : ZMod m)) 1) := by
        have fm : ar m r (au m r (single x 1)) = -ar m r (single x 1) := by
          simp only [au, hr, ↓reduceIte, lsum_single, LinearMap.sub_apply,
            lsingle_apply, fe, map_sub]
          have h0 : ar m r (single 1 1) = 0 := by simp [ar, hr]
          rw [h0, zero_sub]
        rw [fm]
        have fk : ar m r (single x 1) = ∑ j ∈ Finset.range (m - 1),
            single (ofAdd (j : ZMod m)) 1 := by
          simp only [ar, hr, ↓reduceIte, lsum_single, lMA, lsingle_apply]
          exact cAg (fun t => ∑ j ∈ Finset.range t, (single (ofAdd (j : ZMod m)) 1 : A0 m →₀ ℤ)) fi
        rw [fk]
      have fl : (∑ j ∈ Finset.range m, (single (ofAdd (j : ZMod m)) 1 : A0 m →₀ ℤ)) =
          (∑ j ∈ Finset.range (m - 1), single (ofAdd (j : ZMod m)) 1) +
          single (ofAdd ((m - 1 : ℕ) : ZMod m)) 1 := by
        exact (cAg (fun t => ∑ j ∈ Finset.range t, (single (ofAdd (j : ZMod m)) 1 : A0 m →₀ ℤ))
          (by omega : m = m - 1 + 1)).trans (Finset.sum_range_succ _ (m - 1))
      rw [h1, h2, fl, ← fg]; abel
    · have ff : x ≠ ofAdd ((m - 1 : ℕ) : ZMod m) := mt fa.mp fi
      have h1 : au m (r + 1) (ar m (r + 1) (single x 1)) = 0 := by simp [ar, hr1, ff]
      have fb : (toAdd (x * aZ m)).val = k + 1 := by
        rw [fd]; change ((k : ZMod m) + 1).val = k + 1
        rw [show (k : ZMod m) + 1 = ((k + 1 : ℕ) : ZMod m) by push_cast; rfl,
          ZMod.val_natCast_of_lt (by omega)]
      have h2 : ar m r (au m r (single x 1)) = single x 1 := by
        simp only [au, ar, hr, ↓reduceIte, lsum_single, LinearMap.sub_apply,
          lsingle_apply, map_sub, fb, lMA]
        change (∑ j ∈ Finset.range (k + 1), _) - (∑ j ∈ Finset.range k, _) = _
        rw [Finset.sum_range_succ, ← fd]; abel
      rw [h1, zero_add, h2]
  · have hr1 : (r + 1) % 2 = 0 := by omega
    have h1 : au m (r + 1) (ar m (r + 1) (single x 1)) = single x 1 - single 1 1 := by
      have hd : au m (r + 1) = au m 0 := by simp [au, hr1]
      have hh : ar m (r + 1) (single x 1) = ∑ j ∈ Finset.range (toAdd x).val,
            single (ofAdd (j : ZMod m)) 1 := by simp [ar, hr1]
      rw [hd, hh, f5, zNV, ofAdd_toAdd]
    have h2 : ar m r (au m r (single x 1)) = single 1 1 := by
      have hd : au m r (single x 1) = ∑ t : A0 m, single t 1 := by
        simp only [au, hr, ↓reduceIte, lsum_single, lMA, lsingle_apply]
        exact fSE (Equiv.mulLeft x) (fun t : A0 m => single (x * t) 1)
          (fun y : A0 m => single y 1) (fun _ => rfl)
      rw [hd, map_sum, fSS (ofAdd ((m - 1 : ℕ) : ZMod m))]
      · simp [ar, hr]
      · intro t _ hne; simp [ar, hr, hne]
      · exact fun h => absurd (mem_univ _) h
    rw [h1, h2]; abel
private noncomputable def dV {G M : Type} [Group G] [AddCommGroup M]
    (fa : G → M →ₗ[ℤ] M) (r : ℕ) (val : (Fin r → G) → M) : A3 ℤ G r →ₗ[ℤ] M :=
  lsum ℤ fun u => toSpanSingleton ℤ M (fa (u 0) (val fun i => (u 0)⁻¹ * u i.succ))
private noncomputable def dW {G X M : Type} [Group G] [AddCommGroup M]
    (fa : G → M →ₗ[ℤ] M) (val : X → M) : (X × G →₀ ℤ) →ₗ[ℤ] M :=
  lsum ℤ fun ig => toSpanSingleton ℤ M (fa ig.2 (val ig.1))
private noncomputable def eY {G : Type} [Group G] {X : ℕ → Type}
    (fb : ∀ r, G → (X r × G →₀ ℤ) →ₗ[ℤ] (X r × G →₀ ℤ))
    (fa : ∀ r, (X r × G →₀ ℤ) → (X (r + 1) × G →₀ ℤ)) (a : X 0) :
    ∀ r, A3 ℤ G r →ₗ[ℤ] (X r × G →₀ ℤ)
  | 0 => dV (fb 0) 0 fun _ => single (a, 1) 1
  | r + 1 => dV (fb (r + 1)) (r + 1) fun v =>
      fa r (eY fb fa a r (aG ℤ G r (single (fCs (α := fun _ => G) 1 v) 1)))
private noncomputable def eZ {G : Type} [Group G] {X : ℕ → Type}
    (dF : ∀ r, (X (r + 1) × G →₀ ℤ) →ₗ[ℤ] (X r × G →₀ ℤ))
    (fb : (X 0 × G →₀ ℤ) →ₗ[ℤ] ℤ)
    (fa : ∀ r, G → A3 ℤ G r →ₗ[ℤ] A3 ℤ G r) :
    ∀ r, (X r × G →₀ ℤ) →ₗ[ℤ] A3 ℤ G r
  | 0 => dW (fa 0) fun i => single (fun _ => 1) (fb (single (i, 1) 1))
  | r + 1 => dW (fa (r + 1)) fun i => d4 ℤ G r (eZ dF fb fa r (dF r (single (i, 1) 1)))
private noncomputable def f9 {G : Type} [Group G] {X : ℕ → Type}
    (fa : ∀ r, G → A3 ℤ G r →ₗ[ℤ] A3 ℤ G r)
    (B : ∀ r, A3 ℤ G r →ₗ[ℤ] (X r × G →₀ ℤ))
    (A : ∀ r, (X r × G →₀ ℤ) →ₗ[ℤ] A3 ℤ G r) :
    ∀ r, A3 ℤ G r →ₗ[ℤ] A3 ℤ G (r + 1)
  | 0 => dV (fa 1) 0 fun v =>
      let b : A3 ℤ G 0 := single (fCs (α := fun _ => G) 1 v) 1
      d4 ℤ G 0 (A 0 (B 0 b) - b)
  | r + 1 => dV (fa (r + 2)) (r + 1) fun v =>
      let b : A3 ℤ G (r + 1) := single (fCs (α := fun _ => G) 1 v) 1
      d4 ℤ G (r + 1) (A (r + 1) (B (r + 1) b) - b - f9 fa B A r (aG ℤ G r b))
private noncomputable def f8 {G : Type} [Group G] {X : ℕ → Type}
    (dF : ∀ r, (X (r + 1) × G →₀ ℤ) →ₗ[ℤ] (X r × G →₀ ℤ))
    (fb : ∀ r, G → (X r × G →₀ ℤ) →ₗ[ℤ] (X r × G →₀ ℤ))
    (fa : ∀ r, (X r × G →₀ ℤ) → (X (r + 1) × G →₀ ℤ))
    (B : ∀ r, A3 ℤ G r →ₗ[ℤ] (X r × G →₀ ℤ))
    (A : ∀ r, (X r × G →₀ ℤ) →ₗ[ℤ] A3 ℤ G r) :
    ∀ r, (X r × G →₀ ℤ) →ₗ[ℤ] (X (r + 1) × G →₀ ℤ)
  | 0 => dW (fb 1) fun i =>
      let b : X 0 × G →₀ ℤ := single (i, 1) 1
      fa 0 (B 0 (A 0 b) - b)
  | r + 1 => dW (fb (r + 2)) fun i =>
      let b : X (r + 1) × G →₀ ℤ := single (i, 1) 1
      fa (r + 1) (B (r + 1) (A (r + 1) b) - b - f8 dF fb fa B A r (dF r b))
private lemma cS {G : Type} [Group G] (X : ℕ → Type)
    (dF : ∀ r, (X (r + 1) × G →₀ ℤ) →ₗ[ℤ] (X r × G →₀ ℤ))
    (fz : (X 0 × G →₀ ℤ) →ₗ[ℤ] ℤ)
    (fb : ∀ r, G → (X r × G →₀ ℤ) →ₗ[ℤ] (X r × G →₀ ℤ))
    (fj : ∀ r g ix a, fb r g (single ix a) = single (ix.1, g * ix.2) a)
    (fh : ∀ r g c, dF r (fb (r + 1) g c) = fb r g (dF r c))
    (fI : ∀ g c, fz (fb 0 g c) = fz c)
    (g1 : ∀ r c, dF r (dF (r + 1) c) = 0)
    (fV : ∀ c, fz (dF 0 c) = 0)
    (fQ : ∃ gk : X 0, fz (single (gk, 1) 1) = 1)
    (fZ : ∀ c, fz c = 0 → ∃ w, dF 0 w = c)
    (fY : ∀ r c, dF r c = 0 → ∃ w, dF (r + 1) w = c) :
    let projF : ∀ r, (X r × G →₀ ℤ) →ₗ[ℤ] (X r →₀ ℤ) := fun r => lmapDomain ℤ ℤ Prod.fst
    let dbar : ∀ r, (X (r + 1) →₀ ℤ) →ₗ[ℤ] (X r →₀ ℤ) := fun r =>
      lsum ℤ fun i => toSpanSingleton ℤ _ (projF r (dF r (single (i, 1) 1)))
    (∀ n : ℕ, Nonempty (gHo (a0 ℤ G) (n + 1) ≃+ (ker (dbar n) ⧸
        range ((dbar (n + 1)).codRestrict (ker (dbar n)) fun c => LinearMap.mem_ker.mpr <|
            have g9 : ∀ l g w, projF l (fb l g w) = projF l w := fun l g =>
              az ((projF l).comp (fb l g)) (projF l) fun ⟨j, h⟩ => by
                change projF l (fb l g (single (j, h) 1)) = projF l (single (j, h) 1)
                rw [fj]; simp [projF]
            have fT : ∀ m z, dbar m (projF (m + 1) z) = projF m (dF m z) := fun m =>
              az ((dbar m).comp (projF (m + 1))) ((projF m).comp (dF m)) fun ⟨i, g⟩ => by
                have h1 : single (i, g) (1 : ℤ) =
                    fb (m + 1) g (single (i, 1) 1) := by rw [fj, mul_one]
                change dbar m (projF (m + 1) (single (i, g) 1)) = projF m (dF m (single (i, g) 1))
                rw [h1, fh, g9, g9]; simp [dbar, projF]
            az ((dbar n).comp (dbar (n + 1))) 0 (fun i => by
              change dbar n (dbar (n + 1) (single i 1)) = 0
              have hs : dbar (n + 1) (single i 1) =
                  projF (n + 1) (dF (n + 1) (single (i, 1) 1)) := by simp [dbar]
              rw [hs, fT, g1, map_zero]) c)))) := by
  intro projF dbar
  have fu : ∀ r g w, projF r (fb r g w) = projF r w := fun r g =>
    az ((projF r).comp (fb r g)) (projF r) fun ⟨j, h⟩ => by
      change projF r (fb r g (single (j, h) 1)) = projF r (single (j, h) 1); rw [fj]; simp [projF]
  have fF : ∀ r z, dbar r (projF (r + 1) z) = projF r (dF r z) := fun r =>
    az ((dbar r).comp (projF (r + 1))) ((projF r).comp (dF r)) fun ⟨i, g⟩ => by
      have h1 : single (i, g) (1 : ℤ) = fb (r + 1) g (single (i, 1) 1) := by rw [fj, mul_one]
      change dbar r (projF (r + 1) (single (i, g) 1)) = projF r (dF r (single (i, g) 1))
      rw [h1, fh, fu, fu]; simp [dbar, projF]
  let fc : ∀ r, G → A3 ℤ G r →ₗ[ℤ] A3 ℤ G r := fun _ g => lmapDomain ℤ ℤ fun u i => g * u i
  have fi : ∀ r g c, aG ℤ G r (fc (r + 1) g c) = fc r g (aG ℤ G r c) := fun r g =>
    az ((aG ℤ G r).comp (fc (r + 1) g)) ((fc r g).comp (aG ℤ G r)) fun _ => by simp [fc, cb]; rfl
  have fA : ∀ g c, bE ℤ G (fc 0 g c) = bE ℤ G c := fun g =>
    az ((bE ℤ G).comp (fc 0 g)) (bE ℤ G) fun _ => by simp [fc, bE]
  have fl : ∀ r c, fb r 1 c = c := fun r => az (fb r 1) lmI fun ⟨i, g⟩ => by
      change fb r 1 (single (i, g) 1) = single (i, g) 1; rw [fj]; simp
  have fP : ∀ r p o c, fb r (p * o) c = fb r p (fb r o c) := fun r p o =>
    az (fb r (p * o)) ((fb r p).comp (fb r o)) fun ⟨i, g⟩ => by
      change fb r (p * o) (single (i, g) 1) = fb r p (fb r o (single (i, g) 1))
      rw [fj, fj, fj, mul_assoc]
  have fk : ∀ r c, fc r 1 c = c := fun r => az (fc r 1) lmI fun _ => by simp [fc]
  have fO : ∀ r p o c, fc r (p * o) c = fc r p (fc r o c) := fun r p o =>
    az (fc r (p * o)) ((fc r p).comp (fc r o)) fun _ => by simp [fc, mul_assoc]
  have fG : ∀ {M : Type} [AddCommGroup M] (actM : G → M →ₗ[ℤ] M)
      (hm : ∀ p o x, actM (p * o) x = actM p (actM o x)) (r : ℕ)
      (val : (Fin r → G) → M) (g : G) (c : A3 ℤ G r),
      dV actM r val (fc r g c) = actM g (dV actM r val c) := fun actM hm r val g =>
    az ((dV actM r val).comp (fc r g)) ((actM g).comp (dV actM r val))
      fun _ => by simp [dV, fc, hm, mul_assoc]
  have fH : ∀ {M : Type} [AddCommGroup M] (actM : G → M →ₗ[ℤ] M)
      (hm : ∀ p o x, actM (p * o) x = actM p (actM o x)) (r : ℕ)
      (val : X r → M) (g : G) (c : X r × G →₀ ℤ),
      dW actM val (fb r g c) = actM g (dW actM val c) := fun actM hm r val g =>
    az ((dW actM val).comp (fb r g)) ((actM g).comp (dW actM val)) fun ⟨i, h⟩ => by
      change dW actM val (fb r g (single (i, h) 1)) = _; rw [fj]; simp [dW, hm]
  have fq : ∀ {M : Type} [AddCommGroup M] (actM : G → M →ₗ[ℤ] M) (r : ℕ) (D C : A3 ℤ G r →ₗ[ℤ] M)
      (h1 : ∀ g c, D (fc r g c) = actM g (D c))
      (h2 : ∀ g c, C (fc r g c) = actM g (C c))
      (hb : ∀ v : Fin r → G, D (single (fCs 1 v) 1) =
        C (single (fCs 1 v) 1)) (c : A3 ℤ G r), D c = C c :=
    fun _ r D C h1 h2 hb => az D C fun u => by
      have hu : single u (1 : ℤ) = fc r (u 0) (single (fCs 1 fun i => (u 0)⁻¹ * u i.succ) 1) := by
        simp only [fc, lmapDomain_apply, mapDomain_single]
        congr 1; ext i; exact Fin.cases (by simp) (fun _ => by simp) i
      rw [hu, h1, h2, hb]
  have fr : ∀ {M : Type} [AddCommGroup M] (actM : G → M →ₗ[ℤ] M) (r : ℕ)
      (D C : (X r × G →₀ ℤ) →ₗ[ℤ] M)
      (h1 : ∀ g c, D (fb r g c) = actM g (D c))
      (h2 : ∀ g c, C (fb r g c) = actM g (C c))
      (hb : ∀ i : X r, D (single (i, 1) 1) = C (single (i, 1) 1))
      (c : X r × G →₀ ℤ), D c = C c := fun _ r D C h1 h2 hb => az D C fun ⟨i, g⟩ => by
      have hu : single (i, g) (1 : ℤ) = fb r g (single (i, 1) 1) := by rw [fj, mul_one]
      rw [hu, h1, h2, hb]
  classical
  let fx : ∀ r (y : X r × G →₀ ℤ), X (r + 1) × G →₀ ℤ := fun r y =>
    if h : ∃ w, dF r w = y then cCh h else 0
  have fM : ∀ y, fz y = 0 → dF 0 (fx 0 y) = y := fun y hy => by
    dsimp only [fx]; rw [dif_pos (fZ y hy)]; exact chS (fZ y hy)
  have fC : ∀ r y, dF r y = 0 → dF (r + 1) (fx (r + 1) y) = y := fun r y hy => by
    dsimp only [fx]; rw [dif_pos (fY r y hy)]; exact chS (fY r y hy)
  obtain ⟨gk, gs⟩ := fQ
  have fo : ∀ {M : Type} [AddCommGroup M] (actM : G → M →ₗ[ℤ] M) (h1 : ∀ x, actM 1 x = x)
      (r : ℕ) (val : (Fin r → G) → M) (v : Fin r → G),
      dV actM r val (single (fCs (α := fun _ => G) 1 v) 1) = val v :=
    fun actM h1 _ val v => by simp [dV, h1]
  have fp : ∀ {M : Type} [AddCommGroup M] (actM : G → M →ₗ[ℤ] M) (h1 : ∀ x, actM 1 x = x)
      (r : ℕ) (val : X r → M) (i : X r),
      dW actM val (single (i, 1) 1) = val i := fun actM h1 _ val i => by
    simp [dW, h1]
  let bS : ∀ r, (Fin r → G) → A3 ℤ G r := fun _ v => single (fCs (α := fun _ => G) 1 v) 1
  let B := eY fb fx gk; let A := eZ dF fz fc; let hS := f9 fc B A; let hF := f8 dF fb fx B A
  have f : ∀ r g c, B r (fc r g c) = fb r g (B r c) :=
    fun r g c => by cases r <;> exact fG _ (fP _) _ _ g c
  have gh : ∀ c, fz (B 0 c) = bE ℤ G c := fq (fun _ => lmI) 0 (fz.comp (B 0)) (bE ℤ G)
      (fun g c => by simp [f, fI]) fA fun v => by
        simp only [LinearMap.comp_apply, B, eY, fo _ (fl 0), gs, bE,
          lsum_single, LinearMap.id_apply]
  have gj : ∀ r c, dF r (B (r + 1) c) = B r (aG ℤ G r c) := fun r => by
    induction r with
    | zero =>
      exact fq (fb 0) 1 ((dF 0).comp (B 1)) ((B 0).comp (aG ℤ G 0))
        (fun g c => by simp [f, fh]) (fun g c => by simp [fi, f]) fun v => by
          simp only [LinearMap.comp_apply, B, eY, fo _ (fl 1)]
          exact fM _ (by rw [show dV (fb 0) 0 (fun _ => single (gk, 1) 1) = B 0 from rfl, gh, e4])
    | succ r ih =>
      exact fq (fb (r + 1)) (r + 2) ((dF (r + 1)).comp (B (r + 2)))
        ((B (r + 1)).comp (aG ℤ G (r + 1)))
        (fun g c => by simp [f, fh]) (fun g c => by simp [fi, f]) fun v => by
          simp only [LinearMap.comp_apply, B, eY, fo _ (fl (r + 2))]
          exact fC r _ (by change dF r (B (r + 1) _) = 0; rw [ih, dC, map_zero])
  have e : ∀ r g c, A r (fb r g c) = fc r g (A r c) :=
    fun r g c => by cases r <;> exact fH _ (fO _) _ _ g c
  have gg : ∀ c, bE ℤ G (A 0 c) = fz c := fr (fun _ => lmI) 0 ((bE ℤ G).comp (A 0)) fz
      (fun g c => by simp [e, fA]) fI fun i => by simp [A, eZ, fp _ (fk 0), bE]
  have gi : ∀ r c, aG ℤ G r (A (r + 1) c) = A r (dF r c) := fun r => by
    induction r with
    | zero =>
      exact fr (fc 0) 1 ((aG ℤ G 0).comp (A 1)) ((A 0).comp (dF 0))
        (fun g c => by simp [e, fi]) (fun g c => by simp [fh, e]) fun i => by
          simp only [LinearMap.comp_apply, A, eZ, fp _ (fk 1)]
          have h := cR (A 0 (dF 0 (single (i, 1) 1))); rwa [gg, fV, single_zero, add_zero] at h
    | succ r ih =>
      exact fr (fc (r + 1)) (r + 2) ((aG ℤ G (r + 1)).comp (A (r + 2)))
        ((A (r + 1)).comp (dF (r + 1)))
        (fun g c => by simp [e, fi]) (fun g c => by simp [fh, e]) fun i => by
          simp only [LinearMap.comp_apply, A, eZ, fp _ (fk (r + 2))]
          have h := c8 r (A (r + 1) (dF (r + 1) (single (i, 1) 1)))
          rwa [ih, g1, map_zero, map_zero, add_zero] at h
  let B := B; let A := A
  have fv : ∀ r g c, hS r (fc r g c) = fc (r + 1) g (hS r c) :=
    fun r g c => by cases r <;> exact fG _ (fO _) _ _ g c
  have g4 : ∀ c, A 0 (B 0 c) - c = aG ℤ G 0 (hS 0 c) :=
    fq (fc 0) 0 ((A 0).comp (B 0) - lmI) ((aG ℤ G 0).comp (hS 0))
      (fun g c => by dsimp only [LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.id_apply]; rw [f, e, map_sub]) (fun g c => by simp [fv, fi])
      fun v => by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, hS, f9,
          fo _ (fk 1)]
        have ha : bE ℤ G (A 0 (B 0 (bS 0 v)) - bS 0 v) = 0 := by rw [map_sub, gg, gh, sub_self]
        have h := cR (A 0 (B 0 (bS 0 v)) - bS 0 v); rw [ha, single_zero, add_zero] at h
        exact h.symm
  have g3 : ∀ r c, A (r + 1) (B (r + 1) c) - c =
      aG ℤ G (r + 1) (hS (r + 1) c) + hS r (aG ℤ G r c) := fun r => by
    induction r with
    | zero =>
      exact fq (fc 1) 1 ((A 1).comp (B 1) - lmI) ((aG ℤ G 1).comp (hS 1) + (hS 0).comp (aG ℤ G 0))
        (fun g c => by dsimp only [LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.id_apply]; rw [f, e, map_sub])
        (fun g c => by simp [fv, fi, map_add]) fun v => by
          let b := bS 1 v
          have hhSb : hS 1 b = d4 ℤ G 1 (A 1 (B 1 b) - b - hS 0 (aG ℤ G 0 b)) := fo _ (fk 2) 1 _ v
          have h := c8 0 (A 1 (B 1 b) - b - hS 0 (aG ℤ G 0 b))
          have hd : aG ℤ G 0 (A 1 (B 1 b) - b - hS 0 (aG ℤ G 0 b)) = 0 := by
            rw [map_sub, map_sub, gi, gj, ← g4, sub_self]
          rw [hd, map_zero, add_zero] at h
          simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
            LinearMap.id_apply]
          change A 1 (B 1 b) - b = aG ℤ G 1 (hS 1 b) + hS 0 (aG ℤ G 0 b)
          rw [hhSb, h, sub_add_cancel]
    | succ r ih =>
      exact fq (fc (r + 2)) (r + 2) ((A (r + 2)).comp (B (r + 2)) - lmI)
        ((aG ℤ G (r + 2)).comp (hS (r + 2)) + (hS (r + 1)).comp (aG ℤ G (r + 1)))
        (fun g c => by dsimp only [LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.id_apply]; rw [f, e, map_sub])
        (fun g c => by simp [fv, fi, map_add]) fun v => by
          let b := bS (r + 2) v
          have hhSb : hS (r + 2) b = d4 ℤ G (r + 2)
              (A (r + 2) (B (r + 2) b) - b - hS (r + 1) (aG ℤ G (r + 1) b)) :=
            fo _ (fk (r + 3)) (r + 2) _ v
          have hp := ih (aG ℤ G (r + 1) b); rw [dC, map_zero, add_zero] at hp
          have h := c8 (r + 1) (A (r + 2) (B (r + 2) b) - b - hS (r + 1) (aG ℤ G (r + 1) b))
          have hd : aG ℤ G (r + 1)
              (A (r + 2) (B (r + 2) b) - b - hS (r + 1) (aG ℤ G (r + 1) b)) = 0 := by
            rw [map_sub, map_sub, gi, gj, ← hp, sub_self]
          rw [hd, map_zero, add_zero] at h
          simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
            LinearMap.id_apply]
          change A (r + 2) (B (r + 2) b) - b =
            aG ℤ G (r + 2) (hS (r + 2) b) + hS (r + 1) (aG ℤ G (r + 1) b)
          rw [hhSb, h, sub_add_cancel]
  have fw : ∀ r g c, hF r (fb r g c) = fb (r + 1) g (hF r c) :=
    fun r g c => by cases r <;> exact fH _ (fP _) _ _ g c
  have g7 : ∀ c, B 0 (A 0 c) - c = dF 0 (hF 0 c) :=
    fr (fb 0) 0 ((B 0).comp (A 0) - lmI) ((dF 0).comp (hF 0))
      (fun g c => by dsimp only [LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.id_apply]; rw [e, f, map_sub]) (fun g c => by simp [fw, fh])
      fun i => by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, hF, f8,
          fp _ (fl 1)]
        exact (fM _ (by rw [map_sub, gh, gg, sub_self])).symm
  have g6 : ∀ r c, B (r + 1) (A (r + 1) c) - c = dF (r + 1) (hF (r + 1) c) + hF r (dF r c) :=
    fun r => by
      induction r with
      | zero =>
        exact fr (fb 1) 1 ((B 1).comp (A 1) - lmI) ((dF 1).comp (hF 1) + (hF 0).comp (dF 0))
          (fun g c => by dsimp only [LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.id_apply]; rw [e, f, map_sub])
          (fun g c => by simp [fw, fh, map_add]) fun i => by
            simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
              LinearMap.id_apply, hF, f8, fp _ (fl 2)]
            rw [fC 0 _
              (by change dF 0 (B 1 (A 1 _) - _ - hF 0 _) = 0; rw [map_sub, map_sub, gj, gi, ← g7,
                sub_self]),
              sub_add_cancel]
      | succ r ih =>
        exact fr (fb (r + 2)) (r + 2) ((B (r + 2)).comp (A (r + 2)) - lmI)
          ((dF (r + 2)).comp (hF (r + 2)) + (hF (r + 1)).comp (dF (r + 1)))
          (fun g c => by dsimp only [LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.id_apply]; rw [e, f, map_sub])
          (fun g c => by simp [fw, fh, map_add]) fun i => by
            let b : X (r + 2) × G →₀ ℤ := single (i, 1) 1
            have g5 : hF (r + 2) b = fx (r + 2)
                (B (r + 2) (A (r + 2) b) - b - hF (r + 1) (dF (r + 1) b)) :=
              fp _ (fl (r + 3)) (r + 2) _ i
            have hp := ih (dF (r + 1) b); rw [g1, map_zero, add_zero] at hp
            have hd : dF (r + 1) (B (r + 2) (A (r + 2) b) - b - hF (r + 1) (dF (r + 1) b)) = 0 := by
              rw [map_sub, map_sub, gj, gi, ← hp, sub_self]
            simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
              LinearMap.id_apply]
            change B (r + 2) (A (r + 2) b) - b =
              dF (r + 2) (hF (r + 2) b) + hF (r + 1) (dF (r + 1) b)
            rw [g5, fC (r + 1) _ hd, sub_add_cancel]
  let fd : ∀ r, ((Fin r → G) →₀ ℤ) →ₗ[ℤ] A3 ℤ G r := fun r => lmapDomain ℤ ℤ fun v i =>
      (ofFn fun j : Fin r => if (j : ℕ) < (i : ℕ) then v j else 1).prod
  let fa : ∀ r, A3 ℤ G r →ₗ[ℤ] ((Fin r → G) →₀ ℤ) := fun r =>
    (a9 ℤ G r).toLinearMap.comp (cx ℤ (mId G) r)
  have fy : ∀ r g c, fa r (fc r g c) = fa r c := fun r g =>
    az ((fa r).comp (fc r g)) (fa r) fun _ => by
      simp only [fa, fc, LinearMap.comp_apply, LinearEquiv.coe_coe, lmapDomain_apply,
        mapDomain_single, cx]
      congr 2; exact (@qSd _ (ag (mId G) r) _ _ ⟨g, fun _ => rfl⟩).symm
  have fm : ∀ r c, fa r (aG ℤ G r c) = a8 ℤ G r (fa (r + 1) c) := fun r c => by simp [fa, ← dm, ap]
  let fe : ∀ r, (X r →₀ ℤ) →ₗ[ℤ] (X r × G →₀ ℤ) := fun _ => lmapDomain ℤ ℤ (·, 1)
  let k : ∀ r, ((Fin r → G) →₀ ℤ) →ₗ[ℤ] (X r →₀ ℤ) := fun r => (projF r).comp ((B r).comp (fd r))
  let d : ∀ r, (X r →₀ ℤ) →ₗ[ℤ] ((Fin r → G) →₀ ℤ) := fun r => (fa r).comp ((A r).comp (fe r))
  let fK : ∀ r, ((Fin r → G) →₀ ℤ) →ₗ[ℤ] ((Fin (r + 1) → G) →₀ ℤ) := fun r =>
    (fa (r + 1)).comp ((hS r).comp (fd r))
  let fD : ∀ r, (X r →₀ ℤ) →ₗ[ℤ] (X (r + 1) →₀ ℤ) := fun r =>
    (projF (r + 1)).comp ((hF r).comp (fe r))
  have fs : ∀ {M : Type} [AddCommGroup M] (r : ℕ) (L : A3 ℤ G r →ₗ[ℤ] M)
      (hL : ∀ g c, L (fc r g c) = L c) (c : A3 ℤ G r), L (fd r (fa r c)) = L c := fun r L hL c =>
    az (L.comp ((fd r).comp (fa r))) L (fun u => by
      obtain ⟨g0, gb⟩ := qEx ((b4 G r).left_inv (qMk (ag (mId G) r) u))
      have hrel : fc r g0 (fd r (fa r (single u 1))) = single u 1 := by
        simp only [fa, cx, fd, fc, LinearMap.comp_apply, LinearEquiv.coe_coe,
          lmapDomain_apply, mapDomain_single, a9, domLCongr_single]
        congr 1; ext i; exact gb i
      change L (fd r (fa r (single u 1))) = L (single u 1)
      conv_rhs => rw [← hrel]
      exact (hL g0 _).symm) c
  have ft : ∀ {M : Type} [AddCommGroup M] (r : ℕ) (L : (X r × G →₀ ℤ) →ₗ[ℤ] M)
      (hL : ∀ g c, L (fb r g c) = L c) (c : X r × G →₀ ℤ),
      L (fe r (projF r c)) = L c := fun r L hL c =>
    az (L.comp ((fe r).comp (projF r))) L (fun ⟨i, g⟩ => by
      have hrel : fb r g (fe r (projF r (single (i, g) 1))) = single (i, g) 1 := by
        simp only [projF, fe, lmapDomain_apply, mapDomain_single]; rw [fj, mul_one]
      change L (fe r (projF r (single (i, g) 1))) = L (single (i, g) 1)
      conv_rhs => rw [← hrel]
      exact (hL g _).symm) c
  have ff : ∀ r x, fa r (fd r x) = x := fun r => az ((fa r).comp (fd r)) lmI fun v => by
      simp only [fa, cx, fd, LinearMap.comp_apply, LinearEquiv.coe_coe,
        lmapDomain_apply, mapDomain_single, a9, domLCongr_single]
      congr 1; exact (b4 G r).right_inv v
  have fg : ∀ r x, projF r (fe r x) = x := fun r =>
    az ((projF r).comp (fe r)) lmI fun _ => by simp [projF, fe]
  have gp : ∀ r c, projF r (B r (fd r (fa r c))) = projF r (B r c) := fun r =>
    fs r ((projF r).comp (B r)) (fun g c =>
      by change projF r (B r (fc r g c)) = projF r (B r c); rw [f, fu])
  have gn : ∀ r c, fa r (A r (fe r (projF r c))) = fa r (A r c) := fun r =>
    ft r ((fa r).comp (A r)) (fun g c => by change fa r (A r (fb r g c)) = fa r (A r c); rw [e, fy])
  have fW : ∀ r c, fa (r + 1) (hS r (fd r (fa r c))) = fa (r + 1) (hS r c) :=
    fun r => fs r ((fa (r + 1)).comp (hS r)) (fun g c =>
      by change fa (r + 1) (hS r (fc r g c)) = fa (r + 1) (hS r c); rw [fv, fy])
  have fX : ∀ r c, projF (r + 1) (hF r (fe r (projF r c))) = projF (r + 1) (hF r c) :=
    fun r => ft r ((projF (r + 1)).comp (hF r)) (fun g c =>
      by change projF (r + 1) (hF r (fb r g c)) = projF (r + 1) (hF r c); rw [fw, fu])
  have gm : ∀ r x, dbar r (k (r + 1) x) = k r (a8 ℤ G r x) := fun r x => by
    dsimp [k]; rw [fF, gj, ← gp, fm, ff]
  have s : ∀ r x, a8 ℤ G r (d (r + 1) x) = d r (dbar r x) := fun r x => by
    dsimp [d]; rw [← fm, gi, ← gn, ← fF, fg]
  have gq : ∀ r x, d (r + 1) (k (r + 1) x) - x =
      a8 ℤ G (r + 1) (fK (r + 1) x) + fK r (a8 ℤ G r x) := fun r x => by
    dsimp only [d, k, fK, LinearMap.comp_apply]; rw [gn]
    have h1 := cAg (fa (r + 1)) (g3 r (fd (r + 1) x))
    rw [map_sub, map_add, ff, fm (r + 1), ← fW r, fm r, ff] at h1; exact h1
  have gr : ∀ r x, k (r + 1) (d (r + 1) x) - x =
      dbar (r + 1) (fD (r + 1) x) + fD r (dbar r x) := fun r x => by
    dsimp only [d, k, fD, LinearMap.comp_apply]; rw [gp]
    have h1 := cAg (projF (r + 1)) (g6 r (fe (r + 1) x))
    rw [map_sub, map_add, fg, ← fF (r + 1), ← fX r, ← fF r, fg] at h1; exact h1
  intro n
  let fJ := (dbar (n + 1)).codRestrict (ker (dbar n)) fun c => by
    rw [mem_ker]; refine az ((dbar n).comp (dbar (n + 1))) 0 (fun i => ?_) c
    change dbar n (dbar (n + 1) (single i 1)) = 0
    have hs : dbar (n + 1) (single i 1) =
        projF (n + 1) (dF (n + 1) (single (i, 1) 1)) := by simp [dbar]
    rw [hs, fF, g1, map_zero]
  let Q := ker (dbar n) ⧸ range fJ
  let fB : ker (dbar n) →+ gHo (a0 ℤ G) (n + 1) :=
    { toFun := fun z => a6 (n + 1) (d (n + 1) z.1) (by
        change a8 ℤ G n _ = 0; rw [s, z.2, map_zero])
      map_zero' := by simp only [ZeroMemClass.coe_zero, map_zero]; rw [a5]; exact ⟨0, map_zero _⟩
      map_add' := fun a b => by
        have ha : A1 ℤ G (n + 1) (d (n + 1) a.1) := by change a8 ℤ G n _ = 0; rw [s, a.2, map_zero]
        have hb : A1 ℤ G (n + 1) (d (n + 1) b.1) := by change a8 ℤ G n _ = 0; rw [s, b.2, map_zero]
        have hab : A1 ℤ G (n + 1) (d (n + 1) a.1 + d (n + 1) b.1) := by
          change a8 ℤ G n _ = 0
          rw [← map_add, s, show a.1 + b.1 = (a + b).1 from rfl, (a + b).2, map_zero]
        have ga : d (n + 1) (a + b).1 = d (n + 1) a.1 + d (n + 1) b.1 := map_add _ _ _; simp_rw [ga]
        exact cC (n + 1) _ _ ha hb hab }
  let fS : Q →+ gHo (a0 ℤ G) (n + 1) := qaL (range fJ).toAddSubgroup fB (by
      intro x hx; obtain ⟨w, rfl⟩ : ∃ w, fJ w = x := hx; rw [AddMonoidHom.mem_ker]
      have gd : A1 ℤ G (n + 1) (d (n + 1) (fJ w).1) := by
        change a8 ℤ G n _ = 0; rw [s, (fJ w).2, map_zero]
      exact (a5 (n + 1) (d (n + 1) (fJ w).1) gd).mpr ⟨d (n + 2) w, s (n + 1) w⟩)
  refine ⟨(aOB fS ⟨?_, ?_⟩).symm⟩
  · intro gv gu hq; refine inductionOn₂ gv gu (fun gf t hz => ?_) hq
    have h0 : fS (sqM (gf - t)) = 0 := by
      change fB (gf - t) = 0; rw [map_sub]; exact sub_eq_zero.mpr hz
    have gc : A1 ℤ G (n + 1) (d (n + 1) (gf - t).1) := by
      change a8 ℤ G n _ = 0; rw [s, (gf - t).2, map_zero]
    obtain ⟨b, hb⟩ := (a5 (n + 1) (d (n + 1) (gf - t).1) gc).mp h0; have h1 := gr n (gf - t).1
    rw [(gf - t).2, map_zero, add_zero, ← hb, ← gm] at h1; apply (sqE (range fJ)).mpr
    refine ⟨k (n + 2) b - fD (n + 1) (gf - t).1, sbE ?_⟩
    change dbar (n + 1) _ = gf.1 - t.1; rw [map_sub]
    have : dbar (n + 1) (fD (n + 1) (gf - t).1) =
        dbar (n + 1) (k (n + 2) b) - (gf.1 - t.1) := h1.symm
    rw [this]; abel
  · intro u; obtain ⟨c, hc, rfl⟩ := ae (n + 1) u
    have g8 : k (n + 1) c ∈ ker (dbar n) := by
      rw [mem_ker, gm, show a8 ℤ G n c = 0 from hc, map_zero]
    refine ⟨sqM ⟨k (n + 1) c, g8⟩, ?_⟩
    have fU : A1 ℤ G (n + 1) (d (n + 1) (k (n + 1) c)) := by
      change a8 ℤ G n _ = 0; rw [s, g8, map_zero]
    change a6 (n + 1) (d (n + 1) (k (n + 1) c)) fU = a6 (n + 1) c hc
    have g2 : A1 ℤ G (n + 1) (d (n + 1) (k (n + 1) c) - c) := ((a8 ℤ G n).map_sub _ _).trans
        (by rw [show a8 ℤ G n _ = 0 from fU, show a8 ℤ G n c = 0 from hc, sub_self])
    rw [← sub_eq_zero, ← ao (n + 1) _ c fU hc g2, a5]; refine ⟨fK (n + 1) c, ?_⟩
    have h1 := gq n c; rw [show a8 ℤ G n c = 0 from hc, map_zero, add_zero] at h1; exact h1.symm
private abbrev A7 (n : ℕ) : Type := {pq : ℕ × ℕ // pq.1 + pq.2 = n}
private lemma f6 :
    ∃ dbar : ∀ r, (A7 (r + 1) →₀ ℤ) →ₗ[ℤ] (A7 r →₀ ℤ),
      (∀ r (c : A7 (r + 1) →₀ ℤ) (a b : ℕ) (hab : a + b = r), (dbar r c) ⟨(a, b), hab⟩ =
          (if a % 2 = 0 then 0 else 4 * c ⟨(a + 1, b), by omega⟩) +
          (-1 : ℤ) ^ a * (if b % 2 = 0 then 0 else 2 * c ⟨(a, b + 1), by omega⟩)) ∧
      (∀ n, ∃ hdd : ∀ c, dbar (n + 1) c ∈ ker (dbar n),
        Nonempty (gHo (a0 ℤ (A0 4 × A0 2)) (n + 1) ≃+
          (ker (dbar n) ⧸ range ((dbar (n + 1)).codRestrict _ hdd)))) := by
  have : NeZero (4 : ℕ) := ⟨by norm_num⟩; have : NeZero (2 : ℕ) := ⟨by norm_num⟩
  let Q := A0 4 × A0 2
  let fa : ∀ {n} (p q : ℕ) (h : p + q = n) (y : A0 2),
      (A0 4 →₀ ℤ) →ₗ[ℤ] (A7 n × Q →₀ ℤ) := fun p q h y =>
    lmapDomain ℤ ℤ fun x => (⟨(p, q), h⟩, (x, y))
  let fb : ∀ {n} (p q : ℕ) (h : p + q = n) (x : A0 4),
      (A0 2 →₀ ℤ) →ₗ[ℤ] (A7 n × Q →₀ ℤ) := fun p q h x =>
    lmapDomain ℤ ℤ fun y => (⟨(p, q), h⟩, (x, y))
  let fp : ∀ {n} (p q : ℕ) (h : p + q = n),
      (A0 4 →₀ ℤ) → (A0 2 →₀ ℤ) → (A7 n × Q →₀ ℤ) := fun p q h u v =>
    (lsum ℤ fun x => toSpanSingleton ℤ _ (fb p q h x v)) u
  let fj : ∀ {n} (p q : ℕ) (h : p + q = n),
      (A0 4 →₀ ℤ) → (A0 2 →₀ ℤ) → (A7 n × Q →₀ ℤ) := fun p q h u v =>
    (lsum ℤ fun y => toSpanSingleton ℤ _ (fa p q h y u)) v
  have fh : ∀ {n} (p q : ℕ) (h : p + q = n) (u : A0 4 →₀ ℤ) (v : A0 2 →₀ ℤ),
      fp p q h u v = fj p q h u v := by
    intro n p q h u v
    induction u using fIL with
    | zero =>
      change (0 : A7 n × Q →₀ ℤ) = fj p q h 0 v
      induction v using fIL with
      | zero => simp [fj]
      | add c d hc hd => simp only [fj, map_add] at hc hd ⊢; rw [← hc, ← hd, add_zero]
      | single y b => simp [fj]
    | add a b ha hb =>
      have fw : fj p q h (a + b) v = fj p q h a v + fj p q h b v := by
        clear ha hb
        induction v using fIL with
        | zero => simp [fj]
        | add c d hc hd =>
          have hL : ∀ u, fj p q h u (c + d) = fj p q h u c + fj p q h u d :=
            fun u => map_add (lsum ℤ fun y => toSpanSingleton ℤ _ (fa p q h y u)) c d
          rw [hL, hL, hL, hc, hd]; abel
        | single y c => simp [fj, map_add, smul_add]
      have hL : fp p q h (a + b) v = fp p q h a v + fp p q h b v :=
        map_add (lsum ℤ fun x => toSpanSingleton ℤ _ (fb p q h x v)) a b
      rw [hL, ha, hb, fw]
    | single x a => induction v using fIL with
      | zero => simp [fp, fj]
      | add c d hc hd =>
        simp only [fp, fj, lsum_single, toSpanSingleton_apply, map_add,
          smul_add] at hc hd ⊢; rw [hc, hd]
      | single y b => simp [fp, fj, fa, fb, smul_single, mul_comm]
  let dF : ∀ r, (A7 (r + 1) × Q →₀ ℤ) →ₗ[ℤ] (A7 r × Q →₀ ℤ) := fun r =>
    lsum ℤ fun ⟨⟨⟨p, q⟩, hpq⟩, ⟨x, y⟩⟩ => toSpanSingleton ℤ _ <| (match p, hpq with
        | 0, _ => 0
        | p' + 1, _ => fa p' q (by omega) y (au 4 p' (single x 1))) +
      ((-1 : ℤ) ^ p) • (match q, hpq with
        | 0, _ => 0
        | q' + 1, _ => fb p q' (by omega) x (au 2 q' (single y 1)))
  let fg : (A7 0 × Q →₀ ℤ) →ₗ[ℤ] ℤ := lsum ℤ fun _ => lmI
  let ff : ∀ r, Q → (A7 r × Q →₀ ℤ) →ₗ[ℤ] (A7 r × Q →₀ ℤ) := fun _ g =>
    lmapDomain ℤ ℤ fun ix => (ix.1, g * ix.2)
  have fl : ∀ r f e (i : A7 r) x y, ff r (f, e) (single (i, (x, y)) 1) =
        single (i, (f * x, e * y)) 1 := fun _ _ _ _ _ _ => by
    simp only [ff, lmapDomain_apply, mapDomain_single]; rfl
  have ft : ∀ r g c, dF r (ff (r + 1) g c) = ff r g (dF r c) := by
    intro r ⟨f, e⟩
    refine az ((dF r).comp (ff (r + 1) (f, e))) ((ff r (f, e)).comp (dF r))
      fun ⟨⟨⟨p, q⟩, hpq⟩, ⟨x, y⟩⟩ => ?_
    have fz : ∀ p' (h : p' + q = r) (z : A0 4 →₀ ℤ),
        fa p' q h (e * y) (aq 4 f z) = ff r (f, e) (fa p' q h y z) := fun p' h =>
      az ((fa p' q h (e * y)).comp (aq 4 f))
        ((ff r (f, e)).comp (fa p' q h y)) fun u => by simp [fa, aq, fl]
    have fy : ∀ q' (h : p + q' = r) (z : A0 2 →₀ ℤ),
        fb p q' h (f * x) (aq 2 e z) = ff r (f, e) (fb p q' h x z) := fun q' h =>
      az ((fb p q' h (f * x)).comp (aq 2 e))
        ((ff r (f, e)).comp (fb p q' h x)) fun u => by simp [fb, aq, fl]
    change dF r (ff (r + 1) (f, e) (single (⟨(p, q), hpq⟩, (x, y)) 1)) =
      ff r (f, e) (dF r (single (⟨(p, q), hpq⟩, (x, y)) 1))
    rw [fl]; simp only [dF, lsum_single, toSpanSingleton_apply, one_smul, map_add, map_smul]
    congr 1
    · rcases p with _ | p'
      · simp
      · dsimp only; have hx : single (f * x) (1 : ℤ) = aq 4 f (single x 1) := by simp [aq]
        rw [hx, bN, fz]
    · congr 1; rcases q with _ | q'
      · simp
      · dsimp only; have hy : single (e * y) (1 : ℤ) = aq 2 e (single y 1) := by simp [aq]
        rw [hy, bN, fy]
  have fc : ∀ {r} (p q : ℕ) (h : p + 1 + q = r + 1) (y : A0 2) (z : A0 4 →₀ ℤ),
      dF r (fa (p + 1) q h y z) = fa p q (by omega) y (au 4 p z) +
        ((-1 : ℤ) ^ (p + 1)) • (match q, h with
          | 0, _ => 0
          | q' + 1, h' => fp (p + 1) q' (Nat.succ.inj h') z (au 2 q' (single y 1))) := by
    intro r p q h y; rcases q with _ | q'
    · intro z; simp only [smul_zero, add_zero]; exact az ((dF r).comp (fa (p + 1) 0 h y))
        ((fa p 0 (by omega) y).comp (au 4 p)) (fun x => by simp [dF, fa]) z
    · exact az ((dF r).comp (fa (p + 1) (q' + 1) h y)) ((fa p (q' + 1) (by omega) y).comp (au 4 p) +
          ((-1 : ℤ) ^ (p + 1)) • lsum ℤ fun x => toSpanSingleton ℤ _
            (fb (p + 1) q' (Nat.succ.inj h) x (au 2 q' (single y 1))))
        fun x => by simp [dF, fa]
  have fe : ∀ {r} (p q : ℕ) (h : p + (q + 1) = r + 1) (x : A0 4) (z : A0 2 →₀ ℤ),
      dF r (fb p (q + 1) h x z) = (match p, h with
          | 0, _ => 0
          | p' + 1, _ => fj p' (q + 1) (by omega) (au 4 p' (single x 1)) z) +
        ((-1 : ℤ) ^ p) • fb p q (by omega) x (au 2 q z) := by
    intro r p q h x; rcases p with _ | p'
    · intro z; simp only [zero_add, pow_zero, one_smul]; exact az ((dF r).comp (fb 0 (q + 1) h x))
        ((fb 0 q (by omega) x).comp (au 2 q)) (fun y => by simp [dF, fb]) z
    · exact az ((dF r).comp (fb (p' + 1) (q + 1) h x)) ((lsum ℤ fun y => toSpanSingleton ℤ _
            (fa p' (q + 1) (by omega) y (au 4 p' (single x 1)))) +
          ((-1 : ℤ) ^ (p' + 1)) • (fb (p' + 1) q (by omega) x).comp (au 2 q))
        fun y => by simp [dF, fb]
  have hdd : ∀ r c, dF r (dF (r + 1) c) = 0 := by
    intro r; refine az ((dF r).comp (dF (r + 1))) 0 fun ⟨⟨⟨p, q⟩, hpq⟩, ⟨x, y⟩⟩ => ?_
    change dF r (dF (r + 1) (single (⟨(p, q), hpq⟩, (x, y)) 1)) = 0
    rcases p with _ | _ | p' <;> rcases q with _ | _ | q'
    · omega
    · omega
    · simp only [dF, lsum_single, toSpanSingleton_apply, one_smul, zero_add,
        pow_zero, fe, cw, map_zero, smul_zero]
    · omega
    · obtain rfl : r = 0 := by omega
      have hs : dF 1 (single (⟨(1, 1), hpq⟩, (x, y)) 1) = fa 0 1 rfl y (au 4 0 (single x 1)) -
          fb 1 0 rfl x (au 2 0 (single y 1)) := by
        simp only [dF, lsum_single, toSpanSingleton_apply, one_smul, pow_one, neg_one_smul]; abel
      have fB : dF 0 (fa 0 1 rfl y (au 4 0 (single x 1))) =
          fp 0 0 rfl (au 4 0 (single x 1)) (au 2 0 (single y 1)) := az ((dF 0).comp (fa 0 1 rfl y))
          (lsum ℤ fun x' => toSpanSingleton ℤ _ (fb 0 0 rfl x' (au 2 0 (single y 1))))
          (fun x' => by simp [dF, fa]) _
      have fA : dF 0 (fb 1 0 rfl x (au 2 0 (single y 1))) =
          fj 0 0 rfl (au 4 0 (single x 1)) (au 2 0 (single y 1)) := az ((dF 0).comp (fb 1 0 rfl x))
          (lsum ℤ fun y' => toSpanSingleton ℤ _ (fa 0 0 rfl y' (au 4 0 (single x 1))))
          (fun y' => by simp [dF, fb]) _
      rw [hs, map_sub, fB, fA, fh 0 0 rfl, sub_self]
    · obtain rfl : r = q' + 1 := by omega
      have hs : dF (q' + 2) (single (⟨(1, q' + 2), hpq⟩, (x, y)) 1) =
          fa 0 (q' + 2) (by omega) y (au 4 0 (single x 1)) -
          fb 1 (q' + 1) (by omega) x (au 2 (q' + 1) (single y 1)) := by
        simp only [dF, lsum_single, toSpanSingleton_apply, one_smul, pow_one, neg_one_smul]; abel
      rw [hs, map_sub, fe 1 q' (by omega)]; dsimp only
      rw [cw, map_zero, smul_zero, add_zero, ← fh 0 (q' + 1) (by omega)]
      refine sub_eq_zero.mpr (az ((dF (q' + 1)).comp (fa 0 (q' + 2) (by omega) y))
        (lsum ℤ fun x' => toSpanSingleton ℤ _
          (fb 0 (q' + 1) (by omega) x' (au 2 (q' + 1) (single y 1))))
        (fun x' => by simp [dF, fa]) _)
    · simp only [dF, lsum_single, toSpanSingleton_apply, one_smul,
        smul_zero, add_zero, fc, cw, map_zero]
    · obtain rfl : r = p' + 1 := by omega
      have hs : dF (p' + 2) (single (⟨(p' + 2, 1), hpq⟩, (x, y)) 1) =
          fa (p' + 1) 1 (by omega) y (au 4 (p' + 1) (single x 1)) +
          ((-1 : ℤ) ^ (p' + 2)) • fb (p' + 2) 0 (by omega) x (au 2 0 (single y 1)) := by
        simp only [dF, lsum_single, toSpanSingleton_apply, one_smul]
      rw [hs, map_add, map_smul, fc p' 1 (by omega)]; dsimp only
      rw [cw, map_zero, zero_add, fh (p' + 1) 0 (by omega)]
      have h2 : dF (p' + 1) (fb (p' + 2) 0 (by omega) x (au 2 0 (single y 1))) =
          fj (p' + 1) 0 (by omega) (au 4 (p' + 1) (single x 1)) (au 2 0 (single y 1)) :=
        az ((dF (p' + 1)).comp (fb (p' + 2) 0 (by omega) x)) (lsum ℤ fun y' => toSpanSingleton ℤ _
            (fa (p' + 1) 0 (by omega) y' (au 4 (p' + 1) (single x 1))))
          (fun y' => by simp [dF, fb]) _
      rw [h2, pow_succ (-1 : ℤ) (p' + 1), mul_neg_one, neg_smul]; abel
    · have hs : dF (r + 1) (single (⟨(p' + 2, q' + 2), hpq⟩, (x, y)) 1) =
          fa (p' + 1) (q' + 2) (by omega) y (au 4 (p' + 1) (single x 1)) +
          ((-1 : ℤ) ^ (p' + 2)) • fb (p' + 2) (q' + 1) (by omega) x
            (au 2 (q' + 1) (single y 1)) := by
        simp only [dF, lsum_single, toSpanSingleton_apply, one_smul]
      rw [hs, map_add, map_smul, fc p' (q' + 2) (by omega), fe (p' + 2) q' (by omega)]; dsimp only
      rw [cw, cw, map_zero, map_zero, smul_zero, add_zero, zero_add,
        fh (p' + 1) (q' + 1) (by omega), pow_succ (-1 : ℤ) (p' + 1), mul_neg_one, neg_smul]
      abel
  let fd : ∀ r, (A7 r × Q →₀ ℤ) →ₗ[ℤ] (A7 (r + 1) × Q →₀ ℤ) := fun r =>
    lsum ℤ fun ⟨⟨⟨p, q⟩, hpq⟩, ⟨x, y⟩⟩ => toSpanSingleton ℤ _ <|
      fa (p + 1) q (by omega) y (ar 4 p (single x 1)) + (match p, hpq with
        | 0, _ => fb 0 (q + 1) (by omega) 1 (ar 2 q (single y 1))
        | _ + 1, _ => 0)
  have fs : ∀ c, dF 0 (fd 0 c) + single (⟨(0, 0), rfl⟩, (1, 1)) (fg c) = c := by
    refine az ((dF 0).comp (fd 0) + (lsingle _).comp fg) lmI fun ⟨⟨⟨p, q⟩, hpq⟩, ⟨x, y⟩⟩ => ?_
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    have ha : fg (single (⟨(0, 0), rfl⟩, (x, y)) 1) = 1 := by simp [fg]
    change dF 0 (fd 0 (single (⟨(0, 0), rfl⟩, (x, y)) 1)) +
      single (⟨(0, 0), rfl⟩, (1, 1)) (fg _) = _
    rw [ha]; simp only [fd, lsum_single, toSpanSingleton_apply, one_smul, map_add,
      fc, fe, add_zero, zero_add, pow_zero, smul_zero]
    have h1 := cAg (fa 0 0 rfl y) (c3 4 (single x 1))
    have h2 := cAg (fb 0 0 rfl 1) (c3 2 (single y 1))
    have hs1 : fa 0 0 rfl y (single 1 1) = single (⟨(0, 0), rfl⟩, (1, y)) 1 := by simp [fa]
    have fx : fb 0 0 rfl 1 (single 1 1) = single (⟨(0, 0), rfl⟩, (1, 1)) 1 := by simp [fb]
    simp only [map_add, bq, lsum_single, LinearMap.id_apply, hs1, fx] at h1 h2
    calc _ = (fa 0 0 rfl y (au 4 0 (ar 4 0 (single x 1))) + single (⟨(0, 0), rfl⟩, (1, y)) 1) +
             (fb 0 0 rfl 1 (au 2 0 (ar 2 0 (single y 1))) + single (⟨(0, 0), rfl⟩, (1, 1)) 1) -
             single (⟨(0, 0), rfl⟩, (1, y)) 1 := by abel
      _ = _ := by rw [h1, h2]; simp [fa, fb]
  have fr : ∀ r c, dF (r + 1) (fd (r + 1) c) + fd r (dF r c) = c := by
    intro r
    refine az ((dF (r + 1)).comp (fd (r + 1)) + (fd r).comp (dF r)) lmI
      fun ⟨⟨⟨p, q⟩, hpq⟩, ⟨x, y⟩⟩ => ?_
    change dF (r + 1) (fd (r + 1) (single (⟨(p, q), hpq⟩, (x, y)) 1)) +
      fd r (dF r (single (⟨(p, q), hpq⟩, (x, y)) 1)) = single (⟨(p, q), hpq⟩, (x, y)) 1
    have fo : ∀ (p' q' : ℕ) (h : p' + q' = r) (y' : A0 2) (z : A0 4 →₀ ℤ), fd r (fa p' q' h y' z) =
          fa (p' + 1) q' (by omega) y' (ar 4 p' z) + (match p', h with
            | 0, _ => (bq 4 z) • fb 0 (q' + 1) (by omega) 1 (ar 2 q' (single y' 1))
            | _ + 1, _ => 0) := by
      intro p' q' h y'; rcases p' with _ | p''
      · exact az ((fd r).comp (fa 0 q' h y')) ((fa 1 q' (by omega) y').comp (ar 4 0) +
            (toSpanSingleton ℤ _ (fb 0 (q' + 1) (by omega) 1 (ar 2 q' (single y' 1)))).comp (bq 4))
          fun u => by simp [fd, fa, bq]
      · intro z; simp only [add_zero]; exact az ((fd r).comp (fa (p'' + 1) q' h y'))
          ((fa (p'' + 2) q' (by omega) y').comp (ar 4 (p'' + 1)))
          (fun u => by simp [fd, fa]) z
    have fq : ∀ (p' q' : ℕ) (h : p' + q' = r) (x' : A0 4) (z : A0 2 →₀ ℤ), fd r (fb p' q' h x' z) =
          fj (p' + 1) q' (by omega) (ar 4 p' (single x' 1)) z + (match p', h with
            | 0, _ => fb 0 (q' + 1) (by omega) 1 (ar 2 q' z)
            | _ + 1, _ => 0) := by
      intro p' q' h x'; rcases p' with _ | p''
      · exact az ((fd r).comp (fb 0 q' h x')) ((lsum ℤ fun y' => toSpanSingleton ℤ _
              (fa 1 q' (by omega) y' (ar 4 0 (single x' 1)))) +
            (fb 0 (q' + 1) (by omega) 1).comp (ar 2 q'))
          fun v => by simp [fd, fb]
      · intro z; simp only [add_zero]
        exact az ((fd r).comp (fb (p'' + 1) q' h x')) (lsum ℤ fun y' => toSpanSingleton ℤ _
            (fa (p'' + 2) q' (by omega) y' (ar 4 (p'' + 1) (single x' 1))))
          (fun v => by simp [fd, fb]) z
    rcases p with _ | p' <;> rcases q with _ | q'
    · omega
    · simp only [fd, dF, lsum_single, toSpanSingleton_apply, one_smul,
        map_add, fc, fe, fq, zero_add, pow_zero, pow_one, neg_one_smul]
      rw [fh 1 q' (by omega)]; have h1 := cAg (fa 0 (q' + 1) hpq y) (c3 4 (single x 1))
      have h2 : fb 0 (q' + 1) hpq 1 (au 2 (q' + 1) (ar 2 (q' + 1) (single y 1))) +
          fb 0 (q' + 1) hpq 1 (ar 2 q' (au 2 q' (single y 1))) =
          single (⟨(0, q' + 1), hpq⟩, (1, y)) 1 := by
        rcases q' with _ | q''
        · simpa [map_add, fb] using cAg (fb 0 1 hpq 1) (br 2 0 (single y 1))
        · simpa [map_add, fb] using cAg (fb 0 (q'' + 2) hpq 1) (br 2 (q'' + 1) (single y 1))
      have hs1 : fa 0 (q' + 1) hpq y (single 1 1) =
          single (⟨(0, q' + 1), hpq⟩, (1, y)) 1 := by simp [fa]
      simp only [map_add, bq, lsum_single, LinearMap.id_apply, hs1] at h1
      calc _ = (fa 0 (q' + 1) hpq y (au 4 0 (ar 4 0 (single x 1))) +
                single (⟨(0, q' + 1), hpq⟩, (1, y)) 1) +
               (fb 0 (q' + 1) hpq 1 (au 2 (q' + 1) (ar 2 (q' + 1) (single y 1))) +
                fb 0 (q' + 1) hpq 1 (ar 2 q' (au 2 q' (single y 1)))) -
               single (⟨(0, q' + 1), hpq⟩, (1, y)) 1 := by abel
        _ = _ := by rw [h1, h2]; simp [fa]
    · rcases p' with _ | p''
      · obtain rfl : r = 0 := by omega
        simp only [fd, dF, lsum_single, toSpanSingleton_apply, one_smul,
          add_zero, smul_zero, fc, fo, ea, zero_smul]
        simpa [map_add, fa] using cAg (fa 1 0 hpq y) (br 4 0 (single x 1))
      · simp only [fd, dF, lsum_single, toSpanSingleton_apply, one_smul,
          add_zero, smul_zero, fc, fo]
        simpa [map_add, fa] using cAg (fa (p'' + 2) 0 hpq y) (br 4 (p'' + 1) (single x 1))
    · simp only [fd, dF, lsum_single, toSpanSingleton_apply, one_smul,
        add_zero, map_add, map_smul, fc, fo, fq]
      rw [fh (p' + 2) q' (by omega), pow_succ (-1 : ℤ) (p' + 1), mul_neg_one, neg_smul]
      have h1 := cAg (fa (p' + 1) (q' + 1) hpq y) (br 4 p' (single x 1))
      have hs1 : fa (p' + 1) (q' + 1) hpq y (single x 1) =
          single (⟨(p' + 1, q' + 1), hpq⟩, (x, y)) 1 := by simp [fa]
      rw [map_add, hs1] at h1; rcases p' with _ | p''
      · dsimp only; rw [ea, zero_smul, add_zero]
        calc _ = fa 1 (q' + 1) hpq y (au 4 1 (ar 4 1 (single x 1))) +
                 fa 1 (q' + 1) hpq y (ar 4 0 (au 4 0 (single x 1))) := by abel
          _ = _ := h1
      · dsimp only; rw [add_zero]
        calc _ = fa (p'' + 2) (q' + 1) hpq y (au 4 (p'' + 2) (ar 4 (p'' + 2) (single x 1))) +
                 fa (p'' + 2) (q' + 1) hpq y
                   (ar 4 (p'' + 1) (au 4 (p'' + 1) (single x 1))) := by abel
          _ = _ := h1
  have fv := cS (G := Q) A7 dF fg ff (fun _ _ _ _ => by simp [ff]) ft
    (fun g => az (fg.comp (ff 0 g)) fg fun _ => by simp [ff, fg]) hdd
    (az (fg.comp (dF 0)) 0 fun ⟨⟨⟨p, q⟩, hpq⟩, ⟨x, y⟩⟩ => by
      rcases p with _ | p' <;> rcases q with _ | q'
      · omega
      · obtain rfl : q' = 0 := by omega
        have hs : dF 0 (single (⟨(0, 1), rfl⟩, (x, y)) 1) =
            single (⟨(0, 0), rfl⟩, (x, y * aZ 2)) 1 - single (⟨(0, 0), rfl⟩, (x, y)) 1 := by
          simp only [dF, au, ↓reduceIte, lsum_single, toSpanSingleton_apply,
            LinearMap.sub_apply, lsingle_apply, one_smul, pow_zero, zero_add, map_sub]
          simp [fb]
        change fg (dF 0 (single (⟨(0, 1), rfl⟩, (x, y)) 1)) = 0; rw [hs, map_sub]; simp [fg]
      · obtain rfl : p' = 0 := by omega
        have hs : dF 0 (single (⟨(1, 0), rfl⟩, (x, y)) 1) =
            single (⟨(0, 0), rfl⟩, (x * aZ 4, y)) 1 - single (⟨(0, 0), rfl⟩, (x, y)) 1 := by
          simp only [dF, au, ↓reduceIte, lsum_single, toSpanSingleton_apply,
            LinearMap.sub_apply, lsingle_apply, one_smul, smul_zero, add_zero, map_sub]
          simp [fa]
        change fg (dF 0 (single (⟨(1, 0), rfl⟩, (x, y)) 1)) = 0; rw [hs, map_sub]; simp [fg]
      · omega)
    ⟨⟨(0, 0), rfl⟩, by simp [fg]⟩
    (fun c hc => ⟨fd 0 c, by have h := fs c; rwa [hc, single_zero, add_zero] at h⟩)
    (fun r c hc => ⟨fd (r + 1) c, by have h := fr r c; rwa [hc, map_zero, add_zero] at h⟩)
  let fi : ∀ r, (A7 r × Q →₀ ℤ) →ₗ[ℤ] (A7 r →₀ ℤ) := fun _ => lmapDomain ℤ ℤ Prod.fst
  let dbar : ∀ r, (A7 (r + 1) →₀ ℤ) →ₗ[ℤ] (A7 r →₀ ℤ) := fun r =>
    lsum ℤ fun i => toSpanSingleton ℤ _ (fi r (dF r (single (i, 1) 1)))
  have fk : ∀ r (p q : ℕ) (hpq : p + q = r + 1), dbar r (single ⟨(p, q), hpq⟩ 1) =
        (match p, hpq with
          | 0, _ => 0
          | p' + 1, _ => if p' % 2 = 0 then 0 else single ⟨(p', q), by omega⟩ 4) +
        ((-1 : ℤ) ^ p) • (match q, hpq with
          | 0, _ => 0
          | q' + 1, _ => if q' % 2 = 0 then 0 else single ⟨(p, q'), by omega⟩ 2) := by
    intro r p q hpq; simp only [dbar, lsum_single, toSpanSingleton_apply, one_smul]
    change fi r (dF r (single (⟨(p, q), hpq⟩, ((1 : A0 4), (1 : A0 2))) 1)) = _; dsimp only [dF]
    rw [lsum_single, toSpanSingleton_apply, one_smul, map_add, map_smul]
    have fC : Fintype.card (A0 4) = 4 := ZMod.card 4
    have fD : Fintype.card (A0 2) = 2 := ZMod.card 2; congr 1
    · rcases p with _ | p'
      · exact map_zero _
      · dsimp only; by_cases h : p' % 2 = 0
        · simp [au, h, fa, fi, map_sub]
        · simp only [au, h, ↓reduceIte, lsum_single, lMA,
            lsingle_apply, map_sum, fa, fi, lmapDomain_apply,
            mapDomain_single, sum_const, card_univ, fC]
          ext i; simp [single_apply]
    · congr 1; rcases q with _ | q'
      · exact map_zero _
      · dsimp only; by_cases h : q' % 2 = 0
        · simp [au, h, fb, fi, map_sub]
        · simp only [au, h, ↓reduceIte, lsum_single, lMA,
            lsingle_apply, map_sum, fb, fi, lmapDomain_apply,
            mapDomain_single, sum_const, card_univ, fD]
          ext i; simp [single_apply]
  have fm : ∀ r (c : A7 (r + 1) →₀ ℤ) (a b : ℕ) (hab : a + b = r), (dbar r c) ⟨(a, b), hab⟩ =
        (if a % 2 = 0 then 0 else 4 * c ⟨(a + 1, b), by omega⟩) +
        (-1 : ℤ) ^ a * (if b % 2 = 0 then 0 else 2 * c ⟨(a, b + 1), by omega⟩) := by
    intro r c a b hab
    induction c using fIL with
    | zero => split_ifs <;> simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]; split_ifs <;> ring
    | single i val =>
      rcases i with ⟨⟨p, q⟩, hpq⟩
      have hv : single (⟨(p, q), hpq⟩ : A7 (r + 1)) val = val • single ⟨(p, q), hpq⟩ 1 := by simp
      rw [hv, map_smul, Finsupp.smul_apply, smul_eq_mul, fk]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have h1 : (match p, hpq with
          | 0, _ => (0 : A7 r →₀ ℤ)
          | p' + 1, _ => if p' % 2 = 0 then 0 else single ⟨(p', q), by omega⟩ 4)
          ⟨(a, b), hab⟩ = if a % 2 = 0 then 0
          else 4 * (single (⟨(p, q), hpq⟩ : A7 (r + 1)) 1) ⟨(a + 1, b), by omega⟩ := by
        rcases p with _ | p'
        · by_cases ha : a % 2 = 0 <;> simp [ha]
        · dsimp only; by_cases fu : p' % 2 = 0
          · by_cases ha : a % 2 = 0
            · simp [fu, ha]
            · have hne : (⟨(p' + 1, q), hpq⟩ : A7 (r + 1)) ≠ ⟨(a + 1, b), by omega⟩ := fun h => by
                have := cAg (fun z : A7 (r + 1) => z.1.1) h; dsimp at this; omega
              simp [fu, ha, hne]
          · by_cases ha : a % 2 = 0
            · have hne : (⟨(p', q), by omega⟩ : A7 r) ≠ ⟨(a, b), hab⟩ := fun h => by
                have := cAg (fun z : A7 r => z.1.1) h; dsimp at this; omega
              simp [fu, ha, hne]
            · by_cases heq : p' = a
              · subst heq; obtain rfl : q = b := by omega
                simp [fu]
              · have hne1 : (⟨(p', q), by omega⟩ : A7 r) ≠ ⟨(a, b), hab⟩ :=
                  fun h => heq (cAg (fun z : A7 r => z.1.1) h)
                have hne2 : (⟨(p' + 1, q), hpq⟩ : A7 (r + 1)) ≠ ⟨(a + 1, b), by omega⟩ :=
                  fun h => heq (Nat.succ.inj (cAg (fun z : A7 (r + 1) => z.1.1) h))
                simp [fu, ha, hne1, hne2]
      have h2 : (-1 : ℤ) ^ p * ((match q, hpq with
          | 0, _ => (0 : A7 r →₀ ℤ)
          | q' + 1, _ => if q' % 2 = 0 then 0 else single ⟨(p, q'), by omega⟩ 2)
          ⟨(a, b), hab⟩) = (-1 : ℤ) ^ a * (if b % 2 = 0 then 0
          else 2 * (single (⟨(p, q), hpq⟩ : A7 (r + 1)) 1) ⟨(a, b + 1), by omega⟩) := by
        rcases q with _ | q'
        · by_cases hb : b % 2 = 0 <;> simp [hb]
        · dsimp only; by_cases hq' : q' % 2 = 0
          · by_cases hb : b % 2 = 0
            · simp [hq', hb]
            · have hne : (⟨(p, q' + 1), hpq⟩ : A7 (r + 1)) ≠ ⟨(a, b + 1), by omega⟩ := fun h => by
                have := cAg (fun z : A7 (r + 1) => z.1.2) h; dsimp at this; omega
              simp [hq', hb, hne]
          · by_cases hb : b % 2 = 0
            · have hne : (⟨(p, q'), by omega⟩ : A7 r) ≠ ⟨(a, b), hab⟩ := fun h => by
                have := cAg (fun z : A7 r => z.1.2) h; dsimp at this; omega
              simp [hq', hb, hne]
            · by_cases heq : q' = b
              · subst heq; obtain rfl : p = a := by omega
                simp [hq']
              · have hne1 : (⟨(p, q'), by omega⟩ : A7 r) ≠ ⟨(a, b), hab⟩ :=
                  fun h => heq (cAg (fun z : A7 r => z.1.2) h)
                have hne2 : (⟨(p, q' + 1), hpq⟩ : A7 (r + 1)) ≠ ⟨(a, b + 1), by omega⟩ :=
                  fun h => heq (Nat.succ.inj (cAg (fun z : A7 (r + 1) => z.1.2) h))
                simp [hq', hb, hne1, hne2]
      refine (cAg (val * ·) (congrArg₂ (· + ·) h1 h2)).trans ?_
      by_cases fF : a % 2 = 0 <;> by_cases hb2 : b % 2 = 0 <;>
        simp only [fF, hb2, ↓reduceIte, single_apply] <;> (try split_ifs) <;> ring
  exact ⟨dbar, fm, fun n => ⟨_, fv n⟩⟩
private lemma eh :
    let Q := A0 4 × A0 2
    (∀ m : ℕ, 0 < m → Nonempty (gHo (a0 ℤ Q) (2 * m) ≃+ (Fin m → ZMod 2))) ∧ (∀ m : ℕ,
      Nonempty (gHo (a0 ℤ Q) (2 * m + 1) ≃+ ZMod 4 × (Fin (m + 1) → ZMod 2))) := by
  obtain ⟨fb, fa, fj⟩ := f6; refine ⟨fun m hm => ?_, fun m => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    obtain ⟨hdd, ⟨eH⟩⟩ := fj (2 * n + 1)
    let cod := (fb (2 * n + 2)).codRestrict (ker (fb (2 * n + 1))) hdd
    let toMod : ker (fb (2 * n + 1)) →+ (Fin (n + 1) → ZMod 2) :=
      { toFun := fun z j => ((z.1 ⟨(2 * j.1 + 1, 2 * (n - j.1) + 1), by omega⟩ : ℤ) : ZMod 2)
        map_zero' := by ext j; simp
        map_add' := fun u v => by ext j; simp }
    have hvan : ∀ w, toMod (cod w) = 0 := fun w => by
      ext j
      change (((fb (2 * n + 2) w) ⟨(2 * j.1 + 1, 2 * (n - j.1) + 1), by omega⟩ : ℤ) : ZMod 2) = 0
      rw [fa]; have h1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * (n - j.1) + 1) % 2 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_ofNat]
      rw [show (4 : ZMod 2) = 0 from rfl, show (2 : ZMod 2) = 0 from rfl]; simp
    let desc := qaL (range cod).toAddSubgroup toMod (by rintro _ ⟨w, rfl⟩; exact hvan w)
    have hbij : fBj desc := by
      refine ⟨?_, fun f => ?_⟩
      · intro l g hq; refine inductionOn₂ l g (fun e d hz => ?_) hq
        apply (sqE (range cod)).mpr; let z := e - d; have hz0 : toMod z = 0 := by
          change toMod (e - d) = 0; rw [map_sub]; exact sub_eq_zero.mpr hz
        have fk : ∀ j : Fin (n + 1),
            ∃ k : ℤ, z.1 ⟨(2 * j.1 + 1, 2 * (n - j.1) + 1), by omega⟩ = 2 * k := fun j => by
          have hj : ((z.1 ⟨(2 * j.1 + 1, 2 * (n - j.1) + 1), by omega⟩ : ℤ) : ZMod 2) = 0 :=
            congrFun hz0 j
          exact (zIC _ 2).mp hj
        choose k hk using fk
        let w : A7 (2 * n + 3) →₀ ℤ := ∑ j : Fin (n + 1),
          single ⟨(2 * j.1 + 1, 2 * (n - j.1) + 2), by omega⟩ (-(k j))
        refine ⟨w, sbE ?_⟩
        ext ⟨⟨p, q⟩, hpq⟩; change (fb (2 * n + 2) w) ⟨(p, q), hpq⟩ = z.1 ⟨(p, q), hpq⟩
        by_cases hp : p % 2 = 0
        · have hq2 : q % 2 = 0 := by omega
          rw [fa, if_pos hp, if_pos hq2, mul_zero, add_zero]; by_cases fI : p = 0
          · have fD : q = 2 * n + 2 := by omega
            have hev := Finsupp.ext_iff.mp z.2 ⟨(0, 2 * n + 1), by omega⟩
            rw [Finsupp.zero_apply, fa] at hev; have fm : (2 * n + 1) % 2 ≠ 0 := by omega
            simp only [Nat.zero_mod, ↓reduceIte, pow_zero, one_mul, fm, zero_add] at hev
            have h0 : z.1 ⟨(0, 2 * n + 2), by omega⟩ = 0 := by linarith
            have hidx : (⟨(p, q), hpq⟩ : A7 (2 * n + 2)) = ⟨(0, 2 * n + 2), by omega⟩ := by
              exact sbE (pEx (by dsimp only; try omega) (by dsimp only; try omega))
            rw [hidx, h0]
          · have hev := Finsupp.ext_iff.mp z.2 ⟨(p - 1, q), by omega⟩
            rw [Finsupp.zero_apply, fa] at hev; have fv : (p - 1) % 2 ≠ 0 := by omega
            simp only [fv, hq2, ↓reduceIte, mul_zero, add_zero] at hev
            have h0 : z.1 ⟨(p - 1 + 1, q), by omega⟩ = 0 := by omega
            have hidx : (⟨(p, q), hpq⟩ : A7 (2 * n + 2)) = ⟨(p - 1 + 1, q), by omega⟩ := by
              exact sbE (pEx (by dsimp only; try omega) (by dsimp only; try omega))
            rw [hidx, h0]
        · have hq2 : q % 2 ≠ 0 := by omega
          let j : Fin (n + 1) := ⟨p / 2, by omega⟩
          have fH : p = 2 * j.1 + 1 := by dsimp [j]; omega
          have fF : q = 2 * (n - j.1) + 1 := by dsimp [j]; omega
          have hidx : (⟨(p, q), hpq⟩ : A7 (2 * n + 2)) =
              ⟨(2 * j.1 + 1, 2 * (n - j.1) + 1), by omega⟩ := by exact sbE (pEx
                (by dsimp only; try omega) (by dsimp only; try omega))
          rw [hidx, hk j, fa, if_neg (by omega), if_neg (by omega)]
          have ft : w ⟨(2 * j.1 + 1 + 1, 2 * (n - j.1) + 1), by omega⟩ = 0 := by
            simp only [w, finsetSum_apply, single_apply]
            refine sum_eq_zero fun i _ => if_neg fun h => by
              have := cAg (fun u : A7 (2 * n + 3) => u.1.1) h; dsimp at this; omega
          have fs : w ⟨(2 * j.1 + 1, 2 * (n - j.1) + 1 + 1), by omega⟩ = -(k j) := by
            simp only [w, finsetSum_apply, single_apply]; rw [fSS j]
            · simp
            · intro i _ hij; refine if_neg fun h => hij (fEx ?_)
              have := cAg (fun u : A7 (2 * n + 3) => u.1.1) h; dsimp at this; omega
            · exact fun h => absurd (mem_univ j) h
          have hsgn : (-1 : ℤ) ^ (2 * j.1 + 1) = -1 := by
            rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
          rw [ft, fs, hsgn]; ring
      · let c : A7 (2 * n + 2) →₀ ℤ := ∑ j : Fin (n + 1),
          single ⟨(2 * j.1 + 1, 2 * (n - j.1) + 1), by omega⟩ ((f j).val : ℤ)
        have hc : c ∈ ker (fb (2 * n + 1)) := by
          rw [mem_ker]; ext ⟨⟨a, b⟩, hab⟩; rw [Finsupp.zero_apply, fa]
          have fe : ∀ u v (huv : u + v = 2 * n + 2), u % 2 = 0 → c ⟨(u, v), huv⟩ = 0 := by
            intro u v huv hu; simp only [c, finsetSum_apply, single_apply]
            exact sum_eq_zero fun j _ => if_neg fun h => by
              have := cAg (fun x : A7 (2 * n + 2) => x.1.1) h; dsimp at this; omega
          by_cases ha : a % 2 = 0
          · have hb : b % 2 ≠ 0 := by omega
            simp [ha, hb, fe a (b + 1) (by omega) ha]
          · have hb : b % 2 = 0 := by omega
            simp [ha, hb, fe (a + 1) b (by omega) (by omega)]
        refine ⟨sqM ⟨c, hc⟩, ?_⟩
        ext j; change ((c ⟨(2 * j.1 + 1, 2 * (n - j.1) + 1), by omega⟩ : ℤ) : ZMod 2) = f j
        have fC : c ⟨(2 * j.1 + 1, 2 * (n - j.1) + 1), by omega⟩ = ((f j).val : ℤ) := by
          simp only [c, finsetSum_apply, single_apply]; rw [fSS j]
          · simp
          · intro i _ hij; refine if_neg fun h => hij (fEx ?_)
            have := cAg (fun x : A7 (2 * n + 2) => x.1.1) h; dsimp at this; omega
          · exact fun h => absurd (mem_univ j) h
        rw [fC, Int.cast_natCast, zNV]
    exact ⟨eH.trans (aOB desc hbij)⟩
  · obtain ⟨hdd, ⟨eH⟩⟩ := fj (2 * m); let cod := (fb (2 * m + 1)).codRestrict (ker (fb (2 * m))) hdd
    let toMod : ker (fb (2 * m)) →+ ZMod 4 × (Fin (m + 1) → ZMod 2) :=
      { toFun := fun z => (((z.1 ⟨(2 * m + 1, 0), by omega⟩ : ℤ) : ZMod 4),
           fun j => ((z.1 ⟨(2 * j.1, 2 * (m - j.1) + 1), by omega⟩ : ℤ) : ZMod 2))
        map_zero' := by ext <;> simp
        map_add' := fun u v => by ext <;> simp }
    have hvan : ∀ w, toMod (cod w) = 0 := fun w => by
      apply pEx
      · change (((fb (2 * m + 1) w) ⟨(2 * m + 1, 0), by omega⟩ : ℤ) : ZMod 4) = 0
        rw [fa, if_neg (by omega), if_pos rfl]
        rw [mul_zero, add_zero, Int.cast_mul]; rw [show ((4 : ℤ) : ZMod 4) = 0 from rfl, zero_mul]
      · ext j
        change (((fb (2 * m + 1) w) ⟨(2 * j.1, 2 * (m - j.1) + 1), by omega⟩ : ℤ) : ZMod 2) = 0
        rw [fa, if_pos (by omega), if_neg (by omega)]
        simp only [zero_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
        rw [show (2 : ZMod 2) = 0 from rfl]; simp
    let desc := qaL (range cod).toAddSubgroup toMod (by rintro _ ⟨w, rfl⟩; exact hvan w)
    have hbij : fBj desc := by
      refine ⟨?_, fun ⟨u4, f2⟩ => ?_⟩
      · intro l g hq; refine inductionOn₂ l g (fun e d hz => ?_) hq
        apply (sqE (range cod)).mpr; let z := e - d
        have hz0 : toMod z = 0 :=
          by change toMod (e - d) = 0; rw [map_sub]; exact sub_eq_zero.mpr hz
        obtain ⟨k4, fw⟩ : ∃ k : ℤ, z.1 ⟨(2 * m + 1, 0), by omega⟩ = 4 * k :=
          (zIC _ 4).mp (cAg Prod.fst hz0)
        have fp : ∀ j : Fin (m + 1),
            ∃ k : ℤ, z.1 ⟨(2 * j.1, 2 * (m - j.1) + 1), by omega⟩ = 2 * k := fun j =>
          (zIC _ 2).mp (congrFun (cAg Prod.snd hz0) j)
        choose k2 hk2 using fp
        let w : A7 (2 * m + 2) →₀ ℤ := single ⟨(2 * m + 2, 0), by omega⟩ k4 +
          ∑ j : Fin (m + 1), single ⟨(2 * j.1, 2 * (m - j.1) + 2), by omega⟩ (k2 j)
        refine ⟨w, sbE ?_⟩
        ext ⟨⟨p, q⟩, hpq⟩; change (fb (2 * m + 1) w) ⟨(p, q), hpq⟩ = z.1 ⟨(p, q), hpq⟩
        have fc : ∀ a : Fin (m + 2), w ⟨(2 * a.1, 2 * (m + 1 - a.1)), by omega⟩ =
              if h : a.1 < m + 1 then k2 ⟨a.1, h⟩ else k4 := by
          intro a; simp only [w, Finsupp.add_apply, finsetSum_apply, single_apply]
          by_cases ha : a.1 < m + 1
          · have fo : (⟨(2 * m + 2, 0), by omega⟩ : A7 (2 * m + 2)) ≠
                ⟨(2 * a.1, 2 * (m + 1 - a.1)), by omega⟩ := fun h => by
              have := cAg (fun x : A7 (2 * m + 2) => x.1.1) h; dsimp at this; omega
            rw [if_neg fo, zero_add, dif_pos ha, fSS ⟨a.1, ha⟩]
            · have heq : (⟨(2 * a.1, 2 * (m - a.1) + 2), by omega⟩ : A7 (2 * m + 2)) =
                  ⟨(2 * a.1, 2 * (m + 1 - a.1)), by omega⟩ := by exact sbE (pEx
                    (by dsimp only; try omega) (by dsimp only; try omega))
              simp [heq]
            · intro j _ fy; refine if_neg fun h => fy (fEx ?_)
              have hj := cAg (fun x : A7 (2 * m + 2) => x.1.1) h
              change 2 * j.1 = 2 * a.1 at hj; dsimp; omega
            · exact fun h => absurd (mem_univ _) h
          · have fJ : a.1 = m + 1 := by omega
            have fq : (⟨(2 * m + 2, 0), by omega⟩ : A7 (2 * m + 2)) =
                ⟨(2 * a.1, 2 * (m + 1 - a.1)), by omega⟩ := by exact sbE (pEx
                  (by dsimp only; try omega) (by dsimp only; try omega))
            rw [if_pos fq, dif_neg ha]
            have fu : (∑ j : Fin (m + 1),
                if (⟨(2 * j.1, 2 * (m - j.1) + 2), by omega⟩ : A7 (2 * m + 2)) =
                  ⟨(2 * a.1, 2 * (m + 1 - a.1)), by omega⟩ then k2 j else 0) = 0 :=
              sum_eq_zero fun j _ => if_neg fun h => by
                have := cAg (fun x : A7 (2 * m + 2) => x.1.1) h; dsimp at this; omega
            rw [fu, add_zero]
        by_cases hp : p % 2 = 0
        · let j : Fin (m + 1) := ⟨p / 2, by omega⟩
          have hidx : (⟨(p, q), hpq⟩ : A7 (2 * m + 1)) =
              ⟨(2 * j.1, 2 * (m - j.1) + 1), by omega⟩ := by ext <;> dsimp [j] <;> omega
          rw [hidx, hk2 j, fa, if_pos (by omega), if_neg (by omega), zero_add]
          have hsgn : (-1 : ℤ) ^ (2 * j.1) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
          have fr := fc ⟨j.1, by omega⟩
          have hidx2 : (⟨(2 * j.1, 2 * (m - j.1) + 1 + 1), by omega⟩ : A7 (2 * m + 2)) =
              ⟨(2 * j.1, 2 * (m + 1 - j.1)), by omega⟩ := by exact sbE (pEx
                (by dsimp only; try omega) (by dsimp only; try omega))
          rw [hsgn, one_mul, hidx2, fr, dif_pos j.2]
        · have hq2 : q % 2 = 0 := by omega
          rw [fa, if_neg hp, if_pos hq2, mul_zero, add_zero]; by_cases fG : q = 0
          · have hidx : (⟨(p, q), hpq⟩ : A7 (2 * m + 1)) = ⟨(2 * m + 1, 0), by omega⟩ := by
              exact sbE (pEx (by dsimp only; try omega) (by dsimp only; try omega))
            have hidx2 : (⟨(p + 1, q), by omega⟩ : A7 (2 * m + 2)) =
                ⟨(2 * (m + 1), 2 * (m + 1 - (m + 1))), by omega⟩ := by exact sbE (pEx
                  (by dsimp only; try omega) (by dsimp only; try omega))
            rw [hidx, fw, hidx2, fc ⟨m + 1, by omega⟩, dif_neg (Nat.lt_irrefl _)]
          · let j : Fin (m + 1) := ⟨p / 2 + 1, by omega⟩
            have hev := Finsupp.ext_iff.mp z.2 ⟨(p, q - 1), by omega⟩
            rw [Finsupp.zero_apply, fa, if_neg hp, if_neg (by omega)] at hev
            have hsgn : (-1 : ℤ) ^ p = -1 := by
              rw [show p = 2 * (p / 2) + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow,
                pow_one, one_mul]
            rw [hsgn] at hev
            have ff : (⟨(p, q - 1 + 1), by omega⟩ : A7 (2 * m + 1)) = ⟨(p, q), hpq⟩ := by
              exact sbE (pEx (by dsimp only; try omega) (by dsimp only; try omega))
            have fg : (⟨(p + 1, q - 1), by omega⟩ : A7 (2 * m + 1)) =
                ⟨(2 * j.1, 2 * (m - j.1) + 1), by omega⟩ := by ext <;> dsimp [j] <;> omega
            rw [ff, fg, hk2 j] at hev; have fl : z.1 ⟨(p, q), hpq⟩ = 4 * k2 j := by linarith
            have hidx2 : (⟨(p + 1, q), by omega⟩ : A7 (2 * m + 2)) =
                ⟨(2 * j.1, 2 * (m + 1 - j.1)), by omega⟩ := by ext <;> dsimp [j] <;> omega
            rw [fl, hidx2, fc ⟨j.1, by omega⟩, dif_pos j.2]
      · let c : A7 (2 * m + 1) →₀ ℤ := single ⟨(2 * m + 1, 0), by omega⟩ (u4.val : ℤ) +
          (∑ j : Fin (m + 1), single ⟨(2 * j.1, 2 * (m - j.1) + 1), by omega⟩ ((f2 j).val : ℤ)) +
          (∑ i : Fin m, single ⟨(2 * i.1 + 1, 2 * (m - i.1)), by omega⟩ (2 * ((f2 i.succ).val : ℤ)))
        have fd : ∀ j : Fin (m + 1),
            c ⟨(2 * j.1, 2 * (m - j.1) + 1), by omega⟩ = ((f2 j).val : ℤ) := by
          intro j; simp only [c, Finsupp.add_apply, finsetSum_apply, single_apply]
          have h1 : (⟨(2 * m + 1, 0), by omega⟩ : A7 (2 * m + 1)) ≠
              ⟨(2 * j.1, 2 * (m - j.1) + 1), by omega⟩ := fun h => by
            have := cAg (fun x : A7 (2 * m + 1) => x.1.1) h; dsimp at this; omega
          have h3 : (∑ i : Fin m, if (⟨(2 * i.1 + 1, 2 * (m - i.1)), by omega⟩ : A7 (2 * m + 1)) =
                ⟨(2 * j.1, 2 * (m - j.1) + 1), by omega⟩
              then (2 * ((f2 i.succ).val : ℤ)) else 0) = 0 :=
            sum_eq_zero fun i _ => if_neg fun h => by
              have := cAg (fun x : A7 (2 * m + 1) => x.1.1) h; dsimp at this; omega
          rw [if_neg h1, zero_add, h3, add_zero, fSS j]
          · simp
          · intro j' _ fx; refine if_neg fun h => fx (fEx ?_)
            have := cAg (fun x : A7 (2 * m + 1) => x.1.1) h; dsimp at this; omega
          · exact fun h => absurd (mem_univ j) h
        have fh : c ⟨(2 * m + 1, 0), by omega⟩ = (u4.val : ℤ) := by
          simp only [c, Finsupp.add_apply, finsetSum_apply, single_apply, ↓reduceIte]
          have h2 : (∑ j : Fin (m + 1),
              if (⟨(2 * j.1, 2 * (m - j.1) + 1), by omega⟩ : A7 (2 * m + 1)) =
                ⟨(2 * m + 1, 0), by omega⟩ then ((f2 j).val : ℤ) else 0) = 0 :=
            sum_eq_zero fun j _ => if_neg fun h => by
              have := cAg (fun x : A7 (2 * m + 1) => x.1.1) h; dsimp at this; omega
          have h3 : (∑ i : Fin m, if (⟨(2 * i.1 + 1, 2 * (m - i.1)), by omega⟩ : A7 (2 * m + 1)) =
                ⟨(2 * m + 1, 0), by omega⟩ then (2 * ((f2 i.succ).val : ℤ)) else 0) = 0 :=
            sum_eq_zero fun i _ => if_neg fun h => by
              have := cAg (fun x : A7 (2 * m + 1) => x.1.1) h; dsimp at this; omega
          rw [h2, h3, add_zero, add_zero]
        have fi : ∀ i : Fin m,
            c ⟨(2 * i.1 + 1, 2 * (m - i.1)), by omega⟩ = 2 * ((f2 i.succ).val : ℤ) := by
          intro i; simp only [c, Finsupp.add_apply, finsetSum_apply, single_apply]
          have h1 : (⟨(2 * m + 1, 0), by omega⟩ : A7 (2 * m + 1)) ≠
              ⟨(2 * i.1 + 1, 2 * (m - i.1)), by omega⟩ := fun h => by
            have := cAg (fun x : A7 (2 * m + 1) => x.1.1) h; dsimp at this; omega
          have h2 : (∑ j : Fin (m + 1),
              if (⟨(2 * j.1, 2 * (m - j.1) + 1), by omega⟩ : A7 (2 * m + 1)) =
                ⟨(2 * i.1 + 1, 2 * (m - i.1)), by omega⟩ then ((f2 j).val : ℤ) else 0) = 0 :=
            sum_eq_zero fun j _ => if_neg fun h => by
              have := cAg (fun x : A7 (2 * m + 1) => x.1.1) h; dsimp at this; omega
          rw [if_neg h1, h2, add_zero, zero_add, fSS i]
          · simp
          · intro i' _ fz; refine if_neg fun h => fz (fEx ?_)
            have := cAg (fun x : A7 (2 * m + 1) => x.1.1) h; dsimp at this; omega
          · exact fun h => absurd (mem_univ i) h
        have hc : c ∈ ker (fb (2 * m)) := by
          rw [mem_ker]; ext ⟨⟨a, b⟩, hab⟩; rw [Finsupp.zero_apply, fa]; by_cases ha : a % 2 = 0
          · have hb : b % 2 = 0 := by omega
            simp [ha, hb]
          · have hb : b % 2 ≠ 0 := by omega
            let i : Fin m := ⟨a / 2, by omega⟩
            have hsgn : (-1 : ℤ) ^ a = -1 := by
              rw [show a = 2 * i.1 + 1 by dsimp [i]; omega, pow_add, pow_mul, neg_one_sq,
                one_pow, pow_one, one_mul]
            have fB : (⟨(a + 1, b), by omega⟩ : A7 (2 * m + 1)) =
                ⟨(2 * i.succ.1, 2 * (m - i.succ.1) + 1), by simp; omega⟩ := by
              ext <;> simp [i] <;> omega
            have fA : (⟨(a, b + 1), by omega⟩ : A7 (2 * m + 1)) =
                ⟨(2 * i.1 + 1, 2 * (m - i.1)), by omega⟩ := by ext <;> dsimp [i] <;> omega
            simp only [ha, hb, ↓reduceIte, hsgn, fB, fA, fd, fi]; ring
        refine ⟨sqM ⟨c, hc⟩, pEx ?_ (funext fun j => ?_)⟩
        · change ((c ⟨(2 * m + 1, 0), by omega⟩ : ℤ) : ZMod 4) = u4
          rw [fh, Int.cast_natCast, zNV]
        · change ((c ⟨(2 * j.1, 2 * (m - j.1) + 1), by omega⟩ : ℤ) : ZMod 2) = f2 j
          rw [fd, Int.cast_natCast, zNV]
    exact ⟨eH.trans (aOB desc hbij)⟩
private def al : MulAut (A0 3) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv x := inv_inv x; right_inv x := inv_inv x
  map_mul' x y := by rw [mul_inv_rev, mul_comm]
private noncomputable def d6 {M : Type} [AddCommGroup M]
    (act : A0 3 → M →ₗ[ℤ] M) (v : M) : (A0 3 →₀ ℤ) →ₗ[ℤ] M :=
  lsum ℤ fun g => toSpanSingleton ℤ M (act g v)
private lemma dT {M : Type} [AddCommGroup M]
    (act : A0 3 → M →ₗ[ℤ] M) (v : M) :
    d6 act v (single 1 1) = act 1 v := by
  simp [d6]
private noncomputable def eF
    (fa : ∀ r, A0 3 → A3 ℤ (A0 3) r →ₗ[ℤ] A3 ℤ (A0 3) r) :
    ∀ r : ℕ, (A0 3 →₀ ℤ) →ₗ[ℤ] A3 ℤ (A0 3) r
  | 0 => d6 (fa 0) (single (fun _ => 1) 1)
  | r + 1 => d6 (fa (r + 1)) (d4 ℤ (A0 3) r (eF fa r (au 3 r (single 1 1))))
private noncomputable def eI
    (fb : ∀ r, A0 3 → A3 ℤ (A0 3) r →ₗ[ℤ] A3 ℤ (A0 3) r)
    (fa : ∀ r, A3 ℤ (A0 3) r →ₗ[ℤ] A3 ℤ (A0 3) r)
    (L : ∀ _ : ℕ, (A0 3 →₀ ℤ) →ₗ[ℤ] (A0 3 →₀ ℤ))
    (a : ∀ r, (A0 3 →₀ ℤ) →ₗ[ℤ] A3 ℤ (A0 3) r) :
    ∀ r : ℕ, (A0 3 →₀ ℤ) →ₗ[ℤ] A3 ℤ (A0 3) (r + 1)
  | 0 => d6 (fun g => fb 1 (al g))
      (d4 ℤ (A0 3) 0 (fa 0 (a 0 (single 1 1)) - a 0 (L 0 (single 1 1))))
  | r + 1 => d6 (fun g => fb (r + 2) (al g))
      (d4 ℤ (A0 3) (r + 1) (fa (r + 1) (a (r + 1) (single 1 1)) -
        a (r + 1) (L (r + 1) (single 1 1)) - eI fb fa L a r (au 3 r (single 1 1))))
private lemma eJ
    (fb : ∀ r, A0 3 → A3 ℤ (A0 3) r →ₗ[ℤ] A3 ℤ (A0 3) r)
    (h1 : ∀ r c, fb r 1 c = c)
    (fa : ∀ r, A3 ℤ (A0 3) r →ₗ[ℤ] A3 ℤ (A0 3) r)
    (L : ∀ _ : ℕ, (A0 3 →₀ ℤ) →ₗ[ℤ] (A0 3 →₀ ℤ))
    (a : ∀ r, (A0 3 →₀ ℤ) →ₗ[ℤ] A3 ℤ (A0 3) r) (r : ℕ) :
    eI fb fa L a (r + 1) (single 1 1) = d4 ℤ (A0 3) (r + 1) (fa (r + 1) (a (r + 1) (single 1 1)) -
        a (r + 1) (L (r + 1) (single 1 1)) - eI fb fa L a r (au 3 r (single 1 1))) := by
  dsimp only [eI]; rw [dT, map_one, h1]
private lemma f4
    (fb : ∀ r, A0 3 → A3 ℤ (A0 3) r →ₗ[ℤ] A3 ℤ (A0 3) r)
    (fa : ∀ r, A3 ℤ (A0 3) r →ₗ[ℤ] A3 ℤ (A0 3) r)
    (L : ∀ _ : ℕ, (A0 3 →₀ ℤ) →ₗ[ℤ] (A0 3 →₀ ℤ))
    (a : ∀ r, (A0 3 →₀ ℤ) →ₗ[ℤ] A3 ℤ (A0 3) r)
    (H : ∀ r, (A0 3 →₀ ℤ) →ₗ[ℤ] A3 ℤ (A0 3) (r + 1))
    (fe : ∀ r g c, aG ℤ (A0 3) r (fb (r + 1) g c) = fb r g (aG ℤ (A0 3) r c))
    (fd : ∀ r g c, fa r (fb r g c) = fb r (al g) (fa r c))
    (ff : ∀ r c, aG ℤ (A0 3) r (fa (r + 1) c) = fa r (aG ℤ (A0 3) r c))
    (fg : ∀ r g c, L r (aq 3 g c) = aq 3 (al g) (L r c))
    (fi : ∀ r c, au 3 r (L (r + 1) c) = L r (au 3 r c))
    (d : ∀ r g c, a r (aq 3 g c) = fb r g (a r c))
    (b : ∀ r c, aG ℤ (A0 3) r (a (r + 1) c) = a r (au 3 r c))
    (fc : ∀ r g c, H r (aq 3 g c) = fb (r + 1) (al g) (H r c))
    (fj : ∀ c, aG ℤ (A0 3) 0 (H 0 c) = fa 0 (a 0 c) - a 0 (L 0 c))
    (fh : ∀ r, H (r + 1) (single 1 1) = d4 ℤ (A0 3) (r + 1) (fa (r + 1) (a (r + 1) (single 1 1)) -
        a (r + 1) (L (r + 1) (single 1 1)) - H r (au 3 r (single 1 1)))) :
    ∀ r c, aG ℤ (A0 3) (r + 1) (H (r + 1) c) + H r (au 3 r c) =
      fa (r + 1) (a (r + 1) c) - a (r + 1) (L (r + 1) c) := by
  have : NeZero 3 := ⟨by omega⟩
  have hps : ∀ x : A0 3, single x (1 : ℤ) = aq 3 x (single 1 1) := fun x => by simp [aq]
  have hd : ∀ r, aG ℤ (A0 3) r (fa (r + 1) (a (r + 1) (single 1 1)) -
      a (r + 1) (L (r + 1) (single 1 1)) - H r (au 3 r (single 1 1))) = 0 →
      ∀ c, aG ℤ (A0 3) (r + 1) (H (r + 1) c) + H r (au 3 r c) =
        fa (r + 1) (a (r + 1) c) - a (r + 1) (L (r + 1) c) := fun r hdr =>
    congr_fun ((lhom_ext' fun x => ext_ring <| by
      change aG ℤ (A0 3) (r + 1) (H (r + 1) (single x 1)) + H r (au 3 r (single x 1)) =
        fa (r + 1) (a (r + 1) (single x 1)) - a (r + 1) (L (r + 1) (single x 1))
      rw [hps x, fc (r + 1), fe, bN, fc r, fg, d (r + 1),
        d (r + 1), fd, ← map_add, ← map_sub]; congr 1
      have h := c8 r (fa (r + 1) (a (r + 1) (single 1 1)) -
        a (r + 1) (L (r + 1) (single 1 1)) - H r (au 3 r (single 1 1)))
      rw [hdr, map_zero, add_zero] at h; rw [fh r, h]; abel) :
      (aG ℤ (A0 3) (r + 1)).comp (H (r + 1)) + (H r).comp (au 3 r) =
        (fa (r + 1)).comp (a (r + 1)) - (a (r + 1)).comp (L (r + 1)))
  intro r; induction r with
  | zero => exact hd 0 (by rw [map_sub, map_sub, ff, b, b, fi, fj, sub_self])
  | succ r ih =>
    refine hd (r + 1) ?_
    have hi := ih (au 3 (r + 1) (single 1 1)); rw [cw, map_zero, add_zero] at hi
    rw [map_sub, map_sub, ff, b, b, fi, hi, sub_self]
private noncomputable def c3K
    (fa : ∀ r, A0 3 → A3 ℤ (A0 3) r →ₗ[ℤ] A3 ℤ (A0 3) r)
    (a : ∀ r, (A0 3 →₀ ℤ) →ₗ[ℤ] A3 ℤ (A0 3) r)
    (b : ∀ r, A3 ℤ (A0 3) r →ₗ[ℤ] (A0 3 →₀ ℤ)) :
    ∀ r : ℕ, A3 ℤ (A0 3) r →ₗ[ℤ] A3 ℤ (A0 3) (r + 1)
  | 0 => 0
  | r + 1 => lsum ℤ fun v => toSpanSingleton ℤ _ (fa (r + 2) (v 0) (d4 ℤ (A0 3) (r + 1)
        (a (r + 1) (b (r + 1) (single (fun i => (v 0)⁻¹ * v i) 1)) -
          single (fun i => (v 0)⁻¹ * v i) 1 -
          c3K fa a b r (aG ℤ (A0 3) r (single (fun i => (v 0)⁻¹ * v i) 1)))))
private lemma f7
    (fa : ∀ r, A0 3 → A3 ℤ (A0 3) r →ₗ[ℤ] A3 ℤ (A0 3) r)
    (b : ∀ r, (A0 3 →₀ ℤ) →ₗ[ℤ] A3 ℤ (A0 3) r)
    (e : ∀ r, A3 ℤ (A0 3) r →ₗ[ℤ] (A0 3 →₀ ℤ))
    (K : ∀ r, A3 ℤ (A0 3) r →ₗ[ℤ] A3 ℤ (A0 3) (r + 1))
    (fe : ∀ r g (u : Fin (r + 1) → A0 3), fa r g (single u 1) = single (fun i => g * u i) 1)
    (fd : ∀ r g c, aG ℤ (A0 3) r (fa (r + 1) g c) = fa r g (aG ℤ (A0 3) r c))
    (j : ∀ r g c, b r (aq 3 g c) = fa r g (b r c))
    (f : ∀ r c, aG ℤ (A0 3) r (b (r + 1) c) = b r (au 3 r c))
    (l : ∀ r g c, e r (fa r g c) = aq 3 g (e r c))
    (k : ∀ r c, au 3 r (e (r + 1) c) = e r (aG ℤ (A0 3) r c))
    (fh : K 0 = 0)
    (fc : ∀ c, aG ℤ (A0 3) 0 (b 1 (e 1 c) - c) = 0)
    (fg : ∀ r g c, K r (fa r g c) = fa (r + 1) g (K r c))
    (ff : ∀ r (v : Fin (r + 2) → A0 3), K (r + 1) (single v 1) =
      fa (r + 2) (v 0) (d4 ℤ (A0 3) (r + 1)
        (b (r + 1) (e (r + 1) (single (fun i => (v 0)⁻¹ * v i) 1)) -
          single (fun i => (v 0)⁻¹ * v i) 1 -
          K r (aG ℤ (A0 3) r (single (fun i => (v 0)⁻¹ * v i) 1))))) :
    ∀ r c, aG ℤ (A0 3) (r + 1) (K (r + 1) c) + K r (aG ℤ (A0 3) r c) =
      b (r + 1) (e (r + 1) c) - c := by
  have fb : ∀ r, (∀ u, aG ℤ (A0 3) r (b (r + 1) (e (r + 1) u) - u - K r (aG ℤ (A0 3) r u)) = 0) →
      ∀ c, aG ℤ (A0 3) (r + 1) (K (r + 1) c) + K r (aG ℤ (A0 3) r c) =
        b (r + 1) (e (r + 1) c) - c := fun r hdr =>
    congr_fun ((lhom_ext' fun v => ext_ring <| by
      dsimp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.id_apply, lsingle_apply]
      let w : Fin (r + 2) → A0 3 := fun i => (v 0)⁻¹ * v i
      have hv : single v (1 : ℤ) = fa (r + 1) (v 0) (single w 1) := by
        rw [fe]; congr 1; funext i; exact (mul_inv_cancel_left (v 0) (v i)).symm
      have h := c8 r (b (r + 1) (e (r + 1) (single w 1)) - single w 1 -
          K r (aG ℤ (A0 3) r (single w 1)))
      rw [hdr (single w 1), map_zero, add_zero] at h
      rw [ff r v, fd, h, hv, fd, fg, l, j, map_sub, map_sub]; abel) :
      (aG ℤ (A0 3) (r + 1)).comp (K (r + 1)) + (K r).comp (aG ℤ (A0 3) r) =
        (b (r + 1)).comp (e (r + 1)) - lmI)
  intro r; induction r with
  | zero => exact fb 0 fun u => by simp only [fh, LinearMap.zero_apply, sub_zero]; exact fc u
  | succ r ih =>
    refine fb (r + 1) fun u => ?_
    have hi := ih (aG ℤ (A0 3) (r + 1) u); rw [dC, map_zero, add_zero] at hi
    rw [map_sub, map_sub, f, k, hi, sub_self]
private lemma ei (j : ℕ) :
    ∀ u : gHo (a0 ℤ (A0 3)) (2 * j + 1), gHm (A := a0 ℤ (A0 3)) (B := a0 ℤ (A0 3))
        al.toMonoidHom (𝟙 _) (2 * j + 1) u = ((2 : ℤ) ^ (j + 1)) • u := by
  have : NeZero (3 : ℕ) := ⟨by norm_num⟩; let G := A0 3
  let fa : ∀ r, G → A3 ℤ G r →ₗ[ℤ] A3 ℤ G r := fun _ g => lmapDomain ℤ ℤ fun u i => g * u i
  have fd : ∀ r g c, aG ℤ G r (fa (r + 1) g c) = fa r g (aG ℤ G r c) := fun r g =>
    congr_fun ((lhom_ext' fun u => ext_ring (by
      simp [fa, cb, map_sum]; rfl)) :
      (aG ℤ G r).comp (fa (r + 1) g) = (fa r g).comp (aG ℤ G r))
  have fe : ∀ r o n c, fa r (o * n) c = fa r o (fa r n c) := fun r o n =>
    congr_fun ((lhom_ext' fun u => ext_ring
      (by simp [fa, mul_assoc])) : fa r (o * n) = (fa r o).comp (fa r n))
  have fh : ∀ r c, fa r 1 c = c := fun r =>
    congr_fun ((lhom_ext' fun u => ext_ring (by simp [fa])) : fa r 1 = lmI)
  have fp : ∀ o n c, aq 3 (o * n) c = aq 3 o (aq 3 n c) := fun o n =>
    congr_fun ((lhom_ext' fun x => ext_ring
      (by simp [aq, mul_assoc])) : aq 3 (o * n) = (aq 3 o).comp (aq 3 n))
  have ff : ∀ x : G, single x (1 : ℤ) = aq 3 x (single 1 1) := fun x => by simp [aq]
  let fg : ∀ {M : Type} [AddCommGroup M], (G → M →ₗ[ℤ] M) → M → (G →₀ ℤ) →ₗ[ℤ] M :=
    fun act v => lsum ℤ fun g => toSpanSingleton ℤ _ (act g v)
  let L : ∀ r : ℕ, (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ) := fun r => fg (fun g => aq 3 (al g))
      (((2 : ℤ) ^ (r / 2)) • if r % 2 = 0 then single 1 1 else single 1 1 + single (aZ 3) 1)
  have fj : ∀ r g c, L r (aq 3 g c) = aq 3 (al g) (L r c) := fun r g =>
    az ((L r).comp (aq 3 g)) ((aq 3 (al g)).comp (L r)) fun x => by
      change L r (aq 3 g (single x 1)) = aq 3 (al g) (L r (single x 1))
      simp only [L, fg, aq, lmapDomain_apply, mapDomain_single,
        lsum_single, toSpanSingleton_apply, one_smul, map_mul]
      exact fp (al g) (al x) _
  have fG : (aZ 3)⁻¹ = aZ 3 * aZ 3 := mtI (by change -(1 : ZMod 3) = 1 + 1; rfl)
  have fz : ∀ r c, au 3 r (L (r + 1) c) = L r (au 3 r c) := fun r =>
    az ((au 3 r).comp (L (r + 1))) ((L r).comp (au 3 r)) fun x => by
      change au 3 r (L (r + 1) (single x 1)) = L r (au 3 r (single x 1))
      rw [ff x, fj, bN, bN, fj]; congr 1; by_cases hr : r % 2 = 0
      · have hr1 : (r + 1) % 2 ≠ 0 := by omega
        have hd : (r + 1) / 2 = r / 2 := by omega
        have hd0 : au 3 r (single 1 1) = single (aZ 3) 1 - single 1 1 := by simp [au, hr]
        have hL1 : L (r + 1) (single 1 1) =
            ((2 : ℤ) ^ (r / 2)) • (single 1 1 + single (aZ 3) 1) := by
          simp [L, fg, hr1, hd, aq, mapDomain_add, smul_add]
        rw [hd0, hL1, map_smul, map_add, map_sub]
        simp only [au, hr, ↓reduceIte, L, fg, lsum_single,
          toSpanSingleton_apply, LinearMap.sub_apply, lsingle_apply, one_smul,
          map_one, map_smul, aq, lmapDomain_apply, mapDomain_single, one_mul, mul_one]
        have fK : al (aZ 3) = aZ 3 * aZ 3 := fG
        have fJ : aZ 3 * aZ 3 * aZ 3 = 1 := by rw [← fG, inv_mul_cancel]
        rw [fK, smul_add, smul_sub, smul_sub]; abel
      · have hr1 : (r + 1) % 2 = 0 := by omega
        have hd : (r + 1) / 2 = r / 2 + 1 := by omega
        have hd0 : au 3 r (single 1 1) = ∑ d : G, single d 1 := by simp [au, hr]; rfl
        have hL1 : L (r + 1) (single 1 1) = ((2 : ℤ) ^ (r / 2 + 1)) • single 1 1 :=
          by simp [L, fg, hr1, hd, aq]
        have fr : ∀ d : G, L r (single d 1) = ((2 : ℤ) ^ (r / 2)) • (single (al d) 1 +
              single (al d * aZ 3) 1) := fun d => by
          simp [L, fg, hr, aq, mapDomain_add, smul_add]
        have ft : au 3 r (single 1 1) = ∑ d : G, single d 1 := hd0
        rw [hd0, hL1, map_smul, ft, map_sum, fSC rfl fun d _ => fr d, ← smul_sum, sum_add_distrib,
          smul_add, pow_succ, mul_two, add_smul]
        refine congrArg₂ (· + ·) (cAg ((2 : ℤ) ^ (r / 2) • ·) ?_) (cAg ((2 : ℤ) ^ (r / 2) • ·) ?_)
        · exact (fSE (Equiv.inv G) _ _ fun _ => rfl).symm
        · exact (fSE ((Equiv.inv G).trans (Equiv.mulRight (aZ 3))) _ _ fun _ => rfl).symm
  let b := eF fa
  have e : ∀ r g c, b r (aq 3 g c) = fa r g (b r c) := fun r g =>
    az ((b r).comp (aq 3 g)) ((fa r g).comp (b r)) fun x => by
      cases r with
      | zero =>
        change b 0 (aq 3 g (single x 1)) = fa 0 g (b 0 (single x 1)); simp [b, eF, d6, aq, fe]
      | succ m =>
        change b (m + 1) (aq 3 g (single x 1)) = fa (m + 1) g (b (m + 1) (single x 1))
        simp [b, eF, d6, aq, fe]
  have fU : ∀ r c, aG ℤ G r (b (r + 1) c) = b r (au 3 r c) := by
    intro r; induction r with
    | zero =>
      refine az ((aG ℤ G 0).comp (b 1)) ((b 0).comp (au 3 0)) fun x => ?_
      change aG ℤ G 0 (b 1 (single x 1)) = b 0 (au 3 0 (single x 1))
      rw [ff x, e, fd, bN, e]; congr 1; have h := cR (b 0 (au 3 0 (single 1 1)))
      have ha : bE ℤ G (b 0 (au 3 0 (single 1 1))) = 0 := by
        have hd0 : au 3 0 (single 1 1) = single (aZ 3) 1 - single 1 1 := by simp [au]
        rw [hd0, map_sub, map_sub]; simp [b, eF, d6, fa, bE]
      rw [ha, single_zero, add_zero] at h
      have hs1 : b 1 (single 1 1) = d4 ℤ G 0 (b 0 (au 3 0 (single 1 1))) :=
        (dT (fa 1) _).trans (fh 1 _)
      rw [hs1, h]
    | succ r ih =>
      refine az ((aG ℤ G (r + 1)).comp (b (r + 2))) ((b (r + 1)).comp (au 3 (r + 1))) fun x => ?_
      change aG ℤ G (r + 1) (b (r + 2) (single x 1)) = b (r + 1) (au 3 (r + 1) (single x 1))
      rw [ff x, e (r + 2), fd, bN, e (r + 1)]; congr 1
      have h := c8 r (b (r + 1) (au 3 (r + 1) (single 1 1)))
      rw [ih, cw, map_zero, map_zero, add_zero] at h
      have hs1 : b (r + 2) (single 1 1) = d4 ℤ G (r + 1) (b (r + 1) (au 3 (r + 1) (single 1 1))) :=
        (dT (fa (r + 2)) _).trans (fh (r + 2) _)
      rw [hs1, h]
  let fc : ∀ r, A3 ℤ G r →ₗ[ℤ] A3 ℤ G r := fun _ => lmapDomain ℤ ℤ (al ∘ ·)
  have fo : ∀ r g c, fc r (fa r g c) = fa r (al g) (fc r c) := fun r g =>
    az ((fc r).comp (fa r g)) ((fa r (al g)).comp (fc r)) fun v => by
      simp only [LinearMap.comp_apply, fc, fa, lmapDomain_apply, mapDomain_single]
      congr 1; ext i; exact map_mul al g (v i)
  have fu : ∀ r c, aG ℤ G r (fc (r + 1) c) = fc r (aG ℤ G r c) := fun r =>
    az ((aG ℤ G r).comp (fc (r + 1))) ((fc r).comp (aG ℤ G r)) fun v => by
      simp only [LinearMap.comp_apply, fc, cb, map_sum, map_smul,
        lmapDomain_apply, mapDomain_single]; rfl
  let H := eI fa fc L b
  have fk : ∀ r g c, H r (aq 3 g c) = fa (r + 1) (al g) (H r c) := fun r g =>
    az ((H r).comp (aq 3 g)) ((fa (r + 1) (al g)).comp (H r)) fun x => by
      cases r with
      | zero =>
        change H 0 (aq 3 g (single x 1)) = fa 1 (al g) (H 0 (single x 1))
        simp [H, eI, d6, aq, map_mul, fe]
      | succ m =>
        change H (m + 1) (aq 3 g (single x 1)) = fa (m + 2) (al g) (H (m + 1) (single x 1))
        simp [H, eI, d6, aq, map_mul, fe]
  have fD : ∀ c, aG ℤ G 0 (H 0 c) = fc 0 (b 0 c) - b 0 (L 0 c) :=
    az ((aG ℤ G 0).comp (H 0)) ((fc 0).comp (b 0) - (b 0).comp (L 0)) (fun x => by
      change aG ℤ G 0 (H 0 (single x 1)) = fc 0 (b 0 (single x 1)) - b 0 (L 0 (single x 1))
      rw [ff x, fk 0, fd, fj, e 0, e 0, fo, ← map_sub]; congr 1
      have h := cR (fc 0 (b 0 (single 1 1)) - b 0 (L 0 (single 1 1)))
      have ha : bE ℤ G (fc 0 (b 0 (single 1 1)) - b 0 (L 0 (single 1 1))) = 0 := by
        rw [map_sub]; simp [b, eF, d6, L, fg, aq, fc, fa, bE]
      rw [ha, single_zero, add_zero] at h
      have hs1 : H 0 (single 1 1) = d4 ℤ G 0 (fc 0 (b 0 (single 1 1)) - b 0 (L 0 (single 1 1))) :=
        ((dT (fun g => fa 1 (al g)) _).trans (cAg (fun u => fa 1 u _) (map_one al))).trans (fh 1 _)
      rw [hs1, h])
  have fC : ∀ r c, aG ℤ G (r + 1) (H (r + 1) c) + H r (au 3 r c) =
      fc (r + 1) (b (r + 1) c) - b (r + 1) (L (r + 1) c) := f4 fa fc L b H fd fo fu fj fz e fU
      fk fD (eJ fa fh fc L b)
  let p : ∀ r : ℕ, A3 ℤ G r →ₗ[ℤ] (G →₀ ℤ) := Nat.rec (lsum ℤ fun v => lsingle (v 0)) fun r g1 =>
      lsum ℤ fun v =>
        toSpanSingleton ℤ _ (aq 3 (v 0) (ar 3 r (g1 (aG ℤ G r (single (fun i =>
          (v 0)⁻¹ * v i) 1)))))
  have y : ∀ r g c, p r (fa r g c) = aq 3 g (p r c) := fun r g =>
    congr_fun ((lhom_ext' fun v => ext_ring (by
      dsimp only [LinearMap.comp_apply]
      cases r with
      | zero => simp [p, fa, aq]
      | succ r =>
        have hm : (fun i => (g * v 0)⁻¹ * (g * v i)) = fun i => (v 0)⁻¹ * v i := funext fun i => by
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        simp [p, fa, hm, fp])) : (p r).comp (fa r g) = (aq 3 g).comp (p r))
  have fV : ∀ r c, au 3 r (p (r + 1) c) = p r (aG ℤ G r c) := by
    intro r; induction r with
    | zero =>
      refine az ((au 3 0).comp (p 1)) ((p 0).comp (aG ℤ G 0)) fun v => ?_
      let w : Fin 2 → G := fun i => (v 0)⁻¹ * v i
      have hv : single v (1 : ℤ) = fa 1 (v 0) (single w 1) := by
        simp only [fa, lmapDomain_apply, mapDomain_single]
        congr 1; funext i; exact (mul_inv_cancel_left (v 0) (v i)).symm
      dsimp only [LinearMap.comp_apply]
      have fZ : p 1 (single v 1) =
          aq 3 (v 0) (ar 3 0 (p 0 (aG ℤ G 0 (single w 1)))) := by simp [p, w]
      rw [fZ]; rw [bN, hv, fd, y]; congr 1; have ha : bq 3 (p 0 (aG ℤ G 0 (single w 1))) = 0 := by
        have heq : (bq 3).comp (p 0) = bE ℤ G := lhom_ext' fun u => ext_ring (by simp [p, bq, bE])
        exact (congr_fun heq _).trans (e4 ℤ G _)
      simpa [ha] using c3 3 (p 0 (aG ℤ G 0 (single w 1)))
    | succ r ih =>
      refine az ((au 3 (r + 1)).comp (p (r + 2))) ((p (r + 1)).comp (aG ℤ G (r + 1))) fun v => ?_
      let w : Fin (r + 3) → G := fun i => (v 0)⁻¹ * v i
      have hv : single v (1 : ℤ) = fa (r + 2) (v 0) (single w 1) := by
        simp only [fa, lmapDomain_apply, mapDomain_single]
        congr 1; funext i; exact (mul_inv_cancel_left (v 0) (v i)).symm
      dsimp only [LinearMap.comp_apply]
      have fY : p (r + 2) (single v 1) = aq 3 (v 0)
          (ar 3 (r + 1) (p (r + 1) (aG ℤ G (r + 1) (single w 1)))) := by simp [p, w]
      rw [fY, bN, hv, fd, y (r + 1)]; congr 1
      have h := br 3 r (p (r + 1) (aG ℤ G (r + 1) (single w 1)))
      rwa [ih, dC, map_zero, map_zero, add_zero] at h
  let K := c3K fa b p
  have fA : ∀ r (v : Fin (r + 2) → G), K (r + 1) (single v 1) = fa (r + 2) (v 0) (d4 ℤ G (r + 1)
        (b (r + 1) (p (r + 1) (single (fun i => (v 0)⁻¹ * v i) 1)) -
          single (fun i => (v 0)⁻¹ * v i) 1 -
          K r (aG ℤ G r (single (fun i => (v 0)⁻¹ * v i) 1)))) := fun r v => by
      dsimp only [K, c3K]; simp only [lsum_single, toSpanSingleton_apply, one_smul]; rfl
  have fH : ∀ r g c, K r (fa r g c) = fa (r + 1) g (K r c) := fun r g => by
    cases r with
    | zero => exact fun _ => rfl
    | succ r =>
      refine az ((K (r + 1)).comp (fa (r + 1) g)) ((fa (r + 2) g).comp (K (r + 1))) fun v => ?_
      have hm : (fun i => (g * v 0)⁻¹ * (g * v i)) = fun i => (v 0)⁻¹ * v i := funext fun i => by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      dsimp only [LinearMap.comp_apply]
      have ha : fa (r + 1) g (single v 1) = single (fun i => g * v i) 1 := by simp [fa]
      rw [ha, fA, fA, hm, fe]
  have fB : ∀ r c, aG ℤ G (r + 1) (K (r + 1) c) + K r (aG ℤ G r c) = b (r + 1) (p (r + 1) c) - c :=
    f7 fa b p K (fun _ _ _ => by simp [fa]) fd e fU y fV rfl (fun u => by
        rw [map_sub, fU 0, show au 3 0 (p 1 u) = p 0 (aG ℤ G 0 u) from fV 0 u]
        exact sub_eq_zero.mpr (az ((b 0).comp (p 0)) lmI (fun x => by
          dsimp only [LinearMap.comp_apply, LinearMap.id_apply]
          have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => cAg x (sEl 0 i)
          simp [p, b, eF, d6, fa, hx]) _))
      fH fA
  let fb : ∀ r, A3 ℤ G r →ₗ[ℤ] ((Fin r → G) →₀ ℤ) := fun r =>
    (a9 ℤ G r).toLinearMap.comp (cx ℤ (mId G) r)
  have fi : ∀ r g c, fb r (fa r g c) = fb r c := fun r g =>
    az ((fb r).comp (fa r g)) (fb r) fun v => by
      simp only [fb, fa, cx, LinearMap.comp_apply, LinearEquiv.coe_coe,
        lmapDomain_apply, mapDomain_single]
      exact cAg (fun z => (a9 ℤ G r) (single z 1)) (@qSd _ (ag (mId G) r) _ _
          ⟨g⁻¹, fun i => inv_mul_cancel_left g (v i)⟩)
  have fm : ∀ r c, a8 ℤ G r (fb (r + 1) c) = fb r (aG ℤ G r c) := fun r c => by simp [fb, ← dm, ap]
  have fq : ∀ r c, fb r (fc r c) = a7 ℤ al.toMonoidHom r (fb r c) :=
    fun r => az ((fb r).comp (fc r)) ((a7 ℤ al.toMonoidHom r).comp (fb r)) fun v => by
        dsimp only [fb, fc, LinearMap.comp_apply, LinearEquiv.coe_coe]
        have hm : cx ℤ (mId G) r (lmapDomain ℤ ℤ (fun u => ⇑al ∘ u) (single v 1)) =
            aO ℤ (mId G) (mId G) al.toMonoidHom al.toMonoidHom
              (fun _ => rfl) r (cx ℤ (mId G) r (single v 1)) := by
          simp only [cx, aO, lmapDomain_apply, mapDomain_single]; rfl
        rw [hm, aM]
  have t : ∀ r z, fb r (b r z) = bq 3 z • fb r (b r (single 1 1)) :=
    fun r => az ((fb r).comp (b r)) ((toSpanSingleton ℤ _ (fb r (b r (single 1 1)))).comp (bq 3))
      fun x => by
      change fb r (b r (single x 1)) = bq 3 (single x 1) • _; rw [ff x, e, fi]; simp [bq, aq]
  let f := fb (2 * j + 1) (b (2 * j + 1) (single 1 1)); have l : A1 ℤ G (2 * j + 1) f := by
    have fO : bq 3 (au 3 (2 * j) (single 1 1)) = 0 := by
      simp only [au, Nat.mul_mod_right, ↓reduceIte, lsum_single, LinearMap.sub_apply,
        lsingle_apply, one_mul, map_sub]
      simp [bq]
    change a8 ℤ G (2 * j) f = 0; rw [fm, fU, t, fO, zero_smul]
  have fF : ∀ (z : ℤ) (x : (Fin (2 * j + 1) → G) →₀ ℤ)
      (hx : A1 ℤ G (2 * j + 1) x) (hzx : A1 ℤ G (2 * j + 1) (z • x)),
      z • a6 (2 * j + 1) x hx = a6 (2 * j + 1) (z • x) hzx :=
    fun z x hx hzx => (Int.cast_smul_eq_zsmul ℤ z (a6 (2 * j + 1) x hx)).symm.trans
      (by rw [Int.cast_id]; exact (bC (k := ℤ) (2 * j + 1) z x hx hzx).symm)
  have fW : gHm (A := a0 ℤ G) (B := a0 ℤ G) al.toMonoidHom (𝟙 _) (2 * j + 1) (a6 (2 * j + 1) f l) =
      ((2 : ℤ) ^ (j + 1)) • a6 (2 * j + 1) f l := by
    have fx : A1 ℤ G (2 * j + 1) (((2 : ℤ) ^ (j + 1)) • f) := by
      change a8 ℤ G (2 * j) _ = 0; rw [map_smul, show a8 _ _ _ f = 0 from l, smul_zero]
    have hsub : A1 ℤ G (2 * j + 1)
        (a7 ℤ al.toMonoidHom (2 * j + 1) f - ((2 : ℤ) ^ (j + 1)) • f) := by
      change a8 ℤ G (2 * j) _ = 0
      have fT : a8 ℤ G (2 * j) (a7 ℤ al.toMonoidHom (2 * j + 1) f) = 0 := af _ l
      have fS : a8 ℤ G (2 * j) (((2 : ℤ) ^ (j + 1)) • f) = 0 := fx
      exact ((a8 ℤ G (2 * j)).map_sub _ _).trans (by rw [fT, fS, sub_self])
    rw [ad, fF _ f l fx, ← sub_eq_zero, ← ao (2 * j + 1) _ _ (af _ l) fx hsub, a5]
    refine ⟨fb (2 * j + 2) (H (2 * j + 1) (single 1 1)), ?_⟩
    have hh := cAg (fb (2 * j + 1)) (fC (2 * j) (single 1 1))
    have fQ : fb (2 * j + 1) (H (2 * j) (au 3 (2 * j) (single 1 1))) = 0 := by
      simp only [au, Nat.mul_mod_right, ↓reduceIte, lsum_single, LinearMap.sub_apply,
        lsingle_apply, one_mul, map_sub]
      rw [ff (aZ 3), fk, fi, sub_self]
    have fv : bq 3 (L (2 * j + 1) (single 1 1)) = (2 : ℤ) ^ (j + 1) := by
      have ho : (2 * j + 1) % 2 ≠ 0 := by omega
      have hd : (2 * j + 1) / 2 = j := by omega
      have h1 : ∀ z, aq 3 1 z = z := az (aq 3 1) lmI fun x => by simp [aq]
      simp only [L, fg, if_neg ho, hd, lsum_single, toSpanSingleton_apply,
        one_smul, map_one, h1, map_smul, map_add, bq, LinearMap.id_apply, smul_eq_mul]
      ring
    have fM := t (2 * j + 1) (L (2 * j + 1) (single 1 1))
    rw [map_add, fQ, add_zero, map_sub, fq, fM, fv] at hh; exact (fm _ _).trans hh
  intro u; obtain ⟨c, hc, rfl⟩ := ae (2 * j + 1) u
  let fl : ∀ r, A2 ℤ (mId G) r →ₗ[ℤ] A3 ℤ G r := fun _ => lsum ℤ fun q => lsingle q.out
  have fs : ∀ r z, fb r (fl r z) = a9 ℤ G r z := fun r =>
    az ((fb r).comp (fl r)) (a9 ℤ G r).toLinearMap fun q => by simp [fb, fl, cx]
  let zc := fl (2 * j + 1) ((a9 ℤ G (2 * j + 1)).symm c)
  have fP : fb (2 * j + 1) (K (2 * j) (aG ℤ G (2 * j) zc)) = 0 := by
    let Kb : A2 ℤ (mId G) (2 * j) →ₗ[ℤ] ((Fin (2 * j + 1) → G) →₀ ℤ) :=
      lsum ℤ fun q => toSpanSingleton ℤ _ (fb (2 * j + 1) (K (2 * j) (single q.out 1)))
    have hf : (fb (2 * j + 1)).comp (K (2 * j)) = Kb.comp (cx ℤ (mId G) (2 * j)) :=
      lhom_ext' fun v => ext_ring (by
        obtain ⟨g, hg⟩ := qEx (Quotient.out_eq (qMk (ag (mId G) (2 * j)) v))
        have hv : single (qMk (ag (mId G) (2 * j)) v).out (1 : ℤ) =
            fa (2 * j) g⁻¹ (single v 1) := by
          simp only [fa, lmapDomain_apply, mapDomain_single]
          congr 1; funext i; exact eq_inv_mul_of_mul_eq (hg i)
        dsimp only [LinearMap.comp_apply, lsingle_apply]
        simp only [Kb, cx, lmapDomain_apply, mapDomain_single,
          lsum_single, toSpanSingleton_apply, one_smul]
        rw [hv, fH, fi])
    have fI : cx ℤ (mId G) (2 * j) (aG ℤ G (2 * j) zc) = 0 := (a9 ℤ G (2 * j)).injective (by
        rw [map_zero]; exact (fm _ zc).symm.trans (by rw [fs, apply_symm_apply]; exact hc))
    exact (congr_fun hf _).trans (by rw [LinearMap.comp_apply, fI, map_zero])
  let a : ℤ := bq 3 (p (2 * j + 1) zc); have fw : a6 (2 * j + 1) c hc = a • a6 (2 * j + 1) f l := by
    have fy : A1 ℤ G (2 * j + 1) (a • f) := by
      change a8 ℤ G (2 * j) _ = 0; rw [map_smul, show a8 _ _ _ f = 0 from l, smul_zero]
    have hsub : A1 ℤ G (2 * j + 1) (a • f - c) := by
      change a8 ℤ G (2 * j) _ = 0
      rw [map_sub, show a8 _ _ _ _ = 0 from fy, show a8 _ _ _ c = 0 from hc, sub_zero]
    symm
    rw [fF a f l fy, ← sub_eq_zero, ← ao (2 * j + 1) _ c fy hc hsub, a5]
    refine ⟨fb (2 * j + 2) (K (2 * j + 1) zc), (fm _ _).trans ?_⟩
    have hk := cAg (fb (2 * j + 1)) (fB (2 * j) zc)
    rwa [map_add, fP, add_zero, map_sub, t, fs, apply_symm_apply] at hk
  let fX := (gHm (A := a0 ℤ G) (B := a0 ℤ G) al.toMonoidHom (𝟙 _) (2 * j + 1)).hom.toAddMonoidHom
  change fX (a6 (2 * j + 1) c hc) = _
  have h0 : fX (a6 (2 * j + 1) f l) = ((2 : ℤ) ^ (j + 1)) • a6 (2 * j + 1) f l := fW
  rw [fw, map_zsmul fX, h0, ← mul_zsmul, mul_comm a, mul_zsmul]
private lemma dJ (K : Type) [Group K] :
    Nonempty (gHo (a0 ℤ K) 0 ≃+ ℤ) := by
  let fa : ℤ →+ gHo (a0 ℤ K) 0 :=
    { toFun := fun a => a6 0 (single Fin.elim0 a) trivial
      map_zero' := by rw [single_zero]; exact (a5 (k := ℤ) (G := K) 0 0 trivial).mpr ⟨0, map_zero _⟩
      map_add' := fun a b => by
        have h := cC (k := ℤ) (G := K) 0
          (single Fin.elim0 a) (single Fin.elim0 b) trivial trivial trivial
        simpa [single_add] using h }
  refine ⟨(aOB fa ⟨fun a b hab => ?_, fun u => ?_⟩).symm⟩
  · have h0 : a6 (k := ℤ) 0 (single (Fin.elim0 : Fin 0 → K) (a - b)) trivial = 0 := by
      have hs : single (Fin.elim0 : Fin 0 → K) (a - b) =
          single Fin.elim0 a - single Fin.elim0 b := by simp [Finsupp.single_sub]
      simp only [hs]; rw [ao (k := ℤ) (G := K) 0 _ _ trivial trivial trivial]
      exact sub_eq_zero.mpr hab
    obtain ⟨y, hy⟩ := (a5 (k := ℤ) (G := K) 0 _ trivial).mp h0; rw [e2, LinearMap.zero_apply] at hy
    exact sub_eq_zero.mp (by simpa using Finsupp.ext_iff.mp hy.symm Fin.elim0)
  · obtain ⟨c, hc, rfl⟩ := ae 0 u; refine ⟨c Fin.elim0, ?_⟩
    have fb : single (Fin.elim0 : Fin 0 → K) (c Fin.elim0) = c :=
      fsE fun g => by rw [sEl g Fin.elim0, single_eq_same]
    simp [fa, fb]
private def bF : A0 2 →* MulAut (A0 3) where
  toFun s := if toAdd s = 0 then 1 else al
  map_one' := rfl
  map_mul' a b := by
    ext x; let za : ZMod 2 := toAdd a; let zb : ZMod 2 := toAdd b
    change (if za + zb = 0 then (1 : MulAut (A0 3)) else al) x =
      (if za = 0 then (1 : MulAut (A0 3)) else al) ((if zb = 0 then (1 : MulAut (A0 3)) else al) x)
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
      have hv := z.val_lt; have heq := zNV z
      rcases (show z.val = 0 ∨ z.val = 1 by omega) with h | h
      · exact Or.inl (by rw [← heq, h]; rfl)
      · exact Or.inr (by rw [← heq, h]; rfl)
    rcases h2 za with ha | ha <;> rcases h2 zb with hb | hb <;> rw [ha, hb]
    · rfl
    · rfl
    · rfl
    · have fa : (1 : ZMod 2) + 1 = 0 := rfl
      have fb : (1 : ZMod 2) ≠ 0 := by intro h; simpa using cAg ZMod.val h
      simp [fa, fb, al]
private lemma ej :
    (∀ m : ℕ, 0 < m → Subsingleton (gHo (a0 ℤ (A0 3)) (2 * m))) ∧
    (∀ j : ℕ, Nonempty (gHo (a0 ℤ (A0 3)) (2 * j + 1) ≃+ ZMod 3)) ∧
    (∀ (j : ℕ) (u : gHo (a0 ℤ (A0 3)) (2 * j + 1)), gHm (A := a0 ℤ (A0 3)) (B := a0 ℤ (A0 3))
        al.toMonoidHom (𝟙 _) (2 * j + 1) u = ((2 : ℤ) ^ (j + 1)) • u) := by
  let eU : (Unit × A0 3 →₀ ℤ) ≃ₗ[ℤ] (A0 3 →₀ ℤ) := fDC (Equiv.punitProd (A0 3))
  let dF : ∀ r, (Unit × A0 3 →₀ ℤ) →ₗ[ℤ] (Unit × A0 3 →₀ ℤ) := fun r =>
    eU.symm.toLinearMap.comp ((au 3 r).comp eU.toLinearMap)
  let fa : (Unit × A0 3 →₀ ℤ) →ₗ[ℤ] ℤ := (bq 3).comp eU.toLinearMap
  let actF : ∀ _ : ℕ, A0 3 → (Unit × A0 3 →₀ ℤ) →ₗ[ℤ] (Unit × A0 3 →₀ ℤ) :=
    fun _ g => eU.symm.toLinearMap.comp ((aq 3 g).comp eU.toLinearMap)
  have fh : ∀ r g (ix : Unit × A0 3) (a : ℤ),
      actF r g (single ix a) = single (ix.1, g * ix.2) a := by
    intro r g ⟨⟨⟩, x⟩ a; simp [actF, eU, aq]
  have fe : ∀ r g c, dF r (actF (r + 1) g c) = actF r g (dF r c) := by
    intro r g c; simp [dF, actF, bN]
  have fd : ∀ g c, fa (actF 0 g c) = fa c := fun g =>
    az (fa.comp (actF 0 g)) fa fun ⟨⟨⟩, x⟩ => by simp [fa, actF, eU, aq, bq]
  have fm : ∀ r c, dF r (dF (r + 1) c) = 0 := fun r c => by simp [dF, cw]
  have ff : ∀ c, fa (dF 0 c) = 0 := fun c => by simp [fa, dF, ea]
  have fb : ∃ d : Unit, fa (single (d, 1) 1) = 1 := ⟨(), by simp [fa, eU, bq]⟩
  have fk : ∀ c, fa c = 0 → ∃ w, dF 0 w = c := fun c hc =>
    ⟨eU.symm (ar 3 0 (eU c)), eU.injective <| by
      have h := c3 3 (eU c); change bq 3 (eU c) = 0 at hc; simpa [dF, hc] using h⟩
  have fj : ∀ r c, dF r c = 0 → ∃ w, dF (r + 1) w = c := fun r c hc =>
    ⟨eU.symm (ar 3 (r + 1) (eU c)), eU.injective <| by
      have h := br 3 r (eU c); have fv : au 3 r (eU c) = 0 := by simpa [dF] using cAg eU hc
      simpa [dF, fv] using h⟩
  have hres := cS (fun _ => Unit) dF fa actF fh fe fd fm ff fb fk fj
  let fc : (Unit × A0 3 →₀ ℤ) →ₗ[ℤ] (Unit →₀ ℤ) := lmapDomain ℤ ℤ Prod.fst
  let dbar : ∀ r, (Unit →₀ ℤ) →ₗ[ℤ] (Unit →₀ ℤ) := fun r =>
    lsum ℤ fun i => toSpanSingleton ℤ _ (fc (dF r (single (i, 1) 1)))
  have hdbar_apply : ∀ (r : ℕ) (c : Unit →₀ ℤ),
      dbar r c () = if r % 2 = 0 then 0 else 3 * c () := by
    intro r c; have hc : c = c () • single () (1 : ℤ) := fsE fun ⟨⟩ => by simp
    have ft : dbar r c () = c () * dbar r (single () 1) () := by
      conv_lhs => rw [hc]
      rw [(dbar r).map_smul]; rfl
    rw [ft]; have fs : ∀ x : A0 3, fc (eU.symm (single x 1)) () = 1 := fun x => by simp [fc, eU]
    have fu : dbar r (single () 1) = fc (eU.symm (au 3 r (single 1 1))) := by simp [dbar, dF, eU]
    rw [fu]; by_cases hr : r % 2 = 0
    · simp only [if_pos hr, au, lsum_single, LinearMap.sub_apply,
        lsingle_apply, map_sub, Finsupp.sub_apply, fs, sub_self, mul_zero]
    · have fl : Fintype.card (A0 3) = 3 := by rw [fCR toAdd, ZMod.card 3]
      simp only [if_neg hr, au, lsum_single, lMA,
        lsingle_apply, map_sum, coe_finsetSum, Finset.sum_apply, fs, sum_const, card_univ, fl]
      change c () * 3 = 3 * c (); ring
  have fi : ∃ (db : ∀ r, (Unit →₀ ℤ) →ₗ[ℤ] (Unit →₀ ℤ))
      (fw : ∀ r c, db r c () = if r % 2 = 0 then 0 else 3 * c ()),
      ∀ n, ∃ fm : ∀ c, db (n + 1) c ∈ ker (db n), Nonempty (gHo (a0 ℤ (A0 3)) (n + 1) ≃+
          (ker (db n) ⧸ range ((db (n + 1)).codRestrict _ fm))) :=
    ⟨dbar, hdbar_apply, fun n => ⟨_, hres n⟩⟩
  clear hres hdbar_apply dbar fc fh fe fm fk fj fd ff fb fa dF actF eU
  obtain ⟨dbar, hdbar_apply, hres⟩ := fi; refine ⟨fun m hm => ?_, fun j => ?_, ei⟩
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    obtain ⟨_, ⟨eH⟩⟩ := hres (2 * r + 1); refine ⟨fun u v => eH.injective ?_⟩
    obtain ⟨a, ha⟩ := sMQ _ (eH u); obtain ⟨b, hb⟩ := sMQ _ (eH v); rw [← ha, ← hb]
    have fg : ∀ z : ker (dbar (2 * r + 1)), z = 0 := fun z => by
      apply sbE; apply fsE; rintro ⟨⟩; have hz := Finsupp.ext_iff.mp (LinearMap.mem_ker.mp z.2) ()
      rw [hdbar_apply, if_neg (by omega)] at hz; simpa using hz
    rw [fg a, fg b]
  · obtain ⟨_, ⟨eH⟩⟩ := hres (2 * j)
    let fo : ker (dbar (2 * j)) →+ ZMod 3 := (Int.castAddHom (ZMod 3)).comp
        { toFun := fun z => z.1 ()
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
    let fp := (range ((dbar (2 * j + 1)).codRestrict (ker (dbar (2 * j)))
      fun w => LinearMap.mem_ker.mpr (fsE fun ⟨⟩ => by
        rw [hdbar_apply, if_pos (by omega), Finsupp.zero_apply]))).toAddSubgroup
    let fr := qaL fp fo (by
      rintro _ ⟨w, rfl⟩; change ((dbar (2 * j + 1) w () : ℤ) : ZMod 3) = 0
      rw [hdbar_apply, if_neg (by omega)]
      push_cast; rw [show (3 : ZMod 3) = 0 from rfl, zero_mul])
    refine ⟨eH.trans (aOB fr ⟨?_, ?_⟩)⟩
    · intro f e hq; refine inductionOn₂ f e (fun a b hab => ?_) hq
      have h0 : (((a.1 () - b.1 () : ℤ)) : ZMod 3) = 0 := by
        change ((a.1 () : ℤ) : ZMod 3) = ((b.1 () : ℤ) : ZMod 3) at hab
        rw [Int.cast_sub, hab, sub_self]
      obtain ⟨t, ht⟩ := (zIC _ 3).mp h0; apply (sqE _).mpr
      refine ⟨single () t, sbE (fsE fun ⟨⟩ => ?_)⟩
      change dbar (2 * j + 1) (single () t) () = a.1 () - b.1 ()
      rw [hdbar_apply, if_neg (by omega), single_eq_same, ht]; rfl
    · intro z
      have fq : single () (z.val : ℤ) ∈ ker (dbar (2 * j)) := by
        rw [mem_ker]; apply fsE; rintro ⟨⟩; rw [hdbar_apply, if_pos (by omega), Finsupp.zero_apply]
      refine ⟨sqM ⟨_, fq⟩, ?_⟩
      change ((single () (z.val : ℤ)) () : ZMod 3) = z; rw [single_eq_same]
      exact (Int.cast_natCast z.val).trans (zNV z)
private def es : A0 4 →* A0 2 where
  toFun q := ofAdd (ZMod.castHom (show 2 ∣ 4 from ⟨2, rfl⟩) (ZMod 2) (toAdd q))
  map_one' := by simp
  map_mul' a b := by change ofAdd _ = ofAdd _; simp [toAdd_mul]
private def dv : A0 4 × A0 2 →* A0 2 := es.comp (fst _ _)
private def cO : A0 4 × A0 2 →* A0 2 := snd _ _
private lemma ex : fSj dv := fun s => ⟨(ofAdd (((toAdd s).val : ℕ) : ZMod 4), 1), mtI (by
      change (ZMod.castHom (show 2 ∣ 4 from ⟨2, rfl⟩) (ZMod 2))
        (((toAdd s).val : ℕ) : ZMod 4) = toAdd s
      rw [map_natCast, zNV])⟩
private lemma ey : fSj cO := fun s => ⟨(1, s), rfl⟩
private lemma eK :
    Nonempty (Subgroup.center (A0 3 ⋊[bF.comp dv] (A0 4 × A0 2)) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  let G := A0 3 ⋊[bF.comp dv] (A0 4 × A0 2)
  have fc : (1 : ZMod 2) ≠ 0 := fun h => by simpa using cAg ZMod.val h
  have fe : ∀ g : G, g ∈ Subgroup.center G ↔ g.left = 1 ∧ es g.right.1 = 1 := by
    intro g; rw [mem_center_iff]; constructor
    · intro hc; have h1 := cAg SemidirectProduct.left (hc ⟨1, (ofAdd 1, 1)⟩)
      change (1 : A0 3) * (bF (dv (ofAdd 1, 1))) g.left = g.left * (bF (dv g.right)) 1 at h1
      rw [one_mul, MulEquiv.map_one, mul_one] at h1; change g.left⁻¹ = g.left at h1
      have hgl : g.left = 1 := mtI <| by
        have h2 : toAdd g.left + toAdd g.left = 0 := eq_neg_iff_add_eq_zero.mp (cAg toAdd h1).symm
        have h3 : (3 : ZMod 3) * toAdd g.left = 0 := by
          rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]
        calc toAdd g.left = 3 * toAdd g.left - (toAdd g.left + toAdd g.left) := by ring
          _ = 0 := by rw [h3, h2, sub_zero]
      refine ⟨hgl, ?_⟩
      have h2 := cAg SemidirectProduct.left (hc ⟨aZ 3, 1⟩)
      change aZ 3 * (bF (dv 1)) g.left = g.left * (bF (dv g.right)) (aZ 3) at h2
      rw [hgl, MulEquiv.map_one, mul_one, one_mul] at h2; by_contra fp
      have fg : toAdd (es g.right.1) ≠ 0 := fun h => fp (mtI h)
      have hr : (bF (dv g.right)) (aZ 3) = (aZ 3)⁻¹ := by
        change (if toAdd (es g.right.1) = 0 then mRf (A0 3) else al) (aZ 3) = _; rw [if_neg fg]; rfl
      rw [hr] at h2; have hv := cAg (fun x : A0 3 => (toAdd x).val) h2
      exact absurd hv (by change 1 = 2 → False; omega)
    · rintro ⟨hgl, hgq⟩ x; apply sEX
      · change x.left * (bF (dv x.right)) g.left = g.left * (bF (dv g.right)) x.left
        have fm : bF (dv g.right) = 1 := by change bF (es g.right.1) = 1; rw [hgq, map_one]
        rw [hgl, MulEquiv.map_one, mul_one, one_mul, fm, MulAut.one_apply]
      · exact mul_comm x.right g.right
  let fd : A0 2 →* A0 4 :=
    { toFun := fun s => ofAdd (if toAdd s = 0 then 0 else 2)
      map_one' := rfl
      map_mul' := fun a b => mtI <| by
        let za : ZMod 2 := toAdd a; let zb : ZMod 2 := toAdd b
        change (if za + zb = 0 then (0 : ZMod 4) else 2) =
          (if za = 0 then 0 else 2) + (if zb = 0 then 0 else 2)
        have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
          have hv := z.val_lt; have heq := zNV z
          rcases (show z.val = 0 ∨ z.val = 1 by omega) with h | h
          · exact Or.inl (by rw [← heq, h]; rfl)
          · exact Or.inr (by rw [← heq, h]; rfl)
        rcases h2 za with ha | ha <;> rcases h2 zb with hb | hb <;> rw [ha, hb] <;> rfl }
  let fa : A0 2 × A0 2 →* Subgroup.center G :=
    { toFun := fun p => ⟨⟨1, (fd p.1, p.2)⟩, (fe _).mpr ⟨rfl, mtI <| by
          by_cases h : toAdd p.1 = 0
          · change (ZMod.castHom (show 2 ∣ 4 from ⟨2, rfl⟩) (ZMod 2))
              (if toAdd p.1 = 0 then 0 else 2) = 0
            rw [if_pos h, map_zero]
          · change (ZMod.castHom (show 2 ∣ 4 from ⟨2, rfl⟩) (ZMod 2))
              (if toAdd p.1 = 0 then 0 else 2) = 0
            rw [if_neg h]; rfl⟩⟩
      map_one' := by apply sbE; apply sEX <;> rfl
      map_mul' := fun p q => by
        apply sbE; apply sEX
        · change (1 : A0 3) = 1 * (bF (dv (fd p.1, p.2))) 1; simp
        · exact pEx (map_mul fd p.1 q.1) rfl }
  refine ⟨(mBj fa ⟨fun p q hpq => ?_, fun ⟨g, hg⟩ => ?_⟩).symm⟩
  · have hr : (fd p.1, p.2) = (fd q.1, q.2) := cAg (fun z : Subgroup.center G => z.1.right) hpq
    refine pEx ?_ (Prod.mk.inj hr).2
    have hv : (if toAdd p.1 = 0 then (0 : ZMod 4) else 2).val =
        (if toAdd q.1 = 0 then (0 : ZMod 4) else 2).val :=
      cAg (fun x : A0 4 => (toAdd x).val) (Prod.mk.inj hr).1
    apply mtI; have fi : (0 : ZMod 4).val = 0 := rfl; have fh : (2 : ZMod 4).val = 2 := rfl
    by_cases hp : toAdd p.1 = 0 <;> by_cases hq : toAdd q.1 = 0
    · exact hp.trans hq.symm
    · rw [if_pos hp, if_neg hq, fi, fh] at hv; omega
    · rw [if_neg hp, if_pos hq, fh, fi] at hv; omega
    · have h1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := fun z hz => by
        have := z.val_lt; have heq := zNV z; have fl : z.val = 1 := by
          rcases (show z.val = 0 ∨ z.val = 1 by omega) with h | h
          · exact absurd (by rw [← heq, h]; rfl) hz
          · exact h
        rw [← heq, fl]; rfl
      exact (h1 _ hp).trans (h1 _ hq).symm
  · obtain ⟨hgl, hgq⟩ := (fe g).mp hg; let a : ZMod 4 := toAdd g.right.1
    have fb : a = 0 ∨ a = 2 := by
      have hv : a.val < 4 := a.val_lt; have heq : ((a.val : ℕ) : ZMod 4) = a := zNV a
      have ff : (ZMod.castHom (show 2 ∣ 4 from ⟨2, rfl⟩) (ZMod 2)) a = 0 := cAg toAdd hgq
      rw [← heq, map_natCast] at ff
      rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 by omega) with h | h | h | h
      · exact Or.inl (by rw [← heq, h]; rfl)
      · rw [h] at ff; exact absurd ff fc
      · exact Or.inr (by rw [← heq, h]; rfl)
      · rw [h] at ff; exact absurd ff fc
    let c : A0 2 := ofAdd (if a = 0 then 0 else 1); refine ⟨(c, g.right.2), sbE ?_⟩
    rcases g with ⟨gl, q1, q2⟩
    dsimp at hgl a; subst hgl
    have fo : fd c = q1 := mtI <| by
      rcases fb with fk | fj
      · dsimp only [c]; rw [if_pos (by simp [fk])]; exact fk.symm
      · have fq : (2 : ZMod 4) ≠ 0 := fun h => by have hv : (2 : ℕ) = 0 := cAg ZMod.val h; omega
        dsimp only [c]; rw [if_neg (by simp [fj, fq])]; exact fj.symm
    simp [fa, fo]
private lemma eM :
    Nonempty (Subgroup.center (A0 3 ⋊[bF.comp cO] (A0 4 × A0 2)) ≃* Multiplicative (ZMod 4)) := by
  let H := A0 3 ⋊[bF.comp cO] (A0 4 × A0 2)
  have fc : (1 : ZMod 2) ≠ 0 := fun h => by simpa using cAg ZMod.val h
  have fa : ∀ g : H, g ∈ Subgroup.center H ↔ g.left = 1 ∧ g.right.2 = 1 := by
    intro g; rw [mem_center_iff]; constructor
    · intro hc; have h1 := cAg SemidirectProduct.left (hc ⟨1, (1, ofAdd 1)⟩)
      change (1 : A0 3) * (bF (cO (1, ofAdd 1))) g.left = g.left * (bF (cO g.right)) 1 at h1
      rw [one_mul, MulEquiv.map_one, mul_one] at h1; change g.left⁻¹ = g.left at h1
      have hgl : g.left = 1 := mtI <| by
        have h2 : toAdd g.left + toAdd g.left = 0 := eq_neg_iff_add_eq_zero.mp (cAg toAdd h1).symm
        have h3 : (3 : ZMod 3) * toAdd g.left = 0 := by
          rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]
        calc toAdd g.left = 3 * toAdd g.left - (toAdd g.left + toAdd g.left) := by ring
          _ = 0 := by rw [h3, h2, sub_zero]
      refine ⟨hgl, ?_⟩
      have h2 := cAg SemidirectProduct.left (hc ⟨aZ 3, 1⟩)
      change aZ 3 * (bF (cO 1)) g.left = g.left * (bF (cO g.right)) (aZ 3) at h2
      rw [hgl, MulEquiv.map_one, mul_one, one_mul] at h2; by_contra fe
      have fb : toAdd g.right.2 ≠ 0 := fun h => fe (mtI h)
      have hr : (bF (cO g.right)) (aZ 3) = (aZ 3)⁻¹ := by
        change (if toAdd g.right.2 = 0 then mRf (A0 3) else al) (aZ 3) = _; rw [if_neg fb]; rfl
      rw [hr] at h2; have hv := cAg (fun x : A0 3 => (toAdd x).val) h2
      exact absurd hv (by change 1 = 2 → False; omega)
    · rintro ⟨hgl, hg2⟩ x; apply sEX
      · change x.left * (bF x.right.2) g.left = g.left * (bF g.right.2) x.left; simp [hgl, hg2, bF]
      · exact mul_comm x.right g.right
  let fd : A0 4 →* Subgroup.center H :=
    { toFun := fun q => ⟨⟨1, (q, 1)⟩, (fa _).mpr ⟨rfl, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun a b => by
        apply sbE; apply sEX
        · change (1 : A0 3) = 1 * (bF (1 : A0 2)) 1; simp
        · exact pEx rfl (one_mul 1).symm }
  refine ⟨(mBj fd ⟨fun a b hab => ?_, fun ⟨g, hg⟩ => ?_⟩).symm⟩
  · exact cAg (fun z : Subgroup.center H => z.1.right.1) hab
  · obtain ⟨hgl, hg2⟩ := (fa g).mp hg; refine ⟨g.right.1, sbE ?_⟩
    rcases g with ⟨gl, q1, q2⟩
    dsimp at hgl hg2; subst hgl; subst hg2; rfl
private lemma dw {A : Type} [AddCommGroup A] (M : Module ℤ A) (a : ℤ) (u : A) :
    a • u = @SMul.smul ℤ A M.toSMul a u := by
  let _ : Module ℤ A := M; have h := map_zsmul (toSpanSingleton ℤ A u).toAddMonoidHom a (1 : ℤ)
  have h1 : (toSpanSingleton ℤ A u).toAddMonoidHom 1 = u :=
    @MulAction.one_smul ℤ A _ M.toMulAction u
  rw [zsmul_one, h1] at h; exact h.symm
private lemma ct {G : Type} [Group G] [Finite G] (n : ℕ)
    (u : gHo (a0 ℤ G) (n + 1)) : (card G : ℤ) • u = 0 :=
  (dw inferInstance _ u).trans (c7 (k := ℤ) n u)
private lemma bx {G : Type} [Group G] (m : ℕ) (a : ℤ)
    (c : (Fin m → G) →₀ ℤ) (hc : A1 ℤ G m c) (fa : A1 ℤ G m (a • c)) :
    a • a6 m c hc = a6 m (a • c) fa := (dw inferInstance a _).trans (bC (k := ℤ) m a c hc fa).symm
private noncomputable def d7 (m : ℕ) :
    AddSubgroup (gHo (a0 ℤ (A0 3)) m) :=
  let f := (gHm (A := a0 ℤ (A0 3)) (B := a0 ℤ (A0 3)) al.toMonoidHom (𝟙 _) m).hom.toAddMonoidHom
  { carrier := { v | f v = v }
    zero_mem' := f.map_zero
    add_mem' := fun {a b} (ha : f a = a) (hb : f b = b) => by
      change f (a + b) = a + b; rw [f.map_add, ha, hb]
    neg_mem' := fun {a} (ha : f a = a) => by
      change f (-a) = -a; rw [f.map_neg, ha] }
private lemma cL (n : ℕ) :
    let H := A0 3 ⋊[bF.comp cO] (A0 4 × A0 2); let Q := A0 4 × A0 2
    Nonempty (gHo (a0 ℤ H) (n + 1) ≃+ ↥(d7 (n + 1)) × gHo (a0 ℤ Q) (n + 1)) := by
  intro H Q; have : Finite H := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have fi : card (A0 3) = 3 := by rw [card_eq_fintype_card, fCR toAdd, ZMod.card 3]
  have fh : card Q = 8 := by
    rw [card_eq_fintype_card, card_prod, fCR toAdd, fCR toAdd, ZMod.card 4, ZMod.card 2]
  have fv : card H = 24 := by rw [nCC equivProd, Nat.card_prod, fi, fh]
  have fD : ∀ u : gHo (a0 ℤ H) (n + 1), (24 : ℤ) • u = 0 := fun u => by
    have := ct n u; rwa [fv] at this
  have h3 : ∀ v : gHo (a0 ℤ (A0 3)) (n + 1), (3 : ℤ) • v = 0 := fun v => by
    have := ct n v; rwa [fi] at this
  have h8 : ∀ w : gHo (a0 ℤ Q) (n + 1), (8 : ℤ) • w = 0 := fun w => by
    have := ct n w; rwa [fh] at this
  let fg := d7 (n + 1); let fa := (gHm (A := a0 ℤ (A0 3)) (B := a0 ℤ H) sdL (𝟙 _) (n + 1)).hom
  let fd := (gHm (A := a0 ℤ Q) (B := a0 ℤ H) sdR (𝟙 _) (n + 1)).hom
  let fe := (gHm (A := a0 ℤ H) (B := a0 ℤ Q) sdH (𝟙 _) (n + 1)).hom
  let C : fg × gHo (a0 ℤ Q) (n + 1) →+ gHo (a0 ℤ H) (n + 1) :=
    { toFun := fun p => fa p.1.1 + fd p.2
      map_zero' := by simp
      map_add' := fun p q => by
        change fa (p.1.1 + q.1.1) + fd (p.2 + q.2) = _; rw [map_add, map_add]; abel }
  have fk : ∀ w, fe (fd w) = w := fun w => by
    have hc : gHm (A := a0 ℤ Q) (B := a0 ℤ H) sdR (𝟙 _) (n + 1) ≫ gHm (A := a0 ℤ H) (B := a0 ℤ Q)
          sdH (𝟙 _) (n + 1) = 𝟙 _ := by
      rw [← aT]; exact groupHomology.map_id (n + 1)
    exact lcf (hc) w
  have ft : ∀ v, fe (fa v) = 0 := fun v => by
    have h1 : (3 : ℤ) • fe (fa v) = 0 := by
      rw [← map_zsmul fe, ← map_zsmul fa, h3 v, map_zero, map_zero]
    have h2 : (8 : ℤ) • fe (fa v) = 0 := h8 _
    calc fe (fa v) = ((3 : ℤ) * 3 - 8) • fe (fa v) := by norm_num
      _ = (3 : ℤ) • ((3 : ℤ) • fe (fa v)) - (8 : ℤ) • fe (fa v) := by
          rw [sub_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [h1, h2, zsmul_zero, sub_zero]
  have ff : ∀ {A : Type} [AddCommGroup A] {m l : ℕ} (hc : Coprime m l) (t : ℕ) (x : A),
      ((m : ℤ) ^ t) • x = 0 → (l : ℤ) • x = 0 → x = 0 := by
    intro A _ m l hc t x g5 hl; have ga : Coprime (m ^ t) l := hc.pow_left t
    have hg := Nat.gcd_eq_gcd_ab (m ^ t) l; rw [ga.gcd_eq_one] at hg
    have h1 : (1 : ℤ) = (m : ℤ) ^ t * Nat.gcdA (m ^ t) l + (l : ℤ) * Nat.gcdB (m ^ t) l := by
      exact_mod_cast hg
    calc x = (1 : ℤ) • x := (one_zsmul _).symm
      _ = Nat.gcdA (m ^ t) l • (((m : ℤ) ^ t) • x) + Nat.gcdB (m ^ t) l • ((l : ℤ) • x) := by
          rw [h1, add_zsmul, mul_comm ((m : ℤ) ^ t), mul_comm (l : ℤ), mul_zsmul, mul_zsmul]
      _ = 0 := by rw [g5, hl, zsmul_zero, zsmul_zero, add_zero]
  let R8 := lAw (8 : ℤ)
  have fG : IsUnit (card Q : R8) := by rw [fh]; simpa using aLA (S := R8) (8 : ℤ)
  have fw := bk R8 (bF.comp cO) fG n; let R3 := lAw (3 : ℤ)
  have fH : IsUnit (card (A0 3) : R3) := by rw [fi]; simpa using aLA (S := R3) (3 : ℤ)
  have fP : IsIso (gHm (A := a0 R3 H) (B := a0 R3 Q) sdH (𝟙 _) (n + 1)) := b7 R3 sdL sdH
      sLI (fun q => ⟨sdR q, rfl⟩)
      SemidirectProduct.range_inl_eq_ker_rightHom.symm
      (fun m => aN fH m) (n + 1)
  have fb : ∀ (R : Type) [CommRing R] {G : Type} [Group G] {c : (Fin (n + 1) → G) →₀ ℤ},
      A1 ℤ G (n + 1) c → A1 R G (n + 1) (a4 R c) := by
    intro R _ G _ c hc; change a8 R G n _ = 0; rw [aU, show a8 ℤ G n c = 0 from hc, map_zero]
  refine ⟨(aOB C ⟨fun p q hpq => ?_, fun u => ?_⟩).symm⟩
  · have h0 : fa (p.1.1 - q.1.1) + fd (p.2 - q.2) = 0 := by
      have fI : C (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      exact fI
    have hw : p.2 = q.2 := sub_eq_zero.mp <| by
      have hr := cAg fe h0; rwa [map_add, map_zero, ft, zero_add, fk] at hr
    refine pEx (sbE (sub_eq_zero.mp ?_)) hw
    rw [sub_eq_zero.mpr hw, map_zero, add_zero] at h0
    obtain ⟨c, hc, g1⟩ := ae (n + 1) (p.1.1 - q.1.1); rw [← g1] at h0 ⊢
    change gHm _ _ _ _ = 0 at h0; rw [ad, a5] at h0
    have fZ : a6 (k := R8) (n + 1) (a4 R8 c) (fb R8 hc) = 0 := by
      have fx : gHm (A := a0 ℤ (A0 3)) (B := a0 ℤ (A0 3))
          al.toMonoidHom (𝟙 _) (n + 1) (a6 (n + 1) c hc) = a6 (n + 1) c hc := by
        rw [g1]; exact (p.1 - q.1).2
      have fs : A1 ℤ (A0 3) (n + 1) (a7 ℤ al.toMonoidHom (n + 1) c - c) := by
        change a8 ℤ (A0 3) n _ = 0; rw [map_sub, show a8 ℤ (A0 3) n _ = 0 from af _ hc,
          show a8 ℤ (A0 3) n c = 0 from hc, sub_self]
      have fU : Aa ℤ (A0 3) (n + 1) (a7 ℤ al.toMonoidHom (n + 1) c - c) := by
        rw [← a5 (n + 1) _ fs, ao (n + 1) _ _ (af _ hc) hc fs, ← ad al.toMonoidHom (n + 1) c hc]
        exact sub_eq_zero.mpr fx
      have fy : ∀ q' : Q, gHm (A := a0 R8 (A0 3))
          (B := a0 R8 (A0 3)) ((bF.comp cO) q').toMonoidHom (𝟙 _) (n + 1)
          (a6 (k := R8) (n + 1) (a4 R8 c) (fb R8 hc)) =
          a6 (k := R8) (n + 1) (a4 R8 c) (fb R8 hc) := fun q' => by
        have fu : (bF.comp cO) q' = 1 ∨ (bF.comp cO) q' = al := by
          change (if toAdd (cO q') = 0 then (1 : MulAut (A0 3)) else al) = 1 ∨ _
          by_cases hs : toAdd (cO q') = 0
          · exact Or.inl (if_pos hs)
          · exact Or.inr (if_neg hs)
        rcases fu with hq' | hq'
        · rw [hq']
          change gHm (A := a0 R8 (A0 3)) (B := a0 R8 (A0 3)) (mId (A0 3)) (𝟙 _) (n + 1) _ = _
          have g9 : gHm (A := a0 R8 (A0 3)) (B := a0 R8 (A0 3))
            (mId (A0 3)) (𝟙 _) (n + 1) = 𝟙 _ := groupHomology.map_id (n + 1)
          rw [g9]; rfl
        · rw [hq', ad]; apply sub_eq_zero.mp
          have fK : A1 R8 (A0 3) (n + 1) (a7 R8 al.toMonoidHom (n + 1) (a4 R8 c) - a4 R8 c) := by
            have heq : a7 R8 al.toMonoidHom (n + 1) (a4 R8 c) - a4 R8 c =
                a4 R8 (a7 ℤ al.toMonoidHom (n + 1) c - c) := by
              rw [map_sub, aR R8 al.toMonoidHom (n + 1) c]
            rw [heq]; exact fb R8 fs
          rw [← ao (k := R8) (n + 1) _ _ (af _ (fb R8 hc)) (fb R8 hc) fK, a5]
          have fQ : a7 R8 al.toMonoidHom (n + 1) (a4 R8 c) - a4 R8 c =
              a4 R8 (a7 ℤ al.toMonoidHom (n + 1) c - c) := by
            rw [map_sub, aR R8 al.toMonoidHom (n + 1) c]
          rw [fQ]; dsimp only [R8]
          exact (aY (by omega : 0 < 8) (n + 1) _).mpr ⟨0, by simpa using fU⟩
      refine fw.1 _ fy ?_
      have g8 := ad (k := R8) (sdL : A0 3 →* H) (n + 1) (a4 R8 c) (fb R8 hc)
      have g7 : a6 (k := R8) (n + 1) (a7 R8 (sdL : A0 3 →* H) (n + 1) (a4 R8 c))
          (af _ (fb R8 hc)) = 0 := by
        rw [a5, aR R8 (sdL : A0 3 →* H) (n + 1) c]; dsimp only [R8]
        exact (aY (by omega : 0 < 8) (n + 1) _).mpr ⟨0, by simpa using h0⟩
      exact g8.trans g7
    obtain ⟨t, ht⟩ := (aY (by omega : 0 < 8) (n + 1) c).mp ((a5 (k := R8) (n + 1) _ _).mp fZ)
    have htc : A1 ℤ (A0 3) (n + 1) (((8 : ℤ) ^ t) • c) := by
      change a8 ℤ (A0 3) n _ = 0; rw [map_smul, show a8 ℤ (A0 3) n c = 0 from hc, smul_zero]
    have gb : ((8 : ℤ) ^ t) • a6 (n + 1) c hc = 0 := by rw [bx (n + 1) _ c hc htc, a5]; exact ht
    exact ff (by norm_num : Coprime 8 3) t _ gb (h3 _)
  · let w := fe u; let u' := u - fd w; have fM : fe u' = 0 := by simp [u', w, map_sub, fk]
    have h9 : (9 : ℤ) • u' = 0 := by
      have fA : (8 : ℤ) • ((9 : ℤ) • u') = 0 := by
        rw [← mul_zsmul, show (8 : ℤ) * 9 = 3 * 24 by norm_num, mul_zsmul, fD, zsmul_zero]
      have fB : fe ((9 : ℤ) • u') = 0 := by rw [map_zsmul fe, fM, zsmul_zero]
      obtain ⟨c, hc, hcu⟩ := ae (n + 1) ((9 : ℤ) • u'); rw [← hcu] at fB fA ⊢
      change gHm _ _ _ _ = 0 at fB; rw [ad, a5] at fB; have g4 := (aC R3 sdH (n + 1)).mp fP
      have fX : Aa R3 H (n + 1) (a4 R3 c) := by
        apply g4.1 _ (fb R3 hc); have g6 := aR R3 (sdH : H →* Q) (n + 1) c; rw [g6]; dsimp only [R3]
        exact (aY (by omega : 0 < 3) (n + 1) _).mpr ⟨0, by simpa using fB⟩
      obtain ⟨t, ht⟩ := (aY (by omega : 0 < 3) (n + 1) c).mp fX
      have htc : A1 ℤ H (n + 1) (((3 : ℤ) ^ t) • c) := by
        change a8 ℤ H n _ = 0; rw [map_smul, show a8 ℤ H n c = 0 from hc, smul_zero]
      have gd : ((3 : ℤ) ^ t) • a6 (n + 1) c hc = 0 := by rw [bx (n + 1) _ c hc htc, a5]; exact ht
      exact ff (by norm_num : Coprime 3 8) t _ gd fA
    have fp : u' = (16 : ℤ) • u' := by
      calc u' = ((25 : ℤ) - 24) • u' := by norm_num
        _ = (25 : ℤ) • u' - (24 : ℤ) • u' := by rw [sub_zsmul]; abel
        _ = (16 : ℤ) • u' + (9 : ℤ) • u' := by
            rw [fD, sub_zero, show (25 : ℤ) = 16 + 9 by norm_num, add_zsmul]
        _ = (16 : ℤ) • u' := by rw [h9, add_zero]
    obtain ⟨c, hc, hcu⟩ := ae (n + 1) u'
    obtain ⟨vR, fm, fj⟩ := fw.2 (a6 (k := R8) (n + 1) (a4 R8 c) (fb R8 hc))
    obtain ⟨zR, fq, rfl⟩ := ae (n + 1) vR; obtain ⟨a, e, s⟩ := bh (by omega : 0 < 8) zR
    have d : A1 ℤ (A0 3) (n + 1) e := by
      change a8 ℤ (A0 3) n e = 0; apply bl (by omega : 0 < 8); have fF : a8 R8 (A0 3) n zR = 0 := fq
      change a4 R8 (a8 ℤ (A0 3) n e) = a4 R8 0
      rw [← aU R8, show a4 R8 e = ((8 : R8) ^ a) • zR from s.symm, map_smul, fF, smul_zero,
        map_zero]
    let f : gHo (a0 ℤ (A0 3)) (n + 1) := a6 (n + 1) e d; have j : f ∈ fg := by
      have h1 := fm (1, ofAdd 1); have fO : (bF.comp cO) (1, ofAdd 1) = al := by
        have gg : (1 : ZMod 2) ≠ 0 := fun h => by simpa using cAg ZMod.val h
        simp [cO, bF, gg]
      change gHm (A := a0 R8 (A0 3)) (B := a0 R8 (A0 3))
        ((bF.comp cO) (1, ofAdd 1)).toMonoidHom (𝟙 _) (n + 1) _ = _ at h1
      rw [fO, ad] at h1; have fc : A1 ℤ (A0 3) (n + 1) (a7 ℤ al.toMonoidHom (n + 1) e - e) := by
        change a8 ℤ (A0 3) n _ = 0; rw [map_sub, show a8 ℤ (A0 3) n _ = 0 from af _ d,
          show a8 ℤ (A0 3) n e = 0 from d, sub_zero]
      have fW : Aa R8 (A0 3) (n + 1) (a4 R8 (a7 ℤ al.toMonoidHom (n + 1) e - e)) := by
        have hse : a4 R8 (a7 ℤ al.toMonoidHom (n + 1) e - e) =
            ((8 : R8) ^ a) • (a7 R8 al.toMonoidHom (n + 1) zR - zR) := by
          rw [map_sub, ← aR R8, show a4 R8 e = ((8 : R8) ^ a) • zR from s.symm, map_smul]
          ext g; simp [mul_sub]
        rw [hse]; have hsubR : A1 R8 (A0 3) (n + 1) (a7 R8 al.toMonoidHom (n + 1) zR - zR) := by
          change a8 R8 (A0 3) n _ = 0
          have h1' : a8 R8 (A0 3) n (a7 R8 al.toMonoidHom (n + 1) zR) = 0 := af _ fq
          have h2' : a8 R8 (A0 3) n zR = 0 := fq
          exact ((a8 R8 (A0 3) n).map_sub _ _).trans (by rw [h1', h2', sub_self])
        have h0 : a6 (k := R8) (n + 1) _ hsubR = 0 := by
          rw [ao (k := R8) (n + 1) _ _ (af _ fq) fq hsubR, h1, sub_self]
        obtain ⟨b, hb⟩ := (a5 (k := R8) (n + 1) _ hsubR).mp h0
        exact ⟨((8 : R8) ^ a) • b, by rw [map_smul, hb]⟩
      obtain ⟨i, y⟩ := (aY (by omega : 0 < 8) (n + 1) _).mp fW
      have fz : gHm (A := a0 ℤ (A0 3)) (B := a0 ℤ (A0 3))
          al.toMonoidHom (𝟙 _) (n + 1) f - f = 0 := by
        apply ff (by norm_num : Coprime 8 3) i
        · have gc : A1 ℤ (A0 3) (n + 1) (((8 : ℤ) ^ i) • (a7 ℤ al.toMonoidHom (n + 1) e - e)) := by
            change a8 ℤ (A0 3) n _ = 0; rw [map_smul, show a8 ℤ (A0 3) n _ = 0 from fc, smul_zero]
          have hsub_eq : gHm (A := a0 ℤ (A0 3)) (B := a0 ℤ (A0 3))
                al.toMonoidHom (𝟙 _) (n + 1) f - f = a6 (k := ℤ) (n + 1) _ fc := by
            dsimp [f]; rw [ad]; exact (ao (k := ℤ) (n + 1) _ _ (af _ d) d fc).symm
          rw [hsub_eq, show ((8 : ℕ) : ℤ) ^ i = (8 : ℤ) ^ i from rfl, bx (n + 1) _ _ fc gc, a5]
          exact y
        · change (3 : ℤ) • (_ - f) = 0; rw [zsmul_sub, h3, h3, sub_zero]
      exact sub_eq_zero.mp fz
    have o : fa f = ((8 : ℤ) ^ a) • u' := by
      have h3u' : (3 : ℤ) • u' = 0 := by
        rw [fp, ← mul_zsmul, show (3 : ℤ) * 16 = 2 * 24 by norm_num, mul_zsmul, fD, zsmul_zero]
      have gf : (3 : ℤ) • (fa f - ((8 : ℤ) ^ a) • u') = 0 := by
        rw [zsmul_sub, ← map_zsmul fa, h3, map_zero, zsmul_comm, h3u', zsmul_zero, sub_zero]
      have fV : Aa R8 H (n + 1) (a4 R8 (a7 ℤ sdL (n + 1) e - ((8 : ℤ) ^ a) • c)) := by
        have hse : a4 R8 (a7 ℤ sdL (n + 1) e - ((8 : ℤ) ^ a) • c) = ((8 : R8) ^ a) •
              (a7 R8 sdL (n + 1) zR - a4 R8 c) := by
          rw [map_sub, ← aR R8, show a4 R8 e = ((8 : R8) ^ a) • zR from s.symm, map_smul]; ext g
          have g3 : ∀ (w : (Fin (n + 1) → H) →₀ ℤ), (a4 R8 w) g = ((w g : ℤ) : R8) := fun _ => rfl
          have g2 : (a4 R8 (((8 : ℤ) ^ a) • c)) g = (8 : R8) ^ a * ((c g : ℤ) : R8) := by
            have h1 : (a4 R8 (((8 : ℤ) ^ a) • c)) g = ((((8 : ℤ) ^ a) • c) g : R8) := rfl
            rw [h1, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_mul]
            refine cAg (· * ((c g : ℤ) : R8)) ?_
            exact (Int.cast_pow (8 : ℤ) a).trans (by norm_num)
          simp only [coe_sub, coe_smul, Pi.sub_apply, pSA, smul_eq_mul, g2, g3, mul_sub]
        rw [hse]; rw [ad] at fj; have hsubR : A1 R8 H (n + 1) (a7 R8 sdL (n + 1) zR - a4 R8 c) := by
          change a8 R8 H n _ = 0; have h1' : a8 R8 H n (a7 R8 sdL (n + 1) zR) = 0 := af _ fq
          have h2' : a8 R8 H n (a4 R8 c) = 0 := fb R8 hc
          exact ((a8 R8 H n).map_sub _ _).trans (by rw [h1', h2', sub_self])
        have h0 : a6 (k := R8) (n + 1) (a7 R8 sdL (n + 1) zR - a4 R8 c) hsubR = 0 := by
          have hs := ao (k := R8) (n + 1) (a7 R8 (sdL : A0 3 →* H) (n + 1) zR)
            (a4 R8 c) (af _ fq) (fb R8 hc) hsubR
          exact hs.trans (by rw [fj, sub_self])
        obtain ⟨b, hb⟩ := (a5 (k := R8) (n + 1) _ hsubR).mp h0
        exact ⟨((8 : R8) ^ a) • b, by rw [map_smul, hb]⟩
      obtain ⟨i, y⟩ := (aY (by omega : 0 < 8) (n + 1) _).mp fV
      refine sub_eq_zero.mp (ff (by norm_num : Coprime 8 3) i _ ?_ gf)
      have fT : A1 ℤ H (n + 1) (((8 : ℤ) ^ a) • c) := by
        change a8 ℤ H n _ = 0; rw [map_smul, show a8 ℤ H n c = 0 from hc, smul_zero]
      have fC : A1 ℤ H (n + 1) (a7 ℤ sdL (n + 1) e - ((8 : ℤ) ^ a) • c) := by
        change a8 ℤ H n _ = 0
        rw [map_sub, show a8 ℤ H n _ = 0 from af _ d, show a8 ℤ H n _ = 0 from fT, sub_zero]
      have fY : A1 ℤ H (n + 1) (((8 : ℤ) ^ i) • (a7 ℤ sdL (n + 1) e - ((8 : ℤ) ^ a) • c)) := by
        change a8 ℤ H n _ = 0; rw [map_smul, show a8 ℤ H n _ = 0 from fC, smul_zero]
      rw [← hcu]; change ((8 : ℤ) ^ i) • (gHm _ _ _ f - _) = 0; dsimp [f]
      have hsub_eq : gHm (A := a0 ℤ (A0 3)) (B := a0 ℤ H)
            sdL (𝟙 _) (n + 1) f - ((8 : ℤ) ^ a) • a6 (n + 1) c hc = a6 (k := ℤ) (n + 1) _ fC := by
        dsimp [f]; rw [ad, bx (n + 1) _ c hc fT]
        exact (ao (k := ℤ) (n + 1) _ _ (af _ d) fT fC).symm
      rw [hsub_eq, bx (n + 1) _ _ fC fY, a5]; exact y
    let fl : ℤ := (-1 : ℤ) ^ a; have fr : fl • f ∈ fg := by
      let f3 := (gHm (A := a0 ℤ (A0 3)) (B := a0 ℤ (A0 3)) al.toMonoidHom (𝟙 _) (n + 1)).hom
      change f3 (fl • f) = fl • f; rw [map_zsmul f3]; exact cAg (fl • ·) j
    refine ⟨(⟨fl • f, fr⟩, w), ?_⟩
    change fa (fl • f) + fd w = u; have h3u' : (3 : ℤ) • u' = 0 := by
      rw [fp, ← mul_zsmul, show (3 : ℤ) * 16 = 2 * 24 by norm_num, mul_zsmul, fD, zsmul_zero]
    have fS : ∀ r : ℕ, (3 : ℤ) ∣ ((-8 : ℤ) ^ r - 1) := fun r => by
      induction r with
      | zero => simp
      | succ k ih => obtain ⟨q, hq⟩ := ih; exact ⟨-8 * q - 3, by rw [pow_succ']; linarith⟩
    obtain ⟨q, hq⟩ := fS a; have fJ : fl * (8 : ℤ) ^ a = 1 + q * 3 := by
      have : fl * (8 : ℤ) ^ a = (-8 : ℤ) ^ a := by dsimp [fl]; rw [← mul_pow]; norm_num
      linarith
    have fo : fa (fl • f) = u' := by
      rw [map_zsmul fa, o, ← mul_zsmul, fJ,
        add_zsmul, one_zsmul, mul_zsmul, h3u', zsmul_zero, add_zero]
    rw [fo]; dsimp [u']; exact sub_add_cancel u (fd w)
end

/-- Order-`24` witness embedding `Dic₃ × C₂` and `S₃ × C₄` as integral homology and cohomology
equivalences into a single countable infinite group `K`, with `H_n(K; ℤ)` in every degree `n`. -/
theorem order_twenty_four_witness_and_homology :
    ∃ (K G H : Type) (_ : Group K) (_ : Group G) (_ : Group H),
      Countable K ∧ Infinite K ∧ Finite G ∧ Finite H ∧
      Nat.card G = 24 ∧ Nat.card H = 24 ∧
      Nonempty (Subgroup.center G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      Nonempty (Subgroup.center H ≃* Multiplicative (ZMod 4)) ∧
      ¬ Nonempty (G ≃* H) ∧
      (∃ (f : G →* K) (g : H →* K),
        Function.Injective f ∧ Function.Injective g ∧
        IsIntegralHomologyEquiv f ∧ IsIntegralHomologyEquiv g ∧
        IsIntegralCohomologyEquiv f ∧ IsIntegralCohomologyEquiv g) ∧
      Nonempty (groupHomology (Rep.trivial ℤ K ℤ) 0 ≃+ ℤ) ∧
      (∀ m : ℕ, 0 < m →
        Nonempty (groupHomology (Rep.trivial ℤ K ℤ) (2 * m) ≃+ (Fin m → ZMod 2))) ∧
      (∀ k : ℕ,
        Nonempty (groupHomology (Rep.trivial ℤ K ℤ) (4 * k + 1) ≃+
          ZMod 4 × (Fin (2 * k + 1) → ZMod 2))) ∧
      (∀ k : ℕ,
        Nonempty (groupHomology (Rep.trivial ℤ K ℤ) (4 * k + 3) ≃+
          ZMod 3 × ZMod 4 × (Fin (2 * k + 2) → ZMod 2))) := by
  let N := A0 3; let S := A0 2; let Q := A0 4 × A0 2; have fa : Nat.card N = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card 3]
  have fs : Nat.card S = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card 2]
  have fc : Nat.card Q = 8 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_congr Multiplicative.toAdd, Fintype.card_congr Multiplicative.toAdd,
      ZMod.card 4, ZMod.card 2]
  have fq : Nat.Coprime (Nat.card N) (Nat.card S) := by rw [fa, fs]; norm_num
  have fr : Nat.Coprime (Nat.card N) (Nat.card Q) := by rw [fa, fc]; norm_num
  obtain ⟨K, fm, fC, fw, _, fl⟩ := coprime_split_amalgamation_homology_equiv N S Q bF fq fr
  let : Group K := fm; let G := N ⋊[bF.comp dv] Q; let H := N ⋊[bF.comp cO] Q
  have : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have : Finite H := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨f, fz, fA, fB⟩ := fl dv ex; obtain ⟨g, fx, fo, fy⟩ := fl cO ey
  have fu : Nat.card G = 24 := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, fa, fc]
  have ft : Nat.card H = 24 := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, fa, fc]
  obtain ⟨fK⟩ := eK; obtain ⟨fJ⟩ := eM; have fh : ¬ Nonempty (G ≃* H) := by
    rintro ⟨e⟩
    let ec : Subgroup.center G ≃* Subgroup.center H :=
      { toFun := fun z => ⟨e z.1, Subgroup.mem_center_iff.mpr fun y => by
          obtain ⟨x, rfl⟩ := e.surjective y
          rw [← map_mul, Subgroup.mem_center_iff.mp z.2 x, map_mul]⟩
        invFun := fun z => ⟨e.symm z.1, Subgroup.mem_center_iff.mpr fun x => by
          apply e.injective; simp [Subgroup.mem_center_iff.mp z.2 (e x)]⟩
        left_inv := fun z => Subtype.ext (e.symm_apply_apply z.1)
        right_inv := fun z => Subtype.ext (e.apply_symm_apply z.1)
        map_mul' := fun a b => Subtype.ext (map_mul e a.1 b.1) }
    let fD : (A0 2 × A0 2) ≃* A0 4 := fK.symm.trans (ec.trans fJ)
    let p := fD.symm (Multiplicative.ofAdd 1)
    have fv : ∀ s : A0 2, s * s = 1 := fun s => Multiplicative.toAdd.injective <| by
      change Multiplicative.toAdd s + Multiplicative.toAdd s = 0
      rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    have fM : p * p = 1 := Prod.ext (fv p.1) (fv p.2)
    have fP : (Multiplicative.ofAdd (1 : ZMod 4)) * Multiplicative.ofAdd 1 = 1 := by
      calc _ = fD p * fD p := by simp [p]
        _ = fD (p * p) := (map_mul fD p p).symm
        _ = 1 := by rw [fM, map_one]
    have hv : (2 : ℕ) = 0 := congrArg (fun x : A0 4 => (Multiplicative.toAdd x).val) fP
    omega
  have fb : ∀ n : ℕ,
      groupHomology (Rep.trivial ℤ H ℤ) n ≃+ groupHomology (Rep.trivial ℤ K ℤ) n := fun n =>
    have : CategoryTheory.IsIso (groupHomology.map (A := Rep.trivial ℤ H ℤ) (B :=
      Rep.trivial ℤ K ℤ) g (CategoryTheory.CategoryStruct.id _) n) :=
      fo n
    (CategoryTheory.asIso (groupHomology.map (A := Rep.trivial ℤ H ℤ) (B :=
      Rep.trivial ℤ K ℤ) g (CategoryTheory.CategoryStruct.id _) n))
      |>.toLinearEquiv.toAddEquiv
  obtain ⟨ff, fi, fd⟩ := ej; obtain ⟨fj, fg⟩ := eh
  let fe : ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] [Subsingleton A],
      A × B ≃+ B := fun {_} {B} _ _ _ =>
    { toFun := Prod.snd
      invFun := fun b => (0, b)
      left_inv := fun ⟨a, b⟩ => Prod.ext (Subsingleton.elim 0 a) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  refine ⟨K, G, H, fm, inferInstance, inferInstance, fC, fw, inferInstance, inferInstance,
    fu, ft, ⟨fK⟩, ⟨fJ⟩, fh, ⟨f, g, fz, fx, fA, fo, fB, fy⟩,
    dJ K, fun m hm => ?_, fun k => ?_, fun k => ?_⟩
  · obtain ⟨eS⟩ := cL (2 * m - 1); have fG : 2 * m - 1 + 1 = 2 * m := by omega
    rw [fG] at eS; have : Subsingleton (groupHomology (a0 ℤ (A0 3)) (2 * m)) := ff m hm
    obtain ⟨eQ⟩ := fj m hm; exact ⟨(fb (2 * m)).symm.trans (eS.trans (fe.trans eQ))⟩
  · obtain ⟨eS⟩ := cL (4 * k)
    have fF : Subsingleton ↥(d7 (2 * (2 * k) + 1)) := by
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext ?_⟩
      have fk : ∀ v : groupHomology (a0 ℤ (A0 3)) (2 * (2 * k) + 1),
          v ∈ d7 (2 * (2 * k) + 1) → v = 0 := by
        intro v hv; change groupHomology.map (A := a0 ℤ (A0 3)) (B := a0 ℤ (A0 3))
          al.toMonoidHom (CategoryTheory.CategoryStruct.id _) (2 * (2 * k) + 1) v = v at hv
        rw [fd (2 * k) v] at hv
        have h3v : (3 : ℤ) • v = 0 := by have := ct (2 * (2 * k)) v; rwa [fa] at this
        have hdvd : ∀ t : ℕ, (3 : ℤ) ∣ ((2 : ℤ) ^ (2 * t + 1) - 2) := fun t => by
          induction t with
          | zero => simp
          | succ r ihr =>
            obtain ⟨q, hq⟩ := ihr; refine ⟨4 * q + 2, ?_⟩
            have : (2 : ℤ) ^ (2 * (r + 1) + 1) = 4 * (2 : ℤ) ^ (2 * r + 1) := by
              rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add]; ring
            linarith
        obtain ⟨q, hq⟩ := hdvd k; have fO : (2 : ℤ) • v = v := by
          rw [show (2 : ℤ) ^ (2 * k + 1) = 2 + q * 3 by linarith,
            add_zsmul, mul_zsmul, h3v, zsmul_zero, add_zero] at hv
          exact hv
        simpa [two_zsmul] using fO
      exact (fk a ha).trans (fk b hb).symm
    have h4 : 2 * (2 * k) + 1 = 4 * k + 1 := by omega
    rw [h4] at fF; obtain ⟨eQ⟩ := fg (2 * k); rw [h4] at eQ
    exact ⟨(fb (4 * k + 1)).symm.trans (eS.trans (fe.trans eQ))⟩
  · obtain ⟨eS⟩ := cL (4 * k + 2); have h4 : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by omega
    have fH : ∀ v : groupHomology (a0 ℤ (A0 3)) (2 * (2 * k + 1) + 1),
        v ∈ d7 (2 * (2 * k + 1) + 1) := by
      intro v; change groupHomology.map (A := a0 ℤ (A0 3)) (B := a0 ℤ (A0 3))
        al.toMonoidHom (CategoryTheory.CategoryStruct.id _) (2 * (2 * k + 1) + 1) v = v
      rw [fd (2 * k + 1) v]
      have h3v : (3 : ℤ) • v = 0 := by have := ct (2 * (2 * k + 1)) v; rwa [fa] at this
      have hdvd : ∀ t : ℕ, (3 : ℤ) ∣ ((2 : ℤ) ^ (2 * t + 2) - 1) := fun t => by
        induction t with
        | zero => exact ⟨1, by norm_num⟩
        | succ r ihr =>
          obtain ⟨q, hq⟩ := ihr; refine ⟨4 * q + 1, ?_⟩
          have : (2 : ℤ) ^ (2 * (r + 1) + 2) = 4 * (2 : ℤ) ^ (2 * r + 2) := by
            rw [show 2 * (r + 1) + 2 = (2 * r + 2) + 2 by omega, pow_add]; ring
          linarith
      obtain ⟨q, hq⟩ := hdvd k; rw [show (2 : ℤ) ^ (2 * k + 2) = 1 + q * 3 by linarith,
        add_zsmul, one_zsmul, mul_zsmul, h3v, zsmul_zero, add_zero]
    obtain ⟨e3⟩ := fi (2 * k + 1)
    let fI : ↥(d7 (2 * (2 * k + 1) + 1)) ≃+ ZMod 3 :=
      { toFun := fun z => e3 z.1
        invFun := fun a => ⟨e3.symm a, fH _⟩
        left_inv := fun z => Subtype.ext (e3.symm_apply_apply z.1)
        right_inv := fun a => e3.apply_symm_apply a
        map_add' := fun a b => map_add e3 a.1 b.1 }
    obtain ⟨eQ⟩ := fg (2 * k + 1); let fp := AddEquiv.prodCongr fI eQ; rw [h4] at fp
    exact ⟨(fb (4 * k + 3)).symm.trans (eS.trans fp)⟩

/-- Affirmative solution to MathOverflow 238770: an infinite group contains two non-isomorphic
finite subgroups whose inclusions induce integral homology isomorphisms in every degree. -/
theorem mathoverflow_238770 :
    ∃ (K G H : Type) (_ : Group K) (_ : Group G) (_ : Group H),
      Infinite K ∧ Finite G ∧ Finite H ∧ ¬ Nonempty (G ≃* H) ∧
      ∃ (f : G →* K) (g : H →* K),
        Function.Injective f ∧ Function.Injective g ∧
          IsIntegralHomologyEquiv f ∧ IsIntegralHomologyEquiv g := by
  obtain ⟨K, G, H, hK, hG, hH, _, fd, fc, fb, _, _, _, _, fa,
    ⟨f, g, hfi, hgi, hfh, hgh, _, _⟩, _⟩ := order_twenty_four_witness_and_homology
  exact ⟨K, G, H, hK, hG, hH, fd, fc, fb, fa, f, g, hfi, hgi, hfh, hgh⟩

section
open CategoryTheory
open LinearMap (ker range)
open LinearEquiv (apply_symm_apply symm_apply_apply)
open Multiplicative (ofAdd toAdd)
open Finset (mem_univ sum_add_distrib sum_neg_distrib sum_sub_distrib univ mem_insert)
open Fintype (card_fin card_prod)
open Nat (card card_eq_fintype_card Coprime)
open SemidirectProduct (mul_left mul_right inv_left range_inl_eq_ker_rightHom rightHom)
open Equiv (Perm swap swap_apply_left)
open ZMod (natCast_eq_zero_iff)
open MonoidHom (fst snd)
private def An (p : ℕ) : AddSubgroup (Fin 5 → ZMod p) where
  carrier := {v | ∑ i : Fin 5, v i = 0}
  add_mem' {a b} ha hb := by
    change ∑ i : Fin 5, (a i + b i) = 0; rw [sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' {a} ha := by change ∑ i : Fin 5, -a i = 0; rw [sum_neg_distrib, ha, neg_zero]
private abbrev Ab (p : ℕ) : Type := Multiplicative (An p)
private def et (p : ℕ) : An p ≃ (Fin 4 → ZMod p) where
  toFun v j := v.1 j.succ
  invFun w := ⟨fCs (-∑ j : Fin 4, w j) w, by
    change ∑ i : Fin 5, fCs (-∑ j : Fin 4, w j) w i = 0; rw [fSU]; simp⟩
  left_inv v := by
    ext i; refine Fin.cases ?_ (fun _ => rfl) i
    have hv : v.1 0 + ∑ j : Fin 4, v.1 j.succ = 0 := by rw [← fSU]; exact v.2
    exact (eq_neg_of_add_eq_zero_left hv).symm
  right_inv w := by ext j; simp
private lemma bi (p : ℕ) [NeZero p] :
    card (Ab p) = p ^ 4 := by
  change card (An p) = p ^ 4; rw [nCC (et p)]; simp [ZMod.card]
private instance zeroSumGrp_finite (p : ℕ) [NeZero p] : Finite (Ab p) :=
  Finite.of_equiv (Fin 4 → ZMod p) (et p).symm
private abbrev Ao : Type := aGp (Fin 5)
private lemma ee : card Ao = 60 := by
  have fb := Subgroup.card_mul_index (aGp (Fin 5))
  change card Ao * card (Perm (Fin 5) ⧸ aGp (Fin 5)) = card (Perm (Fin 5)) at fb
  have fa : fSj (Equiv.Perm.sign : Perm (Fin 5) →* ℤˣ) := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨swap 0 1, Equiv.Perm.sign_swap (by intro h; cases h)⟩
  have hker : (Equiv.Perm.sign : Perm (Fin 5) →* ℤˣ).ker = aGp (Fin 5) := by
    ext σ; simp [Equiv.Perm.mem_alternatingGroup]
  have hq : card (Perm (Fin 5) ⧸ aGp (Fin 5)) = 2 := by
    rw [nCC ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ fa)).toEquiv, card_eq_fintype_card]
    rfl
  have hp : card (Perm (Fin 5)) = 120 := by
    rw [card_eq_fintype_card, Fintype.card_perm, card_fin]; rfl
  rw [hq, hp] at fb; omega
private lemma eb : IsPerfectGroup Ao := by
  rw [IsPerfectGroup]; exact commutator_alternatingGroup_eq_top (by simp)
private def f1 (p : ℕ) (c : Perm (Fin 5)) : An p ≃+ An p where
  toFun v := ⟨fun i => v.1 (c.symm i), by
    change ∑ i : Fin 5, v.1 (c.symm i) = 0; rw [Equiv.sum_comp c.symm v.1]; exact v.2⟩
  invFun v := ⟨fun i => v.1 (c i), by
    change ∑ i : Fin 5, v.1 (c i) = 0; rw [Equiv.sum_comp c v.1]; exact v.2⟩
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' a b := by ext i; rfl
private def be (p : ℕ) : Ao →* MulAut (Ab p) where
  toFun a := AddEquiv.toMultiplicative (f1 p a.1)
  map_one' := by ext v i; rfl
  map_mul' a τ := by ext v i; rfl
private def bs (p : ℕ) (j k : Fin 5) : An p :=
  ⟨fun x => (if x = j then (1 : ZMod p) else 0) - (if x = k then 1 else 0), by
    change ∑ x : Fin 5, ((if x = j then (1 : ZMod p) else 0) - (if x = k then 1 else 0)) = 0
    simp [sum_sub_distrib]⟩
private lemma dx {p : ℕ} (hp : Nat.Prime p) (ff : 3 ≤ p) :
    fIn (be p) := by
  have : Fact p.Prime := ⟨hp⟩
  suffices hker : ∀ c : Ao, be p c = 1 → c = 1 from
    fun a b h => eq_of_mul_inv_eq_one (hker _ (by rw [map_mul, map_inv, h, mul_inv_cancel]))
  intro c d; ext i; by_contra fe; let j : Fin 5 := if i = 0 then 1 else 0; have hij : j ≠ i := by
    by_cases hi : i = 0
    · dsimp [j]; rw [if_pos hi, hi]; intro h; cases h
    · dsimp [j]; rw [if_neg hi]; exact Ne.symm hi
  have fa := cAg (fun e : MulAut (Ab p) => (toAdd (e (ofAdd (bs p i j)))).1 (c.1 i)) d
  change ((if (c.1.symm (c.1 i)) = i then (1 : ZMod p) else 0) -
      (if (c.1.symm (c.1 i)) = j then 1 else 0)) =
    ((if c.1 i = i then 1 else 0) - (if c.1 i = j then 1 else 0)) at fa
  have fb : c.1 i ≠ i := fun h => fe (cAg Fin.val h)
  rw [Equiv.symm_apply_apply, if_pos rfl, if_neg hij.symm, sub_zero, if_neg fb, zero_sub] at fa
  by_cases fd : c.1 i = j
  · rw [if_pos fd] at fa
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = 1 - (-1) := by ring
          _ = 0 := sub_eq_zero.mpr fa
      simpa [one_add_one_eq_two] using this
    have fc := (natCast_eq_zero_iff 2 p).mp h2; have fg := Nat.le_of_dvd (by omega) fc; omega
  · rw [if_neg fd, neg_zero] at fa; exact one_ne_zero fa
private lemma dh {j k a : Fin 5} (fa : j ≠ k) (fb : j ≠ a) :
    swap j a * swap j k ∈ aGp (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap fb, Equiv.Perm.sign_swap fa]
  simp
private lemma bt (p : ℕ) [NeZero p] :
    sCl {x : Ab p | ∃ (y : Ab p) (s : Ao), y⁻¹ * be p s y = x} = ⊤ := by
  let S := sCl {x : Ab p | ∃ (y : Ab p) (s : Ao), y⁻¹ * be p s y = x}
  have ff : ∀ j k : Fin 5, j ≠ k → ofAdd (bs p j k) ∈ S := by
    intro j k hjk; have fl : ∃ i a : Fin 5, i ≠ j ∧ i ≠ k ∧ a ≠ j ∧ a ≠ k ∧ i ≠ a := by
      have fr : ((univ : Finset (Fin 5)).erase j |>.erase k).card = 3 := by
        rw [fCE (Finset.mem_erase.mpr ⟨hjk.symm, mem_univ k⟩), fCE (mem_univ j), Finset.card_fin]
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (((Finset.univ.erase j).erase k)).card)
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [fCE hi]; omega :
          0 < ((((Finset.univ.erase j).erase k).erase i)).card)
      have fq := Finset.mem_erase.mp hi; have fx := Finset.mem_erase.mp fq.2
      have fu := Finset.mem_erase.mp ha; have ft := Finset.mem_erase.mp fu.2
      have fy := Finset.mem_erase.mp ft.2; exact ⟨i, a, fx.1, fq.1, fy.1, ft.1, fu.1.symm⟩
    obtain ⟨i, a, hij, fj, fm, fs, fp⟩ := fl; let b : Perm (Fin 5) := swap j a * swap j k
    let c : Ao := ⟨b, dh hjk fm.symm⟩; refine sSC ⟨ofAdd (bs p i j), c, ?_⟩
    apply mtI; ext x; change -(bs p i j).1 x + (bs p i j).1 (b.symm x) = (bs p j k).1 x
    have fe : ∀ y : Fin 5, b.symm y = (swap j k (swap j a y)) := fun y => by
      change (b⁻¹ : Perm (Fin 5)) y = _; simp [b, mul_inv_rev, Equiv.swap_inv]
    rw [fe x]; dsimp [bs]; by_cases fd : x = i
    · subst fd; simp [eSN hij fj, eSN hij fp, hij, fj]
    · by_cases fc : x = j
      · subst fc; simp [eSN fm fs, fd, fp.symm, fm, hjk]
      · by_cases fg : x = k
        · subst fg; simp [eSN hjk.symm fs.symm, fd, fc, hij.symm]
        · by_cases fo : x = a
          · subst fo; simp [fd, fc, fg, fj.symm, hjk.symm]
          · simp [eSN fc fg, eSN fc fo, fd, fc, fg]
  have fb : ∀ (n : ℕ) {j k : Fin 5}, j ≠ k → ofAdd (n • bs p j k) ∈ S := by
    intro n j k hjk
    have : ofAdd (n • bs p j k) = (ofAdd (bs p j k)) ^ n :=
      rfl
    rw [this]; exact S.pow_mem (ff j k hjk) n
  rw [eq_top_iff]; intro g _; let v : An p := toAdd g
  have fa : v = ∑ t : Fin 4, (v.1 t.succ).val • bs p t.succ 0 := by
    ext x; change v.1 x = (∑ t : Fin 4, ((v.1 t.succ).val • bs p t.succ 0).1) x
    rw [Finset.sum_apply]; refine Fin.cases ?_ (fun s => ?_) x
    · have fi : v.1 0 + ∑ t : Fin 4, v.1 t.succ = 0 := by rw [← fSU]; exact v.2
      have fh : ∀ t : Fin 4, ((v.1 t.succ).val • bs p t.succ 0).1 0 = -v.1 t.succ := fun t => by
        have hd : ((v.1 t.succ).val • bs p t.succ 0).1 0 =
            (v.1 t.succ).val • (bs p t.succ 0).1 0 := rfl
        rw [hd]; dsimp only [bs]
        rw [if_neg (Fin.succ_ne_zero t).symm, if_pos rfl, zero_sub, nsmul_eq_mul, zNV, mul_neg_one]
      simp_rw [fh, sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left fi
    · rw [fSS s]
      · have hd : ((v.1 s.succ).val • bs p s.succ 0).1 s.succ =
            (v.1 s.succ).val • (bs p s.succ 0).1 s.succ := rfl
        rw [hd]; dsimp only [bs]
        rw [if_pos rfl, if_neg (Fin.succ_ne_zero s), sub_zero, nsmul_eq_mul, zNV, mul_one]
      · intro t _ fv; have fw : s.succ ≠ t.succ := fun h => fv (Fin.succ_inj.mp h).symm
        have hd : ((v.1 t.succ).val • bs p t.succ 0).1 s.succ =
            (v.1 t.succ).val • (bs p t.succ 0).1 s.succ := rfl
        rw [hd]; dsimp only [bs]; rw [if_neg fw, if_neg (Fin.succ_ne_zero s), sub_self, smul_zero]
      · exact fun h => absurd (mem_univ s) h
  have hg : g = ofAdd v := rfl; rw [hg, fa]
  have fk : ∀ (A : Finset (Fin 4)),
      ofAdd (∑ t ∈ A, (v.1 t.succ).val • bs p t.succ 0) ∈ S := fun A =>
    Finset.induction_on A (by simp) fun t B htB ih => by
      rw [Finset.sum_insert htB, ofAdd_add]; exact S.mul_mem (fb _ (Fin.succ_ne_zero t)) ih
  exact fk univ
private abbrev Am (p : ℕ) : Type := Ab p ⋊[be p] Ao
private abbrev Ag (r : ℕ) (p : Fin (r + 2) → ℕ) : Type := Ao × (∀ u : Fin (r + 1), Am (p u.succ))
private def bf {r : ℕ} (p : Fin (r + 2) → ℕ) (i : Fin (r + 2)) :
    Ag r p →* Ao := Fin.cases
    (fst Ao _)
    (fun u => SemidirectProduct.rightHom.comp
      ((Pi.evalMonoidHom (fun v : Fin (r + 1) => Am (p v.succ)) u).comp (snd Ao _)))
    i
private lemma bI {r : ℕ} (p : Fin (r + 2) → ℕ) (i : Fin (r + 2)) :
    fSj (bf p i) := by
  classical
  refine Fin.cases ?_ (fun u => ?_) i
  · exact fun s => ⟨(s, 1), rfl⟩
  · refine fun s => ⟨(1, fun v => if h : v = u then h ▸ sdR s else 1), ?_⟩
    simp [bf]
private def cP {c : Type} [DecidableEq c] (F : c → Type) [∀ i, Group (F i)] (i : c) :
    F i →* ∀ j, F j where
  toFun := pMS i
  map_one' := Pi.mulSingle_one i
  map_mul' a b := funext fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.mulSingle_eq_of_ne h]
private lemma eT {b : Type} [Finite b] (F : b → Type) [∀ i, Group (F i)]
    (hF : ∀ i, IsPerfectGroup (F i)) : IsPerfectGroup (∀ i, F i) := by
  classical
  cases nonempty_fintype b
  rw [IsPerfectGroup, eq_top_iff]
  have fa : ∀ (i : b) (a : F i), pMS i a ∈ commutator (∀ j, F j) := fun i a =>
    bW (cP F i) (by rw [hF i]; trivial)
  have fb : ∀ (s : Finset b) (x : ∀ j, F j), (∀ j, j ∉ s → x j = 1) →
      x ∈ commutator (∀ j, F j) := fun s => Finset.induction_on s
      (fun x hx => by
        have h1 : x = 1 := funext fun j => hx j (Finset.notMem_empty j)
        rw [h1]; exact (commutator _).one_mem)
      (fun i t hit ih x hx => by
        have fc : x = pMS i (x i) * Function.update x i 1 := funext fun j => by
          by_cases hji : j = i
          · subst hji; simp
          · simp [Pi.mulSingle_eq_of_ne hji, Function.update_of_ne hji]
        rw [fc]; refine (commutator _).mul_mem (fa i (x i)) (ih _ fun j hj => ?_)
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]
          exact hx j (fun hm => (Finset.mem_insert.mp hm).elim hji hj))
  exact fun x _ => fb univ x fun j hj => absurd (mem_univ j) hj
private lemma cg {r : ℕ} (p : Fin (r + 2) → ℕ) [∀ t, NeZero (p t)] :
    IsPerfectGroup (Ag r p) := e9 eb <| eT _ fun u => cs (be (p u.succ)) eb (bt (p u.succ))
private lemma bG {N P : Type} [Group N] [Group P] [Finite N] [Finite P]
    (a : P →* MulAut N) : card (N ⋊[a] P) = card N * card P := by
  rw [nCC
    { toFun := fun e : N ⋊[a] P => (e.left, e.right)
      invFun := fun q => ⟨q.1, q.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }, Nat.card_prod]
private lemma d9 {r : ℕ} (p : Fin (r + 2) → ℕ)
    (hp : ∀ t, Nat.Prime (p t)) :
    card (Ag r p) = 60 ^ (r + 2) * ∏ u : Fin (r + 1), (p u.succ) ^ 4 := by
  have : ∀ t, NeZero (p t) := fun t => ⟨(hp t).ne_zero⟩
  have : ∀ u : Fin (r + 1), Finite (Am (p u.succ)) := fun u => Finite.of_equiv (Ab (p u.succ) × Ao)
      { toFun := fun q => ⟨q.1, q.2⟩
        invFun := fun e => (e.left, e.right)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_prod, ee, Nat.card_pi]; simp_rw [bG, bi, ee, mul_comm (_ ^ 4) 60]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← mul_assoc, ← pow_succ']
private lemma cu {q : ℕ} (hq : Nat.Prime q) (fa : 7 ≤ q) :
    Coprime q 60 := hq.coprime_iff_not_dvd.mpr fun hd => by
    have h2 : ¬ q ∣ 4 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have h3 : ¬ q ∣ 3 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have h5 : ¬ q ∣ 5 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    rcases hq.dvd_mul.mp (show q ∣ 4 * 15 by simpa using hd) with h | h
    · exact h2 h
    · rcases hq.dvd_mul.mp (show q ∣ 3 * 5 by simpa using h) with h | h
      · exact h3 h
      · exact h5 h
private abbrev A8 {r : ℕ} (p : Fin (r + 2) → ℕ) (i : Fin (r + 2)) : Type :=
  Ab (p 0) ⋊[(be (p 0)).comp (bf p i)] Ag r p
private lemma dy {r : ℕ} (p : Fin (r + 2) → ℕ)
    (hp : ∀ t, Nat.Prime (p t)) (fy : ∀ t, 7 ≤ p t) (fz : fIn p)
    {i j : Fin (r + 2)} (hij : i ≠ j) :
    ¬ Nonempty (A8 p i ≃* A8 p j) := by
  classical
  have : ∀ t, NeZero (p t) := fun t => ⟨(hp t).ne_zero⟩
  have : ∀ u : Fin (r + 1), Finite (Am (p u.succ)) := fun u => Finite.of_equiv (Ab (p u.succ) × Ao)
      ⟨fun q => ⟨q.1, q.2⟩, fun e => (e.left, e.right), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  have : Finite (Ag r p) := inferInstance
  have : ∀ k : Fin (r + 2), Finite (A8 p k) := fun k => Finite.of_equiv (Ab (p 0) × Ag r p)
      ⟨fun q => ⟨q.1, q.2⟩, fun e => (e.left, e.right), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  let fb : ∀ k : Fin (r + 2), Subgroup (A8 p k) := fun _ => (sdL : Ab (p 0) →* _).range
  let fa : ∀ (k : Fin (r + 2)) (u : Fin (r + 1)), Ab (p u.succ) →* A8 p k := fun k u =>
    (sdR : Ag r p →* A8 p k).comp ((MonoidHom.inr Ao _).comp
        ((cP (fun v : Fin (r + 1) => Am (p v.succ)) u).comp sdL))
  let fd : ∀ (k : Fin (r + 2)) (u : Fin (r + 1)), Subgroup (A8 p k) := fun k u => (fa k u).range
  have fi : ∀ (k l : Fin (r + 2)) (u : Fin (r + 1)) (v : Ab (p u.succ)),
      bf p l ((fa k u v).right) = 1 := by
    intro k l u v; refine Fin.cases rfl (fun w => ?_) l
    change (pMS (M := fun t : Fin (r + 1) => Am (p t.succ)) u (sdL v) w).right = 1
    by_cases hwu : w = u
    · subst hwu; simp
    · simp [Pi.mulSingle_eq_of_ne hwu]
  have fl : ∀ k, (fb k).Normal := fun k => by
    rw [show fb k = (sdH : A8 p k →* _).ker from range_inl_eq_ker_rightHom]
    infer_instance
  have fk : ∀ k u, (fd k u).Normal := fun k u => by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨v, rfl⟩ := hx; refine ⟨be (p u.succ) (g.right.2 u).right v, ?_⟩
    have fx : bf p k (g.right * (fa k u v).right * g.right⁻¹) = 1 := by simp [map_mul, map_inv, fi]
    symm; apply sEX
    · simp only [mul_left, mul_right, inv_left]; have hl : (fa k u v).left = 1 := rfl
      have fK : (fa k u ((be (p u.succ)) (g.right.2 u).right v)).left = 1 := rfl
      rw [hl, fK, map_one, mul_one, ← MulAut.mul_apply, ← map_mul]
      change g.left * ((be (p 0)) (bf p k _)) g.left⁻¹ = 1
      rw [fx, map_one, MulAut.one_apply, mul_inv_cancel]
    · apply pEx
      · change g.right.1 * 1 * g.right.1⁻¹ = 1; group
      · funext w; change (g.right.2 w) * ((fa k u v).right.2 w) * (g.right.2 w)⁻¹ =
          (fa k u (be (p u.succ) (g.right.2 u).right v)).right.2 w
        dsimp [fa, cP]; by_cases hwu : w = u
        · subst hwu; simp only [Pi.mulSingle_eq_same]; apply sEX
          · change ((g.right.2 w).left * (be (p w.succ)) (g.right.2 w).right v) *
              (be (p w.succ)) ((g.right.2 w).right * 1)
                ((be (p w.succ)) (g.right.2 w).right⁻¹ (g.right.2 w).left⁻¹) =
              (be (p w.succ)) (g.right.2 w).right v
            simp only [mul_one, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
              MulAut.one_apply]
            have fw : ∀ a b : Ab (p w.succ), a * b = b * a := fun a b => mtI (add_comm _ _)
            rw [fw (g.right.2 w).left, mul_assoc, mul_inv_cancel, mul_one]
          · simp
        · simp [Pi.mulSingle_eq_of_ne hwu]
  have fj : ∀ k, card (A8 p k) = 60 ^ (r + 2) * ∏ t : Fin (r + 2), (p t) ^ 4 := fun k => by
    rw [bG, bi, d9 p hp, Fin.prod_univ_succ (fun t : Fin (r + 2) => (p t) ^ 4)]
    ring
  have fh : ∀ k, card (fb k) = (p 0) ^ 4 := fun k => by
    change card (Set.range (sdL : Ab (p 0) →* A8 p k)) = _; rw [← nCC (Equiv.ofInjective _ sLI), bi]
  have fg : ∀ k u, card (fd k u) = (p u.succ) ^ 4 := fun k u => by
    have fu : fIn (fa k u) := fun a b hab => by
      have h1 := congrFun (cAg Prod.snd (cAg SemidirectProduct.right hab)) u; dsimp [fa, cP] at h1
      simpa using cAg SemidirectProduct.left h1
    change card (Set.range (fa k u)) = _; rw [← nCC (Equiv.ofInjective _ fu), bi]
  have fe : ∀ {G : Type} [Group G] [Finite G] (N H : Subgroup G) [N.Normal]
      {q M : ℕ}, card G = q ^ 4 * M → card N = q ^ 4 → card H = q ^ 4 →
      0 < q → Coprime q M → H = N := by
    intro G _ _ N H _ q M hG hN hH hq fB; have fA : card (G ⧸ N) = M := by
      have hm := Subgroup.card_mul_index N; change card N * card (G ⧸ N) = card G at hm
      rw [hN, hG] at hm; exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hq) hm
    let m : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype; have fP : card m.range ∣ q ^ 4 := by
      rw [← hH]
      exact Subgroup.card_dvd_of_surjective (f := m.rangeRestrict) m.rangeRestrict_surjective
    have fO : card m.range ∣ M := by rw [← fA]; exact Subgroup.card_subgroup_dvd_card m.range
    have h1 : card m.range = 1 :=
      Nat.dvd_one.mp (by rw [← (fB.pow_left 4).gcd_eq_one]; exact Nat.dvd_gcd fP fO)
    have fJ : H ≤ N := by
      intro x hx
      have : Subsingleton m.range := Finite.card_le_one_iff_subsingleton.mp (le_of_eq h1)
      have h0 : m ⟨x, hx⟩ = 1 := cAg Subtype.val (sEl (⟨m ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩ : m.range) 1)
      exact (QuotientGroup.eq_one_iff x).mp h0
    exact Subgroup.eq_of_le_of_card_ge fJ (by rw [hN, hH])
  have fm : ∀ t : Fin (r + 2),
      Coprime (p t) (60 ^ (r + 2) * ∏ s ∈ Finset.univ.erase t, (p s) ^ 4) := fun t =>
    ((cu (hp t) (fy t)).pow_right _).mul_right <| Nat.Coprime.prod_right fun s hs =>
        (((hp t).coprime_iff_not_dvd.mpr fun hd => (Finset.mem_erase.mp hs).1.symm <| fz <|
            (Nat.prime_dvd_prime_iff_eq (hp t) (hp s)).mp hd)).pow_right 4
  have ff : ∀ k (t : Fin (r + 2)), card (A8 p k) =
        (p t) ^ 4 * (60 ^ (r + 2) * ∏ s ∈ Finset.univ.erase t, (p s) ^ 4) := fun k t => by
    rw [fj k, ← Finset.mul_prod_erase univ (fun s => (p s) ^ 4) (mem_univ t)]
    ring
  have fq : ∀ (k : Fin (r + 2)) (g : A8 p k), g ∈ sCz (fb k : Set (A8 p k)) ↔
        bf p k g.right = 1 := by
    intro k g; rw [sMC]; constructor
    · intro hc; apply dx (hp 0) (by have := fy 0; omega)
      ext v : 1; have h1 := cAg SemidirectProduct.left (hc (sdL v) ⟨v, rfl⟩)
      change v * (be (p 0)) (bf p k 1) g.left = g.left * (be (p 0)) (bf p k g.right) v at h1
      rw [map_one, map_one, MulAut.one_apply,
        show v * g.left = g.left * v from mtI (add_comm _ _)] at h1
      exact (mul_left_cancel h1).symm
    · rintro hk h ⟨v, hv⟩; rw [← hv]; apply sEX
      · change v * (be (p 0)) (bf p k 1) g.left = g.left * (be (p 0)) (bf p k g.right) v
        rw [map_one, map_one, MulAut.one_apply, hk, map_one, MulAut.one_apply]
        exact mtI (add_comm _ _)
      · simp
  have fp : ∀ (k : Fin (r + 2)) (u : Fin (r + 1)) (g : A8 p k), g ∈ sCz (fd k u : Set (A8 p k)) ↔
        bf p u.succ g.right = 1 := by
    intro k u g; rw [sMC]; constructor
    · intro hc; apply dx (hp u.succ) (by have := fy u.succ; omega)
      ext v : 1; have h1 := cAg (fun e : A8 p k => (e.right.2 u).left) (hc (fa k u v) ⟨v, rfl⟩)
      change ((fa k u v).right.2 u * g.right.2 u).left =
        (g.right.2 u * (fa k u v).right.2 u).left at h1
      have fM : (fa k u v).right.2 u = sdL v := by simp [fa, cP]
      rw [fM] at h1; change v * (be (p u.succ)) 1 (g.right.2 u).left =
        (g.right.2 u).left * (be (p u.succ)) (g.right.2 u).right v at h1
      rw [map_one, MulAut.one_apply, show v * (g.right.2 u).left = (g.right.2 u).left * v from
        mtI (add_comm _ _)] at h1
      exact (mul_left_cancel h1).symm
    · rintro hu h ⟨v, hv⟩; rw [← hv]; have fC : bf p k (fa k u v).right = 1 := fi k k u v; apply sEX
      · change 1 * (be (p 0)) (bf p k (fa k u v).right) g.left =
          g.left * (be (p 0)) (bf p k g.right) 1
        simp [fC]
      · apply pEx
        · change 1 * g.right.1 = g.right.1 * 1; simp
        · funext w
          change ((fa k u v).right.2 w) * (g.right.2 w) = (g.right.2 w) * ((fa k u v).right.2 w)
          dsimp [fa, cP]; by_cases hwu : w = u
          · subst hwu; simp only [Pi.mulSingle_eq_same]; have fF : (g.right.2 w).right = 1 := hu
            apply sEX
            · change v * (be (p w.succ)) 1 (g.right.2 w).left =
                (g.right.2 w).left * (be (p w.succ)) (g.right.2 w).right v
              rw [fF, map_one, MulAut.one_apply]; exact mtI (add_comm _ _)
            · simp
          · simp [Pi.mulSingle_eq_of_ne hwu]
  let c : Ao := ⟨swap 0 2 * swap 0 1, dh (by intro h; cases h) (by intro h; cases h)⟩
  have n : c ≠ 1 := by
    intro h; have hv : c.1 (0 : Fin 5) = 0 := cAg (fun o : Ao => o.1 (0 : Fin 5)) h
    have h2 : c.1 (0 : Fin 5) = 1 := by
      change swap (0 : Fin 5) 2 (swap (0 : Fin 5) 1 0) = 1
      rw [swap_apply_left, eSN (by intro e; cases e) (by intro e; cases e)]
    rw [h2] at hv; cases hv
  have fo : ∀ (k : Fin (r + 2)) (u : Fin (r + 1)), sCz (fb k : Set (A8 p k)) =
        sCz (fd k u : Set (A8 p k)) ↔ k = u.succ := by
    intro k u; constructor
    · intro heq; by_contra fI; let qb : Ag r p := (1, pMS u (sdR c))
      have fG : bf p u.succ qb = c := by simp [bf, qb]
      have fH : bf p k qb = 1 := by
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨w, rfl⟩
        · rfl
        · have hwu : w ≠ u := fun h => fI (by rw [h])
          simp [bf, qb, Pi.mulSingle_eq_of_ne hwu]
      have fr : (sdR qb : A8 p k) ∈ sCz (fb k : Set (A8 p k)) := (fq k _).mpr fH; rw [heq, fp] at fr
      exact n (fG.symm.trans fr)
    · rintro rfl; ext g; rw [fq, fp]
  rintro ⟨d⟩; have ft : (fb i).map d.toMonoidHom = fb j := by
    have := fl j; refine fe (fb j) ((fb i).map d.toMonoidHom) (ff j 0) (fh j) ?_ (hp 0).pos (fm 0)
    exact (nCC (d.subgroupMap (fb i)).toEquiv).symm.trans (fh i)
  have fs : ∀ u : Fin (r + 1), (fd i u).map d.toMonoidHom = fd j u := fun u => by
    have := fk j u
    refine fe (fd j u) ((fd i u).map d.toMonoidHom)
      (ff j u.succ) (fg j u) ?_ (hp u.succ).pos (fm u.succ)
    exact (nCC (d.subgroupMap (fd i u)).toEquiv).symm.trans (fg i u)
  have fc : ∀ (A : Subgroup (A8 p i)) (B : Subgroup (A8 p j)), A.map d.toMonoidHom = B →
      (sCz (A : Set (A8 p i))).map d.toMonoidHom = sCz (B : Set (A8 p j)) := by
    intro A B fD; ext y; simp only [Subgroup.mem_map, sMC, MulEquiv.coe_toMonoidHom]; constructor
    · rintro ⟨x, hx, rfl⟩ b hb; rw [← fD] at hb; obtain ⟨a, ha, rfl⟩ := hb
      change d a * d x = d x * d a; rw [← map_mul, ← map_mul, hx a ha]
    · intro hy; refine ⟨d.symm y, fun a ha => d.injective ?_, d.apply_symm_apply y⟩
      have hb : d a ∈ B := fD ▸ ⟨a, ha, rfl⟩; simpa [map_mul] using hy (d a) hb
  have fv : ∀ u : Fin (r + 1), i = u.succ ↔ j = u.succ := by
    intro u; rw [← fo i u, ← fo j u]; constructor
    · intro h; rw [← fc _ _ ft, ← fc _ _ (fs u), h]
    · intro h; have h1 := fc _ _ ft; have h2 := fc _ _ (fs u); rw [h] at h1; ext x
      have : d x ∈ (sCz (fb i : Set _)).map d.toMonoidHom ↔
          d x ∈ (sCz (fd i u : Set _)).map d.toMonoidHom := by
        rw [h1, h2]
      simpa [d.injective.eq_iff] using this
  apply hij; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨u, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨v, rfl⟩
    · rfl
    · exact fEl (Fin.succ_ne_zero v ((fv v).mpr rfl).symm)
  · exact ((fv u).mp rfl).symm
private lemma df (m : ℕ) :
    ∃ p : Fin m → ℕ, (∀ t, Nat.Prime (p t) ∧ 7 ≤ p t) ∧ fIn p := by
  let fc : ℕ → ℕ := fun n => Nat.rec (cCh (Nat.exists_infinite_primes 7))
      (fun _ prev => cCh (Nat.exists_infinite_primes (prev + 1))) n
  have fb : ∀ n, Nat.Prime (fc n) := fun n => by
    cases n with
    | zero => exact (chS (Nat.exists_infinite_primes 7)).2
    | succ k => exact (chS (Nat.exists_infinite_primes (fc k + 1))).2
  have fa : StrictMono fc := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (chS (Nat.exists_infinite_primes (fc k + 1))).1
  have fd : ∀ n, 7 ≤ fc n := fun n =>
    le_trans (chS (Nat.exists_infinite_primes 7)).1 (fa.monotone (Nat.zero_le n))
  exact ⟨fun t => fc t.1, fun t => ⟨fb t.1, fd t.1⟩, fun a b hab => fEx (fa.injective hab)⟩
end

/-- For every `r : ℕ`, there exist a countable infinite perfect group `K` and `r + 2` pairwise
non-isomorphic equal-order finite perfect groups embedding into `K` as integral homology and
cohomology equivalences. -/
theorem perfect_family_homology_equiv (r : ℕ) (hr : 2 ≤ r) :
    ∃ (K : Type) (_ : Group K) (G : Fin r → Type) (_ : ∀ i, Group (G i)),
      Countable K ∧ Infinite K ∧ IsPerfectGroup K ∧
      (∀ i : Fin r, Finite (G i) ∧ IsPerfectGroup (G i)) ∧
      (∀ i j : Fin r, Nat.card (G i) = Nat.card (G j)) ∧
      (∀ i j : Fin r, i ≠ j → ¬ Nonempty (G i ≃* G j)) ∧
      ∀ i : Fin r, ∃ (f : G i →* K),
        Function.Injective f ∧ IsIntegralHomologyEquiv f ∧ IsIntegralCohomologyEquiv f := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
  obtain ⟨p, hp, fc⟩ := df (m + 2); have : ∀ t, NeZero (p t) := fun t => ⟨(hp t).1.ne_zero⟩
  have : ∀ u : Fin (m + 1), Finite (Am (p u.succ)) := fun u => Finite.of_equiv (Ab (p u.succ) × Ao)
      ⟨fun q => ⟨q.1, q.2⟩, fun e => (e.left, e.right), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  have : Finite (Ag m p) := inferInstance
  have fg : Nat.Coprime (Nat.card (Ab (p 0))) (Nat.card Ao) := by
    rw [bi, ee]; exact (cu (hp 0).1 (hp 0).2).pow_left 4
  have fh : Nat.Coprime (Nat.card (Ab (p 0))) (Nat.card (Ag m p)) := by
    rw [bi, d9 p (fun t => (hp t).1)]
    refine Nat.Coprime.pow_left 4 <| ((cu (hp 0).1 (hp 0).2).pow_right _).mul_right <|
        Nat.Coprime.prod_right fun u _ => (((hp 0).1.coprime_iff_not_dvd.mpr fun hd =>
            (Fin.succ_ne_zero u).symm <| fc <|
              (Nat.prime_dvd_prime_iff_eq (hp 0).1 (hp u.succ).1).mp hd)).pow_right 4
  obtain ⟨K, fa, ff, fd, fb, fe⟩ := coprime_split_amalgamation_homology_equiv (Ab (p 0)) Ao (Ag m p)
      (be (p 0)) fg fh
  let : Group K := fa
  refine ⟨K, fa, A8 p, fun _ => inferInstance, ff, fd, fb ⟨cg p, bt (p 0)⟩,
    fun i => ⟨Finite.of_equiv (Ab (p 0) × Ag m p)
      ⟨fun q => ⟨q.1, q.2⟩, fun e => (e.left, e.right), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩,
      cs _ (cg p) (by
        rw [eq_top_iff, ← bt (p 0)]; refine Subgroup.closure_mono ?_
        rintro _ ⟨y, s, rfl⟩; obtain ⟨q, rfl⟩ := bI p i s; exact ⟨y, q, rfl⟩)⟩, fun i j => by
      rw [bG, bG], fun i j hij => dy p (fun t => (hp t).1) (fun t => (hp t).2) fc hij,
    fun i => fe (bf p i) (bI p i)⟩

/-- Affirmative solution to the perfect-group variant of MathOverflow 238770, with two
non-isomorphic finite perfect groups of order `126550947600` inside a countable infinite perfect
group inducing integral homology and cohomology isomorphisms in every degree. -/
theorem perfect_pair_mathoverflow_238770 :
    ∃ (K G H : Type) (_ : Group K) (_ : Group G) (_ : Group H),
      Countable K ∧ Infinite K ∧ IsPerfectGroup K ∧
      Finite G ∧ Finite H ∧ IsPerfectGroup G ∧ IsPerfectGroup H ∧
      Nat.card G = 126550947600 ∧ Nat.card H = 126550947600 ∧
      ¬ Nonempty (G ≃* H) ∧
      ∃ (f : G →* K) (g : H →* K),
        Function.Injective f ∧ Function.Injective g ∧
          IsIntegralHomologyEquiv f ∧ IsIntegralHomologyEquiv g ∧
          IsIntegralCohomologyEquiv f ∧ IsIntegralCohomologyEquiv g := by
  let p : Fin 2 → ℕ := ![7, 11]
  have fb : ∀ n : ℕ, 2 ≤ n → (∀ m, 2 ≤ m → m < n → ¬ m ∣ n) → Nat.Prime n :=
    fun n h2 hm => Nat.prime_def_lt'.mpr ⟨h2, hm⟩
  have hp : ∀ t : Fin 2, Nat.Prime (p t) := fun t => by
    rcases (show t = 0 ∨ t = 1 by have := t.2; fin_cases t <;> simp) with rfl | rfl
    · exact fb 7 (by omega) fun m h1 h2 ⟨k, hk⟩ => by
        rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 by omega) with
          rfl | rfl | rfl | rfl | rfl <;> omega
    · exact fb 11 (by omega) fun m h1 h2 ⟨k, hk⟩ => by
        rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10
          by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have fk : ∀ t : Fin 2, 7 ≤ p t := by intro t; fin_cases t <;> simp [p]
  have fj : Function.Injective p := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [p] at hab ⊢
  have : ∀ t, NeZero (p t) := fun t => ⟨(hp t).ne_zero⟩
  have : ∀ u : Fin 1, Finite (Am (p u.succ)) := fun u => Finite.of_equiv (Ab (p u.succ) × Ao)
      ⟨fun q => ⟨q.1, q.2⟩, fun e => (e.left, e.right), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  have : Finite (Ag 0 p) := inferInstance; have fl : p 0 = 7 := rfl; have fv : p 1 = 11 := rfl
  have fd : ∀ i : Fin 2, Nat.card (A8 p i) = 126550947600 := fun i => by
    have : NeZero (p 0) := ⟨(hp 0).ne_zero⟩; rw [bG, bi, d9 p hp, Fin.prod_univ_one]
    change 7 ^ 4 * (60 ^ 2 * 11 ^ 4) = 126550947600; norm_num
  have ft : Nat.Coprime (Nat.card (Ab (p 0))) (Nat.card Ao) := by
    have : NeZero (p 0) := ⟨(hp 0).ne_zero⟩; rw [bi, ee, fl]; norm_num
  have fu : Nat.Coprime (Nat.card (Ab (p 0))) (Nat.card (Ag 0 p)) := by
    have : NeZero (p 0) := ⟨(hp 0).ne_zero⟩; rw [bi, d9 p hp, Fin.prod_univ_one]
    change Nat.Coprime (7 ^ 4) (60 ^ 2 * 11 ^ 4); norm_num
  obtain ⟨K, fe, fi, fh, fg, ff⟩ := coprime_split_amalgamation_homology_equiv (Ab (p 0)) Ao (Ag 0 p)
      (be (p 0)) ft fu
  let : Group K := fe
  have fa : ∀ i : Fin 2, IsPerfectGroup (A8 p i) := fun i => cs _ (cg p) (by
      rw [eq_top_iff, ← bt (p 0)]; refine Subgroup.closure_mono ?_
      rintro _ ⟨y, s, rfl⟩; obtain ⟨q, rfl⟩ := bI p i s; exact ⟨y, q, rfl⟩)
  have fc : ∀ i : Fin 2, Finite (A8 p i) := fun i => Finite.of_equiv (Ab (p 0) × Ag 0 p)
      ⟨fun q => ⟨q.1, q.2⟩, fun e => (e.left, e.right), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  obtain ⟨f, fs, fr, fq⟩ := ff (bf p 0) (bI p 0); obtain ⟨g, fp, fo, fm⟩ := ff (bf p 1) (bI p 1)
  exact ⟨K, A8 p 0, A8 p 1, fe, inferInstance, inferInstance, fi, fh, fg ⟨cg p, bt (p 0)⟩,
    fc 0, fc 1, fa 0, fa 1, fd 0, fd 1, dy p hp fk fj (by intro h; cases h),
    f, g, fs, fp, fr, fo, fq, fm⟩

section
open CategoryTheory
open Quotient (inductionOn₂)
open Subgroup (mem_top)
private noncomputable def dk (G : Type) [Group G] :
    gHo (a0 ℤ G) 1 ≃+ Additive (G ⧸ commutator G) := letI : CommGroup (G ⧸ commutator G) :=
    { (inferInstance : Group (G ⧸ commutator G)) with
      mul_comm := fun a b => inductionOn₂ a b fun x y => QuotientGroup.eq.mpr (by
          have hm := sCM (mem_top y⁻¹) (mem_top x⁻¹); rw [cmD] at hm
          have h : (x * y)⁻¹ * (y * x) = y⁻¹ * x⁻¹ * (y⁻¹)⁻¹ * (x⁻¹)⁻¹ := by group
          rwa [h]) }
  let fa : Abelianization G ≃* G ⧸ commutator G := mRf (G ⧸ commutator G)
  (groupHomology.H1AddEquivOfIsTrivial (a0 ℤ G)).trans
    ((TensorProduct.rid ℤ (Additive (Abelianization G))).toAddEquiv.trans (MulEquiv.toAdditive fa))
end

/-- Groups embedding as integral homology equivalences into a common target share abelianizations,
perfection, and all integral homology groups, and are isomorphic whenever finite and abelian. -/
theorem abelian_rigidity_and_invariants
    {K G H : Type} [Group K] [Group G] [Group H]
    {f : G →* K} {g : H →* K}
    (hf : IsIntegralHomologyEquiv f) (hg : IsIntegralHomologyEquiv g) :
    Nonempty ((G ⧸ commutator G) ≃* (H ⧸ commutator H)) ∧
    (IsPerfectGroup G ↔ IsPerfectGroup K) ∧
    (IsPerfectGroup G ↔ IsPerfectGroup H) ∧
    (∀ n : ℕ, Nonempty (groupHomology (Rep.trivial ℤ G ℤ) n ≃+
      groupHomology (Rep.trivial ℤ H ℤ) n)) ∧
    ((∀ x y : G, x * y = y * x) → (∀ x y : H, x * y = y * x) → Nonempty (G ≃* H)) := by
  have fg : ∀ n : ℕ, groupHomology (a0 ℤ G) n ≅ groupHomology (a0 ℤ H) n := fun n =>
    letI := hf n; letI := hg n
    CategoryTheory.asIso (groupHomology.map (A := a0 ℤ G) (B :=
      a0 ℤ K) f (CategoryTheory.CategoryStruct.id _) n) ≪≫
      (CategoryTheory.asIso (groupHomology.map (A := a0 ℤ H) (B :=
        a0 ℤ K) g (CategoryTheory.CategoryStruct.id _) n)).symm
  have fc : groupHomology (a0 ℤ G) 1 ≃+ groupHomology (a0 ℤ K) 1 := letI := hf 1
    (CategoryTheory.asIso (groupHomology.map (A := a0 ℤ G) (B :=
      a0 ℤ K) f (CategoryTheory.CategoryStruct.id _) 1)).toLinearEquiv
      |>.toAddEquiv
  have fe : ∀ n : ℕ, groupHomology (a0 ℤ G) n ≃+ groupHomology (a0 ℤ H) n :=
    fun n => (fg n).toLinearEquiv.toAddEquiv
  let fi : (G ⧸ commutator G) ≃* (H ⧸ commutator H) := MulEquiv.toAdditive.symm
      ((dk G).symm.trans ((fe 1).trans (dk H)))
  let ff : (G ⧸ commutator G) ≃* (K ⧸ commutator K) := MulEquiv.toAdditive.symm
      ((dk G).symm.trans (fc.trans (dk K)))
  have fa : ∀ {A : Type} [Group A], IsPerfectGroup A ↔ Subsingleton (A ⧸ commutator A) := by
    intro A _; rw [IsPerfectGroup]; constructor
    · intro h; refine ⟨fun u v => Quotient.inductionOn₂ u v fun a b => Quotient.sound ?_⟩
      exact QuotientGroup.leftRel_apply.mpr (by rw [h]; trivial)
    · intro hs; rw [eq_top_iff]; intro a _
      exact (QuotientGroup.eq_one_iff a).mp (Subsingleton.elim _ _)
  have fb : ∀ {A : Type} [Group A], (∀ x y : A, x * y = y * x) → (A ≃* (A ⧸ commutator A)) := by
    intro A _ fd; have fh : commutator A = ⊥ := by
      rw [eq_bot_iff, commutator_eq_closure, Subgroup.closure_le]; rintro _ ⟨x, y, rfl⟩
      have h1 : x * y * x⁻¹ * y⁻¹ = 1 := by rw [fd x y]; group
      exact Subgroup.mem_bot.mpr (commutatorElement_def x y ▸ h1)
    refine MulEquiv.ofBijective (QuotientGroup.mk' (commutator A))
      ⟨fun a b hab => ?_, QuotientGroup.mk'_surjective _⟩
    have h1 : a⁻¹ * b ∈ commutator A := (QuotientGroup.eq.mp hab); rw [fh, Subgroup.mem_bot] at h1
    exact eq_of_inv_mul_eq_one h1
  exact ⟨⟨fi⟩, by rw [fa, fa]; exact ff.toEquiv.subsingleton_congr,
    by rw [fa, fa]; exact fi.toEquiv.subsingleton_congr, fun n => ⟨fe n⟩,
    fun hG hH => ⟨(fb hG).trans (fi.trans (fb hH).symm)⟩⟩

section
open CategoryTheory
open LinearMap (ker)
open LinearEquiv (apply_symm_apply)
open Finset (mem_singleton card_singleton card_le_univ)
open Nat (card card_eq_fintype_card Coprime)
open Subgroup (mem_top)
private lemma ca
    {N S Q : Type} [Group N] [Group S] [Group Q] [Finite N] [Finite S] [Finite Q]
    (ρ : S →* MulAut N) (fD : Coprime (card N) (card Q))
    (c d : Q →* S) (j : fSj c) (p : fSj d)
    (fP : ¬ Nonempty ((N ⋊[ρ.comp c] Q) ≃* (N ⋊[ρ.comp d] Q))) :
    24 ≤ card (N ⋊[ρ.comp c] Q) ∧ 24 ≤ card (N ⋊[ρ.comp d] Q) := by
  rw [bG, bG, and_self]; by_contra hlt
  push Not at hlt
  apply fP
  have fa : (∃ α : Q ≃* Q, ∀ q : Q, d (α q) = c q) →
      Nonempty ((N ⋊[ρ.comp c] Q) ≃* (N ⋊[ρ.comp d] Q)) := by
    rintro ⟨α, gs⟩
    refine ⟨{
      toFun := fun e => ⟨e.left, α e.right⟩
      invFun := fun e => ⟨e.left, α.symm e.right⟩
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp
      map_mul' := fun a b => by ext <;> simp [gs] }⟩
  have fc : (∀ s : S, ρ s = 1) → Nonempty ((N ⋊[ρ.comp c] Q) ≃* (N ⋊[ρ.comp d] Q)) := fun gr =>
    ⟨{ toFun := fun e => ⟨e.left, e.right⟩
       invFun := fun e => ⟨e.left, e.right⟩
       left_inv := fun ⟨_, _⟩ => rfl
       right_inv := fun ⟨_, _⟩ => rfl
       map_mul' := fun a b => by ext <;> simp [gr] }⟩
  have fb : card S = card Q → Nonempty ((N ⋊[ρ.comp c] Q) ≃* (N ⋊[ρ.comp d] Q)) := by
    intro fC
    cases nonempty_fintype Q; cases nonempty_fintype S
    rw [card_eq_fintype_card, card_eq_fintype_card] at fC
    have gp : fBj c := (Fintype.bijective_iff_surjective_and_card c).mpr ⟨j, fC.symm⟩
    have gn : fBj d := (Fintype.bijective_iff_surjective_and_card d).mpr ⟨p, fC.symm⟩
    let i : Q ≃* S := mBj c gp; let l : Q ≃* S := mBj d gn
    exact fa ⟨i.trans l.symm, fun q => l.apply_symm_apply (i q)⟩
  have fx : 0 < card N := Nat.card_pos; have fw : 0 < card S := Nat.card_pos
  have fm : 0 < card Q := Nat.card_pos
  have fh : card S ∣ card Q := Subgroup.card_dvd_of_surjective (f := c) j; by_cases fX : card N ≤ 2
  · refine fc fun s => ?_
    ext x; by_cases hx : x = 1
    · subst hx; simp
    · have fA : ρ s x ≠ 1 := fun h => hx ((ρ s).injective (by simpa using h))
      cases nonempty_fintype N
      rw [card_eq_fintype_card] at fX; by_contra fs
      classical
      have h3 : ({1, x, ρ s x} : Finset N).card = 3 := by
        have fZ : (1 : N) ∉ ({x, ρ s x} : Finset N) := by simp [Ne.symm hx, Ne.symm fA]
        have fY : x ∉ ({ρ s x} : Finset N) := fun hm => fs (Finset.mem_singleton.mp hm).symm
        rw [fCI fZ, fCI fY, card_singleton]
      have hle : ({1, x, ρ s x} : Finset N).card ≤ Fintype.card N := card_le_univ _; omega
  · by_cases fV : card S = 1
    · have : Subsingleton S := Finite.card_le_one_iff_subsingleton.mp (le_of_eq fV)
      exact fa ⟨mRf Q, fun _ => sEl _ _⟩
    · have g6 : 3 ≤ card N := by omega
      have fU : 2 ≤ card S := by omega
      have g3 : card Q ≤ 7 := by nlinarith
      have g4 : 2 ≤ card Q := le_trans fU (Nat.le_of_dvd fm fh); by_cases fI : card S = card Q
      · exact fb fI
      · obtain ⟨k, hk⟩ := fh
        have hk2 : 2 ≤ k := by
          rcases k with _ | _ | k
          · omega
          · exfalso; apply fI; omega
          · omega
        have fu : (card Q = 4 ∧ card S = 2) ∨ card Q = 6 := by
          have fG : card S * k ≤ 7 := by omega
          have g2 : card S ≤ 3 := by nlinarith
          have g1 : k ≤ 3 := by nlinarith
          interval_cases (card S) <;> interval_cases k <;> omega
        rcases fu with ⟨fy, fk⟩ | fW
        · have fd : ∀ {A : Type} [Group A] [Finite A], 1 < card A → ∃ a : A, a ≠ 1 := by
            intro A _ _ h1; by_contra fo; push Not at fo
            have : Subsingleton A := ⟨fun u v => (fo u).trans (fo v).symm⟩
            have hle : card A ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr this; omega
          have fF : ∀ s : S, s * s = 1 := by
            intro s
            cases nonempty_fintype S
            have h := pow_card_eq_one (x := s); rw [← card_eq_fintype_card, fk, sq] at h; exact h
          have fl : ∀ a b : S, a ≠ 1 → b ≠ 1 → a = b := by
            intro a b ha hb; by_contra hab
            classical
            cases nonempty_fintype S
            rw [card_eq_fintype_card] at fk; have h3 : ({1, a, b} : Finset S).card = 3 := by
              rw [fCI (by simp [Ne.symm ha, Ne.symm hb]), fCI (by simp [hab]), card_singleton]
            have hle := card_le_univ ({1, a, b} : Finset S); omega
          by_cases fe : ∃ g : Q, g * g ≠ 1
          · obtain ⟨g, fH⟩ := fe; have fT : g ≠ 1 := fun h => fH (by simp [h])
            have fp : orderOf g = 4 := by
              have hd : orderOf g ∣ 4 := by rw [← fy]; exact orderOf_dvd_natCard g
              have h1 : orderOf g ≠ 1 := fun h => fT (orderOf_eq_one_iff.mp h)
              have h2 : orderOf g ≠ 2 := fun h => fH (by rw [← sq, ← h, pow_orderOf_eq_one])
              have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by omega) hd
              have fO : 0 < orderOf g := Nat.pos_of_dvd_of_pos hd (by omega)
              interval_cases (orderOf g) <;> omega
            have fq : ∀ q : Q, ∃ m : ℕ, g ^ m = q := by
              have fz : Subgroup.zpowers g = ⊤ :=
                Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, fp, fy])
              intro q; obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (fz ▸ mem_top q)
              refine ⟨(z % 4).toNat, ?_⟩
              have hz : (↑((z % 4).toNat) : ℤ) = z % (orderOf g : ℤ) := by
                rw [fp]; exact Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
              rw [← zpow_natCast, hz, zpow_mod_orderOf]
            have gj : ∀ (π : Q →* S), fSj π → π g ≠ 1 := by
              intro π gq h0; obtain ⟨s, hs⟩ := fd (A := S) (by omega); obtain ⟨q, rfl⟩ := gq s
              obtain ⟨m, rfl⟩ := fq q; exact hs (by rw [map_pow, h0, one_pow])
            have fr : d g = c g := fl _ _ (gj d p) (gj c j); refine fa ⟨mRf Q, fun q => ?_⟩
            obtain ⟨m, rfl⟩ := fq q; simp [map_pow, fr]
          · push Not at fe
            have ft : ∀ a b : Q, a * b = b * a := fun a b => by
              have h1 : a * b * (a * b) = 1 := fe (a * b)
              have ha : a⁻¹ = a := inv_eq_of_mul_eq_one_right (fe a)
              have hb : b⁻¹ = b := inv_eq_of_mul_eq_one_right (fe b)
              calc a * b = (a * b)⁻¹ := (inv_eq_of_mul_eq_one_right h1).symm
                _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
                _ = b * a := by rw [ha, hb]
            have ff : ∀ (π : Q →* S), fSj π → ∃ u : Q, u ≠ 1 ∧ π u = 1 := by
              intro π gq; have hc : card π.ker = 2 := by
                have hm := Subgroup.card_mul_index π.ker; have hi : π.ker.index = 2 := by
                  rw [← fk]; exact nCC (QuotientGroup.quotientKerEquivOfSurjective π gq).toEquiv
                rw [hi, fy] at hm; omega
              obtain ⟨u, hu⟩ := fd (A := π.ker) (by omega); exact ⟨u.1, fun h => hu (sbE h), u.2⟩
            obtain ⟨gg, ga⟩ := fd (A := S) (by omega); obtain ⟨gf, gm, g9⟩ := ff c j
            obtain ⟨gc, g8⟩ := j gg; obtain ⟨gd, gk, g7⟩ := ff d p; obtain ⟨gb, w⟩ := p gg
            have fj : ∀ (u v : Q) (π : Q →* S), u ≠ 1 → π u = 1 → π v = gg →
                fBj (fun ab : Bool × Bool =>
                  (if ab.1 then u else 1) * (if ab.2 then v else 1)) := by
              intro u v π hu fM fK
              cases nonempty_fintype Q
              have fi : Fintype.card (Bool × Bool) = Fintype.card Q := by
                rw [← card_eq_fintype_card (α := Q), fy]; rfl
              refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, fi⟩
              rintro ⟨r, n⟩ ⟨o, t⟩ heq; have hb : n = t := by
                have hp := cAg π heq
                cases n <;> cases t <;> cases r <;> cases o <;>
                  simp [fM, fK, ga, ga.symm] at hp ⊢
              subst hb
              have fB : (if r then u else 1) = (if o then u else 1) := mul_right_cancel heq
              cases r <;> cases o <;> simp [hu, hu.symm] at fB ⊢
            let gi := fun ab : Bool × Bool => (if ab.1 then gf else 1) * (if ab.2 then gc else 1)
            let gh := fun ab : Bool × Bool => (if ab.1 then gd else 1) * (if ab.2 then gb else 1)
            have fg : ∀ (u v : Q),
                let fn := fun ab : Bool × Bool => (if ab.1 then u else 1) * (if ab.2 then v else 1)
                ∀ x y : Bool × Bool, fn (xor x.1 y.1, xor x.2 y.2) = fn x * fn y := by
              intro u v fn ⟨r, n⟩ ⟨o, t⟩
              have hstep : fn (r, n) * fn (o, t) = ((if r then u else 1) * (if o then u else 1)) *
                  ((if n then v else 1) * (if t then v else 1)) := by
                dsimp [fn]; rw [mul_assoc, ← mul_assoc (if n then v else 1),
                  ft (if n then v else 1) (if o then u else 1)]
                simp [mul_assoc]
              rw [hstep]; dsimp [fn]; congr 1
              · cases r <;> cases o <;> simp [fe u]
              · cases n <;> cases t <;> simp [fe v]
            let i := Equiv.ofBijective gi (fj gf gc c gm g9 g8)
            let l := Equiv.ofBijective gh (fj gd gb d gk g7 w)
            refine fa ⟨{
              toEquiv := i.symm.trans l
              map_mul' := fun x y => by
                obtain ⟨a, rfl⟩ : ∃ a, i a = x := ⟨i.symm x, i.apply_symm_apply x⟩
                obtain ⟨b, rfl⟩ : ∃ b, i b = y := ⟨i.symm y, i.apply_symm_apply y⟩
                have fS : i (xor a.1 b.1, xor a.2 b.2) = i a * i b := fg gf gc a b
                have fQ : l (xor a.1 b.1, xor a.2 b.2) = l a * l b := fg gd gb a b
                simp [← fS, fQ] }, fun q => by
                obtain ⟨⟨a, b⟩, rfl⟩ : ∃ ab, i ab = q := ⟨i.symm q, i.apply_symm_apply q⟩
                have fJ : (i.symm.trans l) (i (a, b)) = gh (a, b) := by simp; rfl
                change d ((i.symm.trans l) (i (a, b))) = c (gi (a, b)); rw [fJ]
                cases a <;> cases b <;> simp [gi, gh, g9, g8, g7, w]⟩
        · rw [fW] at fD hlt; have g5 : card N ≤ 3 := by omega
          have fv : card N = 3 := by omega
          rw [fv] at fD; norm_num at fD
end

/-- Sharp order-`24` minimality: any non-isomorphic finite coprime semidirect products
`N ⋊[ρ.comp π₁] Q` and `N ⋊[ρ.comp π₂] Q` with surjective `π₁, π₂ : Q →* S` have order `≥ 24`. -/
theorem coprime_semidirect_min_order_twenty_four
    (N S Q : Type) [Group N] [Group S] [Group Q] [Finite N] [Finite S] [Finite Q]
    (ρ : S →* MulAut N) (hNQ : Nat.Coprime (Nat.card N) (Nat.card Q))
    (π₁ π₂ : Q →* S) (hπ₁ : Function.Surjective π₁) (hπ₂ : Function.Surjective π₂)
    (hne : ¬ Nonempty ((N ⋊[ρ.comp π₁] Q) ≃* (N ⋊[ρ.comp π₂] Q))) :
    24 ≤ Nat.card (N ⋊[ρ.comp π₁] Q) ∧ 24 ≤ Nat.card (N ⋊[ρ.comp π₂] Q) := by
  exact ca ρ hNQ π₁ π₂ hπ₁ hπ₂ hne

section
open CategoryTheory
open groupCohomology (iCocycles_mk)
open Fin (contractNth)
private structure Aj where
  a : ZMod 4
  b : ZMod 2
private def aB (b : ZMod 2) : ZMod 4 := if b = 0 then 1 else -1
private lemma ek (c a : ZMod 2) :
    aB (c + a) = aB c * aB a := by
  fin_cases c <;> fin_cases a <;> rfl
private def ak (c a : ZMod 2) : ZMod 4 := if c = 1 ∧ a = 1 then 2 else 0
private lemma ay (u : ZMod 2) : u = 0 ∨ u = 1 := by
  have hv := u.val_lt; have heq := zNV u; rcases (show u.val = 0 ∨ u.val = 1 by omega) with h | h
  · exact Or.inl (by rw [← heq, h]; rfl)
  · exact Or.inr (by rw [← heq, h]; rfl)
private lemma bP (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  have hv := a.val_lt; have heq := zNV a
  rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 by omega) with h | h | h | h
  · exact Or.inl (by rw [← heq, h]; rfl)
  · exact Or.inr (Or.inl (by rw [← heq, h]; rfl))
  · exact Or.inr (Or.inr (Or.inl (by rw [← heq, h]; rfl)))
  · exact Or.inr (Or.inr (Or.inr (by rw [← heq, h]; rfl)))
private lemma Aj.ext {x y : Aj} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl
private instance : Group Aj where
  mul x y := ⟨x.a + aB x.b * y.a + ak x.b y.b, x.b + y.b⟩
  one := ⟨0, 0⟩
  inv x := ⟨-aB x.b * x.a + ak x.b x.b, x.b⟩
  mul_assoc x y z := by
    rcases x with ⟨h, d⟩; rcases y with ⟨g, c⟩; rcases z with ⟨f, e⟩
    apply Aj.ext
    · change (h + aB d * g + ak d c) + aB (d + c) * f + ak (d + c) e =
        h + aB d * (g + aB c * f + ak c e) + ak d (c + e)
      rw [ek]; have hc : ak d c + ak (d + c) e = aB d * ak c e + ak d (c + e) := by
        rcases ay d with rfl | rfl <;> rcases ay c with rfl | rfl <;>
          rcases ay e with rfl | rfl <;> rfl
      linear_combination hc
    · exact add_assoc d c e
  one_mul x := by
    rcases x with ⟨a, b⟩; apply Aj.ext
    · change 0 + aB 0 * a + ak 0 b = a; simp [aB, ak]
    · exact zero_add b
  mul_one x := by
    rcases x with ⟨a, b⟩; apply Aj.ext
    · change a + aB b * 0 + ak b 0 = a
      have hc : ak b 0 = 0 := by rcases ay b with rfl | rfl <;> rfl
      simp [hc]
    · exact add_zero b
  inv_mul_cancel x := by
    rcases x with ⟨a, b⟩; apply Aj.ext
    · change (-aB b * a + ak b b) + aB b * a + ak b b = 0
      have hc : ak b b + ak b b = 0 := by rcases ay b with rfl | rfl <;> rfl
      linear_combination hc
    · change b + b = 0; rcases ay b with rfl | rfl <;> rfl
private structure A6 where
  a : ZMod 4
  b : ZMod 2
  c : ZMod 2
private lemma A6.ext {x y : A6} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) :
    x = y := by
  cases x; cases y; cases ha; cases hb; cases hc; rfl
private instance : Group A6 where
  mul x y := ⟨x.a + aB x.b * y.a + ak x.c y.c, x.b + y.b, x.c + y.c⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-aB x.b * x.a + ak x.c x.c, x.b, x.c⟩
  mul_assoc x y z := by
    rcases x with ⟨k, g, f⟩; rcases y with ⟨j, h, d⟩; rcases z with ⟨i, l, e⟩
    apply A6.ext
    · change (k + aB g * j + ak f d) + aB (g + h) * i + ak (f + d) e =
        k + aB g * (j + aB h * i + ak d e) + ak f (d + e)
      rw [ek]; have hc : ak f d + ak (f + d) e = aB g * ak d e + ak f (d + e) := by
        rcases ay g with rfl | rfl <;> rcases ay f with rfl | rfl <;>
          rcases ay d with rfl | rfl <;> rcases ay e with rfl | rfl <;> rfl
      linear_combination hc
    · exact add_assoc g h l
    · exact add_assoc f d e
  one_mul x := by
    rcases x with ⟨a, b, c⟩; apply A6.ext
    · change 0 + aB 0 * a + ak 0 c = a; simp [aB, ak]
    · exact zero_add b
    · exact zero_add c
  mul_one x := by
    rcases x with ⟨a, b, c⟩; apply A6.ext
    · change a + aB b * 0 + ak c 0 = a
      have hc : ak c 0 = 0 := by rcases ay c with rfl | rfl <;> rfl
      simp [hc]
    · exact add_zero b
    · exact add_zero c
  inv_mul_cancel x := by
    rcases x with ⟨a, b, c⟩; apply A6.ext
    · change (-aB b * a + ak c c) + aB b * a + ak c c = 0
      have hc : ak c c + ak c c = 0 := by rcases ay c with rfl | rfl <;> rfl
      linear_combination hc
    · change b + b = 0; rcases ay b with rfl | rfl <;> rfl
    · change c + c = 0; rcases ay c with rfl | rfl <;> rfl
private abbrev Ak : Type := Aj × Multiplicative (ZMod 2)
private def Ai (G : Type) [Group G] : Prop :=
  ∃ a : G → ZMod 2, (∀ x y : G, a (x * y) = a x + a y) ∧ (∃ x : G, a x ≠ 0) ∧
    ∃ b : G → G → ZMod 2, ∀ x y z : G, b y z + b (x * y) z + b x (y * z) + b x y = a x * a y * a z
private lemma bw {G K : Type} [Group G] [Group K]
    {f : G →* K} (hf : IsIntegralHomologyEquiv f) :
    Ai G ↔ Ai K := by
  have h1 : IsIso (gCm (A := a0 (ZMod 2) K) (B := a0 (ZMod 2) G) f (𝟙 _) 1) := bj (ZMod 2) hf 1
  have h3 : IsIso (gCm (A := a0 (ZMod 2) K) (B := a0 (ZMod 2) G) f (𝟙 _) 3) := bj (ZMod 2) hf 3
  have fb : ∀ a : ZMod 2, a + a = 0 := fun a => by rcases ay a with rfl | rfl <;> rfl
  have fw : ∀ a : ZMod 2, -a = a := fun a => neg_eq_iff_add_eq_zero.mpr (fb a)
  have fl : ∀ r : ℕ, (-1 : ZMod 2) ^ r = 1 := fun r => by rw [fw 1, one_pow]
  have fj : ∀ (H : Type) [Group H] (x : H) (a : ZMod 2),
      (Representation.trivial (ZMod 2) H (ZMod 2) x) a = a := fun _ _ _ _ => rfl
  have fy : ∀ (H : Type) [Group H] (u : (Fin 0 → H) → ZMod 2), iCcD (a0 (ZMod 2) H) 0 u = 0 := by
    intro H _ u; ext g; rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_one]
    change (Representation.trivial (ZMod 2) H (ZMod 2) (g 0)) (u (fun i => g i.succ)) +
      (-1 : ZMod 2) ^ (0 + 1) • u (contractNth 0 (· * ·) g) = 0
    rw [fj, fl, one_smul, sEl (fun i : Fin 0 => g i.succ) (contractNth 0 (· * ·) g), fb]
  have fi : ∀ (H : Type) [Group H] (l : (Fin 1 → H) → ZMod 2) (x y : H),
      iCcD (a0 (ZMod 2) H) 1 l ![x, y] = l (fun _ => y) + l (fun _ => x * y) + l (fun _ => x) := by
    intro H _ l x y; rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two]
    simp only [fj, fl, one_smul]
    have hc0 : (fun i : Fin 1 => (![x, y] : Fin 2 → H) i.succ) = fun _ => y :=
      funext fun i => by rw [sEl i 0]; rfl
    have hc1 : contractNth 0 (· * ·) ![x, y] = fun _ => x * y :=
      funext fun i => by rw [sEl i 0]; rfl
    have hc2 : contractNth 1 (· * ·) ![x, y] = fun _ => x :=
      funext fun i => by rw [sEl i 0]; rfl
    rw [hc0, hc1, hc2]; ring
  have fd : ∀ (H : Type) [Group H] (l : (Fin 1 → H) → ZMod 2), iCcD (a0 (ZMod 2) H) 1 l = 0 ↔
        ∀ x y : H, l (fun _ => x * y) = l (fun _ => x) + l (fun _ => y) := by
    intro H _ l; constructor
    · intro h x y
      have fC : l (fun _ => y) + l (fun _ => x * y) + l (fun _ => x) = 0 := by
        rw [← fi]; exact congrFun h ![x, y]
      have h' := cAg (· + (l (fun _ => x) + l (fun _ => y))) fC
      have fr : l (fun _ => y) + l (fun _ => x * y) + l (fun _ => x) +
          (l (fun _ => x) + l (fun _ => y)) = l (fun _ => x * y) := by
        calc _ = l (fun _ => x * y) + (l (fun _ => x) + l (fun _ => x)) +
              (l (fun _ => y) + l (fun _ => y)) := by ring
          _ = _ := by rw [fb, fb, add_zero, add_zero]
      exact (fr.symm.trans h').trans (zero_add _)
    · intro h; ext g; rw [show g = ![g 0, g 1] from funext fun i => by fin_cases i <;> rfl, fi, h]
      calc l (fun _ => g 1) + (l (fun _ => g 0) + l (fun _ => g 1)) + l (fun _ => g 0)
          = (l (fun _ => g 0) + l (fun _ => g 0)) + (l (fun _ => g 1) + l (fun _ => g 1)) := by ring
        _ = 0 := by rw [fb, fb, add_zero]
  have fe : ∀ (H : Type) [Group H] (u : (Fin 2 → H) → ZMod 2) (x y z : H),
      iCcD (a0 (ZMod 2) H) 2 u ![x, y, z] =
        u ![y, z] + u ![x * y, z] + u ![x, y * z] + u ![x, y] := by
    intro H _ u x y z; rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_three]
    simp only [fj, fl, one_smul, Matrix.cons_val_zero]
    have h0 : (fun i : Fin 2 => (![x, y, z] : Fin 3 → H) i.succ) = ![y, z] := by
      ext i; fin_cases i <;> rfl
    have h1 : contractNth 0 (· * ·) ![x, y, z] = ![x * y, z] := by ext i; fin_cases i <;> rfl
    have h2 : contractNth 1 (· * ·) ![x, y, z] = ![x, y * z] := by ext i; fin_cases i <;> rfl
    have h3 : contractNth 2 (· * ·) ![x, y, z] = ![x, y] := by ext i; fin_cases i <;> rfl
    rw [h0, h1, h2, h3]; ring
  have fa : ∀ (H : Type) [Group H] (j : H → ZMod 2), (∀ x y : H, j (x * y) = j x + j y) →
      iCcD (a0 (ZMod 2) H) 3 (fun g : Fin 3 → H => j (g 0) * j (g 1) * j (g 2)) = 0 := by
    intro H _ j fZ; ext g; rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_four]
    simp only [fj, fl, one_smul]
    have hc0 : contractNth 0 (· * ·) g = ![g 0 * g 1, g 2, g 3] := by ext i; fin_cases i <;> rfl
    have hc1 : contractNth 1 (· * ·) g = ![g 0, g 1 * g 2, g 3] := by ext i; fin_cases i <;> rfl
    have hc2 : contractNth 2 (· * ·) g = ![g 0, g 1, g 2 * g 3] := by ext i; fin_cases i <;> rfl
    have fF : contractNth 3 (· * ·) g = ![g 0, g 1, g 2] := by ext i; fin_cases i <;> rfl
    rw [hc0, hc1, hc2, fF]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      show ∀ a b c : H, (![a, b, c] : Fin 3 → H) 2 = c from fun _ _ _ => rfl,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = (3 : Fin 4) from rfl, fZ]
    calc j (g 1) * j (g 2) * j (g 3) + ((j (g 0) + j (g 1)) * j (g 2) * j (g 3) +
         j (g 0) * (j (g 1) + j (g 2)) * j (g 3) + j (g 0) * j (g 1) * (j (g 2) + j (g 3)) +
         j (g 0) * j (g 1) * j (g 2))
        = (j (g 1) * j (g 2) * j (g 3) + j (g 1) * j (g 2) * j (g 3)) +
          (j (g 0) * j (g 2) * j (g 3) + j (g 0) * j (g 2) * j (g 3)) +
          (j (g 0) * j (g 1) * j (g 3) + j (g 0) * j (g 1) * j (g 3)) +
          (j (g 0) * j (g 1) * j (g 2) + j (g 0) * j (g 1) * j (g 2)) := by ring
      _ = 0 := by simp only [fb]
  have fc : ∀ (H : Type) [Group H] (m : ℕ) (l : (Fin (m + 1) → H) → ZMod 2)
      (fP : iCcD (a0 (ZMod 2) H) (m + 1) l = 0),
      groupCohomology.π (a0 (ZMod 2) H) (m + 1) (cMk l fP) = 0 ↔ ∃ u : (Fin m → H) → ZMod 2,
          iCcD (a0 (ZMod 2) H) m u = l := by
    intro H _ m l fP; let C := iCc (a0 (ZMod 2) H); have fs := bg (C.sc (m + 1)) (cMk l fP)
    change groupCohomology.π (a0 (ZMod 2) H) (m + 1) _ = 0 ↔ _ at fs; rw [fs]
    have hp : (ComplexShape.up ℕ).prev (m + 1) = m := by simp
    have fz : (C.sc (m + 1)).iCycles (cMk l fP) = l :=
      iCocycles_mk (A := a0 (ZMod 2) H) (n := m + 1) l fP
    let e : (C.sc (m + 1)).X₁ ≅ C.X m := C.XIsoOfEq hp
    refine ⟨fun ⟨y, hy⟩ => ⟨e.hom y, ?_⟩, fun ⟨u, w⟩ => ⟨e.inv u, ?_⟩⟩
    · have hd : C.d m (m + 1) (e.hom y) = (C.sc (m + 1)).f y :=
        lcf ((C.XIsoOfEq_hom_comp_d hp (m + 1))) y
      have fD : iCcD (a0 (ZMod 2) H) m = C.d m (m + 1) := (cDD (a0 (ZMod 2) H) m).symm
      rw [fD, hd, hy, fz]
    · have hd : (C.sc (m + 1)).f (e.inv u) = C.d m (m + 1) u :=
        lcf ((C.XIsoOfEq_inv_comp_d hp (m + 1))) u
      rw [hd, cDD, w, fz]
  have fg : ∀ (m : ℕ) (ψ : (Fin (m + 1) → K) → ZMod 2) (fO : iCcD (a0 (ZMod 2) K) (m + 1) ψ = 0)
      (fK : iCcD (a0 (ZMod 2) G) (m + 1) (fun g => ψ (f ∘ g)) = 0),
      gCm (A := a0 (ZMod 2) K) (B := a0 (ZMod 2) G) f (𝟙 _) (m + 1)
        (groupCohomology.π (a0 (ZMod 2) K) (m + 1) (cMk ψ fO)) =
      groupCohomology.π (a0 (ZMod 2) G) (m + 1) (cMk (fun g => ψ (f ∘ g)) fK) := by
    intro m ψ fO fK
    have fB := lcf ((groupCohomology.π_map (A := a0 (ZMod 2) K) (B := a0 (ZMod 2) G)
        f (𝟙 _) (m + 1))) (cMk ψ fO)
    refine fB.trans (cAg (groupCohomology.π (a0 (ZMod 2) G) (m + 1)).hom ?_)
    apply (mMI (iZy (a0 (ZMod 2) G) (m + 1))).mp inferInstance
    have hc := lcf ((HomologicalComplex.cyclesMap_i (groupCohomology.cochainsMap
        (A := a0 (ZMod 2) K) (B := a0 (ZMod 2) G) f (𝟙 _)) (m + 1)))
      (cMk ψ fO)
    exact hc.trans (by
      change (groupCohomology.cochainsMap (A := a0 (ZMod 2) K) (B := a0 (ZMod 2) G)
          f (𝟙 _)).f (m + 1) (iZy (a0 (ZMod 2) K) (m + 1) (cMk ψ fO)) = iZy (a0 (ZMod 2) G) (m + 1)
          (cMk (fun g => ψ (f ∘ g)) fK)
      rw [iCocycles_mk, iCocycles_mk]; rfl)
  let m1 := gCm (A := a0 (ZMod 2) K) (B := a0 (ZMod 2) G) f (𝟙 _) 1
  let m3 := gCm (A := a0 (ZMod 2) K) (B := a0 (ZMod 2) G) f (𝟙 _) 3; have fp := (cBj m1).mp h1
  have ft := (cBj m3).mp h3
  have ff : ∀ (k : K → ZMod 2) (p : ∀ x y, k (x * y) = k x + k y), (∃ β : K → K → ZMod 2, ∀ x y z,
        β y z + β (x * y) z + β x (y * z) + β x y = k x * k y * k z) ↔
      (∃ β : G → G → ZMod 2, ∀ x y z,
        β y z + β (x * y) z + β x (y * z) + β x y = k (f x) * k (f y) * k (f z)) := by
    intro k p
    have v : ∀ x y : G, k (f (x * y)) = k (f x) + k (f y) := fun x y => by rw [map_mul, p]
    have fm : groupCohomology.π (a0 (ZMod 2) K) 3 (cMk _ (fa K k p)) = 0 ↔
        groupCohomology.π (a0 (ZMod 2) G) 3 (cMk _ (fa G (k ∘ f) v)) = 0 := by
      rw [← fg 2 _ (fa K k p) (fa G (k ∘ f) v)]; exact ⟨fun h => by rw [h]; exact m3.hom.map_zero,
        fun h => ft.1 (h.trans m3.hom.map_zero.symm)⟩
    rw [fc, fc] at fm
    have fo : ∀ (H : Type) [Group H] (j : H → ZMod 2),
        (∃ u : (Fin 2 → H) → ZMod 2, iCcD (a0 (ZMod 2) H) 2 u =
          fun g => j (g 0) * j (g 1) * j (g 2)) ↔ ∃ β : H → H → ZMod 2, ∀ x y z,
          β y z + β (x * y) z + β x (y * z) + β x y = j x * j y * j z := by
      intro H _ j
      refine ⟨fun ⟨u, w⟩ => ⟨fun x y => u ![x, y], fun x y z => ?_⟩,
        fun ⟨β, fY⟩ => ⟨fun g => β (g 0) (g 1), funext fun g => ?_⟩⟩
      · have := congrFun w ![x, y, z]; rwa [fe] at this
      · have hg : g = ![g 0, g 1, g 2] := by ext i; fin_cases i <;> rfl
        rw [hg, fe]; exact fY (g 0) (g 1) (g 2)
    rwa [fo, fo] at fm
  constructor
  · rintro ⟨fW, v, ⟨fT, fX⟩, fV⟩; let fJ : (Fin 1 → G) → ZMod 2 := fun g => fW (g 0)
    have fM : iCcD (a0 (ZMod 2) G) 1 fJ = 0 := (fd G fJ).mpr v
    obtain ⟨uK, fv⟩ := fp.2 (groupCohomology.π (a0 (ZMod 2) G) 1 (cMk fJ fM))
    induction uK using groupCohomology_induction_on with
    | h zK =>
      let o : (Fin 1 → K) → ZMod 2 := iZy (a0 (ZMod 2) K) 1 zK
      have s : iCcD (a0 (ZMod 2) K) 1 o = 0 := by
        have := lcf (((iCc (a0 (ZMod 2) K)).iCycles_d 1 2)) zK; rwa [cDD] at this
      have fA : zK = cMk o s := ((mMI (iZy (a0 (ZMod 2) K) 1)).mp inferInstance)
          (by symm; exact iCocycles_mk (A := a0 (ZMod 2) K) (n := 1) o s)
      rw [fA] at fv
      have p : ∀ x y : K, o (fun _ => x * y) = o (fun _ => x) + o (fun _ => y) := (fd K o).mp s
      have q : iCcD (a0 (ZMod 2) G) 1 (fun g => o (f ∘ g)) = 0 := (fd G _).mpr fun x y => by
          have : ∀ t : G, (f ∘ fun _ : Fin 1 => t) = fun _ => f t := fun _ => rfl
          rw [this, this, this, map_mul, p]
      rw [fg 0 o s q] at fv; have fh : iCcD (a0 (ZMod 2) G) 1 ((fun g => o (f ∘ g)) - fJ) = 0 := by
        change (iCcD (a0 (ZMod 2) G) 1).hom _ = 0; rw [map_sub, q, fM, sub_self]
      have fq : groupCohomology.π (a0 (ZMod 2) G) 1 (cMk _ fh) = 0 := by
        have fk : cMk ((fun g => o (f ∘ g)) - fJ) fh = cMk _ q - cMk fJ fM := ((mMI
            (iZy (a0 (ZMod 2) G) 1)).mp inferInstance)
            (by rw [(iZy (a0 (ZMod 2) G) 1).hom.map_sub, iCocycles_mk, iCocycles_mk, iCocycles_mk])
        rw [fk, (groupCohomology.π (a0 (ZMod 2) G) 1).hom.map_sub, fv, sub_self]
      obtain ⟨u, w⟩ := (fc G 0 _ fh).mp fq; rw [fy] at w
      have fI : ∀ x : G, o (fun _ => f x) = fW x := fun x =>
        sub_eq_zero.mp (congrFun w.symm (fun _ => x))
      refine ⟨fun y => o (fun _ => y), p, ⟨f fT, by dsimp; rwa [fI]⟩,
        (ff _ p).mpr (by simp_rw [fI]; exact fV)⟩
  · rintro ⟨k, p, ⟨fS, fQ⟩, fU⟩
    have v : ∀ x y : G, k (f (x * y)) = k (f x) + k (f y) := fun x y => by rw [map_mul, p]
    have fx : ∃ x : G, k (f x) ≠ 0 := by
      by_contra fu; push Not at fu
      let o : (Fin 1 → K) → ZMod 2 := fun g => k (g 0)
      have s : iCcD (a0 (ZMod 2) K) 1 o = 0 := (fd K o).mpr p
      have q : iCcD (a0 (ZMod 2) G) 1 (fun g => o (f ∘ g)) = 0 := (fd G _).mpr v
      have fH : groupCohomology.π (a0 (ZMod 2) G) 1 (cMk _ q) = 0 :=
        (fc G 0 _ q).mpr ⟨0, by rw [fy]; ext g; exact (fu (g 0)).symm⟩
      have fG : groupCohomology.π (a0 (ZMod 2) K) 1 (cMk o s) = 0 :=
        fp.1 ((fg 0 o s q).trans (fH.trans m1.hom.map_zero.symm))
      obtain ⟨u, w⟩ := (fc K 0 o s).mp fG; rw [fy] at w; exact fQ (congrFun w.symm (fun _ => fS))
    exact ⟨fun x => k (f x), v, fx, (ff k p).mp fU⟩
private lemma dg : Ai Ak := by
  let fa : Aj → ZMod 2 := fun x => (x.a.val : ZMod 2)
  let fc : Aj → ZMod 2 := fun x => ((x.a.val / 2 : ℕ) : ZMod 2)
  let fb : Aj → ZMod 2 := fun x => x.b
  have fd : ∀ x y : Aj, fa (x * y) = fa x + fa y := by
    rintro ⟨i, e⟩ ⟨f, d⟩
    have : ∀ (u v : ZMod 4) (s t : ZMod 2), (((u + aB s * v + ak s t).val : ℕ) : ZMod 2) =
        ((u.val : ℕ) : ZMod 2) + ((v.val : ℕ) : ZMod 2) := by
            intro u v s t; rcases bP u with rfl | rfl | rfl | rfl <;>
              rcases bP v with rfl | rfl | rfl | rfl <;>
              rcases ay s with rfl | rfl <;>
              rcases ay t with rfl | rfl <;> rfl
    exact this i f e d
  have ff : ∀ x y : Aj, fb (x * y) = fb x + fb y := fun _ _ => rfl
  have fe : ∀ x y : Aj, fc (x * y) = fc x + fc y + fa x * fa y + fb x * fa y + fb x * fb y := by
    rintro ⟨i, e⟩ ⟨f, d⟩
    have : ∀ (u v : ZMod 4) (s t : ZMod 2), ((((u + aB s * v + ak s t).val / 2 : ℕ)) : ZMod 2) =
        ((u.val / 2 : ℕ) : ZMod 2) + ((v.val / 2 : ℕ) : ZMod 2) +
          (u.val : ZMod 2) * (v.val : ZMod 2) + s * (v.val : ZMod 2) + s * t := by
            intro u v s t; rcases bP u with rfl | rfl | rfl | rfl <;>
              rcases bP v with rfl | rfl | rfl | rfl <;>
              rcases ay s with rfl | rfl <;>
              rcases ay t with rfl | rfl <;> rfl
    exact this i f e d
  let c : Aj → Aj → ZMod 2 := fun x y =>
    let a1 := fa x; let q1 := fc x; let b1 := fb x; let a2 := fa y; let q2 := fc y; let b2 := fb y
    q1 * a2 + a1 * q1 * a2 + q1 * q2 + a1 * b1 * q2 + a1 * a2 * q2 +
      a1 * q1 * b2 + q1 * b1 * b2 + q1 * a2 * b2 + a1 * q2 * b2 + b1 * q2 * b2
  have fg : ∀ u : ZMod 2, u ^ 2 = u := fun u => by fin_cases u <;> rfl
  have fh : ∀ u : ZMod 2, 2 * u = 0 := fun u => by fin_cases u <;> rfl
  have j : ∀ x y z : Aj, c y z + c (x * y) z + c x (y * z) + c x y = fa x * fa y * fa z := by
    intro x y z; dsimp only [c]; rw [fd x y, ff x y, fe x y, fd y z, ff y z, fe y z]
    generalize fa x = a1, fc x = q1, fb x = b1
    generalize fa y = a2, fc y = q2, fb y = b2
    generalize fa z = a3, fc z = q3, fb z = b3
    have h2 : (2 : ZMod 2) = 0 := rfl; have h3 : (3 : ZMod 2) = 1 := rfl; ring_nf
    simp only [fg, h2, mul_zero, add_zero, zero_add]; ring_nf
    simp only [h2, h3, mul_zero, mul_one, add_zero]
  refine ⟨fun g => fa g.1, fun g h => fd g.1 h.1,
    ⟨(⟨1, 0⟩, 1), by change ((1 : ℕ) : ZMod 2) ≠ 0; exact one_ne_zero⟩,
    fun g h => c g.1 h.1, fun g h l => j g.1 h.1 l.1⟩
private lemma cT : ¬ Ai A6 := by
  rintro ⟨f, e, ⟨m, k⟩, d, l⟩
  have fe : ∀ u : ZMod 2, u + u = 0 := fun u => by rcases ay u with rfl | rfl <;> rfl
  have fa : ∀ t : A6, t * t = 1 → f t = 0 := by
    intro t ht; by_contra hne; have fq : f t = 1 := by
      rcases ay (f t) with h | h <;> [exact absurd h hne; exact h]
    have h1 : f 1 = 0 := by
      have := e 1 1; rw [mul_one] at this
      have h' : f 1 + f 1 = f 1 + f 1 + f 1 := cAg (· + f 1) this
      rw [fe, zero_add] at h'; exact h'.symm
    have ff := l t t t; rw [ht, fq, mul_one, mul_one] at ff; have fd : d 1 t + d t 1 = 1 := by
      rw [← ff]
      calc d 1 t + d t 1 = d 1 t + d t 1 + (d t t + d t t) := by rw [fe, add_zero]
        _ = d t t + d 1 t + d t 1 + d t t := by ring
    have fh := l 1 1 t; rw [mul_one, one_mul, h1, zero_mul, zero_mul] at fh
    have fl : d 1 t = d 1 1 := by
      have : d 1 t + d 1 1 = 0 := by
        rw [← fh]
        calc d 1 t + d 1 1 = (d 1 t + d 1 t) + d 1 t + d 1 1 := by rw [fe, zero_add]
          _ = _ := by ring
      have h' : d 1 t + d 1 1 + d 1 1 = 0 + d 1 1 := cAg (· + d 1 1) this
      rwa [add_assoc, fe, add_zero, zero_add] at h'
    have fg := l t 1 1; rw [mul_one, one_mul, h1, mul_zero] at fg; have fk : d t 1 = d 1 1 := by
      have : d t 1 + d 1 1 = 0 := by
        rw [← fg]
        calc d t 1 + d 1 1 = d 1 1 + (d t 1 + d t 1) + d t 1 := by rw [fe, add_zero]; ring
          _ = _ := by ring
      have h' : d t 1 + d 1 1 + d 1 1 = 0 + d 1 1 := cAg (· + d 1 1) this
      rwa [add_assoc, fe, add_zero, zero_add] at h'
    rw [fl, fk, fe] at fd; exact zero_ne_one fd
  let j : A6 := ⟨1, 0, 1⟩; let g : A6 := ⟨0, 1, 0⟩; let i : A6 := ⟨1, 1, 0⟩
  have fb : ∀ x y : A6, (x * y).a = x.a + aB x.b * y.a + ak x.c y.c := fun _ _ => rfl
  have h1 : f j = 0 := fa j (A6.ext (by
    rw [fb]; change (1 : ZMod 4) + 1 * 1 + 2 = 0; rfl) rfl rfl)
  have h2 : f g = 0 := fa g (A6.ext (by
    rw [fb]; change (0 : ZMod 4) + 3 * 0 + 0 = 0; rfl) rfl rfl)
  have h3 : f i = 0 := fa i (A6.ext (by
    rw [fb]; change (1 : ZMod 4) + 3 * 1 + 0 = 0; rfl) rfl rfl)
  have fi : f ⟨1, 0, 0⟩ = 0 := by
    have : (⟨1, 0, 0⟩ : A6) = i * g := A6.ext (by
      rw [fb]; change (1 : ZMod 4) = 1 + 3 * 0 + 0; rfl) rfl rfl
    rw [this, e, h3, h2, add_zero]
  have fm : f ⟨0, 0, 1⟩ = 0 := by
    have : (⟨0, 0, 1⟩ : A6) = ⟨1, 0, 0⟩ * (⟨1, 0, 0⟩ * (⟨1, 0, 0⟩ * j)) := A6.ext (by
        simp only [fb]; change (0 : ZMod 4) = 1 + 1 * (1 + 1 * (1 + 1 * 1 + 0) + 0) + 0; rfl)
        rfl rfl
    rw [this, e, e, e, fi, h1]; rfl
  have fc : ∀ a : ZMod 4, f ⟨a, 0, 0⟩ = 0 := by
    intro a; rcases bP a with rfl | rfl | rfl | rfl
    · have : (⟨0, 0, 0⟩ : A6) = g * g := by apply A6.ext <;> rfl
      rw [this, e, h2, add_zero]
    · exact fi
    · have : (⟨2, 0, 0⟩ : A6) = ⟨1, 0, 0⟩ * ⟨1, 0, 0⟩ := by apply A6.ext <;> rfl
      rw [this, e, fi, add_zero]
    · have : (⟨3, 0, 0⟩ : A6) = ⟨1, 0, 0⟩ * (⟨1, 0, 0⟩ * ⟨1, 0, 0⟩) := by apply A6.ext <;> rfl
      rw [this, e, e, fi]; rfl
  apply k; rcases m with ⟨a, b, c⟩
  have fj : (⟨a, b, c⟩ : A6) = ⟨a, 0, 0⟩ * (⟨0, b, 0⟩ * ⟨0, 0, c⟩) := by
    apply A6.ext
    · rw [fb, fb]; change a = a + aB 0 * (0 + aB b * 0 + ak 0 c) + ak 0 c
      have hc : ak 0 c = 0 := by rcases ay c with rfl | rfl <;> rfl
      simp [aB, hc]
    · change b = 0 + (b + 0); rw [zero_add, add_zero]
    · change c = 0 + (0 + c); rw [zero_add, zero_add]
  rw [fj, e, e, fc a]
  have fp : f ⟨0, b, 0⟩ = 0 := by rcases ay b with rfl | rfl <;> [exact fc 0; exact h2]
  have fo : f ⟨0, 0, c⟩ = 0 := by rcases ay c with rfl | rfl <;> [exact fc 0; exact fm]
  rw [fp, fo]; rfl
end

/-- Order-`16` cup-cube obstruction: `Q₈ × C₂` and `D₈ * C₄` are non-isomorphic of order `16`,
have a degree-three mod-`2` cup-cube asymmetry, and admit no common integral homology target. -/
theorem order_sixteen_cup_cube_obstruction :
    ∃ (G H : Type) (_ : Group G) (_ : Group H),
      Finite G ∧ Finite H ∧ Nat.card G = 16 ∧ Nat.card H = 16 ∧
      ¬ Nonempty (G ≃* H) ∧
      Nonempty (groupHomology (Rep.trivial ℤ G ℤ) 1 ≃+ (Fin 3 → ZMod 2)) ∧
      Nonempty (groupHomology (Rep.trivial ℤ H ℤ) 1 ≃+ (Fin 3 → ZMod 2)) ∧
      ∀ (K : Type) [Group K] (f : G →* K) (g : H →* K),
        ¬ (IsIntegralHomologyEquiv f ∧ IsIntegralHomologyEquiv g) := by
  have fl : Aj ≃ ZMod 4 × ZMod 2 :=
    ⟨fun x => (x.a, x.b), fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  have fd : A6 ≃ ZMod 4 × ZMod 2 × ZMod 2 :=
    ⟨fun x => (x.a, x.b, x.c), fun p => ⟨p.1, p.2.1, p.2.2⟩,
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  have : Finite Aj := Finite.of_equiv _ fl.symm; have : Finite Ak := inferInstance
  have : Finite A6 := Finite.of_equiv _ fd.symm; have fh : Nat.card Ak = 16 := by
    rw [Nat.card_prod, Nat.card_congr fl, Nat.card_prod]; norm_num [ZMod.card]
  have fg : Nat.card A6 = 16 := by
    rw [Nat.card_congr fd, Nat.card_prod, Nat.card_prod]; norm_num [ZMod.card]
  have fi : ∀ (u v : ZMod 4) (s c₁ c₂ : ZMod 2), (((u + aB s * v + ak c₁ c₂).val : ℕ) : ZMod 2) =
      (u.val : ZMod 2) + (v.val : ZMod 2) := by
    have ha : ∀ x y : ZMod 4, (((x + y).val : ℕ) : ZMod 2) =
        (x.val : ZMod 2) + (y.val : ZMod 2) := by
      intro x y; rcases bP x with rfl | rfl | rfl | rfl <;>
        rcases bP y with rfl | rfl | rfl | rfl <;> rfl
    have hs : ∀ (s : ZMod 2) (v : ZMod 4), (((aB s * v).val : ℕ) : ZMod 2) = (v.val : ZMod 2) := by
      intro s v; rcases ay s with rfl | rfl <;>
        rcases bP v with rfl | rfl | rfl | rfl <;> rfl
    have hc : ∀ c₁ c₂ : ZMod 2, (((ak c₁ c₂).val : ℕ) : ZMod 2) = 0 := by
      intro c₁ c₂; rcases ay c₁ with rfl | rfl <;>
        rcases ay c₂ with rfl | rfl <;> rfl
    intro u v s c₁ c₂; rw [ha, ha, hs, hc, add_zero]
  let fo : Ak →* Multiplicative (Fin 3 → ZMod 2) :=
    { toFun := fun g => Multiplicative.ofAdd
        ![(g.1.a.val : ZMod 2), g.1.b, Multiplicative.toAdd g.2]
      map_one' := by apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
      map_mul' := fun g h => by
        apply Multiplicative.toAdd.injective; ext i
        fin_cases i
        · exact fi g.1.a h.1.a g.1.b g.1.b h.1.b
        · rfl
        · rfl }
  have fk : fo.ker = commutator Ak := by
    apply le_antisymm
    · intro g hg; rcases g with ⟨⟨a, b⟩, c⟩
      have h0 : (a.val : ZMod 2) = 0 := congrFun (congrArg Multiplicative.toAdd hg) 0
      have h1 : b = 0 := congrFun (congrArg Multiplicative.toAdd hg) 1
      have h2 : Multiplicative.toAdd c = 0 := congrFun (congrArg Multiplicative.toAdd hg) 2
      subst h1; have fr : c = 1 := h2; subst fr; rcases bP a with rfl | rfl | rfl | rfl
      · exact (commutator Ak).one_mem
      · exact absurd h0 one_ne_zero
      · have hm := Subgroup.commutator_mem_commutator
          (Subgroup.mem_top (Aj.mk 1 0, (1 : Multiplicative (ZMod 2))))
          (Subgroup.mem_top (Aj.mk 0 1, (1 : Multiplicative (ZMod 2))))
        rw [commutatorElement_def] at hm
        have hcm : (Aj.mk 1 0, (1 : Multiplicative (ZMod 2))) * (Aj.mk 0 1, 1) *
            (Aj.mk 1 0, 1)⁻¹ * (Aj.mk 0 1, 1)⁻¹ = (Aj.mk 2 0, 1) :=
          Prod.ext (by apply Aj.ext <;> rfl) rfl
        rwa [hcm] at hm
      · exact absurd h0 one_ne_zero
    · exact Abelianization.commutator_subset_ker fo
  have fb : ∀ u : ZMod 2, (((if u = 0 then (0 : ZMod 4) else 1).val : ℕ) : ZMod 2) = u := by
    intro u; rcases ay u with rfl | rfl <;> rfl
  have ff : Function.Surjective fo := fun v => by
    let w := Multiplicative.toAdd v
    refine ⟨(⟨if w 0 = 0 then 0 else 1, w 1⟩, Multiplicative.ofAdd (w 2)), ?_⟩
    apply Multiplicative.toAdd.injective; ext i
    fin_cases i
    · exact fb (w 0)
    · rfl
    · rfl
  let fm : A6 →* Multiplicative (Fin 3 → ZMod 2) :=
    { toFun := fun g => Multiplicative.ofAdd ![(g.a.val : ZMod 2), g.b, g.c]
      map_one' := by apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
      map_mul' := fun g h => by
        apply Multiplicative.toAdd.injective; ext i
        fin_cases i
        · exact fi g.a h.a g.b g.c h.c
        · rfl
        · rfl }
  have fj : fm.ker = commutator A6 := by
    apply le_antisymm
    · rintro ⟨a, b, c⟩ hg
      have h0 : (a.val : ZMod 2) = 0 := congrFun (congrArg Multiplicative.toAdd hg) 0
      have h1 : b = 0 := congrFun (congrArg Multiplicative.toAdd hg) 1
      have h2 : c = 0 := congrFun (congrArg Multiplicative.toAdd hg) 2; subst h1; subst h2
      rcases bP a with rfl | rfl | rfl | rfl
      · exact (commutator A6).one_mem
      · exact absurd h0 one_ne_zero
      · have hm := Subgroup.commutator_mem_commutator
          (Subgroup.mem_top (A6.mk 1 0 0)) (Subgroup.mem_top (A6.mk 0 1 0))
        rw [commutatorElement_def] at hm
        have hcm : A6.mk 1 0 0 * A6.mk 0 1 0 * (A6.mk 1 0 0)⁻¹ * (A6.mk 0 1 0)⁻¹ = A6.mk 2 0 0 := by
          apply A6.ext <;> rfl
        rwa [hcm] at hm
      · exact absurd h0 one_ne_zero
    · exact Abelianization.commutator_subset_ker fm
  have fe : Function.Surjective fm := fun v => by
    let w := Multiplicative.toAdd v; refine ⟨⟨if w 0 = 0 then 0 else 1, w 1, w 2⟩, ?_⟩
    apply Multiplicative.toAdd.injective; ext i
    fin_cases i
    · exact fb (w 0)
    · rfl
    · rfl
  have fq : groupHomology (a0 ℤ Ak) 1 ≃+ (Fin 3 → ZMod 2) := (dk Ak).trans <| MulEquiv.toAdditive <|
      (QuotientGroup.quotientMulEquivOfEq fk.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective fo ff)
  have fp : groupHomology (a0 ℤ A6) 1 ≃+ (Fin 3 → ZMod 2) := (dk A6).trans <| MulEquiv.toAdditive <|
      (QuotientGroup.quotientMulEquivOfEq fj.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective fm fe)
  have fa : ∀ (K : Type) [Group K] (f : Ak →* K) (g : A6 →* K),
      ¬ (IsIntegralHomologyEquiv f ∧ IsIntegralHomologyEquiv g) := by
    intro K _ f g ⟨hf, hg⟩; exact cT ((bw hg).mpr ((bw hf).mp dg))
  have fc : ¬ Nonempty (Ak ≃* A6) := by
    rintro ⟨φ⟩
    have hf : IsIntegralHomologyEquiv φ.toMonoidHom := fun n =>
      ⟨⟨groupHomology.map (A := a0 ℤ A6) (B := a0 ℤ Ak)
          φ.symm.toMonoidHom (CategoryTheory.CategoryStruct.id _) n,
        by rw [← aT, show φ.symm.toMonoidHom.comp φ.toMonoidHom = MonoidHom.id Ak
            from MonoidHom.ext φ.symm_apply_apply]; exact groupHomology.map_id n,
        by rw [← aT, show φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id A6
            from MonoidHom.ext φ.apply_symm_apply]; exact groupHomology.map_id n⟩⟩
    have hg : IsIntegralHomologyEquiv (MonoidHom.id A6) := fun n => by
      rw [groupHomology.map_id]; infer_instance
    exact fa A6 φ.toMonoidHom (MonoidHom.id A6) ⟨hf, hg⟩
  exact ⟨Ak, A6, inferInstance, inferInstance, inferInstance, inferInstance,
    fh, fg, fc, ⟨fq⟩, ⟨fp⟩, fa⟩

end Mathoverflow238770

theorem OMA.solution : type_of% @OMA.S_mo_238770.main :=
  Mathoverflow238770.mathoverflow_238770
