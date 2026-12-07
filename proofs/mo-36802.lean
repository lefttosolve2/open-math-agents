import OMAStatements.S_mo_36802
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

namespace CosimpNotLeftProper

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Polynomial Simplicial
open OMA.S_mo_36802

section CochainHelpers

variable {k : Type} [CommRing k]

lemma leftHomologyMap_pi {S₁ S₂ : ShortComplex (ModuleCat.{0} k)}
    (ψ : S₁ ⟶ S₂) (c : S₁.moduleCatLeftHomologyData.K) :
    (ShortComplex.leftHomologyMap' ψ
        S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData).hom
        (S₁.moduleCatLeftHomologyData.π.hom c) =
      S₂.moduleCatLeftHomologyData.π.hom
        ((ShortComplex.cyclesMap' ψ
          S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData).hom c) :=
  (ConcreteCategory.congr_hom (ShortComplex.leftHomologyπ_naturality' ψ
    S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData) c).symm

lemma cyclesMap_val {S₁ S₂ : ShortComplex (ModuleCat.{0} k)}
    (ψ : S₁ ⟶ S₂) (c : S₁.moduleCatLeftHomologyData.K) :
    ((ShortComplex.cyclesMap' ψ
      S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData).hom c).1 = ψ.τ₂.hom c.1 :=
  ConcreteCategory.congr_hom (ShortComplex.cyclesMap'_i ψ
    S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData) c

lemma moduleCat_pi_eq_zero_iff {S : ShortComplex (ModuleCat.{0} k)}
    (c : S.moduleCatLeftHomologyData.K) :
    S.moduleCatLeftHomologyData.π.hom c = 0 ↔ ∃ y : S.X₁, S.f.hom y = c.1 := by
  have hker : S.moduleCatLeftHomologyData.π.hom c = 0 ↔
      c ∈ LinearMap.range S.moduleCatToCycles := by
    rw [← LinearMap.mem_ker]
    exact Iff.of_eq (congrArg (c ∈ ·) (Submodule.ker_mkQ (LinearMap.range S.moduleCatToCycles)))
  rw [hker]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

lemma shortComplex_quasiIso_of_bijective {S₁ S₂ : ShortComplex (ModuleCat.{0} k)}
    (ψ : S₁ ⟶ S₂)
    (hinj : ∀ x : S₁.X₂, S₁.g.hom x = 0 → (∃ y₂ : S₂.X₁, S₂.f.hom y₂ = ψ.τ₂.hom x) →
      ∃ y₁ : S₁.X₁, S₁.f.hom y₁ = x)
    (hsurj : ∀ z : S₂.X₂, S₂.g.hom z = 0 →
      ∃ x : S₁.X₂, S₁.g.hom x = 0 ∧ ψ.τ₂.hom x = z) :
    ShortComplex.QuasiIso ψ := by
  rw [ShortComplex.quasiIso_iff_isIso_leftHomologyMap' ψ
      S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData,
    ConcreteCategory.isIso_iff_bijective]
  have hπ₁ : Function.Surjective S₁.moduleCatLeftHomologyData.π :=
    (ModuleCat.epi_iff_surjective S₁.moduleCatLeftHomologyData.π).mp inferInstance
  have hπ₂ : Function.Surjective S₂.moduleCatLeftHomologyData.π :=
    (ModuleCat.epi_iff_surjective S₂.moduleCatLeftHomologyData.π).mp inferInstance
  refine ⟨?_, ?_⟩
  · have hker : ∀ a : S₁.moduleCatLeftHomologyData.H,
        (ShortComplex.leftHomologyMap' ψ
          S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData).hom a = 0 → a = 0 := by
      intro a ha
      rcases hπ₁ a with ⟨c, rfl⟩
      change (ShortComplex.leftHomologyMap' ψ
        S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData).hom
        (S₁.moduleCatLeftHomologyData.π.hom c) = 0 at ha
      rw [leftHomologyMap_pi ψ c, moduleCat_pi_eq_zero_iff, cyclesMap_val ψ c] at ha
      exact (moduleCat_pi_eq_zero_iff c).mpr (hinj c.1 c.2 ha)
    intro a b hab
    refine sub_eq_zero.mp (hker (a - b) ?_)
    rw [LinearMap.map_sub]
    exact sub_eq_zero.mpr hab
  · intro b
    rcases hπ₂ b with ⟨cz, rfl⟩
    rcases hsurj cz.1 cz.2 with ⟨x, hx, hxz⟩
    let cx : S₁.moduleCatLeftHomologyData.K := ⟨x, hx⟩
    refine ⟨S₁.moduleCatLeftHomologyData.π.hom cx, ?_⟩
    exact (leftHomologyMap_pi ψ cx).trans
      (congrArg S₂.moduleCatLeftHomologyData.π.hom (Subtype.ext ((cyclesMap_val ψ cx).trans hxz)))

lemma h0_injective_of_quasiIso {K L : CochainComplex (ModuleCat.{0} k) ℕ}
    (φ : K ⟶ L) [QuasiIso φ] {x : K.X 0}
    (hx : (K.d 0 1).hom x = 0) (hφx : (φ.f 0).hom x = 0) : x = 0 := by
  have hqi : QuasiIsoAt φ 0 := inferInstance
  have hprev : (ComplexShape.up ℕ).prev 0 = 0 := by simp
  have hnext : (ComplexShape.up ℕ).next 0 = 1 :=
    (ComplexShape.up ℕ).next_eq' (rfl : (0 : ℕ) + 1 = 1)
  rw [quasiIsoAt_iff' φ 0 0 1 hprev hnext] at hqi
  let F := HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} k) (ComplexShape.up ℕ) 0 0 1
  let S₁ := F.obj K
  let S₂ := F.obj L
  let ψ : S₁ ⟶ S₂ := F.map φ
  have hpsi : ShortComplex.QuasiIso ψ := hqi
  rw [ShortComplex.quasiIso_iff_isIso_leftHomologyMap' ψ
    S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData] at hpsi
  have hmono : Function.Injective (ShortComplex.leftHomologyMap' ψ
      S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  let cx : S₁.moduleCatLeftHomologyData.K := ⟨x, hx⟩
  have hμ : (ShortComplex.leftHomologyMap' ψ
      S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData).hom
      (S₁.moduleCatLeftHomologyData.π.hom cx) = 0 := by
    rw [leftHomologyMap_pi ψ cx]
    have hcz : (ShortComplex.cyclesMap' ψ
        S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData).hom cx = 0 :=
      Subtype.ext ((cyclesMap_val ψ cx).trans hφx)
    rw [hcz, LinearMap.map_zero]
  have hπ : S₁.moduleCatLeftHomologyData.π.hom cx = 0 :=
    hmono (hμ.trans (LinearMap.map_zero _).symm)
  rcases (moduleCat_pi_eq_zero_iff cx).mp hπ with ⟨y, hy⟩
  have hf0 : K.d 0 0 = 0 := K.shape 0 0 (by simp [ComplexShape.up_Rel])
  have hy' : (K.d 0 0).hom y = x := hy
  rw [hf0] at hy'
  exact hy'.symm

lemma quasiIso_of_surj_and_contractible_ker {K L : CochainComplex (ModuleCat.{0} k) ℕ}
    (φ : K ⟶ L)
    (hsurj : ∀ n : ℕ, Function.Surjective (φ.f n))
    (h : ∀ n : ℕ, K.X (n + 1) → K.X n)
    (h_map_zero : ∀ n : ℕ, h n 0 = 0)
    (h_ker : ∀ n (z : K.X (n + 1)), (φ.f (n + 1)).hom z = 0 → (φ.f n).hom (h n z) = 0)
    (h_zero : ∀ z : K.X 0, (φ.f 0).hom z = 0 → h 0 ((K.d 0 1).hom z) = z)
    (h_succ : ∀ m (z : K.X (m + 1)), (φ.f (m + 1)).hom z = 0 →
      (K.d m (m + 1)).hom (h m z) + h (m + 1) ((K.d (m + 1) (m + 2)).hom z) = z) :
    QuasiIso φ := by
  have hcomm : ∀ n (x : K.X n),
      (φ.f (n + 1)).hom ((K.d n (n + 1)).hom x) = (L.d n (n + 1)).hom ((φ.f n).hom x) :=
    fun n x => (ConcreteCategory.congr_hom (φ.comm n (n + 1)) x).symm
  have hdd : ∀ n (x : K.X n), (K.d (n + 1) (n + 2)).hom ((K.d n (n + 1)).hom x) = 0 :=
    fun n x => ConcreteCategory.congr_hom (K.d_comp_d n (n + 1) (n + 2)) x
  have hsurj_coc : ∀ n (z : L.X n), (L.d n (n + 1)).hom z = 0 →
      ∃ x : K.X n, (K.d n (n + 1)).hom x = 0 ∧ (φ.f n).hom x = z := by
    intro n z hz
    rcases hsurj n z with ⟨x₀, hx₀⟩
    have hker_dx : (φ.f (n + 1)).hom ((K.d n (n + 1)).hom x₀) = 0 := by
      rw [hcomm]; change (L.d n (n + 1)).hom ((φ.f n) x₀) = 0; rw [hx₀, hz]
    have hdu : (K.d n (n + 1)).hom (h n ((K.d n (n + 1)).hom x₀)) = (K.d n (n + 1)).hom x₀ := by
      have hs := h_succ n ((K.d n (n + 1)).hom x₀) hker_dx
      rw [hdd, h_map_zero, add_zero] at hs
      exact hs
    refine ⟨x₀ - h n ((K.d n (n + 1)).hom x₀), ?_, ?_⟩
    · rw [map_sub, hdu, sub_self]
    · rw [map_sub, h_ker n _ hker_dx, sub_zero]; exact hx₀
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero =>
    rw [quasiIsoAt_iff' φ 0 0 1 (by simp)
      ((ComplexShape.up ℕ).next_eq' (rfl : (0 : ℕ) + 1 = 1))]
    refine shortComplex_quasiIso_of_bijective _ ?_ ?_
    · intro x hx ⟨y₂, hy₂⟩
      have hfL : L.d 0 0 = 0 := L.shape 0 0 (by simp [ComplexShape.up_Rel])
      have hy₂' : (L.d 0 0).hom y₂ = (φ.f 0).hom x := hy₂
      rw [hfL] at hy₂'
      have h0 := h_zero x hy₂'.symm
      have hx' : (K.d 0 1).hom x = 0 := hx
      rw [hx', h_map_zero] at h0
      exact ⟨0, (LinearMap.map_zero _).trans h0⟩
    · exact hsurj_coc 0
  | succ m =>
    rw [quasiIsoAt_iff' φ m (m + 1) (m + 2)
      ((ComplexShape.up ℕ).prev_eq' (rfl : m + 1 = m + 1))
      ((ComplexShape.up ℕ).next_eq' (rfl : (m + 1) + 1 = m + 2))]
    refine shortComplex_quasiIso_of_bijective _ ?_ ?_
    · intro (x : K.X (m + 1)) (hx : (K.d (m + 1) (m + 2)).hom x = 0) ⟨(y₂ : L.X m), hy₂⟩
      have hy₂' : (L.d m (m + 1)).hom y₂ = (φ.f (m + 1)).hom x := hy₂
      rcases hsurj m y₂ with ⟨w, hw⟩
      let diff : K.X (m + 1) := x - (K.d m (m + 1)).hom w
      have hker_z : (φ.f (m + 1)).hom diff = 0 := by
        change (φ.f (m + 1)).hom (x - (K.d m (m + 1)).hom w) = 0
        rw [LinearMap.map_sub, hcomm]
        have hfw : (φ.f m).hom w = y₂ := hw
        rw [hfw, hy₂', sub_self]
      have hdz : (K.d (m + 1) (m + 2)).hom diff = 0 := by
        change (K.d (m + 1) (m + 2)).hom (x - (K.d m (m + 1)).hom w) = 0
        rw [LinearMap.map_sub, hx, hdd, sub_self]
      have hs := h_succ m diff hker_z
      rw [hdz, h_map_zero, add_zero] at hs
      refine ⟨w + h m diff, ?_⟩
      change (K.d m (m + 1)).hom (w + h m diff) = x
      rw [LinearMap.map_add, hs]
      exact add_sub_cancel _ _
    · exact hsurj_coc (m + 1)

lemma toCochain_d_apply (A : CosimplicialObject (CommAlgCat.{0} k)) (n : ℕ) (x : A.obj ⦋n⦌) :
    (((toCochainComplex k).obj A).d n (n + 1)).hom x =
      ∑ p : Fin (n + 2), (-1 : ℤ) ^ (p : ℕ) • (A.δ p).hom x := by
  let B : CosimplicialObject (ModuleCat.{0} k) :=
    ((CosimplicialObject.whiskering (CommAlgCat.{0} k) (ModuleCat.{0} k)).obj
      (forgetToModule k)).obj A
  have hd : ((toCochainComplex k).obj A).d n (n + 1) = AlternatingCofaceMapComplex.objD B n :=
    CochainComplex.of_d (fun m => B.obj ⦋m⦌) (AlternatingCofaceMapComplex.objD B) n
  have hx : (((toCochainComplex k).obj A).d n (n + 1)).hom x =
      (AlternatingCofaceMapComplex.objD B n).hom x :=
    ConcreteCategory.congr_hom hd x
  refine hx.trans ?_
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  exact LinearMap.sum_apply Finset.univ (fun p : Fin (n + 2) => (-1 : ℤ) ^ (p : ℕ) • (B.δ p).hom) x

lemma toCochain_d0_apply (A : CosimplicialObject (CommAlgCat.{0} k)) (x : A.obj ⦋0⦌) :
    (((toCochainComplex k).obj A).d 0 1).hom x =
      (A.δ (0 : Fin 2)).hom x - (A.δ (1 : Fin 2)).hom x := by
  rw [toCochain_d_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]
  rfl

end CochainHelpers

/-! ### Covariant pushforward along morphisms in `SimplexCategory` -/

section Pushforward

variable {M : Type} [AddCommGroup M]

def pushSimplex {a b : SimplexCategory} (α : a ⟶ b) (u : Fin (a.len + 1) → M) :
    Fin (b.len + 1) → M :=
  fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin (a.len + 1) => α.toOrderHom i = j), u i

lemma pushSimplex_id (a : SimplexCategory) (u : Fin (a.len + 1) → M) :
    pushSimplex (𝟙 a) u = u := by
  funext j
  refine (Finset.sum_eq_single j ?_ ?_).trans rfl
  · intro i hi hne
    exact False.elim (hne (Finset.mem_filter.mp hi).2)
  · intro hj
    exact False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩))

lemma pushSimplex_comp {a b c : SimplexCategory} (α : a ⟶ b) (β : b ⟶ c)
    (u : Fin (a.len + 1) → M) :
    pushSimplex (α ≫ β) u = pushSimplex β (pushSimplex α u) := by
  funext l
  simp only [pushSimplex, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
    Function.comp_apply]
  symm
  rw [← Finset.sum_biUnion]
  · congr 1
    ext i
    simp
  · intro j₁ _ j₂ _ hne s hs₁ hs₂ i hi
    have h₁ := (Finset.mem_filter.mp (hs₁ hi)).2
    have h₂ := (Finset.mem_filter.mp (hs₂ hi)).2
    exact False.elim (hne (h₁.symm.trans h₂))

lemma pushSimplex_zero {a b : SimplexCategory} (α : a ⟶ b) :
    pushSimplex α (0 : Fin (a.len + 1) → M) = 0 := by
  funext j
  simp [pushSimplex]

lemma pushSimplex_add {a b : SimplexCategory} (α : a ⟶ b)
    (u₁ u₂ : Fin (a.len + 1) → M) :
    pushSimplex α (u₁ + u₂) = pushSimplex α u₁ + pushSimplex α u₂ := by
  funext j
  simp [pushSimplex, Finset.sum_add_distrib]

lemma pushSimplex_smul {R : Type} [CommRing R] {N : Type} [AddCommGroup N] [Module R N]
    {a b : SimplexCategory} (α : a ⟶ b) (r : R) (u : Fin (a.len + 1) → N) :
    pushSimplex α (r • u) = r • pushSimplex α u := by
  funext j
  simp [pushSimplex, Finset.smul_sum]

lemma pushSimplex_map {N : Type} [AddCommGroup N] (e : M →+ N)
    {a b : SimplexCategory} (α : a ⟶ b) (u : Fin (a.len + 1) → M) :
    pushSimplex α (fun i => e (u i)) = fun j => e (pushSimplex α u j) := by
  funext j
  simp [pushSimplex, map_sum]

lemma sum_pushSimplex {a b : SimplexCategory} (α : a ⟶ b) (u : Fin (a.len + 1) → M) :
    (∑ j : Fin (b.len + 1), pushSimplex α u j) = ∑ i : Fin (a.len + 1), u i := by
  simp only [pushSimplex]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) u

lemma pushSimplex_single {a b : SimplexCategory} (α : a ⟶ b)
    (i₀ : Fin (a.len + 1)) (m : M) :
    pushSimplex α (Pi.single i₀ m) = Pi.single (α.toOrderHom i₀) m := by
  funext j
  simp only [pushSimplex, Pi.single_apply]
  by_cases h : α.toOrderHom i₀ = j
  · subst h
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne
      simp [hne]
    · simp
  · rw [if_neg (Ne.symm h)]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne : i ≠ i₀ := fun heq => h (heq ▸ hi)
    simp [hne]

lemma pushSimplex_delta_single {n : ℕ} (p : Fin (n + 2)) (i₀ : Fin (n + 1)) (m : M) :
    pushSimplex (SimplexCategory.δ p) (Pi.single i₀ m) = Pi.single (p.succAbove i₀) m :=
  pushSimplex_single (SimplexCategory.δ p) i₀ m

def cofaceDiff (n : ℕ) (u : Fin (n + 1) → M) : Fin (n + 2) → M :=
  ∑ p : Fin (n + 2), (-1 : ℤ) ^ (p : ℕ) • pushSimplex (SimplexCategory.δ p) u

def contractHomotopy (n : ℕ) (u : Fin (n + 2) → M) : Fin (n + 1) → M :=
  fun a => u a.succ

lemma contractHomotopy_zsmul (n : ℕ) (c : ℤ) (u : Fin (n + 2) → M) :
    contractHomotopy n (c • u) = c • contractHomotopy n u := rfl

lemma contractHomotopy_sum {ι : Type} (s : Finset ι) (n : ℕ) (f : ι → Fin (n + 2) → M) :
    contractHomotopy n (∑ x ∈ s, f x) = ∑ x ∈ s, contractHomotopy n (f x) := by
  funext a
  simp [contractHomotopy]

lemma cofaceDiff_add (n : ℕ) (u₁ u₂ : Fin (n + 1) → M) :
    cofaceDiff n (u₁ + u₂) = cofaceDiff n u₁ + cofaceDiff n u₂ := by
  simp [cofaceDiff, pushSimplex_add, smul_add, Finset.sum_add_distrib]

lemma cofaceDiff_sum {ι : Type} (s : Finset ι) (n : ℕ) (f : ι → Fin (n + 1) → M) :
    cofaceDiff n (∑ x ∈ s, f x) = ∑ x ∈ s, cofaceDiff n (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [cofaceDiff, pushSimplex_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, cofaceDiff_add, ih, Finset.sum_insert hx]

lemma contractHomotopy_single_zero (n : ℕ) (m : M) :
    contractHomotopy n (Pi.single (0 : Fin (n + 2)) m) = 0 := by
  funext a
  simp [contractHomotopy, Fin.succ_ne_zero]

lemma contractHomotopy_single_succ (n : ℕ) (a : Fin (n + 1)) (m : M) :
    contractHomotopy n (Pi.single a.succ m) = Pi.single a m := by
  funext b
  simp [contractHomotopy, Pi.single_apply]

lemma contract_zero (u : Fin 1 → M) : contractHomotopy 0 (cofaceDiff 0 u) = u := by
  have hu : u = Pi.single 0 (u 0) := by
    funext i
    rw [Fin.eq_zero i]
    simp
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  rw [cofaceDiff, Fin.sum_univ_two, pushSimplex_delta_single, pushSimplex_delta_single]
  have hs0 : (0 : Fin 2).succAbove (0 : Fin 1) = (0 : Fin 1).succ := rfl
  have hs1 : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := rfl
  rw [hs0, hs1]
  funext a
  rw [Fin.eq_zero a]
  simp [contractHomotopy]

lemma contract_succ_single (m : ℕ) (b : Fin (m + 2)) (val : M) :
    cofaceDiff m (contractHomotopy m (Pi.single b val)) +
      contractHomotopy (m + 1) (cofaceDiff (m + 1) (Pi.single b val)) =
    Pi.single b val := by
  have hrhs : contractHomotopy (m + 1) (cofaceDiff (m + 1) (Pi.single b val)) =
      Pi.single b val +
        ∑ q : Fin (m + 2), (-1 : ℤ) ^ ((q.succ : Fin (m + 3)) : ℕ) •
          contractHomotopy (m + 1) (Pi.single (q.succ.succAbove b) val) := by
    simp only [cofaceDiff, pushSimplex_delta_single, contractHomotopy_sum, contractHomotopy_zsmul]
    rw [Fin.sum_univ_succ]
    congr 1
    rw [Fin.succAbove_zero, contractHomotopy_single_succ]
    simp
  rw [hrhs]
  refine Fin.cases ?_ ?_ b
  · rw [contractHomotopy_single_zero]
    have hd0 : cofaceDiff m (0 : Fin (m + 1) → M) = 0 := by
      simp [cofaceDiff, pushSimplex_zero]
    have hrest : (∑ q : Fin (m + 2), (-1 : ℤ) ^ ((q.succ : Fin (m + 3)) : ℕ) •
        contractHomotopy (m + 1) (Pi.single (q.succ.succAbove 0) val)) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hsq : q.succ.succAbove (0 : Fin (m + 2)) = 0 :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos q)
      rw [hsq, contractHomotopy_single_zero, smul_zero]
    rw [hd0, hrest, zero_add, add_zero]
  · intro a
    rw [contractHomotopy_single_succ]
    have hrest : (∑ q : Fin (m + 2), (-1 : ℤ) ^ ((q.succ : Fin (m + 3)) : ℕ) •
        contractHomotopy (m + 1) (Pi.single (q.succ.succAbove a.succ) val)) =
      -cofaceDiff m (Pi.single a val) := by
      simp only [cofaceDiff, pushSimplex_delta_single, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fin.succ_succAbove_succ, contractHomotopy_single_succ, Fin.val_succ, pow_succ,
        mul_neg_one, neg_smul]
    rw [hrest]
    abel

lemma contract_succ (m : ℕ) (u : Fin (m + 2) → M) :
    cofaceDiff m (contractHomotopy m u) + contractHomotopy (m + 1) (cofaceDiff (m + 1) u) = u := by
  have hu : u = ∑ b : Fin (m + 2), Pi.single b (u b) := by
    funext i
    simp [Pi.single_apply]
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  rw [contractHomotopy_sum, cofaceDiff_sum, cofaceDiff_sum, contractHomotopy_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => contract_succ_single m b (u b)

end Pushforward

/-! ### Cofibration `const(k[X]) ⟶ const(k)` -/

section BaseCofibration

variable (k : Type) [CommRing k]

noncomputable def evalZeroAlg : Polynomial k →ₐ[k] k :=
  Polynomial.aeval (0 : k)

lemma evalZeroAlg_X : evalZeroAlg k Polynomial.X = 0 := by
  simp [evalZeroAlg]

lemma evalZeroAlg_C (c : k) : evalZeroAlg k (Polynomial.C c) = c := by
  simp [evalZeroAlg]

lemma eq_C_evalZero_add_X_mul (p : Polynomial k) :
    ∃ q : Polynomial k, p = Polynomial.C (evalZeroAlg k p) + Polynomial.X * q := by
  have hdvd : Polynomial.X ∣ p - Polynomial.C (evalZeroAlg k p) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero_eq_eval_zero]
    have hev : evalZeroAlg k p = Polynomial.eval 0 p := by
      simp [evalZeroAlg, Polynomial.coe_aeval_eq_eval]
    rw [hev, sub_self]
  rcases hdvd with ⟨q, hq⟩
  exact ⟨q, eq_add_of_sub_eq' hq⟩

lemma algHom_eq_comp_evalZero {A : Type} [CommRing A] [Algebra k A]
    (φ : Polynomial k →ₐ[k] A) (hX : φ Polynomial.X = 0) (p : Polynomial k) :
    φ p = algebraMap k A (evalZeroAlg k p) := by
  rcases eq_C_evalZero_add_X_mul k p with ⟨q, hp⟩
  conv_lhs => rw [hp]
  rw [map_add, map_mul, hX, zero_mul, add_zero]
  exact φ.commutes (evalZeroAlg k p)

noncomputable def constPoly : CosimplicialObject (CommAlgCat.{0} k) :=
  (Functor.const SimplexCategory).obj (CommAlgCat.of k (Polynomial k))

noncomputable def constBase : CosimplicialObject (CommAlgCat.{0} k) :=
  (Functor.const SimplexCategory).obj (CommAlgCat.of k k)

noncomputable def baseAug : constPoly k ⟶ constBase k where
  app _ := CommAlgCat.ofHom (evalZeroAlg k)

lemma algHom_from_base_eq {A : Type} [CommRing A] [Algebra k A]
    (φ : k →ₐ[k] A) (c : k) : φ c = algebraMap k A c := by
  simpa using φ.commutes c

lemma baseAug_cofibration : cosimpAlgCofibration k (baseAug k) := by
  intro E F q hq
  refine ⟨fun {u v} sq => ⟨⟨?_, ?_, ?_⟩⟩⟩
  · refine
      { app := fun n => CommAlgCat.ofHom (Algebra.ofId k (E.obj n))
        naturality := fun _ _ _ => by ext }
  · ext n p
    change (Algebra.ofId k (E.obj n)) (evalZeroAlg k p) = (u.app n).hom p
    symm
    refine algHom_eq_comp_evalZero k (u.app n).hom ?_ p
    have he0 : (u.app ⦋0⦌).hom Polynomial.X = 0 := by
      have : QuasiIso ((toCochainComplex k).map q) := hq.2
      refine h0_injective_of_quasiIso ((toCochainComplex k).map q) ?_ ?_
      · rw [toCochain_d0_apply]
        have hδ0 := ConcreteCategory.congr_hom (u.naturality (SimplexCategory.δ (0 : Fin 2)))
          Polynomial.X
        have hδ1 := ConcreteCategory.congr_hom (u.naturality (SimplexCategory.δ (1 : Fin 2)))
          Polynomial.X
        have h0' : (E.δ (0 : Fin 2)).hom ((u.app ⦋0⦌).hom Polynomial.X) =
            (u.app ⦋1⦌).hom Polynomial.X := hδ0.symm
        have h1' : (E.δ (1 : Fin 2)).hom ((u.app ⦋0⦌).hom Polynomial.X) =
            (u.app ⦋1⦌).hom Polynomial.X := hδ1.symm
        exact (congrArg₂ (· - ·) h0' h1').trans (sub_self _)
      · have hsq := ConcreteCategory.congr_hom (congr_app sq.w ⦋0⦌) Polynomial.X
        have hrhs : (v.app ⦋0⦌).hom (evalZeroAlg k Polynomial.X) = 0 :=
          (congrArg (v.app ⦋0⦌).hom (evalZeroAlg_X k)).trans (v.app ⦋0⦌).hom.map_zero
        exact hsq.trans hrhs
    let α : (⦋0⦌ : SimplexCategory) ⟶ n := SimplexCategory.const ⦋0⦌ n 0
    have hα : (u.app n).hom Polynomial.X = (E.map α).hom ((u.app ⦋0⦌).hom Polynomial.X) :=
      ConcreteCategory.congr_hom (u.naturality α) Polynomial.X
    exact hα.trans (by rw [he0]; exact (E.map α).hom.map_zero)
  · ext n

lemma cofibration_of_isPushout {A B C D : CosimplicialObject (CommAlgCat.{0} k)}
    {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D} {inr : C ⟶ D}
    (hg : cosimpAlgCofibration k g) (hpo : IsPushout f g inl inr) :
    cosimpAlgCofibration k inl := by
  intro E F q hq
  have : HasLiftingProperty g q := hg q hq
  refine ⟨fun {u v} sq => ?_⟩
  have sq' : CommSq (f ≫ u) g q (inr ≫ v) :=
    ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hpo.w, Category.assoc]⟩
  let l : C ⟶ E := sq'.lift
  refine ⟨⟨hpo.desc u l (by simp [l, sq'.fac_left]), hpo.inl_desc _ _ _, ?_⟩⟩
  refine hpo.hom_ext ?_ ?_
  · rw [← Category.assoc, hpo.inl_desc, sq.w]
  · rw [← Category.assoc, hpo.inr_desc]
    exact sq'.fac_right

end BaseCofibration

/-! ### Square-zero commutative algebra construction -/

section SqZero

structure SqZero (R : Type) (M : Type) where
  fst : R
  snd : M

namespace SqZero

lemma ext {R M : Type} {x y : SqZero R M} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

section Ring

variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

instance : CommRing (SqZero R M) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩
  add_assoc a b c := ext (add_assoc a.fst b.fst c.fst) (add_assoc a.snd b.snd c.snd)
  zero_add a := ext (zero_add a.fst) (zero_add a.snd)
  add_zero a := ext (add_zero a.fst) (add_zero a.snd)
  nsmul_zero a := ext (zero_smul ℕ a.fst) (zero_smul ℕ a.snd)
  nsmul_succ n a := ext (succ_nsmul a.fst n) (succ_nsmul a.snd n)
  zsmul_zero' a := ext (zero_smul ℤ a.fst) (zero_smul ℤ a.snd)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)
  neg_add_cancel a := ext (neg_add_cancel a.fst) (neg_add_cancel a.snd)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.fst b.fst) (sub_eq_add_neg a.snd b.snd)
  add_comm a b := ext (add_comm a.fst b.fst) (add_comm a.snd b.snd)
  mul_assoc a b c := ext (mul_assoc a.fst b.fst c.fst) (by
    change (a.fst * b.fst) • c.snd + c.fst • (a.fst • b.snd + b.fst • a.snd) =
      a.fst • (b.fst • c.snd + c.fst • b.snd) + (b.fst * c.fst) • a.snd
    simp only [smul_add, smul_smul, mul_comm]
    abel)
  one_mul a := ext (one_mul a.fst) (by change (1 : R) • a.snd + a.fst • (0 : M) = a.snd; simp)
  mul_one a := ext (mul_one a.fst) (by change a.fst • (0 : M) + (1 : R) • a.snd = a.snd; simp)
  left_distrib a b c := ext (left_distrib a.fst b.fst c.fst) (by
    change a.fst • (b.snd + c.snd) + (b.fst + c.fst) • a.snd =
      (a.fst • b.snd + b.fst • a.snd) + (a.fst • c.snd + c.fst • a.snd)
    simp only [smul_add, add_smul]
    abel)
  right_distrib a b c := ext (right_distrib a.fst b.fst c.fst) (by
    change (a.fst + b.fst) • c.snd + c.fst • (a.snd + b.snd) =
      (a.fst • c.snd + c.fst • a.snd) + (b.fst • c.snd + c.fst • b.snd)
    simp only [smul_add, add_smul]
    abel)
  zero_mul a := ext (zero_mul a.fst) (by change (0 : R) • a.snd + a.fst • (0 : M) = 0; simp)
  mul_zero a := ext (mul_zero a.fst) (by change a.fst • (0 : M) + (0 : R) • a.snd = 0; simp)
  mul_comm a b := ext (mul_comm a.fst b.fst) (add_comm _ _)

def baseRingHom {k : Type} [CommRing k] [Algebra k R] : k →+* SqZero R M where
  toFun c := ⟨algebraMap k R c, 0⟩
  map_one' := ext (map_one _) rfl
  map_mul' c₁ c₂ := ext (map_mul _ c₁ c₂) (by
    change 0 = algebraMap k R c₁ • (0 : M) + algebraMap k R c₂ • (0 : M); simp)
  map_zero' := ext (map_zero _) rfl
  map_add' c₁ c₂ := ext (map_add _ c₁ c₂) (add_zero 0).symm

instance instAlgebra {k : Type} [CommRing k] [Algebra k R] : Algebra k (SqZero R M) where
  algebraMap := baseRingHom
  commutes' _ x := mul_comm _ x
  smul := fun c x => baseRingHom c * x
  smul_def' _ _ := rfl

def mkAlgHom {k : Type} [CommRing k] {S : Type} [CommRing S]
    [Algebra k R] [Algebra k S] {N : Type} [AddCommGroup N] [Module S N]
    (ρ : R →ₐ[k] S) (τ : M →+ N) (hτ : ∀ (r : R) (m : M), τ (r • m) = ρ r • τ m) :
    SqZero R M →ₐ[k] SqZero S N where
  toFun x := ⟨ρ x.fst, τ x.snd⟩
  map_one' := ext ρ.map_one τ.map_zero
  map_mul' x y := ext (ρ.map_mul x.fst y.fst) (by
    change τ (x.fst • y.snd + y.fst • x.snd) = ρ x.fst • τ y.snd + ρ y.fst • τ x.snd
    rw [map_add, hτ, hτ])
  map_zero' := ext ρ.map_zero τ.map_zero
  map_add' x y := ext (ρ.map_add x.fst y.fst) (τ.map_add x.snd y.snd)
  commutes' c := ext (ρ.commutes c) τ.map_zero

lemma decomp (x : SqZero R M) : x = ⟨x.fst, 0⟩ + ⟨0, x.snd⟩ :=
  ext (add_zero x.fst).symm (zero_add x.snd).symm

lemma inr_mul_inr (m₁ m₂ : M) : (⟨0, m₁⟩ : SqZero R M) * ⟨0, m₂⟩ = 0 :=
  ext (zero_mul 0) (by change (0 : R) • m₂ + (0 : R) • m₁ = 0; simp)

lemma inl_mul_inr (r : R) (m : M) : (⟨r, 0⟩ : SqZero R M) * ⟨0, m⟩ = ⟨0, r • m⟩ :=
  ext (mul_zero r) (by change r • m + (0 : R) • (0 : M) = r • m; simp)

end Ring

def descAlgHom {k M W : Type} [CommRing k] [AddCommGroup M] [Module k M]
    [CommRing W] [Algebra k W]
    (τ : M →+ W) (hlin : ∀ c : k, ∀ m : M, τ (c • m) = algebraMap k W c * τ m)
    (hsq : ∀ m₁ m₂ : M, τ m₁ * τ m₂ = 0) :
    SqZero k M →ₐ[k] W where
  toFun x := algebraMap k W x.fst + τ x.snd
  map_one' := by
    change algebraMap k W 1 + τ 0 = 1
    simp
  map_mul' x y := by
    change algebraMap k W (x.fst * y.fst) + τ (x.fst • y.snd + y.fst • x.snd) =
      (algebraMap k W x.fst + τ x.snd) * (algebraMap k W y.fst + τ y.snd)
    rw [map_mul, map_add, hlin, hlin, mul_add, add_mul, add_mul, hsq, add_zero,
      Algebra.commutes y.fst (τ x.snd)]
    abel
  map_zero' := by
    change algebraMap k W 0 + τ 0 = 0
    simp
  map_add' x y := by
    change algebraMap k W (x.fst + y.fst) + τ (x.snd + y.snd) =
      (algebraMap k W x.fst + τ x.snd) + (algebraMap k W y.fst + τ y.snd)
    rw [map_add, map_add]
    abel
  commutes' c := by
    change algebraMap k W (algebraMap k k c) + τ 0 = algebraMap k W c
    simp

end SqZero

end SqZero

/-! ### The four cosimplicial commutative `k`-algebras `Z`, `X`, `Y`, `P` -/

section Counterexample

variable (k : Type) [Field k]

noncomputable def modZ (a : SimplexCategory) : Submodule (Polynomial k)
    (Fin (a.len + 1) → Polynomial k) where
  carrier := {u | evalZeroAlg k (∑ i : Fin (a.len + 1), u i) = 0}
  add_mem' {u₁ u₂} h₁ h₂ := by
    change evalZeroAlg k (∑ i, (u₁ i + u₂ i)) = 0
    rw [Finset.sum_add_distrib, map_add, h₁, h₂, add_zero]
  zero_mem' := by simp
  smul_mem' p u hu := by
    change evalZeroAlg k (∑ i, p * u i) = 0
    rw [← Finset.mul_sum, map_mul, hu, mul_zero]

lemma modZ_smul_base {a : SimplexCategory} (c : k) (u : modZ k a) :
    c • u = Polynomial.C c • u := by
  apply Subtype.ext
  funext i
  change c • u.1 i = Polynomial.C c * u.1 i
  rw [Algebra.smul_def, Polynomial.algebraMap_eq]

noncomputable def modZMap {a b : SimplexCategory} (α : a ⟶ b) :
    modZ k a →ₗ[Polynomial k] modZ k b where
  toFun u := ⟨pushSimplex α u.1, by
    change evalZeroAlg k (∑ j, pushSimplex α u.1 j) = 0
    rw [sum_pushSimplex]
    exact u.2⟩
  map_add' u₁ u₂ := Subtype.ext (pushSimplex_add α u₁.1 u₂.1)
  map_smul' p u := Subtype.ext (pushSimplex_smul α p u.1)

def modS (a : SimplexCategory) : Submodule k (Fin (a.len + 1) → k) where
  carrier := {v | (∑ i : Fin (a.len + 1), v i) = 0}
  add_mem' {v₁ v₂} h₁ h₂ := by
    change (∑ i, (v₁ i + v₂ i)) = 0
    rw [Finset.sum_add_distrib, h₁, h₂, add_zero]
  zero_mem' := by simp
  smul_mem' c v hv := by
    change (∑ i, c * v i) = 0
    rw [← Finset.mul_sum, hv, mul_zero]

def modSMap {a b : SimplexCategory} (α : a ⟶ b) : modS k a →ₗ[k] modS k b where
  toFun v := ⟨pushSimplex α v.1, by
    change (∑ j, pushSimplex α v.1 j) = 0
    rw [sum_pushSimplex]
    exact v.2⟩
  map_add' v₁ v₂ := Subtype.ext (pushSimplex_add α v₁.1 v₂.1)
  map_smul' c v := Subtype.ext (pushSimplex_smul α c v.1)

structure ModX (k : Type) [Field k] (a : SimplexCategory) where
  val : modS k a

namespace ModX

variable {k}

instance (a : SimplexCategory) : AddCommGroup (ModX k a) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := congrArg mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg mk (zero_add a.val)
  add_zero a := congrArg mk (add_zero a.val)
  nsmul_zero a := congrArg mk (zero_smul ℕ a.val)
  nsmul_succ n a := congrArg mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg mk (zero_smul ℤ a.val)
  zsmul_succ' n a := congrArg mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg mk (sub_eq_add_neg a.val b.val)
  add_comm a b := congrArg mk (add_comm a.val b.val)

noncomputable instance (a : SimplexCategory) : Module (Polynomial k) (ModX k a) where
  smul p x := ⟨evalZeroAlg k p • x.val⟩
  one_smul x := congrArg mk (by change evalZeroAlg k 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul p q x := congrArg mk (by
    change evalZeroAlg k (p * q) • x.val = evalZeroAlg k p • (evalZeroAlg k q • x.val)
    rw [map_mul, mul_smul])
  smul_zero p := congrArg mk (smul_zero (evalZeroAlg k p))
  smul_add p x y := congrArg mk (smul_add (evalZeroAlg k p) x.val y.val)
  add_smul p q x := congrArg mk (by
    change evalZeroAlg k (p + q) • x.val = evalZeroAlg k p • x.val + evalZeroAlg k q • x.val
    rw [map_add, add_smul])
  zero_smul x := congrArg mk (by change evalZeroAlg k 0 • x.val = 0; rw [map_zero, zero_smul])

end ModX

noncomputable def xmodZ (a : SimplexCategory) : Submodule k (modZ k a) where
  carrier := {u | ∃ w : modZ k a, (Polynomial.X : Polynomial k) • w = u}
  add_mem' := by
    rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
    exact ⟨w₁ + w₂, smul_add _ _ _⟩
  zero_mem' := ⟨0, smul_zero _⟩
  smul_mem' := by
    rintro c _ ⟨w, rfl⟩
    refine ⟨Polynomial.C c • w, ?_⟩
    rw [modZ_smul_base]
    apply Subtype.ext
    funext i
    change Polynomial.X * (Polynomial.C c * w.1 i) = Polynomial.C c * (Polynomial.X * w.1 i)
    ring

noncomputable abbrev ModY (a : SimplexCategory) : Type :=
  modZ k a ⧸ xmodZ k a

noncomputable def modYMap {a b : SimplexCategory} (α : a ⟶ b) : ModY k a →ₗ[k] ModY k b :=
  Submodule.mapQ (xmodZ k a) (xmodZ k b)
    { toFun := modZMap k α
      map_add' := (modZMap k α).map_add
      map_smul' := fun c u => by
        change modZMap k α (c • u) = c • modZMap k α u
        rw [modZ_smul_base, modZ_smul_base]
        exact (modZMap k α).map_smul _ _ }
    (by
      rintro _ ⟨w, rfl⟩
      exact ⟨modZMap k α w, ((modZMap k α).map_smul Polynomial.X w).symm⟩)

noncomputable def piMod (a : SimplexCategory) : modZ k a →+ modS k a where
  toFun u := ⟨fun i => evalZeroAlg k (u.1 i), by
    change (∑ i, evalZeroAlg k (u.1 i)) = 0
    rw [← map_sum]
    exact u.2⟩
  map_zero' := Subtype.ext (by funext i; simp)
  map_add' u₁ u₂ := Subtype.ext (by funext i; simp [map_add])

noncomputable def piModY (a : SimplexCategory) : ModY k a →ₗ[k] modS k a :=
  Submodule.liftQ (xmodZ k a)
    { toFun := piMod k a
      map_add' := (piMod k a).map_add
      map_smul' := fun c u => by
        rw [modZ_smul_base]
        apply Subtype.ext
        funext i
        change evalZeroAlg k (Polynomial.C c * u.1 i) = c * evalZeroAlg k (u.1 i)
        rw [map_mul, evalZeroAlg_C] }
    (by
      rintro _ ⟨w, rfl⟩
      ext i
      change evalZeroAlg k (Polynomial.X * w.1 i) = 0
      rw [map_mul, evalZeroAlg_X, zero_mul])

noncomputable def objZ : CosimplicialObject (CommAlgCat.{0} k) where
  obj a := CommAlgCat.of k (SqZero (Polynomial k) (modZ k a))
  map α := CommAlgCat.ofHom (SqZero.mkAlgHom (AlgHom.id k (Polynomial k))
    (modZMap k α).toAddMonoidHom (fun p u => (modZMap k α).map_smul p u))
  map_id a := by
    ext x
    exact SqZero.ext rfl (Subtype.ext (pushSimplex_id a x.snd.1))
  map_comp α β := by
    ext x
    exact SqZero.ext rfl (Subtype.ext (pushSimplex_comp α β x.snd.1))

noncomputable def objX : CosimplicialObject (CommAlgCat.{0} k) where
  obj a := CommAlgCat.of k (SqZero (Polynomial k) (ModX k a))
  map α := CommAlgCat.ofHom (SqZero.mkAlgHom (AlgHom.id k (Polynomial k))
    { toFun := fun v => ⟨modSMap k α v.val⟩
      map_zero' := congrArg ModX.mk (map_zero _)
      map_add' := fun v₁ v₂ => congrArg ModX.mk (map_add _ _ _) }
    (fun p v => congrArg ModX.mk ((modSMap k α).map_smul (evalZeroAlg k p) v.val)))
  map_id a := by
    ext x
    exact SqZero.ext rfl (congrArg ModX.mk (Subtype.ext (pushSimplex_id a x.snd.val.1)))
  map_comp α β := by
    ext x
    exact SqZero.ext rfl (congrArg ModX.mk (Subtype.ext (pushSimplex_comp α β x.snd.val.1)))

noncomputable def objY : CosimplicialObject (CommAlgCat.{0} k) where
  obj a := CommAlgCat.of k (SqZero k (ModY k a))
  map α := CommAlgCat.ofHom (SqZero.mkAlgHom (AlgHom.id k k)
    (modYMap k α).toAddMonoidHom (fun c u => (modYMap k α).map_smul c u))
  map_id a := by
    ext ⟨c, q⟩
    refine SqZero.ext rfl ?_
    induction q using Submodule.Quotient.induction_on with
    | _ u =>
      change Submodule.Quotient.mk (modZMap k (𝟙 a) u) = Submodule.Quotient.mk u
      exact congrArg Submodule.Quotient.mk (Subtype.ext (pushSimplex_id a u.1))
  map_comp α β := by
    ext ⟨c, q⟩
    refine SqZero.ext rfl ?_
    induction q using Submodule.Quotient.induction_on with
    | _ u =>
      change Submodule.Quotient.mk (modZMap k (α ≫ β) u) =
        Submodule.Quotient.mk (modZMap k β (modZMap k α u))
      exact congrArg Submodule.Quotient.mk (Subtype.ext (pushSimplex_comp α β u.1))

noncomputable def objP : CosimplicialObject (CommAlgCat.{0} k) where
  obj a := CommAlgCat.of k (SqZero k (modS k a))
  map α := CommAlgCat.ofHom (SqZero.mkAlgHom (AlgHom.id k k)
    (modSMap k α).toAddMonoidHom (fun c v => (modSMap k α).map_smul c v))
  map_id a := by
    ext x
    exact SqZero.ext rfl (Subtype.ext (pushSimplex_id a x.snd.1))
  map_comp α β := by
    ext x
    exact SqZero.ext rfl (Subtype.ext (pushSimplex_comp α β x.snd.1))

noncomputable def mapF : objZ k ⟶ objX k where
  app a := CommAlgCat.ofHom (SqZero.mkAlgHom (AlgHom.id k (Polynomial k))
    { toFun := fun u => ⟨piMod k a u⟩
      map_zero' := congrArg ModX.mk (map_zero _)
      map_add' := fun u₁ u₂ => congrArg ModX.mk (map_add _ _ _) }
    (fun p u => congrArg ModX.mk (Subtype.ext (by
      funext i
      change evalZeroAlg k (p * u.1 i) = evalZeroAlg k p * evalZeroAlg k (u.1 i)
      exact map_mul _ _ _))))
  naturality a b α := by
    ext x
    refine SqZero.ext rfl (congrArg ModX.mk (Subtype.ext ?_))
    exact (pushSimplex_map (evalZeroAlg k).toAddMonoidHom α x.snd.1).symm

noncomputable def mapG : objZ k ⟶ objY k where
  app a := CommAlgCat.ofHom (SqZero.mkAlgHom (evalZeroAlg k)
    (Submodule.mkQ (xmodZ k a)).toAddMonoidHom
    (fun p u => by
      rcases eq_C_evalZero_add_X_mul k p with ⟨q, hp⟩
      change Submodule.Quotient.mk (p • u) =
        evalZeroAlg k p • (Submodule.Quotient.mk u : ModY k a)
      conv_lhs => rw [hp]
      rw [add_smul, Submodule.Quotient.mk_add]
      have hkill : (Submodule.Quotient.mk ((Polynomial.X * q) • u) : ModY k a) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨q • u, by rw [← mul_smul]⟩
      rw [hkill, add_zero, ← Submodule.Quotient.mk_smul, modZ_smul_base]))
  naturality _ _ _ := by
    ext x
    exact SqZero.ext rfl rfl

noncomputable def mapInl : objX k ⟶ objP k where
  app a := CommAlgCat.ofHom (SqZero.mkAlgHom (evalZeroAlg k)
    { toFun := fun v => v.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ => rfl))
  naturality _ _ _ := by
    ext x
    exact SqZero.ext rfl rfl

noncomputable def mapInr : objY k ⟶ objP k where
  app a := CommAlgCat.ofHom (SqZero.mkAlgHom (AlgHom.id k k)
    (piModY k a).toAddMonoidHom (fun c q => (piModY k a).map_smul c q))
  naturality a b α := by
    ext ⟨c, q⟩
    refine SqZero.ext rfl ?_
    induction q using Submodule.Quotient.induction_on with
    | _ u =>
      apply Subtype.ext
      exact (pushSimplex_map (evalZeroAlg k).toAddMonoidHom α u.1).symm

noncomputable def polyInlAlg {M : Type}
    [AddCommGroup M] [Module (Polynomial k) M] :
    Polynomial k →ₐ[k] SqZero (Polynomial k) M where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' p q := SqZero.ext rfl (by change 0 = p • (0 : M) + q • (0 : M); simp)
  map_zero' := rfl
  map_add' _ _ := SqZero.ext rfl (add_zero 0).symm
  commutes' _ := rfl

noncomputable def mapJZ : constPoly k ⟶ objZ k where
  app _ := CommAlgCat.ofHom (polyInlAlg k)
  naturality _ _ _ := by
    ext p
    exact SqZero.ext rfl (Subtype.ext (pushSimplex_zero _).symm)

noncomputable def mapJY : constBase k ⟶ objY k where
  app a := CommAlgCat.ofHom (Algebra.ofId k (SqZero k (ModY k a)))
  naturality _ _ _ := by ext

/-! ### Step 1: `mapG` is a pushout of `baseAug`, hence a cofibration -/

noncomputable def descBaseApp {W : Type} [CommRing W] [Algebra k W]
    (a : SimplexCategory) (φ : SqZero (Polynomial k) (modZ k a) →ₐ[k] W)
    (hX : φ ⟨Polynomial.X, 0⟩ = 0) : SqZero k (ModY k a) →ₐ[k] W :=
  let τ : modZ k a →ₗ[k] W :=
    { toFun := fun u => φ ⟨0, u⟩
      map_add' := fun u₁ u₂ => by
        have h : (⟨0, u₁ + u₂⟩ : SqZero (Polynomial k) (modZ k a)) = ⟨0, u₁⟩ + ⟨0, u₂⟩ :=
          SqZero.ext (add_zero 0).symm rfl
        rw [h, map_add]
      map_smul' := fun c u => by
        rw [modZ_smul_base]
        have h : (⟨0, Polynomial.C c • u⟩ : SqZero (Polynomial k) (modZ k a)) =
            ⟨Polynomial.C c, 0⟩ * ⟨0, u⟩ := (SqZero.inl_mul_inr (Polynomial.C c) u).symm
        calc φ ⟨0, Polynomial.C c • u⟩
            = φ ⟨Polynomial.C c, 0⟩ * φ ⟨0, u⟩ := (congrArg φ h).trans (map_mul φ _ _)
          _ = algebraMap k W c * φ ⟨0, u⟩ := congrArg (· * φ ⟨0, u⟩) (φ.commutes c)
          _ = c • φ ⟨0, u⟩ := (Algebra.smul_def c _).symm }
  let τQ : ModY k a →ₗ[k] W :=
    Submodule.liftQ (xmodZ k a) τ (by
      rintro _ ⟨w, rfl⟩
      have h : (⟨0, (Polynomial.X : Polynomial k) • w⟩ : SqZero (Polynomial k) (modZ k a)) =
          ⟨Polynomial.X, 0⟩ * ⟨0, w⟩ := (SqZero.inl_mul_inr (Polynomial.X : Polynomial k) w).symm
      exact (congrArg φ h).trans ((map_mul φ _ _).trans (by rw [hX, zero_mul])))
  SqZero.descAlgHom τQ.toAddMonoidHom
    (fun c q => by
      change τQ (c • q) = algebraMap k W c * τQ q
      rw [τQ.map_smul, Algebra.smul_def])
    (fun q₁ q₂ => by
      induction q₁ using Submodule.Quotient.induction_on with
      | _ u₁ =>
        induction q₂ using Submodule.Quotient.induction_on with
        | _ u₂ =>
          change φ ⟨0, u₁⟩ * φ ⟨0, u₂⟩ = 0
          rw [← map_mul, SqZero.inr_mul_inr, map_zero])

lemma isPushout_base : IsPushout (mapJZ k) (baseAug k) (mapG k) (mapJY k) := by
  have hw : mapJZ k ≫ mapG k = baseAug k ≫ mapJY k := by
    ext a p
    exact SqZero.ext rfl (map_zero _)
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw (fun s => ?_) (fun s => ?_) (fun s => ?_)
    (fun s m hm₁ _ => ?_)⟩⟩
  · have hX : ∀ a : SimplexCategory, (s.inl.app a).hom ⟨Polynomial.X, 0⟩ = 0 := by
      intro a
      have hc := ConcreteCategory.congr_hom (congr_app s.condition a) Polynomial.X
      change ((mapJZ k ≫ s.inl).app a).hom Polynomial.X = 0
      rw [hc]
      change (s.inr.app a).hom (evalZeroAlg k Polynomial.X) = 0
      rw [evalZeroAlg_X]
      exact (s.inr.app a).hom.map_zero
    refine
      { app := fun a => CommAlgCat.ofHom (descBaseApp k a (s.inl.app a).hom (hX a))
        naturality := fun a b α => ?_ }
    ext ⟨c, q⟩
    induction q using Submodule.Quotient.induction_on with
    | _ u =>
      have hm := (s.pt.map α).hom.map_add (algebraMap k (s.pt.obj a) c)
        ((s.inl.app a).hom ⟨0, u⟩)
      refine (congrArg₂ (· + ·) ((s.pt.map α).hom.commutes c).symm
        (ConcreteCategory.congr_hom (s.inl.naturality α) ⟨0, u⟩)).trans hm.symm
  · ext a x
    change algebraMap k (s.pt.obj a) (evalZeroAlg k x.fst) + (s.inl.app a).hom ⟨0, x.snd⟩ =
      (s.inl.app a).hom x
    have hd : (s.inl.app a).hom x =
        (s.inl.app a).hom ⟨x.fst, 0⟩ + (s.inl.app a).hom ⟨0, x.snd⟩ :=
      (congrArg (s.inl.app a).hom (SqZero.decomp x)).trans ((s.inl.app a).hom.map_add _ _)
    rw [hd]
    congr 1
    have hc := ConcreteCategory.congr_hom (congr_app s.condition a) x.fst
    have hrhs : ((baseAug k ≫ s.inr).app a).hom x.fst =
        algebraMap k (s.pt.obj a) (evalZeroAlg k x.fst) :=
      algHom_from_base_eq k (s.inr.app a).hom (evalZeroAlg k x.fst)
    exact (hc.trans hrhs).symm
  · ext a
  · ext a ⟨c, q⟩
    induction q using Submodule.Quotient.induction_on with
    | _ u =>
      have hgu : ((mapG k).app a).hom ⟨Polynomial.C c, u⟩ = ⟨c, Submodule.Quotient.mk u⟩ :=
        SqZero.ext (evalZeroAlg_C k c) rfl
      have h1 : (m.app a).hom (((mapG k).app a).hom ⟨Polynomial.C c, u⟩) =
          (s.inl.app a).hom ⟨Polynomial.C c, u⟩ :=
        ConcreteCategory.congr_hom (congr_app hm₁ a) ⟨Polynomial.C c, u⟩
      refine ((congrArg (m.app a).hom hgu.symm).trans h1).trans ?_
      have hd : (s.inl.app a).hom ⟨Polynomial.C c, u⟩ =
          (s.inl.app a).hom ⟨Polynomial.C c, 0⟩ + (s.inl.app a).hom ⟨0, u⟩ :=
        (congrArg (s.inl.app a).hom
          (SqZero.decomp (⟨Polynomial.C c, u⟩ : SqZero (Polynomial k) (modZ k a)))).trans
          (map_add (s.inl.app a).hom _ _)
      exact hd.trans (congrArg (· + (s.inl.app a).hom ⟨0, u⟩) ((s.inl.app a).hom.commutes c))

lemma mapG_cofibration : cosimpAlgCofibration k (mapG k) :=
  cofibration_of_isPushout k (baseAug_cofibration k) (isPushout_base k)

/-! ### Step 2: `IsPushout (mapF k) (mapG k) (mapInl k) (mapInr k)` -/

noncomputable def descMainApp {W : Type} [CommRing W] [Algebra k W]
    (a : SimplexCategory) (φ : SqZero (Polynomial k) (ModX k a) →ₐ[k] W) :
    SqZero k (modS k a) →ₐ[k] W :=
  SqZero.descAlgHom
    { toFun := fun v => φ ⟨0, ⟨v⟩⟩
      map_zero' := map_zero φ
      map_add' := fun v₁ v₂ => by
        have h : (⟨0, ⟨v₁ + v₂⟩⟩ : SqZero (Polynomial k) (ModX k a)) = ⟨0, ⟨v₁⟩⟩ + ⟨0, ⟨v₂⟩⟩ :=
          SqZero.ext (add_zero 0).symm rfl
        rw [h, map_add] }
    (fun c v => by
      have h : (⟨0, ⟨c • v⟩⟩ : SqZero (Polynomial k) (ModX k a)) =
          ⟨Polynomial.C c, 0⟩ * ⟨0, ⟨v⟩⟩ := by
        rw [SqZero.inl_mul_inr]
        exact SqZero.ext rfl (congrArg ModX.mk (by
          change c • v = evalZeroAlg k (Polynomial.C c) • v
          rw [evalZeroAlg_C]))
      change φ ⟨0, ⟨c • v⟩⟩ = algebraMap k W c * φ ⟨0, ⟨v⟩⟩
      rw [h, map_mul]
      congr 1
      exact φ.commutes c)
    (fun v₁ v₂ => by
      change φ ⟨0, ⟨v₁⟩⟩ * φ ⟨0, ⟨v₂⟩⟩ = 0
      rw [← map_mul, SqZero.inr_mul_inr, map_zero])

lemma isPushout_main : IsPushout (mapF k) (mapG k) (mapInl k) (mapInr k) := by
  have hw : mapF k ≫ mapInl k = mapG k ≫ mapInr k := by
    ext a x
    exact SqZero.ext rfl rfl
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw (fun s => ?_) (fun s => ?_) (fun s => ?_)
    (fun s m hm₁ _ => ?_)⟩⟩
  · refine
      { app := fun a => CommAlgCat.ofHom (descMainApp k a (s.inl.app a).hom)
        naturality := fun a b α => ?_ }
    ext ⟨c, v⟩
    have hm := (s.pt.map α).hom.map_add (algebraMap k (s.pt.obj a) c)
      ((s.inl.app a).hom ⟨0, ⟨v⟩⟩)
    exact (congrArg₂ (· + ·) ((s.pt.map α).hom.commutes c).symm
      (ConcreteCategory.congr_hom (s.inl.naturality α) ⟨0, ⟨v⟩⟩)).trans hm.symm
  · have hX : ∀ a : SimplexCategory, (s.inl.app a).hom ⟨Polynomial.X, 0⟩ = 0 := by
      intro a
      have hfX : ((mapF k).app a).hom ⟨Polynomial.X, 0⟩ = ⟨Polynomial.X, 0⟩ :=
        SqZero.ext rfl (congrArg ModX.mk (Subtype.ext (funext fun _ => map_zero _)))
      have hc := ConcreteCategory.congr_hom (congr_app s.condition a) ⟨Polynomial.X, 0⟩
      have hg0 : ((mapG k).app a).hom ⟨Polynomial.X, 0⟩ = 0 :=
        SqZero.ext (evalZeroAlg_X k) (map_zero _)
      rw [← hfX]
      exact hc.trans ((congrArg (s.inr.app a).hom hg0).trans (s.inr.app a).hom.map_zero)
    ext a x
    change algebraMap k (s.pt.obj a) (evalZeroAlg k x.fst) + (s.inl.app a).hom ⟨0, x.snd⟩ =
      (s.inl.app a).hom x
    have hd : (s.inl.app a).hom x =
        (s.inl.app a).hom ⟨x.fst, 0⟩ + (s.inl.app a).hom ⟨0, x.snd⟩ :=
      (congrArg (s.inl.app a).hom (SqZero.decomp x)).trans ((s.inl.app a).hom.map_add _ _)
    rw [hd]
    congr 1
    symm
    exact algHom_eq_comp_evalZero k ((s.inl.app a).hom.comp (polyInlAlg k)) (hX a) x.fst
  · ext a ⟨c, q⟩
    induction q using Submodule.Quotient.induction_on with
    | _ u =>
      have hgu : ((mapG k).app a).hom ⟨Polynomial.C c, u⟩ = ⟨c, Submodule.Quotient.mk u⟩ :=
        SqZero.ext (evalZeroAlg_C k c) rfl
      have hc := ConcreteCategory.congr_hom (congr_app s.condition a) ⟨Polynomial.C c, u⟩
      have hd : (s.inl.app a).hom ⟨Polynomial.C c, ⟨piMod k a u⟩⟩ =
          algebraMap k (s.pt.obj a) c + (s.inl.app a).hom ⟨0, ⟨piMod k a u⟩⟩ := by
        have h1 := (congrArg (s.inl.app a).hom
          (SqZero.decomp
            (⟨Polynomial.C c, ⟨piMod k a u⟩⟩ : SqZero (Polynomial k) (ModX k a)))).trans
          ((s.inl.app a).hom.map_add _ _)
        rw [h1]
        congr 1
        exact (s.inl.app a).hom.commutes c
      exact hd.symm.trans (hc.trans (congrArg (s.inr.app a).hom hgu))
  · ext a ⟨c, v⟩
    have hlu : ((mapInl k).app a).hom ⟨Polynomial.C c, ⟨v⟩⟩ = ⟨c, v⟩ :=
      SqZero.ext (evalZeroAlg_C k c) rfl
    have h1 : (m.app a).hom (((mapInl k).app a).hom ⟨Polynomial.C c, ⟨v⟩⟩) =
        (s.inl.app a).hom ⟨Polynomial.C c, ⟨v⟩⟩ :=
      ConcreteCategory.congr_hom (congr_app hm₁ a) ⟨Polynomial.C c, ⟨v⟩⟩
    refine ((congrArg (m.app a).hom hlu.symm).trans h1).trans ?_
    have hd : (s.inl.app a).hom ⟨Polynomial.C c, ⟨v⟩⟩ =
        (s.inl.app a).hom ⟨Polynomial.C c, 0⟩ + (s.inl.app a).hom ⟨0, ⟨v⟩⟩ :=
      (congrArg (s.inl.app a).hom
        (SqZero.decomp (⟨Polynomial.C c, ⟨v⟩⟩ : SqZero (Polynomial k) (ModX k a)))).trans
        (map_add (s.inl.app a).hom _ _)
    exact hd.trans (congrArg (· + (s.inl.app a).hom ⟨0, ⟨v⟩⟩) ((s.inl.app a).hom.commutes c))

/-! ### Step 3: `mapF` is a weak equivalence -/

lemma sqZero_sum_fst {ι R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (g : ι → SqZero R M) :
    (∑ i ∈ s, g i).fst = ∑ i ∈ s, (g i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

lemma sqZero_sum_snd {ι R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (g : ι → SqZero R M) :
    (∑ i ∈ s, g i).snd = ∑ i ∈ s, (g i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

lemma objZ_d_eq (n : ℕ) (x : SqZero (Polynomial k) (modZ k ⦋n⦌)) :
    ((((toCochainComplex k).obj (objZ k)).d n (n + 1)).hom x).fst =
      (∑ p : Fin (n + 2), (-1 : ℤ) ^ (p : ℕ) • x.fst) ∧
    ((((toCochainComplex k).obj (objZ k)).d n (n + 1)).hom x).snd.1 =
      cofaceDiff n x.snd.1 := by
  have hd := toCochain_d_apply (objZ k) n x
  let g : Fin (n + 2) → SqZero (Polynomial k) (modZ k ⦋n + 1⦌) :=
    fun p => (-1 : ℤ) ^ (p : ℕ) • ((objZ k).δ p).hom x
  constructor
  · exact (congrArg SqZero.fst hd).trans (sqZero_sum_fst Finset.univ g)
  · exact (congrArg (fun t => t.snd.1) hd).trans
      ((congrArg Subtype.val (sqZero_sum_snd Finset.univ g)).trans
        (AddSubmonoidClass.coe_finsetSum
          (fun p : Fin (n + 2) => (-1 : ℤ) ^ (p : ℕ) • modZMap k (SimplexCategory.δ p) x.snd)
          Finset.univ))

lemma mapF_weakEquiv : cosimpAlgWeakEquiv k (mapF k) := by
  classical
  let K := (toCochainComplex k).obj (objZ k)
  let φ := (toCochainComplex k).map (mapF k)
  change QuasiIso φ
  let h : ∀ n : ℕ, K.X (n + 1) → K.X n := fun n (z : SqZero (Polynomial k) (modZ k ⦋n + 1⦌)) =>
    if hz : ∀ j : Fin (n + 2), evalZeroAlg k (z.snd.1 j) = 0 then
      (⟨0, ⟨contractHomotopy n z.snd.1, by
        change evalZeroAlg k (∑ a : Fin (n + 1), z.snd.1 a.succ) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun a _ => hz a.succ⟩⟩ : SqZero (Polynomial k) (modZ k ⦋n⦌))
    else (0 : SqZero (Polynomial k) (modZ k ⦋n⦌))
  have hker_iff : ∀ n (z : SqZero (Polynomial k) (modZ k ⦋n⦌)),
      (φ.f n).hom z = 0 ↔ z.fst = 0 ∧ ∀ j : Fin (n + 1), evalZeroAlg k (z.snd.1 j) = 0 := by
    intro n z
    constructor
    · intro hz
      have hz' : ((mapF k).app ⦋n⦌).hom z = 0 := hz
      refine ⟨congrArg SqZero.fst hz', fun j => ?_⟩
      have hs : (piMod k ⦋n⦌ z.snd).1 = 0 :=
        congrArg (fun t : SqZero (Polynomial k) (ModX k ⦋n⦌) => t.snd.val.1) hz'
      exact congrFun hs j
    · rintro ⟨h1, h2⟩
      exact SqZero.ext h1 (congrArg ModX.mk (Subtype.ext (funext h2)))
  have h_apply : ∀ n (z : SqZero (Polynomial k) (modZ k ⦋n + 1⦌))
      (hz : ∀ j : Fin (n + 2), evalZeroAlg k (z.snd.1 j) = 0),
      (h n z : SqZero (Polynomial k) (modZ k ⦋n⦌)).fst = 0 ∧
      (h n z : SqZero (Polynomial k) (modZ k ⦋n⦌)).snd.1 = contractHomotopy n z.snd.1 := by
    intro n z hz
    simp [h, hz]
  have hd_ker : ∀ n (z : SqZero (Polynomial k) (modZ k ⦋n⦌)),
      (∀ i : Fin (n + 1), evalZeroAlg k (z.snd.1 i) = 0) →
      ∀ j : Fin (n + 2), evalZeroAlg k (cofaceDiff n z.snd.1 j) = 0 := by
    intro n z hz j
    simp only [cofaceDiff, Finset.sum_apply, Pi.smul_apply, pushSimplex, map_sum, map_zsmul]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Finset.sum_eq_zero fun i _ => hz i, smul_zero]
  refine quasiIso_of_surj_and_contractible_ker φ ?_ h ?_ ?_ ?_ ?_
  · intro n (y : SqZero (Polynomial k) (ModX k ⦋n⦌))
    refine ⟨(⟨y.fst, ⟨fun i => Polynomial.C (y.snd.val.1 i), ?_⟩⟩ :
        SqZero (Polynomial k) (modZ k ⦋n⦌)), ?_⟩
    · change evalZeroAlg k (∑ i, Polynomial.C (y.snd.val.1 i)) = 0
      rw [map_sum]
      simp only [evalZeroAlg_C]
      exact y.snd.val.2
    · refine SqZero.ext rfl (congrArg ModX.mk (Subtype.ext ?_))
      funext i
      exact evalZeroAlg_C k (y.snd.val.1 i)
  · intro n
    have hz0 : ∀ j : Fin (n + 2), evalZeroAlg k ((0 : modZ k ⦋n + 1⦌).1 j) = 0 :=
      fun _ => map_zero _
    exact SqZero.ext (h_apply n 0 hz0).1 (Subtype.ext (h_apply n 0 hz0).2)
  · intro n (z : SqZero (Polynomial k) (modZ k ⦋n + 1⦌)) hz
    have hz' := (hker_iff (n + 1) z).mp hz
    refine (hker_iff n (h n z)).mpr ⟨(h_apply n z hz'.2).1, fun a => ?_⟩
    rw [(h_apply n z hz'.2).2]
    exact hz'.2 a.succ
  · intro (z : SqZero (Polynomial k) (modZ k ⦋0⦌)) hz
    rw [hker_iff] at hz
    have hd := objZ_d_eq k 0 z
    have hdk : ∀ j : Fin 2, evalZeroAlg k (((K.d 0 1).hom z).snd.1 j) = 0 := by
      intro j; rw [hd.2]; exact hd_ker 0 z hz.2 j
    refine SqZero.ext ?_ (Subtype.ext ?_)
    · rw [(h_apply 0 ((K.d 0 1).hom z) hdk).1, hz.1]
    · rw [(h_apply 0 ((K.d 0 1).hom z) hdk).2, hd.2, contract_zero]
  · intro m (z : SqZero (Polynomial k) (modZ k ⦋m + 1⦌)) hz
    rw [hker_iff] at hz
    have h1 := h_apply m z hz.2
    have hd1 := objZ_d_eq k m (h m z)
    have hd2 := objZ_d_eq k (m + 1) z
    have hdk2 : ∀ j : Fin (m + 3),
        evalZeroAlg k (((K.d (m + 1) (m + 2)).hom z).snd.1 j) = 0 := by
      intro j; rw [hd2.2]; exact hd_ker (m + 1) z hz.2 j
    have h2 := h_apply (m + 1) ((K.d (m + 1) (m + 2)).hom z) hdk2
    refine SqZero.ext ?_ (Subtype.ext ?_)
    · change ((K.d m (m + 1)).hom (h m z)).fst +
        (h (m + 1) ((K.d (m + 1) (m + 2)).hom z) : SqZero (Polynomial k) (modZ k ⦋m + 1⦌)).fst =
        z.fst
      rw [hd1.1, h1.1, h2.1, hz.1]
      simp
    · change ((K.d m (m + 1)).hom (h m z)).snd.1 +
        (h (m + 1) ((K.d (m + 1) (m + 2)).hom z) : SqZero (Polynomial k) (modZ k ⦋m + 1⦌)).snd.1 =
        z.snd.1
      rw [hd1.2, h1.2, h2.2, hd2.2, contract_succ]

/-! ### Step 4: `mapInr` is NOT a weak equivalence -/

lemma mapInr_not_weakEquiv : ¬ cosimpAlgWeakEquiv k (mapInr k) := by
  intro hqi
  have : QuasiIso ((toCochainComplex k).map (mapInr k)) := hqi
  let u₀ : modZ k ⦋0⦌ := ⟨fun _ => Polynomial.X, by
    change evalZeroAlg k (∑ _ : Fin 1, Polynomial.X) = 0
    simp [evalZeroAlg_X]⟩
  let y₀ : SqZero k (ModY k ⦋0⦌) := ⟨0, Submodule.Quotient.mk u₀⟩
  have hy_coc : (((toCochainComplex k).obj (objY k)).d 0 1).hom y₀ = 0 := by
    rw [toCochain_d0_apply (objY k) y₀]
    refine SqZero.ext (sub_self (0 : k)) ?_
    change Submodule.Quotient.mk (modZMap k (SimplexCategory.δ (0 : Fin 2)) u₀ -
      modZMap k (SimplexCategory.δ (1 : Fin 2)) u₀) = (0 : ModY k ⦋1⦌)
    rw [Submodule.Quotient.mk_eq_zero]
    let w : modZ k ⦋1⦌ := ⟨fun j => if j = 0 then -1 else 1, by
      change evalZeroAlg k (∑ j : Fin 2, if j = 0 then (-1 : Polynomial k) else 1) = 0
      simp [Fin.sum_univ_two]⟩
    refine ⟨w, Subtype.ext ?_⟩
    funext j
    have hu₀ : u₀.1 = Pi.single (0 : Fin 1) (Polynomial.X : Polynomial k) := by
      funext i; rw [Fin.eq_zero i]; simp [u₀]
    change Polynomial.X * w.1 j =
      pushSimplex (SimplexCategory.δ (0 : Fin 2)) u₀.1 j -
        pushSimplex (SimplexCategory.δ (1 : Fin 2)) u₀.1 j
    rw [hu₀, pushSimplex_delta_single, pushSimplex_delta_single]
    have hs0 : (0 : Fin 2).succAbove (0 : Fin 1) = 1 := rfl
    have hs1 : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := rfl
    rw [hs0, hs1]
    fin_cases j <;> simp [w]
  have hy_img : (((toCochainComplex k).map (mapInr k)).f 0).hom y₀ = 0 := by
    refine SqZero.ext rfl (Subtype.ext ?_)
    funext _
    exact evalZeroAlg_X k
  have hy_zero : y₀ = 0 :=
    h0_injective_of_quasiIso ((toCochainComplex k).map (mapInr k)) hy_coc hy_img
  have hq_zero : (Submodule.Quotient.mk u₀ : ModY k ⦋0⦌) = 0 :=
    congrArg SqZero.snd hy_zero
  rw [Submodule.Quotient.mk_eq_zero] at hq_zero
  rcases hq_zero with ⟨v, hv⟩
  have hv0 : Polynomial.X * v.1 0 = Polynomial.X := congrFun (congrArg Subtype.val hv) 0
  have hv1 : v.1 0 = 1 := mul_left_cancel₀ Polynomial.X_ne_zero (by simpa using hv0)
  have hsum : evalZeroAlg k (v.1 0) = 0 := by
    have h2 : evalZeroAlg k (∑ i : Fin 1, v.1 i) = 0 := v.2
    simpa using h2
  rw [hv1, map_one] at hsum
  exact one_ne_zero hsum

theorem not_isLeftProper : ¬ IsLeftProperCosimpCommAlg k := fun h =>
  mapInr_not_weakEquiv k (h (mapF k) (mapG k) (mapInl k) (mapInr k)
    (mapF_weakEquiv k) (mapG_cofibration k) (isPushout_main k))

end Counterexample

end CosimpNotLeftProper

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_36802.main) := fun h =>
  CosimpNotLeftProper.not_isLeftProper ℚ (h ℚ)
