import OMAReductions.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1_H2_R2
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.SetLike.Fintype
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Rank
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.End
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Order.Atoms
import Mathlib.GroupTheory.Transfer
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.IntervalCases


-- Proof of Erdos1160.erdos_1160.R1.H1.R1.H3.R1.H2.R2.H4
-- Credit: @wojcik-kacper

-- Source module FrattiniGenerators
namespace Erdos1160Certificate.FrattiniGenerators

open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- Any tuple whose image generates the Frattini quotient generates the group itself. -/
theorem lift_generating_tuple {ι : Type*} (x : ι → G)
    (h : Subgroup.closure (Set.range (fun i => QuotientGroup.mk' (frattini G) (x i))) = ⊤) :
    Subgroup.closure (Set.range x) = ⊤ := by
  let q := QuotientGroup.mk' (frattini G)
  have hh : (Subgroup.closure (Set.range x)).map q = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact h
  apply frattini_nongenerating
  have he := congrArg (Subgroup.comap q) hh
  simpa [Subgroup.comap_map_eq, q] using he

private theorem conditions_at_maximal {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (M : Subgroup G) (hm : IsCoatom M) :
    (∀ g : G, g^p ∈ M) ∧ (∀ x y : G, (x*y)/(y*x) ∈ M) := by
  let : Group.IsNilpotent G := hG.isNilpotent
  let : M.Normal := NormalizerCondition.normal_of_coatom M
    (Group.normalizerCondition_of_isNilpotent (G:=G)) hm
  let q := QuotientGroup.mk' M
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective M
  let : Nontrivial (G ⧸ M) := not_subsingleton_iff_nontrivial.mp
    (fun h => hm.1 (QuotientGroup.subgroup_eq_top_of_subsingleton M h))
  let : IsSimpleGroup (G ⧸ M) := {
    eq_bot_or_eq_top_of_normal := by
      intro S _
      have hle : M ≤ S.comap q := QuotientGroup.le_comap_mk' M S
      by_cases h : S.comap q = M
      · left
        apply Subgroup.comap_injective hq
        simpa only [MonoidHom.comap_bot, QuotientGroup.ker_mk', q] using h
      · right
        apply Subgroup.comap_injective hq
        simpa only [Subgroup.comap_top] using (hm.ne_iff_eq_top hle).mp h }
  have hP := hG.to_quotient M
  let : Group.IsNilpotent (G ⧸ M) := hP.isNilpotent
  have hp : (Nat.card (G ⧸ M)).Prime := IsSimpleGroup.prime_card
  obtain ⟨k,hk⟩ := hP.exists_card_dvd_pow
  have hcard : Nat.card (G ⧸ M) = p :=
    (Nat.prime_dvd_prime_iff_eq hp Fact.out).mp (hp.dvd_of_dvd_pow hk)
  constructor
  · intro g
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow, ← hcard, pow_card_eq_one']
  · intro x y
    apply QuotientGroup.eq_iff_div_mem.mp
    simp only [QuotientGroup.mk_mul]
    exact IsMulCommutative.is_comm.comm _ _

theorem elementary_quotient {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    (∀ x : G ⧸ frattini G, x^p = 1) ∧
      (∀ x y : G ⧸ frattini G, x*y = y*x) := by
  have contain (z : G) (h : ∀ M : Subgroup G, IsCoatom M → z ∈ M) : z ∈ frattini G := by
    simpa only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq] using h
  constructor
  · intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact contain _ (fun M hm => (conditions_at_maximal hG M hm).1 g)
  · intro x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    apply QuotientGroup.eq_iff_div_mem.mpr
    exact contain _ (fun M hm => (conditions_at_maximal hG M hm).2 a b)

end Erdos1160Certificate.FrattiniGenerators

-- Source module FrattiniLinear
namespace Erdos1160Certificate.FrattiniLinear

/-- Over the prime residue ring every additive map is already linear. -/
def addAutEquivLinear (p : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    (V ≃+ V) ≃ (V ≃ₗ[ZMod p] V) where
  toFun e := {e with map_smul' := ZMod.map_smul e}
  invFun e := e.toAddEquiv
  left_inv e := by ext x; rfl
  right_inv e := by ext x; rfl

private theorem vector_structure (p : ℕ) [Fact p.Prime] (V : Type*)
    [AddCommGroup V] [Finite V] [Module (ZMod p) V] :
    ∃ d : ℕ, Nonempty (V ≃+ (Fin d → ZMod p)) ∧ Nat.card V = p^d ∧
      Nat.card (V ≃+ V) = ∏ i : Fin d, (p^d-p^i.val) := by
  classical
  let d := Module.finrank (ZMod p) V
  let b := Module.finBasis (ZMod p) V
  let e := b.equivFun
  have cardV : Nat.card V = p^d := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have gl : (V ≃+ V) ≃ Matrix.GeneralLinearGroup (Fin d) (ZMod p) :=
    (addAutEquivLinear p V).trans <|
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V).symm.toEquiv.trans
        (Matrix.GeneralLinearGroup.toLin' b).symm.toEquiv)
  refine ⟨d, ⟨e.toAddEquiv⟩, cardV, ?_⟩
  rw [Nat.card_congr gl]
  simpa only [ZMod.card] using Matrix.card_GL_field (𝔽:=ZMod p) d

/-- An elementary abelian group admits additive coordinates, and its full
automorphism count is the order of the general linear group. -/
theorem elementary_structure {p : ℕ} [Fact p.Prime] (Q : Type*) [Group Q] [Finite Q]
    (hpow : ∀ x : Q, x^p = 1) (hcomm : ∀ x y : Q, x*y = y*x) :
    ∃ d : ℕ, Nonempty (Q ≃* Multiplicative (Fin d → ZMod p)) ∧
      Nat.card Q = p^d ∧ Nat.card (MulAut Q) =
        ∏ i : Fin d, (p ^ d - p ^ i.val) := by
  let : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hcomm }
  let : Module (ZMod p) (Additive Q) :=
    AddCommGroup.zmodModule (fun x => hpow x.toMul)
  obtain ⟨d, ⟨e⟩, hcard, haut⟩ := vector_structure p (Additive Q)
  refine ⟨d, ⟨(MulEquiv.toAdditiveLeft).symm e⟩, hcard, ?_⟩
  exact (Nat.card_congr (MulEquiv.toAdditive (G:=Q) (H:=Q))).trans haut

theorem frattini_structure {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) :
    ∃ d : ℕ, Nonempty ((G ⧸ frattini G) ≃* Multiplicative (Fin d → ZMod p)) ∧
      Nat.card (G ⧸ frattini G) = p^d ∧ Nat.card (MulAut (G ⧸ frattini G)) =
        ∏ i : Fin d, (p ^ d - p ^ i.val) := by
  obtain ⟨hp,hcomm⟩ := FrattiniGenerators.elementary_quotient hG
  exact elementary_structure (G ⧸ frattini G) hp hcomm

end Erdos1160Certificate.FrattiniLinear

-- Source module RankLift
namespace Erdos1160Certificate.RankLift

open Subgroup

variable {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]

/-- Generating modulo any subgroup contained in the Frattini subgroup suffices. -/
theorem closure_top_of_quotient {ι : Type*} (hK : K ≤ frattini G) (x : ι → G)
    (h : closure (Set.range fun i => QuotientGroup.mk' K (x i)) = ⊤) :
    closure (Set.range x) = ⊤ := by
  let q := QuotientGroup.mk' K
  have hmap : (closure (Set.range x)).map q = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact h
  have hsup := congrArg (Subgroup.comap q) hmap
  have hfull : closure (Set.range x) ⊔ K = ⊤ := by
    simpa [q, Subgroup.comap_map_eq] using hsup
  apply frattini_nongenerating
  exact top_unique (hfull ▸ sup_le_sup_left hK _)

/-- Starting with a specified free presentation of the quotient, choose
lifts of those same generators. The free map is onto G, and projecting it
recovers the original presentation map as a homomorphism. -/
theorem lift_free_surjection {d : ℕ} (hK : K ≤ frattini G)
    (f : FreeGroup (Fin d) →* G ⧸ K) (hf : Function.Surjective f) :
    ∃ x : Fin d → G, Function.Surjective (FreeGroup.lift x) ∧
      (QuotientGroup.mk' K).comp (FreeGroup.lift x) = f := by
  let q := QuotientGroup.mk' K
  choose x hx using fun i : Fin d => QuotientGroup.mk'_surjective K (f (FreeGroup.of i))
  have same : q.comp (FreeGroup.lift x) = f := by
    apply FreeGroup.ext_hom
    intro i
    simpa [q] using hx i
  refine ⟨x, ?_, same⟩
  apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
  apply closure_top_of_quotient K hK
  have hgf : (fun i => q (x i)) = (fun i => f (FreeGroup.of i)) := funext hx
  change closure (Set.range (fun i => q (x i))) = ⊤
  rw [hgf, ←FreeGroup.range_lift_eq_closure]
  have he : FreeGroup.lift (fun i => f (FreeGroup.of i)) = f := by
    apply FreeGroup.ext_hom
    simp
  rw [he]
  exact MonoidHom.range_eq_top.mpr hf

/-- The same conclusion for a prescribed quotient model Q and epimorphism π. -/
theorem lift_free_surjection_of_epi {Q : Type*} [Group Q] {d : ℕ} (π : G →* Q)
    (hπ : Function.Surjective π) (hK : π.ker ≤ frattini G)
    (f : FreeGroup (Fin d) →* Q) (hf : Function.Surjective f) :
    ∃ x : Fin d → G, Function.Surjective (FreeGroup.lift x) ∧
      π.comp (FreeGroup.lift x) = f := by
  choose x hx using fun i : Fin d => hπ (f (FreeGroup.of i))
  have same : π.comp (FreeGroup.lift x) = f := by
    apply FreeGroup.ext_hom
    intro i
    simpa using hx i
  refine ⟨x, MonoidHom.range_eq_top.mp ?_, same⟩
  apply frattini_nongenerating
  have hfull : (FreeGroup.lift x).range.map π = ⊤ := by
    rw [MonoidHom.map_range, same]
    exact MonoidHom.range_eq_top.mpr hf
  have he := congrArg (Subgroup.comap π) hfull
  have hr : (FreeGroup.lift x).range ⊔ π.ker = ⊤ := by
    simpa only [Subgroup.comap_map_eq, Subgroup.comap_top] using he
  exact top_unique (hr ▸ sup_le_sup_left hK _)

theorem rank_quotient_eq (hK : K ≤ frattini G) : Group.rank (G ⧸ K) = Group.rank G := by
  classical
  let q := QuotientGroup.mk' K
  apply le_antisymm (Group.rank_le_of_surjective q (QuotientGroup.mk'_surjective K))
  obtain ⟨S,hs,hgen⟩ := Group.rank_spec (G ⧸ K)
  choose x hx using fun a : S => QuotientGroup.mk'_surjective K a.val
  have image : Set.range (fun a : S => q (x a)) = S := by
    have ee : (fun a : S => q (x a)) = (fun a : S => a.val) := funext hx
    rw [ee]
    exact Subtype.range_coe
  have htop := closure_top_of_quotient K hK x (image ▸ hgen)
  let T := Finset.univ.image x
  have ht : (T : Set G) = Set.range x := by simp [T]
  have hle := Group.rank_le (S:=T) (ht ▸ htop)
  exact hle.trans (by simpa [T,hs] using Finset.card_image_le (s:=(Finset.univ : Finset S)) (f:=x))

end Erdos1160Certificate.RankLift

-- Source module FrattiniRankInvariance
namespace Erdos1160Certificate.RankLift
open Subgroup
variable {G : Type*} [Group G] (K : Subgroup G) [K.Normal]

theorem frattini_comap_of_le (hK : K ≤ frattini G) :
    (frattini (G ⧸ K)).comap (QuotientGroup.mk' K) = frattini G := by
  let q := QuotientGroup.mk' K
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective K
  apply le_antisymm _ (frattini_le_comap_frattini_of_surjective hq)
  intro g hg
  simp only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq]
  intro M hm
  have hker : q.ker ≤ M := by
    rw [show q.ker = K from QuotientGroup.ker_mk' K]
    exact hK.trans (frattini_le_coatom hm)
  have restore := Subgroup.comap_map_eq_self hker
  have coat : IsCoatom (M.map q) := by
    constructor
    · intro h
      have he := congrArg (Subgroup.comap q) h
      rw [restore,Subgroup.comap_top] at he
      exact hm.1 he
    · intro L hL
      have lt : M < L.comap q := by
        rwa [←restore, Subgroup.comap_lt_comap_of_surjective hq]
      apply Subgroup.comap_injective hq
      rw [Subgroup.comap_top]
      exact hm.2 _ lt
  have hmem : g ∈ (M.map q).comap q := frattini_le_coatom coat hg
  rwa [restore] at hmem

theorem frattini_map_of_le (hK : K ≤ frattini G) :
    (frattini G).map (QuotientGroup.mk' K) = frattini (G ⧸ K) := by
  nth_rewrite 1 [←frattini_comap_of_le K hK]
  exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) _

/-- Quotienting by a normal subgroup inside Φ leaves the Frattini quotient
unchanged as a group, thus also its dimension over the prime field. -/
noncomputable def frattini_quotient_congr (hK : K ≤ frattini G) :
    ((G ⧸ K) ⧸ frattini (G ⧸ K)) ≃* (G ⧸ frattini G) :=
  (QuotientGroup.quotientMulEquivOfEq (frattini_map_of_le K hK).symm).trans
    (QuotientGroup.quotientQuotientEquivQuotient K (frattini G) hK)

end Erdos1160Certificate.RankLift

-- Source module OfficialCountBridge
namespace Erdos1160Certificate.OfficialCount

open CategoryTheory

-- These three lemmas are from the merged reduction Erdos1160.erdos_1160.R2
-- by @wojcik-kacper and establish finiteness without any external assumptions.
lemma finiteGrp_iso_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) : Nonempty (G ≅ H) :=
  ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
     inv := FiniteGrp.ofHom e.symm.toMonoidHom
     hom_inv_id := by ext x; exact e.symm_apply_apply x
     inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

lemma mulEquiv_of_finiteGrp_iso {G H : FiniteGrp.{0}} (e : G ≅ H) : Nonempty (G ≃* H) :=
  ⟨{ toFun := e.hom.hom.hom
     invFun := e.inv.hom.hom
     left_inv := fun x => congrArg (fun f : G ⟶ G => f.hom.hom x) e.hom_inv_id
     right_inv := fun x => congrArg (fun f : H ⟶ H => f.hom.hom x) e.inv_hom_id
     map_mul' := e.hom.hom.hom.map_mul }⟩

lemma finite_groups_of_order (k : ℕ) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = k}).Finite := by
  classical
  let mkQ : (Fin k → Fin k → Fin k) → Set (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    fun m => if h : ∃ g : Group (Fin k), g.mul = m then
      {Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) (@FiniteGrp.of (Fin k) h.choose _)}
    else ∅
  have hfin : (⋃ m : Fin k → Fin k → Fin k, mkQ m).Finite :=
    Set.finite_iUnion fun m => by
      dsimp only [mkQ]
      split_ifs
      · exact Set.finite_singleton _
      · exact Set.finite_empty
  refine hfin.subset ?_
  rintro _ ⟨G, hG, rfl⟩
  have e : G ≃ Fin k := Finite.equivFinOfCardEq hG
  let gFin : Group (Fin k) := e.symm.group
  have hex : ∃ g : Group (Fin k), g.mul = gFin.mul := ⟨gFin, rfl⟩
  refine Set.mem_iUnion.mpr ⟨gFin.mul, ?_⟩
  dsimp only [mkQ]
  rw [dif_pos hex, Set.mem_singleton_iff]
  apply Quotient.sound
  have iso : G ≃* @FiniteGrp.of (Fin k) hex.choose _ :=
    { toEquiv := e
      map_mul' := fun x y => by
        change e (x * y) = hex.choose.mul (e x) (e y)
        rw [hex.choose_spec]
        change e (x * y) = e (e.symm (e x) * e.symm (e y))
        simp }
  exact finiteGrp_iso_of_mulEquiv iso

abbrev IsoClass := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def classOf (G : FiniteGrp.{0}) : IsoClass := Quotient.mk _ G

def classesOfOrder (n : ℕ) : Set IsoClass := classOf '' {G | Nat.card G = n}

def familyClasses {ι : Type*} (F : ι → FiniteGrp.{0}) : Set IsoClass :=
  Set.range fun i => classOf (F i)

theorem family_count_le {ι : Type*} (F : ι → FiniteGrp.{0}) (n : ℕ)
    (hcard : ∀ i, Nat.card (F i) = n) :
    (familyClasses F).ncard ≤ (classesOfOrder n).ncard := by
  apply Set.ncard_le_ncard _ (finite_groups_of_order n)
  rintro _ ⟨i, rfl⟩
  exact ⟨F i, hcard i, rfl⟩

noncomputable def classEnumeration {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) :
    (familyClasses F) ≃ Fin (familyClasses F).ncard := by
  letI : Finite (familyClasses F) := Set.finite_range _
  exact Finite.equivFinOfCardEq rfl

noncomputable def label {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i : ι) :
    Fin (familyClasses F).ncard := classEnumeration F ⟨classOf (F i), i, rfl⟩

theorem label_eq_iff {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i j : ι) :
    label F i = label F j ↔ Nonempty (F i ≅ F j) := by
  constructor
  · intro h
    have hs := (classEnumeration F).injective h
    exact Quotient.exact (congrArg Subtype.val hs)
  · intro h
    apply (classEnumeration F).congr_arg
    apply Subtype.ext
    exact Quotient.sound h

noncomputable def representative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0})
    (c : Fin (familyClasses F).ncard) : ι :=
  ((classEnumeration F).symm c).property.choose

@[simp] theorem label_representative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0})
    (c : Fin (familyClasses F).ncard) : label F (representative F c) = c := by
  have h := ((classEnumeration F).symm c).property.choose_spec
  apply (classEnumeration F).symm.injective
  rw [label, Equiv.symm_apply_apply]
  apply Subtype.ext
  exact h

theorem representative_injective {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) :
    Function.Injective (representative F) :=
  Function.LeftInverse.injective (label_representative F)

noncomputable def toRepresentative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i : ι) :
    F i ≃* F (representative F (label F i)) :=
  (mulEquiv_of_finiteGrp_iso ((label_eq_iff F _ _).1 (label_representative F _).symm).some).some

end Erdos1160Certificate.OfficialCount

-- Source module RankStrata
namespace Erdos1160Certificate.RankStrata
open Subgroup CategoryTheory

variable {G : Type*} [Group G] [Finite G] {p a d : ℕ} [hp : Fact p.Prime]

/-- The Frattini quotient rank is recorded by its cardinality over the prime field. -/
def InStratum (p d : ℕ) (G : Type*) [Group G] : Prop := Nat.card (G ⧸ frattini G) = p^d

theorem quotient_rank_le (hG : Nat.card G = p^a) (hQ : InStratum p d G) : d ≤ a := by
  have h := (frattini G).card_eq_card_quotient_mul_card_subgroup
  change Nat.card (G ⧸ frattini G) = p^d at hQ
  rw [hG,hQ] at h
  have le := Nat.le_mul_of_pos_right (p^d) (Nat.card_pos (α := frattini G))
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (h ▸ le)

theorem pos_rank (hG : Nat.card G = p^a) (ha : 0<a) (hQ : InStratum p d G) : 0<d := by
  by_contra! hd
  have d0 : d=0 := by omega
  subst d
  have h1 : Nat.card (G ⧸ frattini G) = 1 := by simpa [InStratum] using hQ
  have hin : Subsingleton (G ⧸ frattini G) := (Nat.card_eq_one_iff_unique.mp h1).1
  have htop := QuotientGroup.subgroup_eq_top_of_subsingleton (frattini G) hin
  have htriv : (⊥ : Subgroup G) = ⊤ := frattini_nongenerating (by simpa using htop)
  have hcard := congrArg (fun H : Subgroup G => Nat.card H) htriv
  simp only [Subgroup.card_bot,Subgroup.card_top,hG] at hcard
  have hgt : 1 < p^a := one_lt_pow₀ hp.out.one_lt ha.ne'
  omega

theorem exists_stratum (hG : Nat.card G = p^a) (ha : 0<a) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ a ∧ InStratum p d G := by
  obtain ⟨d,_,hQ,_⟩ := FrattiniLinear.frattini_structure (IsPGroup.of_card hG)
  exact ⟨d,pos_rank hG ha hQ,quotient_rank_le hG hQ,hQ⟩

theorem full_rank_bot (hG : Nat.card G = p^a) (hQ : InStratum p a G) : frattini G = ⊥ := by
  have h := (frattini G).card_eq_card_quotient_mul_card_subgroup
  change Nat.card (G ⧸ frattini G) = p^a at hQ
  rw [hG,hQ] at h
  apply Subgroup.card_eq_one.mp
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.out.pos) (by simpa using h.symm)

theorem strict_rank_nontrivial (hG : Nat.card G = p^a) (hQ : InStratum p d G)
    (h : d<a) : frattini G ≠ ⊥ := by
  intro he
  have hprod := (frattini G).card_eq_card_quotient_mul_card_subgroup
  change Nat.card (G ⧸ frattini G) = p^d at hQ
  rw [hG,hQ,he,Subgroup.card_bot,mul_one] at hprod
  exact h.ne ((Nat.pow_right_inj hp.out.one_lt).1 hprod.symm)

theorem full_rank_model (hG : Nat.card G = p^a) (hQ : InStratum p a G) :
    Nonempty (G ≃* Multiplicative (Fin a → ZMod p)) := by
  obtain ⟨d,⟨e⟩,cq,_⟩ := FrattiniLinear.frattini_structure (IsPGroup.of_card hG)
  have da := (Nat.pow_right_inj hp.out.one_lt).1 (cq.symm.trans hQ)
  subst d
  have bot := full_rank_bot hG hQ
  exact ⟨((QuotientGroup.quotientMulEquivOfEq bot).trans (QuotientGroup.quotientBot)).symm.trans e⟩

theorem rank_one_cyclic (hQ : InStratum p 1 G) : IsCyclic G := by
  let q := QuotientGroup.mk' (frattini G)
  have hcard : Nat.card (G ⧸ frattini G) = p := by simpa [InStratum] using hQ
  let : IsCyclic (G ⧸ frattini G) := isCyclic_of_prime_card hcard
  obtain ⟨z,hz⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (G ⧸ frattini G))
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (frattini G) z
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨x, frattini_nongenerating ?_⟩
  have hmap : (Subgroup.zpowers x).map q = ⊤ := (q.map_zpowers x).trans hz
  have he := congrArg (Subgroup.comap q) hmap
  simpa only [Subgroup.comap_map_eq,q,QuotientGroup.ker_mk',Subgroup.comap_top] using he

theorem quotient_in_stratum (K : Subgroup G) [K.Normal] (hK : K ≤ frattini G)
    (hr : InStratum p d G) : InStratum p d (G ⧸ K) :=
  (Nat.card_congr (RankLift.frattini_quotient_congr K hK).toEquiv).trans hr

end Erdos1160Certificate.RankStrata

-- Source module CubePowers
namespace Erdos1160Certificate.Cube

variable {G : Type*} [Group G]

/-- Reordering two elements whose commutator is central. -/
theorem move_pow (x y c : G) (h : y*x=c*(x*y)) (hc : c ∈ Subgroup.center G) (n : ℕ) :
    y^n*x = c^n*(x*y^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      y^(n+1)*x = y*(y^n*x) := by rw [pow_succ',mul_assoc]
      _ = y*(c^n*(x*y^n)) := by rw [ih]
      _ = c^n*((y*x)*y^n) := by
        rw [← mul_assoc y (c^n) _, Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hc n) y]
        simp only [mul_assoc]
      _ = c^(n+1)*(x*y^(n+1)) := by rw [h,pow_succ c,pow_succ' y]; simp only [mul_assoc]

theorem class_two_power (x y c : G) (h : y*x=c*(x*y)) (hc : c ∈ Subgroup.center G) (n : ℕ) :
    (x*y)^n = c^(n.choose 2) * (x^n*y^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have cen := Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hc n) (x^n)
    have calc1 : (x^n*y^n)*(x*y) = c^n * (x^(n+1)*y^(n+1)) := by
      calc
        _ = x^n*(y^n*x)*y := by simp only [mul_assoc]
        _ = x^n*(c^n*(x*y^n))*y := by rw [move_pow x y c h hc]
        _ = c^n*(x^(n+1)*y^(n+1)) := by rw [← mul_assoc (x^n) (c^n) _,cen]; simp only [pow_succ,mul_assoc]
    calc
      (x*y)^(n+1) = c^(n.choose 2) * ((x^n*y^n)*(x*y)) := by rw [pow_succ,ih,mul_assoc]
      _ = c^(n.choose 2 + n) * (x^(n+1)*y^(n+1)) := by rw [calc1,pow_add c (n.choose 2) n,mul_assoc]
      _ = _ := by rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm (n.choose 2) n]

theorem odd_dvd_choose_two {p : ℕ} (h : Odd p) : p ∣ p.choose 2 := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_assoc _ (dvd_mul_right _ _)]
  exact dvd_mul_right _ _

variable (K : Subgroup G) [K.Normal] {p : ℕ}

/-- If the quotient and its central kernel both have exponent p, and the
quotient is abelian, the p-th power is a homomorphism for odd p. -/
def powerMap (hp : Odd p) (central : K ≤ Subgroup.center G)
    (killed : ∀ c : K, c^p=1)
    (qpow : ∀ z : G ⧸ K, z^p=1) (comm : ∀ a b : G ⧸ K, a*b=b*a) : G →* K where
  toFun x := ⟨x^p, (QuotientGroup.eq_one_iff (N:=K) _).mp
    ((QuotientGroup.mk_pow K x p).trans (qpow (QuotientGroup.mk x)))⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' x y := by
    apply Subtype.ext
    let c := y*x*(x*y)⁻¹
    have ck : c ∈ K := by
      apply (QuotientGroup.eq_one_iff (N:=K) _).mp
      change (QuotientGroup.mk' K) (y*x*(x*y)⁻¹) = 1
      simp only [map_mul,map_inv,comm ((QuotientGroup.mk' K) y) ((QuotientGroup.mk' K) x), mul_inv_cancel]
    have cyc : c^p=1 := congrArg Subtype.val (killed ⟨c,ck⟩)
    have r : y*x = c*(x*y) := by simp [c,mul_assoc]
    have cpow := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one cyc).trans (odd_dvd_choose_two hp))
    change (x*y)^p = x^p*y^p
    rw [class_two_power x y c r (central ck), cpow,one_mul]

end Erdos1160Certificate.Cube

-- Source module CubePair
namespace Erdos1160Certificate.Cube
open scoped commutatorElement
variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

/-- The subgroup criterion for a generating pair. -/
def Generates (x y : G) : Prop := ∀ L : Subgroup G, x ∈ L → y ∈ L → L=⊤

theorem generates_swap {x y : G} (g : Generates x y) : Generates y x :=
  fun K hy hx => g K hx hy

/-- Shearing one generator by an arbitrary integer power of the other
preserves generation, without any normality assumption. -/
theorem generates_shear {x y : G} (g : Generates x y) (k : ℤ) :
    Generates x (x^k*y) := by
  intro L hx hy
  apply g L hx
  have h := L.mul_mem (L.inv_mem (L.zpow_mem hx k)) hy
  simpa using h

theorem pow_eq_on_prime_subgroup {K : Subgroup G} (ck : Nat.card K=p)
    {x y : G} (hx : x ∈ K) (hy : y ∈ K) (hn : x ≠ 1) :
    ∃ n : ℤ, x^n=y := by
  let a : K := ⟨x,hx⟩
  have ha : a ≠ 1 := fun e => hn (congrArg Subtype.val e)
  obtain ⟨n,h⟩ := Subgroup.mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card (g':=(⟨y,hy⟩:K)) ck ha)
  exact ⟨n,congrArg Subtype.val h⟩

/-- If some generator has nonzero p-th power, one can shear the other
generator until its p-th power is trivial. -/
theorem normalized_powers (K : Subgroup G) [K.Normal] (ck : Nat.card K=p)
    (c : K ≤ Subgroup.center G) (odd : Odd p)
    (qpow : ∀ z : G ⧸ K, z^p=1) (comm : ∀ a b : G ⧸ K, a*b=b*a)
    (x y : G) (gen : Generates x y) :
    ∃ a b : G, Generates a b ∧ b^p=1 ∧ (x^p≠1 ∨ y^p≠1 → a^p≠1) := by
  let pw := powerMap K odd c (fun z => by rw [← ck]; exact pow_card_eq_one') qpow comm
  have shear (v w : G) (gv : Generates v w) (hv : v^p≠1) :
      ∃ u : G, Generates v u ∧ u^p=1 := by
    have hm1 : v^p ∈ K := (pw v).property
    have hm2 : (w^p)⁻¹ ∈ K := K.inv_mem (pw w).property
    obtain ⟨n, hn⟩ := pow_eq_on_prime_subgroup ck hm1 hm2 hv
    refine ⟨v^n*w, generates_shear gv n, ?_⟩
    have h := congrArg Subtype.val (pw.map_mul (v^n) w)
    rw [map_zpow] at h
    change (v^n*w)^p=(v^p)^n*w^p at h
    rw [h,hn,inv_mul_cancel]
  by_cases hx : x^p=1
  · by_cases hy : y^p=1
    · exact ⟨x,y,gen,hy,by simp [hx,hy]⟩
    · obtain ⟨b, hb, hk⟩ := shear y x (generates_swap gen) hy
      exact ⟨y,b,hb,hk,fun _ => hy⟩
  · obtain ⟨b,hb,hk⟩ := shear x y gen hx
    exact ⟨x,b,hb,hk,fun _ => hx⟩

theorem comm_zpow_right (a b : G) (h : ⁅a,b⁆ ∈ Subgroup.center G) (n : ℤ) :
    ⁅a,b^n⁆ = ⁅a,b⁆^n := by
  have hc : Commute ⁅a,b⁆ b := (Subgroup.mem_center_iff.mp h b).symm
  have hcon : MulAut.conj a b = ⁅a,b⁆ * b := by simp [MulAut.conj_apply,commutatorElement_def,mul_assoc]
  calc
    _ = MulAut.conj a (b^n) * (b^n)⁻¹ := rfl
    _ = (⁅a,b⁆^n*b^n)*(b^n)⁻¹ := by rw [map_zpow,hcon,hc.mul_zpow]
    _ = _ := by simp

theorem gen_zpow_second {a b : G} (gen : Generates a b) (hb : b^p=1) (n : ℤ)
    (hn : b^n ≠ 1) : Generates a (b^n) := by
  have bne : b≠1 := by intro e; simp [e] at hn
  have horder : orderOf b=p := ((Nat.dvd_prime (Fact.out : p.Prime)).mp
    (orderOf_dvd_of_pow_eq_one hb)).resolve_left (fun h => bne (orderOf_eq_one_iff.mp h))
  have card := (Nat.card_zpowers b).trans horder
  obtain ⟨k, hk⟩ := pow_eq_on_prime_subgroup card
    ((Subgroup.zpowers b).zpow_mem (Subgroup.mem_zpowers _) n) (Subgroup.mem_zpowers _) hn
  intro L ha hbn
  apply gen L ha
  exact hk ▸ L.zpow_mem hbn k

/-- The three possible nonzero defect patterns after changing a generating
pair and the generator of the central kernel. -/
theorem normal_forms (K : Subgroup G) [K.Normal] (ck : Nat.card K=p)
    (c : K ≤ Subgroup.center G) (odd : Odd p)
    (qp : ∀ z : G ⧸ K, z^p=1) (qc : ∀ a b : G ⧸ K, a*b=b*a)
    (x y : G) (gen : Generates x y)
    (nonzero : ∀ a b : G, Generates a b → a^p=1 → b^p=1 → ⁅a,b⁆ ≠ 1) :
    ∃ a b : G, Generates a b ∧ b^p=1 ∧
      ((a^p=1 ∧ ⁅a,b⁆≠1) ∨ (a^p≠1 ∧ (⁅a,b⁆=1 ∨ ⁅a,b⁆=a^p))) := by
  obtain ⟨a,b,g,hb,_⟩ := normalized_powers K ck c odd qp qc x y gen
  by_cases ha : a^p=1
  · exact ⟨a,b,g,hb,Or.inl ⟨ha,nonzero a b g ha hb⟩⟩
  by_cases hcomm : ⁅a,b⁆=1
  · exact ⟨a,b,g,hb,Or.inr ⟨ha,Or.inl hcomm⟩⟩
  have cmem : ⁅a,b⁆ ∈ K := by
    apply (QuotientGroup.eq_one_iff (N:=K) _).mp
    change QuotientGroup.mk' K ⁅a,b⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact qc _ _
  have ap : a^p ∈ K := (QuotientGroup.eq_one_iff (N:=K) _).mp
    ((QuotientGroup.mk_pow K a p).trans (qp _))
  obtain ⟨n, hn⟩ := pow_eq_on_prime_subgroup ck cmem ap hcomm
  have hc : ⁅a,b^n⁆=a^p := (comm_zpow_right a b (c cmem) n).trans hn
  have bne : b^n≠1 := by intro e; rw [e,commutatorElement_def] at hc; simp at hc; exact ha hc.symm
  refine ⟨a,b^n,gen_zpow_second g hb n bne,?_,Or.inr ⟨ha,Or.inr hc⟩⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast, hb, one_zpow]

end Erdos1160Certificate.Cube

-- Source module Presentations
namespace Erdos1160Certificate.Upper

def HasPresentation (G : Type) [Group G] (d R : ℕ) : Prop :=
  ∃ f : FreeGroup (Fin d) →* G, Function.Surjective f ∧
    ∃ rel : Fin R → FreeGroup (Fin d), Subgroup.normalClosure (Set.range rel)=f.ker

theorem presentation_equiv {G J : Type} [Group G] [Group J] {d R : ℕ}
    (e : G ≃* J) (h : HasPresentation G d R) : HasPresentation J d R := by
  obtain ⟨f,hf,rel,hrel⟩ := h
  refine ⟨e.toMonoidHom.comp f,e.surjective.comp hf,rel,?_⟩
  rw [hrel]
  ext x
  change f x=1 ↔ e (f x)=1
  simp

end Erdos1160Certificate.Upper

-- Source module CentralDefect
namespace Erdos1160Certificate.CentralDefect

/-- Two surjective evaluations of the same generators are isomorphic if their
central defects agree on normal generators of the common quotient relations. -/
theorem same_defects {F A B C : Type*} [Group F] [Group A] [Group B] [Group C]
    (f : F →* A) (g : F →* B) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (u : C →* A) (v : C →* B) (hu : Function.Injective u) (hv : Function.Injective v)
    (cu : ∀ c, u c ∈ Subgroup.center A) (cv : ∀ c, v c ∈ Subgroup.center B)
    (R : Set F) (ka : f.ker ≤ Subgroup.normalClosure R) (kb : g.ker ≤ Subgroup.normalClosure R)
    (agree : ∀ x ∈ R, ∃ c, u c=f x ∧ v c=g x) : Nonempty (A ≃* B) := by
  let diag := (u.prod v).range
  have center : diag ≤ Subgroup.center (A × B) := by
    rintro _ ⟨c,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro ab
    exact Prod.ext (Subgroup.mem_center_iff.mp (cu c) ab.1)
      (Subgroup.mem_center_iff.mp (cv c) ab.2)
  let _ : diag.Normal := ⟨fun n hn x => by
    rw [Subgroup.mem_center_iff.mp (center hn) x, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have le : Subgroup.normalClosure R ≤ diag.comap (f.prod g) := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain ⟨c,ha,hb⟩ := agree x hx
    exact ⟨c,Prod.ext ha hb⟩
  have eq : f.ker=g.ker := by
    apply le_antisymm
    · intro x hx
      obtain ⟨c,he⟩ := le (ka hx)
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      change u c=f x at ha
      change v c=g x at hb
      have hone : c=1 := hu ((ha.trans hx).trans (map_one u).symm)
      simpa [hone] using hb.symm
    · intro x hx
      obtain ⟨c,he⟩ := le (kb hx)
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      change u c=f x at ha
      change v c=g x at hb
      have hone : c=1 := hv ((hb.trans hx).trans (map_one v).symm)
      simpa [hone] using ha.symm
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq eq).trans (QuotientGroup.quotientKerEquivOfSurjective g hg))⟩

end Erdos1160Certificate.CentralDefect

-- Source module CentralDefectCount
namespace Erdos1160Certificate.CentralDefect
open OfficialCount

structure Realization (F C : Type) [Group F] [Group C] (R : Set F) where
  grp : FiniteGrp.{0}
  eval : F →* grp
  eval_surj : Function.Surjective eval
  incl : C →* grp
  incl_inj : Function.Injective incl
  central : ∀ c, incl c ∈ Subgroup.center grp
  ker_le : eval.ker ≤ Subgroup.normalClosure R
  defects : R → C
  defect_spec : ∀ w, incl (defects w) = eval w.val

/-- At most |C|^|R| unmarked group types occur in a fixed central
presentation family. This counts isomorphism classes, not chosen generators. -/
theorem central_subset_count (F C : Type) [Group F] [Group C] [Finite C]
    (R : Set F) [Finite R]
    (S : Set IsoClass) (hs : S ⊆ Set.range (fun X : Realization F C R => classOf X.grp)) :
    S.ncard ≤
      (Nat.card C)^(Nat.card R) := by
  classical
  by_cases h : Nonempty (Realization F C R)
  · let decode (v : R → C) := if hv : ∃ X : Realization F C R, X.defects=v then
        classOf hv.choose.grp else classOf h.some.grp
    have sub : Set.range (fun X : Realization F C R => classOf X.grp) ⊆
        decode '' Set.univ := by
      rintro _ ⟨A,rfl⟩
      have hv : ∃ X : Realization F C R, X.defects=A.defects := ⟨A,rfl⟩
      refine ⟨A.defects,Set.mem_univ _,?_⟩
      simp only [decode,dif_pos hv]
      apply Quotient.sound
      apply finiteGrp_iso_of_mulEquiv
      apply Classical.choice
      apply same_defects hv.choose.eval A.eval hv.choose.eval_surj A.eval_surj
        hv.choose.incl A.incl hv.choose.incl_inj A.incl_inj hv.choose.central A.central
        R hv.choose.ker_le A.ker_le
      intro w hw
      let s : R := ⟨w,hw⟩
      exact ⟨A.defects s, (congrArg hv.choose.incl (congrFun hv.choose_spec s).symm).trans (hv.choose.defect_spec s), A.defect_spec s⟩
    have hsize : (decode '' Set.univ).ncard ≤ (Set.univ : Set (R → C)).ncard := Set.ncard_image_le
    exact (Set.ncard_le_ncard (hs.trans sub) (Set.finite_univ.image _)).trans (by simpa only [Set.ncard_univ,Nat.card_fun] using hsize)
  · have hem : Set.range (fun X : Realization F C R => classOf X.grp) = ∅ := by
      ext x
      exact ⟨fun ⟨X,_⟩ => (h ⟨X⟩).elim,fun hx => hx.elim⟩
    rw [hem] at hs
    simp [Set.eq_empty_iff_forall_notMem.mpr (fun _ hx => hs hx)]

theorem central_count (F C : Type) [Group F] [Group C] [Finite C]
    (R : Set F) [Finite R] :
    (Set.range (fun X : Realization F C R => classOf X.grp)).ncard ≤
      (Nat.card C)^(Nat.card R) :=
  central_subset_count F C R _ (fun _ hx => hx)

end Erdos1160Certificate.CentralDefect

-- Source module CentralKernelStep
namespace Erdos1160Certificate.CentralKernel

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- Every nontrivial normal subgroup of a finite p-group meets its center
nontrivially: use the conjugation action on the normal subgroup. -/
theorem inf_center_ne_bot (hG : IsPGroup p G) (M : Subgroup G) [M.Normal] (hm : M ≠ ⊥) :
    M ⊓ Subgroup.center G ≠ ⊥ := by
  have nt := M.nontrivial_iff_ne_bot.mpr hm
  obtain ⟨e, he, ce⟩ := (hG.to_subgroup M).nontrivial_iff_card.mp nt
  have hd : p ∣ Nat.card M := ce ▸ dvd_pow_self _ he.ne'
  let : MulAction G M := MulAction.compHom M (MulAut.conjNormal (H := M))
  have fix1 : (1 : M) ∈ MulAction.fixedPoints G M := by
    intro g
    change (MulAut.conjNormal g : MulAut M) 1 = 1
    exact map_one _
  obtain ⟨x,hx,hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hd fix1
  have cent : x.val ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have eq := congrArg Subtype.val (hx g)
    change g*x.val*g⁻¹=x.val at eq
    calc g*x.val = g*x.val*g⁻¹*g := by simp
         _ = x.val*g := congrArg (· * g) eq
  have xm : x.val ∈ M ⊓ Subgroup.center G := ⟨x.property,cent⟩
  intro eq
  rw [eq] at xm
  exact hne (Subtype.ext (Subgroup.mem_bot.mp xm).symm)

/-- The prime-order kernel can be chosen inside any specified nontrivial
normal subgroup (in particular inside a nontrivial Frattini subgroup). -/
theorem inside_normal {a : ℕ} (hg : Nat.card G = p^(a+1))
    (M : Subgroup G) [M.Normal] (hm : M ≠ ⊥) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, K ≤ M ∧ K ≤ Subgroup.center G ∧
      Nat.card K=p ∧ Nat.card (G ⧸ K)=p^a := by
  let W := M ⊓ Subgroup.center G
  have pg : IsPGroup p G := IsPGroup.of_card hg
  obtain ⟨v, hv, cv⟩ := (pg.to_subgroup W).nontrivial_iff_card.mp
    (W.nontrivial_iff_ne_bot.mpr (inf_center_ne_bot pg M hm))
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G:=W) p (cv ▸ dvd_pow_self _ hv.ne')
  let K := Subgroup.zpowers z.val
  have hW : K ≤ W := Subgroup.zpowers_le.mpr z.property
  have central : K ≤ Subgroup.center G := le_trans hW inf_le_right
  let kn : K.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (central hn) g, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have ck : Nat.card K = p := (Nat.card_zpowers z.val).trans
    ((orderOf_injective W.subtype W.subtype_injective z).trans hz)
  refine ⟨K,kn, le_trans hW inf_le_left, central, ck, ?_⟩
  have eq := K.card_eq_card_quotient_mul_card_subgroup
  rw [ck, hg, pow_succ] at eq
  exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos eq.symm

theorem prime_kernel {a : ℕ} (hg : Nat.card G = p^(a+1)) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, K ≤ Subgroup.center G ∧ Nat.card K=p ∧
      Nat.card (G ⧸ K)=p^a := by
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hg]; exact Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt)
  obtain ⟨K, kn, _, hc, ck, cq⟩ := inside_normal hg (⊤ : Subgroup G) top_ne_bot
  exact ⟨K, kn, hc, ck, cq⟩

omit [Finite G] in
/-- In a lift generated by the chosen generator lifts, some defining
relation of the quotient evaluates to a generator of the prime kernel.
F may in particular be the free group on the chosen generators. -/
theorem generating_defect {F : Type*} [Group F] (f : F →* G) (surj : Function.Surjective f)
    (K : Subgroup G) [K.Normal] (ck : Nat.card K = p) (relations : Set F)
    (presentation : Subgroup.normalClosure relations = ((QuotientGroup.mk' K).comp f).ker) :
    ∃ w ∈ relations, ∃ hw : f w ∈ K, Subgroup.zpowers (⟨f w, hw⟩ : K) = ⊤ := by
  have mem (w : F) (hw : w ∈ relations) : f w ∈ K := by
    have h := Subgroup.subset_normalClosure hw
    rw [presentation] at h
    exact (QuotientGroup.eq_one_iff (N:=K) (f w)).mp h
  have nonzero : ∃ w ∈ relations, f w ≠ 1 := by
    by_contra! every
    have le : Subgroup.normalClosure relations ≤ f.ker :=
      Subgroup.normalClosure_le_normal (fun w hw => every w hw)
    have bot : K = ⊥ := by
      apply (Subgroup.eq_bot_iff_forall K).mpr
      intro x hx
      obtain ⟨w,rfl⟩ := surj x
      apply le
      rw [presentation]
      exact (QuotientGroup.eq_one_iff (N:=K) (f w)).mpr hx
    have hp : p=1 := by simpa only [bot, Subgroup.card_bot] using ck.symm
    exact (Fact.out : p.Prime).ne_one hp
  obtain ⟨w, hw, hn⟩ := nonzero
  exact ⟨w, hw, mem w hw, zpowers_eq_top_of_prime_card ck (fun he => hn (congrArg Subtype.val he))⟩

end Erdos1160Certificate.CentralKernel

-- Source module CentralRelatorLift
namespace Erdos1160Certificate.CentralKernel
open scoped commutatorElement

variable {F G : Type*} [Group F] [Group G] {p : ℕ}

/-- If a central generator in the proposed presentation has the prescribed
prime order downstairs, it introduces no excess kernel. -/
theorem reduced_kernel (f : F →* G) (K : Subgroup G) [K.Normal]
    (old : Set F) (pres : Subgroup.normalClosure old = ((QuotientGroup.mk' K).comp f).ker)
    (N : Subgroup F) [N.Normal] (nf : N ≤ f.ker)
    (w : F) (ord : orderOf (f w) = p)
    (hc : QuotientGroup.mk' N w ∈ Subgroup.center (F ⧸ N))
    (hp : (QuotientGroup.mk' N w)^p = 1)
    (hr : ∀ v ∈ old, QuotientGroup.mk' N v ∈ Subgroup.zpowers (QuotientGroup.mk' N w)) :
    N = f.ker := by
  let q := QuotientGroup.mk' N
  let S := Subgroup.zpowers (q w)
  have central : S ≤ Subgroup.center _ := Subgroup.zpowers_le.mpr hc
  let sn : S.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (central hn) g, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have old_le : Subgroup.normalClosure old ≤ S.comap q :=
    Subgroup.normalClosure_le_normal (fun x h => hr x h)
  apply le_antisymm nf
  intro x hx
  have hf : f x = 1 := hx
  have hol : x ∈ Subgroup.normalClosure old := by
    rw [pres]
    change QuotientGroup.mk (f x) = 1
    simp [hf]
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (old_le hol)
  let g := QuotientGroup.lift N f nf
  have defl (a : F) : g (q a) = f a := rfl
  have hd : (p : ℤ) ∣ i := by
    rw [← ord]
    apply orderOf_dvd_iff_zpow_eq_one.mpr
    simpa only [map_zpow, defl, hf] using congrArg g hi
  apply (QuotientGroup.eq_one_iff (N := N) x).mp
  change q x = 1
  rw [← hi]
  apply orderOf_dvd_iff_zpow_eq_one.mp
  exact (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hp)).trans hd

variable {d R : ℕ}

/-- Replace a list of R+1 relators by R adjusted relators, d centrality
relators and one order relator, without changing the generating alphabet. -/
def liftRelations (gen : Fin d → F) (rel : Fin (R+1) → F)
    (s : Fin (R+1)) (ex : Fin (R+1) → ℤ) (p : ℕ) :
    ((Fin R ⊕ Fin d) ⊕ Unit) → F
  | .inl (.inl j) => rel (s.succAbove j) / (rel s)^(ex (s.succAbove j))
  | .inl (.inr i) => ⁅rel s, gen i⁆
  | .inr _ => (rel s)^p

theorem lift_relations_present (f : F →* G) (K : Subgroup G) [K.Normal]
    (gen : Fin d → F) (hg : Subgroup.closure (Set.range gen) = ⊤)
    (rel : Fin (R+1) → F) (pres : Subgroup.normalClosure (Set.range rel) = ((QuotientGroup.mk' K).comp f).ker)
    (s : Fin (R+1)) (ex : Fin (R+1) → ℤ)
    (hc : f (rel s) ∈ Subgroup.center G) (ord : orderOf (f (rel s)) = p)
    (ev : ∀ i, f (rel i) = f (rel s)^(ex i)) :
    Subgroup.normalClosure (Set.range (liftRelations gen rel s ex p)) = f.ker := by
  let rr := liftRelations gen rel s ex p
  let N := Subgroup.normalClosure (Set.range rr)
  let q := QuotientGroup.mk' N
  have nf : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    change f (rr j) = 1
    rcases j with (j | i) | u
    · change f (_/_) = 1
      rw [map_div, map_zpow, div_eq_one]; exact ev _
    · change f ⁅rel s,gen i⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact (Subgroup.mem_center_iff.mp hc (f (gen i))).symm
    · change f ((rel s)^p) = 1
      rw [map_pow, ← ord]; exact pow_orderOf_eq_one _
  have kills (i) : q (rr i) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self i))
  have cent : q (rel s) ∈ Subgroup.center (F ⧸ N) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N y
    let C := Subgroup.centralizer ({q (rel s)} : Set (F ⧸ N))
    have hC : Subgroup.closure (Set.range gen) ≤ C.comap q := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ (rfl : _ = _)
      have h := kills (.inl (.inr i))
      change q ⁅rel s, gen i⁆ = 1 at h
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h
      exact h
    rw [hg] at hC
    exact (Subgroup.mem_centralizer_iff.mp (hC (Subgroup.mem_top a)) _ (Set.mem_singleton _)).symm
  apply reduced_kernel f K (Set.range rel) pres N nf (rel s) ord cent
  · simpa only [rr, liftRelations, map_pow] using kills (.inr ())
  · rintro _ ⟨i,rfl⟩
    by_cases h : i = s
    · subst i; exact Subgroup.mem_zpowers _
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
      have h := kills (.inl (.inl j))
      change q (rel _ / rel s ^ _) = 1 at h
      rw [map_div, map_zpow, div_eq_one] at h
      exact ⟨_, h.symm⟩

/-- A presentation of the quotient with R+1 relators on d generators
lifts to one with R+1+d relators on these same generators. All defect
exponents and the index of a nonzero defect are obtained internally. -/
theorem central_relator_count [Fact p.Prime] (f : F →* G) (surj : Function.Surjective f)
    (K : Subgroup G) [K.Normal] (central : K ≤ Subgroup.center G) (ck : Nat.card K = p)
    (gen : Fin d → F) (hg : Subgroup.closure (Set.range gen) = ⊤)
    (rel : Fin (R+1) → F)
    (pres : Subgroup.normalClosure (Set.range rel) = ((QuotientGroup.mk' K).comp f).ker) :
    ∃ newRel : Fin (R+1+d) → F, Subgroup.normalClosure (Set.range newRel) = f.ker := by
  classical
  obtain ⟨_, ⟨s,rfl⟩, hs, hz⟩ := generating_defect f surj K ck (Set.range rel) pres
  let z : K := ⟨f (rel s), hs⟩
  have ord : orderOf (f (rel s)) = p := calc
    _ = orderOf z := Subgroup.orderOf_coe z
    _ = Nat.card (Subgroup.zpowers z) := (Nat.card_zpowers z).symm
    _ = p := by rw [show Subgroup.zpowers z = ⊤ from hz, Subgroup.card_top, ck]
  have exp_exists (i : Fin (R+1)) : ∃ e : ℤ, f (rel i) = f (rel s)^e := by
    have rmem := Subgroup.subset_normalClosure (Set.mem_range_self (f:=rel) i)
    rw [pres] at rmem
    have mem : f (rel i) ∈ K := (QuotientGroup.eq_one_iff _).mp rmem
    have belong : (⟨f (rel i), mem⟩ : K) ∈ Subgroup.zpowers z := hz ▸ Subgroup.mem_top _
    obtain ⟨e,he⟩ := Subgroup.mem_zpowers_iff.mp belong
    exact ⟨e,(congrArg Subtype.val he).symm⟩
  choose ex hex using exp_exists
  let e : Fin (R+1+d) ≃ (Fin R ⊕ Fin d) ⊕ Unit := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨liftRelations gen rel s ex p ∘ e, ?_⟩
  rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
  exact lift_relations_present f K gen hg rel pres s ex (central hs) ord hex

end Erdos1160Certificate.CentralKernel

-- Source module PrimeFibers
namespace Erdos1160Certificate.Upper
open OfficialCount CentralDefect

/-- A fixed quotient type, with surjective maps allowing all identifications
of the quotient and the central prime kernel. -/
def centralFrattiniOver (Q : Type) [Group Q] (p : ℕ) : Set IsoClass :=
  classOf '' {X : FiniteGrp.{0} | ∃ π : X →* Q, Function.Surjective π ∧
    Nat.card π.ker=p ∧ π.ker ≤ Subgroup.center X ∧ π.ker ≤ frattini X}

theorem central_presented_fiber {Q : Type} [Group Q] {p d R : ℕ} (hp : p.Prime)
    (pres : HasPresentation Q d R) :
    (centralFrattiniOver Q p).ncard ≤ p^R := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨f,hf,rel,hrel⟩ := pres
  let C := Multiplicative (ZMod p)
  have hc : Nat.card C=p := by
    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_multiplicative (ZMod p)).trans (ZMod.card _)
  let _ : Finite (Set.range rel) := (Set.finite_range rel).to_subtype
  have hsub : centralFrattiniOver Q p ⊆
      Set.range (fun A : Realization (FreeGroup (Fin d)) C (Set.range rel) => classOf A.grp) := by
    rintro _ ⟨X,⟨π,hπ,hpker,hcen,hfrat⟩,rfl⟩
    obtain ⟨x,hx,hcomm⟩ := RankLift.lift_free_surjection_of_epi π hπ hfrat f hf
    let F := FreeGroup.lift x
    let e : C ≃* π.ker := mulEquivOfPrimeCardEq hc hpker
    have hmem (w : Set.range rel) : F w.val ∈ π.ker := by
      change (π.comp F) w.val = 1
      rw [hcomm]
      change w.val ∈ f.ker
      rw [← hrel]
      exact Subgroup.subset_normalClosure w.property
    let A : Realization (FreeGroup (Fin d)) C (Set.range rel) :=
      { grp := X, eval := F, eval_surj := hx, incl := π.ker.subtype.comp e.toMonoidHom,
        incl_inj := Subtype.val_injective.comp e.injective,
        central := fun c => hcen (e c).property,
        ker_le := by
          rw [hrel,←hcomm]
          intro y hy
          change π (F y)=1
          rw [show F y=1 from hy,map_one]
        defects := fun w => e.symm ⟨_,hmem w⟩
        defect_spec := fun w => congrArg Subtype.val (e.apply_symm_apply ⟨_,hmem w⟩) }
    exact ⟨A,rfl⟩
  apply (central_subset_count (FreeGroup (Fin d)) C (Set.range rel) _ hsub).trans
  rw [hc]
  exact Nat.pow_le_pow_right hp.pos (by simpa using (Finite.card_range_le rel))

end Erdos1160Certificate.Upper

-- Source module CyclicCoordinates
namespace Erdos1160Certificate.CyclicCoordinates

variable {G : Type*} [Group G] {l : ℕ} [NeZero l]
variable (π : G →* Multiplicative (ZMod l)) (x : G)
variable (hx : π x = Multiplicative.ofAdd (1 : ZMod l))

omit [NeZero l] in
include hx in
theorem lift_power_image (i : ℕ) : π (x^i) = Multiplicative.ofAdd (i : ZMod l) := by
  rw [map_pow, hx, ← ofAdd_nsmul, nsmul_one]

def residue (g : G) : Fin l := ⟨(π g).toAdd.val, (π g).toAdd.val_lt⟩

include hx in
theorem image_residue (g : G) : π (x^(residue π g).val) = π g := by
  rw [lift_power_image π x hx]
  exact congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val (π g).toAdd)

include hx in
theorem residue_normal (h : π.ker) (i : Fin l) :
    residue π ((h : G) * x^i.val) = i := by
  apply Fin.ext
  change (π ((h : G) * x^i.val)).toAdd.val = i.val
  rw [map_mul, show π (h : G) = 1 from h.property, one_mul, lift_power_image π x hx]
  exact ZMod.val_natCast_of_lt i.isLt

def kernelPart (g : G) : π.ker :=
  ⟨g * (x^(residue π g).val)⁻¹, by
    change π (g * (x^(residue π g).val)⁻¹) = 1
    rw [map_mul, map_inv, image_residue π x hx, mul_inv_cancel]⟩

def coordinates : π.ker × Fin l ≃ G where
  toFun a := (a.1 : G) * x^a.2.val
  invFun g := (kernelPart π x hx g, residue π g)
  left_inv := by
    rintro ⟨h,i⟩
    apply Prod.ext
    · apply Subtype.ext
      change (h.val * x^i.val) * (x^(residue π (h.val * x^i.val)).val)⁻¹ = h.val
      rw [residue_normal π x hx]
      simp
    · exact residue_normal π x hx h i
  right_inv := by
    intro g
    change (g * (x^(residue π g).val)⁻¹) * x^(residue π g).val = g
    simp

@[simp] theorem coordinates_apply (h : π.ker) (i : Fin l) :
    coordinates π x hx (h,i) = (h : G) * x^i.val := rfl

/-- Surjectivity supplies the lifted generator required to construct the coordinates. -/
theorem exists_coordinates (hπ : Function.Surjective π) :
    ∃ x : G, ∃ e : π.ker × Fin l ≃ G, π x = Multiplicative.ofAdd (1 : ZMod l) ∧
        ∀ h i, e (h,i) = (h : G) * x^i.val := by
  obtain ⟨x,hx⟩ := hπ (Multiplicative.ofAdd 1)
  exact ⟨x, coordinates π x hx, hx, coordinates_apply π x hx⟩

end Erdos1160Certificate.CyclicCoordinates

-- Source module CyclicLift
namespace Erdos1160Certificate.CyclicLift

variable {H G : Type*} [Group H] [Group G]
variable (e : H →* G) (x : G) (act : H ≃* H)
variable (commute : ∀ h, x * e h = e (act h) * x)

include commute

theorem commute_pow (i : ℕ) (k : H) :
    x^i * e k = e (act^[i] k) * x^i := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_assoc, commute, ← mul_assoc, ih, mul_assoc, Function.iterate_succ_apply]

/-- The carry when adding two quotient indices is determined by the power of the lift.
This formula needs neither a split extension nor commutativity of H. -/
theorem normal_product (l : ℕ) (z : H) (power : x^l = e z)
    (h k : H) (i j : ℕ) :
    (e h * x^i) * (e k * x^j) =
      e (h * act^[i] k * z^((i+j)/l)) * x^((i+j)%l) := by
  have carry : x^(i+j) = (e z)^((i+j)/l) * x^((i+j)%l) := by
    rw [← power, ← pow_mul, ←pow_add]
    exact congrArg (fun k : ℕ => x^k) (by simpa [Nat.add_comm] using (Nat.mod_add_div (i+j) l).symm : i+j=l*((i+j)/l)+(i+j)%l)
  calc
    _ = e h * (x^i * e k) * x^j := by simp only [mul_assoc]
    _ = e (h * act^[i] k) * x^(i+j) := by
      rw [commute_pow e x act commute, e.map_mul, pow_add]
      simp only [mul_assoc]
    _ = _ := by simp only [carry,e.map_mul,e.map_pow,mul_assoc]

/-- Once the coset normal forms are bijective, equal action and carry data
determine the group up to multiplicative equivalence. -/
def same_data_equiv {G' : Type*} [Group G'] {l : ℕ} (hl : 0<l)
    (z : H) (power : x^l=e z) (enc : H × Fin l ≃ G)
    (hen : ∀ h i, enc (h,i) = e h*x^i.val)
    (e' : H →* G') (y : G') (comm' : ∀ h, y*e' h=e' (act h)*y) (power' : y^l=e' z)
    (enc' : H × Fin l ≃ G') (hen' : ∀ h i, enc' (h,i) = e' h*y^i.val) : G ≃* G' where
  toEquiv := enc.symm.trans enc'
  map_mul' := by
    intro g₁ g₂
    obtain ⟨⟨h,i⟩,rfl⟩ := enc.surjective g₁
    obtain ⟨⟨k,j⟩,rfl⟩ := enc.surjective g₂
    let c := h * act^[i.val] k * z^((i.val+j.val)/l)
    let s : Fin l := ⟨(i.val+j.val)%l,Nat.mod_lt _ hl⟩
    have prod1 : enc (h,i)*enc (k,j)=enc (c,s) := by
      simpa only [hen,c,s] using normal_product e x act commute l z power h k i.val j.val
    have prod2 : enc' (h,i)*enc' (k,j)=enc' (c,s) := by
      simpa only [hen',c,s] using normal_product e' y act comm' l z power' h k i.val j.val
    change enc' (enc.symm (enc (h,i)*enc (k,j))) = enc' (enc.symm (enc (h,i))) * enc' (enc.symm (enc (k,j)))
    simpa only [prod1,Equiv.symm_apply_apply] using prod2.symm

end Erdos1160Certificate.CyclicLift

-- Source module LiftTwist
namespace Erdos1160Certificate.CyclicLift

variable {H G G' : Type*} [Group H] [Group G] [Group G']

/-- The fixed part of the center under a prescribed lift action. -/
def fixedCenter (act : H ≃* H) : Subgroup H where
  carrier := {c | c ∈ Subgroup.center H ∧ act c = c}
  one_mem' := ⟨(Subgroup.center H).one_mem, act.map_one⟩
  mul_mem' := fun ha hb => ⟨(Subgroup.center H).mul_mem ha.1 hb.1,
    by rw [act.map_mul, ha.2, hb.2]⟩
  inv_mem' := fun ha => ⟨(Subgroup.center H).inv_mem ha.1,
    by rw [act.map_inv, ha.2]⟩

/-- The power in the kernel is fixed by the lift action and induces its
iterated conjugation, independently of which ambient group realizes it. -/
theorem power_properties (e : H →* G) (inj : Function.Injective e)
    (x : G) (act : H ≃* H) (action : ∀ h, x * e h = e (act h) * x)
    (l : ℕ) (z : H) (power : x^l = e z) :
    act z = z ∧ ∀ h, z * h = act^[l] h * z := by
  constructor
  · apply inj
    apply mul_right_cancel (b := x)
    calc
      e (act z) * x = x * e z := (action z).symm
      _ = e z * x := by rw [← power]; exact (Commute.refl x).pow_right l
  · intro h
    apply inj
    simpa only [map_mul, ← power] using commute_pow e x act action l h

/-- Carry terms for the same action differ by a fixed central element, even
when measured in different extensions with a common identified kernel H. -/
theorem power_ratio_fixedCenter (e : H →* G) (ei : Function.Injective e)
    (e' : H →* G') (ei' : Function.Injective e')
    (x : G) (y : G') (act : H ≃* H)
    (ax : ∀ h, x * e h = e (act h) * x) (ay : ∀ h, y * e' h = e' (act h) * y)
    (l : ℕ) (z z' : H) (px : x^l = e z) (py : y^l = e' z') :
    z⁻¹ * z' ∈ fixedCenter act := by
  obtain ⟨hz, inner⟩ := power_properties e ei x act ax l z px
  obtain ⟨hz', inner'⟩ := power_properties e' ei' y act ay l z' py
  refine ⟨Subgroup.mem_center_iff.mpr ?_, by rw [map_mul, map_inv, hz, hz']⟩
  intro h
  have hmove : z * h * z⁻¹ = act^[l] h := by rw [inner]; simp
  calc
    h * (z⁻¹ * z') = z⁻¹ * (z * h * z⁻¹) * z' := by simp [mul_assoc]
    _ = z⁻¹ * (act^[l] h * z') := by rw [hmove, mul_assoc]
    _ = (z⁻¹ * z') * h := by rw [← inner']; simp only [mul_assoc]

/-- Twisting a lift by a fixed central kernel element preserves its action
and multiplies its carry by the l-th power of that element. -/
theorem twist_preserves_action_power (e : H →* G) (x : G) (act : H ≃* H)
    (ax : ∀ h, x * e h = e (act h) * x)
    (l : ℕ) (z : H) (px : x^l = e z) (c : H) (hc : c ∈ fixedCenter act) :
    (∀ h, (e c * x) * e h = e (act h) * (e c * x)) ∧
    (e c * x)^l = e (c^l * z) := by
  have central : ∀ h, h*c=c*h := Subgroup.mem_center_iff.mp hc.1
  have fixed : act c = c := hc.2
  have commute : Commute (e c) x := by
    change e c * x = x * e c
    simpa only [fixed] using (ax c).symm
  constructor
  · intro h
    calc
      (e c * x) * e h = e c * (e (act h) * x) := by rw [mul_assoc, ax]
      _ = e (c * act h) * x := by rw [map_mul, mul_assoc]
      _ = e (act h) * (e c * x) := by rw [← central, map_mul, mul_assoc]
  · rw [commute.mul_pow, px, map_mul, map_pow]

end Erdos1160Certificate.CyclicLift

-- Source module PowerChoices
namespace Erdos1160Certificate.Upper

/-- For a finite abelian group C, possible power corrections modulo pth powers
are bounded by the p-part of any nonzero multiple of |C|. -/
theorem power_classes_le {C : Type*} [CommGroup C] [Finite C]
    (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hCn : Nat.card C ∣ n) :
    Nat.card (C ⧸ (powMonoidHom (α := C) p).range) ≤ p^(n.factorization p) := by
  let N := (powMonoidHom (α := C) p).range
  have hall : IsPGroup p (C ⧸ N) := by
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨1, ?_⟩
    rw [pow_one]
    change ((QuotientGroup.mk' N) x)^p = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := hall.exists_card_eq
  have hd : p^a ∣ n := ha ▸ N.card_quotient_dvd_card.trans hCn
  change Nat.card (C ⧸ N) ≤ _
  rw [ha]
  exact Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hn).mp hd)

end Erdos1160Certificate.Upper

-- Source module CarryClassification
namespace Erdos1160Certificate.Upper
open CyclicLift CyclicCoordinates
variable {H : Type} [Group H] {l : ℕ} [NeZero l]

/-- A cyclic extension, with its kernel identified with H and its lift
normalized to act by the specified automorphism. -/
structure Marked (H : Type) [Group H] (l : ℕ) (α : H ≃* H) where
  grp : FiniteGrp.{0}
  proj : grp →* Multiplicative (ZMod l)
  ident : H ≃* proj.ker
  lift : grp
  generator : proj lift = Multiplicative.ofAdd 1
  action : ∀ h, lift * (ident h : grp) = (ident (α h) : grp) * lift
  carry : H
  power : lift^l = (ident carry : grp)

namespace Marked
variable {α : H ≃* H} (A B : Marked H l α)

def incl : H →* A.grp := A.proj.ker.subtype.comp A.ident.toMonoidHom

omit [NeZero l] in
theorem incl_injective : Function.Injective A.incl := Subtype.val_injective.comp A.ident.injective

def coords : H × Fin l ≃ A.grp :=
  (A.ident.toEquiv.prodCongr (Equiv.refl _)).trans (coordinates A.proj A.lift A.generator)

theorem coords_apply (h : H) (i : Fin l) : A.coords (h,i) = A.incl h * A.lift^i.val := rfl

def equivOfCarry (h : A.carry=B.carry) : A.grp ≃* B.grp :=
  same_data_equiv A.incl A.lift α A.action (NeZero.pos l) A.carry A.power A.coords A.coords_apply
    B.incl B.lift B.action (h.symm ▸ B.power) B.coords B.coords_apply

def twist (c : fixedCenter α) : Marked H l α where
  grp := A.grp
  proj := A.proj
  ident := A.ident
  lift := A.incl c * A.lift
  generator := by rw [map_mul]; change A.proj (A.ident c).val * _ = _; rw [(A.ident c).property,one_mul,A.generator]
  action := (twist_preserves_action_power A.incl A.lift α A.action l A.carry A.power c c.property).1
  carry := (c.val)^l * A.carry
  power := (twist_preserves_action_power A.incl A.lift α A.action l A.carry A.power c c.property).2

def ratio (R : Marked H l α) : fixedCenter α :=
  ⟨R.carry⁻¹*A.carry,power_ratio_fixedCenter R.incl R.incl_injective A.incl A.incl_injective
    R.lift A.lift α R.action A.action l R.carry A.carry R.power A.power⟩

instance fixedCenterComm (α : H ≃* H) : CommGroup (fixedCenter α) where
  __ := (inferInstance : Group (fixedCenter α))
  mul_comm x y := Subtype.ext (Subgroup.mem_center_iff.mp y.property.1 x.val)

abbrev CarryQuot (l : ℕ) (α : H ≃* H) := fixedCenter α ⧸ (powMonoidHom (α := fixedCenter α) l).range

def tag (R : Marked H l α) : CarryQuot l α := QuotientGroup.mk (A.ratio R)

theorem equiv_of_tag (R : Marked H l α) (h : A.tag R = B.tag R) : Nonempty (A.grp ≃* B.grp) := by
  have hmem : (A.ratio R)⁻¹ * (B.ratio R) ∈ (powMonoidHom (α := fixedCenter α) l).range :=
    by simpa only [div_eq_mul_inv,mul_comm] using QuotientGroup.eq_iff_div_mem.mp h.symm
  obtain ⟨c,hc⟩ := hmem
  have hv := congrArg Subtype.val hc
  change (c.val)^l = (R.carry⁻¹*A.carry)⁻¹*(R.carry⁻¹*B.carry) at hv
  have hz : (A.twist c).carry = B.carry := by
    change c.val^l * A.carry = _
    rw [(Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ c.property.1 l) A.carry).symm,hv]
    group
  exact ⟨(A.twist c).equivOfCarry B hz⟩

/-- Bound the number of actual isomorphism classes admitting the fixed
action, allowing the ambient groups and chosen lifts to vary. -/
theorem fixed_action_count [Finite H] (hp : l.Prime) :
    (Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp)).ncard ≤
      l ^ (Nat.card H).factorization l := by
  classical
  by_cases ne : Nonempty (Marked H l α)
  · let R := ne.some
    let dec : CarryQuot l α → OfficialCount.IsoClass := fun t =>
      if hw : ∃ A : Marked H l α, A.tag R=t then OfficialCount.classOf hw.choose.grp
      else OfficialCount.classOf R.grp
    have sub : Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp) ⊆
        dec '' Set.univ := by
      rintro _ ⟨A,rfl⟩
      refine ⟨A.tag R,Set.mem_univ _,?_⟩
      have h : ∃ T : Marked H l α, T.tag R=A.tag R := ⟨A,rfl⟩
      simp only [dec,dif_pos h]
      apply Quotient.sound
      exact OfficialCount.finiteGrp_iso_of_mulEquiv
        ((h.choose).equiv_of_tag A R h.choose_spec).some
    have hu : (dec '' Set.univ).ncard ≤ (Set.univ : Set (CarryQuot l α)).ncard :=
      Set.ncard_image_le
    have bound := power_classes_le (C:=fixedCenter α) l (Nat.card H) hp
      Nat.card_pos.ne' (fixedCenter α).card_subgroup_dvd_card
    exact (Set.ncard_le_ncard sub ((Set.finite_univ).image dec)).trans
      (hu.trans (by simpa only [Set.ncard_univ] using bound))
  · have emp : Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp) = ∅ := by
      ext x
      exact ⟨fun ⟨A,_⟩ => (ne ⟨A⟩).elim,fun h => h.elim⟩
    simp [emp]

end Marked
end Erdos1160Certificate.Upper

-- Source module LiftAction
namespace Erdos1160Certificate.LiftAction

variable {G : Type*} [Group G]

def inner (K : Type*) [Group K] : Subgroup (MulAut K) := (MulAut.conj : K →* MulAut K).range

instance inner_normal (K : Type*) [Group K] : (inner K).Normal where
  conj_mem a ha b := by
    obtain ⟨k, rfl⟩ := ha
    refine ⟨b k, ?_⟩
    ext y
    change (b k) * y * (b k)⁻¹ = b (k * (b.symm y) * k⁻¹)
    simp

variable (H : Subgroup G) [H.Normal]

def action (x : G) : MulAut H := MulAut.conjNormal x

theorem commute (x : G) (h : H) : x * h.val = ((action H x h : H) : G) * x := by
  simp [action, MulAut.conjNormal_apply, mul_assoc]

theorem action_pow_inner (x : G) (l : ℕ) (hx : x^l ∈ H) :
    action H x ^ l = MulAut.conj (⟨x^l,hx⟩ : H) := by
  change MulAut.conjNormal x ^ l = _
  rw [← map_pow]
  exact MulAut.conjNormal_val (H := H) (h := ⟨x^l,hx⟩)

theorem lift_power_fixed (x : G) (l : ℕ) (hx : x^l ∈ H) :
    action H x (⟨x^l,hx⟩ : H) = ⟨x^l,hx⟩ := by
  apply Subtype.ext
  change x*x^l*x⁻¹=x^l
  rw [← pow_succ', pow_succ, mul_inv_cancel_right]

theorem mem_of_coset_pow (x : G) (l : ℕ) (hl : (x : G ⧸ H)^l=1) : x^l ∈ H :=
  (QuotientGroup.eq_one_iff _).mp ((QuotientGroup.mk_pow H x l).trans hl)

/-- The conjugation map restricted to the kernel factors through the quotient
after projecting to the outer automorphisms. -/
def outerAction : G ⧸ H →* (MulAut H ⧸ inner H) :=
  QuotientGroup.lift H ((QuotientGroup.mk' (inner H)).comp MulAut.conjNormal) (by
    intro x hx
    change ((action H x : MulAut H) : MulAut H ⧸ inner H) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨⟨x,hx⟩, MulAut.conjNormal_val.symm⟩)

@[simp] theorem outerAction_mk (x : G) :
    outerAction H (x : G ⧸ H) = (action H x : MulAut H ⧸ inner H) := rfl

theorem outer_order_dvd (x : G) (l : ℕ) (hl : (x : G ⧸ H)^l = 1) :
    orderOf ((action H x : MulAut H) : MulAut H ⧸ inner H) ∣ l := by
  apply orderOf_dvd_of_pow_eq_one
  rw [← outerAction_mk, ← map_pow, hl, map_one]

/-- Choosing an actual automorphism representative of the same outer action
can always be realized by changing the lift inside its original coset. -/
theorem adjust_lift (x : G) (alpha : MulAut H)
    (ho : (alpha : MulAut H ⧸ inner H) = (action H x : MulAut H ⧸ inner H)) :
    ∃ y : G, (y : G ⧸ H) = (x : G ⧸ H) ∧ action H y = alpha := by
  obtain ⟨h, hinner⟩ := (QuotientGroup.eq_iff_div_mem.mp ho : alpha / action H x ∈ inner H)
  refine ⟨(h:G)*x, ?_, ?_⟩
  · rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr h.property, one_mul]
  · change MulAut.conjNormal ((h:G)*x) = alpha
    rw [map_mul, MulAut.conjNormal_val, hinner]
    exact div_mul_cancel _ _

end Erdos1160Certificate.LiftAction

-- Source module MarkedNormalize
namespace Erdos1160Certificate.Upper.Marked
open Erdos1160Certificate.CyclicCoordinates
open Erdos1160Certificate.LiftAction

variable {H : Type} [Group H] {l : ℕ} [NeZero l] {α β : MulAut H}

/-- Change the kernel identification from h ↦ e(h) to h ↦ e(t⁻¹h).
The lift is unchanged and the marked action is conjugated by t. -/
def reidentify (A : Marked H l α) (t : MulAut H) : Marked H l (t * α * t⁻¹) where
  grp := A.grp
  proj := A.proj
  ident := t.symm.trans A.ident
  lift := A.lift
  generator := A.generator
  action h := by
    change A.lift * (A.ident (t.symm h) : A.grp) =
      (A.ident (t.symm (t (α (t.symm h)))) : A.grp) * A.lift
    simpa only [MulEquiv.symm_apply_apply] using A.action (t.symm h)
  carry := t A.carry
  power := by
    change A.lift^l = (A.ident (t.symm (t A.carry)) : A.grp)
    simpa only [MulEquiv.symm_apply_apply] using A.power

omit [NeZero l] in
theorem shifted_generator (A : Marked H l α) (h : H) :
    A.proj (A.incl h * A.lift) = Multiplicative.ofAdd 1 := by
  rw [map_mul]
  change A.proj (A.ident h).val * _ = _
  rw [(A.ident h).property, one_mul, A.generator]

def shiftedPower (A : Marked H l α) (h : H) : A.proj.ker :=
  ⟨(A.incl h * A.lift)^l, by
    change A.proj ((A.incl h * A.lift)^l) = 1
    rw [lift_power_image _ _ (shifted_generator A h)]
    simp⟩

/-- Left-translate the lift by an arbitrary kernel element; the projection
still gives the quotient generator, so its l-th power lies in the kernel. -/
def shift (A : Marked H l α) (h : H) : Marked H l (MulAut.conj h * α) where
  grp := A.grp
  proj := A.proj
  ident := A.ident
  lift := A.incl h * A.lift
  generator := shifted_generator A h
  action k := by
    change (A.incl h * A.lift) * A.incl k = A.incl (h * α k * h⁻¹) * (A.incl h * A.lift)
    have ha : A.lift * A.incl k = A.incl (α k) * A.lift := A.action k
    rw [mul_assoc, ha]
    simp [map_mul, mul_assoc]
  carry := A.ident.symm (shiftedPower A h)
  power := by
    rw [MulEquiv.apply_symm_apply]
    rfl

omit [NeZero l] in
/-- Conjugate quotient classes can be brought to the same action by first
changing the identification of H and then changing the lift. -/
theorem normalize_outer (A : Marked H l α)
    (hc : IsConj (α : MulAut H ⧸ inner H) (β : MulAut H ⧸ inner H)) :
    ∃ B : Marked H l β, B.grp = A.grp := by
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective u
  let γ := t * α * t⁻¹
  have hγ : (γ : MulAut H ⧸ inner H) = β := by
    change QuotientGroup.mk (t*α*t⁻¹) = QuotientGroup.mk β
    simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hu
  have eqin : β / γ ∈ inner H := QuotientGroup.eq_iff_div_mem.mp hγ.symm
  obtain ⟨h, eqh⟩ := eqin
  have eq : MulAut.conj h * γ = β := by rw [eqh, div_mul_cancel]
  subst β
  exact ⟨(A.reidentify t).shift h, rfl⟩

end Erdos1160Certificate.Upper.Marked

-- Source module MarkedFromQuotient
namespace Erdos1160Certificate.Upper

variable {H : Type} [Group H] {p : ℕ} [NeZero p] (G : FiniteGrp.{0})
    (π : G →* Multiplicative (ZMod p)) (ident : H ≃* π.ker)
    (x : G) (hx : π x = Multiplicative.ofAdd 1)

/-- Conjugation by the lift, expressed in the coordinates of the chosen kernel group. -/
def liftedAut : MulAut H := MulAut.congr ident.symm (LiftAction.action π.ker x)

omit [NeZero p] in
include hx in
theorem liftPowerInKernel : x ^ p ∈ π.ker := by
  change π (x ^ p) = 1
  rw [CyclicCoordinates.lift_power_image π x hx, ZMod.natCast_self]
  rfl

def markLift : Marked H p (liftedAut G π ident x) where
  grp := G
  proj := π
  ident := ident
  lift := x
  generator := hx
  action := by
    intro h
    have hc := LiftAction.commute π.ker x (ident h)
    simpa [liftedAut, MulAut.congr] using hc
  carry := ident.symm ⟨x^p, liftPowerInKernel G π x hx⟩
  power := by rw [MulEquiv.apply_symm_apply]

omit [NeZero p] in
include hx in
theorem lifted_outer_pow :
    ((liftedAut G π ident x : MulAut H) : MulAut H ⧸ LiftAction.inner H)^p = 1 := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  let z : π.ker := ⟨x^p,liftPowerInKernel G π x hx⟩
  refine ⟨ident.symm z, ?_⟩
  unfold liftedAut
  rw [← map_pow, LiftAction.action_pow_inner π.ker x p z.property]
  ext h
  simp [MulAut.congr, MulAut.conj_apply, z]

omit [NeZero p] in
include ident in
theorem exists_marked (surj : Function.Surjective π) :
    ∃ α : MulAut H, ∃ A : Marked H p α, A.grp = G ∧
      ((α : MulAut H ⧸ LiftAction.inner H)^p = 1) := by
  obtain ⟨y,hy⟩ := surj (Multiplicative.ofAdd 1)
  exact ⟨liftedAut G π ident y, markLift G π ident y hy, rfl,
    lifted_outer_pow G π ident y hy⟩

end Erdos1160Certificate.Upper

-- Source module OuterChoices
namespace Erdos1160Certificate.OuterChoices

open scoped Pointwise
open Subgroup

variable {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]

/-- Every class of p-torsion elements meets a single, arbitrarily chosen Sylow subgroup. -/
theorem class_has_rep (P : Sylow p K) {x : K} (hx : x ^ p = 1) :
    ∃ y ∈ (P : Set K), ConjClasses.mk y = ConjClasses.mk x := by
  have hpc : IsPGroup p (zpowers x) := IsPGroup.of_card_dvd_pow (n:=1) (by
    simpa only [Nat.card_zpowers, pow_one] using orderOf_dvd_of_pow_eq_one hx)
  obtain ⟨Q,hQ⟩ := hpc.exists_le_sylow
  obtain ⟨a,ha⟩ := MulAction.exists_smul_eq K Q P
  refine ⟨MulAut.conj a x, ?_, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
  · rw [← ha, Sylow.coe_smul]
    exact ⟨x,hQ (mem_zpowers x),rfl⟩
  · exact (isConj_iff.mpr ⟨a,rfl⟩).symm

/-- The number of types of outer actions of order dividing p is bounded
by the p-part of the group order. Here K may in particular be Out(H). -/
theorem class_count (K : Type*) [Group K] [Finite K] (p : ℕ) [Fact p.Prime] :
    (ConjClasses.mk '' {x : K | x^p=1}).ncard ≤ p^(Nat.card K).factorization p := by
  classical
  let P : Sylow p K := default
  have hsub : ConjClasses.mk '' {x : K | x ^ p = 1} ⊆ ConjClasses.mk '' (P : Set K) := by
    rintro c ⟨x,hx,rfl⟩
    exact class_has_rep P hx
  calc
    _ ≤ (ConjClasses.mk '' (P : Set K)).ncard :=
      Set.ncard_le_ncard hsub ((Set.toFinite (P : Set K)).image _)
    _ ≤ (P : Set K).ncard := Set.ncard_image_le
    _ = Nat.card P := Nat.card_coe_set_eq _ |>.symm
    _ = _ := P.card_eq_multiplicity

end Erdos1160Certificate.OuterChoices

-- Source module ExtensionUpper
namespace Erdos1160Certificate.Upper
open OfficialCount LiftAction

/-- Isomorphism classes of finite groups with the specified kernel type and cyclic quotient. -/
def extensionsOf (H : Type) [Group H] (p : ℕ) : Set IsoClass :=
  classOf '' { X : FiniteGrp.{0} | ∃ π : X →* Multiplicative (ZMod p),
    Function.Surjective π ∧ Nonempty (H ≃* π.ker) }

/-- A prime cyclic extension costs at most the p-part of Out(H) times
the p-part of H. The count is over actual FiniteGrp isomorphism classes. -/
theorem cyclic_extension_upper (H : Type) [Group H] [Finite H] (p : ℕ) (hp : p.Prime) :
    (extensionsOf H p).ncard ≤
      p ^ (Nat.card (MulAut H ⧸ inner H)).factorization p *
      p ^ (Nat.card H).factorization p := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let Out := MulAut H ⧸ inner H
  let S : Sylow p Out := default
  let rep (s : S) : MulAut H := (QuotientGroup.mk_surjective (s.val : Out)).choose
  have rep_spec (s : S) : (rep s : Out)=s.val := (QuotientGroup.mk_surjective (s.val : Out)).choose_spec
  let bucket (s : S) := Set.range (fun A : Marked H p (rep s) => classOf A.grp)
  have cover : extensionsOf H p ⊆ ⋃ s : S, bucket s := by
    rintro _ ⟨X,⟨π,hπ,⟨e⟩⟩,rfl⟩
    obtain ⟨α,A,hA,ha⟩ := exists_marked X π e hπ
    obtain ⟨y,hy,he⟩ := OuterChoices.class_has_rep S ha
    let s : S := ⟨y,hy⟩
    have hcon : IsConj (α : Out) ((rep s : MulAut H) : Out) := by
      rw [rep_spec]
      exact ConjClasses.mk_eq_mk_iff_isConj.mp he.symm
    obtain ⟨B,hB⟩ := A.normalize_outer hcon
    exact Set.mem_iUnion.mpr ⟨s,B,congrArg classOf (hB.trans hA)⟩
  have fin (s : S) : (bucket s).Finite := by
    apply (finite_groups_of_order (Nat.card H*p)).subset
    rintro _ ⟨A,rfl⟩
    refine ⟨A.grp,?_,rfl⟩
    simpa [Nat.card_prod] using (Nat.card_congr A.coords).symm
  let _ := Fintype.ofFinite S
  calc
    _ ≤ (⋃ s : S, bucket s).ncard := Set.ncard_le_ncard cover (Set.finite_iUnion fin)
    _ ≤ ∑ s : S, (bucket s).ncard := Set.ncard_iUnion_le_of_fintype bucket
    _ ≤ ∑ _s : S, p^(Nat.card H).factorization p :=
      Finset.sum_le_sum fun s _ => Marked.fixed_action_count (H:=H) (α:=rep s) hp
    _ = _ := by simp [← Nat.card_eq_fintype_card, S.card_eq_multiplicity, Out]

end Erdos1160Certificate.Upper

-- Source module SolvableRepresentatives
namespace Erdos1160Certificate.Upper
open OfficialCount

/-- The exact set counted on the left of the odd-order comparison. -/
def solvableClasses (h : ℕ) : Set IsoClass :=
  classOf '' {G : FiniteGrp.{0} | Nat.card G = h ∧ Group.IsSolvable G}

theorem finite_solvableClasses (h : ℕ) : (solvableClasses h).Finite := by
  apply (finite_groups_of_order h).subset
  rintro q ⟨G,⟨hc,_⟩,rfl⟩
  exact ⟨G,hc,rfl⟩

instance instFiniteSolvableClasses (h : ℕ) : Finite (solvableClasses h) :=
  (finite_solvableClasses h).to_subtype

/-- One actual finite group for each solvable isomorphism class of order h. -/
noncomputable def solvableRep {h : ℕ} (q : solvableClasses h) : FiniteGrp.{0} :=
  q.property.choose

theorem solvableRep_spec {h : ℕ} (q : solvableClasses h) :
    (Nat.card (solvableRep q) = h ∧ Group.IsSolvable (solvableRep q)) ∧
      classOf (solvableRep q) = q.val := q.property.choose_spec

theorem class_eq_iff {J L : FiniteGrp.{0}} :
    classOf J = classOf L ↔ Nonempty (J ≃* L) := by
  constructor
  · intro h
    obtain ⟨e⟩ := (Quotient.exact h : Nonempty (J ≅ L))
    exact mulEquiv_of_finiteGrp_iso e
  · rintro ⟨e⟩
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv e)

theorem replace_kernel {P : Type} [Group P] (X J : FiniteGrp.{0}) (π : X →* P) :
    classOf J = classOf (FiniteGrp.of π.ker) ↔ Nonempty (J ≃* π.ker) :=
  class_eq_iff (J:=J) (L:=FiniteGrp.of π.ker)

theorem extensionsOf_congr {J L : FiniteGrp.{0}} (h : classOf J = classOf L) (p : ℕ) :
    extensionsOf J p = extensionsOf L p := by
  obtain ⟨e⟩ := class_eq_iff.mp h
  ext q
  constructor
  · rintro ⟨X, ⟨π, hp, ⟨g⟩⟩, rfl⟩
    exact ⟨X,⟨π,hp,⟨e.symm.trans g⟩⟩,rfl⟩
  · rintro ⟨X, ⟨π, hp, ⟨g⟩⟩, rfl⟩
    exact ⟨X,⟨π,hp,⟨e.trans g⟩⟩,rfl⟩

theorem kernel_card_mul {p : ℕ} (X : FiniteGrp.{0})
    (π : X →* Multiplicative (ZMod p)) (hsurj : Function.Surjective π) :
    Nat.card π.ker * p = Nat.card X := by
  have e : π.range ≃ Multiplicative (ZMod p) := Equiv.ofBijective (fun z => z.val)
    ⟨Subtype.val_injective, fun y => ⟨⟨y, hsurj y⟩, rfl⟩⟩
  have he : Nat.card π.range = p :=
    (Nat.card_congr e).trans (Nat.card_zmod p)
  simpa only [Subgroup.index_ker, he] using π.ker.card_mul_index

/-- Sends a group with a prime cyclic quotient to the correct finite union
bucket, without fixing an enumeration or presentation of the kernel. -/
theorem mem_extension_union {p h : ℕ} (X : FiniteGrp.{0})
    (π : X →* Multiplicative (ZMod p)) (hsurj : Function.Surjective π)
    (hcard : Nat.card π.ker = h) (hsol : Group.IsSolvable π.ker) :
    classOf X ∈ ⋃ q : solvableClasses h, extensionsOf (solvableRep q) p := by
  let Y := FiniteGrp.of π.ker
  let q : solvableClasses h := ⟨classOf Y, Y, ⟨hcard,hsol⟩, rfl⟩
  apply Set.mem_iUnion.mpr
  refine ⟨q, X, ⟨π, hsurj, ?_⟩, rfl⟩
  exact (replace_kernel X (solvableRep q) π).mp (solvableRep_spec q).2

end Erdos1160Certificate.Upper

-- Source module RankCountStep
namespace Erdos1160Certificate.Upper
open OfficialCount

def rankClasses (p a d : ℕ) : Set IsoClass :=
  classOf '' {G : FiniteGrp.{0} |
    Nat.card G=p^a ∧ Nat.card (G ⧸ frattini G)=p^d}

theorem rankClasses_finite (p a d : ℕ) : (rankClasses p a d).Finite := by
  apply (finite_groups_of_order (p^a)).subset
  rintro _ ⟨X,⟨hc,_⟩,rfl⟩
  exact ⟨X,hc,rfl⟩

noncomputable def rankRep {p a d : ℕ} (c : rankClasses p a d) : FiniteGrp.{0} :=
  c.property.choose

theorem rankRep_spec {p a d : ℕ} (c : rankClasses p a d) :
    (Nat.card (rankRep c)=p^a ∧ Nat.card (rankRep c ⧸ frattini (rankRep c))=p^d) ∧
      classOf (rankRep c)=c.val := c.property.choose_spec

theorem centralFrattiniOver_finite (Q : FiniteGrp.{0}) (p : ℕ) :
    (centralFrattiniOver Q p).Finite := by
  apply (finite_groups_of_order (Nat.card Q*p)).subset
  rintro _ ⟨X,⟨π,hπ,hk,_,_⟩,rfl⟩
  have eq := π.ker.card_eq_card_quotient_mul_card_subgroup
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv
  exact ⟨X, (show Nat.card X = Nat.card Q * p from by rw [eq,hq,hk]), rfl⟩

theorem nontrivial_frattini_of_rank_lt {p a d : ℕ} (hp : p.Prime) (hd : d < a)
    (X : FiniteGrp.{0}) (hc : Nat.card X = p^a) (hq : Nat.card (X ⧸ frattini X) = p^d) :
    frattini X ≠ ⊥ := by
  intro h
  have e := (QuotientGroup.quotientMulEquivOfEq h).trans (QuotientGroup.quotientBot (G:=X))
  have eq := Nat.card_congr e.toEquiv
  rw [hc,hq] at eq
  exact hd.ne (Nat.pow_right_injective hp.two_le eq)

theorem rank_classes_cover {p a d : ℕ} (hp : p.Prime) (hd : d < a+1) :
    rankClasses p (a+1) d ⊆
      ⋃ q : rankClasses p a d, centralFrattiniOver (rankRep q) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  rintro _ ⟨X,⟨hX,hF⟩,rfl⟩
  have hn := nontrivial_frattini_of_rank_lt hp hd X hX hF
  obtain ⟨K,hkn,hKF,hKC,ck,cq⟩ := CentralKernel.inside_normal hX (frattini X) hn
  let _ : K.Normal := hkn
  let Y := FiniteGrp.of (X ⧸ K)
  have hy : Nat.card (Y ⧸ frattini Y) = p^d :=
    (Nat.card_congr (RankLift.frattini_quotient_congr K hKF).toEquiv).trans hF
  let q : rankClasses p a d := ⟨classOf Y,Y,⟨cq,hy⟩,rfl⟩
  obtain ⟨e⟩ := class_eq_iff.mp ((rankRep_spec q).2 : classOf (rankRep q)=classOf Y)
  let π : X →* rankRep q := e.symm.toMonoidHom.comp (QuotientGroup.mk' K)
  have hker : π.ker = K := by
    ext x
    change e.symm ((QuotientGroup.mk' K) x) = 1 ↔ _
    exact (map_eq_one_iff e.symm e.symm.injective).trans (QuotientGroup.eq_one_iff x)
  apply Set.mem_iUnion.mpr
  exact ⟨q,X,⟨π,e.symm.surjective.comp (QuotientGroup.mk'_surjective K),
    hker ▸ ck,hker ▸ hKC,hker ▸ hKF⟩,rfl⟩

theorem rank_count_step {p a d R : ℕ} (hp : p.Prime) (hd : d < a+1)
    (pres : ∀ G : FiniteGrp.{0}, Nat.card G = p^a →
      Nat.card (G ⧸ frattini G)=p^d → HasPresentation G d R) :
    (rankClasses p (a+1) d).ncard ≤ (rankClasses p a d).ncard * p^R := by
  classical
  let _ : Finite (rankClasses p a d) := (rankClasses_finite p a d).to_subtype
  let _ := Fintype.ofFinite (rankClasses p a d)
  let fibers (q : rankClasses p a d) := centralFrattiniOver (rankRep q) p
  calc
    _ ≤ (⋃ q, fibers q).ncard := Set.ncard_le_ncard (rank_classes_cover hp hd)
      (Set.finite_iUnion (fun q => centralFrattiniOver_finite (rankRep q) p))
    _ ≤ ∑ q, (fibers q).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : rankClasses p a d, p^R := Finset.sum_le_sum fun q _ =>
      central_presented_fiber hp (pres (rankRep q) (rankRep_spec q).1.1 (rankRep_spec q).1.2)
    _ = _ := by simp [← Nat.card_eq_fintype_card]

end Erdos1160Certificate.Upper

-- Source module RankPartition
namespace Erdos1160Certificate.Upper
open OfficialCount RankStrata

theorem rank_one_count {p : ℕ} [Fact p.Prime] (a : ℕ) :
    (rankClasses p a 1).ncard ≤ 1 := by
  apply (Set.ncard_le_one (rankClasses_finite _ _ _)).2
  rintro _ ⟨G,⟨cg,rg⟩,rfl⟩ _ ⟨H,⟨ch,rh⟩,rfl⟩
  let : IsCyclic G := rank_one_cyclic rg
  let : IsCyclic H := rank_one_cyclic rh
  exact Quotient.sound (finiteGrp_iso_of_mulEquiv (mulEquivOfCyclicCardEq (cg.trans ch.symm)))

theorem rank_full_count {p : ℕ} [Fact p.Prime] (a : ℕ) :
    (rankClasses p a a).ncard ≤ 1 := by
  apply (Set.ncard_le_one (rankClasses_finite _ _ _)).2
  rintro _ ⟨G,⟨cg,rg⟩,rfl⟩ _ ⟨H,⟨ch,rh⟩,rfl⟩
  obtain ⟨e⟩ := full_rank_model (G:=G) cg rg
  obtain ⟨f⟩ := full_rank_model (G:=H) ch rh
  exact Quotient.sound (finiteGrp_iso_of_mulEquiv (e.trans f.symm))

theorem all_classes_le_rank_sum {p a : ℕ} [Fact p.Prime] (ha : 0<a) :
    (classesOfOrder (p^a)).ncard ≤ ∑ d ∈ Finset.Icc 1 a, (rankClasses p a d).ncard := by
  classical
  let D := Finset.Icc 1 a
  let F (d : D) := rankClasses p a d.val
  have hs : classesOfOrder (p^a) ⊆ ⋃ d, F d := by
    rintro _ ⟨G,cg,rfl⟩
    obtain ⟨d,h1,h2,hq⟩ := exists_stratum (G:=G) cg ha
    exact Set.mem_iUnion.mpr ⟨⟨d,Finset.mem_Icc.mpr ⟨h1,h2⟩⟩,G,⟨cg,hq⟩,rfl⟩
  calc
    _ ≤ (⋃ d, F d).ncard := Set.ncard_le_ncard hs (Set.finite_iUnion fun _ => rankClasses_finite _ _ _)
    _ ≤ ∑ d : D, (F d).ncard := Set.ncard_iUnion_le_of_fintype F
    _ = _ := Finset.sum_coe_sort D (fun d => (rankClasses p a d).ncard)

end Erdos1160Certificate.Upper

-- Source module FrattiniAutomorphisms
namespace Erdos1160Certificate.FrattiniAutomorphisms

variable {P Q : Type*} [Group P] [Group Q] {d : ℕ}

/-- The image of a generating tuple modulo the Frattini subgroup still
controls every choice of lifts. -/
theorem lifts_generate [Finite P] (π : P →* Q) (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤)
    (x : Fin d → P) (hx : ∀ i, π (x i) = b i) :
    Subgroup.closure (Set.range x) = ⊤ := by
  let K := Subgroup.closure (Set.range x)
  have im : π '' Set.range x = Set.range b := by
    ext y
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,(hx i).symm⟩
    · rintro ⟨i,rfl⟩; exact ⟨x i,⟨i,rfl⟩,hx i⟩
  have hmap : K.map π = ⊤ := by rw [← gb, ← im, ← MonoidHom.map_closure]
  have hker : K ⊔ π.ker = ⊤ := by rw [← Subgroup.comap_map_eq, hmap, Subgroup.comap_top]
  apply frattini_nongenerating
  exact top_unique (calc ⊤ = K ⊔ π.ker := hker.symm
                         _ ≤ K ⊔ frattini P := sup_le_sup_left hk K)

/-- Group of automorphisms acting trivially after projection. -/
def kernelAut (π : P →* Q) : Subgroup (MulAut P) where
  carrier := {a | ∀ x, π (a x) = π x}
  one_mem' _ := rfl
  mul_mem' ha hb x := (ha _).trans (hb x)
  inv_mem' {a} ha x := by simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply] using (ha (a.symm x)).symm

def Lifts (π : P →* Q) (b : Fin d → Q) := (i : Fin d) → {x : P // π x = b i}

instance (π : P →* Q) (b : Fin d → Q) : MulAction (kernelAut π) (Lifts π b) where
  smul a f i := ⟨a.val (f i).val, (a.property _).trans (f i).property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem trivial_stabilizer [Finite P] (π : P →* Q) (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤)
    (f : Lifts π b) : MulAction.stabilizer (kernelAut π) f = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro a ha
  have hfix := MulAction.mem_stabilizer_iff.mp ha
  let x : Fin d → P := fun i => (f i).val
  have heq : a.val.toMonoidHom = MonoidHom.id P := by
    apply MonoidHom.eq_of_eqOn_dense (lifts_generate π hk b gb x (fun i => (f i).property))
    rintro _ ⟨i,rfl⟩
    exact congrArg (fun g : Lifts π b => (g i).val) hfix
  apply Subtype.ext
  exact MulEquiv.ext fun z => DFunLike.congr_fun heq z

/-- A nonempty fiber is a translated copy of the kernel. -/
def fiberEquiv (π : P →* Q) (y : Q) (x : P) (h : π x = y) :
    {z : P // π z = y} ≃ π.ker where
  toFun z := ⟨z.val*x⁻¹, by change π (z.val*x⁻¹)=1; simp [z.property, h]⟩
  invFun k := ⟨k.val*x, by rw [map_mul, k.property, one_mul, h]⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)

theorem kernelAut_card_dvd [Finite P] (π : P →* Q) (surj : Function.Surjective π)
    (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤) :
    Nat.card (kernelAut π) ∣ Nat.card π.ker ^ d := by
  classical
  have hfree := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd (trivial_stabilizer π hk b gb))
  have htotal : Nat.card (Lifts π b) = Nat.card π.ker ^ d := by
    unfold Lifts
    calc
      _ = Nat.card (Fin d → π.ker) := Nat.card_congr (Equiv.piCongrRight fun i =>
        fiberEquiv π (b i) (surj (b i)).choose (surj (b i)).choose_spec)
      _ = _ := by simp only [Nat.card_fun, Nat.card_fin]
  rw [htotal, Nat.card_prod] at hfree
  exact Dvd.intro_left _ hfree.symm

/-- Natural action on the characteristic quotient. -/
def onQuot (K : Subgroup P) [K.Characteristic] : MulAut P →* MulAut (P ⧸ K) where
  toFun a := QuotientGroup.congr K K a (Subgroup.characteristic_iff_map_eq.mp inferInstance a)
  map_one' := by
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  map_mul' a b := by
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    rfl

theorem ker_onQuot (K : Subgroup P) [K.Characteristic] :
    (onQuot K).ker = kernelAut (QuotientGroup.mk' K) := by
  ext a
  constructor
  · intro ha x
    have he : onQuot K a = 1 := ha
    exact DFunLike.congr_fun he (QuotientGroup.mk x)
  · intro h
    change onQuot K a = 1
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    exact h u

/-- General Hall bound: the prime-to-kernel contribution can come only
from the quotient automorphisms. -/
theorem automorphism_card_dvd [Finite P] (K : Subgroup P) [K.Characteristic]
    (hk : K ≤ frattini P)
    (b : Fin d → P ⧸ K) (gb : Subgroup.closure (Set.range b) = ⊤) :
    Nat.card (MulAut P) ∣ (Nat.card K)^d * Nat.card (MulAut (P ⧸ K)) := by
  let θ := onQuot K
  have hker : Nat.card θ.ker ∣ (Nat.card K)^d := by
    change Nat.card (onQuot K).ker ∣ _
    rw [ker_onQuot]
    have h := kernelAut_card_dvd (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
      (by rwa [QuotientGroup.ker_mk']) b gb
    simpa only [QuotientGroup.ker_mk'] using h
  have hr := θ.range.card_subgroup_dvd_card
  have eq := θ.ker.card_mul_index
  rw [Subgroup.index_ker] at eq
  rw [← eq]
  exact Nat.mul_dvd_mul hker hr

end Erdos1160Certificate.FrattiniAutomorphisms

-- Source module GLValuation
namespace Erdos1160Certificate.Upper

open Finset

noncomputable def glOrder (q d : ℕ) := Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod q))

theorem gl_order_product (q d : ℕ) [Fact q.Prime] :
    glOrder q d = ∏ i : Fin d, (q^d - q^i.val) := by
  simpa [glOrder, ZMod.card] using Matrix.card_GL_field (𝔽 := ZMod q) d

theorem gl_order_zero (q : ℕ) [Fact q.Prime] : glOrder q 0 = 1 := by
  simp [gl_order_product]

theorem gl_order_next (q d : ℕ) [Fact q.Prime] :
    glOrder q (d+1) = (q^(d+1)-1) * (glOrder q d * q^d) := by
  rw [gl_order_product, Fin.prod_univ_succ, gl_order_product]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  congr 1
  simp_rw [pow_succ, ← Nat.sub_mul]
  simp [Finset.prod_mul_distrib]

theorem gl_valuation_next (q d p : ℕ) [hq : Fact q.Prime] :
    (glOrder q (d+1)).factorization p =
      (q^(d+1)-1).factorization p + (glOrder q d).factorization p + (q^d).factorization p := by
  have h1 : q^(d+1)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hq.out.one_lt (Nat.succ_ne_zero d))
  have h2 : glOrder q d ≠ 0 := by unfold glOrder; exact Nat.card_pos.ne'
  have h3 : q^d ≠ 0 := pow_ne_zero _ hq.out.ne_zero
  rw [gl_order_next, Nat.factorization_mul h1 (mul_ne_zero h2 h3), Nat.factorization_mul h2 h3]
  simp only [Finsupp.add_apply, Nat.add_assoc]

theorem gl_valuation_distinct (p q d : ℕ) [hq : Fact q.Prime] (hne : p ≠ q) :
    (glOrder q d).factorization p = ∑ i ∈ range d, (q^(i+1)-1).factorization p := by
  induction d with
  | zero => simp [gl_order_zero]
  | succ d ih =>
    rw [gl_valuation_next, Finset.sum_range_succ, ih, hq.out.factorization_pow]
    simp [hne.symm, Nat.add_comm]

theorem gl_valuation_same (q d : ℕ) [hq : Fact q.Prime] :
    (glOrder q d).factorization q = d*(d-1)/2 := by
  rw [← Finset.sum_range_id]
  induction d with
  | zero => simp [gl_order_zero]
  | succ d ih =>
    have hpow : q ∣ q^(d+1) := dvd_pow_self q (Nat.succ_ne_zero d)
    have hnot : ¬ q ∣ q^(d+1)-1 := by
      rw [Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hq.out.pos) hpow]
      exact hq.out.not_dvd_one
    rw [gl_valuation_next, Nat.factorization_eq_zero_of_not_dvd hnot,
      hq.out.factorization_pow, Finsupp.single_eq_same, zero_add, ih, Finset.sum_range_succ]

end Erdos1160Certificate.Upper

-- Source module AutValuation
namespace Erdos1160Certificate.Upper

/-- The order of this block upper triangular subgroup divides the order of the full matrix group.
The recurrence proof also works at dimension zero. -/
theorem gl_block_order_dvd (q : ℕ) [Fact q.Prime] {d a : ℕ} (hda : d ≤ a) :
    glOrder q d * q^(d*(a-d)) ∣ glOrder q a := by
  induction a, hda using Nat.le_induction with
  | base => simp
  | succ a hda ih =>
    have hadd : a+1-d = (a-d)+1 := by omega
    rw [hadd, Nat.mul_add, Nat.mul_one, pow_add, ← Nat.mul_assoc, gl_order_next]
    exact (Nat.mul_dvd_mul ih (Nat.pow_dvd_pow q hda)).trans (dvd_mul_left _ _)

theorem gl_order_dvd_of_le (q : ℕ) [Fact q.Prime] {d a : ℕ} (hda : d ≤ a) :
    glOrder q d ∣ glOrder q a :=
  (dvd_mul_right _ _).trans (gl_block_order_dvd q hda)

theorem gl_valuation_mono (q p : ℕ) [Fact q.Prime] :
    Monotone (fun d => (glOrder q d).factorization p) := by
  intro d a h
  exact (Nat.factorization_le_iff_dvd (show glOrder q d ≠ 0 from Nat.card_pos.ne')
    (show glOrder q a ≠ 0 from Nat.card_pos.ne')).2 (gl_order_dvd_of_le q h) p

/-- The generator-lift divisibility suffices to bound the entire automorphism order by divisibility,
including its defining-prime part, by GL in the full logarithmic order dimension. -/
theorem aut_dvd_gl_full (P : Type*) [Group P] (q : ℕ) [Fact q.Prime] {d a : ℕ}
    (hda : d ≤ a) (h : Nat.card (MulAut P) ∣ glOrder q d * q^(d*(a-d))) :
    Nat.card (MulAut P) ∣ glOrder q a := h.trans (gl_block_order_dvd q hda)

theorem aut_valuation_of_generator_lifts (P : Type*) [Group P] [Finite P]
    (q p : ℕ) [Fact q.Prime] {d a : ℕ} (hda : d ≤ a)
    (h : Nat.card (MulAut P) ∣ glOrder q d * q^(d*(a-d))) :
    (Nat.card (MulAut P)).factorization p ≤
      if p = q then a*(a-1)/2 else ∑ i ∈ Finset.range a, (q^(i+1)-1).factorization p := by
  have hle := (Nat.factorization_le_iff_dvd
    (show Nat.card (MulAut P) ≠ 0 from Nat.card_pos.ne')
    (show glOrder q a ≠ 0 from Nat.card_pos.ne')).2 (aut_dvd_gl_full P q hda h) p
  split_ifs with he
  · subst p
    rwa [gl_valuation_same] at hle
  · rwa [gl_valuation_distinct _ _ _ he] at hle

end Erdos1160Certificate.Upper

-- Source module PGroupAutomorphism
namespace Erdos1160Certificate.Upper

def coordinateUnit (p d : ℕ) (i : Fin d) : Multiplicative (Fin d → ZMod p) :=
  Multiplicative.ofAdd (Pi.single i 1)

theorem coordinateUnits_generate (p d : ℕ) [Fact p.Prime] :
    Subgroup.closure (Set.range (coordinateUnit p d)) = ⊤ := by
  classical
  apply top_unique
  intro x _
  have repr : x = ∏ i : Fin d, (coordinateUnit p d i)^(x.toAdd i).val := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    funext j
    rw [Finset.sum_apply]
    simp only [toAdd_pow, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simp [coordinateUnit]
    · intro i _ h
      simp [coordinateUnit, Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  rw [repr]
  apply Subgroup.prod_mem
  intro i _
  apply Subgroup.pow_mem
  apply Subgroup.subset_closure
  exact Set.mem_range_self i

theorem pgroup_aut_aux {p a d : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = p^a)
    (e : (P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod p))
    (cq : Nat.card (P ⧸ frattini P) = p^d)
    (au : Nat.card (MulAut (P ⧸ frattini P)) = ∏ i : Fin d, (p^d-p^i.val)) :
    Nat.card (MulAut P) ∣ glOrder p a := by
  have pg : IsPGroup p P := IsPGroup.of_card hP
  obtain ⟨c, hc⟩ := (pg.to_subgroup (frattini P)).exists_card_eq
  have size := (frattini P).card_eq_card_quotient_mul_card_subgroup
  rw [hP,cq,hc,← pow_add] at size
  have hd : a=d+c := Nat.pow_right_injective (Fact.out : p.Prime).two_le size
  let f := e.symm.toMonoidHom
  let b := f ∘ coordinateUnit p d
  have gen : Subgroup.closure (Set.range b) = ⊤ := by
    change Subgroup.closure (Set.range (f ∘ coordinateUnit p d)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, coordinateUnits_generate, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr e.symm.surjective
  have hu := FrattiniAutomorphisms.automorphism_card_dvd (frattini P) le_rfl b gen
  rw [hc, au, ← gl_order_product, ← pow_mul, Nat.mul_comm c d, Nat.mul_comm] at hu
  apply aut_dvd_gl_full P p (d := d) (a := a) (by omega)
  simpa only [show a-d=c by omega] using hu

/-- The full automorphism group of a finite group of prime-power order
has order dividing that of the general linear group in the order exponent. -/
theorem pgroup_aut_card_dvd_gl {p a : ℕ} [Fact p.Prime] (P : Type*) [Group P] [Finite P]
    (hP : Nat.card P = p^a) : Nat.card (MulAut P) ∣ glOrder p a := by
  obtain ⟨d, ⟨e⟩, cq, au⟩ := FrattiniLinear.frattini_structure (IsPGroup.of_card hP)
  exact pgroup_aut_aux hP e cq au

theorem pgroup_aut_valuation_le {q a : ℕ} [Fact q.Prime] (P : Type*) [Group P] [Finite P]
    (hP : Nat.card P = q^a) (p : ℕ) :
    (Nat.card (MulAut P)).factorization p ≤
      if p = q then a*(a-1)/2 else ∑ i ∈ Finset.range a, (q^(i+1)-1).factorization p := by
  have h := (Nat.factorization_le_iff_dvd (show Nat.card (MulAut P) ≠ 0 from Nat.card_pos.ne')
    (show glOrder q a ≠ 0 from Nat.card_pos.ne')).2 (pgroup_aut_card_dvd_gl P hP) p
  split_ifs with hp
  · subst p
    rwa [gl_valuation_same] at h
  · rwa [gl_valuation_distinct _ _ _ hp] at h

end Erdos1160Certificate.Upper

-- Source module TriangularSlots
namespace Erdos1160Certificate

abbrev TriSlot (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

/-- Sorting unordered pairs counts each diagonal entry once. -/
theorem card_triSlot (d : ℕ) : Fintype.card (TriSlot d) = d*(d+1)/2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin d)), Sym2.card,
      Fintype.card_fin, Nat.choose_two_right]
  simp [Nat.mul_comm]

/-- Partition the triangular coefficients into basis slots and free slots. -/
noncomputable def triangularSlotEquiv (d r s : ℕ) (h : r+s=d*(d+1)/2) :
    (Fin r ⊕ Fin s) ≃ TriSlot d :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_sum, Fintype.card_fin, card_triSlot] using h)

end Erdos1160Certificate

-- Source module ElementaryPresentation
namespace Erdos1160Certificate.ElementaryPresentation

open scoped commutatorElement

abbrev Free (d : ℕ) := FreeGroup (Fin d)

def eval (p d : ℕ) : Free d →* Multiplicative (Fin d → ZMod p) :=
  FreeGroup.lift (Upper.coordinateUnit p d)

/-- Each diagonal slot contributes a p-th power; each strict upper slot
contributes a commutator. -/
def relation (p d : ℕ) (slot : TriSlot d) : Free d :=
  if slot.val.1 = slot.val.2 then (FreeGroup.of slot.val.1)^p
  else ⁅FreeGroup.of slot.val.1, FreeGroup.of slot.val.2⁆

abbrev relationsKernel (p d : ℕ) : Subgroup (Free d) :=
  Subgroup.normalClosure (Set.range (relation p d))

theorem eval_surjective (p d : ℕ) [Fact p.Prime] : Function.Surjective (eval p d) := by
  apply MonoidHom.range_eq_top.mp
  rw [eval, FreeGroup.range_lift_eq_closure, Upper.coordinateUnits_generate]

theorem killed (p d : ℕ) [Fact p.Prime] : relationsKernel p d ≤ (eval p d).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨⟨⟨i,j⟩, hij⟩,rfl⟩
  change eval p d (if i=j then _ else _) = 1
  split
  · rw [map_pow, eval, FreeGroup.lift_apply_of]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]
    change p • (Pi.single i 1 : Fin d → ZMod p) = 0
    funext t
    simp [Pi.smul_apply, nsmul_eq_mul]
  · rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact Commute.all _ _

private def q (p d : ℕ) := QuotientGroup.mk' (relationsKernel p d)

private def g (p d : ℕ) (i : Fin d) := q p d (FreeGroup.of i)

private theorem qkill (p d : ℕ) (v : TriSlot d) : q p d (relation p d v) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self _))

private theorem g_pow (p d : ℕ) (i : Fin d) : (g p d i)^p=1 := by
  simpa only [g, relation, if_true, map_pow] using qkill p d ⟨(i,i), le_rfl⟩

private theorem g_lt (p d : ℕ) {i j : Fin d} (h : i < j) : Commute (g p d i) (g p d j) := by
  have e := qkill p d ⟨(i,j),h.le⟩
  change q p d (if i=j then _ else _) = 1 at e
  rw [if_neg (ne_of_lt h), map_commutatorElement] at e
  exact commutatorElement_eq_one_iff_commute.mp e

private theorem q_comm (p d : ℕ) : ∀ x y : Free d ⧸ relationsKernel p d, x*y=y*x := by
  have gen : Subgroup.closure (Set.range (g p d)) = ⊤ := by
    change Subgroup.closure (Set.range (q p d ∘ FreeGroup.of)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)
  have cm : IsMulCommutative (⊤ : Subgroup (Free d ⧸ relationsKernel p d)) := by
    rw [← gen]
    apply Subgroup.isMulCommutative_closure
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rcases lt_trichotomy i j with h | h | h
    · exact g_lt p d h
    · rw [h]
    · exact (g_lt p d h).symm
  intro x y
  exact congrArg (fun a : (⊤ : Subgroup (Free d ⧸ relationsKernel p d)) => a.val)
    (cm.is_comm.comm ⟨x, trivial⟩ ⟨y,trivial⟩)

private theorem pow_mod {A : Type*} [Group A] (x : A) (p : ℕ) (hp : x^p = 1) (n : ℕ) :
    x^(n%p) = x^n := by
  calc
    x^(n%p) = x^(n%p) * (x^p)^(n/p) := by rw [hp,one_pow,mul_one]
    _ = x^n := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

theorem kernel (p d : ℕ) [Fact p.Prime] : relationsKernel p d = (eval p d).ker := by
  classical
  let Q := Free d ⧸ relationsKernel p d
  let : CommGroup Q := { (inferInstance : Group (Free d ⧸ relationsKernel p d)) with mul_comm := q_comm p d }
  let back : Multiplicative (Fin d → ZMod p) →* Q := {
    toFun := fun x => ∏ i, (g p d i) ^ (x.toAdd i).val
    map_one' := by simp
    map_mul' := by
      intro x y
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      change (g p d i)^((x.toAdd i + y.toAdd i).val) = _
      rw [ZMod.val_add, pow_mod _ p (g_pow p d i), pow_add] }
  have eq : back.comp (eval p d) = q p d := by
    apply MonoidHom.eq_of_eqOn_dense (FreeGroup.closure_range_of (Fin d))
    rintro _ ⟨i,rfl⟩
    simp only [MonoidHom.comp_apply, eval, FreeGroup.lift_apply_of]
    change (∏ j, (g p d j) ^ ((Pi.single i 1 : Fin d → ZMod p) j).val) = g p d i
    rw [Finset.prod_eq_single i]
    · simp [ZMod.val_one'' (Fact.out : p.Prime).ne_one]
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  apply le_antisymm (killed p d)
  intro a ha
  apply (QuotientGroup.eq_one_iff (N:=relationsKernel p d) a).mp
  change q p d a = 1
  rw [← eq, MonoidHom.comp_apply, (show eval p d a = 1 from ha), map_one]

/-- A presentation on d generators with exactly d(d+1)/2 indexed relators. -/
theorem finite_relators (p d : ℕ) [Fact p.Prime] :
    ∃ rel : Fin (d*(d+1)/2) → Free d,
      Subgroup.normalClosure (Set.range rel) = (eval p d).ker := by
  classical
  let e : Fin (d*(d+1)/2) ≃ TriSlot d :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_triSlot])
  refine ⟨relation p d ∘ e, ?_⟩
  rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
  exact kernel p d

end Erdos1160Certificate.ElementaryPresentation

-- Source module CubeClasses
namespace Erdos1160Certificate.Cube
open Upper OfficialCount
open scoped commutatorElement

abbrev E (p : ℕ) := Multiplicative (Fin 2 → ZMod p)

def pair {G : Type*} (a b : G) (i : Fin 2) := if i=0 then a else b

theorem lift_surj {G : Type*} [Group G] {a b : G} (hg : Generates a b) :
    Function.Surjective (FreeGroup.lift (pair a b)) := by
  apply MonoidHom.range_eq_top.mp
  apply hg
  · exact ⟨FreeGroup.of (0 : Fin 2),by simp [pair]⟩
  · exact ⟨FreeGroup.of (1 : Fin 2),by simp [pair]⟩

theorem standard_killed {Q : Type*} [Group Q] (p : ℕ)
    (e : ElementaryPresentation.Free 2 →* Q)
    (h0 : (e (FreeGroup.of 0))^p=1) (h1 : (e (FreeGroup.of 1))^p=1)
    (hc : Commute (e (FreeGroup.of 0)) (e (FreeGroup.of 1))) :
    ElementaryPresentation.relationsKernel p 2 ≤ e.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
  change e (if i=j then _ else _) = 1
  change i ≤ j at hij
  by_cases eq : i=j
  · subst j
    rw [if_pos rfl,map_pow]
    fin_cases i <;> assumption
  · rw [if_neg eq,map_commutatorElement,commutatorElement_eq_one_iff_commute]
    have hI : i=0 := by omega
    have hJ : j=1 := by omega
    simpa [hI,hJ] using hc

private theorem card_mod_standard (p : ℕ) [Fact p.Prime] :
    Nat.card (ElementaryPresentation.Free 2 ⧸ ElementaryPresentation.relationsKernel p 2)=p^2 := by
  rw [ElementaryPresentation.kernel]
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (ElementaryPresentation.eval_surjective p 2)).toEquiv]
  change Nat.card (Fin 2 → ZMod p) = _
  simp

theorem not_all_zero {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (cg : Nat.card G=p^3) (a b : G) (hg : Generates a b)
    (ha : a^p=1) (hb : b^p=1) : ⁅a,b⁆≠1 := by
  intro hz
  let f := FreeGroup.lift (pair a b)
  have hs : Function.Surjective f := lift_surj hg
  have hle := standard_killed p f (by simpa [f,pair] using ha)
    (by simpa [f,pair] using hb) (by simpa [f,pair] using commutatorElement_eq_one_iff_commute.mp hz)
  let u := QuotientGroup.lift _ f hle
  have su : Function.Surjective u := fun x => by
    obtain ⟨w,hw⟩ := hs x
    exact ⟨QuotientGroup.mk w,hw⟩
  have hd := Subgroup.card_dvd_of_surjective u su
  rw [cg, card_mod_standard] at hd
  have bot := Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos 2) hd
  exact (show ¬p^3 ≤ p^2 from fun h =>
    (by omega : ¬3≤2) ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp h)) bot

/-- Having p² elements forces the elementary quotient presentation to have
no extra relations whenever the two elements generate. -/
theorem pair_ker_le {G : Type*} [Group G] [Finite G] {K : Subgroup G} [K.Normal]
    {p : ℕ} [Fact p.Prime] (qp : ∀ z : G ⧸ K, z^p=1)
    (qc : ∀ x y : G ⧸ K, x*y=y*x) (qsize : Nat.card (G ⧸ K)=p^2)
    {a b : G} (hg : Generates a b) :
    (FreeGroup.lift (pair a b)).ker ≤ ElementaryPresentation.relationsKernel p 2 := by
  let f := FreeGroup.lift (pair a b)
  let q := QuotientGroup.mk' K
  let h := q.comp f
  have le := standard_killed p h (qp _) (qp _) (qc _ _)
  let N := ElementaryPresentation.relationsKernel p 2
  let u := QuotientGroup.lift N h le
  have hs : Function.Surjective h := (QuotientGroup.mk'_surjective _).comp (lift_surj hg)
  have su : Function.Surjective u := fun x => by
    obtain ⟨w,hw⟩ := hs x
    exact ⟨QuotientGroup.mk w,hw⟩
  have card : Nat.card (ElementaryPresentation.Free 2 ⧸ N)=Nat.card (G ⧸ K) :=
    (card_mod_standard p).trans qsize.symm
  let H := ElementaryPresentation.Free 2 ⧸ N
  have : Finite H := Nat.finite_of_card_ne_zero (card ▸ Nat.card_pos.ne')
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (G ⧸ K)
  have inj := (Finite.injective_iff_surjective_of_equiv (f:=u) (Fintype.equivOfCardEq
    (by simpa only [← Nat.card_eq_fintype_card] using card))).mpr su
  intro w hw
  apply (QuotientGroup.eq_one_iff (N:=N) w).mp
  apply inj
  change h w=u 1
  rw [map_one]
  change q (f w)=1
  rw [show f w=1 from hw,map_one]

abbrev C (p : ℕ) := Multiplicative (ZMod p)

def cyclicIncl {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (z : G) (hz : orderOf z=p) :
    C p →* G where
  toFun k := z^k.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    change z^((a.toAdd+b.toAdd).val) = _
    have e (n : ℕ) : z^(n%p) = z^n := by rw [← hz,pow_mod_orderOf]
    rw [ZMod.val_add, e, pow_add]

theorem cyclicIncl_inj {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (z : G) (hz : orderOf z=p) :
    Function.Injective (cyclicIncl z hz) := by
  intro a b h
  apply Multiplicative.toAdd.injective
  apply ZMod.val_injective p
  apply pow_injOn_Iio_orderOf (x:=z) _ _ h
  · change _ < orderOf z; rw [hz]; exact a.toAdd.val_lt
  · change _ < orderOf z; rw [hz]; exact b.toAdd.val_lt

structure NormalModel (p : ℕ) (tag : Fin 3) where
  grp : FiniteGrp.{0}
  x : grp
  y : grp
  z : grp
  gen : Generates x y
  ord : orderOf z=p
  cen : z ∈ Subgroup.center grp
  kl : (FreeGroup.lift (pair x y)).ker ≤ ElementaryPresentation.relationsKernel p 2
  fst : x^p = if tag=0 then 1 else z
  snd : y^p=1
  comm : ⁅x,y⁆ = if tag=1 then 1 else z

private def markBit (p : ℕ) (k : Fin 3) (i j : Fin 2) : C p :=
  if i=j then (if i=0 ∧ k≠0 then Multiplicative.ofAdd 1 else 1)
  else (if k=1 then 1 else Multiplicative.ofAdd 1)

theorem normal_evaluation {p : ℕ} [Fact p.Prime] {k : Fin 3}
    (A : NormalModel p k) (s : Erdos1160Certificate.TriSlot 2) :
    cyclicIncl A.z A.ord (markBit p k s.val.1 s.val.2) =
      FreeGroup.lift (pair A.x A.y) (ElementaryPresentation.relation p 2 s) := by
  obtain ⟨⟨i,j⟩,hij⟩ := s
  change i ≤ j at hij
  have key : (1 : ZMod p).val=1 := ZMod.val_one'' (Fact.out : p.Prime).ne_one
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [markBit, ElementaryPresentation.relation, cyclicIncl, pair, A.fst, A.snd, A.comm] <;> exact False.elim ((by decide : ¬(1:Fin 2)≤0) hij)

theorem model_equiv {p : ℕ} [Fact p.Prime] {k : Fin 3} (A B : NormalModel p k) :
    Nonempty (A.grp ≃* B.grp) := by
  apply CentralDefect.same_defects _ _ (lift_surj A.gen) (lift_surj B.gen)
    (cyclicIncl _ A.ord) (cyclicIncl _ B.ord) (cyclicIncl_inj _ _) (cyclicIncl_inj _ _)
    (fun c => (Subgroup.center A.grp).pow_mem A.cen c.toAdd.val)
    (fun c => (Subgroup.center B.grp).pow_mem B.cen c.toAdd.val)
    (Set.range (ElementaryPresentation.relation p 2)) A.kl B.kl
  rintro _ ⟨s,rfl⟩
  exact ⟨_, normal_evaluation A s, normal_evaluation B s⟩

theorem model_exists (X : FiniteGrp.{0}) {p : ℕ} [Fact p.Prime] (odd : Odd p)
    (cg : Nat.card X=p^3) (dim2 : Nat.card (X ⧸ frattini X)=p^2) :
    ∃ k : Fin 3, ∃ A : NormalModel p k, A.grp=X := by
  classical
  let K := frattini X
  have decomp := K.card_eq_card_quotient_mul_card_subgroup
  have ck : Nat.card K=p := by
    apply Nat.mul_left_cancel (pow_pos (n:=2) (Fact.out : p.Prime).pos)
    rw [← dim2,← decomp,cg,pow_succ,dim2]
  have K_ne : K≠⊥ := by
    intro he
    have eq : p=1 := by simpa only [he, Subgroup.card_bot] using ck.symm
    exact (Fact.out : p.Prime).ne_one eq
  obtain ⟨S,_,sl,cs,ss,_⟩ := CentralKernel.inside_normal (a:=2) cg K K_ne
  have sk := Subgroup.eq_of_le_of_card_ge sl (ss ▸ ck.le)
  have cen : K ≤ Subgroup.center X := sk ▸ cs
  have pg : IsPGroup p X := IsPGroup.of_card cg
  obtain ⟨qp,qc⟩ := FrattiniGenerators.elementary_quotient pg
  obtain ⟨d,⟨e⟩,cd,_⟩ := FrattiniLinear.frattini_structure pg
  have eqd : d=2 := Nat.pow_right_injective (Fact.out : p.Prime).two_le (cd.symm.trans dim2)
  subst d
  let π := e.toMonoidHom.comp (QuotientGroup.mk' K)
  have kπ : π.ker=K := by
    ext x
    change e (QuotientGroup.mk x)=1 ↔ _
    exact (map_eq_one_iff e e.injective).trans (QuotientGroup.eq_one_iff x)
  obtain ⟨x,hx,_⟩ := RankLift.lift_free_surjection_of_epi π
    (e.surjective.comp (QuotientGroup.mk'_surjective K)) (kπ ▸ le_rfl)
    (ElementaryPresentation.eval p 2) (ElementaryPresentation.eval_surjective p 2)
  have gen : Generates (x 0) (x 1) := by
    intro L h0 h1
    have hg := MonoidHom.range_eq_top.mpr hx
    rw [FreeGroup.range_lift_eq_closure] at hg
    apply top_unique
    rw [←hg]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> assumption
  obtain ⟨a,b,hg,hb,hform⟩ := normal_forms K ck cen odd qp qc (x 0) (x 1) gen (not_all_zero cg)
  have oa (z : X) (hz : z ∈ K) (nz : z≠1) : orderOf z=p := by
    have hd := orderOf_dvd_natCard (⟨z,hz⟩ : K)
    rw [← Subgroup.orderOf_coe (⟨z,hz⟩ : K),ck] at hd
    exact ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left (fun h => nz (orderOf_eq_one_iff.mp h))
  have cm : ⁅a,b⁆ ∈ K := by
    apply (QuotientGroup.eq_one_iff (N:=K) _).mp
    change QuotientGroup.mk' K ⁅a,b⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact qc _ _
  have ap : a^p ∈ K := (QuotientGroup.eq_one_iff (N:=K) _).mp
    ((QuotientGroup.mk_pow K a p).trans (qp _))
  have kl := pair_ker_le qp qc dim2 hg
  rcases hform with ⟨ha,hn⟩ | ⟨hn, hc | hc⟩
  · exact ⟨0, ⟨X,a,b,⁅a,b⁆,hg,oa _ cm hn,cen cm,kl,by simpa using ha,hb,by simp⟩,rfl⟩
  · exact ⟨1, ⟨X,a,b,a^p,hg,oa _ ap hn,cen ap,kl,by simp,hb,by simpa using hc⟩,rfl⟩
  · exact ⟨2, ⟨X,a,b,a^p,hg,oa _ ap hn,cen ap,kl,by simp,hb,by simpa using hc⟩,rfl⟩

theorem cube_rank_two {p : ℕ} [Fact p.Prime] (odd : Odd p) :
    (rankClasses p 3 2).ncard ≤ 3 := by
  classical
  let decode (k : Fin 3) : IsoClass := if h : Nonempty (NormalModel p k) then classOf h.some.grp
    else classOf (FiniteGrp.of Unit)
  have inc : rankClasses p 3 2 ⊆ decode '' Set.univ := by
    rintro _ ⟨X,⟨cg,cd⟩,rfl⟩
    obtain ⟨k,A,rfl⟩ := model_exists X odd cg cd
    refine ⟨k,Set.mem_univ _,?_⟩
    let h : Nonempty (NormalModel p k) := ⟨A⟩
    simp only [decode,dif_pos h]
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv (model_equiv h.some A).some)
  exact (Set.ncard_le_ncard inc (Set.finite_univ.image _)).trans
    ((Set.ncard_image_le (s:=Set.univ) (f:=decode)).trans (by simp))

/-- The two extremal ranks each contribute at most one class. -/
theorem odd_prime_cube_at_most_five {p : ℕ} [Fact p.Prime] (odd : Odd p) :
    (classesOfOrder (p^3)).ncard ≤ 5 := by
  have h := all_classes_le_rank_sum (p:=p) (a:=3) (by decide)
  have h1 := rank_one_count (p:=p) 3
  have h2 := cube_rank_two odd
  have h3 := rank_full_count (p:=p) 3
  rw [show Finset.Icc 1 3 = ({1,2,3} : Finset ℕ) by decide] at h
  simp at h
  omega

end Erdos1160Certificate.Cube

-- Source module RankedPresentations
namespace Erdos1160Certificate.Upper

theorem elementary_presentation (p d : ℕ) [Fact p.Prime] :
    HasPresentation (Multiplicative (Fin d → ZMod p)) d (d*(d+1)/2) :=
  ⟨ElementaryPresentation.eval p d,ElementaryPresentation.eval_surjective p d,
    ElementaryPresentation.finite_relators p d⟩

theorem lift_presentation {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (K : Subgroup G) [K.Normal] (hK : K ≤ frattini G) (central : K ≤ Subgroup.center G)
    (order : Nat.card K=p) {d R : ℕ} (positive : 0<R)
    (pres : HasPresentation (G ⧸ K) d R) : HasPresentation G d (R+d) := by
  obtain ⟨R,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  obtain ⟨f,hf,rel,hrel⟩ := pres
  obtain ⟨x,hx,hcomm⟩ := RankLift.lift_free_surjection_of_epi (QuotientGroup.mk' K)
    (QuotientGroup.mk'_surjective K) (by simpa using hK) f hf
  refine ⟨FreeGroup.lift x,hx,?_⟩
  apply CentralKernel.central_relator_count (FreeGroup.lift x) hx K central order
    FreeGroup.of (FreeGroup.closure_range_of (Fin d)) rel
  rw [hcomm]
  exact hrel

end Erdos1160Certificate.Upper

-- Source module CubePresentations
namespace Erdos1160Certificate.Cube
open Upper
open scoped commutatorElement

abbrev F2 := FreeGroup (Fin 2)
def cubeU : F2 := FreeGroup.of 0
def cubeV : F2 := FreeGroup.of 1
def cubeWord (p : ℕ) (k : Fin 3) : F2 :=
  if k=0 then ⁅cubeU,cubeV⁆ else cubeU^p

def cubeFour (p : ℕ) (k : Fin 3) : Fin 4 → F2 :=
  let w := cubeWord p k
  fun i => if k=0 then (if i=0 then cubeU^p else if i=1 then cubeV^p else if i=2 then ⁅w,cubeU⁆ else ⁅w,cubeV⁆)
  else (if i=0 then cubeV^p else if i=1 then ⁅cubeU,cubeV⁆ / (if k=1 then 1 else w) else if i=2 then ⁅w,cubeV⁆ else w^p)

private theorem central_of_two {D : Type*} [Group D] (q : F2 →* D) (hq : Function.Surjective q)
    (z : D) (hx : Commute z (q cubeU)) (hy : Commute z (q cubeV)) : z ∈ Subgroup.center D := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨a,rfl⟩ := hq g
  let C := Subgroup.centralizer ({z} : Set D)
  have hle : Subgroup.closure (Set.range (FreeGroup.of : Fin 2 → F2)) ≤ C.comap q := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ (rfl : _ = _)
    fin_cases j
    · exact hx
    · exact hy
  rw [FreeGroup.closure_range_of] at hle
  exact (Subgroup.mem_centralizer_iff.mp (hle (Subgroup.mem_top a)) _ (Set.mem_singleton _)).symm

theorem four_exact {p : ℕ} [Fact p.Prime] {k : Fin 3} (A : NormalModel p k) :
    Subgroup.normalClosure (Set.range (cubeFour p k)) = (FreeGroup.lift (pair A.x A.y)).ker := by
  classical
  let f := FreeGroup.lift (pair A.x A.y)
  have hf := lift_surj A.gen
  have fu : f cubeU = A.x := by simp [cubeU,f,pair]
  have fv : f cubeV = A.y := by simp [cubeV,f,pair]
  let w := cubeWord p k
  have fw : f w=A.z := by
    dsimp only [w,cubeWord]
    split_ifs with h <;> simp [map_commutatorElement,fu,fv,A.comm,A.fst,h]
  let N := Subgroup.normalClosure (Set.range (cubeFour p k))
  let q := QuotientGroup.mk' N
  have nf : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    change f (cubeFour p k j) = 1
    have zz : A.z^p=1 := by simpa only [A.ord] using pow_orderOf_eq_one A.z
    have hxu : Commute A.z A.x := (Subgroup.mem_center_iff.mp A.cen A.x).symm
    have hyv : Commute A.z A.y := (Subgroup.mem_center_iff.mp A.cen A.y).symm
    change f (cubeWord p k) = A.z at fw
    fin_cases j <;> by_cases h : k=0 <;> by_cases h1 : k=1 <;>
      simp_all [cubeFour, map_commutatorElement,A.fst,A.snd,A.comm,commutatorElement_eq_one_iff_commute]
  have kill (j) : q (cubeFour p k j)=1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self _))
  have info : q w ∈ Subgroup.center (F2 ⧸ N) ∧ (q w)^p=1 ∧
      q (cubeU^p) ∈ Subgroup.zpowers (q w) ∧ q (cubeV^p) ∈ Subgroup.zpowers (q w) ∧
      q ⁅cubeU,cubeV⁆ ∈ Subgroup.zpowers (q w) := by
    by_cases h : k=0
    · have h0 := kill (0:Fin 4)
      have h1 := kill (1:Fin 4)
      have h2 := kill (2:Fin 4)
      have h3 := kill (3:Fin 4)
      simp only [cubeFour,if_pos h] at h0 h1 h2 h3
      change q (cubeU^p) = 1 at h0
      change q (cubeV^p) = 1 at h1
      change q ⁅w,cubeU⁆ = 1 at h2
      change q ⁅w,cubeV⁆ = 1 at h3
      rw [map_commutatorElement,commutatorElement_eq_one_iff_commute] at h2 h3
      have cent := central_of_two q (QuotientGroup.mk'_surjective _) _ h2 h3
      have eq : q w = ⁅q cubeU,q cubeV⁆ := by simp [w,cubeWord,h,map_commutatorElement]
      have zpow := comm_zpow_right (q cubeU) (q cubeV) (eq ▸ cent) (p:ℤ)
      simp only [zpow_natCast] at zpow
      rw [← map_pow,h1,← eq] at zpow
      have hp : (q w)^p=1 := by simpa [commutatorElement_def] using zpow.symm
      refine ⟨cent,hp,h0 ▸ (Subgroup.zpowers _).one_mem,h1 ▸ (Subgroup.zpowers _).one_mem,?_⟩
      rw [map_commutatorElement,←eq]; exact Subgroup.mem_zpowers _
    · have h0 := kill (0:Fin 4)
      have h1 := kill (1:Fin 4)
      have h2 := kill (2:Fin 4)
      have h3 := kill (3:Fin 4)
      simp only [cubeFour,if_neg h] at h0 h1 h2 h3
      change q (cubeV^p)=1 at h0
      change q (⁅cubeU,cubeV⁆ / (if k=1 then 1 else w))=1 at h1
      change q ⁅w,cubeV⁆=1 at h2
      change q (w^p)=1 at h3
      rw [map_commutatorElement,commutatorElement_eq_one_iff_commute] at h2
      have eq : w=cubeU^p := by simp [w,cubeWord,h]
      have hu : Commute (q w) (q cubeU) := by rw [eq,map_pow]; exact (Commute.refl _).pow_left _
      have cent := central_of_two q (QuotientGroup.mk'_surjective _) _ hu h2
      rw [map_pow] at h3
      refine ⟨cent,h3,eq ▸ Subgroup.mem_zpowers _,h0 ▸ (Subgroup.zpowers _).one_mem,?_⟩
      rw [map_div,div_eq_one] at h1
      rw [h1]
      split <;> simp [Subgroup.mem_zpowers]
  apply le_antisymm nf
  let S := Subgroup.zpowers (q w)
  have cen : S ≤ Subgroup.center _ := Subgroup.zpowers_le.mpr info.1
  let sn : S.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (cen hn) g,mul_assoc,mul_inv_cancel,mul_one]; exact hn⟩
  have old : ElementaryPresentation.relationsKernel p 2 ≤ S.comap q := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
    change i≤j at hij
    change q (if i=j then _ else _) ∈ S
    fin_cases i <;> fin_cases j
    · exact info.2.2.1
    · exact info.2.2.2.2
    · exact False.elim ((by decide : ¬(1:Fin 2)≤0) hij)
    · exact info.2.2.2.1
  intro a ha
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (old (A.kl ha))
  let g := QuotientGroup.lift N f nf
  have descend (x : F2) : g (q x)=f x := rfl
  have hdiv : (p:ℤ)∣j := by
    rw [← A.ord, ← fw]
    apply orderOf_dvd_iff_zpow_eq_one.mpr
    simpa only [map_zpow,descend,show f a=1 from ha] using congrArg g hj
  apply (QuotientGroup.eq_one_iff (N:=N) _).mp
  change q a = 1
  rw [← hj]
  exact orderOf_dvd_iff_zpow_eq_one.mp ((Int.natCast_dvd_natCast.mpr
    (orderOf_dvd_of_pow_eq_one info.2.1)).trans hdiv)

theorem four_presentation {p : ℕ} [Fact p.Prime] {k : Fin 3} (A : NormalModel p k) :
    HasPresentation A.grp 2 4 :=
  ⟨FreeGroup.lift (pair A.x A.y), lift_surj A.gen, cubeFour p k, four_exact A⟩

theorem rank_two_cube_presentation {p : ℕ} [Fact p.Prime] (odd : Odd p)
    (X : FiniteGrp.{0}) (cg : Nat.card X=p^3) (rq : Nat.card (X ⧸ frattini X)=p^2) :
    HasPresentation X 2 4 := by
  obtain ⟨k,A,rfl⟩ := model_exists X odd cg rq
  exact four_presentation A

theorem rank_two_fourth_count {p : ℕ} [Fact p.Prime] (odd : Odd p) :
    (rankClasses p 4 2).ncard ≤ 3*p^4 := by
  have h := rank_count_step (p:=p) (a:=3) (d:=2) (R:=4) Fact.out (by decide)
    (rank_two_cube_presentation odd)
  exact h.trans (Nat.mul_le_mul_right _ (cube_rank_two odd))

theorem rank_two_fourth_presentation {p : ℕ} [Fact p.Prime] (odd : Odd p)
    (X : FiniteGrp.{0}) (cg : Nat.card X=p^4) (rq : Nat.card (X ⧸ frattini X)=p^2) :
    HasPresentation X 2 6 := by
  have neq := nontrivial_frattini_of_rank_lt (Fact.out : p.Prime) (by decide : 2 < 4) X cg rq
  obtain ⟨K,kn,fr,cen,ck,cq⟩ := CentralKernel.inside_normal (a:=3) cg (frattini X) neq
  let _ : K.Normal := kn
  let Y := FiniteGrp.of (X ⧸ K)
  have rY : Nat.card (Y ⧸ frattini Y)=p^2 :=
    (Nat.card_congr (RankLift.frattini_quotient_congr K fr).toEquiv).trans rq
  exact lift_presentation K fr cen ck (by decide : 0 < 4) (rank_two_cube_presentation odd Y cq rY)

end Erdos1160Certificate.Cube

-- Source module Metacyclic27
namespace Erdos1160Certificate.Cube
open Upper
open scoped commutatorElement

/-- In a group on x,y imposing y³=1 and [x,y]=x³ already forces x⁹=1
and x³ central relative to both generators. -/
theorem metacyclic_relations {G : Type*} [Group G] (x y : G)
    (hy : y^3=1) (hcomm : ⁅x,y⁆=x^3) :
    (x^3)^3=1 ∧ Commute (x^3) y := by
  let f := MulAut.conj y
  have hxy : f x = x^(-2:ℤ) := by
    change y*x*y⁻¹ = _
    have h : x*(y*x*y⁻¹)⁻¹ = x^3 := by simpa [commutatorElement_def,mul_assoc] using hcomm
    have k := congrArg (fun t : G => t⁻¹*x) h
    simpa [mul_assoc] using (show _ from k) |>.trans (by group)
  have h3 : f (f (f x))=x := by
    change y*(y*(y*x*y⁻¹)*y⁻¹)*y⁻¹=x
    calc
      _ = y^3*x*(y^3)⁻¹ := by simp [pow_succ,mul_assoc]
      _ = x := by simp [hy]
  rw [hxy,map_zpow,hxy,map_zpow,map_zpow,hxy] at h3
  have h8 : x^(-8:ℤ)=x := by simpa only [←zpow_mul, show (-2:ℤ)*(-2)*(-2)=-8 by decide] using h3
  have nine : x^9=1 := calc
    _ = (x^(-8:ℤ))⁻¹*x := by group
    _ = 1 := by rw [h8,inv_mul_cancel]
  refine ⟨by simpa [←pow_mul] using nine,?_⟩
  have move : f (x^3) = x^3 := by
    rw [map_pow,hxy]
    calc
      _ = (x^9)⁻¹*x^3 := by group
      _ = _ := by rw [nine]; simp
  change x^3*y=y*x^3
  change y*x^3*y⁻¹=x^3 at move
  exact (mul_inv_eq_iff_eq_mul.mp move).symm

def twoMeta (i : Fin 2) : F2 :=
  if i=0 then cubeV^3 else ⁅cubeU,cubeV⁆ / cubeU^3

theorem tag_two_presentation (A : NormalModel 3 2) : HasPresentation A.grp 2 2 := by
  classical
  let f := FreeGroup.lift (pair A.x A.y)
  let N := Subgroup.normalClosure (Set.range twoMeta)
  let q := QuotientGroup.mk' N
  have kills (i : Fin 2) : q (twoMeta i)=1 := (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Set.mem_range_self _))
  have v3 : (q cubeV)^3=1 := (map_pow q cubeV 3).symm.trans (kills 0)
  have h : ⁅q cubeU,q cubeV⁆ = (q cubeU)^3 := by
    have t := kills 1
    change q (⁅cubeU,cubeV⁆/cubeU^3)=1 at t
    simpa only [map_div,div_eq_one,map_commutatorElement,map_pow] using t
  obtain ⟨hp,hc⟩ := metacyclic_relations (q cubeU) (q cubeV) v3 h
  refine ⟨f,lift_surj A.gen,twoMeta,le_antisymm ?_ ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    have fx : A.x^3=A.z := by simpa using A.fst
    have fxy : ⁅A.x,A.y⁆=A.z := by simpa using A.comm
    change f (twoMeta i)=1
    fin_cases i <;> simp [twoMeta,f,cubeU,cubeV,pair,map_commutatorElement,A.snd,fx,fxy]
  · rw [show f.ker=Subgroup.normalClosure (Set.range (cubeFour 3 2)) from (four_exact A).symm]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    apply (QuotientGroup.eq_one_iff (N:=N) _).mp
    change q (cubeFour 3 2 i)=1
    fin_cases i <;> simp [cubeFour,cubeWord,map_pow,map_commutatorElement,v3,h,commutatorElement_eq_one_iff_commute,hc,hp]

end Erdos1160Certificate.Cube

-- Source module ProjectiveDefects
namespace Erdos1160Certificate.CentralDefect
open OfficialCount

variable {F : Type} [Group F] {p : ℕ} [Fact p.Prime]
abbrev Cyc (p : ℕ) := Multiplicative (ZMod p)

def scale (u : (ZMod p)ˣ) : Cyc p →* Cyc p where
  toFun x := Multiplicative.ofAdd (u.val * x.toAdd)
  map_one' := by change Multiplicative.ofAdd (_*0) = _; rw [mul_zero]; rfl
  map_mul' x y := by change Multiplicative.ofAdd (_*(x.toAdd+y.toAdd)) = _; rw [mul_add]; rfl

theorem scale_inj (u : (ZMod p)ˣ) : Function.Injective (scale u) := by
  intro x y h
  apply Multiplicative.toAdd.injective
  exact mul_left_cancel₀ u.ne_zero (congrArg Multiplicative.toAdd h)

variable (R : Set F)
def word (A : Realization F (Cyc p) R) : R → ZMod p := fun i => (A.defects i).toAdd

theorem proportional_iso (A B : Realization F (Cyc p) R)
    (u : (ZMod p)ˣ) (hu : u • word R B = word R A) : classOf A.grp = classOf B.grp := by
  apply Quotient.sound
  apply finiteGrp_iso_of_mulEquiv
  apply Classical.choice
  apply same_defects A.eval B.eval A.eval_surj B.eval_surj (A.incl.comp (scale u)) B.incl
    (A.incl_inj.comp (scale_inj u)) B.incl_inj (fun c => A.central _) B.central
    R A.ker_le B.ker_le
  intro w hw
  let i : R := ⟨w,hw⟩
  have he : scale u (B.defects i)=A.defects i := by
    apply Multiplicative.toAdd.injective
    exact congrFun hu i
  exact ⟨B.defects i,(congrArg A.incl he).trans (A.defect_spec i),B.defect_spec i⟩

theorem projective_count [Finite R] :
    (classOf '' (Realization.grp '' {A : Realization F (Cyc p) R | word R A ≠ 0})).ncard ≤
      (p^Nat.card R-1)/(p-1) := by
  classical
  let V := R → ZMod p
  let Space := Projectivization (ZMod p) V
  let realizes (A : Realization F (Cyc p) R) (t : Space) :=
    ∃ h : word R A ≠ 0, Projectivization.mk (ZMod p) (word R A) h=t
  let decode (t : Space) : IsoClass := if h : ∃ A, realizes A t then classOf h.choose.grp
    else classOf (FiniteGrp.of (Multiplicative (ZMod 1)))
  have sub : classOf '' (Realization.grp '' {A : Realization F (Cyc p) R | word R A ≠ 0}) ⊆
      decode '' Set.univ := by
    rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
    let t : Space := Projectivization.mk (ZMod p) _ hA
    have ht : ∃ X, realizes X t := ⟨A,hA,rfl⟩
    refine ⟨t,Set.mem_univ _,?_⟩
    rw [show decode t = classOf ht.choose.grp from dif_pos ht]
    obtain ⟨hne,heq⟩ := ht.choose_spec
    obtain ⟨u,hu⟩ := (Projectivization.mk_eq_mk_iff _ _ _ hne hA).mp heq
    exact proportional_iso R _ _ u hu
  have bound : (decode '' Set.univ).ncard ≤ (Set.univ : Set Space).ncard := Set.ncard_image_le
  apply (Set.ncard_le_ncard sub (Set.finite_univ.image decode)).trans
  apply bound.trans_eq
  rw [Set.ncard_univ, show Nat.card Space = _ from Projectivization.card'' (ZMod p) V]
  simp [V,Nat.card_fun,Nat.card_eq_fintype_card,ZMod.card]

end Erdos1160Certificate.CentralDefect

-- Source module ProjectiveFiber
namespace Erdos1160Certificate.Upper
open OfficialCount CentralDefect

theorem central_projective_fiber {Q : Type} [Group Q] {p d R : ℕ} (hp : p.Prime)
    (pres : HasPresentation Q d R) :
    (centralFrattiniOver Q p).ncard ≤ (p^R-1)/(p-1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨f,hf,rel,hrel⟩ := pres
  let C := Multiplicative (ZMod p)
  have hc : Nat.card C=p := by
    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_multiplicative (ZMod p)).trans (ZMod.card _)
  let _ : Finite (Set.range rel) := (Set.finite_range rel).to_subtype
  have hsub : centralFrattiniOver Q p ⊆
      classOf '' (Realization.grp '' {A : Realization (FreeGroup (Fin d)) C (Set.range rel) | word (Set.range rel) A ≠ 0}) := by
    rintro _ ⟨X,⟨π,hπ,hpker,hcen,hfrat⟩,rfl⟩
    obtain ⟨x,hx,hcomm⟩ := RankLift.lift_free_surjection_of_epi π hπ hfrat f hf
    let F := FreeGroup.lift x
    let e : C ≃* π.ker := mulEquivOfPrimeCardEq hc hpker
    have hmem (w : Set.range rel) : F w.val ∈ π.ker := by
      change (π.comp F) w.val = 1
      rw [hcomm]
      change w.val ∈ f.ker
      rw [← hrel]
      exact Subgroup.subset_normalClosure w.property
    let A : Realization (FreeGroup (Fin d)) C (Set.range rel) :=
      { grp := X, eval := F, eval_surj := hx, incl := π.ker.subtype.comp e.toMonoidHom,
        incl_inj := Subtype.val_injective.comp e.injective,
        central := fun c => hcen (e c).property,
        ker_le := by
          rw [hrel,←hcomm]
          intro y hy
          change π (F y)=1
          rw [show F y=1 from hy,map_one]
        defects := fun w => e.symm ⟨_,hmem w⟩
        defect_spec := fun w => congrArg Subtype.val (e.apply_symm_apply ⟨_,hmem w⟩) }
    have nonzero : word (Set.range rel) A ≠ 0 := by
      intro zero
      have kills : Subgroup.normalClosure (Set.range rel) ≤ F.ker := by
        apply Subgroup.normalClosure_le_normal
        intro w hw
        let z : Set.range rel := ⟨w,hw⟩
        have hz : A.defects z = 1 := Multiplicative.toAdd.injective (congrFun zero z)
        change A.eval w = 1
        rw [←A.defect_spec z,hz,map_one]
      have trivial : π.ker=⊥ := by
        apply (Subgroup.eq_bot_iff_forall π.ker).mpr
        intro g hg
        obtain ⟨w,rfl⟩ := hx g
        apply kills
        rw [hrel,←hcomm]
        exact hg
      exact hp.ne_one (by simpa only [trivial,Subgroup.card_bot] using hpker.symm)
    exact ⟨A.grp,⟨A,nonzero,rfl⟩,rfl⟩
  have finite : (Set.range (fun A : Realization (FreeGroup (Fin d)) C (Set.range rel) => classOf A.grp)).Finite := by
    -- Each defect vector fixes at most one unmarked class.
    classical
    let T := Realization (FreeGroup (Fin d)) C (Set.range rel)
    let dec (w : Set.range rel → C) : Option IsoClass :=
      if h : ∃ A : T, A.defects=w then some (classOf h.choose.grp) else none
    apply Set.Finite.of_injOn (f:=some) (t:=Set.range dec) _ _ (Set.finite_range dec)
    · rintro _ ⟨A,rfl⟩
      have ex : ∃ B : T, B.defects=A.defects := ⟨A,rfl⟩
      refine ⟨A.defects,?_⟩
      rw [show dec A.defects=some (classOf ex.choose.grp) from dif_pos ex]
      apply congrArg some
      apply proportional_iso _ _ _ 1
      rw [one_smul]
      funext w
      exact congrArg Multiplicative.toAdd (congrFun ex.choose_spec w).symm
    · exact fun _ _ _ _ h => Option.some.inj h
  have sf := finite.subset (show (classOf '' (Realization.grp '' {A : Realization (FreeGroup (Fin d)) C (Set.range rel) | word (Set.range rel) A ≠ 0})) ⊆ _ from by
    rintro _ ⟨_,⟨X,_,rfl⟩,rfl⟩
    exact ⟨X,rfl⟩)
  apply (Set.ncard_le_ncard hsub sf).trans
  apply (projective_count (p:=p) (Set.range rel)).trans
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  exact Nat.pow_le_pow_right hp.pos (by simpa using (Finite.card_range_le rel))

end Erdos1160Certificate.Upper

-- Source module AbelianCubeTag
namespace Erdos1160Certificate.Cube
open Upper
open scoped commutatorElement

theorem abelian_three_presentation (A : NormalModel 3 1) : HasPresentation A.grp 2 3 := by
  let r : Fin 3 → F2 := ![cubeV^3, ⁅cubeU,cubeV⁆, (cubeU^3)^3]
  let N := Subgroup.normalClosure (Set.range r)
  let q := QuotientGroup.mk' N
  have kill (i) : q (r i) = 1 :=
    (QuotientGroup.eq_one_iff (N:=N) _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self _))
  have hc : Commute (q cubeU) (q cubeV) := by
    have h := kill (1:Fin 3)
    change q ⁅cubeU,cubeV⁆=1 at h
    rw [map_commutatorElement,commutatorElement_eq_one_iff_commute] at h
    exact h
  have eq : N = Subgroup.normalClosure (Set.range (cubeFour 3 1)) := by
    apply le_antisymm
    · apply Subgroup.normalClosure_mono
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact ⟨0,by simp [r,cubeFour]⟩
      · exact ⟨1,by simp [r,cubeFour]⟩
      · exact ⟨3,by simp [r,cubeFour,cubeWord]⟩
    · apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i,rfl⟩
      apply (QuotientGroup.eq_one_iff _).mp
      change q (cubeFour 3 1 i) = 1
      fin_cases i
      · exact kill 0
      · simpa [r,cubeFour] using kill (1:Fin 3)
      · simpa [cubeFour,cubeWord, map_commutatorElement,commutatorElement_eq_one_iff_commute] using hc.pow_left 3
      · exact kill 2
  exact ⟨_,lift_surj A.gen,r,eq.trans (four_exact A)⟩

theorem abelian_tag_fiber (A : NormalModel 3 1) : (centralFrattiniOver A.grp 3).ncard ≤ 13 :=
  (central_projective_fiber (by decide) (abelian_three_presentation A)).trans_eq (by decide)

end Erdos1160Certificate.Cube

-- Source module RankArithmetic
namespace Erdos1160Certificate.Upper

open Finset

def rankStepExponent (d i : ℕ) := d*(d+1)/2 + d*(i-d)

def rankExponent (a d : ℕ) := a*d*(a-d)/2

theorem rankExponent_succ (a d : ℕ) (h : d ≤ a) :
    rankExponent (a+1) d = rankExponent a d + rankStepExponent d a := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  have heven := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one d)
  have hs : d+b+1-d = b+1 := by omega
  unfold rankExponent rankStepExponent
  rw [hs, Nat.add_sub_cancel_left]
  have heq : (d+b+1)*d*(b+1) = (d+b)*d*b + (d*(d+1)/2+d*b)*2 := by
    nlinarith only [heven]
  rw [heq,Nat.add_mul_div_right _ _ Nat.zero_lt_two]

/-- Induction with a fixed generator rank d; the central lift estimate is only needed
for the finitely many orders strictly below the final exponent a. -/
theorem ranked_count_bound (p d a : ℕ) (C : ℕ → ℕ) (hd : d ≤ a) (base : C d ≤ 1)
    (step : ∀ i, d ≤ i → i < a → C (i+1) ≤ C i * p^(rankStepExponent d i)) :
    C a ≤ p^rankExponent a d := by
  induction a, hd using Nat.le_induction with
  | base => simpa [rankExponent] using base
  | succ a h ih =>
    have old := ih (fun i hi hia => step i hi (by omega))
    rw [rankExponent_succ a d h, pow_add]
    exact (step a h (by omega)).trans (Nat.mul_le_mul_right _ old)

/-- Combine the unique rank-one and full-rank extremes with the interior rank estimates
to recover the explicit fixed-rank bound of Erdős 1160. -/
theorem rank_sum_bound (p a : ℕ) (C : ℕ → ℕ) (ha : 2 ≤ a)
    (one : C 1 ≤ 1) (full : C a ≤ 1)
    (inside : ∀ d, 2 ≤ d → d < a → C d ≤ p^(rankExponent a d)) :
    ∑ d ∈ Icc 1 a, C d ≤ 2 + ∑ d ∈ Ico 2 a, p^(a*d*(a-d)/2) := by
  have hs : Icc 1 a = insert 1 (insert a (Ico 2 a)) := by ext x; simp; omega
  rw [hs, sum_insert (by simp; omega), sum_insert (by simp)]
  have hle : ∑ d ∈ Ico 2 a, C d ≤ ∑ d ∈ Ico 2 a, p^(a*d*(a-d)/2) :=
    sum_le_sum fun d hd => inside d (mem_Ico.mp hd).1 (mem_Ico.mp hd).2
  omega

end Erdos1160Certificate.Upper

-- Source module RankedInduction
namespace Erdos1160Certificate.Upper
open RankStrata

/-- A group of order p^a with Frattini quotient of dimension d has a
presentation on the same d generators through the full central tower. -/
theorem stratum_presentation (p d : ℕ) [Fact p.Prime] (hd : 0<d) (a : ℕ)
    (X : Type) [Group X] [Finite X] (hX : Nat.card X = p^a) (hr : InStratum p d X) :
    HasPresentation X d (rankStepExponent d a) := by
  induction a generalizing X with
  | zero =>
    have := quotient_rank_le hX hr
    omega
  | succ b ih =>
    have hle := quotient_rank_le hX hr
    by_cases eq : d=b+1
    · subst d
      obtain ⟨e⟩ := full_rank_model hX hr
      simpa [rankStepExponent] using presentation_equiv e.symm (elementary_presentation p (b+1))
    · have hdle : d ≤ b := by omega
      have hnb := strict_rank_nontrivial hX hr (by omega)
      obtain ⟨K,kn,hfr,hcen,hcard,hq⟩ := CentralKernel.inside_normal hX (frattini X) hnb
      let _ : K.Normal := kn
      have prev := ih (X ⧸ K) hq (quotient_in_stratum K hfr hr)
      have atLeast : 2 ≤ d*(d+1) := calc
        2 = 1*2 := rfl
        _ ≤ d*(d+1) := Nat.mul_le_mul hd (by omega)
      have pos : 0<rankStepExponent d b := by unfold rankStepExponent; omega
      have step := lift_presentation K hfr hcen hcard pos prev
      have ar : rankStepExponent d (b+1)=rankStepExponent d b+d := by
        unfold rankStepExponent
        rw [show b+1-d=(b-d)+1 by omega]
        simp only [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
      exact ar.symm ▸ step

end Erdos1160Certificate.Upper

-- Source module ProjectiveRank
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem projective_rank_step {p a d R : ℕ} (hp : p.Prime) (hd : d < a+1)
    (pres : ∀ G : FiniteGrp.{0}, Nat.card G = p^a →
      Nat.card (G ⧸ frattini G)=p^d → HasPresentation G d R) :
    (rankClasses p (a+1) d).ncard ≤ (rankClasses p a d).ncard * ((p^R-1)/(p-1)) := by
  classical
  let _ : Finite (rankClasses p a d) := (rankClasses_finite p a d).to_subtype
  let _ := Fintype.ofFinite (rankClasses p a d)
  let fibers (q : rankClasses p a d) := centralFrattiniOver (rankRep q) p
  calc
    _ ≤ (⋃ q, fibers q).ncard := Set.ncard_le_ncard (rank_classes_cover hp hd)
      (Set.finite_iUnion (fun q => centralFrattiniOver_finite (rankRep q) p))
    _ ≤ ∑ q, (fibers q).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : rankClasses p a d, (p^R-1)/(p-1) := Finset.sum_le_sum fun q _ =>
      central_projective_fiber hp (pres (rankRep q) (rankRep_spec q).1.1 (rankRep_spec q).1.2)
    _ = _ := by simp [← Nat.card_eq_fintype_card]


theorem projective_rank_step_explicit {p a d : ℕ} [hp : Fact p.Prime] (hd : 0<d) (hda : d ≤ a) :
    (rankClasses p (a+1) d).ncard ≤ (rankClasses p a d).ncard *
      ((p^(rankStepExponent d a)-1)/(p-1)) :=
  projective_rank_step hp.out (by omega) (fun G cg rg => stratum_presentation p d hd a G cg rg)

theorem projective_rank_two_81 : (rankClasses 3 4 2).ncard ≤ 363 := by
  have s := projective_rank_step_explicit (p:=3) (a:=3) (d:=2) (by decide) (by decide)
  have c := Cube.cube_rank_two (p:=3) (by decide)
  norm_num [rankStepExponent] at s
  omega

end Erdos1160Certificate.Upper

-- Source module FirstCentralPowers
namespace Erdos1160Certificate.Cube
open Upper OfficialCount
open scoped commutatorElement
variable {G : Type*} [Group G] {p d : ℕ} [Fact p.Prime]

/-- With a central prime kernel and odd p, at most one generator in a
generating tuple needs a nonzero p-th power. -/
theorem normalize_tuple (K : Subgroup G) [K.Normal] (ck : Nat.card K=p)
    (c : K ≤ Subgroup.center G) (odd : Odd p)
    (qp : ∀ z : G ⧸ K, z^p=1) (qc : ∀ a b : G ⧸ K, a*b=b*a)
    (x : Fin (d+1) → G) (surj : Function.Surjective (FreeGroup.lift x)) :
    ∃ y : Fin (d+1) → G, Function.Surjective (FreeGroup.lift y) ∧ ∀ i, i≠0 → y i^p=1 := by
  classical
  by_cases hzero : ∀ i, (x i)^p=1
  · exact ⟨x,surj,fun i _ => hzero i⟩
  push Not at hzero
  obtain ⟨j,hj⟩ := hzero
  let t := Equiv.swap (0:Fin (d+1)) j
  let f := x ∘ t
  have nz : (f 0)^p ≠ 1 := by simpa [f,t] using hj
  have hg : Subgroup.closure (Set.range f)=⊤ := by
    rw [Set.range_comp, t.range_eq_univ, Set.image_univ, ← FreeGroup.range_lift_eq_closure]
    exact MonoidHom.range_eq_top.mpr surj
  let pw := powerMap K odd c (fun z => by rw [← ck]; exact pow_card_eq_one') qp qc
  have ex (i) : ∃ n : ℤ, ((f 0)^p)^n = ((f i)^p)⁻¹ :=
    pow_eq_on_prime_subgroup ck (pw (f 0)).property (K.inv_mem (pw (f i)).property) nz
  choose step hs using ex
  let y (i) := if i=(0:Fin (d+1)) then f 0 else (f 0)^(step i)*f i
  have bg : y 0=f 0 := by simp [y]
  refine ⟨y,?_,?_⟩
  · apply MonoidHom.range_eq_top.mp
    rw [FreeGroup.range_lift_eq_closure]
    let L := Subgroup.closure (Set.range y)
    have hm (i) : y i ∈ L := Subgroup.subset_closure (Set.mem_range_self _)
    have h0 : f 0 ∈ L := bg ▸ hm 0
    apply top_unique
    rw [← hg]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    change f i ∈ L
    by_cases h : i=0
    · simpa only [h] using h0
    · have hmem := L.mul_mem (L.inv_mem (L.zpow_mem h0 (step i))) (hm i)
      simpa only [y, if_neg h, inv_mul_cancel_left] using hmem
  · intro i h
    have ht := congrArg Subtype.val (pw.map_mul ((f 0)^(step i)) (f i))
    rw [map_zpow] at ht
    change ((f 0)^(step i)*f i)^p = ((f 0)^p)^(step i)*(f i)^p at ht
    simpa only [y,if_neg h,hs i,inv_mul_cancel] using ht

/-- Any surjective tuple of d generators in an elementary quotient of
order p^d has the same relation kernel as the standard coordinates. -/
theorem tuple_ker_le {p d : ℕ} [Fact p.Prime] [Finite G]
    {K : Subgroup G} [K.Normal] (qp : ∀ z : G ⧸ K, z^p=1)
    (qc : ∀ a b : G ⧸ K, a*b=b*a) (qsize : Nat.card (G ⧸ K)=p^d)
    (y : Fin d → G) (sy : Function.Surjective (FreeGroup.lift y)) :
    (FreeGroup.lift y).ker ≤ ElementaryPresentation.relationsKernel p d := by
  let f := FreeGroup.lift y
  let q := QuotientGroup.mk' K
  let h := q.comp f
  let N := ElementaryPresentation.relationsKernel p d
  have le : N ≤ h.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨⟨i,j⟩,_⟩,rfl⟩
    change h (if i=j then _ else _) = 1
    split
    · rw [map_pow]; exact qp _
    · rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]; exact qc _ _
  let u := QuotientGroup.lift N h le
  have ss := (QuotientGroup.mk'_surjective K).comp sy
  have su : Function.Surjective u := fun v => by
    obtain ⟨w,hw⟩ := ss v
    exact ⟨QuotientGroup.mk w,hw⟩
  have card : Nat.card (ElementaryPresentation.Free d ⧸ N)=Nat.card (G ⧸ K) := by
    rw [qsize,show N=(ElementaryPresentation.eval p d).ker from ElementaryPresentation.kernel p d,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (ElementaryPresentation.eval_surjective p d)).toEquiv]
    change Nat.card (Fin d → ZMod p) = _
    simp
  have : Finite (ElementaryPresentation.Free d ⧸ N) := Nat.finite_of_card_ne_zero (card ▸ Nat.card_pos.ne')
  let _ := Fintype.ofFinite (ElementaryPresentation.Free d ⧸ N)
  let _ := Fintype.ofFinite (G ⧸ K)
  have inj := (Finite.injective_iff_surjective_of_equiv (f:=u) (Fintype.equivOfCardEq
    (by simpa only [← Nat.card_eq_fintype_card] using card))).mpr su
  intro w hw
  apply (QuotientGroup.eq_one_iff (N:=N) _).mp
  apply inj
  change h w=u 1
  rw [map_one]
  change q (f w)=1
  rw [show f w=1 from hw,map_one]

end Erdos1160Certificate.Cube

-- Source module FirstCentralCount
namespace Erdos1160Certificate.Cube
open Upper OfficialCount
open scoped commutatorElement

/-- Record just the strict upper-triangle entries, as a triangle one size smaller. -/
private def pack {d : ℕ} (i j : Fin (d+1)) (h : i<j) : TriSlot d :=
  ⟨(⟨i.val,by omega⟩,⟨j.val-1,by omega⟩),by change i.val≤j.val-1; omega⟩

private theorem cyclic_image {G : Type*} [Group G] [Finite G] (K : Subgroup G)
    {p : ℕ} [Fact p.Prime] (ck : Nat.card K=p) (z : G) (zm : z∈K)
    (oz : orderOf z=p) (x : G) (xm : x∈K) :
    ∃ a : C p, cyclicIncl z oz a=x := by
  classical
  let c (k : C p) : K := ⟨cyclicIncl z oz k,K.pow_mem zm _⟩
  have inj : Function.Injective c := fun a b e => cyclicIncl_inj z oz (congrArg Subtype.val e)
  have card : Nat.card (C p)=Nat.card K := by
    rw [ck]; change Nat.card (ZMod p)=p; exact Nat.card_zmod p
  let _ := Fintype.ofFinite K
  let e : C p ≃ K := Fintype.equivOfCardEq (by simpa only [←Nat.card_eq_fintype_card] using card)
  obtain ⟨a,ha⟩ := (Finite.injective_iff_surjective_of_equiv e).mp inj ⟨x,xm⟩
  exact ⟨a,congrArg Subtype.val ha⟩

structure Layer (p d : ℕ) [Fact p.Prime] (tag : Bool × (TriSlot d → C p)) where
  grp : FiniteGrp.{0}
  y : Fin (d+1) → grp
  z : grp
  ord : orderOf z=p
  cen : z∈Subgroup.center grp
  gen : Function.Surjective (FreeGroup.lift y)
  ker_le : (FreeGroup.lift y).ker ≤ ElementaryPresentation.relationsKernel p (d+1)
  powers : ∀ i, (y i)^p=if i=0 ∧ tag.1=true then z else 1
  comm : ∀ i j (h : i<j), cyclicIncl z ord (tag.2 (pack i j h))=⁅y i,y j⁆

private theorem layer_equiv {p d : ℕ} [Fact p.Prime] {tag : Bool × (TriSlot d → C p)}
    (A B : Layer p d tag) : Nonempty (A.grp ≃* B.grp) := by
  apply CentralDefect.same_defects _ _ A.gen B.gen
    (cyclicIncl _ A.ord) (cyclicIncl _ B.ord) (cyclicIncl_inj _ _) (cyclicIncl_inj _ _)
    (fun c => (Subgroup.center A.grp).pow_mem A.cen c.toAdd.val)
    (fun c => (Subgroup.center B.grp).pow_mem B.cen c.toAdd.val)
    (Set.range (ElementaryPresentation.relation p (d+1))) A.ker_le B.ker_le
  rintro _ ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
  change i≤j at hij
  by_cases h : i=j
  · subst j
    by_cases ht : i=0 ∧ tag.1=true
    · refine ⟨Multiplicative.ofAdd 1,?_,?_⟩ <;>
        simp [ElementaryPresentation.relation,cyclicIncl, ZMod.val_one'' (Fact.out : p.Prime).ne_one,A.powers,B.powers,ht]
    · refine ⟨1,?_,?_⟩ <;> simp [ElementaryPresentation.relation,A.powers,B.powers,ht]
  · have lt : i<j := by omega
    exact ⟨tag.2 (pack i j lt),by simpa [ElementaryPresentation.relation,h,map_commutatorElement] using A.comm i j lt,
      by simpa [ElementaryPresentation.relation,h,map_commutatorElement] using B.comm i j lt⟩

theorem layer_exists {p d : ℕ} [Fact p.Prime] (odd : Odd p) (X : FiniteGrp.{0})
    (cx : Nat.card X=p^(d+2)) (rq : Nat.card (X ⧸ frattini X)=p^(d+1)) :
    ∃ tag, ∃ A : Layer p d tag, A.grp = X := by
  classical
  let K := frattini X
  have decomp := K.card_eq_card_quotient_mul_card_subgroup
  have ck : Nat.card K=p := by
    apply Nat.mul_left_cancel (pow_pos (n:=d+1) (Fact.out : p.Prime).pos)
    rw [← rq,← decomp,cx, pow_succ p (d+1),rq]
  have K_ne : K≠⊥ := by
    intro he
    exact (Fact.out : p.Prime).ne_one (by simpa only [he,Subgroup.card_bot] using ck.symm)
  obtain ⟨S,_,sl,cs,ss,_⟩ := CentralKernel.inside_normal (a:=d+1) cx K K_ne
  have sk := Subgroup.eq_of_le_of_card_ge sl (ss ▸ ck.le)
  have cen : K ≤ Subgroup.center X := sk ▸ cs
  have pg : IsPGroup p X := IsPGroup.of_card cx
  obtain ⟨qp,qc⟩ := FrattiniGenerators.elementary_quotient pg
  obtain ⟨r,⟨e⟩,cr,_⟩ := FrattiniLinear.frattini_structure pg
  have eqr : r=d+1 := Nat.pow_right_injective (Fact.out : p.Prime).two_le (cr.symm.trans rq)
  subst r
  let π := e.toMonoidHom.comp (QuotientGroup.mk' K)
  have kπ : π.ker=K := by
    ext x
    change e (QuotientGroup.mk x)=1 ↔ _
    exact (map_eq_one_iff e e.injective).trans (QuotientGroup.eq_one_iff x)
  obtain ⟨x,hx,_⟩ := RankLift.lift_free_surjection_of_epi π
    (e.surjective.comp (QuotientGroup.mk'_surjective K)) (kπ ▸ le_rfl)
    (ElementaryPresentation.eval p (d+1)) (ElementaryPresentation.eval_surjective p (d+1))
  obtain ⟨y,hy,hrest⟩ := normalize_tuple K ck cen odd qp qc x hx
  have ex : ∃ z : X, z∈K ∧ z≠1 ∧ ((y 0)^p=1 ∨ (y 0)^p=z) := by
    by_cases h : (y 0)^p=1
    · have := K.nontrivial_iff_ne_bot.mpr K_ne
      obtain ⟨z,hz⟩ := exists_ne (1:K)
      exact ⟨z.val,z.property,fun he => hz (Subtype.ext he),Or.inl h⟩
    · have hm := (QuotientGroup.eq_one_iff (N:=K) _).mp
        ((QuotientGroup.mk_pow K (y 0) p).trans (qp _))
      exact ⟨(y 0)^p,hm,h,Or.inr rfl⟩
  obtain ⟨z,zm,zn,hz⟩ := ex
  have order : orderOf z=p := by
    have hd := orderOf_dvd_natCard (⟨z,zm⟩ : K)
    rw [← Subgroup.orderOf_coe (⟨z,zm⟩ : K),ck] at hd
    exact ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left (fun h => zn (orderOf_eq_one_iff.mp h))
  have comm_mem (i j : Fin (d+1)) : ⁅y i,y j⁆ ∈ K := by
    apply (QuotientGroup.eq_one_iff (N:=K) _).mp
    change QuotientGroup.mk' K ⁅y i,y j⁆=1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact qc _ _
  let c (t : TriSlot d) := (cyclic_image K ck z zm order _ (comm_mem t.val.1.castSucc t.val.2.succ)).choose
  let tag := (decide ((y 0)^p≠1),c)
  refine ⟨tag,⟨X,y,z,order,cen zm,hy,tuple_ker_le qp qc rq y hy,?_,?_⟩,rfl⟩
  · intro i
    by_cases hi : i=0
    · subst i; rcases hz with hz|hz <;> simp [tag,hz,zn]
    · simp [hi,hrest i hi]
  · intro i j h
    have lo : (pack i j h).val.1.castSucc = i := by apply Fin.ext; rfl
    have hi : (pack i j h).val.2.succ = j := by apply Fin.ext; change j.val-1+1=j.val; omega
    have eq := (cyclic_image K ck z zm order _ (comm_mem (pack i j h).val.1.castSucc (pack i j h).val.2.succ)).choose_spec
    exact eq.trans (by rw [lo,hi])

theorem first_central_count {p : ℕ} [Fact p.Prime] (odd : Odd p) (d : ℕ) :
    (rankClasses p (d+2) (d+1)).ncard ≤ 2*p^(d*(d+1)/2) := by
  classical
  let T := Bool × (TriSlot d → C p)
  let decode (t : T) : IsoClass := if h : Nonempty (Layer p d t) then classOf h.some.grp
    else classOf (FiniteGrp.of Unit)
  have inc : rankClasses p (d+2) (d+1) ⊆ decode '' Set.univ := by
    rintro _ ⟨X,⟨cx,rq⟩,rfl⟩
    obtain ⟨t,A,rfl⟩ := layer_exists odd X cx rq
    let h : Nonempty (Layer p d t) := ⟨A⟩
    refine ⟨t,Set.mem_univ _,?_⟩
    simp only [decode,dif_pos h]
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv (layer_equiv h.some A).some)
  refine (Set.ncard_le_ncard inc (Set.finite_univ.image _)).trans
    ((Set.ncard_image_le (s:=Set.univ) (f:=decode)).trans ?_)
  change (Set.univ : Set (Bool × (TriSlot d → C p))).ncard ≤ _
  have hc : Nat.card (C p)=p := Nat.card_zmod p
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  have ht : Nat.card (TriSlot d) = d*(d+1)/2 := by rw [Nat.card_eq_fintype_card,card_triSlot]
  simp only [Set.ncard_univ, Nat.card_prod, Nat.card_fun, hc, hb, ht, le_refl]

end Erdos1160Certificate.Cube

-- Source module SquareRecovery
namespace Erdos1160Certificate.SquareRecovery

/-- Vectors over F₂, represented by their coordinate functions. -/
abbrev Vec (n : Nat) := Fin n → Bool

def plus {n : Nat} (x y : Vec n) : Vec n := fun t => x t ^^ y t

def basis {d : Nat} (i : Fin d) : Vec d := fun u => decide (u = i)

def xorSum {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | a :: as => f a ^^ xorSum f as

private theorem shuffle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem sum_plus {α : Type} (xs : List α) (f g : α → Bool) :
    xorSum (fun a => f a ^^ g a) xs = (xorSum f xs ^^ xorSum g xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [xorSum, ih] using (shuffle (f x) (g x) (xorSum f xs) (xorSum g xs))

private theorem sum_if_eq {α : Type} [DecidableEq α] (xs : List α)
    (x : α) (f : α → Bool) (h : xs.Nodup) :
    xorSum (fun u => if u = x then f u else false) xs =
      if x ∈ xs then f x else false := by
  induction xs with
  | nil => simp [xorSum]
  | cons a xs ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp h
    by_cases he : a = x
    · subst a
      simp only [xorSum, ih hs, if_neg ha, Bool.xor_false, List.mem_cons, true_or, if_true]
    · simp only [xorSum, ih hs, if_neg he, Bool.false_xor, List.mem_cons, Ne.symm he, false_or]

def gate (b v : Bool) : Bool := if b then v else false

def pairing {d r : Nat} (c : Fin d → Fin d → Vec r) (x y : Vec d) : Vec r :=
  fun s => xorSum (fun i => gate (x i)
    (xorSum (fun j => gate (y j) (if i ≤ j then c i j s else false))
      (List.finRange d))) (List.finRange d)

theorem pairing_basis {d r : Nat} (c : Fin d → Fin d → Vec r) (i j : Fin d) :
    pairing c (basis i) (basis j) = (fun s => if i ≤ j then c i j s else false) := by
  funext s
  simp only [pairing, gate, basis, decide_eq_true_eq]
  rw [sum_if_eq _ _ _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, if_true]
  rw [sum_if_eq _ _ _ (List.nodup_finRange _)]
  simp

private theorem gate_left (a b v : Bool) :
    gate (a ^^ b) v = (gate a v ^^ gate b v) := by
  cases a <;> cases b <;> cases v <;> decide

private theorem gate_right (a v w : Bool) :
    gate a (v ^^ w) = (gate a v ^^ gate a w) := by
  cases a <;> cases v <;> cases w <;> decide

theorem pairing_left {d r : Nat} (c : Fin d → Fin d → Vec r) (x y z : Vec d) :
    pairing c (plus x y) z = plus (pairing c x z) (pairing c y z) := by
  funext s
  simp only [pairing, plus, gate_left, sum_plus]

theorem pairing_right {d r : Nat} (c : Fin d → Fin d → Vec r) (x y z : Vec d) :
    pairing c x (plus y z) = plus (pairing c x y) (pairing c x z) := by
  funext s
  simp only [pairing, plus, gate_left, sum_plus, gate_right]

/-- The central coordinate of the square of any lift of x. -/
def squareMap {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) : Vec r :=
  pairing c x x

def mul {d r : Nat} (c : Fin d → Fin d → Vec r)
    (g h : Vec d × Vec r) : Vec d × Vec r :=
  (plus g.1 h.1, plus (plus g.2 h.2) (pairing c g.1 h.1))

theorem lift_square {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) (w : Vec r) :
    mul c (x,w) (x,w) = (fun _ => false, squareMap c x) := by
  apply Prod.ext
  · funext s; simp [mul, plus]
  · funext s; simp [mul, plus, squareMap]

theorem diagonal {d r : Nat} (c : Fin d → Fin d → Vec r) (i : Fin d) :
    squareMap c (basis i) = c i i := by
  funext s
  simp [squareMap, pairing_basis]

theorem offDiagonal {d r : Nat} (c : Fin d → Fin d → Vec r)
    (i j : Fin d) (h : i < j) :
    plus (plus (squareMap c (plus (basis i) (basis j))) (squareMap c (basis i)))
      (squareMap c (basis j)) = c i j := by
  funext s
  have hij : i ≤ j := Fin.le_of_lt h
  have hji : ¬j ≤ i := by omega
  simp only [squareMap, pairing_left, pairing_right, pairing_basis, plus,
    Fin.le_refl, hij, hji, if_true, if_false]
  cases c i i s <;> cases c i j s <;> cases c j j s <;> rfl

/-- Equality of square maps determines every used coefficient. -/
theorem coefficients_of_square {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : squareMap c = squareMap c') {i j : Fin d} (hij : i ≤ j) :
    c i j = c' i j := by
  by_cases he : i = j
  · subst j
    rw [← diagonal c i, ← diagonal c' i, h]
  · have lt : i < j := by omega
    rw [← offDiagonal c i j lt, ← offDiagonal c' i j lt, h]

end Erdos1160Certificate.SquareRecovery

-- Source module NormalizedOrbit
namespace Erdos1160Certificate.SquareRecovery

def zeroVec (r : Nat) : Vec r := fun _ => false

def Additive {r s : Nat} (B : Vec r → Vec s) : Prop :=
  ∀ x y, B (plus x y) = plus (B x) (B y)

theorem zero_of_additive {r s : Nat} {B : Vec r → Vec s} (h : Additive B) :
    B (zeroVec r) = zeroVec s := by
  have hx := h (zeroVec r) (zeroVec r)
  change B (zeroVec r) = _ at hx
  funext i
  simpa [plus, zeroVec] using congrFun hx i

/-- Keep the specified coordinates. -/
def mask {r : Nat} (xs : List (Fin r)) (x : Vec r) : Vec r :=
  fun i => if i ∈ xs then x i else false

theorem mask_cons {r : Nat} {xs : List (Fin r)} {i : Fin r}
    (h : i ∉ xs) (x : Vec r) : mask (i::xs) x =
      plus (if x i then basis i else zeroVec r) (mask xs x) := by
  funext j
  by_cases e : j = i
  · subst j
    cases hx : x i <;> simp [mask, plus, basis, zeroVec, hx, h]
  · cases x i <;> simp [mask, plus, basis, zeroVec, e]

theorem additive_eq_of_basis {r s : Nat} {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h : ∀ i, B (basis i) = B' (basis i)) : B = B' := by
  have agree (xs : List (Fin r)) (hx : xs.Nodup) (x : Vec r) :
      B (mask xs x) = B' (mask xs x) := by
    induction xs with
    | nil =>
      change B (zeroVec r) = B' (zeroVec r)
      rw [zero_of_additive hb, zero_of_additive hb']
    | cons i xs ih =>
      obtain ⟨hi, ht⟩ := List.nodup_cons.mp hx
      rw [mask_cons hi, hb, hb', ih ht]
      cases x i <;> simp [h, zero_of_additive hb, zero_of_additive hb']
  funext x
  have hm : mask (List.finRange r) x = x := by
    funext i; simp [mask]
  simpa only [hm] using agree (List.finRange r) (List.nodup_finRange r) x

/-- Probe a square map on the diagonal, or polarize it off the diagonal. -/
def probe {d r : Nat} (q : Vec d → Vec r) (i j : Fin d) : Vec r :=
  if i = j then q (basis i)
  else plus (plus (q (plus (basis i) (basis j))) (q (basis i))) (q (basis j))

theorem probe_square {d r : Nat} (c : Fin d → Fin d → Vec r) {i j : Fin d} (h : i ≤ j) :
    probe (squareMap c) i j = c i j := by
  by_cases e : i = j
  · subst j; simpa [probe] using diagonal c i
  · simpa [probe, e] using offDiagonal c i j (by omega)

theorem probe_comp {d r s : Nat} (q : Vec d → Vec r) {B : Vec r → Vec s}
    (h : Additive B) (i j : Fin d) : probe (B ∘ q) i j = B (probe q i j) := by
  by_cases e : i = j
  · simp [probe, e]
  · simp only [probe, if_neg e, Function.comp_apply]
    rw [h, h]

/-- The chosen slots have the fixed, ordered standard-basis coefficients. -/
def Normalized {d r : Nat} (slot : Fin r → Fin d × Fin d)
    (c : Fin d → Fin d → Vec r) : Prop :=
  ∀ z, c (slot z).1 (slot z).2 = basis z

/-- Both maps go FROM their normalized square data TO the same representative.
The common quotient change A identifies the two transported square maps.
No invertibility assumption on A is needed for this uniqueness lemma. -/
theorem target_change_unique {d r e s : Nat}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    {c c' : Fin d → Fin d → Vec r}
    (hc : Normalized slot c) (hc' : Normalized slot c')
    (A : Vec d → Vec e) (q : Vec e → Vec s) {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h1 : ∀ x, B (squareMap c x) = q (A x))
    (h2 : ∀ x, B' (squareMap c' x) = q (A x)) : B = B' := by
  have heq : B ∘ squareMap c = B' ∘ squareMap c' :=
    funext fun x => (h1 x).trans (h2 x).symm
  apply additive_eq_of_basis hb hb'
  intro z
  have h := congrArg (fun u => probe u (slot z).1 (slot z).2) heq
  simpa only [probe_comp _ hb, probe_comp _ hb', probe_square _ (hs z), hc z, hc' z] using h

/-- Injectivity of either common target change yields equality of all entries
on and above the diagonal. Lower-triangle entries are unused by the form. -/
theorem normalized_coefficients_unique {d r e s : Nat}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    {c c' : Fin d → Fin d → Vec r}
    (hc : Normalized slot c) (hc' : Normalized slot c')
    (A : Vec d → Vec e) (q : Vec e → Vec s) {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h1 : ∀ x, B (squareMap c x) = q (A x))
    (h2 : ∀ x, B' (squareMap c' x) = q (A x))
    (inj : ∀ x y, B x = B y → x = y) (i j : Fin d) (hij : i ≤ j) :
    c i j = c' i j := by
  have eqB := target_change_unique hs hc hc' A q hb hb' h1 h2
  subst B'
  apply coefficients_of_square _ hij
  exact funext fun x => inj _ _ ((h1 x).trans (h2 x).symm)

end Erdos1160Certificate.SquareRecovery

-- Source module BinaryGroup
namespace Erdos1160

/-- A bilinear map between binary vector spaces in bit-vector coordinates. -/
structure BinaryForm (d r : Nat) where
  eval : BitVec d → BitVec d → BitVec r
  left_add : ∀ x y z, eval (x ^^^ y) z = eval x z ^^^ eval y z
  right_add : ∀ x y z, eval x (y ^^^ z) = eval x y ^^^ eval x z

namespace BinaryForm
variable {d r : Nat} (B : BinaryForm d r)
abbrev Carrier (d r : Nat) := BitVec d × BitVec r

@[simp] theorem left_zero (z : BitVec d) : B.eval (0#d) z = 0 := by
  simpa using B.left_add 0 0 z
@[simp] theorem right_zero (x : BitVec d) : B.eval x (0#d) = 0 := by
  simpa using B.right_add x 0 0

def mul (a b : Carrier d r) : Carrier d r :=
  (a.1 ^^^ b.1, (a.2 ^^^ b.2) ^^^ B.eval a.1 b.1)

def inv (a : Carrier d r) : Carrier d r := (a.1, a.2 ^^^ B.eval a.1 a.1)

theorem mul_assoc (a b c : Carrier d r) :
    B.mul (B.mul a b) c = B.mul a (B.mul b c) := by
  apply Prod.ext
  · exact BitVec.xor_assoc _ _ _
  · simp only [mul, B.left_add, B.right_add]
    ac_rfl

@[simp] theorem one_mul (a : Carrier d r) : B.mul (0,0) a = a := by
  simp [mul]
@[simp] theorem mul_one (a : Carrier d r) : B.mul a (0,0) = a := by
  simp [mul]
@[simp] theorem inv_mul (a : Carrier d r) : B.mul (B.inv a) a = (0,0) := by
  apply Prod.ext
  · exact BitVec.xor_self
  · change ((a.2 ^^^ B.eval a.1 a.1) ^^^ a.2) ^^^ B.eval a.1 a.1 = 0
    calc
      _ = (a.2 ^^^ a.2) ^^^ (B.eval a.1 a.1 ^^^ B.eval a.1 a.1) := by ac_rfl
      _ = 0 := by simp
@[simp] theorem mul_inv (a : Carrier d r) : B.mul a (B.inv a) = (0,0) := by
  simp [inv,mul,← BitVec.xor_assoc]
theorem square (a : Carrier d r) : B.mul a a = (0,B.eval a.1 a.1) := by
  simp [mul]
theorem central (w : BitVec r) (a : Carrier d r) :
    B.mul (0,w) a = B.mul a (0,w) := by simp [mul,BitVec.xor_comm]

/-- Closure of the identity under right multiplication by a square. -/
inductive SquareProduct : Carrier d r → Prop
  | one : SquareProduct (0,0)
  | step {x} (hx : SquareProduct x) (y : Carrier d r) :
      SquareProduct (B.mul x (B.mul y y))

theorem squareProduct_fst {x : Carrier d r} (hx : B.SquareProduct x) : x.1 = 0 := by
  induction hx with
  | one => rfl
  | step hx y ih => simp [mul,ih]

/-- Every multiplicative identity-preserving map transports products of squares. -/
theorem map_squareProduct {d' r' : Nat} (C : BinaryForm d' r')
    (f : Carrier d r → Carrier d' r') (hf1 : f (0,0) = (0,0))
    (hfm : ∀ a b, f (B.mul a b) = C.mul (f a) (f b))
    {x : Carrier d r} (hx : B.SquareProduct x) : C.SquareProduct (f x) := by
  induction hx with
  | one => rw [hf1]; exact .one
  | step hx y ih => rw [hfm,hfm]; exact .step ih (f y)

end BinaryForm
end Erdos1160

-- Source module BinaryIso
namespace Erdos1160.BinaryForm
variable {d r e s : Nat} {B : BinaryForm d r} {C : BinaryForm e s}

structure ProductMap (B : BinaryForm d r) (C : BinaryForm e s) where
  toFun : Carrier d r → Carrier e s
  one : toFun (0,0) = (0,0)
  mul : ∀ a b, toFun (B.mul a b) = C.mul (toFun a) (toFun b)

namespace ProductMap
variable (f : ProductMap B C)
def base (x : BitVec d) : BitVec e := (f.toFun (x,0)).1
def fiber (w : BitVec r) : BitVec s := (f.toFun (0,w)).2

theorem on_fiber (h : ∀ w, B.SquareProduct (0,w)) (w : BitVec r) :
    f.toFun (0,w) = (0,f.fiber w) := by
  apply Prod.ext
  · exact C.squareProduct_fst (B.map_squareProduct C f.toFun f.one f.mul (h w))
  · rfl

theorem first_coord (h : ∀ w, B.SquareProduct (0,w)) (x : BitVec d) (w : BitVec r) :
    (f.toFun (x,w)).1 = f.base x := by
  have split : B.mul (x,0) (0,w) = (x,w) := by simp [BinaryForm.mul]
  rw [← split,f.mul,f.on_fiber h]
  simp [BinaryForm.mul,base]

theorem base_add (h : ∀ w, B.SquareProduct (0,w)) (x y : BitVec d) :
    f.base (x ^^^ y) = f.base x ^^^ f.base y := by
  have eq := congrArg Prod.fst (f.mul (x,0) (y,0))
  simpa only [BinaryForm.mul, BitVec.zero_xor, f.first_coord h] using eq

theorem fiber_add (h : ∀ w, B.SquareProduct (0,w)) (u v : BitVec r) :
    f.fiber (u ^^^ v) = f.fiber u ^^^ f.fiber v := by
  have eq := congrArg Prod.snd (f.mul (0,u) (0,v))
  rw [f.on_fiber h u, f.on_fiber h v] at eq
  simpa [BinaryForm.mul,fiber] using eq

theorem square_relation (x : BitVec d) :
    f.fiber (B.eval x x) = C.eval (f.base x) (f.base x) := by
  have eq := congrArg Prod.snd (f.mul (x,0) (x,0))
  simpa only [B.square,C.square,base,fiber] using eq

theorem base_leftInverse (g : ProductMap C B)
    (hg : ∀ w, C.SquareProduct (0,w)) (hi : ∀ z, g.toFun (f.toFun z) = z)
    (x : BitVec d) : g.base (f.base x) = x := by
  have eq := congrArg Prod.fst (hi (x,0))
  exact (g.first_coord hg (f.toFun (x,0)).1 (f.toFun (x,0)).2).symm.trans eq

theorem fiber_leftInverse (g : ProductMap C B)
    (hb : ∀ w, B.SquareProduct (0,w)) (hi : ∀ z, g.toFun (f.toFun z) = z)
    (w : BitVec r) : g.fiber (f.fiber w) = w := by
  have eq := congrArg Prod.snd (hi (0,w))
  rw [f.on_fiber hb] at eq
  exact eq

end ProductMap
end Erdos1160.BinaryForm

-- Source module TriangularForm
namespace Erdos1160Certificate.TriangularForm

open Erdos1160 SquareRecovery

def unpack {n : Nat} (w : BitVec n) : Vec n := fun i => w.getLsbD i.val

def pack {n : Nat} (v : Vec n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn v)).cast List.length_ofFn

@[simp] theorem unpack_pack {n : Nat} (v : Vec n) : unpack (pack v) = v := by
  funext i
  have hi : i.val < (List.ofFn v).length := by simp
  simp only [unpack, pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]

@[simp] theorem pack_unpack {n : Nat} (w : BitVec n) : pack (unpack w) = w := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  exact congrFun (unpack_pack (unpack w)) ⟨i,hi⟩

@[simp] theorem unpack_xor {n : Nat} (x y : BitVec n) :
    unpack (x ^^^ y) = plus (unpack x) (unpack y) := by
  funext i; simp [unpack, plus]

@[simp] theorem pack_plus {n : Nat} (v w : Vec n) :
    pack (plus v w) = pack v ^^^ pack w := by
  rw [← pack_unpack (pack v ^^^ pack w)]
  simp only [unpack_xor, unpack_pack]

/-- The coefficient construction realizes the bilinear form used in the
twisted group product, with the triangular convention on i and j. -/
def form {d r : Nat} (c : Fin d → Fin d → Vec r) : BinaryForm d r where
  eval x y := pack (pairing c (unpack x) (unpack y))
  left_add x y z := by simp [pairing_left]
  right_add x y z := by simp [pairing_right]

theorem square_eval {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) :
    (form c).eval (pack x) (pack x) = pack (squareMap c x) := by
  simp [form, squareMap]

theorem recover_coefficient {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : ∀ x : BitVec d, (form c).eval x x = (form c').eval x x)
    {i j : Fin d} (hij : i ≤ j) : c i j = c' i j := by
  apply coefficients_of_square _ hij
  funext x
  have e := congrArg unpack (h (pack x))
  simpa only [square_eval, unpack_pack] using e

theorem recover_from_group_squares {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : ∀ x : BitVec d,
      (form c).mul (x,0) (x,0) = (form c').mul (x,0) (x,0))
    {i j : Fin d} (hij : i ≤ j) : c i j = c' i j := by
  apply recover_coefficient _ hij
  intro x
  simpa only [BinaryForm.square] using congrArg Prod.snd (h x)

end Erdos1160Certificate.TriangularForm

-- Source module BasisTag
namespace Erdos1160Certificate.BasisTag

open SquareRecovery TriangularForm

private theorem posWidth {d e : Nat} (k : Fin (d*e)) : 0 < e := by
  cases e with
  | zero => simpa using k.isLt
  | succ n => omega

def row {d e : Nat} (k : Fin (d*e)) : Fin d :=
  ⟨k.val/e, (Nat.div_lt_iff_lt_mul (posWidth k)).mpr k.isLt⟩

def col {d e : Nat} (k : Fin (d*e)) : Fin e :=
  ⟨k.val%e, Nat.mod_lt _ (posWidth k)⟩

def cell {d e : Nat} (i : Fin d) (j : Fin e) : Fin (d*e) :=
  ⟨i.val*e + j.val, calc
    i.val*e + j.val < i.val*e + e := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*e := (Nat.succ_mul _ _).symm
    _ ≤ d*e := Nat.mul_le_mul_right _ i.isLt⟩

@[simp] theorem row_cell {d e : Nat} (i : Fin d) (j : Fin e) :
    row (cell i j) = i := by
  apply Fin.ext
  change (i.val*e+j.val)/e = i.val
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt, Nat.add_zero]

@[simp] theorem col_cell {d e : Nat} (i : Fin d) (j : Fin e) :
    col (cell i j) = j := Fin.ext (Nat.mul_add_mod_of_lt j.isLt)

/-- One stored bit for each coordinate of each basis image. -/
def tag {d e : Nat} (f : Vec d → Vec e) : BitVec (d*e) :=
  pack (fun k => f (basis (row k)) (col k))

@[simp] theorem decode_cell {d e : Nat} (f : Vec d → Vec e) (i : Fin d) (j : Fin e) :
    unpack (tag f) (cell i j) = f (basis i) j := by
  simp [tag]

theorem basis_images_of_tag {d e : Nat} {f g : Vec d → Vec e}
    (h : tag f = tag g) (i : Fin d) : f (basis i) = g (basis i) := by
  funext j
  simpa only [decode_cell] using congrArg (fun w => unpack w (cell i j)) h

theorem additive_tag_injective {d e : Nat} {f g : Vec d → Vec e}
    (hf : Additive f) (hg : Additive g) (h : tag f = tag g) : f = g :=
  additive_eq_of_basis hf hg (basis_images_of_tag h)

/-- The bit-vector version consumes the quotient-change function directly. -/
def wordTag {d e : Nat} (f : BitVec d → BitVec e) : BitVec (d*e) :=
  tag (fun x => unpack (f (pack x)))

theorem word_basis_of_tag {d e : Nat} {f g : BitVec d → BitVec e}
    (h : wordTag f = wordTag g) (i : Fin d) :
    f (pack (basis i)) = g (pack (basis i)) := by
  have hi := basis_images_of_tag (f:=fun x => unpack (f (pack x)))
    (g:=fun x => unpack (g (pack x))) h i
  simpa only [pack_unpack] using congrArg pack hi

theorem word_tag_injective {d e : Nat} {f g : BitVec d → BitVec e}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y) (h : wordTag f = wordTag g) : f = g := by
  have eq := additive_tag_injective
    (f:=fun x => unpack (f (pack x))) (g:=fun x => unpack (g (pack x)))
    (fun x y => by simp [hf]) (fun x y => by simp [hg]) h
  funext w
  have out := congrArg pack (congrFun eq (unpack w))
  simpa only [pack_unpack] using out

end Erdos1160Certificate.BasisTag

-- Source module SquareSubgroup
namespace Erdos1160.BinaryForm
variable {d r : Nat} (B : BinaryForm d r)

/-- The additive span of all values of the quadratic square map. -/
inductive SquareSpan : BitVec r → Prop
  | zero : SquareSpan 0
  | addValue {w} (hw : SquareSpan w) (x : BitVec d) :
      SquareSpan (w ^^^ B.eval x x)

theorem span_iff_product (w : BitVec r) : B.SquareSpan w ↔ B.SquareProduct (0,w) := by
  constructor
  · intro h
    induction h with
    | zero => exact .one
    | addValue hw x ih =>
      simpa [B.square,BinaryForm.mul] using SquareProduct.step ih (x,0)
  · intro h
    have gen : ∀ z, B.SquareProduct z → B.SquareSpan z.2 := by
      intro z hz
      induction hz with
      | one => exact .zero
      | step hx y ih =>
        rw [B.square]
        simpa [BinaryForm.mul] using SquareSpan.addValue ih y.1
    exact gen _ h

theorem span_add {x y} (hx : B.SquareSpan x) (hy : B.SquareSpan y) :
    B.SquareSpan (x ^^^ y) := by
  induction hy with
  | zero => simpa using hx
  | addValue h z ih => simpa only [BitVec.xor_assoc] using SquareSpan.addValue ih z

theorem span_value (x : BitVec d) : B.SquareSpan (B.eval x x) := by
  simpa using SquareSpan.addValue (B:=B) .zero x

theorem span_polarization (x y : BitVec d) :
    B.SquareSpan ((B.eval (x ^^^ y) (x ^^^ y) ^^^ B.eval x x) ^^^ B.eval y y) :=
  B.span_add (B.span_add (B.span_value _) (B.span_value _)) (B.span_value _)

theorem product_iff_zero_first (hspan : ∀ w, B.SquareSpan w) (z : Carrier d r) :
    B.SquareProduct z ↔ z.1=0 := by
  constructor
  · exact B.squareProduct_fst
  · obtain ⟨x,w⟩ := z
    intro h
    change x=0 at h
    subst x
    exact (B.span_iff_product w).mp (hspan w)

def prefixValue (w : BitVec r) : Nat → BitVec r
  | 0 => 0
  | k+1 => if w.getLsbD k then prefixValue w k ^^^ BitVec.twoPow r k else prefixValue w k

private theorem prefix_bit (w : BitVec r) (k j : Nat) (hk : k ≤ r) :
    (prefixValue w k).getLsbD j = (if j<k then w.getLsbD j else false) := by
  induction k with
  | zero => simp [prefixValue]
  | succ k ih =>
    have h := ih (by omega)
    have hkr : k<r := by omega
    by_cases eq : k=j
    · subst j
      have h0 : (prefixValue w k).getLsbD k = false := by simpa only [Nat.lt_irrefl, if_false] using h
      rw [prefixValue]
      cases hb : w.getLsbD k <;> simp only [Bool.false_eq_true, if_false, if_true,
        BitVec.getLsbD_xor, BitVec.getLsbD_twoPow, h0, hkr, decide_true, Bool.and_self,
        Bool.false_xor, Nat.lt_succ_self]
    · have hlt : (j<k+1) = (j<k) := propext (by omega)
      cases hb : w.getLsbD k <;> simp [prefixValue,h,hb,eq,hlt,BitVec.getLsbD_twoPow]

theorem span_all_of_basis (h : ∀ j : Fin r, B.SquareSpan (BitVec.twoPow r j.val))
    (w : BitVec r) : B.SquareSpan w := by
  have inside (k : Nat) (hk : k ≤ r) : B.SquareSpan (prefixValue w k) := by
    induction k with
    | zero => exact .zero
    | succ k ih =>
      simp only [prefixValue]
      split
      · exact B.span_add (ih (by omega)) (h ⟨k,by omega⟩)
      · exact ih (by omega)
  have he : prefixValue w r = w := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simpa [hj] using prefix_bit w r j (Nat.le_refl r)
  exact he ▸ inside r (Nat.le_refl r)

end Erdos1160.BinaryForm

-- Source module NormalizedSquares
namespace Erdos1160Certificate.TriangularForm
open Erdos1160 SquareRecovery

theorem pack_basis {r} (j : Fin r) : pack (basis j) = BitVec.twoPow r j.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrFun (unpack_pack (basis j)) ⟨i,hi⟩
  change (pack (basis j)).getLsbD i = decide ((⟨i,hi⟩ : Fin r) = j) at e
  rw [e,BitVec.getLsbD_twoPow]
  simp [j.isLt,Fin.ext_iff,eq_comm]

theorem coefficientInSpan {d r} (c : Fin d → Fin d → Vec r) (i j : Fin d)
    (h : i ≤ j) : (form c).SquareSpan (pack (c i j)) := by
  if eq : i=j then
    subst j
    rw [← diagonal c i,←square_eval]
    exact (form c).span_value _
  else
    have hlt : i<j := by omega
    rw [←offDiagonal c i j hlt,pack_plus,pack_plus,←square_eval,←square_eval,←square_eval,pack_plus]
    exact (form c).span_polarization _ _

theorem normalized_squares {d r} {c : Fin d → Fin d → Vec r}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    (hc : Normalized slot c) (w : BitVec r) : (form c).SquareProduct (0,w) := by
  apply ((form c).span_iff_product w).mp
  apply (form c).span_all_of_basis
  intro j
  rw [←pack_basis, ← hc j]
  exact coefficientInSpan c _ _ (hs j)

end Erdos1160Certificate.TriangularForm

-- Source module GroupOrbit
namespace Erdos1160Certificate.TriangularForm
open Erdos1160 SquareRecovery
variable {d r e s : Nat}

def change {u v : Nat} (f : BitVec u → BitVec v) (x : Vec u) : Vec v :=
  unpack (f (pack x))

theorem change_additive {u v : Nat} (f : BitVec u → BitVec v)
    (h : ∀ x y, f (x ^^^ y) = f x ^^^ f y) : Additive (change f) := by
  intro x y
  simp [change, h]

/-- For two normalized group codes mapped isomorphically to one reference
group, giving the same base map on the d coordinate vectors is sufficient
to identify all used coefficients. -/
theorem coefficients_of_equal_base_tag {c c' : Fin d → Fin d → Vec r}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    (hc : Normalized slot c) (hc' : Normalized slot c')
    {C : BinaryForm e s} (f : (form c).ProductMap C) (g : (form c').ProductMap C)
    (hf : ∀ x y, f.toFun x = f.toFun y → x = y)
    (tag : ∀ i, f.base (pack (basis i)) = g.base (pack (basis i)))
    (i j : Fin d) (hij : i ≤ j) : c i j = c' i j := by
  have hsc := normalized_squares hs hc
  have hsg := normalized_squares hs hc'
  have eqA : change f.base = change g.base := by
    apply additive_eq_of_basis (change_additive _ (f.base_add hsc)) (change_additive _ (g.base_add hsg))
    intro k
    exact congrArg unpack (tag k)
  let q := fun y : Vec e => unpack (C.eval (pack y) (pack y))
  have rel {c₁ : Fin d → Fin d → Vec r} (F : (form c₁).ProductMap C) (x : Vec d) :
      change F.fiber (squareMap c₁ x) = q (change F.base x) := by
    have h := congrArg unpack (F.square_relation (pack x))
    simpa only [square_eval,change,q,pack_unpack] using h
  apply normalized_coefficients_unique hs hc hc' (change f.base) q
      (change_additive _ (f.fiber_add hsc)) (change_additive _ (g.fiber_add hsg))
      (rel f) (fun x => eqA ▸ rel g x) _ i j hij
  intro x y h
  have he : f.fiber (pack x) = f.fiber (pack y) := by
    simpa [change] using congrArg pack h
  have hpair : f.toFun (0,pack x) = f.toFun (0,pack y) := by
    rw [f.on_fiber hsc, f.on_fiber hsc, he]
  have ht := congrArg (fun z : BinaryForm.Carrier d r => unpack z.2) (hf _ _ hpair)
  simpa using ht

end Erdos1160Certificate.TriangularForm

-- Source module CountingBridge
namespace BinaryCounting

/-- Coordinates of a binary r-by-(r+s) matrix with a fixed identity block.
The free columns are packed into the bit vector in column-major order. -/
def entry {r s : Nat} (w : BitVec (s*r)) (row : Fin r) :
    (Fin r ⊕ Fin s) → Bool
  | .inl i => decide (row = i)
  | .inr j => w.getLsbD (j.val*r + row.val)

theorem identity_block {r s : Nat} (w : BitVec (s*r)) (i j : Fin r) :
    entry w i (.inl j) = decide (i = j) := rfl

theorem recover_word {r s : Nat} {u v : BitVec (s*r)}
    (same : ∀ i j, entry u i j = entry v i j) : u = v := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro t ht
  have hr : 0 < r := by
    cases r with
    | zero => simp at ht
    | succ r => omega
  let i : Fin r := ⟨t % r, Nat.mod_lt _ hr⟩
  let j : Fin s := ⟨t / r, (Nat.div_lt_iff_lt_mul hr).mpr ht⟩
  have hid : j.val * r + i.val = t := by
    simpa [i, j, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div t r)
  simpa [entry, hid] using same i (.inr j)

/-- A finite cover by classes with at most slots possible decodings per
class can contain at most classes*slots different codes. -/
theorem covering_count (codes classes slots : Nat) (decode : Nat → Nat → Nat)
    (cover : ∀ x < codes, ∃ i < classes, ∃ j < slots, decode i j = x) :
    codes ≤ classes*slots := by
  let occupants := fun i => (List.range slots).map (decode i)
  have hlen (xs : List Nat) : (xs.flatMap occupants).length = xs.length*slots := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp [List.flatMap_cons, occupants, ih, Nat.succ_mul, Nat.add_comm]
  have incl : List.range codes ⊆ (List.range classes).flatMap occupants := by
    intro x hx
    obtain ⟨i, hi, j, hj, rfl⟩ := cover x (List.mem_range.mp hx)
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  simpa [hlen] using (List.nodup_range.length_le_of_subset incl)

/-- If a normal form for a class and a d-by-d change of coordinates
reconstruct every normalized coefficient matrix, then the classes are
numerous enough to support all the free coefficients. -/
theorem normalized_code_orbit_bound (r s d classes : Nat)
    (restore : Nat → BitVec (d*d) → BitVec (s*r))
    (h : ∀ w : BitVec (s*r), ∃ c < classes, ∃ change : BitVec (d*d),
       ∀ i j, entry (restore c change) i j = entry w i j) :
    2^(s*r) ≤ classes*2^(d*d) := by
  apply covering_count _ _ _ (fun c n => (restore c (BitVec.ofNat (d*d) n)).toNat)
  intro x hx
  obtain ⟨c,hc,change,hchange⟩ := h (BitVec.ofNat (s*r) x)
  refine ⟨c, hc, change.toNat, change.isLt, ?_⟩
  simpa [Nat.mod_eq_of_lt hx] using congrArg BitVec.toNat (recover_word hchange)

theorem class_count_lower (r s d classes : Nat)
    (restore : Nat → BitVec (d*d) → BitVec (s*r))
    (h : ∀ w : BitVec (s*r), ∃ c < classes, ∃ change : BitVec (d*d),
       ∀ i j, entry (restore c change) i j = entry w i j) :
    2^(s*r - d*d) ≤ classes := by
  by_cases hdim : d*d ≤ s*r
  · apply (Nat.mul_le_mul_right_iff (Nat.two_pow_pos (d*d))).mp
    rw [← Nat.pow_add, Nat.sub_add_cancel hdim]
    exact normalized_code_orbit_bound r s d classes restore h
  · obtain ⟨c, hc, _⟩ := h 0
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.pow_zero]
    omega

/-- Reconstruction need not be explicit. It suffices to assign each code a class and
a basis word such that two codes with both tags equal agree in every coefficient. -/
theorem class_count_of_unique_tag (r s d classes : Nat)
    (label : BitVec (s*r) → Fin classes)
    (tag : BitVec (s*r) → BitVec (d*d))
    (unique : ∀ u v, label u = label v → tag u = tag v →
      ∀ i j, entry u i j = entry v i j) :
    2^(s*r - d*d) ≤ classes := by
  classical
  let restore := fun (c : Nat) (a : BitVec (d*d)) =>
    if h : ∃ w, (label w).val=c ∧ tag w=a then Classical.choose h else 0
  apply class_count_lower r s d classes restore
  intro w
  refine ⟨(label w).val, (label w).isLt, tag w, ?_⟩
  have existsWord : ∃ x, (label x).val = (label w).val ∧ tag x = tag w := ⟨w, rfl, rfl⟩
  dsimp only [restore]
  rw [dif_pos existsWord]
  obtain ⟨hlabel, htag⟩ := Classical.choose_spec existsWord
  exact unique _ _ (Fin.ext hlabel) htag

end BinaryCounting

-- Source module BinaryMathlib
namespace Erdos1160.BinaryForm

/-- The group carrier remembers which binary form twists its multiplication. -/
def GroupCarrier {d r : Nat} (_ : BinaryForm d r) := Carrier d r

instance groupCarrierGroup {d r : Nat} (B : BinaryForm d r) : Group (GroupCarrier B) where
  mul := B.mul
  mul_assoc := B.mul_assoc
  one := (0, 0)
  one_mul := B.one_mul
  mul_one := B.mul_one
  inv := B.inv
  inv_mul_cancel := B.inv_mul

end Erdos1160.BinaryForm

-- Source module MulEquivBridge
namespace Erdos1160.BinaryForm

variable {d r e s : ℕ} {B : BinaryForm d r} {C : BinaryForm e s}

/-- The coordinate map obtained by forgetting the inverse of a group isomorphism. -/
def productMapOfMulEquiv (f : B.GroupCarrier ≃* C.GroupCarrier) : ProductMap B C where
  toFun := f
  one := f.map_one
  mul := f.map_mul

@[simp] theorem inverse_productMap_apply (f : B.GroupCarrier ≃* C.GroupCarrier)
    (x : Carrier d r) :
    (productMapOfMulEquiv f.symm).toFun ((productMapOfMulEquiv f).toFun x) = x :=
  f.symm_apply_apply x

@[simp] theorem productMap_inverse_apply (f : B.GroupCarrier ≃* C.GroupCarrier)
    (x : Carrier e s) :
    (productMapOfMulEquiv f).toFun ((productMapOfMulEquiv f.symm).toFun x) = x :=
  f.apply_symm_apply x

theorem equiv_base_leftInverse (f : B.GroupCarrier ≃* C.GroupCarrier)
    (hC : ∀ w, C.SquareProduct (0,w)) :
    Function.LeftInverse (productMapOfMulEquiv f.symm).base (productMapOfMulEquiv f).base :=
  (productMapOfMulEquiv f).base_leftInverse (productMapOfMulEquiv f.symm) hC
    (inverse_productMap_apply f)

theorem equiv_fiber_leftInverse (f : B.GroupCarrier ≃* C.GroupCarrier)
    (hB : ∀ w, B.SquareProduct (0,w)) :
    Function.LeftInverse (productMapOfMulEquiv f.symm).fiber (productMapOfMulEquiv f).fiber :=
  (productMapOfMulEquiv f).fiber_leftInverse (productMapOfMulEquiv f.symm) hB
    (inverse_productMap_apply f)

end Erdos1160.BinaryForm

-- Source module CodeFamily
namespace Erdos1160Certificate.CodeFamily
open Erdos1160 SquareRecovery TriangularForm

abbrev Positions (d : ℕ) := {u : Fin d × Fin d // u.1 ≤ u.2}
abbrev Layout (d r t : ℕ) := (Fin r ⊕ Fin t) ≃ Positions d

variable {d r t : ℕ} (layout : Layout d r t)

def coefficients (word : BitVec (t*r)) (i j : Fin d) : Vec r :=
  fun k => if h : i ≤ j then BinaryCounting.entry word k (layout.symm ⟨(i,j),h⟩) else false

theorem at_position (w : BitVec (t*r)) (col : Fin r ⊕ Fin t) (k : Fin r) :
    coefficients layout w (layout col).val.1 (layout col).val.2 k = BinaryCounting.entry w k col := by
  unfold coefficients
  rw [dif_pos (layout col).property]
  have h : (⟨((layout col).val.1,(layout col).val.2),(layout col).property⟩ : Positions d) =
      layout col := rfl
  simp only [h,Equiv.symm_apply_apply]

def slot (k : Fin r) := (layout (.inl k)).val

theorem normalized (w : BitVec (t*r)) : Normalized (slot layout) (coefficients layout w) := by
  intro z
  funext k
  exact at_position layout w (.inl z) k

theorem recover_entries {u v : BitVec (t*r)}
    (h : ∀ i j : Fin d, i≤j → coefficients layout u i j = coefficients layout v i j)
    (row : Fin r) (col : Fin r ⊕ Fin t) :
    BinaryCounting.entry u row col = BinaryCounting.entry v row col := by
  rw [← at_position layout u col row,← at_position layout v col row]
  exact congrFun (h _ _ (layout col).property) row

theorem words_of_equivalences {u v : BitVec (t*r)} {C : BinaryForm d r}
    (f : (form (coefficients layout u)).GroupCarrier ≃* C.GroupCarrier)
    (g : (form (coefficients layout v)).GroupCarrier ≃* C.GroupCarrier)
    (hbase : ∀ i, (BinaryForm.productMapOfMulEquiv f).base (pack (basis i)) =
                   (BinaryForm.productMapOfMulEquiv g).base (pack (basis i))) :
    u=v := by
  apply BinaryCounting.recover_word
  apply recover_entries layout
  exact coefficients_of_equal_base_tag (fun z => (layout (.inl z)).property)
    (normalized layout u) (normalized layout v)
    (BinaryForm.productMapOfMulEquiv f) (BinaryForm.productMapOfMulEquiv g) f.injective hbase

/-- Any cover of the normalized family by these isomorphism-class
representatives needs at least the stated number of representatives. -/
theorem representative_count (classes : ℕ) (rep : Fin classes → BinaryForm d r)
    (label : BitVec (t*r) → Fin classes)
    (iso : ∀ w, (form (coefficients layout w)).GroupCarrier ≃* (rep (label w)).GroupCarrier) :
    2^(t*r-d*d) ≤ classes := by
  let tag := fun w => BasisTag.wordTag (BinaryForm.productMapOfMulEquiv (iso w)).base
  apply BinaryCounting.class_count_of_unique_tag r t d classes label tag
  intro u v hl ht
  have compare {k l : Fin classes} (he : k=l)
      (f : (form (coefficients layout u)).GroupCarrier ≃* (rep k).GroupCarrier)
      (g : (form (coefficients layout v)).GroupCarrier ≃* (rep l).GroupCarrier)
      (eqtag : BasisTag.wordTag (BinaryForm.productMapOfMulEquiv f).base =
               BasisTag.wordTag (BinaryForm.productMapOfMulEquiv g).base) : u=v := by
    subst l
    exact words_of_equivalences layout f g (BasisTag.word_basis_of_tag eqtag)
  have hv := compare hl (iso u) (iso v) ht
  subst v
  intro _ _
  rfl

end Erdos1160Certificate.CodeFamily

-- Source module SquareMapLower
namespace Erdos1160Certificate
open Erdos1160 TriangularForm CodeFamily OfficialCount

private def bitsEquivFin (n : ℕ) : BitVec n ≃ Fin (2^n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private local instance bitsFinite (n : ℕ) : Finite (BitVec n) :=
  Finite.of_equiv (Fin (2^n)) (bitsEquivFin n).symm

private local instance groupFinite {d r : ℕ} (B : BinaryForm d r) :
    Finite B.GroupCarrier := by
  change Finite (BitVec d × BitVec r)
  infer_instance

private theorem groupCard {d r : ℕ} (B : BinaryForm d r) : Nat.card B.GroupCarrier = 2^(d+r) := by
  change Nat.card (BitVec d × BitVec r) = _
  rw [Nat.card_prod, Nat.card_congr (bitsEquivFin d), Nat.card_congr (bitsEquivFin r)]
  simp [Nat.pow_add]

/-- The right hand side is the explicit definition of the official finite-group count. -/
theorem normalized_square_lower (d r t : ℕ) (h : r+t=d*(d+1)/2) :
    2^(t*r-d*d) ≤ (classesOfOrder (2^(d+r))).ncard := by
  classical
  let layout := triangularSlotEquiv d r t h
  let family := fun w : BitVec (t*r) => form (coefficients layout w)
  let F := fun w : BitVec (t*r) => FiniteGrp.of (family w).GroupCarrier
  have orbitBound : 2^(t*r-d*d) ≤ (familyClasses F).ncard := by
    apply representative_count layout _ (fun j => family (representative F j)) (label F)
    intro w
    exact toRepresentative F w
  exact orbitBound.trans (family_count_le F _ (fun w => groupCard (family w)))

end Erdos1160Certificate

-- Source module SharpBinaryCoordinates
namespace Erdos1160Certificate.SharpBinary
open Erdos1160 SquareRecovery TriangularForm

abbrev F2 := ZMod 2
abbrev V (n : ℕ) := Fin n → F2

def toBool (x : F2) : Bool := decide (x=1)
def toF2 (b : Bool) : F2 := if b then 1 else 0

@[simp] lemma toBool_toF2 (b : Bool) : toBool (toF2 b) = b := by cases b <;> decide
@[simp] lemma toF2_toBool (x : F2) : toF2 (toBool x) = x := by
  have h : x = 0 ∨ x = 1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases h with rfl|rfl <;> decide
@[simp] lemma toBool_add (x y : F2) : toBool (x+y) = (toBool x ^^ toBool y) := by
  fin_cases x <;> fin_cases y <;> decide

def vectorWord (n : ℕ) : V n ≃ BitVec n where
  toFun x := pack (fun i => toBool (x i))
  invFun w i := toF2 (unpack w i)
  left_inv x := by funext i; simp
  right_inv w := by simp

@[simp] theorem vectorWord_add {n : ℕ} (x y : V n) :
    vectorWord n (x+y) = vectorWord n x ^^^ vectorWord n y := by
  change pack (fun i => toBool (x i + y i)) = _
  rw [show (fun i => toBool (x i+y i)) = plus (fun i => toBool (x i)) (fun i => toBool (y i)) by
    funext i; exact toBool_add _ _, pack_plus]
  rfl

@[simp] theorem vectorWord_zero (n : ℕ) : vectorWord n 0 = 0 := by
  have h := vectorWord_add (0 : V n) 0
  simpa using h

@[simp] theorem vectorWord_symm_xor {n : ℕ} (x y : BitVec n) :
    (vectorWord n).symm (x ^^^ y) = (vectorWord n).symm x + (vectorWord n).symm y := by
  apply (vectorWord n).injective
  simp

noncomputable def wordAut {n : ℕ} (f : BitVec n → BitVec n) (hb : Function.Bijective f)
    (ha : ∀ x y, f (x ^^^ y) = f x ^^^ f y) : V n ≃+ V n where
  toEquiv := (vectorWord n).trans ((Equiv.ofBijective f hb).trans (vectorWord n).symm)
  map_add' x y := by
    change (vectorWord n).symm (f (vectorWord n (x+y))) =
      (vectorWord n).symm (f (vectorWord n x)) + (vectorWord n).symm (f (vectorWord n y))
    rw [vectorWord_add, ha,vectorWord_symm_xor]

theorem wordAut_recovers {n : ℕ} (f : BitVec n → BitVec n) (hb ha) (x : BitVec n) :
    vectorWord n (wordAut f hb ha ((vectorWord n).symm x)) = f x := by
  change vectorWord n ((vectorWord n).symm (f (vectorWord n ((vectorWord n).symm x)))) = _
  simp

theorem cardAddAut (n : ℕ) :
    Nat.card (V n ≃+ V n) = ∏ i : Fin n, (2^n - 2^i.val) := by
  let b := Pi.basisFun F2 (Fin n)
  let e : (V n ≃+ V n) ≃ Matrix.GeneralLinearGroup (Fin n) F2 :=
    (FrattiniLinear.addAutEquivLinear 2 (V n)).trans
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv F2 (V n)).symm.toEquiv.trans
        (Matrix.GeneralLinearGroup.toLin' b).symm.toEquiv)
  rw [Nat.card_congr e]
  simpa [F2,ZMod.card] using Matrix.card_GL_field (𝔽:=F2) n

end Erdos1160Certificate.SharpBinary

-- Source module SharpBinaryMatrices
namespace Erdos1160Certificate.SharpBinary
open Erdos1160 SquareRecovery TriangularForm

abbrev Good (d r : ℕ) := {A : Matrix (Fin r) (TriSlot d) F2 // LinearIndependent F2 A.row}

def coeff {d r : ℕ} (A : Good d r) (i j : Fin d) : Vec r :=
  fun k => if h : i≤j then toBool (A.val k ⟨(i,j),h⟩) else false

theorem columns_span {d r} (A : Good d r) :
    Submodule.span F2 (Set.range A.val.col) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_cols,A.property.rank_matrix]
  simp

theorem squares_full {d r} (A : Good d r) (w : BitVec r) :
    (form (coeff A)).SquareProduct (0,w) := by
  let B := form (coeff A)
  let W : Submodule F2 (V r) := {
    carrier := {x | B.SquareSpan (vectorWord r x)}
    zero_mem' := by simpa only [Set.mem_ofPred_eq, vectorWord_zero] using (BinaryForm.SquareSpan.zero (B:=B))
    add_mem' := fun hx hy => by simpa only [Set.mem_ofPred_eq, vectorWord_add] using B.span_add hx hy
    smul_mem' := by
      intro a x hx
      have ha : a=0 ∨ a=1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
      rcases ha with rfl|rfl
      · simp only [zero_smul,Set.mem_ofPred_eq,vectorWord_zero]
        exact .zero
      · simpa only [one_smul] using hx }
  have incl : Submodule.span F2 (Set.range A.val.col) ≤ W := by
    apply Submodule.span_le.mpr
    rintro x ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
    change B.SquareSpan (pack (fun k => toBool (A.val k ⟨(i,j),hij⟩)))
    have eq : coeff A i j = (fun k => toBool (A.val k ⟨(i,j),hij⟩)) := by
      funext k; simp only [coeff,dif_pos hij]
    rw [←eq]
    exact coefficientInSpan (coeff A) i j hij
  rw [columns_span] at incl
  have hit : (vectorWord r).symm w ∈ W := incl Submodule.mem_top
  change B.SquareSpan (vectorWord r ((vectorWord r).symm w)) at hit
  rw [Equiv.apply_symm_apply] at hit
  exact (B.span_iff_product w).mp hit

theorem good_card (d r : ℕ) (hr : r ≤ d*(d+1)/2) :
    Nat.card (Good d r) = ∏ i : Fin r, (2^(d*(d+1)/2) - 2^i.val) := by
  have rank : Module.finrank F2 (TriSlot d → F2) = d*(d+1)/2 := by
    rw [Module.finrank_fintype_fun_eq_card, card_triSlot]
  have h := card_linearIndependent (K:=F2) (V:=TriSlot d → F2) (k:=r) (rank ▸ hr)
  let e : Good d r ≃ {s : Fin r → (TriSlot d → F2) // LinearIndependent F2 s} := {
    toFun A := ⟨A.val.row,A.property⟩
    invFun s := ⟨Matrix.of s.val,s.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr e]
  simpa only [F2, ZMod.card, rank] using h

end Erdos1160Certificate.SharpBinary

-- Source module SharpSquareLower
namespace Erdos1160Certificate.SharpBinary
open Erdos1160 SquareRecovery TriangularForm OfficialCount

private def bitFin (n : ℕ) : BitVec n ≃ Fin (2^n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv _ := rfl
  right_inv _ := rfl

private local instance wordFinite (n : ℕ) : Finite (BitVec n) := Finite.of_equiv _ (bitFin n).symm
private local instance grpFinite {d r} (B : BinaryForm d r) : Finite B.GroupCarrier := by
  change Finite (BitVec d × BitVec r)
  infer_instance

def family {d r} (A : Good d r) := FiniteGrp.of (form (coeff A)).GroupCarrier

theorem family_card {d r} (A : Good d r) : Nat.card (family A) = 2^(d+r) := by
  change Nat.card (BitVec d × BitVec r) = _
  rw [Nat.card_prod, Nat.card_congr (bitFin d), Nat.card_congr (bitFin r)]
  simp [Nat.pow_add]

noncomputable def baseChange {d r} {A C : Good d r} (e : family A ≃* family C) : V d ≃+ V d :=
  let f := BinaryForm.productMapOfMulEquiv (B:=form (coeff A)) (C:=form (coeff C)) e
  let inj := (BinaryForm.equiv_base_leftInverse e (squares_full C)).injective
  wordAut f.base ⟨inj, Finite.surjective_of_injective inj⟩ (f.base_add (squares_full A))

noncomputable def fiberChange {d r} {A C : Good d r} (e : family A ≃* family C) : V r ≃+ V r :=
  let f := BinaryForm.productMapOfMulEquiv (B:=form (coeff A)) (C:=form (coeff C)) e
  let inj := (BinaryForm.equiv_fiber_leftInverse e (squares_full A)).injective
  wordAut f.fiber ⟨inj, Finite.surjective_of_injective inj⟩ (f.fiber_add (squares_full A))

theorem equal_code {d r} {A B C : Good d r} (e : family A ≃* family C) (e' : family B ≃* family C)
    (hb : baseChange e = baseChange e') (hf : fiberChange e = fiberChange e') : A=B := by
  let f := BinaryForm.productMapOfMulEquiv (B:=form (coeff A)) (C:=form (coeff C)) e
  let g := BinaryForm.productMapOfMulEquiv (B:=form (coeff B)) (C:=form (coeff C)) e'
  have hab (x : BitVec d) : f.base x = g.base x := by
    have he := congrArg (fun (u : V d ≃+ V d) => vectorWord d (u ((vectorWord d).symm x))) hb
    change vectorWord d ((vectorWord d).symm (f.base (vectorWord d ((vectorWord d).symm x)))) =
      vectorWord d ((vectorWord d).symm (g.base (vectorWord d ((vectorWord d).symm x)))) at he
    simpa only [Equiv.apply_symm_apply] using he
  have haf (x : BitVec r) : f.fiber x = g.fiber x := by
    have he := congrArg (fun (u : V r ≃+ V r) => vectorWord r (u ((vectorWord r).symm x))) hf
    change vectorWord r ((vectorWord r).symm (f.fiber (vectorWord r ((vectorWord r).symm x)))) =
      vectorWord r ((vectorWord r).symm (g.fiber (vectorWord r ((vectorWord r).symm x)))) at he
    simpa only [Equiv.apply_symm_apply] using he
  have sq (x : BitVec d) : (form (coeff A)).eval x x = (form (coeff B)).eval x x := by
    apply (BinaryForm.equiv_fiber_leftInverse e' (squares_full B)).injective
    exact ((haf _).symm.trans (f.square_relation x)).trans
      ((congrArg (fun t => (form (coeff C)).eval t t) (hab x)).trans (g.square_relation x).symm)
  apply Subtype.ext
  ext k t
  obtain ⟨⟨i,j⟩,hij⟩ := t
  have eq := congrFun (recover_coefficient sq hij) k
  have h := congrArg toF2 eq
  simpa only [coeff, dif_pos hij, toF2_toBool] using h

/-- Sharp finite-orbit inequality: all surjective coefficient arrays are
counted, and only invertible basis changes at source and target are charged. -/
theorem sharp_orbit_bound (d r : ℕ) (hr : r ≤ d*(d+1)/2) :
    (∏ i : Fin r, (2^(d*(d+1)/2) - 2^i.val)) ≤
      (classesOfOrder (2^(d+r))).ncard *
      ((∏ i : Fin d, (2^d - 2^i.val)) * (∏ i : Fin r, (2^r - 2^i.val))) := by
  classical
  let F := family (d:=d) (r:=r)
  let C := (familyClasses F).ncard
  let rep := representative F
  let tag := fun A : Good d r =>
    (label F A,baseChange (toRepresentative F A),fiberChange (toRepresentative F A))
  have inj : Function.Injective tag := by
    intro A B eq
    have lab := congrArg Prod.fst eq
    have eqb := congrArg (fun x => x.2.1) eq
    have eqf := congrArg (fun x => x.2.2) eq
    have compare {k l : Fin C} (hl : k=l) (f : family A ≃* family (rep k)) (g : family B ≃* family (rep l))
        (h1 : baseChange f=baseChange g) (h2 : fiberChange f=fiberChange g) : A=B := by
      subst l
      exact equal_code f g h1 h2
    exact compare lab (toRepresentative F A) (toRepresentative F B) eqb eqf
  have h := Nat.card_le_card_of_injective tag inj
  rw [good_card d r hr, Nat.card_prod, Nat.card_prod, cardAddAut d, cardAddAut r, Nat.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (family_count_le F _ family_card))

end Erdos1160Certificate.SharpBinary

-- Source module SharpNumerals
namespace Erdos1160Certificate.SharpBinary
open OfficialCount

theorem lower128 : 315 ≤ (classesOfOrder 128).ncard := by
  have h := sharp_orbit_bound 4 3 (by decide)
  norm_num [Fin.prod_univ_succ] at h
  omega

theorem lower256 : 20940 ≤ (classesOfOrder 256).ncard := by
  have h := sharp_orbit_bound 5 3 (by decide)
  norm_num [Fin.prod_univ_succ] at h
  omega

theorem lower1024 : 47595212443 ≤ (classesOfOrder 1024).ncard := by
  have h := sharp_orbit_bound 6 4 (by decide)
  norm_num [Fin.prod_univ_succ] at h
  omega

end Erdos1160Certificate.SharpBinary

-- Source module Order729Projective
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem rank_le_total (p a d : ℕ) :
    (rankClasses p a d).ncard ≤ (classesOfOrder (p^a)).ncard := by
  apply Set.ncard_le_ncard _ (finite_groups_of_order _)
  rintro _ ⟨G,⟨h,_⟩,rfl⟩
  exact ⟨G,h,rfl⟩

theorem order729_of_short_order81 (h81 : (classesOfOrder 81).ncard ≤ 15) :
    (classesOfOrder 729).ncard ≤ (classesOfOrder 1024).ncard := by
  let C a d := (rankClasses 3 a d).ncard
  have h (a d : ℕ) (hd : 0<d) (hda : d≤a) :
      C (a+1) d ≤ C a d * ((3^(rankStepExponent d a)-1)/(3-1)) :=
    projective_rank_step_explicit hd hda
  have c42 : C 4 2 ≤ 15 := (rank_le_total 3 4 2).trans h81
  have c43 : C 4 3 ≤ 15 := (rank_le_total 3 4 3).trans h81
  have c52 := h 4 2 (by decide) (by decide)
  have c62 := h 5 2 (by decide) (by decide)
  have c53 := h 4 3 (by decide) (by decide)
  have c63 := h 5 3 (by decide) (by decide)
  have c54 : C 5 4 ≤ 2*3^6 := Cube.first_central_count (p:=3) (by decide) 3
  have c64 := h 5 4 (by decide) (by decide)
  have c65 : C 6 5 ≤ 2*3^10 := Cube.first_central_count (p:=3) (by decide) 4
  have c61 : C 6 1 ≤ 1 := rank_one_count (p:=3) 6
  have c66 : C 6 6 ≤ 1 := rank_full_count (p:=3) 6
  have sum := all_classes_le_rank_sum (p:=3) (a:=6) (by decide)
  change _ ≤ ∑ d ∈ Finset.Icc 1 6, C 6 d at sum
  rw [show Finset.Icc 1 6 = ({1,2,3,4,5,6} : Finset ℕ) by decide] at sum
  simp at sum
  norm_num [rankStepExponent] at c52 c62 c53 c63 c54 c64 c65 sum
  have lo := SharpBinary.lower1024
  omega

end Erdos1160Certificate.Upper

-- Source module DisjointRanks
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem frattini_index_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (G ⧸ frattini G) = Nat.card (H ⧸ frattini H) := by
  have he : (frattini G).map e.toMonoidHom = frattini H := by
    apply le_antisymm
    · exact Subgroup.map_le_iff_le_comap.mpr (frattini_le_comap_frattini_of_surjective e.surjective)
    · intro h hh
      exact ⟨e.symm h,frattini_le_comap_frattini_of_surjective (φ:=e.symm.toMonoidHom) e.symm.surjective hh,e.apply_symm_apply h⟩
  rw [← Subgroup.index_eq_card,← Subgroup.index_eq_card,← he]
  exact ((frattini G).index_map_equiv e).symm

theorem disjoint_ranks {p a d e : ℕ} (hp : p.Prime) (hne : d≠e) :
    Disjoint (rankClasses p a d) (rankClasses p a e) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨G,⟨_,hg⟩,rfl⟩ ⟨H,⟨_,hh⟩,eq⟩
  obtain ⟨iso⟩ := class_eq_iff.mp eq
  exact hne ((Nat.pow_right_inj hp.one_lt).mp (hg.symm.trans ((frattini_index_congr iso).symm.trans hh)))

theorem rank_sum_le_all {p a : ℕ} (hp : p.Prime) (D : Finset ℕ) :
    ∑ d ∈ D, (rankClasses p a d).ncard ≤ (classesOfOrder (p^a)).ncard := by
  classical
  let U (d : D) := rankClasses p a d.val
  have uni : (⋃ d : D, U d) ⊆ classesOfOrder (p^a) := by
    intro x hx
    obtain ⟨d,G,⟨hc,_⟩,rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨G,hc,rfl⟩
  have dis : ∀ i j : D, i≠j → Disjoint (U i) (U j) :=
    fun _ _ h => disjoint_ranks hp (fun hv => h (Subtype.ext hv))
  have he := Set.ncard_iUnion_of_finite (fun d : D => rankClasses_finite p a d.val) (fun _ _ h => dis _ _ h)
  rw [finsum_eq_sum_of_fintype] at he
  calc
    _ = ∑ d : D, (U d).ncard := (Finset.sum_coe_sort D _).symm
    _ = (⋃ d : D, U d).ncard := he.symm
    _ ≤ _ := Set.ncard_le_ncard uni (finite_groups_of_order _)

end Erdos1160Certificate.Upper

-- Source module Order243Projective
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem order243_from_presentations (h81 : (classesOfOrder 81).ncard ≤ 15)
    (pres : ∀ G : FiniteGrp.{0}, Nat.card G=3^4 → Nat.card (G ⧸ frattini G)=3^3 →
      HasPresentation G 3 7) :
    (classesOfOrder 243).ncard ≤ (classesOfOrder 256).ncard := by
  let C a d := (rankClasses 3 a d).ncard
  have h : C 4 2 + C 4 3 ≤ 15 := by
    have h0 := (rank_sum_le_all (a:=4) (by decide : Nat.Prime 3) ({2,3} : Finset ℕ)).trans h81
    simpa [C] using h0
  have r2 : C 5 2 ≤ C 4 2 * ((3^6-1)/(3-1)) := projective_rank_step (by decide)
    (by decide) (Cube.rank_two_fourth_presentation (p:=3) (by decide))
  have r3 : C 5 3 ≤ C 4 3 * ((3^7-1)/(3-1)) := projective_rank_step (by decide) (by decide) pres
  have r4 : C 5 4 ≤ 2*3^6 := Cube.first_central_count (p:=3) (by decide) 3
  have r1 : C 5 1 ≤ 1 := rank_one_count (p:=3) 5
  have r5 : C 5 5 ≤ 1 := rank_full_count (p:=3) 5
  have sum := all_classes_le_rank_sum (p:=3) (a:=5) (by decide)
  change _ ≤ ∑ d ∈ Finset.Icc 1 5, C 5 d at sum
  rw [show Finset.Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) by decide] at sum
  simp at sum
  norm_num at r2 r3 r4 sum
  have lo := SharpBinary.lower256
  omega

end Erdos1160Certificate.Upper

-- Source module TripleRelations
namespace Erdos1160Certificate.Cube
open Upper
open scoped commutatorElement

/-- Centrality at the first two generators forces centrality at the third
when each of its conjugation errors is a power of their commutator. -/
theorem third_commutes {Q : Type*} [Group Q] (a b c : Q) (u v : ℤ)
    (ha : Commute ⁅a,b⁆ a) (hb : Commute ⁅a,b⁆ b)
    (hac : ⁅a,c⁆ = ⁅a,b⁆^u) (hbc : ⁅b,c⁆=⁅a,b⁆^v) : Commute ⁅a,b⁆ c := by
  let w := ⁅a,b⁆
  have conja : MulAut.conj c a = (w^u)⁻¹*a := by
    rw [← show ⁅a,c⁆=w^u from hac]; simp [MulAut.conj_apply,commutatorElement_def,mul_assoc]
  have conjb : MulAut.conj c b = (w^v)⁻¹*b := by
    rw [← show ⁅b,c⁆=w^v from hbc]; simp [MulAut.conj_apply,commutatorElement_def,mul_assoc]
  let U := (w^u)⁻¹
  let V := (w^v)⁻¹
  have uv : Commute U V := (((Commute.refl w).zpow_left u).zpow_right v).inv_left.inv_right
  have ub : Commute U b := (hb.zpow_left u).inv_left
  have va : Commute V a := (ha.zpow_left v).inv_left
  have uw : Commute U w := ((Commute.refl w).zpow_left u).inv_left
  have vw : Commute V w := ((Commute.refl w).zpow_left v).inv_left
  have inner : ⁅a,V*b⁆=w := by
    rw [commutatorElement_mul_right_eq_mul_conj,commutatorElement_eq_one_iff_commute.mpr va.symm]
    simpa [w,mul_assoc] using vw.mul_inv_cancel
  have val : MulAut.conj c w=w := calc
    MulAut.conj c w = ⁅U*a,V*b⁆ := by dsimp only [w]; rw [map_commutatorElement,conja,conjb]
    _ = _ := by
      rw [commutatorElement_mul_left_eq_conj_mul,inner,commutatorElement_eq_one_iff_commute.mpr (uv.mul_right ub)]
      simp [uw.mul_inv_cancel]
  change w*c=c*w
  simpa only [MulAut.conj_apply,mul_assoc,inv_mul_cancel,mul_one] using (congrArg (· * c) val).symm

end Erdos1160Certificate.Cube

-- Source module SevenRelators
namespace Erdos1160Certificate.Cube
open Upper
open scoped commutatorElement

abbrev F3 := FreeGroup (Fin 3)
private abbrev A : F3 := FreeGroup.of 0
private abbrev B : F3 := FreeGroup.of 1
private abbrev Cc : F3 := FreeGroup.of 2
private abbrev W : F3 := ⁅A,B⁆

private def nonabelR (p : ℕ) (a b c u v : ℤ) (i : Fin 7) : F3 :=
  if i=0 then A^p/W^a else if i=1 then B^p/W^b else if i=2 then Cc^p/W^c
  else if i=3 then ⁅A,Cc⁆/W^u else if i=4 then ⁅B,Cc⁆/W^v
  else if i=5 then ⁅W,A⁆ else ⁅W,B⁆

private theorem central_three {D : Type*} [Group D] (q : F3 →* D) (hq : Function.Surjective q)
    (w : D) (ha : Commute w (q A)) (hb : Commute w (q B)) (hc : Commute w (q Cc)) :
    w ∈ Subgroup.center _ := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨z,rfl⟩ := hq g
  let T := Subgroup.centralizer ({w} : Set D)
  have le : Subgroup.closure (Set.range (FreeGroup.of : Fin 3 → F3)) ≤ T.comap q := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ (rfl : _ = _)
    fin_cases i <;> assumption
  rw [FreeGroup.closure_range_of] at le
  exact (Subgroup.mem_centralizer_iff.mp (le (Subgroup.mem_top z)) _ (Set.mem_singleton _)).symm

/-- Identifying a central cyclic kernel by its order. -/
private theorem only_kernel {D : Type} [Group D] {p : ℕ} (f : F3 →* D)
    (N : Subgroup F3) [N.Normal] (nf : N ≤ f.ker) (w : F3) (ord : orderOf (f w)=p)
    (hcz : QuotientGroup.mk' N w ∈ Subgroup.center _)
    (hp : (QuotientGroup.mk' N w)^p=1)
    (hf : f.ker ≤ ElementaryPresentation.relationsKernel p 3)
    (hold : ∀ t : TriSlot 3, QuotientGroup.mk' N (ElementaryPresentation.relation p 3 t)
      ∈ Subgroup.zpowers (QuotientGroup.mk' N w)) : N=f.ker := by
  let q := QuotientGroup.mk' N
  let S := Subgroup.zpowers (q w)
  have cen : S ≤ Subgroup.center _ := Subgroup.zpowers_le.mpr hcz
  let sn : S.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (cen hn) g,mul_assoc,mul_inv_cancel,mul_one]; exact hn⟩
  have old : ElementaryPresentation.relationsKernel p 3 ≤ S.comap q :=
    Subgroup.normalClosure_le_normal (fun _ ⟨i,hi⟩ => hi ▸ hold i)
  apply le_antisymm nf
  intro x hx
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (old (hf hx))
  let g:=QuotientGroup.lift N f nf
  have ev (z : F3) : g (q z)=f z := rfl
  have hd : (p:ℤ)∣j := by
    rw [← ord]; apply orderOf_dvd_iff_zpow_eq_one.mpr
    simpa only [map_zpow,ev,show f x=1 from hx] using congrArg g hj
  apply (QuotientGroup.eq_one_iff (N:=N) _).mp
  change q x=1
  rw [← hj]
  exact orderOf_dvd_iff_zpow_eq_one.mp ((Int.natCast_dvd_natCast.mpr
    (orderOf_dvd_of_pow_eq_one hp)).trans hd)

theorem nonabel_seven {D : Type} [Group D] {p : ℕ} (f : F3 →* D) (hs : Function.Surjective f)
    (hf : f.ker ≤ ElementaryPresentation.relationsKernel p 3)
    (ord : orderOf (f W)=p) (cen : f W∈Subgroup.center D)
    (a b c u v : ℤ) (ea : f (A^p)=f W^a) (eb : f (B^p)=f W^b) (ec : f (Cc^p)=f W^c)
    (eu : f ⁅A,Cc⁆=f W^u) (ev : f ⁅B,Cc⁆=f W^v) :
    HasPresentation D 3 7 := by
  let rr := nonabelR p a b c u v
  let N := Subgroup.normalClosure (Set.range rr)
  let q := QuotientGroup.mk' N
  have nf : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    have ca := (Subgroup.mem_center_iff.mp cen (f A)).symm
    have cb := (Subgroup.mem_center_iff.mp cen (f B)).symm
    change f (rr i)=1
    simp only [W,map_pow,map_commutatorElement] at ea eb ec eu ev ca cb
    fin_cases i <;>
      simp [rr, nonabelR,map_div,map_zpow,div_eq_one,map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm] <;> first | exact ea | exact eb | exact ec | exact eu | exact ev | exact ca | exact cb
  have kill (i) : q (rr i)=1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self _))
  have ka := kill (0:Fin 7)
  have kb := kill (1:Fin 7)
  have kc := kill (2:Fin 7)
  have ku := kill (3:Fin 7)
  have kv := kill (4:Fin 7)
  have h5 := kill (5:Fin 7)
  have h6 := kill (6:Fin 7)
  change q (A^p/W^a)=1 at ka
  change q (B^p/W^b)=1 at kb
  change q (Cc^p/W^c)=1 at kc
  change q (⁅A,Cc⁆/W^u)=1 at ku
  change q (⁅B,Cc⁆/W^v)=1 at kv
  change q ⁅W,A⁆=1 at h5
  change q ⁅W,B⁆=1 at h6
  simp only [map_div,div_eq_one,map_zpow] at ka kb kc ku kv
  simp only [map_commutatorElement,commutatorElement_eq_one_iff_commute] at h5 h6
  have qw : q W=⁅q A,q B⁆ := map_commutatorElement q _ _
  have cu := ku; have cv := kv
  rw [map_commutatorElement,qw] at cu cv
  have ct := third_commutes (q A) (q B) (q Cc) u v h5 h6 cu cv
  have cw : q W ∈ Subgroup.center _ := central_three q (QuotientGroup.mk'_surjective _) _
    (qw ▸ h5) (qw ▸ h6) (qw ▸ ct)
  have hp : (q W)^p=1 := by
    have hc := comm_zpow_right (q A) (q B) (qw ▸ cw) (p:ℤ)
    simp only [zpow_natCast] at hc
    rw [← map_pow,kb,← qw] at hc
    exact hc.symm.trans (commutatorElement_eq_one_iff_commute.mpr
      ((Subgroup.mem_center_iff.mp ((Subgroup.center _).zpow_mem cw b) (q A))))
  refine ⟨f,hs,rr,only_kernel f N nf W ord cw hp hf ?_⟩
  rintro ⟨⟨i,j⟩,h⟩
  change i≤j at h
  change q (if i=j then _ else _) ∈ _
  fin_cases i <;> fin_cases j
  · exact ⟨_,ka.symm⟩
  · exact Subgroup.mem_zpowers _
  · exact ⟨_,ku.symm⟩
  · exact False.elim ((by decide : ¬(1:Fin 3)≤0) h)
  · exact ⟨_,kb.symm⟩
  · exact ⟨_,kv.symm⟩
  · exact False.elim ((by decide : ¬(2:Fin 3)≤0) h)
  · exact False.elim ((by decide : ¬(2:Fin 3)≤1) h)
  · exact ⟨_,kc.symm⟩

/-- Reindex a generating triple so its first two generators have nonzero
commutator. The normalizations preserve the full group's generators. -/
theorem choose_noncomm_triple {G : Type} [Group G] (x : Fin 3 → G)
    (hx : Function.Surjective (FreeGroup.lift x)) (noncomm : ¬∀ a b : G, a*b=b*a) :
    ∃ y : Fin 3 → G, Function.Surjective (FreeGroup.lift y) ∧ ⁅y 0,y 1⁆≠1 := by
  classical
  have full : Subgroup.closure (Set.range x)=⊤ := by
    rw [← FreeGroup.range_lift_eq_closure]
    exact MonoidHom.range_eq_top.mpr hx
  have ex : ∃ i j, ⁅x i,x j⁆≠1 := by
    by_contra! h
    apply noncomm
    have cm : IsMulCommutative (⊤ : Subgroup G) := by
      rw [← full]
      apply Subgroup.isMulCommutative_closure
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact commutatorElement_eq_one_iff_mul_comm.mp (h i j)
    intro a b
    exact congrArg (fun z : (⊤ : Subgroup G) => z.val) (cm.is_comm.comm ⟨a,trivial⟩ ⟨b,trivial⟩)
  obtain ⟨i,j,hn⟩ := ex
  have ne : i≠j := by intro e; subst j; exact hn (commutatorElement_eq_one_iff_commute.mpr (Commute.refl _))
  let t := Equiv.swap (0:Fin 3) i
  have h0 : t 0=i := Equiv.swap_apply_left _ _
  have hJ : t.symm j≠0 := by intro eq; apply ne; rw [←h0,←eq,t.apply_symm_apply]
  let s := (Equiv.swap 1 (t.symm j)).trans t
  have s0 : s 0=i := by
    change t ((Equiv.swap 1 (t.symm j)) 0)=i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hJ),h0]
  have s1 : s 1=j := by change t ((Equiv.swap 1 (t.symm j)) 1)=j; rw [Equiv.swap_apply_left,t.apply_symm_apply]
  refine ⟨x ∘ s, ?_, ?_⟩
  · apply MonoidHom.range_eq_top.mp
    rw [FreeGroup.range_lift_eq_closure,Set.range_comp,s.range_eq_univ,Set.image_univ,full]
  · simpa only [Function.comp_apply, s0,s1] using hn

theorem noncomm_rank_three_seven {p : ℕ} [Fact p.Prime] (X : FiniteGrp.{0})
    (cx : Nat.card X=p^4) (rq : Nat.card (X ⧸ frattini X)=p^3)
    (noncomm : ¬∀ a b : X, a*b=b*a) : HasPresentation X 3 7 := by
  classical
  let K := frattini X
  have decomp := K.card_eq_card_quotient_mul_card_subgroup
  have ck : Nat.card K=p := by
    apply Nat.mul_left_cancel (pow_pos (n:=3) (Fact.out : p.Prime).pos)
    rw [← rq,← decomp,cx,pow_succ p 3,rq]
  have K_ne : K≠⊥ := by
    intro he
    exact (Fact.out : p.Prime).ne_one (by simpa only [he,Subgroup.card_bot] using ck.symm)
  obtain ⟨S,_,sl,cs,ss,_⟩ := CentralKernel.inside_normal (a:=3) cx K K_ne
  have sk := Subgroup.eq_of_le_of_card_ge sl (ss ▸ ck.le)
  have cen : K ≤ Subgroup.center X := sk ▸ cs
  have pg : IsPGroup p X := IsPGroup.of_card cx
  obtain ⟨qp,qc⟩ := FrattiniGenerators.elementary_quotient pg
  obtain ⟨r,⟨e⟩,cr,_⟩ := FrattiniLinear.frattini_structure pg
  have er : r=3 := Nat.pow_right_injective (Fact.out : p.Prime).two_le (cr.symm.trans rq)
  subst r
  let π := e.toMonoidHom.comp (QuotientGroup.mk' K)
  have kπ : π.ker=K := by
    ext x
    change e (QuotientGroup.mk x)=1 ↔ _
    exact (map_eq_one_iff e e.injective).trans (QuotientGroup.eq_one_iff x)
  obtain ⟨x,hx,_⟩ := RankLift.lift_free_surjection_of_epi π
    (e.surjective.comp (QuotientGroup.mk'_surjective K)) (kπ ▸ le_rfl)
    (ElementaryPresentation.eval p 3) (ElementaryPresentation.eval_surjective p 3)
  obtain ⟨y,hy,hn⟩ := choose_noncomm_triple x hx noncomm
  let f := FreeGroup.lift y
  have wp : f W=⁅y 0,y 1⁆ := by simp [W,A,B,f,map_commutatorElement]
  have cp (a b : F3) : f ⁅a,b⁆ ∈ K := by
    apply (QuotientGroup.eq_one_iff (N:=K) _).mp
    change QuotientGroup.mk' K (f ⁅a,b⁆) = 1
    rw [map_commutatorElement,map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact qc _ _
  have pw (a : F3) : f (a^p)∈K := by
    apply (QuotientGroup.eq_one_iff (N:=K) _).mp
    change QuotientGroup.mk' K (f (a^p)) = 1
    rw [map_pow,map_pow]
    exact qp _
  have nz : f W≠1 := wp ▸ hn
  have kw : f W∈K := cp _ _
  have order : orderOf (f W)=p := by
    have hd := orderOf_dvd_natCard (⟨f W,kw⟩ : K)
    rw [← Subgroup.orderOf_coe (⟨f W,kw⟩ : K),ck] at hd
    exact ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left (fun h => nz (orderOf_eq_one_iff.mp h))
  obtain ⟨a,ha⟩ := pow_eq_on_prime_subgroup ck kw (pw A) nz
  obtain ⟨b,hb⟩ := pow_eq_on_prime_subgroup ck kw (pw B) nz
  obtain ⟨c,hc⟩ := pow_eq_on_prime_subgroup ck kw (pw Cc) nz
  obtain ⟨u,hu⟩ := pow_eq_on_prime_subgroup ck kw (cp A Cc) nz
  obtain ⟨v,hv⟩ := pow_eq_on_prime_subgroup ck kw (cp B Cc) nz
  exact nonabel_seven f hy (tuple_ker_le qp qc rq y hy) order (cen kw)
    a b c u v ha.symm hb.symm hc.symm hu.symm hv.symm

end Erdos1160Certificate.Cube

-- Source module CubeAbelianSeven
namespace Erdos1160Certificate.Cube
open Upper
open scoped commutatorElement
private abbrev a0 : F3 := FreeGroup.of 0
private abbrev a1 : F3 := FreeGroup.of 1
private abbrev a2 : F3 := FreeGroup.of 2
private def rel (p t : ℕ) (i : Fin 7) : F3 :=
  if i=0 then (a0^p)^t else if i=1 then a1^p else if i=2 then a2^p
  else if i=3 then ⁅a0,a1⁆ else if i=4 then ⁅a0,a2⁆ else if i=5 then ⁅a1,a2⁆ else 1

private theorem layer_present {p : ℕ} [Fact p.Prime] {tag} (A : Layer p 2 tag)
    (ab : ∀ x y : A.grp, x*y=y*x) : HasPresentation A.grp 3 7 := by
  classical
  let f := FreeGroup.lift A.y
  let w := a0^p
  let t := orderOf (f w)
  let rr := rel p t
  let N := Subgroup.normalClosure (Set.range rr)
  let q := QuotientGroup.mk' N
  have h1 : A.y 1 ^ p = 1 := by simpa using A.powers 1
  have h2 : A.y 2 ^ p = 1 := by simpa using A.powers 2
  have h0 : f ((a0^p)^t)=1 := (map_pow f w t).trans (pow_orderOf_eq_one _)
  have nf : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    change f (rr i)=1
    fin_cases i <;> simp [rr,rel, f, h1,h2,ab,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] <;> simpa [f] using h0
  have kill (i : Fin 7) : q (rr i)=1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self _))
  have q0 : (q w)^t=1 := (map_pow q w t).symm.trans (kill 0)
  have q1 : q (a1^p)=1 := kill 1
  have q2 : q (a2^p)=1 := kill 2
  have c01 : q ⁅a0,a1⁆=1 := kill 3
  have c02 : q ⁅a0,a2⁆=1 := kill 4
  have c12 : q ⁅a1,a2⁆=1 := kill 5
  have cent0 : q a0 ∈ Subgroup.center _ := by
    apply Subgroup.mem_center_iff.mpr
    intro z
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective N z
    let T := Subgroup.centralizer ({q a0} : Set (F3 ⧸ N))
    have inside : Subgroup.closure (Set.range (FreeGroup.of : Fin 3 → F3)) ≤ T.comap q := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ (rfl : _ = _)
      rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at c01 c02
      fin_cases i <;> first | rfl | exact c01 | exact c02
    rw [FreeGroup.closure_range_of] at inside
    exact (Subgroup.mem_centralizer_iff.mp (inside (Subgroup.mem_top u)) _ (Set.mem_singleton _)).symm
  let S := Subgroup.zpowers (q w)
  have cw : q w ∈ Subgroup.center _ := (map_pow q a0 p).symm ▸ (Subgroup.center _).pow_mem cent0 p
  have cs := Subgroup.zpowers_le.mpr cw
  let _ : S.Normal := ⟨fun x hx g => by rw [Subgroup.mem_center_iff.mp (cs hx) g,mul_assoc,mul_inv_cancel,mul_one]; exact hx⟩
  have old : ElementaryPresentation.relationsKernel p 3 ≤ S.comap q := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨⟨i,j⟩,h⟩,rfl⟩
    change i≤j at h
    change q (if i=j then _ else _) ∈ S
    fin_cases i <;> fin_cases j
    · exact Subgroup.mem_zpowers _
    · change q ⁅a0,a1⁆ ∈ S
      rw [c01]; exact S.one_mem
    · change q ⁅a0,a2⁆ ∈ S
      rw [c02]; exact S.one_mem
    · exact False.elim ((by decide : ¬(1:Fin 3)≤0) h)
    · change q (a1^p) ∈ S
      rw [q1]; exact S.one_mem
    · change q ⁅a1,a2⁆ ∈ S
      rw [c12]; exact S.one_mem
    · exact False.elim ((by decide : ¬(2:Fin 3)≤0) h)
    · exact False.elim ((by decide : ¬(2:Fin 3)≤1) h)
    · change q (a2^p) ∈ S
      rw [q2]; exact S.one_mem
  refine ⟨f,A.gen,rr,le_antisymm nf ?_⟩
  intro u hu
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (old (A.ker_le hu))
  let descend := QuotientGroup.lift N f nf
  have ev (a : F3) : descend (q a)=f a := rfl
  have hd : (t:ℤ) ∣ i := by
    apply orderOf_dvd_iff_zpow_eq_one.mpr
    simpa only [map_zpow,ev,show f u=1 from hu] using congrArg descend hi
  apply (QuotientGroup.eq_one_iff (N:=N) _).mp
  change q u=1
  rw [←hi]
  exact orderOf_dvd_iff_zpow_eq_one.mp ((Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one q0)).trans hd)

theorem rank_three_seven {p : ℕ} [Fact p.Prime] (odd : Odd p) (X : FiniteGrp.{0})
    (cx : Nat.card X=p^4) (rq : Nat.card (X ⧸ frattini X)=p^3) : HasPresentation X 3 7 := by
  by_cases ab : ∀ x y : X, x*y=y*x
  · obtain ⟨tag,A,hX⟩ := layer_exists (d:=2) odd X cx rq
    subst X
    exact layer_present A ab
  · exact noncomm_rank_three_seven X cx rq ab

end Erdos1160Certificate.Cube

-- Source module RankTwo41
namespace Erdos1160Certificate.Upper
open OfficialCount Cube

theorem transferCentralSet {A B : FiniteGrp.{0}} (e : A ≃* B) (p : ℕ) :
    centralFrattiniOver A p ⊆ centralFrattiniOver B p := by
  rintro _ ⟨X,⟨π,sur,card,cen,fr⟩,rfl⟩
  let τ := e.toMonoidHom.comp π
  have ker : τ.ker = π.ker := by
    ext g
    change e (π g)=1 ↔ π g=1
    exact map_eq_one_iff e e.injective
  exact ⟨X,⟨τ,e.surjective.comp sur,ker ▸ card,ker ▸ cen,ker ▸ fr⟩,rfl⟩

abbrev CubicTagModels (k : Fin 3) := {A : NormalModel 3 k //
  Nat.card A.grp=27 ∧ Nat.card (A.grp ⧸ frattini A.grp)=9}

noncomputable def rank2Slice (k : Fin 3) : Set IsoClass := by
  classical
  exact if h : Nonempty (CubicTagModels k) then centralFrattiniOver h.some.val.grp 3 else ∅

theorem rank2Slice_mem {k : Fin 3} (A : CubicTagModels k) :
    centralFrattiniOver A.val.grp 3 ⊆ rank2Slice k := by
  classical
  have h : Nonempty (CubicTagModels k) := ⟨A⟩
  simp only [rank2Slice,dif_pos h]
  exact transferCentralSet (model_equiv A.val h.some.val).some 3

theorem rank_two_41_of_tag0
    (tag0 : ∀ A : NormalModel 3 0, Nat.card A.grp=27 →
      Nat.card (A.grp ⧸ frattini A.grp)=9 → (centralFrattiniOver A.grp 3).ncard ≤ 24) :
    (rankClasses 3 4 2).ncard ≤ 41 := by
  classical
  have cover : rankClasses 3 4 2 ⊆ ⋃ k : Fin 3, rank2Slice k := by
    intro x hx
    obtain ⟨q, hm⟩ := Set.mem_iUnion.mp (rank_classes_cover (p:=3) (a:=3) (d:=2) (by decide) (by decide) hx)
    have cs := (rankRep_spec q).1
    obtain ⟨k,A,hA⟩ := model_exists (rankRep q) (by decide : Odd 3) cs.1 cs.2
    refine Set.mem_iUnion.mpr ⟨k,?_⟩
    let cond (G : FiniteGrp.{0}) := Nat.card G=27 ∧ Nat.card (G ⧸ frattini G)=9
    have ca : cond A.grp := (congrArg cond hA).mpr cs
    apply rank2Slice_mem (A:=⟨A,ca⟩)
    exact (congrArg (fun X : FiniteGrp.{0} => x ∈ centralFrattiniOver X 3) hA).mpr hm
  have fin (k) : (rank2Slice k).Finite := by
    unfold rank2Slice; split <;> first | apply centralFrattiniOver_finite | exact Set.finite_empty
  let cap : Fin 3 → ℕ := ![24,13,4]
  have bounds (k : Fin 3) : (rank2Slice k).ncard ≤ cap k := by
    unfold rank2Slice
    split_ifs with h
    · fin_cases k
      · exact tag0 h.some.val h.some.property.1 h.some.property.2
      · exact abelian_tag_fiber h.some.val
      · exact (central_projective_fiber (p:=3) (by decide) (tag_two_presentation h.some.val)).trans_eq (by decide)
    · simp
  calc
    _ ≤ (⋃ k, rank2Slice k).ncard := Set.ncard_le_ncard cover (Set.finite_iUnion fin)
    _ ≤ ∑ k, (rank2Slice k).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ k, cap k := Finset.sum_le_sum (fun k _ => bounds k)
    _ = 41 := by decide

theorem order243_from_41_and_four
    (r42 : (rankClasses 3 4 2).ncard ≤ 41)
    (r43 : (rankClasses 3 4 3).ncard ≤ 4) :
    (classesOfOrder 243).ncard ≤ (classesOfOrder 256).ncard := by
  let C a d := (rankClasses 3 a d).ncard
  have r2 : C 5 2 ≤ C 4 2 * ((3^6-1)/(3-1)) := projective_rank_step (by decide)
    (by decide) (Cube.rank_two_fourth_presentation (p:=3) (by decide))
  have r3 : C 5 3 ≤ C 4 3 * ((3^7-1)/(3-1)) := projective_rank_step (by decide)
    (by decide) (Cube.rank_three_seven (p:=3) (by decide))
  have r4 : C 5 4 ≤ 2*3^6 := Cube.first_central_count (p:=3) (by decide) 3
  have r1 : C 5 1 ≤ 1 := rank_one_count (p:=3) 5
  have r5 : C 5 5 ≤ 1 := rank_full_count (p:=3) 5
  have sum := all_classes_le_rank_sum (p:=3) (a:=5) (by decide)
  change _ ≤ ∑ d ∈ Finset.Icc 1 5, C 5 d at sum
  rw [show Finset.Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) by decide] at sum
  simp at sum
  norm_num at r2 r3 r4 sum
  change C 4 2 ≤ 41 at r42
  change C 4 3 ≤ 4 at r43
  have lo := SharpBinary.lower256
  omega

end Erdos1160Certificate.Upper

-- Source module SignedLayers
namespace Erdos1160Certificate.Cube.SignedLayers
open Upper OfficialCount
open scoped commutatorElement

def rev {G : Type*} [Group G] (s : Bool) (x : G) := if s then x⁻¹ else x

private theorem rev_comp {G : Type*} [Group G] (a b : Bool) (x : G) :
    rev a (rev b x) = rev (a ^^ b) x := by cases a <;> cases b <;> simp [rev]

theorem rev_comm {G : Type*} [Group G] (s t : Bool) (a b : G)
    (hc : ⁅a,b⁆ ∈ Subgroup.center G) :
    ⁅rev s a, rev t b⁆ = rev (s ^^ t) ⁅a,b⁆ := by
  have negR (u v : G) (h : ⁅u,v⁆ ∈ Subgroup.center G) : ⁅u,v⁻¹⁆ = ⁅u,v⁆⁻¹ := by
    simpa using comm_zpow_right u v h (-1)
  have negL : ⁅a⁻¹,b⁆ = ⁅a,b⁆⁻¹ := by
    have hba : ⁅b,a⁆ ∈ Subgroup.center G :=
      (commutatorElement_inv a b) ▸ (Subgroup.center G).inv_mem hc
    calc
      _ = ⁅b,a⁻¹⁆⁻¹ := (commutatorElement_inv b a⁻¹).symm
      _ = ⁅b,a⁆ := by rw [negR b a hba, inv_inv]
      _ = _ := (commutatorElement_inv a b).symm
  cases s <;> cases t
  · rfl
  · exact negR a b hc
  · exact negL
  · simpa [rev,negL] using negR a⁻¹ b (negL ▸ (Subgroup.center G).inv_mem hc)

def position (i j : Fin 3) (h : i<j) : TriSlot 2 :=
  ⟨(⟨i.val,by omega⟩,⟨j.val-1,by omega⟩),by change i.val≤j.val-1; omega⟩

def signTag (s : Fin 3 → Bool) (v : TriSlot 2 → C 3) (t : TriSlot 2) : C 3 :=
  rev (s 0 ^^ (s (t.val.1.castSucc) ^^ s (t.val.2.succ))) (v t)

theorem signed_layer {t : Bool × (TriSlot 2 → C 3)} (A : Layer 3 2 t)
    (cx : Nat.card A.grp=3^4) (rq : Nat.card (A.grp ⧸ frattini A.grp)=3^3)
    (s : Fin 3 → Bool) : ∃ B : Layer 3 2 (t.1, signTag s t.2), B.grp=A.grp := by
  let y (j : Fin 3) := rev (s j) (A.y j)
  let z := rev (s 0) A.z
  have ho : orderOf z=3 := by cases hz : s 0 <;> simp [z,rev,hz,A.ord]
  have cz : z ∈ Subgroup.center A.grp := by
    cases h : s 0
    · simpa [z,rev,h] using A.cen
    · simpa [z,rev,h] using (Subgroup.center A.grp).inv_mem A.cen
  have hgen : Function.Surjective (FreeGroup.lift y) := by
    apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
    apply top_unique
    rw [← FreeGroup.lift_surjective_iff_closure_range_eq_top.mp A.gen]
    apply (Subgroup.closure_le _).mpr
    rintro g ⟨i,rfl⟩
    have h := Subgroup.subset_closure (Set.mem_range_self (f:=y) i)
    cases hsi : s i
    · simpa [y,rev,hsi] using h
    · simpa [y,rev,hsi] using h
  obtain ⟨qp,qc⟩ := FrattiniGenerators.elementary_quotient (IsPGroup.of_card (p:=3) cx)
  refine ⟨⟨A.grp, y, z, ho, cz, hgen,
    tuple_ker_le (K:=frattini A.grp) qp qc rq y hgen, ?_, ?_⟩,rfl⟩
  · intro i
    by_cases hi : i=0
    · subst i
      cases h : s 0 <;> cases ht : t.1 <;> simp [rev,y,z,h,ht,A.powers]
    · cases h : s i <;> simp [rev,y,z,h,hi,A.powers]
  · intro i j h
    let k := position i j h
    have he := A.comm i j h
    change cyclicIncl A.z A.ord (t.2 k) = ⁅A.y i,A.y j⁆ at he
    have hj : k.val.2.succ=j := by apply Fin.ext; change j.val-1+1=j.val; omega
    have hi : k.val.1.castSucc=i := rfl
    have cent : ⁅A.y i,A.y j⁆ ∈ Subgroup.center A.grp := by
      rw [← he]
      exact (Subgroup.center A.grp).pow_mem A.cen _
    change cyclicIncl z ho (signTag s t.2 k)=⁅y i,y j⁆
    rw [show ⁅y i,y j⁆ = rev (s i ^^ s j) ⁅A.y i,A.y j⁆ from rev_comm _ _ _ _ cent, ←he]
    simp only [signTag,hi,hj]
    have hz (u : C 3) : cyclicIncl z ho u = rev (s 0) (cyclicIncl A.z A.ord u) := by
      cases h : s 0 <;> simp [z,rev,h,cyclicIncl,inv_pow]
    rw [hz]
    cases h0 : s 0 <;> cases hs : s i ^^ s j <;> simp [rev]

end Erdos1160Certificate.Cube.SignedLayers

-- Source module HeisenbergSigned
namespace Erdos1160Certificate.Cube.HeisenbergSigned
open OfficialCount Upper SignedLayers Subgroup
open scoped commutatorElement

private abbrev W := cubeFour 3 0
private abbrev N := Subgroup.normalClosure (Set.range W)
private abbrev V := Fin 4 → C 3

private def sTag (s t : Bool) (v : V) : V := ![rev s (v 0),rev t (v 1),rev t (v 2),rev s (v 3)]
private def posPair (a b : C 3) : Bool :=
  if a.toAdd.val = 0 then decide (b.toAdd.val ≤ 1) else decide (a.toAdd.val=1)
private def stable (v : V) : Bool :=
  posPair (v 0) (v 3) && posPair (v 1) (v 2) && decide (v ≠ 1)
private abbrev T := {v : V // stable v = true}

private theorem count_tags : Fintype.card T=24 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem choose_signs : ∀ v : V, v≠1 → ∃ s t : Bool, stable (sTag s t v) = true := by decide +kernel

private structure Mark (v : V) where
  grp : FiniteGrp.{0}
  F : F2 →* grp
  onto : Function.Surjective F
  ker : F.ker ≤ N
  incl : C 3 →* grp
  inj : Function.Injective incl
  cent : ∀ c, incl c ∈ Subgroup.center grp
  defects : ∀ i, incl (v i) = F (W i)

private theorem same {v : V} (A B : Mark v) : Nonempty (A.grp ≃* B.grp) := by
  apply CentralDefect.same_defects _ _ A.onto B.onto A.incl B.incl A.inj B.inj A.cent B.cent
    (Set.range W) A.ker B.ker
  rintro _ ⟨i,rfl⟩
  exact ⟨v i,A.defects i,B.defects i⟩

private theorem map_rev {G H : Type*} [Group G] [Group H] (π : G →* H) (s : Bool) (x : G) :
    π (rev s x) = rev s (π x) := by cases s <;> simp [rev]

private theorem rev_pow {G : Type*} [Group G] (s : Bool) (x : G) (j : ℕ) :
    (rev s x)^j = rev s (x^j) := by cases s <;> simp [rev,inv_pow]

private theorem rev_gen {G : Type*} [Group G] {x y : G} (gen : Generates x y) (s t : Bool) :
    Generates (rev s x) (rev t y) := by
  intro L a b
  apply gen L
  · cases s <;> simpa [rev] using a
  · cases t <;> simpa [rev] using b

private theorem signed_model (A : NormalModel 3 0) (cg : Nat.card A.grp=27)
    (rq : Nat.card (A.grp ⧸ frattini A.grp)=9) (s t : Bool) :
    ∃ B : NormalModel 3 0, ∃ e : B.grp ≃* A.grp, e B.x = rev s A.x ∧ e B.y = rev t A.y := by
  have zc : ⁅A.x,A.y⁆ ∈ Subgroup.center A.grp := by simpa [A.comm] using A.cen
  have gen := rev_gen A.gen s t
  obtain ⟨qp,qc⟩ := FrattiniGenerators.elementary_quotient (IsPGroup.of_card (p:=3) (n:=3) cg)
  have kl := tuple_ker_le (K:=frattini A.grp) qp qc (show Nat.card (A.grp ⧸ frattini A.grp)=3^2 from rq)
    (pair (rev s A.x) (rev t A.y)) (lift_surj gen)
  refine ⟨⟨A.grp,rev s A.x,rev t A.y,rev (s ^^ t) A.z,gen,?_,?_,kl,?_,?_,?_⟩,
    MulEquiv.refl _,rfl,rfl⟩
  · cases e : s ^^ t <;> simp [rev,A.ord]
  · cases e : s ^^ t
    · exact A.cen
    · exact (Subgroup.center A.grp).inv_mem A.cen
  · cases s <;> simp [rev,A.fst,inv_pow]
  · cases t <;> simp [rev,A.snd,inv_pow]
  · rw [rev_comm s t A.x A.y zc, A.comm]; simp

private theorem comm_same_mod {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
    (central : π.ker ≤ Subgroup.center G) {x y : G} (h : π x=π y) (z : G) :
    ⁅x,z⁆=⁅y,z⁆ := by
  have f : x/y ∈ π.ker := by change π (x/y)=1; simp [map_div,h]
  have comm (b : G) : Commute (x/y) b := (Subgroup.mem_center_iff.mp (central f) b).symm
  calc
    _ = ⁅(x/y)*y,z⁆ := by rw [div_mul_cancel]
    _ = _ := by rw [commutatorElement_mul_left_eq_conj_mul,(comm ⁅y,z⁆).eq, mul_inv_cancel_right,
      commutatorElement_eq_one_iff_commute.mpr (comm z),mul_one]


private def signals {G : Type*} [Group G] (x y : G) : Fin 4 → G :=
  ![x^3,y^3,⁅⁅x,y⁆,x⁆,⁅⁅x,y⁆,y⁆]

private theorem evalW {G : Type*} [Group G] (x y : G) (i : Fin 4) :
    FreeGroup.lift (pair x y) (W i) = signals x y i := by
  fin_cases i <;> simp [W,cubeFour,cubeWord,cubeU,cubeV,signals,pair,map_commutatorElement]

private theorem signed_defects {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
    (inc : C 3 →* G) (v : V) (x y : G) (s t : Bool) (hc : π.ker ≤ Subgroup.center G)
    (hcQ : ⁅π x,π y⁆ ∈ Subgroup.center Q)
    (inclCent : ∀ z, inc z ∈ Subgroup.center G)
    (data : ∀ i, inc (v i)=signals x y i) :
    ∀ i, inc (sTag s t v i) = signals (rev s x) (rev t y) i := by
  have wc : π ⁅rev s x,rev t y⁆ = π (rev (s ^^ t) ⁅x,y⁆) := by
    simp only [map_commutatorElement,map_rev,rev_comm _ _ _ _ hcQ]
  have cx : ⁅⁅x,y⁆,x⁆ ∈ Subgroup.center G := by
    change signals x y 2 ∈ Subgroup.center G
    rw [←data]; exact inclCent _
  have cy : ⁅⁅x,y⁆,y⁆ ∈ Subgroup.center G := by
    change signals x y 3 ∈ Subgroup.center G
    rw [←data]; exact inclCent _
  have bits1 : ((s ^^ t) ^^ s) = t := by cases s <;> cases t <;> rfl
  have bits2 : ((s ^^ t) ^^ t) = s := by cases s <;> cases t <;> rfl
  intro i
  fin_cases i
  · exact (map_rev inc s (v 0)).trans ((congrArg (rev s) (data 0)).trans (rev_pow s x 3).symm)
  · exact (map_rev inc t (v 1)).trans ((congrArg (rev t) (data 1)).trans (rev_pow t y 3).symm)
  · change inc (rev t (v 2))=⁅⁅rev s x,rev t y⁆,rev s x⁆
    rw [comm_same_mod π hc wc,rev_comm _ _ _ _ cx,bits1,map_rev,data]
    rfl
  · change inc (rev s (v 3))=⁅⁅rev s x,rev t y⁆,rev t y⁆
    rw [comm_same_mod π hc wc,rev_comm _ _ _ _ cy,bits2,map_rev,data]
    rfl

private theorem normal_mark (A : NormalModel 3 0) (cg : Nat.card A.grp=27)
    (rq : Nat.card (A.grp ⧸ frattini A.grp)=9)
    (X : FiniteGrp.{0}) (π : X →* A.grp) (surj : Function.Surjective π)
    (ck : Nat.card π.ker=3) (center : π.ker ≤ Subgroup.center X) (fr : π.ker ≤ frattini X) :
    ∃ t : T, ∃ B : Mark t.val, B.grp=X := by
  let fQ := FreeGroup.lift (pair A.x A.y)
  obtain ⟨gen,onto,comp⟩ := RankLift.lift_free_surjection_of_epi π surj fr fQ (lift_surj A.gen)
  let x := gen 0
  let y := gen 1
  let F := FreeGroup.lift (pair x y)
  have eqPair : pair x y = gen := by funext i; fin_cases i <;> simp [pair,x,y]
  have hF : Function.Surjective F := by simpa only [F,eqPair] using onto
  have eqF : π.comp F = fQ := by simpa only [F,eqPair] using comp
  have px : π x = A.x := by
    simpa [F,fQ,pair,cubeU,cubeV] using DFunLike.congr_fun eqF cubeU
  have py : π y = A.y := by
    simpa [F,fQ,pair,cubeU,cubeV] using DFunLike.congr_fun eqF cubeV
  let e : C 3 ≃* π.ker := mulEquivOfPrimeCardEq (Nat.card_zmod 3) ck
  let inc := π.ker.subtype.comp e.toMonoidHom
  have mem (i) : F (W i) ∈ π.ker := by
    change (π.comp F) (W i)=1
    rw [eqF]
    change W i ∈ (FreeGroup.lift (pair A.x A.y)).ker
    rw [←four_exact A]
    exact Subgroup.subset_normalClosure (Set.mem_range_self (f:=W) _)
  let v : V := fun i => e.symm ⟨_,mem i⟩
  have data (i) : inc (v i)=signals x y i := by
    have h := congrArg Subtype.val (e.apply_symm_apply (⟨_,mem i⟩:π.ker))
    exact h.trans (evalW x y i)
  have nz : v ≠ 1 := by
    intro zero
    have kills : N ≤ F.ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i,rfl⟩
      change F (W i) = 1
      have eq := congrArg inc (congrFun zero i)
      rw [data] at eq
      exact (evalW x y i).trans (eq.trans inc.map_one)
    have bot : π.ker=⊥ := by
      apply (Subgroup.eq_bot_iff_forall π.ker).mpr
      intro u hu
      obtain ⟨w,rfl⟩ := hF u
      apply kills
      rw [show N=fQ.ker from four_exact A,←eqF]
      exact hu
    rw [bot,Subgroup.card_bot] at ck
    omega
  obtain ⟨s,t,hst⟩ := choose_signs v nz
  obtain ⟨D,eD,hxD,hyD⟩ := signed_model A cg rq s t
  let F' := FreeGroup.lift (pair (rev s x) (rev t y))
  have gen' : Generates x y := by
    intro L hx hy
    apply top_unique
    rw [←FreeGroup.lift_surjective_iff_closure_range_eq_top.mp hF]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp [pair,hx,hy]
  have onto' : Function.Surjective F' := lift_surj (rev_gen gen' s t)
  have hdmap : (eD.symm.toMonoidHom.comp π).comp F' = FreeGroup.lift (pair D.x D.y) := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [F',pair,map_rev,px,py,←hxD,←hyD]
  have cenQ : ⁅π x, π y⁆ ∈ Subgroup.center A.grp := by simpa [px,py,A.comm] using A.cen
  have transport := signed_defects π inc v x y s t center cenQ (fun k => center (e k).property) data
  refine ⟨⟨sTag s t v,hst⟩,⟨X,F',onto',?_,inc,Subtype.val_injective.comp e.injective,
    fun k => center (e k).property,fun i => (transport i).trans (evalW _ _ _).symm⟩,rfl⟩
  rw [show N = (FreeGroup.lift (pair D.x D.y)).ker from four_exact D,←hdmap]
  intro w hw
  change (eD.symm.toMonoidHom.comp π) (F' w)=1
  rw [show F' w = 1 from hw,map_one]

theorem tag_zero_fiber (A : NormalModel 3 0) (cg : Nat.card A.grp=27)
    (rq : Nat.card (A.grp ⧸ frattini A.grp)=9) :
    (centralFrattiniOver A.grp 3).ncard ≤ 24 := by
  classical
  let decode (t:T) : IsoClass := if h : Nonempty (Mark t.val) then classOf h.some.grp else classOf (FiniteGrp.of Unit)
  have cover : centralFrattiniOver A.grp 3 ⊆ Set.range decode := by
    rintro _ ⟨X,⟨π,hp,ck,cen,fr⟩,rfl⟩
    obtain ⟨t,B,rfl⟩ := normal_mark A cg rq X π hp ck cen fr
    let h : Nonempty (Mark t.val) := ⟨B⟩
    refine ⟨t,?_⟩
    simp only [decode,dif_pos h]
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv (same h.some B).some)
  exact (Set.ncard_le_ncard cover (Set.finite_range _)).trans (by
    simpa only [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, count_tags] using
      (Set.ncard_image_le (f:=decode) (s:=Set.univ)))

end Erdos1160Certificate.Cube.HeisenbergSigned

-- Source module RankTwo41Closed
namespace Erdos1160Certificate.Upper

theorem rank_two_41 : (rankClasses 3 4 2).ncard ≤ 41 :=
  rank_two_41_of_tag0 Cube.HeisenbergSigned.tag_zero_fiber

end Erdos1160Certificate.Upper

-- Source module SignedLayerCount
namespace Erdos1160Certificate.Cube.SignedLayers
open Upper OfficialCount
open scoped commutatorElement

def canonical (v : TriSlot 2 → Bool) := fun i => Multiplicative.ofAdd (if v i then 1 else 0 : ZMod 3)

set_option maxRecDepth 4096 in
private theorem sign_choices (v : TriSlot 2 → C 3) :
    ∃ s : Fin 3 → Bool, ∃ b : TriSlot 2 → Bool, signTag s v = canonical b := by
  have code (a b c : C 3) : ∃ x y z : Bool,
      (rev y a).toAdd.val ≤ 1 ∧ (rev z b).toAdd.val ≤ 1 ∧ (rev (x ^^ (y ^^ z)) c).toAdd.val ≤ 1 := by
    revert a b c
    decide +kernel
  let p01 : TriSlot 2 := ⟨(0,0),le_rfl⟩
  let p02 : TriSlot 2 := ⟨(0,1),by decide⟩
  let p12 : TriSlot 2 := ⟨(1,1),le_rfl⟩
  obtain ⟨x,y,z,ha,hb,hc⟩ := code (v p01) (v p02) (v p12)
  let s : Fin 3 → Bool := ![x,y,z]
  let b := fun t => decide ((signTag s v t).toAdd.val=1)
  refine ⟨s,b,?_⟩
  funext t
  have binary : (signTag s v t).toAdd.val ≤ 1 := by
    have ee : t = p01 ∨ t = p02 ∨ t = p12 := by revert t; decide +kernel
    rcases ee with e|e|e <;> subst t
    · simpa [signTag,s,p01,Bool.xor_assoc] using ha
    · simpa [signTag,s,p02,Bool.xor_assoc] using hb
    · simpa [signTag,s,p12] using hc
  apply Multiplicative.toAdd.injective
  apply ZMod.val_injective 3
  change (signTag s v t).toAdd.val = (if b t then 1 else 0 : ZMod 3).val
  by_cases h1 : (signTag s v t).toAdd.val=1
  · simp [b,h1,ZMod.val_one'' (by decide : 3 ≠ 1)]
  · have h0 : (signTag s v t).toAdd.val=0 := by omega
    simp [b,h0]

/-- This is the public interface of the layer reconstruction argument:
the two power normalizations and every strict commutator agree. -/
theorem same_layer {tag : Bool × (TriSlot 2 → C 3)}
    (A B : Layer 3 2 tag) : Nonempty (A.grp ≃* B.grp) := by
  apply CentralDefect.same_defects _ _ A.gen B.gen
    (cyclicIncl _ A.ord) (cyclicIncl _ B.ord) (cyclicIncl_inj _ _) (cyclicIncl_inj _ _)
    (fun c => (Subgroup.center A.grp).pow_mem A.cen c.toAdd.val)
    (fun c => (Subgroup.center B.grp).pow_mem B.cen c.toAdd.val)
    (Set.range (ElementaryPresentation.relation 3 3)) A.ker_le B.ker_le
  rintro _ ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
  change i≤j at hij
  by_cases h : i=j
  · subst j
    by_cases ht : i=0 ∧ tag.1=true
    · refine ⟨Multiplicative.ofAdd 1,?_,?_⟩ <;>
        simp [ElementaryPresentation.relation,cyclicIncl, ZMod.val_one'' (by decide : 3≠1),A.powers,B.powers,ht]
    · refine ⟨1,?_,?_⟩ <;> simp [ElementaryPresentation.relation,A.powers,B.powers,ht]
  · have lt : i<j := by omega
    have aa := A.comm i j lt
    have bb := B.comm i j lt
    change cyclicIncl A.z A.ord (tag.2 (position i j lt)) = _ at aa
    change cyclicIncl B.z B.ord (tag.2 (position i j lt)) = _ at bb
    exact ⟨tag.2 (position i j lt),by simpa [ElementaryPresentation.relation,h,map_commutatorElement] using aa,
      by simpa [ElementaryPresentation.relation,h,map_commutatorElement] using bb⟩

theorem rank3_order81 : (rankClasses 3 4 3).ncard ≤ 16 := by
  classical
  let T := Bool × (TriSlot 2 → Bool)
  let tag (t : T) := (t.1, canonical t.2)
  let decode (t : T) : IsoClass := if h : Nonempty (Layer 3 2 (tag t)) then classOf h.some.grp
    else classOf (FiniteGrp.of Unit)
  have inc : rankClasses 3 4 3 ⊆ decode '' Set.univ := by
    rintro _ ⟨X,⟨cx,rq⟩,rfl⟩
    obtain ⟨t,A,rfl⟩ := layer_exists (p:=3) (d:=2) (by decide) X cx rq
    obtain ⟨s,b,hb⟩ := sign_choices t.2
    obtain ⟨B,hB⟩ := signed_layer A cx rq s
    have ex : ∃ D : Layer 3 2 (tag (t.1,b)), D.grp=A.grp := by
      change ∃ D : Layer 3 2 (t.1,canonical b), D.grp=A.grp
      rw [←hb]; exact ⟨B,hB⟩
    obtain ⟨D,hD⟩ := ex
    let h : Nonempty (Layer 3 2 (tag (t.1,b))) := ⟨D⟩
    refine ⟨(t.1,b),Set.mem_univ _,?_⟩
    simp only [decode,dif_pos h]
    rw [←hD]
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv (same_layer h.some D).some)
  apply (Set.ncard_le_ncard inc (Set.finite_univ.image _)).trans
    ((Set.ncard_image_le (s:=Set.univ) (f:=decode)).trans ?_)
  simp [T, Nat.card_eq_fintype_card, card_triSlot]

end Erdos1160Certificate.Cube.SignedLayers

-- Source module LayerPatterns
namespace Erdos1160Certificate.Cube.SignedLayers
open OfficialCount Upper
def pattern (i : Fin 4) : Bool × (TriSlot 2 → C 3) :=
  (decide (i≠0), fun s =>
    if ((i=0 ∨ i=2) ∧ s.val.1=0 ∧ s.val.2=0) ∨
       (i=3 ∧ s.val.1=1 ∧ s.val.2=1) then Multiplicative.ofAdd (1:ZMod 3) else 1)

theorem four_tags (h : ∀ X : FiniteGrp.{0}, Nat.card X=3^4 →
    Nat.card (X ⧸ frattini X)=3^3 → ∃ i : Fin 4, ∃ A : Layer 3 2 (pattern i), A.grp=X) :
    (rankClasses 3 4 3).ncard ≤ 4 := by
  classical
  let T (i : Fin 4) := Layer 3 2 (pattern i)
  let decode (i : Fin 4) : IsoClass := if e : Nonempty (T i) then classOf e.some.grp else classOf (FiniteGrp.of Unit)
  have sub : rankClasses 3 4 3 ⊆ Set.range decode := by
    rintro _ ⟨X,⟨hc,hq⟩,rfl⟩
    obtain ⟨i,A,rfl⟩ := h X hc hq
    let e : Nonempty (T i) := ⟨A⟩
    refine ⟨i,?_⟩
    simp only [decode,dif_pos e]
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv (same_layer e.some A).some)
  exact (Set.ncard_le_ncard sub (Set.finite_range _)).trans (by
    simpa only [Set.image_univ, Set.ncard_univ, Nat.card_fin] using
      (Set.ncard_image_le (f:=decode) (s:=Set.univ)))

end Erdos1160Certificate.Cube.SignedLayers

-- Source module LayerShears
namespace Erdos1160Certificate.Cube.SignedLayers
open Upper
open scoped commutatorElement

abbrev Tag := Bool × (TriSlot 2 → C 3)

def entry (v : TriSlot 2 → C 3) (i j : Fin 3) : C 3 :=
  if h : i < j then v (position i j h) else if h : j < i then (v (position j i h))⁻¹ else 1

theorem entry_spec {t : Tag} (A : Layer 3 2 t) (i j : Fin 3) :
    cyclicIncl A.z A.ord (entry t.2 i j) = ⁅A.y i,A.y j⁆ := by
  by_cases h : i < j
  · rw [entry,dif_pos h]; exact A.comm i j h
  · by_cases h' : j < i
    · simp only [entry,dif_neg h,dif_pos h',map_inv]
      rw [←commutatorElement_inv (g₁:=A.y j) (g₂:=A.y i)]
      exact congrArg Inv.inv (A.comm j i h')
    · have eq : i=j := by omega
      subst j
      simp [entry]

theorem comm_central {t : Tag} (A : Layer 3 2 t) (i j : Fin 3) :
    ⁅A.y i,A.y j⁆ ∈ Subgroup.center A.grp := by
  rw [←entry_spec A]
  exact (Subgroup.center A.grp).pow_mem A.cen _

/-- Right-multiply generator j by generator i. -/
def shearTag (i j : Fin 3) (v : TriSlot 2 → C 3) (s : TriSlot 2) : C 3 :=
  let a := s.val.1.castSucc
  let b := s.val.2.succ
  if a=j then v s * entry v i b else if b=j then v s * entry v a i else v s

theorem shear_layer {t : Tag} (A : Layer 3 2 t)
    (cx : Nat.card A.grp=3^4) (rq : Nat.card (A.grp ⧸ frattini A.grp)=3^3)
    (i j : Fin 3) (ne : i≠j) (enabled : i≠0 ∨ t.1=false) :
    ∃ B : Layer 3 2 (t.1, shearTag i j t.2), B.grp=A.grp := by
  let y (k : Fin 3) := if k=j then A.y j * A.y i else A.y k
  have unchanged : y i = A.y i := by simp [y,ne]
  have newj : y j = A.y j * A.y i := by simp [y]
  have gen : Function.Surjective (FreeGroup.lift y) := by
    apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
    apply top_unique
    rw [← FreeGroup.lift_surjective_iff_closure_range_eq_top.mp A.gen]
    let L := Subgroup.closure (Set.range y)
    have mem (k) : y k ∈ L := Subgroup.subset_closure (Set.mem_range_self k)
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨k,rfl⟩
    change A.y k ∈ L
    by_cases h : k=j
    · subst k
      have hc := L.mul_mem (mem j) (L.inv_mem (mem i))
      rw [unchanged,newj] at hc
      simpa only [mul_inv_cancel_right] using hc
    · simpa only [y,if_neg h] using mem k
  obtain ⟨qp,qc⟩ := FrattiniGenerators.elementary_quotient (IsPGroup.of_card (p:=3) cx)
  refine ⟨⟨A.grp,y,A.z,A.ord,A.cen,gen,tuple_ker_le qp qc rq y gen,?_,?_⟩,rfl⟩
  · intro k
    by_cases h : k=j
    · subst k
      let w := ⁅A.y i,A.y j⁆
      have wc : w ∈ Subgroup.center A.grp := comm_central A i j
      have hmove : A.y i * A.y j = w*(A.y j*A.y i) := by simp [w,commutatorElement_def,mul_assoc]
      have w3 : w^3=1 := by
        have hz : A.z^3=1 := by simpa only [A.ord] using pow_orderOf_eq_one A.z
        have wv : w=A.z^(entry t.2 i j).toAdd.val := (entry_spec A i j).symm
        rw [wv,pow_right_comm,hz,one_pow]
      have hi : A.y i^3=1 := by
        rcases enabled with hi|ht
        · simp [A.powers,hi]
        · simp [A.powers,ht]
      rw [newj,class_two_power _ _ w hmove wc 3,show Nat.choose 3 2=3 by decide,w3,hi,one_mul,mul_one]
      exact A.powers j
    · simpa only [y,if_neg h] using A.powers k
  · intro a b h
    let pos := position a b h
    have lo : pos.val.1.castSucc=a := rfl
    have hi : pos.val.2.succ=b := by apply Fin.ext; change b.val-1+1=b.val; omega
    have eq0 : cyclicIncl A.z A.ord (t.2 pos)=⁅A.y a,A.y b⁆ := A.comm a b h
    change cyclicIncl _ _ (shearTag i j t.2 pos) = ⁅y a,y b⁆
    simp only [shearTag,lo,hi]
    by_cases ha : a=j
    · have hb : b≠j := by omega
      rw [if_pos ha,map_mul,eq0,entry_spec A]
      simp only [y,if_true,if_neg hb,ha]
      rw [commutatorElement_mul_left_eq_conj_mul, (show Commute (A.y j) ⁅A.y i,A.y b⁆ from Subgroup.mem_center_iff.mp (comm_central A i b) (A.y j)).mul_inv_cancel]
      exact Subgroup.mem_center_iff.mp (comm_central A i b) ⁅A.y j,A.y b⁆
    · rw [if_neg ha]
      by_cases hb : b=j
      · rw [if_pos hb,map_mul,eq0,entry_spec A]
        simp only [y,if_neg ha,if_true,hb]
        rw [commutatorElement_mul_right_eq_mul_conj]
        have ce : Commute (A.y j) ⁅A.y a,A.y i⁆ := Subgroup.mem_center_iff.mp (comm_central A a i) (A.y j)
        simp only [mul_assoc] at ⊢
        rw [←mul_assoc (A.y j), ce.mul_inv_cancel]
      · simpa only [if_neg hb,y,if_neg ha] using eq0

end Erdos1160Certificate.Cube.SignedLayers

-- Source module LayerPathPlan
namespace Erdos1160Certificate.Cube.SignedLayers

def plan (flag : Bool) (k : Fin 27) : List ℕ × Fin 4 :=
  let entries : List (List ℕ × Fin 4) := if flag then [
      ([], 1),
      ([], 2),
      ([6], 2),
      ([5, 3, 3], 2),
      ([3, 3], 2),
      ([3, 6], 2),
      ([5, 5, 3], 2),
      ([3], 2),
      ([5, 3], 2),
      ([], 3),
      ([4], 3),
      ([4, 4], 3),
      ([2, 2], 3),
      ([2, 2, 4], 3),
      ([3, 4, 4], 3),
      ([2], 3),
      ([2, 4], 3),
      ([2, 4, 4], 3),
      ([6], 3),
      ([4, 4, 6], 3),
      ([4, 6], 3),
      ([2, 6], 3),
      ([2, 4, 4, 6], 3),
      ([2, 4, 6], 3),
      ([6, 2], 3),
      ([5, 6, 2], 3),
      ([4, 6, 2], 3)] else [
      ([], 0),
      ([], 0),
      ([6], 0),
      ([5, 3, 3], 0),
      ([3, 3], 0),
      ([3, 6], 0),
      ([5, 5, 3], 0),
      ([3], 0),
      ([5, 3], 0),
      ([4, 4, 1], 0),
      ([1], 0),
      ([4, 1], 0),
      ([4, 3, 4, 1], 0),
      ([1, 3, 3], 0),
      ([3, 4, 1], 0),
      ([0, 5, 5, 3], 0),
      ([0, 3], 0),
      ([0, 5, 3], 0),
      ([4, 1, 1], 0),
      ([1, 1], 0),
      ([1, 6], 0),
      ([0, 5, 3, 3], 0),
      ([0, 3, 3], 0),
      ([0, 3, 6], 0),
      ([4, 0, 0, 3], 0),
      ([0, 0, 3], 0),
      ([1, 5, 3], 0)]
  entries[k.val]?.getD ([],0)

end Erdos1160Certificate.Cube.SignedLayers

-- Source module LayerPaths
namespace Erdos1160Certificate.Cube.SignedLayers

private def p0 : TriSlot 2 := ⟨(0,0),by decide⟩
private def p1 : TriSlot 2 := ⟨(0,1),by decide⟩
private def p2 : TriSlot 2 := ⟨(1,1),by decide⟩

def encode (v : TriSlot 2 → C 3) : Fin 27 :=
  ⟨(v p0).toAdd.val + 3*(v p1).toAdd.val + 9*(v p2).toAdd.val, by
    have := (v p0).toAdd.val_lt; have := (v p1).toAdd.val_lt; have := (v p2).toAdd.val_lt
    omega⟩

def unpack (k : Fin 27) (s : TriSlot 2) : C 3 := Multiplicative.ofAdd
  (if s.val.1=1 then ((k.val/9 : ℕ) : ZMod 3)
   else if s.val.2=1 then ((k.val/3 : ℕ) : ZMod 3)
   else (k.val : ZMod 3))

theorem unpack_encode (v : TriSlot 2 → C 3) : unpack (encode v) = v := by
  funext s
  have h0 := (v p0).toAdd.val_lt
  have h1 := (v p1).toAdd.val_lt
  have h2 := (v p2).toAdd.val_lt
  have cases : s=p0 ∨ s=p1 ∨ s=p2 := by
    obtain ⟨⟨a,b⟩,hab⟩ := s
    change a≤b at hab
    fin_cases a <;> fin_cases b <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact False.elim ((by decide : ¬(1:Fin 2)≤0) hab)
  apply Multiplicative.toAdd.injective
  apply ZMod.val_injective 3
  rcases cases with rfl|rfl|rfl
  · change ((↑((v p0).toAdd.val + 3*(v p1).toAdd.val + 9*(v p2).toAdd.val) : ZMod 3)).val=_
    rw [ZMod.val_natCast]; omega
  · change ((↑(((v p0).toAdd.val + 3*(v p1).toAdd.val + 9*(v p2).toAdd.val)/3) : ZMod 3)).val=_
    rw [ZMod.val_natCast]; omega
  · change ((↑(((v p0).toAdd.val + 3*(v p1).toAdd.val + 9*(v p2).toAdd.val)/9) : ZMod 3)).val=_
    rw [ZMod.val_natCast]; omega

def endpoints (m : ℕ) : Fin 3 × Fin 3 :=
  match m with
  | 0 => (0,1) | 1 => (0,2) | 2 => (1,0) | 3 => (1,2) | 4 => (2,0) | _ => (2,1)

def moved (m : ℕ) (t : Tag) : Tag :=
  if m=6 then (t.1, signTag (fun j => decide (j=1)) t.2) else
  let ij := endpoints m
  if ij.1≠ij.2 ∧ (ij.1≠0 ∨ t.1=false) then (t.1, shearTag ij.1 ij.2 t.2) else t

theorem move_layer {t : Tag} (A : Layer 3 2 t)
    (cx : Nat.card A.grp=3^4) (rq : Nat.card (A.grp ⧸ frattini A.grp)=3^3) (m : ℕ) :
    ∃ B : Layer 3 2 (moved m t), B.grp=A.grp := by
  let P (u : Tag) : Prop := ∃ B : Layer 3 2 u, B.grp=A.grp
  change P (moved m t)
  by_cases hs : m=6
  · have eq : moved m t = (t.1,signTag (fun j => decide (j=1)) t.2) := by simp [moved,hs]
    rw [eq]; exact signed_layer A cx rq _
  · by_cases h : (endpoints m).1≠(endpoints m).2 ∧ ((endpoints m).1≠0 ∨ t.1=false)
    · have eq : moved m t = (t.1,shearTag (endpoints m).1 (endpoints m).2 t.2) := by simp [moved,hs,h]
      rw [eq]; exact shear_layer A cx rq _ _ h.1 h.2
    · have eq : moved m t=t := by simp [moved,hs,h]
      rw [eq]; exact ⟨A,rfl⟩

def walk (t : Tag) : List ℕ → Tag
  | [] => t
  | m::ms => walk (moved m t) ms

theorem walk_layer {t : Tag} (A : Layer 3 2 t)
    (cx : Nat.card A.grp=3^4) (rq : Nat.card (A.grp ⧸ frattini A.grp)=3^3) (ms : List ℕ) :
    ∃ B : Layer 3 2 (walk t ms), B.grp=A.grp := by
  induction ms generalizing t with
  | nil => exact ⟨A,rfl⟩
  | cons m ms ih =>
    obtain ⟨B,hB⟩ := move_layer A cx rq m
    have cb : Nat.card B.grp=3^4 := hB ▸ cx
    have rb : Nat.card (B.grp ⧸ frattini B.grp)=3^3 := hB ▸ rq
    obtain ⟨Z,hZ⟩ := ih B cb rb
    exact ⟨Z,hZ.trans hB⟩

def tagIndex (t : Tag) : Bool × Fin 27 := (t.1,encode t.2)

theorem eq_of_index {u v : Tag} (h : tagIndex u=tagIndex v) : u=v := by
  apply Prod.ext
  · exact congrArg (fun a : Bool × Fin 27 => a.1) h
  have h2 := congrArg Prod.snd h
  change encode u.2 = encode v.2 at h2
  exact (unpack_encode u.2).symm.trans ((congrArg unpack h2).trans (unpack_encode v.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check_paths : ∀ (s : Bool) (k : Fin 27), (s=true ∨ k≠0) →
    tagIndex (walk (s,unpack k) (plan s k).1) = tagIndex (pattern (plan s k).2) := by decide +kernel

theorem normalize_table {t : Tag} (nz : t.1=true ∨ encode t.2≠0)
    (A : Layer 3 2 t) (cx : Nat.card A.grp=3^4) (rq : Nat.card (A.grp ⧸ frattini A.grp)=3^3) :
    ∃ k : Fin 4, ∃ B : Layer 3 2 (pattern k), B.grp=A.grp := by
  have ht := eq_of_index (check_paths t.1 (encode t.2) nz)
  rw [unpack_encode] at ht
  have h' : walk t (plan t.1 (encode t.2)).1=pattern (plan t.1 (encode t.2)).2 := ht
  obtain ⟨B,hB⟩ := walk_layer A cx rq (plan t.1 (encode t.2)).1
  refine ⟨(plan t.1 (encode t.2)).2,?_⟩
  rw [← h']; exact ⟨B,hB⟩

end Erdos1160Certificate.Cube.SignedLayers

-- Source module LayerNonzero
namespace Erdos1160Certificate.Cube.SignedLayers
open Upper OfficialCount
open scoped commutatorElement

theorem nonzero_layer {t : Bool × (TriSlot 2 → C 3)} (A : Layer 3 2 t)
    (h : Nat.card A.grp=81) (hf : t.1=false) : t.2≠1 := by
  intro hz
  let f := FreeGroup.lift A.y
  let N := ElementaryPresentation.relationsKernel 3 3
  have kill : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
    change f (if i=j then (FreeGroup.of i)^3 else ⁅FreeGroup.of i,FreeGroup.of j⁆)=1
    by_cases eq : i=j
    · simp [f,eq,A.powers,hf]
    · have lt : i<j := by change i≤j at hij; omega
      have c := A.comm i j lt
      rw [hz] at c
      simpa [f,eq,map_commutatorElement] using c.symm
  let g := QuotientGroup.lift N f kill
  have onto : Function.Surjective g := by
    intro x
    obtain ⟨v,hv⟩ := A.gen x
    exact ⟨QuotientGroup.mk v,hv⟩
  have hd := Subgroup.card_dvd_of_surjective g onto
  have he := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
    (ElementaryPresentation.eval 3 3) (ElementaryPresentation.eval_surjective 3 3)).toEquiv
  change Nat.card A.grp ∣ Nat.card (ElementaryPresentation.Free 3 ⧸ N) at hd
  rw [h,show N=(ElementaryPresentation.eval 3 3).ker from ElementaryPresentation.kernel 3 3, he] at hd
  change 81 ∣ Nat.card (Fin 3 → ZMod 3) at hd
  rw [Nat.card_fun, Nat.card_fin,Nat.card_zmod] at hd
  norm_num at hd

end Erdos1160Certificate.Cube.SignedLayers

-- Source module FourLayers
namespace Erdos1160Certificate.Cube.SignedLayers
open Upper

theorem rank_three_at_most_four : (rankClasses 3 4 3).ncard ≤ 4 := by
  apply four_tags
  intro X cx rq
  obtain ⟨t,A,rfl⟩ := layer_exists (p:=3) (d:=2) (by decide) X cx rq
  apply normalize_table _ A cx rq
  cases hs : t.1 with
  | true => exact Or.inl rfl
  | false =>
    right; intro h
    have hz := unpack_encode t.2
    rw [h] at hz
    have h0 : unpack 0 = 1 := by
      funext x
      simp [unpack]
    exact nonzero_layer A cx hs (hz.symm.trans h0)

end Erdos1160Certificate.Cube.SignedLayers

-- Source module Order243Standalone
namespace Erdos1160Certificate.Upper
open OfficialCount

/-- Count the four non-extreme Frattini fibers needed at orders 81 and 243. -/
theorem standalone_243 : (classesOfOrder 243).ncard ≤ (classesOfOrder 256).ncard :=
  order243_from_41_and_four rank_two_41 Cube.SignedLayers.rank_three_at_most_four

end Erdos1160Certificate.Upper

-- Source module Order729SelfContained
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem order729_comparison :
    (classesOfOrder 729).ncard ≤ (classesOfOrder 1024).ncard := by
  let C a d := (rankClasses 3 a d).ncard
  have step (a d : ℕ) (hd : 0<d) (hda : d≤a) :
      C (a+1) d ≤ C a d * ((3^(rankStepExponent d a)-1)/(3-1)) :=
    projective_rank_step_explicit hd hda
  have c32 : C 3 2 ≤ 3 := Cube.cube_rank_two (p:=3) (by decide)
  have c42 : C 4 2 ≤ C 3 2 * ((3^4-1)/(3-1)) :=
    projective_rank_step (by decide) (by decide) (Cube.rank_two_cube_presentation (by decide))
  have c43 : C 4 3 ≤ 16 := Cube.SignedLayers.rank3_order81
  have c52 : C 5 2 ≤ C 4 2 * ((3^6-1)/(3-1)) :=
    projective_rank_step (by decide) (by decide) (Cube.rank_two_fourth_presentation (by decide))
  have c62 := step 5 2 (by decide) (by decide)
  have c53 := step 4 3 (by decide) (by decide)
  have c63 := step 5 3 (by decide) (by decide)
  have c54 : C 5 4 ≤ 2*3^6 := Cube.first_central_count (p:=3) (by decide) 3
  have c64 := step 5 4 (by decide) (by decide)
  have c65 : C 6 5 ≤ 2*3^10 := Cube.first_central_count (p:=3) (by decide) 4
  have c61 : C 6 1 ≤ 1 := rank_one_count (p:=3) 6
  have c66 : C 6 6 ≤ 1 := rank_full_count (p:=3) 6
  have sum := all_classes_le_rank_sum (p:=3) (a:=6) (by decide)
  change _ ≤ ∑ d ∈ Finset.Icc 1 6, C 6 d at sum
  rw [show Finset.Icc 1 6 = ({1,2,3,4,5,6}:Finset ℕ) by decide] at sum
  simp at sum
  norm_num [rankStepExponent] at c42 c52 c62 c53 c63 c54 c64 c65 sum
  have lo := SharpBinary.lower1024
  omega

end Erdos1160Certificate.Upper

-- Source module FourthOrder
namespace Erdos1160Certificate.Cube
open Upper OfficialCount

/-- A uniform four-rank count for odd groups of order p^4. -/
theorem fourth_count {p : ℕ} [Fact p.Prime] (odd : Odd p) :
    (classesOfOrder (p^4)).ncard ≤ 2 + 3*p^4 + 2*p^3 := by
  have sum := all_classes_le_rank_sum (p:=p) (a:=4) (by decide)
  have r1 := rank_one_count (p:=p) 4
  have r2 := rank_two_fourth_count odd
  have r3 : (rankClasses p 4 3).ncard ≤ 2*p^3 := first_central_count odd 2
  have r4 := rank_full_count (p:=p) 4
  rw [show Finset.Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide] at sum
  simp at sum
  omega

theorem order81 : (classesOfOrder 81).ncard ≤ 299 :=
  fourth_count (p:=3) (by decide)

theorem order81_comparison : (classesOfOrder 81).ncard ≤ (classesOfOrder 128).ncard :=
  order81.trans ((by decide : 299 ≤ 315).trans SharpBinary.lower128)

end Erdos1160Certificate.Cube


namespace Erdos1160Certificate.Upper
open OfficialCount

private theorem solvable_le_all_h4 (n : ℕ) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤
    (classesOfOrder n).ncard := by
  apply Set.ncard_le_ncard _ (finite_groups_of_order n)
  rintro _ ⟨G, ⟨h,_⟩, rfl⟩
  exact ⟨G,h,rfl⟩

end Erdos1160Certificate.Upper

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1_H2_R2.H4 := by
  intro n m hm5 hm10 hn hlo hhi
  rcases hn with rfl | rfl | rfl
  · have hm7 : m = 7 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : 2 ^ m ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ 6 = 64 := by decide
        omega
      · have h1 : 2 ^ 7 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ 7 = 128 := by decide
        omega
    subst hm7
    exact (Erdos1160Certificate.Upper.solvable_le_all_h4 81).trans
      Erdos1160Certificate.Cube.order81_comparison
  · have hm8 : m = 8 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : 2 ^ m ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ 7 = 128 := by decide
        omega
      · have h1 : 2 ^ 8 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ 8 = 256 := by decide
        omega
    subst hm8
    exact (Erdos1160Certificate.Upper.solvable_le_all_h4 243).trans
      Erdos1160Certificate.Upper.standalone_243
  · have hm10' : m = 10 := by
      by_contra hne
      have h1 : 2 ^ m ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ 9 = 512 := by decide
      omega
    subst hm10'
    exact (Erdos1160Certificate.Upper.solvable_le_all_h4 729).trans
      Erdos1160Certificate.Upper.order729_comparison
