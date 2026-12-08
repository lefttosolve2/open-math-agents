import OMAStatements.S_mo_358601
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Lifting

/-!
# Disproof of MathOverflow 358601 (both Question 1 and Question 2)

We construct in every universe `u` a continuous map `f : BG SrcGrp -> BG DstGrp` between
Hausdorff CW-complexes given by the canonical nondegenerate bar classifying spaces of the
finitary symmetric groups `SrcGrp` on `N` and `DstGrp` on `N + (N -> Bool)` along the standard
inclusion `permIncl : SrcGrp ->* DstGrp`:

1. Every compact set in `BG G` involves only finitely many labels from `G`, and for any finite
   sets `S_1` in `SrcGrp` and `S_2` in `DstGrp` there is an element `tau : DstGrp` whose
   conjugation fixes `permIncl '' S_1` pointwise and sends `S_2` into `range permIncl`, inducing a
   conjugation homotopy `id_{BG DstGrp} ~ mapBG (conj tau)`. By a compact-support singular-chain
   argument and homotopy invariance of singular homology, `f` induces isomorphisms on
   `H_n(X; Z) -> H_n(Y; Z)` and on `H_n(X^K; Z) -> H_n(Y^K; Z)` for every compact locally compact
   space `K` (hence for `Circle` and for every finite Hausdorff CW-complex `K`) and every `n : N`.
2. Via a majority-measure covering map `EG G -> BG G`, path lifting gives a natural surjection
   `pi_1(BG G, baseBG G) -> G`. Because `permIncl` is not surjective (`SrcGrp` is countable while
   `DstGrp` is uncountable), `f` is not surjective on `pi_1` and is therefore not a weak homotopy
   equivalence.

This simultaneously refutes both Question 1 and Question 2.
-/

namespace Mo358601Proof

open AlgebraicTopology CategoryTheory Limits Topology Metric Set

universe u v

/-! ### Part 1: Compact-support conjugation criterion for singular homology isomorphisms -/

private noncomputable abbrev ZObj : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

private noncomputable abbrev singChain (Z : Type u) [TopologicalSpace Z] :
    ChainComplex AddCommGrpCat.{u} ℕ :=
  ((singularChainComplexFunctor AddCommGrpCat.{u}).obj ZObj).obj (TopCat.of Z)

private noncomputable abbrev singChainMap {Z₁ Z₂ : Type u}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] (g : C(Z₁, Z₂)) :
    singChain Z₁ ⟶ singChain Z₂ :=
  ((singularChainComplexFunctor AddCommGrpCat.{u}).obj ZObj).map (TopCat.ofHom g)

private noncomputable abbrev singHomMap {Z₁ Z₂ : Type u}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] (n : ℕ) (g : C(Z₁, Z₂)) :=
  ((singularHomologyFunctor AddCommGrpCat.{u} n).obj ZObj).map (TopCat.ofHom g)

private noncomputable abbrev singSimplex (Z : Type u) [TopologicalSpace Z] (n : ℕ) : Type u :=
  (TopCat.toSSet.obj (TopCat.of Z)).obj (Opposite.op (SimplexCategory.mk n))

private noncomputable def chainIota {Z : Type u} [TopologicalSpace Z] (n : ℕ)
    (s : singSimplex Z n) : ZObj ⟶ (singChain Z).X n :=
  Sigma.ι (fun _ : singSimplex Z n => ZObj) s

private lemma singChainMap_chainIota {Z₁ Z₂ : Type u}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] (g : C(Z₁, Z₂)) (n : ℕ)
    (s : singSimplex Z₁ n) (v : ZObj) :
    (singChainMap g).f n (chainIota n s v) =
      chainIota n ((TopCat.toSSet.map (TopCat.ofHom g)).app
        (Opposite.op (SimplexCategory.mk n)) s) v := by
  let α := (TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op (SimplexCategory.mk n))
  have hcomm : chainIota n s ≫ (singChainMap g).f n = chainIota n (α s) := by
    change Sigma.ι (fun _ : singSimplex Z₁ n => ZObj) s ≫
        Sigma.desc (fun t => (𝟙 ZObj) ≫ Sigma.ι (fun _ : singSimplex Z₂ n => ZObj) (α t)) =
      Sigma.ι (fun _ : singSimplex Z₂ n => ZObj) (α s)
    simp
  exact ConcreteCategory.congr_hom hcomm v

private lemma singChainMap_injective {Z₁ Z₂ : Type u}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] (g : C(Z₁, Z₂))
    (hg : Function.Injective g) (m : ℕ) :
    Function.Injective ((singChainMap g).f m) := by
  classical
  let α := (TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op (SimplexCategory.mk m))
  have hα : Function.Injective α := fun s₁ s₂ h => by
    apply ULift.ext; apply TopCat.ext; intro p
    exact hg (congrArg (fun t : singSimplex Z₂ m => t.down.hom p) h)
  let ret : (singChain Z₂).X m ⟶ (singChain Z₁).X m :=
    Sigma.desc (fun t : singSimplex Z₂ m =>
      if ht : ∃ s : singSimplex Z₁ m, α s = t then chainIota m ht.choose else 0)
  have hret : (singChainMap g).f m ≫ ret = 𝟙 _ := by
    apply Limits.colimit.hom_ext
    rintro ⟨s⟩
    have hex : ∃ s', α s' = α s := ⟨s, rfl⟩
    have heq : hex.choose = s := hα hex.choose_spec
    change (chainIota m s ≫ (singChainMap g).f m) ≫ ret = chainIota m s
    have h₁ : chainIota m s ≫ (singChainMap g).f m = chainIota m (α s) := by
      ext v; exact singChainMap_chainIota g m s v
    rw [h₁]
    change Sigma.ι (fun _ : singSimplex Z₂ m => ZObj) (α s) ≫ ret = chainIota m s
    simp [ret, heq]
  intro x₁ x₂ hx
  have h₁ := ConcreteCategory.congr_hom hret x₁
  have h₂ := ConcreteCategory.congr_hom hret x₂
  exact h₁.symm.trans ((congrArg ret hx).trans h₂)

private lemma chain_exists_finset {Z : Type u} [TopologicalSpace Z] (n : ℕ)
    (c : (singChain Z).X n) :
    ∃ (S : Finset (singSimplex Z n)) (coeff : singSimplex Z n → ZObj),
      c = ∑ s ∈ S, chainIota n s (coeff s) := by
  let sub : AddSubgroup ((singChain Z).X n) := {
    carrier := {x | ∃ (S : Finset (singSimplex Z n)) (coeff : singSimplex Z n → ZObj),
      x = ∑ s ∈ S, chainIota n s (coeff s)}
    zero_mem' := ⟨∅, fun _ => 0, Finset.sum_empty.symm⟩
    add_mem' := by
      rintro _ _ ⟨S₁, a₁, rfl⟩ ⟨S₂, a₂, rfl⟩
      classical
      refine ⟨S₁ ∪ S₂,
        fun s => (if s ∈ S₁ then a₁ s else 0) + (if s ∈ S₂ then a₂ s else 0), ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · symm
        refine (Finset.sum_subset Finset.subset_union_left
          (fun s _ hs => by simp [hs])).symm.trans ?_
        exact Finset.sum_congr rfl fun s hs => by simp [hs]
      · symm
        refine (Finset.sum_subset Finset.subset_union_right
          (fun s _ hs => by simp [hs])).symm.trans ?_
        exact Finset.sum_congr rfl fun s hs => by simp [hs]
    neg_mem' := by
      rintro _ ⟨S, a, rfl⟩
      refine ⟨S, fun s => -a s, ?_⟩
      simp only [map_neg, Finset.sum_neg_distrib]
  }
  let q : (singChain Z).X n ⟶ AddCommGrpCat.of ((singChain Z).X n ⧸ sub) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' sub)
  have hq : q = 0 := by
    apply Limits.colimit.hom_ext
    rintro ⟨s⟩
    ext v
    change QuotientAddGroup.mk' sub (chainIota n s v) = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    classical
    exact ⟨{s}, fun t => if t = s then v else 0, by simp⟩
  have hqc : q c = 0 := by rw [hq]; rfl
  exact (QuotientAddGroup.eq_zero_iff c).mp hqc

private lemma simplex_range_compact {X : Type (max u v)} [TopologicalSpace X]
    {K : Type v} [TopologicalSpace K] [CompactSpace K] [LocallyCompactSpace K]
    (n : ℕ) (s : singSimplex.{max u v} C(K, X) n) :
    IsCompact (Set.range (fun pk :
      (SimplexCategory.toTop.{max u v}.obj (SimplexCategory.mk n)) × K =>
        (s.down.hom pk.1) pk.2)) :=
by
  have _ : CompactSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (n + 1)))
  have _ : CompactSpace (SimplexCategory.toTop₀.obj (SimplexCategory.mk n)) := ‹_›
  have _ : CompactSpace (SimplexCategory.toTop.{max u v}.obj (SimplexCategory.mk n)) :=
    ULift.compactSpace
  exact isCompact_range (continuous_eval.comp (s.down.hom.continuous.prodMap continuous_id))

private lemma isIso_postcomp_singHom
    {X Y : Type (max u v)} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf_ind : Topology.IsInducing f) (hf_inj : Function.Injective f)
    (hretract : ∀ (L₁ : Set X) (L₂ : Set Y), IsCompact L₁ → IsCompact L₂ →
      ∃ r : C(Y, Y),
        Nonempty (ContinuousMap.Homotopy (ContinuousMap.id Y) r) ∧
        (∀ x ∈ L₁, r (f x) = f x) ∧
        (∀ y ∈ L₂, r y ∈ Set.range f))
    (K : Type v) [TopologicalSpace K] [CompactSpace K] [LocallyCompactSpace K]
    (n : ℕ) :
    IsIso (singHomMap.{max u v} n
      (⟨f.comp, f.continuous_postcomp⟩ : C(C(K, X), C(K, Y)))) := by
  let g : C(C(K, X), C(K, Y)) := ⟨f.comp, f.continuous_postcomp⟩
  have hg_inj : Function.Injective g := fun u₁ u₂ h =>
    ContinuousMap.ext fun k => hf_inj (congrArg (fun m : C(K, Y) => m k) h)
  have hmono : ∀ m, Function.Injective ((singChainMap.{max u v} g).f m) :=
    singChainMap_injective g hg_inj
  have hfinCompact : ∀ {W : Type (max u v)} [TopologicalSpace W] (m : ℕ)
      (S : Finset (singSimplex.{max u v} C(K, W) m)),
      ∃ L : Set W, IsCompact L ∧ ∀ s ∈ S, ∀ p k, (s.down.hom p) k ∈ L := by
    intro W _ m S
    classical
    refine ⟨⋃ s ∈ S, Set.range (fun pk :
        (SimplexCategory.toTop.{max u v}.obj (SimplexCategory.mk m)) × K =>
          (s.down.hom pk.1) pk.2),
      S.isCompact_biUnion (fun s _ => simplex_range_compact m s),
      fun s hs p k => Set.mem_biUnion hs ⟨(p, k), rfl⟩⟩
  have hliftSimplex : ∀ (r : C(Y, Y)) (L₂ : Set Y)
      (hrange : ∀ y ∈ L₂, r y ∈ Set.range f) (m : ℕ) (s : singSimplex.{max u v} C(K, Y) m)
      (hs : ∀ p k, (s.down.hom p) k ∈ L₂),
      ∃ t : singSimplex.{max u v} C(K, X) m,
        (TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op (SimplexCategory.mk m)) t =
        (TopCat.toSSet.map (TopCat.ofHom (⟨r.comp, r.continuous_postcomp⟩ :
          C(C(K, Y), C(K, Y))))).app (Opposite.op (SimplexCategory.mk m)) s := by
    intro r L₂ hrange m s hs
    let raw : (SimplexCategory.toTop.{max u v}.obj (SimplexCategory.mk m)) × K → X :=
      fun pk => (hrange ((s.down.hom pk.1) pk.2) (hs pk.1 pk.2)).choose
    have hraw_eq : ∀ pk, f (raw pk) = r ((s.down.hom pk.1) pk.2) :=
      fun pk => (hrange ((s.down.hom pk.1) pk.2) (hs pk.1 pk.2)).choose_spec
    have hraw_cont : Continuous raw := by
      rw [hf_ind.continuous_iff]
      have hcomp : f ∘ raw = fun pk => r ((s.down.hom pk.1) pk.2) := funext hraw_eq
      rw [hcomp]
      exact r.continuous.comp
        (continuous_eval.comp (s.down.hom.continuous.prodMap continuous_id))
    refine ⟨ULift.up (TopCat.ofHom (ContinuousMap.curry ⟨raw, hraw_cont⟩)), ?_⟩
    apply ULift.ext; apply TopCat.ext; intro p; ext k
    exact hraw_eq (p, k)
  have hliftChain : ∀ (r : C(Y, Y)) (L₂ : Set Y)
      (hrange : ∀ y ∈ L₂, r y ∈ Set.range f) (m : ℕ)
      (S : Finset (singSimplex.{max u v} C(K, Y) m))
      (coeff : singSimplex.{max u v} C(K, Y) m → ZObj.{max u v})
      (hS : ∀ s ∈ S, ∀ p k, (s.down.hom p) k ∈ L₂),
      ∃ c₁ : (singChain.{max u v} C(K, X)).X m,
        (singChainMap.{max u v} g).f m c₁ =
          (singChainMap.{max u v} (⟨r.comp, r.continuous_postcomp⟩ :
            C(C(K, Y), C(K, Y)))).f m (∑ s ∈ S, chainIota m s (coeff s)) := by
    intro r L₂ hrange m S coeff hS
    classical
    refine ⟨∑ s ∈ S.attach,
        chainIota m (hliftSimplex r L₂ hrange m s.1 (hS s.1 s.2)).choose (coeff s.1), ?_⟩
    rw [map_sum, map_sum, ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [singChainMap_chainIota, singChainMap_chainIota,
      (hliftSimplex r L₂ hrange m s.1 (hS s.1 s.2)).choose_spec]
  have hr_hom : ∀ (r : C(Y, Y)),
      Nonempty (ContinuousMap.Homotopy (ContinuousMap.id Y) r) →
      singHomMap.{max u v} n
        (⟨r.comp, r.continuous_postcomp⟩ : C(C(K, Y), C(K, Y))) = 𝟙 _ := by
    rintro r ⟨H⟩
    let rK : C(C(K, Y), C(K, Y)) := ⟨r.comp, r.continuous_postcomp⟩
    let HKu : C((unitInterval × C(K, Y)) × K, Y) :=
      ⟨fun tk => H (tk.1.1, tk.1.2 tk.2),
        H.continuous.comp (continuous_fst.fst.prodMk
          (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)))⟩
    let hTop : TopCat.Homotopy (𝟙 (TopCat.of C(K, Y))) (TopCat.ofHom rK) :=
      { toContinuousMap := ContinuousMap.curry HKu
        map_zero_left := fun u => ContinuousMap.ext fun k => H.apply_zero (u k)
        map_one_left := fun u => ContinuousMap.ext fun k => H.apply_one (u k) }
    exact (hTop.congr_homologyMap_singularChainComplexFunctor ZObj.{max u v} n).symm.trans
      (((singularHomologyFunctor AddCommGrpCat.{max u v} n).obj ZObj.{max u v}).map_id
        (TopCat.of C(K, Y)))
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro u₁ u₂ hu
    suffices hzero : ∀ u, singHomMap.{max u v} n g u = 0 → u = 0 from
      sub_eq_zero.mp (hzero (u₁ - u₂) (by rw [map_sub, hu, sub_self]))
    intro u hu
    let CX := singChain.{max u v} C(K, X)
    let CY := singChain.{max u v} C(K, Y)
    let pX := CX.homologyπ n
    let pY := CY.homologyπ n
    have hpX_surj : Function.Surjective pX :=
      (AddCommGrpCat.epi_iff_surjective pX).mp inferInstance
    obtain ⟨zc, rfl⟩ := hpX_surj u
    let z : CX.X n := CX.iCycles n zc
    have hgz_eq : singHomMap.{max u v} n g (pX zc) =
        pY (HomologicalComplex.cyclesMap (singChainMap.{max u v} g) n zc) :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
        (singChainMap.{max u v} g) n) zc
    rw [hu] at hgz_eq
    have hprev : (ComplexShape.down ℕ).prev n = n + 1 :=
      (ComplexShape.down ℕ).prev_eq' (rfl : n + 1 = n + 1)
    have hexact : (ShortComplex.mk (CY.sc n).toCycles (CY.sc n).homologyπ
        (CY.sc n).toCycles_comp_homologyπ).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (CY.sc n).homologyIsCokernel
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : (CY.sc n).X₁,
        (CY.sc n).toCycles w₀ = HomologicalComplex.cyclesMap (singChainMap.{max u v} g) n zc :=
      (ShortComplex.ab_exact_iff _).mp hexact _ hgz_eq.symm
    let w : CY.X (n + 1) := (CY.XIsoOfEq hprev).hom w₀
    have hw : CY.toCycles (n + 1) n w =
        HomologicalComplex.cyclesMap (singChainMap.{max u v} g) n zc := by
      apply (AddCommGrpCat.mono_iff_injective (CY.iCycles n)).mp inferInstance
      have h₁ := ConcreteCategory.congr_hom (CY.toCycles_i (n + 1) n) w
      have h₂ := congrArg (CY.iCycles n) hw₀
      have h₃ := ConcreteCategory.congr_hom ((CY.sc n).toCycles_i) w₀
      have hd : CY.d (n + 1) n w = (CY.sc n).f w₀ :=
        ConcreteCategory.congr_hom (HomologicalComplex.XIsoOfEq_hom_comp_d CY hprev n) w₀
      exact h₁.trans (hd.trans (h₃.symm.trans h₂))
    have hwi : CY.d (n + 1) n w = (singChainMap.{max u v} g).f n z := by
      have h₁ := congrArg (CY.iCycles n) hw
      have h₂ := ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (singChainMap.{max u v} g) n) zc
      exact (ConcreteCategory.congr_hom (CY.toCycles_i (n + 1) n) w).symm.trans (h₁.trans h₂)
    obtain ⟨S₁, c₁, hzc⟩ := chain_exists_finset n z
    obtain ⟨S₂, c₂, hwc⟩ := chain_exists_finset (n + 1) w
    obtain ⟨L₁, hL₁c, hL₁⟩ := hfinCompact n S₁
    obtain ⟨L₂, hL₂c, hL₂⟩ := hfinCompact (n + 1) S₂
    obtain ⟨r, -, hfix, hrange⟩ := hretract L₁ L₂ hL₁c hL₂c
    let rK : C(C(K, Y), C(K, Y)) := ⟨r.comp, r.continuous_postcomp⟩
    obtain ⟨w₁, hw₁⟩ := hliftChain r L₂ hrange (n + 1) S₂ c₂ hL₂
    rw [← hwc] at hw₁
    have hrz : (singChainMap.{max u v} rK).f n ((singChainMap.{max u v} g).f n z) =
        (singChainMap.{max u v} g).f n z := by
      rw [hzc, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [singChainMap_chainIota, singChainMap_chainIota]
      refine congrArg (fun t => chainIota n t (c₁ s)) ?_
      apply ULift.ext; apply TopCat.ext; intro p; ext k
      exact hfix ((s.down.hom p) k) (hL₁ s hs p k)
    have hdw₁ : CX.d (n + 1) n w₁ = z := by
      apply hmono n
      calc (singChainMap.{max u v} g).f n (CX.d (n + 1) n w₁)
          = CY.d (n + 1) n ((singChainMap.{max u v} g).f (n + 1) w₁) :=
              ConcreteCategory.congr_hom ((singChainMap.{max u v} g).comm (n + 1) n).symm w₁
        _ = CY.d (n + 1) n ((singChainMap.{max u v} rK).f (n + 1) w) := by rw [hw₁]
        _ = (singChainMap.{max u v} rK).f n (CY.d (n + 1) n w) :=
              ConcreteCategory.congr_hom ((singChainMap.{max u v} rK).comm (n + 1) n) w
        _ = (singChainMap.{max u v} rK).f n ((singChainMap.{max u v} g).f n z) := by rw [hwi]
        _ = (singChainMap.{max u v} g).f n z := hrz
    have hto : CX.toCycles (n + 1) n w₁ = zc := by
      apply (AddCommGrpCat.mono_iff_injective (CX.iCycles n)).mp inferInstance
      exact (ConcreteCategory.congr_hom (CX.toCycles_i (n + 1) n) w₁).trans hdw₁
    rw [← hto]
    exact ConcreteCategory.congr_hom (CX.toCycles_comp_homologyπ (n + 1) n) w₁
  · intro v
    let CX := singChain.{max u v} C(K, X)
    let CY := singChain.{max u v} C(K, Y)
    have hpY_surj : Function.Surjective (CY.homologyπ n) :=
      (AddCommGrpCat.epi_iff_surjective (CY.homologyπ n)).mp inferInstance
    obtain ⟨zc, rfl⟩ := hpY_surj v
    let z : CY.X n := CY.iCycles n zc
    obtain ⟨S, c, hzc⟩ := chain_exists_finset n z
    obtain ⟨L₂, hL₂c, hL₂⟩ := hfinCompact n S
    obtain ⟨r, hH, -, hrange⟩ := hretract ∅ L₂ isCompact_empty hL₂c
    let rK : C(C(K, Y), C(K, Y)) := ⟨r.comp, r.continuous_postcomp⟩
    obtain ⟨z₁, hz₁⟩ := hliftChain r L₂ hrange n S c hL₂
    rw [← hzc] at hz₁
    have hz₁_cyc : CX.d n (n - 1) z₁ = 0 := by
      apply hmono (n - 1)
      rw [map_zero]
      calc (singChainMap.{max u v} g).f (n - 1) (CX.d n (n - 1) z₁)
          = CY.d n (n - 1) ((singChainMap.{max u v} g).f n z₁) :=
              ConcreteCategory.congr_hom ((singChainMap.{max u v} g).comm n (n - 1)).symm z₁
        _ = CY.d n (n - 1) ((singChainMap.{max u v} rK).f n z) := by rw [hz₁]
        _ = (singChainMap.{max u v} rK).f (n - 1) (CY.d n (n - 1) z) :=
              ConcreteCategory.congr_hom ((singChainMap.{max u v} rK).comm n (n - 1)) z
        _ = (singChainMap.{max u v} rK).f (n - 1) 0 := by
              change (singChainMap.{max u v} rK).f (n - 1)
                ((CY.iCycles n ≫ CY.d n (n - 1)) zc) = _
              rw [CY.iCycles_d n (n - 1)]; rfl
        _ = 0 := map_zero _
    have hprev' : (ComplexShape.down ℕ).prev n = n + 1 :=
      (ComplexShape.down ℕ).prev_eq' (rfl : n + 1 = n + 1)
    have hnext' : (ComplexShape.down ℕ).next n = n - 1 := by
      rcases n with _ | k
      · exact ChainComplex.next_nat_zero
      · exact ChainComplex.next_nat_succ k
    obtain ⟨z₁c, hz₁c⟩ : ∃ z₁c : CX.cycles n, CX.iCycles n z₁c = z₁ :=
      ⟨(CX.cyclesIsoSc' (n + 1) n (n - 1) hprev' hnext').inv
          ((CX.sc' (n + 1) n (n - 1)).abCyclesIso.inv ⟨z₁, hz₁_cyc⟩),
        (ConcreteCategory.congr_hom
            (CX.cyclesIsoSc'_inv_iCycles (n + 1) n (n - 1) hprev' hnext') _).trans
          ((CX.sc' (n + 1) n (n - 1)).abCyclesIso_inv_apply_iCycles ⟨z₁, hz₁_cyc⟩)⟩
    have hcyc_eq : HomologicalComplex.cyclesMap (singChainMap.{max u v} g) n z₁c =
        HomologicalComplex.cyclesMap (singChainMap.{max u v} rK) n zc := by
      apply (AddCommGrpCat.mono_iff_injective (CY.iCycles n)).mp inferInstance
      have h₁ := ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (singChainMap.{max u v} g) n) z₁c
      have h₂ := ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (singChainMap.{max u v} rK) n) zc
      exact h₁.trans ((congrArg ((singChainMap.{max u v} g).f n) hz₁c).trans (hz₁.trans h₂.symm))
    refine ⟨CX.homologyπ n z₁c, ?_⟩
    have hnat₁ := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (singChainMap.{max u v} g) n) z₁c
    have hnat₂ := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (singChainMap.{max u v} rK) n) zc
    exact hnat₁.trans ((congrArg (CY.homologyπ n) hcyc_eq).trans
      (hnat₂.symm.trans (ConcreteCategory.congr_hom (hr_hom r hH) (CY.homologyπ n zc))))

private lemma isIso_base_singHom
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf_ind : Topology.IsInducing f) (hf_inj : Function.Injective f)
    (hretract : ∀ (L₁ : Set X) (L₂ : Set Y), IsCompact L₁ → IsCompact L₂ →
      ∃ r : C(Y, Y),
        Nonempty (ContinuousMap.Homotopy (ContinuousMap.id Y) r) ∧
        (∀ x ∈ L₁, r (f x) = f x) ∧
        (∀ y ∈ L₂, r y ∈ Set.range f))
    (n : ℕ) : IsIso (singHomMap.{u} n f) := by
  let eX : C(X, C(PUnit.{1}, X)) := ContinuousMap.curry ⟨fun xp => xp.1, continuous_fst⟩
  let iX : C(C(PUnit.{1}, X), X) := ⟨fun g => g PUnit.unit, continuous_eval_const PUnit.unit⟩
  let eY : C(Y, C(PUnit.{1}, Y)) := ContinuousMap.curry ⟨fun xp => xp.1, continuous_fst⟩
  let iY : C(C(PUnit.{1}, Y), Y) := ⟨fun g => g PUnit.unit, continuous_eval_const PUnit.unit⟩
  let F := (singularHomologyFunctor AddCommGrpCat.{u} n).obj ZObj.{u}
  let g : C(C(PUnit.{1}, X), C(PUnit.{1}, Y)) := ⟨f.comp, f.continuous_postcomp⟩
  have _ : IsIso (singHomMap.{u} n g) :=
    isIso_postcomp_singHom.{u, 0} f hf_ind hf_inj hretract PUnit.{1} n
  have hfac : TopCat.ofHom f = TopCat.ofHom eX ≫ TopCat.ofHom g ≫ TopCat.ofHom iY := by
    apply TopCat.ext; intro x; rfl
  have heXiX : TopCat.ofHom eX ≫ TopCat.ofHom iX = 𝟙 (TopCat.of X) := by
    apply TopCat.ext; intro x; rfl
  have hiXeX : TopCat.ofHom iX ≫ TopCat.ofHom eX = 𝟙 (TopCat.of C(PUnit.{1}, X)) := by
    apply TopCat.ext; intro u; ext p; rfl
  have hiYeY : TopCat.ofHom iY ≫ TopCat.ofHom eY = 𝟙 (TopCat.of C(PUnit.{1}, Y)) := by
    apply TopCat.ext; intro u; ext p; rfl
  have heYiY : TopCat.ofHom eY ≫ TopCat.ofHom iY = 𝟙 (TopCat.of Y) := by
    apply TopCat.ext; intro y; rfl
  have _ : IsIso (F.map (TopCat.ofHom eX)) :=
    ⟨F.map (TopCat.ofHom iX),
      by rw [← F.map_comp, heXiX, F.map_id],
      by rw [← F.map_comp, hiXeX, F.map_id]⟩
  have _ : IsIso (F.map (TopCat.ofHom iY)) :=
    ⟨F.map (TopCat.ofHom eY),
      by rw [← F.map_comp, hiYeY, F.map_id],
      by rw [← F.map_comp, heYiY, F.map_id]⟩
  change IsIso (F.map (TopCat.ofHom f))
  rw [hfac, F.map_comp, F.map_comp]
  exact inferInstance

/-! ### Part 2: Finitary symmetric groups on countable vs uncountable sets -/

private def finPerm (α : Type u) : Subgroup (Equiv.Perm α) where
  carrier := {e | Set.Finite {x : α | e x ≠ x}}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    refine (ha.union hb).subset fun x hx => ?_
    by_contra h
    have h₁ : a x = x := not_not.mp fun h₁ => h (Or.inl h₁)
    have h₂ : b x = x := not_not.mp fun h₂ => h (Or.inr h₂)
    exact hx (by change a (b x) = x; rw [h₂, h₁])
  inv_mem' := by
    intro a ha
    refine ha.subset fun x hx hax => hx (a.injective (by simp [hax]))

private abbrev SrcSet : Type u := ULift.{u} ℕ
private abbrev DstSet : Type u := ULift.{u} (ℕ ⊕ (ℕ → Bool))
private abbrev SrcGrp : Type u := finPerm SrcSet
private abbrev DstGrp : Type u := finPerm DstSet

private def extendPerm (e : Equiv.Perm SrcSet) : Equiv.Perm DstSet where
  toFun
    | ⟨Sum.inl k⟩ => ⟨Sum.inl (e ⟨k⟩).down⟩
    | ⟨Sum.inr s⟩ => ⟨Sum.inr s⟩
  invFun
    | ⟨Sum.inl k⟩ => ⟨Sum.inl (e.symm ⟨k⟩).down⟩
    | ⟨Sum.inr s⟩ => ⟨Sum.inr s⟩
  left_inv := by
    rintro ⟨k | s⟩
    · exact congrArg (fun z : SrcSet => (⟨Sum.inl z.down⟩ : DstSet)) (e.symm_apply_apply ⟨k⟩)
    · rfl
  right_inv := by
    rintro ⟨k | s⟩
    · exact congrArg (fun z : SrcSet => (⟨Sum.inl z.down⟩ : DstSet)) (e.apply_symm_apply ⟨k⟩)
    · rfl

private def permIncl : SrcGrp →* DstGrp where
  toFun e := ⟨extendPerm e.1, by
    refine (e.2.image (fun z : SrcSet => (⟨Sum.inl z.down⟩ : DstSet))).subset ?_
    rintro ⟨k | s⟩ hx
    · exact ⟨⟨k⟩, fun hk => hx (by simp [extendPerm, hk]), rfl⟩
    · exact False.elim (hx rfl)⟩
  map_one' := by apply Subtype.ext; ext ⟨k | s⟩ <;> rfl
  map_mul' _ _ := by apply Subtype.ext; ext ⟨k | s⟩ <;> rfl

private lemma permIncl_injective : Function.Injective (permIncl : SrcGrp.{u} → DstGrp.{u}) := by
  intro (a : SrcGrp.{u}) (b : SrcGrp.{u}) hab
  apply Subtype.ext; ext ⟨k⟩
  have h := congrArg (fun g : DstGrp.{u} => (g.1 ⟨Sum.inl k⟩).down) hab
  simp only [permIncl, MonoidHom.coe_mk, OneHom.coe_mk, extendPerm, Equiv.coe_fn_mk,
    Sum.inl.injEq] at h
  exact h

private lemma not_surjective_permIncl :
    ¬ Function.Surjective (permIncl : SrcGrp.{u} → DstGrp.{u}) := by
  intro hsurj
  classical
  let s₁ : ℕ → Bool := fun _ => false
  let τ : DstGrp.{u} := ⟨Equiv.swap ⟨Sum.inl 0⟩ ⟨Sum.inr s₁⟩, by
    refine (({⟨Sum.inl 0⟩, ⟨Sum.inr s₁⟩} : Set DstSet.{u}).toFinite).subset ?_
    intro x hx
    by_contra h
    have h₁ : x ≠ ⟨Sum.inl 0⟩ := fun he => h (by simp [he])
    have h₂ : x ≠ ⟨Sum.inr s₁⟩ := fun he => h (by simp [he])
    exact hx (Equiv.swap_apply_of_ne_of_ne h₁ h₂)⟩
  obtain ⟨g, hg⟩ := hsurj τ
  have h := congrArg (fun z : DstGrp.{u} => (z.1 ⟨Sum.inr s₁⟩).down) hg
  simp [permIncl, extendPerm, τ, Equiv.swap_apply_right] at h

private lemma exists_conj_finPerm (S₁ : Finset SrcGrp.{u}) (S₂ : Finset DstGrp.{u}) :
    ∃ τ : DstGrp.{u},
      (∀ g ∈ S₁, τ * permIncl g * τ⁻¹ = permIncl g) ∧
      (∀ h : DstGrp.{u}, h ∈ Subgroup.closure (S₂ : Set DstGrp.{u}) →
        τ * h * τ⁻¹ ∈ Set.range permIncl.{u}) := by
  classical
  let E : Finset ℕ := S₁.biUnion (fun g => g.2.toFinset.image ULift.down)
  let F : Finset DstSet.{u} := S₂.biUnion (fun h => h.2.toFinset)
  let Finl : Finset ℕ := E ∪ F.biUnion (fun x =>
    match x.down with
    | Sum.inl k => {k}
    | Sum.inr _ => ∅)
  let Finr : Finset (ℕ → Bool) := F.biUnion (fun x =>
    match x.down with
    | Sum.inl _ => ∅
    | Sum.inr s => {s})
  let M : ℕ := Finl.sup id + 1
  have hM : ∀ k ∈ Finl, k < M := fun k hk =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  have hswap : ∀ (R : Finset (ℕ → Bool)) (base : ℕ),
      ∃ τ : DstGrp.{u},
        (∀ k < base, τ.1 ⟨Sum.inl k⟩ = ⟨Sum.inl k⟩) ∧
        (∀ s ∉ R, τ.1 ⟨Sum.inr s⟩ = ⟨Sum.inr s⟩) ∧
        (∀ s ∈ R, ∃ m : ℕ, τ.1 ⟨Sum.inr s⟩ = ⟨Sum.inl m⟩) := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨1, fun _ _ => rfl, fun _ _ => rfl,
        fun _ hs => False.elim (Finset.notMem_empty _ hs)⟩
    | insert s₁ R hs₁ ih =>
      intro base
      obtain ⟨τ₀, hfix₀, hout₀, hmap₀⟩ := ih (base + 1)
      let sw : DstGrp.{u} := ⟨Equiv.swap ⟨Sum.inr s₁⟩ ⟨Sum.inl base⟩, by
        refine (({⟨Sum.inr s₁⟩, ⟨Sum.inl base⟩} : Set DstSet.{u}).toFinite).subset ?_
        intro x hx
        by_contra h
        have h₁ : x ≠ ⟨Sum.inr s₁⟩ := fun he => h (by simp [he])
        have h₂ : x ≠ ⟨Sum.inl base⟩ := fun he => h (by simp [he])
        exact hx (Equiv.swap_apply_of_ne_of_ne h₁ h₂)⟩
      refine ⟨τ₀ * sw, ?_, ?_, ?_⟩
      · intro k hk
        change τ₀.1 (sw.1 ⟨Sum.inl k⟩) = ⟨Sum.inl k⟩
        have hsw : sw.1 ⟨Sum.inl k⟩ = ⟨Sum.inl k⟩ :=
          Equiv.swap_apply_of_ne_of_ne (by simp)
            (fun h => by have := congrArg ULift.down h; simp at this; omega)
        rw [hsw, hfix₀ k (Nat.lt_succ_of_lt hk)]
      · intro s hs
        have hne : s ≠ s₁ := fun h => hs (h ▸ Finset.mem_insert_self s₁ R)
        have hsR : s ∉ R := fun h => hs (Finset.mem_insert_of_mem h)
        change τ₀.1 (sw.1 ⟨Sum.inr s⟩) = ⟨Sum.inr s⟩
        have hsw : sw.1 ⟨Sum.inr s⟩ = ⟨Sum.inr s⟩ :=
          Equiv.swap_apply_of_ne_of_ne
            (fun h => hne (by simpa using congrArg ULift.down h)) (by simp)
        rw [hsw, hout₀ s hsR]
      · intro s hs
        change ∃ m : ℕ, τ₀.1 (sw.1 ⟨Sum.inr s⟩) = ⟨Sum.inl m⟩
        rcases Finset.mem_insert.mp hs with hss | hs'
        · subst hss
          refine ⟨base, ?_⟩
          have hsw : sw.1 ⟨Sum.inr s⟩ = ⟨Sum.inl base⟩ := Equiv.swap_apply_left _ _
          rw [hsw, hfix₀ base (Nat.lt_succ_self base)]
        · have hne : s ≠ s₁ := fun h => hs₁ (h ▸ hs')
          have hsw : sw.1 ⟨Sum.inr s⟩ = ⟨Sum.inr s⟩ :=
            Equiv.swap_apply_of_ne_of_ne
              (fun h => hne (by simpa using congrArg ULift.down h)) (by simp)
          rw [hsw]; exact hmap₀ s hs'
  obtain ⟨τ, hfix, _, hmap⟩ := hswap Finr M
  refine ⟨τ, ?_, ?_⟩
  · intro g hg
    apply Subtype.ext; ext y
    change (τ.1 ((permIncl g).1 (τ.1.symm y))).down = ((permIncl g).1 y).down
    refine congrArg ULift.down ?_
    by_cases hgy : (permIncl g).1 (τ.1.symm y) = τ.1.symm y
    · rw [hgy, τ.1.apply_symm_apply]
      by_contra hne
      rcases y with ⟨k | s⟩
      · have hkE : k ∈ E := Finset.mem_biUnion.mpr
          ⟨g, hg, Finset.mem_image.mpr ⟨⟨k⟩, g.2.mem_toFinset.mpr
            (fun hgk => hne (by simp [permIncl, extendPerm, hgk])), rfl⟩⟩
        have hsym : τ.1.symm ⟨Sum.inl k⟩ = ⟨Sum.inl k⟩ := τ.1.injective
          (by rw [τ.1.apply_symm_apply, hfix k (hM k (Finset.mem_union_left _ hkE))])
        rw [hsym] at hgy
        exact hne hgy.symm
      · exact hne rfl
    · rcases hsym : τ.1.symm y with ⟨k | s⟩
      · rw [hsym] at hgy
        have hgk : g.1 ⟨k⟩ ≠ ⟨k⟩ := fun heq => hgy (by simp [permIncl, extendPerm, heq])
        have hkE : k ∈ E := Finset.mem_biUnion.mpr
          ⟨g, hg, Finset.mem_image.mpr ⟨⟨k⟩, g.2.mem_toFinset.mpr hgk, rfl⟩⟩
        have hy : y = ⟨Sum.inl k⟩ := by
          rw [← τ.1.apply_symm_apply y, hsym]
          exact hfix k (hM k (Finset.mem_union_left _ hkE))
        subst hy
        have hgk2 : g.1 (g.1 ⟨k⟩) ≠ g.1 ⟨k⟩ := fun h => hgk (g.1.injective h)
        have hk2E : (g.1 ⟨k⟩).down ∈ E := Finset.mem_biUnion.mpr
          ⟨g, hg, Finset.mem_image.mpr ⟨g.1 ⟨k⟩, g.2.mem_toFinset.mpr hgk2, rfl⟩⟩
        exact hfix _ (hM _ (Finset.mem_union_left _ hk2E))
      · rw [hsym] at hgy
        exact False.elim (hgy rfl)
  · have hsub : Subgroup.closure (S₂ : Set DstGrp.{u}) ≤
        Subgroup.comap (MulEquiv.toMonoidHom (MulAut.conj τ)) permIncl.range := by
      rw [Subgroup.closure_le]
      intro h hh
      let e' : DstGrp.{u} := τ * h * τ⁻¹
      have hfix_inr : ∀ s : ℕ → Bool, e'.1 ⟨Sum.inr s⟩ = ⟨Sum.inr s⟩ := by
        intro s
        change τ.1 (h.1 (τ.1.symm ⟨Sum.inr s⟩)) = ⟨Sum.inr s⟩
        by_contra hne
        have hmove : h.1 (τ.1.symm ⟨Sum.inr s⟩) ≠ τ.1.symm ⟨Sum.inr s⟩ :=
          fun heq => hne (by rw [heq, τ.1.apply_symm_apply])
        have hmemF : τ.1.symm ⟨Sum.inr s⟩ ∈ F :=
          Finset.mem_biUnion.mpr ⟨h, hh, h.2.mem_toFinset.mpr hmove⟩
        rcases hz : τ.1.symm ⟨Sum.inr s⟩ with ⟨k | s'⟩
        · have hk : k ∈ Finl := Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨⟨Sum.inl k⟩, hz ▸ hmemF, by simp⟩)
          have := τ.1.apply_symm_apply ⟨Sum.inr s⟩
          rw [hz, hfix k (hM k hk)] at this
          exact nomatch congrArg ULift.down this
        · have hs' : s' ∈ Finr := Finset.mem_biUnion.mpr ⟨⟨Sum.inr s'⟩, hz ▸ hmemF, by simp⟩
          obtain ⟨m, hm⟩ := hmap s' hs'
          have := τ.1.apply_symm_apply ⟨Sum.inr s⟩
          rw [hz, hm] at this
          exact nomatch congrArg ULift.down this
      have hmap_inl : ∀ k : ℕ, ∃ m : ℕ, e'.1 ⟨Sum.inl k⟩ = ⟨Sum.inl m⟩ := by
        intro k
        rcases hres : e'.1 ⟨Sum.inl k⟩ with ⟨m | s⟩
        · exact ⟨m, rfl⟩
        · exact nomatch congrArg ULift.down (e'.1.injective (hres.trans (hfix_inr s).symm))
      have hmap_inv : ∀ k : ℕ, ∃ m : ℕ, e'.1.symm ⟨Sum.inl k⟩ = ⟨Sum.inl m⟩ := by
        intro k
        rcases hres : e'.1.symm ⟨Sum.inl k⟩ with ⟨m | s⟩
        · exact ⟨m, rfl⟩
        · have := (congrArg e'.1 hres).symm.trans (e'.1.apply_symm_apply ⟨Sum.inl k⟩)
          rw [hfix_inr s] at this
          exact nomatch congrArg ULift.down this
      let g₀ : Equiv.Perm SrcSet.{u} := {
        toFun := fun z => ⟨(hmap_inl z.down).choose⟩
        invFun := fun z => ⟨(hmap_inv z.down).choose⟩
        left_inv := fun ⟨k⟩ => by
          apply ULift.ext
          have h₁ := (hmap_inl k).choose_spec
          have h₂ := (hmap_inv (hmap_inl k).choose).choose_spec
          have := (congrArg e'.1.symm h₁).trans h₂
          rw [e'.1.symm_apply_apply] at this
          exact Sum.inl.inj (congrArg ULift.down this).symm
        right_inv := fun ⟨k⟩ => by
          apply ULift.ext
          have h₁ := (hmap_inv k).choose_spec
          have h₂ := (hmap_inl (hmap_inv k).choose).choose_spec
          have := (congrArg e'.1 h₁).trans h₂
          rw [e'.1.apply_symm_apply] at this
          exact Sum.inl.inj (congrArg ULift.down this).symm
      }
      let inlU : SrcSet.{u} → DstSet.{u} := fun z => ⟨Sum.inl z.down⟩
      have hinl_inj : Set.InjOn inlU (inlU ⁻¹' {x : DstSet.{u} | e'.1 x ≠ x}) := by
        rintro ⟨a⟩ _ ⟨b⟩ _ hab
        exact ULift.ext _ _ (Sum.inl.inj (congrArg ULift.down hab))
      have hg₀_fin : Set.Finite {z : SrcSet.{u} | g₀ z ≠ z} := by
        refine (e'.2.preimage hinl_inj).subset ?_
        rintro ⟨k⟩ hk
        change e'.1 ⟨Sum.inl k⟩ ≠ ⟨Sum.inl k⟩
        rw [(hmap_inl k).choose_spec]
        intro heq
        exact hk (ULift.ext _ _ (Sum.inl.inj (congrArg ULift.down heq)))
      refine ⟨⟨g₀, hg₀_fin⟩, ?_⟩
      apply Subtype.ext; ext ⟨k | s⟩
      · exact congrArg ULift.down (hmap_inl k).choose_spec.symm
      · exact congrArg ULift.down (hfix_inr s).symm
    exact fun h hh => hsub hh

/-! ### Part 3A: Bar classifying space `BG G`, Hausdorffness, CW structure, compact support -/

private def CSimp (m : ℕ) : Set (Fin m → ℝ) :=
  {t | (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ Monotone t}

private def OSimp (m : ℕ) : Set (Fin m → ℝ) :=
  {t | (∀ i, 0 < t i ∧ t i < 1) ∧ StrictMono t}

private lemma oSimp_subset_cSimp (m : ℕ) : OSimp m ⊆ CSimp m :=
  fun _ ⟨hb, hsm⟩ => ⟨fun i => ⟨(hb i).1.le, (hb i).2.le⟩, hsm.monotone⟩

private lemma isCompact_cSimp (m : ℕ) : IsCompact (CSimp m) := by
  let box : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hcl : IsClosed {t : Fin m → ℝ | Monotone t} := by
    have heq : {t : Fin m → ℝ | Monotone t} =
        ⋂ (i : Fin m) (j : Fin m) (_ : i ≤ j), {t : Fin m → ℝ | t i ≤ t j} := by
      ext t; simp [Monotone]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j)
  have hsub : CSimp m = box ∩ {t | Monotone t} := by
    ext t
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun i _ => h1 i, h2⟩, fun ⟨h1, h2⟩ => ⟨fun i => h1 i trivial, h2⟩⟩
  rw [hsub]
  exact hbox.inter_right hcl

private structure BG (G : Type u) [Group G] : Type u where
  dim : ℕ
  label : Fin dim → G
  label_ne_one : ∀ i, label i ≠ 1
  coord : Fin dim → ℝ
  coord_pos : ∀ i, 0 < coord i
  coord_lt_one : ∀ i, coord i < 1
  coord_strictMono : StrictMono coord

private lemma bg_ext {G : Type u} [Group G] {x y : BG G}
    (hd : x.dim = y.dim)
    (hl : ∀ i : Fin x.dim, x.label i = y.label (i.cast hd))
    (hc : ∀ i : Fin x.dim, x.coord i = y.coord (i.cast hd)) : x = y := by
  cases x with | mk dx lx hln cx hcp hcl hcs =>
  cases y with | mk dy ly hyln cy hycp hycl hycs =>
  simp only at hd hl hc
  subst hd
  have hl' : lx = ly := funext hl
  have hc' : cx = cy := funext hc
  subst hl' hc'
  rfl

private def baseBG (G : Type u) [Group G] : BG G where
  dim := 0
  label := Fin.elim0
  label_ne_one i := i.elim0
  coord := Fin.elim0
  coord_pos i := i.elim0
  coord_lt_one i := i.elim0
  coord_strictMono i := i.elim0

private noncomputable def finOrdProd {G : Type u} [Group G] :
    ∀ {m : ℕ}, (Fin m → G) → (Fin m → Prop) → G
  | 0, _, _ => 1
  | m + 1, g, P =>
      by
        classical
        exact finOrdProd (fun i : Fin m => g i.castSucc) (fun i : Fin m => P i.castSucc) *
          (if P (Fin.last m) then g (Fin.last m) else 1)

private lemma finOrdProd_congr {G : Type u} [Group G] {m : ℕ}
    (g₁ g₂ : Fin m → G) (P₁ P₂ : Fin m → Prop)
    (hP : ∀ i, P₁ i ↔ P₂ i) (hg : ∀ i, P₁ i → g₁ i = g₂ i) :
    finOrdProd g₁ P₁ = finOrdProd g₂ P₂ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    classical
    simp only [finOrdProd]
    rw [ih _ _ _ _ (fun i => hP i.castSucc) (fun i hi => hg i.castSucc hi)]
    by_cases h : P₁ (Fin.last m)
    · have h₂ : P₂ (Fin.last m) := (hP _).mp h
      simp [h, h₂, hg _ h]
    · have h₂ : ¬ P₂ (Fin.last m) := fun hp => h ((hP _).mpr hp)
      simp [h, h₂]

private lemma finOrdProd_false {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) (P : Fin m → Prop) (h : ∀ i, ¬ P i) :
    finOrdProd g P = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    classical
    simp [finOrdProd, ih _ _ (fun i => h i.castSucc), h (Fin.last m)]

private lemma finOrdProd_unique {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) (P : Fin m → Prop) (i₀ : Fin m)
    (hi : P i₀) (huniq : ∀ j, P j → j = i₀) :
    finOrdProd g P = g i₀ := by
  induction m with
  | zero => exact i₀.elim0
  | succ m ih =>
    classical
    simp only [finOrdProd]
    rcases Fin.eq_castSucc_or_eq_last i₀ with ⟨k, rfl⟩ | rfl
    · have hlast : ¬ P (Fin.last m) :=
        fun hl => (Fin.castSucc_ne_last k).symm (huniq (Fin.last m) hl)
      have hk : ∀ j : Fin m, P j.castSucc → j = k :=
        fun j hj => Fin.castSucc_inj.mp (huniq j.castSucc hj)
      simp [hlast, ih _ _ k hi hk]
    · rw [finOrdProd_false _ _ (fun j hj => Fin.castSucc_ne_last j (huniq j.castSucc hj))]
      simp [hi]

private lemma finOrdProd_map {G H : Type u} [Group G] [Group H] (φ : G →* H)
    {m : ℕ} (g : Fin m → G) (P : Fin m → Prop) :
    φ (finOrdProd g P) = finOrdProd (φ ∘ g) P := by
  induction m with
  | zero => exact φ.map_one
  | succ m ih =>
    classical
    simp only [finOrdProd, map_mul, ih]
    by_cases h : P (Fin.last m) <;> simp [h, Function.comp_def]

private lemma finOrdProd_split {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) (P Q : Fin m → Prop)
    (hdisj : ∀ i, ¬ (P i ∧ Q i))
    (hord : ∀ i j, P i → Q j → i < j) :
    finOrdProd g (fun i => P i ∨ Q i) = finOrdProd g P * finOrdProd g Q := by
  induction m with
  | zero => simp [finOrdProd]
  | succ m ih =>
    classical
    simp only [finOrdProd]
    rw [ih _ _ _ (fun i h => hdisj i.castSucc h)
      (fun i j hp hq => Fin.castSucc_lt_castSucc_iff.mp (hord i.castSucc j.castSucc hp hq))]
    by_cases hq : Q (Fin.last m)
    · have hnp : ¬ P (Fin.last m) := fun hp => hdisj _ ⟨hp, hq⟩
      simp [hq, hnp, mul_assoc]
    · by_cases hp : P (Fin.last m)
      · have hq0 : finOrdProd (fun i : Fin m => g i.castSucc) (fun i => Q i.castSucc) = 1 :=
          finOrdProd_false _ _ fun j hj =>
            (Fin.castSucc_lt_last j).not_gt (hord (Fin.last m) j.castSucc hp hj)
        simp [hp, hq, hq0]
      · simp [hp, hq]

/-- Partition a predicate `P` by a monotone real coordinate `t : Fin m -> R` into the ordered
product over a sorted `Finset R` containing `{t i | P i}`. -/
private lemma finOrdProd_by_levels {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) (t : Fin m → ℝ) (ht : Monotone t) (P : Fin m → Prop) :
    ∀ (L : List ℝ), L.Pairwise (· < ·) → (∀ i, P i → t i ∈ L) →
      finOrdProd g P = (L.map (fun r => finOrdProd g (fun i => P i ∧ t i = r))).prod
  | [], _, hmem => by
      rw [List.map_nil, List.prod_nil]
      exact finOrdProd_false g P fun i hi => List.not_mem_nil (hmem i hi)
  | r :: rs, hsort, hmem => by
      have hrs_gt : ∀ s ∈ rs, r < s :=
        fun s hs => List.rel_of_pairwise_cons hsort hs
      have hsplit := finOrdProd_split g (fun i => P i ∧ t i = r) (fun i => P i ∧ t i ∈ rs)
        (fun i ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => (hrs_gt (t i) h2).ne' h1)
        (fun i j ⟨_, h1⟩ ⟨_, h2⟩ => by
          by_contra hge
          have hle : j ≤ i := le_of_not_gt hge
          have := ht hle
          rw [h1] at this
          exact (hrs_gt (t j) h2).not_ge this)
      have heqv : ∀ i, P i ↔ (P i ∧ t i = r) ∨ (P i ∧ t i ∈ rs) := fun i =>
        ⟨fun hp => by
          rcases List.mem_cons.mp (hmem i hp) with he | hm
          · exact Or.inl ⟨hp, he⟩
          · exact Or.inr ⟨hp, hm⟩,
         fun h => h.elim And.left And.left⟩
      rw [finOrdProd_congr g g P _ heqv (fun _ _ => rfl), hsplit, List.map_cons, List.prod_cons,
        finOrdProd_by_levels g t ht (fun i => P i ∧ t i ∈ rs) rs hsort.tail (fun _ h => h.2)]
      refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left fun s hs => ?_))
      exact finOrdProd_congr g g _ _
        (fun i => ⟨fun ⟨⟨hp, _⟩, he⟩ => ⟨hp, he⟩, fun ⟨hp, he⟩ => ⟨⟨hp, he ▸ hs⟩, he⟩⟩)
        (fun _ _ => rfl)

/-- Evaluate an `m`-tuple of group elements and a monotone tuple `t : Fin m -> R` into `BG G`. -/
private noncomputable def evalRaw {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) (t : Fin m → ℝ) : BG G := by
  classical
  let supp : Finset ℝ :=
    ((Finset.univ.image t).filter (fun r => 0 < r ∧ r < 1 ∧
      finOrdProd g (fun i => t i = r) ≠ 1))
  let L : List ℝ := supp.sort (· ≤ ·)
  have hlt : L.Pairwise (· < ·) := supp.sortedLT_sort.pairwise
  have hmem : ∀ i : Fin L.length, L.get i ∈ supp :=
    fun i => (supp.mem_sort (· ≤ ·)).mp (List.get_mem L i)
  exact {
    dim := L.length
    label := fun i => finOrdProd g (fun j => t j = L.get i)
    label_ne_one := fun i => (Finset.mem_filter.mp (hmem i)).2.2.2
    coord := fun i => L.get i
    coord_pos := fun i => (Finset.mem_filter.mp (hmem i)).2.1
    coord_lt_one := fun i => (Finset.mem_filter.mp (hmem i)).2.2.1
    coord_strictMono := fun i j hij => List.pairwise_iff_get.mp hlt i j hij
  }

/-- Canonical characterization of `evalRaw g t`. -/
private lemma evalRaw_eq_iff {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) (t : Fin m → ℝ) (x : BG G) :
    evalRaw g t = x ↔
      (∀ r : ℝ, 0 < r → r < 1 →
        (finOrdProd g (fun j => t j = r) ≠ 1 → ∃ i, x.coord i = r)) ∧
      (∀ i : Fin x.dim, finOrdProd g (fun j => t j = x.coord i) = x.label i) := by
  classical
  constructor
  · rintro rfl
    refine ⟨fun r hr0 hr1 hne => ?_, fun i => rfl⟩
    by_cases himg : r ∈ Finset.univ.image t
    · have hmem : r ∈ (Finset.univ.image t).filter
          (fun r => 0 < r ∧ r < 1 ∧ finOrdProd g (fun i => t i = r) ≠ 1) :=
        Finset.mem_filter.mpr ⟨himg, hr0, hr1, hne⟩
      have hmemL : r ∈ ((Finset.univ.image t).filter
          (fun r => 0 < r ∧ r < 1 ∧ finOrdProd g (fun i => t i = r) ≠ 1)).sort (· ≤ ·) :=
        (Finset.mem_sort (· ≤ ·)).mpr hmem
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmemL
      exact ⟨idx, hidx⟩
    · refine False.elim (hne (finOrdProd_false g _ fun j hj => himg ?_))
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  · rintro ⟨hcov, hlab⟩
    let z := evalRaw g t
    have hset : ∀ r : ℝ, (∃ i, z.coord i = r) ↔ (∃ i, x.coord i = r) := by
      intro r
      constructor
      · rintro ⟨i, rfl⟩
        exact hcov (z.coord i) (z.coord_pos i) (z.coord_lt_one i) (z.label_ne_one i)
      · rintro ⟨i, rfl⟩
        have hne : finOrdProd g (fun j => t j = x.coord i) ≠ 1 := by
          rw [hlab i]; exact x.label_ne_one i
        have himg : x.coord i ∈ Finset.univ.image t := by
          by_contra hni
          exact hne (finOrdProd_false g _ fun j hj =>
            hni (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩))
        have hmemL : x.coord i ∈ ((Finset.univ.image t).filter
            (fun r => 0 < r ∧ r < 1 ∧ finOrdProd g (fun j => t j = r) ≠ 1)).sort (· ≤ ·) :=
          (Finset.mem_sort (· ≤ ·)).mpr
            (Finset.mem_filter.mpr ⟨himg, x.coord_pos i, x.coord_lt_one i, hne⟩)
        exact List.mem_iff_get.mp hmemL
    have hcrange : Set.range z.coord = Set.range x.coord := Set.ext hset
    have hfeq : Finset.univ.image z.coord = Finset.univ.image x.coord := by
      ext r; simpa using hset r
    have hcard : z.dim = x.dim := by
      have h₁ := Finset.card_image_of_injective Finset.univ z.coord_strictMono.injective
      have h₂ := Finset.card_image_of_injective Finset.univ x.coord_strictMono.injective
      simpa using h₁.symm.trans ((congrArg Finset.card hfeq).trans h₂)
    have hcoord : ∀ i : Fin z.dim, z.coord i = x.coord (i.cast hcard) := by
      have hmono_eq : ∀ {k : ℕ} (a b : Fin k → ℝ), StrictMono a → StrictMono b →
          Set.range a = Set.range b → a = b := by
        intro k a b ha hb hr
        have hsub : ∀ (u v : Fin k → ℝ), StrictMono u → StrictMono v →
            Set.range u ⊆ Set.range v → ∀ i, v i ≤ u i := by
          intro u v hu hv hrv i
          rcases k with _ | k
          · exact i.elim0
          induction i using Fin.induction with
          | zero =>
            obtain ⟨j, hj⟩ := hrv ⟨0, rfl⟩
            exact hj ▸ hv.monotone (Fin.zero_le j)
          | succ i ih =>
            obtain ⟨j, hj⟩ := hrv ⟨i.succ, rfl⟩
            have hlt : v i.castSucc < v j :=
              lt_of_le_of_lt ih (hj ▸ hu (i.castSucc_lt_succ))
            have hij : i.succ ≤ j := hv.lt_iff_lt.mp hlt
            exact hj ▸ hv.monotone hij
        funext i
        exact le_antisymm
          (hsub b a hb ha hr.symm.subset i)
          (hsub a b ha hb hr.subset i)
      have heq := hmono_eq z.coord (fun i : Fin z.dim => x.coord (i.cast hcard))
        z.coord_strictMono (x.coord_strictMono.comp (fun _ _ h => h))
        (by
          ext r; simp only [Set.mem_range]
          refine (hset r).trans ⟨fun ⟨j, hj⟩ => ⟨j.cast hcard.symm, by simpa using hj⟩,
            fun ⟨i, hi⟩ => ⟨i.cast hcard, hi⟩⟩)
      exact congrFun heq
    exact bg_ext hcard (fun i =>
      (congrArg (fun r => finOrdProd g (fun j => t j = r)) (hcoord i)).trans (hlab _)) hcoord

private lemma evalRaw_self {G : Type u} [Group G] (x : BG G) :
    evalRaw x.label x.coord = x :=
  (evalRaw_eq_iff x.label x.coord x).mpr
    ⟨fun r _ _ hne => by
      by_contra hno
      exact hne (finOrdProd_false _ _ fun j hj => hno ⟨j, hj⟩),
     fun i => finOrdProd_unique x.label _ i rfl
       (fun j hj => x.coord_strictMono.injective hj)⟩

private lemma evalRaw_oSimp {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) (hg : ∀ i, g i ≠ 1) {t : Fin m → ℝ} (ht : t ∈ OSimp m) :
    evalRaw g t = ⟨m, g, hg, t, fun i => (ht.1 i).1, fun i => (ht.1 i).2, ht.2⟩ :=
  evalRaw_self ⟨m, g, hg, t, fun i => (ht.1 i).1, fun i => (ht.1 i).2, ht.2⟩

private lemma evalRaw_interval_prod {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) {t : Fin m → ℝ} (ht : Monotone t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    finOrdProd (evalRaw g t).label
        (fun i => a < (evalRaw g t).coord i ∧ (evalRaw g t).coord i < b) =
      finOrdProd g (fun j => a < t j ∧ t j < b) := by
  classical
  let x := evalRaw g t
  let S : Finset ℝ := (Finset.univ.image t).filter (fun r => a < r ∧ r < b)
  let L : List ℝ := S.sort (· ≤ ·)
  have hlt : L.Pairwise (· < ·) := S.sortedLT_sort.pairwise
  have hR := finOrdProd_by_levels g t ht (fun j => a < t j ∧ t j < b) L hlt
    (fun j hj => (S.mem_sort (· ≤ ·)).mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem t (Finset.mem_univ j), hj⟩))
  have hL := finOrdProd_by_levels x.label x.coord x.coord_strictMono.monotone
    (fun i => a < x.coord i ∧ x.coord i < b) L hlt
    (fun i hi => by
      have hne : finOrdProd g (fun j => t j = x.coord i) ≠ 1 := x.label_ne_one i
      have himg : x.coord i ∈ Finset.univ.image t := by
        by_contra hni
        exact hne (finOrdProd_false g _ fun j hj =>
          hni (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩))
      exact (S.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨himg, hi⟩))
  rw [hL, hR]
  refine congrArg List.prod (List.map_congr_left fun r hr => ?_)
  have hrS : r ∈ S := (S.mem_sort (· ≤ ·)).mp hr
  have hrab : a < r ∧ r < b := (Finset.mem_filter.mp hrS).2
  have hr0 : 0 < r := lt_of_le_of_lt ha hrab.1
  have hr1 : r < 1 := lt_of_lt_of_le hrab.2 hb
  have hrhs : finOrdProd g (fun j => (a < t j ∧ t j < b) ∧ t j = r) =
      finOrdProd g (fun j => t j = r) :=
    finOrdProd_congr g g _ _ (fun j => ⟨And.right, fun he => ⟨he ▸ hrab, he⟩⟩) (fun _ _ => rfl)
  rw [hrhs]
  have ⟨hcov, hlab⟩ := (evalRaw_eq_iff g t x).mp rfl
  by_cases hne : finOrdProd g (fun j => t j = r) = 1
  · rw [hne]
    refine finOrdProd_false _ _ fun i ⟨_, hi⟩ => x.label_ne_one i ?_
    rw [← hlab i, hi, hne]
  · obtain ⟨i₀, hi₀⟩ := hcov r hr0 hr1 hne
    rw [← hi₀, hlab i₀]
    exact finOrdProd_unique x.label _ i₀ ⟨hi₀ ▸ hrab, rfl⟩
      (fun j ⟨_, hj⟩ => x.coord_strictMono.injective hj)

private noncomputable def evalBG {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) (t : CSimp m) : BG G :=
  evalRaw g t.1

/-- Weak topology on `BG G` coinduced by all simplicial evaluation maps `evalBG g`. -/
private noncomputable instance bgTop (G : Type u) [Group G] : TopologicalSpace (BG G) :=
  ⨆ (m : ℕ) (g : Fin m → G),
    TopologicalSpace.coinduced (evalBG g) instTopologicalSpaceSubtype

private lemma isOpen_bg_iff {G : Type u} [Group G] (U : Set (BG G)) :
    @IsOpen (BG G) (bgTop G) U ↔
      ∀ (m : ℕ) (g : Fin m → G), IsOpen ((evalBG g) ⁻¹' U) := by
  simp [isOpen_iSup_iff, isOpen_coinduced]

private lemma isClosed_bg_iff {G : Type u} [Group G] (A : Set (BG G)) :
    @IsClosed (BG G) (bgTop G) A ↔
      ∀ (m : ℕ) (g : Fin m → G), IsClosed ((evalBG g) ⁻¹' A) := by
  rw [← isOpen_compl_iff, isOpen_bg_iff]; simp only [← isOpen_compl_iff, Set.preimage_compl]

private lemma continuous_evalBG {G : Type u} [Group G] {m : ℕ} (g : Fin m → G) :
    @Continuous (CSimp m) (BG G) instTopologicalSpaceSubtype (bgTop G) (evalBG g) := by
  rw [continuous_def]
  intro U hU
  exact (isOpen_bg_iff U).mp hU m g

/-- Dropping indices where `g i = 1` reduces `evalBG g` to nondegenerate cells. -/
private lemma isClosed_bg_iff_nondeg {G : Type u} [Group G] (A : Set (BG G)) :
    @IsClosed (BG G) (bgTop G) A ↔
      ∀ (m : ℕ) (g : Fin m → {γ : G // γ ≠ 1}),
        IsClosed ((evalBG (fun i => (g i).1)) ⁻¹' A) := by
  refine ⟨fun h m g => (isClosed_bg_iff A).mp h m _, fun h => (isClosed_bg_iff A).mpr ?_⟩
  intro m
  induction m with
  | zero =>
    intro g
    exact h 0 Fin.elim0
  | succ m ih =>
    intro g
    by_cases hall : ∀ i : Fin (m + 1), g i ≠ 1
    · exact h (m + 1) (fun i => ⟨g i, hall i⟩)
    · have hex : ∃ i₀ : Fin (m + 1), g i₀ = 1 := by
        by_contra hno; exact hall fun i hi => hno ⟨i, hi⟩
      obtain ⟨i₀, hi₀⟩ := hex
      let proj : CSimp (m + 1) → CSimp m := fun t =>
        ⟨fun j => t.1 (i₀.succAbove j),
          fun j => t.2.1 (i₀.succAbove j),
          t.2.2.comp (Fin.strictMono_succAbove i₀).monotone⟩
      have hproj_cont : Continuous proj :=
        Continuous.subtype_mk (continuous_pi fun j =>
          (continuous_apply (i₀.succAbove j)).comp
            (continuous_subtype_val : Continuous (Subtype.val : CSimp (m + 1) → _))) _
      let g' : Fin m → G := fun j => g (i₀.succAbove j)
      have hprod : ∀ (r : ℝ) (t : Fin (m + 1) → ℝ),
          finOrdProd g (fun j => t j = r) = finOrdProd g' (fun j => t (i₀.succAbove j) = r) := by
        intro r t
        -- One-step omission of `i₀` where `g i₀ = 1`
        have homit : ∀ {k : ℕ} (f : Fin (k + 1) → G) (idx : Fin (k + 1)) (_ : f idx = 1)
            (P : Fin (k + 1) → Prop),
            finOrdProd f P =
              finOrdProd (fun j : Fin k => f (idx.succAbove j))
                (fun j : Fin k => P (idx.succAbove j)) := by
          intro k
          induction k with
          | zero =>
            intro f idx h1 P
            have : idx = 0 := Fin.ext (by omega); subst this
            classical
            simp [finOrdProd, h1]
          | succ k ihk =>
            intro f idx h1 P
            classical
            revert h1
            refine Fin.lastCases ?_ ?_ idx
            · intro h1
              rw [finOrdProd]
              simp only [h1, ite_self, mul_one, Fin.succAbove_last]
            · intro idx' h1
              rw [finOrdProd, ihk (fun j : Fin (k + 1) => f j.castSucc) idx' h1
                (fun j : Fin (k + 1) => P j.castSucc)]
              symm
              rw [finOrdProd]
              have hlast : idx'.castSucc.succAbove (Fin.last k) = Fin.last (k + 1) := by
                simp only [Fin.succAbove]
                rw [if_neg (not_lt.mpr (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _)))]
                rfl
              have hcs : ∀ j : Fin k,
                  idx'.castSucc.succAbove j.castSucc = (idx'.succAbove j).castSucc := by
                intro j
                simp only [Fin.succAbove]
                by_cases hlt : j.castSucc < idx'
                · have hlt2 : j.castSucc.castSucc < idx'.castSucc :=
                    Fin.castSucc_lt_castSucc_iff.mpr hlt
                  simp [hlt, hlt2]
                · have hlt2 : ¬ j.castSucc.castSucc < idx'.castSucc :=
                    fun hh => hlt (Fin.castSucc_lt_castSucc_iff.mp hh)
                  simp [hlt, hlt2]
              simp only [hlast, hcs]
        exact homit g i₀ hi₀ (fun j => t j = r)
      have heval : evalBG g = evalBG g' ∘ proj := by
        funext t
        refine (evalRaw_eq_iff g t.1 (evalBG g' (proj t))).mpr ?_
        have ⟨hc, hl⟩ := (evalRaw_eq_iff g' (proj t).1 (evalBG g' (proj t))).mp rfl
        exact ⟨fun r hr0 hr1 hne => hc r hr0 hr1 (by rwa [← hprod r t.1]),
          fun i => (hprod _ t.1).trans (hl i)⟩
      rw [heval, Set.preimage_comp]
      exact (ih g').preimage hproj_cont

/-- Interval step-function occupancy and two-point correlation on `BG G` (used for both
`T2Space (BG G)` and the universal covering space `EG G -> BG G`!). -/
private noncomputable def segLeft {m : ℕ} (t : Fin m → ℝ) (p : Fin (m + 1)) : ℝ :=
  if h : p.val = 0 then 0 else t ⟨p.val - 1, by omega⟩

private noncomputable def segRight {m : ℕ} (t : Fin m → ℝ) (p : Fin (m + 1)) : ℝ :=
  if h : p.val < m then t ⟨p.val, h⟩ else 1

private noncomputable def segOverlap {m : ℕ} (t : Fin m → ℝ) (a b : ℝ) (p : Fin (m + 1)) : ℝ :=
  max 0 (min (segRight t p) b - max (segLeft t p) a)

private lemma continuous_segOverlap (m : ℕ) (a b : ℝ) (p : Fin (m + 1)) :
    Continuous (fun t : Fin m → ℝ => segOverlap t a b p) := by
  have hL : Continuous (fun t : Fin m → ℝ => segLeft t p) := by
    unfold segLeft
    split_ifs with h
    · exact continuous_const
    · exact continuous_apply (⟨p.val - 1, by omega⟩ : Fin m)
  have hR : Continuous (fun t : Fin m → ℝ => segRight t p) := by
    unfold segRight
    split_ifs with h
    · exact continuous_apply (⟨p.val, h⟩ : Fin m)
    · exact continuous_const
  exact continuous_const.max ((hR.min continuous_const).sub (hL.max continuous_const))

private noncomputable def prefProd {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) (p : Fin (m + 1)) : G :=
  finOrdProd g (fun i => i.val < p.val)

private lemma segLeft_le_segRight {m : ℕ} {t : Fin m → ℝ} (ht : t ∈ CSimp m)
    (p : Fin (m + 1)) : segLeft t p ≤ segRight t p := by
  unfold segLeft segRight
  by_cases h1 : p.val = 0
  · by_cases h2 : p.val < m
    · rw [dif_pos h1, dif_pos h2]; exact (ht.1 ⟨p.val, h2⟩).1
    · rw [dif_pos h1, dif_neg h2]; norm_num
  · by_cases h2 : p.val < m
    · rw [dif_neg h1, dif_pos h2]
      exact ht.2 (show (⟨p.val - 1, by omega⟩ : Fin m) ≤ ⟨p.val, h2⟩ by
        change p.val - 1 ≤ p.val; omega)
    · rw [dif_neg h1, dif_neg h2]; exact (ht.1 ⟨p.val - 1, by omega⟩).2

private lemma clamp_seg_diff {A B l0 l1 a b : ℝ}
    (ha : a ≤ l0) (hl : l0 ≤ l1) (hb : l1 ≤ b) (huv : max A a ≤ min B b) :
    max 0 (min B l1 - max A l0) =
      min (max l1 (max A a)) (min B b) - min (max l0 (max A a)) (min B b) := by
  set u := max A a
  set v := min B b
  have hmin : min B l1 = min l1 v := by
    rw [min_comm l1 v, min_assoc, min_eq_right hb]
  have hmax : max A l0 = max l0 u := by
    rw [max_comm l0 u, max_assoc, max_eq_right ha]
  rw [hmin, hmax]
  by_cases h1 : l1 ≤ u
  · have h0 : l0 ≤ u := hl.trans h1
    rw [max_eq_right h1, max_eq_right h0, min_eq_left huv, sub_self,
      max_eq_left (by linarith [min_le_left l1 v])]
  · by_cases h2 : v ≤ l0
    · have h3 : v ≤ l1 := h2.trans hl
      rw [min_eq_right (h3.trans (le_max_left l1 u)),
        min_eq_right (h2.trans (le_max_left l0 u)), sub_self,
        max_eq_left (by linarith [min_le_right l1 v, le_max_left l0 u])]
    · have hu1 : u ≤ l1 := le_of_not_ge h1
      have h0v : l0 ≤ v := le_of_not_ge h2
      have hmid : max l0 u ≤ min l1 v := le_min (max_le hl hu1) (max_le h0v huv)
      rw [max_eq_right (sub_nonneg.mpr hmid), max_eq_left hu1,
        min_eq_left (max_le h0v huv)]

private lemma clamp_seg_nonpos {A B l0 l1 a b : ℝ}
    (ha : a ≤ l0) (hb : l1 ≤ b) (huv : ¬ max A a ≤ min B b) :
    min B l1 - max A l0 ≤ 0 := by
  have h1 : min B l1 ≤ min B b := min_le_min_left B hb
  have h2 : max A a ≤ max A l0 := max_le_max_left A ha
  linarith

private lemma segOverlap_sum_eq {m : ℕ} {t : Fin m → ℝ} (ht : t ∈ CSimp m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    ∑ p : Fin (m + 1), segOverlap t a b p = b - a := by
  let clamp : ℕ → ℝ := fun k =>
    min (max (if hk : k = 0 then 0 else if hk2 : k - 1 < m then t ⟨k - 1, hk2⟩ else 1) a) b
  have hterm : ∀ p : Fin (m + 1), segOverlap t a b p = clamp (p.val + 1) - clamp p.val := by
    intro p
    have hlr : segLeft t p ≤ segRight t p := segLeft_le_segRight ht p
    have hcl : clamp p.val = min (max (segLeft t p) a) b := by
      simp only [clamp, segLeft]
      by_cases h1 : p.val = 0
      · simp [h1]
      · have hm : p.val - 1 < m := by omega
        simp [h1, hm]
    have hcr : clamp (p.val + 1) = min (max (segRight t p) a) b := by
      simp only [clamp, segRight, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    rw [hcl, hcr]
    have hcd := clamp_seg_diff (A := a) (B := b) (l0 := segLeft t p) (l1 := segRight t p)
      (a := 0) (b := 1)
      (by
        unfold segLeft; split_ifs with h0
        · exact le_rfl
        · exact (ht.1 _).1)
      hlr
      (by
        unfold segRight; split_ifs with hm
        · exact (ht.1 _).2
        · exact le_rfl)
      (by rw [max_eq_left ha, min_eq_left hb]; exact hab)
    rw [max_eq_left ha, min_eq_left hb, min_comm b, max_comm a] at hcd
    exact hcd
  have htel : ∀ k : ℕ, ∑ i ∈ Finset.range k, (clamp (i + 1) - clamp i) = clamp k - clamp 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  calc ∑ p : Fin (m + 1), segOverlap t a b p
      = ∑ p : Fin (m + 1), (clamp (p.val + 1) - clamp p.val) :=
          Finset.sum_congr rfl fun p _ => hterm p
    _ = ∑ i ∈ Finset.range (m + 1), (clamp (i + 1) - clamp i) :=
          Fin.sum_univ_eq_sum_range (fun i => clamp (i + 1) - clamp i) (m + 1)
    _ = clamp (m + 1) - clamp 0 := htel (m + 1)
    _ = b - a := by
          have hc0 : clamp 0 = a := by
            simp [clamp, max_eq_right ha, min_eq_left hab]
          have hcm : clamp (m + 1) = b := by
            have h1a : a ≤ 1 := hab.trans hb
            simp [clamp, max_eq_left h1a, min_eq_right hb]
          rw [hcm, hc0]

/-- Occupancy measure of value `h : G` on `[a, b]` for the raw step function starting at `g₀`. -/
private noncomputable def rawOcc {G : Type u} [Group G] {m : ℕ}
    (g₀ : G) (g : Fin m → G) (t : Fin m → ℝ) (a b : ℝ) (h : G) : ℝ := by
  classical
  exact ∑ p : Fin (m + 1), if g₀ * prefProd g p = h then segOverlap t a b p else 0

/-- Fundamental invariance: `rawOcc` agrees with the canonical normal form `evalRaw g t` up to
the initial shift `prodZero g t = finOrdProd g (fun j => t j ≤ 0)`. -/
private lemma rawOcc_evalRaw {G : Type u} [Group G] {m : ℕ}
    (g₀ : G) (g : Fin m → G) {t : Fin m → ℝ} (ht : t ∈ CSimp m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (h : G) :
    rawOcc (g₀ * finOrdProd g (fun j => t j = 0))
        (evalRaw g t).label (evalRaw g t).coord a b h =
      rawOcc g₀ g t a b h := by
  classical
  -- Both sides equal the sum over open intervals between consecutive distinct points of
  -- `{0, 1} ∪ range t`! Namely, for every `u ∈ (0, 1)` not in `range t`, the initial product of
  -- `(g₀ * prod(=0), evalRaw g t)` below `u` equals `g₀ * finOrdProd g (t j < u)`!
  let x := evalRaw g t
  have hval : ∀ u : ℝ, 0 < u → u < 1 → (∀ j, t j ≠ u) →
      (g₀ * finOrdProd g (fun j => t j = 0)) *
        finOrdProd x.label (fun i => x.coord i < u) =
      g₀ * finOrdProd g (fun j => t j < u) := by
    intro u hu0 hu1 hnu
    rw [mul_assoc]
    refine congrArg (g₀ * ·) ?_
    have hiu : finOrdProd x.label (fun i => x.coord i < u) =
        finOrdProd g (fun j => 0 < t j ∧ t j < u) := by
      have heq := evalRaw_interval_prod g ht.2 (le_refl 0) hu1.le
      refine (finOrdProd_congr x.label x.label _ _
        (fun i => ⟨fun h => ⟨x.coord_pos i, h⟩, And.right⟩) (fun _ _ => rfl)).trans heq
    rw [hiu, ← finOrdProd_split g (fun j => t j = 0) (fun j => 0 < t j ∧ t j < u)
      (fun j ⟨h1, h2, _⟩ => h2.ne' h1)
      (fun i j hi ⟨hj, _⟩ => by
        by_contra hge
        have := ht.2 (le_of_not_gt hge)
        linarith)]
    exact finOrdProd_congr g g _ _
      (fun j => ⟨fun h => h.elim (fun h0 => h0 ▸ hu0) And.right,
        fun hlt => by
          rcases eq_or_lt_of_le (ht.1 j).1 with h0 | hp
          · exact Or.inl h0.symm
          · exact Or.inr ⟨hp, hlt⟩⟩)
      (fun _ _ => rfl)
  -- Refine both partitions to the common sorted grid `pts = ({a, b} ∪ image t) ∩ [a, b]`!
  let pts : Finset ℝ := ({a, b} ∪ Finset.univ.image t).filter (fun r => a ≤ r ∧ r ≤ b)
  let L : List ℝ := pts.sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := pts.sortedLT_sort.pairwise
  have hmem_pts : ∀ r : ℝ, r ∈ L ↔ r ∈ pts := fun r => pts.mem_sort (· ≤ ·)
  have ha_mem : a ∈ L := (hmem_pts a).mpr (Finset.mem_filter.mpr ⟨by simp, le_rfl, hab⟩)
  have hb_mem : b ∈ L := (hmem_pts b).mpr (Finset.mem_filter.mpr ⟨by simp, hab, le_rfl⟩)
  have hgrid : ∀ {k : ℕ} (g₁ : G) (f : Fin k → G) (s : Fin k → ℝ) (hs : s ∈ CSimp k),
      (∀ j : Fin k, a < s j → s j < b → s j ∈ L) →
      rawOcc g₁ f s a b h =
        ∑ idx : Fin (L.length - 1),
          if g₁ * finOrdProd f (fun j => s j <
              (L.get ⟨idx.val, by omega⟩ + L.get ⟨idx.val + 1, by omega⟩) / 2) = h
          then L.get ⟨idx.val + 1, by omega⟩ - L.get ⟨idx.val, by omega⟩
          else 0 := by
    intro k g₁ f s hs hsL
    have hsplit_seg : ∀ p : Fin (k + 1),
        segOverlap s a b p =
          ∑ idx : Fin (L.length - 1),
            max 0 (min (segRight s p) (L.get ⟨idx.val + 1, by omega⟩) -
              max (segLeft s p) (L.get ⟨idx.val, by omega⟩)) := by
      intro p
      let u := max (segLeft s p) a
      let v := min (segRight s p) b
      have hhead : L ≠ [] := List.ne_nil_of_mem ha_mem
      have hL0 : L.get ⟨0, List.length_pos_of_ne_nil hhead⟩ = a := by
        have hle : L.get ⟨0, List.length_pos_of_ne_nil hhead⟩ ≤ a := by
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha_mem
          rw [← hi]
          rcases eq_or_lt_of_le (Nat.zero_le i.val) with h0 | hpos
          · exact le_of_eq (congrArg L.get (Fin.ext h0))
          · exact (List.pairwise_iff_get.mp hL_lt ⟨0, _⟩ i hpos).le
        have hge : a ≤ L.get ⟨0, List.length_pos_of_ne_nil hhead⟩ :=
          (Finset.mem_filter.mp ((hmem_pts _).mp (List.get_mem L _))).2.1
        exact le_antisymm hle hge
      have hLlast : L.get ⟨L.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hhead)
          Nat.one_pos⟩ = b := by
        let lastF : Fin L.length :=
          ⟨L.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hhead) Nat.one_pos⟩
        have hge : b ≤ L.get lastF := by
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hb_mem
          rw [← hi]
          rcases eq_or_lt_of_le (show i.val ≤ lastF.val by simp [lastF]; omega) with he | hlt
          · exact le_of_eq (congrArg L.get (Fin.ext he))
          · exact (List.pairwise_iff_get.mp hL_lt i lastF hlt).le
        have hle : L.get lastF ≤ b :=
          (Finset.mem_filter.mp ((hmem_pts _).mp (List.get_mem L lastF))).2.2
        exact le_antisymm hle hge
      by_cases huv : u ≤ v
      · let cl : ℕ → ℝ := fun q =>
          if hq : q < L.length then min (max (L.get ⟨q, hq⟩) u) v else v
        have htm : ∀ idx : Fin (L.length - 1),
            max 0 (min (segRight s p) (L.get ⟨idx.val + 1, by omega⟩) -
              max (segLeft s p) (L.get ⟨idx.val, by omega⟩)) =
              cl (idx.val + 1) - cl idx.val := by
          intro idx
          have h1 : idx.val < L.length := by omega
          have h2 : idx.val + 1 < L.length := by omega
          have hlt12 : L.get ⟨idx.val, h1⟩ < L.get ⟨idx.val + 1, h2⟩ :=
            List.pairwise_iff_get.mp hL_lt ⟨idx.val, h1⟩ ⟨idx.val + 1, h2⟩
              (Nat.lt_succ_self _)
          have ha1 : a ≤ L.get ⟨idx.val, h1⟩ :=
            (Finset.mem_filter.mp ((hmem_pts _).mp (List.get_mem L _))).2.1
          have hb2 : L.get ⟨idx.val + 1, h2⟩ ≤ b :=
            (Finset.mem_filter.mp ((hmem_pts _).mp (List.get_mem L _))).2.2
          simp only [cl, h1, h2, ↓reduceDIte]
          exact clamp_seg_diff ha1 hlt12.le hb2 huv
        have htel : ∀ q : ℕ, ∑ i ∈ Finset.range q, (cl (i + 1) - cl i) = cl q - cl 0 := by
          intro q; induction q with
          | zero => simp
          | succ q ih => rw [Finset.sum_range_succ, ih]; ring
        calc segOverlap s a b p = v - u := max_eq_right (sub_nonneg.mpr huv)
          _ = cl (L.length - 1) - cl 0 := by
              have hlpos : 0 < L.length := List.length_pos_of_ne_nil hhead
              have hll : L.length - 1 < L.length := Nat.sub_lt hlpos Nat.one_pos
              have hc0 : cl 0 = u := by
                simp only [cl, hlpos, ↓reduceDIte, hL0]
                rw [max_eq_right (le_max_right _ _), min_eq_left huv]
              have hcn : cl (L.length - 1) = v := by
                simp only [cl, hll, ↓reduceDIte, hLlast]
                rw [max_eq_left (huv.trans (min_le_right _ _)), min_eq_right (min_le_right _ _)]
              rw [hcn, hc0]
          _ = ∑ i ∈ Finset.range (L.length - 1), (cl (i + 1) - cl i) := (htel _).symm
          _ = ∑ idx : Fin (L.length - 1), (cl (idx.val + 1) - cl idx.val) :=
              (Fin.sum_univ_eq_sum_range (fun i => cl (i + 1) - cl i) (L.length - 1)).symm
          _ = _ := Finset.sum_congr rfl fun idx _ => (htm idx).symm
      · have h0 : segOverlap s a b p = 0 := max_eq_left (by change v - u ≤ 0; linarith)
        rw [h0]; symm; refine Finset.sum_eq_zero fun idx _ => max_eq_left ?_
        have ha1 : a ≤ L.get ⟨idx.val, by omega⟩ :=
          (Finset.mem_filter.mp ((hmem_pts _).mp (List.get_mem L _))).2.1
        have hb2 : L.get ⟨idx.val + 1, by omega⟩ ≤ b :=
          (Finset.mem_filter.mp ((hmem_pts _).mp (List.get_mem L _))).2.2
        exact clamp_seg_nonpos ha1 hb2 huv
    simp only [rawOcc]
    calc ∑ p : Fin (k + 1), (if g₁ * prefProd f p = h then segOverlap s a b p else 0)
        = ∑ p : Fin (k + 1), ∑ idx : Fin (L.length - 1),
            if g₁ * prefProd f p = h then
              max 0 (min (segRight s p) (L.get ⟨idx.val + 1, by omega⟩) -
                max (segLeft s p) (L.get ⟨idx.val, by omega⟩))
            else 0 := Finset.sum_congr rfl fun p _ => by
              split_ifs
              · exact hsplit_seg p
              · simp
      _ = ∑ idx : Fin (L.length - 1), ∑ p : Fin (k + 1),
            if g₁ * prefProd f p = h then
              max 0 (min (segRight s p) (L.get ⟨idx.val + 1, by omega⟩) -
                max (segLeft s p) (L.get ⟨idx.val, by omega⟩))
            else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun idx _ => by
            let l0 := L.get ⟨idx.val, by omega⟩
            let l1 := L.get ⟨idx.val + 1, by omega⟩
            have hl01 : l0 < l1 := List.pairwise_iff_get.mp hL_lt
              ⟨idx.val, by omega⟩ ⟨idx.val + 1, by omega⟩ (Nat.lt_succ_self _)
            have hal0 : a ≤ l0 :=
              (Finset.mem_filter.mp ((hmem_pts _).mp (List.get_mem L _))).2.1
            have hl1b : l1 ≤ b :=
              (Finset.mem_filter.mp ((hmem_pts _).mp (List.get_mem L _))).2.2
            have hno_in : ∀ j : Fin k, ¬ (l0 < s j ∧ s j < l1) := by
              rintro j ⟨h1, h2⟩
              obtain ⟨q, hq⟩ := List.mem_iff_get.mp
                (hsL j (lt_of_le_of_lt hal0 h1) (lt_of_lt_of_le h2 hl1b))
              rw [← hq] at h1 h2
              have hq1 : idx.val < q.val := by
                by_contra hle
                rcases eq_or_lt_of_le (le_of_not_gt hle) with he | hlt
                · exact h1.ne (congrArg L.get (Fin.ext he.symm))
                · exact h1.not_gt (List.pairwise_iff_get.mp hL_lt q _ hlt)
              have hq2 : q.val < idx.val + 1 := by
                by_contra hle
                rcases eq_or_lt_of_le (le_of_not_gt hle) with he | hlt
                · exact h2.ne (congrArg L.get (Fin.ext he.symm))
                · exact h2.not_gt (List.pairwise_iff_get.mp hL_lt _ q hlt)
              omega
            let mid := (l0 + l1) / 2
            have hmid : l0 < mid ∧ mid < l1 := ⟨by change l0 < (l0 + l1) / 2; linarith,
              by change (l0 + l1) / 2 < l1; linarith⟩
            -- Pick the unique `p₀ : Fin (k + 1)` with `segLeft s p₀ ≤ l0` and `l1 ≤ segRight s p₀`!
            have hstep : ∀ p : Fin (k + 1),
                0 < max 0 (min (segRight s p) l1 - max (segLeft s p) l0) →
                prefProd f p = finOrdProd f (fun j => s j < mid) := by
              intro p hpos
              have hsub : max (segLeft s p) l0 < min (segRight s p) l1 := by
                simp only [lt_max_iff, lt_self_iff_false, false_or, sub_pos] at hpos; exact hpos
              have hLle : segLeft s p ≤ l0 := by
                by_contra hgt
                rw [not_le] at hgt
                have hlt1 : segLeft s p < l1 := lt_of_le_of_lt (le_max_left _ _)
                  (lt_of_lt_of_le hsub (min_le_right _ _))
                unfold segLeft at hgt hlt1
                split_ifs at hgt hlt1 with hp0
                · linarith [ha, hal0]
                · exact hno_in ⟨p.val - 1, by omega⟩ ⟨hgt, hlt1⟩
              have hRge : l1 ≤ segRight s p := by
                by_contra hlt
                rw [not_le] at hlt
                have hgt0 : l0 < segRight s p := lt_of_le_of_lt (le_max_right _ _)
                  (lt_of_lt_of_le hsub (min_le_left _ _))
                unfold segRight at hlt hgt0
                split_ifs at hlt hgt0 with hpk
                · exact hno_in ⟨p.val, hpk⟩ ⟨hgt0, hlt⟩
                · linarith [hb, hl1b]
              refine finOrdProd_congr f f _ _ (fun j => ⟨fun hj => ?_, fun hj => ?_⟩)
                (fun _ _ => rfl)
              · have hp0 : p.val ≠ 0 := by omega
                have hle1 : s j ≤ s ⟨p.val - 1, by omega⟩ :=
                  hs.2 (show j ≤ ⟨p.val - 1, by omega⟩ by change j.val ≤ p.val - 1; omega)
                have hle2 : s ⟨p.val - 1, by omega⟩ ≤ l0 := by simpa [segLeft, hp0] using hLle
                linarith [hmid.1]
              · by_contra hge
                have hpk : p.val < k := lt_of_le_of_lt (le_of_not_gt hge) j.isLt
                have hge1 : s ⟨p.val, hpk⟩ ≤ s j :=
                  hs.2 (show (⟨p.val, hpk⟩ : Fin k) ≤ j by change p.val ≤ j.val; omega)
                have hge2 : l1 ≤ s ⟨p.val, hpk⟩ := by simpa [segRight, hpk] using hRge
                linarith [hmid.2]
            have htot := segOverlap_sum_eq hs (ha.trans hal0) (hl1b.trans hb) hl01.le
            calc ∑ p : Fin (k + 1),
                  (if g₁ * prefProd f p = h then
                    max 0 (min (segRight s p) l1 - max (segLeft s p) l0) else 0)
                = ∑ p : Fin (k + 1),
                    (if g₁ * finOrdProd f (fun j => s j < mid) = h then
                      segOverlap s l0 l1 p else 0) :=
                  Finset.sum_congr rfl fun p _ => by
                    change (if g₁ * prefProd f p = h then segOverlap s l0 l1 p else 0) = _
                    rcases eq_or_lt_of_le (le_max_left 0
                        (min (segRight s p) l1 - max (segLeft s p) l0)) with hz | hpos
                    · change 0 = segOverlap s l0 l1 p at hz
                      rw [← hz]; simp
                    · rw [hstep p hpos]
              _ = if g₁ * finOrdProd f (fun j => s j < mid) = h then l1 - l0 else 0 := by
                  split_ifs
                  · exact htot
                  · simp
  have hx_cs : x.coord ∈ CSimp x.dim :=
    ⟨fun i => ⟨(x.coord_pos i).le, (x.coord_lt_one i).le⟩, x.coord_strictMono.monotone⟩
  have hx_mem : ∀ i : Fin x.dim, a < x.coord i → x.coord i < b → x.coord i ∈ L := by
    intro i h1 h2
    have hne : finOrdProd g (fun j => t j = x.coord i) ≠ 1 := x.label_ne_one i
    have himg : x.coord i ∈ Finset.univ.image t := by
      by_contra hni
      exact hne (finOrdProd_false g _ fun j hj =>
        hni (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩))
    exact (hmem_pts _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ himg, h1.le, h2.le⟩)
  have ht_mem : ∀ j : Fin m, a < t j → t j < b → t j ∈ L := fun j h1 h2 =>
    (hmem_pts _).mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ j)), h1.le, h2.le⟩)
  rw [hgrid _ x.label x.coord hx_cs hx_mem, hgrid g₀ g t ht ht_mem]
  refine Finset.sum_congr rfl fun idx _ => ?_
  let l0 := L.get ⟨idx.val, by omega⟩
  let l1 := L.get ⟨idx.val + 1, by omega⟩
  have hl01 : l0 < l1 := List.pairwise_iff_get.mp hL_lt
    ⟨idx.val, by omega⟩ ⟨idx.val + 1, by omega⟩ (Nat.lt_succ_self _)
  have hal0 : a ≤ l0 := (Finset.mem_filter.mp ((hmem_pts _).mp (List.get_mem L _))).2.1
  have hl1b : l1 ≤ b := (Finset.mem_filter.mp ((hmem_pts _).mp (List.get_mem L _))).2.2
  let mid := (l0 + l1) / 2
  have hmid0 : l0 < mid := by change l0 < (l0 + l1) / 2; linarith
  have hmid1 : mid < l1 := by change (l0 + l1) / 2 < l1; linarith
  have hm0 : 0 < mid := by linarith
  have hm1 : mid < 1 := by linarith
  have hnm : ∀ j : Fin m, t j ≠ mid := by
    intro j hj
    have hml : mid ∈ L := hj ▸ ht_mem j (by linarith) (by linarith)
    obtain ⟨q, hq⟩ := List.mem_iff_get.mp hml
    have h1 : l0 < L.get q := by rw [hq]; exact hmid0
    have h2 : L.get q < l1 := by rw [hq]; exact hmid1
    have hq1 : idx.val < q.val := by
      by_contra hle
      rcases eq_or_lt_of_le (le_of_not_gt hle) with he | hlt
      · exact h1.ne (congrArg L.get (Fin.ext he.symm))
      · exact h1.not_gt (List.pairwise_iff_get.mp hL_lt q _ hlt)
    have hq2 : q.val < idx.val + 1 := by
      by_contra hle
      rcases eq_or_lt_of_le (le_of_not_gt hle) with he | hlt
      · exact h2.ne (congrArg L.get (Fin.ext he.symm))
      · exact h2.not_gt (List.pairwise_iff_get.mp hL_lt _ q hlt)
    omega
  rw [hval mid hm0 hm1 hnm]

/-- Continuous two-point correlation `bgCorr a b c d h : BG G -> R`, proving `T2Space (BG G)`! -/
private noncomputable def rawCorr {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) (t : Fin m → ℝ) (a b c d : ℝ) (h : G) : ℝ := by
  classical
  exact ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
    if (prefProd g p)⁻¹ * prefProd g q = h
    then segOverlap t a b p * segOverlap t c d q else 0

private noncomputable def bgCorr {G : Type u} [Group G]
    (a b c d : ℝ) (h : G) (x : BG G) : ℝ :=
  rawCorr x.label x.coord a b c d h

private lemma bgCorr_evalBG {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) (t : CSimp m) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hc : 0 ≤ c) (hd : d ≤ 1) (hcd : c ≤ d) (h : G) :
    bgCorr a b c d h (evalBG g t) = rawCorr g t.1 a b c d h := by
  classical
  let g₀ := finOrdProd g (fun j => t.1 j = 0)
  let x := evalBG g t
  let S : Finset G :=
    (Finset.univ.image (fun p : Fin (m + 1) => prefProd g p)) ∪
    (Finset.univ.image (fun p : Fin (x.dim + 1) => g₀ * prefProd x.label p))
  have hexpR : rawCorr g t.1 a b c d h =
      ∑ k ∈ S, rawOcc 1 g t.1 a b k * rawOcc 1 g t.1 c d (k * h) := by
    symm
    simp only [rawOcc, rawCorr]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hpS : prefProd g p ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    rw [Finset.sum_eq_single (prefProd g p)]
    · simp only [one_mul, ↓reduceIte]
      by_cases heq : (prefProd g p)⁻¹ * prefProd g q = h
      · have hq : prefProd g q = prefProd g p * h := by rw [← heq, mul_inv_cancel_left]
        rw [if_pos hq, if_pos heq]
      · have hq : prefProd g q ≠ prefProd g p * h :=
          fun hh => heq (by rw [hh, inv_mul_cancel_left])
        rw [if_neg hq, if_neg heq, mul_zero]
    · intro k _ hk; rw [one_mul, if_neg hk.symm, zero_mul]
    · intro hns; exact False.elim (hns hpS)
  have hexpL : bgCorr a b c d h x =
      ∑ k ∈ S, rawOcc g₀ x.label x.coord a b k * rawOcc g₀ x.label x.coord c d (k * h) := by
    symm
    simp only [rawOcc, bgCorr, rawCorr]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hpS : g₀ * prefProd x.label p ∈ S :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    rw [Finset.sum_eq_single (g₀ * prefProd x.label p)]
    · simp only [↓reduceIte]
      by_cases heq : (prefProd x.label p)⁻¹ * prefProd x.label q = h
      · have hq : g₀ * prefProd x.label q = g₀ * prefProd x.label p * h := by
          rw [mul_assoc, ← heq, mul_inv_cancel_left]
        rw [if_pos hq, if_pos heq]
      · have hq : g₀ * prefProd x.label q ≠ g₀ * prefProd x.label p * h := fun hh =>
          heq (by
            rw [mul_assoc] at hh
            rw [mul_left_cancel hh, inv_mul_cancel_left])
        rw [if_neg hq, if_neg heq, mul_zero]
    · intro k _ hk; rw [if_neg hk.symm, zero_mul]
    · intro hns; exact False.elim (hns hpS)
  rw [hexpL, hexpR]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := rawOcc_evalRaw 1 g t.2 ha hb hab k
  have h2 := rawOcc_evalRaw 1 g t.2 hc hd hcd (k * h)
  simp only [one_mul] at h1 h2
  exact congrArg₂ (· * ·) h1 h2

private lemma continuous_bgCorr {G : Type u} [Group G] {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hc : 0 ≤ c) (hd : d ≤ 1) (hcd : c ≤ d) (h : G) :
    @Continuous (BG G) ℝ (bgTop G) _ (bgCorr a b c d h) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_bg_iff]
  intro m g
  have hcomp : bgCorr a b c d h ∘ evalBG g = fun t : CSimp m => rawCorr g t.1 a b c d h :=
    funext fun t => bgCorr_evalBG g t ha hb hab hc hd hcd h
  rw [← Set.preimage_comp, hcomp]
  refine hU.preimage ?_
  classical
  refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
  split_ifs
  · exact ((continuous_segOverlap m a b p).comp continuous_subtype_val).mul
      ((continuous_segOverlap m c d q).comp continuous_subtype_val)
  · exact continuous_const

private lemma bg_t2Space (G : Type u) [Group G] : @T2Space (BG G) (bgTop G) := by
  refine T2Space.mk fun x y hxy => ?_
  have hsep : ∀ (u v : BG G) (i : Fin u.dim),
      (∀ j : Fin v.dim, v.coord j = u.coord i → v.label j ≠ u.label i) →
      ∃ f : BG G → ℝ, Continuous f ∧ f u ≠ f v := by
    intro u v i hdiff
    classical
    let r := u.coord i
    let other : Finset ℝ :=
      ((Finset.univ.image u.coord) ∪ (Finset.univ.image v.coord)).filter (fun s => s ≠ r)
    let dists : Finset ℝ := insert (min r (1 - r)) (other.image (fun s => |s - r|))
    have hd_pos : ∀ δ ∈ dists, 0 < δ := by
      intro δ hδ
      rcases Finset.mem_insert.mp hδ with rfl | hδ
      · exact lt_min (u.coord_pos i) (sub_pos.mpr (u.coord_lt_one i))
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hδ
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hs).2)
    let ε : ℝ := (dists.min' ⟨min r (1 - r), Finset.mem_insert_self _ _⟩) / 2
    have hε : 0 < ε := half_pos (hd_pos _ (Finset.min'_mem dists _))
    have hε_le : ∀ δ ∈ dists, ε < δ := fun δ hδ =>
      lt_of_lt_of_le (half_lt_self (hd_pos _ (Finset.min'_mem dists _))) (Finset.min'_le dists δ hδ)
    have hε_bd : ε < min r (1 - r) := hε_le _ (Finset.mem_insert_self _ _)
    have hr0 : 0 ≤ r - ε := by linarith [lt_min_iff.mp hε_bd]
    have hr1 : r + ε ≤ 1 := by linarith [lt_min_iff.mp hε_bd]
    have hiso_u : ∀ i' : Fin u.dim, i' ≠ i → |u.coord i' - r| > ε := fun i' hi' =>
      hε_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i')),
          fun h => hi' (u.coord_strictMono.injective h)⟩)))
    have hiso_v : ∀ j : Fin v.dim, v.coord j ≠ r → |v.coord j - r| > ε := fun j hj =>
      hε_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)), hj⟩)))
    refine ⟨bgCorr (r - ε) r r (r + ε) (u.label i),
      continuous_bgCorr hr0 (u.coord_lt_one i).le (by linarith)
        (u.coord_pos i).le hr1 (by linarith) (u.label i), ?_⟩
    -- Compute `bgCorr` on `u`: only `(p, q) = (i.castSucc, i.succ)` contributes `ε * ε > 0`!
    have hfu : 0 < bgCorr (r - ε) r r (r + ε) (u.label i) u := by
      have hnn : ∀ p q : Fin (u.dim + 1),
          0 ≤ (if (prefProd u.label p)⁻¹ * prefProd u.label q = u.label i
            then segOverlap u.coord (r - ε) r p * segOverlap u.coord r (r + ε) q else 0) := by
        intro p q; split_ifs
        · exact mul_nonneg (le_max_left _ _) (le_max_left _ _)
        · exact le_rfl
      have hterm_pos : 0 <
          (if (prefProd u.label i.castSucc)⁻¹ * prefProd u.label i.succ = u.label i
            then segOverlap u.coord (r - ε) r i.castSucc *
              segOverlap u.coord r (r + ε) i.succ else 0) := by
        have hpr : prefProd u.label i.succ = prefProd u.label i.castSucc * u.label i := by
          unfold prefProd
          simp only [Fin.val_succ, Fin.val_castSucc]
          rw [← finOrdProd_unique u.label (fun k => k = i) i rfl (fun _ h => h),
            ← finOrdProd_split u.label (fun k => k.val < i.val) (fun k => k = i)
              (fun k ⟨h1, h2⟩ => by subst h2; omega)
              (fun k1 k2 h1 h2 => by subst h2; exact h1)]
          exact finOrdProd_congr u.label u.label _ _
            (fun k => ⟨fun hk => by
                rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | h
                · exact Or.inl h
                · exact Or.inr (Fin.ext h),
              fun h => h.elim (fun h => Nat.lt_succ_of_lt h) (fun h => by subst h; simp)⟩)
            (fun _ _ => rfl)
        have heq : (prefProd u.label i.castSucc)⁻¹ * prefProd u.label i.succ = u.label i := by
          rw [hpr, inv_mul_cancel_left]
        have ho1 : segOverlap u.coord (r - ε) r i.castSucc = ε := by
          have hR : segRight u.coord i.castSucc = r := dif_pos i.isLt
          have hL : segLeft u.coord i.castSucc ≤ r - ε := by
            unfold segLeft; simp only [Fin.val_castSucc]; split_ifs with h0
            · exact hr0
            · have hi' : (⟨i.val - 1, by omega⟩ : Fin u.dim) ≠ i := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hlt : u.coord ⟨i.val - 1, by omega⟩ < r :=
                u.coord_strictMono (show (⟨i.val - 1, by omega⟩ : Fin u.dim) < i by
                  change i.val - 1 < i.val; omega)
              have habs := hiso_u ⟨i.val - 1, by omega⟩ hi'
              rw [abs_of_neg (by linarith)] at habs; linarith
          unfold segOverlap; rw [hR, min_self, max_eq_right hL]; simp [hε.le]
        have ho2 : segOverlap u.coord r (r + ε) i.succ = ε := by
          have hL : segLeft u.coord i.succ = r := by
            unfold segLeft; rw [dif_neg (by simp)]; rfl
          have hR : r + ε ≤ segRight u.coord i.succ := by
            unfold segRight; split_ifs with hlt
            · have hi' : (⟨i.val + 1, hlt⟩ : Fin u.dim) ≠ i := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hgt : r < u.coord ⟨i.val + 1, hlt⟩ :=
                u.coord_strictMono (show i < ⟨i.val + 1, hlt⟩ by
                  change i.val < i.val + 1; omega)
              have habs := hiso_u ⟨i.val + 1, hlt⟩ hi'
              rw [abs_of_pos (by linarith)] at habs; simp only [Fin.val_succ]; linarith
            · exact hr1
          unfold segOverlap; rw [hL, max_self, min_eq_right hR]; simp [hε.le]
        rw [if_pos heq, ho1, ho2]; exact mul_pos hε hε
      refine lt_of_lt_of_le hterm_pos ?_
      refine le_trans (Finset.single_le_sum (fun q _ => hnn i.castSucc q)
        (Finset.mem_univ i.succ)) ?_
      exact Finset.single_le_sum
        (fun p _ => Finset.sum_nonneg fun q _ => hnn p q) (Finset.mem_univ i.castSucc)
    have hfv : bgCorr (r - ε) r r (r + ε) (u.label i) v = 0 := by
      classical
      unfold bgCorr rawCorr
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      split_ifs with heq
      · by_contra hnz
        have hp_pos : 0 < segOverlap v.coord (r - ε) r p := by
          rcases eq_or_lt_of_le (le_max_left 0
            (min (segRight v.coord p) r - max (segLeft v.coord p) (r - ε))) with h0 | hp
          · exact False.elim (hnz (by unfold segOverlap; rw [← h0, zero_mul]))
          · exact hp
        have hq_pos : 0 < segOverlap v.coord r (r + ε) q := by
          rcases eq_or_lt_of_le (le_max_left 0
            (min (segRight v.coord q) (r + ε) - max (segLeft v.coord q) r)) with h0 | hq
          · exact False.elim (hnz (by unfold segOverlap; rw [← h0, mul_zero]))
          · exact hq
        have hpL : segLeft v.coord p < r := by
          unfold segOverlap at hp_pos
          have : max (segLeft v.coord p) (r - ε) < min (segRight v.coord p) r := by
            by_contra h; exact hp_pos.not_ge (max_eq_left (by linarith)).le
          exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le this (min_le_right _ _))
        have hpR : r - ε < segRight v.coord p := by
          unfold segOverlap at hp_pos
          have : max (segLeft v.coord p) (r - ε) < min (segRight v.coord p) r := by
            by_contra h; exact hp_pos.not_ge (max_eq_left (by linarith)).le
          exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le this (min_le_left _ _))
        have hqL : segLeft v.coord q < r + ε := by
          unfold segOverlap at hq_pos
          have : max (segLeft v.coord q) r < min (segRight v.coord q) (r + ε) := by
            by_contra h; exact hq_pos.not_ge (max_eq_left (by linarith)).le
          exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le this (min_le_right _ _))
        have hqR : r < segRight v.coord q := by
          unfold segOverlap at hq_pos
          have : max (segLeft v.coord q) r < min (segRight v.coord q) (r + ε) := by
            by_contra h; exact hq_pos.not_ge (max_eq_left (by linarith)).le
          exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le this (min_le_left _ _))
        by_cases hex : ∃ j : Fin v.dim, v.coord j = r
        · obtain ⟨j, hj⟩ := hex
          have hp_eq : p = j.castSucc := by
            apply Fin.ext
            have h1 : p.val ≤ j.val := by
              by_contra hgt
              have hge : v.coord j ≤ v.coord ⟨p.val - 1, by omega⟩ :=
                v.coord_strictMono.monotone (show j ≤ ⟨p.val - 1, by omega⟩ by
                  change j.val ≤ p.val - 1; omega)
              have hp0 : p.val ≠ 0 := by omega
              simp only [segLeft, hp0, ↓reduceDIte] at hpL
              linarith
            have h2 : j.val ≤ p.val := by
              by_contra hlt
              have hpv : p.val < v.dim := lt_trans (lt_of_not_ge hlt) j.isLt
              simp only [segRight, hpv, ↓reduceDIte] at hpR
              have hltc : v.coord ⟨p.val, hpv⟩ < r := hj ▸ v.coord_strictMono
                (show (⟨p.val, hpv⟩ : Fin v.dim) < j by exact lt_of_not_ge hlt)
              have habs := hiso_v ⟨p.val, hpv⟩ hltc.ne
              rw [abs_of_neg (by linarith)] at habs; linarith
            simp only [Fin.val_castSucc]; omega
          have hq_eq : q = j.succ := by
            apply Fin.ext
            have h1 : j.val + 1 ≤ q.val := by
              by_contra hlt
              have hqv : q.val < v.dim := lt_of_le_of_lt (by omega) j.isLt
              simp only [segRight, hqv, ↓reduceDIte] at hqR
              have hlec : v.coord ⟨q.val, hqv⟩ ≤ r := hj ▸ v.coord_strictMono.monotone
                (show (⟨q.val, hqv⟩ : Fin v.dim) ≤ j by change q.val ≤ j.val; omega)
              linarith
            have h2 : q.val ≤ j.val + 1 := by
              by_contra hgt
              have hq0 : q.val ≠ 0 := by omega
              simp only [segLeft, hq0, ↓reduceDIte] at hqL
              have hgtc : r < v.coord ⟨q.val - 1, by omega⟩ := hj ▸ v.coord_strictMono
                (show j < ⟨q.val - 1, by omega⟩ by change j.val < q.val - 1; omega)
              have habs := hiso_v ⟨q.val - 1, by omega⟩ hgtc.ne'
              rw [abs_of_pos (by linarith)] at habs; linarith
            simp only [Fin.val_succ]; omega
          subst hp_eq hq_eq
          have hpr : prefProd v.label j.succ = prefProd v.label j.castSucc * v.label j := by
            unfold prefProd
            simp only [Fin.val_succ, Fin.val_castSucc]
            rw [← finOrdProd_unique v.label (fun k => k = j) j rfl (fun _ h => h),
              ← finOrdProd_split v.label (fun k => k.val < j.val) (fun k => k = j)
                (fun k ⟨h1, h2⟩ => by subst h2; omega)
                (fun k1 k2 h1 h2 => by subst h2; exact h1)]
            exact finOrdProd_congr v.label v.label _ _
              (fun k => ⟨fun hk => by
                  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | h
                  · exact Or.inl h
                  · exact Or.inr (Fin.ext h),
                fun h => h.elim (fun h => Nat.lt_succ_of_lt h) (fun h => by subst h; simp)⟩)
              (fun _ _ => rfl)
          rw [hpr, inv_mul_cancel_left] at heq
          exact hdiff j hj heq
        · have hpq : p = q := by
            apply Fin.ext
            have h1 : p.val ≤ q.val := by
              by_contra hgt
              have hp0 : p.val ≠ 0 := by omega
              have hqv : q.val < v.dim := by omega
              simp only [segLeft, hp0, ↓reduceDIte] at hpL
              simp only [segRight, hqv, ↓reduceDIte] at hqR
              have hle : v.coord ⟨q.val, hqv⟩ ≤ v.coord ⟨p.val - 1, by omega⟩ :=
                v.coord_strictMono.monotone (show (⟨q.val, hqv⟩ : Fin v.dim) ≤ ⟨p.val - 1, _⟩ by
                  change q.val ≤ p.val - 1; omega)
              linarith
            have h2 : q.val ≤ p.val := by
              by_contra hgt
              have hq0 : q.val ≠ 0 := by omega
              have hpv : p.val < v.dim := by omega
              simp only [segRight, hpv, ↓reduceDIte] at hpR
              simp only [segLeft, hq0, ↓reduceDIte] at hqL
              have hle : r - ε < v.coord ⟨p.val, hpv⟩ := hpR
              have hhi : v.coord ⟨p.val, hpv⟩ < r + ε := lt_of_le_of_lt
                (v.coord_strictMono.monotone (show (⟨p.val, hpv⟩ : Fin v.dim) ≤ ⟨q.val - 1, _⟩ by
                  change p.val ≤ q.val - 1; omega)) hqL
              have hne : v.coord ⟨p.val, hpv⟩ ≠ r := fun h => hex ⟨⟨p.val, hpv⟩, h⟩
              have habs := hiso_v ⟨p.val, hpv⟩ hne
              rcases lt_abs.mp habs with hh | hh <;> linarith
            omega
          subst hpq
          rw [inv_mul_cancel] at heq
          exact u.label_ne_one i heq.symm
      · rfl
    rw [hfv]; exact hfu.ne'
  obtain ⟨f, hf, hne⟩ : ∃ f : BG G → ℝ, Continuous f ∧ f x ≠ f y := by
    by_cases h1 : ∃ i : Fin x.dim, ∀ j : Fin y.dim, y.coord j = x.coord i → y.label j ≠ x.label i
    · obtain ⟨i, hi⟩ := h1; exact hsep x y i hi
    · by_cases h2 : ∃ j : Fin y.dim, ∀ i : Fin x.dim, x.coord i = y.coord j → x.label i ≠ y.label j
      · obtain ⟨j, hj⟩ := h2
        obtain ⟨f, hf, hne⟩ := hsep y x j hj
        exact ⟨f, hf, hne.symm⟩
      · exfalso; apply hxy
        have hsub1 : ∀ i : Fin x.dim, ∃ j : Fin y.dim,
            y.coord j = x.coord i ∧ y.label j = x.label i := by
          intro i; by_contra h
          exact h1 ⟨i, fun j hc hl => h ⟨j, hc, hl⟩⟩
        have hsub2 : ∀ j : Fin y.dim, ∃ i : Fin x.dim,
            x.coord i = y.coord j ∧ x.label i = y.label j := by
          intro j; by_contra h
          exact h2 ⟨j, fun i hc hl => h ⟨i, hc, hl⟩⟩
        have hfeq : Finset.univ.image x.coord = Finset.univ.image y.coord := by
          ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => let ⟨j, hj, _⟩ := hsub1 i; ⟨j, hj.trans hi⟩,
            fun ⟨j, hj⟩ => let ⟨i, hi, _⟩ := hsub2 j; ⟨i, hi.trans hj⟩⟩
        have hd : x.dim = y.dim := by
          have c1 := Finset.card_image_of_injective Finset.univ x.coord_strictMono.injective
          have c2 := Finset.card_image_of_injective Finset.univ y.coord_strictMono.injective
          simpa using c1.symm.trans ((congrArg Finset.card hfeq).trans c2)
        have hce : ∀ i : Fin x.dim, x.coord i = y.coord (i.cast hd) := by
          have hle : ∀ {k : ℕ} (a b : Fin k → ℝ), StrictMono a → StrictMono b →
              (∀ i, ∃ j, b j = a i) → ∀ i, b i ≤ a i := by
            intro k a b ha hb hcov i
            rcases k with _ | k
            · exact i.elim0
            induction i using Fin.induction with
            | zero => obtain ⟨j, hj⟩ := hcov 0; exact hj ▸ hb.monotone (Fin.zero_le j)
            | succ i ih =>
              obtain ⟨j, hj⟩ := hcov i.succ
              have hij : i.succ ≤ j :=
                hb.lt_iff_lt.mp (lt_of_le_of_lt ih (hj ▸ ha (i.castSucc_lt_succ)))
              exact hj ▸ hb.monotone hij
          intro i
          exact le_antisymm
            (hle (fun k => y.coord (k.cast hd)) x.coord
              (y.coord_strictMono.comp fun _ _ h => h) x.coord_strictMono
              (fun k => let ⟨i', hi', _⟩ := hsub2 (k.cast hd); ⟨i', hi'⟩) i)
            (hle x.coord (fun k => y.coord (k.cast hd))
              x.coord_strictMono (y.coord_strictMono.comp fun _ _ h => h)
              (fun k => let ⟨j', hj', _⟩ := hsub1 k; ⟨j'.cast hd.symm, by simpa using hj'⟩) i)
        refine bg_ext hd (fun i => ?_) hce
        obtain ⟨j, hjc, hjl⟩ := hsub1 i
        have hji : j = i.cast hd := y.coord_strictMono.injective (hjc.trans (hce i))
        exact hji ▸ hjl.symm
  obtain ⟨U, V, hUo, hVo, hfx, hfy, hdisj⟩ := t2_separation hne
  exact ⟨f ⁻¹' U, f ⁻¹' V, hUo.preimage hf, hVo.preimage hf, hfx, hfy, hdisj.preimage f⟩

private instance bgT2 (G : Type u) [Group G] : T2Space (BG G) :=
  bg_t2Space G

/-! ### Part 3B: CW-complex structure on `BG G` and finite label support of compact sets -/

private noncomputable def simpCenter (k : ℕ) (i : Fin (k + 1)) : ℝ :=
  ((i.val : ℝ) + 1) / ((k : ℝ) + 2)

private noncomputable def simpGap (k : ℕ) (v : Fin (k + 1) → ℝ) (p : Fin (k + 2)) : ℝ :=
  if h0 : p.val = 0 then v ⟨0, Nat.zero_lt_succ k⟩
  else if h1 : p.val < k + 1 then v ⟨p.val, h1⟩ - v ⟨p.val - 1, by omega⟩
  else -v ⟨k, Nat.lt_succ_self k⟩

private lemma continuous_simpGap (k : ℕ) (p : Fin (k + 2)) :
    Continuous (fun v : Fin (k + 1) → ℝ => simpGap k v p) := by
  unfold simpGap
  split_ifs with h0 h1
  · exact continuous_apply _
  · exact (continuous_apply _).sub (continuous_apply _)
  · exact (continuous_apply _).neg

private lemma simpGap_smul (k : ℕ) (a : ℝ) (v : Fin (k + 1) → ℝ) (p : Fin (k + 2)) :
    simpGap k (a • v) p = a * simpGap k v p := by
  unfold simpGap
  split_ifs with h0 h1 <;> simp [Pi.smul_apply, smul_eq_mul, mul_sub]

private lemma simpGap_sub_center (k : ℕ) (t : Fin (k + 1) → ℝ) (p : Fin (k + 2)) :
    simpGap k (t - simpCenter k) p =
      segRight t p - segLeft t p - 1 / ((k : ℝ) + 2) := by
  have hden : ((k : ℝ) + 2) ≠ 0 := by positivity
  unfold simpGap segRight segLeft simpCenter
  by_cases h0 : p.val = 0
  · have h1 : 0 < k + 1 := Nat.zero_lt_succ k
    simp only [h0, h1, ↓reduceDIte, Pi.sub_apply, Nat.cast_zero]
    field_simp
    ring
  · by_cases h1 : p.val < k + 1
    · have hp1 : ((p.val - 1 : ℕ) : ℝ) = (p.val : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      simp only [h0, h1, ↓reduceDIte, Pi.sub_apply, hp1]
      field_simp
      ring
    · have hpk : p.val - 1 = k := by omega
      simp only [h0, h1, ↓reduceDIte, Pi.sub_apply, hpk]
      field_simp
      ring

private noncomputable def simpGauge (k : ℕ) (v : Fin (k + 1) → ℝ) : ℝ :=
  ((k : ℝ) + 2) *
    Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (k + 2) => -simpGap k v p)

private lemma continuous_simpGauge (k : ℕ) : Continuous (simpGauge k) :=
  continuous_const.mul
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ => (continuous_simpGap k p).neg)

private lemma simpGauge_smul (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (v : Fin (k + 1) → ℝ) :
    simpGauge k (a • v) = a * simpGauge k v := by
  unfold simpGauge
  have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin (k + 2) => -simpGap k (a • v) p) =
      a * Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (k + 2) => -simpGap k v p) := by
    rcases eq_or_lt_of_le ha with rfl | hpos
    · simp [simpGap]
    · refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun p _ => ?_
        rw [simpGap_smul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun q : Fin (k + 2) => -simpGap k v q) (Finset.mem_univ p)) ha
      · obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun q : Fin (k + 2) => -simpGap k v q)
        have hng : a * -simpGap k v p = -simpGap k (a • v) p := by rw [simpGap_smul]; ring
        rw [hp, hng]
        exact Finset.le_sup' (fun q : Fin (k + 2) => -simpGap k (a • v) q) (Finset.mem_univ p)
  rw [hsup]
  ring

private lemma norm_le_simpGauge (k : ℕ) (v : Fin (k + 1) → ℝ) :
    ‖v‖ ≤ simpGauge k v := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (k + 2) => -simpGap k v p)
  have hle : ∀ p : Fin (k + 2), -simpGap k v p ≤ M := fun p =>
    Finset.le_sup' (fun q : Fin (k + 2) => -simpGap k v q) (Finset.mem_univ p)
  have hpref : ∀ m : ℕ, (hm : m < k + 1) → -v ⟨m, hm⟩ ≤ ((m : ℝ) + 1) * M := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 := hle ⟨0, by omega⟩
      simp only [simpGap, ↓reduceDIte, Nat.cast_zero, zero_add, one_mul] at h0 ⊢
      exact h0
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hle ⟨m + 1, by omega⟩
      have hne : m + 1 ≠ 0 := by omega
      simp only [simpGap, hne, hm, ↓reduceDIte, Nat.add_sub_cancel, Nat.cast_succ] at h2 ⊢
      linarith
  have hsuff : ∀ d : ℕ, (hd : d ≤ k) → v ⟨k - d, by omega⟩ ≤ ((d : ℝ) + 1) * M := by
    intro d
    induction d with
    | zero =>
      intro _
      have hk := hle ⟨k + 1, by omega⟩
      have hne : k + 1 ≠ 0 := by omega
      have hnl : ¬ k + 1 < k + 1 := Nat.lt_irrefl _
      simp only [simpGap, hne, hnl, ↓reduceDIte, neg_neg, Nat.sub_zero, Nat.cast_zero,
        zero_add, one_mul] at hk ⊢
      exact hk
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have hlt : k - d < k + 1 := by omega
      have hne : k - d ≠ 0 := by omega
      have h2 := hle ⟨k - d, by omega⟩
      have hsub : k - d - 1 = k - (d + 1) := by omega
      simp only [simpGap, hne, hlt, ↓reduceDIte, hsub, Nat.cast_succ] at h2 ⊢
      linarith
  have hM0 : 0 ≤ M := by
    have a := hpref 0 (Nat.zero_lt_succ k)
    have b := hsuff k le_rfl
    simp only [Nat.sub_self, Nat.cast_zero] at a b
    have hsum : 0 ≤ ((k : ℝ) + 2) * M := by linarith
    exact nonneg_of_mul_nonneg_right hsum (by positivity)
  have hSG : 0 ≤ simpGauge k v := mul_nonneg (by positivity) hM0
  refine (pi_norm_le_iff_of_nonneg hSG).mpr fun i => abs_le.mpr ⟨?_, ?_⟩
  · have h1 := hpref i.val i.isLt
    have h2 : ((i.val : ℝ) + 1) * M ≤ ((k : ℝ) + 2) * M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val + 1 ≤ k + 2 by omega)) hM0
    change -(((k : ℝ) + 2) * M) ≤ v i
    linarith
  · have hd : k - i.val ≤ k := Nat.sub_le k i.val
    have h1 := hsuff (k - i.val) hd
    have heq : (⟨k - (k - i.val), by omega⟩ : Fin (k + 1)) = i := Fin.ext (by dsimp; omega)
    rw [heq] at h1
    have h2 : (((k - i.val : ℕ) : ℝ) + 1) * M ≤ ((k : ℝ) + 2) * M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show k - i.val + 1 ≤ k + 2 by omega)) hM0
    exact h1.trans h2

private lemma simpGauge_le_mul_norm (k : ℕ) (v : Fin (k + 1) → ℝ) :
    simpGauge k v ≤ 2 * ((k : ℝ) + 2) * ‖v‖ := by
  unfold simpGauge
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin (k + 2) => -simpGap k v p) ≤ 2 * ‖v‖ := by
    refine Finset.sup'_le _ _ fun p _ => ?_
    have hn : 0 ≤ ‖v‖ := norm_nonneg v
    unfold simpGap
    split_ifs with h0 h1
    · have h := (abs_le.mp (norm_le_pi_norm v ⟨0, Nat.zero_lt_succ k⟩)).1
      linarith
    · have ha := (abs_le.mp (norm_le_pi_norm v ⟨p.val, h1⟩)).1
      have hb := (abs_le.mp (norm_le_pi_norm v ⟨p.val - 1, by omega⟩)).2
      linarith
    · have h := (abs_le.mp (norm_le_pi_norm v ⟨k, Nat.lt_succ_self k⟩)).2
      linarith
  have hmul := mul_le_mul_of_nonneg_left hsup (show (0 : ℝ) ≤ (k : ℝ) + 2 by positivity)
  linarith

private lemma simpGauge_pos {k : ℕ} {v : Fin (k + 1) → ℝ} (hv : v ≠ 0) :
    0 < simpGauge k v :=
  lt_of_lt_of_le (norm_pos_iff.mpr hv) (norm_le_simpGauge k v)

private lemma mem_cSimp_iff_simpGauge (k : ℕ) (t : Fin (k + 1) → ℝ) :
    t ∈ CSimp (k + 1) ↔ simpGauge k (t - simpCenter k) ≤ 1 := by
  have hden : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hstep : simpGauge k (t - simpCenter k) ≤ 1 ↔
      ∀ p : Fin (k + 2), 0 ≤ segRight t p - segLeft t p := by
    unfold simpGauge
    rw [← le_div_iff₀' hden, Finset.sup'_le_iff]
    refine ⟨fun h p => ?_, fun h p _ => ?_⟩
    · have hp := h p (Finset.mem_univ p)
      rw [simpGap_sub_center] at hp
      linarith
    · have hp := h p
      rw [simpGap_sub_center]
      linarith
  rw [hstep]
  refine ⟨fun ht p => sub_nonneg.mpr (segLeft_le_segRight ht p), fun h => ⟨fun i => ⟨?_, ?_⟩, ?_⟩⟩
  · have h0 : 0 ≤ t ⟨0, Nat.zero_lt_succ k⟩ := by
      simpa [segRight, segLeft] using h ⟨0, by omega⟩
    have hmono : ∀ m : ℕ, (hm : m < k + 1) → t ⟨0, Nat.zero_lt_succ k⟩ ≤ t ⟨m, hm⟩ := by
      intro m; induction m with
      | zero => intro _; exact le_rfl
      | succ m ih =>
        intro hm
        have hp := h ⟨m + 1, by omega⟩
        have hne : m + 1 ≠ 0 := by omega
        simp only [segRight, segLeft, hne, hm, ↓reduceDIte, Nat.add_sub_cancel] at hp
        linarith [ih (by omega)]
    exact h0.trans (hmono i.val i.isLt)
  · have hk : t ⟨k, Nat.lt_succ_self k⟩ ≤ 1 := by
      have hp := h ⟨k + 1, by omega⟩
      have hne : k + 1 ≠ 0 := by omega
      have hnl : ¬ k + 1 < k + 1 := Nat.lt_irrefl _
      simp only [segRight, segLeft, hne, hnl, ↓reduceDIte, Nat.add_sub_cancel] at hp
      linarith
    have hmono : ∀ d : ℕ, (hd : d ≤ k) →
        t ⟨k - d, by omega⟩ ≤ t ⟨k, Nat.lt_succ_self k⟩ := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hlt : k - d < k + 1 := by omega
        have hne : k - d ≠ 0 := by omega
        have hp := h ⟨k - d, by omega⟩
        have hsub : k - d - 1 = k - (d + 1) := by omega
        simp only [segRight, segLeft, hne, hlt, ↓reduceDIte, hsub] at hp
        linarith [ih (by omega)]
    have hi := hmono (k - i.val) (Nat.sub_le k i.val)
    have heq : (⟨k - (k - i.val), by omega⟩ : Fin (k + 1)) = i := Fin.ext (by dsimp; omega)
    rw [heq] at hi
    exact hi.trans hk
  · refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    have hp := h ⟨i.val + 1, by omega⟩
    have hne : i.val + 1 ≠ 0 := by omega
    have hlt : i.val + 1 < k + 1 := by omega
    simp only [segRight, segLeft, hne, hlt, ↓reduceDIte, Nat.add_sub_cancel] at hp
    change t ⟨i.val, by omega⟩ ≤ t ⟨i.val + 1, hlt⟩
    linarith

private lemma mem_oSimp_iff_simpGauge (k : ℕ) (t : Fin (k + 1) → ℝ) :
    t ∈ OSimp (k + 1) ↔ simpGauge k (t - simpCenter k) < 1 := by
  have hden : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hstep : simpGauge k (t - simpCenter k) < 1 ↔
      ∀ p : Fin (k + 2), 0 < segRight t p - segLeft t p := by
    unfold simpGauge
    rw [← lt_div_iff₀' hden, Finset.sup'_lt_iff]
    refine ⟨fun h p => ?_, fun h p _ => ?_⟩
    · have hp := h p (Finset.mem_univ p)
      rw [simpGap_sub_center] at hp
      linarith
    · have hp := h p
      rw [simpGap_sub_center]
      linarith
  rw [hstep]
  refine ⟨fun ⟨hb, hsm⟩ p => ?_, fun h => ?_⟩
  · unfold segRight segLeft
    by_cases h0 : p.val = 0
    · have h1 : 0 < k + 1 := Nat.zero_lt_succ k
      simp only [h0, h1, ↓reduceDIte, sub_zero]
      exact (hb _).1
    · by_cases h1 : p.val < k + 1
      · simp only [h0, h1, ↓reduceDIte, sub_pos]
        exact hsm (show (⟨p.val - 1, by omega⟩ : Fin (k + 1)) < ⟨p.val, h1⟩ by
          change p.val - 1 < p.val; omega)
      · simp only [h0, h1, ↓reduceDIte, sub_pos]
        exact (hb _).2
  · have hsm : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i => by
      have hp := h ⟨i.val + 1, by omega⟩
      have hne : i.val + 1 ≠ 0 := by omega
      have hlt : i.val + 1 < k + 1 := by omega
      simp only [segRight, segLeft, hne, hlt, ↓reduceDIte, Nat.add_sub_cancel] at hp
      change t ⟨i.val, by omega⟩ < t ⟨i.val + 1, hlt⟩
      linarith
    have h0 : 0 < t 0 := by simpa [segRight, segLeft] using h ⟨0, by omega⟩
    have hk : t (Fin.last k) < 1 := by
      have hp := h ⟨k + 1, by omega⟩
      have hne : k + 1 ≠ 0 := by omega
      have hnl : ¬ k + 1 < k + 1 := Nat.lt_irrefl _
      simp only [segRight, segLeft, hne, hnl, ↓reduceDIte, Nat.add_sub_cancel] at hp
      change t ⟨k, Nat.lt_succ_self k⟩ < 1
      linarith
    exact ⟨fun i => ⟨lt_of_lt_of_le h0 (hsm.monotone (Fin.zero_le i)),
      lt_of_le_of_lt (hsm.monotone (Fin.le_last i)) hk⟩, hsm⟩

private noncomputable def simpPsi : ∀ m : ℕ, (Fin m → ℝ) → (Fin m → ℝ)
  | 0 => id
  | k + 1 => fun u => by
      classical
      exact simpCenter k + if u = 0 then 0 else (‖u‖ / simpGauge k u) • u

private noncomputable def simpPsiInv : ∀ m : ℕ, (Fin m → ℝ) → (Fin m → ℝ)
  | 0 => id
  | k + 1 => fun t => by
      classical
      exact if t - simpCenter k = 0 then 0
        else (simpGauge k (t - simpCenter k) / ‖t - simpCenter k‖) • (t - simpCenter k)

private lemma continuous_simpPsi (m : ℕ) : Continuous (simpPsi m) := by
  cases m with
  | zero => exact continuous_id
  | succ k =>
    classical
    refine continuous_const.add (continuous_iff_continuousAt.mpr fun u₀ => ?_)
    by_cases hu₀ : u₀ = 0
    · subst hu₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun u hu => ?_⟩
      simp only [↓reduceIte, dist_zero_right] at hu ⊢
      split_ifs with h
      · simpa using hε
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg u) (simpGauge_pos h).le)]
        have hle1 : ‖u‖ / simpGauge k u ≤ 1 :=
          (div_le_one (simpGauge_pos h)).mpr (norm_le_simpGauge k u)
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg u) hle1) hu
    · have hcont : ContinuousAt (fun u : Fin (k + 1) → ℝ => (‖u‖ / simpGauge k u) • u) u₀ :=
        ((continuous_norm.continuousAt.div (continuous_simpGauge k).continuousAt
          (simpGauge_pos hu₀).ne')).smul continuousAt_id
      refine hcont.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hu₀] with u hu
      exact (if_neg hu).symm

private lemma continuous_simpPsiInv (m : ℕ) : Continuous (simpPsiInv m) := by
  cases m with
  | zero => exact continuous_id
  | succ k =>
    classical
    have hsub : Continuous (fun t : Fin (k + 1) → ℝ => t - simpCenter k) :=
      continuous_id.sub continuous_const
    have hg : Continuous (fun v : Fin (k + 1) → ℝ =>
        if v = 0 then (0 : Fin (k + 1) → ℝ) else (simpGauge k v / ‖v‖) • v) := by
      refine continuous_iff_continuousAt.mpr fun v₀ => ?_
      by_cases hv₀ : v₀ = 0
      · subst hv₀
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hC : (0 : ℝ) < 2 * ((k : ℝ) + 2) := by positivity
        refine ⟨ε / (2 * ((k : ℝ) + 2)), div_pos hε hC, fun v hv => ?_⟩
        simp only [↓reduceIte, dist_zero_right] at hv ⊢
        split_ifs with h
        · simpa using hε
        · have hnp : 0 < ‖v‖ := norm_pos_iff.mpr h
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (simpGauge_pos h).le hnp.le),
            div_mul_cancel₀ _ hnp.ne']
          exact lt_of_le_of_lt (simpGauge_le_mul_norm k v) ((lt_div_iff₀' hC).mp hv)
      · have hcont : ContinuousAt (fun v : Fin (k + 1) → ℝ => (simpGauge k v / ‖v‖) • v) v₀ :=
          (((continuous_simpGauge k).continuousAt.div continuous_norm.continuousAt
            (norm_ne_zero_iff.mpr hv₀))).smul continuousAt_id
        refine hcont.congr ?_
        filter_upwards [isOpen_ne.mem_nhds hv₀] with v hv
        exact (if_neg hv).symm
    exact hg.comp hsub

private lemma simpPsiInv_simpPsi (m : ℕ) (u : Fin m → ℝ) :
    simpPsiInv m (simpPsi m u) = u := by
  cases m with
  | zero => rfl
  | succ k =>
    classical
    simp only [simpPsi, simpPsiInv, add_sub_cancel_left]
    by_cases hu : u = 0
    · simp [hu]
    · have hgp : 0 < simpGauge k u := simpGauge_pos hu
      have hnp : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have ha : 0 < ‖u‖ / simpGauge k u := div_pos hnp hgp
      have hne : (‖u‖ / simpGauge k u) • u ≠ 0 := smul_ne_zero ha.ne' hu
      simp only [hu, hne, ↓reduceIte]
      rw [simpGauge_smul k ha.le, norm_smul, Real.norm_of_nonneg ha.le, smul_smul]
      have hmul : (‖u‖ / simpGauge k u * simpGauge k u / (‖u‖ / simpGauge k u * ‖u‖)) *
          (‖u‖ / simpGauge k u) = 1 := by
        have h1 := hgp.ne'; have h2 := hnp.ne'; have h3 := ha.ne'
        field_simp
      rw [hmul, one_smul]

private lemma simpPsi_simpPsiInv (m : ℕ) (t : Fin m → ℝ) :
    simpPsi m (simpPsiInv m t) = t := by
  cases m with
  | zero => rfl
  | succ k =>
    classical
    simp only [simpPsi, simpPsiInv]
    set v := t - simpCenter k with hv_def
    change simpCenter k +
      (if (if v = 0 then 0 else (simpGauge k v / ‖v‖) • v) = 0 then 0
        else (‖if v = 0 then 0 else (simpGauge k v / ‖v‖) • v‖ /
          simpGauge k (if v = 0 then 0 else (simpGauge k v / ‖v‖) • v)) •
          (if v = 0 then 0 else (simpGauge k v / ‖v‖) • v)) = t
    by_cases hv : v = 0
    · rw [if_pos hv, if_pos rfl, add_zero]
      exact (sub_eq_zero.mp (hv_def.symm.trans hv)).symm
    · have hgp : 0 < simpGauge k v := simpGauge_pos hv
      have hnp : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hb : 0 < simpGauge k v / ‖v‖ := div_pos hgp hnp
      have hne : (simpGauge k v / ‖v‖) • v ≠ 0 := smul_ne_zero hb.ne' hv
      rw [if_neg hv, if_neg hne]
      rw [simpGauge_smul k hb.le, norm_smul, Real.norm_of_nonneg hb.le, smul_smul]
      have hmul : (simpGauge k v / ‖v‖ * ‖v‖ / (simpGauge k v / ‖v‖ * simpGauge k v)) *
          (simpGauge k v / ‖v‖) = 1 := by
        have h1 := hgp.ne'; have h2 := hnp.ne'; have h3 := hb.ne'
        field_simp
      rw [hmul, one_smul]
      exact add_sub_cancel _ _

private lemma simpGauge_simpPsi (k : ℕ) (u : Fin (k + 1) → ℝ) :
    simpGauge k (simpPsi (k + 1) u - simpCenter k) = ‖u‖ := by
  classical
  simp only [simpPsi, add_sub_cancel_left]
  by_cases hu : u = 0
  · simp only [hu, ↓reduceIte, norm_zero]
    have := simpGauge_smul k (le_refl (0 : ℝ)) 0
    simpa using this
  · have hgp : 0 < simpGauge k u := simpGauge_pos hu
    rw [if_neg hu, simpGauge_smul k (div_nonneg (norm_nonneg u) hgp.le),
      div_mul_cancel₀ _ hgp.ne']

private lemma simpPsi_mem_cSimp (m : ℕ) (u : Fin m → ℝ) :
    simpPsi m u ∈ CSimp m ↔ u ∈ closedBall (0 : Fin m → ℝ) 1 := by
  cases m with
  | zero =>
    have hn : ‖u‖ = 0 := Subsingleton.elim u 0 ▸ norm_zero
    exact ⟨fun _ => by rw [mem_closedBall, dist_zero_right, hn]; norm_num,
      fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ k =>
    rw [mem_cSimp_iff_simpGauge, simpGauge_simpPsi, mem_closedBall, dist_zero_right]

private lemma simpPsi_mem_oSimp (m : ℕ) (u : Fin m → ℝ) :
    simpPsi m u ∈ OSimp m ↔ u ∈ ball (0 : Fin m → ℝ) 1 := by
  cases m with
  | zero =>
    have hn : ‖u‖ = 0 := Subsingleton.elim u 0 ▸ norm_zero
    exact ⟨fun _ => by rw [mem_ball, dist_zero_right, hn]; norm_num,
      fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ k =>
    rw [mem_oSimp_iff_simpGauge, simpGauge_simpPsi, mem_ball, dist_zero_right]

private lemma simpPsi_sphere {m : ℕ} {u : Fin m → ℝ} (hu : u ∈ sphere (0 : Fin m → ℝ) 1) :
    simpPsi m u ∈ CSimp m ∧ simpPsi m u ∉ OSimp m := by
  rw [simpPsi_mem_cSimp, simpPsi_mem_oSimp]
  rw [mem_sphere_zero_iff_norm] at hu
  simp [mem_closedBall, mem_ball, dist_zero_right, hu]

private lemma evalRaw_dim_le {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) (t : Fin m → ℝ) : (evalRaw g t).dim ≤ m := by
  let x := evalRaw g t
  have hex : ∀ i : Fin x.dim, ∃ j : Fin m, t j = x.coord i := by
    intro i; by_contra h
    exact x.label_ne_one i (finOrdProd_false g _ fun j hj => h ⟨j, hj⟩)
  choose idx hidx using hex
  have hinj : Function.Injective idx := fun i₁ i₂ h =>
    x.coord_strictMono.injective ((hidx i₁).symm.trans ((congrArg t h).trans (hidx i₂)))
  simpa using Fintype.card_le_of_injective idx hinj

private lemma evalRaw_dim_lt_of_boundary {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) {t : Fin m → ℝ} (ht : t ∈ CSimp m) (hno : t ∉ OSimp m) :
    (evalRaw g t).dim < m := by
  let x := evalRaw g t
  have hmiss : ∃ j₀ : Fin m, ∃ idx : Fin x.dim → Fin m,
      Function.Injective idx ∧ ∀ i, idx i ≠ j₀ := by
    by_cases hbd : ∃ j₀ : Fin m, ¬ (0 < t j₀ ∧ t j₀ < 1)
    · obtain ⟨j₀, hj₀⟩ := hbd
      have hex : ∀ i : Fin x.dim, ∃ j : Fin m, t j = x.coord i := by
        intro i; by_contra h
        exact x.label_ne_one i (finOrdProd_false g _ fun j hj => h ⟨j, hj⟩)
      choose idx hidx using hex
      refine ⟨j₀, idx, fun i₁ i₂ h =>
        x.coord_strictMono.injective ((hidx i₁).symm.trans ((congrArg t h).trans (hidx i₂))),
        fun i he => hj₀ ?_⟩
      rw [← he, hidx i]
      exact ⟨x.coord_pos i, x.coord_lt_one i⟩
    · have hin : ∀ j : Fin m, 0 < t j ∧ t j < 1 := fun j =>
        Classical.byContradiction fun h => hbd ⟨j, h⟩
      have hnsm : ¬ StrictMono t := fun hsm => hno ⟨hin, hsm⟩
      have hpair : ∃ j₁ j₂ : Fin m, j₁ < j₂ ∧ t j₁ = t j₂ := by
        by_contra hnp
        exact hnsm fun a b hab => lt_of_le_of_ne (ht.2 hab.le) fun he => hnp ⟨a, b, hab, he⟩
      obtain ⟨j₁, j₂, hj12, heq⟩ := hpair
      have hex : ∀ i : Fin x.dim, ∃ j : Fin m, t j = x.coord i ∧ j ≠ j₂ := by
        intro i
        have hex0 : ∃ j : Fin m, t j = x.coord i := by
          by_contra h; exact x.label_ne_one i (finOrdProd_false g _ fun j hj => h ⟨j, hj⟩)
        obtain ⟨j, hj⟩ := hex0
        by_cases hjj : j = j₂
        · exact ⟨j₁, heq.trans (hjj ▸ hj), hj12.ne⟩
        · exact ⟨j, hj, hjj⟩
      choose idx hidx using hex
      exact ⟨j₂, idx, fun i₁ i₂ h =>
        x.coord_strictMono.injective
          ((hidx i₁).1.symm.trans ((congrArg t h).trans (hidx i₂).1)),
        fun i => (hidx i).2⟩
  obtain ⟨j₀, idx, hinj, hne⟩ := hmiss
  have hcard1 : (Finset.univ.image idx).card = x.dim := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsub : Finset.univ.image idx ⊂ (Finset.univ : Finset (Fin m)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun he => by
      have : j₀ ∈ Finset.univ.image idx := he.symm ▸ Finset.mem_univ j₀
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp this
      exact hne i hi⟩
  have hlt := Finset.card_lt_card hsub
  rwa [hcard1, Finset.card_fin] at hlt

private noncomputable def subprodsNeOne {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) : Finset {γ : G // γ ≠ 1} := by
  classical
  exact ((Finset.univ : Finset (Fin m × Fin m)).image
    (fun ab => finOrdProd g (fun j => ab.1 ≤ j ∧ j ≤ ab.2))).subtype (fun γ => γ ≠ 1)

private lemma evalRaw_label_mem_subprods {G : Type u} [Group G] {m : ℕ}
    (g : Fin m → G) {t : Fin m → ℝ} (ht : t ∈ CSimp m)
    (i : Fin (evalRaw g t).dim) :
    (⟨(evalRaw g t).label i, (evalRaw g t).label_ne_one i⟩ : {γ : G // γ ≠ 1}) ∈
      subprodsNeOne g := by
  classical
  let x := evalRaw g t
  rw [subprodsNeOne, Finset.mem_subtype, Finset.mem_image]
  let S : Finset (Fin m) := Finset.univ.filter (fun j => t j = x.coord i)
  have hSne : S.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    refine x.label_ne_one i (finOrdProd_false g _ fun j hj => ?_)
    have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [he] at this
    exact Finset.notMem_empty j this
  let a := S.min' hSne
  let b := S.max' hSne
  have ha : t a = x.coord i := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hb : t b = x.coord i := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  refine ⟨(a, b), Finset.mem_univ _, ?_⟩
  have hlbl : x.label i = finOrdProd g (fun j => t j = x.coord i) :=
    ((evalRaw_eq_iff g t x).mp rfl).2 i
  refine Eq.trans ?_ hlbl.symm
  refine finOrdProd_congr g g _ _ (fun j => ⟨fun ⟨h1, h2⟩ => ?_, fun hj => ?_⟩) (fun _ _ => rfl)
  · exact le_antisymm ((ht.2 h2).trans hb.le) (ha.symm.le.trans (ht.2 h1))
  · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    exact ⟨Finset.min'_le S j hjS, Finset.le_max' S j hjS⟩

private def bgCell (G : Type u) [Group G] (n : ℕ) : Type u :=
  Fin n → {γ : G // γ ≠ 1}

private noncomputable def bgCharMap {G : Type u} [Group G] (n : ℕ) (g : bgCell G n) :
    PartialEquiv (Fin n → ℝ) (BG G) where
  toFun u := evalRaw (fun i => (g i).1) (simpPsi n u)
  invFun x :=
    if h : x.dim = n then simpPsiInv n (fun i => x.coord (i.cast h.symm)) else 0
  source := ball 0 1
  target := {x : BG G | ∃ h : x.dim = n, ∀ i : Fin n, x.label (i.cast h.symm) = (g i).1}
  map_source' u hu := by
    have ho : simpPsi n u ∈ OSimp n := (simpPsi_mem_oSimp n u).mpr hu
    rw [evalRaw_oSimp (fun i => (g i).1) (fun i => (g i).2) ho]
    exact ⟨rfl, fun _ => rfl⟩
  map_target' x hx := by
    obtain ⟨hd, _⟩ := hx
    rw [dif_pos hd, ← simpPsi_mem_oSimp n, simpPsi_simpPsiInv]
    exact ⟨fun i => ⟨x.coord_pos _, x.coord_lt_one _⟩,
      fun a b hab => x.coord_strictMono (by exact hab)⟩
  left_inv' u hu := by
    have ho : simpPsi n u ∈ OSimp n := (simpPsi_mem_oSimp n u).mpr hu
    rw [evalRaw_oSimp (fun i => (g i).1) (fun i => (g i).2) ho, dif_pos rfl]
    exact simpPsiInv_simpPsi n u
  right_inv' x hx := by
    obtain ⟨hd, hl⟩ := hx
    rw [dif_pos hd, simpPsi_simpPsiInv]
    let t' : Fin n → ℝ := fun i => x.coord (i.cast hd.symm)
    have ho : t' ∈ OSimp n := ⟨fun i => ⟨x.coord_pos _, x.coord_lt_one _⟩,
      fun a b hab => x.coord_strictMono (by exact hab)⟩
    rw [evalRaw_oSimp (fun i => (g i).1) (fun i => (g i).2) ho]
    exact bg_ext hd.symm (fun i => (hl i).symm) (fun _ => rfl)

private lemma bgCharMap_continuousOn {G : Type u} [Group G] (n : ℕ) (g : bgCell G n) :
    ContinuousOn (bgCharMap n g) (closedBall 0 1) := by
  rw [continuousOn_iff_isClosed]
  intro F hF
  have hpre : IsClosed ((evalBG (fun i => (g i).1)) ⁻¹' F) :=
    (isClosed_bg_iff F).mp hF n _
  have hcomp : CompactSpace (CSimp n) := isCompact_iff_compactSpace.mp (isCompact_cSimp n)
  have himg : IsClosed (Subtype.val '' ((evalBG (fun i => (g i).1)) ⁻¹' F)) :=
    (hpre.isCompact.image continuous_subtype_val).isClosed
  refine ⟨(simpPsi n) ⁻¹' (Subtype.val '' ((evalBG (fun i => (g i).1)) ⁻¹' F)),
    himg.preimage (continuous_simpPsi n), ?_⟩
  ext u
  refine ⟨fun ⟨huF, huB⟩ => ⟨⟨⟨simpPsi n u, (simpPsi_mem_cSimp n u).mpr huB⟩, huF, rfl⟩, huB⟩,
    ?_⟩
  rintro ⟨⟨t, htF, htu⟩, huB⟩
  refine ⟨?_, huB⟩
  change evalRaw (fun i => (g i).1) (simpPsi n u) ∈ F
  rw [← htu]
  exact htF

private lemma bgCharMap_image_closedBall {G : Type u} [Group G] (n : ℕ) (g : bgCell G n) :
    bgCharMap n g '' closedBall 0 1 = Set.range (evalBG (fun i => (g i).1)) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨simpPsi n u, (simpPsi_mem_cSimp n u).mpr hu⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨simpPsiInv n t.1, ?_, ?_⟩
    · rw [← simpPsi_mem_cSimp, simpPsi_simpPsiInv]; exact t.2
    · change evalRaw _ (simpPsi n (simpPsiInv n t.1)) = evalRaw _ t.1
      rw [simpPsi_simpPsiInv]

private lemma bgCharMap_continuousOn_symm {G : Type u} [Group G] (n : ℕ) (g : bgCell G n) :
    ContinuousOn (bgCharMap n g).symm (bgCharMap n g).target := by
  let e := bgCharMap n g
  rw [continuousOn_iff_isClosed]
  intro F hF
  have hK : IsCompact (F ∩ closedBall (0 : Fin n → ℝ) 1) :=
    (isCompact_closedBall (0 : Fin n → ℝ) 1).inter_left hF
  have hC : IsClosed (e '' (F ∩ closedBall 0 1)) :=
    (hK.image_of_continuousOn
      ((bgCharMap_continuousOn n g).mono Set.inter_subset_right)).isClosed
  refine ⟨e '' (F ∩ closedBall 0 1), hC, ?_⟩
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨hxF, hxt⟩
    exact ⟨⟨e.symm x, ⟨hxF, ball_subset_closedBall (e.map_target hxt)⟩, e.right_inv hxt⟩, hxt⟩
  · rintro ⟨⟨u, ⟨huF, huB⟩, rfl⟩, hxt⟩
    refine ⟨?_, hxt⟩
    have hub : u ∈ ball (0 : Fin n → ℝ) 1 := by
      rw [mem_closedBall, dist_zero_right] at huB
      rw [mem_ball, dist_zero_right]
      rcases lt_or_eq_of_le huB with hlt | heq
      · exact hlt
      · exfalso
        have hs : u ∈ sphere (0 : Fin n → ℝ) 1 := by rwa [mem_sphere_zero_iff_norm]
        obtain ⟨hc, hno⟩ := simpPsi_sphere hs
        have hlt := evalRaw_dim_lt_of_boundary (fun i => (g i).1) hc hno
        exact hlt.ne hxt.1
    change e.symm (e u) ∈ F
    rw [e.left_inv hub]
    exact huF

private noncomputable instance bgCW (G : Type u) [Group G] :
    CWComplex (Set.univ : Set (BG G)) where
  cell := bgCell G
  map := bgCharMap
  source_eq _ _ := rfl
  continuousOn := bgCharMap_continuousOn
  continuousOn_symm := bgCharMap_continuousOn_symm
  pairwiseDisjoint' := by
    rintro ⟨n₁, g₁⟩ _ ⟨n₂, g₂⟩ _ hne
    refine Set.disjoint_left.mpr fun x hx1 hx2 => hne ?_
    have ht1 : x ∈ (bgCharMap n₁ g₁).target := by
      have : bgCharMap n₁ g₁ '' (bgCharMap n₁ g₁).source = (bgCharMap n₁ g₁).target :=
        (bgCharMap n₁ g₁).image_source_eq_target
      exact this ▸ hx1
    have ht2 : x ∈ (bgCharMap n₂ g₂).target := by
      have : bgCharMap n₂ g₂ '' (bgCharMap n₂ g₂).source = (bgCharMap n₂ g₂).target :=
        (bgCharMap n₂ g₂).image_source_eq_target
      exact this ▸ hx2
    obtain ⟨hd1, hl1⟩ := ht1
    obtain ⟨hd2, hl2⟩ := ht2
    have hn : n₁ = n₂ := hd1.symm.trans hd2
    subst hn
    refine Sigma.ext rfl (heq_of_eq (funext fun i => Subtype.ext ?_))
    rw [← hl1 i, ← hl2 i]
  mapsTo' n g := by
    classical
    let sp : Finset {γ : G // γ ≠ 1} := subprodsNeOne (fun i => (g i).1)
    refine ⟨fun m => Fintype.piFinset (fun _ : Fin m => sp), fun u hu => ?_⟩
    obtain ⟨hc, hno⟩ := simpPsi_sphere hu
    let x : BG G := bgCharMap n g u
    have hlt : x.dim < n := evalRaw_dim_lt_of_boundary (fun i => (g i).1) hc hno
    let hcell : bgCell G x.dim := fun i => ⟨x.label i, x.label_ne_one i⟩
    have hmem : hcell ∈ Fintype.piFinset (fun _ : Fin x.dim => sp) :=
      Fintype.mem_piFinset.mpr fun i => evalRaw_label_mem_subprods (fun j => (g j).1) hc i
    refine Set.mem_iUnion.mpr ⟨x.dim, Set.mem_iUnion.mpr ⟨hlt,
      Set.mem_iUnion.mpr ⟨hcell, Set.mem_iUnion.mpr ⟨hmem, ?_⟩⟩⟩⟩
    rw [bgCharMap_image_closedBall x.dim hcell]
    exact ⟨⟨x.coord, fun i => ⟨(x.coord_pos i).le, (x.coord_lt_one i).le⟩,
      x.coord_strictMono.monotone⟩, evalRaw_self x⟩
  closed' A _ hA := by
    rw [isClosed_bg_iff_nondeg]
    intro n g
    have hpre : evalBG (fun i => (g i).1) ⁻¹' A =
        evalBG (fun i => (g i).1) ⁻¹' (A ∩ bgCharMap n g '' closedBall 0 1) := by
      rw [bgCharMap_image_closedBall n g]
      ext t
      exact ⟨fun ht => ⟨ht, ⟨t, rfl⟩⟩, fun ht => ht.1⟩
    rw [hpre]
    exact (hA n g).preimage (continuous_evalBG _)
  union' := by
    refine Set.eq_univ_of_forall fun x => ?_
    let hcell : bgCell G x.dim := fun i => ⟨x.label i, x.label_ne_one i⟩
    refine Set.mem_iUnion.mpr ⟨x.dim, Set.mem_iUnion.mpr ⟨hcell, ?_⟩⟩
    rw [bgCharMap_image_closedBall x.dim hcell]
    exact ⟨⟨x.coord, fun i => ⟨(x.coord_pos i).le, (x.coord_lt_one i).le⟩,
      x.coord_strictMono.monotone⟩, evalRaw_self x⟩

/-- Every compact subset of `BG G` uses only finitely many group labels across all its points. -/
private lemma isCompact_subset_finite_labels {G : Type u} [Group G]
    {L : Set (BG G)} (hL : IsCompact L) :
    ∃ S : Finset G, ∀ x ∈ L, ∀ i : Fin x.dim, x.label i ∈ S := by
  classical
  let hit : Set (Σ n : ℕ, bgCell G n) :=
    {ni | ∃ x ∈ L, x ∈ (bgCharMap ni.1 ni.2).target}
  have hfin : hit.Finite := by
    by_contra hinf
    have hne : ∀ ni : hit, ∃ x : BG G, x ∈ L ∧ x ∈ (bgCharMap ni.1.1 ni.1.2).target :=
      fun ni => ni.2
    choose pick hpick using hne
    have hdisj : ∀ a b : Σ n, bgCell G n,
        ∀ x, x ∈ (bgCharMap a.1 a.2).target → x ∈ (bgCharMap b.1 b.2).target → a = b := by
      rintro ⟨n₁, g₁⟩ ⟨n₂, g₂⟩ x ⟨hd1, hl1⟩ ⟨hd2, hl2⟩
      have hn : n₁ = n₂ := hd1.symm.trans hd2
      subst hn
      exact Sigma.ext rfl (heq_of_eq (funext fun i => Subtype.ext ((hl1 i).symm.trans (hl2 i))))
    have hinj : Function.Injective pick := fun a b hab => Subtype.ext
      (hdisj a.1 b.1 (pick a) (hpick a).2 (hab ▸ (hpick b).2))
    have hclosed_sub : ∀ B : Set (BG G), B ⊆ Set.range pick → IsClosed B := by
      intro B hB
      rw [isClosed_bg_iff_nondeg]
      intro m g
      let sp := subprodsNeOne (fun i => (g i).1)
      let allowed : Finset (Σ n : ℕ, bgCell G n) :=
        (Finset.range (m + 1)).biUnion fun n =>
          (Fintype.piFinset (fun _ : Fin n => sp)).image (fun h => (⟨n, h⟩ : Σ k, bgCell G k))
      let cellHit : Set (BG G) := B ∩ Set.range (evalBG (fun i => (g i).1))
      have hcellFin : cellHit.Finite := by
        have hmap : ∀ z : cellHit, ∃ ni : allowed, z.1 ∈ (bgCharMap ni.1.1 ni.1.2).target := by
          rintro ⟨x, hxB, t, rfl⟩
          let y := evalBG (fun i => (g i).1) t
          have hdm : y.dim < m + 1 := Nat.lt_succ_of_le (evalRaw_dim_le _ t.1)
          let hc : bgCell G y.dim := fun i => ⟨y.label i, y.label_ne_one i⟩
          have hcm : hc ∈ Fintype.piFinset (fun _ : Fin y.dim => sp) :=
            Fintype.mem_piFinset.mpr fun i => evalRaw_label_mem_subprods _ t.2 i
          have hmem : (⟨y.dim, hc⟩ : Σ k, bgCell G k) ∈ allowed :=
            Finset.mem_biUnion.mpr ⟨y.dim, Finset.mem_range.mpr hdm,
              Finset.mem_image_of_mem _ hcm⟩
          exact ⟨⟨⟨y.dim, hc⟩, hmem⟩, rfl, fun _ => rfl⟩
        choose toAll htoAll using hmap
        have htoInj : Function.Injective toAll := by
          intro q₁ q₂ he
          obtain ⟨a₁, ha1⟩ := hB q₁.2.1
          obtain ⟨a₂, ha2⟩ := hB q₂.2.1
          have he1 : a₁.1 = (toAll q₁).1 :=
            hdisj a₁.1 (toAll q₁).1 q₁.1 (ha1 ▸ (hpick a₁).2) (htoAll q₁)
          have he2 : a₂.1 = (toAll q₂).1 :=
            hdisj a₂.1 (toAll q₂).1 q₂.1 (ha2 ▸ (hpick a₂).2) (htoAll q₂)
          have ha : a₁ = a₂ := Subtype.ext (he1.trans ((congrArg Subtype.val he).trans he2.symm))
          exact Subtype.ext (ha1.symm.trans ((congrArg pick ha).trans ha2))
        have : Finite cellHit := Finite.of_injective toAll htoInj
        exact Set.toFinite cellHit
      have hpre : evalBG (fun i => (g i).1) ⁻¹' B =
          evalBG (fun i => (g i).1) ⁻¹' cellHit := by
        ext t; exact ⟨fun ht => ⟨ht, ⟨t, rfl⟩⟩, fun ht => ht.1⟩
      rw [hpre]
      exact hcellFin.isClosed.preimage (continuous_evalBG _)
    let D : Set (BG G) := Set.range pick
    have hDc : IsCompact D :=
      hL.of_isClosed_subset (hclosed_sub D Set.Subset.rfl) (by rintro _ ⟨a, rfl⟩; exact (hpick a).1)
    have hopen : ∀ y ∈ D, IsOpen ((D \ {y})ᶜ) :=
      fun y _ => (hclosed_sub (D \ {y}) Set.sdiff_subset).isOpen_compl
    obtain ⟨F, hFD, hFfin, hcov⟩ := hDc.elim_finite_subcover_image hopen (fun y hy =>
      Set.mem_iUnion₂.mpr ⟨y, hy, fun h => h.2 rfl⟩)
    have hDF : D ⊆ F := fun y hy => by
      obtain ⟨z, hzF, hyz⟩ := Set.mem_iUnion₂.mp (hcov hy)
      have : y = z := by by_contra hne; exact hyz ⟨hy, hne⟩
      exact this ▸ hzF
    have hDfin : D.Finite := hFfin.subset hDF
    have hhitFin : Finite hit := by
      have : Finite D := hDfin.to_subtype
      exact Finite.of_injective (fun a : hit => (⟨pick a, ⟨a, rfl⟩⟩ : D))
        (fun a b h => hinj (congrArg Subtype.val h))
    exact hinf (Set.toFinite hit)
  refine ⟨hfin.toFinset.biUnion
    (fun ni => Finset.univ.image (fun i : Fin ni.1 => (ni.2 i).1)), ?_⟩
  intro x hxL i
  let ni : Σ n : ℕ, bgCell G n := ⟨x.dim, fun j => ⟨x.label j, x.label_ne_one j⟩⟩
  have hni : ni ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ⟨x, hxL, rfl, fun _ => rfl⟩
  exact Finset.mem_biUnion.mpr ⟨ni, hni, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- Every finite CW-complex on `Set.univ` is compact. -/
private lemma finite_cw_compactSpace (K : Type u) [TopologicalSpace K]
    [CWComplex (Set.univ : Set K)] [CWComplex.Finite (Set.univ : Set K)] :
    CompactSpace K := by
  have hfin : _root_.Finite (Σ n, RelCWComplex.cell (Set.univ : Set K) (D := (∅ : Set K)) n) :=
    (RelCWComplex.finite_iff_finite_cells (C := (Set.univ : Set K)) (D := ∅)).mp inferInstance
  have huniv : (Set.univ : Set K) =
      ⋃ ni : Σ n, RelCWComplex.cell (Set.univ : Set K) (D := (∅ : Set K)) n,
        RelCWComplex.map (C := (Set.univ : Set K)) (D := (∅ : Set K)) ni.1 ni.2 ''
          closedBall 0 1 := by
    rw [Set.iUnion_sigma]
    exact (CWComplex.union' (C := (Set.univ : Set K))).symm
  refine ⟨?_⟩
  rw [huniv]
  exact isCompact_iUnion fun ni =>
    (isCompact_closedBall (0 : Fin ni.1 → ℝ) 1).image_of_continuousOn
      (RelCWComplex.continuousOn (C := (Set.univ : Set K)) (D := (∅ : Set K)) ni.1 ni.2)

/-! ### Part 3C: Functoriality `mapBG`, inducing on injective homs, and conjugation homotopy -/

private noncomputable def mapBG {G H : Type u} [Group G] [Group H]
    (φ : G →* H) (x : BG G) : BG H :=
  evalRaw (φ ∘ x.label) x.coord

private lemma mapBG_level_prod {G H : Type u} [Group G] [Group H]
    (φ : G →* H) {m : ℕ} (g : Fin m → G) (t : CSimp m)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    finOrdProd (φ ∘ (evalBG g t).label) (fun i => (evalBG g t).coord i = r) =
      finOrdProd (φ ∘ g) (fun j => t.1 j = r) := by
  let x := evalBG g t
  have ⟨hcov, hlbl⟩ := (evalRaw_eq_iff g t.1 x).mp rfl
  rw [← finOrdProd_map φ x.label, ← finOrdProd_map φ g]
  refine congrArg φ ?_
  by_cases hex : ∃ i : Fin x.dim, x.coord i = r
  · obtain ⟨i, hi⟩ := hex
    rw [finOrdProd_unique x.label _ i hi
        (fun j hj => x.coord_strictMono.injective (hj.trans hi.symm)),
      ← hi, hlbl i]
  · rw [finOrdProd_false x.label _ fun i hi => hex ⟨i, hi⟩]
    symm
    by_contra hne
    exact hex (hcov r hr0 hr1 hne)

private lemma mapBG_evalBG {G H : Type u} [Group G] [Group H]
    (φ : G →* H) {m : ℕ} (g : Fin m → G) (t : CSimp m) :
    mapBG φ (evalBG g t) = evalBG (φ ∘ g) t := by
  refine (evalRaw_eq_iff (φ ∘ (evalBG g t).label) (evalBG g t).coord (evalBG (φ ∘ g) t)).mpr ?_
  have ⟨hc, hl⟩ := (evalRaw_eq_iff (φ ∘ g) t.1 (evalBG (φ ∘ g) t)).mp rfl
  refine ⟨fun r hr0 hr1 hne => hc r hr0 hr1 (by rwa [← mapBG_level_prod φ g t hr0 hr1]),
    fun i => ?_⟩
  rw [mapBG_level_prod φ g t ((evalBG (φ ∘ g) t).coord_pos i) ((evalBG (φ ∘ g) t).coord_lt_one i)]
  exact hl i

private lemma continuous_mapBG {G H : Type u} [Group G] [Group H] (φ : G →* H) :
    Continuous (mapBG φ) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_bg_iff] at hU ⊢
  intro m g
  have hpre : evalBG g ⁻¹' (mapBG φ ⁻¹' U) = evalBG (φ ∘ g) ⁻¹' U := by
    ext t; simp [mapBG_evalBG]
  rw [hpre]
  exact hU m (φ ∘ g)

private def mapBGExact {G H : Type u} [Group G] [Group H]
    {φ : G →* H} (hφ : Function.Injective φ) (x : BG G) : BG H where
  dim := x.dim
  label i := φ (x.label i)
  label_ne_one i h := x.label_ne_one i (hφ (h.trans φ.map_one.symm))
  coord := x.coord
  coord_pos := x.coord_pos
  coord_lt_one := x.coord_lt_one
  coord_strictMono := x.coord_strictMono

private lemma mapBG_eq_exact {G H : Type u} [Group G] [Group H]
    {φ : G →* H} (hφ : Function.Injective φ) (x : BG G) :
    mapBG φ x = mapBGExact hφ x :=
  evalRaw_self (mapBGExact hφ x)

private lemma bg_eq_fields {G : Type u} [Group G] {x y : BG G} (h : x = y) :
    ∃ hd : x.dim = y.dim,
      (∀ i : Fin x.dim, x.label i = y.label (i.cast hd)) ∧
      (∀ i : Fin x.dim, x.coord i = y.coord (i.cast hd)) := by
  subst h; exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

private lemma mapBG_injective {G H : Type u} [Group G] [Group H]
    {φ : G →* H} (hφ : Function.Injective φ) :
    Function.Injective (mapBG φ) := by
  intro x y hxy
  rw [mapBG_eq_exact hφ x, mapBG_eq_exact hφ y] at hxy
  obtain ⟨hd, hl, hc⟩ := bg_eq_fields hxy
  exact bg_ext hd (fun i => hφ (hl i)) hc

private lemma mapBG_baseBG {G H : Type u} [Group G] [Group H] (φ : G →* H) :
    mapBG φ (baseBG G) = baseBG H :=
  (evalRaw_eq_iff (φ ∘ (baseBG G).label) (baseBG G).coord (baseBG H)).mpr
    ⟨fun _ _ _ hne => False.elim (hne (finOrdProd_false _ _ fun i => i.elim0)),
      fun i => i.elim0⟩

private lemma finOrdProd_monotone_blocks {H : Type u} [Group H] {m : ℕ}
    (h : Fin m → H) :
    ∀ (r : ℕ) (π : Fin m → Fin (r + 2)) (_ : Monotone π) (Q : Fin r → Prop),
      finOrdProd h (fun j => ∃ k : Fin r, (π j).val = k.val + 1 ∧ Q k) =
        finOrdProd (fun k : Fin r => finOrdProd h (fun j => (π j).val = k.val + 1)) Q := by
  intro r
  induction r with
  | zero =>
    intro π _ Q
    simp only [IsEmpty.exists_iff]
    rw [finOrdProd_false h _ fun _ hf => hf]
    rfl
  | succ r ih =>
    intro π hπ Q
    classical
    let P1 : Fin m → Prop := fun j => ∃ k : Fin r, (π j).val = k.val + 1 ∧ Q k.castSucc
    let P2 : Fin m → Prop := fun j => (π j).val = r + 1 ∧ Q (Fin.last r)
    have hiff : ∀ j : Fin m,
        (∃ k : Fin (r + 1), (π j).val = k.val + 1 ∧ Q k) ↔ P1 j ∨ P2 j := by
      intro j
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hk, hQ⟩
        revert hk hQ
        refine Fin.lastCases ?_ ?_ k
        · intro hk hQ; exact Or.inr ⟨hk, hQ⟩
        · intro k' hk hQ; exact Or.inl ⟨k', hk, hQ⟩
      · rintro (⟨k', hk, hQ⟩ | ⟨hk, hQ⟩)
        · exact ⟨k'.castSucc, hk, hQ⟩
        · exact ⟨Fin.last r, hk, hQ⟩
    rw [finOrdProd_congr h h _ _ hiff (fun _ _ => rfl),
      finOrdProd_split h P1 P2
        (fun j ⟨⟨k, hk1, _⟩, hk2, _⟩ => by omega)
        (fun i j ⟨k, hi, _⟩ ⟨hj, _⟩ => by
          by_contra hge
          have hle : (π j).val ≤ (π i).val := hπ (le_of_not_gt hge)
          omega)]
    let π' : Fin m → Fin (r + 2) := fun j =>
      if hlt : (π j).val < r + 1 then ⟨(π j).val, by omega⟩ else ⟨r + 1, by omega⟩
    have hπ' : Monotone π' := fun a b hab => by
      have hle : (π a).val ≤ (π b).val := hπ hab
      change (π' a).val ≤ (π' b).val
      simp only [π']
      split_ifs <;> dsimp only <;> omega
    have heq1 : finOrdProd h P1 =
        finOrdProd (fun k : Fin r => finOrdProd h (fun j => (π j).val = k.val + 1))
          (fun k => Q k.castSucc) := by
      have hp1 : ∀ j, P1 j ↔ ∃ k : Fin r, (π' j).val = k.val + 1 ∧ Q k.castSucc := by
        intro j
        refine ⟨fun ⟨k, hk, hQ⟩ => ⟨k, ?_, hQ⟩, fun ⟨k, hk, hQ⟩ => ⟨k, ?_, hQ⟩⟩
        · have hlt : (π j).val < r + 1 := by omega
          simp only [π', hlt, ↓reduceDIte]; exact hk
        · simp only [π'] at hk
          split_ifs at hk with hlt <;> dsimp only at hk <;> omega
      rw [finOrdProd_congr h h _ _ hp1 (fun _ _ => rfl), ih π' hπ' (fun k => Q k.castSucc)]
      refine finOrdProd_congr _ _ _ _ (fun _ => Iff.rfl) fun k _ =>
        finOrdProd_congr h h _ _ (fun j => ?_) (fun _ _ => rfl)
      simp only [π']
      split_ifs with hlt
      · rfl
      · dsimp only; exact ⟨fun hh => by omega, fun hh => by omega⟩
    have heq2 : finOrdProd h P2 =
        if Q (Fin.last r) then finOrdProd h (fun j => (π j).val = r + 1) else 1 := by
      by_cases hQl : Q (Fin.last r)
      · rw [if_pos hQl]
        exact finOrdProd_congr h h _ _ (fun j => ⟨And.left, fun hh => ⟨hh, hQl⟩⟩) (fun _ _ => rfl)
      · rw [if_neg hQl]
        exact finOrdProd_false h _ fun j hj => hQl hj.2
    rw [heq1, heq2]
    rfl

private lemma isInducing_mapBG {G H : Type u} [Group G] [Group H]
    {φ : G →* H} (hφ : Function.Injective φ) :
    Topology.IsInducing (mapBG φ) := by
  have hclosed : IsClosedMap (mapBG φ) := by
    classical
    intro A hA
    rw [isClosed_bg_iff]
    intro m h
    let Pat := Σ r : Fin (m + 1), Fin m → Fin (r.val + 2)
    let Valid : Pat → Prop := fun p =>
      Monotone p.2 ∧ ∀ k : Fin p.1.val,
        ∃ γ : G, φ γ = finOrdProd h (fun j => (p.2 j).val = k.val + 1)
    let validSet : Finset Pat := Finset.univ.filter Valid
    let mkPull : ∀ (p : Pat), Monotone p.2 → CSimp p.1.val → CSimp m := fun p hmono s =>
      ⟨fun j =>
        if (p.2 j).val = 0 then 0
        else if hk : (p.2 j).val - 1 < p.1.val then s.1 ⟨(p.2 j).val - 1, hk⟩
        else 1,
        fun j => by
          dsimp only; split_ifs with h0 hk
          · exact ⟨le_rfl, zero_le_one⟩
          · exact s.2.1 _
          · exact ⟨zero_le_one, le_rfl⟩,
        fun a b hab => by
          have hle : (p.2 a).val ≤ (p.2 b).val := hmono hab
          dsimp only
          by_cases ha0 : (p.2 a).val = 0 <;> by_cases hb0 : (p.2 b).val = 0
          · rw [if_pos ha0, if_pos hb0]
          · rw [if_pos ha0, if_neg hb0]
            split_ifs with hbk
            · exact (s.2.1 _).1
            · exact zero_le_one
          · omega
          · rw [if_neg ha0, if_neg hb0]
            by_cases hak : (p.2 a).val - 1 < p.1.val <;>
              by_cases hbk : (p.2 b).val - 1 < p.1.val
            · rw [dif_pos hak, dif_pos hbk]
              exact s.2.2 (show (⟨(p.2 a).val - 1, hak⟩ : Fin p.1.val) ≤ ⟨(p.2 b).val - 1, hbk⟩ by
                change (p.2 a).val - 1 ≤ (p.2 b).val - 1; omega)
            · rw [dif_pos hak, dif_neg hbk]; exact (s.2.1 _).2
            · omega
            · rw [dif_neg hak, dif_neg hbk]⟩
    have hcontPull : ∀ (p : Pat) (hm : Monotone p.2), Continuous (mkPull p hm) := by
      intro p hm
      refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
      split_ifs with h0 hk
      · exact continuous_const
      · exact (continuous_apply (⟨(p.2 j).val - 1, hk⟩ : Fin p.1.val)).comp
          (continuous_subtype_val : Continuous (Subtype.val : CSimp p.1.val → _))
      · exact continuous_const
    have hpiece : ∀ p : {p : Pat // p ∈ validSet},
        ∃ C : Set (CSimp m), IsClosed C ∧
          (∀ t ∈ C, t ∈ evalBG h ⁻¹' (mapBG φ '' A)) ∧
          (∀ (s : CSimp p.1.1.val) (x : BG G), x ∈ A →
            evalBG h (mkPull p.1 (Finset.mem_filter.mp p.2).2.1 s) = mapBG φ x →
            mkPull p.1 (Finset.mem_filter.mp p.2).2.1 s ∈ C) := by
      intro ⟨p, hp⟩
      have ⟨hmono, hex⟩ := (Finset.mem_filter.mp hp).2
      let gp : Fin p.1.val → G := fun k => Classical.choose (hex k)
      have hgp : ∀ k : Fin p.1.val, φ (gp k) = finOrdProd h (fun j => (p.2 j).val = k.val + 1) :=
        fun k => Classical.choose_spec (hex k)
      have heval : ∀ s : CSimp p.1.val,
          evalBG h (mkPull p hmono s) = mapBG φ (evalBG gp s) := by
        intro s
        rw [mapBG_evalBG]
        have hpr : ∀ u : ℝ, 0 < u → u < 1 →
            finOrdProd h (fun j => (mkPull p hmono s).1 j = u) =
              finOrdProd (φ ∘ gp) (fun k => s.1 k = u) := by
          intro u hu0 hu1
          have hiff : ∀ j : Fin m,
              (mkPull p hmono s).1 j = u ↔
                ∃ k : Fin p.1.val, (p.2 j).val = k.val + 1 ∧ s.1 k = u := by
            intro j
            dsimp only [mkPull]
            split_ifs with h0 hk
            · exact ⟨fun hh => False.elim (hu0.ne hh), fun ⟨k, hk1, _⟩ => by omega⟩
            · refine ⟨fun hh => ⟨⟨(p.2 j).val - 1, hk⟩, by dsimp; omega, hh⟩,
                fun ⟨k, hk1, hs⟩ => ?_⟩
              have he : (⟨(p.2 j).val - 1, hk⟩ : Fin p.1.val) = k := Fin.ext (by dsimp; omega)
              exact he ▸ hs
            · exact ⟨fun hh => False.elim (hu1.ne' hh), fun ⟨k, hk1, _⟩ => by omega⟩
          rw [finOrdProd_congr h h _ _ hiff (fun _ _ => rfl),
            finOrdProd_monotone_blocks h p.1.val p.2 hmono (fun k => s.1 k = u)]
          exact finOrdProd_congr _ _ _ _ (fun _ => Iff.rfl) fun k _ => (hgp k).symm
        refine (evalRaw_eq_iff h (mkPull p hmono s).1 (evalBG (φ ∘ gp) s)).mpr ?_
        have ⟨hc, hl⟩ := (evalRaw_eq_iff (φ ∘ gp) s.1 (evalBG (φ ∘ gp) s)).mp rfl
        exact ⟨fun u hu0 hu1 hne => hc u hu0 hu1 (by rwa [← hpr u hu0 hu1]),
          fun i => (hpr _ ((evalBG (φ ∘ gp) s).coord_pos i)
            ((evalBG (φ ∘ gp) s).coord_lt_one i)).trans (hl i)⟩
      let pre : Set (CSimp p.1.val) := evalBG gp ⁻¹' A
      have hpreC : IsClosed pre := (isClosed_bg_iff A).mp hA p.1.val gp
      have hcomp_cSimp : CompactSpace (CSimp p.1.val) :=
        isCompact_iff_compactSpace.mp (isCompact_cSimp _)
      have hpreK : IsCompact pre := hpreC.isCompact
      refine ⟨mkPull p hmono '' pre, (hpreK.image (hcontPull p hmono)).isClosed, ?_, ?_⟩
      · rintro _ ⟨s, hs, rfl⟩
        exact ⟨evalBG gp s, hs, (heval s).symm⟩
      · intro s x hxA heq
        have hx : evalBG gp s = x := mapBG_injective hφ ((heval s).symm.trans heq)
        exact ⟨s, show evalBG gp s ∈ A by rwa [hx], rfl⟩
    choose C hC_cl hC_sub hC_mem using hpiece
    have hunion : evalBG h ⁻¹' (mapBG φ '' A) = ⋃ q : {p : Pat // p ∈ validSet}, C q := by
      ext t
      refine ⟨?_, fun ht => by
        obtain ⟨q, hq⟩ := Set.mem_iUnion.mp ht
        exact hC_sub q t hq⟩
      rintro ⟨x, hxA, htx⟩
      let intVals : Finset ℝ := (Finset.univ.image t.1).filter (fun u => 0 < u ∧ u < 1)
      let L : List ℝ := intVals.sort (· ≤ ·)
      have hL_lt : L.Pairwise (· < ·) := intVals.sortedLT_sort.pairwise
      have hmemL : ∀ u : ℝ, u ∈ L ↔ u ∈ intVals := fun u => intVals.mem_sort (· ≤ ·)
      have hlen : L.length < m + 1 := by
        have h1 : L.length = intVals.card := Finset.length_sort (· ≤ ·)
        have h2 : intVals.card ≤ (Finset.univ.image t.1).card := Finset.card_filter_le _ _
        have h3 : (Finset.univ.image t.1).card ≤ m := by
          simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := t.1))
        omega
      let r : Fin (m + 1) := ⟨L.length, hlen⟩
      have hidx : ∀ j : Fin m, 0 < t.1 j → t.1 j < 1 → ∃ k : Fin r.val, L.get k = t.1 j :=
        fun j h0 h1 => List.mem_iff_get.mp ((hmemL _).mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem t.1 (Finset.mem_univ j), h0, h1⟩))
      let π : Fin m → Fin (r.val + 2) := fun j =>
        if h0 : t.1 j = 0 then ⟨0, by omega⟩
        else if h1 : t.1 j < 1 then
          ⟨(Classical.choose (hidx j (lt_of_le_of_ne (t.2.1 j).1 (Ne.symm h0)) h1)).val + 1,
            by have := (Classical.choose (hidx j
              (lt_of_le_of_ne (t.2.1 j).1 (Ne.symm h0)) h1)).isLt; omega⟩
        else ⟨r.val + 1, by omega⟩
      have hπ_mono : Monotone π := by
        intro a b hab
        have htab : t.1 a ≤ t.1 b := t.2.2 hab
        change (π a).val ≤ (π b).val
        by_cases ha0 : t.1 a = 0
        · have hpa : (π a).val = 0 := by simp [π, ha0]
          omega
        · have hap : 0 < t.1 a := lt_of_le_of_ne (t.2.1 a).1 (Ne.symm ha0)
          have hb0 : t.1 b ≠ 0 := by linarith
          by_cases ha1 : t.1 a < 1
          · set ka := Classical.choose (hidx a hap ha1)
            have hka : L.get ka = t.1 a := Classical.choose_spec (hidx a hap ha1)
            have hpa : (π a).val = ka.val + 1 := by simp [π, ha0, ha1, ka]
            by_cases hb1 : t.1 b < 1
            · set kb := Classical.choose (hidx b (by linarith) hb1)
              have hkb : L.get kb = t.1 b := Classical.choose_spec (hidx b (by linarith) hb1)
              have hpb : (π b).val = kb.val + 1 := by simp [π, hb0, hb1, kb]
              have hkle : ka.val ≤ kb.val := by
                by_contra hgt
                linarith [List.pairwise_iff_get.mp hL_lt kb ka (lt_of_not_ge hgt)]
              omega
            · have hpb : (π b).val = r.val + 1 := by simp [π, hb0, hb1]
              have := ka.isLt; omega
          · have hb1 : ¬ t.1 b < 1 := by linarith
            simp [π, ha0, ha1, hb0, hb1]
      have hπ_eq : ∀ (j : Fin m) (k : Fin r.val), (π j).val = k.val + 1 ↔ t.1 j = L.get k := by
        intro j k
        have hk_mem : L.get k ∈ intVals := (hmemL _).mp (List.get_mem L k)
        have hk0 : 0 < L.get k := (Finset.mem_filter.mp hk_mem).2.1
        have hk1 : L.get k < 1 := (Finset.mem_filter.mp hk_mem).2.2
        simp only [π]
        split_ifs with h0 h1
        · exact ⟨False.elim, fun hh => False.elim (hk0.ne (h0.symm.trans hh))⟩
        · set kj := Classical.choose (hidx j (lt_of_le_of_ne (t.2.1 j).1 (Ne.symm h0)) h1)
          have hkj : L.get kj = t.1 j := Classical.choose_spec
            (hidx j (lt_of_le_of_ne (t.2.1 j).1 (Ne.symm h0)) h1)
          change kj.val + 1 = k.val + 1 ↔ t.1 j = L.get k
          refine ⟨fun hh => ?_, fun hh => ?_⟩
          · have hke : kj = k := Fin.ext (by omega)
            rw [← hkj, hke]
          · have hke : kj = k := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · linarith [List.pairwise_iff_get.mp hL_lt kj k hlt]
              · linarith [List.pairwise_iff_get.mp hL_lt k kj hgt]
            rw [hke]
        · exact ⟨fun hh => by dsimp only at hh; have := k.isLt; omega, fun hh => by linarith⟩
      let p : Pat := ⟨r, π⟩
      have hpV : p ∈ validSet := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, hπ_mono, fun k => ?_⟩
        rw [finOrdProd_congr h h _ _ (fun j => hπ_eq j k) (fun _ _ => rfl)]
        by_cases h1 : finOrdProd h (fun j => t.1 j = L.get k) = 1
        · exact ⟨1, φ.map_one.trans h1.symm⟩
        · have hk_mem : L.get k ∈ intVals := (hmemL _).mp (List.get_mem L k)
          have hk0 : 0 < L.get k := (Finset.mem_filter.mp hk_mem).2.1
          have hk1 : L.get k < 1 := (Finset.mem_filter.mp hk_mem).2.2
          have ⟨hc, hl⟩ := (evalRaw_eq_iff h t.1 (evalBG h t)).mp rfl
          obtain ⟨i, hi⟩ := hc (L.get k) hk0 hk1 h1
          have hl' : (evalBG h t).label i = finOrdProd h (fun j => t.1 j = L.get k) :=
            hi ▸ hl i
          rw [← hl']
          have heqY : evalBG h t = mapBGExact hφ x := htx.symm.trans (mapBG_eq_exact hφ x)
          obtain ⟨hd, hlf, _⟩ := bg_eq_fields heqY
          exact ⟨x.label (i.cast hd), (hlf i).symm⟩
      let s : CSimp r.val := ⟨fun k => L.get k,
        fun k =>
          ⟨(Finset.mem_filter.mp ((hmemL _).mp (List.get_mem L k))).2.1.le,
            (Finset.mem_filter.mp ((hmemL _).mp (List.get_mem L k))).2.2.le⟩,
        fun a b hab => by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact (List.pairwise_iff_get.mp hL_lt a b hlt).le⟩
      have hps : mkPull p hπ_mono s = t := by
        ext j
        dsimp only [mkPull, p, s]
        by_cases h0 : t.1 j = 0
        · have hp0 : (π j).val = 0 := by simp [π, h0]
          rw [if_pos hp0, h0]
        · by_cases h1 : t.1 j < 1
          · set kj := Classical.choose (hidx j (lt_of_le_of_ne (t.2.1 j).1 (Ne.symm h0)) h1)
            have hkj : L.get kj = t.1 j := Classical.choose_spec
              (hidx j (lt_of_le_of_ne (t.2.1 j).1 (Ne.symm h0)) h1)
            have hpj : (π j).val = kj.val + 1 := by simp [π, h0, h1, kj]
            have hnz : (π j).val ≠ 0 := by omega
            have hlt : (π j).val - 1 < r.val := by have := kj.isLt; omega
            rw [if_neg hnz, dif_pos hlt]
            have he : (⟨(π j).val - 1, hlt⟩ : Fin r.val) = kj := Fin.ext (by dsimp; omega)
            rw [he, hkj]
          · have ht1 : t.1 j = 1 := le_antisymm (t.2.1 j).2 (le_of_not_gt h1)
            have hpj : (π j).val = r.val + 1 := by simp [π, h0, h1]
            have hnz : (π j).val ≠ 0 := by omega
            have hnl : ¬ (π j).val - 1 < r.val := by omega
            rw [if_neg hnz, dif_neg hnl, ht1]
      refine Set.mem_iUnion.mpr ⟨⟨p, hpV⟩, ?_⟩
      have hmem := hC_mem ⟨p, hpV⟩ s x hxA (by rw [hps, htx])
      rwa [hps] at hmem
    rw [hunion]
    exact isClosed_iUnion_of_finite hC_cl
  refine ⟨?_⟩
  ext U
  rw [isOpen_induced_iff]
  refine ⟨fun hU => ⟨(mapBG φ '' Uᶜ)ᶜ, (hclosed Uᶜ hU.isClosed_compl).isOpen_compl, ?_⟩, ?_⟩
  · rw [Set.preimage_compl, Set.preimage_image_eq Uᶜ (mapBG_injective hφ), compl_compl]
  · rintro ⟨V, hV, rfl⟩
    exact hV.preimage (continuous_mapBG φ)

/-- Conjugation homotopy `id_{BG G} ~ mapBG (MulAut.conj tau)`. -/
private def insLabel {G : Type u} [Group G] (τ : G) {m : ℕ}
    (g : Fin m → G) (j : Fin (m + 1)) (k : Fin (m + 1)) : G :=
  if hk : k.val < j.val then τ * g ⟨k.val, lt_of_lt_of_le hk (Nat.le_of_lt_succ j.isLt)⟩ * τ⁻¹
  else if hke : k.val = j.val then τ
  else g ⟨k.val - 1, by omega⟩

private def insCoord {m : ℕ} (t : Fin m → ℝ) (u : ℝ)
    (j : Fin (m + 1)) (k : Fin (m + 1)) : ℝ :=
  if hk : k.val < j.val then t ⟨k.val, lt_of_lt_of_le hk (Nat.le_of_lt_succ j.isLt)⟩
  else if hke : k.val = j.val then u
  else t ⟨k.val - 1, by omega⟩

private lemma insCoord_mem_cSimp {m : ℕ} {t : Fin m → ℝ} (ht : t ∈ CSimp m)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (j : Fin (m + 1))
    (hlo : ∀ i : Fin m, i.val < j.val → t i ≤ u)
    (hhi : ∀ i : Fin m, j.val ≤ i.val → u ≤ t i) :
    insCoord t u j ∈ CSimp (m + 1) := by
  refine ⟨fun k => ?_, fun a b hab => ?_⟩
  · unfold insCoord
    split_ifs with h1 h2
    · exact ht.1 _
    · exact ⟨hu0, hu1⟩
    · exact ht.1 _
  · have hle : a.val ≤ b.val := hab
    unfold insCoord
    split_ifs with ha1 ha2 hb1 hb2 hb1 hb2 hb1 hb2
    · exact ht.2 (show (⟨a.val, _⟩ : Fin m) ≤ ⟨b.val, _⟩ by exact hle)
    · exact hlo _ ha1
    · exact (hlo _ ha1).trans (hhi _ (by dsimp; omega))
    · omega
    · exact le_rfl
    · exact hhi _ (by dsimp; omega)
    · omega
    · omega
    · exact ht.2 (show (⟨a.val - 1, _⟩ : Fin m) ≤ ⟨b.val - 1, _⟩ by
        change a.val - 1 ≤ b.val - 1; omega)

private lemma finOrdProd_ins_lt {G : Type u} [Group G] (τ : G) :
    ∀ {m : ℕ} (g : Fin m → G) (j : Fin (m + 1)) (Q : Fin m → Prop),
      finOrdProd (insLabel τ g j)
          (fun k : Fin (m + 1) => ∃ hk : k.val < j.val,
            Q ⟨k.val, lt_of_lt_of_le hk (Nat.le_of_lt_succ j.isLt)⟩) =
        τ * finOrdProd g (fun i : Fin m => i.val < j.val ∧ Q i) * τ⁻¹ := by
  intro m
  induction m with
  | zero =>
    intro g j Q
    have hj : j.val = 0 := by omega
    have hf1 : ∀ k : Fin 1,
        ¬ ∃ hk : k.val < j.val, Q ⟨k.val, lt_of_lt_of_le hk (Nat.le_of_lt_succ j.isLt)⟩ :=
      fun k ⟨hk, _⟩ => by omega
    rw [finOrdProd_false _ _ hf1, finOrdProd_false g _ fun i => i.elim0, mul_one, mul_inv_cancel]
  | succ m ih =>
    intro g j Q
    classical
    refine Fin.lastCases ?_ ?_ j
    · rw [finOrdProd]
      have hlast : (Fin.last (m + 1)).val = m + 1 := rfl
      have hnl : ¬ (Fin.last (m + 1)).val < (Fin.last (m + 1)).val := Nat.lt_irrefl _
      have hiff1 : ¬ (∃ hk : (Fin.last (m + 1)).val < (Fin.last (m + 1)).val,
          Q ⟨_, lt_of_lt_of_le hk (Nat.le_of_lt_succ (Fin.last (m + 1)).isLt)⟩) :=
        fun ⟨hk, _⟩ => hnl hk
      rw [if_neg hiff1, mul_one]
      have hconj := finOrdProd_map (MulAut.conj τ).toMonoidHom g Q
      have hmul : ∀ x : G, (MulAut.conj τ).toMonoidHom x = τ * x * τ⁻¹ := fun _ => rfl
      rw [finOrdProd_congr g g _ _ (fun i => ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.isLt, h⟩⟩)
        (fun _ _ => rfl)]
      refine Eq.trans ?_ (hconj.symm.trans (hmul _))
      refine finOrdProd_congr _ _ _ _
        (fun i => ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.isLt, h⟩⟩) (fun i _ => ?_)
      simp [insLabel, i.isLt]
    · intro j'
      rw [finOrdProd]
      have hnl : ¬ (∃ hk : (Fin.last (m + 1)).val < j'.castSucc.val,
          Q ⟨_, lt_of_lt_of_le hk (Nat.le_of_lt_succ j'.castSucc.isLt)⟩) := by
        rintro ⟨hk, _⟩; simp [Fin.last] at hk; omega
      rw [if_neg hnl, mul_one]
      let g' : Fin m → G := fun i => g i.castSucc
      let Q' : Fin m → Prop := fun i => Q i.castSucc
      have hlhs : finOrdProd (fun i : Fin (m + 1) => insLabel τ g j'.castSucc i.castSucc)
          (fun i : Fin (m + 1) => ∃ hk : i.castSucc.val < j'.castSucc.val,
            Q ⟨_, lt_of_lt_of_le hk (Nat.le_of_lt_succ j'.castSucc.isLt)⟩) =
          finOrdProd (insLabel τ g' j')
            (fun i : Fin (m + 1) => ∃ hk : i.val < j'.val,
              Q' ⟨i.val, lt_of_lt_of_le hk (Nat.le_of_lt_succ j'.isLt)⟩) :=
        finOrdProd_congr _ _ _ _ (fun _ => Iff.rfl) (fun i ⟨hk, _⟩ => by
          have hk' : i.val < j'.val := hk
          simp [insLabel, hk', g'])
      rw [hlhs, ih g' j' Q']
      have hrhs : finOrdProd g (fun i : Fin (m + 1) => i.val < j'.castSucc.val ∧ Q i) =
          finOrdProd g' (fun i : Fin m => i.val < j'.val ∧ Q' i) := by
        rw [finOrdProd]
        have hnl2 : ¬ ((Fin.last m).val < j'.castSucc.val ∧ Q (Fin.last m)) := by
          rintro ⟨hk, _⟩; simp [Fin.last] at hk; omega
        rw [if_neg hnl2, mul_one]
        rfl
      rw [hrhs]

private lemma finOrdProd_ins_gt {G : Type u} [Group G] (τ : G) :
    ∀ {m : ℕ} (g : Fin m → G) (j : Fin (m + 1)) (Q : Fin m → Prop),
      finOrdProd (insLabel τ g j)
          (fun k : Fin (m + 1) => ∃ hk : j.val < k.val,
            Q ⟨k.val - 1, by omega⟩) =
        finOrdProd g (fun i : Fin m => j.val ≤ i.val ∧ Q i) := by
  intro m
  induction m with
  | zero =>
    intro g j Q
    rw [finOrdProd_false _ _ (fun k ⟨hk, _⟩ => by omega),
      finOrdProd_false g _ fun i => i.elim0]
  | succ m ih =>
    intro g j Q
    classical
    refine Fin.lastCases ?_ ?_ j
    · rw [finOrdProd_false _ _ (fun k ⟨hk, _⟩ => by simp [Fin.last] at hk; omega),
        finOrdProd_false g _ (fun i ⟨hi, _⟩ => by simp [Fin.last] at hi; omega)]
    · intro j'
      rw [finOrdProd]
      let g' : Fin m → G := fun i => g i.castSucc
      let Q' : Fin m → Prop := fun i => Q i.castSucc
      have hlhs : finOrdProd (fun k : Fin (m + 1) => insLabel τ g j'.castSucc k.castSucc)
          (fun k : Fin (m + 1) => ∃ hk : j'.castSucc.val < k.castSucc.val,
            Q ⟨k.castSucc.val - 1, by omega⟩) =
          finOrdProd (insLabel τ g' j')
            (fun k : Fin (m + 1) => ∃ hk : j'.val < k.val, Q' ⟨k.val - 1, by omega⟩) :=
        finOrdProd_congr _ _ _ _ (fun _ => Iff.rfl) (fun k ⟨hk, _⟩ => by
          have hk' : j'.val < k.val := hk
          have h1 : ¬ k.val < j'.val := by omega
          have h2 : k.val ≠ j'.val := by omega
          simp [insLabel, h1, h2, g'])
      rw [hlhs, ih g' j' Q']
      have hlast_gt : j'.castSucc.val < (Fin.last (m + 1)).val := by
        simp [Fin.last]; omega
      have hlast_ge : j'.castSucc.val ≤ (Fin.last m).val := by
        simp [Fin.last]; exact (Nat.le_of_lt_succ j'.isLt)
      have hlast_lbl : insLabel τ g j'.castSucc (Fin.last (m + 1)) = g (Fin.last m) := by
        have h1 : ¬ (Fin.last (m + 1)).val < j'.castSucc.val := by omega
        have h2 : (Fin.last (m + 1)).val ≠ j'.castSucc.val := by omega
        unfold insLabel
        rw [dif_neg h1, dif_neg h2]
        exact congrArg g (Fin.ext (by simp [Fin.last]))
      have hlast_iff : (∃ hk : j'.castSucc.val < (Fin.last (m + 1)).val,
          Q ⟨(Fin.last (m + 1)).val - 1, by omega⟩) ↔
          (j'.castSucc.val ≤ (Fin.last m).val ∧ Q (Fin.last m)) := by
        have hfm : (⟨(Fin.last (m + 1)).val - 1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext (by simp [Fin.last])
        exact ⟨fun ⟨_, hQ⟩ => ⟨hlast_ge, hfm ▸ hQ⟩,
          fun ⟨_, hQ⟩ => ⟨hlast_gt, hfm.symm ▸ hQ⟩⟩
      symm
      rw [finOrdProd]
      by_cases hQ : j'.castSucc.val ≤ (Fin.last m).val ∧ Q (Fin.last m)
      · rw [if_pos hQ, if_pos (hlast_iff.mpr hQ), hlast_lbl]; rfl
      · rw [if_neg hQ, if_neg (fun hh => hQ (hlast_iff.mp hh))]; rfl

private lemma insLabel_level_prod {G : Type u} [Group G] (τ : G) {m : ℕ}
    (g : Fin m → G) (t : Fin m → ℝ) (u : ℝ) (j : Fin (m + 1))
    (hlo : ∀ i : Fin m, i.val < j.val → t i ≤ u)
    (hhi : ∀ i : Fin m, j.val ≤ i.val → u ≤ t i) (r : ℝ) :
    finOrdProd (insLabel τ g j) (fun k => insCoord t u j k = r) =
      if r < u then τ * finOrdProd g (fun i => t i = r) * τ⁻¹
      else if r = u then τ * finOrdProd g (fun i => t i = u)
      else finOrdProd g (fun i => t i = r) := by
  let Plt : Fin (m + 1) → Prop := fun k =>
    ∃ hk : k.val < j.val, t ⟨k.val, lt_of_lt_of_le hk (Nat.le_of_lt_succ j.isLt)⟩ = r
  let Peq : Fin (m + 1) → Prop := fun k => k.val = j.val ∧ u = r
  let Pgt : Fin (m + 1) → Prop := fun k =>
    ∃ hk : j.val < k.val, t ⟨k.val - 1, by omega⟩ = r
  have hiff : ∀ k : Fin (m + 1), insCoord t u j k = r ↔ (Plt k ∨ Peq k) ∨ Pgt k := by
    intro k; unfold insCoord
    by_cases h1 : k.val < j.val
    · rw [dif_pos h1]
      exact ⟨fun h => Or.inl (Or.inl ⟨h1, h⟩), fun h => by
        rcases h with (⟨_, h⟩ | ⟨he, _⟩) | ⟨hg, _⟩
        · exact h
        · omega
        · omega⟩
    · by_cases h2 : k.val = j.val
      · rw [dif_neg h1, dif_pos h2]
        exact ⟨fun h => Or.inl (Or.inr ⟨h2, h⟩), fun h => by
          rcases h with (⟨hl, _⟩ | ⟨_, h⟩) | ⟨hg, _⟩
          · omega
          · exact h
          · omega⟩
      · have h3 : j.val < k.val := by omega
        rw [dif_neg h1, dif_neg h2]
        exact ⟨fun h => Or.inr ⟨h3, h⟩, fun h => by
          rcases h with (⟨hl, _⟩ | ⟨he, _⟩) | ⟨_, h⟩
          · omega
          · omega
          · exact h⟩
  rw [finOrdProd_congr _ _ _ _ hiff (fun _ _ => rfl),
    finOrdProd_split _ (fun k => Plt k ∨ Peq k) Pgt
      (fun k ⟨h1, ⟨hg, _⟩⟩ => by rcases h1 with ⟨hl, _⟩ | ⟨he, _⟩ <;> omega)
      (fun a b h1 ⟨hg, _⟩ => by
        change a.val < b.val; rcases h1 with ⟨hl, _⟩ | ⟨he, _⟩ <;> omega),
    finOrdProd_split _ Plt Peq
      (fun k ⟨⟨hl, _⟩, ⟨he, _⟩⟩ => by omega)
      (fun a b ⟨hl, _⟩ ⟨he, _⟩ => by change a.val < b.val; omega),
    finOrdProd_ins_lt τ g j (fun i => t i = r),
    finOrdProd_ins_gt τ g j (fun i => t i = r)]
  have heqP : finOrdProd (insLabel τ g j) Peq = if r = u then τ else 1 := by
    by_cases hru : r = u
    · rw [if_pos hru, finOrdProd_unique (insLabel τ g j) Peq j ⟨rfl, hru.symm⟩
        (fun k hk => Fin.ext hk.1)]
      simp [insLabel]
    · rw [if_neg hru]
      exact finOrdProd_false _ _ fun k hk => hru hk.2.symm
  rw [heqP]
  by_cases hlt : r < u
  · have hne : r ≠ u := hlt.ne
    rw [if_pos hlt, if_neg hne, mul_one,
      finOrdProd_false g (fun i => j.val ≤ i.val ∧ t i = r)
        (fun i ⟨hi, hti⟩ => by linarith [hhi i hi]),
      mul_one]
    refine congrArg (fun z => τ * z * τ⁻¹)
      (finOrdProd_congr g g _ _ (fun i => ⟨And.right, fun hti => ⟨?_, hti⟩⟩) (fun _ _ => rfl))
    by_contra hge
    linarith [hhi i (le_of_not_gt hge)]
  · rw [if_neg hlt]
    by_cases hru : r = u
    · subst hru
      rw [if_pos rfl, mul_assoc (τ * _) τ⁻¹ τ, inv_mul_cancel, mul_one, mul_assoc,
        ← finOrdProd_split g (fun i => i.val < j.val ∧ t i = r)
          (fun i => j.val ≤ i.val ∧ t i = r)
          (fun i ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => by omega)
          (fun a b ⟨h1, _⟩ ⟨h2, _⟩ => by change a.val < b.val; omega)]
      rw [if_pos rfl]
      refine congrArg (τ * ·) (finOrdProd_congr g g _ _ (fun i => ?_) (fun _ _ => rfl))
      exact ⟨fun h => h.elim And.right And.right, fun h =>
        if hij : i.val < j.val then Or.inl ⟨hij, h⟩ else Or.inr ⟨le_of_not_gt hij, h⟩⟩
    · have hgt : u < r := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hru)
      rw [if_neg hru, if_neg hru, mul_one,
        finOrdProd_false g (fun i => i.val < j.val ∧ t i = r)
          (fun i ⟨hi, hti⟩ => by linarith [hlo i hi]),
        mul_one, mul_inv_cancel, one_mul]
      refine finOrdProd_congr g g _ _ (fun i => ⟨And.right, fun hti => ⟨?_, hti⟩⟩) (fun _ _ => rfl)
      by_contra hlt2
      linarith [hlo i (lt_of_not_ge hlt2)]

private noncomputable def cutIdx {m : ℕ} (t : Fin m → ℝ) (u : ℝ) : Fin (m + 1) := by
  classical
  exact ⟨(Finset.univ.filter (fun i : Fin m => t i ≤ u)).card,
    Nat.lt_succ_of_le (by
      have hc := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => t i ≤ u)
      rwa [Finset.card_fin] at hc)⟩

private lemma cutIdx_spec {m : ℕ} {t : Fin m → ℝ} (ht : Monotone t) (u : ℝ) :
    (∀ i : Fin m, i.val < (cutIdx t u).val → t i ≤ u) ∧
      (∀ i : Fin m, (cutIdx t u).val ≤ i.val → u ≤ t i) := by
  classical
  let S := Finset.univ.filter (fun i : Fin m => t i ≤ u)
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_contra hgt
    have hsub : S ⊆ Finset.univ.filter (fun k : Fin m => k.val < i.val) := by
      intro k hk
      have hku : t k ≤ u := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
      by_contra hge
      have hik : t i ≤ t k := ht (le_of_not_gt hge)
      linarith
    have hcard1 : S.card ≤ (Finset.univ.filter (fun k : Fin m => k.val < i.val)).card :=
      Finset.card_le_card hsub
    have hcard2 : (Finset.univ.filter (fun k : Fin m => k.val < i.val)).card = i.val := by
      have hbij : Finset.univ.filter (fun k : Fin m => k.val < i.val) =
          (Finset.range i.val).attach.image
            (fun a => (⟨a.1, lt_trans (Finset.mem_range.mp a.2) i.isLt⟩ : Fin m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach]
        exact ⟨fun hk => ⟨⟨k.val, Finset.mem_range.mpr hk⟩, Fin.ext rfl⟩,
          fun ⟨a, ha⟩ => by rw [← ha]; exact Finset.mem_range.mp a.2⟩
      rw [hbij, Finset.card_image_of_injective _
        (fun a b h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach, Finset.card_range]
    change i.val < S.card at hi
    omega
  · by_contra hlt
    have hsub : Finset.univ.filter (fun k : Fin m => k.val ≤ i.val) ⊆ S := by
      intro k hk
      have hki : k ≤ i := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (ht hki).trans (le_of_not_ge hlt)⟩
    have hcard1 := Finset.card_le_card hsub
    have hcard2 : (Finset.univ.filter (fun k : Fin m => k.val ≤ i.val)).card = i.val + 1 := by
      have hbij : Finset.univ.filter (fun k : Fin m => k.val ≤ i.val) =
          (Finset.range (i.val + 1)).attach.image
            (fun a => (⟨a.1, lt_of_lt_of_le (Finset.mem_range.mp a.2) i.isLt⟩ : Fin m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach]
        exact ⟨fun hk => ⟨⟨k.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩, Fin.ext rfl⟩,
          fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp a.2)⟩
      rw [hbij, Finset.card_image_of_injective _
        (fun a b h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach, Finset.card_range]
    change S.card ≤ i.val at hi
    omega

private noncomputable def conjStep {G : Type u} [Group G]
    (τ : G) (u : unitInterval) (x : BG G) : BG G :=
  evalRaw (insLabel τ x.label (cutIdx x.coord u.1))
    (insCoord x.coord u.1 (cutIdx x.coord u.1))

private lemma conjStep_evalBG {G : Type u} [Group G] (τ : G) (u : unitInterval)
    {m : ℕ} (g : Fin m → G) (t : CSimp m) (j : Fin (m + 1))
    (hlo : ∀ i : Fin m, i.val < j.val → t.1 i ≤ u.1)
    (hhi : ∀ i : Fin m, j.val ≤ i.val → u.1 ≤ t.1 i) :
    conjStep τ u (evalBG g t) =
      evalRaw (insLabel τ g j) (insCoord t.1 u.1 j) := by
  let x := evalBG g t
  have ⟨hxlo, hxhi⟩ := cutIdx_spec x.coord_strictMono.monotone u.1
  have hprod : ∀ r : ℝ, 0 < r → r < 1 →
      finOrdProd (insLabel τ x.label (cutIdx x.coord u.1))
        (fun k => insCoord x.coord u.1 (cutIdx x.coord u.1) k = r) =
      finOrdProd (insLabel τ g j) (fun k => insCoord t.1 u.1 j k = r) := by
    intro r hr0 hr1
    rw [insLabel_level_prod τ x.label x.coord u.1 _ hxlo hxhi r,
      insLabel_level_prod τ g t.1 u.1 j hlo hhi r]
    have hxr : ∀ s : ℝ, 0 < s → s < 1 →
        finOrdProd x.label (fun i => x.coord i = s) = finOrdProd g (fun i => t.1 i = s) := by
      intro s hs0 hs1
      have h1 := mapBG_level_prod (MonoidHom.id G) g t hs0 hs1
      exact h1
    split_ifs with h1 h2
    · rw [hxr r hr0 hr1]
    · rw [← h2, hxr r hr0 hr1]
    · rw [hxr r hr0 hr1]
  refine (evalRaw_eq_iff _ _ (evalRaw (insLabel τ g j) (insCoord t.1 u.1 j))).mpr ?_
  have ⟨hc, hl⟩ := (evalRaw_eq_iff (insLabel τ g j) (insCoord t.1 u.1 j)
    (evalRaw (insLabel τ g j) (insCoord t.1 u.1 j))).mp rfl
  exact ⟨fun r hr0 hr1 hne => hc r hr0 hr1 (by rwa [← hprod r hr0 hr1]),
    fun i => (hprod _ ((evalRaw _ _).coord_pos i) ((evalRaw _ _).coord_lt_one i)).trans (hl i)⟩

private noncomputable def bgSigmaProj (G : Type u) [Group G] :
    (Σ (m : ℕ) (_ : Fin m → G), CSimp m) → BG G :=
  fun s => evalBG s.2.1 s.2.2

private lemma isQuotientMap_bgSigmaProj (G : Type u) [Group G] :
    Topology.IsQuotientMap (bgSigmaProj G) := by
  refine ⟨⟨?_⟩, fun x => ⟨⟨x.dim, x.label, ⟨x.coord,
    fun i => ⟨(x.coord_pos i).le, (x.coord_lt_one i).le⟩, x.coord_strictMono.monotone⟩⟩,
    evalRaw_self x⟩⟩
  ext U
  rw [isOpen_bg_iff, isOpen_coinduced, isOpen_sigma_iff]
  exact ⟨fun h m => isOpen_sigma_iff.mpr fun g => h m g,
    fun h m g => isOpen_sigma_iff.mp (h m) g⟩

private lemma continuous_conjStep_cell {G : Type u} [Group G] (τ : G)
    (m : ℕ) (g : Fin m → G) :
    Continuous (fun ut : unitInterval × CSimp m => conjStep τ ut.1 (evalBG g ut.2)) := by
      rw [continuous_iff_isClosed]
      intro F hF
      let R : Fin (m + 1) → Set (unitInterval × CSimp m) := fun j =>
        {ut | (∀ i : Fin m, i.val < j.val → ut.2.1 i ≤ ut.1.1) ∧
          (∀ i : Fin m, j.val ≤ i.val → ut.1.1 ≤ ut.2.1 i)}
      have hRcl : ∀ j : Fin (m + 1), IsClosed (R j) := fun j => by
        have h1 : IsClosed {ut : unitInterval × CSimp m |
            ∀ i : Fin m, i.val < j.val → ut.2.1 i ≤ ut.1.1} := by
          have : {ut : unitInterval × CSimp m |
              ∀ i : Fin m, i.val < j.val → ut.2.1 i ≤ ut.1.1} =
              ⋂ (i : Fin m) (_ : i.val < j.val), {ut | ut.2.1 i ≤ ut.1.1} := by ext; simp
          rw [this]
          exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le
            ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
            (continuous_subtype_val.comp continuous_fst)
        have h2 : IsClosed {ut : unitInterval × CSimp m |
            ∀ i : Fin m, j.val ≤ i.val → ut.1.1 ≤ ut.2.1 i} := by
          have : {ut : unitInterval × CSimp m |
              ∀ i : Fin m, j.val ≤ i.val → ut.1.1 ≤ ut.2.1 i} =
              ⋂ (i : Fin m) (_ : j.val ≤ i.val), {ut | ut.1.1 ≤ ut.2.1 i} := by ext; simp
          rw [this]
          exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le
            (continuous_subtype_val.comp continuous_fst)
            ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
        exact h1.inter h2
      let phi : ∀ j : Fin (m + 1), unitInterval × CSimp m → Fin (m + 1) → ℝ :=
        fun j ut => insCoord ut.2.1 ut.1.1 j
      have hphi : ∀ j : Fin (m + 1), Continuous (phi j) := fun j =>
        continuous_pi fun k => by
          simp only [phi, insCoord]
          split_ifs
          · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
          · exact continuous_subtype_val.comp continuous_fst
          · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
      have hFcell : ∀ j : Fin (m + 1),
          IsClosed (R j ∩ {ut | evalRaw (insLabel τ g j) (phi j ut) ∈ F}) := by
        intro j
        have hcomp : CompactSpace (CSimp (m + 1)) :=
          isCompact_iff_compactSpace.mp (isCompact_cSimp (m + 1))
        let preF : Set (CSimp (m + 1)) := evalBG (insLabel τ g j) ⁻¹' F
        have hpreF : IsClosed preF := (isClosed_bg_iff F).mp hF (m + 1) (insLabel τ g j)
        have himg : IsClosed (Subtype.val '' preF) :=
          (hpreF.isCompact.image continuous_subtype_val).isClosed
        have heq : R j ∩ {ut | evalRaw (insLabel τ g j) (phi j ut) ∈ F} =
            R j ∩ (phi j) ⁻¹' (Subtype.val '' preF) := by
          ext ut
          refine ⟨fun ⟨hR, hm⟩ => ⟨hR, ⟨phi j ut,
            insCoord_mem_cSimp ut.2.2 ut.1.2.1 ut.1.2.2 j hR.1 hR.2⟩, hm, rfl⟩, ?_⟩
          rintro ⟨hR, s, hs, hsu⟩
          refine ⟨hR, ?_⟩
          change evalRaw (insLabel τ g j) (phi j ut) ∈ F
          rw [← hsu]; exact hs
        rw [heq]
        exact (hRcl j).inter (himg.preimage (hphi j))
      have hpre : (fun ut : unitInterval × CSimp m => conjStep τ ut.1 (evalBG g ut.2)) ⁻¹' F =
          ⋃ j : Fin (m + 1), (R j ∩ {ut | evalRaw (insLabel τ g j) (phi j ut) ∈ F}) := by
        ext ut
        refine ⟨fun hmem => ?_, fun hmem => ?_⟩
        · let j := cutIdx ut.2.1 ut.1.1
          have hj : ut ∈ R j := cutIdx_spec ut.2.2.2 ut.1.1
          refine Set.mem_iUnion.mpr ⟨j, hj, ?_⟩
          change evalRaw (insLabel τ g j) (insCoord ut.2.1 ut.1.1 j) ∈ F
          rw [← conjStep_evalBG τ ut.1 g ut.2 j hj.1 hj.2]
          exact hmem
        · obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion.mp hmem
          change conjStep τ ut.1 (evalBG g ut.2) ∈ F
          rw [conjStep_evalBG τ ut.1 g ut.2 j hj.1 hj.2]
          exact hmem
      rw [hpre]
      exact isClosed_iUnion_of_finite hFcell

private lemma continuous_prod_sigma_right {α ι γ : Type*} {β : ι → Type*}
    [TopologicalSpace α] [∀ i, TopologicalSpace (β i)] [TopologicalSpace γ]
    {F : α × (Σ i, β i) → γ}
    (hF : ∀ i : ι, Continuous (fun p : α × β i => F (p.1, ⟨i, p.2⟩))) :
    Continuous F := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_prod_iff]
  rintro a ⟨i, b⟩ hab
  obtain ⟨V₁, V₂, hV₁, hV₂, ha, hb, hsub⟩ :=
    isOpen_prod_iff.mp (hU.preimage (hF i)) a b hab
  refine ⟨V₁, Sigma.mk i '' V₂, hV₁, isOpenMap_sigmaMk V₂ hV₂, ha, ⟨b, hb, rfl⟩, ?_⟩
  rintro ⟨a', _⟩ ⟨ha', b', hb', rfl⟩
  exact @hsub (a', b') ⟨ha', hb'⟩

private lemma continuous_conjStep {G : Type u} [Group G] (τ : G) :
    Continuous (fun ux : unitInterval × BG G => conjStep τ ux.1 ux.2) :=
  (isQuotientMap_bgSigmaProj G).continuous_lift_prod_right
    (continuous_prod_sigma_right fun m =>
      continuous_prod_sigma_right fun g => continuous_conjStep_cell τ m g)

private noncomputable def conjHomotopy {G : Type u} [Group G] (τ : G) :
    ContinuousMap.Homotopy (ContinuousMap.id (BG G))
      ⟨mapBG (MulAut.conj τ).toMonoidHom, continuous_mapBG _⟩ where
  toFun ux := conjStep τ ux.1 ux.2
  continuous_toFun := continuous_conjStep τ
  map_zero_left x := by
    change conjStep τ 0 x = x
    have hspec := cutIdx_spec x.coord_strictMono.monotone (0 : ℝ)
    have hev := (evalRaw_eq_iff x.label x.coord x).mp (evalRaw_self x)
    have hpr : ∀ r : ℝ, 0 < r →
        finOrdProd (insLabel τ x.label (cutIdx x.coord (0 : ℝ)))
          (fun k => insCoord x.coord (0 : ℝ) (cutIdx x.coord (0 : ℝ)) k = r) =
        finOrdProd x.label (fun i => x.coord i = r) := fun r hr0 => by
      rw [insLabel_level_prod τ x.label x.coord (0 : ℝ) _ hspec.1 hspec.2 r,
        if_neg (not_lt.mpr hr0.le), if_neg hr0.ne']
    exact (evalRaw_eq_iff (insLabel τ x.label (cutIdx x.coord (0 : ℝ)))
      (insCoord x.coord (0 : ℝ) (cutIdx x.coord (0 : ℝ))) x).mpr
      ⟨fun r hr0 hr1 hne => hev.1 r hr0 hr1 (by rwa [← hpr r hr0]),
        fun i => (hpr _ (x.coord_pos i)).trans (hev.2 i)⟩
  map_one_left x := by
    change conjStep τ 1 x = mapBG (MulAut.conj τ).toMonoidHom x
    let φ : G →* G := (MulAut.conj τ).toMonoidHom
    let y : BG G := evalRaw (φ ∘ x.label) x.coord
    have hspec := cutIdx_spec x.coord_strictMono.monotone (1 : ℝ)
    have hev := (evalRaw_eq_iff (φ ∘ x.label) x.coord y).mp rfl
    have hpr : ∀ r : ℝ, r < 1 →
        finOrdProd (insLabel τ x.label (cutIdx x.coord (1 : ℝ)))
          (fun k => insCoord x.coord (1 : ℝ) (cutIdx x.coord (1 : ℝ)) k = r) =
        finOrdProd (φ ∘ x.label) (fun i => x.coord i = r) := fun r hr1 => by
      rw [insLabel_level_prod τ x.label x.coord (1 : ℝ) _ hspec.1 hspec.2 r, if_pos hr1,
        ← finOrdProd_map φ x.label]
      rfl
    exact (evalRaw_eq_iff (insLabel τ x.label (cutIdx x.coord (1 : ℝ)))
      (insCoord x.coord (1 : ℝ) (cutIdx x.coord (1 : ℝ))) y).mpr
      ⟨fun r hr0 hr1 hne => hev.1 r hr0 hr1 (by rwa [← hpr r hr1]),
        fun i => (hpr _ (y.coord_lt_one i)).trans (hev.2 i)⟩

/-! ### Part 3D: Majority-measure universal covering `EG G -> BG G` and `pi_1` surjection -/

private structure Disc (G : Type u) : Type u where
  val : G

private instance discTop (G : Type u) : TopologicalSpace (Disc G) := ⊥

private instance discDiscrete (G : Type u) : DiscreteTopology (Disc G) := ⟨rfl⟩

private def EG (G : Type u) [Group G] : Type u := G × BG G

private def egProj {G : Type u} [Group G] (e : EG G) : BG G := e.2

private lemma rawOcc_mul_left {G : Type u} [Group G] {m : ℕ}
    (k g₀ : G) (g : Fin m → G) (t : Fin m → ℝ) (a b : ℝ) (h : G) :
    rawOcc (k * g₀) g t a b (k * h) = rawOcc g₀ g t a b h := by
  classical
  simp only [rawOcc, mul_assoc, mul_right_inj]

private lemma rawOcc_majority_unique {G : Type u} [Group G] {m : ℕ}
    (g₀ : G) (g : Fin m → G) {t : Fin m → ℝ} (ht : t ∈ CSimp m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) {h₁ h₂ : G}
    (h1 : (b - a) / 2 < rawOcc g₀ g t a b h₁)
    (h2 : (b - a) / 2 < rawOcc g₀ g t a b h₂) : h₁ = h₂ := by
  classical
  by_contra hne
  have hsum : rawOcc g₀ g t a b h₁ + rawOcc g₀ g t a b h₂ ≤ b - a := by
    rw [← segOverlap_sum_eq ht ha hb hab.le]
    simp only [rawOcc, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have hnn : 0 ≤ segOverlap t a b p := le_max_left _ _
    by_cases hp1 : g₀ * prefProd g p = h₁
    · have hp2 : g₀ * prefProd g p ≠ h₂ := fun hh => hne (hp1.symm.trans hh)
      rw [if_pos hp1, if_neg hp2, add_zero]
    · rw [if_neg hp1, zero_add]
      split_ifs <;> linarith
  linarith

private lemma bg_coord_mem_cSimp {G : Type u} [Group G] (x : BG G) :
    x.coord ∈ CSimp x.dim :=
  ⟨fun i => ⟨(x.coord_pos i).le, (x.coord_lt_one i).le⟩, x.coord_strictMono.monotone⟩

private structure Win : Type where
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hb : b ≤ 1
  hab : a < b

private noncomputable def egOcc {G : Type u} [Group G] (w : Win) (e : EG G) (h : G) : ℝ :=
  rawOcc e.1 e.2.label e.2.coord w.a w.b h

private def majBase (G : Type u) [Group G] (w : Win) : Set (BG G) :=
  {x | ∃ h : G, (w.b - w.a) / 2 < egOcc w (1, x) h}

private lemma continuous_rawOcc {G : Type u} [Group G] {m : ℕ}
    (g₀ : G) (g : Fin m → G) (w : Win) (h : G) :
    Continuous (fun t : CSimp m => rawOcc g₀ g t.1 w.a w.b h) := by
  classical
  refine continuous_finsetSum _ fun p _ => ?_
  split_ifs
  · exact (continuous_segOverlap m w.a w.b p).comp continuous_subtype_val
  · exact continuous_const

private lemma isOpen_majBase (G : Type u) [Group G] (w : Win) :
    IsOpen (majBase G w) := by
  rw [isOpen_bg_iff]
  intro m g
  have hpre : evalBG g ⁻¹' majBase G w =
      ⋃ h : G, {t : CSimp m | (w.b - w.a) / 2 < rawOcc 1 g t.1 w.a w.b h} := by
    ext t
    simp only [Set.mem_preimage, majBase, Set.mem_ofPred_eq, Set.mem_iUnion, egOcc]
    let g₀ := finOrdProd g (fun j => t.1 j = 0)
    have hinv : ∀ k : G,
        rawOcc g₀ (evalBG g t).label (evalBG g t).coord w.a w.b k =
          rawOcc 1 g t.1 w.a w.b k := by
      intro k
      have hr := rawOcc_evalRaw 1 g t.2 w.ha w.hb w.hab.le k
      rw [one_mul] at hr; exact hr
    refine ⟨fun ⟨h, hh⟩ => ⟨g₀ * h, ?_⟩, fun ⟨k, hk⟩ => ⟨g₀⁻¹ * k, ?_⟩⟩
    · rw [← hinv]
      have hm := rawOcc_mul_left g₀ 1 (evalBG g t).label (evalBG g t).coord w.a w.b h
      rw [mul_one] at hm; rwa [hm]
    · rw [← hinv] at hk
      have hm := rawOcc_mul_left g₀⁻¹ g₀ (evalBG g t).label (evalBG g t).coord w.a w.b k
      rw [inv_mul_cancel] at hm; rwa [hm]
  rw [hpre]
  exact isOpen_iUnion fun h => isOpen_lt continuous_const (continuous_rawOcc 1 g w h)

private lemma exists_majBase {G : Type u} [Group G] (x : BG G) :
    ∃ w : Win, x ∈ majBase G w := by
  classical
  by_cases hd : 0 < x.dim
  · let w : Win := ⟨0, x.coord ⟨0, hd⟩, le_rfl, (x.coord_lt_one _).le, x.coord_pos _⟩
    refine ⟨w, 1, ?_⟩
    have h0 : segOverlap x.coord w.a w.b 0 = x.coord ⟨0, hd⟩ := by
      simp [segOverlap, segLeft, segRight, hd, w, (x.coord_pos ⟨0, hd⟩).le]
    have hp0 : (1 : G) * prefProd x.label 0 = 1 := by
      rw [one_mul]; exact finOrdProd_false x.label _ fun i hi => by simp at hi
    have hle : segOverlap x.coord w.a w.b 0 ≤ egOcc w (1, x) 1 := by
      have hterm : (if (1 : G) * prefProd x.label 0 = 1
          then segOverlap x.coord w.a w.b 0 else 0) ≤ egOcc w (1, x) 1 :=
        Finset.single_le_sum (f := fun p : Fin (x.dim + 1) =>
          if (1 : G) * prefProd x.label p = 1 then segOverlap x.coord w.a w.b p else 0)
          (fun p _ => by split_ifs; exact le_max_left _ _; exact le_rfl)
          (Finset.mem_univ 0)
      rwa [if_pos hp0] at hterm
    have hpos : 0 < x.coord ⟨0, hd⟩ := x.coord_pos ⟨0, hd⟩
    simp only [w] at hle ⊢
    linarith
  · have hd0 : x.dim = 0 := by omega
    let w : Win := ⟨0, 1, le_rfl, le_rfl, zero_lt_one⟩
    refine ⟨w, 1, ?_⟩
    have h0 : segOverlap x.coord 0 1 0 = 1 := by
      simp [segOverlap, segLeft, segRight, hd0]
    have hp0 : (1 : G) * prefProd x.label 0 = 1 := by
      rw [one_mul]; exact finOrdProd_false x.label _ fun i hi => by simp at hi
    have hle : (1 : ℝ) ≤ egOcc w (1, x) 1 := by
      have hterm := Finset.single_le_sum (f := fun p : Fin (x.dim + 1) =>
          if (1 : G) * prefProd x.label p = 1 then segOverlap x.coord 0 1 p else 0)
          (fun p _ => by split_ifs; exact le_max_left _ _; exact le_rfl)
          (Finset.mem_univ 0)
      rw [if_pos hp0, h0] at hterm
      exact hterm
    simp only [w]
    linarith

private noncomputable def majSec {G : Type u} [Group G]
    (w : Win) (x : BG G) (hx : x ∈ majBase G w) : G :=
  Classical.choose hx

private lemma majSec_spec {G : Type u} [Group G]
    (w : Win) (x : BG G) (hx : x ∈ majBase G w) :
    (w.b - w.a) / 2 < egOcc w (1, x) (majSec w x hx) :=
  Classical.choose_spec hx

private lemma majSec_eq {G : Type u} [Group G]
    (w : Win) (x : BG G) (hx : x ∈ majBase G w) {h : G}
    (hh : (w.b - w.a) / 2 < egOcc w (1, x) h) :
    majSec w x hx = h :=
  rawOcc_majority_unique 1 x.label (bg_coord_mem_cSimp x) w.ha w.hb w.hab
    (majSec_spec w x hx) hh

private lemma isOpen_majTrans {G : Type u} [Group G] (w₁ w₂ : Win) (k : G) :
    IsOpen {x : BG G | ∃ (h1 : x ∈ majBase G w₁) (h2 : x ∈ majBase G w₂),
      (majSec w₁ x h1)⁻¹ * majSec w₂ x h2 = k} := by
  rw [isOpen_bg_iff]
  intro m g
  have hpre : evalBG g ⁻¹' {x : BG G | ∃ (h1 : x ∈ majBase G w₁) (h2 : x ∈ majBase G w₂),
      (majSec w₁ x h1)⁻¹ * majSec w₂ x h2 = k} =
      ⋃ h₁ : G, ({t : CSimp m | (w₁.b - w₁.a) / 2 < rawOcc 1 g t.1 w₁.a w₁.b h₁} ∩
        {t : CSimp m | (w₂.b - w₂.a) / 2 < rawOcc 1 g t.1 w₂.a w₂.b (h₁ * k)}) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    let x := evalBG g t
    let g₀ := finOrdProd g (fun j => t.1 j = 0)
    have hocc : ∀ (w : Win) (q : G),
        rawOcc 1 g t.1 w.a w.b q = egOcc w (1, x) (g₀⁻¹ * q) := by
      intro w q
      have h1 := rawOcc_evalRaw 1 g t.2 w.ha w.hb w.hab.le q
      simp only [one_mul] at h1
      rw [← h1]
      have h2 := rawOcc_mul_left g₀⁻¹ g₀ x.label x.coord w.a w.b q
      rw [inv_mul_cancel] at h2
      exact h2.symm
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2, heq⟩
      refine ⟨g₀ * majSec w₁ x h1, ?_, ?_⟩
      · rw [hocc, inv_mul_cancel_left]; exact majSec_spec w₁ x h1
      · have hm2 : majSec w₂ x h2 = majSec w₁ x h1 * k := by rw [← heq, mul_inv_cancel_left]
        rw [hocc, mul_assoc, inv_mul_cancel_left, ← hm2]; exact majSec_spec w₂ x h2
    · rintro ⟨h₁, ho1, ho2⟩
      rw [hocc] at ho1 ho2
      have h1 : x ∈ majBase G w₁ := ⟨g₀⁻¹ * h₁, ho1⟩
      have h2 : x ∈ majBase G w₂ := ⟨g₀⁻¹ * (h₁ * k), ho2⟩
      refine ⟨h1, h2, ?_⟩
      rw [majSec_eq w₁ x h1 ho1, majSec_eq w₂ x h2 ho2]
      group
  rw [hpre]
  exact isOpen_iUnion fun h₁ =>
    (isOpen_lt continuous_const (continuous_rawOcc 1 g w₁ h₁)).inter
      (isOpen_lt continuous_const (continuous_rawOcc 1 g w₂ (h₁ * k)))

private noncomputable instance egTop (G : Type u) [Group G] : TopologicalSpace (EG G) where
  IsOpen W := ∀ (w : Win) (h : G),
    IsOpen {x : BG G | ∃ hx : x ∈ majBase G w, (h * (majSec w x hx)⁻¹, x) ∈ W}
  isOpen_univ w h := by
    have heq : {x : BG G | ∃ hx : x ∈ majBase G w,
        (h * (majSec w x hx)⁻¹, x) ∈ (Set.univ : Set (EG G))} = majBase G w := by
      ext x; exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, trivial⟩⟩
    rw [heq]; exact isOpen_majBase G w
  isOpen_inter W₁ W₂ h1 h2 w h := by
    have : {x : BG G | ∃ hx : x ∈ majBase G w,
        (h * (majSec w x hx)⁻¹, x) ∈ W₁ ∩ W₂} =
        {x : BG G | ∃ hx : x ∈ majBase G w, (h * (majSec w x hx)⁻¹, x) ∈ W₁} ∩
        {x : BG G | ∃ hx : x ∈ majBase G w, (h * (majSec w x hx)⁻¹, x) ∈ W₂} := by
      ext x
      exact ⟨fun ⟨hx, a, b⟩ => ⟨⟨hx, a⟩, ⟨hx, b⟩⟩, fun ⟨⟨hx, a⟩, ⟨_, b⟩⟩ => ⟨hx, a, b⟩⟩
    rw [this]
    exact (h1 w h).inter (h2 w h)
  isOpen_sUnion S hS w h := by
    have : {x : BG G | ∃ hx : x ∈ majBase G w, (h * (majSec w x hx)⁻¹, x) ∈ ⋃₀ S} =
        ⋃ W ∈ S, {x : BG G | ∃ hx : x ∈ majBase G w, (h * (majSec w x hx)⁻¹, x) ∈ W} := by
      ext x
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨hx, W, hW, hm⟩ => ⟨W, hW, hx, hm⟩,
        fun ⟨W, hW, hx, hm⟩ => ⟨hx, W, hW, hm⟩⟩
    rw [this]
    exact isOpen_biUnion fun W hW => hS W hW w h

private lemma isOpen_egProj_preimage {G : Type u} [Group G] {U : Set (BG G)} (hU : IsOpen U) :
    IsOpen (egProj ⁻¹' U) := by
  intro w h
  have : {x : BG G | ∃ _ : x ∈ majBase G w, x ∈ U} = majBase G w ∩ U := by
    ext x; exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩
  exact this ▸ (isOpen_majBase G w).inter hU

private noncomputable def egTriv (G : Type u) [Group G] (w : Win) :
    (egProj ⁻¹' majBase G w) ≃ₜ majBase G w × Disc G where
  toFun e := (⟨e.1.2, e.2⟩, ⟨e.1.1 * majSec w e.1.2 e.2⟩)
  invFun xh := ⟨(xh.2.val * (majSec w xh.1.1 xh.1.2)⁻¹, xh.1.1), xh.1.2⟩
  left_inv e := Subtype.ext (Prod.ext (by simp) rfl)
  right_inv xh := by
    rcases xh with ⟨x, ⟨v⟩⟩
    exact Prod.ext rfl (congrArg Disc.mk (inv_mul_cancel_right v (majSec w x.1 x.2)))
  continuous_toFun := by
    refine Continuous.prodMk
      (Continuous.subtype_mk ((show Continuous (egProj (G := G)) from
        continuous_def.mpr fun _ hU => isOpen_egProj_preimage hU).comp continuous_subtype_val) _)
      ?_
    rw [continuous_def]
    intro S _
    have hslice : ∀ h : G, IsOpen {e : EG G | ∃ hx : e.2 ∈ majBase G w,
        e.1 * majSec w e.2 hx = h} := by
      intro h w' h'
      have heq : {x : BG G | ∃ hx' : x ∈ majBase G w', ∃ hx : x ∈ majBase G w,
          h' * (majSec w' x hx')⁻¹ * majSec w x hx = h} =
          {x : BG G | ∃ (hx' : x ∈ majBase G w') (hx : x ∈ majBase G w),
            (majSec w' x hx')⁻¹ * majSec w x hx = h'⁻¹ * h} := by
        ext x
        refine ⟨fun ⟨hx', hx, hh⟩ => ⟨hx', hx, ?_⟩, fun ⟨hx', hx, hh⟩ => ⟨hx', hx, ?_⟩⟩
        · rw [← hh, mul_assoc, inv_mul_cancel_left]
        · rw [mul_assoc, hh, mul_inv_cancel_left]
      exact heq ▸ isOpen_majTrans w' w (h'⁻¹ * h)
    let W : Set (EG G) := ⋃ d ∈ S,
      {e : EG G | ∃ hx : e.2 ∈ majBase G w, e.1 * majSec w e.2 hx = d.val}
    have hWo : IsOpen W := isOpen_biUnion fun d _ => hslice d.val
    have hpre : (fun e : egProj ⁻¹' majBase G w =>
        (⟨e.1.1 * majSec w e.1.2 e.2⟩ : Disc G)) ⁻¹' S = Subtype.val ⁻¹' W := by
      ext e
      simp only [Set.mem_preimage, W, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun hs => ⟨⟨e.1.1 * majSec w e.1.2 e.2⟩, hs, e.2, rfl⟩,
        fun ⟨d, hd, _, heq⟩ => by
          have : (⟨e.1.1 * majSec w e.1.2 e.2⟩ : Disc G) = d := by cases d; congr
          rwa [this]⟩
    rw [hpre]
    exact hWo.preimage continuous_subtype_val
  continuous_invFun := by
    rw [continuous_prod_of_discrete_right]
    intro d
    refine Continuous.subtype_mk (continuous_def.mpr fun W hW => ?_) _
    have hpre : (fun x : majBase G w => (d.val * (majSec w x.1 x.2)⁻¹, x.1)) ⁻¹' W =
        Subtype.val ⁻¹' {x : BG G | ∃ hx : x ∈ majBase G w,
          (d.val * (majSec w x hx)⁻¹, x) ∈ W} := by
      ext x
      exact ⟨fun hx => ⟨x.2, hx⟩, fun ⟨_, hx⟩ => hx⟩
    exact hpre.symm ▸ (hW w d.val).preimage continuous_subtype_val

private lemma isCoveringMap_egProj (G : Type u) [Group G] :
    IsCoveringMap (egProj (G := G)) := by
  intro x
  obtain ⟨w, hx⟩ := exists_majBase x
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨inferInstance, majBase G w, hx, isOpen_majBase G w,
      isOpen_egProj_preimage (isOpen_majBase G w), egTriv G w, fun _ => rfl⟩

private noncomputable def mapEG {G H : Type u} [Group G] [Group H]
    (φ : G →* H) (e : EG G) : EG H :=
  (φ e.1, mapBG φ e.2)

private lemma egOcc_le_mapBG {G H : Type u} [Group G] [Group H]
    (φ : G →* H) (w : Win) (x : BG G) (h : G) :
    egOcc w (1, x) h ≤ egOcc w (1, mapBG φ x) (φ h) := by
  classical
  have h1 := rawOcc_evalRaw 1 (φ ∘ x.label) (bg_coord_mem_cSimp x) w.ha w.hb w.hab.le (φ h)
  have hz : finOrdProd (φ ∘ x.label) (fun j => x.coord j = 0) = 1 :=
    finOrdProd_false _ _ fun j hj => (x.coord_pos j).ne' hj
  rw [hz, mul_one] at h1
  refine le_trans (?_ : rawOcc 1 x.label x.coord w.a w.b h ≤
    rawOcc 1 (φ ∘ x.label) x.coord w.a w.b (φ h)) h1.symm.le
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : (1 : G) * prefProd x.label p = h
  · have hφp : (1 : H) * prefProd (φ ∘ x.label) p = φ h := by
      rw [one_mul] at hp ⊢
      unfold prefProd at hp ⊢
      rw [← finOrdProd_map φ x.label, hp]
    rw [if_pos hp, if_pos hφp]
  · rw [if_neg hp]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

private lemma continuous_mapEG {G H : Type u} [Group G] [Group H] (φ : G →* H) :
    Continuous (mapEG φ) := by
  rw [continuous_def]
  intro W hW w h
  have heq : {x : BG G | ∃ hx : x ∈ majBase G w,
      (h * (majSec w x hx)⁻¹, x) ∈ mapEG φ ⁻¹' W} =
      majBase G w ∩ mapBG φ ⁻¹' {y : BG H | ∃ hy : y ∈ majBase H w,
        (φ h * (majSec w y hy)⁻¹, y) ∈ W} := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨hx, hm⟩
      have ho : (w.b - w.a) / 2 < egOcc w (1, mapBG φ x) (φ (majSec w x hx)) :=
        lt_of_lt_of_le (majSec_spec w x hx) (egOcc_le_mapBG φ w x _)
      have hy : mapBG φ x ∈ majBase H w := ⟨_, ho⟩
      have hsec : majSec w (mapBG φ x) hy = φ (majSec w x hx) :=
        majSec_eq w (mapBG φ x) hy ho
      refine ⟨hx, hy, ?_⟩
      rw [hsec, ← map_inv, ← map_mul]
      exact hm
    · rintro ⟨hx, hy, hm⟩
      have ho : (w.b - w.a) / 2 < egOcc w (1, mapBG φ x) (φ (majSec w x hx)) :=
        lt_of_lt_of_le (majSec_spec w x hx) (egOcc_le_mapBG φ w x _)
      have hsec : majSec w (mapBG φ x) hy = φ (majSec w x hx) :=
        majSec_eq w (mapBG φ x) hy ho
      refine ⟨hx, ?_⟩
      change (φ (h * (majSec w x hx)⁻¹), mapBG φ x) ∈ W
      rw [map_mul, map_inv, ← hsec]
      exact hm
  rw [heq]
  exact (isOpen_majBase G w).inter ((hW w (φ h)).preimage (continuous_mapBG φ))

/-- Monodromy map `pi_1(BG G, x_0) -> G` from lifting paths to `(1, x_0)` in `EG G`. -/
private def genLoopPath {X : Type u} [TopologicalSpace X] {x₀ : X}
    (l : GenLoop (Fin 1) X x₀) : C(unitInterval, X) :=
  ⟨fun s => l.1 (fun _ => s), l.1.continuous.comp (continuous_pi fun _ => continuous_id)⟩

private lemma genLoopPath_zero {X : Type u} [TopologicalSpace X] {x₀ : X}
    (l : GenLoop (Fin 1) X x₀) : genLoopPath l 0 = x₀ :=
  l.2 (fun _ => 0) ⟨0, Or.inl rfl⟩

private lemma genLoopPath_homotopicRel {X : Type u} [TopologicalSpace X] {x₀ : X}
    {l₁ l₂ : GenLoop (Fin 1) X x₀} (h : GenLoop.Homotopic l₁ l₂) :
    (genLoopPath l₁).HomotopicRel (genLoopPath l₂) {0, 1} := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toFun := fun ts => H (ts.1, fun _ => ts.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))
    map_zero_left := fun s => H.map_zero_left (fun _ => s)
    map_one_left := fun s => H.map_one_left (fun _ => s)
    prop' := fun t s hs => by
      rcases hs with rfl | hs1
      · exact H.prop' t (fun _ => 0) ⟨0, Or.inl rfl⟩
      · rw [Set.mem_singleton_iff.mp hs1]
        exact H.prop' t (fun _ => 1) ⟨0, Or.inr rfl⟩ }⟩

private noncomputable def pi1Monodromy {G : Type u} [Group G] (x₀ : BG G) :
    HomotopyGroup.Pi 1 (BG G) x₀ → G :=
  Quotient.lift
    (fun l => ((isCoveringMap_egProj G).liftPath (genLoopPath l) (1, x₀)
      (genLoopPath_zero l) 1).1)
    (fun l₁ l₂ h => congrArg Prod.fst
      ((isCoveringMap_egProj G).liftPath_apply_one_eq_of_homotopicRel
        (genLoopPath_homotopicRel h) (1, x₀) (genLoopPath_zero l₁) (genLoopPath_zero l₂)))

private lemma pi1Monodromy_surjective (G : Type u) [Group G] :
    Function.Surjective (pi1Monodromy (baseBG G)) := by
  intro g
  by_cases hg : g = 1
  · subst hg
    refine ⟨Quotient.mk _ GenLoop.const, ?_⟩
    have hl := (isCoveringMap_egProj G).liftPath_const (e := ((1, baseBG G) : EG G)) rfl
    exact congrArg (fun p : C(unitInterval, EG G) => (p 1).1) hl
  · let tmap : C(unitInterval, CSimp 1) :=
      ⟨fun s => ⟨fun _ => 1 - s.1,
        fun _ => ⟨sub_nonneg.mpr s.2.2, sub_le_self 1 s.2.1⟩,
        fun _ _ _ => le_rfl⟩,
        Continuous.subtype_mk
          (continuous_pi fun _ => continuous_const.sub continuous_subtype_val) _⟩
    let loopG : C(unitInterval, BG G) :=
      (⟨evalBG (fun _ : Fin 1 => g), continuous_evalBG _⟩ : C(CSimp 1, BG G)).comp tmap
    have hloop0 : loopG 0 = baseBG G :=
      (evalRaw_eq_iff (fun _ : Fin 1 => g) (fun _ : Fin 1 => 1 - (0 : unitInterval).1)
        (baseBG G)).mpr
        ⟨fun r _ hr1 hne => False.elim (hne (finOrdProd_false _ _ fun _ h => by
          change (1 : ℝ) - 0 = r at h; linarith)),
          fun i => i.elim0⟩
    have hloop1 : loopG 1 = baseBG G :=
      (evalRaw_eq_iff (fun _ : Fin 1 => g) (fun _ : Fin 1 => 1 - (1 : unitInterval).1)
        (baseBG G)).mpr
        ⟨fun r hr0 _ hne => False.elim (hne (finOrdProd_false _ _ fun _ h => by
          change (1 : ℝ) - 1 = r at h; linarith)),
          fun i => i.elim0⟩
    let liftFun : unitInterval → EG G := fun s =>
      if (s : ℝ) < 1 then (1, loopG s) else (g, baseBG G)
    have hproj : egProj ∘ liftFun = loopG := by
      funext s
      show egProj (liftFun s) = loopG s
      by_cases hs : (s : ℝ) < 1
      · have he : liftFun s = (1, loopG s) := if_pos hs
        rw [he]; rfl
      · have he : liftFun s = (g, baseBG G) := if_neg hs
        have hs1 : s = 1 := Subtype.ext (le_antisymm s.2.2 (le_of_not_gt hs))
        rw [he, hs1, hloop1]; rfl
    have hcont : Continuous liftFun := by
      rw [continuous_iff_continuousAt]
      intro s₀
      by_cases hcase : (s₀ : ℝ) < 3 / 4
      · let w₁ : Win := ⟨0, 1 / 4, by norm_num, by norm_num, by norm_num⟩
        have hmaj : ∀ s : unitInterval, (s : ℝ) < 3 / 4 →
            (w₁.b - w₁.a) / 2 < egOcc w₁ (1, loopG s) 1 := by
          intro s hs
          have h1 := rawOcc_evalRaw 1 (fun _ : Fin 1 => g) (tmap s).2
            w₁.ha w₁.hb w₁.hab.le 1
          have hz : finOrdProd (fun _ : Fin 1 => g) (fun _ => (1 : ℝ) - s.1 = 0) = 1 :=
            finOrdProd_false _ _ fun _ hh => by linarith
          have h1' : egOcc w₁ (1, loopG s) 1 =
              rawOcc 1 (fun _ : Fin 1 => g) (fun _ => 1 - s.1) 0 (1 / 4) 1 := by
            have h1a : rawOcc (1 * finOrdProd (fun _ : Fin 1 => g) (fun _ => (1 : ℝ) - s.1 = 0))
                (loopG s).label (loopG s).coord 0 (1 / 4) 1 =
              rawOcc 1 (fun _ : Fin 1 => g) (fun _ => 1 - s.1) 0 (1 / 4) 1 := h1
            rw [hz, mul_one] at h1a; exact h1a
          rw [h1']
          have hov : segOverlap (fun _ : Fin 1 => 1 - s.1) 0 (1 / 4) 0 = 1 / 4 := by
            unfold segOverlap segLeft segRight
            simp only [Fin.val_zero, ↓reduceDIte, Nat.zero_lt_one, max_self, sub_zero]
            rw [min_eq_right (by linarith)]
            norm_num
          have hp0 : (1 : G) * prefProd (fun _ : Fin 1 => g) 0 = 1 := by
            rw [one_mul]; exact finOrdProd_false _ _ fun i hi => by simp at hi
          classical
          have hle := Finset.single_le_sum (f := fun p : Fin 2 =>
            if (1 : G) * prefProd (fun _ : Fin 1 => g) p = 1
            then segOverlap (fun _ : Fin 1 => 1 - s.1) 0 (1 / 4) p else 0)
            (fun p _ => by split_ifs; exact le_max_left _ _; exact le_rfl)
            (Finset.mem_univ 0)
          rw [if_pos hp0, hov] at hle
          have hle' : (1 / 4 : ℝ) ≤ rawOcc 1 (fun _ : Fin 1 => g) (fun _ => 1 - s.1)
              0 (1 / 4) 1 := hle
          have hw1 : (w₁.b - w₁.a) / 2 = 1 / 8 := by dsimp [w₁]; norm_num
          linarith
        let U₁ : Set unitInterval := {s | (s : ℝ) < 3 / 4}
        have hU₁ : IsOpen U₁ := isOpen_lt continuous_subtype_val continuous_const
        let loc : U₁ → EG G := fun s =>
          ((egTriv G w₁).symm (⟨loopG s.1, ⟨1, hmaj s.1 s.2⟩⟩, ⟨1⟩)).1
        have hloc_cont : Continuous loc :=
          continuous_subtype_val.comp ((egTriv G w₁).symm.continuous.comp
            ((Continuous.subtype_mk (loopG.continuous.comp continuous_subtype_val) _).prodMk
              continuous_const))
        have hloc_eq : ∀ s : U₁, loc s = liftFun s.1 := by
          intro s
          have hsec : majSec w₁ (loopG s.1) ⟨1, hmaj s.1 s.2⟩ = 1 :=
            majSec_eq w₁ (loopG s.1) _ (hmaj s.1 s.2)
          have hs1 : (s.1 : ℝ) < 1 := by have := s.2; change (s.1 : ℝ) < 3 / 4 at this; linarith
          have hl1 : loc s = (1 * (majSec w₁ (loopG s.1) ⟨1, hmaj s.1 s.2⟩)⁻¹, loopG s.1) := rfl
          have hl2 : liftFun s.1 = (1, loopG s.1) := if_pos hs1
          rw [hl1, hl2, hsec, inv_one, mul_one]
        refine continuousAt_def.mpr fun W hW => ?_
        obtain ⟨W₀, hW₀sub, hW₀, hs₀W⟩ := mem_nhds_iff.mp hW
        obtain ⟨V, hV, heqV⟩ := isOpen_induced_iff.mp (hW₀.preimage hloc_cont)
        have hs0V : s₀ ∈ U₁ ∩ V := ⟨hcase, by
          have hm : (⟨s₀, hcase⟩ : U₁) ∈ Subtype.val ⁻¹' V := by
            rw [heqV]; show loc ⟨s₀, hcase⟩ ∈ W₀; rw [hloc_eq]; exact hs₀W
          exact hm⟩
        exact Filter.mem_of_superset ((hU₁.inter hV).mem_nhds hs0V) fun s ⟨hsU, hsV⟩ => by
          have hm : (⟨s, hsU⟩ : U₁) ∈ loc ⁻¹' W₀ := heqV ▸ hsV
          show liftFun s ∈ W
          rw [← hloc_eq ⟨s, hsU⟩]
          exact hW₀sub hm
      · have hgt : (1 / 4 : ℝ) < (s₀ : ℝ) := by linarith
        let w₂ : Win := ⟨3 / 4, 1, by norm_num, by norm_num, by norm_num⟩
        let U₂ : Set unitInterval := {s | (1 / 4 : ℝ) < s}
        have hU₂ : IsOpen U₂ := isOpen_lt continuous_const continuous_subtype_val
        have hmem2 : ∀ s : U₂, loopG s.1 ∈ majBase G w₂ := by
          intro s
          have hs : (1 / 4 : ℝ) < s.1.1 := s.2
          have h1 := rawOcc_evalRaw 1 (fun _ : Fin 1 => g) (tmap s.1).2
            w₂.ha w₂.hb w₂.hab.le g
          let g₀ := finOrdProd (fun _ : Fin 1 => g) (fun _ => (1 : ℝ) - s.1.1 = 0)
          have hs_le : 1 - s.1.1 ≤ 3 / 4 := by linarith
          have hov : segOverlap (fun _ : Fin 1 => 1 - s.1.1) (3 / 4) 1 1 = 1 / 4 := by
            have hL : segLeft (fun _ : Fin 1 => 1 - s.1.1) 1 = 1 - s.1.1 := rfl
            have hR : segRight (fun _ : Fin 1 => 1 - s.1.1) 1 = 1 := rfl
            unfold segOverlap; rw [hL, hR, min_self, max_eq_right hs_le]; norm_num
          have hp1 : (1 : G) * prefProd (fun _ : Fin 1 => g) 1 = g := by
            rw [one_mul]
            exact finOrdProd_unique (fun _ : Fin 1 => g) _ 0 (by simp)
              (fun i _ => Subsingleton.elim i 0)
          classical
          have hle := Finset.single_le_sum (f := fun p : Fin 2 =>
            if (1 : G) * prefProd (fun _ : Fin 1 => g) p = g
            then segOverlap (fun _ : Fin 1 => 1 - s.1.1) (3 / 4) 1 p else 0)
            (fun p _ => by split_ifs; exact le_max_left _ _; exact le_rfl)
            (Finset.mem_univ 1)
          rw [if_pos hp1, hov] at hle
          have hraw : (w₂.b - w₂.a) / 2 < egOcc w₂ (1, loopG s.1) (g₀⁻¹ * g) := by
            have hsh := rawOcc_mul_left g₀⁻¹ g₀ (loopG s.1).label (loopG s.1).coord w₂.a w₂.b g
            rw [inv_mul_cancel] at hsh
            have heq2 : egOcc w₂ (1, loopG s.1) (g₀⁻¹ * g) =
                rawOcc 1 (fun _ : Fin 1 => g) (fun _ => 1 - s.1.1) (3 / 4) 1 g := by
              have h1a : rawOcc (1 * g₀) (loopG s.1).label (loopG s.1).coord (3 / 4) 1 g =
                rawOcc 1 (fun _ : Fin 1 => g) (fun _ => 1 - s.1.1) (3 / 4) 1 g := h1
              rw [one_mul] at h1a
              exact hsh.trans h1a
            have hle' : (1 / 4 : ℝ) ≤ rawOcc 1 (fun _ : Fin 1 => g) (fun _ => 1 - s.1.1)
                (3 / 4) 1 g := hle
            have hw2 : (w₂.b - w₂.a) / 2 = 1 / 8 := by dsimp [w₂]; norm_num
            rw [heq2, hw2]; linarith
          exact ⟨g₀⁻¹ * g, hraw⟩
        let loc : U₂ → EG G := fun s =>
          ((egTriv G w₂).symm (⟨loopG s.1, hmem2 s⟩, ⟨g⟩)).1
        have hloc_cont : Continuous loc :=
          continuous_subtype_val.comp ((egTriv G w₂).symm.continuous.comp
            ((Continuous.subtype_mk (loopG.continuous.comp continuous_subtype_val) _).prodMk
              continuous_const))
        have hloc_eq : ∀ s : U₂, loc s = liftFun s.1 := by
          intro s
          have hs : (1 / 4 : ℝ) < s.1.1 := s.2
          have h1 := rawOcc_evalRaw 1 (fun _ : Fin 1 => g) (tmap s.1).2
            w₂.ha w₂.hb w₂.hab.le g
          let g₀ := finOrdProd (fun _ : Fin 1 => g) (fun _ => (1 : ℝ) - s.1.1 = 0)
          have hs_le : 1 - s.1.1 ≤ 3 / 4 := by linarith
          have hov : segOverlap (fun _ : Fin 1 => 1 - s.1.1) (3 / 4) 1 1 = 1 / 4 := by
            have hL : segLeft (fun _ : Fin 1 => 1 - s.1.1) 1 = 1 - s.1.1 := rfl
            have hR : segRight (fun _ : Fin 1 => 1 - s.1.1) 1 = 1 := rfl
            unfold segOverlap; rw [hL, hR, min_self, max_eq_right hs_le]; norm_num
          have hp1 : (1 : G) * prefProd (fun _ : Fin 1 => g) 1 = g := by
            rw [one_mul]
            exact finOrdProd_unique (fun _ : Fin 1 => g) _ 0 (by simp)
              (fun i _ => Subsingleton.elim i 0)
          classical
          have hle := Finset.single_le_sum (f := fun p : Fin 2 =>
            if (1 : G) * prefProd (fun _ : Fin 1 => g) p = g
            then segOverlap (fun _ : Fin 1 => 1 - s.1.1) (3 / 4) 1 p else 0)
            (fun p _ => by split_ifs; exact le_max_left _ _; exact le_rfl)
            (Finset.mem_univ 1)
          rw [if_pos hp1, hov] at hle
          have hraw : (w₂.b - w₂.a) / 2 < egOcc w₂ (1, loopG s.1) (g₀⁻¹ * g) := by
            have hsh := rawOcc_mul_left g₀⁻¹ g₀ (loopG s.1).label (loopG s.1).coord w₂.a w₂.b g
            rw [inv_mul_cancel] at hsh
            have heq2 : egOcc w₂ (1, loopG s.1) (g₀⁻¹ * g) =
                rawOcc 1 (fun _ : Fin 1 => g) (fun _ => 1 - s.1.1) (3 / 4) 1 g := by
              have h1a : rawOcc (1 * g₀) (loopG s.1).label (loopG s.1).coord (3 / 4) 1 g =
                rawOcc 1 (fun _ : Fin 1 => g) (fun _ => 1 - s.1.1) (3 / 4) 1 g := h1
              rw [one_mul] at h1a
              exact hsh.trans h1a
            have hle' : (1 / 4 : ℝ) ≤ rawOcc 1 (fun _ : Fin 1 => g) (fun _ => 1 - s.1.1)
                (3 / 4) 1 g := hle
            have hw2 : (w₂.b - w₂.a) / 2 = 1 / 8 := by dsimp [w₂]; norm_num
            rw [heq2, hw2]; linarith
          have hsec : majSec w₂ (loopG s.1) (hmem2 s) = g₀⁻¹ * g :=
            majSec_eq w₂ (loopG s.1) (hmem2 s) hraw
          have hfst : g * (majSec w₂ (loopG s.1) (hmem2 s))⁻¹ = g₀ := by
            rw [hsec, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
          have hl1 : loc s = (g * (majSec w₂ (loopG s.1) (hmem2 s))⁻¹, loopG s.1) := rfl
          rw [hl1, hfst]
          by_cases hlt1 : (s.1 : ℝ) < 1
          · have hg0 : g₀ = 1 := finOrdProd_false _ _ fun _ hh => by linarith
            have hl2 : liftFun s.1 = (1, loopG s.1) := if_pos hlt1
            rw [hl2, hg0]
          · have hs1 : s.1 = 1 := Subtype.ext (le_antisymm s.1.2.2 (le_of_not_gt hlt1))
            have hg0 : g₀ = g := finOrdProd_unique (fun _ : Fin 1 => g) _ 0
              (by rw [hs1]; norm_num)
              (fun i _ => Subsingleton.elim i 0)
            have hl2 : liftFun s.1 = (g, baseBG G) := if_neg hlt1
            rw [hl2, hg0, hs1, hloop1]
        refine continuousAt_def.mpr fun W hW => ?_
        obtain ⟨W₀, hW₀sub, hW₀, hs₀W⟩ := mem_nhds_iff.mp hW
        obtain ⟨V, hV, heqV⟩ := isOpen_induced_iff.mp (hW₀.preimage hloc_cont)
        have hs0V : s₀ ∈ U₂ ∩ V := ⟨hgt, by
          have hm : (⟨s₀, hgt⟩ : U₂) ∈ Subtype.val ⁻¹' V := by
            rw [heqV]; show loc ⟨s₀, hgt⟩ ∈ W₀; rw [hloc_eq]; exact hs₀W
          exact hm⟩
        exact Filter.mem_of_superset ((hU₂.inter hV).mem_nhds hs0V) fun s ⟨hsU, hsV⟩ => by
          have hm : (⟨s, hsU⟩ : U₂) ∈ loc ⁻¹' W₀ := heqV ▸ hsV
          show liftFun s ∈ W
          rw [← hloc_eq ⟨s, hsU⟩]
          exact hW₀sub hm
    let gl : GenLoop (Fin 1) (BG G) (baseBG G) :=
      ⟨⟨fun c => loopG (c 0), loopG.continuous.comp (continuous_apply 0)⟩,
        fun c hc => by
          obtain ⟨i, hi⟩ := hc
          have hi0 : i = 0 := Subsingleton.elim i 0
          rw [hi0] at hi
          rcases hi with h0 | h1
          · change loopG (c 0) = baseBG G; rw [h0, hloop0]
          · change loopG (c 0) = baseBG G; rw [h1, hloop1]⟩
    refine ⟨Quotient.mk _ gl, ?_⟩
    have hgp : genLoopPath gl = loopG := by ext s; rfl
    have hlift0 : liftFun 0 = (1, baseBG G) := by
      have h0 : liftFun 0 = (1, loopG 0) :=
        if_pos (show ((0 : unitInterval) : ℝ) < 1 by norm_num)
      rw [h0, hloop0]
    have heq_lift : liftFun = (isCoveringMap_egProj G).liftPath (genLoopPath gl)
        (1, baseBG G) (genLoopPath_zero gl) :=
      ((isCoveringMap_egProj G).eq_liftPath_iff (genLoopPath_zero gl)).mpr
        ⟨hcont, hgp.symm ▸ hproj, hlift0⟩
    change ((isCoveringMap_egProj G).liftPath (genLoopPath gl)
      (1, baseBG G) (genLoopPath_zero gl) 1).1 = g
    rw [← heq_lift]
    simp [liftFun]

private lemma pi1Monodromy_natural {G H : Type u} [Group G] [Group H]
    (φ : G →* H) (l : GenLoop (Fin 1) (BG G) (baseBG G)) :
    pi1Monodromy (mapBG φ (baseBG G))
      (Quotient.mk (GenLoop.Homotopic.setoid (Fin 1) (mapBG φ (baseBG G)))
        ⟨(⟨mapBG φ, continuous_mapBG φ⟩ : C(BG G, BG H)).comp l.1,
          fun t ht => congrArg (mapBG φ) (l.2 t ht)⟩) =
      φ (pi1Monodromy (baseBG G) (Quotient.mk _ l)) := by
  let Γ := (isCoveringMap_egProj G).liftPath (genLoopPath l) (1, baseBG G) (genLoopPath_zero l)
  let mEG : C(EG G, EG H) := ⟨mapEG φ, continuous_mapEG φ⟩
  let Γ' : C(unitInterval, EG H) := mEG.comp Γ
  let fl : GenLoop (Fin 1) (BG H) (mapBG φ (baseBG G)) :=
    ⟨(⟨mapBG φ, continuous_mapBG φ⟩ : C(BG G, BG H)).comp l.1,
      fun t ht => congrArg (mapBG φ) (l.2 t ht)⟩
  have hlifts : egProj ∘ Γ' = genLoopPath fl := by
    funext s
    have hs : egProj (Γ s) = genLoopPath l s :=
      congrFun ((isCoveringMap_egProj G).liftPath_lifts (genLoopPath l) (1, baseBG G)
        (genLoopPath_zero l)) s
    exact congrArg (mapBG φ) hs
  have hzero : Γ' 0 = (1, mapBG φ (baseBG G)) := by
    have hz0 : Γ 0 = (1, baseBG G) :=
      (isCoveringMap_egProj G).liftPath_zero (genLoopPath l) (1, baseBG G) (genLoopPath_zero l)
    show mapEG φ (Γ 0) = (1, mapBG φ (baseBG G))
    rw [hz0]
    exact Prod.ext φ.map_one rfl
  have heq : Γ' = (isCoveringMap_egProj H).liftPath (genLoopPath fl)
      (1, mapBG φ (baseBG G)) (genLoopPath_zero fl) :=
    ((isCoveringMap_egProj H).eq_liftPath_iff' (genLoopPath_zero fl)).mpr ⟨hlifts, hzero⟩
  change ((isCoveringMap_egProj H).liftPath _ (1, mapBG φ (baseBG G)) _ 1).1 = φ (Γ 1).1
  rw [← heq]
  rfl

private lemma not_surjective_pi1_mapBG {G H : Type u} [Group G] [Group H]
    {φ : G →* H} (hns : ¬ Function.Surjective φ) :
    ¬ Function.Surjective
      (Quotient.lift
        (fun l : GenLoop (Fin 1) (BG G) (baseBG G) =>
          Quotient.mk (GenLoop.Homotopic.setoid (Fin 1) (mapBG φ (baseBG G)))
            ⟨(⟨mapBG φ, continuous_mapBG φ⟩ : C(BG G, BG H)).comp l.1,
              fun t ht => congrArg (mapBG φ) (l.2 t ht)⟩)
        (fun l₁ l₂ (h : GenLoop.Homotopic l₁ l₂) => Nonempty.elim h fun K => Quotient.sound ⟨{
          toContinuousMap := (⟨mapBG φ, continuous_mapBG φ⟩ : C(BG G, BG H)).comp K.toContinuousMap
          map_zero_left := fun t => congrArg (mapBG φ) (K.map_zero_left t)
          map_one_left := fun t => congrArg (mapBG φ) (K.map_one_left t)
          prop' := fun s t ht => congrArg (mapBG φ) (K.prop' s t ht) }⟩)) := by
  intro hsurj
  apply hns
  intro h
  have hsurjM : Function.Surjective (pi1Monodromy (mapBG φ (baseBG G))) := by
    rw [mapBG_baseBG φ]
    exact pi1Monodromy_surjective H
  obtain ⟨β, rfl⟩ := hsurjM h
  obtain ⟨α, rfl⟩ := hsurj β
  refine Quotient.inductionOn α fun l => ⟨pi1Monodromy (baseBG G) (Quotient.mk _ l), ?_⟩
  exact (pi1Monodromy_natural φ l).symm

/-! ### Part 4: Assembly of the counterexample refuting both Question 1 and Question 2 -/

private noncomputable def counterexampleMap : C(BG SrcGrp.{u}, BG DstGrp.{u}) :=
  ⟨mapBG permIncl.{u}, continuous_mapBG permIncl.{u}⟩

private lemma counterexampleMap_retract
    (L₁ : Set (BG SrcGrp.{u})) (L₂ : Set (BG DstGrp.{u}))
    (hL₁ : IsCompact L₁) (hL₂ : IsCompact L₂) :
    ∃ r : C(BG DstGrp.{u}, BG DstGrp.{u}),
      Nonempty (ContinuousMap.Homotopy (ContinuousMap.id (BG DstGrp.{u})) r) ∧
      (∀ x ∈ L₁, r (counterexampleMap.{u} x) = counterexampleMap.{u} x) ∧
      (∀ y ∈ L₂, r y ∈ Set.range counterexampleMap.{u}) := by
  obtain ⟨S₁, hS₁⟩ := isCompact_subset_finite_labels hL₁
  obtain ⟨S₂, hS₂⟩ := isCompact_subset_finite_labels hL₂
  obtain ⟨τ, hfix, hsub⟩ := exists_conj_finPerm S₁ S₂
  let ψ : DstGrp.{u} →* DstGrp.{u} := (MulAut.conj τ).toMonoidHom
  refine ⟨⟨mapBG ψ, continuous_mapBG ψ⟩, ⟨conjHomotopy τ⟩, ?_, ?_⟩
  · intro x hx
    have hcx : mapBG ψ (mapBG permIncl.{u} x) =
        evalRaw (ψ ∘ (permIncl.{u} ∘ x.label)) x.coord :=
      mapBG_evalBG ψ (permIncl.{u} ∘ x.label) ⟨x.coord, bg_coord_mem_cSimp x⟩
    have hfun : ψ ∘ (permIncl.{u} ∘ x.label) = permIncl.{u} ∘ x.label :=
      funext fun i => hfix (x.label i) (hS₁ x hx i)
    show mapBG ψ (mapBG permIncl.{u} x) = mapBG permIncl.{u} x
    rw [hcx, hfun]
    rfl
  · intro y hy
    have hpre : ∀ i : Fin y.dim, ∃ g : SrcGrp.{u}, permIncl.{u} g = ψ (y.label i) :=
      fun i => hsub (y.label i) (Subgroup.subset_closure (hS₂ y hy i))
    let gsrc : Fin y.dim → SrcGrp.{u} := fun i => Classical.choose (hpre i)
    have hgsrc : permIncl.{u} ∘ gsrc = ψ ∘ y.label :=
      funext fun i => Classical.choose_spec (hpre i)
    refine ⟨evalBG gsrc ⟨y.coord, bg_coord_mem_cSimp y⟩, ?_⟩
    show mapBG permIncl.{u} (evalBG gsrc ⟨y.coord, bg_coord_mem_cSimp y⟩) = mapBG ψ y
    rw [mapBG_evalBG, hgsrc]
    rfl

private lemma counterexample_not_weakEquiv :
    ¬ OMA.S_mo_358601.IsWeakHomotopyEquivalence counterexampleMap.{u} := by
  intro hw
  exact not_surjective_pi1_mapBG not_surjective_permIncl.{u}
    (hw.2 1 le_rfl (baseBG SrcGrp.{u})).2

private lemma disproof_univ :
    ¬ (OMA.S_mo_358601.FreeLoopHomologyDetectsWeakEquiv.{u} ∨
       OMA.S_mo_358601.FiniteMappingHomologyDetectsWeakEquiv.{u}) := by
  have hind : Topology.IsInducing counterexampleMap.{u} :=
    isInducing_mapBG permIncl_injective.{u}
  have hinj : Function.Injective counterexampleMap.{u} :=
    mapBG_injective permIncl_injective.{u}
  have hbase : ∀ n : ℕ,
      IsIso (OMA.S_mo_358601.integralSingularHomologyMap n counterexampleMap.{u}) :=
    isIso_base_singHom counterexampleMap.{u} hind hinj counterexampleMap_retract.{u}
  rintro (hQ1 | hQ2)
  · exact counterexample_not_weakEquiv.{u}
      (hQ1 (BG SrcGrp.{u}) (BG DstGrp.{u}) counterexampleMap.{u} hbase
        (isIso_postcomp_singHom.{u, 0} counterexampleMap.{u} hind hinj
          counterexampleMap_retract.{u} Circle))
  · exact counterexample_not_weakEquiv.{u}
      (hQ2 (BG SrcGrp.{u}) (BG DstGrp.{u}) counterexampleMap.{u} hbase
        (fun K _ _ _ _ n => by
          have hK : CompactSpace K := finite_cw_compactSpace K
          exact isIso_postcomp_singHom.{u, u} counterexampleMap.{u} hind hinj
            counterexampleMap_retract.{u} K n))

end Mo358601Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358601.main) :=
  Mo358601Proof.disproof_univ
