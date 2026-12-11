import OMAStatements.S_mo_223291
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Shrink
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Shrink

-- Reduction mo-223291.R1 of Salvaging Howson's theorem for free profinite groups
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The union of finite topological generating sets for the two subgroups is
dense after taking the subgroup it generates. Every free basis is then
finite: continuous characters into the group of order two are determined
by their values on that finite set, and each basis element supplies a
distinct character supported on its own basis coordinate.
The ambient group can be represented in the lowest universe because it
is Hausdorff and has a countable dense subgroup.
-/

namespace OMA.R_mo_223291_R1

open OMA.S_mo_223291

universe u

private theorem finite_basis_of_dense_generators {F ι : Type u} [Group F]
    [TopologicalSpace F] (b : ι → F) (s : Set F) (hs : s.Finite)
    (hd : closure (Subgroup.closure s : Set F) = Set.univ)
    (hfree : ∀ (n : ℕ) [Group (Fin n)] (f : ι → Fin n), {i | f i ≠ 1}.Finite →
      ∃! φ : F →* Fin n, (∀ x : Fin n, IsOpen (φ ⁻¹' {x})) ∧
        ∀ i, φ (b i) = f i) : Finite ι := by
  classical
  letI : Group (Fin 2) := inferInstanceAs (Group (Multiplicative (Fin 2)))
  let e : Fin 2 := Multiplicative.ofAdd (0 : Fin 2)
  let c : Fin 2 := ⟨1, by decide⟩
  have hc : c ≠ e := by
    intro h
    have hval := congrArg Fin.val h
    change 1 = 0 at hval
    omega
  let C := {φ : F →* Fin 2 // ∀ x : Fin 2, IsOpen (φ ⁻¹' {x})}
  let restr : C → (s → Fin 2) := fun φ x => φ.val x
  have hrestr : Function.Injective restr := by
    intro f g hfg
    have hclosed : IsClosed {x : F | f.val x = g.val x} := by
      rw [← isOpen_compl_iff]
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      change f.val x ≠ g.val x at hx
      have hopen := (f.property (f.val x)).inter (g.property (g.val x))
      refine Filter.mem_of_superset (hopen.mem_nhds (by simp)) ?_
      intro y hy
      change f.val y = f.val x ∧ g.val y = g.val x at hy
      change f.val y ≠ g.val y
      exact fun h => hx (hy.1.symm.trans (h.trans hy.2))
    have heqOn : Set.EqOn f.val g.val s := fun x hx => congrFun hfg ⟨x, hx⟩
    have hsub : (Subgroup.closure s : Set F) ⊆ {x | f.val x = g.val x} :=
      MonoidHom.eqOn_closure heqOn
    have hclosure := closure_minimal hsub hclosed
    rw [hd] at hclosure
    exact Subtype.ext (MonoidHom.ext fun x => hclosure (Set.mem_univ x))
  letI : Fintype s := hs.fintype
  letI : Finite C := Finite.of_injective restr hrestr
  have hchars (i : ι) : ∃ φ : C, ∀ j, φ.val (b j) = if j = i then c else e := by
    let f : ι → Fin 2 := fun j => if j = i then c else e
    have hsupp : {j | f j ≠ e}.Finite := (Set.finite_singleton i).subset (by
      intro j hj
      by_contra hji
      exact hj (if_neg hji))
    obtain ⟨φ, hopen, hφ⟩ := (hfree 2 f hsupp).exists
    exact ⟨⟨φ, hopen⟩, hφ⟩
  choose χ hχ using hchars
  refine Finite.of_injective χ ?_
  intro i j hij
  by_contra hne
  have h := congrArg (fun φ : C => φ.val (b i)) hij
  rw [hχ i i, hχ j i, if_pos rfl, if_neg hne] at h
  exact hc h

private theorem small_of_dense_generators {F : Type u} [Group F] [TopologicalSpace F]
    [T2Space F] (s : Set F) (hs : s.Finite)
    (hd : closure (Subgroup.closure s : Set F) = Set.univ) : Small.{0} F := by
  letI : Fintype s := hs.fintype
  let g : FreeGroup s →* F := FreeGroup.lift Subtype.val
  have hg : g.range = Subgroup.closure s := by
    simpa only [Subtype.range_coe] using FreeGroup.range_lift_eq_closure (f := (Subtype.val : s → F))
  have hcount : (Subgroup.closure s : Set F).Countable := by
    rw [← hg, MonoidHom.coe_range]
    exact Set.countable_range g
  letI : TopologicalSpace.SeparableSpace F :=
    ⟨⟨_, hcount, dense_iff_closure_eq.mpr hd⟩⟩
  obtain ⟨r, hr⟩ := TopologicalSpace.exists_dense_seq F
  let code (x : F) : Set (Set ℕ) := {t | x ∈ closure (r '' t)}
  refine small_of_injective (f := code) ?_
  intro x y hxy
  by_contra hne
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  let t := r ⁻¹' U
  have hx : t ∈ code x := by
    apply mem_closure_iff.mpr
    intro W hW hxW
    obtain ⟨z, ⟨hzW, hzU⟩, ⟨n, hn⟩⟩ :=
      hr.inter_open_nonempty (W ∩ U) (hW.inter hU) ⟨x, hxW, hxU⟩
    refine ⟨z, hzW, n, ?_, hn⟩
    simpa [t, hn] using hzU
  have hy : t ∉ code y := by
    intro hy
    obtain ⟨z, hzV, n, hn, rfl⟩ := mem_closure_iff.mp hy V hV hyV
    exact Set.disjoint_left.mp hUV hn hzV
  exact hy (hxy ▸ hx)

private theorem topologicallyFG_map {F G : Type*} [Group F] [Group G]
    [TopologicalSpace F] [TopologicalSpace G] (e : F ≃ₜ G) (φ : F ≃* G)
    (hφ : (φ : F → G) = e) (A : Subgroup F) (hA : TopologicallyFG A) :
    TopologicallyFG (A.map φ.toMonoidHom) := by
  obtain ⟨s, hs, hAs⟩ := hA
  refine ⟨φ '' s, hs.image _, ?_⟩
  change closure (Subgroup.closure (φ.toMonoidHom '' s) : Set G) = _
  rw [← MonoidHom.map_closure, Subgroup.coe_map, Subgroup.coe_map]
  change closure (φ '' (Subgroup.closure s : Set F)) = φ '' (A : Set F)
  rw [hφ, ← e.image_closure, hAs]

/-- Open-subgroup permanence for the topologically finitely generated member
of an intersection in a compact group. -/
def H1 : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] (A B : Subgroup F),
    IsOpen (A : Set F) → TopologicallyFG B → TopologicallyFG (A ⊓ B)

/-- The remaining case with a finite free basis and two nonopen subgroups. -/
def H2 : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (k : ℕ) (b : Fin k → F), Function.Injective b →
    (∀ (n : ℕ) [Group (Fin n)] (f : Fin k → Fin n),
      ∃! φ : F →* Fin n, (∀ x : Fin n, IsOpen (φ ⁻¹' {x})) ∧
        ∀ i, φ (b i) = f i) →
    ∀ A B : Subgroup F, IsClosed (A : Set F) → IsClosed (B : Set F) →
      ¬ IsOpen (A : Set F) → ¬ IsOpen (B : Set F) →
      TopologicallyFG A → TopologicallyFG B →
      closure ((A ⊔ B : Subgroup F) : Set F) = Set.univ → TopologicallyFG (A ⊓ B)

theorem main : H1 → H2 → type_of% @OMA.S_mo_223291.main := by
  classical
  intro hopen hfinite F _ _ _ _ _ _ hfree A B hA hB hAfin hBfin hjoint
  obtain ⟨s, hs, hsA⟩ := hAfin
  obtain ⟨t, ht, htB⟩ := hBfin
  let L := (Subgroup.closure (s ∪ t)).topologicalClosure
  have hAL : A ≤ L := by
    intro x hx
    change x ∈ (A : Set F) at hx
    rw [← hsA] at hx
    exact closure_mono (Subgroup.closure_mono Set.subset_union_left) hx
  have hBL : B ≤ L := by
    intro x hx
    change x ∈ (B : Set F) at hx
    rw [← htB] at hx
    exact closure_mono (Subgroup.closure_mono Set.subset_union_right) hx
  have hL : closure (Subgroup.closure (s ∪ t) : Set F) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hjoint]
    exact closure_minimal (show ((A ⊔ B : Subgroup F) : Set F) ⊆ (L : Set F)
      from sup_le hAL hBL) (Subgroup.isClosed_topologicalClosure _)
  obtain ⟨ι, b, hbasis, _, huniv⟩ := hfree
  have hι : Finite ι := finite_basis_of_dense_generators b (s ∪ t) (hs.union ht) hL huniv
  letI : Small.{0} F := small_of_dense_generators (s ∪ t) (hs.union ht) hL
  let G := Shrink.{0} F
  let e : F ≃ₜ G := Shrink.homeomorph F
  let φ : F ≃* G := (Shrink.mulEquiv (α := F)).symm
  letI : IsTopologicalGroup G :=
    { continuous_mul := e.continuous.comp
        (continuous_mul.comp (e.symm.continuous.prodMap e.symm.continuous))
      continuous_inv := e.continuous.comp (continuous_inv.comp e.symm.continuous) }
  letI : CompactSpace G := e.compactSpace
  let A' := A.map φ.toMonoidHom
  let B' := B.map φ.toMonoidHom
  have hAo : IsOpen (A' : Set G) ↔ IsOpen (A : Set F) := e.isOpen_image
  have hBo : IsOpen (B' : Set G) ↔ IsOpen (B : Set F) := e.isOpen_image
  have hAf : TopologicallyFG A' := topologicallyFG_map e φ rfl A ⟨s, hs, hsA⟩
  have hBf : TopologicallyFG B' := topologicallyFG_map e φ rfl B ⟨t, ht, htB⟩
  suffices h : TopologicallyFG (A' ⊓ B') by
    have hmap : (A' ⊓ B').map φ.symm.toMonoidHom = A ⊓ B :=
      (Subgroup.map_symm_eq_iff_map_eq (e := φ) (A ⊓ B)).mpr
        (Subgroup.map_inf A B φ.toMonoidHom φ.injective)
    rw [← hmap]
    exact topologicallyFG_map e.symm φ.symm rfl _ h
  by_cases ha : IsOpen (A : Set F)
  · exact hopen G A' B' (hAo.mpr ha) hBf
  by_cases hb : IsOpen (B : Set F)
  · simpa only [inf_comm] using hopen G B' A' (hBo.mpr hb) hAf
  letI : T2Space G := e.t2Space
  letI : TotallyDisconnectedSpace G := e.totallyDisconnectedSpace
  letI : Finite ι := hι
  letI : Fintype ι := Fintype.ofFinite ι
  let k := Fintype.equivFin ι
  let b' : Fin (Fintype.card ι) → G := fun i => φ (b (k.symm i))
  refine hfinite G _ b' (φ.injective.comp (hbasis.comp k.symm.injective)) ?_
    A' B' (e.isClosed_image.mpr hA) (e.isClosed_image.mpr hB)
    (fun h => ha (hAo.mp h)) (fun h => hb (hBo.mp h)) hAf hBf ?_
  · intro n _ f
    obtain ⟨χ, hχ, hχ_unique⟩ := huniv n (f ∘ k) (Set.toFinite _)
    refine ⟨χ.comp φ.symm.toMonoidHom, ⟨fun x => e.symm.continuous.isOpen_preimage _ (hχ.1 x), ?_⟩, ?_⟩
    · intro i
      change χ (φ.symm (φ (b (k.symm i)))) = f i
      rw [φ.symm_apply_apply, hχ.2]
      exact congrArg f (k.apply_symm_apply i)
    · intro ψ hψ
      have hcomp : ψ.comp φ.toMonoidHom = χ :=
        hχ_unique _ ⟨fun x => e.continuous.isOpen_preimage _ (hψ.1 x), fun j => by
          simpa [b', Function.comp_def] using hψ.2 (k j)⟩
      apply MonoidHom.ext
      intro z
      obtain ⟨x, rfl⟩ := φ.surjective z
      change ψ (φ x) = χ (φ.symm (φ x))
      rw [φ.symm_apply_apply]
      exact DFunLike.congr_fun hcomp x
  · change closure ((A.map φ.toMonoidHom ⊔ B.map φ.toMonoidHom : Subgroup G) : Set G) = _
    rw [← Subgroup.map_sup, Subgroup.coe_map]
    change closure (e '' ((A ⊔ B : Subgroup F) : Set F)) = Set.univ
    rw [← e.image_closure, hjoint, Set.image_univ, e.surjective.range_eq]

end OMA.R_mo_223291_R1
