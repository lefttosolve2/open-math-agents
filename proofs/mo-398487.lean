import OMAStatements.S_mo_398487

namespace ProfiniteHomAux

open Filter Set Topology OMA.S_mo_398487

universe u

lemma agreement {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [T2Space H] {s : Finset G}
    (hs : Generates s) {f g : G →ₜ* H} (h : ∀ x : (↑s : Type _), f x = g x) : f = g := by
  apply ContinuousMonoidHom.ext
  intro x
  exact congrFun (f.continuous.ext_on hs g.continuous
    (MonoidHom.eqOn_closure (f := f.toMonoidHom) (g := g.toMonoidHom)
      (fun y hy => h ⟨y, hy⟩))) x

lemma eqcont (G H : ProfiniteGrp.{u}) (s : Finset G) (hs : Generates s) :
    let := IsTopologicalGroup.rightUniformSpace H
    Equicontinuous (fun f : G →ₜ* H => (f : G → H)) := by
  let := IsTopologicalGroup.rightUniformSpace H
  apply equicontinuous_of_equicontinuousAt_one (fun f : G →ₜ* H => f)
  rw [(nhds_basis_opens (1 : H)).uniformity_of_nhds_one.equicontinuousAt_iff_right]
  intro U hU
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU.2 hU.1
  let R := H ⧸ N.toSubgroup
  let : Finite R := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  let : DiscreteTopology R := QuotientGroup.discreteTopology_iff.mpr N.isOpen
  let p : H →ₜ* R := ⟨QuotientGroup.mk' N.toSubgroup, QuotientGroup.continuous_mk⟩
  let : Finite (G →ₜ* R) := Finite.of_injective (fun f (x : (↑s : Type u)) => f x.1)
    (fun _ _ h => agreement hs (congrFun h))
  let K : Set G := ⋂ f : G →ₜ* R, f ⁻¹' {1}
  have ho : IsOpen K := isOpen_iInter_of_finite fun f =>
    (isOpen_discrete ({1} : Set R)).preimage f.continuous
  have h1 : 1 ∈ K := by simp [K]
  filter_upwards [ho.mem_nhds h1] with x hx f
  have hx' : p (f x) = 1 := by
    have := Set.mem_iInter.mp hx (p.comp f)
    exact this
  have hxN : f x ∈ N := (QuotientGroup.eq_one_iff _).mp hx'
  simpa only [Function.comp_apply, Set.mem_ofPred_eq, map_one, div_one] using hN hxN

lemma compact_hom (G H : ProfiniteGrp.{u}) (s : Finset G) (hs : Generates s) :
    CompactSpace (G →ₜ* H) := by
  let := IsTopologicalGroup.rightUniformSpace H
  let F : (G →ₜ* H) → G → H := fun f => f
  have hEq : Equicontinuous F := eqcont G H s hs
  have hE : (Set.range F).Equicontinuous := equicontinuous_iff_range.mp hEq
  have hClosed : IsClosed (Set.range F) := by
    apply closure_subset_iff_isClosed.mp
    intro g hg
    have hm : g ∈ Set.range (fun f : G →* H => (f : G → H)) :=
      closure_minimal (by rintro _ ⟨f, rfl⟩; exact ⟨f.toMonoidHom, rfl⟩)
        (MonoidHom.isClosed_range_coe G H) hg
    obtain ⟨f, rfl⟩ := hm
    exact ⟨⟨f, hE.closure.continuous_of_mem hg⟩, rfl⟩
  let j : (G →ₜ* H) → C(G, H) := ContinuousMonoidHom.toContinuousMap
  have hImage : ContinuousMap.toFun '' Set.range j = Set.range F := by
    ext g
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      exact ⟨f, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨j f, ⟨f, rfl⟩, rfl⟩
  have hc : IsCompact (Set.range j) := ArzelaAscoli.isCompact_of_equicontinuous _
    (hImage.symm ▸ hClosed.isCompact) (by
      rw [equicontinuous_iff_range, ← Set.image_eq_range]
      exact hImage.symm ▸ hE)
  have hj := ContinuousMonoidHom.isInducing_toContinuousMap G H
  rw [← isCompact_univ_iff, hj.isCompact_iff, image_univ]
  exact hc

lemma profinite_hom (G H : ProfiniteGrp.{u}) (s : Finset G) (hs : Generates s) :
    CompactSpace (G →ₜ* H) ∧ T2Space (G →ₜ* H) ∧
      TotallyDisconnectedSpace (G →ₜ* H) ∧ IsClosedEmbedding (restrictHom (H := H) s) := by
  let := compact_hom G H s hs
  have hc : Continuous (restrictHom (H := H) s) :=
    continuous_pi fun x => continuous_eval_const x.1
  have hi : Function.Injective (restrictHom (H := H) s) :=
    fun _ _ h => agreement hs (congrFun h)
  have he : IsClosedEmbedding (restrictHom (H := H) s) :=
    hc.isClosedEmbedding hi
  exact ⟨‹_›, inferInstance,
    he.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _), he⟩

def proj {K : Type*} [TopologicalSpace K] [Group K] (i : ℕ) :
    (ℕ → K) →ₜ* K :=
  ⟨{ toFun := fun x => x i, map_one' := rfl, map_mul' := fun _ _ => rfl },
    continuous_apply i⟩

def homPi {G K : Type*} [TopologicalSpace G] [TopologicalSpace K]
    [Group G] [Group K] [LocallyCompactSpace G] :
    (G →ₜ* (ℕ → K)) ≃ₜ (ℕ → G →ₜ* K) where
  toFun f i := (proj i).comp f
  invFun F :=
    ⟨{ toFun := fun x i => F i x
       map_one' := funext fun i => map_one (F i)
       map_mul' := fun x y => funext fun i => map_mul (F i) x y },
     continuous_pi fun i => (F i).continuous⟩
  left_inv _ := ContinuousMonoidHom.ext fun _ => rfl
  right_inv _ := funext fun _ => ContinuousMonoidHom.ext fun _ => rfl
  continuous_toFun := continuous_pi fun i => (proj i).continuous_comp_right
  continuous_invFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    continuous_pi fun i => continuous_eval.comp
      (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)

lemma not_locallyCompact_pi {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [Infinite X] (x : X) : ¬ LocallyCompactSpace (ℕ → X) := by
  intro h
  let := h
  obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds (fun _ : ℕ => x)
  rw [nhds_pi, Filter.mem_pi] at hKn
  obtain ⟨s, hs, U, hU, hsub⟩ := hKn
  obtain ⟨i, hi⟩ := hs.exists_notMem
  have hs' : (fun f : ℕ → X => f i) '' K = univ := by
    apply eq_univ_of_forall
    intro y
    refine ⟨Function.update (fun _ => x) i y, hsub ?_, by simp⟩
    intro j hj
    have hji : j ≠ i := fun he => hi (he ▸ hj)
    simpa [Function.update_of_ne hji] using mem_of_mem_nhds (hU j)
  have hcompact : IsCompact (univ : Set X) :=
    hs' ▸ hKc.image (continuous_apply i)
  exact (isCompact_iff_finite.mp hcompact).not_infinite Set.infinite_univ

lemma counter :
    ∃ G H : ProfiniteGrp.{0}, ¬ TopologicallyFinitelyGenerated G ∧
      ¬ LocallyCompactSpace (G →ₜ* H) := by
  let K := Multiplicative (ZMod 2)
  let : TopologicalSpace K := ⊥
  let : DiscreteTopology K := ⟨rfl⟩
  let G := ProfiniteGrp.of (ℕ → K)
  have hp : Function.Injective (proj (K := K)) := by
    intro i j he
    by_contra hij
    have h := DFunLike.congr_fun he (Function.update (fun _ => (1 : K)) i
      (Multiplicative.ofAdd (1 : ZMod 2)))
    change (Function.update (fun _ => (1 : K)) i _ i) =
      (Function.update (fun _ => (1 : K)) i _ j) at h
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : K) := by decide
    have hji : j ≠ i := fun h => hij h.symm
    exact hne (by simpa only [Function.update_self, Function.update_of_ne hji] using h)
  let : Infinite ((ℕ → K) →ₜ* K) := Infinite.of_injective _ hp
  let : DiscreteTopology ((ℕ → K) →ₜ* K) := by
    apply discreteTopology_iff_isOpen_singleton_one.mpr
    have ho := ContinuousMap.isOpen_setOfPred_mapsTo (X := ℕ → K) isCompact_univ
      (isOpen_discrete ({1} : Set K))
    convert ho.preimage (ContinuousMonoidHom.isInducing_toContinuousMap (ℕ → K) K).continuous using 1
    ext f
    change f ∈ ({1} : Set ((ℕ → K) →ₜ* K)) ↔ MapsTo f Set.univ ({1} : Set K)
    simp only [Set.mem_singleton_iff, Set.mapsTo_univ_iff]
    exact ⟨fun h x => by simp [h], fun h => ContinuousMonoidHom.ext fun x => h x⟩
  refine ⟨G, G, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i : ℕ => fun x : (↑s : Type) => proj (K := K) i x.1)
    exact hij (hp (agreement hs (congrFun he)))
  · intro hl
    exact not_locallyCompact_pi (1 : (ℕ → K) →ₜ* K)
      ((homPi (G := ℕ → K) (K := K)).locallyCompactSpace_iff.mp hl)

end ProfiniteHomAux

theorem OMA.solution : type_of% @OMA.S_mo_398487.main := by
  exact ⟨ProfiniteHomAux.profinite_hom, ProfiniteHomAux.counter⟩
