import OMAStatements.S_oeis_a178207

-- Reduction oeis-a178207.R1 of A178207: a(n) = 4*n - 2*A000120(n) + 1 where A000120(n) = number of nonzero digits in the binary representation of n.
-- Credit: @Aranduil
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a178207_R1

open OMA.S_oeis_a178207
open scoped Manifold ContDiff Topology

/- The scalar functions must allow interpolation of the value difference
   and of two first derivatives, independently. There is no prescribed
   constant term. The surface case needs exactly seven functions. -/

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (Space 2) M] [IsManifold 𝓘(ℝ, Space 2) ∞ M],
    ∃ φ : Fin 7 → M → ℝ,
      (∀ i, ContMDiff 𝓘(ℝ, Space 2) 𝓘(ℝ, ℝ) ∞ (φ i)) ∧
      ∀ x y : M, x ≠ y → ∀ A B : Space 2 →L[ℝ] ℝ, ∀ t : ℝ,
        ∃ c : (Fin 7 → ℝ) →L[ℝ] ℝ,
          c (fun i => φ i y) - c (fun i => φ i x) = t ∧
          (∀ u : Space 2, mfderiv 𝓘(ℝ, Space 2) 𝓘(ℝ, ℝ) (fun z => c (fun i => φ i z)) x u = A u) ∧
          (∀ v : Space 2, mfderiv 𝓘(ℝ, Space 2) 𝓘(ℝ, ℝ) (fun z => c (fun i => φ i z)) y v = B v)

def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (Space n) M] [IsManifold 𝓘(ℝ, Space n) ∞ M], 3 ≤ n →
    ∃ φ : Fin (ambientDim n) → M → ℝ,
      (∀ i, ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) ∞ (φ i)) ∧
      ∀ x y : M, x ≠ y → ∀ A B : Space n →L[ℝ] ℝ, ∀ t : ℝ,
        ∃ c : (Fin (ambientDim n) → ℝ) →L[ℝ] ℝ,
          c (fun i => φ i y) - c (fun i => φ i x) = t ∧
          (∀ u : Space n, mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) (fun z => c (fun i => φ i z)) x u = A u) ∧
          (∀ v : Space n, mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) (fun z => c (fun i => φ i z)) y v = B v)

lemma surface_dimension : ambientDim 2 = 7 := by decide

lemma scalar_separation {n : ℕ} (u v : Space n)
    (h : ∀ L : Space n →L[ℝ] ℝ, L u = L v) : u = v := by
  ext i
  exact h (EuclideanSpace.proj i)

lemma other_point {n : ℕ} (hn : 1 < n) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] (x : M) : ∃ y : M, x ≠ y := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let e := chartAt (Space n) x
  have ht : e.target ∈ 𝓝 (e x) := e.open_target.mem_nhds (mem_chart_target _ x)
  have he : ∀ᶠ z in 𝓝[≠] (e x), z ∈ e.target ∧ z ≠ e x :=
    Filter.eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds ht) |>.and
      (show ∀ᶠ z in 𝓝[≠] (e x), z ≠ e x from self_mem_nhdsWithin)
  obtain ⟨z,hz,hne⟩ := he.exists
  exact ⟨e.symm z, fun h => hne ((e.right_inv hz).symm.trans (congrArg e h.symm))⟩

lemma scalar_deriv {n d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    {f : M → Space d} (hf : ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, Space d) ∞ f)
    (L : Space d →L[ℝ] ℝ) (x : M) (u : Space n) :
    mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) (L ∘ f) x u =
      L (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space d) f x u) := by
  have e := mfderiv_comp_apply x (L.mdifferentiable (f x)) (hf.mdifferentiable (by simp) x) u
  rw [L.hasMFDerivAt.mfderiv] at e
  exact e

lemma skew_of_tests {n d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    (f : M → Space d)
    (test : ∀ x y : M, x ≠ y → ∀ A B : Space n →L[ℝ] ℝ, ∀ t : ℝ, ∃ L : Space d →L[ℝ] ℝ,
      L (f y) - L (f x) = t ∧
      (∀ u : Space n, L (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space d) f x u) = A u) ∧
      (∀ v : Space n, L (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space d) f y v) = B v)) :
    TotallySkew (n := n) f := by
  intro x y hxy
  rintro ⟨⟨u,v⟩,s⟩ ⟨⟨u',v'⟩,s'⟩ h
  have eval (A B : Space n →L[ℝ] ℝ) (t : ℝ) :
      A u + B v + s*t = A u' + B v' + s'*t := by
    obtain ⟨L,ht,hx,hy⟩ := test x y hxy A B t
    have e := congrArg L h
    let D (z : M) (w : Space n) : Space d := mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space d) f z w
    change L (D x u + D y v + s • (f y - f x)) =
      L (D x u' + D y v' + s' • (f y - f x)) at e
    have ax (w : Space n) : L (D x w) = A w := hx w
    have ay (w : Space n) : L (D y w) = B w := hy w
    simpa only [map_add, map_smul, map_sub, ht, ax, ay, smul_eq_mul] using e
  have hu := scalar_separation u u' fun A => by simpa using eval A 0 0
  have hv := scalar_separation v v' fun B => by simpa using eval 0 B 0
  have hs : s = s' := by simpa using eval 0 0 1
  rw [hu,hv,hs]

lemma assemble {n d : ℕ} (hn : 1 < n) {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (Space n) M] (φ : Fin d → M → ℝ)
    (hφ : ∀ i, ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) ∞ (φ i))
    (h : ∀ x y : M, x ≠ y → ∀ A B : Space n →L[ℝ] ℝ, ∀ t : ℝ,
        ∃ c : (Fin d → ℝ) →L[ℝ] ℝ,
          c (fun i => φ i y) - c (fun i => φ i x) = t ∧
          (∀ u : Space n, mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) (fun z => c (fun i => φ i z)) x u = A u) ∧
          (∀ v : Space n, mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) (fun z => c (fun i => φ i z)) y v = B v)) :
    ∃ f : M → Space d, ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, Space d) ∞ f ∧ Topology.IsEmbedding f ∧
      (∀ p : M, Function.Injective (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space d) f p)) ∧
      TotallySkew (n := n) f := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let F : M → (Fin d → ℝ) := fun x i => φ i x
  let f : M → Space d := e.symm ∘ F
  have hF : ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, Fin d → ℝ) ∞ F :=
    contMDiff_pi_space.mpr hφ
  have hf : ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, Space d) ∞ f :=
    e.symm.toContinuousLinearMap.contMDiff.comp hF
  have test (x y : M) (hxy : x ≠ y) (A B : Space n →L[ℝ] ℝ) (t : ℝ) :
      ∃ L : Space d →L[ℝ] ℝ, L (f y) - L (f x) = t ∧
        (∀ u : Space n, L (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space d) f x u) = A u) ∧
        (∀ v : Space n, L (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space d) f y v) = B v) := by
    obtain ⟨c,ht,hx,hy⟩ := h x y hxy A B t
    let L := c.comp e.toContinuousLinearMap
    have eq (z : M) : L (f z) = c (fun i => φ i z) := by simp [L,f,F]
    have eq' : L ∘ f = fun z => c (fun i => φ i z) := funext eq
    refine ⟨L, by rw [eq,eq,ht], ?_, ?_⟩
    · intro u
      rw [← scalar_deriv hf, eq']
      exact hx u
    · intro v
      rw [← scalar_deriv hf, eq']
      exact hy v
  have inj : Function.Injective f := by
    intro x y e'
    by_contra hne
    obtain ⟨L,hL,_⟩ := test x y hne 0 0 1
    rw [e',sub_self] at hL
    exact zero_ne_one hL
  refine ⟨f,hf,(hf.continuous.isClosedEmbedding inj).isEmbedding,?_,skew_of_tests f test⟩
  intro x u v huv
  obtain ⟨y,hxy⟩ := other_point hn x
  apply scalar_separation (n := n)
  intro A
  obtain ⟨L,_,hx,_⟩ := test x y hxy A 0 0
  exact (hx u).symm.trans ((congrArg L huv).trans (hx v))

/- A compact smooth manifold is homeomorphic to a subset of a finite dimensional
   Euclidean space by weak Whitney. Transport the chosen charts verbatim, so
   coordinate derivatives of the pulled back scalar functions agree. -/
set_option maxHeartbeats 1300000 in
lemma small_model {n : ℕ} (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Space n) M] [IsManifold 𝓘(ℝ, Space n) ∞ M] :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : CompactSpace N) (_ : ChartedSpace (Space n) N) (_ : IsManifold 𝓘(ℝ, Space n) ∞ N)
      (e : M ≃ₜ N), ∀ g : N → ℝ, ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) ∞ g →
        ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) ∞ (g ∘ e) ∧
        ∀ x : M, ∀ v : Space n,
          (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) (g ∘ e) x v : ℝ) =
          (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) g (e x) v : ℝ) := by
  obtain ⟨k,F,_,hF,_⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, Space n)) (M := M)
  let N := Set.range F
  let e : M ≃ₜ N := hF.isEmbedding.toHomeomorph
  let J (p : N) := e.symm.transOpenPartialHomeomorph (chartAt (Space n) (e.symm p))
  let C : ChartedSpace (Space n) N := {
    atlas := Set.range J
    chartAt := J
    mem_chart_source := fun p => mem_chart_source (Space n) (e.symm p)
    chart_mem_atlas := fun p => ⟨p,rfl⟩ }
  let : CompactSpace N := e.compactSpace
  have sm : IsManifold 𝓘(ℝ, Space n) ∞ N := by
    apply isManifold_of_contDiffOn
    intro a b ha hb
    obtain ⟨p,rfl⟩ := (show a ∈ Set.range J from ha)
    obtain ⟨q,rfl⟩ := (show b ∈ Set.range J from hb)
    have h := StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℝ, Space n))
      (chart_mem_atlas (Space n) (e.symm p)) (chart_mem_atlas (Space n) (e.symm q))
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at h
    have eq : (J p).symm.trans (J q) =
        (chartAt (Space n) (e.symm p)).symm.trans (chartAt (Space n) (e.symm q)) := by
      apply OpenPartialHomeomorph.ext
      · intro x
        simp [J, Homeomorph.transOpenPartialHomeomorph_symm_apply, OpenPartialHomeomorph.trans_apply]
      · intro x
        simp [J, Homeomorph.transOpenPartialHomeomorph_symm_apply]
      · ext x
        simp [J, Homeomorph.transOpenPartialHomeomorph_symm_apply]
    rw [eq]
    exact h.1
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, C, sm, e, ?_⟩
  intro g hg
  have eq (x : M) : extChartAt 𝓘(ℝ, Space n) (e x) (e x) =
      extChartAt 𝓘(ℝ, Space n) x x := by
    change chartAt (Space n) (e.symm (e x)) (e.symm (e x)) = chartAt (Space n) x x
    rw [e.symm_apply_apply]
  have ei (x : M) : (extChartAt 𝓘(ℝ, Space n) (e x)).symm =
      e ∘ (extChartAt 𝓘(ℝ, Space n) x).symm := by
    funext y
    change e ((chartAt (Space n) (e.symm (e x))).symm y) = e ((chartAt (Space n) x).symm y)
    rw [e.symm_apply_apply]
  have hg' : ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) ∞ (g ∘ e) := by
    intro x
    apply contMDiffAt_iff.mpr
    refine ⟨(hg.continuous.comp e.continuous).continuousAt, ?_⟩
    have hs := (contMDiffAt_iff.mp (hg (e x))).2
    rw [eq x, ei x] at hs
    exact hs
  refine ⟨hg', ?_⟩
  intro x v
  unfold mfderiv
  erw [if_pos (hg'.mdifferentiable (by simp) x), if_pos (hg.mdifferentiable (by simp) (e x))]
  unfold writtenInExtChartAt
  rw [eq x, ei x]
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178207.main := by
  intro hs hg n M _ _ _ _ _ _ hn
  obtain ⟨N,hT,hT2,hSc,hC,hCh,hSm,e,ht⟩ := small_model (n := n) M
  have small : ∃ φ : Fin (ambientDim n) → N → ℝ,
      (∀ i, ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) ∞ (φ i)) ∧
      ∀ x y : N, x ≠ y → ∀ A B : Space n →L[ℝ] ℝ, ∀ t : ℝ,
        ∃ c : (Fin (ambientDim n) → ℝ) →L[ℝ] ℝ,
          c (fun i => φ i y) - c (fun i => φ i x) = t ∧
          (∀ u : Space n, mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) (fun z => c (fun i => φ i z)) x u = A u) ∧
          (∀ v : Space n, mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, ℝ) (fun z => c (fun i => φ i z)) y v = B v) := by
    by_cases h : n = 2
    · subst n
      rw [surface_dimension]
      exact hs N
    · exact hg n N (by omega)
  obtain ⟨φ,hφ,h⟩ := small
  refine assemble hn (fun i => φ i ∘ e) (fun i => (ht _ (hφ i)).1) ?_
  intro x y hxy A B t
  obtain ⟨c,hc,hx,hy⟩ := h (e x) (e y) (e.injective.ne hxy) A B t
  have hF : ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, Fin (ambientDim n) → ℝ) ∞
      (fun z i => φ i z) := contMDiff_pi_space.mpr hφ
  have eq := (ht _ (c.contMDiff.comp hF)).2
  exact ⟨c,hc,fun u => (eq x u).trans (hx u),fun v => (eq y v).trans (hy v)⟩

end OMA.R_oeis_a178207_R1
