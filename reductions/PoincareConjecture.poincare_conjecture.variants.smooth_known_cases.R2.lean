import FormalConjectures.Millennium.Poincare

/-! A homotopy sphere presented by two disks can have an angular twist at their common
boundary. The topological radial extension need not be differentiable at the disk center.
The disk presentation and the smooth filling of that twist are separate questions.
The cap filling below is stated entirely on the standard sphere. -/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R2

open Metric PoincareConjecture Set Filter
open scoped Manifold ContDiff ContinuousMap unitInterval Topology EuclideanGeometry

universe u

-- The dimensions below the range of the smooth h-cobordism argument on
-- the complement of two disks. The four-dimensional case is excluded.
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({1, 2, 3, 5} : Set ℕ) → SmoothConjectureFor.{0} n

-- Two thickened disks. The changes of coordinates on the intervening
-- cylinder preserve latitude and are smooth in both directions.
def H2 : Prop :=
  ∀ n : ℕ, n ∈ ({6, 12, 56, 61} : Set ℕ) →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M]
      [IsManifold (𝓡 n) ∞ M],
      let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      M ≃ₕ S → ∃ (p : S) (t : S ≃ₜ S) (f : S ≃ₜ M),
        (∀ x : S, dist (t x) p = dist x p) ∧
        (∀ x : S, 0 < dist x p → dist x p < 2 →
          ContMDiffAt (𝓡 n) (𝓡 n) ∞ t x ∧
          ContMDiffAt (𝓡 n) (𝓡 n) ∞ t.symm (t x)) ∧
        (∀ x : S, 1 / 2 < dist x p →
          ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x ∧
          ContMDiffAt (𝓡 n) (𝓡 n) ∞ f.symm (f x)) ∧
        (let g := t.symm.trans f
         ∀ x : S, dist x p < 3 / 2 →
          ContMDiffAt (𝓡 n) (𝓡 n) ∞ g x ∧
          ContMDiffAt (𝓡 n) (𝓡 n) ∞ g.symm (g x))

-- Smoothly fill the inside of one disk while retaining its given collar.
-- A homeomorphism k changes coordinates only near the center. The filled
-- map t after k, including its inverse, must be smooth there.
def H3 : Prop :=
  ∀ n : ℕ, n ∈ ({6, 12, 56, 61} : Set ℕ) →
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    ∀ (p : S) (t : S ≃ₜ S),
      (∀ x : S, dist (t x) p = dist x p) →
      (∀ x : S, 0 < dist x p → dist x p < 2 →
        ContMDiffAt (𝓡 n) (𝓡 n) ∞ t x ∧
        ContMDiffAt (𝓡 n) (𝓡 n) ∞ t.symm (t x)) →
      ∃ k : S ≃ₜ S, (∀ x : S, 1 / 2 < dist x p → k x = x) ∧
        (let b := k.trans t
         ∀ x : S, dist x p < 3 / 2 →
          ContMDiffAt (𝓡 n) (𝓡 n) ∞ b x ∧
          ContMDiffAt (𝓡 n) (𝓡 n) ∞ b.symm (b x))

lemma smooth_pair_comp {n : ℕ} {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace (ℝ^n) X] [ChartedSpace (ℝ^n) Y] [ChartedSpace (ℝ^n) Z]
    (a : X ≃ₜ Y) (b : Y ≃ₜ Z) (x : X)
    (ha : ContMDiffAt (𝓡 n) (𝓡 n) ∞ a x ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ a.symm (a x))
    (hb : ContMDiffAt (𝓡 n) (𝓡 n) ∞ b (a x) ∧
          ContMDiffAt (𝓡 n) (𝓡 n) ∞ b.symm (b (a x))) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ (a.trans b) x ∧
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ (a.trans b).symm ((a.trans b) x) := by
  constructor
  · exact hb.1.comp x ha.1
  · exact ha.2.comp_of_eq hb.2 (b.symm_apply_apply (a x))

lemma smooth_pair_of_fixes_open {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (ℝ^n) X] (k : X ≃ₜ X) (V : Set X) (hV : IsOpen V)
    (fixes : ∀ y ∈ V, k y = y) {x : X} (hx : x ∈ V) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ k x ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ k.symm (k x) := by
  have hid := contMDiffAt_id (I := 𝓡 n) (n := ∞) (x := x)
  constructor
  · exact hid.congr_of_eventuallyEq (eventuallyEq_of_mem (hV.mem_nhds hx) fixes)
  · rw [fixes x hx]
    apply hid.congr_of_eventuallyEq
    apply eventuallyEq_of_mem (hV.mem_nhds hx)
    intro y hy
    change k.symm y = y
    apply k.injective
    rw [k.apply_symm_apply, fixes y hy]

lemma assemble_small (low : H1) (present : H2) (fill : H3)
    (n : ℕ) (hn : n ∈ SmoothTrueValues) : SmoothConjectureFor.{0} n := by
  by_cases hl : n ∈ ({1, 2, 3, 5} : Set ℕ)
  · exact low n hl
  have hh : n ∈ ({6, 12, 56, 61} : Set ℕ) := by
    simp only [SmoothTrueValues, Set.mem_insert_iff, Set.mem_singleton_iff] at hn hl ⊢
    tauto
  intro M top haus charts manifold e
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  obtain ⟨p, t, f, ht, hcyl, hnorth, hsouth⟩ := present n hh M e
  obtain ⟨k, fixes, hfilled⟩ := fill n hh p t ht hcyl
  let d := k.trans f
  have both (x : S) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ d x ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ d.symm (d x) := by
    by_cases hx : 1 / 2 < dist x p
    · have hopen : IsOpen {y : S | 1 / 2 < dist y p} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hk := smooth_pair_of_fixes_open (n := n) k _ hopen fixes hx
      exact smooth_pair_comp k f x hk (hnorth (k x) (by rwa [fixes x hx]))
    · have hs : dist x p < 3 / 2 := by linarith
      have hk : dist (k x) p ≤ 1 / 2 := by
        by_contra! h
        have heq : k x = x := k.injective (fixes (k x) h)
        rw [heq] at h
        exact hx h
      have hmid : dist ((k.trans t) x) p < 3 / 2 := by
        change dist (t (k x)) p < 3 / 2
        rw [ht]
        linarith
      have hb := smooth_pair_comp (k.trans t) (t.symm.trans f) x
        (hfilled x hs) (hsouth _ hmid)
      have hcomp : (k.trans t).trans (t.symm.trans f) = d := by
        ext y
        change f (t.symm (t (k y))) = f (k y)
        rw [t.symm_apply_apply]
      rwa [hcomp] at hb
  let dif : S ≃ₘ⟮𝓡 n, 𝓡 n⟯ M :=
    { toEquiv := d.toEquiv
      contMDiff_toFun := fun x => (both x).1
      contMDiff_invFun := fun y => by
        have h := (both (d.symm y)).2
        rwa [d.apply_symm_apply] at h }
  exact ⟨dif.symm⟩

/-- Encode the inverse homotopy path of each point by its starting coordinate in K
and the coordinates of each point on the path in every chart centered on the path.
Paths with identical codes agree on a closed and open subset of the unit interval. -/
lemma small_of_small_homotopy_model (E K : Type) [TopologicalSpace E] [TopologicalSpace K]
    (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (h : M ≃ₕ K) : Small.{0} M := by
  classical
  obtain ⟨H⟩ := h.left_inv
  let path (x : M) (t : I) := H (t, x)
  have cont (x : M) : Continuous (path x) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  let code (x : M) : K × (I → I → E) :=
    (h x, fun s t => chartAt E (path x s) (path x t))
  refine small_of_injective (f := code) ?_
  intro x y hxy
  have hstart : h x = h y := congrArg Prod.fst hxy
  have coords (s t : I) :
      chartAt E (path x s) (path x t) = chartAt E (path y s) (path y t) :=
    congrFun (congrFun (congrArg Prod.snd hxy) s) t
  let S : Set I := {t | path x t = path y t}
  have hclosed : IsClosed S := isClosed_eq (cont x) (cont y)
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro s hs
    change path x s = path y s at hs
    let e := chartAt E (path x s)
    have hx : e.source ∈ 𝓝 (path x s) := e.open_source.mem_nhds (mem_chart_source _ _)
    have hy : e.source ∈ 𝓝 (path y s) := hs ▸ hx
    filter_upwards [(cont x).continuousAt hx, (cont y).continuousAt hy] with t ht hu
    apply e.injOn ht hu
    simpa only [← hs] using coords s t
  have hzero : (0 : I) ∈ S := by
    change H (0, x) = H (0, y)
    simpa using congrArg h.invFun hstart
  have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hzero⟩
  have hone : (1 : I) ∈ S := hall.symm ▸ Set.mem_univ _
  change H (1, x) = H (1, y) at hone
  simpa using hone

lemma transport_smooth_atlas {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (h : N ≃ₜ M) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N),
      Nonempty (N ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) := by
  let E := EuclideanSpace ℝ (Fin n)
  let T (a : OpenPartialHomeomorph M E) := h.transOpenPartialHomeomorph a
  have hchange (a b : OpenPartialHomeomorph M E) : (T a).symm.trans (T b) = a.symm.trans b := by
    apply OpenPartialHomeomorph.ext
    · intro z
      change b (h (h.symm (a.symm z))) = b (a.symm z)
      rw [h.apply_symm_apply]
    · intro z
      change a (h (h.symm (b.symm z))) = a (b.symm z)
      rw [h.apply_symm_apply]
    · ext z
      change (z ∈ a.target ∧ h (h.symm (a.symm z)) ∈ b.source) ↔
        (z ∈ a.target ∧ a.symm z ∈ b.source)
      rw [h.apply_symm_apply]
  let charts : ChartedSpace E N :=
    { atlas := T '' atlas E M
      chartAt := fun x => T (chartAt E (h x))
      mem_chart_source := fun x => mem_chart_source E (h x)
      chart_mem_atlas := fun x => ⟨_, chart_mem_atlas E (h x), rfl⟩ }
  have group : HasGroupoid N (contDiffGroupoid ∞ (𝓡 n)) := by
    constructor
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [hchange]
    exact (contDiffGroupoid ∞ (𝓡 n)).compatible ha hb
  have smooth : IsManifold (𝓡 n) ∞ N := IsManifold.mk' _ _ _
  refine ⟨charts, smooth, ⟨{ toEquiv := h.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩⟩
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨h.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞
      (fun z => (chartAt E (h x)) (h (h.symm ((chartAt E (h x)).symm z)))) _
      ((chartAt E (h x)) (h x))
    simp only [h.apply_symm_apply]
    exact (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓡 n) (n := ∞) (x := h x))).2
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨h.symm.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞
      (fun z => (chartAt E (h (h.symm x))) (h (h.symm ((chartAt E x).symm z)))) _
      ((chartAt E x) x)
    simp only [h.apply_symm_apply]
    exact (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓡 n) (n := ∞) (x := x))).2

-- The two universe-transfer arguments above adapt the merged smooth_for_three.R1
-- and smooth_known_cases.R1 reductions. Only the disk arguments use the small model.
theorem main : H1 → H2 → H3 → type_of% @PoincareConjecture.poincare_conjecture.variants.smooth_known_cases := by
  intro low present fill n hn M top haus charts manifold h
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let _ : Small.{0} M := small_of_small_homotopy_model E _ M h
  let N := Shrink.{0} M
  let q : N ≃ M := (equivShrink M).symm
  let _ : TopologicalSpace N := TopologicalSpace.induced q inferInstance
  let e : N ≃ₜ M :=
    { toEquiv := q
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr (by simpa using (continuous_id : Continuous (id : M → M))) }
  let _ : T2Space N := e.isEmbedding.t2Space
  obtain ⟨chartN, smoothN, ⟨d⟩⟩ := transport_smooth_atlas (n := n) e
  obtain ⟨s⟩ := assemble_small low present fill n hn N (d.toHomeomorph.toHomotopyEquiv.trans h)
  exact ⟨d.symm.trans s⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R2
