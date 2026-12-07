import OMAStatements.S_mo_327142
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Tactic.IntervalCases

namespace OMA.R_mo_327142_R1

open Set Filter
open scoped Topology

universe u

/-- Euclidean invariance of domain in dimensions at least two. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ (U : Set (Fin n → ℝ)), IsOpen U →
  ∀ g : (Fin n → ℝ) → (Fin n → ℝ), ContinuousOn g U → InjOn g U → IsOpen (g '' U)

/-- The one-dimensional open image theorem on the real line. -/
def H2 : Prop := ∀ (U : Set ℝ), IsOpen U → ∀ g : ℝ → ℝ,
  ContinuousOn g U → InjOn g U → IsOpen (g '' U)

/-- Sequence lifting gives a closed map, independently of the chart structure. -/
theorem closed_of_lifts {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [FirstCountableTopology B] (f : A → B)
    (lift : ∀ (a : ℕ → A) (b : B), Tendsto (f ∘ a) atTop (𝓝 b) →
      ∃ (a₀ : A) (s : ℕ → ℕ), f a₀ = b ∧ StrictMono s ∧ Tendsto (a ∘ s) atTop (𝓝 a₀)) :
    IsClosedMap f := by
  intro C hC
  apply IsSeqClosed.isClosed
  intro sequence point hMembers hLimit
  choose preimage hIn hEq using hMembers
  have hComp : f ∘ preimage = sequence := funext hEq
  obtain ⟨a, s, hfa, _, hSub⟩ := lift preimage point (hComp.symm ▸ hLimit)
  exact ⟨a, hC.mem_of_tendsto hSub (Filter.Eventually.of_forall fun i => hIn (s i)), hfa⟩

private theorem euclidean_image_open (h : H1) (one : H2) (n : ℕ) (U : Set (Fin n → ℝ))
    (hU : IsOpen U) (g : (Fin n → ℝ) → (Fin n → ℝ))
    (hg : ContinuousOn g U) (hi : InjOn g U) : IsOpen (g '' U) := by
  by_cases hn : 2 ≤ n
  · exact h n hn U hU g hg hi
  interval_cases n
  · rcases (g '' U).eq_empty_or_nonempty with hEmpty | ⟨p, hp⟩
    · rw [hEmpty]
      exact isOpen_empty
    · have hFull : g '' U = univ := eq_univ_of_forall fun q =>
        (Subsingleton.elim p q) ▸ hp
      rw [hFull]
      exact isOpen_univ
  · let e : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
    let V := e '' U
    let g' := e ∘ g ∘ e.symm
    have hV : IsOpen V := e.isOpenMap _ hU
    have hMap : MapsTo e.symm V U := by
      rintro _ ⟨x, hx, rfl⟩
      simpa using hx
    have hCont : ContinuousOn g' V :=
      e.continuous.comp_continuousOn (hg.comp e.symm.continuous.continuousOn hMap)
    have hInj : InjOn g' V := by
      intro x hx y hy he
      apply e.symm.injective
      exact hi (hMap hx) (hMap hy) (e.injective he)
    have hImage : e.symm '' (g' '' V) = g '' U := by
      ext y
      constructor
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        change g x = e.symm (e (g (e.symm (e x))))
        simp
      · rintro ⟨x, hx, rfl⟩
        refine ⟨g' (e x), ⟨e x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
        change e.symm (e (g (e.symm (e x)))) = g x
        simp
    rw [← hImage]
    exact e.symm.isOpenMap _ (one V hV g' hCont hInj)

/-- Opening the image reduces to the Euclidean theorem on one chart at a time. -/
private theorem charted_range_open (h : H1) (one : H2) (n : ℕ) {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] [ChartedSpace (Fin n → ℝ) A]
    [ChartedSpace (Fin n → ℝ) B] {f : A → B} (hf : Continuous f) (hi : Function.Injective f) :
    IsOpen (range f) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, rfl⟩
  let e := chartAt (Fin n → ℝ) a
  let d := chartAt (Fin n → ℝ) (f a)
  let U := e.source ∩ f ⁻¹' d.source
  let V := e '' U
  let g := d ∘ f ∘ e.symm
  have hU : IsOpen U := e.open_source.inter (d.open_source.preimage hf)
  have ha : a ∈ U := ⟨mem_chart_source _ _, mem_chart_source _ _⟩
  have hV : IsOpen V := e.isOpen_image_of_subset_source hU inter_subset_left
  have hTarget : V ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source hx.1
  have hBack : MapsTo e.symm V U := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [e.left_inv hx.1]
  have hCont : ContinuousOn g V := by
    apply d.continuousOn.comp (hf.comp_continuousOn (e.symm.continuousOn.mono hTarget))
    exact fun x hx => (hBack hx).2
  have hInj : InjOn g V := by
    intro x hx y hy he
    apply e.symm.injOn (hTarget hx) (hTarget hy)
    exact hi (d.injOn (hBack hx).2 (hBack hy).2 he)
  have hW : IsOpen (g '' V) := euclidean_image_open h one n V hV g hCont hInj
  have hWTarget : g '' V ⊆ d.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact d.map_source (hBack hx).2
  have hImage : d.symm '' (g '' V) = f '' U := by
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      change f x = d.symm (d (f (e.symm (e x))))
      rw [e.left_inv hx.1, d.left_inv hx.2]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨g (e x), ⟨e x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      change d.symm (d (f (e.symm (e x)))) = f x
      rw [e.left_inv hx.1, d.left_inv hx.2]
  have hOpen : IsOpen (f '' U) := hImage ▸ d.symm.isOpen_image_of_subset_source hW hWTarget
  exact Filter.mem_of_superset (hOpen.mem_nhds ⟨a, ha, rfl⟩) (image_subset_range _ _)

theorem main : H1 → H2 → type_of% @OMA.S_mo_327142.main := by
  intro invariance one n A B _ _ _ _ _ _ _ f hf hi meets lifts b
  have hOpen := charted_range_open invariance one n hf hi
  have hClosed : IsClosed (range f) := by
    rw [← image_univ]
    exact closed_of_lifts f lifts univ isClosed_univ
  obtain ⟨a, ha⟩ := meets b
  have hComponent : connectedComponent (f a) = connectedComponent b := (connectedComponent_eq ha).symm
  have hr : IsClopen (range f) := ⟨hClosed, hOpen⟩
  have hSub := hr.connectedComponent_subset (mem_range_self a)
  rw [hComponent] at hSub
  exact hSub (mem_connectedComponent : b ∈ connectedComponent b)

end OMA.R_mo_327142_R1
