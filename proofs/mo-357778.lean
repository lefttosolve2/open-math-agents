import OMAStatements.S_mo_357778
open OMA.S_mo_357778
open scoped Manifold ContDiff
open Set Filter

structure OMA.DiscreteReal where
  value : ℝ

instance : TopologicalSpace OMA.DiscreteReal := ⊥

instance : DiscreteTopology OMA.DiscreteReal := ⟨rfl⟩

instance : T2Space OMA.DiscreteReal := inferInstance

def OMA.discreteRealChart (x : OMA.DiscreteReal) :
    OpenPartialHomeomorph OMA.DiscreteReal (Fin 0 → ℝ) where
  toFun := fun _ => 0
  invFun := fun _ => x
  source := {x}
  target := univ
  map_source' := by simp
  map_target' := by simp
  left_inv' := by simp
  right_inv' := by
    intro y hy
    exact Subsingleton.elim _ _
  open_source := isOpen_discrete _
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

instance : ChartedSpace (Fin 0 → ℝ) OMA.DiscreteReal where
  atlas := range OMA.discreteRealChart
  chartAt := OMA.discreteRealChart
  mem_chart_source := by intro x; simp [OMA.discreteRealChart]
  chart_mem_atlas := by intro x; exact mem_range_self x

instance : IsManifold (𝓘(ℝ, Fin 0 → ℝ)) ∞ OMA.DiscreteReal := by
  have : HasGroupoid OMA.DiscreteReal (contDiffGroupoid ∞ (𝓘(ℝ, Fin 0 → ℝ))) := by
    constructor
    intro e e' he he'
    change ContDiffOn ℝ ∞ _ _ ∧ ContDiffOn ℝ ∞ _ _
    constructor <;>
      exact (contDiffOn_const (c := (0 : Fin 0 → ℝ))).congr (fun _ _ => Subsingleton.elim _ _)
  exact IsManifold.mk

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357778.main) := by
  intro h
  have hs : ContMDiff (𝓘(ℝ, Fin 0 → ℝ)) (𝓘(ℝ, ℝ)) ∞
      OMA.DiscreteReal.value := by
    exact contMDiff_of_discreteTopology
  have hr := h OMA.DiscreteReal OMA.DiscreteReal.value hs
  have he : {y : ℝ | ∀ x : OMA.DiscreteReal, OMA.DiscreteReal.value x = y →
      Function.Surjective
        (mfderiv (𝓘(ℝ, Fin 0 → ℝ)) (𝓘(ℝ, ℝ)) OMA.DiscreteReal.value x)} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hs' := hy ⟨y⟩ rfl
    obtain ⟨a, ha⟩ := hs' 1
    have hz : a = 0 := @Subsingleton.elim (Fin 0 → ℝ) inferInstance a 0
    rw [hz, map_zero] at ha
    exact (zero_ne_one (α := ℝ)) ha
  rw [he] at hr
  have hd : Dense (∅ : Set ℝ) := by
    exact dense_of_mem_residual hr
  have hz := hd (0 : ℝ)
  simp at hz
