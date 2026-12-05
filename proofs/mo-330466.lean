import OMAStatements.S_mo_330466
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_330466.main := fun V I G C hdis hcl => ⟨fun h i j u v hu hv huv => ⟨fun hadj => by
      by_contra hij
      exact h i j hij u hu v hv hadj, fun hij => by
      subst hij
      exact hcl i hu hv huv⟩,
  fun h i j hij u hu v hv hadj => by
    have huv : u ≠ v := by
      rintro rfl
      exact Set.disjoint_left.mp (hdis hij) hu hv
    exact hij ((h i j u v hu hv huv).mp hadj)⟩
