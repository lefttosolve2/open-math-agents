import OMAStatements.S_mo_438560
import Mathlib

open OMA.S_mo_438560 in
theorem OMA.solution : type_of% @OMA.S_mo_438560.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp U hU
    have := Fact.mk hp
    obtain ⟨x, hx, hx0⟩ := hU 0 1
    obtain ⟨y, hy, hy1⟩ := hU 1 1
    by_cases h1 : x 1 = 0
    · by_cases h0 : y 0 = 0
      · refine ⟨x + y, U.add_mem hx hy, ?_⟩
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · rw [Pi.add_apply, hx0, h0, add_zero]
          exact one_ne_zero
        · rw [Pi.add_apply, h1, hy1, zero_add]
          exact one_ne_zero
      · refine ⟨y, hy, ?_⟩
        refine Fin.forall_fin_two.mpr ⟨h0, ?_⟩
        rw [hy1]
        exact one_ne_zero
    · refine ⟨x, hx, ?_⟩
      refine Fin.forall_fin_two.mpr ⟨?_, h1⟩
      rw [hx0]
      exact one_ne_zero
  · intro p hp n U hU hC
    have := Fact.mk hp
    obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.mp hU
    refine ⟨v, v.2, ?_⟩
    intro i hi
    obtain ⟨x, hx, hxi⟩ := hC i 1
    obtain ⟨c, hc⟩ := hv ⟨x, hx⟩
    have h2 : c • (v : Fin n → ZMod p) = x := by
      simpa using congrArg Subtype.val hc
    have h3 := congrFun h2 i
    rw [Pi.smul_apply, hi, smul_zero, hxi] at h3
    exact zero_ne_one h3
  · refine ⟨?_, ?_⟩
    · intro i c
      have hA : (![1, 1, 0] : Fin 3 → ZMod 2) ∈
          (Submodule.span (ZMod 2) {![1, 1, 0], ![0, 1, 1]} :
            Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
        Submodule.subset_span (Set.mem_insert _ _)
      have hB : (![0, 1, 1] : Fin 3 → ZMod 2) ∈
          (Submodule.span (ZMod 2) {![1, 1, 0], ![0, 1, 1]} :
            Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have key : ∀ j : Fin 3, (![1, 1, 0] : Fin 3 → ZMod 2) j = 1 ∨
          (![0, 1, 1] : Fin 3 → ZMod 2) j = 1 := by decide
      rcases key i with h | h
      · exact ⟨c • ![1, 1, 0], Submodule.smul_mem _ c hA,
          by rw [Pi.smul_apply, h, smul_eq_mul, mul_one]⟩
      · exact ⟨c • ![0, 1, 1], Submodule.smul_mem _ c hB,
          by rw [Pi.smul_apply, h, smul_eq_mul, mul_one]⟩
    · intro x hx
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
      have key : ∀ a b : ZMod 2, ∃ j : Fin 3,
          ((a • ![1, 1, 0] + b • ![0, 1, 1] : Fin 3 → ZMod 2)) j = 0 := by decide
      obtain ⟨j, hj⟩ := key a b
      exact fun h => h j hj
