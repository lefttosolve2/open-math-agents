import OMAStatements.S_mo_438560
import Mathlib

open OMA.S_mo_438560

theorem OMA.solution : type_of% @OMA.S_mo_438560.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp U hU
    have := Fact.mk hp
    obtain ⟨u, hu, hu0⟩ := hU 0 1
    obtain ⟨w, hw, hw1⟩ := hU 1 1
    by_cases h1 : u 1 = 0
    · by_cases h0 : w 0 = 0
      · refine ⟨u + w, U.add_mem hu hw, ?_⟩
        intro i
        fin_cases i
        · simp [hu0, h0]
        · simp [hw1, h1]
      · refine ⟨w, hw, ?_⟩
        intro i
        fin_cases i
        · exact h0
        · simp [hw1]
    · refine ⟨u, hu, ?_⟩
      intro i
      fin_cases i
      · simp [hu0]
      · exact h1
  · intro p hp n U hrank hU
    have := Fact.mk hp
    obtain ⟨v, -, hspan⟩ := finrank_eq_one_iff'.mp hrank
    refine ⟨v.1, v.2, ?_⟩
    intro i hvi
    obtain ⟨x, hx, hxi⟩ := hU i 1
    obtain ⟨c, hc⟩ := hspan ⟨x, hx⟩
    have h : (c • v : U).1 i = x i := by rw [hc]
    simp [hvi, hxi] at h
  · intro i c
    refine ⟨c • (if i = 2 then ![0, 1, 1] else ![1, 1, 0]), Submodule.smul_mem _ _ ?_, ?_⟩
    · split_ifs
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    · fin_cases i <;> simp
  · intro x hx hfull
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    have key : ∀ a b : ZMod 2,
        ¬ FullySupported (a • ![1, 1, 0] + b • ![0, 1, 1] : Fin 3 → ZMod 2) := by
      unfold FullySupported
      decide
    exact key a b hfull
