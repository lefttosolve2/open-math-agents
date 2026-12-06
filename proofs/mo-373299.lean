import OMAStatements.S_mo_373299
import Mathlib

namespace OMA.P_mo_373299
open OMA.S_mo_373299

def L : Fin 15 → Fin 6 → Fin 6 := ![![1, 0, 3, 2, 5, 4],
  ![1, 0, 4, 5, 2, 3], ![1, 0, 5, 4, 3, 2], ![2, 3, 0, 1, 5, 4], ![2, 4, 0, 5, 1, 3],
  ![2, 5, 0, 4, 3, 1], ![3, 2, 1, 0, 5, 4], ![3, 4, 5, 0, 1, 2], ![3, 5, 4, 0, 2, 1],
  ![4, 2, 1, 5, 0, 3], ![4, 3, 5, 1, 0, 2], ![4, 5, 3, 2, 0, 1], ![5, 2, 1, 4, 3, 0],
  ![5, 3, 4, 1, 2, 0], ![5, 4, 3, 2, 1, 0]]

theorem tuples : ∀ a0 a1 a2 a3 a4 a5 : Fin 6,
    IsPM ![a0, a1, a2, a3, a4, a5] → ∃ i, ![a0, a1, a2, a3, a4, a5] = L i := by
  unfold IsPM
  decide +kernel

theorem pm_mem (m : Fin 6 → Fin 6) (hm : IsPM m) : ∃ i, m = L i := by
  have e : m = ![m 0, m 1, m 2, m 3, m 4, m 5] := by
    funext v; fin_cases v <;> rfl
  rw [e] at hm ⊢
  exact tuples _ _ _ _ _ _ hm

theorem part1 : ∀ i j k : Fin 15, (∀ v, L i v ≠ L j v) → (∀ v, L i v ≠ L k v) →
    (∀ v, L j v ≠ L k v) → step (L k) (step (L j) (step (L i) {0})) = Finset.univ := by
  unfold step
  decide +kernel

end OMA.P_mo_373299

open OMA.S_mo_373299 OMA.P_mo_373299 in
theorem OMA.solution : type_of% @OMA.S_mo_373299.main := by
  refine ⟨?_, ?_⟩
  · intro m1 m2 m3 h1 h2 h3 h12 h13 h23
    obtain ⟨i, rfl⟩ := pm_mem m1 h1
    obtain ⟨j, rfl⟩ := pm_mem m2 h2
    obtain ⟨k, rfl⟩ := pm_mem m3 h3
    exact part1 i j k h12 h13 h23
  · refine ⟨![1, 0, 3, 2, 5, 4], ![2, 4, 0, 5, 1, 3], ![3, 5, 4, 0, 2, 1], ?_⟩
    unfold IsPM step
    decide +kernel
