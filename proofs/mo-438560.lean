import OMAStatements.S_mo_438560
import Mathlib

open OMA.S_mo_438560

theorem OMA.solution : type_of% @OMA.S_mo_438560.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp U h
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx, hx0⟩ := h 0 1
    obtain ⟨y, hy, hy1⟩ := h 1 1
    have fs (z : Fin 2 → ZMod p) (h₀ : z 0 ≠ 0) (h₁ : z 1 ≠ 0) : FullySupported z := by
      intro i
      fin_cases i
      · exact h₀
      · exact h₁
    by_cases h1 : x 1 = 0
    · by_cases h0 : y 0 = 0
      · exact ⟨x + y, U.add_mem hx hy, fs _ (by simp [Pi.add_apply, hx0, h0])
          (by simp [Pi.add_apply, hy1, h1])⟩
      · exact ⟨y, hy, fs _ h0 (by simp [hy1])⟩
    · exact ⟨x, hx, fs _ (by simp [hx0]) h1⟩
  · intro p hp n U hd h
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨b⟩ := (finrank_eq_one_iff Unit).mp hd
    refine ⟨(b default).val, (b default).property, ?_⟩
    intro i hi
    obtain ⟨x, hx, hxi⟩ := h i 1
    let u : U := ⟨x, hx⟩
    have e := b.sum_repr u
    rw [Fintype.sum_unique] at e
    have ei := congrArg (fun z : U => z.val i) e
    change ((b.repr u default) • (b default).val) i = x i at ei
    rw [Pi.smul_apply, hi, smul_zero, hxi] at ei
    exact zero_ne_one ei
  · intro i c
    have a : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ Submodule.span (ZMod 2)
        {![1, 1, 0], ![0, 1, 1]} := Submodule.subset_span (by simp)
    have b : (![0, 1, 1] : Fin 3 → ZMod 2) ∈ Submodule.span (ZMod 2)
        {![1, 1, 0], ![0, 1, 1]} := Submodule.subset_span (by simp)
    fin_cases i
    · exact ⟨c • ![1, 1, 0], Submodule.smul_mem _ _ a, by change c * 1 = c; simp⟩
    · exact ⟨c • ![1, 1, 0], Submodule.smul_mem _ _ a, by change c * 1 = c; simp⟩
    · exact ⟨c • ![0, 1, 1], Submodule.smul_mem _ _ b, by change c * 1 = c; simp⟩
  · intro x hx hs
    have hz : x 0 + x 1 + x 2 = 0 := by
      refine Submodule.span_induction (p := fun z _ => z 0 + z 1 + z 2 = 0) ?_ ?_ ?_ ?_ hx
      · intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> decide
      · simp
      · intro z w _ _ hz hw
        simp only [Pi.add_apply]
        calc
          _ = (z 0 + z 1 + z 2) + (w 0 + w 1 + w 2) := by ring
          _ = 0 := by rw [hz, hw, add_zero]
      · intro a z _ hz
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hz, mul_zero]
    have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    rw [one _ (hs 0), one _ (hs 1), one _ (hs 2)] at hz
    exact (by decide : (1 : ZMod 2) + 1 + 1 ≠ 0) hz