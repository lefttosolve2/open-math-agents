import OMAStatements.S_mo_501696
import Mathlib

open OMA.S_mo_501696 

theorem OMA.solution : type_of% @OMA.S_mo_501696.main := by
  intro h
  let W : Submodule ℚ (ℕ → ℚ) := Submodule.span ℚ (Set.range fun j : ℕ => (Pi.single j (1 : ℚ) : ℕ → ℚ))
  have hW : W < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun hW => ?_
    have h1 : (fun _ => (1 : ℚ)) ∈ W := hW ▸ Submodule.mem_top
    -- every element of W has finite support
    have key : ∀ y ∈ W, ∃ N : ℕ, ∀ n, N ≤ n → y n = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact ⟨j + 1, fun n hn => by simp [Pi.single_apply]; omega⟩
      | zero => exact ⟨0, fun n _ => rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨N1, h1⟩ := hx; obtain ⟨N2, h2⟩ := hy
        exact ⟨max N1 N2, fun n hn => by simp [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]⟩
      | smul a x _ hx =>
        obtain ⟨N, hN⟩ := hx
        exact ⟨N, fun n hn => by simp [hN n hn]⟩
    obtain ⟨N, hN⟩ := key _ h1
    simpa using hN N le_rfl
  obtain ⟨φ, hφne, hφW⟩ : ∃ φ : Module.Dual ℚ (ℕ → ℚ), φ ≠ 0 ∧ W ≤ LinearMap.ker φ := by
    obtain ⟨φ, hφ1, hφ2⟩ := Submodule.exists_le_ker_of_lt_top W hW
    exact ⟨φ, hφ1, hφ2⟩
  obtain ⟨s, α, hα⟩ := h ℚ φ
  apply hφne
  ext x
  rw [hα x]
  simp only [LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  have hk : φ (Pi.single k 1) = 0 := hφW (Submodule.subset_span ⟨k, rfl⟩)
  rw [hα] at hk
  have : ∑ j ∈ s, α j * (Pi.single k (1 : ℚ) : ℕ → ℚ) j = if k ∈ s then α k else 0 := by
    simp [Pi.single_apply]
  rw [this] at hk
  split_ifs at hk with hks
  simp [hk]
