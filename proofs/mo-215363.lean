import OMAStatements.S_mo_215363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215363.main := by
  intro V _ _ _ _ _ _ _ κ ⟨D, hD, hκ⟩
  have key : ∀ x : V, ∃ u : ℕ → V, (∀ n, u n ∈ D) ∧
      Filter.Tendsto u Filter.atTop (nhds x) := by
    intro x
    have hx : x ∈ closure D := hD x
    exact mem_closure_iff_seq_limit.mp hx
  choose u hu hlim using key
  let Φ : V → (ℕ → D) := fun x n => ⟨u x n, hu x n⟩
  have hΦ : Function.Injective Φ := by
    intro x y hxy
    have huxy : u x = u y := by
      funext n
      have := congrArg (fun f : ℕ → D => (f n : V)) hxy
      simpa [Φ] using this
    have h1 := hlim x
    rw [huxy] at h1
    exact tendsto_nhds_unique h1 (hlim y)
  have h2 : Cardinal.mk V ≤ Cardinal.mk (ℕ → D) := Cardinal.mk_le_of_injective hΦ
  have h3 : Cardinal.mk (ℕ → D) = Cardinal.mk D ^ Cardinal.aleph0 := by
    simp
  rw [h3] at h2
  exact h2.trans (Cardinal.power_le_power_right hκ)
