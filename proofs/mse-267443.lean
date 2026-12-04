import OMAStatements.S_mse_267443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_267443.main := by
  intro G _ K hK hc x hx
  rw [Subgroup.mem_center_iff]
  intro g
  by_cases h1 : x = 1
  · simp [h1]
  have hconj : g * x * g⁻¹ ∈ K := hK.conj_mem x hx g
  obtain ⟨y, _, hy⟩ := (Nat.card_eq_two_iff' (1 : K)).1 hc
  have e1 : (⟨x, hx⟩ : K) = y := hy _ (fun h => h1 (by simpa using congrArg Subtype.val h))
  have e2 : (⟨g * x * g⁻¹, hconj⟩ : K) = y := hy _ (fun h => h1 (by simpa using congrArg Subtype.val h))
  have e3 : g * x * g⁻¹ = x := congrArg Subtype.val (e2.trans e1.symm)
  calc g * x = g * x * g⁻¹ * g := by group
    _ = x * g := by rw [e3]
