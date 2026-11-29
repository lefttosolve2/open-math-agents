import OMAStatements.S_mo_488180
import Mathlib

open OMA.S_mo_488180

theorem OMA.solution : type_of% @OMA.S_mo_488180.main := by
  classical
  intro 𝕜 X _ _ _ _ A x l _ _ hlim P K δ hδ hr hc hb
  have hne (n : ℕ) : P n x ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hb n).2)
  have eig (n : ℕ) : ∃ e : 𝕜, A n (P n x) = e • P n x := by
    let S := LinearMap.range (P n).toLinearMap
    let y : S := ⟨P n x, ⟨x, rfl⟩⟩
    have hy : y ≠ 0 := fun h => hne n (congrArg Subtype.val h)
    let w : S := ⟨P n (A n x), ⟨A n x, rfl⟩⟩
    obtain ⟨e, he⟩ := (finrank_eq_one_iff_of_nonzero' y hy).mp (hr n) w
    refine ⟨e, ?_⟩
    rw [hc n x]
    exact (congrArg Subtype.val he).symm
  choose e he using eig
  have hrate (n : ℕ) : ‖e n - l‖ ≤ (K / δ) * ‖A n x - l • x‖ := by
    have hid : (e n - l) • P n x = P n (A n x - l • x) := by
      rw [sub_smul, ← he, hc, map_sub, map_smul]
    have hprod : ‖e n-l‖ * δ ≤ K * ‖A n x-l • x‖ := calc
      _ ≤ ‖e n-l‖ * ‖P n x‖ := mul_le_mul_of_nonneg_left (hb n).2 (norm_nonneg _)
      _ = ‖P n (A n x-l • x)‖ := by rw [← norm_smul, hid]
      _ ≤ ‖P n‖ * ‖A n x-l • x‖ := (P n).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb n).1 (norm_nonneg _)
    calc
      _ ≤ K * ‖A n x - l • x‖ / δ := (le_div_iff₀ hδ).mpr hprod
      _ = _ := by ring
  refine ⟨e, fun n => Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (he n), hne n⟩, hrate, ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hrate
  simpa using hlim.const_mul (K / δ)
