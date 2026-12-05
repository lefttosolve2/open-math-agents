import OMAStatements.S_mo_313306
import Mathlib

open OMA.S_mo_313306

private def differential : Plane →ₗ[ℚ] Plane :=
  ((LinearMap.fst ℚ ℚ ℚ) + LinearMap.snd ℚ ℚ ℚ).prod
    ((LinearMap.fst ℚ ℚ ℚ) - LinearMap.snd ℚ ℚ ℚ)

private lemma axisPositive : 0 < Module.finrank ℚ axis := by
  let x : axis := ⟨(1,0), rfl⟩
  have hx : x ≠ 0 := by
    intro h
    have := congrArg (fun z : axis => z.val.1) h
    norm_num [x] at this
  letI : Nontrivial axis := ⟨⟨x,0,hx⟩⟩
  exact Module.finrank_pos

private lemma fullRange : LinearMap.range differential = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  rintro ⟨a,b⟩
  refine ⟨((a+b)/2,(a-b)/2), ?_⟩
  ext <;> change _ = _ <;> simp [differential] <;> ring

private lemma rangeInterAxis : LinearMap.range differential ⊓ axis = axis := by
  rw [show LinearMap.range differential = ⊤ from fullRange]
  simp_all

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := by
  refine ⟨differential, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [differential]
  · norm_num [differential]
  · norm_num [differential]
  · norm_num [differential]
  · rw [rangeInterAxis]
    exact axisPositive
  · letI : Unique (Plane ⧸ LinearMap.range differential) := Classical.choice (Submodule.unique_quotient_iff_eq_top.mpr fullRange)
    rw [Module.finrank_zero_of_subsingleton]
    exact axisPositive
