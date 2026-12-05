import OMAStatements.S_mo_401944
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401944.main := by
  refine ⟨(AddMonoidHom.id ℝ).prod (0 : ℝ →+ ℝ), (AddMonoidHom.id ℝ).prod (AddMonoidHom.id ℝ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ContDiff ℝ ⊤ (fun x : ℝ => (x, (0 : ℝ)))
    exact contDiff_id.prodMk contDiff_const
  · show ContDiff ℝ ⊤ (fun x : ℝ => (x, x))
    exact contDiff_id.prodMk contDiff_id
  · intro x
    rfl
  · intro x
    rfl
  · intro p
    exact Ideal.eq_bot_or_top p
  · intro x v
    exact ⟨rfl, rfl⟩
  · intro h
    have h1 : ((1 : ℝ), (1 : ℝ)) ∈
        Set.range ((AddMonoidHom.id ℝ).prod (AddMonoidHom.id ℝ)) := ⟨1, rfl⟩
    rw [← h] at h1
    obtain ⟨x, hx⟩ := h1
    have h2 : (0 : ℝ) = 1 := congrArg Prod.snd hx
    exact zero_ne_one h2
