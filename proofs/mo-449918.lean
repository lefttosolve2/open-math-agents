import OMAStatements.S_mo_449918
import Mathlib

open OMA.S_mo_449918

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_449918.main := by
  constructor <;> intro u hu v hv p hp
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
  all_goals rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hp with rfl | rfl | rfl
  all_goals
    rintro ⟨s, t, h, hlt⟩
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    norm_num [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hx hy
    first | obtain ⟨a, ha⟩ : ∃ a : ℝ, s = a := ⟨s, rfl⟩
    all_goals clear ha a
    first
    | have hs : s = 0 := by linarith only [hx, hy]
    | have hs : s = 1 := by linarith only [hx, hy]
    | have hs : s = -1 := by linarith only [hx, hy]
    | have hs : s = 2 := by linarith only [hx, hy]
    | have hs : s = -2 := by linarith only [hx, hy]
    | have hs : s = 1/2 := by linarith only [hx, hy]
    first
    | have ht : t = 0 := by linarith only [hx, hy]
    | have ht : t = 1 := by linarith only [hx, hy]
    | have ht : t = 2 := by linarith only [hx, hy]
    | have ht : t = -1/2 := by linarith only [hx, hy]
    | have ht : t = 1/2 := by linarith only [hx, hy]
    norm_num [hs, ht] at hlt
