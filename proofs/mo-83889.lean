import OMAStatements.S_mo_83889
import Mathlib.Tactic.NormNum

open OMA.S_mo_83889

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83889.main) := by
  intro h
  have hm := h 1 0 (by norm_num)
  have hs : HasSum (fun n : ℕ => L n 1 * (0 : ℝ) ^ n) (L 0 1 * (0 : ℝ)^0) :=
    hasSum_single 0 fun n hn => by simp [zero_pow hn]
  have he := hs.unique hm
  norm_num [L] at he
