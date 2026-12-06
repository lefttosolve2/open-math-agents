import OMAStatements.S_mse_2244972
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2244972.main := by
  intro x y a b hx hy hinf
  have hf : ∃ᶠ n in Filter.atTop, x n ≤ y n := Nat.frequently_atTop_iff_infinite.mpr hinf
  have hd : Filter.Tendsto (fun n => y n - x n) Filter.atTop (nhds (b - a)) := hy.sub hx
  have h := isClosed_Ici.mem_of_frequently_of_tendsto (hf.mono fun n hn => sub_nonneg.mpr hn) hd
  exact sub_nonneg.mp h
