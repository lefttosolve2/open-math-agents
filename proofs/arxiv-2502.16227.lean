import OMAStatements.S_arxiv_2502_16227

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16227.main := by
  classical
  intro n _ _ E _ _ y _ _ _ h
  let Y : ZMod n → ℂ := fun j => y j
  let b : ZMod n → ℂ := fun k => if k ∈ E then -1 else 1
  change (n : ℂ) * Y 0 = ∑ j, Y j * ZMod.dft b j
  have he : ∑ j, Y j * ZMod.dft b j = ∑ k, b k * ZMod.dft Y k := by
    simp only [ZMod.dft_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by rw [mul_comm j k]; ring
  rw [he]
  calc
    _ = ZMod.dft (ZMod.dft Y) 0 := by simp [ZMod.dft_dft, smul_eq_mul]
    _ = ∑ k, ZMod.dft Y k := ZMod.dft_apply_zero _
    _ = _ := sum_congr rfl fun k _ => by
      by_cases hk : k ∈ E <;> simp [b, hk, Y, h k]
