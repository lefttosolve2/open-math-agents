import OMAStatements.S_mo_406665
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406665.main := by
  refine ⟨by intros; ring,?_,by decide⟩
  intro c χ u v hc hr
  by_contra! h
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt ((-8*χ)/c)
  let n := a+b+k+2
  have hn : (k:ℝ)+2 ≤ n := by exact_mod_cast (by omega : k+2 ≤ n)
  have hp : (1:ℝ) ≤ n := by linarith [show (0:ℝ) ≤ k by positivity]
  have vu := ha (n+1) (by omega)
  have hv := hb n (by omega)
  rw [div_lt_iff₀ hc] at hk
  push_cast at vu
  have hs : (k:ℝ) ≤ 2*(n:ℝ)^2 + 2*n - 1 := by nlinarith
  linarith [hr n,mul_le_mul_of_nonneg_left hs hc.le]
