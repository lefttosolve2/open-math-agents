import OMAStatements.S_mse_2316763
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2316763.main := by
  intro a ha hdiv hs
  apply hdiv
  have hev : ∀ᶠ n in Filter.atTop, a n / (1 + a n) < 1 / 2 :=
    hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have key : ∀ n, a (n + N) ≤ 2 * (a (n + N) / (1 + a (n + N))) := by
    intro n
    have h1 := hN (n + N) (by omega)
    have h0 := ha (n + N)
    have h2 : 0 < 1 + a (n + N) := by linarith
    rw [div_lt_iff₀ h2] at h1
    rw [mul_div_assoc', le_div_iff₀ h2]
    nlinarith
  have hs2 : Summable (fun n => 2 * (a (n + N) / (1 + a (n + N)))) :=
    ((summable_nat_add_iff N).mpr hs).mul_left 2
  exact (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun n => (ha _).le) key hs2)
