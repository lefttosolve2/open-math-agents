import OMAStatements.S_mo_263670
import Mathlib

open Filter Topology Finset

private theorem ident {n : ℕ} (u : Fin (n + 1) → ℝ) (c h : ℝ) (hh : h ≠ 0) :
    h * Real.log (∑ j, Real.exp (u j / h)) =
      c + h * Real.log (∑ j, Real.exp ((u j - c) / h)) := by
  have hS : 0 < ∑ j, Real.exp (u j / h) := sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
  have e : ∑ j, Real.exp ((u j - c) / h) = Real.exp (-c / h) * ∑ j, Real.exp (u j / h) := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [e, Real.log_mul (Real.exp_pos _).ne' hS.ne', Real.log_exp]
  field_simp
  ring

private theorem tbounds {n : ℕ} (u : Fin (n + 1) → ℝ) (c h : ℝ) (hj : ∃ j, u j = c)
    (hle : ∀ j, (u j - c) / h ≤ 0) :
    1 ≤ ∑ j, Real.exp ((u j - c) / h) ∧ ∑ j, Real.exp ((u j - c) / h) ≤ n + 1 := by
  obtain ⟨j0, hj0⟩ := hj
  constructor
  · have := single_le_sum (f := fun j => Real.exp ((u j - c) / h))
      (fun j _ => (Real.exp_pos _).le) (mem_univ j0)
    simp only [hj0, sub_self, zero_div, Real.exp_zero] at this
    exact this
  · calc ∑ j, Real.exp ((u j - c) / h) ≤ ∑ _j : Fin (n + 1), (1 : ℝ) :=
          sum_le_sum fun j _ => Real.exp_le_one_iff.2 (hle j)
      _ = n + 1 := by simp

private theorem lim {n : ℕ} (u : Fin (n + 1) → ℝ) (c : ℝ) (l : Filter ℝ) (hl : l ≤ 𝓝 0)
    (hev : ∀ᶠ h in l, h ≠ 0 ∧ ∀ j, (u j - c) / h ≤ 0) (hj : ∃ j, u j = c) :
    Tendsto (fun h : ℝ => h * Real.log (∑ j, Real.exp (u j / h))) l (𝓝 c) := by
  have hg : Tendsto (fun h : ℝ => h * Real.log (∑ j, Real.exp ((u j - c) / h))) l (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ => |h| * Real.log (n + 1)) l (𝓝 0) := by
      have : Tendsto (fun h : ℝ => |h| * Real.log (n + 1)) (𝓝 0) (𝓝 (|0| * Real.log (n + 1))) :=
        (continuous_abs.mul continuous_const).tendsto 0
      simpa using this.mono_left hl
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hev] with h hh
    obtain ⟨b1, b2⟩ := tbounds u c h hj hh.2
    rw [Real.norm_eq_abs, abs_mul]
    have l0 : 0 ≤ Real.log (∑ j, Real.exp ((u j - c) / h)) := Real.log_nonneg b1
    have l1 : Real.log (∑ j, Real.exp ((u j - c) / h)) ≤ Real.log (n + 1) :=
      Real.log_le_log (by linarith) b2
    rw [abs_of_nonneg l0]
    exact mul_le_mul_of_nonneg_left l1 (abs_nonneg h)
  have := hg.const_add c
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [hev] with h hh
  exact (ident u c h hh.1).symm

theorem OMA.solution : type_of% @OMA.S_mo_263670.main := by
  intro n u
  set M := univ.sup' univ_nonempty u
  set m := univ.inf' univ_nonempty u
  have hM : ∃ j, u j = M := by
    obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin (n + 1))) u
    exact ⟨j, hj.symm⟩
  have hm : ∃ j, u j = m := by
    obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin (n + 1))) u
    exact ⟨j, hj.symm⟩
  refine ⟨fun h hh => ident u M h hh.ne', fun h hh => ident u m h hh.ne, ?_, ?_⟩
  · refine lim u M _ nhdsWithin_le_nhds ?_ hM
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    refine ⟨hh.ne', fun j => div_nonpos_of_nonpos_of_nonneg ?_ hh.le⟩
    linarith [le_sup' u (mem_univ j)]
  · refine lim u m _ nhdsWithin_le_nhds ?_ hm
    filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
    refine ⟨hh.ne, fun j => div_nonpos_of_nonneg_of_nonpos ?_ hh.le⟩
    linarith [inf'_le u (mem_univ j)]
