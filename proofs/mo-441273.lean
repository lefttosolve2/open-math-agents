import OMAStatements.S_mo_441273

/-!
Disproof of the formal statement: the standard cutoff `w v t = ψ (t - v)` with `Y = 1`
(where `ψ` is a smooth step from 1 on `(-∞, 0]` to 0 on `[1, ∞)`) satisfies `Cutoff 1 w`,
but `deriv (fun x => w x (v + s)) v = -ψ' s` does not decay in `v`, so no bound `C / v` holds.
-/

namespace MO441273
open OMA.S_mo_441273 Set
open scoped ContDiff

noncomputable def ψ (s : ℝ) : ℝ := Real.smoothTransition (1 - s)

lemma ψ_contDiff : ContDiff ℝ ∞ ψ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma ψ_of_nonpos {s : ℝ} (hs : s ≤ 0) : ψ s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma ψ_of_ge {s : ℝ} (hs : 1 ≤ s) : ψ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma ψ_iter_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖iteratedDeriv n ψ x‖ ≤ C := by
  have hc : Continuous (iteratedDeriv n ψ) :=
    ψ_contDiff.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 1 + 1, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have := hC x hx
    have := le_max_left C 1
    linarith
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · have hev : ψ =ᶠ[nhds x] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact ψ_of_nonpos (le_of_lt hy)
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
      have := le_max_right C 1
      split_ifs <;> simp; linarith
    · have hev : ψ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact ψ_of_ge (le_of_lt hy)
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
      have := le_max_right C 1
      split_ifs <;> simp <;> linarith

noncomputable def w (v t : ℝ) : ℝ := ψ (t - v)

lemma w_cutoff : Cutoff 1 w := by
  refine ⟨fun v => ?_, fun t => ?_, fun v t _ htv => ?_, fun v t ht => ?_, fun n => ?_⟩
  · exact ψ_contDiff.comp (contDiff_id.sub contDiff_const)
  · exact ψ_contDiff.comp (contDiff_const.sub contDiff_id)
  · exact ψ_of_nonpos (by linarith)
  · exact ψ_of_ge (by linarith)
  · obtain ⟨C, hC, h⟩ := ψ_iter_bound n
    refine ⟨C, hC, fun v t => ?_⟩
    have : iteratedDeriv n (w v) t = iteratedDeriv n ψ (t - v) := by
      have hw : w v = fun z => ψ (z - v) := rfl
      rw [hw]
      exact congrFun (iteratedDeriv_comp_sub_const n ψ v) t
    rw [this, one_pow, div_one]
    exact h _

theorem disproof : ¬ (∀ (Y : ℝ), 0 < Y → ∀ w : ℝ → ℝ → ℝ, Cutoff Y w →
    ∃ C : ℝ, 0 < C ∧ ∀ v t : ℝ, 1 < v → ‖deriv (fun x => w x t) v‖ ≤ C / v) := by
  intro H
  obtain ⟨C, hC, h⟩ := H 1 one_pos w w_cutoff
  obtain ⟨s, -, hs⟩ := exists_deriv_eq_slope ψ (zero_lt_one' ℝ)
    ψ_contDiff.continuous.continuousOn
    (fun x _ => (ψ_contDiff.differentiable (by simp)).differentiableAt.differentiableWithinAt)
  rw [ψ_of_ge le_rfl, ψ_of_nonpos le_rfl] at hs
  have hd : ∀ v, deriv (fun x => w x (v + s)) v = -deriv ψ s := by
    intro v
    have := deriv_comp_const_sub (f := ψ) (a := v + s) (x := v)
    simpa [w] using this
  have h1 := h (C + 2) (C + 2 + s) (by linarith)
  rw [hd, hs] at h1
  norm_num at h1
  rw [le_div_iff₀ (by linarith)] at h1
  linarith

end MO441273

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441273.main) := MO441273.disproof
