import OMAStatements.S_mo_467391
import Mathlib

/-!
# mo-467391: Fourier decay does not force pointwise continuity of a chosen representative

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/467391

Proof sketch.
* The integrand vanishes off `{0}`, a Lebesgue-null set, so it is almost everywhere `0`
  and its integral is `0`.
* `f` is not continuous: `f 0 = 1`, but `f (1 / (n + 1)) = 0` for all `n` while
  `1 / (n + 1) → 0`, so continuity would give `f 0 = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  intro f
  have hf : ∀ x, f x = if x = 0 then 1 else 0 := fun x => rfl
  refine ⟨fun ξ => ?_, ?_⟩
  · apply MeasureTheory.integral_eq_zero_of_ae
    have h0 : ({0}ᶜ : Set ℝ) ∈ MeasureTheory.ae (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
      MeasureTheory.compl_mem_ae_iff.mpr (by simp)
    filter_upwards [h0] with x hx
    have hx' : x ≠ 0 := hx
    simp [hf, hx']
  · intro hc
    have h := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 : (f ∘ fun n : ℕ => 1 / ((n : ℝ) + 1)) = fun _ => (0 : ℝ) := by
      funext n
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simp [Function.comp, hf, hn]
    rw [h2] at h
    have h3 := tendsto_nhds_unique h tendsto_const_nhds
    simp [hf] at h3
