import OMAStatements.S_mo_362481
import Mathlib

/-!
Counterexample. Let f x = 0 for x ≤ 0 and f x = 1 otherwise; f is measurable and f ∘ f = f.
Put P 0 = id and P t = deterministic f for t ≠ 0: a Markov semigroup. With φ = sin and t = 1,
x ↦ ∫ sin d(P 1 x) = sin (f x) jumps from 0 to sin 1 at 0, so it is not even continuous.
-/

open ProbabilityTheory MeasureTheory in
open scoped NNReal in
open Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362481.main) := by
  intro H
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ, f = fun x => if x ≤ 0 then 0 else 1 := ⟨_, rfl⟩
  have hf : Measurable f := by
    rw [hfdef]
    exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hff : ∀ x, f (f x) = f x := by
    intro x
    rw [hfdef]
    by_cases hx : x ≤ 0
    · norm_num [hx]
    · norm_num [hx]
  have hf0 : f 0 = 0 := by rw [hfdef]; norm_num
  have hf1 : ∀ x : ℝ, 0 < x → f x = 1 := by
    intro x hx
    rw [hfdef]
    dsimp only
    rw [if_neg (not_le.mpr hx)]
  obtain ⟨P, hP⟩ : ∃ P : ℝ≥0 → Kernel ℝ ℝ,
      ∀ t, P t = if t = 0 then Kernel.id else Kernel.deterministic f hf := ⟨_, fun _ => rfl⟩
  have hMarkov : ∀ t, IsMarkovKernel (P t) := by
    intro t
    rw [hP t]
    split_ifs <;> infer_instance
  have hP0 : P 0 = Kernel.id := by rw [hP 0, if_pos rfl]
  have hsemi : ∀ s t, P (s + t) = (P s).comp (P t) := by
    intro s t
    simp only [hP]
    by_cases hs : s = 0
    · simp [hs]
    by_cases ht : t = 0
    · simp [ht]
    have hst : s + t ≠ 0 :=
      pos_iff_ne_zero.mp (add_pos_of_pos_of_nonneg (pos_iff_ne_zero.mpr hs) zero_le)
    rw [if_neg hst, if_neg hs, if_neg ht, Kernel.deterministic_comp_deterministic]
    ext x : 1
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply, Function.comp_apply, hff]
  have key := H P hMarkov hP0 hsemi Real.sin ⟨1, Real.abs_sin_le_one⟩ ⟨1, Real.lipschitzWith_sin⟩
    Real.differentiable_sin 1 one_pos
  have hg : ∀ x, ∫ y, Real.sin y ∂(P 1 x) = Real.sin (f x) := by
    intro x
    rw [hP 1, if_neg one_ne_zero, Kernel.deterministic_apply, integral_dirac]
  have e : (fun x => ∫ y, Real.sin y ∂(P 1 x)) = fun x => Real.sin (f x) := funext hg
  rw [e] at key
  have h2 : Tendsto (fun x => Real.sin (f x)) (𝓝[>] 0) (𝓝 (Real.sin (f 0))) :=
    (key.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun x => Real.sin (f x)) (𝓝[>] 0) (𝓝 (Real.sin 1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hf1 x hx]
  have h3 := tendsto_nhds_unique h2 h1
  rw [hf0, Real.sin_zero] at h3
  have h4 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  linarith
