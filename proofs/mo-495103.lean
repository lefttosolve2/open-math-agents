import OMAStatements.S_mo_495103

namespace OMA.P495103
open OMA.S_mo_495103 Filter Set
open scoped ENNReal Pointwise Topology
abbrev X := lp (fun _ : ℕ => ℝ) 1
noncomputable def vec (n : ℕ) : X := lp.single 1 n (1 / ((n : ℝ) + 1))
noncomputable def coord (n : ℕ) : StrongDual ℝ X := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 n
lemma coord_weak : WeakStarPSummable 1 coord := by
  intro x
  exact lp.memℓp x
lemma vec_t_t : (fun n : ℕ => ‖vec n‖) = (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
  funext n
  simp [vec, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1))]
  positivity
lemma vec_tendsto : Tendsto vec atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, vec_t_t]
  exact tendsto_one_div_add_atTop_nhds_zero_nat
lemma finite_lim (s : Finset ℕ) : IsPLimited (𝕜 := ℝ) 1 ({0} ∪ vec '' (↑s : Set ℕ)) := by
  intro f hf
  have hm : ∀ s : Finset ℕ, Memℓp (fun n => ∑ i ∈ s, ‖f n (vec i)‖) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (zero_mem_ℓp' (α := ℕ) (E := fun _ => ℝ) (p := 1))
    | @insert a s ha ih =>
      convert (hf (vec a)).norm.add ih using 1 <;> simp [Finset.sum_insert, ha, funext_iff, Pi.add_apply]
  refine ⟨_, hm s, ?_⟩
  intro x hx n
  rcases hx with hx | hx
  · have : x = 0 := by simpa using hx
    subst x
    simpa using (Finset.sum_nonneg (fun i hi => norm_nonneg (f n (vec i))))
  · obtain ⟨i, hi, rfl⟩ := hx
    exact Finset.single_le_sum (f := fun i => ‖f n (vec i)‖) (fun i hi => norm_nonneg _) hi
lemma approximable : ∀ ε > (0 : ℝ), ∃ Hε : Set X,
    IsPLimited (𝕜 := ℝ) 1 Hε ∧ range vec ⊆ Hε + Metric.closedBall (0 : X) ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp vec_tendsto ε hε
  refine ⟨{0} ∪ vec '' (↑(Finset.range N) : Set ℕ), finite_lim _, ?_⟩
  rintro x ⟨i, rfl⟩
  rw [Set.mem_add]
  by_cases hi : i < N
  · refine ⟨vec i, Or.inr ⟨i, Finset.mem_range.mpr hi, rfl⟩, 0, ?_, by simp⟩
    simpa using le_of_lt hε
  · refine ⟨0, Or.inl (by simp), vec i, ?_, by simp⟩
    exact le_of_lt (hN i (Nat.le_of_not_gt hi))
lemma not_limited : ¬ IsPLimited (𝕜 := ℝ) 1 (range vec) := by
  intro h
  obtain ⟨α, hα, hdom⟩ := h coord coord_weak
  have hs : Summable (fun n => ‖α n‖) := by
    have hh := (memℓp_gen_iff (p := 1) (by norm_num)).mp hα
    simpa using hh
  have hharm : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ hs
    intro n
    have h := hdom (vec n) ⟨n, rfl⟩ n
    have hv : coord n (vec n) = (1 : ℝ) / ((n : ℝ) + 1) := by
      simp [coord, vec, lp.evalCLM]
    rw [hv, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    exact h.trans (le_abs_self (α n))
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa using hharm
end OMA.P495103

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495103.main.{0}) := by
  intro h
  exact OMA.P495103.not_limited (@h ℝ inferInstance OMA.P495103.X inferInstance inferInstance inferInstance 1 (by norm_num) (by norm_num)
    (Set.range OMA.P495103.vec)
    (Metric.isBounded_range_of_tendsto _ OMA.P495103.vec_tendsto) OMA.P495103.approximable)
