import OMAStatements.S_mo_495103

open scoped ENNReal Pointwise BigOperators
open OMA.S_mo_495103

universe v
private abbrev E₀ := ↥(lp (fun _ : ℕ => ℝ) 1)
private abbrev E := ULift.{v} E₀
private noncomputable def u (n : ℕ) : E.{v} := ULift.up (lp.single 1 n (1 / (n : ℝ)))
private lemma un (n : ℕ) : ‖u.{v} n‖ = 1 / (n : ℝ) := by
  rw [u, ULift.norm_up, lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
private lemma oneMem (a : ℕ → ℝ) : Memℓp a 1 ↔ Summable (fun i => ‖a i‖) := by
  simpa using (memℓp_gen_iff (p := 1) (f := a) (by simp))

private theorem bad : ¬ (type_of% @OMA.S_mo_495103.main.{v}) := by
  classical
  intro claim
  have ht : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hb : Bornology.IsBounded (Set.range u.{v}) := by
    obtain ⟨C,hC⟩ := ht.bddAbove_range
    apply (Metric.isBounded_iff_subset_closedBall 0).2
    refine ⟨C, ?_⟩
    rintro x ⟨n,rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, un] using hC (Set.mem_range_self n)
  have ha : ∀ ε : ℝ, 0 < ε → ∃ A : Set E.{v}, IsPLimited (𝕜 := ℝ) 1 A ∧ Set.range u ⊆ A + Metric.closedBall 0 ε := by
    intro ε he
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (ht.eventually_lt_const he)
    let s := Finset.range (N+1)
    refine ⟨u '' (s : Set ℕ), ?_, ?_⟩
    · intro f hf
      let g := fun i n : ℕ => ‖f n (u i)‖
      have hg (i) : Memℓp (g i) 1 := (hf (u i)).norm
      have hs (t : Finset ℕ) : Memℓp (∑ i ∈ t, g i) 1 := by
        induction t using Finset.induction_on with
        | empty => simp [oneMem]
        | @insert i t hi ih => simpa [hi] using (hg i).add ih
      refine ⟨_, hs s, ?_⟩
      rintro x ⟨i,hi,rfl⟩ n
      rw [Finset.sum_apply]
      exact Finset.single_le_sum (f := fun j => g j n) (fun j _ => norm_nonneg _) hi
    · rintro x ⟨i,rfl⟩
      by_cases h : i ∈ s
      · simpa using Set.add_mem_add (Set.mem_image_of_mem u h) (show (0 : E.{v}) ∈ Metric.closedBall 0 ε by simp [he.le])
      · have hi : N ≤ i := by simp only [s, Finset.mem_range] at h; omega
        have hz : u.{v} 0 = 0 := by apply ULift.ext; simp [u]
        have hz' : (0 : E.{v}) ∈ u '' (s : Set ℕ) := ⟨0, by simp [s], hz⟩
        have hu : u.{v} i ∈ Metric.closedBall 0 ε := by simpa [Metric.mem_closedBall, un] using (hN i hi).le
        simpa using Set.add_mem_add hz' hu
  have H := claim ℝ E.{v} 1 le_rfl (by simp) (Set.range u) hb ha
  let f : ℕ → StrongDual ℝ E.{v} := fun i => (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i).comp ContinuousLinearEquiv.ulift.toContinuousLinearMap
  have hf : WeakStarPSummable 1 f := fun x => lp.memℓp x.down
  obtain ⟨a,ham,hab⟩ := H f hf
  apply Real.not_summable_one_div_natCast
  apply ((oneMem a).mp ham).of_norm_bounded
  intro n
  have h := hab (u n) (Set.mem_range_self n) n
  change ‖((u.{v} n).down : ℕ → ℝ) n‖ ≤ a n at h
  simpa [u, lp.single_apply, Real.norm_eq_abs] using h.trans (le_abs_self (a n))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495103.main) := by
  exact bad
