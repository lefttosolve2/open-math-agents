import OMAStatements.S_mo_450952
open OMA.S_mo_450952
open Set Metric MeasureTheory
open scoped ENNReal

lemma oma450952_select {X : Type} [MetricSpace X] {s : ℝ} (hs : 0 < s)
    (T : Finset X) :
    ∃ F : Finset X, (↑F : Set X).PairwiseDisjoint (fun x => ball x s) ∧
      ∀ x ∈ T, ∃ y ∈ F, dist x y < 2 * s := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      exact ⟨∅, by simp, by simp⟩
  | @insert a T ha ih =>
      obtain ⟨F, hF, hcover⟩ := ih
      by_cases h : ∃ y ∈ F, dist a y < 2 * s
      · refine ⟨F, hF, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h
        · exact hcover x hx
      · have hd : ∀ y ∈ F, Disjoint (ball a s) (ball y s) := by
          intro y hy
          refine Set.disjoint_left.mpr ?_
          intro z hz hz'
          have hza := mem_ball.mp hz
          have hzy := mem_ball.mp hz'
          have ht := dist_triangle a z y
          rw [dist_comm a z] at ht
          exact h ⟨y, hy, by linarith⟩
        refine ⟨insert a F, ?_, ?_⟩
        · intro x hx y hy hxy
          change x ∈ insert a F at hx
          change y ∈ insert a F at hy
          rcases Finset.mem_insert.mp hx with hxa | hxF
          · subst x
            rcases Finset.mem_insert.mp hy with hya | hyF
            · exact (hxy hya.symm).elim
            · exact hd y hyF
          · rcases Finset.mem_insert.mp hy with hya | hyF
            · subst y
              exact (hd x hxF).symm
            · exact hF hxF hyF hxy
        · intro x hx
          rcases Finset.mem_insert.mp hx with hxa | hxT
          · subst x
            refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
            rw [dist_self]
            linarith
          · obtain ⟨y, hy, hxy⟩ := hcover x hxT
            exact ⟨y, Finset.mem_insert_of_mem hy, hxy⟩

theorem OMA.solution : type_of% @OMA.S_mo_450952.main := by
  classical
  intro X _ _ _ _ μ _ n δ R hμ hδ hR hb C hC hCtop hexpand l hl hlC r hr hrR
  obtain ⟨s, hs, hsr, hsC⟩ := hexpand r hr
  have hall : (univ : Set X) ⊆ ⋃ x : X, ball x s := by
    intro x hx
    exact mem_iUnion.mpr ⟨x, mem_ball_self hs⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => ball x s) (fun _ => isOpen_ball) hall
  obtain ⟨F, hF, hnear⟩ := oma450952_select hs T
  have hcov : (univ : Set X) ⊆ ⋃ y ∈ F, ball y (3 * s) := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hT hx)
    obtain ⟨haF, hxa⟩ := mem_iUnion.mp ha
    obtain ⟨y, hy, hay⟩ := hnear a haF
    refine mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, mem_ball.mpr ?_⟩⟩
    have ht := dist_triangle x a y
    have hxa' := mem_ball.mp hxa
    linarith
  have hmeasure : μ univ ≤ C * ∑ y ∈ F, μ (ball y s) := calc
    μ univ ≤ μ (⋃ y ∈ F, ball y (3 * s)) := measure_mono hcov
    _ ≤ ∑ y ∈ F, μ (ball y (3 * s)) := measure_biUnion_finset_le F _
    _ ≤ ∑ y ∈ F, C * μ (ball y s) := Finset.sum_le_sum (fun y _ => hsC y)
    _ = _ := (Finset.mul_sum ..).symm
  have hC0 : C ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hC)
  have hstrict : l * μ univ < μ univ * C⁻¹ := by
    rw [mul_comm l]
    exact ENNReal.mul_lt_mul_right hμ (measure_ne_top μ _) hlC
  refine ⟨s, hs, hsr, F, hF, hstrict.trans_le ?_⟩
  calc
    μ univ * C⁻¹ ≤ (C * ∑ y ∈ F, μ (ball y s)) * C⁻¹ := by gcongr
    _ = _ := by
      rw [mul_comm C, mul_assoc, ENNReal.mul_inv_cancel hC0 hCtop.ne, mul_one]
