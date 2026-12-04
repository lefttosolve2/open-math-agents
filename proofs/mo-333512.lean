import OMAStatements.S_mo_333512

namespace OMA.P_mo_333512

open OMA.S_mo_333512 MeasureTheory Function

theorem solution : ∀ (n : ℕ) (ι : Type*) (s : ι → Set (EuclideanSpace ℝ (Fin n))),
    (∀ i, IsClosed (s i)) → Pairwise (Disjoint on s) →
    Set.Countable {i | 0 < MeasureTheory.volume (s i)} ∧
    (¬ Set.Countable (Set.univ : Set ι) → ¬ Set.Countable {i | MeasureTheory.volume (s i) = 0}) := by
  intro n ι s hclosed hdisj
  have hcount : Set.Countable {i | 0 < MeasureTheory.volume (s i)} := by
    have hmeas : ∀ i, MeasurableSet (s i) := fun i => (hclosed i).measurableSet
    have hsub : {i | 0 < MeasureTheory.volume (s i)} ⊆
        ⋃ k : ℕ, ⋃ m : ℕ, {i | (1 / ((m : ENNReal) + 1)) ≤
          MeasureTheory.volume (s i ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ))} := by
      intro i hi
      simp only [Set.mem_setOf_eq] at hi
      have hunion : s i = ⋃ k : ℕ, (s i ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
        constructor
        · intro hx
          obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
          exact ⟨k, hx, hk⟩
        · rintro ⟨_, hx, _⟩; exact hx
      have hpos_k : ∃ k : ℕ, 0 < MeasureTheory.volume (s i ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)) := by
        by_contra hall
        push_neg at hall
        have h0 : MeasureTheory.volume (s i) = 0 := by
          rw [hunion]
          exact measure_iUnion_null fun k => le_antisymm (hall k) bot_le
        exact hi.ne' h0
      obtain ⟨k, hk⟩ := hpos_k
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 / ((m : ENNReal) + 1)) ≤
          MeasureTheory.volume (s i ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)) := by
        set v := MeasureTheory.volume (s i ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ))
        by_cases hv : v = ⊤
        · exact ⟨0, by rw [hv]; exact le_top⟩
        · have hv_pos : 0 < v.toReal := ENNReal.toReal_pos hk.ne' hv
          obtain ⟨m, hm⟩ := exists_nat_gt (1 / v.toReal)
          refine ⟨m, ?_⟩
          have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hle : 1 / ((m : ℝ) + 1) ≤ v.toReal := by
            rw [div_le_iff₀ hmpos]
            have h1 : 1 < v.toReal * (m : ℝ) := by
              have := (div_lt_iff₀ hv_pos).mp hm
              linarith
            nlinarith
          have hof : ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ v := by
            rw [← ENNReal.ofReal_toReal hv]
            exact ENNReal.ofReal_le_ofReal hle
          have heq : ENNReal.ofReal (1 / ((m : ℝ) + 1)) = 1 / ((m : ENNReal) + 1) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos hmpos, one_div,
              ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one,
              ENNReal.ofReal_natCast, ENNReal.ofReal_one]
          rwa [heq] at hof
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨m, hm⟩⟩
    refine Set.Countable.mono hsub (Set.countable_iUnion fun k => Set.countable_iUnion fun m => ?_)
    have hfin : {i | (1 / ((m : ENNReal) + 1)) ≤
        MeasureTheory.volume (s i ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ))}.Finite := by
      by_contra hinf
      have hball_lt : MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)) < ⊤ :=
        ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ) |>.measure_lt_top
      set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)
      set N : ℕ := Nat.ceil ((MeasureTheory.volume B).toReal * ((m : ℝ) + 1)) + 1
      obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
      have hsum_le : ∑ i ∈ F, MeasureTheory.volume (s i ∩ B) ≤ MeasureTheory.volume B := by
        rw [← measure_biUnion_finset]
        · exact measure_mono (Set.iUnion₂_subset fun i _ => Set.inter_subset_right)
        · intro i _ j _ hij
          exact (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
        · intro i _
          exact (hmeas i).inter measurableSet_closedBall
      have hsum_ge : (N : ENNReal) * (1 / ((m : ENNReal) + 1)) ≤ ∑ i ∈ F, MeasureTheory.volume (s i ∩ B) := by
        calc
          (N : ENNReal) * (1 / ((m : ENNReal) + 1))
              = ∑ _i ∈ F, (1 / ((m : ENNReal) + 1)) := by rw [Finset.sum_const, hFcard, nsmul_eq_mul]
          _ ≤ ∑ i ∈ F, MeasureTheory.volume (s i ∩ B) :=
              Finset.sum_le_sum fun i hi => hFsub hi
      have hle := hsum_ge.trans hsum_le
      have htoReal := ENNReal.toReal_mono hball_lt.ne hle
      have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlhs : ((N : ENNReal) * (1 / ((m : ENNReal) + 1))).toReal = (N : ℝ) / ((m : ℝ) + 1) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, one_div, ENNReal.toReal_inv,
          ENNReal.toReal_add (ENNReal.natCast_ne_top m) ENNReal.one_ne_top,
          ENNReal.toReal_natCast, ENNReal.toReal_one, div_eq_mul_inv]
      rw [hlhs, div_le_iff₀ hmpos] at htoReal
      have hceil : (MeasureTheory.volume B).toReal * ((m : ℝ) + 1) ≤
          Nat.ceil ((MeasureTheory.volume B).toReal * ((m : ℝ) + 1)) := Nat.le_ceil _
      have hN : (N : ℝ) = (Nat.ceil ((MeasureTheory.volume B).toReal * ((m : ℝ) + 1)) : ℝ) + 1 := by
        simp [N]
      linarith
    exact hfin.countable
  refine ⟨hcount, fun huncount hzero => ?_⟩
  apply huncount
  have huniv : (Set.univ : Set ι) = {i | 0 < MeasureTheory.volume (s i)} ∪ {i | MeasureTheory.volume (s i) = 0} := by
    ext i
    simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, true_iff]
    exact (eq_or_lt_of_le (zero_le : 0 ≤ MeasureTheory.volume (s i))).symm.imp id Eq.symm
  rw [huniv]
  exact hcount.union hzero

end OMA.P_mo_333512

theorem OMA.solution : type_of% @OMA.S_mo_333512.main := OMA.P_mo_333512.solution
