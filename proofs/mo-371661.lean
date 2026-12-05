import OMAStatements.S_mo_371661
import Mathlib
open OMA.S_mo_371661 Filter
private theorem smallSum {K I : Type*} [NormedField K] [IsUltrametricDist K] (f : I → K) (s : Finset I) {r : ℝ} (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (h _ (by simp)) (ih (fun i hi => h i (by simp [hi]))))
theorem OMA.solution : type_of% @OMA.S_mo_371661.main := by
  classical
  intro K _ _ n _ a x ha hx hs
  let f := fun i : Index n => a i * ∏ j, x j ^ i j
  have hn (i) : f i ≠ 0 ↔ a i ≠ 0 := by simp [f, Finset.prod_ne_zero_iff, hx]
  obtain ⟨u, hu⟩ := ha
  have hp := norm_pos_iff.mpr ((hn u).2 hu)
  have he := hs.summable.tendsto_cofinite_zero.eventually (Metric.ball_mem_nhds (0 : K) hp)
  have hfin : {i | ¬ ‖f i‖ < ‖f u‖}.Finite := by simpa [Metric.mem_ball, dist_zero_right, Filter.eventually_cofinite, f] using he
  have hs' : Tendsto (fun s : Finset (Index n) => ∑ i ∈ s, f i) atTop (nhds 0) := hs
  obtain ⟨b,hb⟩ := eventually_atTop.1 (hs'.eventually (Metric.ball_mem_nhds _ hp))
  let s := insert u (b ∪ hfin.toFinset)
  have hu' : u ∈ s := by simp [s]
  obtain ⟨i,hi,hm⟩ := s.exists_max_image (fun j => ‖f j‖) ⟨u,hu'⟩
  have hall (t) : ‖f t‖ ≤ ‖f i‖ := by
    by_cases ht : t ∈ s
    · exact hm t ht
    · have : t ∉ hfin.toFinset := fun h => ht (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      exact (lt_of_not_ge (by simpa using this)).le.trans (hm u hu')
  have hpi := hp.trans_le (hall u)
  have hex : ∃ k ∈ s.erase i, ‖f k‖ = ‖f i‖ := by
    by_contra! h
    have hv := smallSum f (s.erase i) hpi (fun k hk => lt_of_le_of_ne (hall k) (h k hk))
    have ht : b ⊆ s := fun k hk => by simp [s,hk]
    have hz : ‖∑ k ∈ s, f k‖ < ‖f u‖ := by simpa [Metric.mem_ball, dist_zero_right] using hb s ht
    have eqn := Finset.add_sum_erase s f hi
    have e : f i = (∑ k ∈ s, f k) + -(∑ k ∈ s.erase i, f k) := by rw [← eqn]; abel
    exact (lt_irrefl ‖f i‖) (calc ‖f i‖ = _ := congrArg norm e
      _ ≤ _ := IsUltrametricDist.norm_add_le_max ..
      _ < _ := max_lt (hz.trans_le (hall u)) (by simpa using hv))
  obtain ⟨k,hk,heq⟩ := hex
  have ai := (hn i).1 (norm_pos_iff.mp hpi)
  have ak := (hn k).1 (norm_pos_iff.mp (heq.symm ▸ hpi))
  have formula (t) (ht : a t ≠ 0) : level (height ∘ x) (liftPt a t) = -Real.log ‖f t‖ := by
    simp only [level, liftPt, Function.comp_apply, height, f, norm_mul, norm_prod, norm_pow, mul_neg, Finset.sum_neg_distrib]
    have hpows : ∀ j : Fin n, ‖x j‖ ^ t j ≠ 0 := fun j => pow_ne_zero _ (norm_ne_zero_iff.mpr (hx j))
    rw [Real.log_mul (norm_ne_zero_iff.mpr ht) (Finset.prod_ne_zero_iff.mpr (fun j _ => hpows j))]
    rw [Real.log_prod (fun j _ => hpows j)]
    simp only [Real.log_pow, neg_add_rev]
    ring
  refine ⟨i,k,(Finset.mem_erase.mp hk).1.symm,ai,ak,?_,?_⟩
  · rw [formula i ai, formula k ak, heq]
  · intro t ht
    rw [formula i ai, formula t ht]
    exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr ((hn t).2 ht)) (hall t))
