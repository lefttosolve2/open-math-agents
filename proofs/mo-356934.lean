import OMAStatements.S_mo_356934

open OMA.S_mo_356934 Filter Topology

namespace OMA.P_mo_356934

private lemma invariant {Y : Type} {f : Interval → Y}
    (h : ∀ t, f (halve t) = f t) {t u : Interval}
    (hu : Relation.EqvGen halvingStep t u) : f t = f u := by
  induction hu with
  | rel a b hab =>
    change halve a = b at hab
    rw [← hab, h a]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

private lemma project_invariant (t : Interval) : project (halve t) = project t :=
  (Quotient.sound (Relation.EqvGen.rel t (halve t) rfl)).symm

private lemma separate : project origin ≠ project endpoint := by
  intro h
  let zeroTest (t : Interval) : Prop := (t : ℝ) = 0
  have hz (t : Interval) : zeroTest (halve t) = zeroTest t := by
    change ((t : ℝ) / 2 = 0) = ((t : ℝ) = 0)
    simp
  have ht := invariant hz (Quotient.exact h)
  have hzero : zeroTest origin := by rfl
  have hone : zeroTest endpoint := ht ▸ hzero
  change (1 : ℝ) = 0 at hone
  exact one_ne_zero hone

private noncomputable def seq (t : Interval) (n : ℕ) : Interval :=
  ⟨(t : ℝ) * (1 / 2 : ℝ) ^ n, by
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) _
    have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨mul_nonneg t.property.1 h0, mul_le_one₀ t.property.2 h0 h1⟩⟩

private lemma seq_tendsto (t : Interval) : Tendsto (seq t) atTop (𝓝 origin) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n : ℕ => (t : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 (0 : ℝ))
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (t : ℝ)

private lemma constant {Y : Type} [TopologicalSpace Y] [T1Space Y]
    (f : Interval → Y) (hf : Continuous f) (h : ∀ t, f (halve t) = f t)
    (t : Interval) : f t = f origin := by
  have hn (n : ℕ) : f (seq t n) = f t := by
    induction n with
    | zero =>
      have he : seq t 0 = t := Subtype.ext (by simp [seq])
      rw [he]
    | succ n ih =>
      have he : seq t (n+1) = halve (seq t n) := by
        apply Subtype.ext
        simp only [seq, halve, pow_succ]
        ring
      rw [he, h, ih]
  have ht : Tendsto (fun n => f (seq t n)) atTop (𝓝 (f origin)) :=
    (hf.tendsto origin).comp (seq_tendsto t)
  have ht' : Tendsto (fun _ : ℕ => f t) atTop (𝓝 (f origin)) := by
    simpa only [hn] using ht
  have hm : f origin ∈ ({f t} : Set Y) :=
    isClosed_singleton.mem_of_tendsto ht' (Filter.Eventually.of_forall (fun _ => Set.mem_singleton _))
  exact (Set.mem_singleton_iff.mp hm).symm

end OMA.P_mo_356934

theorem OMA.solution : type_of% @OMA.S_mo_356934.main := by
  open OMA.P_mo_356934 in
  refine ⟨continuous_id.isClosedEmbedding Function.injective_id, ?_, inferInstance,
    continuous_quotient_mk', project_invariant, ?_, separate, fun _ _ _ => constant, ?_⟩
  · have hc : Continuous halve :=
      (continuous_subtype_val.div_const (2 : ℝ)).subtype_mk (fun t => (halve t).property)
    exact hc.isClosedEmbedding (fun a b h => Subtype.ext (by
      have h' := congrArg Subtype.val h
      change (a : ℝ) / 2 = (b : ℝ) / 2 at h'
      linarith))
  · intro Y _ f hf h
    let g : HalvingQuotient → Y := Quotient.lift f (fun _ _ => invariant h)
    refine ⟨g, ⟨hf.quotient_lift _, fun _ => rfl⟩, ?_⟩
    intro g' hg'
    funext z
    refine Quotient.inductionOn z ?_
    exact hg'.2
  · intro inst
    exact separate (constant project continuous_quotient_mk' project_invariant endpoint).symm
