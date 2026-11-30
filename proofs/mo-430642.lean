import OMAStatements.S_mo_430642
import Mathlib

open OMA.S_mo_430642

lemma OMA.pre_diff (n : ℕ) : ∀ t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 →
    ∃ x ∈ preCantorSet n, x - t ∈ preCantorSet n := by
  induction n with
  | zero =>
    intro t ht
    simp only [preCantorSet_zero, Set.mem_Icc] at ht ⊢
    by_cases h : 0 ≤ t
    · exact ⟨1, ⟨by norm_num, le_refl _⟩, by linarith [ht.2], by linarith⟩
    · exact ⟨0, ⟨le_refl _, by norm_num⟩, by linarith, by linarith [ht.1]⟩
  | succ n ih =>
    intro t ht
    rw [preCantorSet_succ]
    simp only [Set.mem_Icc] at ht
    by_cases h1 : t ≤ -1 / 3
    · obtain ⟨x, hx, hy⟩ := ih (3 * t + 2) ⟨by linarith [ht.1], by linarith⟩
      refine ⟨x / 3, Or.inl ⟨x, hx, rfl⟩, Or.inr ⟨x - (3 * t + 2), hy, ?_⟩⟩
      ring
    · by_cases h2 : t ≤ 1 / 3
      · obtain ⟨x, hx, hy⟩ := ih (3 * t) ⟨by linarith, by linarith⟩
        refine ⟨x / 3, Or.inl ⟨x, hx, rfl⟩, Or.inl ⟨x - 3 * t, hy, ?_⟩⟩
        ring
      · obtain ⟨x, hx, hy⟩ := ih (3 * t - 2) ⟨by linarith, by linarith [ht.2]⟩
        refine ⟨(2 + x) / 3, Or.inr ⟨x, hx, rfl⟩, Or.inl ⟨x - (3 * t - 2), hy, ?_⟩⟩
        ring

lemma OMA.cantor_diff (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ x ∈ cantorSet, x - t ∈ cantorSet := by
  let K : ℕ → Set ℝ := fun n => preCantorSet n ∩ (fun x => x - t) ⁻¹' preCantorSet n
  have hne : (⋂ i, K i).Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    · intro i x hx
      exact ⟨preCantorSet_antitone (Nat.le_succ i) hx.1, preCantorSet_antitone (Nat.le_succ i) hx.2⟩
    · intro i
      obtain ⟨x, hx, hy⟩ := OMA.pre_diff i t ht
      exact ⟨x, hx, hy⟩
    · apply IsCompact.of_isClosed_subset isCompact_Icc
      · exact (isClosed_preCantorSet 0).inter
          ((isClosed_preCantorSet 0).preimage (continuous_id.sub continuous_const))
      · intro x hx
        exact hx.1
    · intro i
      exact (isClosed_preCantorSet i).inter
        ((isClosed_preCantorSet i).preimage (continuous_id.sub continuous_const))
  obtain ⟨x, hx⟩ := hne
  rw [Set.mem_iInter] at hx
  refine ⟨x, ?_, ?_⟩
  · exact Set.mem_iInter.2 fun i => (hx i).1
  · exact Set.mem_iInter.2 fun i => (hx i).2

lemma OMA.ud_mono {S T : Set ℝ} (h : S ⊆ T) : unequalDistances S ⊆ unequalDistances T := by
  rintro t ⟨x, hx, y, hy, hne, rfl⟩
  exact ⟨x, h hx, y, h hy, hne, rfl⟩

lemma OMA.ud_Ioo : Set.Ioo (0 : ℝ) 1 ⊆ unequalDistances (Set.Ioo (0 : ℝ) 1) := by
  intro t ht
  simp only [Set.mem_Ioo] at ht
  refine ⟨(1 + t) / 2, ⟨by linarith, by linarith⟩, (1 - t) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · intro h
    linarith
  · have : (1 + t) / 2 - (1 - t) / 2 = t := by ring
    rw [this, abs_of_pos ht.1]

lemma OMA.stage_sup (n : ℕ) : Set.Ioo (0 : ℝ) 1 ⊆ stage (n + 2) := by
  induction n with
  | zero =>
    intro t ht
    simp only [Set.mem_Ioo] at ht
    obtain ⟨x, hx, hy⟩ := OMA.cantor_diff t ⟨by linarith, by linarith⟩
    show t ∈ unequalDistances (stage 1)
    refine ⟨x, hx, x - t, hy, ?_, ?_⟩
    · intro h
      linarith
    · have : x - (x - t) = t := by ring
      rw [this, abs_of_pos ht.1]
  | succ n ih =>
    show Set.Ioo (0 : ℝ) 1 ⊆ unequalDistances (stage (n + 2))
    exact OMA.ud_Ioo.trans (OMA.ud_mono ih)

lemma OMA.sub_limit : Set.Ioo (0 : ℝ) 1 ⊆ limitSet := by
  intro t ht
  unfold limitSet
  rw [Filter.liminf_eq_iSup_iInf_of_nat]
  simp only [Set.iSup_eq_iUnion, Set.iInf_eq_iInter, Set.mem_iUnion, Set.mem_iInter]
  refine ⟨2, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm]
  exact OMA.stage_sup k ht

theorem OMA.solution : type_of% @OMA.S_mo_430642.main := by
  refine ⟨?_, ⟨1 / 2, OMA.sub_limit ⟨by norm_num, by norm_num⟩⟩⟩
  have h := MeasureTheory.measure_mono (μ := MeasureTheory.volume) OMA.sub_limit
  rw [Real.volume_Ioo] at h
  refine lt_of_lt_of_le ?_ h
  simp
