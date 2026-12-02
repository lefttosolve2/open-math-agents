import OMAStatements.S_mo_359368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_359368.main := by
  have hneg : (-1 : ℤ) ∈ (⊥ : SaturatedSubmonoid ℤ) := by
    rw [SaturatedSubmonoid.bot_def,
      Submonoid.mem_saturation_iff]
    exact ⟨-1, by simp⟩
  have h2 : (-2 : ℤ) ∈ OMA.S_mo_359368.differences (⊥ : SaturatedSubmonoid ℤ).toSubmonoid := by
    apply Ideal.subset_span
    exact ⟨-1, hneg, by norm_num⟩
  refine ⟨fun R _ => ⟨?_, Submonoid.gc_saturation R⟩, ?_, ?_⟩
  · intro S I
    constructor
    · intro h x hx
      exact h (Ideal.subset_span ⟨x, hx, rfl⟩)
    · intro h
      rw [OMA.S_mo_359368.differences, Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact h hx
  · intro hgc
    have := (hgc ⊥ ⊥).2 bot_le h2
    rw [Ideal.mem_bot] at this
    norm_num at this
  · intro hgc
    have hle : Ideal.span {(2 : ℤ)} ≤
        OMA.S_mo_359368.differences (⊥ : SaturatedSubmonoid ℤ).toSubmonoid := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      have := (Ideal.neg_mem_iff _).2 h2
      simpa using this
    have h := (hgc _ ⊥).2 hle
    have h3 : (3 : ℤ) ∈ (OMA.S_mo_359368.onePlus (Ideal.span {(2 : ℤ)})).saturation := by
      apply Submonoid.le_toSubmonoid_saturation
      show (3 : ℤ) - 1 ∈ Ideal.span {(2 : ℤ)}
      exact Ideal.subset_span (by norm_num)
    have h4 := h h3
    rw [SaturatedSubmonoid.bot_def,
      Submonoid.mem_saturation_iff] at h4
    obtain ⟨y, hy⟩ := h4
    rw [Submonoid.mem_bot] at hy
    omega

