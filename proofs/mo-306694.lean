import OMAStatements.S_mo_306694
import Mathlib

open OMA.S_mo_306694 in
theorem OMA.solution : type_of% @OMA.S_mo_306694.main := by
  intro j
  fin_cases j
  · refine ⟨⟨⟨2, by decide, by decide, by unfold HasLength traj; decide⟩, ?_⟩,
      ⟨⟨by decide, by decide, by unfold HasLength traj; decide⟩, ?_⟩⟩
    · rintro a ⟨b, hb0, hba, hl⟩
      by_contra h
      push_neg at h
      have h' : a < 3 := h.trans_le (by decide)
      interval_cases a <;> interval_cases b <;> revert hl <;> unfold HasLength traj <;> decide
    · rintro b ⟨hb0, hba, hl⟩
      by_contra h
      push_neg at h
      have h' : b < 2 := h.trans_le (by decide)
      have hA : recA ⟨0, by decide⟩ = 3 := by decide
      rw [hA] at hl
      interval_cases b <;> revert hl <;> unfold HasLength traj <;> decide
  · refine ⟨⟨⟨3, by decide, by decide, by unfold HasLength traj; decide⟩, ?_⟩,
      ⟨⟨by decide, by decide, by unfold HasLength traj; decide⟩, ?_⟩⟩
    · rintro a ⟨b, hb0, hba, hl⟩
      by_contra h
      push_neg at h
      have h' : a < 5 := h.trans_le (by decide)
      interval_cases a <;> interval_cases b <;> revert hl <;> unfold HasLength traj <;> decide
    · rintro b ⟨hb0, hba, hl⟩
      by_contra h
      push_neg at h
      have h' : b < 3 := h.trans_le (by decide)
      have hA : recA ⟨1, by decide⟩ = 5 := by decide
      rw [hA] at hl
      interval_cases b <;> revert hl <;> unfold HasLength traj <;> decide
  · refine ⟨⟨⟨4, by decide, by decide, by unfold HasLength traj; decide⟩, ?_⟩,
      ⟨⟨by decide, by decide, by unfold HasLength traj; decide⟩, ?_⟩⟩
    · rintro a ⟨b, hb0, hba, hl⟩
      by_contra h
      push_neg at h
      have h' : a < 11 := h.trans_le (by decide)
      interval_cases a <;> interval_cases b <;> revert hl <;> unfold HasLength traj <;> decide
    · rintro b ⟨hb0, hba, hl⟩
      by_contra h
      push_neg at h
      have h' : b < 4 := h.trans_le (by decide)
      have hA : recA ⟨2, by decide⟩ = 11 := by decide
      rw [hA] at hl
      interval_cases b <;> revert hl <;> unfold HasLength traj <;> decide
  · refine ⟨⟨⟨7, by decide, by decide, by unfold HasLength traj; decide⟩, ?_⟩,
      ⟨⟨by decide, by decide, by unfold HasLength traj; decide⟩, ?_⟩⟩
    · rintro a ⟨b, hb0, hba, hl⟩
      by_contra h
      push_neg at h
      have h' : a < 11 := h.trans_le (by decide)
      interval_cases a <;> interval_cases b <;> revert hl <;> unfold HasLength traj <;> decide
    · rintro b ⟨hb0, hba, hl⟩
      by_contra h
      push_neg at h
      have h' : b < 7 := h.trans_le (by decide)
      have hA : recA ⟨3, by decide⟩ = 11 := by decide
      rw [hA] at hl
      interval_cases b <;> revert hl <;> unfold HasLength traj <;> decide
  · refine ⟨⟨⟨12, by decide, by decide, by unfold HasLength traj; decide⟩, ?_⟩,
      ⟨⟨by decide, by decide, by unfold HasLength traj; decide⟩, ?_⟩⟩
    · rintro a ⟨b, hb0, hba, hl⟩
      by_contra h
      push_neg at h
      have h' : a < 19 := h.trans_le (by decide)
      interval_cases a <;> interval_cases b <;> revert hl <;> unfold HasLength traj <;> decide
    · rintro b ⟨hb0, hba, hl⟩
      by_contra h
      push_neg at h
      have h' : b < 12 := h.trans_le (by decide)
      have hA : recA ⟨4, by decide⟩ = 19 := by decide
      rw [hA] at hl
      interval_cases b <;> revert hl <;> unfold HasLength traj <;> decide
