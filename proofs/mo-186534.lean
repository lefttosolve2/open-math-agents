import OMAStatements.S_mo_186534
import Mathlib

open OMA.S_mo_186534 Set MeasureTheory

theorem elig_eq (L : ℝ) (h₂ : 2 < L) (h₃ : L < 3) : eligible L = Ico 0 (L-2) ∪ Ioc 1 (L-1) := by
  ext x
  simp only [eligible, Set.mem_sep_iff, Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, h1⟩, y, ⟨hy0, hy1⟩, h | h⟩
    · right; exact ⟨by linarith, h1⟩
    · left; exact ⟨h0, by linarith⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨⟨h0, by linarith⟩, L-1, ⟨by linarith, le_refl _⟩, Or.inr (by linarith)⟩
    · exact ⟨⟨by linarith, h1⟩, 0, ⟨le_refl _, by linarith⟩, Or.inl (by linarith)⟩

theorem OMA.solution : type_of% @OMA.S_mo_186534.main := by
  intro L h₂ h₃
  refine ⟨elig_eq L h₂ h₃, ?_⟩
  have hd : Disjoint (Ico (0:ℝ) (L-2)) (Ioc 1 (L-1)) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hx⟩ ⟨hx', _⟩
    linarith
  rw [elig_eq L h₂ h₃, measure_union hd measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  congr 1
  ring
