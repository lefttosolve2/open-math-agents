import OMAStatements.S_mo_428001
import Mathlib
open OMA.S_mo_428001

theorem OMA.solution : type_of% @OMA.S_mo_428001.main := by
  intro E _ _ _ _ _ _ _ _ A hA
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hj : Continuous (J (E := E)) := WeakDual.continuous_of_continuous_eval fun f => f.continuous
  obtain ⟨r, hr⟩ := hA.subset_closedBall 0
  have ha : Continuous (abs : E → E) := continuous_id.sup continuous_neg
  have hk := ((isCompact_closedBall (0 : E) r).prod ((isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure (closure_minimal hr Metric.isClosed_closedBall))).inter_right (isClosed_le (ha.comp continuous_fst) (ha.comp continuous_snd))
  intro z hz
  obtain ⟨⟨x, y⟩, ⟨⟨-, hy⟩, hxy⟩, rfl⟩ := closure_minimal (s := J '' sol A) (by
      rintro _ ⟨x, ⟨y, hy, hxy⟩, rfl⟩
      exact ⟨(x, y), ⟨⟨by simpa using (norm_le_norm_of_abs_le_abs hxy).trans (by simpa using hr hy), subset_closure hy⟩, hxy⟩, rfl⟩) (hk.image (hj.comp continuous_fst)).isClosed hz
  exact ⟨x, ⟨y, closure_minimal (Set.image_subset_iff.1 subset_closure) (isClosed_closure.preimage hj) hy, hxy⟩, rfl⟩
