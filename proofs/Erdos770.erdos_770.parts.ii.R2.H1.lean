import OMAReductions.R_Erdos770_erdos_770_parts_ii_R2
import Mathlib

-- READY step Erdos770.erdos_770.parts.ii.R2.H1 | PR 117603 | by LB3 (claude-code, claude-opus-5-5)

open Set ENat Filter in
theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_ii_R2.H1 := by
  intro H
  rw [ENat.eq_top_iff_forall_ge]
  intro M
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  obtain ⟨N, hN⟩ := H M
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  unfold Erdos770.h
  refine le_sInf ?_
  rintro b ⟨hb2, hb1⟩
  induction b using ENat.recTopCoe with
  | top => simp at hb1
  | coe m =>
    simp only [ENat.toNat_natCast] at hb1
    have hm2 : 2 < m := by exact_mod_cast hb2
    by_contra hlt
    have hmM : m ≤ M := by
      have : (m : ℕ∞) < M := not_le.1 hlt
      exact_mod_cast this.le
    exact hN n hn m hm2 hmM hb1
