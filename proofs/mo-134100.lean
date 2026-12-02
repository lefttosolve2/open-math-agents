import OMAStatements.S_mo_134100
import Mathlib

open Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_134100.main := by
  intro E _ _ _ T A h hT _ hC hs
  obtain ⟨C, hC⟩ := hC
  set v : ℕ → E := fun n => OMA.S_mo_134100.prefixProduct A n h with hv
  have hstep : ∀ n, dist (v n) (v n.succ) ≤ C * ‖A n h - T h‖ := by
    intro n
    have e : v n.succ = OMA.S_mo_134100.prefixProduct A n (A n h) := rfl
    rw [e, dist_eq_norm, hT, ← map_sub, ← norm_neg, ← map_neg, neg_sub]
    calc ‖OMA.S_mo_134100.prefixProduct A n (A n h - h)‖
        ≤ ‖OMA.S_mo_134100.prefixProduct A n‖ * ‖A n h - h‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖A n h - h‖ := by gcongr; exact hC n
  have hcs : CauchySeq v := cauchySeq_of_dist_le_of_summable _ hstep (hs.mul_left C)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨l, ?_⟩
  have hu : Tendsto (fun i : ℕ => v (i + 1)) atTop (𝓝 l) :=
    hl.comp (tendsto_add_atTop_nat 1)
  exact hu.cesaro_smul
